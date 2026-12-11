(** Put one premise in the colour order used for local rule assembly.
    An empty positive contribution is padded with bottom. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations MaskSyntax Edges ProofBuild ProofBuildCorrect ParityMonitor MarkedProfiles
  CompileEquations PersistenceCompiler WitnessEquations WitnessLocal WitnessCoinduction WitnessPorts
  WitnessFinite WitnessTags WitnessCompareGraph WitnessCharts WitnessArena WitnessRouting WitnessReplay WitnessRoleRows.
Import ListNotations.
Set Implicit Arguments.

Lemma nodup_map_on {X Y} (f : X -> Y) xs :
  NoDup xs -> (forall x y, In x xs -> In y xs -> f x = f y -> x = y) -> NoDup (map f xs).
Proof.
  induction 1 as [|x xs N D IH]; intro F; cbn [map]; constructor.
  - intro I. apply in_map_iff in I as [y [E Y0]]. apply N.
    assert (Y1 : y = x) by (apply F; [now right|now left|exact E]).
    now subst y.
  - apply IH. intros i j I J E; apply F; [now right|now right|exact E].
Qed.

Section Inputs.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Definition sides_at v := positive_names G (at_vertex graph v).
Definition roles_at v := 0::map (positive_key graph v) (sides_at v).
Definition vals_at (vals : nat -> table formula) v r := at_value (vals r) v.

Lemma named_role v c : vertex_exists graph v -> In c (sides_at v) ->
  role_present graph v (positive_key graph v c) = true.
Proof.
  intros V C0. destruct (@positive_key_reads G C graph root Local Fresh v c V C0) as [N At].
  apply present_positive; [exact N|]. split; [exact V|].
  eexists _,_; repeat split; [exact At|exact C0].
Qed.

Lemma roles_at_unique v : vertex_exists graph v -> NoDup (roles_at v).
Proof.
  intro V; unfold roles_at. constructor.
  - intro Z; apply in_map_iff in Z as [c [E P]].
    exact (proj1 (@positive_key_reads G C graph root Local Fresh v c V P) E).
  - apply nodup_map_on; [apply NoDup_filter,seq_NoDup|]. intros c k C0 K E.
    pose proof (proj2 (@positive_key_reads G C graph root Local Fresh v c V C0)) as M.
    pose proof (proj2 (@positive_key_reads G C graph root Local Fresh v k V K)) as N.
    rewrite E in M. congruence.
Qed.

Lemma roles_at_coords v : vertex_exists graph v ->
  Permutation (@coordinates (strict_arena graph) v) (roles_at v).
Proof.
  intro V. apply NoDup_Permutation.
  - apply NoDup_filter,seq_NoDup.
  - now apply roles_at_unique.
  - intro r. rewrite coordinate_present. split.
    + intros [_ P]. destruct r as [|r]; [now left|].
      apply present_positive in P as [_ [c [t [E [R T]]]]]; [|lia].
      assert (Key : positive_key graph v c = S r).
      { unfold positive_key,pair_key. rewrite T.
        apply position_reads_back; [apply role_pairs_unique|exact E]. }
      right. apply in_map_iff. exists c; auto.
    + unfold roles_at; intros [<-|R].
      * assert (P : role_present graph v 0 = true) by now apply present_zero.
        exact (conj (proj1 (@present_index G C graph v _ P)) P).
      * apply in_map_iff in R as [c [<- R]].
        pose proof (@named_role v c V R) as P. exact (conj (proj1 (@present_index G C graph v _ P)) P).
Qed.

Lemma next_side_iff v p c :
  vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  In c (sides_at v) ->
  role_continue graph (positive_key graph v c) (edge_for graph v p) = true <->
  In c (sides_at (move_target graph v p)) /\
    snd (steps_tags C (at_vertex graph v) p) <> Some c.
Proof.
  intros V Port C0. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  pose proof (@indexed_step G C graph v p V Port) as [Next Move].
  destruct (@positive_key_reads G C graph root Local Fresh v c V C0) as [N E].
  assert (Pair : @role_pair G C (positive_key graph v c) = (c,track_origin (at_vertex graph v) c))
    by (apply (nth_error_nth _ _ _ E)).
  unfold role_continue; cbn [edge_for target index source].
  rewrite (proj2 (Nat.eqb_neq _ 0) N),Pair; cbn [fst].
  rewrite andb_true_iff,negb_true_iff.
  assert (Keep : born_colour C (at_vertex graph v) p c = false <->
     snd (steps_tags C (at_vertex graph v) p) <> Some c).
  { unfold born_colour; destruct (snd (steps_tags C (at_vertex graph v) p)); [|intuition discriminate].
    rewrite Nat.eqb_neq; intuition congruence. }
  rewrite Keep. split.
  - intros [P K]; split; [|exact K].
    apply (@present_positive G C graph _ _ N) in P as [_ [i [t [A0 [I T]]]]].
    rewrite E in A0. now injection A0 as <- _.
  - intros [I K]; split; [|exact K].
    apply (@present_positive G C graph _ _ N). split; [exact Next|].
    exists c,(track_origin (at_vertex graph v) c). split; [exact E|split; [exact I|]].
    apply positive_names_spec in I as [_ Active]. rewrite Move in Active |- *.
    exact (proj1 (@right_step G C root Local Fresh _ _ c S Port K Active)).
Qed.

Lemma next_unborn_on_old v p c :
  vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  In c (sides_at (move_target graph v p)) ->
  snd (steps_tags C (at_vertex graph v) p) <> Some c ->
  In c (sides_at v) /\ positive_key graph (move_target graph v p) c = positive_key graph v c.
Proof.
  intros V P R K. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  pose proof (@indexed_step G C graph v p V P) as [_ Move].
  apply positive_names_spec in R as [Pool Own]. rewrite Move in Own.
  split.
  - apply positive_names_spec; split; [exact Pool|].
    exact (@inherited_active G C root Local Fresh _ _ c S P K Own).
  - unfold positive_key; rewrite Move.
    now rewrite (proj1 (@right_step G C root Local Fresh _ _ c S P K Own)).
Qed.

Definition kept_input v p c := role_continue graph (positive_key graph v c) (edge_for graph v p).
Definition no_fresh v p c := negb (born_colour C (at_vertex graph v) p c).

Lemma no_fresh_spec v p c : no_fresh v p c = true <->
  snd (steps_tags C (at_vertex graph v) p) <> Some c.
Proof.
  unfold no_fresh,born_colour. rewrite negb_true_iff.
  destruct (snd (steps_tags C (at_vertex graph v) p)); [rewrite Nat.eqb_neq|];
    intuition congruence || discriminate.
Qed.

Lemma continued_colours v p : vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  Permutation (filter (no_fresh v p) (sides_at (move_target graph v p)))
              (filter (kept_input v p) (sides_at v)).
Proof.
  intros V P. apply NoDup_Permutation; [apply NoDup_filter,NoDup_filter,seq_NoDup
                                     |apply NoDup_filter,NoDup_filter,seq_NoDup|].
  intro c; rewrite !filter_In,no_fresh_spec; split.
  - intros [D K]. pose proof (proj1 (@next_unborn_on_old v p c V P D K)) as Old.
    split; [exact Old|]. now apply (@next_side_iff v p c V P Old).
  - intros [Old K]. exact (proj1 (@next_side_iff v p c V P Old) K).
Qed.

Lemma fresh_colour_at_target v p c :
  vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  snd (steps_tags C (at_vertex graph v) p) = Some c -> In c (sides_at (move_target graph v p)).
Proof.
  intros V P F. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  pose proof (@indexed_step G C graph v p V P) as [_ Move].
  unfold sides_at. rewrite Move. apply positive_names_spec.
  destruct (@born_tracks_start G C root Local Fresh _ _ c S P F) as [R T].
  exact (conj (live_role_pool T) R).
Qed.

Lemma destination_colours v p : vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  Permutation (sides_at (move_target graph v p))
    (filter (no_fresh v p) (sides_at (move_target graph v p)) ++
     match snd (steps_tags C (at_vertex graph v) p) with Some c => [c] | None => [] end).
Proof.
  intros V P. destruct (snd (steps_tags C (at_vertex graph v) p)) as [c|] eqn:F.
  - apply NoDup_Permutation.
    + apply NoDup_filter,seq_NoDup.
    + apply append_disjoint_nodup; [apply NoDup_filter,NoDup_filter,seq_NoDup|repeat constructor; tauto|].
      intros i I [<-|[]]. apply filter_In in I as [_ K]; apply no_fresh_spec in K; contradiction.
    + intro i; rewrite in_app_iff,filter_In,no_fresh_spec,F. split.
      * intro I. destruct (Nat.eq_dec i c) as [->|N]; [right; now left|left; split; [exact I|congruence]].
      * intros [[I _]|[<-|[]]]; [exact I|exact (@fresh_colour_at_target v p c V P F)].
  - rewrite app_nil_r. apply Permutation_refl'. symmetry. apply forallb_filter_id,forallb_forall.
    intros i _. apply no_fresh_spec; congruence.
Qed.

Definition left_piece vals v p :=
  if role_continue graph 0 (edge_for graph v p) then vals_at vals (move_target graph v p) 0 else FOne.
Definition right_piece vals v p c :=
  if kept_input v p c then vals_at vals (move_target graph v p) (positive_key graph v c) else FBot.
Definition fresh_piece vals v p :=
  match snd (steps_tags C (at_vertex graph v) p) with
  | Some c => [vals_at vals (move_target graph v p) (positive_key graph (move_target graph v p) c)]
  | None => []
  end.

Lemma target_has_fresh_marks v p :
  vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  nonempty (left_mark C (at_vertex graph (move_target graph v p))) = false ->
  sides_at (move_target graph v p) = [] /\ snd (steps_tags C (at_vertex graph v) p) = None.
Proof.
  intros V P Gone. pose proof (@indexed_step G C graph v p V P) as [N Move].
  pose proof (@at_vertex_state G C graph root Local Fresh _ N) as Correct.
  assert (Empty : marked_slots (colours (at_vertex graph (move_target graph v p))) = []).
  { rewrite (all_marked Correct). unfold nonempty in Gone. now destruct (slots _). }
  assert (List : sides_at (move_target graph v p) = []).
  { destruct (sides_at (move_target graph v p)) as [|c cs] eqn:E; [reflexivity|].
    assert (I : In c (sides_at (move_target graph v p))) by (rewrite E; now left).
    apply positive_names_spec in I as [_ M]. apply used_in_slot in M as [j [J Own]].
    assert (H : In j (marked_slots (colours (at_vertex graph (move_target graph v p)))))
      by (apply marked_slots_spec; eauto). now rewrite Empty in H. }
  split; [exact List|]. destruct (snd (steps_tags C (at_vertex graph v) p)) as [c|] eqn:F; [|reflexivity].
  pose proof (@fresh_colour_at_target v p c V P F) as H. now rewrite List in H.
Qed.

Definition premise_at vals v := Derivation (map (vals_at vals v) (@coordinates (strict_arena graph) v)).

Definition padded_premise vals v p (V : vertex_exists graph v) (P : In p (compare_ports C (at_vertex graph v))) :
  premise_at vals (move_target graph v p) ->
  Derivation (left_piece vals v p :: map (right_piece vals v p) (sides_at v) ++ fresh_piece vals v p).
Proof.
  intro D.
  pose proof (@indexed_step G C graph v p V P) as [Next Move].
  set (j := move_target graph v p).
  assert (K : role_present graph j 0 = true) by now apply present_zero.
  assert (Left : left_piece vals v p =
       if nonempty (left_mark C (at_vertex graph j)) then vals_at vals j 0 else FOne).
  { unfold left_piece,role_continue,edge_for; cbn [source target index Nat.eqb]. fold j.
    now rewrite K. }
  rewrite Left.
  destruct (nonempty (left_mark C (at_vertex graph j))) eqn:Marks.
  - apply exchange_derivation with (g:=map (right_piece vals v p) (sides_at v) ++
                                          vals_at vals j 0 :: fresh_piece vals v p).
    { symmetry; apply Permutation_middle. }
    unfold right_piece. apply pad_roles.
    set (live := filter (no_fresh v p) (sides_at j)).
    set (use := fun c => vals_at vals j (positive_key graph v c)).
    set (use' := fun c => vals_at vals j (positive_key graph j c)).
    assert (Same : map use live = map use' live).
    { apply map_ext_in. intros c M; unfold live in M. apply filter_In in M as [I N].
      apply no_fresh_spec in N. unfold use,use'. pose proof (proj2 (@next_unborn_on_old v p c V P I N)) as Key.
      fold j in Key. now rewrite Key. }
    apply exchange_derivation with (g:=map use' live ++ vals_at vals j 0 :: fresh_piece vals v p).
    { rewrite <- Same; apply Permutation_app_tail,Permutation_map.
      exact (@continued_colours v p V P). }
    apply exchange_derivation with (g:=vals_at vals j 0 :: (map use' live ++ fresh_piece vals v p)).
    { apply Permutation_middle. }
    apply exchange_derivation with (g:=vals_at vals j 0 :: map use' (sides_at j)).
    { constructor. unfold live,use',fresh_piece.
      pose proof (Permutation_map use' (@destination_colours v p V P)) as E.
      rewrite map_app in E. destruct (snd (steps_tags C (at_vertex graph v) p)); exact E. }
    apply exchange_derivation with (g:=map (vals_at vals j) (@coordinates (strict_arena graph) j)).
    + pose proof (Permutation_map (vals_at vals j) (@roles_at_coords j Next)) as R.
      unfold roles_at in R. cbn [map] in R. now rewrite map_map in R.
    + exact D.
  - destruct (@target_has_fresh_marks v p V P Marks) as [NoSides NoBirth].
    unfold fresh_piece. rewrite NoBirth. apply exchange_derivation with
      (g:=map (right_piece vals v p) (sides_at v)++[FOne]).
    { symmetry; apply Permutation_middle. }
    unfold right_piece. apply pad_roles.
    assert (E : filter (kept_input v p) (sides_at v) = []).
    { pose proof (@continued_colours v p V P) as W. fold j in W.
      fold j in NoSides; rewrite NoSides in W; now apply Permutation_nil in W. }
    rewrite E. exists (Leaf ROne [FOne]); apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
Defined.

End Inputs.

Print Assumptions padded_premise.
