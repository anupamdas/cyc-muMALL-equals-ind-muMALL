(** A continuing role uses exactly the next row of its profile chart.
    A fresh input is separate even when its colour was just released. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges ParityMonitor MarkedProfiles CompileEquations PersistenceCompiler
  WitnessProfiles WitnessFull WitnessTags WitnessDecoration WitnessCharts WitnessCompareGraph WitnessArena.
Import ListNotations.
Set Implicit Arguments.

Lemma rhs_for_agrees G root B s child other :
  local_check G root = true -> site s < length G ->
  (forall p, nonempty s = true -> In p (ports_at G s) -> child p = other p) ->
  rhs_for G B s child = rhs_for G B s other.
Proof.
  intros L Site Eq. unfold rhs_for; cbv zeta.
  destruct (nonempty s) eqn:Live; [|reflexivity].
  set (e := equation_at G (site s)).
  assert (I : In e G) by (unfold e,equation_at; now apply nth_In).
  apply local_check_spec in L as [_ L]. destruct (L e I) as [_ [ps [Step Refs]]].
  assert (A : length (children e) = ports_number (label e)).
  { rewrite <- (@cyclic_step_arity _ _ _ Step). clear -Refs; induction Refs; cbn; auto. }
  assert (P : forall p, p < ports_number (label e) -> child p = other p).
  { intros p J. apply Eq; [reflexivity|]. unfold ports_at; fold e. apply in_seq; lia. }
  destruct (label e) as [r|]; [destruct r|];
    try solve [rewrite P with (p:=0) by (cbn [ports_number]; lia); reflexivity];
    try solve [rewrite P with (p:=0), P with (p:=1) by (cbn [ports_number]; lia); reflexivity].
  all: try reflexivity.
  all: destruct (unfolded e); [destruct (assigned B f); destruct (owns s)|];
    rewrite P with (p:=0) by (cbn [ports_number]; lia); reflexivity.
Qed.

Lemma rename_row_rhs G B s child pi :
  rename_expr pi (rhs_for G B s child) = rhs_for G B s (fun p => rename_expr pi (child p)).
Proof.
  unfold rhs_for; cbv zeta. destruct (nonempty s); [|reflexivity].
  destruct (label (equation_at G (site s))) as [r|]; [destruct r|];
    try reflexivity; try solve [destruct (owns s); reflexivity].
  all: destruct (unfolded (equation_at G (site s))); [destruct (assigned B f); destruct (owns s)|]; reflexivity.
Qed.

Lemma dual_rename_expr pi e :
  rename_expr pi (dual_expr e) = dual_expr (rename_expr pi e).
Proof. induction e; cbn [dual_expr rename_expr]; congruence. Qed.

Section Routing.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Definition edge_for v p := Port v p (move_target graph v p).

Lemma live_comparison_port v r p :
  role_present graph v r = true ->
  nonempty (chart_mark (@canonical_chart G C r) (canonical_index graph v r)) = true ->
  In p (ports_at G (chart_mark (@canonical_chart G C r) (canonical_index graph v r))) ->
  In p (compare_ports C (at_vertex graph v)).
Proof.
  intros Present Live P. destruct r as [|r].
  - unfold compare_ports. change (nonempty (left_mark C (at_vertex graph v)) = true) in Live.
    now rewrite Live.
  - apply present_positive in Present as [V [c [t [At [Member Origin]]]]]; [|lia].
    pose proof (@at_vertex_state G C graph root Local Fresh v V) as D.
    apply positive_names_spec in Member as [Pool R].
    pose proof (@tracker_correct G C _ D c R) as T.
    assert (Pair : @role_pair G C (S r) = (c,t)) by (apply (nth_error_nth _ _ _ At)).
    unfold canonical_chart,canonical_index in P. cbn [Nat.eqb] in P.
    rewrite Pair,<-Origin in P. change (In p (ports_at G (right_mark C (at_vertex graph v) c))) in P.
    rewrite (live_mark T) in P. unfold ports_at in P; cbn [site] in P.
    assert (Left : nonempty (left_mark C (at_vertex graph v)) = true).
    { unfold nonempty. rewrite <- (all_marked D).
      apply used_in_slot in R as [j [J X]].
      assert (Own : In j (marked_slots (colours (at_vertex graph v)))) by (apply marked_slots_spec; eauto).
      destruct (marked_slots (colours (at_vertex graph v))); [contradiction|reflexivity]. }
    unfold compare_ports. rewrite Left; exact P.
Qed.

Lemma group_unborn_or_empty v p r :
  partition_correct C v -> In p (compare_ports C v) -> owns_colour v r ->
  let newmark := propagate G (chart_mask (right_chart C v r)) (right_mark C v r) p in
  (snd (steps_tags C v p) <> Some r ->
     slots newmark = owned_slots (colours (advanced_state C v p)) r) /\
  (snd (steps_tags C v p) = Some r -> slots newmark = []).
Proof.
  intros V P Role newmark.
  pose proof (@tracker_correct G C v V r Role) as T.
  assert (S : site (right_mark C v r) = site (left_mark C v)) by (rewrite (live_mark T); reflexivity).
  assert (Slots : slots (right_mark C v r) = owned_slots (colours v) r) by (rewrite (live_mark T); reflexivity).
  assert (Policy : forall j, colour_at (colours v) j = Some r ->
    new_stop G (before_mask C) (introduced C) (proposed C) (left_mark C v) (follows_old C v) j r =
    (blocked (keys (chart_mask (right_chart C v r))) (equation_at G (site (right_mark C v r))) && (j =? 0))).
  { intros j _. unfold new_stop,node_of. now rewrite (@right_policy G C v r T),S. }
  pose proof (@inherited_owned G (chart_mask (right_chart C v r)) (right_mark C v r) p (colours v)
       (new_stop G (before_mask C) (introduced C) (proposed C) (left_mark C v) (follows_old C v)) r Slots Policy) as E.
  rewrite S in E. fold newmark in E.
  change (slots newmark = owned_slots (new_vector G (before_mask C) (introduced C) (proposed C)
      (left_mark C v) p (colours v) (follows_old C v)) r) in E.
  split.
  - intro Keep. rewrite (@continued_slots G C root Local Fresh v p r V P Keep). exact E.
  - intro Born. pose proof (@tag_step_spec G C root Local Fresh v p V P) as Spec.
    rewrite Born in Spec. destruct Spec as [_ [_ (old&tail&_&N&_&Empty)]].
    rewrite E,N. destruct (owned_slots (None::tail) r) as [|i ks] eqn:R; [reflexivity|].
    assert (Nonempty : owned_slots (None::tail) r <> []) by (rewrite R; discriminate).
    apply colour_present in Nonempty. exact (False_rect _ (Empty Nonempty)).
Qed.

Lemma continuing_row v r p :
  role_present graph v r = true -> In p (compare_ports C (at_vertex graph v)) ->
  let c := @canonical_chart G C r in let j := canonical_index graph v r in
  let nxt := chart_go c j p in
  role_continue graph r (edge_for v p) = nonempty (chart_mark c nxt) /\
  (role_continue graph r (edge_for v p) = true -> canonical_index graph (move_target graph v p) r = nxt).
Proof.
  intros Role Port c j nxt.
  pose proof (proj2 (@present_index G C graph v r Role)) as V.
  pose proof (@at_vertex_state G C graph root Local Fresh v V) as Part.
  destruct (@indexed_step G C graph v p V Port) as [Next NextState].
  destruct r as [|r].
  - assert (Present : role_present graph (move_target graph v p) 0 = true) by now apply present_zero.
    unfold role_continue; cbn [edge_for source target index Nat.eqb]. rewrite Present,NextState.
    cbn [andb]. split; [reflexivity|]. intro H. unfold canonical_index; cbn [Nat.eqb]; rewrite NextState; reflexivity.
  - apply present_positive in Role as [_ [k [t [At [Member Origin]]]]]; [|lia].
    assert (Pair : @role_pair G C (S r) = (k,t)) by (apply (nth_error_nth _ _ _ At)).
    apply positive_names_spec in Member as [Pool Own].
    pose proof (@tracker_correct G C _ Part k Own) as Track.
    assert (Chart : c = right_chart C (at_vertex graph v) k).
    { unfold c,canonical_chart,right_chart. cbn [Nat.eqb]. now rewrite Pair,Origin. }
    assert (Index : j = track_index (at_vertex graph v) k) by (unfold j,canonical_index; cbn [Nat.eqb]; now rewrite Pair).
    assert (RightPort : In p (ports_at G (right_mark C (at_vertex graph v) k))).
    { unfold ports_at. rewrite (live_mark Track). cbn [site].
      exact (proj2 (proj2 (@tag_ports G C _ _ Part Port))). }
    assert (Moved : chart_mark c nxt = propagate G (chart_mask c) (chart_mark c j) p).
    { unfold nxt. rewrite Chart,Index. apply chart_go_mark; [exact (live_index Track)| |exact RightPort].
      now apply right_is_live. }
    pose proof (@group_unborn_or_empty (at_vertex graph v) p k Part Port Own) as [No Yes].
    unfold right_mark in No,Yes. rewrite <- Chart,<- Index in No,Yes.
    unfold role_continue; cbn [edge_for source target index Nat.eqb]. rewrite Pair; cbn [fst].
    destruct (born_colour C (at_vertex graph v) p k) eqn:Born.
    + assert (B : snd (steps_tags C (at_vertex graph v) p) = Some k).
      { unfold born_colour in Born. destruct (snd (steps_tags C (at_vertex graph v) p)); [|discriminate].
        apply Nat.eqb_eq in Born as ->; reflexivity. }
      rewrite andb_false_r. split; [|discriminate].
      rewrite Moved. unfold nonempty. now rewrite (Yes B).
    + assert (Keep : snd (steps_tags C (at_vertex graph v) p) <> Some k).
      { intro B. unfold born_colour in Born. now rewrite B,Nat.eqb_refl in Born. }
      rewrite andb_true_r. rewrite Moved in *. specialize (No Keep).
      assert (Pres : role_present graph (move_target graph v p) (S r) = true <->
                     owns_colour (advanced_state C (at_vertex graph v) p) k).
      { rewrite (@present_positive G C graph (move_target graph v p) (S r)) by lia.
        rewrite At,NextState. split.
        - intros [_ [i [u [[= <- <-] [M _]]]]]. now apply positive_names_spec in M as [_ M].
        - intro Active. pose proof (@right_step G C root Local Fresh _ _ k Part Port Keep Active)
              as [NewOrigin _].
          split; [exact Next|]. exists k,t. repeat split.
          + apply positive_names_spec; auto.
          + congruence. }
      split.
      * apply eq_true_iff_eq; rewrite Pres. unfold nonempty.
        rewrite No. unfold owns_colour. rewrite <- colour_present. destruct (owned_slots _ _); intuition discriminate.
      * intro Active. apply Pres in Active.
        pose proof (@right_step G C root Local Fresh _ _ k Part Port Keep Active) as [_ [I _]].
        unfold canonical_index. cbn [Nat.eqb]. rewrite Pair,NextState; cbn [fst]. now rewrite I,<- Index,<- Chart.
Qed.

Definition row_operand v r p :=
  if role_continue graph r (edge_for v p) then Reference (move_target graph v p) else Constant FBot.
Definition row_projection r v :=
  if role_present graph v r then canonical_index graph v r else chart_count (@canonical_chart G C r).

Lemma operand_projection v r p : role_present graph v r = true ->
  In p (compare_ports C (at_vertex graph v)) ->
  rename_expr (row_projection r) (row_operand v r p) =
  if nonempty (chart_mark (@canonical_chart G C r)
      (chart_go (@canonical_chart G C r) (canonical_index graph v r) p))
  then Reference (chart_go (@canonical_chart G C r) (canonical_index graph v r) p)
  else Constant FBot.
Proof.
  intros R Port. destruct (@continuing_row v r p R Port) as [N H]. unfold row_operand.
  destruct (role_continue graph r (edge_for v p)) eqn:E.
  - cbn [rename_expr]. rewrite <- N. cbn.
    unfold row_projection. unfold role_continue in E. apply andb_true_iff in E as [P _].
    change (role_present graph (move_target graph v p) r = true) in P.
    now rewrite P,H.
  - now rewrite <- N.
Qed.

End Routing.

Print Assumptions operand_projection.
