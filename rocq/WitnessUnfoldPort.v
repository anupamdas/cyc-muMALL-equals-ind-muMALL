(** At an unfolding, either carry the premise unchanged, pair an old
    emission with its dual, or use the exact newborn profile by cut. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges ParityMonitor MarkedProfiles MaskSyntax
  CompileEquations EquationBlockCorrect ProofBuildCorrect PersistenceCompiler
  WitnessEquations WitnessCoinduction WitnessPorts WitnessFull WitnessReplay WitnessTags WitnessDecoration
  WitnessCharts WitnessCompareGraph WitnessArena WitnessRouting WitnessRoleRows WitnessPortInput WitnessPortFormula
  WitnessLocalRules.
Import ListNotations.
Set Implicit Arguments.

Lemma formula_equal_sym a b : formula_eqb a b = formula_eqb b a.
Proof. apply eq_true_iff_eq; rewrite !formula_eqb_spec; intuition congruence. Qed.

Definition fix_label r := match r with CFin RMu | CNu => true | _ => false end.

Section Fixed.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Local Abbreviation A := (@row_arena_data G C graph root Local Fresh Closed Assigned).
Definition reverse_input vals v :=
  forall e r, In e (numbered_ports graph) -> source e = v ->
  In r (@coordinates (strict_arena graph) (target e)) ->
  role_continue graph r e = false ->
  Arrow (vals_at vals (target e) r) (base_value A r (target e)).
Definition birth_proofs :=
  forall i, In i (body_sites G (introduced C)) ->
  Arrow (chart_value (positive_chart C (S i)) 0) (proposed C).

Lemma head_live v k : vertex_exists graph v -> marked_head graph v = Some k ->
  In k (sides_at graph v).
Proof.
  intros V H. pose proof (@colour_of_head G C graph root Local Fresh v V) as K.
  rewrite H in K. cbn [atom_roles In] in K. destruct K as [E|K]; [discriminate|].
  apply in_map_iff in K as [j [[= <-] J]]; exact J.
Qed.

Lemma fixed_part vals v c : vertex_exists graph v -> live_vertex graph v ->
  In c (atom_roles graph v) -> fix_label (rule_for graph v) = true ->
  shape_at graph vals v c =
    match unfolded (equation_for graph v) with
    | Some a => match assigned (mask_part graph v c) a with
      | Some b => if owns (mark_part graph v c) then
                    (if minus_part c then FTensor (dual b) else FPar b) (sequent_part graph vals v 0 c)
                  else sequent_part graph vals v 0 c
      | None => sequent_part graph vals v 0 c
      end
    | None => sequent_part graph vals v 0 c
    end.
Proof.
  intros V N I R. destruct (@part_here G C graph root Local Fresh v c V N I) as [S Live].
  unfold shape_at,scalar_rhs; cbv zeta. rewrite S,Live.
  fold (equation_for graph v) (rule_for graph v).
  destruct (rule_for graph v) as [r|]; [destruct r|]; cbn [fix_label] in R; try discriminate; reflexivity.
Qed.

Lemma assigned_positive v k a :
  assigned (mask_part graph v (Some k)) a =
  if formula_eqb a (introduced C) && negb (follows_old C (at_vertex graph v) k)
  then Some (proposed C) else assigned (before_mask C) a.
Proof.
  cbn [mask_part]. destruct (follows_old C (at_vertex graph v) k);
    [now rewrite andb_false_r|now rewrite andb_true_r].
Qed.

Lemma old_assignment_distinct a b : assigned (before_mask C) a = Some b -> formula_eqb a (introduced C) = false.
Proof.
  intro L. apply not_true_iff_false. intro E. apply formula_eqb_spec in E as ->.
  apply Fresh. apply assigned_in in L. exact (in_map fst _ _ L).
Qed.

Lemma born_if_crosses v p : vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  match snd (steps_tags C (at_vertex graph v) p) with
  | None => crosses_here G (introduced C) (left_at graph v) (colours (at_vertex graph v))
               (follows_old C (at_vertex graph v)) = false
  | Some _ => crosses_here G (introduced C) (left_at graph v) (colours (at_vertex graph v))
               (follows_old C (at_vertex graph v)) = true
  end.
Proof.
  intros V P. pose proof (@at_vertex_state G C graph root Local Fresh v V) as State.
  pose proof (@tag_step_spec G C root Local Fresh _ _ State P) as W.
  destruct (snd (steps_tags C (at_vertex graph v) p)); exact (proj1 W).
Qed.

Lemma fixed_crosses v a k :
  unfolded (equation_for graph v) = Some a -> marked_head graph v = Some k ->
  crosses_here G (introduced C) (left_at graph v) (colours (at_vertex graph v)) (follows_old C (at_vertex graph v)) =
  (formula_eqb a (introduced C) && negb (follows_old C (at_vertex graph v) k)).
Proof.
  intros U K. unfold crosses_here,node_of. fold (equation_for graph v) (marked_head graph v).
  now rewrite U,K,formula_equal_sym.
Qed.

Definition side_rest v k := map (@Some nat) (drop k (sides_at graph v)).

Lemma focus_colours v k : In k (sides_at graph v) ->
  Permutation (atom_roles graph v) (None::Some k::side_rest v k).
Proof.
  intro I. unfold atom_roles,side_rest. constructor.
  change (Permutation (map (@Some nat) (sides_at graph v)) (map (@Some nat) (k::drop k (sides_at graph v)))).
  apply Permutation_map,drop_one_permutation; [apply NoDup_filter,seq_NoDup|exact I].
Qed.

Definition focus_premise vals v k (V : vertex_exists graph v) (Port : In 0 (compare_ports C (at_vertex graph v)))
    (P : premise_family graph vals v) (K : In k (sides_at graph v)) :
  Derivation (sequent_part graph vals v 0 None :: sequent_part graph vals v 0 (Some k) ::
              map (sequent_part graph vals v 0) (side_rest v k) ++ fresh_piece graph vals v 0).
Proof.
  change (Derivation (map (sequent_part graph vals v 0) (None::Some k::side_rest v k) ++ fresh_piece graph vals v 0)).
  eapply exchange_derivation.
  - apply Permutation_app_tail,Permutation_map; exact (@focus_colours v k K).
  - exact (@arrange_premise G C graph root Local Fresh vals v 0 V Port P).
Defined.

Definition finish_focus vals v k l r (K : In k (sides_at graph v))
    (L : shape_at graph vals v None = l)
    (R : shape_at graph vals v (Some k) = r)
    (Other : forall j, In j (side_rest v k) -> shape_at graph vals v j = sequent_part graph vals v 0 j) :
  Derivation (l::r::map (sequent_part graph vals v 0) (side_rest v k)) -> shape_proof graph vals v.
Proof.
  intro D. unfold shape_proof. apply exchange_derivation with
    (g:=map (shape_at graph vals v) (None::Some k::side_rest v k)).
  { apply Permutation_map. symmetry; exact (@focus_colours v k K). }
  cbn [map]. rewrite L,R.
  replace (map (shape_at graph vals v) (side_rest v k))
    with (map (sequent_part graph vals v 0) (side_rest v k)); [exact D|].
  apply map_ext_in. intros j J. symmetry; now apply Other.
Defined.

Lemma no_emit_other vals v k a (V : vertex_exists graph v) (N : live_vertex graph v)
    (Tag : fix_label (rule_for graph v) = true) (U : unfolded (equation_for graph v) = Some a)
    (Head : marked_head graph v = Some k)
    (K : In k (sides_at graph v)) :
  forall c, In c (side_rest v k) -> shape_at graph vals v c = sequent_part graph vals v 0 c.
Proof.
  intros c I. unfold side_rest in I. apply in_map_iff in I as [j [<- J]].
  apply in_drop in J as [J Distinct].
  assert (M : In (Some j) (atom_roles graph v)) by (right; now apply in_map).
  rewrite (@fixed_part vals v (Some j) V N M Tag),U,(@owns_right_head G C graph root Local Fresh v j V M),Head.
  destruct (colour_dec (Some k) (Some j)); [congruence|]. now destruct (assigned _ _).
Qed.

Definition unchanged_fix vals v (V : vertex_exists graph v)
    (Port : In 0 (compare_ports C (at_vertex graph v))) (Prem : premise_family graph vals v)
    (NoBirth : snd (steps_tags C (at_vertex graph v) 0) = None)
    (Same : forall c, In c (atom_roles graph v) -> shape_at graph vals v c = sequent_part graph vals v 0 c) :
    shape_proof graph vals v.
Proof.
  unfold shape_proof. replace (map (shape_at graph vals v) (atom_roles graph v))
    with (map (sequent_part graph vals v 0) (atom_roles graph v)).
  - exact (@no_birth_premise G C graph root Local Fresh vals v 0 V Port Prem NoBirth).
  - apply map_ext_in. intros c I; symmetry; now apply Same.
Defined.

Definition recover_birth vals v (V : vertex_exists graph v) (Port : In 0 (compare_ports C (at_vertex graph v)))
    n (Born : snd (steps_tags C (at_vertex graph v) 0) = Some n)
    (Back : reverse_input vals v) (Birth : birth_proofs) :
    Arrow (vals_at vals (move_target graph v 0) (positive_key graph (move_target graph v 0) n))
          (proposed C).
Proof.
  pose proof (@at_vertex_state G C graph root Local Fresh v V) as State.
  pose proof (@indexed_step G C graph v 0 V Port) as [Next Move].
  set (j := move_target graph v 0).
  set (r := positive_key graph j n).
  pose proof (@fresh_colour_at_target G C graph root Local Fresh v 0 n V Port Born) as Member.
  assert (Present : role_present graph j r = true) by now apply (@named_role G C graph root Local Fresh).
  assert (P : In (edge_for graph v 0) (numbered_ports graph)).
  { apply numbered_port_data. cbn [edge_for source index target]; auto. }
  assert (Keep : role_continue graph r (edge_for graph v 0) = false).
  { pose proof (@positive_key_reads G C graph root Local Fresh j n Next Member) as [Not At].
    fold r in Not,At.
    assert (Pair : @role_pair G C r = (n,track_origin (at_vertex graph j) n))
      by (apply (nth_error_nth _ _ _ At)).
    unfold role_continue. cbn [edge_for source index target]. fold j. rewrite Present.
    rewrite (proj2 (Nat.eqb_neq r 0) Not),Pair. unfold born_colour. cbn [fst].
    now rewrite Born,Nat.eqb_refl. }
  assert (Coordinate : In r (@coordinates (strict_arena graph) j)).
  { apply coordinate_present. exact (conj (proj1 (@present_index G C graph j r Present)) Present). }
  eapply arrow_trans; [exact (@Back (edge_for graph v 0) r P eq_refl Coordinate Keep)|].
  eapply arrow_trans; [exact (@base_to_chart G C graph root Local Fresh Closed Assigned j r Present)|].
  destruct (@born_tracks_start G C root Local Fresh _ _ n State Port Born) as [Own T].
  assert (Ptr : track_at (advanced_state C (at_vertex graph v) 0) n =
      (S (site (left_at graph j)),0)).
  { rewrite (@next_track_reads G C _ _ n (live_role_pool T) Own).
    unfold next_track,born_colour. rewrite Born,Nat.eqb_refl.
    unfold left_at,left_mark. fold j in Move. rewrite Move. reflexivity. }
  set (i := site (left_at graph j)).
  assert (O : In (S i) (comparison_origins G (introduced C))).
  { pose proof (live_origin T) as Z. unfold track_origin in Z. now rewrite Ptr in Z. }
  assert (I : In i (body_sites G (introduced C))).
  { apply comparison_origin_legal in O as [E|[x [[= <-] X]]]; [discriminate|exact X]. }
  pose proof (@positive_key_reads G C graph root Local Fresh j n Next Member) as [Not At].
  fold r in Not,At.
  assert (Pair : @role_pair G C r = (n,track_origin (at_vertex graph j) n))
    by (apply (nth_error_nth _ _ _ At)).
  unfold true_chart_value,canonical_chart,canonical_index.
  rewrite (proj2 (Nat.eqb_neq r 0) Not),Pair; cbn [fst snd].
  unfold track_index,track_origin. fold j in Move; rewrite Move,Ptr. exact (@Birth i I).
Defined.

Definition fix_shape vals v (V : vertex_exists graph v) (N : live_vertex graph v)
    (Tag : fix_label (rule_for graph v) = true) (Prem : premise_family graph vals v)
    (Back : reverse_input vals v) (Birth : birth_proofs) :
    shape_proof graph vals v.
Proof.
  assert (Arity : ports_number (rule_for graph v) = 1).
  { destruct (rule_for graph v) as [r|]; [destruct r|]; cbn in *; try discriminate; reflexivity. }
  assert (Port : In 0 (compare_ports C (at_vertex graph v))) by
    (apply (@port_at_arity G C graph root Local Fresh v 0); rewrite ?Arity; auto; lia).
  pose proof (@born_if_crosses v 0 V Port) as Switch.
  destruct (unfolded (equation_for graph v)) as [a|] eqn:U.
  2:{ apply (@unchanged_fix vals v V Port Prem).
      - exact (@absent_birth G C graph root Local Fresh v 0 V Port U).
      - intros c I. now rewrite (@fixed_part vals v c V N I Tag),U. }
  destruct (marked_head graph v) as [k|] eqn:Head.
  2:{ assert (NoBirth : snd (steps_tags C (at_vertex graph v) 0) = None).
      { destruct (snd (steps_tags C (at_vertex graph v) 0)); [|reflexivity].
        unfold crosses_here,node_of in Switch. fold (equation_for graph v) (marked_head graph v) in Switch.
        now rewrite U,Head in Switch. }
    apply (@unchanged_fix vals v V Port Prem NoBirth). intros [q|] I.
    - rewrite (@fixed_part vals v (Some q) V N I Tag),U,(@owns_right_head G C graph root Local Fresh v q V I),Head.
      destruct (colour_dec None (Some q)); [discriminate|]. now destruct (assigned _ _).
    - rewrite (@fixed_part vals v None V N I Tag),U. cbn [mark_part].
      fold (left_at graph v). rewrite (@owns_left_head G C graph root Local Fresh v V),Head.
      now destruct (assigned _ _). }
  assert (K : In k (sides_at graph v)) by now apply head_live.
  assert (K0 : In (Some k) (atom_roles graph v)) by (right; now apply in_map).
  assert (N0 : In None (atom_roles graph v)) by now left.
  rewrite (@fixed_crosses v a k U Head) in Switch.
  destruct (assigned (before_mask C) a) as [b|] eqn:Old.
  - assert (Dist : formula_eqb a (introduced C) = false) by now apply old_assignment_distinct in Old.
    rewrite Dist in Switch. cbn [andb] in Switch.
    assert (NoBirth : snd (steps_tags C (at_vertex graph v) 0) = None) by
      (destruct (snd (steps_tags C (at_vertex graph v) 0)); [discriminate|reflexivity]).
    assert (C0 : scoped 0 b = true) by (eapply assigned_scope; eauto).
    pose proof (@focus_premise vals v k V Port Prem K) as D.
    unfold fresh_piece in D. rewrite NoBirth,app_nil_r in D.
    apply (@finish_focus vals v k (FTensor (dual b) (sequent_part graph vals v 0 None))
       (FPar b (sequent_part graph vals v 0 (Some k))) K).
    + rewrite (@fixed_part vals v None V N N0 Tag),U. cbn [mark_part mask_part minus_part].
      fold (left_at graph v). now rewrite (@owns_left_head G C graph root Local Fresh v V),Head,Old.
    + rewrite (@fixed_part vals v (Some k) V N K0 Tag),U,assigned_positive,Dist.
      cbn [andb minus_part]. rewrite Old,(@owns_right_head G C graph root Local Fresh v k V K0),Head.
      now destruct (colour_dec (Some k) (Some k)).
    + now apply (@no_emit_other vals v k a V N Tag U Head K).
    + exact (@port_blocked b _ _ _ C0 D).
  - destruct (formula_eqb a (introduced C) && negb (follows_old C (at_vertex graph v) k)) eqn:Added.
    + destruct (snd (steps_tags C (at_vertex graph v) 0)) as [n|] eqn:Born; [|discriminate].
      pose proof (@focus_premise vals v k V Port Prem K) as D.
      unfold fresh_piece in D. rewrite Born in D.
      pose proof (@recover_birth vals v V Port n Born Back Birth) as Into.
      apply (@finish_focus vals v k (sequent_part graph vals v 0 None)
          (FPar (proposed C) (sequent_part graph vals v 0 (Some k))) K).
      * rewrite (@fixed_part vals v None V N N0 Tag),U. cbn [mask_part]; now rewrite Old.
      * rewrite (@fixed_part vals v (Some k) V N K0 Tag),U,assigned_positive,Added.
        rewrite (@owns_right_head G C graph root Local Fresh v k V K0),Head.
        destruct (colour_dec (Some k) (Some k)); [reflexivity|contradiction].
      * now apply (@no_emit_other vals v k a V N Tag U Head K).
      * apply exchange_derivation with
          (g:=FPar (proposed C) (sequent_part graph vals v 0 (Some k)) ::
              sequent_part graph vals v 0 None :: map (sequent_part graph vals v 0) (side_rest v k)).
        { apply perm_swap. }
        apply port_birth with
          (body:=vals_at vals (move_target graph v 0) (positive_key graph (move_target graph v 0) n)).
        -- exact Into.
        -- apply exchange_derivation with (g:=sequent_part graph vals v 0 None ::
                  sequent_part graph vals v 0 (Some k) ::
                  map (sequent_part graph vals v 0) (side_rest v k) ++
                  [vals_at vals (move_target graph v 0) (positive_key graph (move_target graph v 0) n)]).
           ++ transitivity (vals_at vals (move_target graph v 0) (positive_key graph (move_target graph v 0) n) ::
                             sequent_part graph vals v 0 None :: sequent_part graph vals v 0 (Some k) ::
                             map (sequent_part graph vals v 0) (side_rest v k)).
              ** symmetry. apply perm_last.
              ** constructor. apply perm_swap.
           ++ exact D.
    + assert (NoBirth : snd (steps_tags C (at_vertex graph v) 0) = None)
        by (destruct (snd (steps_tags C (at_vertex graph v) 0)); [discriminate|reflexivity]).
      apply (@unchanged_fix vals v V Port Prem NoBirth).
      intros [j|] I.
      * rewrite (@fixed_part vals v (Some j) V N I Tag),U,assigned_positive.
        rewrite (@owns_right_head G C graph root Local Fresh v j V I),Head.
        destruct (colour_dec (Some k) (Some j)) as [E|E].
        -- injection E as <-. now rewrite Added,Old.
        -- rewrite Old. now destruct (formula_eqb a (introduced C) && negb (follows_old C (at_vertex graph v) j)).
      * rewrite (@fixed_part vals v None V N I Tag),U. cbn [mask_part]; now rewrite Old.
Defined.

End Fixed.

Print Assumptions fix_shape.
