(** Instantiate the local sequent inference interface and replay the
    comparison. The finite persistence check has an exact specification. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges MaskSyntax Substitution ParityMonitor MarkedProfiles CompileEquations ProofBuild ProofBuildCorrect
  PersistenceCompiler EquationBlockCorrect WitnessEquations WitnessBlocks WitnessCoinduction WitnessReplay
  WitnessFinite WitnessProfiles WitnessFull WitnessCharts WitnessTags WitnessCompareGraph WitnessArena
  WitnessRouting WitnessRoleRows WitnessPortInput WitnessPortFormula WitnessLocalRules WitnessUnfoldPort
  WitnessPersistenceCheck.
Import ListNotations.
Set Implicit Arguments.

Section ReplayComparison.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Local Abbreviation data := (@row_arena_data G C graph root Local Fresh Closed Assigned).

Definition comparison_local (Cut : cut_free_system G)
    (Lift : Arrow (mask (before_mask C) (introduced C)) (proposed C))
    (Birth : @birth_proofs G C) : port_rule data.
Proof.
  intros v I vals Scope D Back.
  change (In v (vertex_names graph)) in I.
  assert (V : vertex_exists graph v).
  { unfold vertex_names in I. apply in_seq in I; tauto. }
  assert (Prem : premise_family graph vals v).
  { intros p P. apply (D (edge_for graph v p)).
    - apply numbered_port_data. cbn [edge_for source index target]. auto.
    - reflexivity. }
  apply (@shape_to_goal G C graph root Local Fresh Closed Assigned vals v Scope V).
  destruct (nonempty (left_at graph v)) eqn:Live.
  2:{ exact (@empty_shape G C graph root Local Fresh vals v V Live). }
  assert (N : live_vertex graph v) by exact Live.
  destruct (rule_for graph v) as [r|] eqn:R.
  1: destruct r.
  all: try solve [eapply (@leaf_shape G C graph root Local Fresh Closed _ v V N);
                  [rewrite R; reflexivity|exact Lift]].
  all: try solve [eapply (@unary_shape G C graph root Local Fresh vals v V N);
                  [rewrite R; reflexivity|exact Prem]].
  all: try solve [eapply (@binary_shape G C graph root Local Fresh true vals v V N);
                  [unfold binary_rule; rewrite R; eexists; reflexivity|exact Prem]].
  all: try solve [eapply (@binary_shape G C graph root Local Fresh false vals v V N);
                  [unfold binary_rule; now rewrite R|exact Prem]].
  all: try solve [eapply (@fix_shape G C graph root Local Fresh Closed Assigned vals v V N);
                  [rewrite R; reflexivity|exact Prem|exact Back|exact Birth]].
  all: exfalso; assert (E : In (equation_for graph v) G) by
    (pose proof (@at_vertex_state G C graph root Local Fresh v V) as Part;
     pose proof (@chart_at_legal G (negative_chart C) _ (left_index_ok Part)) as [S _];
     unfold equation_for,equation_at; now apply nth_In).
  - exact (Cut _ _ _ E R).
  - pose proof (proj2 (proj1 (local_check_spec _ _) Local) _ E) as [_ [ps [Step _]]].
    apply cyclic_premises_spec in Step. fold (rule_for graph v) in Step. now rewrite R in Step.
Defined.

Lemma arena_port_bounds :
  forall e, In e (ports (strict_arena graph)) ->
    In (source e) (vertex_names graph) /\ In (target e) (vertex_names graph).
Proof.
  intros e E. apply numbered_port_data in E as [V [P T]].
  pose proof (proj1 (@indexed_step G C graph _ _ V P)) as W. rewrite T.
  unfold vertex_names,vertex_exists in *. split; apply in_seq; lia.
Qed.

Lemma compare_entry_exists : vertex_exists graph 0.
Proof.
  unfold vertex_exists. apply nth_error_Some. now rewrite comparison_entry.
Qed.

Definition compare_entry_accepted :
  check_persistence (strict_arena graph) (vertex_names graph) = true ->
  finite_persistence (strict_arena graph) :=
  proj1 (@check_persistence_spec _ _ arena_port_bounds).

Definition replay_checked (Cut : cut_free_system G)
    (Lift : Arrow (mask (before_mask C) (introduced C)) (proposed C))
    (Birth : @birth_proofs G C) (Progress : finite_persistence (strict_arena graph)) :
    @proof_at (strict_arena graph) data (@initial_rows_frame (strict_arena graph) data) 0.
Proof.
  apply (@replay_witness _ data (@comparison_local Cut Lift Birth) 0 Progress).
  change (In 0 (vertex_names graph)). apply in_seq. pose proof compare_entry_exists as E.
  unfold vertex_exists in E; lia.
Defined.

Definition replay_after_check (Cut : cut_free_system G)
    (Lift : Arrow (mask (before_mask C) (introduced C)) (proposed C))
    (Birth : @birth_proofs G C) : option (@proof_at (strict_arena graph) data (@initial_rows_frame (strict_arena graph) data) 0).
Proof.
  destruct (Bool.bool_dec (check_persistence (strict_arena graph) (vertex_names graph)) true) as [P|P].
  - exact (Some (@replay_checked Cut Lift Birth (compare_entry_accepted P))).
  - exact None.
Defined.


Lemma entry_at_zero : at_vertex graph 0 = state_entry C.
Proof. unfold at_vertex. exact (nth_error_nth _ _ _ (comparison_entry graph)). Qed.

Lemma start_side_names (Live : nonempty (entry_mark C) = true) : sides_at graph 0 = [1].
Proof.
  pose proof (@start_partition G C) as S.
  assert (Marked : marked_slots (colours (state_entry C)) <> []).
  { rewrite (all_marked S). unfold left_mark,state_entry; cbn [neg_index].
    rewrite chart_entry_mark,negative_entry. unfold nonempty in Live.
    destruct (slots (entry_mark C)); discriminate. }
  assert (Owner : owns_colour (state_entry C) 1).
  { destruct (marked_slots (colours (state_entry C))) as [|i is] eqn:E; [contradiction|].
    assert (I : In i (marked_slots (colours (state_entry C)))) by (rewrite E; now left).
    apply marked_slots_spec in I as [B [k P]].
    assert (U : owns_colour (state_entry C) k) by (apply used_in_slot; exists i; auto).
    assert (R : k = 1) by (apply (@tags_from_only G (entry_mark C)); exact U).
    now subst k. }
  assert (M : In 1 (sides_at graph 0)).
  { unfold sides_at. rewrite entry_at_zero. apply positive_names_spec.
    exact (conj (live_role_pool (@tracker_correct G C _ S 1 Owner)) Owner). }
  apply Permutation_length_1_inv,NoDup_Permutation.
  - repeat constructor. tauto.
  - apply NoDup_filter,seq_NoDup.
  - intro k; cbn [In]. split; [intros [<-|[]]; exact M|].
    intro To. unfold sides_at in To. rewrite entry_at_zero in To.
    apply positive_names_spec in To as [_ K]. left. symmetry. exact (@tags_from_only G (entry_mark C) k K).
Qed.

Lemma entry_track_first (Live : nonempty (entry_mark C) = true) : track_at (at_vertex graph 0) 1 = (0,0).
Proof.
  rewrite entry_at_zero. unfold track_at,state_entry; cbn [tracks].
  unfold track_table. apply (@lookup_tabulate _ (fun _ => (0,0)) (0,0) _ 1).
  pose proof (@start_side_names Live) as Side. unfold sides_at in Side.
  rewrite entry_at_zero in Side. change (In 1 (positive_names G (state_entry C))). rewrite Side. now left.
Qed.

Lemma entry_component_base r v :
  component (@initial_rows_frame (strict_arena graph) data) r v = base_value data r v.
Proof.
  unfold component,current,base_value. cbn [active_nodes stopped_formula initial_rows_frame].
  unfold values_at. now rewrite initial_matrix.
Qed.

Definition comparison_from_replay (Live : nonempty (entry_mark C) = true) :
  @proof_at (strict_arena graph) data (@initial_rows_frame (strict_arena graph) data) 0 ->
  Arrow (chart_value (negative_chart C) 0) (chart_value (positive_chart C 0) 0).
Proof.
  intro ProofTree.
  set (r := positive_key graph 0 1).
  assert (Role : In 1 (sides_at graph 0)) by (rewrite (@start_side_names Live); now left).
  assert (Present : role_present graph 0 r = true) by
    (exact (@named_role G C graph root Local Fresh 0 1 compare_entry_exists Role)).
  assert (Zero : role_present graph 0 0 = true) by (apply present_zero,compare_entry_exists).
  pose proof (@roles_at_coords G C graph root Local Fresh 0 compare_entry_exists) as R.
  unfold roles_at in R. rewrite (@start_side_names Live) in R. cbn [map] in R. fold r in R.
  unfold proof_at in ProofTree.
  pose proof (@exchange_derivation _ _ (Permutation_map _ R) ProofTree) as D.
  cbn [map] in D. rewrite !entry_component_base in D.
  pose proof (@base_to_chart G C graph root Local Fresh Closed Assigned 0 0 Zero) as First.
  pose proof (@base_to_chart G C graph root Local Fresh Closed Assigned 0 r Present) as Second.
  assert (Old : true_chart_value graph 0 0 = dual (chart_value (negative_chart C) 0)).
  { unfold true_chart_value,canonical_chart,canonical_index. cbn [Nat.eqb].
    rewrite entry_at_zero. reflexivity. }
  assert (New : true_chart_value graph 0 r = chart_value (positive_chart C 0) 0).
  { destruct (@positive_key_reads G C graph root Local Fresh 0 1 compare_entry_exists Role) as [Not T].
    fold r in Not,T.
    assert (Pair : @role_pair G C r = (1,track_origin (at_vertex graph 0) 1)) by (apply (nth_error_nth _ _ _ T)).
    unfold true_chart_value,canonical_chart,canonical_index. rewrite (proj2 (Nat.eqb_neq r 0) Not),Pair.
    cbn [fst snd]. unfold track_origin,track_index. now rewrite (@entry_track_first Live). }
  rewrite Old in First. rewrite New in Second.
  pose proof (rewrite_derivation First D) as F.
  assert (FF : Derivation [base_value data r 0;dual (chart_value (negative_chart C) 0)]).
  { apply exchange_derivation with (g:=[dual (chart_value (negative_chart C) 0);base_value data r 0]);
      [apply perm_swap|exact F]. }
  destruct (rewrite_derivation Second FF) as [q Q].
  exists (reorder [dual (chart_value (negative_chart C) 0);chart_value (positive_chart C 0) 0] q).
  apply reorder_correct. eapply certifies_change; [apply perm_swap|exact Q].
Defined.

Definition compare_after_check (Cut : cut_free_system G) (Live : nonempty (entry_mark C) = true)
    (Lift : Arrow (mask (before_mask C) (introduced C)) (proposed C))
    (Birth : @birth_proofs G C) :
    option (Arrow (chart_value (negative_chart C) 0) (chart_value (positive_chart C 0) 0)) :=
  option_map (@comparison_from_replay Live) (@replay_after_check Cut Lift Birth).

End ReplayComparison.

Print Assumptions comparison_local.
Print Assumptions replay_after_check.
