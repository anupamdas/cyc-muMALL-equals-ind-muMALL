(** Local comparison rules in the order of occurrence colours. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Substitution MaskSyntax MaskingSchedule ParityMonitor MarkedProfiles
  CompileEquations EquationBlockCorrect ProofBuild ProofBuildCorrect PersistenceCompiler Transfer
  WitnessEquations WitnessCoinduction WitnessPorts WitnessLocal WitnessFull WitnessTags WitnessDecoration
  WitnessRaw WitnessCharts WitnessCompareGraph WitnessArena WitnessPortInput WitnessPortFormula.
Import ListNotations.
Set Implicit Arguments.

Definition has_colour (c : option nat) := match c with None => false | Some _ => true end.

Lemma colour_slot_bound owners i r : colour_at owners i = Some r -> i < length owners.
Proof.
  intro I. unfold colour_at in I.
  destruct (i <? length owners) eqn:E; [now apply Nat.ltb_lt in E|].
  apply Nat.ltb_ge in E; rewrite nth_overflow in I by exact E. discriminate.
Qed.

Definition slot_mask_witness B a P f (Closed : closed_mask B) (Scope : scoped 0 f = true)
    (Lift : Arrow (mask B a) P) : Arrow (mask B f) (mask ((a,P)::B) f).
Proof.
  rewrite <- (mask_ext_self B a f).
  rewrite <- !(@mask_variable_inst B a f _ Closed 0 Scope).
  destruct Lift as [t T]. exists (map_inst (mask_variable B a 0 f) (mask B a) P t).
  apply map_inst_correct; [now apply mask_variable_scope|exact T].
Defined.

Definition leaf_label r := match r with CFin RAx | CFin ROne | CFin RTop => true | _ => false end.

Section Rules.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Definition left_at v := left_mark C (at_vertex graph v).
Definition equation_for v := equation_at G (site (left_at v)).
Definition rule_for v := label (equation_for v).
Definition live_vertex v := nonempty (left_at v) = true.
Definition premise_family vals v :=
  forall p, In p (compare_ports C (at_vertex graph v)) -> premise_at graph vals (move_target graph v p).

Lemma colour_of_head v : vertex_exists graph v -> In (marked_head graph v) (atom_roles graph v).
Proof.
  intro V. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  unfold marked_head. destruct (colour_at (colours (at_vertex graph v)) 0) as [r|] eqn:O; [|now left].
  assert (R : owns_colour (at_vertex graph v) r).
  { apply used_in_slot. exists 0; split; [exact (@colour_slot_bound _ _ _ O)|exact O]. }
  right. apply in_map,positive_names_spec. exact (conj (live_role_pool (@tracker_correct G C _ S r R)) R).
Qed.

Lemma positive_part_here v k : vertex_exists graph v -> In (Some k) (atom_roles graph v) ->
  tracked_correct C (at_vertex graph v) k.
Proof.
  intros V I. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  apply (@tracker_correct G C _ S).
  cbn [atom_roles In] in I. destruct I as [I|I]; [discriminate|].
  apply in_map_iff in I as [j [[= <-] J]]. apply positive_names_spec in J as [_ A]; exact A.
Qed.

Lemma part_here v c : vertex_exists graph v -> live_vertex v -> In c (atom_roles graph v) ->
  site (mark_part graph v c) = site (left_at v) /\ nonempty (mark_part graph v c) = true.
Proof.
  intros V N I. destruct c as [k|]; [|split; [reflexivity|exact N]].
  pose proof (@positive_part_here v k V I) as F.
  cbn [mark_part]. split.
  - rewrite (live_mark F). reflexivity.
  - apply right_is_live; [|exact F]. cbn [atom_roles In] in I. destruct I as [I|I]; [discriminate|].
    apply in_map_iff in I as [j [[= <-] J]]. now apply positive_names_spec in J as [_ J].
Qed.

Lemma owns_left_head v : vertex_exists graph v -> owns (left_at v) = has_colour (marked_head graph v).
Proof.
  intro V. pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  unfold owns,marked_head,left_at. rewrite <- (all_marked S).
  apply eq_true_iff_eq. rewrite has_nat_member,marked_slots_spec.
  destruct (colour_at (colours (at_vertex graph v)) 0) as [r|] eqn:R; cbn [has_colour].
  - split; [reflexivity|]. intros _. split; [exact (@colour_slot_bound _ _ _ R)|eauto].
  - split; [intros [_ [r D]]; discriminate|discriminate].
Qed.

Lemma owns_right_head v k : vertex_exists graph v -> In (Some k) (atom_roles graph v) ->
  owns (mark_part graph v (Some k)) = if colour_dec (marked_head graph v) (Some k) then true else false.
Proof.
  intros V R. pose proof (@positive_part_here v k V R) as S. cbn [mark_part].
  unfold owns,marked_head. rewrite (live_mark S). cbn [slots].
  apply eq_true_iff_eq. rewrite has_nat_member,owned_slots_spec.
  destruct (colour_dec (colour_at (colours (at_vertex graph v)) 0) (Some k)) as [P|P].
  - split; [reflexivity|]. intros _. split; [exact (@colour_slot_bound _ _ _ P)|exact P].
  - split; [intros [_ H]; contradiction|discriminate].
Qed.

Lemma principal_shape v c : vertex_exists graph v -> In c (atom_roles graph v) ->
  Bool.eqb (owns (mark_part graph v c)) (minus_part c) =
  if colour_dec (marked_head graph v) c then false else true.
Proof.
  intros V R. destruct c as [k|].
  - rewrite (@owns_right_head v k V R). now destruct (colour_dec (marked_head graph v) (Some k)).
  - cbn [mark_part minus_part]. fold (left_at v). rewrite (@owns_left_head v V).
    destruct (marked_head graph v) as [k|]; cbn [has_colour Bool.eqb]; destruct (colour_dec _ _);
      congruence.
Qed.

Lemma rule_arity v : vertex_exists graph v ->
  length (children (equation_for v)) = ports_number (rule_for v).
Proof.
  intro V. pose proof (@at_vertex_state G C graph root Local Fresh v V) as T.
  pose proof (@chart_at_legal G (negative_chart C) _ (left_index_ok T)) as [Site _].
  assert (I : In (equation_for v) G) by (unfold equation_for,equation_at; now apply nth_In).
  pose proof (proj2 (proj1 (local_check_spec _ _) Local)) as W.
  destruct (W _ I) as [_ [ps [S R]]].
  unfold rule_for. rewrite <- (@cyclic_step_arity _ _ _ S). clear -R.
  induction R; cbn; auto.
Qed.

Lemma port_at_arity v p : vertex_exists graph v -> live_vertex v ->
  p < ports_number (rule_for v) -> In p (compare_ports C (at_vertex graph v)).
Proof.
  intros V N P. unfold compare_ports. change (nonempty (left_mark C (at_vertex graph v)) = true) in N. rewrite N.
  unfold ports_at. fold (left_at v) (equation_for v). apply in_seq.
  rewrite (@rule_arity v V); lia.
Qed.

Lemma absent_birth v p : vertex_exists graph v -> In p (compare_ports C (at_vertex graph v)) ->
  unfolded (equation_for v) = None -> snd (steps_tags C (at_vertex graph v) p) = None.
Proof.
  intros V P E. pose proof (@at_vertex_state G C graph root Local Fresh v V) as State.
  pose proof (@tag_step_spec G C root Local Fresh _ _ State P) as R.
  destruct (snd (steps_tags C (at_vertex graph v) p)); [|reflexivity].
  destruct R as [Cross _]. unfold crosses_here,node_of in Cross.
  fold (left_at v) (equation_for v) in Cross. now rewrite E in Cross.
Qed.

Definition colour_premise vals v p := Derivation
  (map (sequent_part graph vals v p) (atom_roles graph v) ++ fresh_piece graph vals v p).

Definition arrange_premise vals v p (V : vertex_exists graph v)
    (P : In p (compare_ports C (at_vertex graph v))) (F : premise_family vals v) :
    colour_premise vals v p.
Proof.
  unfold colour_premise,atom_roles. cbn [map app sequent_part]. rewrite map_map.
  apply (@padded_premise G C graph root Local Fresh vals v p V P),(F p P).
Defined.

Definition no_birth_premise vals v p (V : vertex_exists graph v)
    (P : In p (compare_ports C (at_vertex graph v))) (F : premise_family vals v)
    (B : snd (steps_tags C (at_vertex graph v) p) = None) :
    Derivation (map (sequent_part graph vals v p) (atom_roles graph v)).
Proof.
  pose proof (@arrange_premise vals v p V P F) as W.
  unfold colour_premise,fresh_piece in W. rewrite B,app_nil_r in W; exact W.
Defined.

Definition empty_shape vals v (V : vertex_exists graph v) (Gone : nonempty (left_at v) = false) :
    shape_proof graph vals v.
Proof.
  assert (Sides : sides_at graph v = []).
  { destruct (sides_at graph v) as [|k ks] eqn:E; [reflexivity|].
    assert (R : In (Some k) (atom_roles graph v)).
    { unfold atom_roles. right; apply in_map; rewrite E; now left. }
    pose proof (@positive_part_here v k V R) as T.
    pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
    assert (Z : In k (sides_at graph v)) by (rewrite E; now left).
    apply positive_names_spec in Z as [_ Own].
    apply used_in_slot in Own as [j [J Q]].
    assert (Mark : In j (slots (left_at v))).
    { unfold left_at. rewrite <- (all_marked S). apply marked_slots_spec; eauto. }
    unfold nonempty in Gone. destruct (slots (left_at v)); [contradiction|discriminate]. }
  unfold shape_proof,atom_roles. rewrite Sides. cbn [map].
  unfold shape_at,scalar_rhs; cbn [mark_part minus_part]. change (nonempty (left_at v) = false) in Gone.
  fold (left_at v). rewrite Gone. exists (Leaf ROne [FOne]).
  apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
Defined.

Definition binary_rule (tensor : bool) r := if tensor then exists n, r = CFin (RTensor n) else r = CFin RWith.

Lemma binary_rule_unfolded tensor v : binary_rule tensor (rule_for v) -> unfolded (equation_for v) = None.
Proof.
  unfold binary_rule. destruct tensor; [intros [n E]|intro E]; unfold rule_for in E;
    unfold unfolded; now rewrite E.
Qed.

Definition binary_shape tensor vals v (V : vertex_exists graph v) (N : live_vertex v)
    (Rule : binary_rule tensor (rule_for v)) (Prem : premise_family vals v) :
    shape_proof graph vals v.
Proof.
  assert (Arity : ports_number (rule_for v) = 2).
  { unfold binary_rule in Rule. destruct tensor; [destruct Rule as [n ->]|rewrite Rule]; reflexivity. }
  assert (P0 : In 0 (compare_ports C (at_vertex graph v))) by (apply port_at_arity; rewrite ?Arity; auto; lia).
  assert (P1 : In 1 (compare_ports C (at_vertex graph v))) by (apply port_at_arity; rewrite ?Arity; auto; lia).
  pose proof (@binary_rule_unfolded tensor v Rule) as U.
  pose proof (@no_birth_premise vals v 0 V P0 Prem (@absent_birth v 0 V P0 U)) as Left.
  pose proof (@no_birth_premise vals v 1 V P1 Prem (@absent_birth v 1 V P1 U)) as Right.
  set (out := binary_parts tensor (marked_head graph v) (sequent_part graph vals v 0) (sequent_part graph vals v 1)).
  assert (Same : map (shape_at graph vals v) (atom_roles graph v) = map out (atom_roles graph v)).
  { apply map_ext_in. intros c I. destruct (@part_here v c V N I) as [Site Mark].
    unfold shape_at,scalar_rhs; cbv zeta. rewrite Mark,Site. fold (equation_for v) (rule_for v).
    destruct tensor; [destruct Rule as [k K]|pose proof Rule as K];
      rewrite K; unfold out,binary_parts; rewrite (@principal_shape v c V I);
      destruct (colour_dec (marked_head graph v) c); reflexivity. }
  unfold shape_proof. rewrite Same.
  apply assemble_binary; [apply atom_roles_nodup|now apply colour_of_head|exact Left|exact Right].
Defined.

Definition carries_rule r :=
  match r with CFin (REx _) | CFin RPar | CFin RPlusL | CFin RPlusR | CFin RBot => true | _ => false end.

Definition unary_shape vals v (V : vertex_exists graph v) (N : live_vertex v)
    (Rule : carries_rule (rule_for v) = true) (Prem : premise_family vals v) :
    shape_proof graph vals v.
Proof.
  assert (Arity : ports_number (rule_for v) = 1).
  { destruct (rule_for v) as [r|]; [destruct r|]; cbn in *; try discriminate; reflexivity. }
  assert (U : unfolded (equation_for v) = None).
  { unfold rule_for in Rule. unfold unfolded. destruct (label (equation_for v)) as [r|]; [destruct r|];
      cbn in *; try discriminate; reflexivity. }
  assert (P : In 0 (compare_ports C (at_vertex graph v))) by (apply port_at_arity; rewrite ?Arity; auto; lia).
  pose proof (@no_birth_premise vals v 0 V P Prem (@absent_birth v 0 V P U)) as One.
  unfold shape_proof.
  replace (map (shape_at graph vals v) (atom_roles graph v))
    with (map (sequent_part graph vals v 0) (atom_roles graph v)); [exact One|].
  apply map_ext_in. intros c I. destruct (@part_here v c V N I) as [Site Mark].
  unfold shape_at,scalar_rhs; cbv zeta. rewrite Mark,Site. fold (equation_for v) (rule_for v).
  destruct (rule_for v) as [r|]; [destruct r|]; cbn [carries_rule] in *; try discriminate; reflexivity.
Defined.


Lemma leaf_raw_value vals v c : vertex_exists graph v -> live_vertex v -> In c (atom_roles graph v) ->
  leaf_label (rule_for v) = true ->
  shape_at graph vals v c = orient_formula (minus_part c) (raw G (mask_part graph v c) (mark_part graph v c)).
Proof.
  intros V L I E. destruct (@part_here v c V L I) as [Site Live].
  unfold shape_at,scalar_rhs; cbv zeta. rewrite Site,Live. fold (equation_for v) (rule_for v).
  destruct (rule_for v) as [r|]; [destruct r|]; cbn [leaf_label] in E; try discriminate; reflexivity.
Qed.

Definition leaf_shape vals v (V : vertex_exists graph v) (N : live_vertex v)
    (E : leaf_label (rule_for v) = true) (Lift : Arrow (mask (before_mask C) (introduced C)) (proposed C)) :
  shape_proof graph vals v.
Proof.
  pose proof (@at_vertex_state G C graph root Local Fresh v V) as S.
  pose proof (@chart_at_legal G (negative_chart C) _ (left_index_ok S)) as L.
  set (old_slots := slots (left_at v)).
  set (owner := colour_at (colours (at_vertex graph v))).
  set (F := fun j => nth j (source_seq G (left_at v)) FZero).
  set (input := fun j => mask (before_mask C) (F j)).
  set (output := fun k j => mask (mask_part graph v (Some k)) (F j)).
  assert (Cover : forall i, In i old_slots -> exists k, In k (sides_at graph v) /\ owner i = Some k).
  { intros i I. unfold old_slots,left_at in I. rewrite <- (all_marked S) in I.
    apply marked_slots_spec in I as [J [k Own]]. exists k; split; [|exact Own].
    assert (Used : owns_colour (at_vertex graph v) k) by (apply used_in_slot; exists i; eauto).
    apply positive_names_spec. exact (conj (live_role_pool (@tracker_correct G C _ S k Used)) Used). }
  assert (Unique : NoDup old_slots).
  { unfold old_slots. pose proof (@subset_filter _ _ (seq_NoDup _ _) (proj2 L)) as Eq.
    change (filter (fun i => has_nat i (slots (left_at v))) (seq 0 (length (source_seq G (left_at v)))) =
           slots (left_at v)) in Eq.
    rewrite <- Eq at 1; apply NoDup_filter,seq_NoDup. }
  assert (Before : raw G (before_mask C) (left_at v) = par_list (map input old_slots)).
  { unfold raw,raw_slots,selected,input,old_slots,F. now rewrite map_map. }
  assert (After : forall k, In k (sides_at graph v) ->
    raw G (mask_part graph v (Some k)) (mark_part graph v (Some k)) =
    par_list (map (output k) (partition_slots owner old_slots k))).
  { intros k K. assert (T : tracked_correct C (at_vertex graph v) k).
    { apply positive_names_spec in K as [_ Own]. exact (@tracker_correct G C _ S k Own). }
    assert (Site : site (mark_part graph v (Some k)) = site (left_at v))
      by (cbn [mark_part]; rewrite (live_mark T); reflexivity).
    assert (Slots : slots (mark_part graph v (Some k)) = partition_slots owner old_slots k).
    { cbn [mark_part]. rewrite (live_mark T). cbn [slots].
      unfold old_slots,owner,left_at. rewrite <- (all_marked S). apply owned_partition. }
    unfold raw,raw_slots,selected,output,F,source_seq. now rewrite Site,Slots,map_map. }
  assert (ClosedInput : closed_seq (map input old_slots) = true).
  { apply closed_forall. intros x I. apply in_map_iff in I as [j [<- J]]. unfold input.
    apply mask_scope; [exact Closed|]. eapply (proj1 (closed_forall _)).
    - exact (@selected_closed G root (left_at v) Local).
    - apply in_map,J. }
  assert (Each : forall k i, In k (sides_at graph v) -> In i (partition_slots owner old_slots k) ->
                 Arrow (input i) (output k i)).
  { intros k i K I. assert (Scope : scoped 0 (F i) = true).
    { apply partition_slots_spec in I as [I _]. eapply (proj1 (closed_forall _)).
      - exact (@selected_closed G root (left_at v) Local).
      - apply in_map,I. }
    unfold input,output; cbn [mask_part]. destruct (follows_old C (at_vertex graph v) k).
    - apply arrow_id,mask_scope; assumption.
    - apply slot_mask_witness; assumption. }
  pose proof (@port_leaf old_slots (sides_at graph v) owner input output
     ltac:(apply NoDup_filter,seq_NoDup) Unique Cover ClosedInput Each) as D.
  unfold shape_proof.
  replace (map (shape_at graph vals v) (atom_roles graph v)) with
    (dual (par_list (map input old_slots)) ::
     map (fun k => par_list (map (output k) (partition_slots owner old_slots k))) (sides_at graph v)).
  - exact D.
  - unfold atom_roles; cbn [map]. rewrite map_map.
    f_equal.
    + rewrite (@leaf_raw_value vals v None V N ltac:(now left) E). exact (f_equal dual (eq_sym Before)).
    + apply map_ext_in; intros k K. rewrite (@leaf_raw_value vals v (Some k) V N).
      * cbn [orient_formula minus_part]. symmetry; now apply After.
      * right; now apply in_map.
      * exact E.
Defined.

End Rules.

Print Assumptions binary_shape.
Print Assumptions unary_shape.
Print Assumptions leaf_shape.
