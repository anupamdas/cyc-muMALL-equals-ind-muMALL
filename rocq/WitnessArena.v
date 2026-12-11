(** Number the reachable comparison graph for persistence replay.
    A name carries both the colour and the chart of its run. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles
  CompileEquations PersistenceCompiler WitnessFinite WitnessCharts WitnessTags
  WitnessCompareGraph WitnessCompareFinite WitnessPriority WitnessReplay WitnessRaw WitnessLocal.
Import ListNotations.
Set Implicit Arguments.

Definition pair_nat_dec (x y : nat * nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma injective_map_nodup {X Y} (f : X -> Y) xs :
  (forall x y, f x = f y -> x = y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros F D. induction D as [|x xs N D IH]; cbn [map]; constructor; [|exact IH].
  intro I; apply in_map_iff in I as [y [E InY]]. apply F in E as ->. contradiction.
Qed.

Lemma nodup_product {X Y} (xs : list X) (ys : list Y) :
  NoDup xs -> NoDup ys -> NoDup (list_prod xs ys).
Proof.
  intros A B. induction A as [|x xs No A IH]; [constructor|].
  cbn [list_prod]. apply append_disjoint_nodup.
  - apply injective_map_nodup; [intros j k E; congruence|exact B].
  - exact IH.
  - intros [k r] K R. apply in_map_iff in K as [j [[= <- <-] J]].
    apply in_prod_iff in R as [M _]; contradiction.
Qed.

Lemma origin_names_unique G a : NoDup (comparison_origins G a).
Proof.
  unfold comparison_origins. constructor.
  - intro E; apply in_map_iff in E as [i [A _]]; discriminate.
  - apply injective_map_nodup; [intros i j E; congruence|unfold body_sites,uniq_nat; apply NoDup_nodup].
Qed.

Record comparison_graph G (C : comparison_setup G) := CompareGraph {
  comparison_nodes : list tagged_state;
  comparison_distinct : NoDup comparison_nodes;
  comparison_entry : nth_error comparison_nodes 0 = Some (state_entry C);
  comparison_reaches : forall v, In v comparison_nodes <-> reachable_from (compare_successors C) (state_entry C) v
}.

Definition make_comparison_graph G (C : comparison_setup G) root
    (L : local_check G root = true) (A : ~ In (introduced C) (keys (before_mask C))) :
    comparison_graph C.
Proof.
  destruct (@indexed_comparison G C root L A) as [xs [N [E R]]].
  exact (@CompareGraph G C xs N E R).
Defined.

Section ArenaData.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Definition vertex_names := seq 0 (length (comparison_nodes graph)).
Definition at_vertex v := nth v (comparison_nodes graph) (state_entry C).
Definition vertex_key v := position tagged_state_dec v (comparison_nodes graph).
Definition vertex_exists v := v < length (comparison_nodes graph).
Definition role_pairs := (0,0)::list_prod (pool (max_width G)) (comparison_origins G (introduced C)).
Definition role_names := seq 0 (length role_pairs).
Definition role_pair r := nth r role_pairs (0,0).
Definition pair_key p := position pair_nat_dec p role_pairs.
Definition positive_key v c := pair_key (c,track_origin (at_vertex v) c).

Lemma role_pairs_unique : NoDup role_pairs.
Proof.
  constructor.
  - intro I. apply in_prod_iff in I as [I _]. apply in_seq in I; lia.
  - apply nodup_product; [apply seq_NoDup|apply origin_names_unique].
Qed.

Lemma at_vertex_state v : vertex_exists v -> partition_correct C (at_vertex v).
Proof.
  intros V. apply (@reachable_partition G C root Local Fresh).
  apply (comparison_reaches graph),nth_In,V.
Qed.

Definition move_target v p := vertex_key (advanced_state C (at_vertex v) p).
Definition numbered_ports :=
  flat_map (fun v => map (fun p => Port v p (move_target v p)) (compare_ports C (at_vertex v))) vertex_names.

Lemma numbered_port_data e : In e numbered_ports <->
  vertex_exists (source e) /\
  In (index e) (compare_ports C (at_vertex (source e))) /\
  target e = move_target (source e) (index e).
Proof.
  unfold numbered_ports,vertex_exists,vertex_names. rewrite in_flat_map.
  split.
  - intros [v [V I]]. apply in_map_iff in I as [p [<- P]].
    apply in_seq in V as [_ V]. cbn; auto.
  - destruct e as [v p w]; cbn [source index target]. intros [V [P ->]].
    exists v; split; [apply in_seq; lia|apply in_map_iff; exists p; auto].
Qed.

Lemma indexed_step v p : vertex_exists v -> In p (compare_ports C (at_vertex v)) ->
  vertex_exists (move_target v p) /\ at_vertex (move_target v p) = advanced_state C (at_vertex v) p.
Proof.
  intros V P. assert (T : In (advanced_state C (at_vertex v) p) (comparison_nodes graph)).
  { apply (comparison_reaches graph). eapply FiniteReach.advance.
    - apply (comparison_reaches graph). apply nth_In,V.
    - apply in_map,P. }
  pose proof (@position_reads _ tagged_state_dec _ _ T) as At.
  change (nth_error (comparison_nodes graph) (move_target v p) = Some (advanced_state C (at_vertex v) p)) in At. split.
  - unfold vertex_exists; apply nth_error_Some. now rewrite At.
  - unfold at_vertex at 1. exact (nth_error_nth _ _ _ At).
Qed.

Definition role_present v r :=
  (v <? length (comparison_nodes graph)) &&
  (if r =? 0 then true else
   match nth_error role_pairs r with
   | Some (c,t) => has_nat c (positive_names G (at_vertex v)) && (track_origin (at_vertex v) c =? t)
   | None => false
   end).

Definition role_continue r e :=
  role_present (target e) r &&
  if r =? 0 then nonempty (left_mark C (at_vertex (target e)))
  else negb (born_colour C (at_vertex (source e)) (index e) (fst (role_pair r))).

Definition canonical_chart r :=
  if r =? 0 then negative_chart C else positive_chart C (snd (role_pair r)).
Definition canonical_index v r :=
  if r =? 0 then neg_index (at_vertex v) else track_index (at_vertex v) (fst (role_pair r)).
Definition unrefined_priority v r :=
  let c := chart_colour (canonical_chart r) (canonical_index v r) in
  if r =? 0 then S c else c.

Definition comparison_arena :=
  Arena numbered_ports role_names role_present role_continue unrefined_priority.
Definition strict_arena := refined_arena (length (comparison_nodes graph)) comparison_arena.

Lemma present_zero v : role_present v 0 = true <-> vertex_exists v.
Proof. unfold role_present,vertex_exists; cbn [Nat.eqb]; now rewrite andb_true_r,Nat.ltb_lt. Qed.

Lemma present_positive v r : r <> 0 ->
  role_present v r = true <->
  vertex_exists v /\ exists c t, nth_error role_pairs r = Some (c,t) /\
    In c (positive_names G (at_vertex v)) /\ track_origin (at_vertex v) c = t.
Proof.
  intro N. unfold role_present. rewrite (proj2 (Nat.eqb_neq r 0) N),andb_true_iff,Nat.ltb_lt.
  fold (vertex_exists v).
  destruct (nth_error role_pairs r) as [[c t]|] eqn:E.
  - rewrite andb_true_iff,has_nat_member,Nat.eqb_eq. split.
    + intros [V [P R]]. split; [exact V|eauto].
    + intros [V [i [j [[= <- <-] [P R]]]]]; auto.
  - split; [intros [_ F]; discriminate|intros [_ [i [j [F _]]]]; discriminate].
Qed.

Lemma present_index v r : role_present v r = true -> In r role_names /\ vertex_exists v.
Proof.
  destruct r as [|r].
  - intro P. apply present_zero in P. split; [|exact P].
    unfold role_names,role_pairs; cbn [length]; apply in_seq; lia.
  - intro P. apply present_positive in P as [V [c [t [E _]]]]; [|lia]. split; [|exact V].
    unfold role_names. assert (W : S r < length role_pairs) by (apply nth_error_Some; now rewrite E).
    apply in_seq; lia.
Qed.

Lemma positive_key_reads v c : vertex_exists v -> In c (positive_names G (at_vertex v)) ->
  positive_key v c <> 0 /\ nth_error role_pairs (positive_key v c) = Some (c,track_origin (at_vertex v) c).
Proof.
  intros V N. apply positive_names_spec in N as [Pool Active].
  pose proof (@tracker_correct G C _ (at_vertex_state V) c Active) as T.
  assert (E : In (c,track_origin (at_vertex v) c) role_pairs).
  { right; apply in_prod_iff. exact (conj Pool (live_origin T)). }
  pose proof (@position_reads _ pair_nat_dec _ role_pairs E) as At.
  change (nth_error role_pairs (positive_key v c) = Some (c,track_origin (at_vertex v) c)) in At. split; [|exact At].
  intro Z. rewrite Z in At. cbn [role_pairs nth_error] in At.
  injection At as Q _. subst c. apply in_seq in Pool; lia.
Qed.

Lemma canonical_valid v r : role_present v r = true ->
  chart_valid (canonical_chart r) (canonical_index v r).
Proof.
  destruct r as [|r].
  - intro V; apply present_zero in V. exact (left_index_ok (at_vertex_state V)).
  - intro P. apply present_positive in P as [V [c [t [At [Member Origin]]]]]; [|lia].
    apply positive_names_spec in Member as [_ Active].
    pose proof (@tracker_correct G C _ (at_vertex_state V) c Active) as T.
    assert (Pair : role_pair (S r) = (c,t)) by (apply (nth_error_nth _ _ _ At)).
    unfold canonical_chart,canonical_index; cbn [Nat.eqb]. rewrite Pair,<- Origin.
    exact (live_index T).
Qed.

Lemma role_continue_source e r : In e numbered_ports -> role_continue r e = true ->
  role_present (source e) r = true.
Proof.
  intros E R. apply numbered_port_data in E as [Source [Port Target]].
  pose proof (@indexed_step _ _ Source Port) as [V Step]. fold (vertex_exists (move_target (source e) (index e))) in V.
  rewrite <- Target in V,Step. unfold role_continue in R. apply andb_true_iff in R as [P K].
  destruct r as [|r]; [now apply present_zero|].
  apply present_positive in P as [_ [c [t [At [Mem Origin]]]]]; [|lia].
  assert (Pair : role_pair (S r) = (c,t)) by (apply (nth_error_nth _ _ _ At)).
  cbn [Nat.eqb] in K. rewrite Pair in K. cbn [fst] in K. apply negb_true_iff in K.
  assert (Keep : snd (steps_tags C (at_vertex (source e)) (index e)) <> Some c).
  { intro H. unfold born_colour in K. rewrite H,Nat.eqb_refl in K; discriminate. }
  apply positive_names_spec in Mem as [Pool Active].
  rewrite Step in Active,Origin.
  pose proof (@inherited_active G C root Local Fresh _ _ c (at_vertex_state Source) Port Keep Active) as Old.
  pose proof (@right_step G C root Local Fresh _ _ c (at_vertex_state Source) Port Keep Active) as [Same _].
  apply present_positive; [lia|]. split; [exact Source|]. exists c,t.
  repeat split; [exact At|apply positive_names_spec; exact (conj Pool Old)|congruence].
Qed.

End ArenaData.

Print Assumptions role_continue_source.
