(** A returning walk in the comparison gives an ultimately periodic
    branch in the original proof, with each individual port retained. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodWords ParityMonitor MarkedProfiles
  PersistenceCompiler WitnessFinite WitnessFull WitnessTags WitnessDecoration
  WitnessCharts WitnessCompareGraph WitnessArena WitnessThreads.
Import ListNotations.
Set Implicit Arguments.

Lemma walk_first_source es s e w t : walk es s (e::w) t -> source e = s.
Proof. inversion 1; reflexivity. Qed.

Lemma walk_nth_port es s w t : walk es s w t -> forall i e, nth_error w i = Some e ->
  In e es /\ (i = 0 -> source e = s) /\
  target e = match nth_error w (S i) with Some f => source f | None => t end.
Proof.
  induction 1 as [v|p ps v P W IH]; intros [|i] e E; try discriminate.
  - injection E as <-. split; [exact P|]. split; [reflexivity|].
    destruct ps as [|f fs]; [inversion W; reflexivity|symmetry; now apply (walk_first_source W)].
  - destruct (IH _ _ E) as [M [_ N]]. split; [exact M|]. split; [discriminate|exact N].
Qed.

Definition dummy_port := Port 0 0 0.

Lemma repeated_port_next es s w :
  walk es s w s -> w <> [] -> forall n, target (repeated_port w n) = source (repeated_port w (S n)).
Proof.
  intros Route NE n. assert (Pos : 0 < length w) by (destruct w; cbn; congruence || lia).
  assert (I : forall k, k < length w -> nth_error w k = Some (nth k w dummy_port)).
  { intros; now apply nth_error_nth'. }
  pose proof (@walk_nth_port es s w s Route 0 _ (I 0 Pos)) as [_ [First _]].
  assert (K := Nat.mod_upper_bound n (length w) ltac:(lia)).
  pose proof (@walk_nth_port es s w s Route _ _ (I _ K)) as [_ [_ Last]].
  unfold repeated_port. fold dummy_port.
  replace (S n) with (n+1) by lia.
  rewrite <- Nat.Div0.add_mod_idemp_l. rewrite Nat.add_1_r.
  destruct (Nat.lt_ge_cases (S (n mod length w)) (length w)) as [Small|Large].
  - rewrite (Nat.mod_small (S (n mod length w)) _ Small). now rewrite I in Last by exact Small.
  - assert (E : S (n mod length w) = length w) by lia.
    rewrite E in Last |- *. rewrite Nat.Div0.mod_same.
    assert (Out : nth_error w (length w) = None) by (apply nth_error_None; lia).
    rewrite Out in Last. rewrite Last,First; reflexivity.
Qed.

Lemma repeated_port_origin es s w :
  walk es s w s -> w <> [] -> source (repeated_port w 0) = s.
Proof.
  intros R E. destruct w as [|p ps]; [contradiction|].
  unfold repeated_port. rewrite Nat.Div0.mod_0_l.
  exact (@walk_first_source es s p ps s R).
Qed.

Lemma repeated_port_period w n : w <> [] -> repeated_port w (n+length w) = repeated_port w n.
Proof.
  intro W; unfold repeated_port.
  replace (n+length w) with (n+1*length w) by lia.
  apply f_equal with (f:=fun j => nth j w (Port 0 0 0)). apply Nat.Div0.mod_add.
Qed.

Fixpoint prepend_ports xs (run : nat -> port) n :=
  match xs,n with [] ,i => run i | e::_,0 => e | _::tail,S i => prepend_ports tail run i end.

Lemma prepend_ports_tail xs run n : prepend_ports xs run (length xs+n) = run n.
Proof. induction xs; cbn; auto. Qed.

Definition port_path es s run :=
  source (run 0) = s /\
  (forall n, In (run n) es) /\
  (forall n, target (run n) = source (run (S n))).

Lemma port_path_prepend es s xs t run : walk es s xs t ->
  port_path es t run -> port_path es s (prepend_ports xs run).
Proof.
  induction 1 as [x|e xs t E R IH]; intro B; [exact B|].
  destruct (IH B) as [Begin [Member Join]]. split; [reflexivity|]. split.
  - intros [|n]; cbn [prepend_ports]; auto.
  - intros [|n]; cbn [prepend_ports]; auto.
Qed.

Lemma repeated_port_path es s w : walk es s w s -> w <> [] -> port_path es s (repeated_port w).
Proof.
  intros W E. split; [now apply (@repeated_port_origin es s w)|]. split.
  - intro n. pose proof (@repeated_port_member w n E) as I.
    destruct (@split_walk es s s w _ W I) as [p [q [_ [A _]]]]; exact A.
  - now apply (@repeated_port_next es s w).
Qed.

Section ComparisonPaths.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Lemma index_in_graph v : In v (comparison_nodes graph) ->
  vertex_exists graph (vertex_key graph v) /\ at_vertex graph (vertex_key graph v) = v.
Proof.
  intro I. pose proof (@position_reads _ tagged_state_dec _ _ I) as E.
  change (nth_error (comparison_nodes graph) (vertex_key graph v) = Some v) in E.
  split; [unfold vertex_exists; apply nth_error_Some; now rewrite E|].
  unfold at_vertex; exact (nth_error_nth _ _ _ E).
Qed.

Lemma accessible_prefix v : vertex_exists graph v ->
  exists xs, walk (numbered_ports graph) 0 xs v.
Proof.
  assert (Build : forall x, reachable_from (compare_successors C) (state_entry C) x ->
                   exists xs, walk (numbered_ports graph) 0 xs (vertex_key graph x)).
  { intros x R. induction R as [x [<-|[]]|x y Reach [xs W] Next].
    - exists []. assert (E : vertex_key graph (state_entry C) = 0).
      { unfold vertex_key; apply position_reads_back; [apply comparison_distinct|apply comparison_entry]. }
      rewrite E; constructor.
    - apply in_map_iff in Next as [p [<- P]]. exists (xs++[Port (vertex_key graph x) p (vertex_key graph (advanced_state C x p))]).
      apply (walk_append W). apply (@walk_single _ (Port (vertex_key graph x) p (vertex_key graph (advanced_state C x p)))).
      apply numbered_port_data. cbn [source target index].
      assert (V : In x (comparison_nodes graph)) by now apply (comparison_reaches graph).
      destruct (@index_in_graph x V) as [X At]. unfold move_target. rewrite At. auto. }
  intro V. assert (R : reachable_from (compare_successors C) (state_entry C) (at_vertex graph v)).
  { apply (comparison_reaches graph),nth_In,V. }
  destruct (Build _ R) as [xs W]. exists xs.
  assert (K : vertex_key graph (at_vertex graph v) = v).
  { unfold vertex_key. apply position_reads_back; [apply comparison_distinct|].
    unfold at_vertex. now apply nth_error_nth'. }
  now rewrite K in W.
Qed.

Definition site_at v := site (left_mark C (at_vertex graph v)).
Definition original_letter e := Letter (site_at (source e)) (index e).
Definition original_edge e :=
  PEdge (site_at (source e)) (site_at (target e))
    (port_links (equation_at G (site_at (source e))) (index e)
                (length (lhs (equation_at G (site_at (target e)))))).

Lemma original_edge_spec e : In e (numbered_ports graph) -> In (original_edge e) (graph_edges G).
Proof.
  intro E. apply numbered_port_data in E as [Source [Port T]].
  pose proof (@at_vertex_state G C graph root Local Fresh _ Source) as S.
  pose proof (@indexed_step G C graph _ _ Source Port) as [Target Move].
  rewrite <- T in Target,Move. pose proof (@at_vertex_state G C graph root Local Fresh _ Target) as D.
  destruct (@tag_ports G C _ _ S Port) as [_ [I InPort]].
  pose proof (@left_moves G C _ _ S Port) as [_ Step].
  rewrite <- Move in Step.
  assert (J : site_at (target e) = follow_port G (original_letter e)).
  { unfold site_at,original_letter. rewrite Step; reflexivity. }
  assert (At : nth_error (children (equation_at G (site_at (source e)))) (index e) = Some (site_at (target e))).
  { rewrite J. unfold follow_port,original_letter; cbn [letter_node letter_port].
    apply nth_error_nth'. unfold ports_at in InPort; apply in_seq in InPort; tauto. }
  apply graph_edges_spec. exists (site_at (source e)),(equation_at G (site_at (source e))),(index e),
    (site_at (target e)),(equation_at G (site_at (target e))). repeat split; auto.
  - apply nth_error_nth'; exact I.
  - apply nth_error_nth'. exact (proj1 (@chart_at_legal G (negative_chart C) _ (left_index_ok D))).
Qed.

Lemma original_port_path n run : port_path (numbered_ports graph) n run ->
  edge_branch (graph_edges G) (site_at n) (fun i => original_edge (run i)).
Proof.
  intros [S [E J]]. split; [cbn [original_edge psource]; now rewrite S|]. split.
  - intro i; apply original_edge_spec,E.
  - intro i; cbn [original_edge psource ptarget]. now rewrite J.
Qed.

Theorem comparison_lasso_path v w : vertex_exists graph v ->
  walk (numbered_ports graph) v w v -> w <> [] ->
  exists xs, walk (numbered_ports graph) 0 xs v /\
    edge_branch (graph_edges G) (site_at 0) (fun n => original_edge (prepend_ports xs (repeated_port w) n)) /\
    eventually_periodic (fun n => original_edge (prepend_ports xs (repeated_port w) n)).
Proof.
  intros V W E. destruct (@accessible_prefix v V) as [xs X].
  exists xs; split; [exact X|]. split.
  - apply original_port_path; eapply port_path_prepend; [exact X|now apply repeated_port_path].
  - exists (length xs),(length w); split; [destruct w; cbn in *; congruence || lia|].
    intro n. replace (length xs+n+length w) with (length xs+(n+length w)) by lia.
    rewrite !prepend_ports_tail,repeated_port_period by exact E. reflexivity.
Qed.

End ComparisonPaths.

Print Assumptions comparison_lasso_path.
