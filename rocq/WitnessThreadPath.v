(** Occurrence links along the branch of a comparison and along the
    original proof have the same coordinates. Cut-free links have parents
    all the way to the root. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress DDSRules PeriodWords ParityMonitor MarkedProfiles
  PersistenceCompiler WitnessFull WitnessCompareGraph WitnessArena WitnessLassoPath WitnessMaskedThread.
Import ListNotations.
Set Implicit Arguments.

Definition width_at_node G x := length (lhs (ParityMonitor.equation_at G x)).

Lemma cutfree_edge_back G root e j : local_check G root = true -> cut_free_system G ->
  In e (graph_edges G) -> j < width_at_node G (ptarget e) ->
  exists i ev, In (i,j,ev) (plinks e) /\ i < width_at_node G (psource e).
Proof.
  intros Local Cut Edge J.
  apply graph_edges_spec in Edge as (u&f&p&v&g&F&Port&H&->).
  cbn [psource ptarget plinks] in *. unfold width_at_node,ParityMonitor.equation_at in *.
  rewrite (nth_error_nth _ _ _ H) in J. rewrite (nth_error_nth _ _ _ F).
  apply nth_error_In in F as I.
  pose proof (proj2 (proj1 (local_check_spec _ _) Local) _ I) as [_ [ps [Step Ref]]].
  pose proof (@reference_premise G (children f) ps Ref p v g Port H) as P.
  destruct (@cutfree_parent f ps p _ j Step (fun k a => Cut f k a I) P J) as [i [Parent Bound]].
  exists i,(occurrence_event f i); split; [apply port_links_spec; auto|exact Bound].
Qed.

Lemma cutfree_link_source G root e i j ev :
  local_check G root = true -> cut_free_system G -> In e (graph_edges G) ->
  In (i,j,ev) (plinks e) -> i < width_at_node G (psource e).
Proof.
  intros Local Cut Edge Link.
  assert (B : j < width_at_node G (ptarget e)).
  { apply graph_edges_spec in Edge as (u&f&p&v&g&F&Port&H&->).
    cbn [plinks ptarget] in *. unfold width_at_node,ParityMonitor.equation_at.
    rewrite (nth_error_nth _ _ _ H). now apply port_links_spec in Link as [L _]. }
  destruct (@cutfree_edge_back G root e j Local Cut Edge B) as [k [e' [E K]]].
  now rewrite (@link_back_unique G e i k j ev e' Edge Link E).
Qed.

Lemma extend_prefix_slots G root run d tail :
  local_check G root = true -> cut_free_system G -> edge_branch (graph_edges G) root run ->
  tail 0 < width_at_node G (psource (run d)) ->
  exists slots : nat -> nat,
    (forall n, d <= n -> slots n = tail (n-d)) /\
    (forall n, n < d -> exists ev, In (slots n,slots (S n),ev) (plinks (run n))) /\
    slots 0 < width_at_node G root.
Proof.
  intros Local Cut [Entry [Edges Join]]. revert tail.
  induction d as [|d IH]; intros tail Bound.
  - exists tail; split; [now intro n; rewrite Nat.sub_0_r|]. split; [lia|now rewrite Entry in Bound].
  - rewrite <- Join in Bound.
    destruct (@cutfree_edge_back G root (run d) (tail 0) Local Cut (Edges d) Bound) as [i [ev [Link I]]].
    set (early := fun n => match n with 0 => i | S k => tail k end).
    destruct (IH early I) as [slots [Rest [Before Start]]].
    exists slots; split; [|split; [|exact Start]].
    + intros n N; rewrite Rest by lia. unfold early.
      replace (n-d) with (S (n-S d)) by lia. reflexivity.
    + intros n N; destruct (Nat.eq_dec n d) as [->|Different]; [|apply Before; lia].
      rewrite !Rest by lia. rewrite Nat.sub_diag. replace (S d-d) with 1 by lia.
      now exists ev.
Qed.

Section Original.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Lemma original_follows e : In e (numbered_ports graph) ->
  site_at graph (target e) = follow_port G (original_letter graph e).
Proof.
  intros E. apply numbered_port_data in E as [Source [Port T]].
  pose proof (@at_vertex_state G C graph root Local Fresh _ Source) as S.
  pose proof (@indexed_step G C graph _ _ Source Port) as [_ Move]. rewrite <- T in Move.
  pose proof (@left_moves G C _ _ S Port) as [_ Step].
  unfold site_at,original_letter. rewrite Move,Step; reflexivity.
Qed.

Lemma unblocked_original B e i j ev : In e (numbered_ports graph) ->
  In (i,j,ev) (unblocked_links G (keys B) (original_letter graph e)) <->
  In (i,j,ev) (plinks (original_edge graph e)) /\
  (i <> 0 \/ blocked (keys B) (ParityMonitor.equation_at G (site_at graph (source e))) = false).
Proof.
  intro E. unfold unblocked_links,original_letter,original_edge; cbn [letter_node letter_port plinks].
  change (In (i,j,ev)
    (let ls := port_links (ParityMonitor.equation_at G (site_at graph (source e))) (index e)
      (width_at_node G (follow_port G (original_letter graph e))) in
    if blocked (keys B) (ParityMonitor.equation_at G (site_at graph (source e)))
    then filter (fun '(k,_,_) => negb (k =? 0)) ls else ls) <->
    In (i,j,ev) (plinks (original_edge graph e)) /\
    (i <> 0 \/ blocked (keys B) (ParityMonitor.equation_at G (site_at graph (source e))) = false)).
  rewrite <- (original_follows e E); cbv zeta.
  destruct (blocked (keys B) (ParityMonitor.equation_at G (site_at graph (source e)))) eqn:Block.
  - rewrite filter_In. cbn [fst snd]. rewrite negb_true_iff,Nat.eqb_neq. tauto || intuition discriminate.
  - tauto.
Qed.

End Original.

Print Assumptions extend_prefix_slots.
Print Assumptions unblocked_original.
