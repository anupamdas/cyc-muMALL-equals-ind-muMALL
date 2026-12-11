(** A single occurrence thread determines an ownership run. Least-binder
    comparisons stop switching after commitment to the size cutoff. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress DDSRules PeriodWords ParityMonitor MarkedProfiles
  MaskingSchedule Transfer PersistenceCompiler WitnessCharts WitnessCompareGraph WitnessArena
  WitnessLassoPath WitnessTags WitnessDecoration WitnessTrack WitnessThreadPath WitnessBuchi WitnessOwner WitnessHistory
  WitnessMaskedThread WitnessSettling.
Import ListNotations.
Set Implicit Arguments.

Lemma least_unfold_shape e b : unfolded e = Some (FMu b) ->
  hd FZero (lhs e) = FMu b /\ occurrence_event e 0 = Some (formula_size (FMu b),false).
Proof.
  destruct e as [g r ids]; destruct r as [r|],g as [|a g]; cbn [unfolded label lhs]; try discriminate.
  all: try (destruct r; try discriminate).
  all: destruct a; try discriminate; intro E; injection E as <-; now split.
Qed.

Lemma not_greatest_unfold e a :
  unfolded e = Some a -> is_greatest a = false -> exists b, a = FMu b.
Proof.
  destruct e as [g r ids]; destruct r as [r|],g as [|f g]; cbn [unfolded label lhs]; try discriminate.
  all: try (destruct r; try discriminate).
  all: destruct f; try discriminate; intros [= <-] N; try discriminate; eauto.
Qed.

Section Live.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (run : nat -> port) (Path : port_path (numbered_ports graph) 0 run)
  (s : nat -> nat) (Start : In (s 0) (slots (entry_mark C)))
  (Links : forall n, exists ev,
    In (s n,s (S n),ev) (unblocked_links G (keys (before_mask C)) (original_letter graph (run n)))).

Definition live_vertex n := source (run n).
Definition live_state n := at_vertex graph (live_vertex n).
Definition live_colour n :=
  match colour_at (colours (live_state n)) (s n) with Some c => c | None => 0 end.
Definition live_role n := positive_key graph (live_vertex n) (live_colour n).
Definition live_old n := follows_old C (live_state n) (live_colour n).
Definition live_switch n := switches_at C (live_state n) (s n) (live_colour n).
Definition live_birth n := canonical_index graph (live_vertex n) (live_role n) = 0.
Definition live_continues n r := role_continue graph r (run n) = true.

Lemma path_ports n : In (run n) (numbered_ports graph).
Proof. exact (proj1 (proj2 Path) n). Qed.
Lemma path_joins n : target (run n) = live_vertex (S n).
Proof. exact (proj2 (proj2 Path) n). Qed.
Lemma path_exists n : vertex_exists graph (live_vertex n).
Proof. pose proof (path_ports n) as E; apply numbered_port_data in E as [S _]; exact S. Qed.

Lemma live_colour_exact n : colour_at (colours (live_state n)) (s n) = Some (live_colour n).
Proof.
  pose proof (@all_left_marks G C graph root Local Fresh run s Path Start Links n) as Mark.
  destruct (@owner_of_marked G C graph root Local Fresh _ _ (path_exists n) Mark) as [c H].
  unfold live_colour,live_state; now rewrite H.
Qed.

Lemma live_role_exact n :
  live_role n <> 0 /\ role_present graph (live_vertex n) (live_role n) = true.
Proof.
  destruct (@role_of_owner G C graph root Local Fresh _ _ _ (path_exists n) (live_colour_exact n))
    as [N [R _]]. exact (conj N R).
Qed.

Lemma live_mark_exact n :
  In (s n) (slots (chart_mark (@canonical_chart G C (live_role n)) (canonical_index graph (live_vertex n) (live_role n)))).
Proof.
  exact (@owner_mark G C graph root Local Fresh _ _ _ (path_exists n) (live_colour_exact n)).
Qed.

Lemma live_safe_link n ev :
  In (s n,s (S n),ev) (unblocked_links G (keys (before_mask C)) (original_letter graph (run n))) ->
  live_switch n = false ->
  In (s n,s (S n),ev) (unblocked_links G (keys (chart_mask (@canonical_chart G C (live_role n))))
    (original_letter graph (run n))).
Proof.
  intros L K. exact (@role_policy G C graph root Local Fresh _ _ _ ev _ (path_ports n) L (live_colour_exact n) K).
Qed.

Lemma live_stays n : live_switch n = false ->
  live_role (S n) = live_role n /\ live_old (S n) = live_old n /\ live_continues n (live_role n).
Proof.
  intro Keep. destruct (Links n) as [ev E].
  destruct (@staying_role G C graph root Local Fresh _ _ _ _ _ (path_ports n) E (live_colour_exact n) Keep)
    as [Child [Same [Old Continue]]].
  rewrite path_joins in Child,Same,Old.
  assert (K : live_colour (S n) = live_colour n).
  { change (colour_at (colours (live_state (S n))) (s (S n)) = Some (live_colour n)) in Child.
    now rewrite live_colour_exact in Child; injection Child. }
  split.
  - unfold live_role at 1. rewrite K; exact Same.
  - split; [unfold live_old at 1; rewrite K; exact Old|exact Continue].
Qed.

Lemma live_new n : live_switch n = true ->
  live_birth (S n) /\ live_old (S n) = is_greatest (introduced C).
Proof.
  intro Switch. destruct (Links n) as [ev E].
  destruct (@newborn_role G C graph root Local Fresh _ _ _ _ _ (path_ports n) E (live_colour_exact n) Switch)
    as [c [Child [Policy Birth]]].
  rewrite path_joins in Child,Policy,Birth.
  assert (K : live_colour (S n) = c).
  { change (colour_at (colours (live_state (S n))) (s (S n)) = Some c) in Child.
    now rewrite live_colour_exact in Child; injection Child. }
  split; [unfold live_birth,live_role|unfold live_old]; now rewrite K.
Qed.

Lemma live_old_stays n : live_old n = true -> live_switch n = false.
Proof.
  intro Old. destruct (Links n) as [ev E].
  exact (@old_group_never_switches G C _ _ _ Old (@owned_old_open G C graph root Local Fresh _ _ _ _ _ (path_ports n) E)).
Qed.

Definition occurrence_owners : ownership (is_greatest (introduced C)).
Proof.
  refine (@OwnerRun _ live_role live_old live_switch live_birth live_continues _ live_stays live_new live_old_stays).
  unfold live_birth,live_vertex. rewrite (proj1 Path). apply initial_chart_index.
Defined.

Lemma least_switches_stop rest d k hit :
  mask_schedule G (introduced C::rest) (before_mask C) ->
  (forall n, exists ev,
    In (s (d+n),s (S (d+n)),ev) (unblocked_links G (keys (before_mask C)) (original_letter graph (run (d+n)))) /\
    observed (nth k (cutoffs G) 0) ev = Some (hit n)) ->
  (forall n, exists j, n <= j /\ hit j = true) ->
  is_greatest (introduced C) = false ->
  forall n, d <= n -> live_switch n = false.
Proof.
  intros Schedule Obs Inf Least n D.
  destruct (live_switch n) eqn:Switch; [exfalso|reflexivity].
  destruct (Links n) as [ev E].
  pose proof (@owned_old_open G C graph root Local Fresh _ _ _ _ (live_colour n) (path_ports n) E) as Open.
  destruct (@switching_here G C _ _ _ (live_colour_exact n) Open Switch) as [Zero [Unfold _]].
  change (unfolded (ParityMonitor.equation_at G (site_at graph (live_vertex n))) = Some (introduced C)) in Unfold.
  destruct (@not_greatest_unfold _ _ Unfold Least) as [b Binder]. rewrite Binder in Unfold,Schedule.
  pose proof (@original_port_path G C graph root Local Fresh 0 run Path) as Original.
  assert (Local0 : local_check G (site_at graph 0) = true).
  { apply local_check_spec. pose proof (proj1 (local_check_spec _ _) Local) as [_ WF].
    split; [|exact WF]. rewrite <- (proj1 Path).
    exact (proj1 (@chart_at_legal G (negative_chart C) _
      (left_index_ok (@at_vertex_state G C graph root Local Fresh _ (path_exists 0))))). }
  assert (Safe : unblocked_size_steps G (before_mask C) (fun m => original_edge graph (run m))
    d (nth k (cutoffs G) 0) (fun m => s (d+m)) hit).
  { intro m. destruct (Obs m) as [a [L H]].
    apply (@unblocked_original G C graph root Local Fresh _ _ _ _ _ (path_ports (d+m))) in L as [Link Free].
    replace (d+S m) with (S (d+m)) by lia. now exists a. }
  destruct (@least_unfold_shape _ _ Unfold) as [F U].
  pose proof (@least_cutoff_excludes_mask_crossing G _ _ _ _ _ _ _ _ _ Local0 Original Schedule Safe Inf (n-d)) as No.
  cbn beta in No. replace (d+(n-d)) with n in No by lia. rewrite Zero in No.
  apply No.
  - unfold formula_at. rewrite (@actual_equation _ _ (@original_edge_spec G C graph root Local Fresh _ (path_ports n))).
    change (nth 0 (lhs (ParityMonitor.equation_at G (site_at graph (live_vertex n)))) FZero = FMu b).
    destruct (lhs (ParityMonitor.equation_at G (site_at graph (live_vertex n)))); exact F.
  - exact U.
Qed.

End Live.

Print Assumptions occurrence_owners.
Print Assumptions least_switches_stop.
