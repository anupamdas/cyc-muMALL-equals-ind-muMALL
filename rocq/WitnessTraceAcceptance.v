(** Interpret the concrete profile tests on an ultimately periodic branch.
    The fixed tests are the two endpoint optimizations of the translator. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress DDSRules PeriodWords PeriodRealization ParityMonitor MarkedProfiles
  MaskingSchedule PersistenceCompiler WitnessFull WitnessProfiles WitnessCharts WitnessSimulation
  WitnessCompareGraph WitnessArena WitnessLassoPath WitnessMonitor WitnessMaskedThread
  WitnessBuchi WitnessThreadPath WitnessThreads WitnessCycleSign WitnessRaw WitnessComparison.
Import ListNotations.
Set Implicit Arguments.

Lemma shifted_even f s d : (forall n, f (d+n) = s n) -> (even_lasso f <-> even_lasso s).
Proof.
  intro E. split; intros [k [Even [Inf [t Bound]]]]; exists k; split; [exact Even| |exact Even|].
  - split.
    + intro n. destruct (Inf (d+n)) as [j [J K]]. exists (j-d); split; [lia|].
      rewrite <- E. now replace (d+(j-d)) with j by lia.
    + exists t. intros j J. rewrite <- E. apply Bound; lia.
  - split.
    + intro n. destruct (Inf n) as [j [J K]]. exists (d+j); split; [lia|]. now rewrite E.
    + exists (d+t). intros j J. replace j with (d+(j-d)) by lia. rewrite E. apply Bound; lia.
Qed.

Lemma periodic_of_ports graphG (setup : comparison_setup graphG) (graph : comparison_graph setup) xs w :
  w <> [] -> periodic_stream (fun n => original_letter graph (prepend_ports xs (repeated_port w) n)).
Proof.
  intro NE. exists (length xs),(length w); split.
  - destruct w; cbn; [contradiction|lia].
  - intro n. replace (length xs+n+length w) with (length xs+(n+length w)) by lia.
    now rewrite !prepend_ports_tail,repeated_port_period by exact NE.
Qed.

Lemma profile_test_bounded G B s : legal_mark G s -> bounded_buchi (active_test G B s).
Proof.
  intros [_ Mark]. apply trace_buchi_bounded.
  intros i Slot. assert (M : In i (seq 0 (length (source_seq G s)))).
  { pose proof (@subset_filter _ _ (seq_NoDup _ _) Mark) as F.
    rewrite <- F in Slot. now apply filter_In in Slot. }
  apply in_seq in M as [_ M]. eapply Nat.lt_le_trans; [exact M|apply width_at].
Qed.

Lemma fixed_run b word n :
  monitor_run (fun _ q => q) (FixedMonitor b) word n = FixedMonitor b.
Proof. induction n; cbn [monitor_run]; auto. Qed.

Lemma fixed_even b word :
  even_lasso (fun n => colour (monitor_run (fun _ q => q) (FixedMonitor b) word n)) <-> b = true.
Proof.
  split.
  - intros [k [Even [Inf _]]]. destruct (Inf 0) as [j [_ E]].
    rewrite fixed_run in E. destruct b; [reflexivity|]. change (1 = k) in E; rewrite <- E in Even; discriminate.
  - intros ->. exists 0. split; [reflexivity|]; split.
    + intro i; exists i; split; [lia|now rewrite fixed_run].
    + exists 0; intros; lia.
Qed.

Lemma size_test_hit_is_unfolded_nu e i h :
  occurrence_event e i = Some (h,true) ->
  i = 0 /\ exists b, unfolded e = Some (FNu b) /\ formula_size (FNu b) = h.
Proof.
  destruct e as [gs r ds]; destruct i, r as [r|], gs as [|f gs]; cbn [occurrence_event label lhs];
    try discriminate; try (destruct r; try discriminate); destruct f; try discriminate.
  injection 1 as <-. split; [reflexivity|eexists; split; reflexivity].
Qed.

Lemma cutoff_member G e i h :
  In e G -> occurrence_event e i = Some (h,true) -> In h (cutoffs G).
Proof.
  intros E Hit. destruct (@size_test_hit_is_unfolded_nu e i h Hit) as [_ [b [U <-]]].
  unfold cutoffs,uniq_nat. apply nodup_In,in_flat_map. exists e. rewrite U. split; [exact E|now left].
Qed.

Section Interpretation.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).
Local Notation letter_at := (original_letter graph).
Local Notation edge_at := (original_edge graph).

Lemma no_thread_all_blocked run B s : (forall n, In (run n) (numbered_ports graph)) ->
  all_blocked G B = true -> trace_size_witness G (keys B) (slots s) (fun n => letter_at (run n)) -> False.
Proof.
  intros Edges Blocked [q [d [k [hit [_ [_ [_ [Step Live]]]]]]]].
  destruct (Live 0) as [j [_ Yes]]. destruct (Step j) as [ev [Link Obs]].
  rewrite Yes in Obs; apply observed_true_is_greatest in Obs as ->.
  pose proof (@original_edge_spec G C graph root Local Fresh _ (Edges (d+j))) as E.
  apply (@unblocked_original G C graph root Local Fresh B _ _ _ _ (Edges (d+j))) in Link as [Link Open].
  pose proof (link_event G _ _ _ _ E Link) as U. rewrite (@actual_equation _ _ E) in U.
  cbn [original_edge psource] in U.
  destruct (@size_test_hit_is_unfolded_nu _ _ _ (eq_sym U)) as [Zero [b [Nu _]]].
  destruct Open as [N|O]; [contradiction|].
  assert (M : In (FNu b) (binder_order G)).
  { apply binder_order_spec. exists (equation_at G (site_at graph (source (run (d+j))))); split; [|exact Nu].
    pose proof (Edges (d+j)) as E0; apply numbered_port_data in E0 as [S _].
    apply nth_In. exact (proj1 (@chart_at_legal G (negative_chart C) _
      (left_index_ok (@at_vertex_state G C graph root Local Fresh _ S)))). }
  apply forallb_forall with (x:=FNu b) in Blocked; [|exact M].
  unfold blocked in O. rewrite Nu,Blocked in O; discriminate.
Qed.

Lemma old_chart_run run : port_path (numbered_ports graph) 0 run ->
  let c := negative_chart C in
  forall n, state (chart_state c (neg_index (at_vertex graph (source (run n))))) =
    monitor_run (chart_transition c) (chart_seed c) (fun k => letter_at (run k)) n.
Proof.
  intros [Entry [Edges Join]] c n. induction n as [|n IH].
  - rewrite Entry,entry_at_zero. cbn [state_entry neg_index]. unfold chart_state.
    now rewrite (nth_error_nth _ _ _ (chart_entry c)).
  - rewrite <- Join. pose proof (Edges n) as E. apply numbered_port_data in E as [Src [P T]].
    pose proof (@indexed_step G C graph _ _ Src P) as [_ V]. rewrite <- T in V.
    rewrite V. cbn [advanced_state neg_index]. unfold advanced_left.
    pose proof (@at_vertex_state G C graph root Local Fresh _ Src) as D.
    destruct (@tag_ports G C _ _ D P) as [Live [_ At]].
    pose proof (proj2 (@chart_go_step G c _ (index (run n)) (left_index_ok D) Live At)) as Step.
    fold c. rewrite Step. cbn [step_decoration state monitor_run]. now rewrite IH.
Qed.

Lemma full_root_size_trace run :
  local_check G root = true -> cut_free_system G -> progressingb G root = true ->
  port_path (numbered_ports graph) 0 run ->
  site_at graph 0 = root -> eventually_periodic (fun n => edge_at (run n)) ->
  trace_size_witness G [] (slots (whole G root)) (fun n => letter_at (run n)).
Proof.
  intros L Cut Accept Port Root Periodic.
  pose proof (@original_port_path G C graph root Local Fresh 0 run Port) as Path.
  rewrite Root in Path. pose proof Path as [_ [Edges Join]].
  unfold progressingb in Accept. apply andb_true_iff in Accept as [_ Good].
  destruct (@accepted_periodic_threads (graph_edges G) root (length G) Good _
    Path Periodic) as [h [d [s [hit [Atomic Inf]]]]].
  assert (Link : forall n, exists ev, In (s n,s (S n),ev) (plinks (edge_at (run (d+n)))) /\
          observed h ev = Some (hit n)).
  { intro n; destruct (Atomic n) as (i&j&ev&E&I&J&H); cbn [origin dest cutoff Progress.hit] in *.
    subst i j. now exists ev. }
  assert (Init : s 0 < width_at_node G (psource (edge_at (run d)))).
  { destruct (Link 0) as [ev [E _]]. rewrite Nat.add_0_r in E.
    exact (@cutfree_link_source G root _ _ _ _ L Cut (Edges d) E). }
  destruct (@extend_prefix_slots G root (fun n => edge_at (run n)) d s L Cut Path Init)
    as [q [Tail [Before Start]]].
  assert (Has : In h (cutoffs G)).
  { destruct (Inf 0) as [n [_ Hit]]. destruct (Link n) as [ev [I H]].
    rewrite Hit in H; apply observed_true_is_greatest in H as ->.
    pose proof (link_event G _ _ _ _ (Edges (d+n)) I) as E.
    rewrite (@actual_equation _ _ (Edges (d+n))) in E. cbn [original_edge psource] in E.
    eapply cutoff_member; [|exact (eq_sym E)].
    pose proof Port as [_ [Ports _]]. specialize (Ports (d+n)). apply numbered_port_data in Ports as [S _].
    apply nth_In. exact (proj1 (@chart_at_legal G (negative_chart C) _
      (left_index_ok (@at_vertex_state G C graph root Local Fresh _ S)))). }
  apply In_nth_error in Has as [k K].
  assert (Bound : k < length (cutoffs G)) by (apply nth_error_Some; now rewrite K).
  assert (H : nth k (cutoffs G) 0 = h) by (apply (nth_error_nth _ _ _ K)).
  pose proof Port as [_ [Ports _]].
  exists q,d,k,hit. repeat split; auto.
  - unfold whole; cbn [slots]; apply in_seq. unfold width_at_node in Start. lia.
  - intros n N. destruct (Before n N) as [ev E]. exists ev.
    apply (@unblocked_original G C graph root Local Fresh [] _ _ _ _ (Ports n)).
    split; [exact E|right; unfold blocked; now destruct (unfolded _)].
  - intro n. destruct (Link n) as [ev [E T]]. exists ev; split; [|now rewrite H].
    apply (@unblocked_original G C graph root Local Fresh [] _ _ _ _ (Ports (d+n))).
    rewrite !Tail by lia. replace (d+n-d) with n by lia. replace (S (d+n)-d) with (S n) by lia.
    split; [exact E|right; unfold blocked; now destruct (unfolded _)].
Qed.

End Interpretation.

Print Assumptions full_root_size_trace.
Print Assumptions old_chart_run.
