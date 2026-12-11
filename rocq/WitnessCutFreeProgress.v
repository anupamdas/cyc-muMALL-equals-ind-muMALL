(** The concrete comparison graphs have persistent roles on all their
    returning walks. This uses the monitor's correctness on lassos. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodWords ParityMonitor MarkedProfiles
  MaskingSchedule ProofBuildCorrect SimulationAssembly DirectedConversion CutResource Transfer PersistenceCompiler WitnessCharts WitnessCompareGraph WitnessArena
  WitnessCompareFinite WitnessRaw WitnessLassoPath WitnessMonitor WitnessBuchi WitnessThreadPath
  WitnessTraceAcceptance WitnessLiveRun WitnessSettling WitnessCycleSign WitnessPriority
  WitnessThreads WitnessHistory WitnessProfiles WitnessSimulation WitnessFull WitnessComparison WitnessTranslation.
Import ListNotations.
Set Implicit Arguments.

Lemma shift_size_witness G (old new : list formula) initial word q cutoff k hits birth :
  k < length (cutoffs G) ->
  In (q birth) initial ->
  (forall n, exists ev, In (q n,q (S n),ev) (unblocked_links G old (word n))) ->
  (forall n, exists ev,
    In (q (cutoff+n),q (S (cutoff+n)),ev) (unblocked_links G old (word (cutoff+n))) /\
    observed (nth k (cutoffs G) 0) ev = Some (hits n)) ->
  (forall i, exists j, i <= j /\ hits j = true) ->
  (forall n ev, birth <= n -> In (q n,q (S n),ev) (unblocked_links G old (word n)) ->
     In (q n,q (S n),ev) (unblocked_links G new (word n))) ->
  trace_size_witness G new initial (fun n => word (birth+n)).
Proof.
  intros K At Links Obs Inf Keep.
  set (start := cutoff-birth).
  set (skip := birth+start-cutoff).
  exists (fun n => q (birth+n)),start,k,(fun n => hits (skip+n)). repeat split; auto.
  - now rewrite Nat.add_0_r.
  - intros n _. destruct (Links (birth+n)) as [ev E]. exists ev.
    rewrite Nat.add_succ_r. apply Keep; [lia|exact E].
  - intro n. destruct (Obs (skip+n)) as [ev [E H]]. exists ev; split; [|exact H].
    unfold skip,start in E |- *.
    replace (cutoff+(birth+(cutoff-birth)-cutoff+n)) with (birth+(cutoff-birth+n)) in E by lia.
    rewrite !Nat.add_succ_r. apply Keep; [lia|exact E].
  - intro n. destruct (Inf (skip+n)) as [j [J Hit]]. exists (j-skip); split; [lia|].
    now replace (skip+(j-skip)) with j by lia.
Qed.

Lemma chart_start_legal G (c : profile_chart G) : legal_mark G (chart_start c).
Proof. rewrite <- chart_entry_mark; apply chart_at_legal,chart_entry_valid. Qed.

Section ComparisonProgress.
Context (Correct : lasso_correctness) {G : system} (root : nat) (Local : local_check G root = true)
  (Fin : monitor_finiteness) (Cut : cut_free_system G) (Accept : progressingb G root = true)
  (B : masking) (a P : formula) (s : marked) (M : legal_mark G s)
  (Fresh : ~ In a (keys B)).
Local Definition C := @make_setup G root B a P s Local Fin M.
Context (graph : comparison_graph C).
Local Notation word_at := (original_letter graph).

Lemma positive_test_fields t :
  let c := positive_chart C t in
  chart_seed c = profile_seed G root (chart_mask c) (chart_start c) /\
  chart_transition c = profile_advance G root (chart_mask c) (chart_start c).
Proof.
  intros c. unfold c,C,make_setup; cbn [positive_chart].
  destruct t as [|i]; [split; reflexivity|].
  cbn [make_origin_chart]. destruct (in_dec Nat.eq_dec i (body_sites G a)); split; reflexivity.
Qed.

Lemma canonical_test_fields r : r <> 0 ->
  let c := @canonical_chart G C r in
  chart_seed c = profile_seed G root (chart_mask c) (chart_start c) /\
  chart_transition c = profile_advance G root (chart_mask c) (chart_start c).
Proof.
  intros N c. unfold c,canonical_chart. rewrite (proj2 (Nat.eqb_neq _ _) N). apply positive_test_fields.
Qed.

Lemma comparison_at_entry : site_at graph 0 = site s.
Proof.
  unfold site_at. rewrite entry_at_zero. unfold left_mark,state_entry; cbn [neg_index].
  now rewrite chart_entry_mark,negative_entry.
Qed.

Lemma old_even_trace run :
  port_path (numbered_ports graph) 0 run ->
  periodic_stream (fun n => word_at (run n)) ->
  eventually_periodic (fun n => original_edge graph (run n)) ->
  even_lasso (fun n => old_colour graph (source (run n))) ->
  trace_size_witness G (keys B) (slots s) (fun n => word_at (run n)).
Proof.
  intros Path Periodic PEdge Even.
  assert (Test : even_lasso (fun n => colour (monitor_run (profile_advance G root B s)
      (profile_seed G root B s) (fun k => word_at (run k)) n))).
  { assert (Same : forall n, old_colour graph (source (run (0+n))) =
        colour (monitor_run (profile_advance G root B s) (profile_seed G root B s)
          (fun k => word_at (run k)) n)).
    { intro n; cbn [Nat.add]. unfold old_colour,chart_colour.
      exact (f_equal colour (@old_chart_run G C graph root Local Fresh run Path n)). }
    exact (proj1 (@shifted_even _ _ 0 Same) Even). }
  unfold profile_advance,profile_seed in Test.
  destruct (test_mode G root B s) as [mode|] eqn:E.
  - apply fixed_even in Test as ->.
    assert (Full : B = [] /\ s = whole G root).
    { unfold test_mode in E. destruct (all_blocked G B); [discriminate|].
      destruct B as [|b BS]; [|discriminate].
      destruct (marked_dec s (whole G root)); [auto|discriminate]. }
    destruct Full as [Empty Whole].
    assert (Root : site_at graph 0 = root) by (rewrite comparison_at_entry,Whole; reflexivity).
    pose proof (@full_root_size_trace G C graph root Local Fresh run Local Cut Accept Path Root PEdge) as Tr.
    now rewrite Empty,Whole.
  - apply trace_run_decodes.
    apply (proj2 (@periodic_monitor_correct Correct (active_test G B s) _ (@profile_test_bounded G B s M) Periodic)).
    exact Test.
Qed.

Lemma chart_has_even run r t :
  r <> 0 ->
  port_path (numbered_ports graph) 0 run ->
  periodic_stream (fun n => word_at (run n)) ->
  canonical_index graph (source (run t)) r = 0 ->
  (forall n, t <= n -> role_continue graph r (run n) = true) ->
  let c := @canonical_chart G C r in
  trace_size_witness G (keys (chart_mask c)) (slots (chart_start c)) (fun n => word_at (run (t+n))) ->
  even_lasso (fun n => priority (comparison_arena graph) (source (run n)) r).
Proof.
  intros Pos Path Periodic Start Keep c Trace.
  pose proof (@canonical_test_fields r Pos) as [Seed Step]. fold c in Seed,Step.
  set (word := fun n => word_at (run (t+n))).
  assert (E : even_lasso (fun n => colour (monitor_run (chart_transition c) (chart_seed c) word n))).
  { rewrite Seed,Step. unfold profile_seed,profile_advance.
    destruct (test_mode G root (chart_mask c) (chart_start c)) as [mode|] eqn:T.
    - apply fixed_even. destruct mode; [reflexivity|exfalso].
      assert (Blocked : all_blocked G (chart_mask c) = true).
      { unfold test_mode in T. destruct (all_blocked G (chart_mask c)); [reflexivity|].
        destruct (chart_mask c); [|discriminate]. destruct (marked_dec _ _); discriminate. }
      eapply (@no_thread_all_blocked G C graph root Local Fresh); [|exact Blocked|exact Trace].
      intro n; exact (proj1 (proj2 Path) (t+n)).
    - apply (proj1 (@periodic_monitor_correct Correct _ word
        (@profile_test_bounded G (chart_mask c) (chart_start c) (chart_start_legal c)) (@periodic_suffix _ _ t Periodic))).
      now apply trace_run_encodes. }
  assert (Same : forall n, priority (comparison_arena graph) (source (run (t+n))) r =
    colour (monitor_run (chart_transition c) (chart_seed c) word n)).
  { intro n. unfold comparison_arena; cbn [priority]. unfold unrefined_priority.
    rewrite (proj2 (Nat.eqb_neq _ _) Pos). unfold chart_colour. fold c.
    exact (f_equal colour (@positive_chart_run G C graph root Local Fresh run r t Pos Path Start Keep n)). }
  exact (proj2 (@shifted_even _ _ t Same) E).
Qed.

Theorem comparison_closed_roles rest :
  mask_schedule G (a::rest) B -> closed_walk_roles (comparison_arena graph).
Proof.
  intros Schedule v w Walk NE. cbn [comparison_arena ports] in Walk.
  destruct (@negative_or_old_even G C graph v w Walk NE) as [Winner|Old]; [exact Winner|].
  assert (V : vertex_exists graph v).
  { destruct w as [|e w]; [contradiction|].
    pose proof (@walk_nth_port _ _ _ _ Walk 0 e eq_refl) as [E [S _]].
    apply numbered_port_data in E as [Z _]. now rewrite (S eq_refl) in Z. }
  destruct (@comparison_lasso_path G C graph root Local Fresh v w V Walk NE) as [xs [Prefix [_ PEdge]]].
  set (run := prepend_ports xs (repeated_port w)).
  assert (Path : port_path (numbered_ports graph) 0 run).
  { apply (@port_path_prepend _ _ _ _ _ Prefix). exact (@repeated_port_path _ _ _ Walk NE). }
  assert (Periodic : periodic_stream (fun n => word_at (run n))) by now apply periodic_of_ports.
  assert (EvenOld : even_lasso (fun n => old_colour graph (source (run n)))).
  { apply (proj2 (@shifted_even _ _ (length xs)
      (fun n => f_equal (fun e => old_colour graph (source e)) (prepend_ports_tail xs (repeated_port w) n)))).
    exact Old. }
  destruct (@old_even_trace run Path Periodic PEdge EvenOld) as [q [d [k [hit [Start [K [Before [After Inf]]]]]]]].
  assert (Links : forall n, exists ev,
    In (q n,q (S n),ev) (unblocked_links G (keys B) (word_at (run n)))).
  { intro n. destruct (Nat.lt_ge_cases n d) as [N|N]; [exact (Before n N)|].
    destruct (After (n-d)) as [ev [L _]]. replace (d+(n-d)) with n in L by lia. now exists ev. }
  set (owners := @occurrence_owners G C graph root Local Fresh run Path q Start Links).
  apply (@settling_yields (is_greatest a) owners _ (walk_winner_dec (comparison_arena graph) w)).
  - intro Least. exists d. exact (@least_switches_stop G C graph root Local Fresh run Path q Start Links rest d k hit
      Schedule After Inf Least).
  - intros birth [Entry Continue]. unfold owners in Entry,Continue. cbn [occurrence_owners owner_birth owner_role owner_switch owner_continues] in Entry,Continue.
    set (r := @live_role G C graph run q birth).
    fold r in Entry,Continue.
    destruct (@live_role_exact G C graph root Local Fresh run Path q Start Links birth) as [Pos Present].
    fold r in Pos,Present. set (c := @canonical_chart G C r).
    assert (Open : forall n, birth <= n -> role_continue graph r (run n) = true).
    { intros n N. exact (proj2 (proj2 (Continue n N))). }
    assert (InStart : In (q birth) (slots (chart_start c))).
    { pose proof (@live_mark_exact G C graph root Local Fresh run Path q Start Links birth) as I.
      change (canonical_index graph (source (run birth)) r = 0) in Entry.
      change (In (q birth) (slots (chart_mark c (canonical_index graph (source (run birth)) r)))) in I.
      now rewrite Entry,chart_entry_mark in I. }
    assert (Trace : trace_size_witness G (keys (chart_mask c)) (slots (chart_start c)) (fun n => word_at (run (birth+n)))).
    { eapply (@shift_size_witness G (keys B) _ _ (fun n => word_at (run n)) q d k hit birth); eauto.
      intros n ev N L. destruct (Continue n N) as [R [Stay _]]. unfold c; rewrite <- R.
      exact (@live_safe_link G C graph root Local Fresh run Path q Start Links n ev L Stay). }
    pose proof (@chart_has_even run r birth Pos Path Periodic Entry Open Trace) as WinEven.
    apply (@winner_from_tail (comparison_arena graph) w r birth NE).
    + exact (proj1 (@present_index G C graph (source (run birth)) r Present)).
    + intros n N.
      pose proof (Open (length xs+n) ltac:(lia)) as ContinueEdge.
      pose proof (@role_continue_source G C graph root Local Fresh _ _
        (proj1 (proj2 Path) (length xs+n)) ContinueEdge) as SourceRole.
      unfold run in ContinueEdge,SourceRole. rewrite prepend_ports_tail in ContinueEdge,SourceRole.
      exact (conj SourceRole ContinueEdge).
    + apply (proj1 (@shifted_even
         (fun n => priority (comparison_arena graph) (source (run n)) r)
         (fun n => priority (comparison_arena graph) (source (repeated_port w n)) r)
         (length xs) (fun n => f_equal (fun e => priority (comparison_arena graph) (source e) r)
           (prepend_ports_tail xs (repeated_port w) n)))).
      exact WinEven.
Qed.

End ComparisonProgress.

Theorem monitor_supplies_persistence (Correct : lasso_correctness) (Fin : monitor_finiteness) :
  progressing_comparisons Fin.
Proof.
  intros G root Accept Cut Binder B a rest P s M Schedule Closed Scoped Live. cbv zeta.
  set (Local := @accepted_local G root Accept).
  set (Fresh := proj1 (proj2 (schedule_lookup Schedule))).
  set (C := @make_setup G root B a P s Local Fin M).
  set (graph := @make_comparison_graph G C root Local Fresh).
  change (finite_persistence (strict_arena graph)).
  apply persistence_from_closed_walks,refined_walk_roles_on_ports.
  - intros e E. cbn [comparison_arena ports] in E. now apply numbered_port_data in E as [V _].
  - intros e r InPort E. cbn [comparison_arena continues present] in *.
    exact (@role_continue_source G C graph root Local Fresh _ _ InPort E).
  - exact (@comparison_closed_roles Correct G root Local Fin Cut Accept B a P s M Fresh graph rest Schedule).
Qed.

Definition translate_cutfree_with_monitor (Fin : monitor_finiteness) (Correct : lasso_correctness) G root
    (Accept : progressingb G root = true) (Cut : cut_free_system G) :
    {t : tree | certifies (endsequent G root) t} :=
  @translate_cutfree Fin (@monitor_supplies_persistence Correct Fin) G root Accept Cut.

Print Assumptions monitor_supplies_persistence.
Print Assumptions translate_cutfree_with_monitor.

(** A checked OCaml entry point. The successful result carries its proof
    certificate in Rocq and the input checks survive extraction. *)
Definition convert_cutfree_checked (Fin : monitor_finiteness) (Correct : lasso_correctness) G root :
    option {t : tree | certifies (endsequent G root) t}.
Proof.
  destruct (progressingb G root) eqn:Accept; [|exact None].
  destruct (cut_formulas G) eqn:NoCut; [|exact None].
  exact (Some (@translate_cutfree_with_monitor Fin Correct G root Accept (@no_cut_labels G NoCut))).
Defined.

Definition translate_normalizing_with_monitor (Fin : monitor_finiteness) (Correct : lasso_correctness)
    (Normalize : cut_resource_preserves) G root (Accept : progressingb G root = true) :
    {t : tree | certifies (endsequent G root) t} :=
  @translate_with_normalization Fin (@monitor_supplies_persistence Correct Fin) Normalize G root Accept.

Print Assumptions convert_cutfree_checked.
Print Assumptions translate_normalizing_with_monitor.
