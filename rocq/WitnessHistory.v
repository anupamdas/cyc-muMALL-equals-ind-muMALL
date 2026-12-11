(** A live positive role has a finite history from its chart entry.
    Its chart is preserved along every continuing port. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles CompileEquations
  PersistenceCompiler WitnessFinite WitnessProfiles WitnessCharts WitnessTags WitnessCompareGraph
  WitnessArena WitnessRouting WitnessComparison WitnessLassoPath WitnessMonitor WitnessTrack.
Import ListNotations.
Set Implicit Arguments.

Section History.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Lemma all_entry_tracks r : track_at (state_entry C) r = (0,0).
Proof.
  unfold track_at,state_entry; cbn [tracks]. unfold track_table.
  induction (positive_names G (Tagged 0 (tags_from G (entry_mark C)) [])) as [|x xs IH];
    cbn [map get]; [reflexivity|now destruct (r =? x)].
Qed.

Lemma initial_chart_index r : canonical_index graph 0 r = 0.
Proof.
  unfold canonical_index. rewrite entry_at_zero.
  destruct (r =? 0); [reflexivity|]. unfold track_index. now rewrite all_entry_tracks.
Qed.

Lemma declined_is_entry e r : r <> 0 -> In e (numbered_ports graph) ->
  role_present graph (target e) r = true -> role_continue graph r e = false ->
  canonical_index graph (target e) r = 0.
Proof.
  intros Pos E Seen FreshRole. apply numbered_port_data in E as [V [P T]].
  pose proof (@indexed_step G C graph _ _ V P) as [_ Move]. rewrite <- T in Move.
  pose proof (@at_vertex_state G C graph root Local Fresh _ V) as SourceRole.
  assert (K : exists c t, nth_error (@role_pairs G C) r = Some (c,t) /\
    In c (positive_names G (at_vertex graph (target e)))).
  { apply (@present_positive G C graph _ r Pos) in Seen as [_ [c [t [At [I _]]]]]. eauto. }
  destruct K as (c&t&At&Member).
  assert (Pair : @role_pair G C r = (c,t)) by (apply (nth_error_nth _ _ _ At)).
  unfold role_continue in FreshRole. rewrite Seen,(proj2 (Nat.eqb_neq _ _) Pos),Pair in FreshRole.
  cbn [andb fst] in FreshRole. apply negb_false_iff in FreshRole.
  assert (Birth : snd (steps_tags C (at_vertex graph (source e)) (index e)) = Some c).
  { unfold born_colour in FreshRole.
    destruct (snd (steps_tags C (at_vertex graph (source e)) (index e))); [|discriminate].
    apply Nat.eqb_eq in FreshRole as ->; reflexivity. }
  apply positive_names_spec in Member as [Pool Own].
  unfold canonical_index. rewrite (proj2 (Nat.eqb_neq _ _) Pos),Pair,Move. cbn [fst].
  unfold track_index. rewrite (@next_track_reads G C _ _ c Pool ltac:(now rewrite <- Move)).
  unfold next_track,born_colour. now rewrite Birth,Nat.eqb_refl.
Qed.

Lemma positive_continues_chart e r : r <> 0 -> In e (numbered_ports graph) ->
  role_continue graph r e = true ->
  let c := @canonical_chart G C r in
  let j := canonical_index graph (source e) r in
  let k := canonical_index graph (target e) r in
  chart_state c k =
  step_decoration G (chart_mask c) (chart_transition c) (chart_state c j) (index e).
Proof.
  intros Pos E Live c j k.
  pose proof (@role_continue_source G C graph root Local Fresh _ _ E Live) as Src.
  apply numbered_port_data in E as [V [Port Target]].
  assert (PortName : edge_for graph (source e) (index e) = e).
  { destruct e as [x p y]; unfold edge_for; cbn [source index target] in *; now rewrite Target. }
  pose proof (@continuing_row G C graph root Local Fresh (source e) r (index e) Src Port) as [_ Step].
  rewrite PortName in Step. specialize (Step Live). fold c j in Step. rewrite <- Target in Step. fold k in Step.
  rewrite Step.
  assert (Valid : chart_valid c j) by exact (@canonical_valid G C graph root Local Fresh _ _ Src).
  assert (Nonempty : nonempty (chart_mark c j) = true).
  { apply (@present_positive G C graph _ _ Pos) in Src as [_ [q [t [At [P O]]]]].
    assert (Pair : @role_pair G C r = (q,t)) by (apply (nth_error_nth _ _ _ At)).
    apply positive_names_spec in P as [_ Active].
    pose proof (@at_vertex_state G C graph root Local Fresh _ V) as State.
    pose proof (@tracker_correct G C _ State _ Active) as T.
    unfold c,j,canonical_chart,canonical_index. rewrite (proj2 (Nat.eqb_neq _ _) Pos),Pair; cbn [fst snd].
    rewrite <- O. now apply right_is_live. }
  assert (Allowed : In (index e) (ports_at G (chart_mark c j))).
  { apply (@present_positive G C graph _ _ Pos) in Src as [_ [q [t [At [P O]]]]].
    assert (Pair : @role_pair G C r = (q,t)) by (apply (nth_error_nth _ _ _ At)).
    apply positive_names_spec in P as [_ Active].
    pose proof (@at_vertex_state G C graph root Local Fresh _ V) as State.
    pose proof (@tracker_correct G C _ State _ Active) as T.
    unfold c,j,canonical_chart,canonical_index. rewrite (proj2 (Nat.eqb_neq _ _) Pos),Pair; cbn [fst snd].
    rewrite <- O. change (In (index e) (ports_at G (right_mark C (at_vertex graph (source e)) q))).
    unfold ports_at. rewrite (live_mark T); cbn [site].
    exact (proj2 (proj2 (@tag_ports G C _ _ State Port))). }
  exact (proj2 (@chart_go_step G c j (index e) Valid Nonempty Allowed)).
Qed.

Definition visited (run : nat -> port) n := source (run n).
Definition since_entry run r t n :=
  t <= n /\
  canonical_index graph (visited run t) r = 0 /\
  (forall k, t <= k <= n -> role_present graph (visited run k) r = true) /\
  (forall k, t <= k < n -> role_continue graph r (run k) = true).

Theorem positive_history run : port_path (numbered_ports graph) 0 run ->
  forall n r, r <> 0 -> role_present graph (visited run n) r = true ->
  exists t, since_entry run r t n.
Proof.
  intros [Initial [Edges Join]] n. induction n as [|n IH]; intros r Pos R.
  - exists 0. unfold since_entry,visited. split; [lia|]. split.
    + rewrite Initial; apply initial_chart_index.
    + split.
      * intros k Bounds; replace k with 0 by lia; exact R.
      * intros k Bounds; lia.
  - change (role_present graph (source (run (S n))) r = true) in R.
    rewrite <- (Join n) in R.
    destruct (role_continue graph r (run n)) eqn:K.
    + pose proof (@role_continue_source G C graph root Local Fresh (run n) r (Edges n) K) as SourceRole.
      destruct (IH r Pos SourceRole) as [t [T [At [All More]]]].
      exists t. unfold since_entry. split; [lia|]. split; [exact At|]. split.
      * intros k B. destruct (Nat.eq_dec k (S n)) as [->|E].
        -- unfold visited. now rewrite <- Join.
        -- apply All; lia.
      * intros k B. destruct (Nat.eq_dec k n) as [->|E]; [exact K|apply More; lia].
    + exists (S n). unfold since_entry. split; [lia|]. split.
      * unfold visited. rewrite <- Join.
        exact (@declined_is_entry (run n) r Pos (Edges n) R K).
      * split.
        -- intros k B. replace k with (S n) by lia. unfold visited; now rewrite <- Join.
        -- intros k B; lia.
Qed.

Lemma positive_mark_matches v r : r <> 0 -> role_present graph v r = true ->
  chart_mark (@canonical_chart G C r) (canonical_index graph v r) =
  Marked (site_at graph v) (owned_slots (colours (at_vertex graph v)) (fst (@role_pair G C r))).
Proof.
  intros Pos P. apply (@present_positive G C graph v r Pos) in P as [V [q [t [At [Member Origin]]]]].
  assert (Pair : @role_pair G C r = (q,t)) by (apply (nth_error_nth _ _ _ At)).
  apply positive_names_spec in Member as [_ Active].
  pose proof (@tracker_correct G C _ (@at_vertex_state G C graph root Local Fresh _ V) _ Active) as T.
  unfold canonical_chart,canonical_index. rewrite (proj2 (Nat.eqb_neq _ _) Pos),Pair; cbn [fst snd].
  now rewrite <- Origin; exact (live_mark T).
Qed.

Theorem positive_chart_run run r t : r <> 0 -> port_path (numbered_ports graph) 0 run ->
  canonical_index graph (visited run t) r = 0 ->
  (forall k, t <= k -> role_continue graph r (run k) = true) ->
  let c := @canonical_chart G C r in
  forall n,
    state (chart_state c (canonical_index graph (visited run (t+n)) r)) =
    monitor_run (chart_transition c) (chart_seed c) (fun k => original_letter graph (run (t+k))) n.
Proof.
  intros Pos [_ [Edges Join]] Entry Continue c n. induction n as [|n IH].
  - rewrite Nat.add_0_r,Entry. unfold chart_state. now rewrite (nth_error_nth _ _ _ (chart_entry c)).
  - replace (t+S n) with (S (t+n)) by lia. unfold visited in *. rewrite <- Join.
    pose proof (@positive_continues_chart (run (t+n)) r Pos (Edges _) (Continue (t+n) ltac:(lia))) as S0.
    fold c in S0. rewrite S0. cbn [step_decoration state monitor_run]. rewrite IH.
    pose proof (@role_continue_source G C graph root Local Fresh _ _ (Edges (t+n))
      (Continue (t+n) ltac:(lia))) as R.
    pose proof (@positive_mark_matches (source (run (t+n))) r Pos R) as E.
    fold c in E. unfold chart_mark in E.
    rewrite E. reflexivity.
Qed.

End History.

Print Assumptions positive_history.
Print Assumptions positive_chart_run.