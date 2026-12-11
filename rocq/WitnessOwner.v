(** Ownership of a traced occurrence in a comparison. The positive role
    records the colour and the profile to which that colour belongs. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles
  PersistenceCompiler WitnessFull WitnessProfiles WitnessCharts WitnessTags WitnessDecoration
  WitnessCompareGraph WitnessArena WitnessLassoPath WitnessTrack WitnessHistory WitnessThreadPath WitnessLocalRules WitnessComparison WitnessRaw Transfer.
Import ListNotations.
Set Implicit Arguments.

Section Owner.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C)
  (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).
Local Notation V := (at_vertex graph).
Local Notation old := (before_mask C).

Lemma owner_of_marked v i : vertex_exists graph v -> In i (slots (left_mark C (V v))) ->
  exists c, colour_at (colours (V v)) i = Some c.
Proof.
  intros B M. pose proof (@at_vertex_state G C graph root Local Fresh v B) as S.
  rewrite <- (all_marked S) in M. apply marked_slots_spec in M as [_ H]; exact H.
Qed.

Lemma role_of_owner v i c : vertex_exists graph v -> colour_at (colours (V v)) i = Some c ->
  let r := positive_key graph v c in
  r <> 0 /\ role_present graph v r = true /\ fst (@role_pair G C r) = c.
Proof.
  intros B Own r. pose proof (@at_vertex_state G C graph root Local Fresh v B) as S.
  assert (A : owns_colour (V v) c).
  { apply used_in_slot. exists i; split; [exact (@colour_slot_bound _ _ _ Own)|exact Own]. }
  assert (Names : In c (positive_names G (V v))).
  { apply positive_names_spec. exact (conj (live_role_pool (@tracker_correct G C _ S _ A)) A). }
  destruct (@positive_key_reads G C graph root Local Fresh v c B Names) as [Nonzero At]. fold r in Nonzero,At.
  split; [exact Nonzero|]. split.
  - apply (@present_positive G C graph v r Nonzero). split; [exact B|].
    exists c,(track_origin (V v) c); auto.
  - unfold role_pair. now rewrite (nth_error_nth _ _ _ At).
Qed.

Lemma owner_mark v i c : vertex_exists graph v -> colour_at (colours (V v)) i = Some c ->
  In i (slots (chart_mark (@canonical_chart G C (positive_key graph v c))
                          (canonical_index graph v (positive_key graph v c)))).
Proof.
  intros B Own. destruct (@role_of_owner v i c B Own) as [N [R Pair]].
  rewrite (@positive_mark_matches G C graph root Local Fresh v _ N R),Pair. cbn [slots].
  apply owned_slots_spec. exact (conj (@colour_slot_bound _ _ _ Own) Own).
Qed.

Lemma all_left_marks run s :
  port_path (numbered_ports graph) 0 run ->
  In (s 0) (slots (entry_mark C)) ->
  (forall n, exists ev, In (s n,s (S n),ev) (unblocked_links G (keys old) (original_letter graph (run n)))) ->
  forall n, In (s n) (slots (left_mark C (V (source (run n))))).
Proof.
  intros [Entry [Edges Join]] Start Links n. induction n as [|n IH].
  - rewrite Entry,entry_at_zero. unfold left_mark,state_entry; cbn [neg_index].
    now rewrite chart_entry_mark,negative_entry.
  - rewrite <- Join. pose proof (Edges n) as E. apply numbered_port_data in E as [Src [P To]].
    pose proof (@indexed_step G C graph _ _ Src P) as [_ Move]. rewrite <- To in Move.
    pose proof (@left_moves G C _ _ (@at_vertex_state G C graph root Local Fresh _ Src) P) as [_ Next].
    rewrite Move,Next. unfold propagate; cbn [slots].
    destruct (Links n) as [ev Link]. apply in_flat_map.
    exists (s n,s (S n),ev); split; [exact Link|].
    cbn. now rewrite (proj2 (has_nat_member _ _) IH); left.
Qed.

Lemma edge_slot_data e i j ev :
  In e (numbered_ports graph) ->
  In (i,j,ev) (plinks (original_edge graph e)) ->
  cyclic_parent (node_of G (left_mark C (V (source e)))) (index e) j = Some i /\
  j < next_width G (left_mark C (V (source e))) (index e).
Proof.
  intros E L. unfold original_edge in L; cbn [plinks] in L.
  apply port_links_spec in L as [B [P _]]. split; [exact P|].
  change (j < width_at_node G (follow_port G (original_letter graph e))). rewrite <- (@original_follows G C graph root Local Fresh e E).
  exact B.
Qed.

Lemma owned_old_open e i j ev c :
  In e (numbered_ports graph) ->
  In (i,j,ev) (unblocked_links G (keys old) (original_letter graph e)) ->
  old_stop G old (left_mark C (V (source e))) i c = false.
Proof.
  intros E L. apply (@unblocked_original G C graph root Local Fresh old e i j ev E) in L as [_ O].
  unfold old_stop,node_of. fold (site_at graph (source e)).
  destruct O as [I|N]; [rewrite (proj2 (Nat.eqb_neq _ _) I),andb_false_r|rewrite N]; reflexivity.
Qed.

Lemma role_policy e i j ev c :
  In e (numbered_ports graph) ->
  In (i,j,ev) (unblocked_links G (keys old) (original_letter graph e)) ->
  colour_at (colours (V (source e))) i = Some c ->
  switches_at C (V (source e)) i c = false ->
  In (i,j,ev) (unblocked_links G
    (keys (chart_mask (@canonical_chart G C (positive_key graph (source e) c)))) (original_letter graph e)).
Proof.
  intros E L Own Keep. pose proof E as Src. apply numbered_port_data in Src as [B _].
  pose proof (@at_vertex_state G C graph root Local Fresh _ B) as S.
  assert (A : owns_colour (V (source e)) c).
  { apply used_in_slot; exists i; split; [exact (@colour_slot_bound _ _ _ Own)|exact Own]. }
  pose proof (@tracker_correct G C _ S _ A) as T.
  assert (Names : In c (positive_names G (V (source e)))).
  { apply positive_names_spec. exact (conj (live_role_pool T) A). }
  destruct (@positive_key_reads G C graph root Local Fresh _ c B Names) as [N At].
  assert (Pair : @role_pair G C (positive_key graph (source e) c) = (c,track_origin (V (source e)) c))
    by (apply (nth_error_nth _ _ _ At)).
  unfold canonical_chart. rewrite (proj2 (Nat.eqb_neq _ _) N),Pair; cbn [snd].
  change (In (i,j,ev) (unblocked_links G (keys (chart_mask (right_chart C (V (source e)) c))) (original_letter graph e))).
  eapply (@unblocked_original G C graph root Local Fresh); [exact E|].
  apply (@unblocked_original G C graph root Local Fresh old e i j ev E) in L as [L O].
  split; [exact L|]. unfold switches_at,new_stop,node_of in Keep.
  rewrite (@right_policy G C _ _ T).
  destruct (Nat.eq_dec i 0) as [->|D]; [right|now left].
  rewrite Nat.eqb_refl,andb_true_r in Keep. exact Keep.
Qed.

Lemma staying_role e i j ev c :
  In e (numbered_ports graph) ->
  In (i,j,ev) (unblocked_links G (keys old) (original_letter graph e)) ->
  colour_at (colours (V (source e))) i = Some c ->
  switches_at C (V (source e)) i c = false ->
  colour_at (colours (V (target e))) j = Some c /\
  positive_key graph (target e) c = positive_key graph (source e) c /\
  follows_old C (V (target e)) c = follows_old C (V (source e)) c /\
  role_continue graph (positive_key graph (source e) c) e = true.
Proof.
  intros E L Own Keep.
  pose proof (@unblocked_original G C graph root Local Fresh old e i j ev E) as U.
  destruct (proj1 U L) as [Link _].
  destruct (@edge_slot_data e i j ev E Link) as [Par Width].
  apply numbered_port_data in E as [B [P To]].
  pose proof (@indexed_step G C graph _ _ B P) as [Next Move]. rewrite <- To in Next,Move.
  destruct (@continued_track G C root Local Fresh _ _ i j c
    (@at_vertex_state G C graph root Local Fresh _ B) P Par Width Own Keep) as [Child [No Same]].
  rewrite <- Move in Child,Same. split; [exact Child|].
  assert (R : positive_key graph (target e) c = positive_key graph (source e) c).
  { unfold positive_key. now rewrite Same. }
  split; [exact R|]. split; [unfold follows_old; now rewrite Same|].
  destruct (@role_of_owner _ _ _ Next Child) as [_ [Here Pair]].
  rewrite <- R. unfold role_continue. rewrite Here.
  destruct (@role_of_owner _ _ _ Next Child) as [N _].
  rewrite (proj2 (Nat.eqb_neq _ _) N),Pair; cbn [andb].
  apply negb_true_iff. unfold born_colour.
  destruct (snd (steps_tags C (V (source e)) (index e))) as [k|] eqn:T; [|reflexivity].
  apply Nat.eqb_neq. congruence.
Qed.

Lemma newborn_role e i j ev c :
  In e (numbered_ports graph) ->
  In (i,j,ev) (unblocked_links G (keys old) (original_letter graph e)) ->
  colour_at (colours (V (source e))) i = Some c ->
  switches_at C (V (source e)) i c = true ->
  exists nc, colour_at (colours (V (target e))) j = Some nc /\
    follows_old C (V (target e)) nc = is_greatest (introduced C) /\
    canonical_index graph (target e) (positive_key graph (target e) nc) = 0.
Proof.
  intros E L Own Switch.
  pose proof (@owned_old_open e i j ev c E L) as Open.
  apply (@unblocked_original G C graph root Local Fresh old e i j ev E) in L as [Link _].
  destruct (@edge_slot_data e i j ev E Link) as [Par Width].
  pose proof E as Ed. apply numbered_port_data in Ed as [B [P To]].
  pose proof (@indexed_step G C graph _ _ B P) as [Next Move]. rewrite <- To in Next,Move.
  destruct (@switched_track G C root Local Fresh _ _ i j c
    (@at_vertex_state G C graph root Local Fresh _ B) P Par Width Own Open Switch)
    as [nc [Born [Child [Origin Policy]]]].
  rewrite <- Move in Child,Policy. exists nc. repeat split; auto.
  destruct (@role_of_owner _ _ _ Next Child) as [N [R Pair]].
  apply (@declined_is_entry G C graph root Local Fresh e _ N E R).
  unfold role_continue. rewrite R,(proj2 (Nat.eqb_neq _ _) N),Pair.
  cbn [andb]. unfold born_colour. now rewrite Born,Nat.eqb_refl.
Qed.

End Owner.

Print Assumptions staying_role.
Print Assumptions newborn_role.
