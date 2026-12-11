(** A returning walk whose old monitor rejects already has the
    persistent negative role. For the other case return the even test
    on the old monitor's periodic run. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Progress MarkedProfiles ParityMonitor PersistenceCompiler
  WitnessThreads WitnessPriority WitnessCompareGraph WitnessCharts WitnessArena WitnessLassoPath.
Import ListNotations.
Set Implicit Arguments.

Definition closed_walk_winner a w :=
  exists z r, (exists e, In e w /\ source e = z) /\
    In r (roles a) /\ present a z r = true /\ Nat.even (priority a z r) = true /\
    (forall e, In e w -> continues a r e = true) /\
    (forall e, In e w -> priority a z r <= priority a (source e) r).

Section Case.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).

Definition old_colour v := chart_colour (negative_chart C) (neg_index (at_vertex graph v)).

Lemma negative_on_loop v w :
  walk (numbered_ports graph) v w v -> w <> [] ->
  forall e, In e w -> role_present graph (source e) 0 = true /\ role_continue graph 0 e = true.
Proof.
  intros W Nonempty e E.
  destruct (@repeated_port_visits w e 0 E) as [n [_ Eq]].
  assert (Next : In (repeated_port w (S n)) (numbered_ports graph)).
  { destruct (@split_walk _ _ _ _ _ W (@repeated_port_member w (S n) Nonempty)) as [_ [_ [_ [N _]]]].
    exact N. }
  assert (J : target e = source (repeated_port w (S n))).
  { rewrite <- Eq. now apply (@repeated_port_next _ _ _ W Nonempty). }
  pose proof (@split_walk _ _ _ _ _ W E) as [_ [_ [_ [F _]]]].
  apply numbered_port_data in F as [Source _].
  apply numbered_port_data in Next as [Target [P _]].
  rewrite <- J in Target,P.
  assert (Norm : nonempty (left_mark C (at_vertex graph (target e))) = true).
  { unfold compare_ports in P. destruct (nonempty (left_mark C (at_vertex graph (target e)))); [reflexivity|contradiction]. }
  split; [now apply present_zero|]. unfold role_continue. cbn [Nat.eqb].
  assert (T : role_present graph (target e) 0 = true) by now apply present_zero.
  now rewrite T,Norm.
Qed.

Theorem negative_or_old_even v w : walk (numbered_ports graph) v w v -> w <> [] ->
  closed_walk_winner (comparison_arena graph) w \/
  even_lasso (fun n => old_colour (source (repeated_port w n))).
Proof.
  intros W NE.
  assert (N : map source w <> []) by (destruct w; [contradiction|discriminate]).
  destruct (@min_at old_colour (map source w) N) as [z [I Small]].
  apply in_map_iff in I as [e [<- E]].
  destruct (Nat.even (old_colour (source e))) eqn:Even.
  - right. exists (old_colour (source e)); repeat split; auto.
    + intro t. destruct (@repeated_port_visits w e t E) as [n [N0 Eq]].
      now exists n; split; [exact N0|rewrite Eq].
    + exists 0. intros n _. apply Small,in_map,repeated_port_member,NE.
  - left. exists (source e),0. repeat split.
    + now exists e.
    + unfold comparison_arena; cbn [roles]. unfold role_names,role_pairs; cbn [length]. apply in_seq; lia.
    + exact (proj1 (@negative_on_loop v w W NE e E)).
    + unfold comparison_arena; cbn [priority]. unfold unrefined_priority,canonical_chart,canonical_index.
      cbn [Nat.eqb]. fold (old_colour (source e)). now rewrite Nat.even_succ,<- Nat.negb_even,Even.
    + intros p P. exact (proj2 (@negative_on_loop v w W NE p P)).
    + intros p P. unfold comparison_arena; cbn [priority].
      unfold unrefined_priority,canonical_chart,canonical_index; cbn [Nat.eqb].
      apply (proj1 (Nat.succ_le_mono _ _)),Small,in_map,P.
Qed.

End Case.

Print Assumptions negative_or_old_even.
