(** A thread changes group only at its own newly blocked unfolding.
    A continuing colour retains the same profile origin. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges ParityMonitor MarkedProfiles Transfer
  WitnessRaw WitnessProfiles WitnessFull WitnessTags WitnessDecoration WitnessCharts
  WitnessCompareGraph WitnessLocalRules.
Import ListNotations.
Set Implicit Arguments.

Section Track.
Context {G : system} (C : comparison_setup G) (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).

Definition switches_at v i c :=
  new_stop G (before_mask C) (introduced C) (proposed C) (left_mark C v) (follows_old C v) i c.

Lemma switching_here v i c :
  colour_at (colours v) i = Some c ->
  old_stop G (before_mask C) (left_mark C v) i c = false ->
  switches_at v i c = true ->
  i = 0 /\ unfolded (node_of G (left_mark C v)) = Some (introduced C) /\ follows_old C v c = false.
Proof.
  intros Own Old New. unfold switches_at,new_stop in New.
  destruct (follows_old C v c) eqn:Policy.
  - change (old_stop G (before_mask C) (left_mark C v) i c = true) in New. congruence.
  - apply andb_true_iff in New as [Blocked I]. apply Nat.eqb_eq in I as ->.
    unfold old_stop in Old. rewrite Nat.eqb_refl,andb_true_r in Old.
    rewrite blocked_extend,Old in Blocked.
    destruct (unfolded (node_of G (left_mark C v))) as [a|] eqn:S; [|discriminate].
    rewrite orb_false_r in Blocked. apply formula_eqb_spec in Blocked as ->. auto.
Qed.

Lemma continued_track v p i j c :
  partition_correct C v -> In p (compare_ports C v) ->
  cyclic_parent (node_of G (left_mark C v)) p j = Some i ->
  j < next_width G (left_mark C v) p ->
  colour_at (colours v) i = Some c -> switches_at v i c = false ->
  colour_at (colours (advanced_state C v p)) j = Some c /\
  snd (steps_tags C v p) <> Some c /\
  track_origin (advanced_state C v p) c = track_origin v c.
Proof.
  intros V Port Parent J Own Still. unfold switches_at in Still.
  set (inherit := new_vector G (before_mask C) (introduced C) (proposed C)
                          (left_mark C v) p (colours v) (follows_old C v)).
  assert (Before : colour_at inherit j = Some c).
  { unfold inherit,new_vector. rewrite inherit_vector_reads by exact J.
    unfold inherited_colour. now rewrite Parent,Own,Still. }
  pose proof (@tag_step_spec G C root Local Fresh v p V Port) as Spec.
  assert (Pair : colour_at (colours (advanced_state C v p)) j = Some c /\
                 snd (steps_tags C v p) <> Some c).
  { cbn [advanced_state colours]. destruct (snd (steps_tags C v p)) as [k|] eqn:Born.
    - destruct Spec as [_ [_ (old&tail&After&N&Prev&Unused)]].
      fold inherit in N; rewrite N in Before. rewrite After.
      destruct j as [|j]; [discriminate|]. cbn [colour_at nth] in Before |- *.
      split; [exact Before|]. intro Eq; injection Eq as ->.
      apply Unused,used_in_slot. exists j; split; [exact (@colour_slot_bound tail j c Before)|exact Before].
    - destruct Spec as [_ [After N]]. fold inherit in N. rewrite <- N in After.
      rewrite After; split; [exact Before|discriminate]. }
  destruct Pair as [A K]. split; [exact A|]. split; [exact K|].
  assert (Used : owns_colour (advanced_state C v p) c).
  { apply used_in_slot. exists j; split; [exact (@colour_slot_bound _ _ _ A)|exact A]. }
  exact (proj1 (@right_step G C root Local Fresh v p c V Port K Used)).
Qed.

Lemma switched_track v p i j c :
  partition_correct C v -> In p (compare_ports C v) ->
  cyclic_parent (node_of G (left_mark C v)) p j = Some i ->
  j < next_width G (left_mark C v) p ->
  colour_at (colours v) i = Some c ->
  old_stop G (before_mask C) (left_mark C v) i c = false ->
  switches_at v i c = true ->
  exists r, snd (steps_tags C v p) = Some r /\
    colour_at (colours (advanced_state C v p)) j = Some r /\
    track_origin (advanced_state C v p) r = S (site (left_mark C (advanced_state C v p))) /\
    follows_old C (advanced_state C v p) r = is_greatest (introduced C).
Proof.
  intros V Port Parent J Own Old Switch.
  destruct (@switching_here v i c Own Old Switch) as [I [U Policy]]. subst i.
  destruct (@tag_ports G C v p V Port) as [_ [Bounds P]].
  destruct (@unfolded_at_port G root (left_mark C v) (introduced C) p Local Bounds P U) as [Zero [Pos Eq]].
  rewrite Eq in Parent by exact J. injection Parent as ->.
  assert (Cross : crosses_here G (introduced C) (left_mark C v) (colours v) (follows_old C v) = true).
  { apply crosses_characterize. split; [exact U|eauto]. }
  pose proof (@tag_step_spec G C root Local Fresh v p V Port) as Born.
  destruct (snd (steps_tags C v p)) as [r|] eqn:F.
  2:{ destruct Born as [No _]; congruence. }
  destruct Born as [_ [Pool (old&tail&After&N&Prev&Unused)]].
  assert (A : colour_at (colours (advanced_state C v p)) 0 = Some r).
  { cbn [advanced_state colours]. now rewrite After. }
  assert (R : owns_colour (advanced_state C v p) r).
  { apply used_in_slot. exists 0; split; [exact (@colour_slot_bound _ _ _ A)|exact A]. }
  assert (Track : track_origin (advanced_state C v p) r = S (site (left_mark C (advanced_state C v p)))).
  { unfold track_origin at 1. rewrite (@next_track_reads G C _ _ r Pool R).
    unfold next_track,born_colour. rewrite F,Nat.eqb_refl. reflexivity. }
  exists r. repeat split; auto.
  unfold follows_old. rewrite Track. cbn [Nat.eqb negb]. now rewrite andb_true_r.
Qed.

Lemma old_group_never_switches v i c :
  follows_old C v c = true -> old_stop G (before_mask C) (left_mark C v) i c = false ->
  switches_at v i c = false.
Proof.
  intros O P. unfold switches_at,new_stop. rewrite O. exact P.
Qed.
End Track.

Print Assumptions continued_track.
Print Assumptions switched_track.
