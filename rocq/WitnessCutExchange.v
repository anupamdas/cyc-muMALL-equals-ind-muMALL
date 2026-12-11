(** Follow occurrence positions through the adjacent exchanges that pull an
    occurrence across a consecutive block. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges CutResource WitnessFragmentPaths.
Import ListNotations.
Set Implicit Arguments.

Definition swap_slot k i := if i =? k then S k else if i =? S k then k else i.

Lemma swap_slot_inverse k i : swap_slot k (swap_slot k i) = i.
Proof.
  unfold swap_slot. destruct (i =? k) eqn:A.
  - apply Nat.eqb_eq in A as ->. now rewrite (proj2 (Nat.eqb_neq (S k) k) ltac:(lia)),Nat.eqb_refl.
  - destruct (i =? S k) eqn:B.
    + apply Nat.eqb_eq in B as ->. now rewrite Nat.eqb_refl.
    + now rewrite A,B.
Qed.

Lemma swap_slot_bound k i width : S k < width -> i < width -> swap_slot k i < width.
Proof. unfold swap_slot; destruct (i =? k), (i =? S k); lia. Qed.

Lemma exchange_source_slot g a b r i :
  i < length (g++b::a::r) ->
  cyclic_parent (Equation (g++a::b::r) (CFin (REx (length g))) []) 0 i =
    Some (swap_slot (length g) i).
Proof.
  intro I. unfold cyclic_parent. cbn [label lhs cyclic_premises premises].
  rewrite adjacent_at. cbn [option_map nth_error]. rewrite (proj2 (Nat.ltb_lt _ _) I).
  reflexivity.
Qed.

Definition pull_slot start span i :=
  if i <? start then i
  else if i =? start then start+span
  else if i <=? start+span then pred i else i.

Lemma pull_slot_bound k n i width : k+n < width -> i < width -> pull_slot k n i < width.
Proof. unfold pull_slot. destruct (i <? k),(i =? k),(i <=? k+n); lia. Qed.

Lemma pull_initial k i : pull_slot k 0 i = i.
Proof.
  unfold pull_slot. rewrite Nat.add_0_r. destruct (i <? k) eqn:A; [reflexivity|].
  apply Nat.ltb_ge in A. destruct (i =? k) eqn:B; [now apply Nat.eqb_eq in B|].
  apply Nat.eqb_neq in B. rewrite (proj2 (Nat.leb_gt i k) ltac:(lia)). reflexivity.
Qed.

Lemma pull_grows k n i : swap_slot (k+n) (pull_slot k n i) = pull_slot k (S n) i.
Proof.
  unfold pull_slot. replace (k+S n) with (S (k+n)) by lia.
  destruct (i <? k) eqn:L; unfold swap_slot.
  - apply Nat.ltb_lt in L. now rewrite (proj2 (Nat.eqb_neq i (k+n)) ltac:(lia)),
                                     (proj2 (Nat.eqb_neq i (S (k+n))) ltac:(lia)).
  - apply Nat.ltb_ge in L. destruct (i =? k) eqn:I.
    + now rewrite Nat.eqb_refl.
    + apply Nat.eqb_neq in I. destruct (i <=? k+n) eqn:C.
      * apply Nat.leb_le in C. rewrite (proj2 (Nat.leb_le i (S (k+n))) ltac:(lia)).
        now rewrite (proj2 (Nat.eqb_neq (pred i) (k+n)) ltac:(lia)),
                    (proj2 (Nat.eqb_neq (pred i) (S (k+n))) ltac:(lia)).
      * apply Nat.leb_gt in C. rewrite (proj2 (Nat.eqb_neq i (k+n)) ltac:(lia)).
        destruct (Nat.eq_dec i (S (k+n))) as [->|N].
        -- now rewrite Nat.eqb_refl,Nat.leb_refl.
        -- now rewrite (proj2 (Nat.eqb_neq _ _) N),
                       (proj2 (Nat.leb_gt i (S (k+n))) ltac:(lia)).
Qed.

Section Flows.
Context (G : system) (cuts : list formula).
Local Notation seq_of := (fragment_seq G cuts).
Local Notation flow := (prefix_flow G cuts).

Lemma exchange_flow g a b r d :
  seq_of d = g++b::a::r ->
  flow (FUnary (CFin (REx (length g))) (g++a::b::r) d) d
    (fun i => i < length (g++a::b::r)) (swap_slot (length g)).
Proof.
  intro Shape. apply flow_link. intros i I. cbn beta.
  assert (L : length (g++b::a::r) = length (g++a::b::r)).
  { now rewrite !length_app. }
  assert (Bound : S (length g) < length (g++b::a::r)).
  { rewrite length_app; cbn [length]; lia. }
  assert (J : swap_slot (length g) i < length (g++b::a::r)) by (apply swap_slot_bound; [exact Bound|now rewrite L]).
  split; [now rewrite Shape|].
  rewrite exchange_source_slot by exact J. rewrite swap_slot_inverse. split; [reflexivity|].
  now destruct i.
Qed.

Lemma exchanges_flow g l a r d :
  seq_of d = g++l++a::r ->
  flow (exchanges G cuts (length g) (length l) d) d
    (fun i => i < length (g++a::l++r)) (pull_slot (length g) (length l)).
Proof.
  revert r d. induction l as [|b l IH] using rev_ind; intros r d Seq.
  - cbn [length exchanges app] in *. eapply flow_restrict; [apply flow_identity|].
    intros i I. split; [exact I|symmetry; apply pull_initial].
  - replace (length (l++[b])) with (S (length l)) by (rewrite length_app; cbn; lia).
    cbn [exchanges].
    assert (S : seq_of d = (g++l)++b::a::r) by (rewrite Seq,<- !app_assoc; reflexivity).
    replace (length g+length l) with (length (g++l)) by now rewrite length_app.
    rewrite S,adjacent_at.
    set (sw := FUnary (CFin (REx (length (g++l)))) ((g++l)++a::b::r) d).
    assert (SW : seq_of sw = g++l++a::b::r) by (unfold sw; cbn [fragment_seq]; now rewrite <- app_assoc).
    pose proof (@IH (b::r) sw SW) as First.
    pose proof (@exchange_flow (g++l) a b r d S) as Last. fold sw in Last.
    assert (H : forall i, i < length (g++a::l++b::r) ->
      pull_slot (length g) (length l) i < length ((g++l)++a::b::r)).
    { intros i I. apply pull_slot_bound.
      - rewrite !length_app. cbn [length]. lia.
      - replace (length ((g++l)++a::b::r)) with (length (g++a::l++b::r)).
        + exact I.
        + rewrite !length_app. cbn [length]. rewrite length_app. cbn [length]. lia. }
    pose proof (@flow_compose G cuts _ _ _ _ _ _ _ First Last H) as Both.
    eapply flow_restrict; [exact Both|]. intros i I; split.
    + replace ((l++[b])++r) with (l++b::r) in I by (rewrite <- app_assoc; reflexivity). exact I.
    + rewrite length_app. apply pull_grows.
Qed.

End Flows.

Print Assumptions exchanges_flow.
