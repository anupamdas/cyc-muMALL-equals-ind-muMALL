(** Exchanges reshuffle the resource while preserving the order of the
    original positions. The formulas may contain repeated occurrences. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations ProofBuild ProofBuildCorrect CutResource WitnessCutRules
  WitnessFragmentPaths WitnessCutExchange.
Import ListNotations.
Set Implicit Arguments.

Definition push_slot start span i :=
  if i <? start then i else if i =? start+span then start else S i.

Lemma push_slot_bound k n i : i < k+n+1 -> push_slot k n i < k+n+1.
Proof.
  intro I. unfold push_slot. destruct (i <? k); [exact I|].
  destruct (i =? k+n) eqn:E; [lia|]. apply Nat.eqb_neq in E; lia.
Qed.

Lemma push_slot_inverse k n i :
  swap_slot k (push_slot (S k) n i) = push_slot k (S n) i.
Proof.
  unfold push_slot,swap_slot. replace (k+S n) with (S k+n) by lia.
  destruct (i <? k) eqn:B.
  - apply Nat.ltb_lt in B. rewrite (proj2 (Nat.ltb_lt i (S k)) ltac:(lia)).
    now rewrite (proj2 (Nat.eqb_neq i k) ltac:(lia)),(proj2 (Nat.eqb_neq i (S k)) ltac:(lia)).
  - apply Nat.ltb_ge in B. destruct (i <? S k) eqn:C.
    + apply Nat.ltb_lt in C. assert (E : i = k) by lia. subst i.
      now rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq k (S k+n)) ltac:(lia)).
    + apply Nat.ltb_ge in C. destruct (i =? S k+n).
      * now rewrite (proj2 (Nat.eqb_neq (S k) k) ltac:(lia)),Nat.eqb_refl.
      * now rewrite (proj2 (Nat.eqb_neq (S i) k) ltac:(lia)),(proj2 (Nat.eqb_neq (S i) (S k)) ltac:(lia)).
Qed.

Lemma seek_across q xs ys : ~ In q xs -> seek q (xs++q::ys) = Some (length xs).
Proof.
  induction xs as [|x xs IH]; intro N; cbn [app seek length].
  - now rewrite formula_eqb_refl.
  - assert (E : formula_eqb q x = false).
    { destruct (formula_eqb q x) eqn:E; [|reflexivity].
      apply formula_eqb_spec in E as ->. exfalso; apply N; now left. }
    rewrite E,IH; [reflexivity|intros T; apply N; now right].
Qed.

Section Shuffle.
Context (G : system) (cuts : list formula).
Local Notation seq_of := (fragment_seq G cuts).
Local Notation flow := (prefix_flow G cuts).
Local Notation Good := (local_fragment G cuts).
Local Notation Q := (resource cuts).

Lemma order_exact_suffix g wanted d : seq_of d = g++wanted ->
  order_from G cuts (length g) wanted d = d.
Proof.
  revert g. induction wanted as [|x xs IH]; intros g E; [reflexivity|].
  cbn [order_from]. rewrite E,split_rest. cbn [seek].
  rewrite formula_eqb_refl. cbn [exchanges].
  replace (S (length g)) with (length (g++[x])) by (rewrite length_app; cbn; lia).
  apply IH. now rewrite <- app_assoc.
Qed.

Lemma order_moves_resource_right g xs d :
  ~ In Q xs -> seq_of d = g++Q::xs ->
  flow (order_from G cuts (length g) (xs++[Q]) d) d
    (fun i => i < length g+length xs+1) (push_slot (length g) (length xs)).
Proof.
  revert g d. induction xs as [|a xs IH]; intros g d Fresh Seq.
  - cbn [app]. rewrite (@order_exact_suffix g [Q] d Seq). eapply flow_restrict; [apply flow_identity|].
    intros i I. split; [exact I|]. unfold push_slot.
    rewrite Nat.add_0_r in *. destruct (i <? length g) eqn:C; [reflexivity|].
    apply Nat.ltb_ge in C. assert (E : i = length g) by lia. now rewrite E,Nat.eqb_refl.
  - assert (N : formula_eqb a Q = false).
    { destruct (formula_eqb a Q) eqn:E; [|reflexivity]. apply formula_eqb_spec in E as ->.
      exfalso; apply Fresh; now left. }
    cbn [app order_from]. rewrite Seq,split_rest. cbn [seek]. rewrite N,formula_eqb_refl.
    cbn [option_map exchanges]. rewrite Nat.add_0_r,Seq,adjacent_at.
    set (swap := FUnary (CFin (REx (length g))) (g++a::Q::xs) d).
    assert (R : seq_of swap = (g++[a])++Q::xs) by (unfold swap; cbn [fragment_seq]; now rewrite <- app_assoc).
    assert (TailFresh : ~ In Q xs) by (intro T; apply Fresh; now right).
    pose proof (@IH (g++[a]) swap TailFresh R) as A. fold swap.
    pose proof (@exchange_flow G cuts g a Q xs d Seq) as B. fold swap in B.
    assert (W : length (g++[a]) = S (length g)) by (rewrite length_app; cbn; lia).
    rewrite W in A. cbn [length] in *.
    assert (Mid : forall i, i < S (length g)+length xs+1 ->
      push_slot (S (length g)) (length xs) i < length (g++a::Q::xs)).
    { intros i I. rewrite length_app. cbn [length]. pose proof (@push_slot_bound (S (length g)) (length xs) i I); lia. }
    pose proof (@flow_compose G cuts _ _ _ _ _ _ _ A B Mid) as Both.
    eapply flow_restrict; [exact Both|]. intros i I. split; [lia|apply push_slot_inverse].
Qed.

Lemma order_pulls_two_resources prefix x y d :
  ~ In Q x -> ~ In Q y -> seq_of d = prefix++x++Q::y++[Q] -> Good d ->
  flow (order_from G cuts (length prefix) (Q::Q::x++y) d) d
    (fun i => length prefix+2 <= i < length prefix+2+length x+length y)
    (fun i => if i <? length prefix+2+length x then i-2 else i-1).
Proof.
  intros FX FY Seq D.
  set (p := length prefix).
  set (first := exchanges G cuts p (length x) d).
  change (seq_of d = prefix++x++Q::(y++[Q])) in Seq.
  destruct (@exchanges_fragment G cuts prefix x Q (y++[Q]) d Seq D) as [F FL].
  fold p first in F,FL.
  assert (F2 : seq_of first = (prefix++[Q])++(x++y)++Q::[]).
  { rewrite F,<- !app_assoc. reflexivity. }
  set (second := exchanges G cuts (S p) (length (x++y)) first).
  assert (P1 : length (prefix++[Q]) = S p) by (unfold p; rewrite length_app; cbn; lia).
  destruct (@exchanges_fragment G cuts (prefix++[Q]) (x++y) Q [] first F2 FL) as [SeqSecond SL].
  rewrite P1,app_nil_r in SeqSecond. fold second in SeqSecond.
  assert (P2 : length (prefix++[Q;Q]) = S (S p)) by (unfold p; rewrite length_app; cbn; lia).
  assert (S2 : seq_of second = (prefix++[Q;Q])++(x++y)) by (rewrite SeqSecond,<- !app_assoc; reflexivity).
  assert (Seek1 : seek Q (skipn p (seq_of d)) = Some (length x)).
  { unfold p. rewrite Seq,split_rest. now apply seek_across. }
  assert (Seek2 : seek Q (skipn (S p) (seq_of first)) = Some (length (x++y))).
  { rewrite <- P1,F2,split_rest. apply seek_across.
    intro I; apply in_app_or in I as [I|I]; contradiction. }
  assert (Done : order_from G cuts (S (S p)) (x++y) second = second).
  { rewrite <- P2. now apply order_exact_suffix. }
  cbn [order_from]. rewrite Seek1. fold first. rewrite Seek2. fold second. rewrite Done.
  pose proof (@exchanges_flow G cuts prefix x Q (y++[Q]) d Seq) as First. fold p first in First.
  pose proof (@exchanges_flow G cuts (prefix++[Q]) (x++y) Q [] first F2) as Second.
  rewrite P1,app_nil_r in Second. fold second in Second.
  assert (Mid : forall i, i < length ((prefix++[Q])++Q::x++y) ->
    pull_slot (S p) (length (x++y)) i < length (prefix++Q::x++y++[Q])).
  { intros i I. apply pull_slot_bound.
    - unfold p. rewrite !length_app. cbn [length]; rewrite !length_app; cbn [length]; lia.
    - unfold p in *. rewrite !length_app in I |- *; cbn [length] in I |- *.
      rewrite !length_app in I |- *; cbn [length] in I |- *; lia. }
  pose proof (@flow_compose G cuts _ _ _ _ _ _ _ Second First Mid) as Both.
  eapply flow_restrict; [exact Both|]. intros i [Low High]. split.
  - rewrite length_app,P1. cbn [length]; rewrite length_app; lia.
  - rewrite length_app. unfold pull_slot.
    rewrite (proj2 (Nat.ltb_ge i (S p)) ltac:(lia)),(proj2 (Nat.eqb_neq i (S p)) ltac:(lia)),
      (proj2 (Nat.leb_le i (S p+(length x+length y))) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_ge (pred i) p) ltac:(lia)),(proj2 (Nat.eqb_neq (pred i) p) ltac:(lia)).
    destruct (i <? p+2+length x) eqn:T.
    + apply Nat.ltb_lt in T. rewrite (proj2 (Nat.leb_le (pred i) (p+length x)) ltac:(lia)). lia.
    + apply Nat.ltb_ge in T. rewrite (proj2 (Nat.leb_gt (pred i) (p+length x)) ltac:(lia)). lia.
Qed.

End Shuffle.

Print Assumptions order_pulls_two_resources.
Print Assumptions order_moves_resource_right.
