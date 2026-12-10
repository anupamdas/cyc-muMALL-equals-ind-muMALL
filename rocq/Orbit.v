(** Infinite reverse orbits of a fixed partial function on a finite set
    are periodic from the outset. Only equality of successor observations
    being sufficient for equality of their parents is used. *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
Set Implicit Arguments.

Section ReverseSequence.
Context {A : Type} (eqd : forall x y : A, {x=y}+{x<>y}).

Lemma duplicate_pair (xs : list A) :
  NoDup xs \/ exists i j x, i < j /\ nth_error xs i = Some x /\ nth_error xs j = Some x.
Proof.
  induction xs as [|a xs IH]; [left; constructor|].
  destruct (in_dec eqd a xs) as [H|H].
  - apply In_nth_error in H as [i I]. right. exists 0,(S i),a; auto with arith.
  - destruct IH as [N|(i & j & x & L & E & F)].
    + left; constructor; assumption.
    + right; exists (S i),(S j),x; cbn; auto with arith.
Qed.

Variable (cover : list A) (q : nat -> A).
Hypothesis bounded : forall n, In (q n) cover.
Hypothesis back : forall n m, q (S n) = q (S m) -> q n = q m.

Lemma duplicate_window start : exists i j,
  i < j /\ j <= length cover /\ q (start+i) = q (start+j).
Proof.
  set (xs := map q (seq start (S (length cover)))).
  destruct (duplicate_pair xs) as [N|(i & j & x & L & E & F)].
  - assert (I : incl xs cover).
    { intros y Y; apply in_map_iff in Y as [u [<- _]]; apply bounded. }
    pose proof (NoDup_incl_length N I) as T; unfold xs in T.
    rewrite length_map, length_seq in T; lia.
  - unfold xs in E,F. rewrite nth_error_map, nth_error_seq in E,F.
    destruct (i <? S (length cover)) eqn:B, (j <? S (length cover)) eqn:C;
      try discriminate. apply Nat.ltb_lt in C.
    cbn in E,F. exists i,j; split; [exact L|]. split; [lia|congruence].
Qed.

Lemma shift_back a b k : q (a+k) = q (b+k) -> q a = q b.
Proof.
  induction k; [now rewrite !Nat.add_0_r|rewrite !Nat.add_succ_r; intro H].
  apply IHk, back; exact H.
Qed.

Fixpoint common_period n := match n with 0 => 1 | S k => (S k) * common_period k end.

Lemma positive_period n : 0 < common_period n.
Proof. induction n; cbn [common_period]; nia. Qed.

Lemma multiple_period n d : 0 < d -> d <= n ->
  exists k, common_period n = k*d.
Proof.
  intro D; induction n as [|n IH]; intro L; [lia|]. cbn [common_period].
  destruct (Nat.eq_dec d (S n)) as [->|Diff]; [exists (common_period n); nia|].
  destruct (IH ltac:(lia)) as [k K]; exists (S n*k); nia.
Qed.

(** A repeated pair found *past* the desired segment can be transported
    backwards across it. Choosing a common multiple of all possible gaps
    gives a fixed period for all initial positions without choosing any
    infinitely recurring item or deciding an infinitary predicate. *)
Theorem inverse_orbit_periodic :
  exists period, 0 < period /\ forall n, q (n+period) = q n.
Proof.
  set (P := common_period (length cover)). exists P; split; [apply positive_period|intro n].
  destruct (duplicate_window (n+P)) as (i & j & I & J & E).
  set (d := j-i). assert (D : 0 < d) by (unfold d; lia).
  destruct (@multiple_period (length cover) d D ltac:(unfold d; lia)) as (k & K).
  change (P=k*d) in K.
  assert (one : forall a, a <= n+P -> q a = q (a+d)).
  { intros a B. apply (@shift_back a (a+d) (n+P+i-a)).
    replace (a + (n+P+i-a)) with (n+P+i) by lia.
    replace (a+d+(n+P+i-a)) with (n+P+j) by (unfold d; lia). exact E. }
  assert (chain : forall l, l <= k -> q (n+l*d) = q n).
  { induction l as [|l IH]; intro L.
    - cbn; now rewrite Nat.add_0_r.
    - replace (n + S l * d) with ((n+l*d)+d) by nia.
      rewrite <- one by nia. apply IH; lia. }
  rewrite K; apply chain; lia.
Qed.
End ReverseSequence.

Print Assumptions inverse_orbit_periodic.
