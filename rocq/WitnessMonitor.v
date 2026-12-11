(** Use the precise lasso correctness interface on a periodic stream,
    including a suffix beginning at the birth of a positive group. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import ParityMonitor WitnessThreads.
Import ListNotations.
Set Implicit Arguments.

Definition periodic_stream {X : Type} (stream : nat -> X) :=
  exists start period, 0 < period /\ forall n, stream (start+n+period) = stream (start+n).

Lemma periodic_suffix {X} (f : nat -> X) offset :
  periodic_stream f -> periodic_stream (fun n => f (offset+n)).
Proof.
  intros [start [period [Positive E]]]. exists start,period. split; [exact Positive|].
  intro n. replace (offset+(start+n+period)) with (start+(offset+n)+period) by lia.
  rewrite E. f_equal; lia.
Qed.

Lemma period_iterates {X} (f : nat -> X) start p :
  (forall n, f (start+n+p) = f (start+n)) ->
  forall n q, f (start+n+q*p) = f (start+n).
Proof.
  intros E n q. induction q; [now rewrite Nat.add_0_r|].
  cbn [Nat.mul]. replace (start+n+(p+q*p)) with (start+(n+q*p)+p) by lia.
  rewrite E. replace (start+(n+q*p)) with (start+n+q*p) by lia. exact IHq.
Qed.

Lemma nth_seq_map {X} (f : nat -> X) d start len k :
  k < len -> nth k (map f (seq start len)) d = f (start+k).
Proof.
  intro I. apply nth_error_nth. rewrite nth_error_map,nth_error_seq.
  apply Nat.ltb_lt in I; now rewrite I.
Qed.

Theorem represent_periodic_letter_stream f : periodic_stream f ->
  exists u v, v <> [] /\ forall n, word_letter u v n = f n.
Proof.
  intros [start [p [Pos E]]].
  exists (map f (seq 0 start)),(map f (seq start p)); split.
  - intro H. pose proof (f_equal (@length letter) H) as Len.
    rewrite length_map,length_seq in Len. cbn [length] in Len; lia.
  - intro n. unfold word_letter. rewrite !length_map,!length_seq.
    destruct (n <? start) eqn:Before.
    + apply Nat.ltb_lt in Before. exact (@nth_seq_map _ f (Letter 0 0) 0 start n Before).
    + apply Nat.ltb_ge in Before.
      pose proof (Nat.mod_upper_bound (n-start) p ltac:(lia)) as K.
      rewrite nth_seq_map by exact K.
      pose proof (Nat.div_mod (n-start) p ltac:(lia)) as D.
      assert (N : n = start + (n-start) mod p + ((n-start)/p)*p) by nia.
      rewrite N at 2. symmetry. exact (@period_iterates _ f start p E ((n-start) mod p) ((n-start)/p)).
Qed.

Fixpoint monitor_run (step : letter -> monitor -> monitor) (seed : monitor) (word : nat -> letter) n :=
  match n with 0 => seed | S k => step (word k) (monitor_run step seed word k) end.

Lemma monitor_run_ext step seed f g :
  (forall n, f n = g n) -> forall n, monitor_run step seed f n = monitor_run step seed g n.
Proof. intros E n; induction n; cbn; [reflexivity|now rewrite IHn,E]. Qed.

Lemma after_letters_recurrence N u v n :
  after_letters N u v (S n) =
  piterman_step N (word_letter u v n) (after_letters N u v n).
Proof.
  set (step := fun '(j,m) => (S j,piterman_step N (word_letter u v j) m)).
  assert (K : forall k, fst (Nat.iter k step (0,initial N)) = k).
  { induction k as [|k IH]; [reflexivity|]. rewrite Nat.iter_succ.
    destruct (Nat.iter k step (0,initial N)) as [j m]; cbn [step fst] in *. now rewrite IH. }
  change (snd (Nat.iter (S n) step (0,initial N)) =
          piterman_step N (word_letter u v n) (snd (Nat.iter n step (0,initial N)))).
  rewrite Nat.iter_succ. specialize (K n).
  destruct (Nat.iter n step (0,initial N)) as [j m]; cbn [step fst snd] in *. now rewrite K.
Qed.

Lemma after_letters_as_run N u v n :
  after_letters N u v n = monitor_run (piterman_step N) (initial N) (word_letter u v) n.
Proof.
  induction n; [reflexivity|]. rewrite after_letters_recurrence. cbn [monitor_run]. now rewrite IHn.
Qed.

Definition accepting_run N word :=
  exists r : nat -> nat, In (r 0) (starts N) /\
    (forall i, In (r (S i)) (buchi_step N (word i) (r i))) /\
    (forall i, exists j, i <= j /\ accepting N (r j) = true).

Theorem periodic_monitor_correct (Correct : lasso_correctness) N word :
  bounded_buchi N -> periodic_stream word ->
  accepting_run N word <->
  even_lasso (fun i => colour (monitor_run (piterman_step N) (initial N) word i)).
Proof.
  intros Bound P. destruct (represent_periodic_letter_stream P) as [u [v [Nonempty Same]]].
  pose proof (Correct N u v Bound Nonempty) as [Sound Complete].
  assert (C : forall i,
    colour (monitor_run (piterman_step N) (initial N) word i) = colour (after_letters N u v i)).
  { intro i; rewrite after_letters_as_run. f_equal. apply monitor_run_ext; intro n; symmetry; apply Same. }
  split.
  - intros [r [Start [Links Live]]].
    assert (B : buchi_lasso N u v).
    { exists r; repeat split; auto. intro i; rewrite Same; apply Links. }
    destruct (Sound B) as [k [Even [Inf [m Min]]]].
    exists k; repeat split; auto.
    + intro i; destruct (Inf i) as [j [J F]]. exists j; split; [exact J|now rewrite C].
    + exists m; intros j J. rewrite C; now apply Min.
  - intros [k [Even [Inf [m Min]]]].
    assert (P0 : parity_lasso N u v).
    { exists k; repeat split; auto.
      - intro i; destruct (Inf i) as [j [J F]]. exists j; split; [exact J|now rewrite <- C].
      - exists m; intros j J. rewrite <- C; now apply Min. }
    destruct (Complete P0) as [r [Start [Links Live]]].
    exists r; repeat split; auto. intro i; rewrite <- (Same i); apply Links.
Qed.

Print Assumptions periodic_monitor_correct.
