(** Obtain a positive edge word, read in temporal order, from one full
    period of a branch. Its starting point is reached by the finite prefix. *)
From Coq Require Import List Arith.PeanoNat Lia.
Require Import Progress PeriodWords PeriodicDDS.
Import ListNotations.
Set Implicit Arguments.

Fixpoint window (run:nat->pedge) (i k:nat) : edgeword :=
  match k with
  | 0 => one_edge (run i)
  | S n => append_edge (window run i n) (run (i+S n))
  end.

Lemma span_window run i k : span (window run i k)=S k.
Proof. induction k; cbn [window]; rewrite ?span_single, ?span_snoc, ?IHk; auto. Qed.

Lemma inside_window run i k n : n<=k ->
  nth_error (word_edges (window run i k)) n = Some (run (i+n)).
Proof.
  revert n; induction k as [|k IH]; intros n N.
  - replace n with 0 by lia; now rewrite Nat.add_0_r.
  - cbn [window word_edges]. destruct (Nat.eq_dec n (S k)) as [->|D].
    + rewrite nth_error_app2; change (length (word_edges (window run i k))) with (span (window run i k));
      rewrite span_window; [now rewrite Nat.sub_diag|lia].
    + rewrite nth_error_app1; [apply IH; lia|]. change (n<span (window run i k)); rewrite span_window; lia.
Qed.

Lemma denote_window es root run (B:edge_branch es root run) i k :
  exists s, denotes es (window run i k) s /\ first s=psource(run i) /\ last s=psource(run(i+S k)).
Proof.
  destruct B as [_ [inside adj]]. induction k as [|k [s [D [F L]]]].
  - exists (base (all_cells es) (run i)); split; [constructor; auto|].
    cbn [first last base]. rewrite Nat.add_1_r; auto.
  - exists (extend (all_cells es) s (run (i+S k))); split; [now apply denote_more|].
    cbn [first last extend]. split; auto. rewrite !Nat.add_succ_r; apply adj.
Qed.

Theorem period_decomposition es root run : edge_branch es root run -> eventually_periodic run ->
  exists k w s, denotes es w s /\ first s=last s /\ reachable_node es root (first s) /\
      forall n, run(k+n)=repeating w n.
Proof.
  intros B (k & [|p] & P & Rep); [lia|].
  set (w:=window run k p). destruct (@denote_window es root run B k p) as [s [D [F L]]].
  assert (initial := proj1 B).
  exists k,w,s; split; [assumption|]. split.
  - rewrite F,L. specialize (Rep 0); rewrite Nat.add_0_r in Rep; congruence.
  - split.
    + rewrite F. destruct k as [|j].
      * now left.
      * right. destruct (@denote_window es root run B 0 j) as [t [Dt [Ft Lt]]].
        exists t. split; [apply path_words; eauto|]. split; [congruence|exact Lt].
    + intro n. unfold repeating,w. rewrite span_window.
      assert (R : forall n, run(k+(n+S p))=run(k+n)).
      { intro m; replace (k+(m+S p)) with (k+m+S p) by lia; auto. }
      pose proof (@read_residue pedge (fun n => run(k+n)) (S p) P R n) as T.
      change (run(k+n)=run(k+(n mod S p))) in T. rewrite T. symmetry; apply nth_error_nth, inside_window.
      pose proof (Nat.mod_upper_bound n (S p) ltac:(lia)); lia.
Qed.

Print Assumptions period_decomposition.
