(** A finite cyclic presentation separates two notions of progress in a
    constructive metatheory. The branch-disjunction below implies the
    limited principle of omniscience (LPO). *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations.
Import ListNotations.
Set Implicit Arguments.

Module TwoClocks.

Definition g := FNu (FVar 0).
Definition k := FMu (FWith (FVar 0) (FVar 0)).
Definition base := [k;g;g].
Definition swap := [g;k;g].
Definition graph : system :=
  [ Equation base (CFin RMu) [1];
    Equation [FWith k k;g;g] (CFin RWith) [2;7];
    Equation base (CFin (REx 0)) [3]; Equation swap CNu [4];
    Equation swap (CFin (REx 0)) [5]; Equation base (CFin (REx 1)) [6];
    Equation base (CFin (REx 1)) [0];
    Equation base (CFin (REx 1)) [8]; Equation base (CFin (REx 0)) [9];
    Equation swap CNu [10]; Equation swap (CFin (REx 0)) [11];
    Equation base (CFin (REx 1)) [0] ].

Example local : local_check graph 0 = true.
Proof. reflexivity. Qed.

Definition output :=
  Unary (REx 0) base
    (Binary (RCoind FTop) swap
      (Leaf RTop [FTop;k;g]) (Leaf RAx [FZero;FTop])).

Example constructive_conclusion : root output = base /\ check output = true.
Proof. split; reflexivity. Qed.

(** A round consists of the indicated node/premise-port pairs, starting at
    equation 0 and returning to 0. Both paths have length seven. The two
    identical side formulas always occupy different occurrence slots. *)
Definition round (bit : bool) : list (nat * nat) :=
  if bit then [(0,0);(1,1);(7,0);(8,0);(9,0);(10,0);(11,0)]
         else [(0,0);(1,0);(2,0);(3,0);(4,0);(5,0);(6,0)].

Fixpoint connects (i j : nat) (word : list (nat*nat)) : bool :=
  match word with
  | [] => Nat.eqb i j
  | (u,port)::tail =>
     Nat.eqb i u &&
     match nth_error graph u with
     | Some e => match nth_error (children e) port with
                 | Some v => connects v j tail | None => false end
     | None => false end
  end.

Lemma legal_round b : connects 0 0 (round b) = true.
Proof. destruct b; reflexivity. Qed.

(** Trace a final slot backwards using the calculus's occurrence map, also
    recording whether this thread was principal at a nu unfold. *)
Fixpoint trace (word : list (nat*nat)) (finish : nat) : option (nat*bool) :=
  match word with
  | [] => Some (finish,false)
  | (u,port)::tail =>
    match nth_error graph u, trace tail finish with
    | Some e, Some (next,hit) =>
      match cyclic_parent e port next with
      | Some old => Some (old, hit || match label e with
                                      | CNu => Nat.eqb old 0 | _ => false end)
      | None => None end
    | _,_ => None end
  end.

Lemma trace_round b s : trace (round b) s =
  match s with
  | 0 => Some (0,false) | 1 => Some (1,negb b) | 2 => Some (2,b)
  | _ => None end.
Proof. destruct b; destruct s as [|[|[|s]]]; reflexivity. Qed.

(** A branch of this graph is specified by its successive choices at &.
    A progressing DDS thread must be principal at infinitely many nu
    unfoldings: g is the only nu-binder in the graph. Discard its finite
    prefix and record its slots at successive round boundaries. These
    are [s n] below, and [trace] checks every intermediate ancestry link.
    We only use this necessary part of progressiveness. *)
Definition branch_witness (b : nat -> bool) : Prop :=
  exists m (s : nat -> nat),
    (forall n, exists hit, trace (round (b (m+n))) (s (S n)) = Some (s n,hit)) /\
    (forall N, exists n, N <= n /\
      trace (round (b (m+n))) (s (S n)) = Some (s n,true)).

(** The edge-by-edge formulation can retain every occurrence along a
    round. The finite prefix of a tail witness may be discarded up to its
    next return to node 0. Round boundaries are seven microsteps apart. *)
Fixpoint linked (w : list (nat*nat)) (slots : nat -> nat) : Prop :=
  match w with
  | [] => True
  | (u,port)::tail =>
    (exists e, nth_error graph u = Some e /\
               cyclic_parent e port (slots 1) = Some (slots 0)) /\
    linked tail (fun i => slots (S i))
  end.

Definition principal_nu (u slot : nat) :=
  match nth_error graph u with
  | Some e => match label e with CNu => slot =? 0 | _ => false end
  | None => false end.

Fixpoint has_nu (w : list (nat*nat)) (slots : nat -> nat) : bool :=
  match w with
  | [] => false
  | (u,_)::tail => has_nu tail (fun i => slots (S i)) || principal_nu u (slots 0)
  end.

Lemma trace_links w slots : linked w slots ->
  trace w (slots (length w)) = Some (slots 0,has_nu w slots).
Proof.
  revert slots; induction w as [|[u k'] w IH]; intros s H; [reflexivity|].
  destruct H as [(e & E & P) T].
  specialize (IH (fun i => s (S i)) T). cbn [trace length has_nu].
  rewrite E,IH,P. unfold principal_nu. now rewrite E.
Qed.

Definition edgewise_witness (b : nat -> bool) : Prop :=
  exists m (slots : nat -> nat -> nat),
    (forall n, linked (round (b (m+n))) (slots n)) /\
    (forall n, slots n 7 = slots (S n) 0) /\
    (forall N, exists n, N <= n /\ has_nu (round (b (m+n))) (slots n) = true).

Lemma edgewise_boundary b : edgewise_witness b -> branch_witness b.
Proof.
  intros (m & slots & links & joints & hits). exists m, (fun n => slots n 0).
  assert (T : forall n, trace (round (b (m+n))) (slots (S n) 0) =
      Some (slots n 0, has_nu (round (b (m+n))) (slots n))).
  { intro n. pose proof (trace_links (round (b (m+n))) (slots n) (links n)) as T.
    assert (L : length (round (b (m+n))) = 7) by (destruct (b (m+n)); reflexivity).
    now rewrite L,joints in T. }
  split.
  - intro n; eexists; apply T.
  - intro N. destruct (hits N) as (n & K & E); exists n; split; auto.
    now rewrite T,E.
Qed.

Definition infinitely (b : nat -> bool) (x : bool) :=
  forall N, exists n, N <= n /\ b n = x.

Lemma constant_slots b m s :
  (forall n, exists hit, trace (round (b (m+n))) (s (S n)) = Some (s n,hit)) ->
  forall n, s n = s 0.
Proof.
  intros steps n. induction n; auto. specialize (steps n) as [hit T].
  rewrite trace_round in T. destruct (s (S n)) as [|[|[|j]]] eqn:E; try discriminate;
    inversion T; congruence.
Qed.

Lemma witness_color b : branch_witness b -> infinitely b false \/ infinitely b true.
Proof.
  intros (m & s & steps & hits). pose proof (constant_slots b m s steps) as fixed.
  assert (inf : forall N, exists n, N <= n /\
      trace (round (b (m+n))) (s 0) = Some (s 0,true)).
  { intro N. destruct (hits N) as (n & L & H).
    exists n; split; [exact L|]. now rewrite (fixed (S n)), (fixed n) in H. }
  destruct (s 0) as [|[|[|j]]].
  - specialize (inf 0) as (n & _ & H); rewrite trace_round in H; discriminate.
  - left; intro N. destruct (inf N) as (n & L & H).
    exists (m+n); split; [lia|]. rewrite trace_round in H.
    destruct (b (m+n)); [discriminate|reflexivity].
  - right; intro N. destruct (inf N) as (n & L & H).
    exists (m+n); split; [lia|]. rewrite trace_round in H. now inversion H.
  - specialize (inf 0) as (n & _ & H); rewrite trace_round in H; discriminate.
Qed.

Fixpoint seen (f : nat -> bool) (n : nat) : bool :=
  match n with 0 => f 0 | S i => seen f i || f (S i) end.

Lemma seen_spec f n : seen f n = true <-> exists i, i <= n /\ f i = true.
Proof.
  induction n as [|n IH]; cbn [seen].
  - split; [intro E; exists 0; auto|intros (i & L & H); replace i with 0 in * by lia; auto].
  - rewrite orb_true_iff, IH. split.
    + intros [[i [L H]]|H]; [exists i|exists (S n)]; auto with arith.
    + intros (i & L & H). destruct (Nat.eq_dec i (S n)) as [->|K];
        [right; assumption|left; exists i; split; [lia|assumption]].
Qed.

Definition LPO := forall f : nat -> bool,
  (forall n, f n = false) \/ (exists n, f n = true).

Theorem branchwise_progress_implies_LPO :
  (forall b, branch_witness b) -> LPO.
Proof.
  intros H f. destruct (witness_color (H (seen f))) as [inf|inf].
  - left; intro i. destruct (inf i) as (j & J & F).
    destruct (f i) eqn:E; [|reflexivity].
    assert (seen f j = true) by (apply seen_spec; exists i; auto). congruence.
  - right. destruct (inf 0) as (n & _ & T).
    apply seen_spec in T as (i & _ & F); eauto.
Qed.

End TwoClocks.

Print Assumptions TwoClocks.branchwise_progress_implies_LPO.
