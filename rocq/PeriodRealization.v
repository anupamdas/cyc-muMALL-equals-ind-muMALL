(** Read the actual edge-by-edge witness of an accepted periodic route.
    [concrete_options] stores a block's links in reverse temporal order.
    The proof reconstructs a coherent thread across all block boundaries. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Progress PeriodWords.
Import ListNotations.
Set Implicit Arguments.

Definition link_slot (l : plink) := let '(i,_,_) := l in i.
Definition link_mark h (l : plink) :=
  let '(_,_,ev) := l in match observed h ev with Some b => b | None => false end.

Inductive witness_path (h : nat) : list pedge -> list plink -> nat -> nat -> bool -> Prop :=
| witness_empty i : witness_path h [] [] i i false
| witness_cons e xs i j ev ls k b m :
    In (i,j,ev) (plinks e) -> observed h ev = Some b ->
    witness_path h xs ls j k m ->
    witness_path h (e::xs) ((i,j,ev)::ls) i k (b || m).

Lemma append_link h xs ls i j b (H : witness_path h xs ls i j b) e k ev m :
  In (j,k,ev) (plinks e) -> observed h ev = Some m ->
  witness_path h (xs++[e]) (ls++[(j,k,ev)]) i k (b || m).
Proof.
  intros E M. induction H.
  - cbn. rewrite <- (orb_false_r m). eauto using witness_cons,witness_empty.
  - cbn [app]. rewrite <-orb_assoc. eauto using witness_cons.
Qed.

Lemma single_link h e l c : In (l,c) (single_options h e) ->
  exists ev, l=(origin c,dest c,ev) /\ In l (plinks e) /\ observed h ev=Some (hit c).
Proof.
  unfold single_options. rewrite in_flat_map.
  intros [[[i j] ev] [L E]]. destruct (observed h ev) as [b|] eqn:M; try contradiction.
  destruct E as [E|[]]. inversion E; subst. exists ev; auto.
Qed.

Lemma decode_path h w ls c : In (ls,c) (concrete_options h w) ->
  witness_path h (word_edges w) (rev ls) (origin c) (dest c) (hit c).
Proof.
  revert ls c. induction w as [e|w IH e]; intros ls c H; cbn [concrete_options] in H.
  - apply in_map_iff in H as [[l C] [E K]]. inversion E; subst ls C.
    cbn [fst snd rev app word_edges]. destruct (@single_link h e l c K) as (ev & -> & L & M).
    rewrite <- (orb_false_r (hit c)). eauto using witness_cons,witness_empty.
  - apply in_flat_map in H as [[ls0 a] [Ha H]]. apply in_flat_map in H as [[l b] [Hb H]].
    destruct (Nat.eqb (dest a) (origin b)) eqn:J; try contradiction.
    apply Nat.eqb_eq in J. destruct H as [E|[]]; inversion E; subst ls c.
    cbn [rev origin dest hit word_edges].
    destruct (@single_link h e l b Hb) as (ev & -> & L & M).
    rewrite <- J in *. eapply append_link; [exact (IH _ _ Ha)|eauto|eauto].
Qed.

Definition slot_read ls i last :=
  match nth_error ls i with Some l => link_slot l | None => last end.
Definition mark_read h ls i :=
  match nth_error ls i with Some l => link_mark h l | None => false end.

Lemma slot_first h xs ls i j m (H : witness_path h xs ls i j m) : slot_read ls 0 j = i.
Proof. now destruct H. Qed.
Lemma slot_last h xs ls i j m (H : witness_path h xs ls i j m) :
  slot_read ls (length xs) j = j.
Proof. now induction H. Qed.

Lemma path_lookup h xs ls i j m (H : witness_path h xs ls i j m) :
  forall k, k < length xs -> atomic_trace (nth k xs dummy)
    (Cell h (slot_read ls k j) (slot_read ls (S k) j) (mark_read h ls k)).
Proof.
  induction H as [|e xs i mid ev ls j b m I Obs H IH]; intros [|k] B; cbn in B; try lia.
  - cbn [nth]. change (atomic_trace e (Cell h i (slot_read ls 0 j) (link_mark h (i,mid,ev)))).
    rewrite (@slot_first _ _ _ _ _ _ H). unfold link_mark; rewrite Obs.
    exists i, mid, ev; auto.
  - apply IH; lia.
Qed.

Lemma path_hit h xs ls i j m (H:witness_path h xs ls i j m) :
  m=true -> exists k, k<length xs /\ mark_read h ls k=true.
Proof.
  induction H as [|e xs i mid ev ls j b m I Obs H IH]; intro M; [discriminate|].
  apply orb_true_iff in M as [B|M].
  - exists 0; split; [simpl; lia|]. change (link_mark h (i,mid,ev)=true).
    unfold link_mark; now rewrite Obs.
  - destruct (IH M) as [k [K Mk]]. exists (S k); split; [simpl; lia|exact Mk].
Qed.

Lemma block_coordinates p k i (B : i < p) :
  (k*p+i)/p=k /\ (k*p+i) mod p=i.
Proof.
  replace (k*p+i) with (i+k*p) by lia. rewrite Nat.div_add, Nat.mod_add by lia.
  rewrite Nat.div_small, Nat.mod_small by lia; auto.
Qed.

Theorem realize_period w : uniform_periodic_run w -> size_thread (repeating w).
Proof.
  intros (h & q & m & chains & steps & live).
  set (ls := fun b => rev (chains b)).
  assert (paths : forall b, witness_path h (word_edges w) (ls b) (q b) (q (S b)) (m b)).
  { intro b; exact (@decode_path h w _ _ (steps b)). }
  set (p := span w). assert (P : 0 < p) by apply span_pos.
  set (slot := fun n => slot_read (ls (n/p)) (n mod p) (q (S (n/p)))).
  set (mark := fun n => mark_read h (ls (n/p)) (n mod p)).
  assert (read_slot : forall b i, i < p -> slot (b*p+i) = slot_read (ls b) i (q (S b))).
  { intros b i B; unfold slot. destruct (@block_coordinates p b i B) as [Q R]. now rewrite Q,R. }
  assert (read_mark : forall b i, i < p -> mark (b*p+i) = mark_read h (ls b) i).
  { intros b i B; unfold mark. destruct (@block_coordinates p b i B) as [Q R]. now rewrite Q,R. }
  exists h,0,slot,mark. split.
  - intro n. set (b := n/p). set (i := n mod p).
    assert (B : i < p) by (unfold i; apply Nat.mod_upper_bound; lia).
    assert (N : n=b*p+i) by (unfold b,i; pose proof (Nat.div_mod n p ltac:(lia)); nia).
    pose proof (@path_lookup _ _ _ _ _ _ (paths b) i B) as T.
    assert (next : slot (S n) = slot_read (ls b) (S i) (q (S b))).
    { destruct (Nat.lt_ge_cases (S i) p) as [Lt|Ge].
      - replace (S n) with (b*p+S i) by lia. now apply read_slot.
      - assert (End : S i = p) by lia. rewrite End.
        replace (S n) with (S b*p+0) by nia.
        rewrite (read_slot _ _ P), (@slot_first _ _ _ _ _ _ (paths (S b))).
        symmetry; apply (slot_last (paths b)). }
    cbn [Nat.add]. rewrite next, N, (read_slot _ _ B), (read_mark _ _ B).
    unfold p at 1. rewrite repeating_inside by exact B. exact T.
  - intro k. destruct (live k) as [b [K M]].
    destruct (@path_hit _ _ _ _ _ _ (paths b) M) as [i [B T]].
    exists (b*p+i); split; [nia|]. now rewrite (read_mark _ _ B).
Qed.

Print Assumptions realize_period.

Require Import PeriodDecomposition.

Theorem accepted_periodic_threads es root n :
  progressb n es root = true -> forall run,
    edge_branch es root run -> eventually_periodic run -> size_thread run.
Proof.
  intros accepted run branch loop.
  destruct (@period_decomposition es root run branch loop) as (k & w & s & D & close & reach & tail).
  apply uniform_periodic_characterization in accepted as [_ [_ all]].
  destruct (realize_period (all w s D close reach)) as (h & start & slot & mark & steps & live).
  exists h,(k+start),slot,mark. split; [|exact live].
  intro i. replace (k+start+i) with (k+(start+i)) by lia. now rewrite tail.
Qed.

Print Assumptions accepted_periodic_threads.
