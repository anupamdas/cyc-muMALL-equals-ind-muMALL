(** The arbitrary-depth, edge-by-edge statement of the two-clock example.
    Its formulas and occurrences are read from the actual cyclic equations.
    The general criterion used below is infinitely many principal steps
    together with a least recurrent formula of greatest-fixed-point form. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Omniscience OmniscienceTest.
Import ListNotations.
Import TwoClocks.
Set Implicit Arguments.

Module ClockThreads.
Definition phase bit i := nth i (round bit) (0,0).
Definition at_time (b : nat -> bool) (t : nat) := phase (b (t / 7)) (t mod 7).
Definition row u := nth u graph (Equation [] (CFin ROne) []).

Lemma phase_zero b : phase b 0 = (0,0).
Proof. destruct b; reflexivity. Qed.

Lemma clock_bounds t : t = 7 * (t / 7) + t mod 7 /\ t mod 7 < 7.
Proof. split; [apply Nat.div_mod|apply Nat.mod_upper_bound]; lia. Qed.

Lemma clock_index n i (H : i<7) : (7*n+i)/7 = n /\ (7*n+i) mod 7 = i.
Proof. pose proof (clock_bounds (7*n+i)); lia. Qed.

Lemma at_time_block b n i : i<7 -> at_time b (7*n+i) = phase (b n) i.
Proof. intro I; unfold at_time; now rewrite (proj1 (clock_index n I)), (proj2 (clock_index n I)). Qed.

Definition next_phase bit i :=
  if i =? 6 then (0,0) else phase bit (S i).

Lemma clock_successor b t :
    at_time b (S t) = next_phase (b (t/7)) (t mod 7).
Proof.
  unfold at_time,next_phase. pose proof (clock_bounds t) as [T B].
  pose proof (clock_bounds (S t)) as [U C].
  destruct (t mod 7 =? 6) eqn:E.
  - apply Nat.eqb_eq in E. replace (S t mod 7) with 0 by lia. apply phase_zero.
  - apply Nat.eqb_neq in E. replace (S t/7) with (t/7) by lia.
    replace (S t mod 7) with (S (t mod 7)) by lia. reflexivity.
Qed.

Definition current_formula b t s := nth_error (lhs (row (fst (at_time b t)))) s.
Definition parent_at w j := cyclic_parent (row (fst w)) (snd w) j.

(** At exchange the two permuted occurrences are side occurrences. All
    other rules in this concrete graph have a head principal occurrence. *)
Definition principal_at (w : nat*nat) j :=
  match label (row (fst w)) with CFin (REx _) => false | _ => j =? 0 end.

Ltac cases_phase i := destruct i as [|[|[|[|[|[|[|i]]]]]]]; try lia.
Ltac cases_slot i := destruct i as [|[|[|i]]].

Lemma route_is_branch b t :
  nth_error (children (row (fst (at_time b t)))) (snd (at_time b t)) =
  Some (fst (at_time b (S t))).
Proof.
  rewrite clock_successor. pose proof (proj2 (clock_bounds t)) as H.
  unfold at_time. set (bit := b (t/7)). set (i := t mod 7) in *.
  clearbody bit i. cases_phase i; destruct bit; reflexivity.
Qed.

Lemma route_root b : fst (at_time b 0) = 0.
Proof. unfold at_time. change (fst (phase (b 0) 0) = 0). now rewrite phase_zero. Qed.

Lemma no_slot {A} i : @nth_error A [] i = None.
Proof. destruct i; reflexivity. Qed.

Lemma unique_nu bit i s a : i<7 ->
  nth_error (lhs (row (fst (phase bit i)))) s = Some (FNu a) -> FNu a = g.
Proof.
  intro I. cases_phase i; destruct bit; cases_slot s; cbn; intros H; rewrite ?no_slot in H; inversion H; auto.
Qed.

Lemma g_forward bit i parent child : i<7 ->
  nth_error (lhs (row (fst (phase bit i)))) parent = Some g ->
  parent_at (phase bit i) child = Some parent ->
  nth_error (lhs (row (fst (next_phase bit i)))) child = Some g.
Proof.
  intro I; cases_phase i; destruct bit; cases_slot child; cases_slot parent;
    cbn; intros H T; rewrite ?no_slot in *; try discriminate; reflexivity.
Qed.

Lemma g_principal_is_nu bit i s : i<7 ->
  nth_error (lhs (row (fst (phase bit i)))) s = Some g ->
  principal_at (phase bit i) s = true -> principal_nu (fst (phase bit i)) s = true.
Proof.
  intro I; cases_phase i; destruct bit; cases_slot s;
    cbn; intros H P; rewrite ?no_slot in *; try discriminate; reflexivity.
Qed.

(** All syntactic immediate subformula cases, including binder bodies. *)
Inductive below : formula -> formula -> Prop :=
| sub_self a : below a a
| sub_par_l a b c : below a b -> below a (FPar b c)
| sub_par_r a b c : below a c -> below a (FPar b c)
| sub_tens_l a b c : below a b -> below a (FTensor b c)
| sub_tens_r a b c : below a c -> below a (FTensor b c)
| sub_plus_l a b c : below a b -> below a (FPlus b c)
| sub_plus_r a b c : below a c -> below a (FPlus b c)
| sub_with_l a b c : below a b -> below a (FWith b c)
| sub_with_r a b c : below a c -> below a (FWith b c)
| sub_mu a b : below a b -> below a (FMu b)
| sub_nu a b : below a b -> below a (FNu b).

Definition recurrent b d (s : nat -> nat) a := forall N,
  exists t, d<=t /\ N<=t /\ current_formula b t (s t) = Some a.

Definition manuscript_thread b := exists d (s : nat -> nat),
  (forall t, d<=t -> exists a, current_formula b t (s t) = Some a) /\
  (forall t, d<=t -> parent_at (at_time b t) (s (S t)) = Some (s t)) /\
  (forall N, exists t, d<=t /\ N<=t /\ principal_at (at_time b t) (s t) = true) /\
  exists a, recurrent b d s (FNu a) /\
            (forall x, recurrent b d s x -> below (FNu a) x).

Lemma nu_events b : manuscript_thread b ->
  exists d (s : nat -> nat),
    (forall t, d<=t -> parent_at (at_time b t) (s (S t)) = Some (s t)) /\
    (forall N, exists t, d<=t /\ N<=t /\ principal_nu (fst (at_time b t)) (s t) = true).
Proof.
  intros (d & s & _ & links & steps & a & rec & _). exists d,s; split; auto.
  destruct (rec d) as (t & D & _ & F).
  assert (F0 : current_formula b t (s t) = Some g).
  { rewrite F. f_equal. eapply unique_nu; [exact (proj2 (clock_bounds t))|exact F]. }
  assert (later : forall n, current_formula b (t+n) (s (t+n)) = Some g).
  { induction n as [|n IH]; [now rewrite Nat.add_0_r|].
    rewrite Nat.add_succ_r. unfold current_formula; rewrite clock_successor.
    eapply g_forward; [exact (proj2 (clock_bounds (t+n)))|exact IH|].
    apply (links (t+n)); lia. }
  intro N; destruct (steps (Nat.max t N)) as (v & Dv & Nv & Pv).
  exists v; split; [exact Dv|]. split; [lia|].
  eapply g_principal_is_nu; [exact (proj2 (clock_bounds v))| |exact Pv].
  replace v with (t+(v-t)) by lia. apply later.
Qed.

Lemma linked_from_steps w (s : nat -> nat) :
  (forall i u k, nth_error w i = Some (u,k) ->
     exists e, nth_error graph u = Some e /\ cyclic_parent e k (s (S i)) = Some (s i)) ->
  linked w s.
Proof.
  revert s; induction w as [|[u k] w IH]; intros s H; [exact I|]. split.
  - exact (H 0 u k eq_refl).
  - apply IH. intros i v k' V; exact (H (S i) v k' V).
Qed.

Lemma has_nu_at w (s : nat -> nat) i u k :
  nth_error w i = Some (u,k) -> principal_nu u (s i) = true -> has_nu w s = true.
Proof.
  revert w s; induction i as [|i IH]; intros [|[v j] w] s E H; try discriminate.
  - inversion E; subst. cbn [has_nu]; rewrite H; apply orb_true_r.
  - cbn [has_nu]. apply orb_true_iff; left. eapply IH; eauto.
Qed.

Lemma phase_lookup bit i u k : nth_error (round bit) i = Some (u,k) ->
  i<7 /\ phase bit i = (u,k) /\ nth_error graph u = Some (row u).
Proof.
  intro T; assert (i<7) as I.
  { assert (i<length (round bit)) by (apply nth_error_Some; congruence).
    destruct bit; exact H. }
  split; [exact I|]. cases_phase i; destruct bit;
    inversion T; subst; split; reflexivity.
Qed.

Theorem manuscript_implies_edgewise b : manuscript_thread b -> edgewise_witness b.
Proof.
  intros H; destruct (nu_events H) as (d & s & links & hits).
  exists d, (fun n j => s (7*(d+n)+j)); repeat split.
  - intro n. apply linked_from_steps. intros i u k E.
    destruct (phase_lookup _ _ E) as (I & P & U). exists (row u); split; [exact U|].
    pose proof (links (7*(d+n)+i) ltac:(lia)) as T.
    rewrite at_time_block, P in T by exact I. unfold parent_at in T; cbn [fst snd] in T.
    now rewrite Nat.add_succ_r.
  - intro n; f_equal; lia.
  - intro N. destruct (hits (7*(d+N))) as (t & D & T & Nu).
    pose proof (clock_bounds t) as [R B]. set (n := t/7-d).
    assert (Q : d+n = t/7) by (unfold n; lia).
    exists n; split; [unfold n; lia|]. rewrite Q.
    destruct (nth_error (round (b (t/7))) (t mod 7)) as [[u k]|] eqn:E.
    + destruct (phase_lookup _ _ E) as (I & P & _).
      eapply has_nu_at; [exact E|]. unfold at_time in Nu; rewrite P in Nu.
      cbn [fst] in Nu. now rewrite <- R.
    + apply nth_error_None in E. destruct (b (t/7)); change (7 <= t mod 7) in E; lia.
Qed.

Theorem semantic_reflection_implies_LPO :
  (progressingb graph 0 = true -> forall b, manuscript_thread b) -> LPO.
Proof.
  intro H. apply finite_to_edgewise_implies_LPO. intros A b.
  now apply manuscript_implies_edgewise, H.
Qed.
End ClockThreads.

Print Assumptions ClockThreads.semantic_reflection_implies_LPO.
