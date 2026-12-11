(** Discover reachable decorations by a worklist. The finite covering
    set is used only to prove termination and is erased by extraction. *)
From Coq Require Import List Arith.Wf_nat Arith.PeanoNat.
Require Import Progress MarkedProfiles.
Import ListNotations.
Set Implicit Arguments.

Definition reachable_from {A} (next : A -> list A) seed :=
  @FiniteReach.reachable A [seed] next.

Definition finite_reach {A} (next : A -> list A) seed :=
  exists universe, forall x, reachable_from next seed x -> In x universe.

Lemma discovery_terminates {A} (eqd : forall x y:A, {x=y}+{x<>y}) next seed :
  finite_reach next seed -> well_founded (@FiniteReach.grows A [seed] next).
Proof.
  intros [universe Finite] known. pattern known.
  apply (well_founded_induction (well_founded_ltof _ (FiniteReach.missing eqd universe))).
  intros xs IH. constructor; intros ys [Includes [new [Reach [New Fresh]]]]. apply IH.
  unfold ltof. eapply Nat.le_lt_trans with (m := FiniteReach.missing eqd universe (new::xs)).
  - apply FiniteReach.missing_mono. intros z [<-|I]; auto.
  - apply FiniteReach.missing_lt; [exact (Finite new Reach)|exact Fresh].
Qed.

Definition discover {A} (eqd : forall x y:A, {x=y}+{x<>y}) next seed
    (F : finite_reach next seed) :
  {xs : list A | NoDup xs /\ hd_error xs = Some seed /\
    forall x, In x xs <-> reachable_from next seed x}.
Proof.
  destruct (@FiniteReach.certified A eqd [seed] next (@discovery_terminates A eqd next seed F)) as [xs Spec].
  set (tail := filter (fun x => if eqd x seed then false else true) (nodup eqd xs)).
  exists (seed::tail).
  assert (Tail : forall x, In x tail <-> In x xs /\ x <> seed).
  { intro x. unfold tail. rewrite filter_In,nodup_In. destruct (eqd x seed); intuition discriminate. }
  split.
  - constructor.
    + intro I; apply Tail in I as [_ I]; contradiction.
    + apply NoDup_filter,NoDup_nodup.
  - split; [reflexivity|]. intros x. cbn [In]. rewrite Tail,Spec.
    split.
    + intros [<-|[R _]]; [apply FiniteReach.start; now left|exact R].
    + intro R. destruct (eqd x seed) as [<-|N]; auto.
Defined.

Lemma position_reads {A} (eqd : forall x y:A, {x=y}+{x<>y}) x xs :
  In x xs -> nth_error xs (position eqd x xs) = Some x.
Proof.
  induction xs as [|y ys IH]; [contradiction|]. cbn [position]. destruct (eqd x y) as [->|N]; [reflexivity|].
  intros [E|I]; [congruence|now apply IH].
Qed.

Lemma position_reads_back {A} (eqd : forall x y:A, {x=y}+{x<>y}) xs n x :
  NoDup xs -> nth_error xs n = Some x -> position eqd x xs = n.
Proof.
  revert n; induction xs as [|y ys IH]; intros [|n] D E; try discriminate.
  - injection E as H. subst x. cbn [position]. now destruct (eqd y y).
  - cbn [position nth_error] in *. destruct (eqd x y) as [<-|N].
    + exfalso. inversion D as [|s ss Fresh Tail]; subst. apply Fresh. now apply nth_error_In in E.
    + f_equal. apply IH; [now inversion D|exact E].
Qed.

Print Assumptions discover.
