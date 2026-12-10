(** Constructive witness extraction from an exhaustive search. The witness
    that the search succeeds somewhere is a proposition, erased by
    extraction. The executable inspects the candidates in numerical order. *)

From Coq Require Import Arith.PeanoNat.

Set Implicit Arguments.

Section Search.
  Context {A : Type} (candidate : nat -> option A).

  (** A singleton inductive proposition can guard recursion into Type.
      A failed attempt is evidence that the recursive call is accessible. *)
  Inductive accessible (i : nat) : Prop :=
  | step : (candidate i = None -> accessible (S i)) -> accessible i.

  Lemma accessible_from_hit : forall d i a,
      candidate (i + d) = Some a -> accessible i.
  Proof.
    induction d as [|d IH]; intros i a E.
    - rewrite Nat.add_0_r in E. constructor. congruence.
    - constructor. intros _. apply (IH (S i) a).
      now rewrite Nat.add_succ_r in E.
  Qed.

  Lemma accessible_zero :
      (exists i a, candidate i = Some a) -> accessible 0.
  Proof.
    intros [i [a E]]. exact (@accessible_from_hit i 0 a E).
  Qed.

  (** The result records exactly what it means to have been found, so that
      clients can apply the soundness theorem for their candidate function. *)
  Fixpoint search_from i (access : accessible i) {struct access} :
      { a : A | exists j, candidate j = Some a }.
  Proof.
    destruct access as [next].
    destruct (candidate i) as [a|] eqn:E.
    - exists a. exists i. exact E.
    - exact (@search_from (S i) (next eq_refl)).
  Defined.

  Definition search (termination : exists i a, candidate i = Some a) :=
    @search_from 0 (accessible_zero termination).
End Search.

Print Assumptions search.

Require Import Kernel Enumeration.

(** The finitary calculus [derives] lives in Prop. Its mere inhabitance
    suffices, constructively, to extract an explicit derivation. The premise
    here is finitary provability; unrestricted termination starting from a
    progressing cyclic graph would require deriving this premise. *)
Definition realize_derivation (g : sequent) (provable : derives g) :
    { p : tree | root p = g /\ check p = true }.
Proof.
  destruct (@search tree (candidate_at g) (candidate_complete provable)) as [p hit].
  exists p. destruct hit as [n hit]. eapply candidate_sound; eauto.
Defined.

Print Assumptions realize_derivation.
