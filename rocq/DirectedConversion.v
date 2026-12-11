(** An executable entry point from cyclic proof equations to a checked
    inductive proof. This module has no dependency on proof enumeration. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges ParityMonitor ProofBuild MaskingCompiler CutResource
               FiniteFold.
Import ListNotations.

Definition endsequent G i := lhs (equation_at G i).

Definition manuscript_candidate G i :=
  match cut_formulas G with
  | [] => Some (compile_cutfree_raw G i)
  | cuts =>
      let generators := fresh_generators G cuts in
      let expanded := cut_resource_system G generators in
      if local_check expanded i then
        Some (reorder (endsequent G i)
                (cut_on (resource generators) (compile_cutfree_raw expanded i) (discharge generators)))
      else None
  end.

Definition checked_tree := Equations.checked_at.

Definition manuscript_convert G i :=
  match manuscript_candidate G i with
  | Some p => checked_tree (endsequent G i) p
  | None => None
  end.

(** Use graph replay for already finite regions and simple returns.
    All other inputs use the profile, transfer and masking construction. *)
Definition compile_accepted G i :=
  let g := endsequent G i in
  match finite_fold G i with
  | Some p => checked_tree g p
  | None =>
      match direct (S (length G)) G i with
      | Some p => checked_tree g p
      | None => manuscript_convert G i
      end
  end.

Definition directed_convert G i :=
  if progressingb G i then compile_accepted G i else None.

Lemma checked_tree_spec g p t :
  checked_tree g p = Some t -> root t = g /\ check t = true /\ derives g.
Proof.
  apply checked_at_sound.
Qed.

Theorem manuscript_convert_sound G i t :
  manuscript_convert G i = Some t ->
  root t = endsequent G i /\ check t = true /\ derives (endsequent G i).
Proof.
  unfold manuscript_convert. destruct (manuscript_candidate G i); [apply checked_tree_spec|discriminate].
Qed.

Theorem compile_accepted_sound G i t :
  compile_accepted G i = Some t ->
  root t = endsequent G i /\ check t = true /\ derives (endsequent G i).
Proof.
  unfold compile_accepted. destruct (finite_fold G i); [apply checked_tree_spec|].
  destruct (direct (S (length G)) G i); [apply checked_tree_spec|apply manuscript_convert_sound].
Qed.

Theorem directed_convert_sound G i t :
  directed_convert G i = Some t ->
  progressingb G i = true /\ root t = endsequent G i /\ check t = true /\ derives (endsequent G i).
Proof.
  unfold directed_convert. destruct (progressingb G i) eqn:E; [|discriminate].
  intros C. split; auto using compile_accepted_sound.
Qed.

(** Totality is a separate proposition from checking a returned certificate.
    State the remaining theorem at the actual extracted entry point. *)
Definition directed_conversion_complete : Prop :=
  forall G i, progressingb G i = true -> exists t, directed_convert G i = Some t.

Lemma checked_tree_accepts g p :
  root p = g -> check p = true -> checked_tree g p = Some p.
Proof.
  intros R C. unfold checked_tree,checked_at.
  apply sequent_eqb_spec in R. now rewrite R,C.
Qed.

Theorem directed_convert_finite_context G i :
  progressingb G i = true ->
  finite_contextb polynomial_boundary (S (length G)) G i = true ->
  exists p, directed_convert G i = Some p.
Proof.
  intros P F. pose proof P as L. unfold progressingb in L.
  apply andb_true_iff in L as [L _].
  destruct (nth_error G i) as [e|] eqn:E.
  - destruct (@finite_fold_total G i e L E F) as (p & X & R & C).
    exists p. unfold directed_convert,compile_accepted. rewrite P,X.
    apply checked_tree_accepts; [|exact C].
    unfold endsequent,equation_at. now rewrite (nth_error_nth G i _ E).
  - apply nth_error_None in E. apply local_check_spec in L as [L _].
    lia.
Qed.
