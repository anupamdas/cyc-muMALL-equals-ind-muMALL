(** Entry points used by the browser. The status of unrestricted totality
    is stated in README.md. No progress hypothesis is needed for soundness
    of an output: it can also be checked independently as a finite tree. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Progress Edges Polynomial Compositional PeriodicDDS Focus Enumeration Totality FairSearch SideCycle FiniteFold.
Import ListNotations.

Definition goal_at (G : system) (i : nat) : sequent :=
  match nth_error G i with Some e => lhs e | None => [] end.

Definition passes G i := progressb (length G) (graph_edges G) i.

Definition hints_for (G : system) :=
  nodup formula_dec (filter (scoped 0)
     (flat_map (fun e => flat_map subformulas (lhs e)) G)).

Definition fast_at (depth : nat) (G : system) (i : nat) : option tree :=
  let g := goal_at G i in
  Focus.checked_at g (
    match universal_nu g with
    | Some t => Some t
    | None => match SideCycle.recognize g with
    | Some t => Some t
    | None =>
      match finite_fold G i with
      | Some p => Some p
      | None =>
        let solve := focus depth (hints_for G) in
        match direct_with solve (S (length G)) G i with
        | Some p => Some p
        | None => solve g end end end end).


Theorem fast_at_sound d G i t : fast_at d G i = Some t ->
  root t = goal_at G i /\ check t = true /\ derives (goal_at G i).
Proof.
  unfold fast_at; intro H. apply checked_at_spec in H as [C E].
  split; [exact E|]. split; [exact C|]. rewrite <- E. now apply check_sound.
Qed.

Definition enumerate_at G i (D : derives (goal_at G i)) : tree :=
  proj1_sig (@fair_proof (hints_for G) (goal_at G i) D).

Theorem enumerate_at_spec G i D :
  root (enumerate_at G i D) = goal_at G i /\ check (enumerate_at G i D) = true.
Proof. unfold enumerate_at. apply (proj2_sig (@fair_proof (hints_for G) (goal_at G i) D)). Qed.

Fixpoint try_depths (ds : list nat) G i : option tree :=
  match ds with
  | [] => None
  | d :: rest =>
    match fast_at d G i with Some p => Some p | None => try_depths rest G i end
  end.

Definition translate G i (D : derives (goal_at G i)) : tree :=
  match try_depths [3;5;8] G i with Some p => p | None => enumerate_at G i D end.

Theorem translate_spec G i D :
  root (translate G i D) = goal_at G i /\ check (translate G i D) = true.
Proof.
  unfold translate. cbn [try_depths].
  repeat match goal with
  | |- context [fast_at ?d G i] =>
     destruct (fast_at d G i) as [p|] eqn:E;
     [apply fast_at_sound in E; tauto|clear E]
  end. apply enumerate_at_spec.
Qed.

Print Assumptions fast_at_sound.
Print Assumptions enumerate_at_spec.
Print Assumptions translate_spec.

Theorem search_iff_provable G i :
  (exists n t, round (hints_for G) (goal_at G i) n = Some t) <->
  Kernel.derives (goal_at G i).
Proof.
  split.
  - intros [n [t T]]. apply depth_sound in T as [R C]. rewrite <- R. now apply check_sound.
  - apply rounds_complete.
Qed.

(** This entry point takes evidence exclusively about the source graph. *)
Definition translate_finite_region G i e (wf : local_check G i = true)
    (node : nth_error G i = Some e)
    (acc : Acc (open_edge G polynomial_boundary) i) :
    {t : tree | root t = goal_at G i /\ check t = true}.
Proof.
  assert (D : Kernel.derives (goal_at G i)).
  { unfold goal_at. rewrite node. exact (@finite_over_polynomial_derives G i e wf node acc). }
  exists (translate G i D). apply translate_spec.
Defined.

(** The precise outstanding unrestricted statement, recorded as a definition. *)
Definition FullFiniteConversion : Prop :=
  forall G i, progressingb G i = true -> Kernel.derives (goal_at G i).

Theorem unrestricted_search_obligation :
  FullFiniteConversion <->
    forall G i, progressingb G i = true ->
      exists n t, round (hints_for G) (goal_at G i) n = Some t.
Proof.
  unfold FullFiniteConversion. split; intros H G i P; apply search_iff_provable; auto.
Qed.

Print Assumptions search_iff_provable.
Print Assumptions translate_finite_region.
Print Assumptions unrestricted_search_obligation.

(** The representation-level statement for the original progress criterion.
    In a constructive metatheory this antecedent and finite acceptance are
    kept separate. *)
Definition FullManuscriptConversion : Prop :=
  forall G i, local_check G i = true -> manuscript_progress G i ->
    Kernel.derives (goal_at G i).

Theorem finite_conversion_suffices : FullFiniteConversion -> FullManuscriptConversion.
Proof.
  intros H G i L P. apply H. now apply manuscript_progress_passes.
Qed.

Print Assumptions finite_conversion_suffices.
