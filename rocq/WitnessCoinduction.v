(** At a return, the unchanged side formulas determine the coinvariant.
    Constant rows before the selected greatest row can be read as parameters. *)
From Coq Require Import List Arith.PeanoNat Sorting.Permutation.
Require Import Kernel Substitution EquationTerms CompileEquations ProofBuild ProofBuildCorrect
  EquationSolverCorrect EquationBlockCorrect WitnessEquations.
Import ListNotations.
Set Implicit Arguments.

Definition Derivation g := {p : tree | certifies_perm g p}.

Definition exchange_derivation g h (E : Permutation g h) (D : Derivation g) : Derivation h :=
  exist _ (proj1_sig D) (certifies_change E (proj2_sig D)).

Definition rewrite_derivation a b g (P : Arrow a b) (D : Derivation (a::g)) : Derivation (b::g).
Proof.
  destruct P as [p P], D as [d D]. exists (rewrite_context a b d p).
  apply rewrite_context_correct; [exact D|now apply certifies_as_perm].
Defined.

Definition rewrite_derivations {A} (xs : list A) f h g :
  (forall x, In x xs -> Arrow (f x) (h x)) -> Derivation (map f xs++g) -> Derivation (map h xs++g).
Proof.
  revert g. induction xs as [|x xs IH]; intros g P D; [exact D|].
  cbn [map app] in *. apply exchange_derivation with (g:=map h xs++h x::g).
  { symmetry; apply Permutation_middle. }
  apply IH; [intros j J; apply P; now right|].
  apply exchange_derivation with (g:=h x::map f xs++g); [apply Permutation_middle|].
  apply rewrite_derivation with (a:=f x); [apply P; now left|exact D].
Defined.

Lemma constant_head_value r rs env a : rhs r = Constant a -> scoped 0 a = true ->
  closed_values env -> value (r::rs) env (name r) = a.
Proof.
  intros R A E. rewrite value_head by now apply closed_values_env.
  assert (Body : head_body r rs env = a).
  { unfold head_body,outer_body. rewrite R. cbn [encode].
    rewrite plug_bound_id by exact A. apply subst_env_id.
    eapply scoped_weaken; [apply Nat.le_0_l|exact A]. }
  rewrite Body. unfold scalar.
  rewrite (@uses_scoped a 0 0 A (Nat.le_refl 0)). now apply plug_bound_id.
Qed.

Lemma constant_coordinate rs env r a :
  NoDup (map name rs) -> Forall row_closed rs -> closed_values env -> In r rs ->
  rhs r = Constant a -> scoped 0 a = true -> value rs env (name r) = a.
Proof.
  revert env. induction rs as [|s rs IH]; intros env N R E I K C; [contradiction|].
  destruct I as [<-|I]; [now apply constant_head_value|].
  assert (T : Forall row_closed rs) by now apply Forall_inv_tail in R.
  unfold value at 1. rewrite (@valuation_cons s rs env N T (closed_values_env E)).
  apply IH; auto using closed_values_prepend,closed_value. now inversion N.
Qed.

Fixpoint constant_parameters prefix env :=
  match prefix with
  | [] => env
  | r::rs => match rhs r with
    | Constant a => constant_parameters rs ((name r,a)::env)
    | _ => constant_parameters rs env end
  end.

Definition constant_row r := exists a, rhs r = Constant a /\ scoped 0 a = true.

Lemma constant_parameters_closed prefix env : Forall constant_row prefix -> closed_values env ->
  closed_values (constant_parameters prefix env).
Proof.
  intro R. revert env. induction R as [|r rs [a [A C]] R IH]; [auto|].
  intro env. cbn [constant_parameters]; rewrite A. intro E.
  apply IH; now apply closed_values_prepend.
Qed.

Lemma specialize_constant_prefix prefix tail env : Forall constant_row prefix ->
  NoDup (map name (prefix++tail)) -> Forall row_closed (prefix++tail) -> closed_values env ->
  same_values (valuation (prefix++tail) env) (valuation tail (constant_parameters prefix env)).
Proof.
  intro H. revert env. induction H as [|r rs [a [A C]] H IH]; [intros env _ _ _ k; reflexivity|].
  intros env N R E k. cbn [app constant_parameters] in *. rewrite A.
  rewrite (@valuation_cons r (rs++tail) env N (Forall_inv_tail R) (closed_values_env E) k).
  rewrite (@constant_head_value r (rs++tail) env a A C E).
  apply IH; [now inversion N|now apply Forall_inv_tail in R|now apply closed_values_prepend].
Qed.

Definition coinduction_at_head r rs env g
    (N : NoDup (map name rs)) (R : Forall row_closed rs) (Rr : row_closed r)
    (E : closed_values env) (G : closed_seq g = true) (Even : even_rank r = true) :
  let c := dual (par_list g) in
  let obligation := eval_expr (rhs r) (valuation rs ((name r,c)::env)) in
  Derivation (obligation::g) -> Derivation (value (r::rs) env (name r)::g).
Proof.
  intros c b [p P].
  assert (C : scoped 0 c = true) by (unfold c; rewrite scoped_dual; now apply par_list_closed).
  assert (Prem : Arrow c b).
  { exists (reorder [dual c;b] (pack g p)). unfold entailment_certificate,c; rewrite !dual_involutive.
    apply reorder_correct,(@pack_correct g [b]). eapply certifies_change; [apply perm_last|exact P]. }
  pose proof (@arrow_bound r rs env c N R Rr E C) as Bound. cbv zeta in Bound.
  rewrite Even in Bound. fold b in Bound.
  destruct (Bound Prem) as [q Q]. exists (unpack g q).
  eapply certifies_change; [symmetry; apply perm_last|].
  apply unpack_correct; [exact G|]. unfold entailment_certificate,c in Q. rewrite dual_involutive in Q.
  now apply certifies_as_perm.
Defined.

Print Assumptions specialize_constant_prefix.
Print Assumptions coinduction_at_head.
