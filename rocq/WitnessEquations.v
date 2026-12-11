(** Proof-producing comparison of equation systems. The result of each
    operation contains the actual derivation, so extraction follows the
    fixed-point argument in this file. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel CompileEquations ProofBuild ProofBuildCorrect
  EquationSolverCorrect EquationBlockCorrect EquationPinCorrect.
Import ListNotations.
Set Implicit Arguments.

Definition Arrow a b := {p : tree | entailment_certificate a b p}.
Definition Arrows s t := forall k, Arrow (at_value s k) (at_value t k).

Definition arrow_id a (C : scoped 0 a = true) : Arrow a a :=
  exist _ (identity_on a) (identity_correct a C).

Definition arrow_trans a b c (P : Arrow a b) (Q : Arrow b c) : Arrow a c.
Proof.
  destruct P as [p P], Q as [q Q]. exists (trans a b c p q).
  apply trans_correct; now apply certifies_as_perm.
Defined.

Definition arrows_id s (C : closed_values s) : Arrows s s :=
  fun k => arrow_id (at_value s k) (closed_values_env C k).

Definition arrows_trans s t u (P : Arrows s t) (Q : Arrows t u) : Arrows s u :=
  fun k => arrow_trans (P k) (Q k).

Definition arrows_cons k a b s t (P : Arrow a b) (Q : Arrows s t) :
    Arrows ((k,a)::s) ((k,b)::t).
Proof.
  intro j. cbn [at_value get]. destruct (j =? k); [exact P|exact (Q j)].
Defined.

Definition arrow_expression e s t (S : closed_values s) (T : closed_values t)
    (P : Arrows s t) : Arrow (eval_expr e s) (eval_expr e t).
Proof.
  exists (expr_map e s t (fun k => proj1_sig (P k))). apply expr_map_correct; auto.
  intro k; exact (proj2_sig (P k)).
Defined.

Definition arrow_unfold rs env r (N : NoDup (map name rs)) (I : In r rs)
    (C : row_closed r) (E : closed_values env) :
    (Arrow (value rs env (name r)) (eval_expr (rhs r) (valuation rs env)) *
     Arrow (eval_expr (rhs r) (valuation rs env)) (value rs env (name r)))%type.
Proof.
  pose proof (@inferred_correct rs env r N I C (closed_values_env E)) as [L R].
  exact (exist _ _ L, exist _ _ R).
Defined.

Definition arrow_bound r rs env c (N : NoDup (map name rs)) (R : Forall row_closed rs)
    (F : row_closed r) (E : closed_values env) (C : scoped 0 c = true) :
    let b := eval_expr (rhs r) (valuation rs ((name r,c)::env)) in
    let a := value (r::rs) env (name r) in
    (if even_rank r then Arrow c b else Arrow b c) ->
    if even_rank r then Arrow c a else Arrow a c.
Proof.
  cbv zeta. rewrite <- (@head_body_apply r rs env c N R F (closed_values_env E) C).
  destruct (even_rank r) eqn:G; intros [p P]; exists (infer_bound r rs env c p);
    pose proof (@infer_bound_correct r rs env c p C (closed_values_env E)) as W;
    cbv zeta in W; rewrite G in W; apply W,certifies_as_perm,P.
Defined.

(** Systems may differ in their right-hand sides. Matching keys and signs
    are sufficient, even when the system has arbitrarily many alternations. *)
Definition same_rows := Forall2 (fun r s => name r = name s /\ even_rank r = even_rank s).

Definition row_comparison rs ts :=
  forall r s, In r rs -> In s ts -> name r = name s ->
    forall env, closed_values env -> Arrow (eval_expr (rhs r) env) (eval_expr (rhs s) env).

Definition compare_solutions rs ts env env' : same_rows rs ts ->
  NoDup (map name rs) -> NoDup (map name ts) ->
  Forall row_closed rs -> Forall row_closed ts ->
  closed_values env -> closed_values env' -> Arrows env env' -> row_comparison rs ts ->
  Arrows (valuation rs env) (valuation ts env').
Proof.
  revert ts env env'. induction rs as [|r rs IH]; intros [|s ts] env env' M;
    try solve [exfalso; inversion M].
  { intros _ _ _ _ _ _ L _; exact L. }
  intros NR NT R T E E' L Step.
  assert (RM : name r = name s /\ even_rank r = even_rank s) by now inversion M.
  assert (TM : same_rows rs ts) by now inversion M.
  destruct RM as [X Sign].
  assert (Nrs : NoDup (map name rs)) by now inversion NR.
  assert (Nts : NoDup (map name ts)) by now inversion NT.
  pose proof (Forall_inv R) as Cr; pose proof (Forall_inv_tail R) as Rrs.
  pose proof (Forall_inv T) as Cs; pose proof (Forall_inv_tail T) as Rts.
  set (a := value (r::rs) env (name r)).
  set (b := value (s::ts) env' (name s)).
  set (V := fun t => valuation rs ((name r,t)::env)).
  set (W := fun t => valuation ts ((name s,t)::env')).
  assert (A : scoped 0 a = true) by now apply closed_value.
  assert (B : scoped 0 b = true) by now apply closed_value.
  assert (Va : same_values (valuation (r::rs) env) (V a)) by
    (intro j; unfold V,a; apply valuation_cons; auto using closed_values_env).
  assert (Wb : same_values (valuation (s::ts) env') (W b)) by
    (intro j; unfold W,b; apply valuation_cons; auto using closed_values_env).
  assert (Recursive : row_comparison rs ts).
  { intros u v U V0 K env0 C. apply Step with (env:=env0); auto using in_cons. }
  assert (Tail : forall c d, scoped 0 c = true -> scoped 0 d = true ->
      Arrow c d -> Arrows (V c) (W d)).
  { intros c d C D P. unfold V,W. apply IH; auto using closed_values_prepend.
    rewrite <- X; now apply arrows_cons. }
  assert (Rhs : forall c, scoped 0 c = true ->
     Arrow (eval_expr (rhs r) (V c)) (eval_expr (rhs s) (W c))).
  { intros c C.
    assert (VC : closed_values (V c)) by (apply valuation_closed,closed_values_prepend; assumption).
    assert (WC : closed_values (W c)) by (apply valuation_closed,closed_values_prepend; assumption).
    eapply arrow_trans.
    - exact (arrow_expression (rhs r) VC WC (Tail c c C C (arrow_id c C))).
    - apply Step; auto using in_eq. }
  assert (H : Arrow a b).
  { destruct (even_rank r) eqn:G.
    - pose proof (@arrow_bound s ts env' a Nts Rts Cs E' A) as F.
      cbv zeta in F. rewrite <- Sign in F. apply F.
      eapply arrow_trans; [|exact (Rhs a A)].
      rewrite <- (eval_expr_same (rhs r) Va).
      exact (fst (@arrow_unfold (r::rs) env r NR (or_introl eq_refl) Cr E)).
    - pose proof (@arrow_bound r rs env b Nrs Rrs Cr E B) as F.
      cbv zeta in F. rewrite G in F. apply F.
      eapply arrow_trans; [exact (Rhs b B)|].
      rewrite <- (eval_expr_same (rhs s) Wb).
      exact (snd (@arrow_unfold (s::ts) env' s NT (or_introl eq_refl) Cs E')). }
  intro k. rewrite (Va k),(Wb k). exact (Tail a b A B H k).
Defined.

Lemma same_rows_refl rs : same_rows rs rs.
Proof. induction rs; constructor; [now split|assumption]. Qed.

Lemma same_rows_sym rs ts : same_rows rs ts -> same_rows ts rs.
Proof. induction 1 as [|r s rs ts [R S] T IH]; constructor; auto. Qed.

Lemma row_name_unique rs r s : NoDup (map name rs) -> In r rs -> In s rs ->
  name r = name s -> r = s.
Proof.
  intros N I J E. pose proof (@row_lookup row rs (fun z => z) r r N I) as A.
  rewrite E,(@row_lookup row rs (fun z => z) r s N J) in A. exact (eq_sym A).
Qed.

Lemma eval_expr_closed e env : closed_values env -> scoped 0 (eval_expr e env) = true.
Proof.
  intro C.
  unfold eval_expr, EquationTerms.eval.
  now apply Substitution.scoped_env,closed_values_env.
Qed.

Definition identical_row_comparison rs (N : NoDup (map name rs)) : row_comparison rs rs.
Proof.
  intros r s I J E env C.
  replace s with r by (eapply row_name_unique; eauto).
  now apply arrow_id,eval_expr_closed.
Defined.

Definition map_solution_parameters rs s t (N : NoDup (map name rs))
    (C : Forall row_closed rs) (S : closed_values s) (T : closed_values t)
    (P : Arrows s t) : Arrows (valuation rs s) (valuation rs t) :=
  @compare_solutions rs rs s t (same_rows_refl rs) N N C C S T P (identical_row_comparison rs N).

Print Assumptions compare_solutions.
Print Assumptions map_solution_parameters.
