(** Proof witnesses for a simultaneous fixed-point bound and specialization
    at a solved outer block. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel CompileEquations ProofBuild ProofBuildCorrect EquationSolverCorrect
  EquationBlockCorrect EquationPinCorrect WitnessEquations WitnessPin.
Import ListNotations.
Set Implicit Arguments.

Definition Directed g a b := {p : tree | directed_certificate g a b p}.

Definition directed_id g a (C : scoped 0 a = true) : Directed g a a.
Proof. destruct g; apply arrow_id,C. Defined.

Definition directed_trans g a b c (P : Directed g a b) (Q : Directed g b c) : Directed g a c.
Proof. destruct g; [exact (arrow_trans P Q)|exact (arrow_trans Q P)]. Defined.

Definition DirectedValues g s t := forall k, Directed g (at_value s k) (at_value t k).

Definition directed_params g rs s t (N : NoDup (map name rs))
    (R : Forall row_closed rs) (S : closed_values s) (T : closed_values t)
    (P : DirectedValues g s t) : DirectedValues g (valuation rs s) (valuation rs t).
Proof.
  destruct g; [exact (@map_solution_parameters rs s t N R S T P)
              |exact (@map_solution_parameters rs t s N R T S P)].
Defined.

Definition directed_expression g e s t (S : closed_values s) (T : closed_values t)
    (P : DirectedValues g s t) : Directed g (eval_expr e s) (eval_expr e t).
Proof. destruct g; [exact (@arrow_expression e s t S T P)|exact (@arrow_expression e t s T S P)]. Defined.

Definition directed_agree g a b (C : scoped 0 a = true) (E : a = b) : Directed g a b.
Proof. subst b; exact (directed_id g a C). Defined.

Definition directed_unfold g rs env r (N : NoDup (map name rs)) (I : In r rs)
    (R : row_closed r) (E : closed_values env)
    : Directed g (value rs env (name r)) (eval_expr (rhs r) (valuation rs env)).
Proof. destruct g; [exact (fst (@arrow_unfold rs env r N I R E))|exact (snd (@arrow_unfold rs env r N I R E))]. Defined.

Definition tabulate (ks : list nat) (f : nat -> formula) := map (fun k => (k,f k)) ks.

Lemma tabulate_keys ks f : map fst (tabulate ks f) = ks.
Proof. unfold tabulate; now rewrite map_map,map_id. Qed.

Lemma tabulate_closed ks f : (forall k, In k ks -> scoped 0 (f k) = true) ->
  closed_values (tabulate ks f).
Proof.
  intros C. apply Forall_map,Forall_forall. intros k I. now apply C.
Qed.

Lemma tabulate_at ks f env k : In k ks -> at_value (tabulate ks f ++ env) k = f k.
Proof.
  intro I. unfold at_value. rewrite lookup_present by now rewrite tabulate_keys.
  now apply lookup_tabulate.
Qed.

Lemma tabulate_outside ks f env k : ~ In k ks ->
  at_value (tabulate ks f ++ env) k = at_value env k.
Proof. intro I; apply lookup_missing. now rewrite tabulate_keys. Qed.

Lemma names_disjoint rs ts : NoDup (map name (rs++ts)) ->
  forall j, In j (map name ts) -> ~ In j (map name rs).
Proof.
  rewrite map_app. induction (map name rs) as [|k ks IH]; [intros _ _ _ []|].
  cbn [app]. intros N j J [<-|I].
  - inversion N; subst. apply H1,in_or_app; now right.
  - inversion N; subst. eapply IH; eauto.
Qed.

Lemma values_of_block block inner env s :
  NoDup (map name (block++inner)) ->
  same_values (comparison_source inner env (tabulate (map name block) s))
              (valuation inner (tabulate (map name block) s ++ env)).
Proof.
  intros N k. unfold comparison_source. unfold at_value at 1.
  destruct (in_dec Nat.eq_dec k (map name block)) as [I|I].
  - rewrite lookup_present by now rewrite tabulate_keys.
    change (at_value (tabulate (map name block) s) k =
        value inner (tabulate (map name block) s++env) k).
    rewrite value_outside by (intro U; exact (@names_disjoint block inner N k U I)).
    unfold at_value. symmetry. now apply lookup_present; rewrite tabulate_keys.
  - rewrite lookup_missing by now rewrite tabulate_keys.
    reflexivity.
Qed.

Lemma specialize_block_solution block inner env :
  NoDup (map name (block++inner)) -> Forall row_closed (block++inner) -> closed_values env ->
  let s := valuation (block++inner) env in
  let cand := tabulate (map name block) (at_value s) in
  same_values (valuation inner (cand++env)) s.
Proof.
  intros N R C s cand k.
  assert (Outside : forall j, ~ In j (map name inner) -> at_value (cand++env) j = at_value s j).
  { intros j J. unfold cand. destruct (in_dec Nat.eq_dec j (map name block)) as [I|I].
    - now apply tabulate_at.
    - rewrite tabulate_outside by exact I. symmetry; apply value_outside.
      rewrite map_app,in_app_iff. tauto. }
  destruct (in_dec Nat.eq_dec k (map name inner)) as [I|I].
  - transitivity (at_value (valuation inner s) k).
    + apply valuation_same_outside; [now apply Forall_app in R as [_ R]|exact Outside|exact I].
    + exact (@valuation_inner block inner env N R C k).
  - change (value inner (cand++env) k = at_value s k).
    rewrite value_outside by exact I. now apply Outside.
Qed.

Lemma lookup_row_present rs k : NoDup (map name rs) -> In k (map name rs) ->
  In (lookup_row rs k) rs.
Proof.
  intros N I. apply in_map_iff in I as [r [<- I]]. now rewrite lookup_row_hit.
Qed.

Definition simultaneous_bound g block inner env cand
    (N : NoDup (map name (block++inner))) (R : Forall row_closed (block++inner))
    (S : Forall (fun z => even_rank z = g) block) (E : closed_values env)
    (C : forall k, In k (map name block) -> scoped 0 (cand k) = true) :
    (forall r, In r block -> Directed g (cand (name r))
       (eval_expr (rhs r) (valuation inner (tabulate (map name block) cand ++ env)))) ->
    forall k, In k (map name block) -> Directed g (cand k) (value (block++inner) env k).
Proof.
  intros P k K.
  assert (Nb : NoDup (map name block)) by
     (rewrite map_app in N; eapply NoDup_app_remove_r; eauto).
  set (xs := tabulate (map name block) cand).
  set (prem_for := fun i => match in_dec Nat.eq_dec i (map name block) with
    | left in_block => proj1_sig (P _ (@lookup_row_present block i Nb in_block))
    | right _ => bad_tree end).
  set (prem := map (fun j => (j,prem_for j)) (map name block)).
  exists (at_proof (block_bound g block inner env xs prem) k).
  assert (At : at_value xs k = cand k) by
    (unfold xs,at_value; now apply lookup_tabulate).
  rewrite <- At. apply block_bound_correct; auto using tabulate_closed.
  - unfold xs; now apply tabulate_closed.
  - unfold xs; rewrite tabulate_keys; apply incl_refl.
  - unfold xs; rewrite tabulate_keys; eauto using names_disjoint.
  - unfold xs; rewrite tabulate_keys; intros j J K'; contradiction.
  - intros r I. assert (J : In (name r) (map name block)) by now apply in_map.
    unfold prem,at_proof. rewrite lookup_tabulate by exact J.
    unfold prem_for. destruct (in_dec Nat.eq_dec (name r) (map name block)) as [L|L]; [|contradiction].
    assert (V : at_value xs (name r) = cand (name r)) by
      (unfold xs,at_value; now apply lookup_tabulate).
    rewrite V. unfold xs. rewrite (eval_expr_same (rhs r) (@values_of_block block inner env cand N)).
    match goal with |- directed_certificate _ _ _ (proj1_sig ?d) =>
      set (proof := proj1_sig d); pose proof (proj2_sig d) as H; fold proof in H end.
    now rewrite lookup_row_hit in H by assumption.
Defined.

Print Assumptions specialize_block_solution.
Print Assumptions simultaneous_bound.
