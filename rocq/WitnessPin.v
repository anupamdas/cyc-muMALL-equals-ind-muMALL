(** Stopped rows stay in the equation system as constant rows. This keeps
    all other coordinates and priorities fixed during the proof. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Substitution EquationTerms CompileEquations EquationSolverCorrect
  EquationBlockCorrect WitnessEquations.
Import ListNotations.
Set Implicit Arguments.

Definition fix_row k a r :=
  if k =? name r then Row (name r) (rank r) (Constant a) else r.

Definition fix_rows k a := map (fix_row k a).

Lemma fix_row_name k a r : name (fix_row k a r) = name r.
Proof. unfold fix_row; now destruct (k =? name r). Qed.

Lemma fix_row_rank k a r : rank (fix_row k a r) = rank r.
Proof. unfold fix_row; now destruct (k =? name r). Qed.

Lemma fix_rows_names k a rs : map name (fix_rows k a rs) = map name rs.
Proof. unfold fix_rows. rewrite map_map. now apply map_ext,fix_row_name. Qed.

Lemma fix_rows_closed k a rs : scoped 0 a = true -> Forall row_closed rs ->
  Forall row_closed (fix_rows k a rs).
Proof.
  intros C R. apply Forall_map,Forall_forall. intros r I.
  unfold fix_row. destruct (k =? name r); [exact C|now apply Forall_forall with (x:=r) in R].
Qed.

Lemma fix_rows_outside k a rs : ~ In k (map name rs) -> fix_rows k a rs = rs.
Proof.
  induction rs as [|r rs IH]; [reflexivity|]. cbn [fix_rows map]. intro H.
  assert (NotHead : (k =? name r) = false).
  { apply Nat.eqb_neq. intro E; apply H. left; symmetry; exact E. }
  unfold fix_row at 1; rewrite NotHead. f_equal. apply IH. intro I; apply H; now right.
Qed.

Lemma eval_constant a env : scoped 0 a = true -> eval_expr (Constant a) env = a.
Proof. unfold eval_expr,eval; cbn [encode]. apply subst_env_id. Qed.

Lemma lookup_row_hit rs r : NoDup (map name rs) -> In r rs -> lookup_row rs (name r) = r.
Proof.
  intros N I; unfold lookup_row.
  destruct (find (fun z => name z =? name r) rs) as [s|] eqn:F.
  - apply find_some in F as [S K]. apply Nat.eqb_eq in K. now apply (@row_name_unique rs).
  - pose proof (@find_none _ _ _ F _ I) as K. cbn beta in K. now rewrite Nat.eqb_refl in K.
Qed.

Definition compare_fixed_rows rs env k a b (N : NoDup (map name rs)) (R : Forall row_closed rs)
    (E : closed_values env) (Ca : scoped 0 a = true) (Cb : scoped 0 b = true)
    (H : Arrow a b) : Arrows (valuation (fix_rows k a rs) env) (valuation (fix_rows k b rs) env).
Proof.
  apply compare_solutions; try (now rewrite fix_rows_names);
    auto using fix_rows_closed,arrows_id.
  - clear N R. unfold fix_rows. induction rs as [|r rs IH]; constructor; auto.
    unfold even_rank; now rewrite !fix_row_name,!fix_row_rank.
  - intros r s I J S vals C. set (x := lookup_row rs (name r)).
    assert (A : rhs r = rhs (fix_row k a x)).
    { unfold x. apply in_map_iff in I as [z [<- I]]. now rewrite fix_row_name,lookup_row_hit. }
    assert (B : rhs s = rhs (fix_row k b x)).
    { unfold x. rewrite S. apply in_map_iff in J as [z [<- J]]. now rewrite fix_row_name,lookup_row_hit. }
    rewrite A,B.
    unfold fix_row. destruct (k =? name x).
    + cbn [rhs]. now rewrite !eval_constant.
    + now apply arrow_id,eval_expr_closed.
Defined.

Definition Equivalence s t := (Arrows s t * Arrows t s)%type.

Definition freeze_solution rs env k (N : NoDup (map name rs))
    (R : Forall row_closed rs) (E : closed_values env) :
  Equivalence (valuation rs env) (valuation (fix_rows k (value rs env k) rs) env).
Proof.
  revert env N R E. induction rs as [|r rs IH]; intros env N R E.
  { split; apply arrows_id; exact E. }
  assert (Nrs : NoDup (map name rs)) by now inversion N.
  assert (Fresh : ~ In (name r) (map name rs)) by now inversion N.
  pose proof (Forall_inv R) as Cr; pose proof (Forall_inv_tail R) as Rrs.
  set (x := name r).
  set (a := value (r::rs) env x).
  set (V := fun t => valuation rs ((x,t)::env)).
  assert (A : scoped 0 a = true) by now apply closed_value.
  assert (Avalues : same_values (valuation (r::rs) env) (V a)) by
    (intro j; apply valuation_cons; auto using closed_values_env).
  assert (Envs : forall t, scoped 0 t = true -> closed_values ((x,t)::env)) by
    (intros; now apply closed_values_prepend).
  assert (Values : forall t, scoped 0 t = true -> closed_values (V t)) by
    (intros; now apply valuation_closed,Envs).
  destruct (Nat.eq_dec k x) as [->|D].
  - change (Equivalence (valuation (r::rs) env) (valuation (fix_rows x a (r::rs)) env)).
    assert (Replaced : fix_rows x a (r::rs) = Row x (rank r) (Constant a)::rs).
    { change (fix_row x a r :: fix_rows x a rs = Row x (rank r) (Constant a)::rs).
      unfold fix_row at 1. fold x. now rewrite Nat.eqb_refl,fix_rows_outside. }
    rewrite Replaced. set (s := Row x (rank r) (Constant a)).
    set (b := value (s::rs) env x).
    assert (ND : NoDup (map name (s::rs))) by exact N.
    assert (B : scoped 0 b = true) by now apply closed_value.
    assert (Bvalues : same_values (valuation (s::rs) env) (V b)) by
      (intro j; apply valuation_cons; auto using closed_values_env).
    destruct (@arrow_unfold (s::rs) env s ND (or_introl eq_refl) A E) as [BA AB].
    change (Arrow b (eval_expr (Constant a) (valuation (s::rs) env))) in BA.
    change (Arrow (eval_expr (Constant a) (valuation (s::rs) env)) b) in AB.
    rewrite eval_constant in BA,AB by exact A.
    split; intro j; rewrite (Avalues j),(Bvalues j).
    + apply (@map_solution_parameters rs); auto. now apply arrows_cons,arrows_id.
    + apply (@map_solution_parameters rs); auto. now apply arrows_cons,arrows_id.
  - set (frozen := at_value (V a) k).
    assert (F : scoped 0 frozen = true) by (apply closed_values_env,Values,A).
    change (Equivalence (valuation (r::rs) env)
               (valuation (fix_rows k (value (r::rs) env k) (r::rs)) env)).
    unfold value at 1. rewrite (Avalues k). fold frozen.
    assert (U : fix_rows k frozen (r::rs) = r::fix_rows k frozen rs).
    { change (fix_row k frozen r :: fix_rows k frozen rs = r :: fix_rows k frozen rs).
      unfold fix_row at 1. fold x. apply Nat.eqb_neq in D. now rewrite D. }
    rewrite U. set (ts := fix_rows k frozen rs).
    set (b := value (r::ts) env x).
    set (W := fun t => valuation ts ((x,t)::env)).
    assert (B : scoped 0 b = true) by now apply closed_value.
    assert (Nts : NoDup (map name ts)) by (unfold ts; now rewrite fix_rows_names).
    assert (N' : NoDup (map name (r::ts))) by (cbn [map]; unfold ts; now rewrite fix_rows_names).
    assert (Rts : Forall row_closed ts) by now apply fix_rows_closed.
    assert (Bvalues : same_values (valuation (r::ts) env) (W b)) by
      (intro j; apply valuation_cons; auto using closed_values_env).
    assert (Wclosed : forall t, scoped 0 t = true -> closed_values (W t)) by
      (intros; now apply valuation_closed,Envs).
    assert (MapV : forall t u, scoped 0 t = true -> scoped 0 u = true -> Arrow t u -> Arrows (V t) (V u)).
    { intros t u T Q H. apply (@map_solution_parameters rs); auto. now apply arrows_cons,arrows_id. }
    assert (MapW : forall t u, scoped 0 t = true -> scoped 0 u = true -> Arrow t u -> Arrows (W t) (W u)).
    { intros t u T Q H. apply (@map_solution_parameters ts); auto. now apply arrows_cons,arrows_id. }
    assert (FromOld : forall t, scoped 0 t = true -> Arrow t a -> Arrows (V t) (W t)).
    { intros t C TA. eapply arrows_trans.
      - exact (fst (IH ((x,t)::env) Nrs Rrs (Envs t C))).
      - exact (@compare_fixed_rows rs ((x,t)::env) k (at_value (V t) k) frozen
          Nrs Rrs (Envs t C) (closed_values_env (Values t C) k) F (MapV t a C A TA k)). }
    assert (ToOld : forall t, scoped 0 t = true -> Arrow a t -> Arrows (W t) (V t)).
    { intros t C AT. eapply arrows_trans.
      - exact (@compare_fixed_rows rs ((x,t)::env) k frozen (at_value (V t) k)
          Nrs Rrs (Envs t C) F (closed_values_env (Values t C) k) (MapV a t A C AT k)).
      - exact (snd (IH ((x,t)::env) Nrs Rrs (Envs t C))). }
    pose proof (@arrow_unfold (r::rs) env r N (or_introl eq_refl) Cr E) as [OUp ODown].
    pose proof (@arrow_unfold (r::ts) env r N' (or_introl eq_refl) Cr E) as [NUp NDown].
    rewrite (eval_expr_same (rhs r) Avalues) in OUp,ODown.
    rewrite (eval_expr_same (rhs r) Bvalues) in NUp,NDown.
    assert (AB : (Arrow a b * Arrow b a)%type).
    { destruct (even_rank r) eqn:G.
      - assert (Lo : Arrow a b).
        { pose proof (@arrow_bound r ts env a Nts Rts Cr E A) as Bound.
          cbv zeta in Bound. rewrite G in Bound. apply Bound.
          eapply arrow_trans; [exact OUp|].
          exact (arrow_expression (rhs r) (Values a A) (Wclosed a A) (FromOld a A (arrow_id a A))). }
        split; [exact Lo|]. pose proof (@arrow_bound r rs env b Nrs Rrs Cr E B) as Bound.
        cbv zeta in Bound. rewrite G in Bound. apply Bound.
        eapply arrow_trans; [exact NUp|].
        exact (arrow_expression (rhs r) (Wclosed b B) (Values b B) (ToOld b B Lo)).
      - assert (Hi : Arrow b a).
        { pose proof (@arrow_bound r ts env a Nts Rts Cr E A) as Bound.
          cbv zeta in Bound. rewrite G in Bound. apply Bound.
          eapply arrow_trans; [|exact ODown].
          exact (arrow_expression (rhs r) (Wclosed a A) (Values a A) (ToOld a A (arrow_id a A))). }
        split; [|exact Hi]. pose proof (@arrow_bound r rs env b Nrs Rrs Cr E B) as Bound.
        cbv zeta in Bound. rewrite G in Bound. apply Bound.
        eapply arrow_trans; [|exact NDown].
        exact (arrow_expression (rhs r) (Values b B) (Wclosed b B) (FromOld b B Hi)). }
    destruct AB as [Lo Hi]. split; intro j; rewrite (Avalues j),(Bvalues j).
    + exact (arrow_trans (FromOld a A (arrow_id a A) j) (MapW a b A B Lo j)).
    + exact (arrow_trans (MapW b a B A Hi j) (ToOld a A (arrow_id a A) j)).
Defined.

Fixpoint fix_many keys vals rs :=
  match keys with
  | [] => rs
  | k::ks => fix_many ks vals (fix_rows k (at_value vals k) rs)
  end.

Lemma fix_many_names keys vals rs : map name (fix_many keys vals rs) = map name rs.
Proof. revert rs; induction keys; intro rs; cbn [fix_many]; [reflexivity|now rewrite IHkeys,fix_rows_names]. Qed.

Lemma fix_many_closed keys vals rs : closed_values vals -> Forall row_closed rs ->
  Forall row_closed (fix_many keys vals rs).
Proof.
  revert rs; induction keys; cbn [fix_many]; [auto|].
  intros rs C R. apply IHkeys; auto. apply fix_rows_closed; [now apply closed_values_env|exact R].
Qed.

Lemma fix_many_rows keys vals rs : fix_many keys vals rs =
  map (fun r => if among (name r) keys then Row (name r) (rank r) (Constant (at_value vals (name r))) else r) rs.
Proof.
  revert rs; induction keys as [|k keys IH]; intro rs.
  - cbn [fix_many among existsb]. symmetry; apply map_id.
  - cbn [fix_many]. rewrite IH. unfold fix_rows; rewrite map_map. apply map_ext; intro r.
    rewrite fix_row_name,fix_row_rank. unfold fix_row at 1.
    cbn [among existsb]. rewrite (Nat.eqb_sym (name r) k).
    fold (among (name r) keys).
    destruct (k =? name r) eqn:E; [apply Nat.eqb_eq in E as ->|];
      now destruct (among (name r) keys).
Qed.

Definition freeze_many_at keys vals rs env :
  closed_values vals -> NoDup (map name rs) -> Forall row_closed rs -> closed_values env ->
  Equivalence vals (valuation rs env) -> Equivalence vals (valuation (fix_many keys vals rs) env).
Proof.
  revert rs. induction keys as [|k keys IH]; intros rs C N R E L; [exact L|].
  set (a := at_value vals k).
  set (b := value rs env k).
  set (fixed := fix_rows k a rs).
  assert (A : scoped 0 a = true) by now apply closed_values_env.
  assert (B : scoped 0 b = true) by now apply closed_value.
  destruct L as [To From].
  destruct (@freeze_solution rs env k N R E) as [P Q].
  pose proof (@compare_fixed_rows rs env k a b N R E A B (To k)) as FA.
  pose proof (@compare_fixed_rows rs env k b a N R E B A (From k)) as FB.
  cbn [fix_many]. apply IH; auto using fix_rows_closed.
  - now rewrite fix_rows_names.
  - exact (arrows_trans To (arrows_trans P FB),arrows_trans FA (arrows_trans Q From)).
Defined.

Definition freeze_many_solution keys rs env
    (N : NoDup (map name rs)) (R : Forall row_closed rs) (E : closed_values env) :
  let vals := valuation rs env in Equivalence vals (valuation (fix_many keys vals rs) env).
Proof.
  intro vals. assert (C : closed_values vals) by now apply valuation_closed.
  apply freeze_many_at; auto. exact (@arrows_id vals C,@arrows_id vals C).
Defined.

Print Assumptions freeze_solution.
Print Assumptions freeze_many_solution.
