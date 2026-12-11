(** Dualizing independent equation rows reverses their signs and dualizes
    their solved values when references are internal to the system. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Substitution EquationTerms CompileEquations EquationSolverCorrect
  EquationBlockCorrect ProofBuildCorrect.
Import ListNotations.
Set Implicit Arguments.

Lemma dual_lift_free a : forall d k, dual (lift_free d k a) = lift_free d k (dual a).
Proof.
  induction a; intros d k; cbn [dual lift_free]; try congruence.
  now destruct (i <? d).
Qed.

Lemma dual_plug a : forall d fs, dual (plug d fs a) = plug d (map dual fs) (dual a).
Proof.
  induction a; intros d fs; cbn [dual plug]; try congruence.
  destruct (i <? d); [reflexivity|]. rewrite nth_error_map,length_map.
  destruct (nth_error fs (i-d)); cbn [option_map]; auto using dual_lift_free.
Qed.

Lemma dual_uses a : forall i, uses i (dual a) = uses i a.
Proof. induction a; intro j; cbn [dual uses]; congruence. Qed.

Lemma plug_same_unused a : forall d b c, uses d a = false -> plug d [b] a = plug d [c] a.
Proof.
  induction a; intros d b0 c U; cbn [uses plug] in *; try reflexivity;
    try solve [apply orb_false_iff in U as [L R]; now rewrite (IHa1 d b0 c L),(IHa2 d b0 c R)];
    try solve [f_equal; now apply IHa].
  destruct (i <? d) eqn:D; [reflexivity|]. apply Nat.ltb_ge in D.
  destruct (i-d) as [|j] eqn:J.
  - apply Nat.eqb_neq in U. lia.
  - destruct j; reflexivity.
Qed.

Lemma dual_is_var a : formula_eqb (dual a) (FVar 0) = formula_eqb a (FVar 0).
Proof.
  apply eq_true_iff_eq. rewrite !formula_eqb_spec. split.
  - intro E. rewrite <- (dual_involutive a),E. reflexivity.
  - intros ->; reflexivity.
Qed.

Lemma dual_scalar g a : scalar (negb g) (dual a) = dual (scalar g a).
Proof.
  unfold scalar. rewrite dual_uses,dual_is_var.
  destruct (uses 0 a) eqn:U.
  - destruct (formula_eqb a (FVar 0)),g; reflexivity.
  - rewrite dual_plug. cbn [map dual].
    apply plug_same_unused. now rewrite dual_uses.
Qed.

Definition dual_row r := Row (name r) (S (rank r)) (dual_expr (rhs r)).
Definition dual_encoded (r : bool * formula) := (negb (fst r),dual (snd r)).

Lemma encode_dual ks e : encode ks (dual_expr e) = dual (encode ks e).
Proof. induction e; cbn [dual_expr encode dual]; congruence. Qed.
Lemma dual_map_names rs : map name (map dual_row rs) = map name rs.
Proof. now rewrite map_map. Qed.

Lemma dual_encode_rows ks rs : encode_rows ks (map dual_row rs) = map dual_encoded (encode_rows ks rs).
Proof.
  unfold encode_rows. rewrite !map_map. apply map_ext. intro r.
  unfold dual_encoded,dual_row,even_rank. cbn [name rank rhs fst snd].
  now rewrite encode_dual,Nat.even_succ,<- Nat.negb_even.
Qed.

Lemma optimized_dual rs :
  optimized_eliminate (map dual_encoded rs) = map dual (optimized_eliminate rs).
Proof.
  induction rs as [|[g b] rs IH]; [reflexivity|].
  cbn [map optimized_eliminate dual_encoded fst snd]. rewrite IH.
  rewrite <- map_rev,<- dual_plug,dual_scalar. rewrite !map_map. f_equal.
  apply map_ext. intro a; now rewrite dual_plug.
Qed.

Lemma solve_open_dual rs : solve_open (map dual_row rs) = map dual (solve_open rs).
Proof.
  unfold solve_open. rewrite !solve_open_context_eliminate,dual_map_names.
  now rewrite dual_encode_rows,optimized_dual.
Qed.

Fixpoint internal_expr ks e :=
  match e with
  | Constant f => scoped 0 f = true
  | Reference k => In k ks
  | EPar b c | ETensor b c | EPlus b c | EWith b c => internal_expr ks b /\ internal_expr ks c
  end.

Definition internal_rows rs := Forall (fun r => internal_expr (map name rs) (rhs r)) rs.

Lemma encode_internal ks e : internal_expr ks e -> scoped (length ks) (encode ks e) = true.
Proof.
  induction e; intro I; cbn [encode internal_expr scoped] in *.
  all: try solve [destruct I as [L R]; now rewrite IHe1,IHe2].
  - eapply scoped_weaken; [apply Nat.le_0_l|exact I].
  - destruct (locate k ks) as [i|] eqn:L.
    + apply Nat.ltb_lt. exact (@locate_some_index ks k i L).
    + apply locate_none in L. contradiction.
Qed.

Lemma internal_expr_rename_keys ks ks' e : incl ks ks' -> internal_expr ks e -> internal_expr ks' e.
Proof. intros P; induction e; cbn [internal_expr]; intuition. Qed.

Lemma internal_expr_dual ks e : internal_expr ks (dual_expr e) <-> internal_expr ks e.
Proof.
  induction e; cbn [dual_expr internal_expr]; rewrite ?scoped_dual; intuition.
Qed.

Lemma internal_rows_dual rs : internal_rows rs -> internal_rows (map dual_row rs).
Proof.
  intro R. unfold internal_rows in *. rewrite dual_map_names. apply Forall_map.
  eapply Forall_impl; [|exact R]. intros r I; apply internal_expr_dual,I.
Qed.

Lemma optimized_scope rs p :
  Forall (fun r => scoped (length rs+p) (snd r) = true) rs ->
  Forall (fun a => scoped p a = true) (optimized_eliminate rs).
Proof.
  revert p. induction rs as [|[g b] rs IH]; intros p R; [constructor|].
  inversion R as [|? ? B Tail]; subst. cbn [optimized_eliminate].
  set (inner := optimized_eliminate rs).
  assert (C : Forall (fun a => scoped (S p) a = true) inner).
  { apply IH. replace (length rs+S p) with (length ((g,b)::rs)+p) by (cbn; lia). exact Tail. }
  assert (H : scoped (S p) (plug 0 (rev inner) b) = true).
  { apply (@plug_scoped b 0 (rev inner) (S p)).
    - unfold inner. rewrite length_rev,optimized_length,Nat.add_succ_r. exact B.
    - apply forallb_forall,Forall_forall,Forall_rev,C. }
  assert (A : scoped p (scalar g (plug 0 (rev inner) b)) = true).
  { unfold scalar. destruct (uses 0 _).
    - destruct (formula_eqb _ _),g; try reflexivity; exact H.
    - apply (@plug_scoped _ 0 [FZero] p); [exact H|reflexivity]. }
  constructor; [exact A|]. apply Forall_map. eapply Forall_impl; [|exact C].
  intros a K. apply (@plug_scoped a 0 [scalar g (plug 0 (rev inner) b)] p); [exact K|]. cbn [forallb]. now rewrite A.
Qed.

Lemma solve_open_internal rs : internal_rows rs -> Forall (fun a => scoped 0 a = true) (solve_open rs).
Proof.
  intro R. unfold solve_open. rewrite solve_open_context_eliminate,app_nil_r.
  apply optimized_scope. unfold encode_rows. rewrite length_map,Nat.add_0_r. apply Forall_map.
  eapply Forall_impl; [|exact R]. intros r I; cbn [snd].
  replace (length rs) with (length (rev (map name rs))) by now rewrite length_rev,length_map.
  apply encode_internal. apply internal_expr_rename_keys with (ks:=map name rs); [|exact I].
  intros k K; exact (@Permutation_in _ _ _ k (Permutation_rev (map name rs)) K).
Qed.

Lemma solve_internal_table rs env : internal_rows rs -> solve rs env = open_table rs.
Proof.
  intro R. pose proof (solve_open_internal R) as C.
  unfold solve,open_table. generalize (map name rs) as ks.
  remember (solve_open rs) as fs eqn:E in *. clear E R.
  induction C as [|a fs A C IH]; intros [|k ks]; [reflexivity|reflexivity|reflexivity|].
  cbn [combine map]. unfold eval. rewrite subst_env_id by exact A. now rewrite IH.
Qed.

Lemma at_value_dual_covered t k : In k (map fst t) ->
  at_value (map (fun '(i,f) => (i,dual f)) t) k = dual (at_value t k).
Proof.
  induction t as [|[i f] t IH]; [contradiction|].
  cbn [map fst at_value get]. intros I. destruct (k =? i) eqn:E; [reflexivity|].
  apply Nat.eqb_neq in E. apply IH. destruct I; congruence || assumption.
Qed.

Lemma open_table_dual rs :
  open_table (map dual_row rs) = map (fun '(i,f) => (i,dual f)) (open_table rs).
Proof.
  unfold open_table. rewrite dual_map_names,solve_open_dual.
  generalize (map name rs) as ks, (solve_open rs) as fs.
  intro ks; induction ks as [|k ks IH]; intros [|a fs]; cbn [combine map]; now rewrite ?IH.
Qed.

Theorem value_dual rs k :
  internal_rows rs -> In k (map name rs) ->
  value (map dual_row rs) [] k = dual (value rs [] k).
Proof.
  intros R K. unfold value,valuation. rewrite !app_nil_r,!solve_internal_table,open_table_dual;
    auto using internal_rows_dual.
  apply at_value_dual_covered. now rewrite open_keys.
Qed.

Print Assumptions value_dual.
