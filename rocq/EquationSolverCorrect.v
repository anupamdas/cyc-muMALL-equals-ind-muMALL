(** Correctness of the optimized, keyed Bekić elimination. The de Bruijn
    presentation is used for the induction and the key presentation for
    the executable graph compiler. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Substitution EquationTerms ProofBuild CompileEquations ProofBuildCorrect.
Import ListNotations.
Set Implicit Arguments.

Lemma uses_scoped f : forall d i, scoped d f = true -> d <= i -> uses i f = false.
Proof.
  induction f; intros d j W K; cbn [uses scoped] in *; try reflexivity.
  - apply Nat.ltb_lt in W. apply Nat.eqb_neq; lia.
  - apply andb_true_iff in W as [A B]; now rewrite (IHf1 _ _ A K),(IHf2 _ _ B K).
  - apply andb_true_iff in W as [A B]; now rewrite (IHf1 _ _ A K),(IHf2 _ _ B K).
  - apply andb_true_iff in W as [A B]; now rewrite (IHf1 _ _ A K),(IHf2 _ _ B K).
  - apply andb_true_iff in W as [A B]; now rewrite (IHf1 _ _ A K),(IHf2 _ _ B K).
  - apply (IHf (S d)); auto; lia.
  - apply (IHf (S d)); auto; lia.
Qed.

Lemma uses_subst_env f e : closed_env e -> forall d i, i < d ->
  uses i (subst_env d e f) = uses i f.
Proof.
  intro C; induction f; intros d j J; cbn [subst_env uses]; try reflexivity.
  - destruct (i <? d) eqn:E; [reflexivity|].
    apply Nat.ltb_ge in E. rewrite (@uses_scoped (e (i-d)) 0 j (C _) ltac:(lia)).
    symmetry. apply Nat.eqb_neq; lia.
  - now rewrite IHf1,IHf2.
  - now rewrite IHf1,IHf2.
  - now rewrite IHf1,IHf2.
  - now rewrite IHf1,IHf2.
  - apply IHf; lia.
  - apply IHf; lia.
Qed.

Lemma subst_identity_test b e : closed_env e ->
  formula_eqb (subst_env 1 e b) (FVar 0) = formula_eqb b (FVar 0).
Proof.
  intro C. destruct (formula_eqb b (FVar 0)) eqn:E.
  - apply formula_eqb_spec in E as ->; exact (formula_eqb_refl _).
  - destruct (formula_eqb (subst_env 1 e b) (FVar 0)) eqn:F; [|reflexivity].
    apply formula_eqb_spec in F. destruct b; cbn [subst_env] in F; try discriminate.
    destruct i as [|i].
    + now rewrite formula_eqb_refl in E.
    + cbn in F. pose proof (C (i-0)) as K.
      change (e (i-0) = FVar 0) in F. now rewrite F in K.
Qed.

Lemma one_plug b c d : scoped 0 c = true -> plug d [c] b = subst_closed d c b.
Proof.
  intro C; revert d. induction b; intro d; cbn [plug subst_closed]; try reflexivity;
    try solve [now rewrite IHb,?IHb1,?IHb2];
    try solve [now rewrite IHb1,IHb2].
  destruct (Nat.compare_spec i d) as [->|L|R].
  - rewrite Nat.ltb_irrefl,Nat.sub_diag. cbn [nth_error]. apply lift_opaque,C.
  - assert (E : (i <? d) = true) by now apply Nat.ltb_lt. now rewrite E.
  - assert (E : (i <? d) = false) by (apply Nat.ltb_ge; lia).
    rewrite E. destruct (i-d) eqn:F; [lia|].
    destruct n; cbn; now rewrite Nat.sub_1_r.
Qed.

Lemma scalar_eval greatest b e : closed_env e ->
  eval e (scalar greatest b) = scalar greatest (subst_env 1 e b).
Proof.
  intro C. unfold scalar.
  rewrite (uses_subst_env b C) by lia. destruct (uses 0 b).
  - rewrite subst_identity_test by exact C. destruct (formula_eqb b (FVar 0)).
    + now destruct greatest.
    + now destruct greatest.
  - rewrite !one_plug by reflexivity.
    change (eval e (inst b FZero) = inst (subst_env 1 e b) FZero).
    rewrite eval_binder_body by exact C.
    unfold inst. rewrite <- one_plug by reflexivity.
    unfold eval. rewrite eval_plug by exact C.
    apply subst_env_ext; intro i; now rewrite extend_single.
Qed.

Lemma inst_same_unused b a : scoped 1 b = true -> uses 0 b = false ->
  inst b a = inst b FZero.
Proof.
  intros B U. rewrite <- !unary_env by exact B.
  assert (irrelevant : forall f d j (s t : nat -> formula),
    uses (d+j) f = false ->
    (forall i, i <> j -> s i = t i) ->
    subst_env d s f = subst_env d t f).
  {
    induction f; intros d j s t E X; cbn [uses subst_env] in *; try reflexivity.
    - destruct (i <? d) eqn:L; auto.
      apply X. apply Nat.eqb_neq in E. apply Nat.ltb_ge in L. lia.
    - apply orb_false_iff in E as [E F]. now rewrite (IHf1 _ _ _ _ E X),(IHf2 _ _ _ _ F X).
    - apply orb_false_iff in E as [E F]. now rewrite (IHf1 _ _ _ _ E X),(IHf2 _ _ _ _ F X).
    - apply orb_false_iff in E as [E F]. now rewrite (IHf1 _ _ _ _ E X),(IHf2 _ _ _ _ F X).
    - apply orb_false_iff in E as [E F]. now rewrite (IHf1 _ _ _ _ E X),(IHf2 _ _ _ _ F X).
    - cbn in E. now rewrite (IHf (S d) j s t E X).
    - cbn in E. now rewrite (IHf (S d) j s t E X).
  }
  apply (irrelevant b 0 0); [exact U|].
  intros [|j] X; [contradiction|reflexivity].
Qed.

Lemma scalar_closed greatest b : scoped 1 b = true -> scoped 0 (scalar greatest b) = true.
Proof.
  intro B; unfold scalar. destruct (uses 0 b).
  - destruct (formula_eqb b (FVar 0)),greatest; auto.
  - rewrite one_plug by reflexivity. apply scoped_inst; auto.
Qed.

Lemma instantiated_head greatest b :
  scoped 1 b = true ->
  let a := scalar greatest b in
  a = inst b a \/ a = binder greatest b.
Proof.
  intro B. unfold scalar. destruct (uses 0 b) eqn:U.
  - destruct (formula_eqb b (FVar 0)) eqn:E; [|now right].
    apply formula_eqb_spec in E as ->. now destruct greatest; left.
  - left. rewrite one_plug by reflexivity.
    change (inst b FZero = inst b (inst b FZero)). symmetry. now apply inst_same_unused.
Qed.

Fixpoint optimized_eliminate (rs : equation_list) : list formula :=
  match rs with
  | [] => []
  | (s,b)::tail =>
      let inner := optimized_eliminate tail in
      let a := scalar s (plug 0 (rev inner) b) in
      a :: map (plug 0 [a]) inner
  end.

Definition encode_rows (binds : list nat) (rs : list row) : equation_list :=
  map (fun r => (even_rank r,encode binds (rhs r))) rs.

Lemma solve_open_context_eliminate rs :
  forall p, solve_open_context rs p =
    optimized_eliminate (encode_rows (rev (map name rs)++p) rs).
Proof.
  induction rs as [|r rs IH]; intro p; [reflexivity|].
  cbn [solve_open_context encode_rows map optimized_eliminate rev].
  rewrite IH. unfold outer_body.
  cbn [map rev]. now rewrite <- app_assoc.
Qed.

Lemma optimized_length rs : length (optimized_eliminate rs) = length rs.
Proof.
  induction rs as [|[s b] rs IH]; [reflexivity|].
  cbn [optimized_eliminate length]; now rewrite length_map,IH.
Qed.

Lemma evaluate_head s b inner e :
  closed_env e ->
  let a := scalar s (plug 0 (rev inner) b) in
  let A := eval e a in
  eval (extend (rev (map (plug 0 [a]) inner) ++ [a]) e) b =
  inst (subst_env 1 e (plug 0 (rev inner) b)) A.
Proof.
  intro C; cbv zeta.
  set (a := scalar s (plug 0 (rev inner) b)).
  rewrite eval_binder_body by exact C.
  unfold eval.
  rewrite (subst_env_ext (plug 0 (rev inner) b) 0
         (consenv (subst_env 0 e a) e) (extend [a] e)) by
    (intro i; symmetry; apply extend_single).
  rewrite eval_plug by now apply extend_closed.
  now apply subst_env_ext; intro i; symmetry; apply extend_fusion.
Qed.

Theorem optimized_row_unfold :
  forall rs i s b f e,
    nth_error rs i = Some (s,b) ->
    nth_error (optimized_eliminate rs) i = Some f ->
    closed_env e ->
    let A := eval e f in let B := eval (extend (rev (optimized_eliminate rs)) e) b in
    A = B \/ exists body, scoped 1 body = true /\
      A = binder s body /\ B = inst body A.
Proof.
  induction rs as [|[s0 b0] rs IH]; intros [|i] s b f e S F C;
    try discriminate; cbv zeta.
  - inversion S; subst s0 b0; clear S.
    inversion F; subst f; clear F.
    cbn [optimized_eliminate rev].
    rewrite evaluate_head by exact C.
    rewrite scalar_eval by exact C.
    set (body := subst_env 1 e (plug 0 (rev (optimized_eliminate rs)) b)).
    assert (W : scoped 1 body = true) by now apply scoped_env.
    destruct (instantiated_head s body W) as [A|A]; [now left|].
    right; exists body; auto.
  - cbn [optimized_eliminate nth_error] in S,F. rewrite nth_error_map in F.
    destruct (nth_error (optimized_eliminate rs) i) as [u|] eqn:U; try discriminate.
    inversion F; subst f; clear F.
    cbn [optimized_eliminate rev].
    set (a := scalar s0 (plug 0 (rev (optimized_eliminate rs)) b0)).
    pose proof (@IH i s b u (extend [a] e) S U (extend_closed _ C)) as K.
    unfold eval in *.
    rewrite eval_plug by exact C.
    rewrite (subst_env_ext b 0
       (extend (rev (map (plug 0 [a]) (optimized_eliminate rs)) ++ [a]) e)
       (extend (rev (optimized_eliminate rs)) (extend [a] e))) by
       (intro j; symmetry; now apply extend_fusion).
    exact K.
Qed.

Fixpoint constants_closed a :=
  match a with
  | Constant f => scoped 0 f = true
  | Reference _ => True
  | EPar b c | ETensor b c | EPlus b c | EWith b c =>
      constants_closed b /\ constants_closed c
  end.

Definition row_closed r := constants_closed (rhs r).
Definition key_index ks k :=
  match locate k ks with Some i => i | None => length ks+k end.

Lemma eval_encode e u ks a :
  constants_closed a -> (forall k, e (key_index ks k) = u k) ->
  eval e (encode ks a) = eval u (encode [] a).
Proof.
  intros C E; induction a; cbn [encode constants_closed] in *.
  - unfold eval. now rewrite !subst_env_id by exact C.
  - change (eval e (FVar (key_index ks k)) = eval u (FVar k)).
    now rewrite !eval_var,E.
  - destruct C; cbn [eval subst_env] in *; now rewrite IHa1,IHa2.
  - destruct C; cbn [eval subst_env] in *; now rewrite IHa1,IHa2.
  - destruct C; cbn [eval subst_env] in *; now rewrite IHa1,IHa2.
  - destruct C; cbn [eval subst_env] in *; now rewrite IHa1,IHa2.
Qed.

Lemma lookup_zip ks fs env k :
  length ks = length fs ->
  at_value (combine ks (map (eval (at_value env)) fs)++env) k =
  extend fs (at_value env) (key_index ks k).
Proof.
  revert fs; induction ks as [|j ks IH]; intros [|f fs] L; try discriminate.
  - unfold at_value,extend,key_index. cbn.
    destruct k; reflexivity.
  - cbn [length] in L; injection L as L.
    unfold key_index. cbn [map combine app locate at_value get length].
    destruct (k =? j) eqn:E.
    + reflexivity.
    + specialize (IH fs L). unfold key_index in IH. unfold at_value in *.
      rewrite IH. destruct (locate k ks); reflexivity.
Qed.

Lemma combine_map_right {A B C} (f : B -> C) (ks : list A) (vs : list B) :
  map (fun '(k,v) => (k,f v)) (combine ks vs) = combine ks (map f vs).
Proof. revert vs; induction ks; intros [|v vs]; cbn; now rewrite ?IHks. Qed.

Lemma zip_append_last {A B} (ks : list A) (vs : list B) x y :
  length ks = length vs ->
  combine (ks++[x]) (vs++[y]) = combine ks vs ++ [(x,y)].
Proof.
  revert vs; induction ks; intros [|b vs] L; try discriminate; [reflexivity|].
  cbn in L |- *. f_equal. apply IHks; lia.
Qed.

Lemma zip_rev {A B} (ks : list A) (vs : list B) :
  length ks = length vs ->
  combine (rev ks) (rev vs) = rev (combine ks vs).
Proof.
  revert vs; induction ks; intros [|b vs] L; try discriminate; [reflexivity|].
  cbn in L |- *. injection L as L. rewrite zip_append_last by now rewrite !length_rev.
  now rewrite IHks.
Qed.

Lemma lookup_permutation {X} (t u : table X) :
  Permutation t u -> NoDup (map fst t) ->
  forall (d : X) env k, get d (t++env) k = get d (u++env) k.
Proof.
  induction 1 as [|[j x] t u P IH|[j x] [i y] t|t u v P IH Q J];
    intros N d env k; cbn [map fst app get] in *.
  - reflexivity.
  - inversion N; subst. destruct (k =? j); [reflexivity|now apply IH].
  - inversion N as [|a l Absent _]; subst.
    destruct (k =? i) eqn:E, (k =? j) eqn:F; try reflexivity.
    apply Nat.eqb_eq in E,F. subst i j. exfalso; apply Absent; now left.
  - rewrite IH,J; auto. eapply Permutation_NoDup; [apply Permutation_map,P|exact N].
Qed.

Lemma solve_zip rs env :
  solve rs env = combine (map name rs) (map (eval (at_value env)) (solve_open rs)).
Proof. apply combine_map_right. Qed.

Lemma open_length rs : length (solve_open rs) = length rs.
Proof.
  unfold solve_open. rewrite solve_open_context_eliminate,optimized_length.
  apply length_map.
Qed.

Lemma zip_keys {A B} (ks : list A) (vs : list B) :
  length ks = length vs -> map fst (combine ks vs) = ks.
Proof.
  revert vs; induction ks; intros [|v vs] L; try discriminate; [reflexivity|].
  cbn in L |- *. f_equal. apply IHks; lia.
Qed.

Lemma solve_keys rs env : map fst (solve rs env) = map name rs.
Proof.
  rewrite solve_zip. apply zip_keys. now rewrite !length_map,open_length.
Qed.

Lemma reverse_lookup rs env k : NoDup (map name rs) ->
  at_value (valuation rs env) k =
  extend (rev (solve_open rs)) (at_value env) (key_index (rev (map name rs)) k).
Proof.
  intro N. unfold valuation. rewrite solve_zip.
  assert (L : length (rev (map name rs)) = length (rev (solve_open rs)))
    by now rewrite !length_rev,length_map,open_length.
  rewrite <- lookup_zip by exact L.
  rewrite map_rev,zip_rev by now rewrite !length_map,open_length.
  apply lookup_permutation; [apply Permutation_rev|].
  now rewrite zip_keys by now rewrite !length_map,open_length.
Qed.

Lemma locate_at ks k i :
  NoDup ks -> nth_error ks i = Some k -> locate k ks = Some i.
Proof.
  revert i; induction ks as [|j ks IH]; intros [|i] D N; try discriminate.
  - inversion N; subst. cbn [locate]. now rewrite Nat.eqb_refl.
  - inversion D; subst. cbn [locate]. cbn [nth_error] in N.
    destruct (k =? j) eqn:E.
    + apply Nat.eqb_eq in E as ->. contradiction (H1 (nth_error_In _ _ N)).
    + cbn [nth_error] in N. now rewrite (IH i H2 N).
Qed.

Lemma value_at rs env i r a :
  NoDup (map name rs) -> nth_error rs i = Some r ->
  nth_error (solve_open rs) i = Some a ->
  at_value (valuation rs env) (name r) = eval (at_value env) a.
Proof.
  intros N R A. unfold valuation. rewrite solve_zip,lookup_zip by
    now rewrite length_map,open_length.
  unfold key_index. rewrite (@locate_at (map name rs) (name r) i);
    auto; [unfold extend; now rewrite A|now rewrite nth_error_map,R].
Qed.

Definition head_body r rs env :=
  subst_env 1 (at_value env) (outer_body r rs [] (solve_open_context rs [name r])).

Lemma value_head r rs env :
  closed_env (at_value env) ->
  value (r::rs) env (name r) = scalar (even_rank r) (head_body r rs env).
Proof.
  intro C. unfold value,valuation,solve,open_table,solve_open.
  cbn [solve_open_context map combine app get at_value].
  rewrite Nat.eqb_refl. apply scalar_eval,C.
Qed.

Theorem inferred_correct rs env r :
  NoDup (map name rs) -> In r rs -> row_closed r -> closed_env (at_value env) ->
  let a := value rs env (name r) in let b := heads rs env r in
  entailment_certificate a b (fst (inferred r rs env)) /\
  entailment_certificate b a (snd (inferred r rs env)).
Proof.
  intros N I R C; cbv zeta.
  apply In_nth_error in I as [i I].
  assert (L : i < length (solve_open rs)).
  { rewrite open_length. apply nth_error_Some. congruence. }
  destruct (nth_error (solve_open rs) i) as [f|] eqn:F;
    [|apply nth_error_None in F; lia].
  unfold inferred,value.
  rewrite (@value_at rs env i r f N I F).
  assert (E : forall a, constants_closed a ->
    eval_expr a (valuation rs env) =
    eval (extend (rev (solve_open rs)) (at_value env)) (encode (rev (map name rs)) a)).
  {
    intros a H. unfold eval_expr. symmetry. apply eval_encode; auto.
    intros k. symmetry. now apply reverse_lookup.
  }
  unfold heads. rewrite E by exact R.
  set (rs' := encode_rows (rev (map name rs)) rs).
  assert (H : solve_open rs = optimized_eliminate rs').
  { unfold rs',solve_open. now rewrite solve_open_context_eliminate,app_nil_r. }
  rewrite H in F. rewrite H.
  assert (T : nth_error rs' i = Some (even_rank r,encode (rev (map name rs)) (rhs r))).
  { unfold rs',encode_rows. now rewrite nth_error_map,I. }
  pose proof (@optimized_row_unfold rs' i (even_rank r) (encode (rev (map name rs)) (rhs r)) f (at_value env) T F C) as Opt. cbv zeta in Opt.
  destruct (formula_eqb (eval (at_value env) f)
     (eval (extend (rev (optimized_eliminate rs')) (at_value env))
       (encode (rev (map name rs)) (rhs r)))) eqn:Q.
  - apply formula_eqb_spec in Q. rewrite <- Q.
    split; apply identity_correct,scoped_env,C.
  - destruct Opt as [W|[b [B [A Z]]]].
    + now apply formula_eqb_spec in W; rewrite W in Q.
    + now rewrite Z,A; apply unfold_pair_correct.
Qed.

Theorem infer_bound_correct r rs env c p :
  scoped 0 c = true -> closed_env (at_value env) ->
  let b := head_body r rs env in
  let a := value (r::rs) env (name r) in
  (if even_rank r
   then entailment_permutation c (inst b c) p
   else entailment_permutation (inst b c) c p) ->
  if even_rank r
  then entailment_certificate c a (infer_bound r rs env c p)
  else entailment_certificate a c (infer_bound r rs env c p).
Proof.
  intros C E; cbv zeta.
  rewrite value_head by exact E. unfold infer_bound; fold (head_body r rs env).
  set (b:=head_body r rs env).
  assert (S : scoped 1 b = true) by (apply scoped_env,E).
  unfold scalar. destruct (uses 0 b) eqn:U.
  - destruct (formula_eqb b (FVar 0)) eqn:Q.
    + destruct (even_rank r); intros _;
        [apply reorder_correct; eapply certifies_change; [apply perm_swap|]|];
        try apply certifies_as_perm; apply checked_leaf;
        [unfold closed_seq; cbn [forallb scoped]; now rewrite scoped_dual,C|apply sTop|
         unfold closed_seq; cbn [forallb scoped dual]; now rewrite C|apply sTop].
    + unfold bound_scalar. destruct (even_rank r); cbn [binder];
        auto using coind_tree_correct,ind_tree_correct.
  - rewrite one_plug by reflexivity.
    rewrite (inst_same_unused b c S U).
    now destruct (even_rank r); apply reorder_correct.
Qed.

Print Assumptions inferred_correct.
Print Assumptions infer_bound_correct.

Lemma plug_bound_id f : forall d xs, scoped d f = true -> plug d xs f = f.
Proof.
  induction f; intros d xs C; cbn [plug scoped] in *; try reflexivity.
  - now rewrite C.
  - apply andb_true_iff in C as [A B]; now rewrite (IHf1 d xs A),(IHf2 d xs B).
  - apply andb_true_iff in C as [A B]; now rewrite (IHf1 d xs A),(IHf2 d xs B).
  - apply andb_true_iff in C as [A B]; now rewrite (IHf1 d xs A),(IHf2 d xs B).
  - apply andb_true_iff in C as [A B]; now rewrite (IHf1 d xs A),(IHf2 d xs B).
  - now rewrite IHf.
  - now rewrite IHf.
Qed.

Lemma subst_shift f e : closed_env e -> forall cut n amount,
  subst_env (cut+n+amount) e (lift_free cut amount f) =
  lift_free cut amount (subst_env (cut+n) e f).
Proof.
  intro C. induction f; intros d n a; cbn [lift_free subst_env];
    try reflexivity; try solve [rewrite IHf1,IHf2; reflexivity];
    try solve [f_equal; exact (IHf (S d) n a)].
  destruct (i <? d) eqn:D.
  - apply Nat.ltb_lt in D as I.
    assert (E : (i <? d+n) = true) by (apply Nat.ltb_lt; lia).
    assert (F : (i <? d+n+a) = true) by (apply Nat.ltb_lt; lia).
    cbn [subst_env]. rewrite E,F. cbn [lift_free]. now rewrite D.
  - apply Nat.ltb_ge in D as I.
    destruct (i <? d+n) eqn:E; cbn [subst_env lift_free].
    + apply Nat.ltb_lt in E. assert (F : (i+a <? d+n+a) = true) by (apply Nat.ltb_lt; lia).
      now rewrite F,D.
    + apply Nat.ltb_ge in E. assert (F : (i+a <? d+n+a) = false) by (apply Nat.ltb_ge; lia).
      rewrite F,lift_opaque by (apply scoped_weaken with (d:=0); [lia|apply C]).
      now replace (i+a-(d+n+a)) with (i-(d+n)) by lia.
Qed.

Lemma plug_specialize f e : closed_env e -> forall d n xs,
  subst_env (d+n) e (plug d xs f) =
  plug d (map (subst_env n e) xs) (subst_env (d+length xs+n) e f).
Proof.
  intro C; induction f; intros d n xs; cbn [plug subst_env]; try reflexivity;
    try solve [rewrite IHf1,IHf2; reflexivity];
    try solve [f_equal; exact (IHf (S d) n xs)].
  destruct (i <? d) eqn:D.
  - assert (I : i < d) by now apply Nat.ltb_lt.
    assert (A : (i <? d+n) = true) by (apply Nat.ltb_lt; lia).
    assert (B : (i <? d+length xs+n) = true) by (apply Nat.ltb_lt; lia).
    cbn [subst_env]; rewrite A,B. cbn [plug]. now rewrite D.
  - assert (I : d <= i) by now apply Nat.ltb_ge.
    destruct (nth_error xs (i-d)) as [x|] eqn:L.
    + assert (K : i-d < length xs) by (apply nth_error_Some; congruence).
      assert (B : (i <? d+length xs+n) = true) by (apply Nat.ltb_lt; lia).
      rewrite B. cbn [plug]. rewrite D,nth_error_map,L.
      replace (d+n) with (0+n+d) by lia. now apply subst_shift.
    + apply nth_error_None in L as W.
      destruct (i <? d+length xs+n) eqn:B.
      * assert (K : i < d+length xs+n) by now apply Nat.ltb_lt.
        assert (A : (i-length xs <? d+n) = true) by (apply Nat.ltb_lt; lia).
        cbn [subst_env plug]. now rewrite A,D,nth_error_map,L,length_map.
      * assert (K : d+length xs+n <= i) by now apply Nat.ltb_ge.
        assert (A : (i-length xs <? d+n) = false) by (apply Nat.ltb_ge; lia).
        rewrite plug_bound_id by (apply scoped_weaken with (d:=0); [lia|apply C]).
        cbn [subst_env]. rewrite A. f_equal; lia.
Qed.

Lemma specialize_identity_test d b e : 0 < d -> closed_env e ->
  formula_eqb (subst_env d e b) (FVar 0) = formula_eqb b (FVar 0).
Proof.
  intros D C. destruct (formula_eqb b (FVar 0)) eqn:E.
  - apply formula_eqb_spec in E as ->.
    cbn [subst_env]. apply Nat.ltb_lt in D. now rewrite D,formula_eqb_refl.
  - destruct (formula_eqb (subst_env d e b) (FVar 0)) eqn:F; [|reflexivity].
    apply formula_eqb_spec in F. destruct b; cbn [subst_env] in F; try discriminate.
    destruct (i <? d) eqn:L.
    + inversion F; subst. now rewrite formula_eqb_refl in E.
    + pose proof (C (i-d)) as K. now rewrite F in K.
Qed.

Lemma scalar_specialize d greatest b e : closed_env e ->
  subst_env d e (scalar greatest b) = scalar greatest (subst_env (S d) e b).
Proof.
  intro C. unfold scalar.
  rewrite (uses_subst_env b C) by lia. destruct (uses 0 b).
  - rewrite specialize_identity_test by (auto; lia).
    destruct (formula_eqb b (FVar 0)),greatest; reflexivity.
  - exact (plug_specialize b C 0 d [FZero]).
Qed.

Lemma optimize_specialize rs e : closed_env e -> forall d,
  map (subst_env d e) (optimized_eliminate rs) =
  optimized_eliminate (map (fun '(s,b) => (s,subst_env (length rs+d) e b)) rs).
Proof.
  intro C; induction rs as [|[s b] rs IH]; intro d; [reflexivity|].
  cbn [optimized_eliminate map length].
  set (inner := optimized_eliminate rs).
  set (a:=scalar s (plug 0 (rev inner) b)).
  replace (S (length rs)+d) with (length rs+S d) by lia.
  rewrite <- (IH (S d)). fold inner.
  assert (A : subst_env d e a =
    scalar s (plug 0 (rev (map (subst_env (S d) e) inner))
      (subst_env (length rs+S d) e b))).
  {
    unfold a. rewrite scalar_specialize by exact C.
    rewrite <- map_rev. replace (length rs) with (length (rev inner)) at 1 by
      (unfold inner; now rewrite length_rev,optimized_length).
    apply f_equal. exact (plug_specialize b C 0 (S d) (rev inner)).
  }
  cbn [map]. rewrite <- A. f_equal. rewrite !map_map.
  apply map_ext. intro f. exact (plug_specialize f C 0 d [a]).
Qed.

Lemma locate_none ks k : locate k ks = None <-> ~ In k ks.
Proof.
  induction ks as [|j ks IH]; cbn [locate In]; [tauto|].
  destruct (k =? j) eqn:E.
  - apply Nat.eqb_eq in E as ->; split; [discriminate|intros N; exfalso; auto].
  - apply Nat.eqb_neq in E.
    destruct (locate k ks); cbn in *; firstorder congruence.
Qed.

Lemma locate_some_index ks k j : locate k ks = Some j -> j < length ks.
Proof.
  revert j; induction ks as [|i ks IH]; intros j E; try discriminate.
  cbn [locate] in E; destruct (k =? i).
  - inversion E; subst; cbn; lia.
  - destruct (locate k ks) as [n|] eqn:L; [|discriminate].
    inversion E; subst; pose proof (IH n eq_refl); cbn; lia.
Qed.

Lemma locate_append ks rest k :
  locate k (ks++rest) =
  match locate k ks with Some i => Some i | None => option_map (Nat.add (length ks)) (locate k rest) end.
Proof.
  induction ks as [|j ks IH]; cbn [app locate length].
  - destruct (locate k rest); reflexivity.
  - destruct (k =? j); [reflexivity|]. rewrite IH.
    now destruct (locate k ks), (locate k rest).
Qed.

Lemma specialize_encoded_head ks k c env a :
  constants_closed a ->
  subst_env (length ks) (consenv c (at_value env)) (encode (ks++[k]) a) =
  subst_env (length ks) (at_value ((k,c)::env)) (encode ks a).
Proof.
  intro C; induction a; cbn [encode subst_env constants_closed] in *.
  - now rewrite !subst_env_id by (eapply scoped_weaken; [apply Nat.le_0_l|exact C]).
  - rewrite locate_append. destruct (locate k0 ks) eqn:L.
    + pose proof (@locate_some_index ks k0 n L) as K. apply Nat.ltb_lt in K.
      cbn [subst_env]. now rewrite K.
    + cbn [at_value get locate]. destruct (k0 =? k) eqn:E.
      * cbn [option_map subst_env]. rewrite Nat.add_0_r,Nat.ltb_irrefl,Nat.sub_diag.
        assert (Below : (length ks+k0 <? length ks) = false) by (apply Nat.ltb_ge; lia).
        rewrite Below. replace (length ks+k0-length ks) with k0 by lia. now rewrite E.
      * cbn [option_map subst_env]. rewrite length_app. cbn [length].
        assert (P : (length ks+1+k0 <? length ks) = false) by (apply Nat.ltb_ge; lia).
        assert (Q : (length ks+k0 <? length ks) = false) by (apply Nat.ltb_ge; lia).
        rewrite P,Q. replace (length ks+1+k0-length ks) with (S k0) by lia.
        replace (length ks+k0-length ks) with k0 by lia. now rewrite E.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
Qed.

Lemma specialize_open_head rs k c env :
  Forall row_closed rs ->
  scoped 0 c = true -> closed_env (at_value env) ->
  map (eval (consenv c (at_value env))) (solve_open_context rs [k]) =
  map (eval (at_value ((k,c)::env))) (solve_open rs).
Proof.
  intros R C E. unfold solve_open.
  rewrite !solve_open_context_eliminate,app_nil_r.
  unfold eval. rewrite !optimize_specialize by
    (first [now apply closed_consenv|intros i; cbn [at_value get]; now destruct (i =? k)]).
  f_equal. unfold encode_rows; rewrite !map_map,!length_map.
  rewrite !Nat.add_0_r. rewrite <- (length_map name rs), <- (length_rev (map name rs)).
  apply map_ext_in. intros r T.
  f_equal. apply specialize_encoded_head. now apply Forall_forall with (x:=r) in R.
Qed.

Lemma solve_cons r rs env :
  Forall row_closed rs -> closed_env (at_value env) ->
  let a := value (r::rs) env (name r) in
  solve (r::rs) env = (name r,a)::solve rs ((name r,a)::env).
Proof.
  intros R C; cbv zeta.
  rewrite !solve_zip. unfold solve_open at 1.
  cbn [solve_open_context map combine].
  set (body := outer_body r rs [] (solve_open_context rs [name r])).
  set (a := scalar (even_rank r) body).
  assert (A : value (r::rs) env (name r) = eval (at_value env) a).
  { unfold value,valuation,solve,open_table,solve_open.
    cbn [at_value get app combine map solve_open_context]. now rewrite Nat.eqb_refl. }
  rewrite A. f_equal. f_equal.
  rewrite map_map.
  assert (P : forall f, eval (at_value env) (plug 0 [a] f) =
             eval (consenv (eval (at_value env) a) (at_value env)) f).
  {
    intro f; unfold eval. rewrite eval_plug by exact C.
    apply subst_env_ext,extend_single.
  }
  rewrite (map_ext _ _ P).
  now apply specialize_open_head; [exact R|apply scoped_env|exact C].
Qed.

Lemma extend_after fs e i : length fs <= i ->
  extend fs e i = e (i-length fs).
Proof.
  intros I. unfold extend.
  assert (N : nth_error fs i = None) by now apply nth_error_None.
  now rewrite N.
Qed.

Lemma extend_map_nth fs env i : i < length fs ->
  extend fs env i = nth i (map (eval env) fs) FZero.
Proof.
  intro I. change (extend fs env i = nth i (map (eval env) fs) (eval env FZero)).
  unfold extend. rewrite (map_nth (eval env) fs FZero i).
  destruct (nth_error fs i) as [f|] eqn:E.
  - now rewrite (nth_error_nth fs i FZero E).
  - apply nth_error_None in E; lia.
Qed.

Lemma open_context_length rs p : length (solve_open_context rs p) = length rs.
Proof. rewrite solve_open_context_eliminate,optimized_length; apply length_map. Qed.

Lemma closed_prepend k a env :
  scoped 0 a = true -> closed_env (at_value env) -> closed_env (at_value ((k,a)::env)).
Proof.
  intros A E i; cbn [at_value get]. now destruct (i =? k).
Qed.

Theorem head_body_apply r rs env c :
  NoDup (map name rs) -> Forall row_closed rs -> row_closed r ->
  closed_env (at_value env) -> scoped 0 c = true ->
  inst (head_body r rs env) c = eval_expr (rhs r) (valuation rs ((name r,c)::env)).
Proof.
  intros N R H E C.
  unfold head_body; rewrite eval_binder_body by exact E.
  unfold outer_body. cbn [map rev]; rewrite app_nil_r.
  set (inner := rev (solve_open_context rs [name r])).
  set (ks := rev (map name rs)).
  set (e := consenv c (at_value env)).
  assert (CE : closed_env e) by now apply closed_consenv.
  rewrite eval_plug by exact CE.
  fold (eval (extend inner e) (encode (ks++[name r]) (rhs r))).
  unfold eval_expr. apply eval_encode; [exact H|].
  intro k.
  rewrite reverse_lookup by exact N. fold ks.
  set (rest := rev (solve_open rs)).
  assert (I : length inner = length ks).
  { unfold inner,ks. now rewrite !length_rev,open_context_length,length_map. }
  assert (J : length rest = length ks).
  { unfold rest,ks. now rewrite !length_rev,open_length,length_map. }
  unfold key_index; rewrite locate_append.
  destruct (locate k ks) eqn:L.
  - assert (P : n < length ks) by (eapply locate_some_index; exact L).
    rewrite !extend_map_nth by lia.
    unfold inner,rest,e; rewrite !map_rev, (@specialize_open_head rs (name r) c env R C E).
    reflexivity.
  - cbn [locate]. rewrite (@extend_after rest (at_value ((name r,c)::env)) (length ks+k)) by lia.
    rewrite J. replace (length ks+k-length ks) with k by lia.
    cbn [at_value get]. destruct (k =? name r) eqn:A.
    + cbn [option_map]. rewrite extend_after by lia.
      rewrite I,Nat.add_0_r,Nat.sub_diag. reflexivity.
    + cbn [option_map]. rewrite length_app; cbn [length].
      rewrite extend_after by lia. rewrite I.
      replace (length ks+1+k-length ks) with (S k) by lia. reflexivity.
Qed.

Lemma valuation_cons r rs env :
  NoDup (map name (r::rs)) -> Forall row_closed rs -> closed_env (at_value env) ->
  forall i,
    at_value (valuation (r::rs) env) i =
    at_value (valuation rs ((name r,value (r::rs) env (name r))::env)) i.
Proof.
  intros N R C i. unfold valuation at 1 2.
  rewrite (@solve_cons r rs env R C).
  set (a := value (r::rs) env (name r)).
  set (vals := solve rs ((name r,a)::env)).
  change (get FZero (((name r,a)::vals)++env) i =
          get FZero (vals++[(name r,a)]++env) i).
  rewrite (app_assoc vals [(name r,a)] env).
  apply lookup_permutation.
  - rewrite <- (app_nil_r vals) at 1. apply Permutation_middle.
  - cbn [map fst]. unfold vals. rewrite solve_keys; exact N.
Qed.

Print Assumptions head_body_apply.
Print Assumptions valuation_cons.
