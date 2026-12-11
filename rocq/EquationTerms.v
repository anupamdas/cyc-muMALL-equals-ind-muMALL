(** Scalar elimination of finite positive equation systems. The syntax of a
    solution is an ordinary muMALL formula. The associated unfolding lemma
    produces a derivation in each direction. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Substitution MuFunctor.
Import ListNotations.
Set Implicit Arguments.

Fixpoint lift_free (depth amount : nat) (a : formula) : formula :=
  match a with
  | FVar i => if i <? depth then FVar i else FVar (i+amount)
  | FPar b c => FPar (lift_free depth amount b) (lift_free depth amount c)
  | FTensor b c => FTensor (lift_free depth amount b) (lift_free depth amount c)
  | FPlus b c => FPlus (lift_free depth amount b) (lift_free depth amount c)
  | FWith b c => FWith (lift_free depth amount b) (lift_free depth amount c)
  | FMu b => FMu (lift_free (S depth) amount b)
  | FNu b => FNu (lift_free (S depth) amount b)
  | _ => a
  end.

Lemma lift_scoped a : forall d k n, scoped n a = true ->
  scoped (n+k) (lift_free d k a) = true.
Proof.
  induction a; intros d k n H; cbn [lift_free scoped] in *; auto.
  all: try solve [destruct (i <? d); cbn; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia].
  all: try (apply andb_true_iff in H as [L R]; now rewrite IHa1,IHa2).
  all: exact (IHa (S d) k (S n) H).
Qed.

Lemma lift_opaque a : forall d k, scoped d a = true -> lift_free d k a = a.
Proof.
  induction a; intros d k H; cbn [lift_free scoped] in *; auto.
  all: try solve [now rewrite H].
  all: try (apply andb_true_iff in H as [L R]; now rewrite IHa1,IHa2).
  all: now rewrite IHa.
Qed.

(** Substitute for the innermost free variables, retaining the others.
    A substitution may itself contain free variables. *)
Fixpoint plug (depth : nat) (xs : list formula) (a : formula) : formula :=
  match a with
  | FVar i => if i <? depth then FVar i else
        match nth_error xs (i-depth) with
        | Some b => lift_free 0 depth b
        | None => FVar (i-length xs)
        end
  | FPar b c => FPar (plug depth xs b) (plug depth xs c)
  | FTensor b c => FTensor (plug depth xs b) (plug depth xs c)
  | FPlus b c => FPlus (plug depth xs b) (plug depth xs c)
  | FWith b c => FWith (plug depth xs b) (plug depth xs c)
  | FMu b => FMu (plug (S depth) xs b)
  | FNu b => FNu (plug (S depth) xs b)
  | _ => a
  end.

Lemma plug_scoped a : forall d xs k,
  scoped (d+length xs+k) a = true ->
  forallb (scoped k) xs = true ->
  scoped (d+k) (plug d xs a) = true.
Proof.
  induction a; intros d xs k H W; cbn [plug scoped] in *; auto.
  all: try (apply andb_true_iff in H as [L R]; now rewrite (IHa1 d xs k L W),(IHa2 d xs k R W)).
  all: try solve [exact (IHa (S d) xs k H W)].
  apply Nat.ltb_lt in H. destruct (i <? d) eqn:I.
    + apply Nat.ltb_lt in I. apply Nat.ltb_lt; lia.
    + apply Nat.ltb_ge in I. destruct (nth_error xs (i-d)) as [x|] eqn:X.
      * eapply nth_error_In in X. apply forallb_forall with (x:=x) in W; auto.
        rewrite Nat.add_comm. now apply lift_scoped.
      * apply nth_error_None in X. apply Nat.ltb_lt; lia.
Qed.

Definition equation_list := list (bool * formula).
Definition binder (greatest : bool) (b : formula) := if greatest then FNu b else FMu b.

(** Rows are ordered outermost first. In each right-hand side, free
    variable 0 is the innermost row. A free index at or beyond the length
    of the system is an external parameter. *)
Fixpoint eliminate (rows : equation_list) : list formula :=
  match rows with
  | [] => []
  | (greatest,a)::rest =>
     let inner := eliminate rest in
     let fp := binder greatest (plug 0 (rev inner) a) in
     fp :: map (plug 0 [fp]) inner
  end.

Lemma eliminate_length rows : length (eliminate rows) = length rows.
Proof. induction rows as [|[s a] rows IH]; cbn [eliminate length]; now rewrite ?length_map,?IH. Qed.

Theorem eliminate_scoped rows p :
  forallb (fun row => scoped (length rows+p) (snd row)) rows = true ->
  forallb (scoped p) (eliminate rows) = true.
Proof.
  revert p; induction rows as [|[s a] rest IH]; intros p W; [reflexivity|].
  cbn [eliminate forallb length snd] in *.
  apply andb_true_iff in W as [A R].
  assert (H : forallb (scoped (S p)) (eliminate rest) = true).
  { apply IH. now rewrite Nat.add_succ_r. }
  assert (B : scoped (S p) (plug 0 (rev (eliminate rest)) a) = true).
  { apply (@plug_scoped a 0 (rev (eliminate rest)) (S p)).
    - rewrite length_rev,eliminate_length,Nat.add_succ_r; exact A.
    - apply forallb_forall. intros f F; apply in_rev in F.
      now apply forallb_forall with (x:=f) in H. }
  assert (C : scoped p (binder s (plug 0 (rev (eliminate rest)) a)) = true)
    by (destruct s; exact B).
  rewrite C. cbn. apply forallb_forall. intros q Q; apply in_map_iff in Q as [f [<- F]].
  apply (@plug_scoped f 0 [binder s (plug 0 (rev (eliminate rest)) a)] p); [now apply forallb_forall with (x:=f) in H|].
  cbn [forallb]. now rewrite C.
Qed.

Definition closed_env (env : nat -> formula) := forall i, scoped 0 (env i) = true.
Definition eval (env : nat -> formula) := subst_env 0 env.
Definition extend (xs : list formula) (env : nat -> formula) i :=
  match nth_error xs i with
  | Some b => eval env b
  | None => env (i-length xs)
  end.

Lemma extend_closed xs env : closed_env env -> closed_env (extend xs env).
Proof.
  intros C i. unfold extend, eval. destruct (nth_error xs i); auto using scoped_env.
Qed.

Lemma subst_env_ext a d env env' :
  (forall i, env i = env' i) -> subst_env d env a = subst_env d env' a.
Proof.
  revert d; induction a; intros d E; cbn [subst_env]; try congruence.
  destruct (i <? d); auto.
  all: now rewrite ?IHa, ?IHa1, ?IHa2.
Qed.

Lemma subst_env_lift a env : closed_env env -> forall d n,
  subst_env (d+n) env (lift_free d n a) = lift_free d n (subst_env d env a).
Proof.
  intro C; induction a; intros d n; cbn [lift_free subst_env]; auto; try congruence.
  all: try solve [now rewrite ?IHa1, ?IHa2].
  all: try solve [f_equal; exact (IHa (S d) n)].
  destruct (i <? d) eqn:E; cbn [subst_env lift_free].
  - assert (H : (i <? d+n) = true) by (apply Nat.ltb_lt; apply Nat.ltb_lt in E; lia).
    now rewrite E,H.
  - assert (H : (i+n <? d+n) = false) by (apply Nat.ltb_ge; apply Nat.ltb_ge in E; lia).
    rewrite H, lift_opaque by (eapply scoped_weaken; [apply Nat.le_0_l|apply C]).
    f_equal; lia.
Qed.

Lemma eval_plug a : forall d xs env,
  closed_env env -> subst_env d env (plug d xs a) = subst_env d (extend xs env) a.
Proof.
  induction a; intros d xs env C; cbn [plug subst_env]; auto; try congruence.
  all: try solve [now rewrite ?IHa1, ?IHa2].
  all: try solve [f_equal; exact (IHa (S d) xs env C)].
  destruct (i <? d) eqn:E; cbn [subst_env].
  - now rewrite E.
  - unfold extend. destruct (nth_error xs (i-d)) as [x|] eqn:X.
    + change (subst_env (0+d) env (lift_free 0 d x) = eval env x).
      rewrite subst_env_lift by exact C. apply lift_opaque, scoped_env; exact C.
    + apply nth_error_None in X. apply Nat.ltb_ge in E.
      assert (H : (i-length xs <? d) = false) by (apply Nat.ltb_ge; lia).
      cbn [subst_env]; rewrite H. f_equal; lia.
Qed.

Lemma extend_fusion inner f env : closed_env env -> forall i,
    extend (rev inner) (extend [f] env) i =
    extend (rev (map (plug 0 [f]) inner) ++ [f]) env i.
Proof.
  intros C i; unfold extend at 1 3; rewrite <- map_rev, nth_error_app.
  destruct (i <? length (rev inner)) eqn:I.
  - rewrite length_map, I, nth_error_map.
    destruct (nth_error (rev inner) i) as [x|] eqn:X.
    + unfold eval. symmetry. now apply eval_plug.
    + apply nth_error_None in X; apply Nat.ltb_lt in I; lia.
  - rewrite length_map, I.
    assert (X : nth_error (rev inner) i = None) by (apply nth_error_None; now apply Nat.ltb_ge in I).
    rewrite X. unfold extend.
    destruct (nth_error [f] (i-length (rev inner))); auto.
    rewrite length_app,length_map. cbn [length]. f_equal; lia.
Qed.

Lemma extend_single f env : forall i,
   extend [f] env i = consenv (eval env f) env i.
Proof. intros [|[|i]]; unfold extend,consenv; cbn; now rewrite ?Nat.sub_0_r. Qed.

Lemma eval_binder_body env b A :
  closed_env env -> inst (subst_env 1 env b) A =
  subst_env 0 (consenv A env) b.
Proof. intros C; exact (@remove_env_binder env C b 0 A). Qed.

Import ProofTerms.

Lemma mu_out b : scoped 1 b = true -> Ent (FMu b) (inst b (FMu b)).
Proof.
  intro B. apply ent_ind; [exact B|now apply scoped_inst|].
  apply positive_inst; [exact B|now apply mu_pref].
Defined.

Definition mutual (a b : formula) : Type := (Ent a b * Ent b a)%type.

Lemma binder_unfold s b : scoped 1 b = true ->
  mutual (binder s b) (inst b (binder s b)).
Proof.
  intro C. destruct s; split; cbn [binder]; auto using nu_post,nu_pref,mu_pref,mu_out.
Defined.

(** The mutually derivable unfolding equations, with proof objects in Type.
    The nth hypothesis just identifies the row and the computed component. *)
Theorem eliminate_unfold : forall rows i s body result env,
  nth_error rows i = Some (s,body) ->
  nth_error (eliminate rows) i = Some result ->
  closed_env env ->
  mutual (eval env result) (eval (extend (rev (eliminate rows)) env) body).
Proof.
  induction rows as [|[sign a] rest IH]; intros [|i] s body result env R U C;
    try discriminate.
  - inversion R; inversion U; subst s body result; clear R U.
    cbn [eliminate rev]. set (inner := eliminate rest).
    set (f := binder sign (plug 0 (rev inner) a)).
    change (mutual (eval env f)
       (eval (extend (rev (map (plug 0 [f]) inner) ++ [f]) env) a)).
    set (B := subst_env 1 env (plug 0 (rev inner) a)).
    assert (E : eval env f = binder sign B) by (unfold eval,f,B; now destruct sign).
    rewrite E. replace (eval (extend (rev (map (plug 0 [f]) inner) ++ [f]) env) a)
      with (inst B (binder sign B)).
    + apply binder_unfold. now apply scoped_env.
    + rewrite <- E. unfold B. rewrite eval_binder_body by exact C.
      unfold eval. transitivity (subst_env 0 (extend [f] env) (plug 0 (rev inner) a)).
      { apply subst_env_ext. intro i. symmetry. apply extend_single. }
      rewrite eval_plug by now apply extend_closed.
      now apply subst_env_ext, extend_fusion.
  - cbn [eliminate nth_error] in R,U. rewrite nth_error_map in U.
    destruct (nth_error (eliminate rest) i) as [v|] eqn:V; try discriminate.
    inversion U; subst result; clear U.
    set (f := binder sign (plug 0 (rev (eliminate rest)) a)).
    cbn [eliminate rev]. fold f.
    unfold eval at 1. rewrite eval_plug by exact C.
    assert (CV : closed_env (extend [f] env)) by now apply extend_closed.
    pose proof (@IH i s body v (extend [f] env) R V CV) as D.
    unfold eval in D.
    rewrite (subst_env_ext body 0
      (extend (rev (eliminate rest)) (extend [f] env))
      (extend (rev (map (plug 0 [f]) (eliminate rest)) ++ [f]) env))
      in D by now apply extend_fusion.
    exact D.
Defined.

Print Assumptions eliminate_scoped.
Print Assumptions eliminate_unfold.

(** Once the chosen greatest equation is outermost, the coinduction
    premise is obtained by solving the inner equations at the coinvariant.
    The conclusion is an explicit proof term. *)
Theorem close_greatest_outer a rows env c :
  closed_env env -> scoped 0 c = true ->
  Ent c (eval (extend (rev (eliminate rows)) (extend [c] env)) a) ->
  Ent c (eval env (hd FZero (eliminate ((true,a)::rows)))).
Proof.
  intros C S U.
  change (Ent c (FNu (subst_env 1 env (plug 0 (rev (eliminate rows)) a)))).
  apply ent_coind; [now apply scoped_env|exact S|].
  rewrite eval_binder_body by exact C.
  assert (E : eval env c = c) by (apply subst_env_id; exact S).
  rewrite (subst_env_ext (plug 0 (rev (eliminate rows)) a) 0
           (consenv c env) (extend [c] env)) by (intro i; now rewrite extend_single,E).
  rewrite eval_plug by now apply extend_closed.
  exact U.
Defined.

Print Assumptions close_greatest_outer.
