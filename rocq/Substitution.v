(** Simultaneous substitution of closed parameters into a body under [d]
    binders. All identities use pointwise reasoning by structural induction. *)
From Coq Require Import Bool Arith.PeanoNat Lia.
Require Import Kernel.
Set Implicit Arguments.

Lemma dual_involutive a : dual (dual a) = a.
Proof. induction a; cbn; rewrite ?IHa, ?IHa1, ?IHa2, ?Bool.negb_involutive; auto. Qed.
Lemma scoped_dual d a : scoped d (dual a) = scoped d a.
Proof. revert d; induction a; cbn; intros d; now rewrite ?IHa, ?IHa1, ?IHa2. Qed.

Lemma dual_subst_closed a : forall d c,
  dual (subst_closed d c a) = subst_closed d (dual c) (dual a).
Proof.
  induction a; intros d c; cbn; rewrite ?IHa1, ?IHa2, ?IHa; auto.
  destruct (i ?= d); reflexivity.
Qed.

Lemma dual_inst b c : dual (inst b c) = inst (dual b) (dual c).
Proof. apply dual_subst_closed. Qed.

Lemma scoped_weaken a : forall d e, d <= e -> scoped d a = true -> scoped e a = true.
Proof.
  induction a; intros d e DE H; cbn in *; auto.
  - apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
  - apply andb_true_iff in H as [L R]; apply andb_true_iff; eauto.
  - apply andb_true_iff in H as [L R]; apply andb_true_iff; eauto.
  - apply andb_true_iff in H as [L R]; apply andb_true_iff; eauto.
  - apply andb_true_iff in H as [L R]; apply andb_true_iff; eauto.
  - eapply IHa; [apply le_n_S; exact DE|exact H].
  - eapply IHa; [apply le_n_S; exact DE|exact H].
Qed.

Lemma subst_closed_id a : forall d c, scoped d a = true -> subst_closed d c a = a.
Proof.
  induction a; intros d c H; cbn in *; try reflexivity.
  { apply Nat.ltb_lt in H; apply Nat.compare_lt_iff in H; now rewrite H. }
  all: try (apply andb_true_iff in H as [L R]; now rewrite IHa1, IHa2).
  all: now rewrite IHa.
Qed.

Definition consenv (c : formula) (env : nat -> formula) (i : nat) :=
  match i with 0 => c | S j => env j end.

Fixpoint subst_env (d : nat) (env : nat -> formula) (a : formula) : formula :=
  match a with
  | FVar i => if i <? d then FVar i else env (i - d)
  | FPar b c => FPar (subst_env d env b) (subst_env d env c)
  | FTensor b c => FTensor (subst_env d env b) (subst_env d env c)
  | FPlus b c => FPlus (subst_env d env b) (subst_env d env c)
  | FWith b c => FWith (subst_env d env b) (subst_env d env c)
  | FMu b => FMu (subst_env (S d) env b)
  | FNu b => FNu (subst_env (S d) env b)
  | _ => a
  end.

Lemma scoped_env d env a : (forall i, scoped 0 (env i) = true) ->
  scoped d (subst_env d env a) = true.
Proof.
  intro C; revert d; induction a; intros d; cbn [subst_env scoped]; try reflexivity.
  { destruct (i <? d) eqn:E; [exact E|].
    eapply scoped_weaken; [apply Nat.le_0_l|apply C]. }
  all: now rewrite ?IHa1, ?IHa2, ?IHa.
Qed.

Lemma subst_env_id d env a : scoped d a = true -> subst_env d env a = a.
Proof.
  revert d; induction a; intros d H; cbn [subst_env scoped] in *; try reflexivity.
  { now rewrite H. }
  all: try (apply andb_true_iff in H as [L R]; now rewrite IHa1, IHa2).
  all: now rewrite IHa.
Qed.

Lemma remove_env_binder (env : nat -> formula) (C : forall i, scoped 0 (env i) = true) a :
  forall d c, subst_closed d c (subst_env (S d) env a) = subst_env d (consenv c env) a.
Proof.
  induction a; intros d c; cbn [subst_env subst_closed]; try reflexivity.
  { destruct (i <? d) eqn:L.
    + apply Nat.ltb_lt in L.
      assert (K : (i <? S d) = true) by (apply Nat.ltb_lt; lia).
      rewrite K. cbn [subst_closed]. apply Nat.compare_lt_iff in L. now rewrite L.
    + apply Nat.ltb_ge in L. destruct (Nat.eq_dec i d) as [->|N].
      * assert (K : (d <? S d) = true) by (apply Nat.ltb_lt; lia).
        rewrite K, Nat.sub_diag; cbn [subst_closed consenv]. now rewrite Nat.compare_refl.
      * assert (K : (i <? S d) = false) by (apply Nat.ltb_ge; lia).
        rewrite K, subst_closed_id.
        -- replace (i-d) with (S (i-S d)) by lia; reflexivity.
        -- eapply scoped_weaken; [apply Nat.le_0_l|apply C]. }
  all: now rewrite ?IHa1, ?IHa2, ?IHa.
Qed.

Lemma inst_env env b c : (forall i, scoped 0 (env i) = true) ->
  inst (subst_env 1 env b) c = subst_env 0 (consenv c env) b.
Proof. intro C; apply remove_env_binder; assumption. Qed.

Lemma unary_env b c : scoped 1 b = true ->
  subst_env 0 (consenv c (fun _ => FZero)) b = inst b c.
Proof.
  intro C. rewrite <-inst_env by reflexivity. now rewrite subst_env_id.
Qed.

Lemma scoped_inst b c : scoped 1 b = true -> scoped 0 c = true ->
    scoped 0 (inst b c) = true.
Proof.
  intros B C. rewrite <-unary_env by assumption. apply scoped_env; intros [|i]; auto.
Qed.

Print Assumptions inst_env.
