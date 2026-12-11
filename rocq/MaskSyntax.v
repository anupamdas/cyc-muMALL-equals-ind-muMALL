(** Substitution laws for the formula masking used by the upper bound. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Substitution EquationTerms CompileEquations
               ProofBuildCorrect EquationSolverCorrect MarkedProfiles.
Import ListNotations.
Set Implicit Arguments.

Definition closed_mask (B : masking) :=
  Forall (fun kv => scoped 0 (snd kv) = true) B.

Lemma assigned_in B f c : assigned B f = Some c -> In (f,c) B.
Proof.
  induction B as [|[b a] B IH]; cbn [assigned]; [discriminate|].
  destruct (formula_eqb f b) eqn:E.
  - apply formula_eqb_spec in E as ->. injection 1 as <-. now left.
  - intro H; right; now apply IH.
Qed.

Lemma assigned_no_key B f : ~ In f (keys B) -> assigned B f = None.
Proof.
  intro N; destruct (assigned B f) as [v|] eqn:E; [|reflexivity].
  exfalso; apply N. unfold keys.
  apply in_map_iff. exists (f,v). split; [reflexivity|now apply assigned_in].
Qed.

Lemma assigned_scope B f p :
  closed_mask B -> assigned B f = Some p -> scoped 0 p = true.
Proof.
  intros C E. apply assigned_in in E.
  exact ((proj1 (Forall_forall _ _) C) (f,p) E).
Qed.

Lemma mask_scope B f : closed_mask B ->
  forall d, scoped d f = true -> scoped d (mask B f) = true.
Proof.
  intro C. induction f; intros d D; cbn [mask];
    try solve [destruct (assigned B _) eqn:E;
      [eapply scoped_weaken; [apply Nat.le_0_l|eapply assigned_scope; eauto]
      |cbn [scoped] in *; auto]].
  all: destruct (assigned B _) eqn:E;
    try solve [eapply scoped_weaken; [apply Nat.le_0_l|eapply assigned_scope; eauto]].
  all: cbn [scoped] in *; apply andb_true_iff in D as [A R]; now rewrite IHf1,IHf2.
Qed.

Lemma mask_nil f : mask [] f = f.
Proof. induction f; cbn [mask assigned]; congruence. Qed.

Lemma mask_head B a p : mask ((a,p)::B) a = p.
Proof. destruct a; cbn [mask assigned]; now rewrite formula_eqb_refl. Qed.

Ltac inspect_assignment B :=
  match goal with |- context [assigned B ?f] => destruct (assigned B f) eqn:? end.

Lemma mask_ext_self B a f : mask ((a,mask B a)::B) f = mask B f.
Proof.
  induction f; cbn [mask assigned];
    match goal with |- context [formula_eqb ?f a] =>
         destruct (formula_eqb f a) eqn:E
    end; try solve [apply formula_eqb_spec in E; subst a; reflexivity];
    inspect_assignment B; congruence.
Qed.

Lemma mask_smaller B a p f :
  formula_size f < formula_size a ->
  mask ((a,p)::B) f = mask B f.
Proof.
  induction f; intro L; cbn [mask assigned];
    match goal with |- context [formula_eqb ?f a] =>
        destruct (formula_eqb f a) eqn:E
    end; try solve [apply formula_eqb_spec in E; subst a; lia];
    inspect_assignment B; try reflexivity;
    cbn [formula_size] in L;
    try solve [rewrite IHf; [reflexivity|lia]];
    try solve [rewrite IHf1,IHf2; [reflexivity|lia|lia]].
Qed.

Lemma mask_variable_scope B a f :
  closed_mask B -> forall d, scoped d f = true ->
  scoped (S d) (mask_variable B a d f) = true.
Proof.
  intro C; induction f; intros d T; cbn [mask_variable];
    match goal with |- context [formula_eqb a ?f] =>
       destruct (formula_eqb a f)
    end;
    try solve [cbn [scoped]; apply Nat.ltb_lt; lia];
    match goal with |- context [assigned B ?f] => destruct (assigned B f) eqn:F end;
    try solve [eapply scoped_weaken; [apply Nat.le_0_l|eapply assigned_scope; eauto]];
    try solve [eapply scoped_weaken; [apply Nat.le_succ_diag_r|exact T]];
    try solve [cbn [scoped] in *; auto];
    cbn [scoped] in *; apply andb_true_iff in T as [L R]; now rewrite IHf1,IHf2.
Qed.

Lemma mask_variable_inst B a f p :
  closed_mask B -> forall d, scoped d f = true ->
  subst_closed d p (mask_variable B a d f) = mask ((a,p)::B) f.
Proof.
  intro C; induction f; intros d T; cbn [mask_variable mask assigned];
    match goal with |- context [formula_eqb a ?f] =>
       destruct (formula_eqb a f) eqn:E
    end.
  all: try solve [apply formula_eqb_spec in E; subst a; cbn [subst_closed];
                  now rewrite formula_eqb_refl,Nat.compare_refl].
  all: match type of E with formula_eqb ?A ?F = false =>
    assert (K : formula_eqb F A = false) by
      (apply Bool.not_true_iff_false; intros P; apply formula_eqb_spec in P;
       rewrite P in E; now rewrite formula_eqb_refl in E);
    rewrite K
  end.
  all: match goal with |- context [assigned ?B ?f] => destruct (assigned B f) eqn:H end;
    try solve [apply subst_closed_id; eapply scoped_weaken;
              [apply Nat.le_0_l|eapply assigned_scope; eauto]];
    cbn [subst_closed scoped] in *; auto.
  all: try solve [apply Nat.ltb_lt in T; now rewrite (proj2 (Nat.compare_lt_iff _ _) T)].
  all: try solve [f_equal; now apply IHf].
  all: apply andb_true_iff in T as [L R]; now rewrite IHf1,IHf2.
Qed.

Lemma scoped_drop_unused f :
  forall d, scoped (S d) f = true -> uses d f = false -> scoped d f = true.
Proof.
  induction f; intros d T U; cbn [scoped uses] in *; try reflexivity.
  - apply Nat.ltb_lt in T; apply Nat.eqb_neq in U; apply Nat.ltb_lt; lia.
  - apply andb_true_iff in T as [L R]; apply orb_false_iff in U as [A B]; now rewrite IHf1,IHf2.
  - apply andb_true_iff in T as [L R]; apply orb_false_iff in U as [A B]; now rewrite IHf1,IHf2.
  - apply andb_true_iff in T as [L R]; apply orb_false_iff in U as [A B]; now rewrite IHf1,IHf2.
  - apply andb_true_iff in T as [L R]; apply orb_false_iff in U as [A B]; now rewrite IHf1,IHf2.
  - now apply IHf.
  - now apply IHf.
Qed.

Lemma grows_at_occurrence f : forall d a,
  uses d f = true -> formula_size a <= formula_size (subst_closed d a f).
Proof.
  induction f; intros d a U; cbn [uses subst_closed] in *; try discriminate.
  all: try solve [apply Nat.eqb_eq in U as ->; rewrite Nat.compare_refl; lia].
  all: try solve [
    apply orb_true_iff in U as [L|R];
      [pose proof (IHf1 d a L)|pose proof (IHf2 d a R)]; cbn [formula_size]; lia].
  all: pose proof (IHf (S d) a U); cbn [formula_size]; lia.
Qed.

Lemma strict_grows_at_occurrence f d a :
  (forall i, f <> FVar i) ->
  uses d f = true -> formula_size a < formula_size (subst_closed d a f).
Proof.
  intros N U; destruct f; cbn [uses subst_closed] in *; try discriminate.
  all: try solve [exfalso; eapply N; reflexivity].
  all: try solve [
    apply orb_true_iff in U as [L|R];
      [pose proof (grows_at_occurrence _ _ a L)|pose proof (grows_at_occurrence _ _ a R)];
      cbn [formula_size]; lia].
  all: pose proof (grows_at_occurrence _ _ a U); cbn [formula_size]; lia.
Qed.

Lemma no_key_too_large B a f :
  (forall b, In b (keys B) -> formula_size b <= formula_size a) ->
  formula_size a < formula_size f -> assigned B f = None.
Proof. intros T L. apply assigned_no_key. intro I. specialize (T f I). lia. Qed.

Lemma no_key_open B f d :
  (forall b, In b (keys B) -> scoped 0 b = true) ->
  uses d f = true -> assigned B f = None.
Proof.
  intros Keys U. apply assigned_no_key; intro I.
  rewrite (@uses_scoped f 0 d (Keys f I) (Nat.le_0_l d)) in U. discriminate.
Qed.

Theorem mask_subst_small B a p f :
  closed_mask B ->
  (forall b, In b (keys B) -> scoped 0 b = true /\ formula_size b <= formula_size a) ->
  forall d, scoped (S d) f = true -> formula_size f < formula_size a ->
  mask ((a,p)::B) (subst_closed d a f) = subst_closed d p (mask B f).
Proof.
  intros C Keys. induction f; intros d W L;
    lazymatch type of W with scoped (S d) ?F = true => destruct (uses d F) eqn:U end.
  all: try solve [discriminate U].
  all: try solve [
    lazymatch type of U with uses ?d ?F = false =>
      let T := fresh "Unchanged" in
      pose proof (@scoped_drop_unused F d W U) as T;
      rewrite (@subst_closed_id F d a T),mask_smaller by exact L;
      symmetry; now apply subst_closed_id,mask_scope
    end].
  all: lazymatch type of U with uses ?d ?F = true =>
    assert (E : assigned B F = None) by
      (eapply no_key_open; [intros b I; exact (proj1 (Keys b I))|exact U])
    end.
  all: try solve [cbn [uses] in U; apply Nat.eqb_eq in U as ->;
      cbn [subst_closed]; rewrite Nat.compare_refl;
      rewrite mask_head; cbn [mask]; rewrite E; cbn [subst_closed];
      now rewrite Nat.compare_refl].
  all: lazymatch type of U with uses ?d ?F = true =>
    assert (Grown : formula_size a < formula_size (subst_closed d a F)) by
      (eapply strict_grows_at_occurrence; [intros i H; discriminate H|exact U]);
    assert (Big : assigned ((a,p)::B) (subst_closed d a F) = None) by
      (eapply no_key_too_large; [intros b [<-|I];
        [apply Nat.le_refl|exact (proj2 (Keys _ I))]|exact Grown])
    end.
  all: cbn [subst_closed] in Big.
  all: cbn [subst_closed mask]; rewrite Big,E; cbn [subst_closed];
    cbn [scoped formula_size] in W,L.
  all: try solve [apply andb_true_iff in W as [T R]; rewrite IHf1,IHf2; auto; lia].
  all: f_equal; apply IHf; auto; lia.
Qed.

Print Assumptions mask_variable_inst.
Print Assumptions mask_subst_small.
