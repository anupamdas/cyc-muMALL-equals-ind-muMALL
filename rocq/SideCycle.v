(** A branching cycle with a side formula. For every closed A the visitor's
    equations prove |- nu X.(A & X), A^perp. They carry the same principal
    thread through both rules. The finite proof takes A as coinvariant. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations.
Import ListNotations.
Set Implicit Arguments.


Lemma scoped_dual a d : scoped d (dual a) = scoped d a.
Proof. revert d; induction a; intro d; cbn; congruence. Qed.

Lemma scoped_weaken a d : scoped d a = true -> scoped (S d) a = true.
Proof.
  revert d; induction a; intros d H; cbn in *; try reflexivity.
  all: try (apply Nat.ltb_lt in H; change ((i <? S d) = true); apply Nat.ltb_lt; lia).
  all: try (apply andb_true_iff in H as [L R]; apply andb_true_iff; auto).
  all: auto.
Qed.

Lemma subst_below a d c : scoped d a = true -> subst_closed d c a = a.
Proof.
  revert d; induction a; intros d H; cbn in *; try reflexivity.
  all: try (apply Nat.ltb_lt, Nat.compare_lt_iff in H; now rewrite H).
  all: try (apply andb_true_iff in H as [L R]; rewrite (IHa1 _ L),(IHa2 _ R); reflexivity).
  all: now rewrite (IHa _ H).
Qed.

Definition body a := FWith a (FVar 0).
Definition greatest a := FNu (body a).
Definition row_s a := Equation [greatest a;dual a] CNu [1].
Definition row_t a := Equation [FWith a (greatest a);dual a] (CFin RWith) [2;0].
Definition row_b a := Equation [a;dual a] (CFin RAx) [].
Definition source a := [row_s a; row_t a; row_b a].

Lemma unfolding a c (H : scoped 0 a = true) : inst (body a) c = FWith a c.
Proof. cbn [inst body subst_closed]. now rewrite subst_below. Qed.

Lemma greatest_closed a (H : scoped 0 a = true) : scoped 0 (greatest a) = true.
Proof. cbn [greatest body scoped]. now rewrite scoped_weaken. Qed.

Ltac solve_ports :=
  repeat (apply Forall2_cons; [red; eexists; split; reflexivity | ]); constructor.
Ltac solve_scope H :=
  unfold closed_seq; cbn [forallb scoped]; rewrite ?scoped_dual, ?greatest_closed;
  cbn; rewrite ?H; reflexivity.

Theorem source_locally_correct a (H : scoped 0 a = true) : local_check (source a) 0 = true.
Proof.
  apply local_check_spec. split; [cbn [source length]; lia|].
  intros e [<- | [<- | [<- | []]]]; split.
  - unfold row_s; cbn [lhs]; solve_scope H.
  - exists [[FWith a (greatest a); dual a]]. split; [|solve_ports].
    change (cyclic_step CNu [FNu (body a);dual a] [[FWith a (greatest a);dual a]]).
    rewrite <- (@unfolding a (greatest a) H). apply csNu.
  - unfold row_t; cbn [lhs]; solve_scope H.
  - exists [[a;dual a];[greatest a;dual a]]. split; [apply csFinite; [discriminate|constructor]|solve_ports].
  - unfold row_b; cbn [lhs]; solve_scope H.
  - exists []; split; [apply csFinite; [discriminate|constructor]|constructor].
Qed.

Definition identity a := Leaf RAx [a;dual a].
Definition coinvariant_step a :=
  Unary (REx 0) [dual a; FWith a a]
    (Binary RWith [FWith a a; dual a] (identity a) (identity a)).
Definition convert a :=
  Binary (RCoind a) (lhs (row_s a)) (identity a) (coinvariant_step a).

Lemma identity_checked a (H : scoped 0 a = true) : check (identity a) = true.
Proof. apply check_local_spec; split; [solve_scope H|constructor]. Qed.

Lemma coinvariant_checked a (H : scoped 0 a = true) : check (coinvariant_step a) = true.
Proof.
  cbn [coinvariant_step check root]. rewrite (@identity_checked a H).
  repeat rewrite andb_true_r. apply andb_true_iff; split; apply check_local_spec; split.
  - solve_scope H.
  - exact (@sEx [] [] (dual a) (FWith a a)).
  - solve_scope H.
  - apply sWith.
Qed.

Theorem translate_source a (H : scoped 0 a = true) :
  local_check (source a) 0 = true /\
  root (convert a) = lhs (row_s a) /\ check (convert a) = true.
Proof.
  split; [now apply source_locally_correct|]. split; [reflexivity|].
  cbn [convert check root]. rewrite (@identity_checked a H), (@coinvariant_checked a H), !andb_true_r.
  apply check_local_spec; split.
  - cbn [row_s lhs]; solve_scope H.
  - change (step (RCoind a) [FNu (body a);dual a] [[a;dual a];[dual a;FWith a a]]).
    rewrite <- (@unfolding a a H). now apply sCoind.
Qed.

(** This recognizer can be used directly at the extracted entry point. *)
Definition recognize (g : sequent) : option tree :=
  match g with
  | [FNu (FWith a (FVar 0)); q] =>
      if scoped 0 a && formula_eqb (dual a) q then Some (convert a) else None
  | _ => None
  end.

Theorem recognize_source a (H : scoped 0 a = true) :
  recognize (lhs (row_s a)) = Some (convert a).
Proof.
  cbn [recognize lhs row_s greatest body]. rewrite H.
  now rewrite (proj2 (formula_eqb_spec _ _) eq_refl).
Qed.

(** Every infinite branch of the displayed equations visits the nu rule
    every other step. Position zero is a thread and its only unfolding is
    this nu. The argument quantifies over arbitrary branches. *)
Definition link a i k j :=
  exists e, nth_error (source a) i = Some e /\ nth_error (children e) k = Some j.

Lemma source_move a i k j : link a i k j ->
  (i=0 /\ k=0 /\ j=1) \/ (i=1 /\ k=0 /\ j=2) \/ (i=1 /\ k=1 /\ j=0).
Proof.
  intros [e [E K]].
  destruct i as [|[|[|i]]]; try (cbn in E; destruct i; discriminate).
  all: inversion E; subst e; destruct k as [|[|k]]; cbn in K;
    try (destruct k; discriminate); try discriminate; intuition congruence.
Qed.

Theorem source_progressing a (b port : nat -> nat)
    (edges : forall n, link a (b n) (port n) (b (S n))) :
  (forall n, exists e, nth_error (source a) (b n) = Some e /\
                       cyclic_parent e (port n) 0 = Some 0 /\ (e = row_s a \/ e = row_t a)) /\
  (forall n, exists m, n <= m /\ b m = 0).
Proof.
  assert (B : forall n, b n <> 2).
  { intros n. specialize (source_move (edges n)) as H; intuition congruence. }
  split; intro n; specialize (source_move (edges n)) as H.
  - destruct H as [[I [K J]] | [[I [K J]] | [I [K J]]]]; rewrite I, K;
      (eexists; split; [reflexivity | ]; split; try reflexivity; auto).
  - destruct H as [[I _] | [[_ [_ J]] | [_ [_ J]]]].
    + exists n; auto.
    + exfalso; now apply (B (S n)).
    + exists (S n); split; auto; lia.
Qed.

Print Assumptions translate_source.
Print Assumptions source_progressing.
Print Assumptions recognize_source.

Theorem recognize_sound g t : recognize g = Some t -> root t = g /\ check t = true.
Proof.
  intro R. unfold recognize in R.
  repeat match type of R with
  | (match ?x with _ => _ end = Some _) =>
      let E := fresh "E" in destruct x eqn:E; try discriminate
  end.
  injection R as <-.
  match goal with
  | E : scoped 0 ?a && formula_eqb (dual ?a) ?q = true |- _ =>
    apply andb_true_iff in E as [H Q]; apply formula_eqb_spec in Q; subst q;
    exact (proj2 (@translate_source a H))
  end.
Qed.
Print Assumptions recognize_sound.
