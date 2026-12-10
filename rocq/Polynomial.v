(** A total direct translation for a class with genuine branching cycles.
    The source is the finite family of recursive proof equations specified by
    [children]. Every recursive variable refers to the same outer unfolding.
    The finite target uses the coinvariant 1. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel.
Import ListNotations.
Set Implicit Arguments.

Inductive polynomial :=
| Hole | Unit | Truth
| Times (p q : polynomial) | Meet (p q : polynomial) | Sum (p q : polynomial).

Fixpoint fill (p : polynomial) (x : formula) : formula :=
  match p with
  | Hole => x | Unit => FOne | Truth => FTop
  | Times a b => FTensor (fill a x) (fill b x)
  | Meet a b => FWith (fill a x) (fill b x)
  | Sum a b => FPlus (fill a x) (fill b x)
  end.
Definition binder p := FNu (fill p (FVar 0)).

Definition lift2 {A B C} (f : A -> B -> C) (x : option A) (y : option B) : option C :=
  match x,y with Some a,Some b => Some (f a b) | _,_ => None end.

Fixpoint recognize (b : formula) : option polynomial :=
  match b with
  | FVar 0 => Some Hole | FOne => Some Unit | FTop => Some Truth
  | FTensor a b => lift2 Times (recognize a) (recognize b)
  | FWith a b => lift2 Meet (recognize a) (recognize b)
  | FPlus a b => lift2 Sum (recognize a) (recognize b)
  | _ => None
  end.

Lemma recognize_fill p : recognize (fill p (FVar 0)) = Some p.
Proof. induction p; cbn; try rewrite IHp1, IHp2; reflexivity. Qed.

Lemma recognize_sound b p : recognize b = Some p -> fill p (FVar 0) = b.
Proof.
  revert p; induction b; intros p E; cbn in E; try discriminate.
  all: try (inversion E; reflexivity).
  all: try (destruct i; inversion E; reflexivity).
  all: destruct (recognize b1) as [l|] eqn:L; try discriminate;
       destruct (recognize b2) as [r|] eqn:R; try discriminate;
       inversion E; subst p; cbn; rewrite (IHb1 _ eq_refl), (IHb2 _ eq_refl); reflexivity.
Qed.

Lemma scoped_fill p d x : scoped d x = true -> scoped d (fill p x) = true.
Proof. intro C; induction p; cbn; try rewrite IHp1, IHp2; auto. Qed.

Lemma inst_fill p x : inst (fill p (FVar 0)) x = fill p x.
Proof. unfold inst; induction p; cbn; try rewrite IHp1, IHp2; reflexivity. Qed.

(** [None] names the root equation. An operand [Hole] is a reference to this
    equation; the other operands are named by their subexpressions. In [Sum]
    the canonical source chooses its left injection. *)
Definition entry (p : polynomial) : option polynomial :=
  match p with Hole => None | _ => Some p end.

Definition children (p : polynomial) (u : option polynomial) : list (option polynomial) :=
  match u with
  | None => [entry p]
  | Some (Times l r) | Some (Meet l r) => [entry l;entry r]
  | Some (Sum l _) => [entry l]
  | _ => []
  end.

Fixpoint height (p : polynomial) : nat :=
  match p with
  | Hole | Unit | Truth => 1
  | Times a b | Meet a b | Sum a b => S (Nat.max (height a) (height b))
  end.
Definition level u := match u with None => 0 | Some b => height b end.
Lemma level_entry p : level (entry p) <= height p.
Proof. destruct p; cbn [entry level height]; lia. Qed.

Lemma level_decreases p b v : In v (children p (Some b)) -> level v < height b.
Proof.
  destruct b; cbn [children In height]; intuition subst;
  eapply Nat.le_lt_trans; [apply level_entry | lia].
Qed.

(** On *each* infinite branch the only binder is unfolded unboundedly often.
    All nodes on that branch have one occurrence and every edge is principal.
    Thus the singleton thread is progressing, even at multiplicative splits. *)
Theorem infinite_branch_returns p (branch : nat -> option polynomial)
    (edges : forall i, In (branch (S i)) (children p (branch i))) :
    forall i, exists j, i <= j /\ branch j = None.
Proof.
  assert (H : forall bound i, level (branch i) < bound ->
       exists j, i <= j /\ branch j = None).
  { induction bound as [|bound IH]; intros i L; [lia|].
    destruct (branch i) as [b|] eqn:E; [|exists i; auto].
    pose proof (edges i) as edge. rewrite E in edge.
    apply level_decreases in edge. cbn [level] in L.
    destruct (IH (S i) ltac:(lia)) as (j & J & R). exists j; split; [lia|exact R]. }
  intro i. apply (H (S (level (branch i)))); lia.
Qed.

(** Reachable equation names are drawn from an explicitly finite list. *)
Fixpoint names (p : polynomial) : list (option polynomial) :=
  let rest :=
    match p with
    | Times a b | Meet a b => names a ++ names b
    | Sum a _ => names a
    | _ => []
    end in entry p :: rest.

Lemma ordinary_children p q v : In v (children p (Some q)) -> In v (names q).
Proof.
  destruct q; cbn [children In]; intuition subst;
    cbn [names]; right; try apply in_or_app;
    first [left; destruct q1; cbn [names]; now left
          |right; destruct q2; cbn [names]; now left
          |destruct q1; cbn [names]; now left].
Qed.

Lemma names_descend p q : In (Some q) (names p) ->
   forall v, In v (names q) -> In v (names p).
Proof.
  induction p; cbn [names entry]; intros [E|H] v V; try discriminate;
    try (injection E as E; subst q; cbn [names]; assumption); try contradiction.
  all: try (apply in_app_or in H as [H|H];
    [right; apply in_or_app; left; eapply IHp1; eauto |
     right; apply in_or_app; right; eapply IHp2; eauto]).
  right. eapply IHp1; eauto.
Qed.

Theorem finite_branch p branch (start : branch 0 = None)
    (edges : forall i, In (branch (S i)) (children p (branch i))) :
    forall i, In (branch i) (None :: names p).
Proof.
  induction i; [rewrite start; now left|]. pose proof (edges i) as E.
  destruct (branch i) as [b|]; [|cbn [children In] in E; destruct E as [<-|[]];
     right; destruct p; cbn [names]; now left].
  destruct IHi as [H|H]; [discriminate|].
  right. eapply names_descend; [exact H|eapply ordinary_children; eauto].
Qed.

Definition label p u :=
  match u with None => binder p | Some q => fill q (binder p) end.
Lemma label_entry p q : label p (entry q) = fill q (binder p).
Proof. destruct q; reflexivity. Qed.

(** For this family we only need the binary-connective clauses of the
    syntactic subformula relation; [part] contains exactly the steps used. *)
Inductive part (a : formula) : formula -> Prop :=
| same : part a a
| tensL x y : part a x -> part a (FTensor x y)
| tensR x y : part a y -> part a (FTensor x y)
| meetL x y : part a x -> part a (FWith x y)
| meetR x y : part a y -> part a (FWith x y)
| sumL x y : part a x -> part a (FPlus x y).

Lemma carry p b v a : In v (children p (Some b)) ->
    part a (label p v) -> part a (label p (Some b)).
Proof.
  destruct b; cbn [children In]; intuition subst; rewrite label_entry in *;
    cbn [label fill]; eauto using tensL,tensR,meetL,meetR,sumL.
Qed.

(** The root binder recurs on every infinite thread and is a subformula of
    every formula on that thread. Since all nodes are singleton sequents and
    every edge is principal, this supplies the minimum recurrent nu formula. *)
Theorem canonical_progressing p branch
    (edges : forall i, In (branch (S i)) (children p (branch i))) :
    (forall i, exists j, i <= j /\ label p (branch j) = binder p) /\
    (forall i, part (binder p) (label p (branch i))).
Proof.
  split.
  - intro i. destruct (infinite_branch_returns p branch edges i) as (j & J & R).
    exists j; split; [exact J|now rewrite R].
  - assert (H : forall bound i, level (branch i) < bound ->
                part (binder p) (label p (branch i))).
    { induction bound as [|bound IH]; intros i L; [lia|].
      pose proof (edges i) as E. destruct (branch i) as [b|]; [|constructor].
      eapply carry; [exact E|]. apply IH.
      apply level_decreases in E; cbn [level] in L; lia. }
    intro i; apply (H (S (level (branch i)))); lia.
Qed.

Fixpoint body_proof (p : polynomial) : tree :=
  match p with
  | Hole | Unit => Leaf ROne [FOne]
  | Truth => Leaf RTop [FTop]
  | Times a b => Binary (RTensor 0) [fill p FOne] (body_proof a) (body_proof b)
  | Meet a b => Binary RWith [fill p FOne] (body_proof a) (body_proof b)
  | Sum a b => Unary RPlusL [fill p FOne] (body_proof a)
  end.

Lemma body_root p : root (body_proof p) = [fill p FOne].
Proof. destruct p; reflexivity. Qed.

Lemma body_checked p : check (body_proof p) = true.
Proof.
  induction p; cbn [body_proof check]; try reflexivity.
  all: rewrite ?body_root, ?IHp1, ?IHp2, ?andb_true_r;
       apply check_local_spec; split.
  all: try (unfold closed_seq; cbn [forallb]; rewrite scoped_fill; reflexivity).
  - exact (@sTensor [] [] _ _).
  - constructor.
  - constructor.
Qed.

Definition convert p :=
  let a := fill p FOne in
  Binary (RCoind FOne) [binder p]
         (Leaf ROne [FOne])
         (Unary RBot [FBot; a] (body_proof p)).

Lemma convert_root p : root (convert p) = [binder p].
Proof. reflexivity. Qed.

Theorem convert_checked p : check (convert p) = true.
Proof.
  cbn [convert check root]. rewrite body_root, body_checked, !andb_true_r.
  apply andb_true_iff; split.
  - apply check_local_spec; split.
    + unfold binder, closed_seq. cbn [forallb scoped]. now rewrite scoped_fill.
    + rewrite <- inst_fill. apply sCoind. reflexivity.
  - apply check_local_spec; split.
    + unfold closed_seq; cbn [forallb scoped]. now rewrite scoped_fill.
    + constructor.
Qed.

Definition polynomial_nu (g : sequent) : option tree :=
  match g with [FNu b] => option_map convert (recognize b) | _ => None end.

Theorem polynomial_nu_total p : polynomial_nu [binder p] = Some (convert p)
                                  /\ root (convert p) = [binder p]
                                  /\ check (convert p) = true.
Proof.
  split; [unfold polynomial_nu,binder; now rewrite recognize_fill|].
  split; [apply convert_root|apply convert_checked].
Qed.

Theorem polynomial_nu_sound g t : polynomial_nu g = Some t ->
                                   root t = g /\ check t = true.
Proof.
  destruct g as [|a [|b g]]; try discriminate. destruct a; try discriminate.
  cbn [polynomial_nu]. destruct (recognize a) as [p|] eqn:E; try discriminate.
  inversion 1; subst t. rewrite convert_root. apply recognize_sound in E.
  unfold binder. rewrite E. auto using convert_checked.
  destruct a; discriminate.
Qed.

Print Assumptions infinite_branch_returns.
Print Assumptions polynomial_nu_total.
Print Assumptions polynomial_nu_sound.
