(** Exact coordinate pinning with proof-producing inequalities.
    Equality of solutions here is a pair of componentwise maps in Type. *)
From Coq Require Import List Bool Arith.PeanoNat.
Import ListNotations.
Set Implicit Arguments.

Section Evidence.
Context {A : Type} (default : A) (below : A -> A -> Type)
        (identity : forall a, below a a)
        (compose : forall a b c, below a b -> below b c -> below a c).

Fixpoint tuple (n : nat) : Type :=
  match n with 0 => unit | S k => A * tuple k end.

Fixpoint ordered n : tuple n -> tuple n -> Type :=
  match n with
  | 0 => fun _ _ => unit
  | S k => fun x y => (below (fst x) (fst y) * ordered k (snd x) (snd y))%type
  end.

Fixpoint tuple_id n : forall x : tuple n, ordered n x x :=
  match n with
  | 0 => fun _ => tt
  | S k => fun x => (identity (fst x), tuple_id k (snd x))
  end.

Fixpoint tuple_compose n : forall (a b c : tuple n), ordered n a b ->
  ordered n b c -> ordered n a c.
Proof.
  destruct n as [|n]; intros a b c P Q; [exact tt|].
  exact (@compose _ _ _ (fst P) (fst Q), @tuple_compose n _ _ _ (snd P) (snd Q)).
Defined.

Fixpoint coordinate n : tuple n -> nat -> A :=
  match n with
  | 0 => fun _ _ => default
  | S k => fun a i => match i with 0 => fst a | S i => coordinate k (snd a) i end
  end.

Fixpoint replace n : nat -> A -> tuple n -> tuple n :=
  match n with
  | 0 => fun _ _ _ => tt
  | S k => fun i c x =>
      match i with 0 => (c,snd x) | S i => (fst x, replace k i c (snd x)) end
  end.

Lemma coordinate_order n (x y : tuple n) i :
  ordered n x y -> below (coordinate n x i) (coordinate n y i).
Proof.
  revert x y i; induction n; intros x y [|i] H; cbn; auto.
  - exact (fst H).
  - exact (IHn _ _ i (snd H)).
Defined.

Lemma replace_order n i a b (x y : tuple n) :
  below a b -> ordered n x y ->
  ordered n (replace n i a x) (replace n i b y).
Proof.
  revert i x y. induction n; intros [|i] x y H T; cbn; try exact tt.
  - exact (H,snd T).
  - exact (fst T,IHn i _ _ H (snd T)).
Defined.

Definition operator n := tuple n -> tuple n.
Definition monotone n (f : operator n) :=
  forall x y, ordered n x y -> ordered n (f x) (f y).
Definition inner n (f : operator (S n)) a : operator n :=
  fun row => snd (f (a,row)).
Definition outer n (f : operator (S n)) (inn : A -> tuple n) :=
  fun a => fst (f (a,inn a)).
Definition pin n (f : operator n) i c : operator n :=
  fun vals => replace n i c (f vals).

Record scalar_point (greatest : bool) (f : A -> A) (a : A) : Type := {
  unfold_up : below a (f a);
  unfold_down : below (f a) a;
  scalar_bound : forall c, if greatest
              then below c (f c) -> below c a
              else below (f c) c -> below a c
}.

Lemma scalar_compare g f h a b :
  scalar_point g f a -> scalar_point g h b ->
  (forall c, below (f c) (h c)) -> below a b.
Proof.
  intros F H C. destruct g.
  - apply (scalar_bound H). exact (@compose _ _ _ (unfold_up F) (C a)).
  - apply (scalar_bound F). exact (@compose _ _ _ (C b) (unfold_down H)).
Defined.

Fixpoint hierarchy (signs : list bool) : operator (length signs) ->
  tuple (length signs) -> Type :=
  match signs as ss return operator (length ss) -> tuple (length ss) -> Type with
  | [] => fun _ _ => unit
  | s :: tail => fun f x =>
     { inn : A -> tuple (length tail) &
       ((forall t u, below t u -> ordered (length tail) (inn t) (inn u)) *
        (forall t, hierarchy tail (@inner _ f t) (inn t)) *
        scalar_point s (@outer _ f inn) (fst x) *
        (snd x = inn (fst x)))%type }
  end.

Lemma inner_monotone n (f : operator (S n)) :
    @monotone (S n) f -> forall a, @monotone n (@inner n f a).
Proof. intros M a x y T; exact (snd (M (a,x) (a,y) (identity a,T))). Defined.
Lemma pin_monotone n f i c :
  @monotone n f -> @monotone n (@pin n f i c).
Proof. intros M x y T; apply replace_order; auto. Defined.

Lemma compare_hierarchy signs :
  forall (f g : operator (length signs)) a b,
  hierarchy signs f a -> hierarchy signs g b ->
  @monotone (length signs) g ->
  (forall x, ordered (length signs) (f x) (g x)) ->
  ordered (length signs) a b.
Proof.
  induction signs as [|s ss IH]; intros f g a b Src Dst G R; [exact tt|].
  destruct Src as [fi [[[FI FH] FP] FE]], Dst as [gi [[[GI GH] GP] GE]].
  assert (tails : forall t, ordered (length ss) (fi t) (gi t)).
  { intro t; eapply IH; [apply FH|apply GH|eapply inner_monotone; exact G|].
    intro x; exact (snd (R (t,x))). }
  assert (heads : forall t, below (@outer _ f fi t) (@outer _ g gi t)).
  { intro t. exact (@compose _ _ _ (fst (R (t,fi t)))
               (fst (G (t,fi t) (t,gi t) (identity t,tails t)))). }
  pose proof (scalar_compare FP GP heads) as H.
  destruct a as [a0 a1], b as [b0 b1]; cbn [fst snd] in *.
  subst a1 b1. split; [exact H|].
  eapply tuple_compose; [apply tails|now apply GI].
Defined.

(** Computing an inner hierarchy with one changed constant row. This is
    a data-producing interface used only at structurally smaller systems. *)
Fixpoint inner_pins signs : operator (length signs) -> Type :=
  match signs as ss return operator (length ss) -> Type with
  | [] => fun _ => unit
  | _::ss => fun f => forall t,
      ((forall i c, { y : tuple (length ss) &
                      hierarchy ss (@pin _ (@inner _ f t) i c) y }) *
       inner_pins ss (@inner _ f t))%type
  end.

Lemma assemble_order n (a b : tuple (S n)) x y :
  snd a = x -> snd b = y -> below (fst a) (fst b) ->
  ordered n x y -> ordered (S n) a b.
Proof. destruct a,b; cbn [fst snd]; intros <- <- H K; exact (H,K). Defined.

Definition equivalent n (a b : tuple n) :=
  (ordered n a b * ordered n b a)%type.

Theorem freeze_exact signs :
  forall (f : operator (length signs)) a b i,
  hierarchy signs f a ->
  hierarchy signs (@pin _ f i (coordinate _ a i)) b ->
  @monotone _ f -> inner_pins signs f -> equivalent _ a b.
Proof.
  induction signs as [|s ss IH]; intros f a b i Src Dst M Pins.
  { exact (tt,tt). }
  destruct Src as [af [[[AM AI] AP] AT]], Dst as [bg [[[BM BI] BP] BT]].
  destruct i as [|i].
  - set (x := fst a); set (y := fst b).
    assert (L : below x y) by exact (unfold_down BP).
    assert (R : below y x) by exact (unfold_up BP).
    assert (T : forall t, equivalent (length ss) (af t) (bg t)).
    { intro t. assert (H : hierarchy ss (@inner _ f t) (bg t)) by exact (BI t).
      split.
      - exact (@compare_hierarchy ss _ _ _ _ (AI t) H
                  (@inner_monotone _ f M t) (fun _ => tuple_id _ _)).
      - exact (@compare_hierarchy ss _ _ _ _ H (AI t)
                  (@inner_monotone _ f M t) (fun _ => tuple_id _ _)). }
    split.
    + eapply assemble_order; [exact AT|exact BT|exact L|].
      eapply tuple_compose; [exact (fst (T x))|apply BM; exact L].
    + eapply assemble_order; [exact BT|exact AT|exact R|].
      eapply tuple_compose; [exact (snd (T y))|apply AM; exact R].
  - set (x := fst a); set (y := fst b).
    set (c := coordinate (length ss) (af x) i).
    assert (C : coordinate (length (s::ss)) a (S i) = c) by exact (f_equal (fun row => coordinate (length ss) row i) AT).
    rewrite C in BI,BP.
    assert (ins_le : forall t, below (coordinate (length ss) (af t) i) c ->
                           ordered (length ss) (af t) (bg t)).
    { intros t H. destruct (Pins t) as [Make More].
      destruct (Make i (coordinate _ (af t) i)) as [v V].
      pose proof (@IH (@inner _ f t) (af t) v i (AI t) V (@inner_monotone _ f M t) More) as E.
      eapply tuple_compose; [exact (fst E)|].
      eapply compare_hierarchy; [exact V|apply BI| |].
      - apply pin_monotone,inner_monotone; exact M.
      - intros p; apply replace_order; [exact H|apply tuple_id]. }
    assert (ins_ge : forall t, below c (coordinate (length ss) (af t) i) ->
                           ordered (length ss) (bg t) (af t)).
    { intros t H. destruct (Pins t) as [Make More].
      destruct (Make i (coordinate _ (af t) i)) as [v V].
      pose proof (@IH (@inner _ f t) (af t) v i (AI t) V (@inner_monotone _ f M t) More) as E.
      eapply tuple_compose; [|exact (snd E)].
      eapply compare_hierarchy; [apply BI|exact V| |].
      - apply pin_monotone,inner_monotone; exact M.
      - intros p; apply replace_order; [exact H|apply tuple_id]. }
    set (F := @outer (length ss) f af).
    set (G := @outer (length ss) f bg).
    assert (upper : forall t, below t x -> below (F t) (G t)).
    { intros t L. refine (fst (M (t,af t) (t,bg t) (identity t,_))).
      apply ins_le. exact (@coordinate_order (length ss) _ _ i (AM t x L)). }
    assert (lower : forall t, below x t -> below (G t) (F t)).
    { intros t L. refine (fst (M (t,bg t) (t,af t) (identity t,_))).
      apply ins_ge. exact (@coordinate_order (length ss) _ _ i (AM x t L)). }
    assert (x_to_Gx : below x (G x)).
    { eapply compose; [exact (unfold_up AP)|apply upper,identity]. }
    assert (Gx_to_x : below (G x) x).
    { eapply compose; [apply lower,identity|exact (unfold_down AP)]. }
    assert (E : (below x y * below y x)%type).
    { destruct s.
      - assert (L : below x y) by exact (scalar_bound BP x x_to_Gx).
        split; [exact L|]. apply (scalar_bound AP).
        eapply compose; [exact (unfold_up BP)|now apply lower].
      - assert (R : below y x) by exact (scalar_bound BP x Gx_to_x).
        split; [|exact R]. apply (scalar_bound AP).
        eapply compose; [now apply upper|exact (unfold_down BP)]. }
    destruct E as [L R]. split.
    + eapply assemble_order; [exact AT|exact BT|exact L|].
      eapply tuple_compose; [apply ins_le,identity|now apply BM].
    + eapply assemble_order; [exact BT|exact AT|exact R|].
      eapply tuple_compose; [apply BM; exact R|apply ins_ge,identity].
Defined.

Lemma hierarchy_unfold signs :
  forall (f : operator (length signs)) a, hierarchy signs f a ->
  equivalent (length signs) a (f a).
Proof.
  induction signs as [|s ss IH]; intros f a H; [exact (tt,tt)|].
  destruct H as [inn [[[M R] P] E]]. destruct a as [a b]. cbn [fst snd] in *.
  subst b. destruct (IH (@inner _ f a) (inn a) (R a)) as [L U].
  exact ((unfold_up P,L),(unfold_down P,U)).
Defined.

(** Sequential elimination of one homogeneous block gives simultaneous
    extremality. This comparison has proof terms in every coordinate. *)
Theorem homogeneous_block (greatest : bool) signs :
  Forall (fun s => s = greatest) signs ->
  forall (f : operator (length signs)) a, hierarchy signs f a ->
    @monotone (length signs) f ->
    (forall c, if greatest then ordered (length signs) c (f c) ->
              ordered (length signs) c a
            else ordered (length signs) (f c) c ->
              ordered (length signs) a c).
Proof.
  intros signs_same f a H M.
  revert signs_same f a H M.
  induction signs as [|s ss IH]; intros signs_same f a H M.
  { destruct greatest; exact (fun _ _ => tt). }
  assert (E : s=greatest) by (inversion signs_same; auto).
  assert (Same : Forall (fun s => s=greatest) ss) by (inversion signs_same; auto).
  subst s. destruct H as [inn [[[I H] P] T]].
  destruct a as [a b]; cbn [fst snd] in *; subst b.
  destruct greatest; intros [c d] [L R].
  - pose proof (IH Same _ _ (H c) (@inner_monotone _ f M c) _ R) as D.
    assert (C : below c a).
    { apply (scalar_bound P c). eapply compose; [exact L|].
      exact (fst (M (c,d) (c,inn c) (identity c,D))). }
    exact (C, @tuple_compose _ _ _ _ D (I _ _ C)).
  - pose proof (IH Same _ _ (H c) (@inner_monotone _ f M c) _ R) as D.
    assert (C : below a c).
    { apply (scalar_bound P c). eapply compose; [|exact L].
      exact (fst (M (c,inn c) (c,d) (identity c,D))). }
    exact (C, @tuple_compose _ _ _ _ (I _ _ C) D).
Defined.

End Evidence.

Print Assumptions compare_hierarchy.
Print Assumptions freeze_exact.


Section Copying.
Context {A B : Type}
  (leA : A -> A -> Type) (leB : B -> B -> Type)
  (chainB : forall x y z, leB x y -> leB y z -> leB x z)
  (copy : A -> B)
  (copy_mono : forall x y, leA x y -> leB (copy x) (copy y))
  (f : A -> A) (g : B -> B)
  (g_mono : forall x y, leB x y -> leB (g x) (g y))
  (expand : forall x, leB (copy (f x)) (g (copy x)))
  (contract : forall x, leB (g (copy x)) (copy (f x))).

(** [meet] takes finite meets within the nonempty fibres of the projection.
    Its two fields are the counit and reflection of the meet bound. *)
Theorem copy_least (meet : B -> A)
  (lower : forall d, leB (copy (meet d)) d)
  (infer_meet : forall a d, leB (copy a) d -> leA a (meet d)) a d :
  @scalar_point A leA false f a -> @scalar_point B leB false g d ->
  (leB (copy a) d * leB d (copy a))%type.
Proof.
  intros F D. split.
  - assert (M : leA (f (meet d)) (meet d)).
    { apply infer_meet. eapply chainB; [apply expand|].
      eapply chainB; [apply g_mono,lower|apply (unfold_down D)]. }
    eapply chainB; [apply copy_mono, (scalar_bound F); exact M|apply lower].
  - apply (scalar_bound D). eapply chainB; [apply contract|].
    apply copy_mono, (unfold_down F).
Defined.

(** [join] takes the finite join within each nonempty fibre. *)
Theorem copy_greatest (join : B -> A)
  (upper : forall d, leB d (copy (join d)))
  (infer_join : forall a d, leB d (copy a) -> leA (join d) a) a d :
  @scalar_point A leA true f a -> @scalar_point B leB true g d ->
  (leB (copy a) d * leB d (copy a))%type.
Proof.
  intros F D. split.
  - apply (scalar_bound D). eapply chainB; [apply copy_mono, (unfold_up F)|].
    apply expand.
  - assert (J : leA (join d) (f (join d))).
    { apply infer_join. eapply chainB; [apply (unfold_up D)|].
      eapply chainB; [apply g_mono,upper|apply contract]. }
    eapply chainB; [apply upper|apply copy_mono, (scalar_bound F); exact J].
Defined.
End Copying.

Print Assumptions homogeneous_block.
Print Assumptions copy_least.
Print Assumptions copy_greatest.
