(** Constructive one-sided propositional muMALL. Contexts are ordered lists;
    an explicit adjacent exchange accounts for permutations. A principal
    formula occurs at the head. Variables are positive de Bruijn indices. *)
From Coq Require Import List Bool Arith.PeanoNat.
Import ListNotations.
Set Implicit Arguments.

Inductive formula : Type :=
| FZero | FTop | FBot | FOne | FAtom (id : nat) (pol : bool) | FVar (i : nat)
| FPar (a b : formula) | FTensor (a b : formula)
| FPlus (a b : formula) | FWith (a b : formula)
| FMu (body : formula) | FNu (body : formula).
Definition sequent := list formula.

Fixpoint scoped (depth : nat) (a : formula) : bool :=
  match a with
  | FVar i => i <? depth
  | FPar b c | FTensor b c | FPlus b c | FWith b c =>
      scoped depth b && scoped depth c
  | FMu b | FNu b => scoped (S depth) b
  | _ => true
  end.
Definition closed_seq (g : sequent) := forallb (scoped 0) g.

Fixpoint dual (a : formula) : formula :=
  match a with
  | FZero => FTop | FTop => FZero | FBot => FOne | FOne => FBot
  | FAtom i p => FAtom i (negb p) | FVar i => FVar i
  | FPar b c => FTensor (dual b) (dual c)
  | FTensor b c => FPar (dual b) (dual c)
  | FPlus b c => FWith (dual b) (dual c)
  | FWith b c => FPlus (dual b) (dual c)
  | FMu b => FNu (dual b) | FNu b => FMu (dual b)
  end.

(** [subst_closed d t a] removes the binder at index [d]. Its substitute
    [t] is closed at every use in a rule, hence needs no shifting under
    intervening binders. Higher indices are lowered. *)
Fixpoint subst_closed (d : nat) (t a : formula) : formula :=
  match a with
  | FVar i =>
      match Nat.compare i d with
      | Lt => FVar i | Eq => t | Gt => FVar (pred i) end
  | FPar b c => FPar (subst_closed d t b) (subst_closed d t c)
  | FTensor b c => FTensor (subst_closed d t b) (subst_closed d t c)
  | FPlus b c => FPlus (subst_closed d t b) (subst_closed d t c)
  | FWith b c => FWith (subst_closed d t b) (subst_closed d t c)
  | FMu b => FMu (subst_closed (S d) t b)
  | FNu b => FNu (subst_closed (S d) t b)
  | _ => a
  end.
Definition inst (body t : formula) := subst_closed 0 t body.

Definition formula_dec (a b : formula) : {a = b} + {a <> b}.
Proof. decide equality; [apply Bool.bool_dec | apply Nat.eq_dec | apply Nat.eq_dec]. Defined.
Definition sequent_dec := list_eq_dec formula_dec.
Definition premises_dec := list_eq_dec sequent_dec.
Definition formula_eqb (a b : formula) := if formula_dec a b then true else false.
Definition sequent_eqb (g h : sequent) := if sequent_dec g h then true else false.
Definition premises_eqb (u v : list sequent) := if premises_dec u v then true else false.

Lemma formula_eqb_spec a b : formula_eqb a b = true <-> a = b.
Proof. unfold formula_eqb; destruct (formula_dec a b); intuition discriminate. Qed.
Lemma sequent_eqb_spec g h : sequent_eqb g h = true <-> g = h.
Proof. unfold sequent_eqb; destruct (sequent_dec g h); intuition discriminate. Qed.
Lemma premises_eqb_spec u v : premises_eqb u v = true <-> u = v.
Proof. unfold premises_eqb; destruct (premises_dec u v); intuition discriminate. Qed.

Inductive rule :=
| RAx | RCut (split : nat) (a : formula) | REx (i : nat) | RPar
| RTensor (split : nat) | RPlusL | RPlusR | RWith | ROne | RBot | RTop
| RMu | RCoind (coinv : formula).

Fixpoint adjacent (i : nat) (g : sequent) : option sequent :=
  match i, g with
  | 0, a :: b :: delta => Some (b :: a :: delta)
  | S j, a :: delta => option_map (cons a) (adjacent j delta)
  | _, _ => None
  end.

Definition premises (r : rule) (g : sequent) : option (list sequent) :=
  match r, g with
  | RAx, [a;b] => if formula_eqb (dual a) b then Some [] else None
  | RCut k a, _ =>
      if (k <=? length g) && scoped 0 a
      then Some [a :: firstn k g; dual a :: skipn k g] else None
  | REx i, _ => option_map (fun h => [h]) (adjacent i g)
  | RPar, FPar a b :: s => Some [a :: b :: s]
  | RTensor k, FTensor a b :: s =>
      if k <=? length s then Some [a :: firstn k s; b :: skipn k s] else None
  | RPlusL, FPlus a b :: s => Some [a :: s]
  | RPlusR, FPlus a b :: s => Some [b :: s]
  | RWith, FWith a b :: s => Some [a :: s; b :: s]
  | ROne, [FOne] => Some []
  | RBot, FBot :: s => Some [s]
  | RTop, FTop :: s => Some []
  | RMu, FMu b :: s => Some [inst b (FMu b) :: s]
  | RCoind c, FNu b :: s =>
      if scoped 0 c then Some [c :: s; [dual c; inst b c]] else None
  | _, _ => None
  end.

(** Independent relational presentation of one rule. The names [x,y] below
    range over complete contexts, including the empty context. *)
Inductive step : rule -> sequent -> list sequent -> Prop :=
| sAx a : step RAx [a; dual a] []
| sCut x y a : scoped 0 a = true ->
    step (RCut (length x) a) (x ++ y) [a :: x; dual a :: y]
| sEx x y a b :
    step (REx (length x)) (x ++ a :: b :: y) [x ++ b :: a :: y]
| sPar x a b : step RPar (FPar a b :: x) [a :: b :: x]
| sTensor x y a b :
    step (RTensor (length x)) (FTensor a b :: x ++ y) [a :: x; b :: y]
| sPlusL x a b : step RPlusL (FPlus a b :: x) [a :: x]
| sPlusR x a b : step RPlusR (FPlus a b :: x) [b :: x]
| sWith x a b : step RWith (FWith a b :: x) [a :: x; b :: x]
| sOne : step ROne [FOne] []
| sBot x : step RBot (FBot :: x) [x]
| sTop x : step RTop (FTop :: x) []
| sMu x b : step RMu (FMu b :: x) [inst b (FMu b) :: x]
| sCoind x b c : scoped 0 c = true ->
    step (RCoind c) (FNu b :: x) [c :: x; [dual c; inst b c]].

Lemma adjacent_spec i g h : adjacent i g = Some h ->
  exists x a b y, i = length x /\ g = x ++ a :: b :: y /\ h = x ++ b :: a :: y.
Proof.
  revert g h; induction i as [|i IH]; intros g h H.
  - destruct g as [|a [|b y]]; try discriminate.
    inversion H; subst. exists [], a, b, y; auto.
  - destruct g as [|a t]; [discriminate|]. cbn in H.
    destruct (adjacent i t) as [s|] eqn:E; try discriminate.
    inversion H; subst. destruct (IH _ _ E) as (x & u & v & y & -> & -> & ->).
    exists (a::x), u, v, y; auto.
Qed.

Lemma adjacent_at x a b y : adjacent (length x) (x ++ a :: b :: y) =
  Some (x ++ b :: a :: y).
Proof. induction x; cbn; [reflexivity|now rewrite IHx]. Qed.

Lemma split_first {A} (x y : list A) : firstn (length x) (x ++ y) = x.
Proof. induction x; cbn; congruence. Qed.
Lemma split_rest {A} (x y : list A) : skipn (length x) (x ++ y) = y.
Proof. induction x; cbn; congruence. Qed.
Lemma split_safe {A} (x y : list A) : (length x <=? length (x ++ y)) = true.
Proof. induction x; cbn; auto. Qed.

Theorem premises_complete r g ps : step r g ps -> premises r g = Some ps.
Proof.
  intro H; destruct H; cbn [premises].
  - now rewrite (proj2 (formula_eqb_spec _ _) eq_refl).
  - now rewrite split_safe, H, split_first, split_rest.
  - now rewrite adjacent_at.
  - reflexivity.
  - now rewrite split_safe, split_first, split_rest.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H.
Qed.

Lemma length_firstn_exact {A} k (g : list A) : k <= length g -> length (firstn k g) = k.
Proof. intro H; rewrite length_firstn; now apply Nat.min_l. Qed.

Theorem premises_sound r g ps : premises r g = Some ps -> step r g ps.
Proof.
  destruct r as [ | k a | i | | k | | | | | | | | c ]; intro H.
  - destruct g as [|a [|b [|f s]]]; try discriminate; cbn [premises] in H.
    destruct (formula_eqb (dual a) b) eqn:E; try discriminate.
    apply formula_eqb_spec in E; subst. inversion H; constructor.
  - cbn [premises] in H.
    destruct ((k <=? length g) && scoped 0 a) eqn:E; try discriminate.
    apply andb_true_iff in E as [K C]; apply Nat.leb_le in K.
    inversion H; subst. pose proof (sCut (firstn k g) (skipn k g) a C) as T.
    rewrite firstn_skipn, (length_firstn_exact _ K) in T. exact T.
  - cbn [premises] in H. destruct (adjacent i g) as [s|] eqn:E; try discriminate.
    inversion H; subst. destruct (adjacent_spec _ _ E) as (x & a & b & y & -> & -> & ->).
    constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate.
    cbn [premises] in H. destruct (k <=? length s) eqn:E; try discriminate.
    apply Nat.leb_le in E; inversion H; subst.
    pose proof (sTensor (firstn k s) (skipn k s) f1 f2) as T.
    now rewrite firstn_skipn, (length_firstn_exact _ E) in T.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f [|h s]]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate; inversion H; constructor.
  - destruct g as [|f s]; try discriminate; destruct f; try discriminate.
    cbn [premises] in H; destruct (scoped 0 c) eqn:E; try discriminate.
    inversion H; constructor; assumption.
Qed.

Inductive derives : sequent -> Prop :=
| dLeaf r g : closed_seq g = true -> step r g [] -> derives g
| dUnary r g s : closed_seq g = true -> step r g [s] -> derives s -> derives g
| dBinary r g s t : closed_seq g = true -> step r g [s;t] ->
    derives s -> derives t -> derives g.

Inductive tree : Type :=
| Leaf (r : rule) (g : sequent)
| Unary (r : rule) (g : sequent) (p : tree)
| Binary (r : rule) (g : sequent) (p q : tree).
Definition root (p : tree) :=
  match p with Leaf _ g | Unary _ g _ | Binary _ g _ _ => g end.

Definition check_local r g ps :=
  closed_seq g &&
  match premises r g with Some qs => premises_eqb qs ps | None => false end.

Fixpoint check (p : tree) : bool :=
  match p with
  | Leaf r g => check_local r g []
  | Unary r g t => check_local r g [root t] && check t
  | Binary r g t u => check_local r g [root t;root u] && (check t && check u)
  end.

Lemma check_local_spec r g ps :
  check_local r g ps = true <-> closed_seq g = true /\ step r g ps.
Proof.
  unfold check_local. rewrite andb_true_iff. split.
  - intros [C H]. split; auto. destruct (premises r g) as [qs|] eqn:E; try discriminate.
    apply premises_eqb_spec in H; subst; now apply premises_sound.
  - intros [C H]. rewrite (premises_complete H). split; auto. apply premises_eqb_spec; auto.
Qed.

Theorem check_sound p : check p = true -> derives (root p).
Proof.
  induction p; cbn [check root]; intro H.
  - apply check_local_spec in H as [C E]. exact (dLeaf C E).
  - apply andb_true_iff in H as [H D]. apply check_local_spec in H as [C E].
    exact (dUnary C E (IHp D)).
  - apply andb_true_iff in H as [H D]; apply andb_true_iff in D as [D F].
    apply check_local_spec in H as [C E]. exact (dBinary C E (IHp1 D) (IHp2 F)).
Qed.

Theorem check_complete g : derives g -> exists p, root p = g /\ check p = true.
Proof.
  induction 1 as [r g C E|r g s C E D [p [ <- P ]]|r g s t C E D [p [ <- P ]] F [q [ <- Q ]]].
  - exists (Leaf r g); split; [reflexivity|now apply check_local_spec].
  - exists (Unary r g p); split; [reflexivity|]. cbn [check]. rewrite P, andb_true_r.
    now apply check_local_spec.
  - exists (Binary r g p q); split; [reflexivity|]. cbn [check]. rewrite P, Q, andb_true_r.
    now apply check_local_spec.
Qed.
