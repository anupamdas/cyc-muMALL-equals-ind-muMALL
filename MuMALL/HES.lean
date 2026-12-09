import Std

/-!
The order-theoretic part of hierarchical equation elimination. The hypotheses
supply extremal fixed points for the operators under consideration. In
particular the ambient order is not required to be complete.
-/

namespace MuMALL.HES

universe u v

/-- The two possible kinds of fixed-point block. -/
inductive Sign where
  | least
  | greatest
  deriving DecidableEq, Repr

/-- The order laws used by the algebra, kept separate from the order itself. -/
class OrderLaws (A : Type u) [LE A] : Prop where
  refl (a : A) : a ≤ a
  trans {a b c : A} : a ≤ b → b ≤ c → a ≤ c
  antisymm {a b : A} : a ≤ b → b ≤ a → a = b

def Mono {A : Type u} {B : Type v} [LE A] [LE B] (f : A → B) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

/-- A fixed point that is least among pre-fixed points or greatest among
post-fixed points according to its sign. -/
structure ExtremalFixedPoint {A : Type u} [LE A] (s : Sign) (f : A → A) (a : A) : Prop where
  fixed : f a = a
  least : s = .least → ∀ x, f x ≤ x → a ≤ x
  greatest : s = .greatest → ∀ x, x ≤ f x → x ≤ a

namespace ExtremalFixedPoint

variable {A : Type u} [LE A] [OrderLaws A] {s : Sign}
variable {f g : A → A} {a b : A}

omit [OrderLaws A] in
theorem compare (ha : ExtremalFixedPoint s f a) (hb : ExtremalFixedPoint s g b)
    (h : ∀ x, f x ≤ g x) : a ≤ b := by
  cases s with
  | least => apply ha.least rfl b; simpa only [hb.fixed] using h b
  | greatest => apply hb.greatest rfl a; simpa only [ha.fixed] using h a

theorem unique (ha : ExtremalFixedPoint s f a) (hb : ExtremalFixedPoint s f b) : a = b :=
  OrderLaws.antisymm
    (ha.compare hb fun x => OrderLaws.refl (f x))
    (hb.compare ha fun x => OrderLaws.refl (f x))

/-- Local comparison on either side of the old outer solution, used in pinning. -/
theorem freezeOuter (ha : ExtremalFixedPoint s f a) (hb : ExtremalFixedPoint s g b)
    (hat : g a = a)
    (hle : ∀ t, t ≤ a → f t ≤ g t)
    (hge : ∀ t, a ≤ t → g t ≤ f t) : a = b := by
  cases s with
  | least =>
    have hba : b ≤ a := hb.least rfl a (by rw [hat]; exact OrderLaws.refl a)
    have hab : a ≤ b := ha.least rfl b (by simpa only [hb.fixed] using hle b hba)
    exact OrderLaws.antisymm hab hba
  | greatest =>
    have hab : a ≤ b := hb.greatest rfl a (by rw [hat]; exact OrderLaws.refl a)
    have hba : b ≤ a := ha.greatest rfl b (by simpa only [hb.fixed] using hge b hab)
    exact OrderLaws.antisymm hab hba

end ExtremalFixedPoint

/-! Distinct variables of the same sign can be ordered individually by Bekić. -/

/-- The two-coordinate Bekić assertion, using the componentwise product order. -/
theorem bekicTwo {A : Type u} [LE A] [OrderLaws A] (s : Sign)
    (f g : A → A → A) (b : A → A) (a : A)
    (mf : ∀ x ⦃y z⦄, y ≤ z → f x y ≤ f x z)
    (mb : Mono b)
    (hb : ∀ x, ExtremalFixedPoint s (g x) (b x))
    (ha : ExtremalFixedPoint s (fun x => f x (b x)) a) :
    f a (b a) = a ∧ g a (b a) = b a ∧
      (s = .least → ∀ x y, f x y ≤ x → g x y ≤ y → a ≤ x ∧ b a ≤ y) ∧
      (s = .greatest → ∀ x y, x ≤ f x y → y ≤ g x y → x ≤ a ∧ y ≤ b a) := by
  refine ⟨ha.fixed, (hb a).fixed, ?_, ?_⟩
  · intro hs x y hx hy
    have hby := (hb x).least hs y hy
    have hax := ha.least hs x (OrderLaws.trans (mf x hby) hx)
    exact ⟨hax, OrderLaws.trans (mb hax) hby⟩
  · intro hs x y hx hy
    have hyb := (hb x).greatest hs y hy
    have hxa := ha.greatest hs x (OrderLaws.trans hx (mf x hyb))
    exact ⟨hxa, OrderLaws.trans hyb (mb hxa)⟩

/-- An object of the finite product language of values. -/
inductive Shape where
  | scalar
  | unit
  | prod : Shape → Shape → Shape

def Shape.coords : Nat → Shape
  | 0 => .unit
  | n + 1 => .prod .scalar (coords n)

abbrev Value (A : Type u) : Shape → Type u
  | .scalar => A
  | .unit => PUnit
  | .prod X Y => Value A X × Value A Y

def Shape.Le {A : Type u} [LE A] : (X : Shape) → Value A X → Value A X → Prop
  | .scalar, x, y => @LE.le A _ x y
  | .unit, _, _ => True
  | .prod X Y, x, y => Le X x.1 y.1 ∧ Le Y x.2 y.2

/-- Tuples with a prescribed finite number of coordinates. -/
abbrev Tuple (A : Type u) (n : Nat) := Value A (Shape.coords n)

/-- A coordinate of a tuple. -/
inductive Coord : Nat → Type where
  | head : Coord (n + 1)
  | tail : Coord n → Coord (n + 1)

namespace Tuple

variable {A : Type u}

def get : (i : Coord n) → Tuple A n → A
  | .head, x => x.1
  | .tail i, x => get i x.2

def put : (i : Coord n) → A → Tuple A n → Tuple A n
  | .head, a, x => (a, x.2)
  | .tail i, a, x => (x.1, put i a x.2)

variable [LE A]

abbrev Le (n : Nat) (x y : Tuple A n) := Shape.Le (.coords n) x y

instance tupleOrder (n : Nat) : LE (Tuple A n) where
  le := Le n

def Monotone (f : Tuple A n → Tuple A n) : Prop :=
  ∀ ⦃x y⦄, Le n x y → Le n (f x) (f y)

theorem get_le (i : Coord n) {x y : Tuple A n} (h : Le n x y) :
    get i x ≤ get i y := by
  induction i with
  | head => exact h.1
  | tail i ih => exact ih h.2

variable [OrderLaws A]

theorem le_refl (n : Nat) (a : Tuple A n) : Le n a a := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨OrderLaws.refl a.1, ih a.2⟩

theorem le_trans {n : Nat} {a b c : Tuple A n} (hab : Le n a b) (hbc : Le n b c) :
    Le n a c := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨OrderLaws.trans hab.1 hbc.1, ih hab.2 hbc.2⟩

theorem le_antisymm {n : Nat} {a b : Tuple A n} (hab : Le n a b) (hba : Le n b a) :
    a = b := by
  induction n with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    exact Prod.ext (OrderLaws.antisymm hab.1 hba.1) (ih hab.2 hba.2)

instance tupleOrderLaws (n : Nat) : OrderLaws (Tuple A n) where
  refl := le_refl n
  trans := le_trans
  antisymm := le_antisymm

omit [OrderLaws A] in
theorem put_le (i : Coord n) {a b : A} {x y : Tuple A n}
    (hab : a ≤ b) (hxy : Le n x y) :
    Le n (put i a x) (put i b y) := by
  induction i with
  | head => exact ⟨hab, hxy.2⟩
  | tail i ih => exact ⟨hxy.1, ih hxy.2⟩

end Tuple

section Hierarchies

variable {A : Type u} [LE A]

/-- Restriction to the inner system, leaving the outer coordinate as a parameter. -/
def inner (f : Tuple A (n + 1) → Tuple A (n + 1)) (t : A) :
    Tuple A n → Tuple A n :=
  fun x => (f (t, x)).2

/-- The scalar operator at the next outer binder, after solving its inner system. -/
def outer (f : Tuple A (n + 1) → Tuple A (n + 1)) (b : A → Tuple A n) : A → A :=
  fun t => (f (t, b t)).1

/-- The system replacing the right-hand side at the indicated coordinate by a constant. -/
def pin (f : Tuple A n → Tuple A n) (i : Coord n) (a : A) : Tuple A n → Tuple A n :=
  fun x => Tuple.put i a (f x)

/-- Extensional specification of nested fixed-point elimination, in outermost-first order. -/
def Hierarchy : (signs : List Sign) →
    (Tuple A signs.length → Tuple A signs.length) → Tuple A signs.length → Prop
  | [], _, _ => True
  | s :: signs, f, a =>
    ∃ b : A → Tuple A signs.length,
      (∀ ⦃t u⦄, t ≤ u → Tuple.Le signs.length (b t) (b u)) ∧
      (∀ t, Hierarchy signs (inner f t) (b t)) ∧
      ExtremalFixedPoint s (outer f b) a.1 ∧
      a.2 = b a.1

/-- Solvability needed only for inner systems with one coordinate set to a constant. -/
def InnerPinsExist : (signs : List Sign) →
    (Tuple A signs.length → Tuple A signs.length) → Prop
  | [], _ => True
  | _ :: signs, f =>
    ∀ t, (∀ (i : Coord signs.length) a, ∃ b, Hierarchy signs (pin (inner f t) i a) b)
      ∧ InnerPinsExist signs (inner f t)

variable [OrderLaws A]

theorem inner_monotone {f : Tuple A (n + 1) → Tuple A (n + 1)}
    (hf : Tuple.Monotone f) (t : A) : Tuple.Monotone (inner f t) := by
  intro x y h
  exact (hf (x := (t, x)) (y := (t, y)) ⟨OrderLaws.refl t, h⟩).2

theorem pin_monotone {f : Tuple A n → Tuple A n} (hf : Tuple.Monotone f)
    (i : Coord n) (p : A) : Tuple.Monotone (pin f i p) := by
  intro x y h
  exact Tuple.put_le i (OrderLaws.refl p) (hf h)

theorem compare : ∀ (signs : List Sign)
    {f g : Tuple A signs.length → Tuple A signs.length} {a b : Tuple A signs.length},
    Hierarchy signs f a → Hierarchy signs g b →
    Tuple.Monotone g → (∀ x, Tuple.Le signs.length (f x) (g x)) →
    Tuple.Le signs.length a b
  | [], _, _, _, _, _, _, _, _ => trivial
  | s :: signs, f, g, a, b, ha, hb, mg, hfg => by
    obtain ⟨af, maf, ia, ofa, ta⟩ := ha
    obtain ⟨bg, mbg, ib, ogb, tb⟩ := hb
    have hinner (t : A) : Tuple.Le signs.length (af t) (bg t) :=
      compare signs (ia t) (ib t) (inner_monotone mg t) (fun x => (hfg (t, x)).2)
    have houter (t : A) : outer f af t ≤ outer g bg t :=
      OrderLaws.trans (hfg (t, af t)).1
        (mg (x := (t, af t)) (y := (t, bg t)) ⟨OrderLaws.refl t, hinner t⟩).1
    have hab := ofa.compare ogb houter
    exact ⟨hab, ta ▸ tb ▸ Tuple.le_trans (hinner a.1) (mbg hab)⟩

theorem unique (signs : List Sign) {f : Tuple A signs.length → Tuple A signs.length}
    {a b : Tuple A signs.length} (ha : Hierarchy signs f a) (hb : Hierarchy signs f b)
    (mf : Tuple.Monotone f) : a = b :=
  Tuple.le_antisymm
    (compare signs ha hb mf (fun x => Tuple.le_refl _ (f x)))
    (compare signs hb ha mf (fun x => Tuple.le_refl _ (f x)))

omit [OrderLaws A] in
theorem fixed : ∀ (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length} {a : Tuple A signs.length},
    Hierarchy signs f a → f a = a
  | [], f, a, _ => by cases a; cases f PUnit.unit; rfl
  | _ :: signs, f, a, ha => by
    obtain ⟨b, _, hi, ho, ht⟩ := ha
    have hInner := fixed signs (hi a.1)
    refine Prod.ext ?_ ?_
    · change (f (a.1, a.2)).1 = a.1
      rw [ht]
      exact ho.fixed
    · change (f (a.1, a.2)).2 = a.2
      rw [ht]
      exact hInner

/-- A post-fixed point checked with the outermost coordinate temporarily set
to c is below the original greatest outer solution. -/
theorem closeOutermostGreatest (signs : List Sign)
    {f : Tuple A (signs.length + 1) → Tuple A (signs.length + 1)}
    {a b : Tuple A (signs.length + 1)} {c : A}
    (ha : Hierarchy (.greatest :: signs) f a)
    (hb : Hierarchy (.greatest :: signs) (pin f .head c) b)
    (mf : Tuple.Monotone f) (hc : c ≤ (f b).1) : c ≤ a.1 := by
  obtain ⟨af, _, ia, ofa, _⟩ := ha
  obtain ⟨bg, _, ib, ogb, tb⟩ := hb
  have hbc : c = b.1 := ogb.fixed
  have hInner : af c = bg c := unique signs (ia c) (ib c) (inner_monotone mf c)
  apply ofa.greatest rfl c
  change c ≤ (f (c, af c)).1
  rw [hInner, hbc, ← tb]
  rw [hbc] at hc
  exact hc

/-- Exact freezing leaves the entire solution unchanged. The old order of binders
may be retained, since a constant equation implements a stopped coordinate. -/
theorem exactFreeze : ∀ (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length} {a b : Tuple A signs.length}
    (i : Coord signs.length),
    Hierarchy signs f a →
    Hierarchy signs (pin f i (Tuple.get i a)) b →
    Tuple.Monotone f → InnerPinsExist signs f → a = b
  | [], _, _, _, i, _, _, _, _ => nomatch i
  | s :: signs, f, a, b, i, ha, hb, mf, hex => by
    obtain ⟨af, maf, ia, ofa, ta⟩ := ha
    cases i with
    | head =>
      obtain ⟨bg, _, ib, ogb, tb⟩ := hb
      have hab : a.1 = b.1 := ogb.fixed
      have hinner : af a.1 = bg a.1 :=
        unique signs (ia a.1) (ib a.1) (inner_monotone mf a.1)
      exact Prod.ext hab (by rw [ta, tb, ← hab, hinner])
    | tail i =>
      let p := Tuple.get i a.2
      let g := pin f (.tail i) p
      have mg := pin_monotone mf (.tail i) p
      obtain ⟨bg, _, ib, ogb, tb⟩ := hb
      have hcompareLE {t : A} (ht : Tuple.get i (af t) ≤ p) :
          Tuple.Le signs.length (af t) (bg t) := by
        obtain ⟨w, hw⟩ := (hex t).1 i (Tuple.get i (af t))
        have heq := exactFreeze signs i (ia t) hw (inner_monotone mf t) (hex t).2
        subst w
        exact compare signs hw (ib t) (inner_monotone mg t)
          (fun x => Tuple.put_le i ht (Tuple.le_refl _ (inner f t x)))
      have hcompareGE {t : A} (ht : p ≤ Tuple.get i (af t)) :
          Tuple.Le signs.length (bg t) (af t) := by
        obtain ⟨w, hw⟩ := (hex t).1 i (Tuple.get i (af t))
        have heq := exactFreeze signs i (ia t) hw (inner_monotone mf t) (hex t).2
        subst w
        exact compare signs (ib t) hw (pin_monotone (inner_monotone mf t) i _)
          (fun x => Tuple.put_le i ht (Tuple.le_refl _ (inner f t x)))
      have hp : Tuple.get i (af a.1) = p := congrArg (Tuple.get i) ta.symm
      have hinner : af a.1 = bg a.1 := Tuple.le_antisymm
        (hcompareLE (hp ▸ OrderLaws.refl p)) (hcompareGE (hp ▸ OrderLaws.refl p))
      have houterLE (t : A) (ht : t ≤ a.1) : outer f af t ≤ outer g bg t := by
        have h := Tuple.get_le i (maf ht)
        rw [hp] at h
        exact (mf (x := (t, af t)) (y := (t, bg t)) ⟨OrderLaws.refl t, hcompareLE h⟩).1
      have houterGE (t : A) (ht : a.1 ≤ t) : outer g bg t ≤ outer f af t := by
        have h := Tuple.get_le i (maf ht)
        rw [hp] at h
        exact (mf (x := (t, bg t)) (y := (t, af t)) ⟨OrderLaws.refl t, hcompareGE h⟩).1
      have hat : outer g bg a.1 = a.1 := by
        change (f (a.1, bg a.1)).1 = a.1
        rw [← hinner]
        exact ofa.fixed
      have hab := ofa.freezeOuter ogb hat houterLE houterGE
      exact Prod.ext hab (by rw [ta, tb, ← hab, hinner])

end Hierarchies

section SameSign
variable {A : Type u} [LE A] [OrderLaws A]

/-- Choosing any sequential order inside a one-sign block gives the simultaneous
extremal fixed point. The type of coordinates depends only on the list length. -/
theorem sameSignBlock (s : Sign) : ∀ (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length} {a : Tuple A signs.length},
    (∀ t ∈ signs, t = s) → Hierarchy signs f a → Tuple.Monotone f → ExtremalFixedPoint s f a
  | [], _, _, _, ha, _ => ⟨fixed [] ha, by intros; trivial, by intros; trivial⟩
  | t :: signs, f, a, hsign, ha, mf => by
    have ht : t = s := hsign t (by simp)
    subst t
    have fa := fixed (s :: signs) ha
    obtain ⟨b, mb, hi, ho, hta⟩ := ha
    have hInner (x : A) : ExtremalFixedPoint s (inner f x) (b x) :=
      sameSignBlock s signs (fun r hr => hsign r (by simp [hr])) (hi x) (inner_monotone mf x)
    refine ⟨fa, ?_, ?_⟩
    · intro hs x hx
      have hbx : Tuple.Le signs.length (b x.1) x.2 :=
        (hInner x.1).least hs x.2 hx.2
      have hax : a.1 ≤ x.1 :=
        ho.least hs x.1 (OrderLaws.trans
          (mf (x := (x.1, b x.1)) (y := x) ⟨OrderLaws.refl x.1, hbx⟩).1 hx.1)
      exact ⟨hax, hta ▸ Tuple.le_trans (mb hax) hbx⟩
    · intro hs x hx
      have hxb : Tuple.Le signs.length x.2 (b x.1) :=
        (hInner x.1).greatest hs x.2 hx.2
      have hxa : x.1 ≤ a.1 :=
        ho.greatest hs x.1 (OrderLaws.trans hx.1
          (mf (x := x) (y := (x.1, b x.1)) ⟨OrderLaws.refl x.1, hxb⟩).1)
      exact ⟨hxa, hta ▸ Tuple.le_trans hxb (mb hxa)⟩

end SameSign

/-! Existence of the required points follows once one has a positive language. -/

theorem Shape.leRefl {A : Type u} [LE A] [OrderLaws A] (X : Shape) (x : Value A X) :
    X.Le x x := by
  induction X with
  | scalar => exact OrderLaws.refl x
  | unit => trivial
  | prod X Y hX hY => exact ⟨hX x.1, hY x.2⟩

/-- Definability in the finite product language of the proof order. The only
fixed-point hypothesis concerns definable scalar operators with parameters. -/
structure Language (A : Type u) [LE A] where
  Def : (X Y : Shape) → (Value A X → Value A Y) → Prop
  mono {X Y f} : Def X Y f → ∀ ⦃x y⦄, X.Le x y → Y.Le (f x) (f y)
  ident (X) : Def X X id
  constant (X Y) (y : Value A Y) : Def X Y (fun _ => y)
  first (X Y) : Def (.prod X Y) X Prod.fst
  second (X Y) : Def (.prod X Y) Y Prod.snd
  pair {X Y Z f g} : Def X Y f → Def X Z g → Def X (.prod Y Z) (fun u => (f u, g u))
  comp {X Y Z f g} : Def Y Z f → Def X Y g → Def X Z (fun u => f (g u))
  bind {P f} (s) : Def (.prod .scalar P) .scalar f →
    ∃ a : Value A P → A, Def P .scalar a ∧
      ∀ p, ExtremalFixedPoint s (fun t => f (t, p)) (a p)

namespace Language
variable {A : Type u} [LE A] [OrderLaws A] (L : Language A)

/-- Parameterized elimination into the same collection of definable functions. -/
theorem solve : ∀ (signs : List Sign) (P : Shape)
    (f : Tuple A signs.length × Value A P → Tuple A signs.length),
    L.Def (.prod (.coords signs.length) P) (.coords signs.length) f →
    ∃ a : Value A P → Tuple A signs.length, L.Def P (.coords signs.length) a ∧
      ∀ p, Hierarchy signs (fun t => f (t, p)) (a p)
  | [], P, f, _ => ⟨fun _ => PUnit.unit, L.constant P .unit PUnit.unit, by intro; trivial⟩
  | s :: signs, P, f, hf => by
    let n := signs.length
    let X := Shape.coords n
    let Y := Shape.prod .scalar P
    let g : Tuple A n × (A × Value A P) → Tuple A n :=
      fun u => (f ((u.2.1, u.1), u.2.2)).2
    have hg : L.Def (.prod X Y) X g :=
      L.comp (L.second .scalar X) (L.comp hf
        (L.pair
          (L.pair (L.comp (L.first .scalar P) (L.second X Y)) (L.first X Y))
          (L.comp (L.second .scalar P) (L.second X Y))))
    obtain ⟨b, hb, hbpoint⟩ := solve signs Y g hg
    let F : A × Value A P → A := fun u => (f ((u.1, b u), u.2)).1
    have hF : L.Def Y .scalar F :=
      L.comp (L.first .scalar X) (L.comp hf
        (L.pair (L.pair (L.first .scalar P) hb) (L.second .scalar P)))
    obtain ⟨a, ha, hapoint⟩ := L.bind s hF
    refine ⟨fun p => (a p, b (a p, p)), L.pair ha (L.comp hb (L.pair ha (L.ident P))), ?_⟩
    intro p
    refine ⟨fun t => b (t, p), ?_, (fun t => hbpoint (t, p)), hapoint p, rfl⟩
    intro t u h
    exact L.mono hb (x := (t, p)) (y := (u, p)) ⟨h, Shape.leRefl P p⟩

theorem solveNoParameters (signs : List Sign)
    (f : Tuple A signs.length → Tuple A signs.length)
    (hf : L.Def (.coords signs.length) (.coords signs.length) f) :
    ∃ a, Hierarchy signs f a := by
  obtain ⟨a, _, ha⟩ := L.solve signs .unit (fun u => f u.1)
    (L.comp hf (L.first (.coords signs.length) .unit))
  exact ⟨a PUnit.unit, ha PUnit.unit⟩

omit [OrderLaws A] in
theorem definablePut : ∀ {n} (i : Coord n) (a : A),
    L.Def (.coords n) (.coords n) (Tuple.put i a)
  | n + 1, .head, a => L.pair (L.constant (.coords (n + 1)) .scalar a)
      (L.second .scalar (.coords n))
  | n + 1, .tail i, a => L.pair (L.first .scalar (.coords n))
      (L.comp (definablePut i a) (L.second .scalar (.coords n)))

theorem pinsExist : ∀ (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length},
    L.Def (.coords signs.length) (.coords signs.length) f → InnerPinsExist signs f
  | [], _, _ => True.intro
  | _ :: signs, f, hf => by
    intro t
    let X := Shape.coords signs.length
    have hi : L.Def X X (inner f t) :=
      L.comp (Y := .prod .scalar X) (L.second .scalar X)
        (L.comp hf (L.pair (L.constant X .scalar t) (L.ident X)))
    refine ⟨?_, pinsExist signs hi⟩
    intro i p
    apply L.solveNoParameters signs (pin (inner f t) i p)
    unfold pin
    exact L.comp (X := X) (Y := X) (Z := X) (g := inner f t)
      (f := Tuple.put i p) (L.definablePut i p) hi

theorem freezeExact (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length} {a : Tuple A signs.length}
    (hf : L.Def (.coords signs.length) (.coords signs.length) f)
    (i : Coord signs.length) (ha : Hierarchy signs f a) :
    Hierarchy signs (pin f i (Tuple.get i a)) a := by
  have hg := L.comp (L.definablePut i (Tuple.get i a)) hf
  obtain ⟨b, hb⟩ := L.solveNoParameters signs _ hg
  have h := exactFreeze signs i ha hb (by
    intro x y h
    exact L.mono hf h) (L.pinsExist signs hf)
  simpa only [← h] using hb

end Language

/-! Copying needs only the fibre meet/join maps, rather than completeness. -/
section Copying
variable {A : Type u} {B : Type v} [LE A] [OrderLaws A] [LE B] [OrderLaws B]
variable {f : A → A} {g : B → B} {a : A} {b : B}

/-- Copying a least block along a finite state refinement. The map m is the
right adjoint of coordinate duplication, obtained by meeting along fibres. -/
theorem copyLeast (hf : ExtremalFixedPoint .least f a) (hg : ExtremalFixedPoint .least g b)
    (e : A → B) (m : B → A) (me : Mono e) (mg : Mono g)
    (adj : ∀ x y, e x ≤ y ↔ x ≤ m y)
    (commutes : ∀ x, g (e x) = e (f x)) : b = e a := by
  have hbe : b ≤ e a := hg.least rfl (e a) (by rw [commutes, hf.fixed]; exact OrderLaws.refl _)
  have hem : e (m b) ≤ b := (adj (m b) b).mpr (OrderLaws.refl _)
  have hpre : f (m b) ≤ m b := (adj (f (m b)) b).mp (by
    rw [← commutes]
    simpa only [hg.fixed] using mg hem)
  exact OrderLaws.antisymm hbe (OrderLaws.trans (me (hf.least rfl (m b) hpre)) hem)

/-- Copying a greatest block. The left adjoint j is fibrewise join. -/
theorem copyGreatest (hf : ExtremalFixedPoint .greatest f a) (hg : ExtremalFixedPoint .greatest g b)
    (e : A → B) (j : B → A) (me : Mono e) (mg : Mono g)
    (adj : ∀ y x, j y ≤ x ↔ y ≤ e x)
    (commutes : ∀ x, g (e x) = e (f x)) : b = e a := by
  have heb : e a ≤ b := hg.greatest rfl (e a) (by rw [commutes, hf.fixed]; exact OrderLaws.refl _)
  have hje : b ≤ e (j b) := (adj b (j b)).mp (OrderLaws.refl _)
  have hpost : j b ≤ f (j b) := (adj b (f (j b))).mpr (by
    rw [← commutes]
    simpa only [hg.fixed] using mg hje)
  exact OrderLaws.antisymm (OrderLaws.trans hje (me (hf.greatest rfl (j b) hpost))) heb

end Copying

end MuMALL.HES
