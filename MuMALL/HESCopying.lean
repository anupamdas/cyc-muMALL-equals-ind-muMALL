import MuMALL.HES

/-! Copying along a finite refinement with the same priority blocks. -/

namespace MuMALL.HES

universe u

namespace Shape

def asLE {A : Type u} [LE A] (X : Shape) : LE (Value A X) :=
  ⟨X.Le⟩

def laws {A : Type u} [LE A] [OrderLaws A] (X : Shape) :
    @OrderLaws (Value A X) (asLE (A := A) X) := by
  induction X with
  | scalar => exact inferInstanceAs (OrderLaws A)
  | unit =>
    refine @OrderLaws.mk (Value A .unit) (asLE (A := A) .unit) ?_ ?_ ?_
    · intros; trivial
    · intros; trivial
    · intro x y h k
      cases x
      cases y
      rfl
  | prod X Y hX hY =>
    refine @OrderLaws.mk (Value A (.prod X Y)) (asLE (A := A) (.prod X Y)) ?_ ?_ ?_
    · intro x
      exact ⟨hX.refl x.1, hY.refl x.2⟩
    · intro a b c h k
      exact ⟨hX.trans h.1 k.1, hY.trans h.2 k.2⟩
    · intro a b h k
      exact Prod.ext (hX.antisymm h.1 k.1) (hY.antisymm h.2 k.2)

def blockProduct : List (Sign × Shape) → Shape
  | [] => .unit
  | p :: ps => .prod p.2 (blockProduct ps)

end Shape

variable {A : Type u} [LE A]

def ShapeMono (X Y : Shape) (f : Value A X → Value A Y) : Prop :=
  ∀ ⦃x y⦄, X.Le x y → Y.Le (f x) (f y)

def blockPoint (X : Shape) (s : Sign) (f : Value A X → Value A X)
    (a : Value A X) : Prop := @ExtremalFixedPoint (Value A X) (X.asLE) s f a

def BlockHierarchy : (bs : List (Sign × Shape)) →
    (Value A (Shape.blockProduct bs) → Value A (Shape.blockProduct bs)) →
    Value A (Shape.blockProduct bs) → Prop
  | [], _, _ => True
  | (s, X) :: blocks, f, a =>
    ∃ tail : Value A X → Value A (Shape.blockProduct blocks),
      ShapeMono X (Shape.blockProduct blocks) tail ∧
      (∀ t, BlockHierarchy blocks (fun x => (f (t, x)).2) (tail t)) ∧
      blockPoint X s (fun t => (f (t, tail t)).1) a.1 ∧
      a.2 = tail a.1

/-- A finite-fibre copying operation and its finite join and meet maps. -/
structure FibreMaps (A : Type u) [LE A] (X Y : Shape) where
  duplicate : Value A X → Value A Y
  meet : Value A Y → Value A X
  join : Value A Y → Value A X
  mono : ShapeMono X Y duplicate
  rightAdjoint : ∀ x y, Y.Le (duplicate x) y ↔ X.Le x (meet y)
  leftAdjoint : ∀ y x, X.Le (join y) x ↔ Y.Le y (duplicate x)

/-- Copying plans pair each old block with one block of the same sign. -/
inductive BlockRefinement (A : Type u) [LE A] :
    List (Sign × Shape) → List (Sign × Shape) → Type u
  | nil : BlockRefinement A [] []
  | cons (s : Sign) (m : FibreMaps A X Y) (tail : BlockRefinement A xs ys) :
      BlockRefinement A ((s, X) :: xs) ((s, Y) :: ys)

def BlockRefinement.duplicate :
    (p : BlockRefinement A xs ys) →
    Value A (Shape.blockProduct xs) → Value A (Shape.blockProduct ys)
  | .nil, _ => PUnit.unit
  | .cons _ m tail, x => (m.duplicate x.1, tail.duplicate x.2)

variable [OrderLaws A]

/-- Recursive copying across mixed priority blocks. The commuting condition
must preserve all the operands, with outer arguments copied consistently. -/
theorem BlockRefinement.copyHierarchy
    (p : BlockRefinement A xs ys)
    {f : Value A (Shape.blockProduct xs) → Value A (Shape.blockProduct xs)}
    {g : Value A (Shape.blockProduct ys) → Value A (Shape.blockProduct ys)}
    {a : Value A (Shape.blockProduct xs)} {b : Value A (Shape.blockProduct ys)}
    (ha : BlockHierarchy xs f a) (hb : BlockHierarchy ys g b)
    (mg : ShapeMono (Shape.blockProduct ys) (Shape.blockProduct ys) g)
    (commute : ∀ x, g (p.duplicate x) = p.duplicate (f x)) :
    b = p.duplicate a := by
  induction p with
  | nil => cases b; rfl
  | @cons X Y xs ys s m tail ih =>
    obtain ⟨af, _, hia, hPa, hata⟩ := ha
    obtain ⟨bg, mbg, hib, hPb, hbtb⟩ := hb
    have hInner (t : Value A X) : bg (m.duplicate t) = tail.duplicate (af t) := by
      apply ih (hia t) (hib (m.duplicate t))
      · intro u v huv
        exact (mg (x := (m.duplicate t, u)) (y := (m.duplicate t, v))
          ⟨Y.leRefl _, huv⟩).2
      · intro u
        exact congrArg Prod.snd (commute (t, u))
    let F : Value A X → Value A X := fun t => (f (t, af t)).1
    let G : Value A Y → Value A Y := fun t => (g (t, bg t)).1
    have hCommute (t : Value A X) : G (m.duplicate t) = m.duplicate (F t) := by
      change (g (m.duplicate t, bg (m.duplicate t))).1 = _
      rw [hInner]
      exact congrArg Prod.fst (commute (t, af t))
    letI : LE (Value A X) := X.asLE
    letI : LE (Value A Y) := Y.asLE
    letI : OrderLaws (Value A X) := X.laws
    letI : OrderLaws (Value A Y) := Y.laws
    have mG : Mono G := by
      intro u v h
      exact (mg (x := (u, bg u)) (y := (v, bg v)) ⟨h, mbg h⟩).1
    have hHead : b.1 = m.duplicate a.1 := by
      cases s with
      | least => exact copyLeast (f := F) (g := G) hPa hPb _ _ m.mono mG m.rightAdjoint hCommute
      | greatest => exact copyGreatest (f := F) (g := G) hPa hPb _ _ m.mono mG m.leftAdjoint hCommute
    refine Prod.ext hHead ?_
    change b.2 = tail.duplicate a.2
    rw [hbtb, hata, hHead, hInner]

end MuMALL.HES
