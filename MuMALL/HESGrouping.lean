import MuMALL.HESCopying

/-! The equivalence between a scalar-ordered hierarchy and its presentation
in simultaneous homogeneous blocks. -/

namespace MuMALL.HES

universe u

namespace Tuple

variable {A : Type u}

def split : (front rest : List Sign) → Tuple A (front ++ rest).length →
    Tuple A front.length × Tuple A rest.length
  | [], _, x => (PUnit.unit, x)
  | _ :: front, rest, x =>
    let p := split front rest x.2
    ((x.1, p.1), p.2)

def merge : (front rest : List Sign) → Tuple A front.length × Tuple A rest.length →
    Tuple A (front ++ rest).length
  | [], _, p => p.2
  | _ :: front, rest, p => (p.1.1, merge front rest (p.1.2, p.2))

@[simp] theorem merge_split (front rest : List Sign) (u : Tuple A (front ++ rest).length) :
    merge front rest (split front rest u) = u := by
  induction front with
  | nil => rfl
  | cons s front ih =>
    exact Prod.ext rfl (ih u.2)

@[simp] theorem split_merge (front rest : List Sign)
    (p : Tuple A front.length × Tuple A rest.length) :
    split front rest (merge front rest p) = p := by
  induction front with
  | nil =>
    apply Prod.ext
    · cases p.1; rfl
    · rfl
  | cons s front ih =>
    have h := ih (p.1.2, p.2)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Prod.ext rfl h₁) h₂

variable [LE A]

theorem split_mono (front rest : List Sign) {u v : Tuple A (front ++ rest).length}
    (h : Le (front ++ rest).length u v) :
    Le front.length (split front rest u).1 (split front rest v).1 ∧
    Le rest.length (split front rest u).2 (split front rest v).2 := by
  induction front with
  | nil => exact ⟨True.intro, h⟩
  | cons s front ih =>
    obtain ⟨h₁, h₂⟩ := ih h.2
    exact ⟨⟨h.1, h₁⟩, h₂⟩

theorem merge_mono (front rest : List Sign)
    {p q : Tuple A front.length × Tuple A rest.length}
    (h₁ : Le front.length p.1 q.1) (h₂ : Le rest.length p.2 q.2) :
    Le (front ++ rest).length (merge front rest p) (merge front rest q) := by
  induction front with
  | nil => exact h₂
  | cons s front ih => exact ⟨h₁.1,
      ih (p := (p.1.2, p.2)) (q := (q.1.2, q.2)) h₁.2 h₂⟩

end Tuple

variable {A : Type u} [LE A] [OrderLaws A]

namespace Language

variable (L : Language A)

omit [OrderLaws A] in
theorem definableSplit : ∀ (front rest : List Sign),
    L.Def (.coords (front ++ rest).length) (.prod (.coords front.length) (.coords rest.length))
      (Tuple.split front rest)
  | [], rest =>
    L.pair (L.constant (.coords rest.length) .unit PUnit.unit) (L.ident (.coords rest.length))
  | _ :: front, rest => by
    let X := Shape.coords front.length
    let Y := Shape.coords rest.length
    let Z := Shape.coords (front ++ rest).length
    have ht : L.Def (.prod .scalar Z) (.prod X Y)
        (fun x => Tuple.split front rest x.2) :=
      L.comp (definableSplit front rest) (L.second .scalar Z)
    exact L.pair
      (L.pair (L.first .scalar Z) (L.comp (L.first X Y) ht))
      (L.comp (L.second X Y) ht)

omit [OrderLaws A] in
theorem definableMerge : ∀ (front rest : List Sign),
    L.Def (.prod (.coords front.length) (.coords rest.length)) (.coords (front ++ rest).length)
      (Tuple.merge front rest)
  | [], rest => L.second .unit (.coords rest.length)
  | _ :: front, rest => by
    let X := Shape.coords front.length
    let Y := Shape.coords rest.length
    have hl := L.first (.prod .scalar X) Y
    have hr := L.second (.prod .scalar X) Y
    exact L.pair
      (L.comp (L.first .scalar X) hl)
      (L.comp (definableMerge front rest) (L.pair (L.comp (L.second .scalar X) hl) hr))

end Language

def suffixMap {front rest : List Sign}
    (f : Tuple A (front ++ rest).length → Tuple A (front ++ rest).length)
    (x : Tuple A front.length) (y : Tuple A rest.length) : Tuple A rest.length :=
  (Tuple.split front rest (f (Tuple.merge front rest (x, y)))).2

def prefixMap {front rest : List Sign}
    (f : Tuple A (front ++ rest).length → Tuple A (front ++ rest).length)
    (tail : Tuple A front.length → Tuple A rest.length)
    (x : Tuple A front.length) : Tuple A front.length :=
  (Tuple.split front rest (f (Tuple.merge front rest (x, tail x)))).1

/-- Solving a final suffix at each value of a prefix agrees with the original
hierarchy, even if the suffix witnesses were built by a different construction. -/
theorem hierarchySplit :
    ∀ (front rest : List Sign)
      {f : Tuple A (front ++ rest).length → Tuple A (front ++ rest).length}
      {a : Tuple A (front ++ rest).length}
      (tail : Tuple A front.length → Tuple A rest.length),
      Tuple.Monotone f → Hierarchy (front ++ rest) f a →
      (∀ x, Hierarchy rest (suffixMap f x) (tail x)) →
      Hierarchy front (prefixMap f tail) (Tuple.split front rest a).1 ∧
      (Tuple.split front rest a).2 = tail (Tuple.split front rest a).1
  | [], rest, f, a, tail, mf, ha, ht => ⟨True.intro,
      unique rest ha (ht PUnit.unit) mf⟩
  | s :: front, rest, f, a, tail, mf, ha, ht => by
    obtain ⟨af, maf, hInner, hOut, ha₂⟩ := ha
    let b : A → Tuple A front.length := fun t => (Tuple.split front rest (af t)).1
    have hi (t : A) :
        Hierarchy front (prefixMap (inner f t) (fun x => tail (t, x))) (b t) ∧
        (Tuple.split front rest (af t)).2 = tail (t, b t) :=
      hierarchySplit front rest (fun x => tail (t, x)) (inner_monotone mf t)
        (hInner t) (fun x => ht (t, x))
    have heq (t : A) :
        Tuple.merge front rest (b t, tail (t, b t)) = af t := by
      rw [← (hi t).2]
      exact Tuple.merge_split front rest (af t)
    have hOutEq :
        outer (prefixMap f tail) b = outer f af := by
      funext t
      change (f (t, Tuple.merge front rest (b t, tail (t, b t)))).1 = (f (t, af t)).1
      rw [heq]
    constructor
    · refine ⟨b, ?_, fun t => (hi t).1, ?_, ?_⟩
      · intro t u h
        exact (Tuple.split_mono front rest (maf h)).1
      · rw [hOutEq]
        exact hOut
      · change (Tuple.split front rest a.2).1 = b a.1
        rw [ha₂]
    · change (Tuple.split front rest a.2).2 = tail (a.1, (Tuple.split front rest a.2).1)
      rw [ha₂]
      exact (hi a.1).2

/-- One block of equal signs. Zero coordinates are allowed for alignments
of priority ranges. -/
structure HomogeneousBlock where
  sign : Sign
  count : Nat

def HomogeneousBlock.signs (b : HomogeneousBlock) : List Sign :=
  List.replicate b.count b.sign

theorem HomogeneousBlock.uniform (b : HomogeneousBlock) :
    ∀ s ∈ b.signs, s = b.sign := by
  intro s h
  exact (List.mem_replicate.mp h).2

def expandBlocks : List HomogeneousBlock → List Sign
  | [] => []
  | b :: bs => b.signs ++ expandBlocks bs

def blockShapes : List HomogeneousBlock → List (Sign × Shape)
  | [] => []
  | b :: bs => (b.sign, .coords b.signs.length) :: blockShapes bs

def packBlocks : (bs : List HomogeneousBlock) →
    Tuple A (expandBlocks bs).length → Value A (Shape.blockProduct (blockShapes bs))
  | [], _ => PUnit.unit
  | b :: bs, a =>
    let p := Tuple.split b.signs (expandBlocks bs) a
    (p.1, packBlocks bs p.2)

def unpackBlocks : (bs : List HomogeneousBlock) →
    Value A (Shape.blockProduct (blockShapes bs)) → Tuple A (expandBlocks bs).length
  | [], _ => PUnit.unit
  | b :: bs, a => Tuple.merge b.signs (expandBlocks bs) (a.1, unpackBlocks bs a.2)

omit [LE A] [OrderLaws A] in
@[simp] theorem unpack_pack (bs : List HomogeneousBlock)
    (a : Tuple A (expandBlocks bs).length) : unpackBlocks bs (packBlocks bs a) = a := by
  induction bs with
  | nil => cases a; rfl
  | cons b bs ih =>
    let p := Tuple.split b.signs (expandBlocks bs) a
    change Tuple.merge b.signs (expandBlocks bs) (p.1, unpackBlocks bs (packBlocks bs p.2)) = a
    rw [ih]
    exact Tuple.merge_split b.signs (expandBlocks bs) a

omit [LE A] [OrderLaws A] in
@[simp] theorem pack_unpack (bs : List HomogeneousBlock)
    (a : Value A (Shape.blockProduct (blockShapes bs))) : packBlocks bs (unpackBlocks bs a) = a := by
  induction bs with
  | nil => cases a; rfl
  | cons b bs ih =>
    let u := (a.1, unpackBlocks bs a.2)
    change ((Tuple.split b.signs (expandBlocks bs) (Tuple.merge b.signs (expandBlocks bs) u)).1,
      packBlocks bs (Tuple.split b.signs (expandBlocks bs)
        (Tuple.merge b.signs (expandBlocks bs) u)).2) = a
    rw [Tuple.split_merge]
    exact Prod.ext rfl (ih a.2)

def groupedOperator (bs : List HomogeneousBlock)
    (f : Tuple A (expandBlocks bs).length → Tuple A (expandBlocks bs).length) :
    Value A (Shape.blockProduct (blockShapes bs)) → Value A (Shape.blockProduct (blockShapes bs)) :=
  fun a => packBlocks bs (f (unpackBlocks bs a))

namespace Language

variable (L : Language A)

omit [OrderLaws A] in
theorem definablePack : ∀ bs,
    L.Def (.coords (expandBlocks bs).length) (Shape.blockProduct (blockShapes bs))
      (packBlocks bs)
  | [] => L.constant .unit .unit PUnit.unit
  | b :: bs => by
    let X := Shape.coords b.signs.length
    let Y := Shape.coords (expandBlocks bs).length
    let Z := Shape.blockProduct (blockShapes bs)
    have hp := L.definableSplit b.signs (expandBlocks bs)
    exact L.pair (L.comp (L.first X Y) hp)
      (L.comp (Z := Z) (definablePack bs) (L.comp (L.second X Y) hp))

omit [OrderLaws A] in
theorem definableUnpack : ∀ bs,
    L.Def (Shape.blockProduct (blockShapes bs)) (.coords (expandBlocks bs).length)
      (unpackBlocks bs)
  | [] => L.constant .unit .unit PUnit.unit
  | b :: bs => by
    let X := Shape.coords b.signs.length
    let Y := Shape.coords (expandBlocks bs).length
    let Z := Shape.blockProduct (blockShapes bs)
    change L.Def (.prod X Z) (.coords (b.signs ++ expandBlocks bs).length)
      (fun a => Tuple.merge b.signs (expandBlocks bs) (a.1, unpackBlocks bs a.2))
    exact L.comp (Y := .prod X Y) (L.definableMerge b.signs (expandBlocks bs))
      (L.pair (L.first X Z) (L.comp (Y := Z) (definableUnpack bs) (L.second X Z)))

omit [OrderLaws A] in
theorem definableGrouped (bs : List HomogeneousBlock)
    {f : Tuple A (expandBlocks bs).length → Tuple A (expandBlocks bs).length}
    (hf : L.Def (.coords (expandBlocks bs).length) (.coords (expandBlocks bs).length) f) :
    L.Def (Shape.blockProduct (blockShapes bs)) (Shape.blockProduct (blockShapes bs))
      (groupedOperator bs f) := by
  unfold groupedOperator
  exact L.comp (Y := .coords (expandBlocks bs).length) (L.definablePack bs)
    (L.comp hf (L.definableUnpack bs))

/-- Each consecutive homogeneous part of a scalar hierarchy can be read as
a simultaneous block, preserving the whole solution. -/
theorem groupedHierarchy : ∀ (bs : List HomogeneousBlock)
    {f : Tuple A (expandBlocks bs).length → Tuple A (expandBlocks bs).length}
    {a : Tuple A (expandBlocks bs).length},
    L.Def (.coords (expandBlocks bs).length) (.coords (expandBlocks bs).length) f →
    Hierarchy (expandBlocks bs) f a →
    BlockHierarchy (blockShapes bs) (groupedOperator bs f) (packBlocks bs a)
  | [], _, _, _, _ => True.intro
  | b :: bs, f, a, hf, ha => by
    let front := b.signs
    let rest := expandBlocks bs
    let X := Shape.coords front.length
    let Y := Shape.coords rest.length
    let Z := Shape.blockProduct (blockShapes bs)
    have hSplit := L.definableSplit front rest
    have hMerge := L.definableMerge front rest
    have hRes :
        L.Def (.prod X Y) (.prod X Y)
          (fun u => Tuple.split front rest (f (Tuple.merge front rest u))) :=
      L.comp hSplit (L.comp hf hMerge)
    have hSuffix :
        L.Def (.prod Y X) Y (fun u => suffixMap f u.2 u.1) := by
      unfold suffixMap
      exact L.comp (Y := .prod X Y) (L.second X Y)
        (L.comp (Y := .prod X Y) hRes (L.pair (L.second Y X) (L.first Y X)))
    obtain ⟨tail, htailDef, htail⟩ := L.solve rest X _ hSuffix
    have mf : Tuple.Monotone f := by
      intro x y h
      exact L.mono hf h
    have hSplitSound := hierarchySplit front rest tail mf ha htail
    have hPrefix : L.Def X X (prefixMap f tail) := by
      unfold prefixMap
      exact L.comp (Y := .prod X Y) (L.first X Y)
        (L.comp (Y := .prod X Y) hRes (L.pair (L.ident X) htailDef))
    have mPrefix : Tuple.Monotone (prefixMap f tail) := by
      intro x y h
      exact L.mono hPrefix h
    have hBlock := sameSignBlock b.sign front b.uniform hSplitSound.1 mPrefix
    let restValues : Tuple A front.length → Value A Z := fun x => packBlocks bs (tail x)
    have restDef : L.Def X Z restValues := L.comp (L.definablePack bs) htailDef
    have restMono : ShapeMono X Z restValues := by
      intro x y h
      exact L.mono restDef h
    have restHierarchy (x : Tuple A front.length) :
        BlockHierarchy (blockShapes bs) (fun y => (groupedOperator (b :: bs) f (x, y)).2)
          (restValues x) := by
      have hs : L.Def Y Y (suffixMap f x) := by
        unfold suffixMap
        exact L.comp (Y := .prod X Y) (L.second X Y)
          (L.comp (Y := .prod X Y) hRes (L.pair (L.constant Y X x) (L.ident Y)))
      exact groupedHierarchy bs hs (htail x)
    have outerOperator :
        (fun t => (groupedOperator (b :: bs) f (t, restValues t)).1) = prefixMap f tail := by
      funext t
      change (Tuple.split front rest (f (Tuple.merge front rest
        (t, unpackBlocks bs (packBlocks bs (tail t)))))).1 = _
      rw [unpack_pack]
      rfl
    refine ⟨restValues, restMono, restHierarchy, ?_, ?_⟩
    · rw [outerOperator]
      exact hBlock
    · change packBlocks bs (Tuple.split front rest a).2 =
        packBlocks bs (tail (Tuple.split front rest a).1)
      rw [hSplitSound.2]

end Language

end MuMALL.HES
