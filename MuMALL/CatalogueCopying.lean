import MuMALL.PriorityGrouping
import MuMALL.ProfileCopying

/-! Copying actual finite positive systems along a priority-preserving
projection between their state catalogues. -/

namespace MuMALL.FormulaLanguage

open HES

def valueList {A : Type} : (X : Shape) → Value A X → List A
  | .unit, _ => []
  | .scalar, a => [a]
  | .prod X Y, a => valueList X a.1 ++ valueList Y a.2

@[simp] theorem length_valueList {A : Type} (X : Shape) (a : Value A X) :
    (valueList X a).length = slots X := by
  induction X with
  | unit => rfl
  | scalar => rfl
  | prod X Y ihX ihY =>
    simp [valueList, slots, ihX, ihY, Nat.add_comm]

theorem valueList_get {A : Type} (X : Shape) (a : Value A X) (i : Fin (slots X)) :
    (valueList X a)[i.val]'(by simp) = flatten X a i := by
  induction X with
  | unit => exact Fin.elim0 i
  | scalar =>
    have e : i.val = 0 := by have hi : i.val < 1 := i.isLt; omega
    simp [valueList, flatten, e]
  | prod X Y ihX ihY =>
    simp only [valueList, flatten]
    split
    · rename_i hx
      rw [List.getElem_append_left (by simpa using hx)]
      exact ihX a.1 ⟨i.val, hx⟩
    · rename_i hx
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [length_valueList] using ihY a.2
        ⟨i.val - slots X, by have hi : i.val < slots Y + slots X := i.isLt; omega⟩

theorem valueList_injective {A : Type} (X : Shape) {a b : Value A X}
    (h : valueList X a = valueList X b) : a = b := by
  have he : flatten X a = flatten X b := by
    funext i
    rw [← valueList_get X a i, ← valueList_get X b i]
    exact getElem_congr (i := i.val) (j := i.val) h rfl (by simp)
  rw [← tabulate_flatten X a, ← tabulate_flatten X b, he]

theorem valueList_split {A : Type} (front rest : List HES.Sign)
    (a : HES.Tuple A (front ++ rest).length) :
    valueList (.coords (front ++ rest).length) a =
      valueList (.coords front.length) (HES.Tuple.split front rest a).1 ++
        valueList (.coords rest.length) (HES.Tuple.split front rest a).2 := by
  induction front with
  | nil => rfl
  | cons s front ih =>
    change a.1 :: valueList (.coords (front ++ rest).length) a.2 =
      a.1 :: (valueList (.coords front.length) (HES.Tuple.split front rest a.2).1 ++
        valueList (.coords rest.length) (HES.Tuple.split front rest a.2).2)
    rw [ih]

theorem valueList_pack {A : Type} (bs : List HomogeneousBlock)
    (a : HES.Tuple A (expandBlocks bs).length) :
    valueList (Shape.blockProduct (blockShapes bs)) (packBlocks bs a) =
      valueList (.coords (expandBlocks bs).length) a := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (valueList (.coords b.signs.length) (HES.Tuple.split b.signs (expandBlocks bs) a).1) ++
      valueList (Shape.blockProduct (blockShapes bs))
        (packBlocks bs (HES.Tuple.split b.signs (expandBlocks bs) a).2) = _
    rw [ih]
    exact (valueList_split b.signs (expandBlocks bs) a).symm

theorem valueList_tabulate_list {S A : Type} (X : Shape) (xs : List S)
    (h : slots X = xs.length) (u : S → A) :
    valueList X (tabulate X (fun i => u (xs.get (Fin.cast h i)))) = xs.map u := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    let j : Fin (slots X) := ⟨i, by simpa using hi⟩
    rw [valueList_get X _ j, flatten_tabulate, List.getElem_map]
    rfl

theorem valueList_relabel {A : Type} {ss ts : List Sign}
    (h : ss = ts) (a : Tuple A ss.length) :
    valueList (.coords ts.length) (h ▸ a) = valueList (.coords ss.length) a := by
  cases h
  rfl

theorem relabel_apply {A : Type} {ss ts : List Sign}
    (h : ss = ts) (f : Tuple A ss.length → Tuple A ss.length) (a : Tuple A ss.length) :
    (show Tuple A ts.length → Tuple A ts.length from h ▸ f) (h ▸ a) = h ▸ f a := by
  cases h
  rfl

theorem relabel_back {A : Type} {ss ts : List Sign}
    (h : ss = ts) (a : Tuple A ts.length) :
    (show Tuple A ts.length from h ▸ (show Tuple A ss.length from h.symm ▸ a)) = a := by
  cases h
  rfl

theorem relabel_def {ss ts : List Sign} (h : ss = ts)
    (f : Tuple ProofOrder ss.length → Tuple ProofOrder ss.length)
    (hf : language.Def (.coords ss.length) (.coords ss.length) f) :
    language.Def (.coords ts.length) (.coords ts.length) (h ▸ f) := by
  cases h
  exact hf

theorem relabel_hierarchy {ss ts : List Sign} (h : ss = ts)
    {f : Tuple ProofOrder ss.length → Tuple ProofOrder ss.length} {a : Tuple ProofOrder ss.length}
    (ha : Hierarchy ss f a) : Hierarchy ts (h ▸ f) (h ▸ a) := by
  cases h
  exact ha

end MuMALL.FormulaLanguage

namespace MuMALL.Profile
open HES FormulaLanguage

def Expr.reindex {S T : Type} (π : T → S) : Expr T → Expr S
  | .constant a => .constant a
  | .var t => .var (π t)
  | .tensor a b => .tensor (a.reindex π) (b.reindex π)
  | .par a b => .par (a.reindex π) (b.reindex π)
  | .with a b => .with (a.reindex π) (b.reindex π)
  | .plus a b => .plus (a.reindex π) (b.reindex π)

theorem Expr.reindex_eval {S T : Type} (π : T → S) (e : Expr T) (u : S → ProofOrder) :
    (e.reindex π).evalProofOrder u = e.evalProofOrder (u ∘ π) := by
  induction e <;> simp [Expr.reindex, Expr.evalProofOrder, Function.comp_apply, *]

namespace StateCatalogue
variable {S : Type} {priority : S → Nat}

def tupleOfValues (c : StateCatalogue S priority) (u : S → ProofOrder) :
    HES.Tuple ProofOrder c.signs.length :=
  tabulate c.space (u ∘ c.decode)

@[simp] theorem valueAt_tupleOfValues (c : StateCatalogue S priority)
    (u : S → ProofOrder) (s : S) :
    c.valueAt (c.tupleOfValues u) s = u s := by
  simp [valueAt, tupleOfValues]

@[simp] theorem tupleOfValues_valueAt (c : StateCatalogue S priority)
    (a : HES.Tuple ProofOrder c.signs.length) :
    c.tupleOfValues (c.valueAt a) = a := by
  unfold tupleOfValues valueAt
  simp only [Function.comp_def, encode_decode]
  exact tabulate_flatten c.space a

theorem valueList_tuple (c : StateCatalogue S priority)
    (a : HES.Tuple ProofOrder c.signs.length) :
    valueList c.space a = c.states.map (c.valueAt a) := by
  apply List.ext_getElem
  · simp [c.slots_eq]
  · intro i hi hj
    rw [List.getElem_map, valueAt]
    let j : Fin (slots c.space) := ⟨i, by simpa using hi⟩
    have he : c.states[i]'(by simpa using hj) = c.decode j := rfl
    rw [he, encode_decode]
    exact valueList_get c.space a j

abbrev rankShape (priority : S → Nat) (xs : List S) (k : Nat) : Shape :=
  .coords (priorityBlock priority xs k).signs.length

@[simp] theorem slots_rankShape (priority : S → Nat) (xs : List S) (k : Nat) :
    slots (rankShape priority xs k) = (atPriority priority xs k).length := by
  simp [rankShape, priorityBlock, HomogeneousBlock.signs]

abbrev ranksShape (priority : S → Nat) (xs : List S) (ks : List Nat) : Shape :=
  Shape.blockProduct (blockShapes (ks.map (priorityBlock priority xs)))

def rankEntry (priority : S → Nat) (xs : List S) (k : Nat)
    (i : Fin (slots (rankShape priority xs k))) : S :=
  (atPriority priority xs k).get (Fin.cast (slots_rankShape priority xs k) i)

theorem rankEntry_mem (priority : S → Nat) (xs : List S) (k : Nat)
    (i : Fin (slots (rankShape priority xs k))) :
    rankEntry priority xs k i ∈ atPriority priority xs k :=
  List.mem_iff_get.mpr ⟨_, rfl⟩

def groupedValues (priority : S → Nat) (xs : List S) (u : S → ProofOrder) :
    (ks : List Nat) → Value ProofOrder (ranksShape priority xs ks)
  | [] => PUnit.unit
  | k :: ks =>
    (tabulate (rankShape priority xs k) (u ∘ rankEntry priority xs k),
      groupedValues priority xs u ks)

theorem valueList_groupedValues (priority : S → Nat) (xs : List S) (u : S → ProofOrder)
    (ks : List Nat) :
    valueList (ranksShape priority xs ks) (groupedValues priority xs u ks) =
      (ks.flatMap (atPriority priority xs)).map u := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change valueList (rankShape priority xs k)
        (tabulate (rankShape priority xs k) (u ∘ rankEntry priority xs k)) ++
      valueList (ranksShape priority xs ks) (groupedValues priority xs u ks) =
        ((atPriority priority xs k) ++ ks.flatMap (atPriority priority xs)).map u
    rw [ih, List.map_append]
    have he := valueList_tabulate_list (rankShape priority xs k) (atPriority priority xs k)
      (slots_rankShape priority xs k) u
    exact congrArg (fun l => l ++ (ks.flatMap (atPriority priority xs)).map u) he

def packAtBound (c : StateCatalogue S priority) (bound : Nat) (hb : ∀ s, priority s < bound)
    (a : Tuple ProofOrder c.signs.length) :
    Value ProofOrder (ranksShape priority c.states (List.range bound)) :=
  packBlocks (priorityBlocks priority c.states bound) ((c.signs_priorityBlocks bound hb).symm ▸ a)

def unpackAtBound (c : StateCatalogue S priority) (bound : Nat) (hb : ∀ s, priority s < bound)
    (x : Value ProofOrder (ranksShape priority c.states (List.range bound))) :
    Tuple ProofOrder c.signs.length :=
  (c.signs_priorityBlocks bound hb) ▸ unpackBlocks (priorityBlocks priority c.states bound) x

theorem packAtBound_unpacked (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound)
    (x : Value ProofOrder (ranksShape priority c.states (List.range bound))) :
    c.packAtBound bound hb (c.unpackAtBound bound hb x) = x := by
  unfold packAtBound unpackAtBound
  have hr := relabel_back (c.signs_priorityBlocks bound hb).symm
    (unpackBlocks (priorityBlocks priority c.states bound) x)
  exact (congrArg (packBlocks (priorityBlocks priority c.states bound)) hr).trans (pack_unpack _ x)

noncomputable def operatorAtBound (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) (rhs : S → Expr S) :
    Value ProofOrder (ranksShape priority c.states (List.range bound)) →
      Value ProofOrder (ranksShape priority c.states (List.range bound)) :=
  groupedOperator (priorityBlocks priority c.states bound)
    ((c.signs_priorityBlocks bound hb).symm ▸ c.operator rhs)

theorem packAtBound_eq (c : StateCatalogue S priority) (bound : Nat) (hb : ∀ s, priority s < bound)
    (a : Tuple ProofOrder c.signs.length) :
    c.packAtBound bound hb a =
      groupedValues priority c.states (c.valueAt a) (List.range bound) := by
  apply valueList_injective (ranksShape priority c.states (List.range bound))
  change valueList (Shape.blockProduct (blockShapes (priorityBlocks priority c.states bound)))
    (packBlocks (priorityBlocks priority c.states bound) ((c.signs_priorityBlocks bound hb).symm ▸ a)) = _
  rw [valueList_pack, valueList_relabel, c.valueList_tuple,
    valueList_groupedValues, concat_priority_filters priority bound c.states c.sorted
      (fun s _ => hb s)]

theorem operatorAtBound_packed (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) (rhs : S → Expr S)
    (a : Tuple ProofOrder c.signs.length) :
    c.operatorAtBound bound hb rhs (c.packAtBound bound hb a) =
      c.packAtBound bound hb (c.operator rhs a) := by
  unfold operatorAtBound groupedOperator packAtBound
  rw [unpack_pack]
  exact congrArg (packBlocks (priorityBlocks priority c.states bound))
    (relabel_apply (c.signs_priorityBlocks bound hb).symm (c.operator rhs) a)

theorem operatorAtBound_values (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) (rhs : S → Expr S) (u : S → ProofOrder) :
    c.operatorAtBound bound hb rhs (groupedValues priority c.states u (List.range bound)) =
      groupedValues priority c.states (fun s => (rhs s).evalProofOrder u) (List.range bound) := by
  have he : c.valueAt (c.tupleOfValues u) = u := funext (c.valueAt_tupleOfValues u)
  have hp := c.packAtBound_eq bound hb (c.tupleOfValues u)
  rw [he] at hp
  rw [← hp, c.operatorAtBound_packed, c.packAtBound_eq]
  have hoper : c.valueAt (c.operator rhs (c.tupleOfValues u)) =
      fun s => (rhs s).evalProofOrder u := by
    funext s
    rw [c.operator_value, he]
  rw [hoper]

theorem operatorAtBound_def (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) (rhs : S → Expr S) :
    language.Def (ranksShape priority c.states (List.range bound))
      (ranksShape priority c.states (List.range bound)) (c.operatorAtBound bound hb rhs) :=
  language.definableGrouped (priorityBlocks priority c.states bound)
    (relabel_def (c.signs_priorityBlocks bound hb).symm (c.operator rhs) (c.operator_definable rhs))

theorem solve_blocks (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) (rhs : S → Expr S) :
    BlockHierarchy (blockShapes (priorityBlocks priority c.states bound))
      (c.operatorAtBound bound hb rhs) (c.packAtBound bound hb (c.solve rhs)) :=
  language.groupedHierarchy (priorityBlocks priority c.states bound)
    (relabel_def (c.signs_priorityBlocks bound hb).symm (c.operator rhs) (c.operator_definable rhs))
    (relabel_hierarchy (c.signs_priorityBlocks bound hb).symm (c.solve_hierarchy rhs))

theorem groupedValues_injective (c : StateCatalogue S priority) (bound : Nat)
    (hb : ∀ s, priority s < bound) {u v : S → ProofOrder}
    (h : groupedValues priority c.states u (List.range bound) =
      groupedValues priority c.states v (List.range bound)) :
    u = v := by
  have he := congrArg (valueList (ranksShape priority c.states (List.range bound))) h
  rw [valueList_groupedValues, valueList_groupedValues,
    concat_priority_filters priority bound c.states c.sorted (fun s _ => hb s)] at he
  funext s
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (c.exhaustive s)
  have hi := getElem_congr (i := j.val) (j := j.val) he rfl (by simp)
  simpa only [List.getElem_map, ← List.get_eq_getElem, hj] using hi

section Projection
variable {T : Type} {priority' : T → Nat}
variable (π : T → S) (ranks : ∀ t, priority' t = priority (π t))
variable (c : StateCatalogue S priority) (d : StateCatalogue T priority')
include ranks

theorem projected_rank_mem (k : Nat) (i : Fin (slots (rankShape priority' d.states k))) :
    π (rankEntry priority' d.states k i) ∈ atPriority priority c.states k := by
  have hr := rankEntry_mem priority' d.states k i
  exact mem_atPriority.mpr ⟨c.exhaustive _, (ranks _).symm.trans (mem_atPriority.mp hr).2⟩

noncomputable def projectRank (k : Nat) (i : Fin (slots (rankShape priority' d.states k))) :
    Fin (slots (rankShape priority c.states k)) :=
  Fin.cast (slots_rankShape priority c.states k).symm
    (Classical.choose (List.mem_iff_get.mp (projected_rank_mem π ranks c d k i)))

theorem projectRank_entry (k : Nat) (i : Fin (slots (rankShape priority' d.states k))) :
    rankEntry priority c.states k (projectRank π ranks c d k i) =
      π (rankEntry priority' d.states k i) := by
  have hr := Classical.choose_spec (List.mem_iff_get.mp (projected_rank_mem π ranks c d k i))
  simpa [rankEntry, projectRank] using hr

noncomputable def stateCopies : (ks : List Nat) →
    BlockRefinement ProofOrder
      (blockShapes (ks.map (priorityBlock priority c.states)))
      (blockShapes (ks.map (priorityBlock priority' d.states)))
  | [] => .nil
  | k :: ks =>
    .cons (signAt k) (proofOrderFibres (projectRank π ranks c d k)) (stateCopies ks)

theorem stateCopies_values (u : S → ProofOrder) (ks : List Nat) :
    (stateCopies π ranks c d ks).duplicate (groupedValues priority c.states u ks) =
      groupedValues priority' d.states (u ∘ π) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hhead : duplicate (projectRank π ranks c d k)
        (tabulate (rankShape priority c.states k) (u ∘ rankEntry priority c.states k)) =
        tabulate (rankShape priority' d.states k) (u ∘ π ∘ rankEntry priority' d.states k) := by
      unfold duplicate
      apply congrArg (tabulate (rankShape priority' d.states k))
      funext i
      rw [flatten_tabulate, Function.comp_apply, projectRank_entry π ranks c d]
      rfl
    exact Prod.ext hhead ih

/-- A priority-preserving refinement gives the same value at every copied
state if its positive equations commute with copying their operands. -/
theorem solve_copy (bound : Nat) (hc : ∀ s, priority s < bound) (hd : ∀ t, priority' t < bound)
    (f : S → Expr S) (g : T → Expr T)
    (commutes : ∀ (v : S → ProofOrder) t,
      (g t).evalProofOrder (v ∘ π) = (f (π t)).evalProofOrder v)
    (t : T) : d.valueAt (d.solve g) t = c.valueAt (c.solve f) (π t) := by
  let k := List.range bound
  let copies := stateCopies π ranks c d k
  have hop : ∀ x, d.operatorAtBound bound hd g (copies.duplicate x) =
      copies.duplicate (c.operatorAtBound bound hc f x) := by
    intro x
    let a := c.unpackAtBound bound hc x
    let v := c.valueAt a
    have hx : x = groupedValues priority c.states v k :=
      (c.packAtBound_unpacked bound hc x).symm.trans (c.packAtBound_eq bound hc a)
    rw [hx]
    change d.operatorAtBound bound hd g
      ((stateCopies π ranks c d k).duplicate (groupedValues priority c.states v k)) =
      (stateCopies π ranks c d k).duplicate
        (c.operatorAtBound bound hc f (groupedValues priority c.states v k))
    rw [stateCopies_values, d.operatorAtBound_values, c.operatorAtBound_values, stateCopies_values]
    apply congrArg (fun v => groupedValues priority' d.states v k)
    exact funext (commutes v)
  have hmono : ShapeMono (ranksShape priority' d.states k) (ranksShape priority' d.states k)
      (d.operatorAtBound bound hd g) := by
    intro x y h
    exact language.mono (d.operatorAtBound_def bound hd g) h
  have hCopy := copies.copyHierarchy (c.solve_blocks bound hc f) (d.solve_blocks bound hd g)
    hmono hop
  rw [c.packAtBound_eq, d.packAtBound_eq] at hCopy
  change groupedValues priority' d.states (d.valueAt (d.solve g)) k =
    (stateCopies π ranks c d k).duplicate (groupedValues priority c.states (c.valueAt (c.solve f)) k)
    at hCopy
  rw [stateCopies_values] at hCopy
  exact congrFun (d.groupedValues_injective bound hd hCopy) t

theorem solve_copy_reindex (bound : Nat) (hc : ∀ s, priority s < bound)
    (hd : ∀ t, priority' t < bound)
    (f : S → Expr S) (g : T → Expr T) (preserves : ∀ t, (g t).reindex π = f (π t))
    (t : T) : d.valueAt (d.solve g) t = c.valueAt (c.solve f) (π t) :=
  solve_copy π ranks c d bound hc hd f g (fun v t => by rw [← Expr.reindex_eval, preserves]) t

end Projection

end StateCatalogue
end MuMALL.Profile
