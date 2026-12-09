import MuMALL.HESCopying
import MuMALL.FormulaLanguage

/-! Finite fibre maps in the concrete proof order. -/

namespace MuMALL.FormulaLanguage

open HES

private theorem leTop (a : ProofOrder) : a ≤ ProofOrder.ofFormula .top := by
  induction a using Quotient.ind with
  | _ A => exact Provable.top [A.dual]

private theorem zeroLe (a : ProofOrder) : ProofOrder.ofFormula .zero ≤ a := by
  induction a using Quotient.ind with
  | _ A => exact Entails.zero_le A

private theorem leWith (a b c : ProofOrder) :
    a ≤ ProofOrder.«with» b c ↔ a ≤ b ∧ a ≤ c := by
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B =>
      induction c using Quotient.ind with
      | _ C =>
        change Entails A (.«with» B C) ↔ Entails A B ∧ Entails A C
        exact ⟨fun h => ⟨h.trans (Entails.with_left B C), h.trans (Entails.with_right B C)⟩,
          fun h => Entails.with_intro h.1 h.2⟩

private theorem plusLe (a b c : ProofOrder) :
    ProofOrder.plus a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B =>
      induction c using Quotient.ind with
      | _ C =>
        change Entails (.plus A B) C ↔ Entails A C ∧ Entails B C
        exact ⟨fun h => ⟨(Entails.plus_left A B).trans h, (Entails.plus_right A B).trans h⟩,
          fun h => Entails.plus_elim h.1 h.2⟩

def finiteMeet : List ProofOrder → ProofOrder
  | [] => ProofOrder.ofFormula .top
  | a :: as => ProofOrder.«with» a (finiteMeet as)

def finiteJoin : List ProofOrder → ProofOrder
  | [] => ProofOrder.ofFormula .zero
  | a :: as => ProofOrder.plus a (finiteJoin as)

theorem le_finiteMeet (a : ProofOrder) (xs : List ProofOrder) :
    a ≤ finiteMeet xs ↔ ∀ x ∈ xs, a ≤ x := by
  induction xs with
  | nil => exact ⟨fun _ x h => False.elim (List.not_mem_nil h), fun _ => leTop a⟩
  | cons x xs ih =>
    simp only [finiteMeet, leWith, ih, List.mem_cons]
    exact ⟨fun h y hy => hy.elim (fun e => e ▸ h.1) (h.2 y), fun h =>
      ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩⟩

theorem finiteJoin_le (a : ProofOrder) (xs : List ProofOrder) :
    finiteJoin xs ≤ a ↔ ∀ x ∈ xs, x ≤ a := by
  induction xs with
  | nil => exact ⟨fun _ x h => False.elim (List.not_mem_nil h), fun _ => zeroLe a⟩
  | cons x xs ih =>
    simp only [finiteJoin, plusLe, ih, List.mem_cons]
    exact ⟨fun h y hy => hy.elim (fun e => e ▸ h.1) (h.2 y), fun h =>
      ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩⟩

def fibre {X Y : Shape} (p : Fin (slots Y) → Fin (slots X)) (i : Fin (slots X)) :
    List (Fin (slots Y)) :=
  (List.finRange (slots Y)).filter (fun j => decide (p j = i))

theorem mem_fibre {X Y : Shape} (p : Fin (slots Y) → Fin (slots X))
    (i : Fin (slots X)) (j : Fin (slots Y)) : j ∈ fibre p i ↔ p j = i := by
  have h : j.val < (List.finRange (slots Y)).length := by simp
  have hj : j ∈ List.finRange (slots Y) := by simpa using List.getElem_mem h
  simp [fibre, hj]

def duplicate {X Y : Shape} (p : Fin (slots Y) → Fin (slots X))
    (x : Value ProofOrder X) : Value ProofOrder Y :=
  tabulate Y (fun j => flatten X x (p j))

def meetFibres {X Y : Shape} (p : Fin (slots Y) → Fin (slots X))
    (y : Value ProofOrder Y) : Value ProofOrder X :=
  tabulate X (fun i => finiteMeet ((fibre p i).map (flatten Y y)))

def joinFibres {X Y : Shape} (p : Fin (slots Y) → Fin (slots X))
    (y : Value ProofOrder Y) : Value ProofOrder X :=
  tabulate X (fun i => finiteJoin ((fibre p i).map (flatten Y y)))

/-- Any map of finite coordinates induces both fibrewise adjoints. Empty fibres
use the additive top and bottom, although a surjective refinement has none. -/
def proofOrderFibres {X Y : Shape} (p : Fin (slots Y) → Fin (slots X)) :
    HES.FibreMaps ProofOrder X Y where
  duplicate := duplicate p
  meet := meetFibres p
  join := joinFibres p
  mono := by
    intro a b h
    apply (le_iff_flatten Y _ _).mpr
    intro j
    simpa only [duplicate, flatten_tabulate] using flatten_le X h (p j)
  rightAdjoint := by
    intro x y
    rw [le_iff_flatten Y, le_iff_flatten X]
    simp only [duplicate, meetFibres, flatten_tabulate, le_finiteMeet]
    constructor
    · intro h i z hz
      obtain ⟨j, hj, e⟩ := List.mem_map.mp hz
      rw [← e, ← (mem_fibre p i j).mp hj]
      exact h j
    · intro h j
      apply h (p j) (flatten Y y j)
      exact List.mem_map_of_mem ((mem_fibre p (p j) j).mpr rfl)
  leftAdjoint := by
    intro y x
    rw [le_iff_flatten X, le_iff_flatten Y]
    simp only [duplicate, joinFibres, flatten_tabulate, finiteJoin_le]
    constructor
    · intro h j
      apply h (p j) (flatten Y y j)
      exact List.mem_map_of_mem ((mem_fibre p (p j) j).mpr rfl)
    · intro h i z hz
      obtain ⟨j, hj, e⟩ := List.mem_map.mp hz
      rw [← e, ← (mem_fibre p i j).mp hj]
      exact h j

end MuMALL.FormulaLanguage
