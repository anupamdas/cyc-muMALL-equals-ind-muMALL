import MuMALL.ProfileDual
import MuMALL.ComparisonCompiler

/-! Shifting every priority by one preserves the ordered state catalogue
and reverses every sign. Its dual-expression solution is the original
solution with linear negation applied at each state. -/

namespace MuMALL.HES.DualSigns

def forwardCoord : (j : DualSigns ss ts) → Coord ss.length → Coord ts.length
  | .nil, i => nomatch i
  | .cons _ _, .head => .head
  | .cons _ j, .tail i => .tail (forwardCoord j i)

@[simp] theorem forwardCoord_index (j : DualSigns ss ts) (i : Coord ss.length) :
    (j.forwardCoord i).index = i.index := by
  induction j with
  | nil => nomatch i
  | cons s j ih =>
    cases i with
    | head => rfl
    | tail i => exact congrArg (· + 1) (ih i)

@[simp] theorem get_forwardCoord {A : Type} [LE A] (d : OrderDual A)
    (j : DualSigns ss ts) (i : Coord ss.length) (x : Tuple A ss.length) :
    Tuple.get (j.forwardCoord i) (j.forward d x) = d.dual (Tuple.get i x) := by
  induction j with
  | nil => nomatch i
  | cons s j ih =>
    cases i with
    | head => rfl
    | tail i => exact ih i x.2

end MuMALL.HES.DualSigns

namespace MuMALL.Profile.StateCatalogue

open HES ProfilePersistence

variable {S : Type} {priority : S → Nat}

def shift (c : StateCatalogue S priority) : StateCatalogue S (fun s => priority s + 1) where
  states := c.states
  exhaustive := c.exhaustive
  nodup := c.nodup
  sorted := c.sorted.imp (fun h => Nat.succ_le_succ h)

theorem signAt_shift (n : Nat) : signAt (n + 1) = (signAt n).flip := by
  unfold signAt
  by_cases h : n % 2 = 0
  · have odd : (n + 1) % 2 ≠ 0 := by omega
    simp [h, odd, Sign.flip]
  · have even : (n + 1) % 2 = 0 := by omega
    simp [h, even, Sign.flip]

theorem signs_shift (c : StateCatalogue S priority) :
    c.shift.signs = c.signs.map Sign.flip := by
  unfold signs shift
  simp only [List.map_map, Function.comp_def, signAt_shift]

def signAlignment (c : StateCatalogue S priority) :
    HES.DualSigns c.signs c.shift.signs :=
  c.signs_shift.symm ▸ HES.DualSigns.ofList c.signs

theorem valueAt_forward (c : StateCatalogue S priority)
    (x : Tuple ProofOrder c.signs.length) (s : S) :
    c.shift.valueAt (c.signAlignment.forward proofOrderDual x) s =
      (c.valueAt x s).dual := by
  let i := CoordIndex.fromIndex c.signs.length (c.encode s)
  let j := c.signAlignment.forwardCoord i
  have indices : CoordIndex.toIndex j = c.shift.encode s := by
    apply c.shift.decode_injective
    rw [c.shift.decode_encode]
    have h : (CoordIndex.toIndex j).val = (CoordIndex.toIndex i).val := by
      simp only [CoordIndex.val_to, j, DualSigns.forwardCoord_index]
    have decode_eq : c.shift.decode (CoordIndex.toIndex j) = c.decode (CoordIndex.toIndex i) := by
      unfold decode
      exact congrArg c.states.get (Fin.ext h)
    rw [decode_eq]
    simp [i]
  unfold valueAt
  rw [← indices]
  change FormulaLanguage.flatten _ (c.signAlignment.forward proofOrderDual x) (CoordIndex.toIndex j) =
    (FormulaLanguage.flatten c.space x (c.encode s)).dual
  rw [CoordIndex.flatten_to, DualSigns.get_forwardCoord]
  conv =>
    rhs
    rw [show c.encode s = CoordIndex.toIndex i by simp [i], CoordIndex.flatten_to]
  rfl

theorem dual_backward_value (c : StateCatalogue S priority)
    (x : Tuple ProofOrder c.shift.signs.length) (s : S) :
    (c.valueAt (c.signAlignment.backward proofOrderDual x) s).dual =
      c.shift.valueAt x s := by
  rw [← c.valueAt_forward, DualSigns.forward_backward]

private theorem values_ext (c : StateCatalogue S priority)
    {x y : Tuple ProofOrder c.signs.length}
    (h : ∀ s, c.valueAt x s = c.valueAt y s) : x = y := by
  apply Tuple.by_coord
  intro i
  have hi := h (c.decode (CoordIndex.toIndex i))
  simpa [StateCatalogue.valueAt, CoordIndex.flatten_to] using hi

theorem operator_negate_shift (c : StateCatalogue S priority) (e : S → Expr S) :
    c.signAlignment.operator proofOrderDual (c.operator e) =
      c.shift.operator (fun s => (e s).negate) := by
  funext x
  apply values_ext
  intro s
  change c.shift.valueAt (c.signAlignment.forward proofOrderDual
    (c.operator e (c.signAlignment.backward proofOrderDual x))) s =
      c.shift.valueAt (c.shift.operator (fun s => (e s).negate) x) s
  rw [c.valueAt_forward, c.operator_value, c.shift.operator_value, ← Expr.eval_negate]
  congr 1
  funext v
  exact c.dual_backward_value x v

theorem solve_negate_shift (c : StateCatalogue S priority) (e : S → Expr S) (s : S) :
    c.shift.valueAt (c.shift.solve (fun x => (e x).negate)) s =
      (c.valueAt (c.solve e) s).dual := by
  have transformed := c.signAlignment.hierarchy proofOrderDual (c.solve_hierarchy e)
  rw [c.operator_negate_shift e] at transformed
  have eq := HES.unique c.shift.signs
    (c.shift.solve_hierarchy (fun x => (e x).negate)) transformed
    (c.shift.operator_mono _)
  rw [eq, c.valueAt_forward]

end MuMALL.Profile.StateCatalogue
