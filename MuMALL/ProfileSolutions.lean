import MuMALL.ProfileLanguage
import MuMALL.FullProfile

/-! Canonical solutions of profile equations in the actual syntactic
proof order, and the full-group endpoint. -/

namespace MuMALL.Profile

open HES

namespace StateCatalogue

variable {S : Type} {priority : S → Nat}

noncomputable def row (c : StateCatalogue S priority) (r : S → ProofOrder) :
    HES.Tuple ProofOrder c.signs.length :=
  FormulaLanguage.tabulate c.space (fun i => r (c.decode i))

@[simp] theorem row_value (c : StateCatalogue S priority) (r : S → ProofOrder) (s : S) :
    c.valueAt (c.row r) s = r s := by
  simp [row, valueAt, FormulaLanguage.flatten_tabulate]

theorem le_iff_valueAt (c : StateCatalogue S priority)
    (x y : HES.Tuple ProofOrder c.signs.length) :
    HES.Tuple.Le c.signs.length x y ↔ ∀ s, c.valueAt x s ≤ c.valueAt y s := by
  constructor
  · intro h s
    exact FormulaLanguage.flatten_le c.space h (c.encode s)
  · intro h
    apply (FormulaLanguage.le_iff_flatten c.space x y).mpr
    intro i
    simpa only [valueAt, encode_decode] using h (c.decode i)

theorem solution_below_prefixed (c : StateCatalogue S priority) (e : S → Expr S)
    (h : ∀ s, priority s % 2 ≠ 0) (candidate : S → Closed)
    (prefixed : ∀ s, Entails ((e s).eval candidate) (candidate s)) :
    ∀ s, Entails (ProofOrder.toFormula (c.valueAt (c.solve e) s)) (candidate s) := by
  have hs : ∀ sign ∈ c.signs, sign = .least := by
    intro sign mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    simp [signAt, h s]
  have blockPoint := sameSignBlock .least c.signs hs (c.solve_hierarchy e) (c.operator_mono e)
  let b := c.row (fun s => ProofOrder.ofFormula (candidate s))
  have hp : HES.Tuple.Le c.signs.length (c.operator e b) b := by
    apply (c.le_iff_valueAt _ _).mpr
    intro s
    have hb : c.valueAt b = (fun s => ProofOrder.ofFormula (candidate s)) :=
      funext (fun s => c.row_value _ s)
    simpa only [operator_value, hb, Expr.evalProofOrder_lift, ProofOrder.ofFormula_le] using prefixed s
  have hle := (c.le_iff_valueAt _ _).mp (blockPoint.least rfl b hp)
  intro s
  have hval := hle s
  simp only [b, row_value] at hval
  exact (ProofOrder.ofFormula_le _ _).mp (by simp only [ProofOrder.of_to]; exact hval)

theorem postfixed_below_solution (c : StateCatalogue S priority) (e : S → Expr S)
    (h : ∀ s, priority s % 2 = 0) (candidate : S → Closed)
    (postfixed : ∀ s, Entails (candidate s) ((e s).eval candidate)) :
    ∀ s, Entails (candidate s) (ProofOrder.toFormula (c.valueAt (c.solve e) s)) := by
  have hs : ∀ sign ∈ c.signs, sign = .greatest := by
    intro sign mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    simp [signAt, h s]
  have blockPoint := sameSignBlock .greatest c.signs hs (c.solve_hierarchy e) (c.operator_mono e)
  let b := c.row (fun s => ProofOrder.ofFormula (candidate s))
  have hp : HES.Tuple.Le c.signs.length b (c.operator e b) := by
    apply (c.le_iff_valueAt _ _).mpr
    intro s
    have hb : c.valueAt b = (fun s => ProofOrder.ofFormula (candidate s)) :=
      funext (fun s => c.row_value _ s)
    simpa only [operator_value, hb, Expr.evalProofOrder_lift, ProofOrder.ofFormula_le] using postfixed s
  have hle := (c.le_iff_valueAt _ _).mp (blockPoint.greatest rfl b hp)
  intro s
  have hval := hle s
  simp only [b, row_value] at hval
  exact (ProofOrder.ofFormula_le _ _).mp (by simp only [ProofOrder.of_to]; exact hval)

end StateCatalogue

noncomputable def catalogue (p : Presentation) (m : Monitor.DPA (p.State × Nat)) :
    StateCatalogue (Decorated p m) (fun x => m.priority x.2) := by
  classical
  exact StateCatalogue.fromList _ (decoratedCatalogue p m) mem_decoratedCatalogue

/-- The representative of the solution at a particular point. All proof
inequalities involving the representative are independent of this choice. -/
noncomputable def value {p : Presentation} (a : Assignment) (maskSyntax : Closed → Closed)
    (start : Marked p) (m : Monitor.DPA (p.State × Nat)) : Closed :=
  let c := catalogue p m
  ProofOrder.toFormula (c.valueAt (c.solve (equation a maskSyntax)) (start, m.initial))

/-- Full components are post-fixed at one, and other components at zero.
This checks the endpoint directly in the same equation system used by
`value`. -/
theorem one_le_fullValue {p : Presentation}
    (hc : ∀ s, (p.label s).rule.isCut = false) (s : p.State) :
    Entails .one (value emptyAssignment id (all p s)
      (Monitor.DPA.constant (p.State × Nat) true)) := by
  classical
  let m := Monitor.DPA.constant (p.State × Nat) true
  let c := catalogue p m
  let cand : Decorated p m → Closed := fun x =>
    if x.1 = all p x.1.node then .one else .zero
  have hCand (t : p.State) (q : m.State) : cand (all p t, q) = .one := by
    simp [cand, all]
  have hpost (x : Decorated p m) :
      Entails (cand x) ((equation emptyAssignment id x).eval cand) := by
    rcases x with ⟨group, q⟩
    by_cases hg : group = all p group.node
    · let t := group.node
      have he : group = all p t := hg
      have hp := full_rhs_postfixed_on hc t m q cand hCand
      simpa only [← he] using
        (show Entails (cand (all p t, q))
          ((equation emptyAssignment id (all p t, q)).eval cand) by
            rw [hCand]; exact hp)
    · simp [cand, hg, Entails.zero_le]
  have sol := c.postfixed_below_solution (equation emptyAssignment id)
    (fun _ => rfl) cand hpost (all p s, m.initial)
  rw [hCand] at sol
  exact sol

theorem conclude_from_full_bound {p : Presentation}
    (hc : ∀ s, (p.label s).rule.isCut = false)
    (high : Entails (value emptyAssignment id (all p p.entry)
        (Monitor.DPA.constant (p.State × Nat) true))
      (parAll (p.label p.entry).conclusion)) :
    Provable (p.label p.entry).conclusion :=
  ProfileBound.conclude _ (one_le_fullValue hc p.entry) high

end MuMALL.Profile
