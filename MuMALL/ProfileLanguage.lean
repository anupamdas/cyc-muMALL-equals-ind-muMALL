import MuMALL.FormulaLanguage
import MuMALL.Profile

/-!
Compile the positive profile constructors into ordinary μMALL formulas.
A finite ordered catalogue supplies the equation coordinates and their binder
order. The construction uses extremal fixed points in the proof order.
-/

namespace MuMALL.Profile

open HES

def Expr.evalProofOrder {Var : Type} (v : Var → ProofOrder) : Expr Var → ProofOrder
  | .constant a => ProofOrder.ofFormula a
  | .var x => v x
  | .tensor x y => ProofOrder.tensor (x.evalProofOrder v) (y.evalProofOrder v)
  | .par x y => ProofOrder.par (x.evalProofOrder v) (y.evalProofOrder v)
  | .with x y => ProofOrder.«with» (x.evalProofOrder v) (y.evalProofOrder v)
  | .plus x y => ProofOrder.plus (x.evalProofOrder v) (y.evalProofOrder v)

theorem Expr.subst_toFormula {Var : Type} (e : Expr Var) {n : Nat}
    (idx : Var → Fin n) (σ : Fin n → Closed) :
    Formula.subst σ (e.toFormula idx) = e.eval (fun v => σ (idx v)) := by
  induction e <;> simp [Expr.toFormula, Expr.eval, Formula.subst, *]

theorem Expr.evalProofOrder_lift {Var : Type} (e : Expr Var) (v : Var → Closed) :
    e.evalProofOrder (fun s => ProofOrder.ofFormula (v s)) =
      ProofOrder.ofFormula (e.eval v) := by
  induction e <;> simp [Expr.evalProofOrder, Expr.eval, *]

theorem Expr.evaluate_code {Var : Type} (e : Expr Var) {X : HES.Shape}
    (idx : Var → Fin (FormulaLanguage.slots X)) (a : HES.Value ProofOrder X) :
    FormulaLanguage.evaluate (Y := .scalar) (e.toFormula idx) a =
      e.evalProofOrder (fun v => FormulaLanguage.flatten X a (idx v)) := by
  change ProofOrder.ofFormula (Formula.subst
    (FormulaLanguage.flatten X (FormulaLanguage.representatives X a)) (e.toFormula idx)) = _
  rw [e.subst_toFormula, ← e.evalProofOrder_lift]
  congr 1
  funext v
  have h := congrFun (FormulaLanguage.flatten_mapValue X ProofOrder.ofFormula
    (FormulaLanguage.representatives X a)) (idx v)
  change FormulaLanguage.flatten X (FormulaLanguage.liftValues X
    (FormulaLanguage.representatives X a)) (idx v) =
    ProofOrder.ofFormula
      (FormulaLanguage.flatten X (FormulaLanguage.representatives X a) (idx v)) at h
  rw [FormulaLanguage.liftValues_representatives] at h
  exact h.symm

namespace StateCatalogue

def distinct {S : Type} [DecidableEq S] : List S → List S
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct {S : Type} [DecidableEq S] (s : S) (xs : List S) :
    s ∈ distinct xs ↔ s ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [distinct, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun k => k.elim (fun he => he ▸ h) id⟩
    · simp [distinct, h, ih]

theorem nodup_distinct {S : Type} [DecidableEq S] (xs : List S) :
    (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa only [distinct, if_pos h] using ih
    · rw [distinct, if_neg h, List.nodup_cons]
      exact ⟨fun hx => h ((mem_distinct x xs).mp hx), ih⟩

end StateCatalogue

/-- A checked enumeration of all equation variables with smaller priorities
first. Several variables of one priority form one homogeneous block. -/
structure StateCatalogue (S : Type) (priority : S → Nat) where
  states : List S
  exhaustive : ∀ s, s ∈ states
  nodup : states.Nodup
  sorted : states.Pairwise (fun x y => priority x ≤ priority y)

namespace StateCatalogue

variable {S : Type} {priority : S → Nat}

def fromList [DecidableEq S] (priority : S → Nat) (xs : List S)
    (hex : ∀ s, s ∈ xs) : StateCatalogue S priority := by
  let le : S → S → Bool := fun a b => decide (priority a ≤ priority b)
  refine ⟨(distinct xs).mergeSort le, ?_, ?_, ?_⟩
  · intro s
    exact List.mem_mergeSort.mpr ((mem_distinct s xs).mpr (hex s))
  · exact ((List.mergeSort_perm (distinct xs) le).nodup_iff).mpr (nodup_distinct xs)
  · have ht : ∀ a b c, le a b → le b c → le a c := by
      intro a b c hab hbc
      simpa only [le, decide_eq_true_eq] using
        Nat.le_trans (by simpa only [le, decide_eq_true_eq] using hab)
          (by simpa only [le, decide_eq_true_eq] using hbc)
    have hc : ∀ a b, le a b || le b a := by
      intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
    have h := List.sorted_mergeSort ht hc (distinct xs)
    exact h.imp (fun hab => by simpa only [le, decide_eq_true_eq] using hab)

def signAt (n : Nat) : HES.Sign :=
  if n % 2 = 0 then .greatest else .least

def signs (c : StateCatalogue S priority) : List HES.Sign :=
  c.states.map (fun s => signAt (priority s))

abbrev space (c : StateCatalogue S priority) : HES.Shape :=
  .coords c.signs.length

@[simp] theorem slots_coords (n : Nat) : FormulaLanguage.slots (.coords n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [HES.Shape.coords, FormulaLanguage.slots, ih]

theorem slots_eq (c : StateCatalogue S priority) :
    FormulaLanguage.slots c.space = c.states.length := by
  simp [space, signs]

def decode (c : StateCatalogue S priority) (i : Fin (FormulaLanguage.slots c.space)) : S :=
  c.states.get (Fin.cast c.slots_eq i)

noncomputable def encode (c : StateCatalogue S priority) (s : S) :
    Fin (FormulaLanguage.slots c.space) :=
  Fin.cast c.slots_eq.symm (Classical.choose ((List.mem_iff_get.mp (c.exhaustive s))))

@[simp] theorem decode_encode (c : StateCatalogue S priority) (s : S) :
    c.decode (c.encode s) = s := by
  have h := Classical.choose_spec (List.mem_iff_get.mp (c.exhaustive s))
  simpa [encode, decode] using h

theorem decode_injective (c : StateCatalogue S priority)
    {i j : Fin (FormulaLanguage.slots c.space)} (h : c.decode i = c.decode j) : i = j := by
  apply Fin.ext
  have hp := (List.pairwise_iff_getElem.mp c.nodup)
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hn := hp (i := i.val) (j := j.val)
      (by simpa only [c.slots_eq] using i.isLt)
      (by simpa only [c.slots_eq] using j.isLt) hlt
    exact False.elim (hn h)
  · exact heq
  · have hn := hp (i := j.val) (j := i.val)
      (by simpa only [c.slots_eq] using j.isLt)
      (by simpa only [c.slots_eq] using i.isLt) hgt
    exact False.elim (hn h.symm)

@[simp] theorem encode_decode (c : StateCatalogue S priority)
    (i : Fin (FormulaLanguage.slots c.space)) : c.encode (c.decode i) = i :=
  c.decode_injective (c.decode_encode _)

theorem decode_sorted (c : StateCatalogue S priority)
    {i j : Fin (FormulaLanguage.slots c.space)} (lt : i.val < j.val) :
    priority (c.decode i) ≤ priority (c.decode j) :=
  (List.pairwise_iff_getElem.mp c.sorted)
    i.val j.val
    (by simpa only [c.slots_eq] using i.isLt)
    (by simpa only [c.slots_eq] using j.isLt) lt

noncomputable def equationCode (c : StateCatalogue S priority) (rhs : S → Expr S) :
    FormulaLanguage.Code c.space c.space :=
  FormulaLanguage.tabulate c.space (fun i => (rhs (c.decode i)).toFormula c.encode)

noncomputable def operator (c : StateCatalogue S priority) (rhs : S → Expr S) :
    Tuple ProofOrder c.signs.length → Tuple ProofOrder c.signs.length :=
  FormulaLanguage.evaluate (c.equationCode rhs)

noncomputable def valueAt (c : StateCatalogue S priority)
    (v : Tuple ProofOrder c.signs.length) (s : S) : ProofOrder :=
  FormulaLanguage.flatten c.space v (c.encode s)

@[simp] theorem operator_value (c : StateCatalogue S priority) (rhs : S → Expr S)
    (v : Tuple ProofOrder c.signs.length) (s : S) :
    c.valueAt (c.operator rhs v) s = (rhs s).evalProofOrder (c.valueAt v) := by
  unfold valueAt operator FormulaLanguage.evaluate
  simp only [FormulaLanguage.flatten_mapValue, Function.comp_apply,
    equationCode, FormulaLanguage.flatten_tabulate, decode_encode]
  exact (rhs s).evaluate_code c.encode v

theorem operator_definable (c : StateCatalogue S priority) (rhs : S → Expr S) :
    FormulaLanguage.language.Def c.space c.space (c.operator rhs) :=
  FormulaLanguage.definable_formula_vector _

theorem operator_mono (c : StateCatalogue S priority) (rhs : S → Expr S) :
    HES.Tuple.Monotone (c.operator rhs) := by
  intro a b h
  exact FormulaLanguage.language.mono (c.operator_definable rhs) h

noncomputable def solve (c : StateCatalogue S priority) (rhs : S → Expr S) :
    Tuple ProofOrder c.signs.length :=
  Classical.choose (FormulaLanguage.equation_vector_solvable c.signs (c.equationCode rhs))

theorem solve_hierarchy (c : StateCatalogue S priority) (rhs : S → Expr S) :
    HES.Hierarchy c.signs (c.operator rhs) (c.solve rhs) :=
  Classical.choose_spec (FormulaLanguage.equation_vector_solvable c.signs (c.equationCode rhs))

theorem solve_fixed (c : StateCatalogue S priority) (rhs : S → Expr S) (s : S) :
    c.valueAt (c.solve rhs) s = (rhs s).evalProofOrder (c.valueAt (c.solve rhs)) := by
  have ht := HES.fixed c.signs (c.solve_hierarchy rhs)
  have h := c.operator_value rhs (c.solve rhs) s
  rw [ht] at h
  exact h

end StateCatalogue

end MuMALL.Profile
