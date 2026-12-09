import MuMALL.ProfileLanguage

/-! Dualizing a profile complements every priority sign and dualizes all
formula constructors. The two exact nested solutions are mutual duals. -/

namespace MuMALL.HES

universe u

def Sign.flip : Sign → Sign
  | .least => .greatest
  | .greatest => .least

/-- A duality on the scalar proof order. -/
structure OrderDual (A : Type u) [LE A] where
  dual : A → A
  twice : ∀ a, dual (dual a) = a
  reverse : ∀ a b, dual a ≤ dual b ↔ b ≤ a

namespace OrderDual

variable {A : Type u} [LE A] (d : OrderDual A)

theorem extremalFixedPoint (s : Sign) {f : A → A} {a : A} (h : ExtremalFixedPoint s f a) :
    ExtremalFixedPoint s.flip (fun x => d.dual (f (d.dual x))) (d.dual a) := by
  constructor
  · rw [d.twice, h.fixed]
  · intro isLeast x hx
    have wasGreatest : s = .greatest := by cases s <;> simp [Sign.flip] at isLeast ⊢
    have inner : d.dual x ≤ f (d.dual x) := by
      have hx' : d.dual (f (d.dual x)) ≤ d.dual (d.dual x) := by
        simpa only [d.twice] using hx
      exact (d.reverse _ _).mp hx'
    have close := h.greatest wasGreatest (d.dual x) inner
    have reversed := (d.reverse _ _).mpr close
    simpa only [d.twice] using reversed
  · intro isGreatest x hx
    have wasLeast : s = .least := by cases s <;> simp [Sign.flip] at isGreatest ⊢
    have inner : f (d.dual x) ≤ d.dual x := by
      have hx' : d.dual (d.dual x) ≤ d.dual (f (d.dual x)) := by
        simpa only [d.twice] using hx
      exact (d.reverse _ _).mp hx'
    have close := h.least wasLeast (d.dual x) inner
    have reversed := (d.reverse _ _).mpr close
    simpa only [d.twice] using reversed

end OrderDual

/-- An alignment of two flattened block orders with the signs exchanged.
An explicit alignment avoids numerical index transports in the solver. -/
inductive DualSigns : List Sign → List Sign → Type where
  | nil : DualSigns [] []
  | cons (s : Sign) {xs ys : List Sign} :
      DualSigns xs ys → DualSigns (s :: xs) (s.flip :: ys)

def DualSigns.ofList : (ss : List Sign) → DualSigns ss (ss.map Sign.flip)
  | [] => .nil
  | s :: ss => .cons s (ofList ss)

namespace DualSigns

variable {A : Type u} [LE A] (d : OrderDual A)

def forward : (j : DualSigns ss ts) → Tuple A ss.length → Tuple A ts.length
  | .nil, _ => PUnit.unit
  | .cons _ j, t => (d.dual t.1, forward j t.2)

def backward : (j : DualSigns ss ts) → Tuple A ts.length → Tuple A ss.length
  | .nil, _ => PUnit.unit
  | .cons _ j, t => (d.dual t.1, backward j t.2)

theorem backward_forward {ss ts : List Sign} (j : DualSigns ss ts) (x : Tuple A ss.length) :
    backward d j (forward d j x) = x := by
  induction j with
  | nil => cases x; rfl
  | cons s j ih => exact Prod.ext (d.twice x.1) (ih x.2)

theorem forward_backward {ss ts : List Sign} (j : DualSigns ss ts) (x : Tuple A ts.length) :
    forward d j (backward d j x) = x := by
  induction j with
  | nil => cases x; rfl
  | cons s j ih => exact Prod.ext (d.twice x.1) (ih x.2)

theorem forward_le {ss ts : List Sign} (j : DualSigns ss ts) (x y : Tuple A ss.length) :
    Tuple.Le ts.length (forward d j x) (forward d j y) ↔ Tuple.Le ss.length y x := by
  induction j with
  | nil => exact Iff.rfl
  | cons s j ih => exact and_congr (d.reverse _ _) (ih x.2 y.2)

def operator (j : DualSigns ss ts)
    (f : Tuple A ss.length → Tuple A ss.length) : Tuple A ts.length → Tuple A ts.length :=
  fun x => forward d j (f (backward d j x))

theorem hierarchy : ∀ {ss ts : List Sign} (j : DualSigns ss ts)
    {f : Tuple A ss.length → Tuple A ss.length} {a : Tuple A ss.length},
    Hierarchy ss f a → Hierarchy ts (operator d j f) (forward d j a)
  | [], [], .nil, _, _, _ => True.intro
  | _ :: ss, _ :: ts, .cons s j, f, a, ha => by
    obtain ⟨b, grows, innerPoint, outerPoint, tailEq⟩ := ha
    let c (t : A) : Tuple A ts.length := forward d j (b (d.dual t))
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro x y h
      apply (forward_le d j _ _).mpr
      apply grows
      exact (d.reverse (d.dual x) (d.dual y)).mp (by simpa only [d.twice] using h)
    · intro t
      exact hierarchy j (innerPoint (d.dual t))
    · have opEq : outer (operator d (.cons s j) f) c =
          fun t => d.dual (outer f b (d.dual t)) := by
        funext t
        change d.dual (f (d.dual t, backward d j
          (forward d j (b (d.dual t))))).1 = _
        rw [backward_forward]
        rfl
      rw [opEq]
      exact d.extremalFixedPoint s outerPoint
    · change forward d j a.2 = forward d j (b (d.dual (d.dual a.1)))
      rw [d.twice, tailEq]

end DualSigns
end MuMALL.HES

namespace MuMALL.Profile

def proofOrderDual : HES.OrderDual ProofOrder where
  dual := ProofOrder.dual
  twice := by
    intro a
    induction a using Quotient.ind with
    | _ A =>
      change (ProofOrder.ofFormula A).dual.dual = ProofOrder.ofFormula A
      simp only [ProofOrder.ofFormula_dual, Formula.dual_dual]
  reverse := by
    intro a b
    induction a using Quotient.ind
    induction b using Quotient.ind
    change Entails _ _ ↔ Entails _ _
    constructor
    · intro h
      simpa only [Formula.dual_dual] using h.dual
    · exact Entails.dual

def Expr.negate {V : Type} : Expr V → Expr V
  | .constant a => .constant a.dual
  | .var a => .var a
  | .tensor a b => .par a.negate b.negate
  | .par a b => .tensor a.negate b.negate
  | .with a b => .plus a.negate b.negate
  | .plus a b => .with a.negate b.negate

private theorem dual_tensor (a b : ProofOrder) :
    (ProofOrder.tensor a b).dual = ProofOrder.par a.dual b.dual := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rfl

private theorem dual_par (a b : ProofOrder) :
    (ProofOrder.par a b).dual = ProofOrder.tensor a.dual b.dual := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rfl

private theorem dual_with (a b : ProofOrder) :
    (ProofOrder.«with» a b).dual = ProofOrder.plus a.dual b.dual := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rfl

private theorem dual_plus (a b : ProofOrder) :
    (ProofOrder.plus a b).dual = ProofOrder.«with» a.dual b.dual := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  rfl

theorem Expr.eval_negate {V : Type} (expr : Expr V) (value : V → ProofOrder) :
    expr.negate.evalProofOrder (fun i => (value i).dual) =
      (expr.evalProofOrder value).dual := by
  induction expr <;> simp [Expr.negate, Expr.evalProofOrder,
    dual_tensor, dual_par, dual_with, dual_plus, *]

end MuMALL.Profile
