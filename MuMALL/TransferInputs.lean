import MuMALL.MaskSchedule
import MuMALL.ArenaCertificate
import MuMALL.ArenaProgress
import MuMALL.RawLocal

/-! Matching the abstract arena parameters to the actual syntactic masks
of one step in the size-ordered proof. -/

namespace MuMALL.TransferArena

open Profile TransferPartition

structure Inputs (p : Presentation) where
  tests : Profile.Tests p
  oldMask : Formula.Mask
  binder : Profile.Binder
  parameter : Closed

namespace Inputs

variable {p : Presentation} (I : Inputs p)

def newMask : Formula.Mask := (I.binder.formula, I.parameter) :: I.oldMask

def isGreatest : Bool :=
  match I.binder.sign with
  | .least => false
  | .greatest => true

def blocked : Assignment := maskAssignment I.oldMask

def testFamily : TestFamily p := fun
  | (false, s) => I.tests.choose I.newMask s
  | (true, s) => I.tests.choose I.oldMask s

def arena (s : Marked p) : Context p I.testFamily :=
  ⟨I.blocked, I.binder.formula, I.parameter, I.isGreatest, s⟩

theorem newAssignment_eq :
    maskAssignment I.newMask = enlarge I.blocked I.binder.formula I.parameter := by
  funext A
  by_cases h : A = I.binder.formula
  · simp [newMask, maskAssignment, Formula.maskHit, enlarge, h]
  · simp [newMask, maskAssignment, Formula.maskHit, enlarge, h, blocked]

theorem old_missing (h : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula) :
    I.blocked I.binder.formula = none :=
  Formula.maskHit_none (by simpa only [Formula.widen_zero, ne_comm] using h)

theorem assignments_distinct (h : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula) :
    enlarge I.blocked I.binder.formula I.parameter ≠ I.blocked := by
  intro eq
  have e := congrFun eq I.binder.formula
  simp [enlarge, old_missing I h] at e

noncomputable def rawSyntax (slot : Assignment) : Closed → Closed := by
  classical
  exact if slot = I.blocked then Formula.mask I.oldMask else Formula.mask I.newMask

@[simp] theorem rawSyntax_old :
    I.rawSyntax I.blocked = Formula.mask I.oldMask := by
  classical
  simp [rawSyntax]

theorem rawSyntax_new (h : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula) :
    I.rawSyntax (enlarge I.blocked I.binder.formula I.parameter) = Formula.mask I.newMask := by
  classical
  simp [rawSyntax, assignments_distinct I h]

theorem correct (old : Bool) (s : Marked p) :
    CorrectTest (if old then I.blocked else enlarge I.blocked I.binder.formula I.parameter)
      s (I.testFamily (old,s)) := by
  cases old
  · change CorrectTest (enlarge I.blocked I.binder.formula I.parameter) s _
    rw [← I.newAssignment_eq]
    exact I.tests.correct I.newMask s
  · exact I.tests.correct I.oldMask s

theorem least (h : I.isGreatest = false) :
    I.binder.formula.binder = some .least := by
  cases he : I.binder.sign
  · simp [Binder.formula, ProfileBound.Sign.bind, he, Formula.binder]
  · simp [isGreatest, he] at h

theorem arena_progress (s : Marked p)
    (small : ∀ v A, (p.label v).rule.unfolded = some A →
      A.size < I.binder.formula.size → ∃ Q, Formula.maskHit I.oldMask A = some Q)
    (required : (I.arena s).Node → Role p → ProofOrder)
    (solve : Persistence.Pins (I.arena s).Node (Role p) ProofOrder →
      (I.arena s).Node → Role p → ProofOrder) :
    ((I.arena s).equations I.rawSyntax required solve).progress :=
  (I.arena s).equations_progress I.rawSyntax required solve I.least
    (fun v A hlt hs => by
      obtain ⟨Q, hq⟩ := small v A hlt hs
      simp [arena, blocked, maskAssignment, hq])
    I.correct

end Inputs
end MuMALL.TransferArena

namespace MuMALL.TransferArena

open Profile TransferPartition

namespace Inputs

variable {p : Presentation} (I : Inputs p)

private theorem unfoldedBody_at {Γ ps : _} (r : Rule Γ ps) {k i j : Nat}
    {Δ : Sequent} (a : Binder) (hu : r.unfolded = some a.formula)
    (pr : r.principal = some i) (anc : r.parent k j = some i)
    (prem : ps[k]? = some Δ) :
    Δ[j]? = some (a.body.instantiate a.formula) := by
  cases r <;> simp only [Rule.unfolded, reduceCtorEq] at hu
  case mu Γ E =>
    have he : (Binder.mk .least E).formula = a.formula := Option.some.inj hu
    have ha := Binder.formula_injective he
    subst a
    simp [Rule.principal] at pr
    subst i
    simp [Rule.parent, Rule.unarySlot] at anc
    rcases anc with ⟨⟨rfl, _⟩, rfl⟩
    simp at prem
    subst Δ
    simp [Binder.formula, ProfileBound.Sign.bind]
  case nu Γ E =>
    have he : (Binder.mk .greatest E).formula = a.formula := Option.some.inj hu
    have ha := Binder.formula_injective he
    subst a
    simp [Rule.principal] at pr
    subst i
    simp [Rule.parent, Rule.unarySlot] at anc
    rcases anc with ⟨⟨rfl, _⟩, rfl⟩
    simp at prem
    subst Δ
    simp [Binder.formula, ProfileBound.Sign.bind]

/-- A genuinely born positive group at an arena edge is one of the body
starts counted by the masking induction. -/
theorem born_body_start (s : Marked p) (e : (I.arena s).Edge) (c : Colour p)
    (legal : (I.arena s).base e) (born : (I.arena s).edgeBorn (.positive c) e) :
    fibre ((I.arena s).dst e).val.frame c ∈ bodyStarts p I.binder := by
  obtain ⟨t, hstep, hborn⟩ := born
  rw [Context.dst_of_step e legal.1 hstep]
  obtain ⟨rfl, j, hj⟩ := hborn
  have hf := advance_fresh_fibre I.blocked I.binder.formula I.parameter I.isGreatest
    e.1.val.frame e.2.val t j hj
  change fibre (TransferPartition.advance I.blocked I.binder.formula I.parameter I.isGreatest
      e.1.val.frame e.2.val t)
      (fresh I.blocked I.binder.formula I.parameter e.1.val.frame e.2.val t) ∈
      bodyStarts p I.binder
  rw [hf, bodyStarts_member]
  obtain ⟨i, _, anc, _, _, _, main, hun⟩ := (bornSlot_iff _ _ _ _ _ _).mp hj
  have hp := (p.agrees e.1.val.frame.node e.2.val).symm
  rw [hstep] at hp
  have hval := unfoldedBody_at (p.label e.1.val.frame.node).rule
    I.binder hun main anc hp
  have he : (⟨t, fun i => i == j⟩ : Marked p) = singleton p t j.val := by
    apply congrArg (Marked.mk t)
    funext i
    change (i == j) = decide (i.val = j.val)
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  rw [he]
  exact selected_singleton hval

theorem empty_compare (s : Marked p) (h : empty s = true) :
    Entails ((stage I.tests I.oldMask).profile s)
      ((stage I.tests I.newMask).profile s) := by
  let old := Profile.catalogue p (I.tests.choose I.oldMask s)
  let new := Profile.catalogue p (I.tests.choose I.newMask s)
  have oldVal := old.solve_fixed (equation I.blocked (Formula.mask I.oldMask)) (s, (I.tests.choose I.oldMask s).initial)
  have newVal := new.solve_fixed (equation (maskAssignment I.newMask) (Formula.mask I.newMask)) (s, (I.tests.choose I.newMask s).initial)
  have ho : ProofOrder.ofFormula ((stage I.tests I.oldMask).profile s) = ProofOrder.ofFormula .bot := by
    change ProofOrder.ofFormula (ProofOrder.toFormula (old.valueAt _ (s, _))) = _
    rw [ProofOrder.of_to]
    simpa [equation, h, Expr.evalProofOrder] using oldVal
  have hn : ProofOrder.ofFormula ((stage I.tests I.newMask).profile s) = ProofOrder.ofFormula .bot := by
    change ProofOrder.ofFormula (ProofOrder.toFormula (new.valueAt _ (s, _))) = _
    rw [ProofOrder.of_to]
    simpa [equation, h, Expr.evalProofOrder] using newVal
  apply (ProofOrder.ofFormula_le _ _).mp
  rw [ho, hn]
  exact HES.OrderLaws.refl _

end Inputs
end MuMALL.TransferArena
