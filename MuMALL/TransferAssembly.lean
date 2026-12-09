import MuMALL.TransferInputs
import MuMALL.TransferUnary
import MuMALL.TransferProjection
import MuMALL.ArenaLocal
import MuMALL.ArenaEntry
import MuMALL.TestSelection

/-! Connect the exact canonical profiles to the arena comparison.
The checked port rules supply the local finitary comparison. -/

namespace MuMALL.TransferArena

open Profile TransferPartition

namespace Inputs

variable {p : Presentation} (I : Inputs p)

private theorem assignment_key_false (s : Marked p) (q : Marked p) :
    (I.arena s).assignmentOfKey (false,q) =
      enlarge I.blocked I.binder.formula I.parameter := rfl

private theorem assignment_key_true (s : Marked p) (q : Marked p) :
    (I.arena s).assignmentOfKey (true,q) = I.blocked := rfl

theorem old_entry_value (s : Marked p) :
    (I.arena s).roleValue I.rawSyntax (I.arena s).root .negative =
      ProofOrder.ofFormula ((stage I.tests I.oldMask).profile s).dual := by
  have hs : (I.arena s).project .negative (I.arena s).root =
      (I.arena s).embed (true,s) (s, (I.testFamily (true,s)).initial) := by
    change (TransferPartition.selected (start s), Track.initial I.testFamily true s) = _
    rw [start_selected]
    rfl
  rw [(I.arena s).roleValue_individual_negative I.rawSyntax (I.arena s).root (true,s) s hs]
  change ProofOrder.ofFormula (Profile.value I.blocked (I.rawSyntax I.blocked)
    s (I.tests.choose I.oldMask s)).dual = _
  rw [I.rawSyntax_old]
  rfl

theorem new_entry_value (s : Marked p)
    (fresh : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula) :
    (I.arena s).roleValue I.rawSyntax (I.arena s).root (.positive 0) =
      ProofOrder.ofFormula ((stage I.tests I.newMask).profile s) := by
  have hs : (I.arena s).project (.positive 0) (I.arena s).root =
      (I.arena s).embed (false,s) (s, (I.testFamily (false,s)).initial) := by
    change (fibre (start s) 0, (I.arena s).root.val.positive 0) = _
    rw [entry_fibre_zero, (I.arena s).root_positive_initial]
    rfl
  rw [(I.arena s).roleValue_individual_positive I.rawSyntax (I.arena s).root 0 (false,s) s hs,
    I.assignment_key_false, I.rawSyntax_new fresh, ← I.newAssignment_eq]
  rfl

private theorem newborn_tracker (s : Marked p) (e : (I.arena s).Edge) (c : Colour p)
    (legal : (I.arena s).base e) (born : (I.arena s).edgeBorn (.positive c) e) :
    ((I.arena s).dst e).val.positive c =
      Track.initial I.testFamily I.isGreatest (fibre ((I.arena s).dst e).val.frame c) := by
  obtain ⟨t, hstep, hborn⟩ := born
  rw [Context.dst_of_step e legal.1 hstep]
  exact advance_positive_born _ _ _ _ _ _ _ _ hborn

theorem birth_bound (s : Marked p)
    (fresh : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula)
    (births : ∀ q ∈ bodyStarts p I.binder,
      Entails
        ((match I.binder.sign with
          | .least => stage I.tests I.newMask
          | .greatest => stage I.tests I.oldMask).profile q) I.parameter) :
    (I.arena s).BirthBound I.rawSyntax := by
  intro e legal role born
  cases role with
  | negative => exact False.elim born
  | positive c =>
    let ctx := I.arena s
    let q := fibre (ctx.dst e).val.frame c
    let key : Start p := (I.isGreatest,q)
    have hq : q ∈ bodyStarts p I.binder := I.born_body_start s e c legal born
    have hentry : ctx.project (.positive c) (ctx.dst e) =
        ctx.embed key (q, (I.testFamily key).initial) := by
      change (q, (ctx.dst e).val.positive c) = _
      rw [I.newborn_tracker s e c legal born]
      rfl
    change ctx.roleValue I.rawSyntax (ctx.dst e) (.positive c) ≤ _
    rw [ctx.roleValue_individual_positive I.rawSyntax (ctx.dst e) c key q hentry]
    cases h : I.binder.sign
    · have hek : key = (false, q) := by simp [key, isGreatest, h]
      rw [hek, I.assignment_key_false, I.rawSyntax_new fresh, ← I.newAssignment_eq]
      exact (ProofOrder.ofFormula_le _ _).mpr (by simpa only [h] using births q hq)
    · have hek : key = (true, q) := by simp [key, isGreatest, h]
      rw [hek, I.assignment_key_true, I.rawSyntax_old]
      exact (ProofOrder.ofFormula_le _ _).mpr (by simpa only [h] using births q hq)

theorem transfer_of_port_local (s : Marked p)
    (fresh : ∀ pair ∈ I.oldMask, pair.1 ≠ I.binder.formula)
    (small : ∀ v A, (p.label v).rule.unfolded = some A →
      A.size < I.binder.formula.size → ∃ Q, Formula.maskHit I.oldMask A = some Q)
    (births : ∀ q ∈ bodyStarts p I.binder,
      Entails
        ((match I.binder.sign with
          | .least => stage I.tests I.newMask
          | .greatest => stage I.tests I.oldMask).profile q) I.parameter)
    (localProof : (I.arena s).PortLocal I.rawSyntax) :
    Entails ((stage I.tests I.oldMask).profile s) ((stage I.tests I.newMask).profile s) := by
  cases h : empty s with
  | true => exact I.empty_compare s h
  | false =>
    let ctx := I.arena s
    apply ctx.comparison_of_root_values I.rawSyntax _ _ h
    · exact ctx.local_of_ports I.rawSyntax localProof (I.birth_bound s fresh births)
    · exact I.arena_progress s small (ctx.roleValue I.rawSyntax) _
    · exact I.old_entry_value s
    · exact I.new_entry_value s fresh

end Inputs
end MuMALL.TransferArena

namespace MuMALL.Profile

open TransferArena

/-- The transfer inequality of the written proof for the actual finite
comparison arena, with exact canonical profile values at every birth. -/
theorem uniformTransfer : UniformTransfer := by
  intro p hc tests B a P _ _ fresh small le births s
  let I : Inputs p := ⟨tests,B,a,P⟩
  apply I.transfer_of_port_local s fresh small births
  intro v _ input premises birth
  exact TransferArena.closed_local B a.formula P I.isGreatest v.val I.rawSyntax
    I.rawSyntax_old (I.rawSyntax_new fresh) (I.old_missing fresh)
    (hc v.val.frame.node) le input premises birth

end MuMALL.Profile
