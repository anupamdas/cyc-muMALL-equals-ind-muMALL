import MuMALL.Specification
import MuMALL.Profile

/-! Small boundary examples that guard the specification. -/

namespace MuMALL.SpecificationChecks

open Preproof

private def body : Formula 1 := .var 0
private def greatest : Closed := .nu body
private def least : Closed := .mu body

private def loop (r : RuleInstance) (h : r.premises = [r.conclusion]) : Presentation where
  State := Unit
  states := [()]
  exhaustive s := by cases s; simp
  entry := ()
  label _ := r
  step _ k := if k = 0 then some () else none
  agrees _ k := by
    cases k <;> simp [h]

private def greatestRule : RuleInstance :=
  ⟨[greatest], [[greatest]], .nu [] body⟩
private def leastRule : RuleInstance :=
  ⟨[least], [[least]], .mu [] body⟩

private theorem loop_label (r : RuleInstance) (h : r.premises = [r.conclusion])
    (b : (loop r h).unfold.Branch) (n : Nat) : b.label n = r := by
  have hn := b.follows n
  change ((loop r h).walk () (address b.port n)).map (fun _ => r) = _ at hn
  cases q : (loop r h).walk () (address b.port n) with
  | none => simp [q] at hn
  | some s => exact (Option.some.inj (by simpa [q] using hn)).symm

private theorem loop_port (r : RuleInstance) (h : r.premises = [r.conclusion])
    (b : (loop r h).unfold.Branch) (n : Nat) : b.port n = 0 := by
  have hp := b.premise n
  rw [loop_label r h b n, loop_label r h b (n + 1), h] at hp
  cases hz : b.port n with
  | zero => rfl
  | succ k => simp [hz] at hp

theorem greatest_self_loop :
    CyclicProvable [greatest] := by
  let t := (loop greatestRule rfl).unfold
  refine ⟨t, rfl, Presentation.unfold_regular _, ?_⟩
  intro b
  have labels (n : Nat) : b.label n = greatestRule := loop_label greatestRule rfl b n
  have ports (n : Nat) : b.port n = 0 := loop_port greatestRule rfl b n
  let τ : Thread b 0 :=
    ⟨fun _ => 0,
     fun n _ => by simp [labels, greatestRule],
     fun n _ => by
       rw [labels, ports]
       rfl⟩
  have form (n : Nat) : τ.atFormula n = some greatest := by
    simp [Thread.atFormula, τ, labels, greatestRule]
  refine ⟨0, τ, ⟨fun N => ⟨N, Nat.le_refl _, Nat.zero_le _, ?_⟩, ?_⟩⟩
  · unfold Thread.principalAt
    rw [labels]
    rfl
  · refine ⟨greatest, fun N => ⟨N, Nat.le_refl _, Nat.zero_le _, form N⟩, rfl, ?_⟩
    intro c hc
    obtain ⟨n, _, _, hn⟩ := hc 0
    rw [form n] at hn
    have he := Option.some.inj hn
    subst c
    exact Formula.ClosedBelow.refl _

/-- A regular self-loop is not enough: the same unfolding pattern with
a least binder fails the progressiveness condition. -/
theorem least_self_loop_rejected : ¬ (loop leastRule rfl).unfold.Progressing := by
  let p := loop leastRule rfl
  let path : p.PathFrom () := ⟨fun _ => (), fun _ => 0, rfl, fun _ => rfl⟩
  let b : p.unfold.Branch := path.toBranch
  intro progressing
  obtain ⟨k, τ, _, a, ha, hgreat, _⟩ := progressing b
  obtain ⟨n, _, hn, hformula⟩ := ha k
  have hslot := τ.bounded n hn
  have hl : b.label n = leastRule := loop_label leastRule rfl b n
  rw [hl] at hslot
  have hx : τ.slot n = 0 := by
    change τ.slot n < 1 at hslot
    omega
  have he : a = least := by
    unfold Thread.atFormula at hformula
    rw [hl, hx] at hformula
    exact (Option.some.inj hformula).symm
  subst a
  cases hgreat

/-- Identical formula text does not identify the two positions of exchange. -/
example : (Rule.exchange [] [] greatest greatest).parent 0 0 = some 1 ∧
    (Rule.exchange [] [] greatest greatest).parent 0 1 = some 0 := by decide

/-- Equal tensor premises still lead to the same principal by distinct ports. -/
example : (Rule.tensor [] [] greatest greatest).parent 0 0 = some 0 ∧
    (Rule.tensor [] [] greatest greatest).parent 1 0 = some 0 := by decide

end MuMALL.SpecificationChecks
