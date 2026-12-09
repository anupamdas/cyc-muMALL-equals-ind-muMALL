import Lean
import MuMALL.Monitor

/-! Lifting a least recurrent priority to a recurrent decorated subproof,
with a finite tie-breaker for variables of a single homogeneous block. -/

namespace MuMALL.PriorityProgress

open Monitor

universe u

theorem recurrent_source_of_priority {V : Type u} (catalogue : List V)
    (vertex : Nat → V) (known : ∀ n, vertex n ∈ catalogue)
    (priority : V → Nat) (p : Nat)
    (hit : Recurrent (fun n => priority (vertex n) = p)) :
    ∃ v, Recurrent (fun n => vertex n = v) ∧ priority v = p := by
  classical
  apply Classical.byContradiction
  intro hc
  let active := catalogue.filter (fun v => decide (priority v = p))
  have noRecurrence : ∀ v ∈ active, ¬ Recurrent (fun n => vertex n = v) := by
    intro v hv hr
    have hp := (List.mem_filter.mp hv).2
    exact hc ⟨v, hr, of_decide_eq_true hp⟩
  obtain ⟨k, stopped⟩ := finite_cutoff active (fun v n => vertex n = v) noRecurrence
  obtain ⟨n, hn, hp⟩ := hit k
  have ha : vertex n ∈ active := List.mem_filter.mpr ⟨known n, decide_eq_true hp⟩
  exact stopped (vertex n) ha n hn rfl

/-- An even least recurrent priority gives a recurrent source
with a minimal raw priority. -/
theorem accepts_at_recurrent_source {V : Type u} (catalogue : List V)
    (vertex : Nat → V) (known : ∀ n, vertex n ∈ catalogue)
    (priority : V → Nat)
    (accepts : ∃ p, LeastRecurrent (fun n => priority (vertex n)) p ∧ p % 2 = 0) :
    ∃ v, Recurrent (fun n => vertex n = v) ∧ priority v % 2 = 0 ∧
      ∀ w, Recurrent (fun n => vertex n = w) → priority v ≤ priority w := by
  obtain ⟨p, hp, he⟩ := accepts
  obtain ⟨v, hv, hvp⟩ := recurrent_source_of_priority catalogue vertex known priority p hp.1
  refine ⟨v, hv, hvp.symm ▸ he, ?_⟩
  intro w hw
  rw [hvp]
  exact hp.2 _ (fun N => by obtain ⟨n, hn, h⟩ := hw N; exact ⟨n, hn, congrArg priority h⟩)

end MuMALL.PriorityProgress
