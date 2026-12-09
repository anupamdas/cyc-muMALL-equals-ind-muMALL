import MuMALL.TransferLocal

/-! At an unfolding the fresh positive position is exactly the single
auxiliary occurrence. Its pointed premise belongs to the stage's finite
list of body starts. -/

namespace MuMALL.TransferArena

open Profile TransferPartition

theorem list_eq_singleton_of_unique {α : Type} {l : List α} {a : α}
    (nd : l.Nodup) (ha : a ∈ l) (unique : ∀ b ∈ l, b = a) : l = [a] := by
  cases l with
  | nil => simp at ha
  | cons b l =>
    have hba := unique b (by simp)
    subst b
    cases l with
    | nil => rfl
    | cons c l =>
      have hc := unique c (List.mem_cons_of_mem _ (by simp))
      subst c
      simp at nd

theorem principal_child_of_unfolding {Γ ps : _} (r : Rule Γ ps)
    {a : Closed} (hu : r.unfolded = some a) {k : Nat} {Δ : Sequent}
    (hp : ps[k]? = some Δ) :
    ∃ i, r.principal = some i ∧ i < Δ.length ∧ r.parent k i = some i := by
  cases r <;> simp only [Rule.unfolded, reduceCtorEq] at hu
  all_goals
    cases k with
    | zero =>
      simp at hp
      subst Δ
      exact ⟨_, rfl, by simp, by simp [Rule.parent, Rule.unarySlot]⟩
    | succ k => simp at hp

theorem born_iff_unary_step {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (k : Nat) (t : p.State)
    (hstep : p.step v.frame.node k = some t) :
    (∃ c, TransferPartition.Born B a P v.frame k t c) ↔
      (p.label v.frame.node).rule.unfolded = some a ∧ B a = none ∧
        ∃ c, principalOwner v = .positive c ∧ v.frame.old c = false := by
  let r := (p.label v.frame.node).rule
  constructor
  · rintro ⟨_, _, j, hb⟩
    obtain ⟨i, c, _, ho, hsup, hmode, hmain, hu⟩ :=
      (bornSlot_iff B a P v.frame k j.val).mp hb
    have hn : B a = none := by
      cases h : B a with
      | none => rfl
      | some F => simp [suppressed, hmain, hu, h] at hsup
    exact ⟨hu, hn, c, by simp [principalOwner, hmain, ho], hmode⟩
  · rintro ⟨hu, hB, c, hown, hmode⟩
    have hseq := (p.agrees v.frame.node k).symm
    rw [hstep] at hseq
    obtain ⟨i, hiMain, hiBound, hiParent⟩ := principal_child_of_unfolding r hu hseq
    have hiOwner : ownerAt v.frame i = some c := by
      change r.principal = some i at hiMain
      unfold principalOwner at hown
      rw [hiMain] at hown
      cases hao : ownerAt v.frame i <;> simp_all
    have hsup : suppressed r B i = false := by simp [r, suppressed, hu, hB]
    refine ⟨fresh B a P v.frame k t, rfl, ⟨i, hiBound⟩, ?_⟩
    exact (bornSlot_iff B a P v.frame k i).mpr
      ⟨i, c, hiParent, hiOwner, hsup, hmode, hiMain, hu⟩

theorem birthNames_eq_singleton {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (k : Nat) (t : p.State) {c : Colour p} (hstep : p.step v.frame.node k = some t)
    (hb : TransferPartition.Born B a P v.frame k t c) :
    birthNames B a P g v k t = [.positive c] := by
  classical
  have hp : Role.positive c ∈ roles (advance B a P g v k t) :=
    (present_iff_mem_roles _ _).mp ((child_colour B a P g v k t c).mpr (.inr hb))
  have hf : birthNames B a P g v k t |>.Nodup := (roles_nodup _).filter _
  apply list_eq_singleton_of_unique hf
  · exact List.mem_filter.mpr ⟨hp, by
      simpa [born_at_step_positive B a P v k hstep c] using hb⟩
  · intro r hr
    have hrb : born B a P v k r := of_decide_eq_true (List.mem_filter.mp hr).2
    cases r with
    | negative => exact False.elim hrb
    | positive d =>
      have hd := (born_at_step_positive B a P v k hstep d).mp hrb
      exact congrArg Role.positive (hd.1.trans hb.1.symm)

end MuMALL.TransferArena
