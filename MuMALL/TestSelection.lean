import MuMALL.MaskSchedule
import MuMALL.RawLocal

/-! Choosing the profile monitor family. The exact finite Büchi tests
already exist in ProfileMonitor. A general Büchi determinization result
is made an explicit dependency here. -/

namespace MuMALL

def FiniteBuchiDeterminization : Prop :=
  ∀ (Letter : Type) (a : Monitor.NBA.{0,0} Letter),
    ∃ m : Monitor.DPA.{0,0} Letter, a.DeterminizedBy m

namespace Profile

theorem exists_correct_test (determinize : FiniteBuchiDeterminization)
    {p : Presentation} (a : Assignment) (s : Marked p) :
    ∃ m : Monitor.DPA.{0,0} (p.State × Nat), CorrectTest a s m := by
  obtain ⟨n, hn⟩ := exists_nba a s
  obtain ⟨m, hm⟩ := determinize _ n
  exact ⟨m, fun path => (hm path.word).trans (hn path)⟩

theorem empty_mask : (Formula.mask [] : Closed → Closed) = id :=
  funext Formula.mask_nil

theorem all_cutFree_unfold (p : Presentation)
    (hc : ∀ s, (p.label s).rule.isCut = false) : p.unfold.CutFree := by
  intro u r hu
  change (p.walk p.entry u).map p.label = some r at hu
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some'.mp hu
  exact hc s

@[simp] theorem at_state_entry (p : Presentation) : p.atState p.entry = p := by
  cases p
  rfl

noncomputable def selectTest (determinize : FiniteBuchiDeterminization)
    (p : Presentation) (B : Formula.Mask) (s : Marked p) :
    Monitor.DPA (p.State × Nat) := by
  classical
  exact if B = [] ∧ s = all p p.entry then Monitor.DPA.constant _ true
    else if AllBlocked p (maskAssignment B) then Monitor.DPA.constant _ false
    else Classical.choose (exists_correct_test determinize (maskAssignment B) s)

theorem selectTest_at_root (determinize : FiniteBuchiDeterminization)
    (p : Presentation) :
    selectTest determinize p [] (all p p.entry) = Monitor.DPA.constant _ true := by
  simp [selectTest]

theorem selectTest_terminal (determinize : FiniteBuchiDeterminization)
    (p : Presentation) (B : Formula.Mask) (nonempty : B ≠ [])
    (blocked : AllBlocked p (maskAssignment B)) (s : Marked p) :
    selectTest determinize p B s = Monitor.DPA.constant _ false := by
  classical
  simp [selectTest, nonempty, blocked]

theorem selectTest_correct (determinize : FiniteBuchiDeterminization)
    (p : Presentation) (hc : ∀ s, (p.label s).rule.isCut = false)
    (hv : p.unfold.Progressing) (B : Formula.Mask) (s : Marked p) :
    CorrectTest (maskAssignment B) s (selectTest determinize p B s) := by
  classical
  by_cases hroot : B = [] ∧ s = all p p.entry
  · obtain ⟨rfl, rfl⟩ := hroot
    rw [selectTest_at_root, maskAssignment_nil]
    apply all_monitor_accepts
    · simpa using all_cutFree_unfold p hc
    · simpa using hv
  · by_cases hblocked : AllBlocked p (maskAssignment B)
    · rw [selectTest, if_neg hroot, if_pos hblocked]
      exact all_blocked_monitor_rejects hblocked s
    · rw [selectTest, if_neg hroot, if_neg hblocked]
      exact Classical.choose_spec (exists_correct_test determinize (maskAssignment B) s)

noncomputable def selectTests (determinize : FiniteBuchiDeterminization)
    (p : Presentation) (hc : ∀ s, (p.label s).rule.isCut = false)
    (hv : p.unfold.Progressing) : Tests p :=
  ⟨selectTest determinize p, selectTest_correct determinize p hc hv⟩

theorem selected_terminalBound (determinize : FiniteBuchiDeterminization)
    (p : Presentation) (hc : ∀ s, (p.label s).rule.isCut = false)
    (hv : p.unfold.Progressing) :
    TerminalBound (selectTests determinize p hc hv) := by
  intro B nonempty binderMask blocked s
  change Entails (value (maskAssignment B) (Formula.mask B) s (selectTest determinize p B s))
    (raw (Formula.mask B) s)
  rw [selectTest_terminal determinize p B nonempty blocked s]
  let m := Monitor.DPA.constant (p.State × Nat) false
  let c := catalogue p m
  exact c.solution_below_prefixed (equation (maskAssignment B) (Formula.mask B))
    (fun _ => by change (1 : Nat) % 2 ≠ 0; decide) (fun x => raw (Formula.mask B) x.1)
    (fun x => equation_raw_le B binderMask x (hc x.1.node) (by
      intro a unfoldEq
      have ho := blocked x.1.node a unfoldEq
      cases hvalue : maskAssignment B a with
      | none => simp [hvalue] at ho
      | some P => exact ⟨P, hvalue⟩))
    (s, m.initial)

/-- The remaining transfer assertion with its exact formula hypotheses. -/
def UniformTransfer : Prop :=
  ∀ (p : Presentation), (∀ s, (p.label s).rule.isCut = false) →
    ∀ (tests : Tests p), Transfer tests

theorem full_bound_of_transfer (determinize : FiniteBuchiDeterminization)
    (transfer : UniformTransfer) (p : Presentation)
    (hc : ∀ s, (p.label s).rule.isCut = false) (hv : p.unfold.Progressing)
    (nonempty : binderOrder p ≠ []) :
    Entails (value emptyAssignment id (all p p.entry)
        (Monitor.DPA.constant (p.State × Nat) true))
      (parAll (p.label p.entry).conclusion) := by
  let tests := selectTests determinize p hc hv
  have h := bound_initial tests (selected_terminalBound determinize p hc hv)
    (transfer p hc tests) nonempty (all p p.entry)
  change Entails (value (maskAssignment []) (Formula.mask []) (all p p.entry)
      (selectTest determinize p [] (all p p.entry))) (raw (Formula.mask []) (all p p.entry)) at h
  simpa only [maskAssignment_nil, empty_mask, selectTest_at_root, raw_all] using h

end Profile
end MuMALL
