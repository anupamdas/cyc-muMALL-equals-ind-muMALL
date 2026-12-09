import MuMALL.ArenaCertificate
import MuMALL.TransferBirth

namespace MuMALL.TransferArena

open Profile TransferPartition

@[simp] theorem entry_fibre_zero {p : Presentation} (s : Marked p) :
    fibre (start s) 0 = s := by
  cases s with
  | mk node marks =>
    apply congrArg (Marked.mk node)
    funext j
    change ((if marks j then some (0 : Colour p) else none) == some 0) = marks j
    cases hm : marks j <;> simp [hm]

theorem start_hasColour_iff {p : Presentation} (s : Marked p) (c : Colour p) :
    hasColour (start s) c = true ↔ c = 0 ∧ empty s = false := by
  rw [hasColour_iff, empty_false_iff]
  constructor
  · rintro ⟨j, hj⟩
    change (if s.marks j then some (0 : Colour p) else none) = some c at hj
    cases hm : s.marks j
    · simp [hm] at hj
    · exact ⟨(Option.some.inj (by simpa only [hm, if_true] using hj)).symm, j, hm⟩
  · rintro ⟨rfl, j, hj⟩
    exact ⟨j, by simp [start, hj]⟩

theorem entry_roles {p : Presentation} (tests : TestFamily p) (s : Marked p)
    (h : empty s = false) : roles (entry tests s) = [.negative, .positive 0] := by
  change Role.negative :: (((List.finRange (width p + 1)).filter
    (hasColour (start s))).map Role.positive) = _
  have hco : ((List.finRange (width p + 1)).filter (hasColour (start s))) = [0] := by
    apply list_eq_singleton_of_unique
    · have hnodup : (List.finRange (width p + 1)).Nodup := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hij he
        have h := congrArg Fin.val he
        simp at h
        omega
      exact hnodup.filter _
    · apply List.mem_filter.mpr
      refine ⟨?_, (start_hasColour_iff s 0).mpr ⟨rfl, h⟩⟩
      rw [List.finRange_succ]
      simp
    · intro c hc
      exact ((start_hasColour_iff s c).mp (List.mem_filter.mp hc).2).1
  rw [hco]
  rfl

namespace Context

variable {p : Presentation} {tests : TestFamily p} (ctx : Context p tests)

theorem root_roles (h : empty ctx.marked = false) :
    roles ctx.root.val = [.negative, .positive 0] := entry_roles _ _ h

theorem root_positive_initial :
    ctx.root.val.positive 0 = Track.initial tests false ctx.marked := by
  change Track.initial tests false (fibre (start ctx.marked) 0) = _
  rw [entry_fibre_zero]

theorem root_negative_initial :
    ctx.root.val.negative = Track.initial tests true ctx.marked := rfl

theorem comparison_of_root_values (mask : Assignment → Closed → Closed) (old new : Closed)
    (h : empty ctx.marked = false)
    (localProof : ProfilePersistence.FinitaryLocal (ctx.rawEquations mask))
    (branchProgress : (ctx.rawEquations mask).progress)
    (oldValue : ctx.roleValue mask ctx.root .negative = ProofOrder.ofFormula old.dual)
    (newValue : ctx.roleValue mask ctx.root (.positive 0) = ProofOrder.ofFormula new) :
    Entails old new := by
  apply ctx.comparison mask old new localProof branchProgress
  rw [ctx.root_roles h]
  simp [oldValue, newValue]

end Context
end MuMALL.TransferArena
