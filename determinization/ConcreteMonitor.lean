import Determinization
import MuMALL.Result

/-! Supply the verified automata dependency to the exact translation
specification. The remaining theorem arguments are stated in `MuMALL.Result`. -/

namespace MuMALL

theorem finiteBuchiDeterminization : FiniteBuchiDeterminization :=
  fun _ a => a.exists_determinized

theorem cutFreeTranslation_of_transfer
    (transfer : Profile.UniformTransfer) : CutFreeTranslation :=
  cutFreeTranslation_of_remaining finiteBuchiDeterminization transfer

theorem cyclicToInductive_of_transfer
    (transfer : Profile.UniformTransfer) : CyclicToInductive :=
  cyclicToInductive_of_det_transfer finiteBuchiDeterminization transfer

end MuMALL

namespace MuMALL

/-- Cut-free cyclic proofs admit finite inductive proofs of their conclusions. -/
theorem cutFreeTranslation : CutFreeTranslation :=
  cutFreeTranslation_of_determinization finiteBuchiDeterminization

/-- Every cyclic proof admits a finite inductive proof of its conclusion. -/
theorem cyclicToInductive : CyclicToInductive :=
  cyclicToInductive_of_determinization finiteBuchiDeterminization

end MuMALL

namespace MuMALL

theorem no_separator : ¬ ∃ Γ, Separates Γ := by
  rintro ⟨Γ, hc, hn⟩
  exact hn (cyclicToInductive Γ hc)

end MuMALL
