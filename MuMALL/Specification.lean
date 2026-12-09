import MuMALL.Inductive
import MuMALL.CyclicTrace
import MuMALL.Regular

/-! Public statements for provability in the cyclic and inductive calculi. -/

namespace MuMALL

def CyclicProvable (Γ : Sequent) : Prop :=
  ∃ t : Preproof, t.root.conclusion = Γ ∧ t.Regular ∧ t.Progressing

def CutFreeCyclicProvable (Γ : Sequent) : Prop :=
  ∃ t : Preproof, t.root.conclusion = Γ ∧ t.Regular ∧ t.Progressing ∧ t.CutFree

def CutFreeTranslation : Prop :=
  ∀ Γ, CutFreeCyclicProvable Γ → Provable Γ

def CyclicToInductive : Prop :=
  ∀ Γ, CyclicProvable Γ → Provable Γ

def Equiprovability : Prop :=
  ∀ Γ, CyclicProvable Γ ↔ Provable Γ

def Separates (Γ : Sequent) : Prop :=
  CyclicProvable Γ ∧ ¬ Provable Γ

def CutFreeSeparates (Γ : Sequent) : Prop :=
  CutFreeCyclicProvable Γ ∧ ¬ Provable Γ

theorem cutFree_to_cyclic {Γ : Sequent} :
    CutFreeCyclicProvable Γ → CyclicProvable Γ := by
  rintro ⟨t, hΓ, regular, progressing, _⟩
  exact ⟨t, hΓ, regular, progressing⟩

theorem restrict_cyclic_translation (h : CyclicToInductive) : CutFreeTranslation :=
  fun Γ ht => h Γ (cutFree_to_cyclic ht)

/-- General logical form of the independent input-cut reduction. -/
def CutNormalization : Prop :=
  ∀ Γ, CyclicProvable Γ →
    ∃ Δ, CutFreeCyclicProvable Δ ∧ (Provable Δ → Provable Γ)

theorem separate_cutFree (normalize : CutNormalization)
    (h : ∃ Γ, Separates Γ) : ∃ Δ, CutFreeSeparates Δ := by
  obtain ⟨Γ, hp, hn⟩ := h
  obtain ⟨Δ, hd, lift⟩ := normalize Γ hp
  exact ⟨Δ, hd, fun hd' => hn (lift hd')⟩

theorem compose_translation (normalize : CutNormalization)
    (translate : CutFreeTranslation) : CyclicToInductive := by
  intro Γ hp
  obtain ⟨Δ, hΔ, lift⟩ := normalize Γ hp
  exact lift (translate Δ hΔ)

end MuMALL
