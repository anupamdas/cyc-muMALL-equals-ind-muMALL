import MuMALL.Specification
import MuMALL.ProfileSolutions
import MuMALL.CutBranches

/-! Assembly of the checked implications. The explicit premises of these
theorems describe the integration obligations for the two parts of the proof. -/

namespace MuMALL

/-- The only missing check in the cut-removal component is transport
of an occurrence through each explicit finite rule macro. -/
def CutMacroTransport : Prop :=
  ∀ (t : Preproof) (cuts : List Closed) (allowed : CutReduction.Source.CutList t cuts)
    (b : (CutReduction.ExpansionState.machine t cuts allowed).tree.Branch)
    (k : Nat) (τ : Preproof.Thread (CutReduction.ExpansionBranch.original b) k) (n : Nat),
    k ≤ n → Nonempty (CutReduction.ExpansionBranch.LocalThread b k τ n)

theorem cutNormalization_of_macroTransport (localCheck : CutMacroTransport) :
    CutNormalization := by
  intro Γ hp
  obtain ⟨t, rootEq, regular, progressing⟩ := hp
  obtain ⟨cuts, allowed⟩ := CutReduction.finiteCutFormulas t regular
  let machine := CutReduction.ExpansionState.machine t cuts allowed
  obtain ⟨states, complete⟩ := CutReduction.ExpansionState.finite t regular cuts allowed
  refine ⟨CutReduction.resource cuts :: Γ, ⟨machine.tree, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← rootEq]
    exact CutReduction.ExpansionState.start_conclusion (allowed := allowed)
      (CutReduction.Source.initial t)
  · exact machine.tree_regular states (fun _ state _ => complete state)
  · exact CutReduction.ExpansionBranch.progressing_of_local progressing (localCheck t cuts allowed)
  · exact machine.tree_cutFree (fun state => state.frame.cutFree)
  · exact CutReduction.remove_resource_front cuts

/-- The exact root instance of the profile upper bound. The proof of
`Profile.one_le_fullValue` already checks the other inequality. -/
def FullProfileBounds : Prop :=
  ∀ p : Presentation, (∀ s, (p.label s).rule.isCut = false) → p.unfold.Progressing →
    Entails (Profile.value Profile.emptyAssignment id (Profile.all p p.entry)
      (Monitor.DPA.constant (p.State × Nat) true))
      (parAll (p.label p.entry).conclusion)

theorem cutFreeTranslation_of_fullProfileBounds (bounds : FullProfileBounds) :
    CutFreeTranslation := by
  intro Γ hp
  obtain ⟨t, rootEq, regular, progressing, noCut⟩ := hp
  let p := t.canonical regular
  have hNoCut : ∀ s, (p.label s).rule.isCut = false := t.canonical_cutFree regular noCut
  have hp : p.unfold = t := t.canonical_unfold regular
  have hProgressing : p.unfold.Progressing := hp.symm ▸ progressing
  have hRoot : (p.label p.entry).conclusion = Γ := by
    change p.unfold.root.conclusion = Γ
    rw [hp, rootEq]
  rw [← hRoot]
  exact Profile.conclude_from_full_bound hNoCut (bounds p hNoCut hProgressing)

/-- The translation statement for all regular trees, with open integration
obligations visible as theorem arguments. -/
theorem cyclicToInductive_of_components
    (localCheck : CutMacroTransport) (bounds : FullProfileBounds) :
    CyclicToInductive :=
  compose_translation (cutNormalization_of_macroTransport localCheck)
    (cutFreeTranslation_of_fullProfileBounds bounds)

end MuMALL
