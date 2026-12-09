import MuMALL.Integration
import MuMALL.TestSelection
import MuMALL.TransferAssembly
import MuMALL.WellFoundedProof
import MuMALL.CutBinary

namespace MuMALL

/-- Assembly for cut-free proofs, parameterized by Büchi determinization
and the transfer lemma. -/
theorem cutFreeTranslation_of_remaining
    (determinize : FiniteBuchiDeterminization) (transfer : Profile.UniformTransfer) :
    CutFreeTranslation := by
  intro Γ h
  obtain ⟨t, rootEq, regular, progressing, noCut⟩ := h
  let p := t.canonical regular
  have hNoCut : ∀ s, (p.label s).rule.isCut = false := t.canonical_cutFree regular noCut
  have hp : p.unfold = t := t.canonical_unfold regular
  have hProgressing : p.unfold.Progressing := hp.symm ▸ progressing
  have hRoot : (p.label p.entry).conclusion = Γ := by
    change p.unfold.root.conclusion = Γ
    rw [hp, rootEq]
  rw [← hRoot]
  by_cases empty : Profile.binderOrder p = []
  · apply p.finitary_of_no_unfold p.entry (by simpa using hProgressing)
    intro s
    cases he : (p.label s).rule.unfolded with
    | none => rfl
    | some a =>
      obtain ⟨b, hb, _⟩ := Profile.unfold_mem_binders he
      have hmem := (Profile.mem_binderOrder (p := p)).mpr hb
      simp [empty] at hmem
  · exact Profile.conclude_from_full_bound hNoCut
      (Profile.full_bound_of_transfer determinize transfer p hNoCut hProgressing empty)

/-- The resource construction preserves progressiveness and regularity, and its
new endsequent entails the original finitarily. -/
theorem cutNormalization : CutNormalization := by
  intro Γ hp
  obtain ⟨t, rootEq, regular, progressing⟩ := hp
  obtain ⟨cuts, allowed⟩ := CutReduction.finiteCutFormulas t regular
  let machine := CutReduction.ExpansionState.machine t cuts allowed
  obtain ⟨states, complete⟩ := CutReduction.ExpansionState.finite t regular cuts allowed
  refine ⟨CutReduction.resource cuts :: Γ, ⟨machine.tree, ?_,
    machine.tree_regular states (fun _ state _ => complete state),
    CutReduction.ExpansionBranch.expansion_progressing t cuts allowed progressing,
    machine.tree_cutFree (fun state => state.frame.cutFree)⟩,
    CutReduction.remove_resource_front cuts⟩
  rw [← rootEq]
  exact CutReduction.ExpansionState.start_conclusion (allowed := allowed)
    (CutReduction.Source.initial t)

/-- The first stage of the argument, including all binary macro checks. -/
theorem exists_cutFree_separator (h : ∃ Γ, Separates Γ) :
    ∃ Δ, CutFreeSeparates Δ :=
  separate_cutFree cutNormalization h

/-- A parameterized composition of normalization and the cut-free translation. -/
theorem cyclicToInductive_of_det_transfer
    (determinize : FiniteBuchiDeterminization)
    (transfer : Profile.UniformTransfer) :
    CyclicToInductive :=
  compose_translation cutNormalization (cutFreeTranslation_of_remaining determinize transfer)

end MuMALL

namespace MuMALL

/-- Core result with the automata-theoretic dependency stated explicitly. -/
theorem cutFreeTranslation_of_determinization (det : FiniteBuchiDeterminization) :
    CutFreeTranslation :=
  cutFreeTranslation_of_remaining det Profile.uniformTransfer

theorem cyclicToInductive_of_determinization (det : FiniteBuchiDeterminization) :
    CyclicToInductive :=
  compose_translation cutNormalization (cutFreeTranslation_of_determinization det)

end MuMALL
