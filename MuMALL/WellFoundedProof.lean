import MuMALL.Profile

/-! Finitary soundness in the degenerate case with no infinite branch.
This uses ordinary accessibility of the successor relation on a
presentation. The ν unfolding follows from coinduction. -/

namespace MuMALL

namespace Rule

theorem finitary_sound {Γ ps} (rule : Rule Γ ps)
    (premises : ∀ (k : Nat) (Δ : Sequent), ps[k]? = some Δ → Provable Δ) : Provable Γ := by
  cases rule with
  | id a => exact Provable.ax a
  | one => exact Provable.one
  | top Γ => exact Provable.top Γ
  | bot Γ => exact Provable.bot (premises 0 _ rfl)
  | par Γ a b => exact Provable.par (premises 0 _ rfl)
  | tensor Γ Δ a b =>
    exact Provable.tensor (Γ := Γ) (Δ := Δ) (premises 0 _ rfl) (premises 1 _ rfl)
  | plusL Γ a b => exact Provable.plusLeft (premises 0 _ rfl)
  | plusR Γ a b => exact Provable.plusRight (premises 0 _ rfl)
  | «with» Γ a b => exact Provable.«with» (premises 0 _ rfl) (premises 1 _ rfl)
  | exchange Γ Δ a b => exact Provable.exchange (Γ := Γ) (Δ := Δ) (premises 0 _ rfl)
  | cut Γ Δ a => exact Provable.cut (Γ := Γ) (Δ := Δ) (premises 0 _ rfl) (premises 1 _ rfl)
  | mu Γ body => exact Provable.mu (premises 0 _ rfl)
  | nu Γ body =>
    exact Provable.cut (Γ := Γ) (Δ := [.nu body]) (premises 0 _ rfl)
      (Provable.swap (Entails.nu_prefixed body))

theorem not_unfolding_event {Γ ps} (rule : Rule Γ ps) (hin : rule.unfolded = none)
    (slot : Nat) : ¬ (rule.traceEvent slot).IsUnfold := by
  cases rule <;> simp [Rule.unfolded] at hin <;>
    unfold Rule.traceEvent <;> split <;> simp [Trace.Event.IsUnfold]

end Rule

namespace Presentation

def predecessor (p : Presentation) (child parent : p.State) : Prop :=
  ∃ k, p.step parent k = some child

theorem finitary_of_accessible (p : Presentation) (s : p.State)
    (h : Acc p.predecessor s) : Provable (p.label s).conclusion := by
  induction h with
  | intro v _ ih =>
    apply (p.label v).rule.finitary_sound
    intro k Γ hk
    have heq := p.agrees v k
    rw [hk] at heq
    cases step : p.step v k with
    | none => simp [step] at heq
    | some t =>
      have eq : (p.label t).conclusion = Γ := by simpa [step] using heq
      exact eq ▸ ih t ⟨k, step⟩

/-- If accessibility fails, consecutive non-accessible successors give a
legal infinite branch starting at the same root. -/
theorem infinite_of_not_accessible (p : Presentation) (s : p.State)
    (h : ¬ Acc p.predecessor s) : Nonempty (p.PathFrom s) := by
  classical
  let Bad := {t : p.State // ¬ Acc p.predecessor t}
  have next_exists (t : Bad) : ∃ q : Bad, p.predecessor q.val t.val := by
    apply Classical.byContradiction
    intro no
    apply t.property
    refine Acc.intro t.val ?_
    intro child edge
    apply Classical.byContradiction
    intro childBad
    exact no ⟨⟨child, childBad⟩, edge⟩
  let seq : Nat → Bad :=
    Nat.rec (motive := fun _ => Bad) ⟨s, h⟩
      (fun _ t => Classical.choose (next_exists t))
  have after (n : Nat) : ∃ k, p.step (seq n).val k = some (seq (n + 1)).val :=
    Classical.choose_spec (next_exists (seq n))
  have initial : seq Nat.zero = (⟨s, h⟩ : Bad) := rfl
  exact ⟨{
    vertex := fun n => (seq n).val
    port := fun n => Classical.choose (after n)
    starts := congrArg Subtype.val initial
    follows := fun n => Classical.choose_spec (after n)
  }⟩

theorem finitary_of_no_infinite (p : Presentation) (s : p.State)
    (noBranch : ¬ Nonempty (p.PathFrom s)) : Provable (p.label s).conclusion := by
  classical
  apply p.finitary_of_accessible s
  apply Classical.byContradiction
  intro noAcc
  exact noBranch (p.infinite_of_not_accessible s noAcc)

/-- A progressing regular tree with no fixed-point unfolding rule
already has a finite inductive proof. -/
theorem finitary_of_no_unfold (p : Presentation) (s : p.State)
    (progressing : (p.atState s).unfold.Progressing) (noUnfold : ∀ v, (p.label v).rule.unfolded = none) :
    Provable (p.label s).conclusion := by
  apply p.finitary_of_no_infinite s
  rintro ⟨path⟩
  obtain ⟨k, thread, good⟩ := progressing path.toBranch
  have recurrent := thread.asRun.infinitely_unfolding_of_infinitely_principal
    (thread.infinitelyPrincipal_iff_asRun.mp good.1)
  obtain ⟨i, _, hi⟩ := recurrent 0
  change ((p.label (path.vertex (k + i))).rule.traceEvent (thread.slot (k + i))).IsUnfold at hi
  exact (p.label _).rule.not_unfolding_event (noUnfold _) _ hi

end Presentation
end MuMALL
