import MuMALL.Inductive

/-! Induction on the remaining unblocked binders in the concrete
provability preorder. The local requirements are explicit in `MaskStep`.
No assertion here supplies a transfer for a cyclic input. -/

namespace MuMALL
open Formula

/-- The unit convention also applies to the empty group. -/
def parAll : Sequent → Closed
  | [] => .bot
  | A :: Γ => .par A (parAll Γ)

def plusAll : List Closed → Closed
  | [] => .zero
  | A :: Γ => .plus A (plusAll Γ)

namespace Provable

theorem packPar (Γ Δ : Sequent) (h : Provable (Γ ++ Δ)) :
    Provable (Γ ++ [parAll Δ]) := by
  induction Δ generalizing Γ with
  | nil =>
    exact Provable.bot (by simpa using h)
  | cons A Δ ih =>
    have prem : Provable ((Γ ++ [A]) ++ [parAll Δ]) :=
      ih (Γ ++ [A]) (by simpa only [List.append_assoc, List.singleton_append] using h)
    exact Provable.par (Γ := Γ) (by
      simpa only [List.append_assoc, List.singleton_append] using prem)

theorem parIdentity (Γ : Sequent) : Provable (Γ ++ [(parAll Γ).dual]) := by
  induction Γ with
  | nil => exact Provable.one
  | cons A Γ ih =>
    exact Provable.tensor (Γ := [A]) (Δ := Γ) (Provable.ax A) ih

theorem unpackPar (Γ Δ : Sequent) (h : Provable (Γ ++ [parAll Δ])) :
    Provable (Γ ++ Δ) := by
  exact Provable.cut h (parIdentity Δ)

end Provable

namespace Entails

theorem zero_le (A : Closed) : Entails .zero A := Provable.swap (Provable.top [A])

theorem le_plusAll {A : Closed} {Γ : List Closed} (h : A ∈ Γ) :
    Entails A (plusAll Γ) := by
  induction Γ with
  | nil => simp at h
  | cons B Γ ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact plus_left _ _
    · exact (ih h').trans (plus_right _ _)

theorem plusAll_le {Γ : List Closed} {A : Closed}
    (h : ∀ C ∈ Γ, Entails C A) : Entails (plusAll Γ) A := by
  induction Γ with
  | nil => exact zero_le A
  | cons B Γ ih =>
    exact plus_elim (h B (by simp)) (ih (fun C hc => h C (by simp [hc])))

theorem one_tensor_one : Entails .one (.tensor .one .one) :=
  from_one (Provable.tensor (Γ := []) (Δ := []) Provable.one Provable.one)

theorem one_with_one : Entails .one (.«with» .one .one) :=
  with_intro (refl _) (refl _)

end Entails

namespace ProfileBound

universe u

/-- The profile and raw formula at every pointed start, at one masking stage. -/
structure Stage (Start : Type u) where
  profile : Start → Closed
  raw : Start → Closed

def Stage.Bounded {Start : Type u} (stage : Stage Start) : Prop :=
  ∀ s, Entails (stage.profile s) (stage.raw s)

inductive Sign
  | least | greatest
  deriving DecidableEq

def Sign.bind : Sign → Formula 1 → Closed
  | .least => .mu
  | .greatest => .nu

/-- The premises used by one masking step in the written proof.

The list `sites` is intended to contain each distinct pointed body premise
of the formula that is newly masked. `transfer` is the persistence-based
inequality for that stage. It is a premise of this interface. -/
structure MaskStep {Start : Type u} (old : Stage Start) where
  sign : Sign
  body : Formula 1
  sites : List Start
  next : Closed → Stage Start
  rawBody : ∀ P s, s ∈ sites → Entails ((next P).raw s) (body.instantiate P)
  rawAtFixpoint : ∀ s, (next (sign.bind body)).raw s = old.raw s
  rawMonotone : ∀ {P Q : Closed}, Entails P Q → ∀ s,
    Entails ((next P).raw s) ((next Q).raw s)
  transfer : ∀ (P : Closed),
    Entails (sign.bind body) P →
    (∀ s ∈ sites, Entails
      ((match sign with
        | .least => next P
        | .greatest => old).profile s) P) →
    ∀ s, Entails (old.profile s) ((next P).profile s)

theorem MaskStep.bound {Start : Type u} {old : Stage Start} (step : MaskStep old)
    (ih : ∀ P, (step.next P).Bounded) : old.Bounded := by
  rcases step with ⟨sign, body, sites, next, bodyRaw, atFix, rawMono, transfer⟩
  cases sign with
  | least =>
    let A := Formula.mu body
    have births : ∀ s ∈ sites, Entails ((next A).profile s) A := by
      intro s hs
      exact (ih A s).trans ((bodyRaw A s hs).trans (Entails.mu_prefixed body))
    have htrans := transfer A (Entails.refl A) births
    intro s
    exact (htrans s).trans (atFix s ▸ ih A s)
  | greatest =>
    let A := Formula.nu body
    let J := plusAll (sites.map old.profile)
    let P := Formula.plus A J
    have hAP : Entails A P := Entails.plus_left _ _
    have births : ∀ s ∈ sites, Entails (old.profile s) P := by
      intro s hs
      exact (Entails.le_plusAll (List.mem_map_of_mem hs)).trans (Entails.plus_right _ _)
    have htrans := transfer P hAP births
    have hbody : ∀ s ∈ sites, Entails (old.profile s) (body.instantiate P) := by
      intro s hs
      exact (htrans s).trans ((ih P s).trans (bodyRaw P s hs))
    have hpost : Entails P (body.instantiate P) := by
      apply Entails.plus_elim
      · exact (Entails.nu_postfixed body).trans (body.instantiate_mono hAP)
      · apply Entails.plusAll_le
        intro X hX
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hX
        exact hbody s hs
    have hPA : Entails P A := Entails.coinduction hpost
    intro s
    have hraw : Entails ((next P).raw s) (old.raw s) := by
      simpa only [Sign.bind] using (atFix s ▸ rawMono hPA s)
    exact (htrans s).trans ((ih P s).trans hraw)

/-- A finite proof of the bound, with the base justified and all new
parameter values handled before applying induction or coinduction. -/
inductive Schedule {Start : Type u} : Nat → Stage Start → Prop
  | allBlocked {stage : Stage Start} :
      stage.Bounded → Schedule 0 stage
  | earlier {n : Nat} {stage : Stage Start} (step : MaskStep stage) :
      (∀ P, Schedule n (step.next P)) → Schedule (n + 1) stage

theorem Schedule.bound {Start : Type u} {n : Nat} {stage : Stage Start}
    (h : Schedule n stage) : stage.Bounded := by
  induction h with
  | allBlocked h => exact h
  | earlier step _ inductionHypothesis => exact step.bound inductionHypothesis

/-- Recover the actual list sequent from the theorem of its full profile
and the profile bound. The formula `parAll Γ` is used only internally. -/
theorem conclude (Γ : Sequent) {K : Closed} (low : Entails .one K)
    (high : Entails K (parAll Γ)) : Provable Γ := by
  exact Provable.unpackPar [] Γ (Entails.of_one (low.trans high))

end ProfileBound
end MuMALL
