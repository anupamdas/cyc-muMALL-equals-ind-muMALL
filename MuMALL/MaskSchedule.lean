import MuMALL.ProfileMonitor
import MuMALL.ProfileSolutions
import MuMALL.RawProfile

/-! The finite masking schedule and its typed stage obligations. The
induction and coinduction arguments use this interface in ProfileBound. -/

namespace MuMALL.Profile

open ProfileBound

structure Binder where
  sign : Sign
  body : Formula 1
  deriving DecidableEq

def Binder.formula (a : Binder) : Closed :=
  a.sign.bind a.body

def opened {Γ ps} : Rule Γ ps → Option Binder
  | .mu _ E => some ⟨.least, E⟩
  | .nu _ E => some ⟨.greatest, E⟩
  | _ => none

theorem opened_unfolded {Γ ps} (r : Rule Γ ps) :
    (opened r).map Binder.formula = r.unfolded := by
  cases r <;> rfl

def Binders (p : Presentation) : List Binder :=
  p.states.filterMap (fun s => opened (p.label s).rule)

theorem unfold_mem_binders {p : Presentation} {s : p.State} {a : Closed}
    (h : (p.label s).rule.unfolded = some a) :
    ∃ b ∈ Binders p, b.formula = a := by
  rw [← opened_unfolded] at h
  obtain ⟨b, hb, he⟩ := Option.map_eq_some'.mp h
  exact ⟨b, List.mem_filterMap.mpr ⟨s, p.exhaustive s, hb⟩, he⟩

private def bySize (a b : Binder) : Bool := decide (a.formula.size ≤ b.formula.size)

def binderOrder (p : Presentation) : List Binder :=
  (StateCatalogue.distinct (Binders p)).mergeSort bySize

theorem binderOrder_sorted (p : Presentation) :
    (binderOrder p).Pairwise (fun a b => a.formula.size ≤ b.formula.size) := by
  exact (List.sorted_mergeSort (le := bySize)
    (fun a b c hab hbc => by
      simpa [bySize] using
        Nat.le_trans (by simpa [bySize] using hab) (by simpa [bySize] using hbc))
    (fun a b => by simp [bySize, Nat.le_total]) _).imp
      (fun h => by simpa [bySize] using h)

@[simp] theorem mem_binderOrder {p : Presentation} {a : Binder} :
    a ∈ binderOrder p ↔ a ∈ Binders p := by
  simp [binderOrder]

theorem binderOrder_nodup (p : Presentation) : (binderOrder p).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (StateCatalogue.nodup_distinct _)

theorem Binder.formula_injective {a b : Binder} (h : a.formula = b.formula) : a = b := by
  cases a with
  | mk sa ea =>
    cases b with
    | mk sb eb =>
      cases sa <;> cases sb <;> simp_all [Binder.formula, Sign.bind]

theorem Binder.maskFixed (a : Binder) (B : Formula.Mask)
    (fresh : ∀ key ∈ B, key.1 ≠ a.formula) :
    Formula.mask B a.formula = a.sign.bind (Formula.mask B a.body) := by
  rcases a with ⟨sign, E⟩
  cases sign
  · exact Formula.mask_mu_of_fresh B E fresh
  · exact Formula.mask_nu_of_fresh B E fresh

theorem Binder.body_small (a : Binder) : a.body.size < a.formula.size := by
  rcases a with ⟨sign, E⟩
  cases sign <;> simp [Binder.formula, Sign.bind, Formula.size]

theorem Binder.isFixedPoint (a : Binder) : a.formula.isFixedPoint = true := by
  rcases a with ⟨sign, E⟩
  cases sign <;> rfl

/-- A finite safe superset of the body starts. Any pointed singleton
carrying the unfolded body can be used as a summand: the raw-body
inequality holds there too. This avoids requiring a proof that the
catalogue deduplicates the same pointed premise of separate unfoldings. -/
def bodyStarts (p : Presentation) (a : Binder) : List (Marked p) :=
  (markedCatalogue p).filter (fun s => decide (selected s = [a.body.instantiate a.formula]))

theorem bodyStarts_member {p : Presentation} {a : Binder} {s : Marked p} :
    s ∈ bodyStarts p a ↔ selected s = [a.body.instantiate a.formula] := by
  simp [bodyStarts, mem_markedCatalogue]

structure Tests (p : Presentation) where
  choose : Formula.Mask → Marked p → Monitor.DPA (p.State × Nat)
  correct : ∀ B s, CorrectTest (maskAssignment B) s (choose B s)

noncomputable def stage {p : Presentation} (tests : Tests p) (B : Formula.Mask) :
    ProfileBound.Stage (Marked p) :=
  ⟨fun s => value (maskAssignment B) (Formula.mask B) s (tests.choose B s),
   raw (Formula.mask B)⟩

def Covers {p : Presentation} (B : Formula.Mask) (todo : List Binder) : Prop :=
  ∀ s a, (p.label s).rule.unfolded = some a →
    (∃ P, Formula.maskHit B a = some P) ∨ ∃ b ∈ todo, b.formula = a

/-- Transfer obligations for the exact profiles: same old parameter
assignment, one new block, and a finitary bound on every birth. -/
def Transfer {p : Presentation} (tests : Tests p) : Prop :=
  ∀ (B : Formula.Mask) (a : Binder) (P : Closed),
    Formula.BinderMask B →
    (∀ pair ∈ B, pair.1.size ≤ a.formula.size) →
    (∀ pair ∈ B, pair.1 ≠ a.formula) →
    (∀ s x, (p.label s).rule.unfolded = some x → x.size < a.formula.size →
       ∃ Q, Formula.maskHit B x = some Q) →
    Entails (Formula.mask B a.formula) P →
    (∀ s ∈ bodyStarts p a,
      Entails
        ((match a.sign with
          | .least => stage tests ((a.formula, P) :: B)
          | .greatest => stage tests B).profile s) P) →
    ∀ s, Entails ((stage tests B).profile s) ((stage tests ((a.formula, P) :: B)).profile s)

def TerminalBound {p : Presentation} (tests : Tests p) : Prop :=
  ∀ B, B ≠ [] → Formula.BinderMask B → AllBlocked p (maskAssignment B) →
    (stage tests B).Bounded

private theorem new_mask_hit {B : Formula.Mask} {a x P Q : Closed}
    (h : Formula.maskHit B x = some Q) :
    ∃ R, Formula.maskHit ((a,P)::B) x = some R := by
  by_cases e : x = a
  · exact ⟨P, by simp [Formula.maskHit, e]⟩
  · exact ⟨Q, by simp [Formula.maskHit, e, h]⟩

/-- The exact numerical ordering hypotheses imply the quantifier order of
the stage induction. No uniformity of the new parameter is assumed. -/
theorem bound_of_transfer {p : Presentation} (tests : Tests p)
    (terminal : TerminalBound tests) (transfer : Transfer tests)
    (todo : List Binder) (B : Formula.Mask)
    (sorted : todo.Pairwise (fun a b => a.formula.size ≤ b.formula.size))
    (nodup : todo.Nodup) (hB : Formula.BinderMask B)
    (sizes : ∀ b ∈ todo, ∀ pair ∈ B, pair.1.size ≤ b.formula.size)
    (fresh : ∀ b ∈ todo, ∀ pair ∈ B, pair.1 ≠ b.formula)
    (covered : Covers (p := p) B todo) (nonempty : B ≠ [] ∨ todo ≠ []) :
    (stage tests B).Bounded := by
  induction todo generalizing B with
  | nil =>
    apply terminal B (nonempty.resolve_right (fun h => h rfl)) hB
    intro s a ha
    rcases covered s a ha with hh | ⟨b, hb, _⟩
    · obtain ⟨P, hp⟩ := hh
      simp [maskAssignment, hp]
    · simp at hb
  | cons a todo ih =>
    have hSize := sizes a (by simp)
    have hFresh := fresh a (by simp)
    have smallBlocked (s : p.State) (x : Closed)
        (hu : (p.label s).rule.unfolded = some x) (hs : x.size < a.formula.size) :
        ∃ Q, Formula.maskHit B x = some Q := by
      rcases covered s x hu with hh | ⟨b, hb, rfl⟩
      · exact hh
      · have tooLarge : a.formula.size ≤ b.formula.size := by
          rcases List.mem_cons.mp hb with rfl | ht
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp sorted).1 b ht
        omega
    let step : ProfileBound.MaskStep (stage tests B) := {
      sign := a.sign
      body := Formula.mask B a.body
      sites := bodyStarts p a
      next := fun P => stage tests ((a.formula,P)::B)
      rawBody := fun P s hs =>
        raw_body_site s B a.formula P a.body hSize a.body_small (bodyStarts_member.mp hs)
      rawAtFixpoint := fun s => by
        rw [← a.maskFixed B hFresh]
        exact raw_restore s B a.formula
      rawMonotone := fun h s => raw_mask_mono s B a.formula _ _ h
      transfer := fun P hAP births =>
        transfer B a P hB hSize hFresh smallBlocked
          (by rw [a.maskFixed B hFresh]; exact hAP) births }
    apply step.bound
    intro P
    apply ih ((a.formula,P)::B) (List.pairwise_cons.mp sorted).2
      (List.nodup_cons.mp nodup).2
    · intro pair hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact a.isFixedPoint
      · exact hB pair hm
    · intro b hb pair hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (List.pairwise_cons.mp sorted).1 b hb
      · exact sizes b (by simp [hb]) pair hm
    · intro b hb pair hm
      rcases List.mem_cons.mp hm with rfl | hm
      · intro he
        exact (List.nodup_cons.mp nodup).1 (a.formula_injective he ▸ hb)
      · exact fresh b (by simp [hb]) pair hm
    · intro s x hx
      rcases covered s x hx with ⟨Q, hQ⟩ | ⟨b, hb, he⟩
      · exact .inl (new_mask_hit hQ)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inl ⟨P, by simp [Formula.maskHit, ← he]⟩
        · exact .inr ⟨b, hb, he⟩
    · exact .inl (by simp)

theorem bound_initial {p : Presentation} (tests : Tests p)
    (terminal : TerminalBound tests) (transfer : Transfer tests)
    (nonempty : binderOrder p ≠ []) : (stage tests []).Bounded := by
  apply bound_of_transfer tests terminal transfer (binderOrder p) []
    (binderOrder_sorted p) (binderOrder_nodup p)
  · simp [Formula.BinderMask]
  · simp
  · simp
  · intro s a ha
    obtain ⟨b, hb, he⟩ := unfold_mem_binders ha
    exact .inr ⟨b, mem_binderOrder.mpr hb, he⟩
  · exact .inr nonempty

end MuMALL.Profile
