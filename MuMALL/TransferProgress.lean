import MuMALL.Profile

/-! Progress through splitting groups. A trace's numerical group name is
allowed to be reused at a birth. Continuation and birth are recorded as
separate relations, so numerical equality cannot certify progress. -/

namespace MuMALL.TransferProgress

/-- The owner of a fixed thread before and after each local inference.
A new group starts on the distinguished body exactly when a new-system owner
passes through the newly suppressed unfolding. -/
structure Owners (Role : Type u) (crosses : Nat → Prop) (greatest : Bool) where
  name : Nat → Role
  old : Nat → Bool
  born : Nat → Role → Prop
  continues : Nat → Role → Prop
  initial : born 0 (name 0) ∧ old 0 = false
  stays : ∀ n, old n = true ∨ ¬ crosses n →
    name (n + 1) = name n ∧ old (n + 1) = old n ∧ continues n (name n)
  switches : ∀ n, old n = false → crosses n →
    born (n + 1) (name (n + 1)) ∧ old (n + 1) = greatest

private theorem choose_last {p : Nat → Prop} (bound : Nat)
    (hbound : ∀ n, bound ≤ n → ¬ p n) :
    (∀ n, ¬ p n) ∨ ∃ n, p n ∧ ∀ k, n < k → ¬ p k := by
  classical
  induction bound with
  | zero => exact .inl (fun n => hbound n (Nat.zero_le n))
  | succ bound ih =>
    by_cases hp : p bound
    · exact .inr ⟨bound, hp, fun k hk => hbound k (by omega)⟩
    · apply ih
      intro k hk
      by_cases he : k = bound
      · simpa [he] using hp
      · exact hbound k (by omega)

private theorem choose_first {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, k < n → ¬ p k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ p k
    · obtain ⟨k, hkn, hk⟩ := h
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩

private theorem follow_tail {Role : Type u} {crosses : Nat → Prop} {g : Bool}
    (owners : Owners Role crosses g) (birth : Nat)
    (hkeep : owners.old birth = true ∨ ∀ n, birth ≤ n → ¬ crosses n) :
    ∀ n, birth ≤ n → owners.name n = owners.name birth ∧
      owners.old n = owners.old birth ∧ owners.continues n (owners.name birth) ∧
      (owners.old birth = true ∨ ¬ crosses n) := by
  have hevery (n : Nat) (hn : birth ≤ n) (ha : owners.old n = owners.old birth) :
      owners.old n = true ∨ ¬ crosses n := by
    rcases hkeep with h | h
    · exact .inl (ha.trans h)
    · exact .inr (h n hn)
  have go : ∀ k, owners.name (birth+k) = owners.name birth ∧
      owners.old (birth+k) = owners.old birth := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hn, ho, _⟩ := owners.stays (birth+k) (hevery _ (by omega) ih.2)
      exact ⟨hn.trans ih.1, ho.trans ih.2⟩
  intro n hn
  have hg := go (n-birth)
  rw [Nat.add_sub_of_le hn] at hg
  have hstep := (owners.stays n (hevery n hn hg.2)).2.2
  exact ⟨hg.1, hg.2, hg.1 ▸ hstep, hg.2 ▸ hevery n hn hg.2⟩

private theorem old_false_least {Role : Type u} {crosses : Nat → Prop}
    (owners : Owners Role crosses false) : ∀ n, owners.old n = false := by
  classical
  intro n
  induction n with
  | zero => exact owners.initial.2
  | succ n ih =>
    by_cases h : crosses n
    · exact (owners.switches n ih h).2
    · exact (owners.stays n (.inr h)).2.1.trans ih

private theorem old_false_before_cross {Role : Type u} {crosses : Nat → Prop} {g : Bool}
    (owners : Owners Role crosses g) (n : Nat) (hbefore : ∀ k, k < n → ¬ crosses k) :
    owners.old n = false := by
  induction n with
  | zero => exact owners.initial.2
  | succ n ih =>
    have hz : owners.old n = false := ih (fun k hk => hbefore k (by omega))
    exact (owners.stays n (.inr (hbefore n (by omega)))).2.1.trans hz

/-- On a good old thread choose the final group's actual birth. For a least
binder, a tail avoiding the new unfolding suffices. For a greatest binder,
the first such unfolding starts an old-system group which persists thereafter.

The resulting role continues at every step after its birth. A reused name
alone would not establish this conclusion. -/
theorem Owners.settles {Role : Type u} {crosses : Nat → Prop} {greatest : Bool}
    (owners : Owners Role crosses greatest)
    (leastStops : greatest = false → ∃ cutoff, ∀ n, cutoff ≤ n → ¬ crosses n) :
    ∃ birth, owners.born birth (owners.name birth) ∧
      ∀ n, birth ≤ n → owners.name n = owners.name birth ∧
        owners.old n = owners.old birth ∧ owners.continues n (owners.name birth) ∧
        (owners.old birth = true ∨ ¬ crosses n) := by
  classical
  cases greatest
  · obtain ⟨bound, hb⟩ := leastStops rfl
    rcases choose_last bound hb with hnone | ⟨last, hcross, htail⟩
    · exact ⟨0, owners.initial.1, follow_tail owners 0 (.inr (fun _ _ => hnone _))⟩
    · have hborn := (owners.switches last (old_false_least owners last) hcross).1
      exact ⟨last+1, hborn, follow_tail owners (last+1) (.inr (fun _ h => htail _ (by omega)))⟩
  · by_cases h : ∃ n, crosses n
    · obtain ⟨first, hfirst, hbefore⟩ := choose_first h
      have hp := owners.switches first (old_false_before_cross owners first hbefore) hfirst
      exact ⟨first+1, hp.1, follow_tail owners (first+1) (.inl hp.2)⟩
    · exact ⟨0, owners.initial.1, follow_tail owners 0 (.inr (fun n _ hn => h ⟨n, hn⟩))⟩


end MuMALL.TransferProgress

namespace MuMALL.Presentation

def PathFrom.suffix {p : MuMALL.Presentation} {entry : p.State}
    (path : p.PathFrom entry) (k : Nat) : p.PathFrom (path.vertex k) where
  vertex n := path.vertex (k+n)
  port n := path.port (k+n)
  starts := rfl
  follows n := path.follows (k+n)

end MuMALL.Presentation

namespace MuMALL.TransferProgress

open MuMALL

/-- The occurrence being followed is principal for this particular unfolding. -/
def Crosses {p : MuMALL.Presentation} {entry : p.State} {path : p.PathFrom entry}
    (a : Closed) (τ : Preproof.Thread path.toBranch 0) (n : Nat) : Prop :=
  (p.label (path.vertex n)).rule.principal = some (τ.slot n) ∧
    (p.label (path.vertex n)).rule.unfolded = some a

def enlarged (B : Profile.Assignment) (a P : Closed) : Profile.Assignment :=
  fun b => if b = a then some P else B b

private theorem unfolding_principal_iff {Γ ps} (r : Rule Γ ps) (i : Nat) :
    (r.traceEvent i).IsUnfold ↔
      r.principal = some i ∧ r.unfolded.isSome = true := by
  by_cases h : r.principal = some i
  · cases r <;> simp [Rule.traceEvent, Rule.unfolded, Trace.Event.IsUnfold, h]
  · simp [Rule.traceEvent, Trace.Event.IsUnfold, h]

private theorem unfolding_is_formula {Γ ps} (r : Rule Γ ps) {i : Nat}
    (h : (r.traceEvent i).IsUnfold) : r.unfolded = Γ[i]? := by
  obtain ⟨hp, hu⟩ := (unfolding_principal_iff r i).mp h
  cases r <;> simp only [Rule.unfolded, Option.isSome_none, Bool.false_eq_true] at hu
  all_goals
    simp only [Rule.principal, Option.some.injEq] at hp
    subst i
    simp [List.getElem?_append_right, Rule.unfolded]

theorem crosses_iff_asRun {p : MuMALL.Presentation} {entry : p.State}
    {path : p.PathFrom entry} {a : Closed} (τ : Preproof.Thread path.toBranch 0) (n : Nat) :
    Crosses a τ n ↔ (τ.asRun.event n).IsUnfold ∧ τ.asRun.formula n = a := by
  let r := (p.label (path.vertex n)).rule
  have he : r.traceEvent (τ.slot n) = τ.asRun.event n := by
    change r.traceEvent (τ.slot n) = (path.toBranch.label (0+n)).rule.traceEvent (τ.slot (0+n))
    rw [Nat.zero_add]
    rfl
  have hf : (p.label (path.vertex n)).conclusion[τ.slot n]? =
      some (τ.asRun.formula n) := by
    simpa only [Preproof.Thread.asRun, Nat.zero_add] using τ.atFormula_eq n (Nat.zero_le n)
  constructor
  · rintro ⟨hp, hu⟩
    have hg := (unfolding_principal_iff r (τ.slot n)).mpr ⟨hp, by
      change r.unfolded = some a at hu
      simp [hu]⟩
    refine ⟨he ▸ hg, Option.some.inj (hf.symm.trans ?_)⟩
    exact (unfolding_is_formula r hg).symm.trans hu
  · rintro ⟨hg, hfa⟩
    have h' := he.symm ▸ hg
    obtain ⟨hp, _⟩ := (unfolding_principal_iff r (τ.slot n)).mp h'
    exact ⟨hp, (unfolding_is_formula r h').trans (hf.trans (congrArg some hfa))⟩

private theorem suppressed_of_unfold {Γ ps} (r : Rule Γ ps) (B : Profile.Assignment)
    {i : Nat} (h : (r.traceEvent i).IsUnfold) (hNone : Profile.suppressed r B i = false)
    {b : Closed} (hu : r.unfolded = some b) : B b = none := by
  have hp := ((unfolding_principal_iff r i).mp h).1
  have nh : (B b).isSome = false := by simpa [Profile.suppressed, hp, hu] using hNone
  cases hb : B b with
  | none => rfl
  | some c => simp [hb] at nh

/-- Masking a prefix in size order ensures that an acceptable old thread
crosses a newly blocked least binder only finitely many times. -/
theorem eventually_avoids_new_least {p : MuMALL.Presentation} {entry : p.State}
    {path : p.PathFrom entry} (B : Profile.Assignment) (a : Closed)
    (τ : Preproof.Thread path.toBranch 0) (hτ : τ.Progressing)
    (hLeast : a.binder = some .least)
    (hNone : ∀ n, Profile.suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (hSmaller : ∀ n b, (p.label (path.vertex n)).rule.unfolded = some b →
      b.size < a.size → (B b).isSome = true) :
    ∃ bound, ∀ n, bound ≤ n → ¬ Crosses a τ n := by
  obtain ⟨fs, hfs⟩ := τ.run_formula_cover ((p.atState entry).unfold_regular)
  have hlarge : ∀ n, (τ.asRun.event n).IsUnfold → a.size ≤ (τ.asRun.formula n).size := by
    intro n hn
    let r := (p.label (path.vertex n)).rule
    have he : r.traceEvent (τ.slot n) = τ.asRun.event n := by
      change r.traceEvent (τ.slot n) = (path.toBranch.label (0+n)).rule.traceEvent (τ.slot (0+n))
      rw [Nat.zero_add]
      rfl
    have hrun : (r.traceEvent (τ.slot n)).IsUnfold := he.symm ▸ hn
    have hlook : (p.label (path.vertex n)).conclusion[τ.slot n]? =
        some (τ.asRun.formula n) := by
      simpa only [Preproof.Thread.asRun, Nat.zero_add] using τ.atFormula_eq n (Nat.zero_le n)
    have hu : r.unfolded = some (τ.asRun.formula n) := (unfolding_is_formula r hrun).trans hlook
    have hB := suppressed_of_unfold r B hrun (hNone n) hu
    by_cases hlt : (τ.asRun.formula n).size < a.size
    · have hsome := hSmaller n (τ.asRun.formula n) hu hlt
      simp [hB] at hsome
    · omega
  obtain ⟨bound, hb⟩ := τ.asRun.eventually_avoids_least fs (fun n _ => hfs n)
    (τ.progressing_iff_asRun.mp hτ) hLeast hlarge
  exact ⟨bound, fun n hn hc => hb n hn ((crosses_iff_asRun τ n).mp hc)⟩

theorem enlarged_unsuppressed {Γ ps} (r : Rule Γ ps) (B : Profile.Assignment) (a P : Closed)
    (i : Nat) (hOld : Profile.suppressed r B i = false)
    (hNot : ¬ (r.principal = some i ∧ r.unfolded = some a)) :
    Profile.suppressed r (enlarged B a P) i = false := by
  by_cases hp : r.principal = some i
  · cases hu : r.unfolded with
    | none => simp [Profile.suppressed, hp, hu]
    | some b =>
      have hne : b ≠ a := fun h => hNot ⟨hp, h ▸ hu⟩
      simpa [Profile.suppressed, hp, hu, enlarged, hne] using hOld
  · simp [Profile.suppressed, hp]

end MuMALL.TransferProgress

namespace MuMALL.Presentation

def PathFrom.restrictThread {p : MuMALL.Presentation} {entry : p.State}
    (path : p.PathFrom entry) (τ : Preproof.Thread path.toBranch 0) (k : Nat) :
    Preproof.Thread (path.suffix k).toBranch 0 where
  slot n := τ.slot (k+n)
  bounded n _ := τ.bounded (k+n) (Nat.zero_le _)
  ancestor n _ := τ.ancestor (k+n) (Nat.zero_le _)

theorem PathFrom.restrictThread_progressing {p : MuMALL.Presentation} {entry : p.State}
    (path : p.PathFrom entry) (τ : Preproof.Thread path.toBranch 0) (k : Nat)
    (hτ : τ.Progressing) : (path.restrictThread τ k).Progressing := by
  let σ := path.restrictThread τ k
  have hrec (a : Closed) : σ.recurring a ↔ τ.recurring a := by
    constructor <;> intro h N
    · obtain ⟨n, hn, _, hf⟩ := h N
      exact ⟨k+n, by omega, Nat.zero_le _, hf⟩
    · obtain ⟨n, hn, _, hf⟩ := h (k+N)
      refine ⟨n-k, by omega, Nat.zero_le _, ?_⟩
      change τ.atFormula (k + (n-k)) = some a
      rwa [show k + (n-k) = n by omega]
  have hpr : σ.infinitelyPrincipal ↔ τ.infinitelyPrincipal := by
    constructor <;> intro h N
    · obtain ⟨n, hn, _, hf⟩ := h N
      exact ⟨k+n, by omega, Nat.zero_le _, hf⟩
    · obtain ⟨n, hn, _, hf⟩ := h (k+N)
      refine ⟨n-k, by omega, Nat.zero_le _, ?_⟩
      change τ.principalAt (k + (n-k))
      rwa [show k + (n-k) = n by omega]
  obtain ⟨hinf, a, ha, hGreat, hsub⟩ := hτ
  exact ⟨hpr.mpr hinf, a, (hrec a).mpr ha, hGreat,
    fun b hb => hsub b ((hrec b).mp hb)⟩

end MuMALL.Presentation

namespace MuMALL.TransferProgress

open MuMALL

def ownerMask (B : Profile.Assignment) (a P : Closed) (old : Bool) :
    Profile.Assignment :=
  if old then B else enlarged B a P

/-- A progressing old thread supplies one accepting positive role. The role's
test is run from its actual birth, including when its name was just reused. -/
theorem progressing_gives_persistent_role
    {p : Presentation} {entry : p.State} (path : p.PathFrom entry)
    {Role : Type u} {greatest : Bool} (B : Profile.Assignment) (a P : Closed)
    (τ : Preproof.Thread path.toBranch 0) (hτ : τ.Progressing)
    (hLeast : greatest = false → a.binder = some .least)
    (hNone : ∀ n, Profile.suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (hSmaller : ∀ n b, (p.label (path.vertex n)).rule.unfolded = some b →
      b.size < a.size → (B b).isSome = true)
    (owners : Owners Role (Crosses a τ) greatest)
    (group : (n : Nat) → Profile.Slots p (path.vertex n))
    (owns : ∀ n, Profile.markedAt ⟨path.vertex n, group n⟩ (τ.slot n) = true)
    (test : Nat → Monitor.DPA (p.State × Nat))
    (correct : ∀ n, owners.born n (owners.name n) →
      Profile.CorrectTest (ownerMask B a P (owners.old n)) ⟨path.vertex n, group n⟩ (test n)) :
    ∃ birth, owners.born birth (owners.name birth) ∧
      (∀ n, birth ≤ n → owners.continues n (owners.name birth)) ∧
      (test birth).Accepts (path.suffix birth).word := by
  obtain ⟨birth, hborn, htail⟩ := owners.settles
    (fun h => eventually_avoids_new_least B a τ hτ (hLeast h) hNone hSmaller)
  refine ⟨birth, hborn, fun n hn => (htail n hn).2.2.1, ?_⟩
  apply (correct birth hborn (path.suffix birth)).mpr
  refine ⟨path.restrictThread τ birth, owns birth, path.restrictThread_progressing τ birth hτ, ?_⟩
  intro n
  have hshift := htail (birth+n) (by omega)
  change Profile.suppressed (p.label (path.vertex (birth+n))).rule
    (ownerMask B a P (owners.old birth)) (τ.slot (birth+n)) = false
  cases he : owners.old birth with
  | false =>
    have hno : ¬ Crosses a τ (birth+n) := by simpa [he] using hshift.2.2.2
    exact enlarged_unsuppressed _ B a P _ (hNone _) hno
  | true =>
    simpa [ownerMask, he] using hNone (birth+n)

/-- The negative test accepts when the old side rejects. When the old side
accepts, the previously verified positive-role construction suffices. -/
theorem comparing_tests {Letter : Type} (old : Monitor.DPA Letter)
    (w : Nat → Letter) (hasPositive : Prop)
    (positiveOfOld : old.Accepts w → hasPositive) :
    old.complement.Accepts w ∨ hasPositive := by
  classical
  by_cases h : old.Accepts w
  · exact .inr (positiveOfOld h)
  · exact .inl ((old.accepts_complement w).mpr h)

end MuMALL.TransferProgress
