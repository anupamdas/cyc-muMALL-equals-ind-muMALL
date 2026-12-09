import Std
import MuMALL.Formula

namespace MuMALL.Trace

/-- A property holds at arbitrary late indices. -/
def InfOften (p : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ p i

/-- A property holds on a tail of the sequence. -/
def Eventually (p : Nat → Prop) : Prop := ∃ n, ∀ i, n ≤ i → p i

theorem InfOften.mono {p q : Nat → Prop} (h : InfOften p) (f : ∀ i, p i → q i) :
    InfOften q := by
  intro n
  obtain ⟨i, hi, hp⟩ := h n
  exact ⟨i, hi, f i hp⟩

theorem InfOften.not_eventually_not {p : Nat → Prop} (h : InfOften p) :
    ¬ Eventually (fun i => ¬ p i) := by
  rintro ⟨n, hn⟩
  obtain ⟨i, hi, hp⟩ := h n
  exact hn i hi hp

theorem eventually_not_of_not_infOften {p : Nat → Prop} (h : ¬ InfOften p) :
    Eventually (fun i => ¬ p i) := by
  classical
  apply Classical.byContradiction
  intro nh
  apply h
  intro n
  apply Classical.byContradiction
  intro hn
  apply nh
  refine ⟨n, ?_⟩
  intro i hi hp
  exact hn ⟨i, hi, hp⟩

theorem eventually_all_of_list {α : Type u} {l : List α} {p : α → Nat → Prop}
    (h : ∀ a ∈ l, Eventually (p a)) :
    Eventually (fun i => ∀ a ∈ l, p a i) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨m, hm⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max n m, ?_⟩
    intro i hi b hb
    rcases List.mem_cons.mp hb with he | hb
    · subst b
      exact hn i (Nat.le_trans (Nat.le_max_left n m) hi)
    · exact hm i (Nat.le_trans (Nat.le_max_right n m) hi) b hb

theorem InfOften.recurrent_value {α : Type u} {p : Nat → Prop} {f : Nat → α}
    (hp : InfOften p) (l : List α) (hc : ∀ i, p i → f i ∈ l) :
    ∃ a, InfOften (fun i => p i ∧ f i = a) := by
  classical
  apply Classical.byContradiction
  intro h
  have ht : ∀ a ∈ l, Eventually (fun i => ¬ (p i ∧ f i = a)) := by
    intro a _
    exact eventually_not_of_not_infOften (fun ha => h ⟨a, ha⟩)
  obtain ⟨n, hn⟩ := eventually_all_of_list ht
  obtain ⟨i, hi, hpi⟩ := hp n
  exact hn i hi (f i) (hc i hpi) ⟨hpi, rfl⟩

theorem exists_least_nat {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  classical
  obtain ⟨upper, hp⟩ := h
  have aux : ∀ u, (∃ n, n ≤ u ∧ p n) → ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
    intro u
    induction u with
    | zero =>
      rintro ⟨n, hn, hp⟩
      exact ⟨n, hp, fun k _ => by omega⟩
    | succ u ih =>
      intro hex
      by_cases hprev : ∃ n, n ≤ u ∧ p n
      · exact ih hprev
      · obtain ⟨n, hn, hp⟩ := hex
        refine ⟨n, hp, ?_⟩
        intro k hk
        apply Classical.byContradiction
        intro hnk
        apply hprev
        exact ⟨k, by omega, hk⟩
  exact aux upper ⟨upper, Nat.le_refl _, hp⟩

/-- A thread step records whether the selected formula occurrence is principal,
and, if it unfolds, which fixed point is unfolded. -/
inductive Event where
  | passive
  | descend
  | least
  | greatest
  deriving DecidableEq

def Event.IsUnfold : Event → Prop
  | .least | .greatest => True
  | .passive | .descend => False

inductive Binder where
  | least
  | greatest
  deriving DecidableEq

/-- The local syntactic facts that suffice for the minimum-recurrent-formula argument.
The relation below is ordinary reflexive syntactic subformula. -/
structure Signature (α : Type u) where
  size : α → Nat
  below : α → α → Prop
  binder : α → Option Binder
  unfolds : α → α → Prop
  below_refl : ∀ a, below a a
  below_trans : ∀ {a b c}, below a b → below b c → below a c
  size_le_of_below : ∀ {a b}, below a b → size a ≤ size b
  eq_of_below_of_size_eq : ∀ {a b}, below a b → size a = size b → a = b
  /-- Unfolding a binder creates no new subformula of its size or smaller. -/
  unfold_no_new_small : ∀ {a b c}, unfolds b c → size a ≤ size b → below a c → below a b

/-- Compatibility of a single event with its source and target formulas. -/
def Signature.AllowsStep {α : Type u} (s : Signature α) (e : Event) (a b : α) : Prop :=
  match e with
  | .passive => b = a
  | .descend => s.below b a ∧ s.size b < s.size a
  | .least => s.binder a = some .least ∧ s.unfolds a b
  | .greatest => s.binder a = some .greatest ∧ s.unfolds a b

/-- The formula sequence and principal events along one occurrence thread.
No branch acceptance condition is imposed on this type. -/
structure Run {α : Type u} (s : Signature α) where
  formula : Nat → α
  event : Nat → Event
  stepsAllowed : ∀ n, s.AllowsStep (event n) (formula n) (formula (n + 1))

namespace Run

variable {α : Type u} {s : Signature α} (r : Run s)

def Recurrent (a : α) : Prop := InfOften (fun i => r.formula i = a)

def RecurrentUnfolding (a : α) : Prop :=
  InfOften (fun i => (r.event i).IsUnfold ∧ r.formula i = a)

/-- Progressiveness of a trace, with formula recurrence ordered by the
syntactic subformula relation. -/
def Progressing : Prop :=
  InfOften (fun i => r.event i ≠ .passive) ∧
  ∃ a, r.Recurrent a ∧ s.binder a = some .greatest ∧
       ∀ b, r.Recurrent b → s.below a b

/-- The acceptance property used in the finite-state monitor. -/
def SizeTest : Prop :=
  ∃ a, s.binder a = some .greatest ∧ r.RecurrentUnfolding a ∧
       Eventually (fun i => (r.event i).IsUnfold → s.size a ≤ s.size (r.formula i))

theorem recurrent_of_recurrentUnfolding {a : α} (h : r.RecurrentUnfolding a) :
    r.Recurrent a :=
  InfOften.mono h (fun _ hi => hi.2)

theorem infinitely_principal_of_infinitely_unfolding
    (h : InfOften (fun i => (r.event i).IsUnfold)) :
    InfOften (fun i => r.event i ≠ .passive) :=
  InfOften.mono h (fun i hu he => by simp [he, Event.IsUnfold] at hu)

theorem infinitely_unfolding_of_infinitely_principal
    (h : InfOften (fun i => r.event i ≠ .passive)) :
    InfOften (fun i => (r.event i).IsUnfold) := by
  classical
  apply Classical.byContradiction
  intro hfin
  obtain ⟨n, hn⟩ := eventually_not_of_not_infOften hfin
  obtain ⟨sz, ⟨i, hi, hsize⟩, hmin⟩ :=
    exists_least_nat (p := fun sz => ∃ i, n ≤ i ∧ s.size (r.formula i) = sz)
      ⟨s.size (r.formula n), n, Nat.le_refl _, rfl⟩
  have hstep : ∀ j, i ≤ j → s.size (r.formula (j + 1)) ≤ s.size (r.formula j) := by
    intro j hj
    have hnu := hn j (Nat.le_trans hi hj)
    have hv := r.stepsAllowed j
    cases he : r.event j with
    | passive =>
      have heq : r.formula (j + 1) = r.formula j := by simpa [Signature.AllowsStep, he] using hv
      simp [heq]
    | descend => exact Nat.le_of_lt ((show s.below (r.formula (j + 1)) (r.formula j) ∧
        s.size (r.formula (j + 1)) < s.size (r.formula j) from by
        simpa [Signature.AllowsStep, he] using hv).2)
    | least => exact False.elim (hnu (by simp [he, Event.IsUnfold]))
    | greatest => exact False.elim (hnu (by simp [he, Event.IsUnfold]))
  have hnoninc : ∀ k, s.size (r.formula (i + k)) ≤ sz := by
    intro k
    induction k with
    | zero => simpa using Nat.le_of_eq hsize
    | succ k ih =>
      exact Nat.le_trans (hstep (i + k) (by omega)) ih
  obtain ⟨j, hj, hp⟩ := h i
  have hjsz : s.size (r.formula j) ≤ sz := by
    have hnij := hnoninc (j - i)
    rwa [show i + (j - i) = j by omega] at hnij
  have hnuj := hn j (Nat.le_trans hi hj)
  have hbelow : s.size (r.formula (j + 1)) < s.size (r.formula j) := by
    have hv := r.stepsAllowed j
    cases he : r.event j with
    | passive => exact False.elim (hp he)
    | descend =>
      exact (show s.below (r.formula (j + 1)) (r.formula j) ∧
          s.size (r.formula (j + 1)) < s.size (r.formula j) from by
          simpa [Signature.AllowsStep, he] using hv).2
    | least => exact False.elim (hnuj (by simp [he, Event.IsUnfold]))
    | greatest => exact False.elim (hnuj (by simp [he, Event.IsUnfold]))
  have hins := hmin (s.size (r.formula (j + 1))) ⟨j + 1, by omega, rfl⟩
  omega

theorem eventually_no_smaller_unfoldings (l : List α)
    (hc : ∀ i, (r.event i).IsUnfold → r.formula i ∈ l)
    {a : α} (h : ∀ b, r.RecurrentUnfolding b → s.size a ≤ s.size b) :
    Eventually (fun i => (r.event i).IsUnfold → s.size a ≤ s.size (r.formula i)) := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hinf : InfOften (fun i => (r.event i).IsUnfold ∧ s.size (r.formula i) < s.size a) := by
    intro n
    apply Classical.byContradiction
    intro hnone
    apply hnot
    refine ⟨n, ?_⟩
    intro i hi hu
    apply Classical.byContradiction
    intro hle
    exact hnone ⟨i, hi, hu, by omega⟩
  have hcov : ∀ i, (r.event i).IsUnfold ∧ s.size (r.formula i) < s.size a →
      r.formula i ∈ l := fun i hi => hc i hi.1
  obtain ⟨b, hb⟩ := hinf.recurrent_value l hcov
  have hru : r.RecurrentUnfolding b := InfOften.mono hb (fun _ hbi => ⟨hbi.1.1, hbi.2⟩)
  obtain ⟨i, _, ⟨_, hlt⟩, hie⟩ := hb 0
  rw [hie] at hlt
  have hle := h b hru
  omega

theorem eventually_below_of_no_smaller {a : α}
    (hr : r.RecurrentUnfolding a)
    (ht : Eventually (fun i => (r.event i).IsUnfold → s.size a ≤ s.size (r.formula i))) :
    Eventually (fun i => s.below a (r.formula i)) := by
  obtain ⟨n, hn⟩ := ht
  have hback : ∀ i, n ≤ i → s.below a (r.formula (i + 1)) → s.below a (r.formula i) := by
    intro i hi hsub
    have hv := r.stepsAllowed i
    cases he : r.event i with
    | passive =>
      have hp : r.formula (i + 1) = r.formula i := by
        simpa [Signature.AllowsStep, he] using hv
      simpa only [hp] using hsub
    | descend =>
      have hd : s.below (r.formula (i + 1)) (r.formula i) ∧
          s.size (r.formula (i + 1)) < s.size (r.formula i) := by
        simpa [Signature.AllowsStep, he] using hv
      exact s.below_trans hsub hd.1
    | least =>
      have hu : s.binder (r.formula i) = some .least ∧ s.unfolds (r.formula i) (r.formula (i + 1)) := by
        simpa [Signature.AllowsStep, he] using hv
      exact s.unfold_no_new_small hu.2 (hn i hi (by simp [he, Event.IsUnfold])) hsub
    | greatest =>
      have hu : s.binder (r.formula i) = some .greatest ∧ s.unfolds (r.formula i) (r.formula (i + 1)) := by
        simpa [Signature.AllowsStep, he] using hv
      exact s.unfold_no_new_small hu.2 (hn i hi (by simp [he, Event.IsUnfold])) hsub
  have hbackN : ∀ d i, n ≤ i → s.below a (r.formula (i + d)) → s.below a (r.formula i) := by
    intro d
    induction d with
    | zero => intro i _ hi; simpa using hi
    | succ d ih =>
      intro i hi hs
      apply hback i hi
      apply ih (i + 1) (by omega)
      rwa [show (i + 1) + d = i + (d + 1) by omega]
  refine ⟨n, ?_⟩
  intro i hi
  obtain ⟨j, hj, _, hja⟩ := hr i
  apply hbackN (j - i) i hi
  rw [show i + (j - i) = j by omega, hja]
  exact s.below_refl _

/-- On a principal-progressing trace with finitely many possible unfolded
formulas, a minimal-size recurrent unfolding occurs below every recurrent
formula, including formulas appearing only at passive steps. -/
theorem recurrent_minimum (l : List α)
    (hc : ∀ i, (r.event i).IsUnfold → r.formula i ∈ l)
    (hp : InfOften (fun i => r.event i ≠ .passive)) :
    ∃ a, r.RecurrentUnfolding a ∧
       (∀ b, r.RecurrentUnfolding b → s.size a ≤ s.size b) ∧
       (∀ b, r.Recurrent b → s.below a b) := by
  have hu := r.infinitely_unfolding_of_infinitely_principal hp
  obtain ⟨b, hb⟩ := hu.recurrent_value l hc
  obtain ⟨sz, ⟨a, har, hsz⟩, hmin⟩ :=
    exists_least_nat (p := fun sz => ∃ a, r.RecurrentUnfolding a ∧ s.size a = sz)
      ⟨s.size b, b, hb, rfl⟩
  have hle : ∀ b, r.RecurrentUnfolding b → s.size a ≤ s.size b := by
    intro b hr
    rw [hsz]
    exact hmin _ ⟨b, hr, rfl⟩
  have ht := r.eventually_no_smaller_unfoldings l hc hle
  obtain ⟨n, hn⟩ := r.eventually_below_of_no_smaller har ht
  refine ⟨a, har, hle, ?_⟩
  intro b hb
  obtain ⟨i, hi, hie⟩ := hb n
  simpa only [hie] using hn i hi

/-- Progressiveness agrees with the test for a recurrent
greatest unfolding and an eventual lower bound on unfolding sizes. -/
theorem progressing_iff_sizeTest (l : List α)
    (hc : ∀ i, (r.event i).IsUnfold → r.formula i ∈ l) :
    r.Progressing ↔ r.SizeTest := by
  constructor
  · rintro ⟨hp, g, hg, hgreat, hsub⟩
    obtain ⟨a, ha, hmin, hbelow⟩ := r.recurrent_minimum l hc hp
    have hga := hsub a (r.recurrent_of_recurrentUnfolding ha)
    have hag := hbelow g hg
    have heq := s.eq_of_below_of_size_eq hga
      (Nat.le_antisymm (s.size_le_of_below hga) (s.size_le_of_below hag))
    subst g
    exact ⟨a, hgreat, ha, r.eventually_no_smaller_unfoldings l hc hmin⟩
  · rintro ⟨a, hgreat, ha, htail⟩
    have hinf : InfOften (fun i => (r.event i).IsUnfold) := InfOften.mono ha (fun _ hi => hi.1)
    refine ⟨r.infinitely_principal_of_infinitely_unfolding hinf, a,
      r.recurrent_of_recurrentUnfolding ha, hgreat, ?_⟩
    obtain ⟨n, hn⟩ := r.eventually_below_of_no_smaller ha htail
    intro b hb
    obtain ⟨i, hi, hie⟩ := hb n
    simpa only [hie] using hn i hi

/-- A progressing thread which avoids every strictly smaller unfolding crosses
a specified least unfolding only finitely often. -/
theorem eventually_avoids_least (l : List α)
    (hc : ∀ i, (r.event i).IsUnfold → r.formula i ∈ l)
    (hp : r.Progressing) {a : α} (hla : s.binder a = some .least)
    (hblocked : ∀ i, (r.event i).IsUnfold → s.size a ≤ s.size (r.formula i)) :
    Eventually (fun i => ¬ ((r.event i).IsUnfold ∧ r.formula i = a)) := by
  apply eventually_not_of_not_infOften
  intro har
  obtain ⟨g, hgreat, hgr, ht⟩ := (r.progressing_iff_sizeTest l hc).mp hp
  obtain ⟨i, _, hu, he⟩ := hgr 0
  have hale := hblocked i hu
  rw [he] at hale
  obtain ⟨k, hk⟩ := r.eventually_below_of_no_smaller hgr ht
  obtain ⟨j, hj, _, hja⟩ := har k
  have hgsub := hk j hj
  change s.below g (r.formula j) at hgsub
  rw [hja] at hgsub
  have heg := s.eq_of_below_of_size_eq hgsub (Nat.le_antisymm (s.size_le_of_below hgsub) hale)
  rw [heg, hla] at hgreat
  cases hgreat

end Run

end MuMALL.Trace

namespace MuMALL.Trace

/-- The raw syntax forgets the bound on free indices but retains their values. -/
inductive Leaf where
  | zero | top | bot | one
  | atom : Nat → Bool → Leaf
  | var : Nat → Leaf
  deriving DecidableEq

inductive Binary where
  | par | tensor | plus | with
  deriving DecidableEq

inductive Raw where
  | leaf : Leaf → Raw
  | bind : Binder → Raw → Raw
  | binary : Binary → Raw → Raw → Raw
  deriving DecidableEq

namespace Raw

def size : Raw → Nat
  | .leaf _ => 1
  | .bind _ b => b.size + 1
  | .binary _ l r => l.size + r.size + 1

inductive Below (a : Raw) : Raw → Prop where
  | here : Below a a
  | body {k b} : Below a b → Below a (.bind k b)
  | left {k l r} : Below a l → Below a (.binary k l r)
  | right {k l r} : Below a r → Below a (.binary k l r)

theorem Below.trans {a b c : Raw} (hab : Below a b) (hbc : Below b c) : Below a c := by
  induction hbc with
  | here => exact hab
  | body _ ih => exact .body ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Below.size_le {a b : Raw} (h : Below a b) : a.size ≤ b.size := by
  induction h <;> simp [size] <;> omega

theorem Below.eq_of_size_eq {a b : Raw} (h : Below a b) (he : a.size = b.size) : a = b := by
  cases h with
  | here => rfl
  | body h => have := h.size_le; simp [size] at he; omega
  | left h => have := h.size_le; simp [size] at he; omega
  | right h => have := h.size_le; simp [size] at he; omega

/-- Zero or more variable leaves are replaced by the same raw formula. -/
inductive Insert (a : Raw) : Raw → Raw → Prop where
  | same (b : Raw) : Insert a b b
  | insertVar (i) : Insert a (.leaf (.var i)) a
  | bind (k) {l r} : Insert a l r → Insert a (.bind k l) (.bind k r)
  | binary (k) {l₁ l₂ r₁ r₂} :
      Insert a l₁ r₁ → Insert a l₂ r₂ → Insert a (.binary k l₁ l₂) (.binary k r₁ r₂)

theorem Insert.root_cases {a l r : Raw} (h : Insert a l r) :
    l = r ∨ r = a ∨ a.size < r.size := by
  induction h with
  | same => exact Or.inl rfl
  | insertVar => exact Or.inr (Or.inl rfl)
  | bind _ _ ih =>
    rcases ih with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (by simp [size, h] <;> omega))
    · exact Or.inr (Or.inr (by simp [size]; omega))
  | binary _ _ _ ih₁ ih₂ =>
    rcases ih₁ with h | h | h
    · rcases ih₂ with h' | h' | h'
      · exact Or.inl (by rw [h, h'])
      · exact Or.inr (Or.inr (by simp [size, h']; omega))
      · exact Or.inr (Or.inr (by simp [size]; omega))
    · exact Or.inr (Or.inr (by simp [size, h] <;> omega))
    · exact Or.inr (Or.inr (by simp [size]; omega))

theorem Insert.small_subterm {a l r x : Raw} (h : Insert a l r)
    (hs : Below x r) (hsize : x.size ≤ a.size) : Below x l ∨ Below x a := by
  have root {l r} (h : Insert a l r) (he : x = r) : Below x l ∨ Below x a := by
    rcases h.root_cases with hl | ha | hlt
    · exact Or.inl (by rw [hl, ← he]; exact .here)
    · exact Or.inr (by rw [← ha, ← he]; exact .here)
    · rw [← he] at hlt
      omega
  induction h with
  | same => exact Or.inl hs
  | insertVar => exact Or.inr hs
  | bind k hr ih =>
    cases hs with
    | here => exact root (.bind k hr) rfl
    | body hs => exact (ih hs).imp Below.body id
  | binary k h₁ h₂ ih₁ ih₂ =>
    cases hs with
    | here => exact root (.binary k h₁ h₂) rfl
    | left hs => exact (ih₁ hs).imp Below.left id
    | right hs => exact (ih₂ hs).imp Below.right id

end Raw
end MuMALL.Trace

namespace MuMALL.Formula

open Trace

def shape : Formula n → Raw
  | .zero => .leaf .zero
  | .top => .leaf .top
  | .bot => .leaf .bot
  | .one => .leaf .one
  | .atom a s => .leaf (.atom a s)
  | .var i => .leaf (.var i.val)
  | .mu b => .bind .least b.shape
  | .nu b => .bind .greatest b.shape
  | .par l r => .binary .par l.shape r.shape
  | .tensor l r => .binary .tensor l.shape r.shape
  | .plus l r => .binary .plus l.shape r.shape
  | .«with» l r => .binary .with l.shape r.shape

@[simp] theorem size_shape (f : Formula n) : f.shape.size = f.size := by
  induction f <;> simp [shape, Raw.size, size, *]

private def fromShape (n : Nat) : Raw → Option (Formula n)
  | .leaf .zero => some .zero
  | .leaf .top => some .top
  | .leaf .bot => some .bot
  | .leaf .one => some .one
  | .leaf (.atom a s) => some (.atom a s)
  | .leaf (.var i) => if h : i < n then some (.var ⟨i, h⟩) else none
  | .bind .least r => (fromShape (n + 1) r).map Formula.mu
  | .bind .greatest r => (fromShape (n + 1) r).map Formula.nu
  | .binary .par l r => do
    pure (.par (← fromShape n l) (← fromShape n r))
  | .binary .tensor l r => do
    pure (.tensor (← fromShape n l) (← fromShape n r))
  | .binary .plus l r => do
    pure (.plus (← fromShape n l) (← fromShape n r))
  | .binary .with l r => do
    pure (.«with» (← fromShape n l) (← fromShape n r))

private theorem fromShape_shape (f : Formula n) : fromShape n f.shape = some f := by
  induction f <;> simp [fromShape, shape, *, Fin.isLt, pure]

theorem shape_eq_iff {f g : Formula n} : f.shape = g.shape ↔ f = g := by
  constructor
  · intro h
    have hh := congrArg (fromShape n) h
    simpa only [fromShape_shape, Option.some.injEq] using hh
  · exact congrArg shape

theorem shape_rename_eq (f : Formula n) (ρ : Fin n → Fin m)
    (h : ∀ i, (ρ i).val = i.val) : (rename ρ f).shape = f.shape := by
  have hl {n m} (ρ : Fin n → Fin m) (h : ∀ i, (ρ i).val = i.val) :
      ∀ i, (liftRename ρ i).val = i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [h]
  induction f generalizing m <;> simp [rename, shape, *, hl]

@[simp] theorem shape_widen (a : Closed) : (a.widen : Formula n).shape = a.shape := by
  exact shape_rename_eq a Fin.elim0 (fun i => Fin.elim0 i)

@[simp] theorem rename_widen (a : Closed) (ρ : Fin n → Fin m) :
    rename ρ a.widen = (a.widen : Formula m) := by
  simp only [widen, rename_rename]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Occurrence of a closed formula as a subformula, including beneath binders. -/
def ClosedBelow (a : Closed) (b : Formula n) : Prop := Raw.Below a.shape b.shape

theorem ClosedBelow.refl (a : Closed) : a.ClosedBelow a := .here

theorem ClosedBelow.trans {a b : Closed} {c : Formula n}
    (hab : ClosedBelow a b) (hbc : ClosedBelow b c) : ClosedBelow a c := Raw.Below.trans hab hbc

theorem ClosedBelow.size_le {a : Closed} {b : Formula n} (h : ClosedBelow a b) :
    a.size ≤ b.size := by
  simpa only [size_shape] using Raw.Below.size_le h

theorem ClosedBelow.eq_of_size_eq {a b : Closed} (h : ClosedBelow a b)
    (he : a.size = b.size) : a = b := by
  apply shape_eq_iff.mp
  exact Raw.Below.eq_of_size_eq h (by simpa only [size_shape] using he)

private def InsertingSubst (a : Closed) (σ : Fin n → Formula m) : Prop :=
  ∀ i, (∃ j, (σ i = .var j) ∧ i.val = j.val) ∨ σ i = a.widen

private theorem insertingSubst_lift {a : Closed} {σ : Fin n → Formula m}
    (h : InsertingSubst a σ) : InsertingSubst a (liftSubst σ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl ⟨0, by simp⟩
  · rcases h j with ⟨k, hk, hval⟩ | hrep
    · exact Or.inl ⟨k.succ, by simp [hk, rename, hval]⟩
    · exact Or.inr (by simp [hrep])

private theorem insert_of_subst (a : Closed) (f : Formula n) (σ : Fin n → Formula m)
    (h : InsertingSubst a σ) : Raw.Insert a.shape f.shape (subst σ f).shape := by
  induction f generalizing m with
  | zero | top | bot | one | atom =>
    exact .same _
  | var i =>
    rcases h i with ⟨j, hj, hval⟩ | hrep
    · simp only [subst, hj, shape, hval]
      exact .same _
    · simp only [subst, hrep, shape, shape_widen]
      exact .insertVar _
  | mu b ih | nu b ih =>
    exact .bind _ (ih (liftSubst σ) (insertingSubst_lift h))
  | par l r ihl ihr | tensor l r ihl ihr | plus l r ihl ihr | «with» l r ihl ihr =>
    exact .binary _ (ihl σ h) (ihr σ h)

theorem insert_of_closed_instantiate (a : Closed) (f : Formula 1) :
    Raw.Insert a.shape f.shape (f.instantiate a).shape := by
  apply insert_of_subst
  intro i
  have hi : i = 0 := by apply Fin.ext; have := i.isLt; change i.val = 0; omega
  subst i
  exact Or.inr (by simp)

theorem unfold_mu_no_new_small {a : Closed} {body : Formula 1}
    (hsize : a.size ≤ (Formula.mu body : Closed).size)
    (hsub : ClosedBelow a (body.instantiate (.mu body))) :
    ClosedBelow a (.mu body : Closed) := by
  rcases (insert_of_closed_instantiate (.mu body) body).small_subterm hsub
      (by simpa only [size_shape] using hsize) with h | h
  · exact Raw.Below.body h
  · exact h

theorem unfold_nu_no_new_small {a : Closed} {body : Formula 1}
    (hsize : a.size ≤ (Formula.nu body : Closed).size)
    (hsub : ClosedBelow a (body.instantiate (.nu body))) :
    ClosedBelow a (.nu body : Closed) := by
  rcases (insert_of_closed_instantiate (.nu body) body).small_subterm hsub
      (by simpa only [size_shape] using hsize) with h | h
  · exact Raw.Below.body h
  · exact h

end MuMALL.Formula

namespace MuMALL

/-- Syntactic head binder of a closed formula. -/
def Formula.binder : Closed → Option Trace.Binder
  | .mu _ => some .least
  | .nu _ => some .greatest
  | _ => none

/-- An axiom-free instantiation of the abstract trace signature. -/
def closedTraceSignature : Trace.Signature Closed where
  size := Formula.size
  below := Formula.ClosedBelow
  binder := Formula.binder
  unfolds := fun a b =>
    (∃ body, a = .mu body ∧ b = body.instantiate a) ∨
    (∃ body, a = .nu body ∧ b = body.instantiate a)
  below_refl := Formula.ClosedBelow.refl
  below_trans := Formula.ClosedBelow.trans
  size_le_of_below := Formula.ClosedBelow.size_le
  eq_of_below_of_size_eq := Formula.ClosedBelow.eq_of_size_eq
  unfold_no_new_small := by
    intro x a b hunf hsize hsub
    rcases hunf with ⟨body, rfl, rfl⟩ | ⟨body, rfl, rfl⟩
    · exact Formula.unfold_mu_no_new_small hsize hsub
    · exact Formula.unfold_nu_no_new_small hsize hsub

end MuMALL

namespace MuMALL.Trace.Run

variable {α : Type u} {s : Signature α}

/-- The slower trace replaces each step by a nonempty finite interval. Only
its two endpoint formulas may occur on that interval. Every principal step
in the faster trace is still principal somewhere at or after its start. -/
structure Stuttering (old new : Run s) where
  time : Nat → Nat
  strict : ∀ n, time n < time (n + 1)
  atTime : ∀ n, new.formula (time n) = old.formula n
  between : ∀ n j, time n ≤ j → j < time (n + 1) →
    new.formula j = old.formula n ∨ new.formula j = old.formula (n + 1)
  principal : ∀ n, old.event n ≠ .passive → ∃ j, time n ≤ j ∧ new.event j ≠ .passive

namespace Stuttering

variable {old new : Run s} (d : Stuttering old new)

theorem self_le_time (i : Nat) : i ≤ d.time i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i hi =>
    have hs := d.strict i
    omega

theorem interval_after {k j : Nat} (hj : d.time k ≤ j) :
    ∃ n, k ≤ n ∧ d.time n ≤ j ∧ j < d.time (n + 1) := by
  obtain ⟨b, hb, hleast⟩ := exists_least_nat
    (p := fun b => j < d.time (k + b + 1))
    ⟨j, by have := d.self_le_time (k + j + 1); omega⟩
  refine ⟨k + b, by omega, ?_, hb⟩
  cases b with
  | zero => simpa using hj
  | succ b =>
    have hnot : ¬ j < d.time (k + b + 1) := by
      intro hh
      have := hleast _ hh
      omega
    exact Nat.le_of_not_gt hnot

include d
theorem recurrent_iff (a : α) : old.Recurrent a ↔ new.Recurrent a := by
  constructor
  · intro h n
    obtain ⟨i, hi, ha⟩ := h n
    exact ⟨d.time i, Nat.le_trans hi (d.self_le_time i), (d.atTime i).trans ha⟩
  · intro h k
    obtain ⟨j, hj, ha⟩ := h (d.time k)
    obtain ⟨n, hn, hnj, hjn⟩ := d.interval_after hj
    rcases d.between n j hnj hjn with hf | hf
    · exact ⟨n, hn, hf.symm.trans ha⟩
    · exact ⟨n + 1, by omega, hf.symm.trans ha⟩

theorem preserves_progress (h : old.Progressing) : new.Progressing := by
  obtain ⟨hp, a, ha, hgreat, hsub⟩ := h
  refine ⟨?_, a, (d.recurrent_iff _).mp ha, hgreat, ?_⟩
  · intro k
    obtain ⟨n, hn, hpr⟩ := hp k
    obtain ⟨j, hj, hpj⟩ := d.principal n hpr
    exact ⟨j, Nat.le_trans hn (Nat.le_trans (d.self_le_time n) hj), hpj⟩
  · exact fun b hb => hsub b ((d.recurrent_iff b).mpr hb)

end Stuttering

def shift (r : Run s) (k : Nat) : Run s where
  formula n := r.formula (k + n)
  event n := r.event (k + n)
  stepsAllowed n := r.stepsAllowed (k + n)

theorem infOften_shift_iff (k : Nat) (P : Nat → Prop) :
    InfOften (fun n => P (k + n)) ↔ InfOften P := by
  constructor
  · intro h j
    obtain ⟨i, hi, hp⟩ := h j
    exact ⟨k + i, by omega, hp⟩
  · intro h j
    obtain ⟨i, hi, hp⟩ := h (k + j)
    exact ⟨i - k, by omega, by simpa [show k + (i - k) = i by omega] using hp⟩

/-- Removing a finite prefix preserves progressiveness in both directions. -/
theorem progressing_shift_iff (r : Run s) (k : Nat) :
    (r.shift k).Progressing ↔ r.Progressing := by
  have hrec (a : α) : (r.shift k).Recurrent a ↔ r.Recurrent a :=
    infOften_shift_iff k (fun n => r.formula n = a)
  have hpr : InfOften (fun i => (r.shift k).event i ≠ .passive) ↔
      InfOften (fun i => r.event i ≠ .passive) :=
    infOften_shift_iff k (fun n => r.event n ≠ .passive)
  constructor
  · rintro ⟨hp, a, ha, hgreat, hsub⟩
    exact ⟨hpr.mp hp, a, (hrec a).mp ha, hgreat, fun b hb => hsub b ((hrec b).mpr hb)⟩
  · rintro ⟨hp, a, ha, hgreat, hsub⟩
    exact ⟨hpr.mpr hp, a, (hrec a).mpr ha, hgreat, fun b hb => hsub b ((hrec b).mp hb)⟩

end MuMALL.Trace.Run
