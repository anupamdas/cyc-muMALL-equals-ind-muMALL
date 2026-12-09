import MuMALL.CutDecorations

namespace MuMALL.CutReduction

namespace RuleTree.Route

/-- The only possible path through a unary wrapper uses its unique premise. -/
theorem unary {label : Nat → RuleInstance} {port : Nat → Nat}
    {r : RuleInstance} {child : RuleTree} {start finish boundary : Nat}
    (route : Route label port (.step r [child]) start finish boundary) :
    label start = r ∧ port start = 0 ∧ Route label port child (start + 1) finish boundary := by
  cases route with
  | step same choose below =>
    cases hp : port start with
    | zero =>
      rw [hp] at choose
      have h := Option.some.inj choose
      subst h
      exact ⟨same, rfl, below⟩
    | succ k => simp [hp] at choose

theorem atHole {label : Nat → RuleInstance} {port : Nat → Nat}
    {start finish actual boundary : Nat}
    (route : Route label port (.hole actual) start finish boundary) :
    start = finish ∧ actual = boundary := by
  cases route
  exact ⟨rfl, rfl⟩

theorem binaryHoles {label : Nat → RuleInstance} {port : Nat → Nat}
    {r : RuleInstance} {start finish boundary : Nat}
    (route : Route label port (.step r [.hole 0, .hole 1]) start finish boundary) :
    label start = r ∧ port start = boundary ∧ finish = start + 1 ∧ boundary < 2 := by
  cases route with
  | step same choose below =>
    cases hp : port start with
    | zero =>
      rw [hp] at choose
      have eq := Option.some.inj choose
      subst eq
      have ends := below.atHole
      exact ⟨same, by omega, by omega, by omega⟩
    | succ i =>
      cases i with
      | zero =>
        rw [hp] at choose
        have eq := Option.some.inj choose
        subst eq
        have ends := below.atHole
        exact ⟨same, by omega, by omega, by omega⟩
      | succ j => simp [hp] at choose

end RuleTree.Route

/-- An occurrence ancestry path across a finite interval of a branch. -/
structure FiniteThread {t : Preproof} (b : t.Branch)
    (start finish first last : Nat) where
  ordered : start ≤ finish
  slot : Nat → Nat
  firstSlot : slot start = first
  lastSlot : slot finish = last
  bounded : ∀ m, start ≤ m → m ≤ finish → slot m < (b.label m).conclusion.length
  edge : ∀ m, start ≤ m → m < finish →
    (b.label m).rule.parent (b.port m) (slot (m + 1)) = some (slot m)

namespace FiniteThread

variable {t : Preproof} {b : t.Branch} {start finish first next last : Nat}

def principalAt (p : FiniteThread b start finish first last) (m : Nat) : Prop :=
  (b.label m).rule.principal = some (p.slot m)

def valueAt (p : FiniteThread b start finish first last) (m : Nat) : Option Closed :=
  (b.label m).conclusion[p.slot m]?

def singleton (b : t.Branch) (m j : Nat) (bounded : j < (b.label m).conclusion.length) :
    FiniteThread b m m j j where
  ordered := Nat.le_refl _
  slot _ := j
  firstSlot := rfl
  lastSlot := rfl
  bounded n left right := by
    have same : n = m := by omega
    subst n
    exact bounded
  edge _ _ _ := by omega

def prepend (p : FiniteThread b (start + 1) finish next last)
    (h : (b.label start).rule.parent (b.port start) next = some first)
    (ok : first < (b.label start).conclusion.length) :
    FiniteThread b start finish first last where
  ordered := by have hle := p.ordered; omega
  slot m := if m = start then first else p.slot m
  firstSlot := by simp
  lastSlot := by
    have notStart : finish ≠ start := by have hle := p.ordered; omega
    simpa [notStart] using p.lastSlot
  bounded m left right := by
    by_cases same : m = start
    · subst m
      simpa using ok
    · simpa [same] using p.bounded m (by omega) right
  edge m left right := by
    by_cases same : m = start
    · subst m
      simpa [p.firstSlot] using h
    · have nextNotStart : m + 1 ≠ start := by omega
      simpa [same, nextNotStart] using p.edge m (by omega) right

theorem prepend_principalAt_first (p : FiniteThread b (start + 1) finish next last)
    (h : (b.label start).rule.parent (b.port start) next = some first)
    (ok : first < (b.label start).conclusion.length) :
    (p.prepend h ok).principalAt start ↔ (b.label start).rule.principal = some first := by
  simp [principalAt, prepend]

theorem prepend_principalAt_later (p : FiniteThread b (start + 1) finish next last)
    (h : (b.label start).rule.parent (b.port start) next = some first)
    (ok : first < (b.label start).conclusion.length) {m : Nat} (later : start < m) :
    (p.prepend h ok).principalAt m ↔ p.principalAt m := by
  simp [principalAt, prepend, Nat.ne_of_gt later]

theorem passive_step (p : FiniteThread b start finish first last)
    {m : Nat} (left : start ≤ m) (right : m < finish) (passive : ¬ p.principalAt m) :
    p.valueAt m = p.valueAt (m + 1) := by
  let a := ((b.label m).conclusion)[p.slot m]'(p.bounded m left (Nat.le_of_lt right))
  let c := ((b.label (m + 1)).conclusion)[p.slot (m + 1)]'(p.bounded _ (by omega) (by omega))
  have ha : p.valueAt m = some a := List.getElem?_eq_getElem (p.bounded m left (by omega))
  have hc : p.valueAt (m + 1) = some c := List.getElem?_eq_getElem (p.bounded _ (by omega) (by omega))
  have effect := (b.label m).rule.traceStep_allowed (b.premise m) ha hc (p.edge m left right)
  change (b.label m).rule.principal ≠ some (p.slot m) at passive
  have equal : a = c := by
    exact Eq.symm (by simpa [Rule.traceEvent, passive, Trace.Signature.AllowsStep, closedTraceSignature] using effect)
  rw [ha, hc, equal]

theorem all_passive (p : FiniteThread b start finish first last) {s f : Nat}
    (left : start ≤ s) (ordered : s ≤ f) (right : f ≤ finish)
    (passive : ∀ m, s ≤ m → m < f → ¬ p.principalAt m) :
    p.valueAt s = p.valueAt f := by
  obtain ⟨steps, same⟩ := Nat.exists_eq_add_of_le ordered
  subst f
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have h₁ := ih (by omega) (by omega) (fun m hm hlt => passive m hm (by omega))
    have h₂ := p.passive_step (m := s + steps) (by omega) (by omega)
      (passive _ (by omega) (by omega))
    exact h₁.trans h₂

theorem values_of_atMostOne (p : FiniteThread b start finish first last) {m pivot : Nat}
    (left : start ≤ m) (right : m ≤ finish)
    (silent : ∀ j, start ≤ j → j < finish → j ≠ pivot → ¬ p.principalAt j) :
    p.valueAt m = p.valueAt start ∨ p.valueAt m = p.valueAt finish := by
  by_cases before : m ≤ pivot
  · refine Or.inl (p.all_passive (Nat.le_refl _) left right (fun j hj hlt => ?_)).symm
    exact silent j hj (by omega) (by omega)
  · exact Or.inr (p.all_passive left right (Nat.le_refl _) (fun j hj hlt =>
      silent j (by omega) hlt (by omega)))

end FiniteThread

namespace PassiveDecoration

/-- Adding passive rules before a finite ancestry path changes neither
whether it has a principal step nor the location of that step. -/
theorem carry {t : Preproof} (b : t.Branch)
    {inside outside : RuleTree} {input output : Nat}
    (decorated : PassiveDecoration inside input outside output)
    {start finish boundary target : Nat} {active : Prop}
    (route : RuleTree.Route b.label b.port outside start finish boundary)
    (core : ∀ m, RuleTree.Route b.label b.port inside m finish boundary →
      ∃ (pivot : Nat) (p : FiniteThread b m finish input target),
        m ≤ pivot ∧ pivot < finish ∧ ∀ j, m ≤ j → j < finish →
          (p.principalAt j ↔ j = pivot ∧ active)) :
    ∃ (pivot : Nat) (p : FiniteThread b start finish output target),
      start ≤ pivot ∧ pivot < finish ∧ ∀ j, start ≤ j → j < finish →
        (p.principalAt j ↔ j = pivot ∧ active) := by
  induction decorated generalizing start with
  | refl => exact core start route
  | prepend r noCut middle i j parent side rest ih =>
    obtain ⟨sameLabel, portZero, follows⟩ := route.unary
    obtain ⟨pivot, p, ltPivot, endPivot, describe⟩ := ih follows
    have ancestry : (b.label start).rule.parent (b.port start) j = some i := by
      rw [sameLabel, portZero]
      exact parent
    have samePremise := b.premise start
    rw [sameLabel, portZero] at samePremise
    have order := p.ordered
    have bounded := p.bounded (start + 1) (Nat.le_refl _) order
    rw [p.firstSlot] at bounded
    have rootBound : i < (b.label start).conclusion.length := by
      obtain ⟨pidx, eq, valid⟩ := r.parent_exists noCut samePremise bounded
      have same := Option.some.inj (parent.symm.trans eq)
      rw [sameLabel, same]
      exact valid
    refine ⟨pivot, p.prepend ancestry rootBound, by omega, endPivot, ?_⟩
    intro m lower upper
    by_cases same : m = start
    · subst m
      rw [FiniteThread.prepend_principalAt_first, sameLabel]
      have notPivot : start ≠ pivot := by omega
      simp [side, notPivot]
    · have later : start < m := by omega
      rw [FiniteThread.prepend_principalAt_later _ _ _ later]
      exact describe m (by omega) upper

end PassiveDecoration

end MuMALL.CutReduction
