import Std

/-! Finite-state word tests for progress. Words are functions `Nat → Letter`.
Priority is associated to the current state, and the least infinitely recurrent
priority determines acceptance. Shifting all priorities by one complements a
deterministic test. -/

namespace MuMALL.Monitor

universe u v

def Recurrent (p : Nat → Prop) : Prop :=
  ∀ cutoff, ∃ n, cutoff ≤ n ∧ p n

theorem recurrent_congr {p q : Nat → Prop} (h : ∀ n, p n ↔ q n) :
    Recurrent p ↔ Recurrent q := by
  constructor
  · intro hp cutoff
    obtain ⟨n, hn, hpn⟩ := hp cutoff
    exact ⟨n, hn, (h n).mp hpn⟩
  · intro hq cutoff
    obtain ⟨n, hn, hqn⟩ := hq cutoff
    exact ⟨n, hn, (h n).mpr hqn⟩

theorem recurrent_shift (p : Nat → Prop) (offset : Nat) :
    Recurrent (fun n => p (offset + n)) ↔ Recurrent p := by
  constructor
  · intro hp cutoff
    obtain ⟨n, hn, hpn⟩ := hp cutoff
    exact ⟨offset + n, by omega, hpn⟩
  · intro hp cutoff
    obtain ⟨n, hn, hpn⟩ := hp (offset + cutoff)
    refine ⟨n - offset, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le (show offset ≤ n by omega)] using hpn

theorem not_recurrent_iff (p : Nat → Prop) :
    ¬ Recurrent p ↔ ∃ cutoff, ∀ n, cutoff ≤ n → ¬ p n := by
  classical
  unfold Recurrent
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    apply h
    intro cutoff
    apply Classical.byContradiction
    intro hn
    exact hc ⟨cutoff, fun n hnle hpn => hn ⟨n, hnle, hpn⟩⟩
  · rintro ⟨cutoff, hp⟩ h
    obtain ⟨n, hn, hpn⟩ := h cutoff
    exact hp n hn hpn

theorem finite_cutoff {α : Type u} (xs : List α) (p : α → Nat → Prop)
    (h : ∀ x ∈ xs, ¬ Recurrent (p x)) :
    ∃ cutoff, ∀ x ∈ xs, ∀ n, cutoff ≤ n → ¬ p x n := by
  induction xs with
  | nil =>
    exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨i, hi⟩ := (not_recurrent_iff _).mp (h x (by simp))
    obtain ⟨j, hj⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max i j, ?_⟩
    intro y hy n hn
    rcases List.mem_cons.mp hy with (rfl | hy)
    · exact hi n (Nat.le_trans (Nat.le_max_left ..) hn)
    · exact hj y hy n (Nat.le_trans (Nat.le_max_right ..) hn)

theorem recurrent_of_finite_range {α : Type u} (f : Nat → α) (xs : List α)
    (h : ∀ n, f n ∈ xs) :
    ∃ a ∈ xs, Recurrent (fun n => f n = a) := by
  classical
  apply Classical.byContradiction
  intro hnone
  obtain ⟨cutoff, hcutoff⟩ := finite_cutoff xs (fun x n => f n = x)
    (fun a ha hrec => hnone ⟨a, ha, hrec⟩)
  exact hcutoff (f cutoff) (h cutoff) cutoff (Nat.le_refl cutoff) rfl

def LeastRecurrent (f : Nat → Nat) (k : Nat) : Prop :=
  Recurrent (fun n => f n = k) ∧
    ∀ j, Recurrent (fun n => f n = j) → k ≤ j

theorem LeastRecurrent.unique {f : Nat → Nat} {k j : Nat}
    (hk : LeastRecurrent f k) (hj : LeastRecurrent f j) : k = j :=
  Nat.le_antisymm (hk.2 j hj.1) (hj.2 k hk.1)

theorem least_recurrent_of_exists (f : Nat → Nat)
    (h : ∃ k, Recurrent (fun n => f n = k)) : ∃ k, LeastRecurrent f k := by
  classical
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases he : ∃ j, j < k ∧ Recurrent (fun n => f n = j)
    · obtain ⟨j, hj, hr⟩ := he
      exact ih j hj hr
    · exact ⟨k, hk, fun j hj => by
        apply Classical.byContradiction
        intro hle
        exact he ⟨j, by omega, hj⟩⟩

theorem leastRecurrent_shift (f : Nat → Nat) (offset k : Nat) :
    LeastRecurrent (fun n => f (offset + n)) k ↔ LeastRecurrent f k := by
  unfold LeastRecurrent
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨(recurrent_shift (fun n => f n = k) offset).mp h,
      fun j hj => hm j ((recurrent_shift (fun n => f n = j) offset).mpr hj)⟩
  · rintro ⟨h, hm⟩
    exact ⟨(recurrent_shift (fun n => f n = k) offset).mpr h,
      fun j hj => hm j ((recurrent_shift (fun n => f n = j) offset).mp hj)⟩

theorem leastRecurrent_succ {f : Nat → Nat} {k : Nat}
    (h : LeastRecurrent f k) : LeastRecurrent (fun n => f n + 1) (k + 1) := by
  refine ⟨(recurrent_congr (fun _ => by change _ + 1 = _ + 1 ↔ _ = _; omega)).mpr h.1, ?_⟩
  intro j hj
  cases j with
  | zero =>
    obtain ⟨n, _, hn⟩ := hj 0
    change f n + 1 = 0 at hn
    omega
  | succ j =>
    exact Nat.succ_le_succ (h.2 j
      ((recurrent_congr (fun _ => by change _ + 1 = _ + 1 ↔ _ = _; omega)).mp hj))

/-- Finite state sets are given with an exhaustive list.  Duplicates in this
list do not affect any run or language. -/
structure FiniteStates where
  State : Type v
  states : List State
  exhaustive : ∀ s, s ∈ states

structure DPA (Letter : Type u) extends FiniteStates.{v} where
  initial : State
  step : State → Letter → State
  priority : State → Nat

namespace DPA

variable {Letter : Type u} (a : DPA Letter)

def runFrom (q : a.State) (w : Nat → Letter) : Nat → a.State
  | 0 => q
  | n + 1 => a.step (runFrom q w n) (w n)

def priorities (q : a.State) (w : Nat → Letter) : Nat → Nat :=
  fun n => a.priority (a.runFrom q w n)

def AcceptsFrom (q : a.State) (w : Nat → Letter) : Prop :=
  ∃ k, LeastRecurrent (a.priorities q w) k ∧ k % 2 = 0

def Accepts (w : Nat → Letter) : Prop :=
  a.AcceptsFrom a.initial w

theorem runFrom_shift (q : a.State) (w : Nat → Letter) (offset n : Nat) :
    a.runFrom (a.runFrom q w offset) (fun i => w (offset + i)) n =
      a.runFrom q w (offset + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom, Nat.add_succ, ih] <;> rfl

theorem acceptsFrom_shift (q : a.State) (w : Nat → Letter) (offset : Nat) :
    a.AcceptsFrom (a.runFrom q w offset) (fun i => w (offset + i)) ↔
      a.AcceptsFrom q w := by
  unfold AcceptsFrom priorities
  simp only [runFrom_shift]
  constructor
  · rintro ⟨k, h, hp⟩
    exact ⟨k, (leastRecurrent_shift (a.priorities q w) offset k).mp h, hp⟩
  · rintro ⟨k, h, hp⟩
    exact ⟨k, (leastRecurrent_shift (a.priorities q w) offset k).mpr h, hp⟩

theorem leastPriority_exists (q : a.State) (w : Nat → Letter) :
    ∃ k, LeastRecurrent (a.priorities q w) k := by
  apply least_recurrent_of_exists
  obtain ⟨k, _, hk⟩ := recurrent_of_finite_range (a.priorities q w)
    (a.states.map a.priority)
    (fun n => List.mem_map.mpr ⟨_, a.exhaustive (a.runFrom q w n), rfl⟩)
  exact ⟨k, hk⟩

def complement : DPA Letter where
  toFiniteStates := a.toFiniteStates
  initial := a.initial
  step := a.step
  priority q := a.priority q + 1

theorem complement_runFrom (q : a.State) (w : Nat → Letter) (n : Nat) :
    a.complement.runFrom q w n = a.runFrom q w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a.step (a.complement.runFrom q w n) (w n) =
      a.step (a.runFrom q w n) (w n)
    rw [ih]

theorem acceptsFrom_complement (q : a.State) (w : Nat → Letter) :
    a.complement.AcceptsFrom q w ↔ ¬ a.AcceptsFrom q w := by
  obtain ⟨k, hk⟩ := a.leastPriority_exists q w
  have hkc : LeastRecurrent (a.complement.priorities q w) (k + 1) := by
    have he : a.complement.priorities q w = (fun n => a.priorities q w n + 1) := by
      funext n
      change a.priority (a.complement.runFrom q w n) + 1 =
        a.priority (a.runFrom q w n) + 1
      rw [a.complement_runFrom]
    exact he ▸ leastRecurrent_succ hk
  constructor
  · rintro ⟨j, hj, hjpar⟩ ⟨i, hi, hipar⟩
    have he := hi.unique hk
    have hec := hj.unique hkc
    omega
  · intro h
    have hkodd : k % 2 ≠ 0 := fun he => h ⟨k, hk, he⟩
    exact ⟨k + 1, hkc, by omega⟩

theorem accepts_complement (w : Nat → Letter) :
    a.complement.Accepts w ↔ ¬ a.Accepts w :=
  a.acceptsFrom_complement a.initial w

/-- A single state is sufficient for either constant word language. -/
def constant (Letter : Type u) (even : Bool) : DPA.{u,0} Letter where
  State := Unit
  states := [()]
  exhaustive q := by cases q; simp
  initial := ()
  step _ _ := ()
  priority _ := if even then 0 else 1

theorem accepts_constant (even : Bool) (w : Nat → Letter) :
    (constant Letter even).Accepts w ↔ even = true := by
  let k : Nat := if even then 0 else 1
  have hk : LeastRecurrent ((constant Letter even).priorities () w) k := by
    refine ⟨fun i => ⟨i, Nat.le_refl i, rfl⟩, ?_⟩
    intro j hj
    obtain ⟨i, _, h⟩ := hj 0
    change k = j at h
    exact Nat.le_of_eq h
  constructor
  · rintro ⟨j, hj, hpar⟩
    have he := hj.unique hk
    subst j
    cases even <;> simp [k] at hpar ⊢
  · intro he
    subst even
    exact ⟨k, hk, rfl⟩

end DPA

structure NBA (Letter : Type u) extends FiniteStates.{v} where
  initial : State → Prop
  step : State → Letter → State → Prop
  marked : State → Prop

namespace NBA

variable {Letter : Type u} (a : NBA Letter)

def Run (w : Nat → Letter) (r : Nat → a.State) : Prop :=
  a.initial (r 0) ∧ ∀ n, a.step (r n) (w n) (r (n + 1))

def Accepts (w : Nat → Letter) : Prop :=
  ∃ r, a.Run w r ∧ Recurrent (fun n => a.marked (r n))

/-- The precise language-preservation obligation for determinization. -/
def DeterminizedBy (d : DPA Letter) : Prop :=
  ∀ w, d.Accepts w ↔ a.Accepts w

end NBA

/-- A finite set of tracked slots and a finite set of progress witnesses.
After guessing a witness and a cutoff, the test requires every subsequent
edge to be permitted and the witness to be hit recurrently. -/
structure ThreadTest (Letter : Type u) where
  slots : FiniteStates.{v}
  witnesses : FiniteStates.{v}
  initial : slots.State → Prop
  follows : slots.State → Letter → slots.State → Prop
  permits : witnesses.State → slots.State → Letter → slots.State → Prop
  hits : witnesses.State → slots.State → Letter → slots.State → Prop

namespace ThreadTest

variable {Letter : Type u} (a : ThreadTest Letter)

def Thread (w : Nat → Letter) (r : Nat → a.slots.State) : Prop :=
  a.initial (r 0) ∧ ∀ n, a.follows (r n) (w n) (r (n + 1))

def Witnesses (c : a.witnesses.State) (w : Nat → Letter)
    (r : Nat → a.slots.State) : Prop :=
  (∃ cutoff, ∀ n, cutoff ≤ n → a.permits c (r n) (w n) (r (n + 1))) ∧
    Recurrent (fun n => a.hits c (r n) (w n) (r (n + 1)))

def Accepts (w : Nat → Letter) : Prop :=
  ∃ r, a.Thread w r ∧ ∃ c, a.Witnesses c w r

abbrev Guess := a.slots.State × Option (a.witnesses.State × Bool)

def guessStates : List a.Guess :=
  a.slots.states.flatMap (fun s =>
    (s, none) :: a.witnesses.states.flatMap (fun c =>
      [(s, some (c, false)), (s, some (c, true))]))

theorem exhaustive_guessStates (s : a.Guess) : s ∈ a.guessStates := by
  rcases s with ⟨slot, opt⟩
  apply List.mem_flatMap.mpr
  refine ⟨slot, a.slots.exhaustive slot, ?_⟩
  cases opt with
  | none => simp
  | some cb =>
    rcases cb with ⟨c, b⟩
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨c, a.witnesses.exhaustive c, ?_⟩
    cases b <;> simp

def guessInitial (s : a.Guess) : Prop :=
  a.initial s.1 ∧ match s.2 with
    | none => True
    | some (_, b) => b = false

def guessStep (s : a.Guess) (letter : Letter) (t : a.Guess) : Prop :=
  a.follows s.1 letter t.1 ∧ match s.2, t.2 with
    | none, none => True
    | none, some (_, b) => b = false
    | some _, none => False
    | some (c, _), some (d, b) =>
      d = c ∧ a.permits c s.1 letter t.1 ∧ (b = true ↔ a.hits c s.1 letter t.1)

def guessMarked (s : a.Guess) : Prop :=
  ∃ c, s.2 = some (c, true)

def toNBA : NBA Letter where
  State := a.Guess
  states := a.guessStates
  exhaustive := a.exhaustive_guessStates
  initial := a.guessInitial
  step := a.guessStep
  marked := a.guessMarked

private theorem guessStep_committed {s t : a.Guess} {l : Letter}
    {c : a.witnesses.State} {b : Bool}
    (hs : s.2 = some (c, b)) (h : a.guessStep s l t) :
    ∃ d, t.2 = some (c, d) ∧ a.permits c s.1 l t.1 ∧
      (d = true ↔ a.hits c s.1 l t.1) := by
  have h' := h.2
  rw [hs] at h'
  cases ht : t.2 with
  | none => simp only [ht] at h'
  | some db =>
    rcases db with ⟨d, b⟩
    simp only [ht] at h'
    obtain ⟨rfl, hperm, hhit⟩ := h'
    exact ⟨b, rfl, hperm, hhit⟩

private theorem guess_stays_committed {w : Nat → Letter} {r : Nat → a.Guess}
    (h : a.toNBA.Run w r) {c : a.witnesses.State} {cutoff : Nat} {b : Bool}
    (hb : (r cutoff).2 = some (c, b)) :
    ∀ n, cutoff ≤ n → ∃ b', (r n).2 = some (c, b') := by
  have by_add : ∀ k, ∃ b', (r (cutoff + k)).2 = some (c, b') := by
    intro k
    induction k with
    | zero => exact ⟨b, hb⟩
    | succ k ih =>
      obtain ⟨_, hd⟩ := ih
      obtain ⟨d, hd', _, _⟩ := a.guessStep_committed hd (h.2 (cutoff + k))
      exact ⟨d, hd'⟩
  intro n hn
  obtain ⟨d, hd⟩ := by_add (n - cutoff)
  exact ⟨d, by simpa only [Nat.add_sub_of_le hn] using hd⟩

theorem accepts_toNBA (w : Nat → Letter) : a.toNBA.Accepts w ↔ a.Accepts w := by
  constructor
  · rintro ⟨run, hrun, hrec⟩
    obtain ⟨cutoff, _, c, hc⟩ := hrec 0
    have hstay := a.guess_stays_committed hrun hc
    refine ⟨fun n => (run n).1, ⟨hrun.1.1, fun n => (hrun.2 n).1⟩, c, ?_, ?_⟩
    · refine ⟨cutoff, ?_⟩
      intro n hn
      obtain ⟨_, hz⟩ := hstay n hn
      obtain ⟨_, _, hp, _⟩ := a.guessStep_committed hz (hrun.2 n)
      exact hp
    · intro j
      obtain ⟨n, hn, d, hd⟩ := hrec (max cutoff j + 1)
      have hcut : cutoff ≤ n - 1 := by omega
      have hsucc : n - 1 + 1 = n := by omega
      obtain ⟨_, hz⟩ := hstay (n - 1) hcut
      obtain ⟨b, hb, _, hiff⟩ := a.guessStep_committed hz (hrun.2 (n - 1))
      have hb' : b = true := by
        rw [hsucc, hd] at hb
        injection hb with h
        exact (congrArg Prod.snd h).symm
      exact ⟨n - 1, by omega, hiff.mp hb'⟩
  · classical
    rintro ⟨r, hr, c, ⟨cutoff, hc⟩, hh⟩
    let b (n : Nat) : Bool :=
      if n = cutoff then false else decide (a.hits c (r (n - 1)) (w (n - 1)) (r n))
    let run (n : Nat) : a.Guess :=
      (r n, if n < cutoff then none else some (c, b n))
    refine ⟨run, ⟨?_, ?_⟩, ?_⟩
    · change a.guessInitial (run 0)
      by_cases hzero : cutoff = 0
      · subst cutoff
        simp [guessInitial, run, b, hr.1]
      · have hlt : 0 < cutoff := by omega
        simp [guessInitial, run, hlt, hr.1]
    · intro n
      change a.guessStep (run n) (w n) (run (n + 1))
      refine ⟨hr.2 n, ?_⟩
      by_cases hlt : n < cutoff
      · by_cases hlt' : n + 1 < cutoff
        · simp [run, hlt, hlt']
        · have he : n + 1 = cutoff := by omega
          simp [run, hlt, hlt', b, he]
      · have hn : cutoff ≤ n := by omega
        have hlt' : ¬ n + 1 < cutoff := by omega
        have hne : n + 1 ≠ cutoff := by omega
        simp [run, hlt, hlt', b, hne, hc n hn]
    · intro j
      obtain ⟨n, hn, hhit⟩ := hh (max cutoff j)
      have hlt' : ¬ n + 1 < cutoff := by omega
      have hne : n + 1 ≠ cutoff := by omega
      refine ⟨n + 1, by omega, c, ?_⟩
      simp [run, b, hlt', hne, hhit]

end ThreadTest

end MuMALL.Monitor
