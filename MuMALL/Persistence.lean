import Lean

namespace MuMALL.Persistence

universe u v

/-- A premise step remembers its own identity, even when two premise
positions have equal source and target subproof types. -/
structure Premises (Vertex : Type u) (Step : Type v) where
  source : Step → Vertex
  target : Step → Vertex

variable {Vertex : Type u} {Step : Type v} (P : Premises Vertex Step)

/-- A finite path from its first to its last subproof type. -/
inductive Walk (allowed : Step → Prop) : Vertex → List Step → Vertex → Prop
  | nil (root : Vertex) : Walk allowed root [] root
  | cons {a : Step} {l : List Step} {dest : Vertex} :
      allowed a → Walk allowed (P.target a) l dest →
      Walk allowed (P.source a) (a :: l) dest

variable {P} {allowed : Step → Prop} {r s t : Vertex} {xs ys : List Step}

theorem Walk.append (h : Walk P allowed r xs s) (k : Walk P allowed s ys t) :
    Walk P allowed r (xs ++ ys) t := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha (ih k)

theorem Walk.one {a : Step} (h : allowed a) :
    Walk P allowed (P.source a) [a] (P.target a) :=
  .cons h (.nil _)

theorem Walk.allowedAt (h : Walk P allowed r xs t) :
    ∀ (i : Nat) (hi : i < xs.length), allowed xs[i] := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons a tail dest ha _ ih =>
      intro i hi
      cases i with
      | zero => simpa using ha
      | succ i =>
          have lt : i < tail.length := by simpa using hi
          simpa using ih i lt

theorem Walk.first (h : Walk P allowed r xs t) (hp : 0 < xs.length) :
    P.source xs[0] = r := by
  cases h with
  | nil => simp at hp
  | cons => rfl

theorem Walk.nil_eq (h : Walk P allowed r [] t) : r = t := by
  cases h
  rfl

theorem Walk.last (h : Walk P allowed r xs t) :
    ∀ (i : Nat) (hi : i + 1 = xs.length),
      P.target (getElem xs i (by omega)) = t := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons a tail dest _ path ih =>
      intro i hi
      cases i with
      | zero =>
        have empty : tail.length = 0 := by simpa using hi.symm
        have e : tail = [] := List.length_eq_zero_iff.mp empty
        have nilPath : Walk P allowed (P.target a) [] dest := e ▸ path
        exact nilPath.nil_eq
      | succ i =>
        have lastTail : i + 1 = tail.length := by simp at hi; omega
        simpa using ih i lastTail

theorem Walk.adjacent (h : Walk P allowed r xs t) :
    ∀ (i : Nat) (hi : i + 1 < xs.length),
      P.target (getElem xs i (by omega)) = P.source xs[i + 1] := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons a tail dest _ path ih =>
      intro i hi
      cases i with
      | zero =>
          have hp : 0 < tail.length := by simpa using hi
          simpa using (path.first hp).symm
      | succ i =>
          have lt : i + 1 < tail.length := by simpa using hi
          simpa [Nat.succ_eq_add_one] using ih i lt

/-- Infinite branch through a rooted premise presentation. -/
structure Branch (P : Premises Vertex Step) (allowed : Step → Prop) (root : Vertex) where
  step : Nat → Step
  starts : P.source (step 0) = root
  eligible : ∀ n, allowed (step n)
  adjacent : ∀ n, P.target (step n) = P.source (step (n + 1))

def InfinitelyOften (p : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p m

theorem Walk.periodic (h : Walk P allowed r xs r) (positive : 0 < xs.length) :
    ∃ b : Branch P allowed r,
      ∀ a ∈ xs, InfinitelyOften (fun n => b.step n = a) := by
  let step (n : Nat) : Step := xs[n % xs.length]'(Nat.mod_lt _ positive)
  have hs : P.source (step 0) = r := by
    simpa [step] using h.first positive
  have ha (n : Nat) : allowed (step n) :=
    h.allowedAt _ (Nat.mod_lt _ positive)
  have hc (n : Nat) : P.target (step n) = P.source (step (n + 1)) := by
    have hlt := Nat.mod_lt n positive
    have hm : (n + 1) % xs.length = (n % xs.length + 1) % xs.length := by
      rw [Nat.add_mod n 1 xs.length, Nat.add_mod (n % xs.length) 1 xs.length, Nat.mod_mod]
    by_cases next : n % xs.length + 1 < xs.length
    · simpa only [step, hm, Nat.mod_eq_of_lt next] using h.adjacent _ next
    · have last : n % xs.length + 1 = xs.length := by omega
      have zero : (n + 1) % xs.length = 0 := by rw [hm, last, Nat.mod_self]
      simpa only [step, zero] using (h.last _ last).trans (h.first positive).symm
  refine ⟨⟨step, hs, ha, hc⟩, ?_⟩
  intro a amem n
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp amem
  have atLeast : n ≤ n * xs.length := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * xs.length := Nat.mul_le_mul_left n (by omega)
  refine ⟨n * xs.length + i, by omega, ?_⟩
  have mulZero : (n * xs.length) % xs.length = 0 := by
    rw [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
  have ith : (n * xs.length + i) % xs.length = i := by
    rw [Nat.add_mod, mulZero, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  change step (n * xs.length + i) = a
  simpa only [step, ith] using hval

def Reaches (P : Premises Vertex Step) (allowed : Step → Prop) (r s : Vertex) : Prop :=
  ∃ xs, Walk P allowed r xs s

def ReturnsThrough (P : Premises Vertex Step) (allowed : Step → Prop)
    (root : Vertex) (a : Step) : Prop :=
  allowed a ∧ Reaches P allowed root (P.source a) ∧
    Reaches P allowed (P.target a) root

/-- Every edge of a root-return walk admits an excursion from the same root
through that edge and back. This strengthens an allowed walk to one that stays
within the root's returning part. -/
theorem Walk.restrictCircuit (prev : Walk P allowed r xs s)
    (tail : Walk P allowed s ys r) :
    Walk P (ReturnsThrough P allowed r) s ys r := by
  induction tail generalizing xs with
  | nil => exact .nil _
  | @cons a rest dest ha path ih =>
      exact .cons ⟨ha, ⟨xs, prev⟩, ⟨rest, path⟩⟩
        (ih (prev.append (Walk.one ha)))

theorem returnsThrough_excursion {a : Step} (ha : ReturnsThrough P allowed r a) :
    ∃ xs, Walk P (ReturnsThrough P allowed r) r xs r ∧ a ∈ xs := by
  obtain ⟨ok, ⟨before, hBefore⟩, ⟨after, hAfter⟩⟩ := ha
  refine ⟨before ++ a :: after, ?_, by simp⟩
  exact (Walk.nil r).restrictCircuit (hBefore.append (.cons ok hAfter))

/-- A finite catalogue of steps, each covered by some root-return walk, is
covered by a single root-return walk. -/
theorem cover_steps (catalogue : List Step)
    (covers : ∀ a ∈ catalogue, ∃ xs, Walk P allowed r xs r ∧ a ∈ xs) :
    ∃ walk, Walk P allowed r walk r ∧ ∀ a ∈ catalogue, a ∈ walk := by
  induction catalogue with
  | nil => exact ⟨[], .nil _, by simp⟩
  | cons a rest ih =>
      obtain ⟨one, hOne, mOne⟩ := covers a (by simp)
      obtain ⟨many, hMany, mMany⟩ := ih (fun e he => covers e (by simp [he]))
      refine ⟨one ++ many, hOne.append hMany, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · exact List.mem_append_left _ (he ▸ mOne)
      · exact List.mem_append_right _ (mMany e he)

/-- The returning part of a regular decorated tree has a branch that visits
each returning premise position infinitely often, whenever it has a step.
A finite list of step types is the only finiteness datum required here. -/
theorem returning_fair_branch (catalogue : List Step) (complete : ∀ a, a ∈ catalogue)
    (nonempty : ∃ a, ReturnsThrough P allowed r a) :
    ∃ b : Branch P (ReturnsThrough P allowed r) r,
      ∀ a, ReturnsThrough P allowed r a →
        InfinitelyOften (fun n => b.step n = a) := by
  classical
  let active := catalogue.filter (fun a => decide (ReturnsThrough P allowed r a))
  have inActive (a : Step) : a ∈ active ↔ ReturnsThrough P allowed r a := by
    simp [active, complete]
  obtain ⟨loop, hLoop, hCovers⟩ :=
    cover_steps (P := P) active
      (fun a h => returnsThrough_excursion ((inActive a).mp h))
  obtain ⟨a, ha⟩ := nonempty
  have member := hCovers a ((inActive a).mpr ha)
  have positive : 0 < loop.length := by
    cases loop with
    | nil => simp at member
    | cons _ _ => simp
  obtain ⟨b, hb⟩ := hLoop.periodic positive
  exact ⟨b, fun a ha => hb a (hCovers a ((inActive a).mpr ha))⟩

/-- On a branch that visits every returning step infinitely often,
eventual continuation of a role implies its continuation on every returning
step. No fairness assumption is made about other branches. -/
theorem every_returning_step_continues {continues : Step → Prop}
    {b : Branch P (ReturnsThrough P allowed r) r}
    (fair : ∀ a, ReturnsThrough P allowed r a →
      InfinitelyOften (fun n => b.step n = a))
    (eventual : ∃ n, ∀ m, n ≤ m → continues (b.step m)) :
    ∀ a, ReturnsThrough P allowed r a → continues a := by
  obtain ⟨n, tail⟩ := eventual
  intro a ha
  obtain ⟨m, le, same⟩ := fair a ha n
  exact same ▸ tail m le


theorem Reaches.refl (P : Premises Vertex Step) (allowed : Step → Prop) (r : Vertex) :
    Reaches P allowed r r :=
  ⟨[], .nil _⟩

theorem Reaches.trans (h : Reaches P allowed r s) (k : Reaches P allowed s t) :
    Reaches P allowed r t := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact ⟨_, h.append k⟩

theorem Reaches.one {a : Step} (h : allowed a) :
    Reaches P allowed (P.source a) (P.target a) :=
  ⟨[a], Walk.one h⟩

theorem Walk.firstStep_or_eq (w : Walk P allowed r xs t) :
    (r = t ∧ xs = []) ∨
      ∃ a : Step, P.source a = r ∧ allowed a ∧ Reaches P allowed (P.target a) t := by
  cases w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons h tail => exact Or.inr ⟨_, rfl, h, ⟨_, tail⟩⟩

/-- When a returning step exists, each mutually reachable vertex is the
source of a returning step. -/
theorem source_of_returning_step
    (running : ∃ a, ReturnsThrough P allowed r a)
    (forward : Reaches P allowed r t) (backward : Reaches P allowed t r) :
    ∃ a, ReturnsThrough P allowed r a ∧ P.source a = t := by
  by_cases eq : t = r
  · subst t
    obtain ⟨a, ha⟩ := running
    obtain ⟨_, loop, hmem⟩ := returnsThrough_excursion ha
    rcases loop.firstStep_or_eq with empty | ⟨step, atRoot, hRet, _⟩
    · simp [empty.2] at hmem
    · exact ⟨step, hRet, atRoot⟩
  · obtain ⟨_, path⟩ := backward
    rcases path.firstStep_or_eq with empty | ⟨step, atRoot, stepAllowed, suffix⟩
    · exact False.elim (eq empty.1)
    · exact ⟨step, ⟨stepAllowed, atRoot.symm ▸ forward, suffix⟩, atRoot⟩

def Branch.weaken {allowed₁ allowed₂ : Step → Prop}
    (b : Branch P allowed₁ r) (ok : ∀ a, allowed₁ a → allowed₂ a) :
    Branch P allowed₂ r :=
  ⟨b.step, b.starts, fun n => ok _ (b.eligible n), b.adjacent⟩

private theorem filter_strict {T : Type u} (pred : T → Bool) (all : List T)
    {a : T} (member : a ∈ all) (remove : pred a = false) :
    (all.filter pred).length < all.length := by
  induction all with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with same | inRest
    · subst b
      have := List.length_filter_le pred rest
      simp [remove]
      omega
    · have lt := ih inRest
      simp only [List.filter_cons, List.length_cons]
      split
      · simpa using lt
      · exact Nat.lt_trans lt (Nat.lt_succ_self _)

/-!
The next section isolates the finite pruning induction from the implementation
of hierarchical equations. Each law is explicit, so its application to
concrete formula systems must justify the value, locality, and coinduction laws.
-/
section Abstract

universe w x

variable {Role : Type w} {Value : Type x}

/-- Which subproof types still have equations. All other values are fixed.
Rows have one coordinate for each name, with unused coordinates ignored by
the sequent interpretation. -/
structure Pins (Vertex : Type u) (Role : Type w) (Value : Type x) where
  live : List Vertex
  fixed : Vertex → Role → Value

structure Equations (P : Premises Vertex Step) (Role : Type w) (Value : Type x) where
  catalogue : List Step
  complete : ∀ a, a ∈ catalogue
  base : Step → Prop
  continues : Role → Step → Prop
  fresh : Role → Step → Prop
  noFresh : ∀ {r a}, continues r a → ¬ fresh r a
  present : Vertex → Role → Prop
  presentSource : ∀ {a r}, continues r a → present (P.source a) r
  rank : Vertex → Role → Nat
  greatest : Vertex → Role → Prop
  required : Vertex → Role → Value
  below : Value → Value → Prop
  refl : ∀ a, below a a
  lawful : Vertex → (Role → Value) → Prop
  coinvariant : Vertex → (Role → Value) → Role → Value
  solve : Pins Vertex Role Value → Vertex → Role → Value
  rhs : Vertex → (Step → Role → Value) → Role → Value

noncomputable def replace (row : Role → Value) (r : Role) (c : Value) : Role → Value :=
  fun i => if @decide (i = r) (Classical.propDecidable _) then c else row i

@[simp] theorem replace_same (row : Role → Value) (r : Role) (c : Value) :
    replace row r c r = c := by
  classical
  simp [replace]

@[simp] theorem replace_other (row : Role → Value) {r i : Role} (c : Value) (h : i ≠ r) :
    replace row r c i = row i := by
  classical
  simp [replace, h]

def Equations.exact (D : Equations P Role Value) (pin : Pins Vertex Role Value)
    (live : List Vertex) : Pins Vertex Role Value :=
  ⟨live, D.solve pin⟩

noncomputable def Equations.stop (D : Equations P Role Value) (pin : Pins Vertex Role Value)
    (z : Vertex) (r : Role) (c : Value) : Pins Vertex Role Value :=
  ⟨pin.live.filter (fun v => @decide (v ≠ z) (Classical.propDecidable _)),
    fun v => if @decide (v = z) (Classical.propDecidable _)
             then replace (D.solve pin v) r c else D.solve pin v⟩

@[simp] theorem Equations.mem_stop_iff (D : Equations P Role Value)
    (pin : Pins Vertex Role Value) (z v : Vertex) (r : Role) (c : Value) :
    v ∈ (D.stop pin z r c).live ↔ v ∈ pin.live ∧ v ≠ z := by
  classical
  simp [Equations.stop]

@[simp] theorem Equations.stop_fixed_at (D : Equations P Role Value)
    (pin : Pins Vertex Role Value) (z : Vertex) (r : Role) (c : Value) :
    (D.stop pin z r c).fixed z = replace (D.solve pin z) r c := by
  classical
  simp [Equations.stop]

@[simp] theorem Equations.stop_fixed_else (D : Equations P Role Value)
    (pin : Pins Vertex Role Value) {z v : Vertex} (r : Role) (c : Value) (h : v ≠ z) :
    (D.stop pin z r c).fixed v = D.solve pin v := by
  classical
  simp [Equations.stop, h]

/-- The equation and coinduction facts used by the persistence proof. These are
requirements on a solver, rather than axioms about arbitrary monotone maps.
The coinduction law concerns a single outermost variable. -/
structure SolverLaws (D : Equations P Role Value) : Prop where
  fixed : ∀ pin v, v ∉ pin.live → D.solve pin v = pin.fixed v
  exact : ∀ pin live, (∀ v ∈ live, v ∈ pin.live) →
    D.solve (D.exact pin live) = D.solve pin
  other : ∀ pin z r c v i, i ≠ r →
    D.solve (D.stop pin z r c) v i = D.solve pin v i
  unfolding : ∀ pin v, v ∈ pin.live →
    D.solve pin v = D.rhs v (fun a => D.solve pin (P.target a))
  other_rhs : ∀ pin z r c i, z ∈ pin.live → i ≠ r →
    D.rhs z (fun a => D.solve (D.stop pin z r c) (P.target a)) i = D.solve pin z i
  coin : ∀ v row r c, D.present v r →
    (D.lawful v (replace row r c) ↔ D.below (D.coinvariant v row r) c)
  coinduction : ∀ pin z r c, z ∈ pin.live → D.present z r → D.greatest z r →
    (∀ v ∈ pin.live, D.present v r → D.rank z r ≤ D.rank v r) →
    D.below c (D.rhs z (fun a => D.solve (D.stop pin z r c) (P.target a)) r) →
    D.below c (D.solve pin z r)
  localRule : ∀ v inputs,
    (∀ a, D.base a → P.source a = v → D.lawful (P.target a) (inputs a)) →
    (∀ a, D.base a → P.source a = v → ∀ r, D.fresh r a →
      inputs a r = D.required (P.target a) r) →
    D.lawful v (D.rhs v inputs)

def Equations.internal (D : Equations P Role Value) (pin : Pins Vertex Role Value)
    (a : Step) : Prop :=
  D.base a ∧ P.source a ∈ pin.live ∧ P.target a ∈ pin.live

def Equations.boundary (D : Equations P Role Value) (pin : Pins Vertex Role Value) : Prop :=
  ∀ a, D.base a → P.source a ∈ pin.live → P.target a ∉ pin.live →
    D.lawful (P.target a) (D.solve pin (P.target a))

def Equations.births (D : Equations P Role Value) (pin : Pins Vertex Role Value) : Prop :=
  ∀ a, D.base a → P.source a ∈ pin.live → ∀ r, D.fresh r a →
    D.solve pin (P.target a) r = D.required (P.target a) r

/-- Progress for every legal branch through the decorated tree. The
occurrence and minimality clauses describe the least recurring priority
without requiring any bound or encoding on those priorities. -/
def Equations.progress (D : Equations P Role Value) : Prop :=
  ∀ t (b : Branch P D.base t),
    ∃ (r : Role) (z : Vertex),
      (∃ n, ∀ m, n ≤ m → D.continues r (b.step m)) ∧
      InfinitelyOften (fun n => P.source (b.step n) = z) ∧
      D.greatest z r ∧
      (∀ v, InfinitelyOften (fun n => P.source (b.step n) = v) →
        D.rank z r ≤ D.rank v r)


variable (D : Equations P Role Value) {pin : Pins Vertex Role Value}

private theorem Equations.closeAt (laws : SolverLaws D) (births : D.births pin)
    {t : Vertex} (ht : t ∈ pin.live)
    (premises : ∀ a, D.base a → P.source a = t →
      D.lawful (P.target a) (D.solve pin (P.target a))) :
    D.lawful t (D.solve pin t) := by
  rw [laws.unfolding pin t ht]
  exact laws.localRule t _ premises
    (fun a permitted atRoot r fresh =>
      births a permitted (atRoot.symm ▸ ht) r fresh)

/-- Finite pruning and coinduction for a regular tree with named
positions. The proof needs an accepting position on each branch, but that
position can be different on different branches and can be born above the
starting node. -/
theorem persistence (laws : SolverLaws D) (progress : D.progress)
    (pins : Pins Vertex Role Value) (boundary : D.boundary pins)
    (births : D.births pins) :
    ∀ t ∈ pins.live, D.lawful t (D.solve pins t) := by
  classical
  have aux : ∀ n (pins : Pins Vertex Role Value), pins.live.length = n →
      D.boundary pins → D.births pins →
      ∀ t ∈ pins.live, D.lawful t (D.solve pins t) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pin hlen boundary births t ht
      have outside (v : Vertex) (hv : v ∈ pin.live)
          (noBack : ¬ Reaches P (D.internal pin) v t) :
          D.lawful v (D.solve pin v) := by
        let live := pin.live.filter
          (fun u => decide (Reaches P (D.internal pin) v u))
        have live_iff (u : Vertex) : u ∈ live ↔
            u ∈ pin.live ∧ Reaches P (D.internal pin) v u := by
          simp [live]
        let q := D.exact pin live
        have eqSolve : D.solve q = D.solve pin :=
          laws.exact pin live (fun u hu => ((live_iff u).mp hu).1)
        have less : q.live.length < n := by
          rw [← hlen]
          exact filter_strict (fun u => decide (Reaches P (D.internal pin) v u))
            pin.live ht (by simp [noBack])
        have qBound : D.boundary q := by
          intro a permitted src tgt
          rw [eqSolve]
          have hs := (live_iff (P.source a)).mp src
          by_cases oldTarget : P.target a ∈ pin.live
          · have edge : D.internal pin a := ⟨permitted, hs.1, oldTarget⟩
            have connection := hs.2.trans (Reaches.one edge)
            exact False.elim (tgt ((live_iff _).mpr ⟨oldTarget, connection⟩))
          · exact boundary a permitted hs.1 oldTarget
        have qBorn : D.births q := by
          intro a permitted ha r hf
          rw [eqSolve]
          exact births a permitted ((live_iff _).mp ha).1 r hf
        rw [← eqSolve]
        exact ih _ less q rfl qBound qBorn v
          ((live_iff v).mpr ⟨hv, Reaches.refl P _ v⟩)

      let returnList := pin.live.filter (fun u =>
        decide (Reaches P (D.internal pin) t u ∧ Reaches P (D.internal pin) u t))
      let region := D.exact pin returnList
      have region_iff (u : Vertex) : u ∈ region.live ↔
          u ∈ pin.live ∧ Reaches P (D.internal pin) t u ∧
            Reaches P (D.internal pin) u t := by
        simp [region, returnList, Equations.exact]
      have hregion : t ∈ region.live := (region_iff t).mpr
        ⟨ht, Reaches.refl P _ t, Reaches.refl P _ t⟩
      have eqRegion : D.solve region = D.solve pin :=
        laws.exact pin returnList (fun u hu => ((region_iff u).mp hu).1)
      have regionBound : D.boundary region := by
        intro a permitted src tgt
        rw [eqRegion]
        have hs := (region_iff (P.source a)).mp src
        by_cases oldTarget : P.target a ∈ pin.live
        · have edge : D.internal pin a := ⟨permitted, hs.1, oldTarget⟩
          have reaches := hs.2.1.trans (Reaches.one edge)
          exact outside _ oldTarget
            (fun back => tgt ((region_iff _).mpr ⟨oldTarget, reaches, back⟩))
        · exact boundary a permitted hs.1 oldTarget
      have regionBirth : D.births region := by
        intro a permitted src r hf
        rw [eqRegion]
        exact births a permitted ((region_iff _).mp src).1 r hf
      have edge_to_return (a : Step) (permitted : D.base a)
          (hs : P.source a ∈ region.live) (hv : P.target a ∈ region.live) :
          ReturnsThrough P (D.internal pin) t a :=
        let src := (region_iff _).mp hs
        let tgt := (region_iff _).mp hv
        ⟨⟨permitted, src.1, tgt.1⟩, src.2.1, tgt.2.2⟩
      rw [← eqRegion]
      by_cases returns : ∃ a, ReturnsThrough P (D.internal pin) t a
      · obtain ⟨branch, fair⟩ := returning_fair_branch D.catalogue D.complete returns
        let b := branch.weaken (fun _ ha => ha.1.1)
        obtain ⟨r, z, stable, hzRec, goodSign, bestRank⟩ := progress t b
        have allStable : ∀ a, ReturnsThrough P (D.internal pin) t a →
            D.continues r a := every_returning_step_continues fair stable
        have hz : z ∈ region.live := by
          obtain ⟨m, _, represented⟩ := hzRec 0
          have hr := branch.eligible m
          have membership := (region_iff (P.source (branch.step m))).mpr
            ⟨hr.1.2.1, hr.2.1, (Reaches.one hr.1).trans hr.2.2⟩
          exact represented ▸ membership
        have hzRole : D.present z r := by
          obtain ⟨m, _, represented⟩ := hzRec 0
          have atSource := D.presentSource (allStable _ (branch.eligible m))
          exact represented ▸ atSource
        have outer : ∀ v ∈ region.live, D.present v r → D.rank z r ≤ D.rank v r := by
          intro v hv _
          have facts := (region_iff v).mp hv
          obtain ⟨a, ha, atVertex⟩ := source_of_returning_step returns facts.2.1 facts.2.2
          apply bestRank
          intro k
          obtain ⟨i, ki, eq⟩ := fair a ha k
          exact ⟨i, ki, (congrArg P.source eq).trans atVertex⟩

        let row := D.solve region z
        let c := D.coinvariant z row r
        let temp := D.stop region z r c
        have hk (u : Vertex) : u ∈ temp.live ↔ u ∈ region.live ∧ u ≠ z :=
          D.mem_stop_iff region z u r c
        have hzTemp : z ∉ temp.live := fun h => ((hk z).mp h).2 rfl
        have goodCoin : D.lawful z (D.solve temp z) := by
          rw [laws.fixed temp z hzTemp]
          change D.lawful z ((D.stop region z r c).fixed z)
          rw [D.stop_fixed_at]
          exact (laws.coin z row r c hzRole).mpr (D.refl c)
        have tempExit (a : Step) (ok : D.base a) (src : P.source a ∈ region.live)
            (tgt : P.target a ∉ temp.live) :
            D.lawful (P.target a) (D.solve temp (P.target a)) := by
          by_cases eq : P.target a = z
          · exact eq.symm ▸ goodCoin
          · have oldExit : P.target a ∉ region.live :=
              fun h => tgt ((hk _).mpr ⟨h, eq⟩)
            rw [laws.fixed temp (P.target a) tgt]
            change D.lawful _ ((D.stop region z r c).fixed _)
            rw [D.stop_fixed_else region r c eq]
            exact regionBound a ok src oldExit
        have tempBornAt (a : Step) (ok : D.base a) (src : P.source a ∈ region.live)
            (i : Role) (hf : D.fresh i a) :
            D.solve temp (P.target a) i = D.required (P.target a) i := by
          by_cases eq : i = r
          · subst i
            have oldExit : P.target a ∉ region.live := by
              intro htgt
              exact D.noFresh (allStable a (edge_to_return a ok src htgt)) hf
            have exit : P.target a ∉ temp.live := fun h => oldExit ((hk _).mp h).1
            have ne : P.target a ≠ z := fun e => oldExit (e.symm ▸ hz)
            rw [laws.fixed temp (P.target a) exit]
            change (D.stop region z r c).fixed _ _ = _
            rw [D.stop_fixed_else region r c ne]
            exact regionBirth a ok src r hf
          · change D.solve (D.stop region z r c) _ _ = _
            rw [laws.other region z r c (P.target a) i eq]
            exact regionBirth a ok src i hf
        have tempBound : D.boundary temp := by
          intro a ok src tgt
          exact tempExit a ok ((hk _).mp src).1 tgt
        have tempBorn : D.births temp := by
          intro a ok src
          exact tempBornAt a ok ((hk _).mp src).1
        have less : temp.live.length < n := by
          have regionCount : region.live.length ≤ pin.live.length :=
            List.length_filter_le _ _
          have tempCount : temp.live.length < region.live.length :=
            filter_strict (fun u => @decide (u ≠ z) (Classical.propDecidable _)) region.live hz (by simp)
          omega
        have beforeCoinduction : D.lawful z (D.rhs z (fun a => D.solve temp (P.target a))) := by
          apply laws.localRule z
          · intro a ok src
            by_cases alive : P.target a ∈ temp.live
            · exact ih _ less temp rfl tempBound tempBorn _ alive
            · exact tempExit a ok (src.symm ▸ hz) alive
          · intro a ok src
            exact tempBornAt a ok (src.symm ▸ hz)
        let output := D.rhs z (fun a => D.solve temp (P.target a))
        have rowEq : output = replace row r (output r) := by
          funext i
          by_cases eq : i = r
          · subst i
            simp
          · rw [replace_other _ _ eq]
            exact laws.other_rhs region z r c i hz eq
        have post : D.below c (output r) := by
          apply (laws.coin z row r (output r) hzRole).mp
          have validOut : D.lawful z output := beforeCoinduction
          rwa [← rowEq]
        have hCoinduction := laws.coinduction region z r c hz hzRole goodSign outer post
        have zSolved : D.lawful z (D.solve region z) := by
          have validPatched := (laws.coin z row r (D.solve region z r) hzRole).mpr hCoinduction
          have eq : replace row r (D.solve region z r) = D.solve region z := by
            funext i
            by_cases same : i = r
            · subst i; simp
            · exact replace_other _ _ same
          exact eq ▸ validPatched
        by_cases rt : t = z
        · exact rt.symm ▸ zSolved
        · let final := D.exact region temp.live
          have eqFinal : D.solve final = D.solve region :=
            laws.exact region temp.live (fun u hu => ((hk u).mp hu).1)
          have finalBound : D.boundary final := by
            intro a ok src tgt
            rw [eqFinal]
            by_cases targetIs : P.target a = z
            · exact targetIs.symm ▸ zSolved
            · exact regionBound a ok ((hk _).mp src).1
                (fun live => tgt ((hk _).mpr ⟨live, targetIs⟩))
          have finalBorn : D.births final := by
            intro a ok src i fresh
            rw [eqFinal]
            exact regionBirth a ok ((hk _).mp src).1 i fresh
          rw [← eqFinal]
          exact ih _ less final rfl finalBound finalBorn t ((hk t).mpr ⟨hregion, rt⟩)
      · apply D.closeAt laws regionBirth hregion
        intro a ok atRoot
        by_cases alive : P.target a ∈ region.live
        · exact False.elim (returns ⟨a, edge_to_return a ok (atRoot.symm ▸ hregion) alive⟩)
        · exact regionBound a ok (atRoot.symm ▸ hregion) alive
  exact aux pins.live.length pins rfl boundary births

end Abstract

end MuMALL.Persistence
