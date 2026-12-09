import MuMALL.CutExpansion
import MuMALL.CyclicTrace

namespace MuMALL.CutReduction

namespace Fragment

variable {boundary : List Sequent} {Γ : Sequent}

private theorem le_foldl_max (xs : List Nat) (a : Nat) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem le_foldl_max_of_mem {xs : List Nat} {a : Nat} (h : a ∈ xs) (b : Nat) :
    a ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hd | ht
    · subst x
      exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max _ _)
    · exact ih ht (max b x)

noncomputable def rank (p : Fragment boundary Γ) : Nat :=
  Fragment.rec (motive := fun _ _ => Nat)
    (fun _ => 0) (fun _ _ _ ih => ((List.ofFn ih).foldl max 0) + 1) p

noncomputable def Frame.rank (view : Frame boundary) : Nat :=
  (.step view.rule view.cutFree view.child : Fragment boundary view.conclusion).rank

theorem head_rank (p : Fragment boundary Γ) (view : Frame boundary)
    (h : p.head = some view) : view.rank = p.rank := by
  cases p with
  | hole => simp [head] at h
  | step => cases h; rfl

theorem child_rank (view : Frame boundary) (k : Fin view.premises.length) :
    (view.child k).rank < view.rank := by
  apply Nat.lt_succ_of_le
  apply le_foldl_max_of_mem
  apply List.mem_ofFn.mpr
  exact ⟨k, rfl⟩

theorem head_not_hole (p : Fragment boundary Γ) {view : Frame boundary}
    (h : p.head = some view) : p.holePort = none := by
  cases p with
  | hole => simp [head] at h
  | step => rfl

end Fragment

namespace ExpansionState

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}

/-- Whether an expanded premise step leaves the current macro, and through
which original premise port. -/
def exitPort (s : ExpansionState t cuts allowed) (k : Nat) :
    Option (Fin s.source.label.premises.length) :=
  if h : k < s.frame.premises.length then
    (s.frame.child ⟨k, h⟩).holePort.map fun i => ⟨i.val, by simpa using i.isLt⟩
  else none

theorem advance_inside (s q : ExpansionState t cuts allowed) (k : Nat)
    (reached : s.advance k = some q) (inside : s.exitPort k = none) :
    q.source = s.source ∧ q.frame.rank < s.frame.rank := by
  unfold advance at reached
  by_cases hlt : k < s.frame.premises.length
  · rw [dif_pos hlt] at reached
    dsimp only at reached
    split at reached
    · rename_i h
      cases reached
      refine ⟨rfl, ?_⟩
      rw [Fragment.head_rank _ _ h]
      exact Fragment.child_rank _ _
    · rename_i h
      have isSome := (s.frame.child ⟨k,hlt⟩).holePort_isSome h
      unfold exitPort at inside
      rw [dif_pos hlt] at inside
      have hnone := Option.map_eq_none'.mp inside
      simp [hnone] at isSome
  · simp [dif_neg hlt] at reached

theorem advance_exit (s q : ExpansionState t cuts allowed) (k : Nat)
    (reached : s.advance k = some q) (p : Fin s.source.label.premises.length)
    (across : s.exitPort k = some p) :
    q = start (s.source.next p) := by
  unfold advance at reached
  by_cases hlt : k < s.frame.premises.length
  · rw [dif_pos hlt] at reached
    dsimp only at reached
    unfold exitPort at across
    rw [dif_pos hlt] at across
    split at reached
    · rename_i h
      simp [Fragment.head_not_hole _ h] at across
    · rename_i h
      let f := s.frame.child ⟨k, hlt⟩
      let newPort := f.holePort.get (f.holePort_isSome h)
      have pick : f.holePort = some newPort := (Option.some_get _).symm
      change f.holePort.map _ = some p at across
      rw [pick] at across
      have same : (⟨newPort.val, by simpa using newPort.isLt⟩ :
          Fin s.source.label.premises.length) = p := Option.some.inj across
      cases reached
      rw [same]
  · simp [dif_neg hlt] at reached

end ExpansionState

namespace Machine

variable {State : Type}

private theorem alongBranch_exists (M : Machine State) (b : M.tree.Branch) (n : Nat) :
    ∃ s, M.run (Preproof.address b.port n) = some s := by
  have h := b.follows n
  change (M.run (Preproof.address b.port n)).map M.label = some _ at h
  obtain ⟨s, hs, _⟩ := Option.map_eq_some'.mp h
  exact ⟨s, hs⟩

noncomputable def alongBranch (M : Machine State) (b : M.tree.Branch) (n : Nat) : State :=
  Classical.choose (M.alongBranch_exists b n)

theorem alongBranch_run (M : Machine State) (b : M.tree.Branch) (n : Nat) :
    M.run (Preproof.address b.port n) = some (M.alongBranch b n) :=
  Classical.choose_spec (M.alongBranch_exists b n)

theorem alongBranch_initial (M : Machine State) (b : M.tree.Branch) :
    M.alongBranch b 0 = M.initial :=
  (Option.some.inj (M.alongBranch_run b 0)).symm

theorem alongBranch_advance (M : Machine State) (b : M.tree.Branch) (n : Nat) :
    M.transition (M.alongBranch b n) (b.port n) = some (M.alongBranch b (n + 1)) := by
  have h := M.alongBranch_run b (n + 1)
  rw [Preproof.address, M.run_snoc, M.alongBranch_run] at h
  exact h

end Machine

namespace Source

theorem root_labelAt {t : Preproof} (s : Source t) : s.labelAt [] = some s.label := by
  obtain ⟨u, hu, equality⟩ := s.occurs
  have h := congrFun equality []
  simpa [Preproof.subtree, hu] using h.symm

end Source

namespace ExpansionBranch

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}
variable (b : (ExpansionState.machine t cuts allowed).tree.Branch)

noncomputable def state (n : Nat) : ExpansionState t cuts allowed :=
  (ExpansionState.machine t cuts allowed).alongBranch b n

theorem state_advance (n : Nat) :
    (state b n).advance (b.port n) = some (state b (n + 1)) :=
  (ExpansionState.machine t cuts allowed).alongBranch_advance b n

noncomputable def outPort (n : Nat) : Option (Fin (state b n).source.label.premises.length) :=
  (state b n).exitPort (b.port n)

def crossing (n : Nat) : Prop := ∃ p, outPort b n = some p

theorem noCrossing (n : Nat) (h : ¬ crossing b n) :
    outPort b n = none := by
  cases eq : outPort b n with
  | none => rfl
  | some p => exact False.elim (h ⟨p, eq⟩)

theorem internal (n : Nat) (h : ¬ crossing b n) :
    (state b (n + 1)).source = (state b n).source ∧
      (state b (n + 1)).frame.rank < (state b n).frame.rank :=
  ExpansionState.advance_inside _ _ _ (state_advance b n) (noCrossing b n h)

theorem eventually_crosses (n : Nat) : ∃ m, n ≤ m ∧ crossing b m := by
  have finite (fuel : Nat) : ∀ n, (state b n).frame.rank ≤ fuel →
      ∃ m, n ≤ m ∧ crossing b m := by
    induction fuel with
    | zero =>
      intro n length
      by_cases h : crossing b n
      · exact ⟨n, Nat.le_refl _, h⟩
      · have hlt := (internal b n h).2
        omega
    | succ fuel ih =>
      intro n length
      by_cases h : crossing b n
      · exact ⟨n, Nat.le_refl _, h⟩
      · have hlt := (internal b n h).2
        obtain ⟨m, hm, cross⟩ := ih (n + 1) (by omega)
        exact ⟨m, by omega, cross⟩
  exact finite _ n (Nat.le_refl _)

theorem first_crossing (n : Nat) :
    ∃ m, n ≤ m ∧ crossing b m ∧ (∀ k, n ≤ k → k < m → ¬ crossing b k) := by
  obtain ⟨m, hm, hit⟩ := eventually_crosses b n
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases earlier : ∃ k, n ≤ k ∧ k < m ∧ crossing b k
    · obtain ⟨k, hn, hkm, hk⟩ := earlier
      exact ih k hkm hn hk
    · refine ⟨m, hm, hit, fun k hn hkm hk => ?_⟩
      exact earlier ⟨k, hn, hkm, hk⟩

noncomputable def firstExit (n : Nat) : Nat :=
  Classical.choose (first_crossing b n)

theorem firstExit_spec (n : Nat) :
    n ≤ firstExit b n ∧ crossing b (firstExit b n) ∧
      (∀ k, n ≤ k → k < firstExit b n → ¬ crossing b k) :=
  Classical.choose_spec (first_crossing b n)

theorem source_constant {n m : Nat} (hmn : n ≤ m)
    (stay : ∀ k, n ≤ k → k < m → ¬ crossing b k) :
    (state b m).source = (state b n).source := by
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
  | succ m ih =>
    by_cases reached : n = m + 1
    · subst n
      rfl
    · have hmn' : n ≤ m := by omega
      rw [(internal b m (stay m hmn' (by omega))).1]
      exact ih hmn' (fun k hn hk => stay k hn (by omega))

/-- The first expanded step of the macro for original step number `n`. -/
noncomputable def time : Nat → Nat
  | 0 => 0
  | n + 1 => firstExit b (time n) + 1

noncomputable def sourcePort (n : Nat) :
    Fin (state b (firstExit b (time b n))).source.label.premises.length :=
  Classical.choose (firstExit_spec b (time b n)).2.1

theorem sourcePort_spec (n : Nat) :
    outPort b (firstExit b (time b n)) = some (sourcePort b n) :=
  Classical.choose_spec (firstExit_spec b (time b n)).2.1

theorem time_step (n : Nat) : time b n < time b (n + 1) :=
  Nat.lt_succ_of_le (firstExit_spec b (time b n)).1

theorem time_source_step (n : Nat) (v : List Nat) :
    (state b (time b (n + 1))).source.labelAt v =
      (state b (time b n)).source.labelAt ((sourcePort b n).val :: v) := by
  let e := firstExit b (time b n)
  have entry : (state b e).source = (state b (time b n)).source :=
    source_constant b (firstExit_spec b (time b n)).1 (firstExit_spec b (time b n)).2.2
  have next : state b (e + 1) =
      ExpansionState.start ((state b e).source.next (sourcePort b n)) :=
    ExpansionState.advance_exit _ _ _ (state_advance b e) _ (sourcePort_spec b n)
  change (state b (e + 1)).source.labelAt v = _
  rw [next]
  change (state b e).source.labelAt ((sourcePort b n).val :: v) = _
  exact congrArg (fun s : Source t => s.labelAt ((sourcePort b n).val :: v)) entry

theorem follow_source (n : Nat) (v : List Nat) :
    t.subtree (Preproof.address (fun i => (sourcePort b i).val) n) v =
      (state b (time b n)).source.labelAt v := by
  induction n generalizing v with
  | zero =>
    have h := (ExpansionState.machine t cuts allowed).alongBranch_initial b
    change state b 0 = _ at h
    change t.subtree [] v = (state b 0).source.labelAt v
    rw [h]
    rfl
  | succ n ih =>
    rw [time_source_step]
    simpa only [Preproof.subtree, Preproof.address, List.append_assoc, List.singleton_append]
      using ih ((sourcePort b n).val :: v)

/-- Contract an expanded infinite branch to its actual original branch.
No infinite branch can remain inside a finite rule replacement. -/
noncomputable def original : t.Branch where
  port n := (sourcePort b n).val
  label n := (state b (time b n)).source.label
  follows n := by
    have h := follow_source b n []
    simpa [Preproof.subtree, Source.root_labelAt] using h

end ExpansionBranch

namespace Machine

theorem alongBranch_label {State : Type} (M : Machine State) (b : M.tree.Branch) (n : Nat) :
    M.label (M.alongBranch b n) = b.label n := by
  have h := b.follows n
  change (M.run (Preproof.address b.port n)).map M.label = _ at h
  rw [M.alongBranch_run] at h
  exact Option.some.inj h

end Machine

namespace ExpansionBranch

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}
variable (b : (ExpansionState.machine t cuts allowed).tree.Branch)

theorem entry_isStart (n : Nat) :
    state b (time b n) = ExpansionState.start (state b (time b n)).source := by
  cases n with
  | zero =>
    have h := (ExpansionState.machine t cuts allowed).alongBranch_initial b
    change state b 0 = _ at h
    change state b 0 = ExpansionState.start (state b 0).source
    rw [h]
    rfl
  | succ n =>
    let e := firstExit b (time b n)
    have h : state b (e + 1) =
        ExpansionState.start ((state b e).source.next (sourcePort b n)) :=
      ExpansionState.advance_exit _ _ _ (state_advance b e) _ (sourcePort_spec b n)
    change state b (e + 1) = ExpansionState.start (state b (e + 1)).source
    rw [h]
    rfl

theorem entry_conclusion (n : Nat) :
    (b.label (time b n)).conclusion = resource cuts :: ((original b).label n).conclusion := by
  rw [← (ExpansionState.machine t cuts allowed).alongBranch_label b]
  change (state b (time b n)).frame.conclusion = _
  have h := congrArg (fun s : ExpansionState t cuts allowed => s.frame.conclusion)
    (entry_isStart b n)
  exact h.trans (ExpansionState.start_conclusion (state b (time b n)).source)

theorem time_monotone {n m : Nat} (h : n ≤ m) : time b n ≤ time b m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (time_step b _))

theorem time_ge (n : Nat) : n ≤ time b n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := time_step b n; omega

theorem block_index (k m : Nat) (bounds : time b k ≤ m) :
    ∃ n, k ≤ n ∧ time b n ≤ m ∧ m < time b (n + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases same : time b k = m
    · exact ⟨k, Nat.le_refl _, bounds, by simpa only [same] using time_step b k⟩
    · obtain ⟨n, hn, hleft, hright⟩ := ih (m - 1) (by omega) (by omega)
      by_cases later : m < time b (n + 1)
      · exact ⟨n, hn, by omega, later⟩
      · have eq : m = time b (n + 1) := by omega
        exact ⟨n + 1, by omega, by omega, by rw [eq]; exact time_step b (n + 1)⟩

theorem block_unique {m n n' : Nat}
    (left : time b n ≤ m) (right : m < time b (n + 1))
    (left' : time b n' ≤ m) (right' : m < time b (n' + 1)) : n = n' := by
  apply Nat.le_antisymm
  · by_cases hn : n' < n
    · have h : n' + 1 ≤ n := by omega
      have h' := time_monotone b h
      omega
    · omega
  · by_cases hn : n < n'
    · have h : n + 1 ≤ n' := by omega
      have h' := time_monotone b h
      omega
    · omega

/-- A local check along the finite portion of an expanded branch corresponding
to one original rule. The endpoints select the original occurrences after
shifting them by one slot for the auxiliary resource. -/
structure LocalThread (k : Nat) (τ : Preproof.Thread (original b) k) (n : Nat) where
  slot : Nat → Nat
  first : slot (time b n) = τ.slot n + 1
  last : slot (time b (n + 1)) = τ.slot (n + 1) + 1
  bounded : ∀ m, time b n ≤ m → m < time b (n + 1) →
    slot m < (b.label m).conclusion.length
  ancestor : ∀ m, time b n ≤ m → m < time b (n + 1) →
    (b.label m).rule.parent (b.port m) (slot (m + 1)) = some (slot m)
  formulas : ∀ m, time b n ≤ m → m < time b (n + 1) →
    (b.label m).conclusion[slot m]? = τ.atFormula n ∨
      (b.label m).conclusion[slot m]? = τ.atFormula (n + 1)
  principal : τ.principalAt n → ∃ m, time b n ≤ m ∧ m < time b (n + 1) ∧
    (b.label m).rule.principal = some (slot m)

namespace LocalThread

variable {b} {k : Nat} {τ : Preproof.Thread (original b) k}

/-- Use the unique block containing a given time to choose its local slot. -/
noncomputable def stitchedSlots
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n) (m : Nat) : Nat :=
  if h : time b k ≤ m then
    let n := Classical.choose (block_index b k m h)
    (pieces n (Classical.choose_spec (block_index b k m h)).1).slot m
  else 0

theorem stitchedSlots_at
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n) {n m : Nat}
    (hk : k ≤ n) (left : time b n ≤ m) (right : m < time b (n + 1)) :
    stitchedSlots pieces m = (pieces n hk).slot m := by
  have h := Nat.le_trans (time_monotone b hk) left
  unfold stitchedSlots
  rw [dif_pos h]
  let choice := Classical.choose (block_index b k m h)
  have chosen := Classical.choose_spec (block_index b k m h)
  have eq : choice = n := block_unique b chosen.2.1 chosen.2.2 left right
  dsimp only
  exact congr_arg_slot pieces eq
where
  congr_arg_slot (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n)
      {i j : Nat} {hi : k ≤ i} {hj : k ≤ j} (h : i = j) :
      (pieces i hi).slot m = (pieces j hj).slot m := by cases h; rfl

theorem stitchedSlots_entry
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n) {n : Nat}
    (hk : k ≤ n) : stitchedSlots pieces (time b n) = τ.slot n + 1 := by
  rw [stitchedSlots_at pieces hk (Nat.le_refl _) (time_step b n)]
  exact (pieces n hk).first

noncomputable def stitched
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n) :
    Preproof.Thread b (time b k) where
  slot := stitchedSlots pieces
  bounded m hm := by
    obtain ⟨n, hn, left, right⟩ := block_index b k m hm
    rw [stitchedSlots_at pieces hn left right]
    exact (pieces n hn).bounded m left right
  ancestor m hm := by
    obtain ⟨n, hn, left, right⟩ := block_index b k m hm
    rw [stitchedSlots_at pieces hn left right]
    have src := (pieces n hn).ancestor m left right
    by_cases last : m + 1 = time b (n + 1)
    · rw [last, stitchedSlots_entry pieces (Nat.le_trans hn (Nat.le_succ n))]
      rw [← (pieces n hn).last, ← last]
      exact src
    · rw [stitchedSlots_at pieces hn (by omega) (by omega)]
      exact src

theorem stitched_entry_formula
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n) {n : Nat}
    (hn : k ≤ n) :
    (stitched pieces).atFormula (time b n) = τ.atFormula n := by
  change (b.label (time b n)).conclusion[stitchedSlots pieces (time b n)]? = _
  rw [stitchedSlots_entry pieces hn, entry_conclusion]
  rfl

theorem stitched_progresses
    (pieces : (n : Nat) → k ≤ n → LocalThread b k τ n)
    (progress : τ.Progressing) : (stitched pieces).Progressing := by
  obtain ⟨infinitelyPrincipal, smallest, recurring, greatest, minimum⟩ := progress
  refine ⟨?_, smallest, ?_, greatest, ?_⟩
  · intro N
    obtain ⟨n, hN, hk, active⟩ := infinitelyPrincipal N
    obtain ⟨m, hm, hright, principal⟩ := (pieces n hk).principal active
    refine ⟨m, Nat.le_trans hN (Nat.le_trans (time_ge b n) hm),
      Nat.le_trans (time_monotone b hk) hm, ?_⟩
    change (b.label m).rule.principal = some (stitchedSlots pieces m)
    rw [stitchedSlots_at pieces hk hm hright]
    exact principal
  · intro N
    obtain ⟨n, hN, hk, eq⟩ := recurring N
    exact ⟨time b n, Nat.le_trans hN (time_ge b n),
      time_monotone b hk, (stitched_entry_formula pieces hk).trans eq⟩
  · intro formula newRecurring
    apply minimum formula
    intro N
    obtain ⟨m, hm, hmStart, hg⟩ := newRecurring (time b (max k N))
    obtain ⟨n, hn, left, right⟩ := block_index b (max k N) m hm
    have hk : k ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hN : N ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    change (b.label m).conclusion[stitchedSlots pieces m]? = some formula at hg
    rw [stitchedSlots_at pieces hk left right] at hg
    rcases (pieces n hk).formulas m left right with first | next
    · exact ⟨n, hN, hk, first.symm.trans hg⟩
    · exact ⟨n + 1, Nat.le_trans hN (Nat.le_succ _),
        Nat.le_trans hk (Nat.le_succ _), next.symm.trans hg⟩

end LocalThread

/-- Conditional global transport of progress. Its sole extra hypothesis is the
local path and occurrence check across each finite rule fragment. -/
theorem progressing_of_local
    (given : t.Progressing)
    (localCheck : ∀ (b' : (ExpansionState.machine t cuts allowed).tree.Branch)
      (k : Nat) (τ : Preproof.Thread (original b') k) (n : Nat),
      k ≤ n → Nonempty (LocalThread b' k τ n)) :
    (ExpansionState.machine t cuts allowed).tree.Progressing := by
  intro b
  obtain ⟨k, τ, threadProgressing⟩ := given (original b)
  let pieces : (n : Nat) → k ≤ n → LocalThread b k τ n :=
    fun n hn => Classical.choice (localCheck b k τ n hn)
  exact ⟨time b k, LocalThread.stitched pieces, LocalThread.stitched_progresses pieces threadProgressing⟩

end ExpansionBranch

end MuMALL.CutReduction
