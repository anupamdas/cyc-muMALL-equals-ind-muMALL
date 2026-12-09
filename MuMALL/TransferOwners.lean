import MuMALL.TransferPartition
import MuMALL.TransferProgress

/-! The ownership relations used by the transfer argument come from the
concrete partition update on legal premise paths. -/

namespace MuMALL.TransferPartition

open Profile

noncomputable def along {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Marked p) (path : p.PathFrom s.node) : Nat → Partition p
  | 0 => start s
  | n + 1 => advance B a P g (along B a P g s path n) (path.port n) (path.vertex (n + 1))

theorem along_node {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Marked p) (path : p.PathFrom s.node) (n : Nat) :
    (along B a P g s path n).node = path.vertex n := by
  cases n with
  | zero => exact path.starts.symm
  | succ n => rfl

theorem start_owner {p : Presentation} (s : Marked p) (j : Nat)
    (h : markedAt s j = true) : ownerAt (start s) j = some 0 := by
  by_cases hj : j < (p.label s.node).conclusion.length
  · simp [markedAt, hj] at h
    simp only [ownerAt, start, dif_pos hj, h, if_true]
  · simp [markedAt, hj] at h

theorem ownerAt_some_of_tagged {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Nat) (hj : j < (p.label t).conclusion.length)
    {c : Colour p} {f : Bool} (htag : tagged B a P s port j = some (c, f)) :
    ∃ d, ownerAt (advance B a P g s port t) j = some d := by
  exact ⟨if f then fresh B a P s port t else c, by simp [ownerAt, advance, hj, htag]⟩

variable {p : Presentation} (B : Assignment) (a P : Closed) (g : Bool)
  (s : Marked p) (path : p.PathFrom s.node)
  (τ : Preproof.Thread path.toBranch 0)

private theorem along_parent (n : Nat) :
    (p.label (along B a P g s path n).node).rule.parent (path.port n) (τ.slot (n + 1)) =
      some (τ.slot n) := by
  rw [along_node]
  exact τ.ancestor n (Nat.zero_le _)

private theorem along_not_suppressed (n : Nat)
    (h : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false) :
    suppressed (p.label (along B a P g s path n).node).rule B (τ.slot n) = false := by
  rw [along_node]
  exact h n

private theorem along_tagged (n : Nat) {c : Colour p}
    (h : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (hown : ownerAt (along B a P g s path n) (τ.slot n) = some c) :
    tagged B a P (along B a P g s path n) (path.port n) (τ.slot (n + 1)) =
      some (c, !(along B a P g s path n).old c &&
        suppressed (p.label (along B a P g s path n).node).rule (enlarge B a P) (τ.slot n)) :=
  (tagged_some_iff B a P _ _ _ c _).mpr
    ⟨τ.slot n, along_parent B a P g s path τ n, hown,
      along_not_suppressed B a P g s path τ n h, rfl⟩

theorem along_has_owner (hmark : markedAt s (τ.slot 0) = true)
    (hs : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false) :
    ∀ n, ∃ c, ownerAt (along B a P g s path n) (τ.slot n) = some c := by
  intro n
  induction n with
  | zero => exact ⟨0, start_owner _ _ hmark⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ownerAt_some_of_tagged B a P g _ _ _ _
      (τ.bounded (n + 1) (Nat.zero_le _)) (along_tagged B a P g s path τ n hs hc)

variable {B a P g s path τ}

def alongContinues (B : Assignment) (a P : Closed) (g : Bool) (s : Marked p)
    (path : p.PathFrom s.node) (n : Nat) (c : Colour p) : Prop :=
  Continues B a P (along B a P g s path n) (path.port n) (path.vertex (n + 1)) c

def alongBorn (B : Assignment) (a P : Closed) (g : Bool) (s : Marked p)
    (path : p.PathFrom s.node) (n : Nat) (c : Colour p) : Prop :=
  match n with
  | 0 => c = 0
  | i + 1 => Born B a P (along B a P g s path i) (path.port i) (path.vertex (i + 1)) c

noncomputable def threadOwner
    (hmark : markedAt s (τ.slot 0) = true)
    (hs : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (n : Nat) : Colour p :=
  Classical.choose (along_has_owner B a P g s path τ hmark hs n)

theorem threadOwner_owns
    (hmark : markedAt s (τ.slot 0) = true)
    (hs : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (n : Nat) :
    ownerAt (along B a P g s path n) (τ.slot n) = some (threadOwner (a := a) (P := P) (g := g) hmark hs n) :=
  Classical.choose_spec (along_has_owner B a P g s path τ hmark hs n)

/-- From a surviving old thread we obtain exactly the owner process used in
the convergence argument. Births and continuations are the concrete edge
predicates of the finite decorated presentation. -/
noncomputable def traceOwners
    (hmark : markedAt s (τ.slot 0) = true)
    (hs : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false) :
    TransferProgress.Owners (Colour p) (TransferProgress.Crosses a τ) g := by
  let c (n : Nat) : Colour p := threadOwner (a := a) (P := P) (g := g) hmark hs n
  have hc (n : Nat) : ownerAt (along B a P g s path n) (τ.slot n) = some (c n) :=
    threadOwner_owns hmark hs n
  let f (n : Nat) : Bool := (along B a P g s path n).old (c n)
  have hinit : c 0 = 0 := by
    have h := hc 0
    change ownerAt (start s) (τ.slot 0) = some (c 0) at h
    exact Option.some.inj (h.symm.trans (start_owner _ _ hmark))
  refine ⟨c, f, alongBorn B a P g s path, alongContinues B a P g s path,
    ⟨hinit, rfl⟩, ?_, ?_⟩
  · intro n hcase
    let frame := along B a P g s path n
    have hz : (!f n && suppressed (p.label frame.node).rule (enlarge B a P) (τ.slot n)) = false := by
      rcases hcase with hOld | hCross
      · simp [hOld]
      · have heq : suppressed (p.label frame.node).rule (enlarge B a P) (τ.slot n) = false := by
          rw [show frame.node = path.vertex n from along_node B a P g s path n]
          exact TransferProgress.enlarged_unsuppressed _ B a P (τ.slot n) (hs n) hCross
        simp [heq]
    have ht := along_tagged B a P g s path τ n hs (hc n)
    have hf : (!(along B a P g s path n).old (c n) &&
        suppressed (p.label (along B a P g s path n).node).rule (enlarge B a P) (τ.slot n)) = false := hz
    rw [hf] at ht
    have hi : inherited B a P frame (path.port n) (τ.slot (n + 1)) = some (c n) := by
      simp [inherited, frame, ht]
    have hw := ownerAt_advance_continue B a P g frame (path.port n) (path.vertex (n + 1))
      (τ.slot (n + 1)) (τ.bounded (n + 1) (Nat.zero_le _)) hi
    have hn : c (n + 1) = c n := Option.some.inj ((hc (n + 1)).symm.trans hw.1)
    refine ⟨hn, ?_, hw.2.2⟩
    change (along B a P g s path (n + 1)).old (c (n + 1)) =
      (along B a P g s path n).old (c n)
    rw [hn]
    exact hw.2.1
  · intro n hold ⟨hmain, hu⟩
    let frame := along B a P g s path n
    have hn := along_node B a P g s path n
    have hb : bornSlot B a P frame (path.port n) (τ.slot (n + 1)) = true := by
      apply (bornSlot_iff B a P _ _ _).mpr
      refine ⟨τ.slot n, c n, along_parent B a P g s path τ n, hc n,
        along_not_suppressed B a P g s path τ n hs, hold, ?_, ?_⟩
      · rw [show frame.node = path.vertex n from hn]
        exact hmain
      · rw [show frame.node = path.vertex n from hn]
        exact hu
    have hw := ownerAt_advance_birth B a P g frame (path.port n) (path.vertex (n + 1))
      (τ.slot (n + 1)) (τ.bounded (n + 1) (Nat.zero_le _)) hb
    have he := Option.some.inj ((hc (n + 1)).symm.trans hw.1)
    refine ⟨?_, ?_⟩
    · change Born B a P frame (path.port n) (path.vertex (n + 1)) (c (n + 1))
      rw [he]
      exact hw.2.2
    · change (along B a P g s path (n + 1)).old (c (n + 1)) = g
      rw [he]
      exact hw.2.1


/-- A fibre expressed at the path vertex rather than the frame projection. -/
noncomputable def marksAlong (B : Assignment) (a P : Closed) (g : Bool) (s : Marked p)
    (path : p.PathFrom s.node) (n : Nat) (c : Colour p) : Slots p (path.vertex n) :=
  fun j => ownerAt (along B a P g s path n) j.val == some c

private theorem mark_at_ownerAt {v : p.State} (frame : Partition p)
    (he : frame.node = v) (c : Colour p) :
    (⟨v, fun j => ownerAt frame j.val == some c⟩ : Marked p) = fibre frame c := by
  subst v
  apply congrArg (Marked.mk frame.node)
  funext i
  change (ownerAt frame i.val == some c) = (frame.owner i == some c)
  rw [ownerAt_of_index]

theorem marksAlong_fibre (B : Assignment) (a P : Closed) (g : Bool) (s : Marked p)
    (path : p.PathFrom s.node) (n : Nat) (c : Colour p) :
    (⟨path.vertex n, marksAlong B a P g s path n c⟩ : Marked p) =
      fibre (along B a P g s path n) c :=
  mark_at_ownerAt _ (along_node B a P g s path n) c

theorem along_marks_threadOwner
    (hmark : markedAt s (τ.slot 0) = true)
    (hs : ∀ n, suppressed (p.label (path.vertex n)).rule B (τ.slot n) = false)
    (n : Nat) :
    markedAt ⟨path.vertex n, marksAlong B a P g s path n (threadOwner (a := a) (P := P) (g := g) hmark hs n)⟩
      (τ.slot n) = true := by
  rw [marksAlong_fibre, markedAt_fibre, threadOwner_owns hmark hs]
  simp

/-- Every surviving good old thread supplies a particular concrete
continuing group and an accepting test started at its birth. -/
theorem good_supplies_accepting_group {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Marked p) (path : p.PathFrom s.node)
    (hgood : Good B s path)
    (hLeast : g = false → a.binder = some .least)
    (hSmaller : ∀ n b, (p.label (path.vertex n)).rule.unfolded = some b →
      b.size < a.size → (B b).isSome = true)
    (test : Nat → Colour p → Monitor.DPA (p.State × Nat))
    (correct : ∀ n c, alongBorn B a P g s path n c →
      CorrectTest (roleAssignment B a P (along B a P g s path n) c)
        ⟨path.vertex n, marksAlong B a P g s path n c⟩ (test n c)) :
    ∃ birth c, alongBorn B a P g s path birth c ∧
      (∀ n, birth ≤ n → alongContinues B a P g s path n c) ∧
      (test birth c).Accepts (path.suffix birth).word := by
  obtain ⟨τ, hm, hp, hs⟩ := hgood
  let owners := traceOwners (a := a) (P := P) (g := g) hm hs
  have hown : ∀ n, markedAt ⟨path.vertex n, marksAlong B a P g s path n (owners.name n)⟩
      (τ.slot n) = true := along_marks_threadOwner hm hs
  obtain ⟨birth, hb, hc, ha⟩ := TransferProgress.progressing_gives_persistent_role
    path B a P τ hp hLeast hs hSmaller owners
    (fun n => marksAlong B a P g s path n (owners.name n)) hown
    (fun n => test n (owners.name n)) (fun n hn => correct n _ hn)
  exact ⟨birth, owners.name birth, hb, hc, ha⟩

end MuMALL.TransferPartition
