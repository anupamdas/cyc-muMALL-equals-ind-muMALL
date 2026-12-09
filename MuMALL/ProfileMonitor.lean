import MuMALL.Profile

/-! Concrete nondeterministic Büchi recognition of the profile language. -/

namespace MuMALL.Profile

/-- A slot includes the subtree state in whose conclusion it occurs. -/
structure MonitorSlot (p : Presentation) where
  node : p.State
  index : Fin (p.label node).conclusion.length

def MonitorSlot.formula {p : Presentation} (q : MonitorSlot p) : Closed :=
  (p.label q.node).conclusion[q.index.val]

theorem MonitorSlot.formula_lookup {p : Presentation} (q : MonitorSlot p) :
    (p.label q.node).conclusion[q.index.val]? = some q.formula :=
  List.getElem?_eq_getElem q.index.isLt

def MonitorSlot.event {p : Presentation} (q : MonitorSlot p) : Trace.Event :=
  (p.label q.node).rule.traceEvent q.index.val

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  have hi := List.getElem_mem h
  simpa using hi

def monitorSlots (p : Presentation) : Monitor.FiniteStates where
  State := MonitorSlot p
  states := p.states.flatMap (fun v =>
    (List.finRange (p.label v).conclusion.length).map (MonitorSlot.mk v))
  exhaustive q := List.mem_flatMap.mpr ⟨q.node, p.exhaustive _, List.mem_map.mpr
    ⟨q.index, mem_finRange _, by cases q; rfl⟩⟩

def monitorFormulas (p : Presentation) :
    {fs : List Closed // ∀ q : MonitorSlot p, q.formula ∈ fs} :=
  ⟨(monitorSlots p).states.map MonitorSlot.formula,
    fun q => List.mem_map.mpr ⟨q, (monitorSlots p).exhaustive q, rfl⟩⟩

def monitorWitnesses (p : Presentation) : Monitor.FiniteStates where
  State := {f : Closed // f ∈ (monitorFormulas p).val}
  states := (monitorFormulas p).val.attach
  exhaustive := List.mem_attach _

/-- A letter identifies the current rule and its chosen premise. The monitor
follows the unique parent relation backwards from the selected next slot,
and forbids precisely those edges removed by the assignment. -/
def threadTest {p : Presentation} (a : Assignment) (s : Marked p) :
    Monitor.ThreadTest (p.State × Nat) where
  slots := monitorSlots p
  witnesses := monitorWitnesses p
  initial q := q.node = s.node ∧ markedAt s q.index.val = true
  follows q letter q' :=
    q.node = letter.1 ∧
    p.step letter.1 letter.2 = some q'.node ∧
    (p.label letter.1).rule.parent letter.2 q'.index.val = some q.index.val ∧
    suppressed (p.label letter.1).rule a q.index.val = false
  permits witness q _ _ := q.event.IsUnfold → witness.val.size ≤ q.formula.size
  hits witness q _ _ := witness.val.binder = some .greatest ∧
    q.event.IsUnfold ∧ q.formula = witness.val

variable {p : Presentation} {s : Marked p} {path : p.PathFrom s.node}

private theorem formula_agrees {τ : Preproof.Thread path.toBranch 0} {n : Nat}
    (q : MonitorSlot p) (hn : q.node = path.vertex n) (hi : q.index.val = τ.slot n) :
    q.formula = τ.asRun.formula n := by
  have hq₀ := q.formula_lookup
  have hq₁ := congrArg (fun v => (p.label v).conclusion[q.index.val]?) hn
  have hq : (p.label (path.vertex n)).conclusion[τ.slot n]? = some q.formula := by
    have h := hq₁.symm.trans hq₀
    rwa [← hi]
  have hτ : τ.atFormula (0 + n) = some (τ.asRun.formula n) :=
    τ.atFormula_eq _ (by omega)
  change (p.label (path.vertex (0 + n))).conclusion[τ.slot (0 + n)]? =
    some (τ.asRun.formula n) at hτ
  rw [Nat.zero_add] at hτ
  exact Option.some.inj (hq.symm.trans hτ)

private theorem event_agrees {τ : Preproof.Thread path.toBranch 0} {n : Nat}
    (q : MonitorSlot p) (hn : q.node = path.vertex n) (hi : q.index.val = τ.slot n) :
    q.event = τ.asRun.event n := by
  change (p.label q.node).rule.traceEvent q.index.val =
    (p.label (path.vertex (0 + n))).rule.traceEvent (τ.slot (0 + n))
  calc
    _ = (p.label (path.vertex n)).rule.traceEvent q.index.val :=
      congrArg (fun v => (p.label v).rule.traceEvent q.index.val) hn
    _ = (p.label (path.vertex n)).rule.traceEvent (τ.slot n) :=
      congrArg (fun i => (p.label (path.vertex n)).rule.traceEvent i) hi
    _ = _ :=
      (congrArg (fun j => (p.label (path.vertex j)).rule.traceEvent (τ.slot j))
        (Nat.zero_add n)).symm

/-- This is an iff for each legal word, including words on cutful trees and
words whose assigned mask is arbitrary. -/
theorem threadTest_accepts_iff_good (a : Assignment) (path : p.PathFrom s.node) :
    (threadTest a s).Accepts path.word ↔ Good a s path := by
  constructor
  · rintro ⟨r, ⟨hinit, hstep⟩, witness, ⟨cutoff, hcut⟩, hhit⟩
    have step (n : Nat) : (r n).node = path.vertex n ∧
        p.step (path.vertex n) (path.port n) = some (r (n + 1)).node ∧
        (p.label (path.vertex n)).rule.parent (path.port n) (r (n + 1)).index.val =
          some (r n).index.val ∧
        suppressed (p.label (path.vertex n)).rule a (r n).index.val = false := hstep n
    let τ : Preproof.Thread path.toBranch 0 :=
      ⟨fun n => (r n).index.val, by
        intro n _
        have hr := (r n).index.isLt
        have he := congrArg (fun v => (p.label v).conclusion.length) (step n).1
        change (r n).index.val < (p.label (path.vertex n)).conclusion.length
        change (p.label (r n).node).conclusion.length =
          (p.label (path.vertex n)).conclusion.length at he
        exact he ▸ hr, fun n _ => (step n).2.2.1⟩
    have hF (n : Nat) : (r n).formula = τ.asRun.formula n :=
      formula_agrees (r n) (step n).1 rfl
    have hE (n : Nat) : (r n).event = τ.asRun.event n :=
      event_agrees (r n) (step n).1 rfl
    have hw : witness.val.binder = some .greatest := by
      obtain ⟨n, _, hn⟩ := hhit 0
      exact hn.1
    refine ⟨τ, hinit.2, (τ.progressing_iff_sizeTest
      (p.atState s.node).unfold_regular).mpr ?_, fun n => (step n).2.2.2⟩
    refine ⟨witness.val, hw, ?_, cutoff, ?_⟩
    · intro n
      obtain ⟨j, hj, hv⟩ := hhit n
      change witness.val.binder = some .greatest ∧
        (r j).event.IsUnfold ∧ (r j).formula = witness.val at hv
      rw [hE j, hF j] at hv
      exact ⟨j, hj, hv.2⟩
    · intro n hn hu
      have hv := hcut n hn
      change (r n).event.IsUnfold → witness.val.size ≤ (r n).formula.size at hv
      rw [hE n, hF n] at hv
      exact hv hu
  · rintro ⟨τ, hinit, hprogress, hsuppress⟩
    let r (n : Nat) : MonitorSlot p :=
      ⟨path.vertex n, ⟨τ.slot n, τ.bounded n (Nat.zero_le _)⟩⟩
    have hF (n : Nat) : (r n).formula = τ.asRun.formula n :=
      formula_agrees (r n) rfl rfl
    have hE (n : Nat) : (r n).event = τ.asRun.event n :=
      event_agrees (r n) rfl rfl
    obtain ⟨g, hgreat, hrec, cutoff, hcut⟩ :=
      (τ.progressing_iff_sizeTest (p.atState s.node).unfold_regular).mp hprogress
    obtain ⟨j, _, _, hj⟩ := hrec 0
    have hgmem : g ∈ (monitorFormulas p).val := by
      rw [← hj, ← hF j]
      exact (monitorFormulas p).property (r j)
    let witness : (monitorWitnesses p).State := ⟨g, hgmem⟩
    refine ⟨r, ⟨⟨path.starts, hinit⟩, ?_⟩, witness, ⟨cutoff, ?_⟩, ?_⟩
    · intro n
      exact ⟨rfl, path.follows n, τ.ancestor n (Nat.zero_le _), hsuppress n⟩
    · intro n hn hu
      change (r n).event.IsUnfold at hu
      change g.size ≤ (r n).formula.size
      rw [hE n] at hu
      rw [hF n]
      exact hcut n hn hu
    · intro n
      obtain ⟨j, hj, hu, hg⟩ := hrec n
      refine ⟨j, hj, ?_⟩
      change g.binder = some .greatest ∧ (r j).event.IsUnfold ∧ (r j).formula = g
      rw [hE j, hF j]
      exact ⟨hgreat, hu, hg⟩

/-- The concrete masked profile language is Büchi-recognizable. -/
theorem exists_nba (a : Assignment) (s : Marked p) :
    ∃ nba : Monitor.NBA.{0,0} (p.State × Nat), ∀ path : p.PathFrom s.node,
      nba.Accepts path.word ↔ Good a s path := by
  refine ⟨(threadTest a s).toNBA, fun path => ?_⟩
  exact ((threadTest a s).accepts_toNBA path.word).trans (threadTest_accepts_iff_good a path)

end MuMALL.Profile

namespace MuMALL.Rule

/-- The event test sees exactly a principal unfolding, with the unfolded
formula read from the same rule instance. -/
theorem traceEvent_isUnfold {Γ ps} (r : Rule Γ ps) (i : Nat) :
    (r.traceEvent i).IsUnfold ↔ r.principal = some i ∧ ∃ b, r.unfolded = some b := by
  by_cases h : r.principal = some i
  · cases r <;> simp [traceEvent, h, Trace.Event.IsUnfold, unfolded]
  · simp [traceEvent, h, Trace.Event.IsUnfold]

end MuMALL.Rule

namespace MuMALL.Profile

/-- All formulas actually unfolded by the presentation are blocked. -/
def AllBlocked (p : Presentation) (a : Assignment) : Prop :=
  ∀ s b, (p.label s).rule.unfolded = some b → (a b).isSome = true

theorem not_good_of_all_blocked {p : Presentation} {a : Assignment} {s : Marked p}
    (h : AllBlocked p a) (path : p.PathFrom s.node) : ¬ Good a s path := by
  rintro ⟨τ, _, hprogress, hsurvive⟩
  have hp := (τ.progressing_iff_asRun.mp hprogress).1
  obtain ⟨n, _, hu⟩ := τ.asRun.infinitely_unfolding_of_infinitely_principal hp 0
  have he : τ.asRun.event n =
      (p.label (path.vertex n)).rule.traceEvent (τ.slot n) := by
    change (p.label (path.vertex (0 + n))).rule.traceEvent (τ.slot (0 + n)) = _
    exact congrArg (fun k => (p.label (path.vertex k)).rule.traceEvent (τ.slot k)) (Nat.zero_add n)
  rw [he] at hu
  obtain ⟨hprincipal, b, hb⟩ := ((p.label (path.vertex n)).rule.traceEvent_isUnfold _).mp hu
  have hblocked := h (path.vertex n) b hb
  have hs := hsurvive n
  simp [suppressed, hprincipal, hb, hblocked] at hs

theorem all_blocked_monitor_rejects {p : Presentation} {a : Assignment}
    (h : AllBlocked p a) (s : Marked p) :
    CorrectTest a s (Monitor.DPA.constant (p.State × Nat) false) := by
  intro path
  constructor
  · intro ha
    have hf := (Monitor.DPA.accepts_constant false path.word).mp ha
    cases hf
  · intro hg
    exact False.elim (not_good_of_all_blocked h path hg)

end MuMALL.Profile

namespace MuMALL.Presentation.PathFrom

private def branchVertex {p : Presentation} {s : p.State}
    (b : (p.atState s).unfold.Branch) (n : Nat) : p.State :=
  (p.walk s (Preproof.address b.port n)).getD s

private theorem walk_branchVertex {p : Presentation} {s : p.State}
    (b : (p.atState s).unfold.Branch) (n : Nat) :
    p.walk s (Preproof.address b.port n) = some (branchVertex b n) := by
  have h := b.follows n
  change ((p.atState s).walk s (Preproof.address b.port n)).map p.label =
    some (b.label n) at h
  rw [p.atState_walk] at h
  unfold branchVertex
  cases he : p.walk s (Preproof.address b.port n) with
  | none => simp [he] at h
  | some q => rfl

/-- Recover the presentation states uniquely visited by a branch of its
unfolding. Legal premise choices are the same in both descriptions. -/
def ofBranch {p : Presentation} {s : p.State}
    (b : (p.atState s).unfold.Branch) : p.PathFrom s where
  vertex := branchVertex b
  port := b.port
  starts := rfl
  follows n := by
    have hn := walk_branchVertex b n
    have hs := walk_branchVertex b (n + 1)
    change p.walk s (Preproof.address b.port n ++ [b.port n]) = _ at hs
    rw [p.walk_append, hn] at hs
    simpa [walk] using hs

private theorem label_branchVertex {p : Presentation} {s : p.State}
    (b : (p.atState s).unfold.Branch) (n : Nat) :
    p.label (branchVertex b n) = b.label n := by
  have h := b.follows n
  change ((p.atState s).walk s (Preproof.address b.port n)).map p.label =
    some (b.label n) at h
  rw [p.atState_walk, walk_branchVertex] at h
  exact Option.some.inj h

theorem toBranch_ofBranch {p : Presentation} {s : p.State}
    (b : (p.atState s).unfold.Branch) : (ofBranch b).toBranch = b := by
  cases b with
  | mk port label follows =>
    have he : (fun n => p.label (branchVertex
        (Preproof.Branch.mk (t := (p.atState s).unfold) port label follows) n)) = label :=
      funext (label_branchVertex _)
    change Preproof.Branch.mk port _ _ = Preproof.Branch.mk port label follows
    congr

end MuMALL.Presentation.PathFrom

namespace MuMALL.Presentation

/-- Progressiveness of an unfolding can be tested on the legal premise paths
of the finite presentation. -/
theorem progressing_iff_paths {p : Presentation} {s : p.State} :
    (p.atState s).unfold.Progressing ↔
      ∀ path : p.PathFrom s, ∃ k, ∃ τ : Preproof.Thread path.toBranch k, τ.Progressing := by
  constructor
  · exact fun h path => h path.toBranch
  · intro h b
    have he := h (PathFrom.ofBranch b)
    rwa [PathFrom.toBranch_ofBranch] at he

theorem cutfree_progressing_iff_root_paths {p : Presentation} {s : p.State}
    (hc : (p.atState s).unfold.CutFree) :
    (p.atState s).unfold.Progressing ↔
      ∀ path : p.PathFrom s, ∃ τ : Preproof.Thread path.toBranch 0, τ.Progressing := by
  constructor
  · exact fun h path => hc.progressing_at_root h path.toBranch
  · intro h
    apply progressing_iff_paths.mpr
    intro path
    obtain ⟨τ, hp⟩ := h path
    exact ⟨0, τ, hp⟩

end MuMALL.Presentation
