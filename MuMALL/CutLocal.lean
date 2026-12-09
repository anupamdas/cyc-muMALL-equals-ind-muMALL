import MuMALL.CutBranches

namespace MuMALL.CutReduction

namespace ExpansionState

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}

def directFrame (s : Source t)
    (q : {q : Rule (resource cuts :: s.label.conclusion)
      (s.label.premises.map (resource cuts :: ·)) // q.isCut = false}) :
    Fragment.Frame (s.label.premises.map (resource cuts :: ·)) :=
  ⟨_, _, q.val, q.property, fun p => .hole p⟩

theorem start_frame_of_direct (s : Source t)
    (q : {q : Rule (resource cuts :: s.label.conclusion)
      (s.label.premises.map (resource cuts :: ·)) // q.isCut = false})
    (direct : directRule (resource cuts) s.label.rule = some q) :
    (start (allowed := allowed) s).frame = directFrame s q := by
  have eq := expandRule_of_direct cuts s.label.rule (s.covers allowed) q direct
  have hh : (s.fragment allowed).head = some (directFrame s q) :=
    congrArg Fragment.head eq
  have own : (s.fragment allowed).head = some (start (allowed := allowed) s).frame :=
    (Option.some_get _).symm
  exact Option.some.inj (own.symm.trans hh)

theorem advance_port_bound (s q : ExpansionState t cuts allowed) {port : Nat}
    (moves : s.advance port = some q) : port < s.frame.premises.length := by
  by_cases ok : port < s.frame.premises.length
  · exact ok
  · simp [advance, ok] at moves

theorem exitPort_of_direct (s : ExpansionState t cuts allowed)
    (q : {q : Rule (resource cuts :: s.source.label.conclusion)
      (s.source.label.premises.map (resource cuts :: ·)) // q.isCut = false})
    (frame : s.frame = directFrame s.source q) {port : Nat}
    (ok : port < s.frame.premises.length) :
    (s.exitPort port).map Fin.val = some port := by
  unfold exitPort
  rw [dif_pos ok]
  have (f : Fragment.Frame (s.source.label.premises.map (resource cuts :: ·)))
      (bound : port < f.premises.length) (equal : f = directFrame s.source q) :
      (f.child ⟨port, bound⟩).holePort.map Fin.val = some port := by
    subst f
    rfl
  have proof := this s.frame ok frame
  change Option.map Fin.val (Option.map _ _) = _
  rw [Option.map_map]
  exact proof

theorem frame_heq {s s' : ExpansionState t cuts allowed} (same : s = s') :
    HEq s.frame s'.frame := by cases same; rfl

end ExpansionState

namespace ExpansionBranch

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}
variable (b : (ExpansionState.machine t cuts allowed).tree.Branch)

private theorem entry_frame_of_direct (n : Nat)
    (q : {q : Rule (resource cuts :: ((original b).label n).conclusion)
      (((original b).label n).premises.map (resource cuts :: ·)) // q.isCut = false})
    (direct : directRule (resource cuts) ((original b).label n).rule = some q) :
    (state b (time b n)).frame = ExpansionState.directFrame (state b (time b n)).source q := by
  let s := state b (time b n)
  have e := entry_isStart b n
  change s = ExpansionState.start s.source at e
  change s.frame = ExpansionState.directFrame s.source q
  have h := ExpansionState.start_frame_of_direct (allowed := allowed) s.source q direct
  have ef : HEq s.frame (ExpansionState.start (allowed := allowed) s.source).frame :=
    ExpansionState.frame_heq (s := s) (s' := ExpansionState.start s.source) e
  have same : s.frame = (ExpansionState.start (allowed := allowed) s.source).frame :=
    eq_of_heq ef
  exact same.trans h

private theorem time_of_direct (n : Nat)
    (q : {q : Rule (resource cuts :: ((original b).label n).conclusion)
      (((original b).label n).premises.map (resource cuts :: ·)) // q.isCut = false})
    (direct : directRule (resource cuts) ((original b).label n).rule = some q) :
    time b (n + 1) = time b n + 1 ∧ (original b).port n = b.port (time b n) := by
  let i := time b n
  let s := state b i
  have frame := entry_frame_of_direct b n q direct
  have ok := ExpansionState.advance_port_bound _ _ (state_advance b i)
  have out := ExpansionState.exitPort_of_direct _ _ frame ok
  change (outPort b i).map Fin.val = some (b.port i) at out
  have exits : crossing b i := by
    obtain ⟨p, hp, _⟩ := Option.map_eq_some'.mp out
    exact ⟨p, hp⟩
  have first : firstExit b i = i := by
    have specs := firstExit_spec b i
    by_cases more : i < firstExit b i
    · exact False.elim (specs.2.2 i (Nat.le_refl _) more exits)
    · omega
  constructor
  · change firstExit b i + 1 = i + 1
    rw [first]
  · have h := congrArg (Option.map Fin.val) (sourcePort_spec b n)
    change (outPort b (firstExit b i)).map Fin.val = some ((original b).port n) at h
    have hf : (outPort b (firstExit b i)).map Fin.val = (outPort b i).map Fin.val :=
      congrArg (fun m => (outPort b m).map Fin.val) first
    exact Option.some.inj (h.symm.trans (hf.trans out))

private theorem label_of_direct (n : Nat)
    (q : {q : Rule (resource cuts :: ((original b).label n).conclusion)
      (((original b).label n).premises.map (resource cuts :: ·)) // q.isCut = false})
    (direct : directRule (resource cuts) ((original b).label n).rule = some q) :
    b.label (time b n) = (ExpansionState.directFrame (state b (time b n)).source q).label := by
  rw [← (ExpansionState.machine t cuts allowed).alongBranch_label b]
  change (state b (time b n)).frame.label = _
  rw [entry_frame_of_direct b n q direct]

/-- Local trace transport for all rules whose macro has one rule instance.
The resource is a side formula, and both endpoints are shifted by one slot. -/
noncomputable def localThread_of_direct {k : Nat}
    (τ : Preproof.Thread (original b) k) {n : Nat} (hk : k ≤ n)
    (q : {q : Rule (resource cuts :: ((original b).label n).conclusion)
      (((original b).label n).premises.map (resource cuts :: ·)) // q.isCut = false})
    (direct : directRule (resource cuts) ((original b).label n).rule = some q) :
    LocalThread b k τ n := by
  obtain ⟨timeEq, portEq⟩ := time_of_direct b n q direct
  have labelEq := label_of_direct b n q direct
  let slot := fun m =>
    if m = time b n then τ.slot n + 1 else τ.slot (n + 1) + 1
  refine ⟨slot, by simp [slot], ?_, ?_, ?_, ?_, ?_⟩
  · have diff := Nat.ne_of_gt (time_step b n)
    simp [slot, diff]
  · intro m left right
    have eq : m = time b n := by omega
    subst m
    rw [entry_conclusion]
    simp only [List.length_cons, slot, if_true, Nat.add_lt_add_iff_right]
    exact τ.bounded n hk
  · intro m left right
    have eq : m = time b n := by omega
    subst m
    have notSelf : time b n + 1 ≠ time b n := by omega
    simp only [slot, notSelf, if_false, if_true]
    rw [← portEq, labelEq]
    change q.val.parent ((original b).port n) (τ.slot (n + 1) + 1) = some (τ.slot n + 1)
    rw [direct_parent _ _ _ direct, τ.ancestor n hk]
    rfl
  · intro m left right
    have eq : m = time b n := by omega
    subst m
    left
    rw [entry_conclusion]
    simp only [slot, if_true]
    rfl
  · intro active
    refine ⟨time b n, Nat.le_refl _, time_step b n, ?_⟩
    simp only [slot, if_true]
    rw [labelEq]
    change q.val.principal = some (τ.slot n + 1)
    rw [direct_principal _ _ _ direct, show ((original b).label n).rule.principal =
      some (τ.slot n) from active]
    rfl

end ExpansionBranch

/-- The genuine two-premise rules whose replacement needs duplication of the
resource. Additive conjunction carries it as context in both premises. -/
def usesBinaryMacro (r : Rule Γ premises) : Bool :=
  match r with
  | .tensor .. | .cut .. => true
  | _ => false

theorem binary_or_noPremises_of_no_direct (Q : Closed) (r : Rule Γ premises)
    (notDirect : directRule Q r = none) :
    usesBinaryMacro r = true ∨ premises = [] := by
  cases r <;> simp [directRule, usesBinaryMacro] at notDirect ⊢

namespace ExpansionBranch

/-- The finite macro checks used to prove progressiveness. Direct
rules are checked by `localThread_of_direct`; nullary rules have no branch. -/
def BinaryMacroTransport (t : Preproof) (cuts : List Closed)
    (allowed : Source.CutList t cuts) : Prop :=
  ∀ (b : (ExpansionState.machine t cuts allowed).tree.Branch)
    (k : Nat) (τ : Preproof.Thread (original b) k) (n : Nat), k ≤ n →
    usesBinaryMacro ((original b).label n).rule = true →
    Nonempty (LocalThread b k τ n)

/-- Progressiveness of the expanded tree follows from the local tensor and cut macro checks
alone. The direct-rule cases and exclusion of nullary branches are checked. -/
theorem progressing_of_binary_local {t : Preproof} {cuts : List Closed}
    {allowed : Source.CutList t cuts} (given : t.Progressing)
    (localCheck : BinaryMacroTransport t cuts allowed) :
    (ExpansionState.machine t cuts allowed).tree.Progressing := by
  apply progressing_of_local given
  intro b k τ n hk
  cases direct : directRule (resource cuts) ((original b).label n).rule with
  | some q =>
    exact ⟨localThread_of_direct b τ hk q direct⟩
  | none =>
    rcases binary_or_noPremises_of_no_direct _ _ direct with binary | empty
    · exact localCheck b k τ n hk binary
    · have next := (original b).premise n
      simp [empty] at next

end ExpansionBranch

end MuMALL.CutReduction
