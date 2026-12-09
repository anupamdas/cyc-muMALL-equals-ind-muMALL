import MuMALL.CutLocal

namespace MuMALL.CutReduction

/-- Finite macro data used for following a path. Premise numbers and boundary
ports keep their multiplicities even when labels coincide. -/
inductive RuleTree : Type where
  | hole (port : Nat)
  | step (label : RuleInstance) (children : List RuleTree)

/-- A path through a finite macro following the given rule and premise streams. -/
inductive RuleTree.Route (label : Nat → RuleInstance) (port : Nat → Nat) :
    RuleTree → Nat → Nat → Nat → Prop where
  | hole (time boundary : Nat) : Route label port (.hole boundary) time time boundary
  | step {root : RuleInstance} {children : List RuleTree} {child : RuleTree}
      {start finish boundary : Nat}
      (same : label start = root) (chooseChild : children[port start]? = some child)
      (below : Route label port child (start + 1) finish boundary) :
      Route label port (.step root children) start finish boundary

namespace Fragment

variable {boundary : List Sequent} {Γ : Sequent}

noncomputable def ruleTree (p : Fragment boundary Γ) : RuleTree :=
  Fragment.rec (motive := fun _ _ => RuleTree) (fun k => .hole k.val)
    (fun rule _ _ below => .step ⟨_, _, rule⟩ (List.ofFn below)) p

noncomputable def Frame.ruleTree (view : Frame boundary) : RuleTree :=
  .step view.label (List.ofFn (fun k => (view.child k).ruleTree))

theorem Frame.ruleTree_child (view : Frame boundary) (k : Fin view.premises.length) :
    (List.ofFn (fun port => (view.child port).ruleTree))[k.val]? = some (view.child k).ruleTree := by
  simp

theorem ruleTree_of_head (p : Fragment boundary Γ) {q : Frame boundary}
    (h : p.head = some q) : p.ruleTree = q.ruleTree := by
  cases p with
  | hole => simp [head] at h
  | step => cases h; rfl

theorem ruleTree_of_hole (p : Fragment boundary Γ) {k : Fin boundary.length}
    (h : p.holePort = some k) : p.ruleTree = .hole k.val := by
  cases p with
  | hole => cases h; rfl
  | step => simp [holePort] at h

@[simp] theorem ruleTree_transport (p : Fragment boundary Γ) {Δ : Sequent}
    (same : Γ = Δ) : (transport same p).ruleTree = p.ruleTree := by
  cases same
  rfl

end Fragment

namespace ExpansionState

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}

theorem child_ruleTree_of_inside (s q : ExpansionState t cuts allowed) {k : Nat}
    (next : s.advance k = some q) (inside : s.exitPort k = none) :
    ∃ hp : k < s.frame.premises.length,
      (s.frame.child ⟨k, hp⟩).ruleTree = q.frame.ruleTree := by
  have hp := advance_port_bound s q next
  refine ⟨hp, ?_⟩
  unfold advance at next
  rw [dif_pos hp] at next
  dsimp only at next
  split at next
  · rename_i h
    cases next
    exact Fragment.ruleTree_of_head _ h
  · rename_i h
    have present := (s.frame.child ⟨k, hp⟩).holePort_isSome h
    unfold exitPort at inside
    rw [dif_pos hp] at inside
    have hn := Option.map_eq_none'.mp inside
    simp [hn] at present

theorem child_ruleTree_of_exit (s q : ExpansionState t cuts allowed) {k : Nat}
    (next : s.advance k = some q) {p : Fin s.source.label.premises.length}
    (across : s.exitPort k = some p) :
    ∃ hp : k < s.frame.premises.length,
      (s.frame.child ⟨k, hp⟩).ruleTree = .hole p.val := by
  have hp := advance_port_bound s q next
  refine ⟨hp, ?_⟩
  unfold exitPort at across
  rw [dif_pos hp] at across
  obtain ⟨i, hi, same⟩ := Option.map_eq_some'.mp across
  have eq : i.val = p.val := congrArg Fin.val same
  rw [Fragment.ruleTree_of_hole _ hi, eq]

end ExpansionState

namespace ExpansionBranch

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}
variable (b : (ExpansionState.machine t cuts allowed).tree.Branch)

theorem state_label (n : Nat) : (state b n).frame.label = b.label n :=
  (ExpansionState.machine t cuts allowed).alongBranch_label b n

theorem route_until {n e : Nat} (ordered : n ≤ e)
    (stays : ∀ j, n ≤ j → j < e → ¬ crossing b j)
    {p : Nat} (last : (outPort b e).map Fin.val = some p) :
    RuleTree.Route b.label b.port (state b n).frame.ruleTree n (e + 1) p := by
  obtain ⟨distance, same⟩ := Nat.exists_eq_add_of_le ordered
  subst e
  induction distance generalizing n with
  | zero =>
    simp only [Nat.add_zero] at last ⊢
    obtain ⟨p', present, same⟩ := Option.map_eq_some'.mp last
    obtain ⟨hp, child⟩ := ExpansionState.child_ruleTree_of_exit _ _
      (state_advance b n) present
    apply RuleTree.Route.step (state_label b n).symm _ (RuleTree.Route.hole _ _)
    simpa only [← same, ← child] using Fragment.Frame.ruleTree_child _ ⟨b.port n, hp⟩
  | succ distance ih =>
    have first : ¬ crossing b n := stays n (Nat.le_refl _) (by omega)
    obtain ⟨hp, child⟩ := ExpansionState.child_ruleTree_of_inside _ _
      (state_advance b n) (noCrossing b n first)
    have shift : n + (distance + 1) = n + 1 + distance := by omega
    have stepBound := Fragment.Frame.ruleTree_child (state b n).frame ⟨b.port n, hp⟩
    rw [child] at stepBound
    apply RuleTree.Route.step (state_label b n).symm stepBound
    rw [shift] at last ⊢
    exact ih (by omega) (fun j hn hj => stays j (by omega) (by omega)) last

theorem entry_ruleTree (n : Nat) :
    (state b (time b n)).frame.ruleTree =
      ((state b (time b n)).source.fragment allowed).ruleTree := by
  let s := state b (time b n)
  have e := entry_isStart b n
  change s = ExpansionState.start s.source at e
  have equal := congrArg (fun u : ExpansionState t cuts allowed => u.frame.ruleTree) e
  exact equal.trans (Fragment.ruleTree_of_head _ (Option.some_get _).symm).symm

/-- The actual intervals of any infinite expanded branch follow the appropriate
finite macro all the way to its recorded boundary port. -/
theorem route (n : Nat) :
    RuleTree.Route b.label b.port
      ((state b (time b n)).source.fragment allowed).ruleTree
      (time b n) (time b (n + 1)) ((original b).port n) := by
  rw [← entry_ruleTree]
  exact route_until b (firstExit_spec b (time b n)).1
    (firstExit_spec b (time b n)).2.2
    (congrArg (Option.map Fin.val) (sourcePort_spec b n))

end ExpansionBranch

end MuMALL.CutReduction
