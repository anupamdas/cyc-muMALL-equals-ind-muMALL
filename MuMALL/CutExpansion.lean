import MuMALL.CutFragment

namespace MuMALL.CutReduction

/-- Deterministic choice of a rule, followed by a premise port. This is only an
auxiliary way of constructing a tree. The correctness criterion on the
resulting tree is still the address-based one. -/
structure Machine (State : Type) where
  initial : State
  label : State → RuleInstance
  transition : State → Nat → Option State
  compatible : ∀ s k,
    (transition s k).map (fun q => (label q).conclusion) = (label s).premises[k]?

namespace Machine

variable {State : Type}

def run (M : Machine State) (u : List Nat) : Option State :=
  u.foldl (fun current k => current.bind (fun s => M.transition s k)) (some M.initial)

theorem run_snoc (M : Machine State) (u : List Nat) (k : Nat) :
    M.run (u ++ [k]) = (M.run u).bind (fun s => M.transition s k) := by
  simp [run, List.foldl_append]

theorem run_subtree (M : Machine State) {u v : List Nat} (h : M.run u = M.run v) :
    ∀ w, M.run (u ++ w) = M.run (v ++ w) := by
  intro w
  simp only [run, List.foldl_append] at h ⊢
  rw [h]

def tree (M : Machine State) : Preproof where
  node u := (M.run u).map M.label
  root := M.label M.initial
  atRoot := rfl
  children := by
    intro u k
    change ((M.run (u ++ [k])).map M.label).map RuleInstance.conclusion =
      ((M.run u).map M.label).bind (fun r => r.premises[k]?)
    rw [run_snoc]
    cases h : M.run u with
    | none => rfl
    | some s =>
      simpa only [Option.bind_some, Option.map_some, Option.map_map, Function.comp_def]
        using M.compatible s k

theorem tree_cutFree (M : Machine State) (h : ∀ s, (M.label s).rule.isCut = false) :
    M.tree.CutFree := by
  intro u r hr
  change (M.run u).map M.label = some r at hr
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some'.mp hr
  exact h s

/-- A finite number of reachable machine states suffices for regularity. -/
theorem tree_regular (M : Machine State) (states : List State)
    (complete : ∀ u s, M.run u = some s → s ∈ states) :
    M.tree.Regular := by
  classical
  let representative : State → Option (List Nat) := fun s =>
    if h : ∃ u, M.run u = some s then some (Classical.choose h) else none
  refine ⟨states.filterMap representative, ?_⟩
  intro u r hu
  change (M.run u).map M.label = some r at hu
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some'.mp hu
  have reachable : ∃ v, M.run v = some s := ⟨u, hs⟩
  refine ⟨Classical.choose reachable, ?_, ?_, ?_⟩
  · exact List.mem_filterMap.mpr ⟨s, complete u s hs, by simp [representative, reachable]⟩
  · change (M.run (Classical.choose reachable)).map M.label = some (M.label s)
    rw [Classical.choose_spec reachable]
    rfl
  · funext w
    change (M.run (u ++ w)).map M.label =
      (M.run (Classical.choose reachable ++ w)).map M.label
    rw [M.run_subtree (hs.trans (Classical.choose_spec reachable).symm) w]

end Machine

/-- An actual rooted subproof, with the witness address kept only in a proposition.
Equal subproofs therefore give equal data regardless of their occurrence address. -/
structure Source (t : Preproof) where
  label : RuleInstance
  labelAt : List Nat → Option RuleInstance
  occurs : ∃ u, t.node u = some label ∧ t.subtree u = labelAt

namespace Source

variable {t : Preproof}

def ofAddress (t : Preproof) (u : List Nat) : Option (Source t) :=
  match hu : t.node u with
  | none => none
  | some r => some ⟨r, t.subtree u, ⟨u, hu, rfl⟩⟩

def initial (t : Preproof) : Source t :=
  ⟨t.root, t.subtree [], ⟨[], t.atRoot, rfl⟩⟩

theorem presentChild (s : Source t) (port : Fin s.label.premises.length) :
    ∃ r, s.labelAt [port.val] = some r ∧ r.conclusion = s.label.premises.get port := by
  obtain ⟨u, hu, eq⟩ := s.occurs
  have h := t.children u port.val
  have eq' : t.node (u ++ [port.val]) = s.labelAt [port.val] := congrFun eq _
  rw [hu, eq'] at h
  change (s.labelAt [port.val]).map RuleInstance.conclusion = s.label.premises[port.val]? at h
  rw [List.getElem?_eq_getElem port.isLt] at h
  exact Option.map_eq_some'.mp h

noncomputable def next (s : Source t) (port : Fin s.label.premises.length) : Source t where
  label := Classical.choose (s.presentChild port)
  labelAt := fun v => s.labelAt (port.val :: v)
  occurs := by
    obtain ⟨u, hu, eq⟩ := s.occurs
    refine ⟨u ++ [port.val], ?_, ?_⟩
    · rw [show t.node (u ++ [port.val]) = s.labelAt [port.val] from congrFun eq _]
      exact (Classical.choose_spec (s.presentChild port)).1
    · funext v
      simpa only [Preproof.subtree, List.append_assoc, List.singleton_append]
        using congrFun eq (port.val :: v)

theorem next_conclusion (s : Source t) (port : Fin s.label.premises.length) :
    (s.next port).label.conclusion = s.label.premises.get port :=
  (Classical.choose_spec (s.presentChild port)).2

theorem finite (t : Preproof) (regular : t.Regular) :
    ∃ choices : List (Source t), ∀ s, s ∈ choices := by
  obtain ⟨samples, cover⟩ := regular
  refine ⟨samples.filterMap (ofAddress t), ?_⟩
  rintro ⟨r, labels, u, hu, eq⟩
  obtain ⟨v, hv, hvroot, eq'⟩ := cover u r hu
  subst labels
  refine List.mem_filterMap.mpr ⟨v, hv, ?_⟩
  simp only [eq']
  unfold ofAddress
  split
  · rename_i h
    rw [hvroot] at h
    contradiction
  · rename_i r' h
    have same : r' = r := Option.some.inj (h.symm.trans hvroot)
    subst r'
    rfl

/-- Coverage condition for the finite list of cut formulas. -/
def CutList (t : Preproof) (cuts : List Closed) : Prop :=
  ∀ u r, t.node u = some r → ∀ A, cutFormula r.rule = some A → A ∈ cuts

variable {cuts : List Closed}

theorem covers (s : Source t) (allowed : CutList t cuts) :
    ∀ A, cutFormula s.label.rule = some A → A ∈ cuts := by
  obtain ⟨u, hu, _⟩ := s.occurs
  exact allowed u s.label hu

def fragment (s : Source t) (allowed : CutList t cuts) :
    Fragment (s.label.premises.map (resource cuts :: ·))
      (resource cuts :: s.label.conclusion) :=
  expandRule cuts s.label.rule (s.covers allowed)

theorem fragment_rooted (s : Source t) (allowed : CutList t cuts) :
    (s.fragment allowed).head ≠ none :=
  expandRule_rooted _ _ _

end Source

namespace Fragment

variable {boundary : List Sequent} {Γ : Sequent}

def holePort : Fragment boundary Γ → Option (Fin boundary.length)
  | .hole k => some k
  | .step .. => none

theorem hole_conclusion (p : Fragment boundary Γ) (k : Fin boundary.length)
    (h : p.holePort = some k) : boundary.get k = Γ := by
  cases p with
  | hole i => cases h; rfl
  | step => simp [holePort] at h

theorem holePort_isSome (p : Fragment boundary Γ) (h : p.head = none) :
    p.holePort.isSome = true := by
  cases p with
  | hole => rfl
  | step => simp [head] at h

end Fragment

/-- A state is a local macro frame at a distinct rooted subproof. -/
structure ExpansionState (t : Preproof) (cuts : List Closed) (allowed : Source.CutList t cuts) where
  source : Source t
  frame : Fragment.Frame (source.label.premises.map (resource cuts :: ·))
  member : frame ∈ (source.fragment allowed).frames

namespace ExpansionState

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}

noncomputable def start (s : Source t) : ExpansionState t cuts allowed :=
  let f := s.fragment allowed
  let h : f.head.isSome = true := Option.isSome_iff_ne_none.mpr (s.fragment_rooted allowed)
  let view := f.head.get h
  ⟨s, view, f.head_mem view (Option.some_get h).symm⟩

theorem start_conclusion (s : Source t) :
    (start (allowed := allowed) s).frame.conclusion = resource cuts :: s.label.conclusion :=
  Fragment.head_conclusion _ _ (Option.some_get _).symm

noncomputable def advance (s : ExpansionState t cuts allowed) (port : Nat) :
    Option (ExpansionState t cuts allowed) :=
  if hp : port < s.frame.premises.length then
    let k := (⟨port, hp⟩ : Fin s.frame.premises.length)
    let p := s.frame.child k
    match h : p.head with
    | some view => some ⟨s.source, view, Fragment.descend_frames_subset _ _ s.member k _
        (p.head_mem view h)⟩
    | none =>
      let i := p.holePort.get (p.holePort_isSome h)
      let sourcePort : Fin s.source.label.premises.length :=
        ⟨i.val, by simpa using i.isLt⟩
      some (start (s.source.next sourcePort))
  else none

theorem compatible (s : ExpansionState t cuts allowed) (port : Nat) :
    (s.advance port).map (fun q => q.frame.conclusion) = s.frame.premises[port]? := by
  unfold advance
  by_cases hlt : port < s.frame.premises.length
  · rw [dif_pos hlt]
    dsimp only
    split
    · rename_i eq
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some (Fragment.head_conclusion _ _ eq)
    · rename_i eq
      simp only [Option.map_some']
      rw [start_conclusion, Source.next_conclusion, List.getElem?_eq_getElem hlt]
      apply congrArg some
      let p := s.frame.child ⟨port, hlt⟩
      let i := p.holePort.get (p.holePort_isSome eq)
      have h := p.hole_conclusion i (Option.some_get _).symm
      simpa only [List.get_eq_getElem, List.getElem_map] using h
  · rw [dif_neg hlt, List.getElem?_eq_none (Nat.le_of_not_gt hlt)]
    rfl

noncomputable def machine (t : Preproof) (cuts : List Closed) (allowed : Source.CutList t cuts) :
    Machine (ExpansionState t cuts allowed) where
  initial := start (Source.initial t)
  label s := s.frame.label
  transition := advance
  compatible := compatible

theorem finite (t : Preproof) (regular : t.Regular) (cuts : List Closed)
    (allowed : Source.CutList t cuts) :
    ∃ choices : List (ExpansionState t cuts allowed), ∀ s, s ∈ choices := by
  classical
  obtain ⟨sources, complete⟩ := Source.finite t regular
  let pack := fun s : Source t => (s.fragment allowed).frames.attach.map fun p =>
    (⟨s, p.val, p.property⟩ : ExpansionState t cuts allowed)
  refine ⟨sources.flatMap pack, ?_⟩
  rintro ⟨source, view, member⟩
  exact List.mem_flatMap.mpr ⟨source, complete source, List.mem_map.mpr
    ⟨⟨view, member⟩, List.mem_attach _ _, rfl⟩⟩

end ExpansionState

/-- The original proof with every rule replaced by its finite cut-free macro.
This theorem accounts for tree coherence and strict finiteness of
the set of distinct rooted subproofs. -/
theorem exists_regular_cutFree_preproof (t : Preproof) (regular : t.Regular) :
    ∃ (cuts : List Closed) (s : Preproof), Source.CutList t cuts ∧ s.Regular ∧ s.CutFree ∧
      s.root.conclusion = resource cuts :: t.root.conclusion := by
  obtain ⟨cuts, allowed⟩ := finiteCutFormulas t regular
  let machine := ExpansionState.machine t cuts allowed
  obtain ⟨choices, complete⟩ := ExpansionState.finite t regular cuts allowed
  refine ⟨cuts, machine.tree, allowed, machine.tree_regular choices
    (fun _ s _ => complete s), machine.tree_cutFree (fun s => s.frame.cutFree), ?_⟩
  exact ExpansionState.start_conclusion (allowed := allowed) (Source.initial t)

end MuMALL.CutReduction
