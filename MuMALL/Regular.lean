import MuMALL.Cyclic

/-! Finite presentations of regular ordered rule trees. This file proves
both representation directions at the level of the actual node labels. -/

namespace MuMALL

structure Presentation where
  State : Type
  states : List State
  exhaustive : ∀ s, s ∈ states
  entry : State
  label : State → RuleInstance
  step : State → Nat → Option State
  agrees : ∀ s k,
    (step s k).map (fun q => (label q).conclusion) = (label s).premises[k]?

namespace Presentation

def walk (p : Presentation) (s : p.State) : List Nat → Option p.State
  | [] => some s
  | k :: rest => (p.step s k).bind (fun t => p.walk t rest)

theorem walk_append (p : Presentation) (s : p.State) (u v : List Nat) :
    p.walk s (u ++ v) = (p.walk s u).bind (fun t => p.walk t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons k rest ih =>
    cases hs : p.step s k <;> simp [walk, hs, ih]

def unfold (p : Presentation) : Preproof where
  node u := (p.walk p.entry u).map p.label
  root := p.label p.entry
  atRoot := rfl
  children := by
    intro u k
    rw [walk_append]
    cases h : p.walk p.entry u with
    | none => rfl
    | some s =>
      have hWalk : p.walk s [k] = p.step s k := by
        cases he : p.step s k <;> simp [walk, he]
      change ((p.walk s [k]).map p.label).map RuleInstance.conclusion = _
      rw [hWalk]
      simpa [Option.map_map, Function.comp_def] using p.agrees s k

theorem walk_subtree (p : Presentation) {u : List Nat} {s : p.State}
    (hu : p.walk p.entry u = some s) :
    p.unfold.subtree u = fun v => (p.walk s v).map p.label := by
  funext v
  simp [Preproof.subtree, unfold, walk_append, hu]

theorem unfold_regular (p : Presentation) : p.unfold.Regular := by
  classical
  let represents (s : p.State) := ∃ u, p.walk p.entry u = some s
  let representative (s : p.State) : List Nat :=
    if h : represents s then Classical.choose h else []
  refine ⟨p.states.map representative, ?_⟩
  intro u r hu
  change (p.walk p.entry u).map p.label = some r at hu
  cases hw : p.walk p.entry u with
  | none => simp [hw] at hu
  | some s =>
    have hrep : represents s := ⟨u, hw⟩
    have hwin : p.walk p.entry (representative s) = some s := by
      rw [show representative s = Classical.choose hrep from dif_pos hrep]
      exact Classical.choose_spec hrep
    refine ⟨representative s, List.mem_map_of_mem (p.exhaustive s), ?_, ?_⟩
    · change (p.walk p.entry (representative s)).map p.label = some r
      simpa [hwin, hw] using hu
    · rw [p.walk_subtree hw, p.walk_subtree hwin]

end Presentation

namespace Preproof

/-- A state of the canonical presentation is the entire labelled subtree. -/
def SubtreeType (t : Preproof) :=
  { f : List Nat → Option RuleInstance //
    ∃ u r, t.node u = some r ∧ t.subtree u = f }

def subtreeAt (t : Preproof) (u : List Nat) : Option t.SubtreeType :=
  match h : t.node u with
  | none => none
  | some r => some ⟨t.subtree u, u, r, h, rfl⟩

theorem subtreeAt_some (t : Preproof) {u : List Nat} {r : RuleInstance}
    (h : t.node u = some r) : t.subtreeAt u = some ⟨t.subtree u, u, r, h, rfl⟩ := by
  unfold subtreeAt
  split
  · rename_i h'
    rw [h] at h'
    contradiction
  · rename_i r' hr'
    have he : r' = r := Option.some.inj (hr'.symm.trans h)
    subst r'
    rfl

theorem subtreeAt_none (t : Preproof) {u : List Nat} (h : t.node u = none) :
    t.subtreeAt u = none := by
  unfold subtreeAt
  split
  · rfl
  · rename_i r hr
    rw [h] at hr
    contradiction

noncomputable def addressOf (t : Preproof) (s : t.SubtreeType) : List Nat :=
  Classical.choose s.property

theorem addressOf_spec (t : Preproof) (s : t.SubtreeType) :
    ∃ r, t.node (t.addressOf s) = some r ∧ t.subtree (t.addressOf s) = s.val :=
  Classical.choose_spec s.property

noncomputable def labelOf (t : Preproof) (s : t.SubtreeType) : RuleInstance :=
  Classical.choose (t.addressOf_spec s)

theorem labelOf_spec (t : Preproof) (s : t.SubtreeType) :
    s.val [] = some (t.labelOf s) := by
  rw [← (Classical.choose_spec (t.addressOf_spec s)).2]
  simpa [subtree] using (Classical.choose_spec (t.addressOf_spec s)).1

noncomputable def stepOf (t : Preproof) (s : t.SubtreeType) (k : Nat) :
    Option t.SubtreeType :=
  t.subtreeAt (t.addressOf s ++ [k])

theorem subtreeAt_label (t : Preproof) (u : List Nat) :
    (t.subtreeAt u).map t.labelOf = t.node u := by
  cases h : t.node u with
  | none => rw [subtreeAt_none _ h]; rfl
  | some r =>
    rw [subtreeAt_some _ h]
    change some _ = some r
    have h' := t.labelOf_spec ⟨t.subtree u, u, r, h, rfl⟩
    simp only [subtree, List.append_nil, h] at h'
    exact h'.symm

theorem addressOf_label (t : Preproof) (s : t.SubtreeType) :
    t.node (t.addressOf s) = some (t.labelOf s) :=
  (Classical.choose_spec (t.addressOf_spec s)).1

theorem stepOf_agrees (t : Preproof) (s : t.SubtreeType) (k : Nat) :
    (t.stepOf s k).map (fun q => (t.labelOf q).conclusion) =
      (t.labelOf s).premises[k]? := by
  have h := t.children (t.addressOf s) k
  rw [t.addressOf_label s, ← t.subtreeAt_label] at h
  simpa [stepOf, Option.map_map, Function.comp_def] using h

noncomputable def canonical (t : Preproof) (h : t.Regular) : Presentation := by
  classical
  let samples := Classical.choose h
  have covers := Classical.choose_spec h
  refine {
    State := t.SubtreeType
    states := samples.filterMap t.subtreeAt
    exhaustive := ?_
    entry := ⟨t.subtree [], [], t.root, t.atRoot, rfl⟩
    label := t.labelOf
    step := t.stepOf
    agrees := t.stepOf_agrees }
  intro s
  obtain ⟨u, r, hNode, hEq⟩ := s.property
  obtain ⟨v, hv, hV, hSub⟩ := covers u r hNode
  refine List.mem_filterMap.mpr ⟨v, hv, ?_⟩
  rw [subtreeAt_some _ hV]
  exact congrArg some (Subtype.ext (hSub.symm.trans hEq))

theorem subtreeAt_eq_of_subtree_eq (t : Preproof) {u v : List Nat}
    (eq : t.subtree u = t.subtree v) : t.subtreeAt u = t.subtreeAt v := by
  have eqNode : t.node u = t.node v := by
    simpa [subtree] using congrFun eq []
  cases hu : t.node u with
  | none => rw [subtreeAt_none _ hu, subtreeAt_none _ (eqNode.symm.trans hu)]
  | some r =>
    have hv := eqNode.symm.trans hu
    rw [subtreeAt_some _ hu, subtreeAt_some _ hv]
    exact congrArg some (Subtype.ext eq)

theorem subtreeAt_append_step (t : Preproof) (u : List Nat) (k : Nat) :
    t.subtreeAt (u ++ [k]) = (t.subtreeAt u).bind (fun s => t.stepOf s k) := by
  cases hu : t.node u with
  | none =>
    have hc := t.children u k
    rw [hu] at hc
    cases hv : t.node (u ++ [k]) with
    | none => rw [subtreeAt_none _ hu, subtreeAt_none _ hv]; rfl
    | some r => simp [hv] at hc
  | some r =>
    rw [subtreeAt_some _ hu]
    let s : t.SubtreeType := ⟨t.subtree u, u, r, hu, rfl⟩
    change t.subtreeAt (u ++ [k]) = t.subtreeAt (t.addressOf s ++ [k])
    apply subtreeAt_eq_of_subtree_eq
    funext v
    have h := (Classical.choose_spec (t.addressOf_spec s)).2
    simpa [s, subtree, List.append_assoc] using (congrFun h ([k] ++ v)).symm

private theorem snoc_induction {P : List Nat → Prop} (nil : P [])
    (snoc : ∀ u k, P u → P (u ++ [k])) (u : List Nat) : P u := by
  have loop : ∀ v u, P u → P (u ++ v) := by
    intro v
    induction v with
    | nil => intro u h; simpa using h
    | cons k v ih =>
      intro u h
      simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [k]) (snoc u k h)
  exact loop u [] nil

theorem canonical_walk (t : Preproof) (h : t.Regular) (u : List Nat) :
    (t.canonical h).walk (t.canonical h).entry u = t.subtreeAt u := by
  apply snoc_induction (u := u)
  · change some _ = t.subtreeAt []
    rw [subtreeAt_some _ t.atRoot]
    rfl
  · intro u k ih
    rw [Presentation.walk_append, ih, t.subtreeAt_append_step]
    congr 1
    funext s
    change (t.stepOf s k).bind _ = t.stepOf s k
    cases t.stepOf s k <;> rfl

/-- The chosen finite catalogue does not change any node or premise port. -/
theorem canonical_preserves_tree (t : Preproof) (h : t.Regular) :
    (t.canonical h).unfold.node = t.node := by
  funext u
  change ((t.canonical h).walk (t.canonical h).entry u).map t.labelOf = _
  rw [t.canonical_walk h u]
  exact t.subtreeAt_label u

theorem canonical_cutFree (t : Preproof) (h : t.Regular) (hc : t.CutFree)
    (s : (t.canonical h).State) :
    ((t.canonical h).label s).rule.isCut = false :=
  hc _ _ (t.addressOf_label s)

end Preproof
end MuMALL

namespace MuMALL.Preproof

/-- A coherent proof tree is determined by all of its addressed labels. -/
theorem ext_nodes {t u : Preproof} (h : t.node = u.node) : t = u := by
  cases t with
  | mk nodeT rootT hT childT =>
    cases u with
    | mk nodeU rootU hU childU =>
      change nodeT = nodeU at h
      subst nodeU
      have hr := Option.some.inj (hT.symm.trans hU)
      subst rootU
      rfl

theorem canonical_unfold (t : Preproof) (h : t.Regular) : (t.canonical h).unfold = t :=
  ext_nodes (t.canonical_preserves_tree h)

end MuMALL.Preproof
