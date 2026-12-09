import MuMALL.CutResourceTracks

namespace MuMALL.CutReduction

/-- Slot transport through the single tensor at the bottom of a binary macro. -/
structure BinaryTrack (Q : Closed) (Γ Δ : Sequent) (A B : Closed)
    (port child parent : Nat) (wasPrincipal : Prop) where
  coreSlot : Nat
  coreBound : coreSlot < Γ.length + Δ.length + 3
  moved : Fragment.movingLeftIndex 1 Γ.length coreSlot = parent + 2
  ancestor : (Rule.tensor (Q :: Γ) (Q :: Δ) A B).parent port (child+1) = some coreSlot
  principal : (Rule.tensor (Q :: Γ) (Q :: Δ) A B).principal = some coreSlot ↔ wasPrincipal

private def BinaryTrack.changePrincipal {Q : Closed} {Γ Δ : Sequent} {A B : Closed}
    {port child parent : Nat} {P P' : Prop}
    (info : BinaryTrack Q Γ Δ A B port child parent P) (equivalence : P ↔ P') :
    BinaryTrack Q Γ Δ A B port child parent P' :=
  ⟨info.coreSlot, info.coreBound, info.moved, info.ancestor, info.principal.trans equivalence⟩

private theorem leftSlot (Γ : Sequent) (j : Nat) (side : j < Γ.length) :
    Fragment.movingLeftIndex 1 Γ.length (j+1) = j + 2 := by
  have range : j + 1 < 1 + Γ.length := by omega
  simp [Fragment.movingLeftIndex, range, show ¬ (j + 1 < 1) by omega]

private theorem rightSlot (Γ : Sequent) (j : Nat) (side : 1 + Γ.length < j) :
    Fragment.movingLeftIndex 1 Γ.length j = j := by
  simp [Fragment.movingLeftIndex, show ¬ j < 1 by omega, show ¬ j < 1 + Γ.length by omega,
    show j ≠ 1 + Γ.length by omega]

private theorem tensorTrack (Q : Closed) (Γ Δ : Sequent) (A B : Closed)
    {port child parent : Nat}
    (ancestral : (Rule.tensor Γ Δ A B).parent port child = some parent) :
    Nonempty (BinaryTrack Q Γ Δ A B port child parent
      ((Rule.tensor Γ Δ A B).principal = some parent)) := by
  simp only [Rule.parent] at ancestral
  split at ancestral
  · rename_i left
    obtain ⟨rfl, valid⟩ := left
    by_cases side : child < Γ.length
    · simp [side] at ancestral
      subst parent
      refine ⟨⟨child+1, by omega, leftSlot Γ child side, ?_, ?_⟩⟩
      · simp [Rule.parent, show child + 1 < Γ.length + 1 + 1 by omega,
          show child + 1 < Γ.length + 1 by omega]
      · simp only [Rule.principal, List.length_cons, Option.some.injEq]
        omega
    · simp [side] at ancestral
      subst parent
      have eq : child = Γ.length := by omega
      subst child
      refine ⟨⟨Γ.length + Δ.length + 2, by omega, ?_, ?_, ?_⟩⟩
      · exact rightSlot Γ _ (by omega)
      · simp only [Rule.parent, List.length_cons, true_and, if_true]
        simp [show Γ.length + 1 < Γ.length + 1 + 1 by omega]
        omega
      · simp [Rule.principal, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · rename_i notLeft
    split at ancestral
    · rename_i right
      obtain ⟨rfl, valid⟩ := right
      simp only [Option.some.injEq] at ancestral
      subst parent
      refine ⟨⟨Γ.length + child + 2, by omega, rightSlot Γ _ (by omega), ?_, ?_⟩⟩
      · simp [Rule.parent, show child + 1 < Δ.length + 1 + 1 by omega]
        omega
      · simp only [Rule.principal, List.length_cons, Option.some.injEq]
        omega
    · contradiction

private theorem cutTrack (Q : Closed) (Γ Δ : Sequent) (A : Closed)
    {port child parent : Nat}
    (ancestral : (Rule.cut Γ Δ A).parent port child = some parent) :
    parent < (Γ ++ Δ).length ∧
      Nonempty (BinaryTrack Q Γ Δ A A.dual port child parent
        ((Rule.cut Γ Δ A).principal = some parent)) := by
  simp only [Rule.parent] at ancestral
  split at ancestral
  · rename_i left
    obtain ⟨rfl, valid⟩ := left
    simp only [Option.some.injEq] at ancestral
    subst parent
    refine ⟨by simp; omega, ⟨⟨child+1, by omega, leftSlot Γ child valid, ?_, ?_⟩⟩⟩
    · simp [Rule.parent, show child + 1 < Γ.length + 1 + 1 by omega,
        show child + 1 < Γ.length + 1 by omega]
    · simp only [Rule.principal, List.length_cons, Option.some.injEq, reduceCtorEq, iff_false]
      omega
  · split at ancestral
    · rename_i right
      obtain ⟨rfl, valid⟩ := right
      simp only [Option.some.injEq] at ancestral
      subst parent
      refine ⟨by simp; omega, ⟨⟨Γ.length + child + 2, by omega, rightSlot Γ _ (by omega), ?_, ?_⟩⟩⟩
      · simp [Rule.parent, show child + 1 < Δ.length + 1 + 1 by omega]
        omega
      · simp only [Rule.principal, List.length_cons, Option.some.injEq, reduceCtorEq, iff_false]
        omega
    · contradiction

private theorem binaryCore {t : Preproof} (b : t.Branch) (Q : Closed) (Γ Δ : Sequent)
    (A B : Closed) {port child parent start finish : Nat} {wasPrincipal : Prop}
    (info : BinaryTrack Q Γ Δ A B port child parent wasPrincipal)
    (path : RuleTree.Route b.label b.port
      (.step ⟨_, _, Rule.tensor (Q :: Γ) (Q :: Δ) A B⟩ [.hole 0, .hole 1]) start finish port)
    (bounded : child + 1 < (b.label finish).conclusion.length) :
    ∃ (pivot : Nat) (p : FiniteThread b start finish info.coreSlot (child+1)),
      start ≤ pivot ∧ pivot < finish ∧ ∀ j, start ≤ j → j < finish →
        (p.principalAt j ↔ j = pivot ∧ wasPrincipal) := by
  obtain ⟨labelEq, portEq, finishEq, _⟩ := path.binaryHoles
  have parent : (b.label start).rule.parent (b.port start) (child+1) = some info.coreSlot := by
    rw [labelEq, portEq]
    exact info.ancestor
  have parentBound : info.coreSlot < (b.label start).conclusion.length := by
    rw [labelEq]
    change info.coreSlot < ((Q :: Γ) ++ (Q :: Δ) ++ [Formula.tensor A B]).length
    simp
    have h := info.coreBound
    omega
  have following : FiniteThread b (start + 1) finish (child+1) (child+1) := by
    rw [← finishEq]
    exact .singleton b finish _ bounded
  refine ⟨start, following.prepend parent parentBound, Nat.le_refl _, by omega, ?_⟩
  intro m lower upper
  have isStart : m = start := by omega
  subst m
  rw [FiniteThread.prepend_principalAt_first, labelEq]
  simpa using info.principal

end MuMALL.CutReduction

namespace MuMALL.CutReduction.ExpansionBranch

variable {t : Preproof} {cuts : List Closed} {allowed : Source.CutList t cuts}
variable (b : (ExpansionState.machine t cuts allowed).tree.Branch)

private theorem localThread_of_binaryTrack {k n : Nat}
    (τ : Preproof.Thread (original b) k) (hk : k ≤ n)
    {Γ Δ : Sequent} {A B : Closed}
    (track : BinaryTrack (resource cuts) Γ Δ A B ((original b).port n)
      (τ.slot (n + 1)) (τ.slot n) (τ.principalAt n))
    (decoration : PassiveDecoration
      (.step ⟨_, _, Rule.tensor (resource cuts :: Γ) (resource cuts :: Δ) A B⟩ [.hole 0, .hole 1])
      track.coreSlot ((state b (time b n)).source.fragment allowed).ruleTree (τ.slot n + 1)) :
    Nonempty (LocalThread b k τ n) := by
  have bound : τ.slot (n + 1) + 1 < (b.label (time b (n + 1))).conclusion.length := by
    rw [entry_conclusion]
    exact Nat.succ_lt_succ (τ.bounded (n + 1) (Nat.le_trans hk (Nat.le_succ _)))
  obtain ⟨pivot, path, left, right, onlyAct⟩ :=
    decoration.carry b (route b n) (fun _ core => binaryCore b _ _ _ _ _ track core bound)
  have first : path.valueAt (time b n) = τ.atFormula n := by
    unfold FiniteThread.valueAt
    rw [path.firstSlot, entry_conclusion]
    rfl
  have last : path.valueAt (time b (n + 1)) = τ.atFormula (n + 1) := by
    unfold FiniteThread.valueAt
    rw [path.lastSlot, entry_conclusion]
    rfl
  refine ⟨⟨path.slot, path.firstSlot, path.lastSlot,
    (fun m a z => path.bounded m a (Nat.le_of_lt z)), path.edge, ?_, ?_⟩⟩
  · intro m a z
    have silent (j : Nat) (h1 : time b n ≤ j) (h2 : j < time b (n+1))
        (notPivot : j ≠ pivot) : ¬ path.principalAt j :=
      fun principal => notPivot (((onlyAct j h1 h2).mp principal).1)
    rcases path.values_of_atMostOne a (Nat.le_of_lt z) silent with ha | hz
    · exact Or.inl (ha.trans first)
    · exact Or.inr (hz.trans last)
  · intro wasPrincipal
    exact ⟨pivot, left, right, (onlyAct pivot left right).mpr ⟨rfl, wasPrincipal⟩⟩

private theorem fragment_tree_by_label (s : Source t) {r : RuleInstance}
    (eq : s.label = r) (cutAllowed : ∀ A, cutFormula r.rule = some A → A ∈ cuts) :
    (s.fragment allowed).ruleTree = (expandRule cuts r.rule cutAllowed).ruleTree := by
  subst r
  rfl

/-- Tensor and cut macros preserve the occurrence map, keep the principal
step where required, and otherwise only insert passive steps. -/
theorem localThread_of_binary {k n : Nat}
    (τ : Preproof.Thread (original b) k) (hk : k ≤ n)
    (binary : usesBinaryMacro ((original b).label n).rule = true) :
    Nonempty (LocalThread b k τ n) := by
  generalize labelEq : (original b).label n = l at binary
  rcases l with ⟨seq, premises, rule⟩
  cases rule <;> simp only [usesBinaryMacro, Bool.false_eq_true] at binary
  case tensor Γ Δ A B =>
    have ancestry := τ.ancestor n hk
    rw [labelEq] at ancestry
    obtain ⟨info⟩ := tensorTrack (resource cuts) Γ Δ A B ancestry
    have principal : ((Rule.tensor Γ Δ A B).principal = some (τ.slot n)) ↔ τ.principalAt n := by
      unfold Preproof.Thread.principalAt
      rw [labelEq]
    let info' := info.changePrincipal principal
    let p := Fragment.leftHole (resource cuts :: Γ ++ [A]) (resource cuts :: Δ ++ [B])
    let q := Fragment.rightHole (resource cuts :: Γ ++ [A]) (resource cuts :: Δ ++ [B])
    have deco := Fragment.tensorResource_decorates cuts A B p q info.coreBound info.moved
      (by simpa [labelEq] using τ.bounded n hk)
    apply localThread_of_binaryTrack b τ hk info'
    have orig : (state b (time b n)).source.label = _ := labelEq
    rw [fragment_tree_by_label _ orig (fun _ h => by simp [cutFormula] at h)]
    rw [Fragment.ruleTree_binary] at deco
    simpa only [expandRule, p, q, Fragment.leftHole, Fragment.rightHole, Fragment.ruleTree,
      info', BinaryTrack.changePrincipal] using deco
  case cut Γ Δ A =>
    have ancestry := τ.ancestor n hk
    rw [labelEq] at ancestry
    obtain ⟨bound, ⟨info⟩⟩ := cutTrack (resource cuts) Γ Δ A ancestry
    have principal : ((Rule.cut Γ Δ A).principal = some (τ.slot n)) ↔ τ.principalAt n := by
      unfold Preproof.Thread.principalAt
      rw [labelEq]
    let info' := info.changePrincipal principal
    let s := (state b (time b n)).source
    have orig : s.label = _ := labelEq
    have allCuts := s.covers allowed
    rw [orig] at allCuts
    have member : A ∈ cuts := allCuts A rfl
    let p := Fragment.leftHole (resource cuts :: Γ ++ [A]) (resource cuts :: Δ ++ [A.dual])
    let q := Fragment.rightHole (resource cuts :: Γ ++ [A]) (resource cuts :: Δ ++ [A.dual])
    have deco := Fragment.simulateCut_decorates cuts A member p q info.coreBound info.moved bound
    apply localThread_of_binaryTrack b τ hk info'
    change PassiveDecoration _ _ (s.fragment allowed).ruleTree _
    rw [fragment_tree_by_label s orig allCuts]
    rw [Fragment.ruleTree_binary] at deco
    simpa only [expandRule, p, q, Fragment.leftHole, Fragment.rightHole, Fragment.ruleTree,
      info', BinaryTrack.changePrincipal] using deco

/-- Resource expansion preserves progressiveness. -/
theorem expansion_progressing (t : Preproof) (cuts : List Closed) (allowed : Source.CutList t cuts)
    (given : t.Progressing) :
    (ExpansionState.machine t cuts allowed).tree.Progressing :=
  progressing_of_binary_local given (fun b _ τ _ hk h => localThread_of_binary b τ hk h)

end MuMALL.CutReduction.ExpansionBranch

namespace MuMALL.CutReduction

/-- The resource expansion produces a cut-free cyclic proof with the cut
resource adjoined to the endsequent. -/
theorem exists_regular_cutFree_proof (t : Preproof) (regular : t.Regular) (progressing : t.Progressing) :
    ∃ (cuts : List Closed) (s : Preproof), s.Regular ∧ s.CutFree ∧ s.Progressing ∧
      s.root.conclusion = resource cuts :: t.root.conclusion := by
  obtain ⟨cuts, allowed⟩ := finiteCutFormulas t regular
  let m := ExpansionState.machine t cuts allowed
  obtain ⟨choices, complete⟩ := ExpansionState.finite t regular cuts allowed
  exact ⟨cuts, m.tree, m.tree_regular choices (fun _ s _ => complete s),
    m.tree_cutFree (fun s => s.frame.cutFree),
    ExpansionBranch.expansion_progressing t cuts allowed progressing,
    ExpansionState.start_conclusion (allowed := allowed) (Source.initial t)⟩

/-- Existence of a cut-free regular separator follows from a regular separator.
All concrete macros, occurrence maps and progress preservation are kernel checked. -/
theorem exists_cutFree_regular_separator (t : Preproof) (regular : t.Regular) (progressing : t.Progressing)
    (separator : ¬ Provable t.root.conclusion) :
    ∃ s : Preproof, s.Regular ∧ s.CutFree ∧ s.Progressing ∧ ¬ Provable s.root.conclusion := by
  obtain ⟨cuts, s, reg, noCut, good, endsequent⟩ := exists_regular_cutFree_proof t regular progressing
  refine ⟨s, reg, noCut, good, fun finite => separator (remove_resource_front cuts ?_)⟩
  simpa only [endsequent] using finite

/-- The cut-free cyclic-to-finitary theorem suffices for arbitrary regular
cyclic proofs. This factors the translation through the concrete construction. -/
theorem finitary_of_cutFree_translation
    (translate : ∀ s : Preproof, s.Regular → s.CutFree → s.Progressing → Provable s.root.conclusion)
    (t : Preproof) (regular : t.Regular) (progressing : t.Progressing) :
    Provable t.root.conclusion := by
  obtain ⟨cuts, s, reg, noCut, good, endsequent⟩ := exists_regular_cutFree_proof t regular progressing
  exact remove_resource_front cuts (endsequent ▸ translate s reg noCut good)

end MuMALL.CutReduction
