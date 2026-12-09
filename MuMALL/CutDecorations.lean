import MuMALL.CutRoutes

namespace MuMALL.CutReduction

namespace Fragment

variable {boundary : List Sequent} {Γ Δ Λ : Sequent}

@[simp] theorem ruleTree_unary (r : Rule Γ [Δ]) (ok : r.isCut = false)
    (p : Fragment boundary Δ) :
    (unary r ok p).ruleTree = .step ⟨Γ, [Δ], r⟩ [p.ruleTree] := by
  rw [unary]
  change RuleTree.step _ (List.ofFn _) = _
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

@[simp] theorem ruleTree_binary (r : Rule Γ [Δ, Λ]) (ok : r.isCut = false)
    (p : Fragment boundary Δ) (q : Fragment boundary Λ) :
    (binary r ok p q).ruleTree = .step ⟨Γ, [Δ, Λ], r⟩ [p.ruleTree, q.ruleTree] := by
  rw [binary]
  change RuleTree.step _ (List.ofFn _) = _
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

end Fragment

/-- A certified chain of one-premise rules that carries one selected
occurrence as side context throughout. -/
inductive PassiveDecoration (inside : RuleTree) (input : Nat) : RuleTree → Nat → Prop
  | refl : PassiveDecoration inside input inside input
  | prepend {Γ Δ : Sequent} (r : Rule Γ [Δ]) (cutFree : r.isCut = false)
      (p : RuleTree) (i j : Nat) (parent : r.parent 0 j = some i)
      (passive : r.principal ≠ some i)
      (below : PassiveDecoration inside input p j) :
      PassiveDecoration inside input (.step ⟨Γ, [Δ], r⟩ [p]) i

namespace PassiveDecoration

theorem trans {a b c : RuleTree} {i j k : Nat}
    (first : PassiveDecoration a i b j) (second : PassiveDecoration b j c k) :
    PassiveDecoration a i c k := by
  induction second with
  | refl => exact first
  | prepend r hc p ip iq parent passive _ ih =>
    exact .prepend r hc p ip iq parent passive ih

theorem unary {boundary : List Sequent} {Γ Δ : Sequent}
    (r : Rule Γ [Δ]) (h : r.isCut = false) (p : Fragment boundary Δ)
    {i j : Nat} (parent : r.parent 0 j = some i)
    (passive : r.principal ≠ some i) :
    PassiveDecoration p.ruleTree j (Fragment.unary r h p).ruleTree i := by
  rw [Fragment.ruleTree_unary]
  exact .prepend r h p.ruleTree i j parent passive .refl

end PassiveDecoration

namespace Fragment

def swapIndex (before pos : Nat) : Nat :=
  if pos = before then pos + 1 else if pos = before + 1 then pos - 1 else pos

def movingLeftIndex (before middle pos : Nat) : Nat :=
  if pos < before then pos else if pos < before + middle then pos + 1
  else if pos = before + middle then before else pos

def movingRightIndex (before middle pos : Nat) : Nat :=
  if pos < before then pos else if pos = before then before + middle
  else if pos ≤ before + middle then pos - 1 else pos

private theorem exchangeDecorates {boundary : List Sequent} (before tail : Sequent)
    (A B : Closed) (p : Fragment boundary (before ++ [B, A] ++ tail))
    {j : Nat} (h : j < before.length + 2 + tail.length) :
    PassiveDecoration p.ruleTree j
      (unary (Rule.exchange before tail A B) rfl p).ruleTree (swapIndex before.length j) := by
  apply PassiveDecoration.unary
  · simp [Rule.parent, h, swapIndex]
  · simp [Rule.principal]

private theorem exchange_lift_left (before middle j : Nat) :
    swapIndex before (movingLeftIndex (before + 1) middle j) =
      movingLeftIndex before (middle + 1) j := by
  unfold swapIndex movingLeftIndex
  repeat' split
  all_goals omega

private theorem exchange_lift_right (before middle j : Nat) :
    movingRightIndex (before + 1) middle (swapIndex before j) =
      movingRightIndex before (middle + 1) j := by
  unfold swapIndex movingRightIndex
  repeat' split
  all_goals omega

private theorem movingLeft_lt {before middle tail j : Nat}
    (h : j < before + middle + 1 + tail) :
    movingLeftIndex before middle j < before + middle + 1 + tail := by
  unfold movingLeftIndex
  repeat' split
  all_goals omega

private theorem swapIndex_lt {before tail j : Nat} (h : j < before + 2 + tail) :
    swapIndex before j < before + 2 + tail := by
  unfold swapIndex
  repeat' split
  all_goals omega

theorem moveLeft_decorates {boundary : List Sequent}
    (before middle tail : Sequent) (A : Closed)
    (p : Fragment boundary (before ++ middle ++ A :: tail))
    (j : Nat) (h : j < before.length + middle.length + 1 + tail.length) :
    PassiveDecoration p.ruleTree j
      (moveLeft before middle tail A p).ruleTree (movingLeftIndex before.length middle.length j) := by
  induction middle generalizing before with
  | nil =>
    rw [moveLeft, ruleTree_transport]
    have index : movingLeftIndex before.length 0 j = j := by
      unfold movingLeftIndex
      repeat' split
      all_goals omega
    simp only [List.length_nil, index]
    exact .refl
  | cons B middle ih =>
    rw [moveLeft, ruleTree_transport]
    let shifted := moveLeft (before ++ [B]) middle tail A
      (transport (by simp [List.append_assoc]) p)
    have inner := ih (before ++ [B]) (transport (by simp [List.append_assoc]) p) (by
      simp only [List.length_cons, List.length_append, List.length_singleton] at h ⊢
      omega)
    have bound : movingLeftIndex (before ++ [B]).length middle.length j <
        before.length + 2 + (middle ++ tail).length := by
      have hi := movingLeft_lt (tail := tail.length) (before := before.length + 1)
        (middle := middle.length) (j := j) (by simp at h; omega)
      simp only [List.length_append, List.length_singleton]
      omega
    have outer := exchangeDecorates before (middle ++ tail) A B
      (transport (by simp [List.append_assoc]) shifted) bound
    rw [ruleTree_transport] at outer
    have composed := (show PassiveDecoration p.ruleTree j shifted.ruleTree
        (movingLeftIndex (before ++ [B]).length middle.length j) by
          simpa only [shifted, ruleTree_transport] using inner).trans outer
    simpa only [List.length_cons, List.length_append, List.length_singleton, List.length_nil,
      exchange_lift_left] using composed

theorem moveRight_decorates {boundary : List Sequent}
    (before middle tail : Sequent) (A : Closed)
    (p : Fragment boundary (before ++ A :: middle ++ tail))
    (j : Nat) (h : j < before.length + middle.length + 1 + tail.length) :
    PassiveDecoration p.ruleTree j
      (moveRight before middle tail A p).ruleTree (movingRightIndex before.length middle.length j) := by
  induction middle generalizing before j with
  | nil =>
    rw [moveRight, ruleTree_transport]
    have index : movingRightIndex before.length 0 j = j := by
      unfold movingRightIndex
      repeat' split
      all_goals omega
    simp only [List.length_nil, index]
    exact .refl
  | cons B middle ih =>
    rw [moveRight, ruleTree_transport]
    let moved := unary (Rule.exchange before (middle ++ tail) B A) rfl
      (transport (by simp [List.append_assoc]) p)
    have first := exchangeDecorates before (middle ++ tail) B A
      (transport (by simp [List.append_assoc]) p) (j := j) (by
        simp only [List.length_cons, List.length_append] at h ⊢
        omega)
    have next := ih (before ++ [B]) (transport (by simp [List.append_assoc]) moved)
      (swapIndex before.length j) (by
        have bound := swapIndex_lt (before := before.length) (tail := middle.length + tail.length)
          (j := j) (by simp at h; omega)
        simp only [List.length_append, List.length_singleton]
        omega)
    have first' : PassiveDecoration p.ruleTree j moved.ruleTree (swapIndex before.length j) := by
      simpa only [moved, ruleTree_transport] using first
    rw [ruleTree_transport] at next
    have composed := first'.trans next
    simpa only [List.length_cons, List.length_append, List.length_singleton, List.length_nil,
      exchange_lift_right] using composed

end Fragment

end MuMALL.CutReduction
