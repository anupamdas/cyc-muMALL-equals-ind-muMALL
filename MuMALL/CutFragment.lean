import MuMALL.Cyclic
import MuMALL.CutReduction

namespace MuMALL.CutReduction

/-- A finite derivation whose holes are indexed by premise position. A node
records a genuine rule. The proof that it is cut-free is stored at the node. -/
inductive Fragment (boundary : List Sequent) : Sequent → Type
  | hole (port : Fin boundary.length) : Fragment boundary (boundary.get port)
  | step {Γ : Sequent} {premises : List Sequent} (rule : Rule Γ premises)
      (cutFree : rule.isCut = false)
      (child : (port : Fin premises.length) → Fragment boundary (premises.get port)) :
      Fragment boundary Γ

namespace Fragment

variable {boundary : List Sequent} {Γ Δ Λ : Sequent}

def nullary (rule : Rule Γ []) (ok : rule.isCut = false) : Fragment boundary Γ :=
  .step rule ok (fun k => Fin.elim0 k)

def unary (rule : Rule Γ [Δ]) (ok : rule.isCut = false)
    (p : Fragment boundary Δ) : Fragment boundary Γ :=
  .step rule ok (fun k => by
    have h : k = ⟨0, by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
    subst k
    exact p)

def binary (rule : Rule Γ [Δ, Λ]) (ok : rule.isCut = false)
    (p : Fragment boundary Δ) (q : Fragment boundary Λ) : Fragment boundary Γ :=
  .step rule ok (fun k => by
    by_cases hk : k.val = 0
    · have h : k = ⟨0, by simp⟩ := Fin.ext hk
      subst k
      exact p
    · have h₁ : k.val < 2 := k.isLt
      have h : k = ⟨1, by simp⟩ := Fin.ext (by change k.val = 1; omega)
      subst k
      exact q)

def transport {Γ Δ : Sequent} (same : Γ = Δ) (p : Fragment boundary Γ) :
    Fragment boundary Δ := same ▸ p

/-- Move one formula to the left across a list by adjacent exchanges. -/
def moveLeft (before middle tail : Sequent) (A : Closed)
    (p : Fragment boundary (before ++ middle ++ A :: tail)) :
    Fragment boundary (before ++ A :: middle ++ tail) :=
  match middle with
  | [] => transport (by simp <;> rfl) p
  | B :: middle =>
    let q := moveLeft (before ++ [B]) middle tail A
      (transport (by simp [List.append_assoc] <;> rfl) p)
    let r := unary (Rule.exchange before (middle ++ tail) A B) rfl
      (transport (by simp [List.append_assoc] <;> rfl) q)
    transport (by simp [List.append_assoc] <;> rfl) r

/-- Move one formula to the right across a list by adjacent exchanges. -/
def moveRight (before middle tail : Sequent) (A : Closed)
    (p : Fragment boundary (before ++ A :: middle ++ tail)) :
    Fragment boundary (before ++ middle ++ A :: tail) :=
  match middle with
  | [] => transport (by simp <;> rfl) p
  | B :: middle =>
    let q := unary (Rule.exchange before (middle ++ tail) B A) rfl
      (transport (by simp [List.append_assoc] <;> rfl) p)
    transport (by simp [List.append_assoc] <;> rfl)
      (moveRight (before ++ [B]) middle tail A
        (transport (by simp [List.append_assoc] <;> rfl) q))

def appendToFront (A : Closed) (p : Fragment boundary (Γ ++ [A])) :
    Fragment boundary (A :: Γ) :=
  transport (by simp <;> rfl) (moveLeft [] Γ [] A p)

def frontToAppend (A : Closed) (p : Fragment boundary (A :: Γ)) :
    Fragment boundary (Γ ++ [A]) :=
  moveRight [] Γ [] A (transport (by simp <;> rfl) p)

def foldResource (cuts : List Closed)
    (p : Fragment boundary
       (Γ ++ [.plus .bot (.plus (cutAlternatives cuts)
         (.par (resource cuts) (resource cuts)))])) :
    Fragment boundary (resource cuts :: Γ) :=
  appendToFront (resource cuts) (unary (Rule.mu Γ (resourceBody cuts)) rfl
    (transport (by rw [resourceBody_instantiate] <;> rfl) p))

/-- The first summand adds the resource without requiring it in the premise. -/
def addResource (cuts : List Closed) (p : Fragment boundary Γ) :
    Fragment boundary (resource cuts :: Γ) :=
  foldResource cuts (unary
    (Rule.plusL Γ .bot (.plus (cutAlternatives cuts) (.par (resource cuts) (resource cuts))))
    rfl (unary (Rule.bot Γ) rfl p))

/-- The last summand combines two copies of the resource into one. -/
def combineResource (cuts : List Closed)
    (p : Fragment boundary (resource cuts :: resource cuts :: Γ)) :
    Fragment boundary (resource cuts :: Γ) := by
  let Q := resource cuts
  let p₁ : Fragment boundary (Q :: (Γ ++ [Q])) := moveRight [Q] Γ [] Q
    (transport (by simp <;> rfl) p)
  let p₂ := frontToAppend (Γ := Γ ++ [Q]) Q p₁
  let p₃ : Fragment boundary (Γ ++ [Q, Q]) :=
    transport (by simp [List.append_assoc] <;> rfl) p₂
  have p₄ := unary (Rule.par Γ Q Q) rfl p₃
  have p₅ := unary (Rule.plusR Γ (cutAlternatives cuts) (.par Q Q)) rfl p₄
  exact foldResource cuts (unary (Rule.plusR Γ .bot
    (.plus (cutAlternatives cuts) (.par Q Q))) rfl p₅)

/-- Disjunction introduction at a given entry of the list of cut formulas. -/
def injectAlternative (cuts : List Closed) (A : Closed)
    (member : A ∈ cuts) (p : Fragment boundary (Γ ++ [.tensor A A.dual])) :
    Fragment boundary (Γ ++ [cutAlternatives cuts]) :=
  match cuts with
  | [] => False.elim (List.not_mem_nil member)
  | C :: tail =>
    if h : A = C then by
      subst C
      exact unary (Rule.plusL Γ (.tensor A A.dual) (cutAlternatives tail)) rfl p
    else
      unary (Rule.plusR Γ (.tensor C C.dual) (cutAlternatives tail)) rfl
        (injectAlternative tail A ((List.mem_cons.mp member).resolve_left h) p)

/-- The middle summand replaces a multiplicative dual pair by one resource. -/
def replacePair (cuts : List Closed) (A : Closed)
    (member : A ∈ cuts) (p : Fragment boundary (Γ ++ [.tensor A A.dual])) :
    Fragment boundary (resource cuts :: Γ) := by
  let Q := resource cuts
  have p₁ := injectAlternative cuts A member p
  have p₂ := unary (Rule.plusL Γ (cutAlternatives cuts) (.par Q Q)) rfl p₁
  exact foldResource cuts (unary (Rule.plusR Γ .bot
    (.plus (cutAlternatives cuts) (.par Q Q))) rfl p₂)

def twoContextTensor (cuts : List Closed) (A B : Closed)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [B])) :
    Fragment boundary (resource cuts :: resource cuts :: Γ ++ Δ ++ [.tensor A B]) := by
  let Q := resource cuts
  have t := binary (Rule.tensor (Q :: Γ) (Q :: Δ) A B) rfl p q
  exact transport (by simp [List.append_assoc] <;> rfl)
    (moveLeft [Q] Γ (Δ ++ [.tensor A B]) Q
      (transport (by simp [List.append_assoc] <;> rfl) t))

/-- The finite replacement of a tensor with one resource at each input. -/
def tensorResource (cuts : List Closed) (A B : Closed)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [B])) :
    Fragment boundary (resource cuts :: Γ ++ Δ ++ [.tensor A B]) :=
  combineResource cuts (twoContextTensor cuts A B p q)

/-- The finite, cut-free replacement of a cut on a listed formula. -/
def simulateCut (cuts : List Closed) (A : Closed) (member : A ∈ cuts)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [A.dual])) :
    Fragment boundary (resource cuts :: Γ ++ Δ) := by
  let Q := resource cuts
  have t := twoContextTensor cuts A A.dual p q
  have u := replacePair (Γ := Q :: Q :: Γ ++ Δ) cuts A member
    (transport (by simp [List.append_assoc] <;> rfl) t)
  exact combineResource cuts (combineResource cuts u)

/-- The unique hole for a unary rule. -/
def onlyHole (Γ : Sequent) : Fragment [Γ] Γ := .hole ⟨0, by simp⟩

/-- The first hole, distinguished even when two sequents agree. -/
def leftHole (Γ Δ : Sequent) : Fragment [Γ, Δ] Γ := .hole ⟨0, by simp⟩

/-- The second hole, distinguished even when two sequents agree. -/
def rightHole (Γ Δ : Sequent) : Fragment [Γ, Δ] Δ := .hole ⟨1, by simp⟩

end Fragment

/-- Extract the cut formula from the finite data of a rule instance. -/
def cutFormula (rule : Rule Γ premises) : Option Closed :=
  match rule with
  | .cut _ _ A => some A
  | _ => none

/-- The rules for which the auxiliary formula is an unchanged side occurrence. -/
def directRule (Q : Closed) (rule : Rule Γ premises) :
    Option {r : Rule (Q :: Γ) (premises.map (Q :: ·)) // r.isCut = false} :=
  match rule with
  | .top Γ => some ⟨.top (Q :: Γ), rfl⟩
  | .bot Γ => some ⟨.bot (Q :: Γ), rfl⟩
  | .par Γ A B => some ⟨.par (Q :: Γ) A B, rfl⟩
  | .plusL Γ A B => some ⟨.plusL (Q :: Γ) A B, rfl⟩
  | .plusR Γ A B => some ⟨.plusR (Q :: Γ) A B, rfl⟩
  | .«with» Γ A B => some ⟨.«with» (Q :: Γ) A B, rfl⟩
  | .exchange Γ Δ A B => some ⟨.exchange (Q :: Γ) Δ A B, rfl⟩
  | .mu Γ E => some ⟨.mu (Q :: Γ) E, rfl⟩
  | .nu Γ E => some ⟨.nu (Q :: Γ) E, rfl⟩
  | _ => none

/-- One rule instance with the corresponding holes as all its immediate children. -/
def directFragment (r : Rule Γ premises) (ok : r.isCut = false) :
    Fragment premises Γ :=
  .step r ok (fun k => .hole k)

/-- Expand a rule to a finite cut-free tree with exactly the augmented premise
positions as its designated boundary. -/
def expandRule (cuts : List Closed) (rule : Rule Γ premises)
    (allowed : ∀ A, cutFormula rule = some A → A ∈ cuts) :
    Fragment (premises.map (resource cuts :: ·)) (resource cuts :: Γ) := by
  cases rule with
  | id A => exact Fragment.addResource cuts (Fragment.nullary (Rule.id A) rfl)
  | one => exact Fragment.addResource cuts (Fragment.nullary Rule.one rfl)
  | top Γ => exact directFragment (Rule.top (resource cuts :: Γ)) rfl
  | bot Γ => exact directFragment (Rule.bot (resource cuts :: Γ)) rfl
  | par Γ A B =>
    exact directFragment (Rule.par (resource cuts :: Γ) A B) rfl
  | tensor Γ Δ A B =>
    exact Fragment.tensorResource cuts A B (Fragment.leftHole _ _) (Fragment.rightHole _ _)
  | plusL Γ A B =>
    exact directFragment (Rule.plusL (resource cuts :: Γ) A B) rfl
  | plusR Γ A B =>
    exact directFragment (Rule.plusR (resource cuts :: Γ) A B) rfl
  | «with» Γ A B =>
    exact directFragment (Rule.«with» (resource cuts :: Γ) A B) rfl
  | exchange Γ Δ A B =>
    exact directFragment (Rule.exchange (resource cuts :: Γ) Δ A B) rfl
  | cut Γ Δ A =>
    exact Fragment.simulateCut cuts A (allowed A rfl) (Fragment.leftHole _ _) (Fragment.rightHole _ _)
  | mu Γ E =>
    exact directFragment (Rule.mu (resource cuts :: Γ) E) rfl
  | nu Γ E =>
    exact directFragment (Rule.nu (resource cuts :: Γ) E) rfl

theorem expandRule_of_direct (cuts : List Closed) (r : Rule Γ premises)
    (allowed : ∀ A, cutFormula r = some A → A ∈ cuts)
    (q : {q : Rule (resource cuts :: Γ) (premises.map (resource cuts :: ·)) // q.isCut = false})
    (same : directRule (resource cuts) r = some q) :
    expandRule cuts r allowed = directFragment q.val q.property := by
  cases r <;> simp [directRule] at same
  all_goals subst q
  all_goals rfl

theorem direct_principal (Q : Closed) (r : Rule Γ premises)
    (q : {q : Rule (Q :: Γ) (premises.map (Q :: ·)) // q.isCut = false})
    (same : directRule Q r = some q) :
    q.val.principal = r.principal.map Nat.succ := by
  cases r <;> simp [directRule] at same
  all_goals subst q
  all_goals rfl

/-- Every cut formula of a regular pre-proof is drawn from a finite list. -/
theorem finiteCutFormulas (t : Preproof) (regular : t.Regular) :
    ∃ cuts : List Closed, ∀ u r, t.node u = some r →
      ∀ A, cutFormula r.rule = some A → A ∈ cuts := by
  obtain ⟨samples, cover⟩ := regular
  let collect := fun u => (t.node u).bind (fun r => cutFormula r.rule)
  refine ⟨samples.filterMap collect, ?_⟩
  intro u r hr A hA
  obtain ⟨v, hv, hvroot, _⟩ := cover u r hr
  exact List.mem_filterMap.mpr ⟨v, hv, by simp [collect, hvroot, hA]⟩

namespace Fragment

variable {boundary : List Sequent} {Γ : Sequent}

/-- Stored finite rule and immediate subfragments at a non-hole. -/
structure Frame (boundary : List Sequent) where
  conclusion : Sequent
  premises : List Sequent
  rule : Rule conclusion premises
  cutFree : rule.isCut = false
  child : (k : Fin premises.length) → Fragment boundary (premises.get k)

def Frame.label (p : Frame boundary) : RuleInstance :=
  ⟨p.conclusion, p.premises, p.rule⟩

def head : Fragment boundary Γ → Option (Frame boundary)
  | .hole _ => none
  | .step r h ch => some ⟨_, _, r, h, ch⟩

noncomputable def frames (p : Fragment boundary Γ) : List (Frame boundary) :=
  Fragment.rec (motive := fun _ _ => List (Frame boundary))
    (fun _ => []) (fun r h child ih => ⟨_, _, r, h, child⟩ :: (List.ofFn ih).flatten) p

theorem head_mem (p : Fragment boundary Γ) (u : Frame boundary) (h : p.head = some u) :
    u ∈ p.frames := by
  cases p with
  | hole => simp [head] at h
  | step r noCut child =>
    cases h
    exact List.mem_cons_self

theorem head_conclusion (p : Fragment boundary Γ) (u : Frame boundary) (h : p.head = some u) :
    u.conclusion = Γ := by
  cases p with
  | hole => simp [head] at h
  | step r noCut child => cases h; rfl

theorem child_frames_subset (p : Fragment boundary Γ) (u : Frame boundary)
    (h : p.head = some u) (k : Fin u.premises.length) :
    ∀ s ∈ (u.child k).frames, s ∈ p.frames := by
  cases p with
  | hole => simp [head] at h
  | step r noCut child =>
    cases h
    intro s hs
    apply List.mem_cons_of_mem
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, hs⟩

theorem descend_frames_subset (p : Fragment boundary Γ) (u : Frame boundary)
    (hu : u ∈ p.frames) (k : Fin u.premises.length) :
    ∀ s ∈ (u.child k).frames, s ∈ p.frames := by
  induction p with
  | hole => simp [frames] at hu
  | @step Γ premises rule noCut child ih =>
    simp only [frames, List.mem_cons, List.mem_flatten, List.mem_ofFn] at hu
    rcases hu with same | ⟨list, ⟨port, hport⟩, hmem⟩
    · subst u
      exact child_frames_subset (.step rule noCut child) ⟨_, _, rule, noCut, child⟩ rfl k
    · change (child port).frames = list at hport
      subst list
      intro s hs
      have hp := ih port hmem s hs
      exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨port, rfl⟩, hp⟩)

@[simp] theorem head_transport (p : Fragment boundary Γ) {Δ : Sequent} (h : Γ = Δ) :
    (transport h p).head = p.head := by
  cases h
  rfl

theorem moveLeft_rooted (before middle tail : Sequent) (A : Closed)
    (p : Fragment boundary (before ++ middle ++ A :: tail)) (h : p.head ≠ none) :
    (moveLeft before middle tail A p).head ≠ none := by
  cases middle with
  | nil => simpa only [moveLeft, head_transport] using h
  | cons B middle =>
    rw [moveLeft, head_transport]
    simp [unary, head]

theorem appendToFront_rooted (A : Closed) (p : Fragment boundary (Γ ++ [A]))
    (h : p.head ≠ none) : (appendToFront A p).head ≠ none := by
  simp only [appendToFront, head_transport]
  exact moveLeft_rooted [] Γ [] A p h

theorem foldResource_rooted (cuts : List Closed)
    (p : Fragment boundary
       (Γ ++ [.plus .bot (.plus (cutAlternatives cuts)
         (.par (resource cuts) (resource cuts)))])) :
    (foldResource cuts p).head ≠ none := by
  unfold foldResource
  apply appendToFront_rooted
  simp [unary, head]

end Fragment

theorem expandRule_rooted (cuts : List Closed) (r : Rule Γ ps)
    (allowed : ∀ A, cutFormula r = some A → A ∈ cuts) :
    (expandRule cuts r allowed).head ≠ none := by
  cases r with
  | id A =>
    simpa only [expandRule, Fragment.addResource] using
      (Fragment.foldResource_rooted (boundary := []) (Γ := [A, A.dual]) cuts _)
  | one =>
    simpa only [expandRule, Fragment.addResource] using
      (Fragment.foldResource_rooted (boundary := []) (Γ := [.one]) cuts _)
  | tensor Γ Δ A B => exact Fragment.foldResource_rooted cuts _
  | cut Γ Δ A => exact Fragment.foldResource_rooted cuts _
  | top | bot | par | plusL | plusR | «with» | exchange | mu | nu =>
    simp [expandRule, directFragment, Fragment.head]

private theorem guardShift {condition : Prop} [Decidable condition] (j : Nat) :
    (if condition then some (j + 1) else none) =
      (if condition then some j else none).map Nat.succ := by
  by_cases h : condition <;> simp [h]

private theorem unaryShift (Γ : Sequent) (k j : Nat) :
    (if k = 0 ∧ j + 1 < Γ.length + 1 then some (j + 1) else none) =
      (if k = 0 ∧ j < Γ.length then some j else none).map Nat.succ := by
  simp only [Nat.add_lt_add_iff_right]
  apply guardShift

private theorem oneAuxShift (Γ : Sequent) (k j : Nat) :
    (if k = 0 ∧ j + 1 < Γ.length + 1 + 1 then some (j + 1) else none) =
      (if k = 0 ∧ j < Γ.length + 1 then some j else none).map Nat.succ := by
  simp only [Nat.add_lt_add_iff_right]
  apply guardShift

/-- Immediate ancestry is shifted by exactly one slot on every direct rule. -/
theorem direct_parent (Q : Closed) (r : Rule Γ premises)
    (q : {q : Rule (Q :: Γ) (premises.map (Q :: ·)) // q.isCut = false})
    (same : directRule Q r = some q) (port child : Nat) :
    q.val.parent port (child + 1) = (r.parent port child).map Nat.succ := by
  cases r <;> simp [directRule] at same
  all_goals subst q
  case top => rfl
  case bot Γ =>
    exact unaryShift Γ port child
  case plusL Γ _ _ =>
    exact oneAuxShift Γ port child
  case plusR Γ _ _ =>
    exact oneAuxShift Γ port child
  case mu Γ _ =>
    exact oneAuxShift Γ port child
  case nu Γ _ =>
    exact oneAuxShift Γ port child
  case par Γ _ _ =>
    simp only [Rule.parent, List.length_cons]
    have bound : child + 1 < Γ.length + 1 + 2 ↔ child < Γ.length + 2 := by omega
    have least : min (child + 1) (Γ.length + 1) = min child Γ.length + 1 := by omega
    simp only [bound, least]
    exact guardShift _
  case «with» Γ _ _ =>
    simp only [Rule.parent, List.length_cons, Nat.add_lt_add_iff_right]
    exact guardShift _
  case exchange Γ Δ _ _ =>
    simp only [Rule.parent, List.length_cons]
    have bound : child + 1 < Γ.length + 1 + 2 + Δ.length ↔
        child < Γ.length + 2 + Δ.length := by omega
    have first : child + 1 = Γ.length + 1 ↔ child = Γ.length := by omega
    have second : child + 1 = Γ.length + 1 + 1 ↔ child = Γ.length + 1 := by omega
    simp only [bound, first, second]
    by_cases valid : port = 0 ∧ child < Γ.length + 2 + Δ.length
    · simp only [valid.1, valid.2, true_and, if_true, Option.map_some']
      by_cases isFirst : child = Γ.length
      · simp [isFirst]
      · by_cases isSecond : child = Γ.length + 1
        · simp [isFirst, isSecond]
        · simp [isFirst, isSecond]
    · simp [valid]

end MuMALL.CutReduction
