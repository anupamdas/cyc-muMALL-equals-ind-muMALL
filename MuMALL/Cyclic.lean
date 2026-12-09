import MuMALL.Formula

namespace MuMALL

/-- Ordered rule instances, including the distinguished operand of an injection
and the exact places swapped by exchange. Lists retain multiplicities. -/
inductive Rule : List Closed → List (List Closed) → Type
  | id (a : Closed) : Rule [a, a.dual] []
  | one : Rule [.one] []
  | top (Γ : List Closed) : Rule (Γ ++ [.top]) []
  | bot (Γ : List Closed) : Rule (Γ ++ [.bot]) [Γ]
  | par (Γ : List Closed) (a b : Closed) :
      Rule (Γ ++ [.par a b]) [Γ ++ [a, b]]
  | tensor (Γ Δ : List Closed) (a b : Closed) :
      Rule (Γ ++ Δ ++ [.tensor a b]) [Γ ++ [a], Δ ++ [b]]
  | plusL (Γ : List Closed) (a b : Closed) :
      Rule (Γ ++ [.plus a b]) [Γ ++ [a]]
  | plusR (Γ : List Closed) (a b : Closed) :
      Rule (Γ ++ [.plus a b]) [Γ ++ [b]]
  | with (Γ : List Closed) (a b : Closed) :
      Rule (Γ ++ [.with a b]) [Γ ++ [a], Γ ++ [b]]
  | exchange (Γ Δ : List Closed) (a b : Closed) :
      Rule (Γ ++ [a, b] ++ Δ) [Γ ++ [b, a] ++ Δ]
  | cut (Γ Δ : List Closed) (a : Closed) :
      Rule (Γ ++ Δ) [Γ ++ [a], Δ ++ [a.dual]]
  | mu (Γ : List Closed) (body : Formula 1) :
      Rule (Γ ++ [.mu body]) [Γ ++ [body.instantiate (.mu body)]]
  | nu (Γ : List Closed) (body : Formula 1) :
      Rule (Γ ++ [.nu body]) [Γ ++ [body.instantiate (.nu body)]]

namespace Rule

def isCut {Γ ps} : Rule Γ ps → Bool
  | .cut .. => true
  | _ => false

/-- The principal slot in the conclusion, when the rule has one. -/
def principal {Γ ps} : Rule Γ ps → Option Nat
  | .id _ | .exchange .. | .cut .. => none
  | .one => some 0
  | .tensor Γ Δ .. => some (Γ.length + Δ.length)
  | .top Γ | .bot Γ | .par Γ .. | .plusL Γ .. | .plusR Γ ..
  | .with Γ .. | .mu Γ .. | .nu Γ .. => some Γ.length

def unarySlot (k j len : Nat) : Option Nat :=
  if k = 0 ∧ j < len then some j else none

/-- Immediate ancestry, read backwards from premise port and premise slot.
The freshly exposed cut formula has no parent. Invalid ports/slots return none. -/
def parent {Γ ps} (r : Rule Γ ps) (k j : Nat) : Option Nat :=
  match r with
  | .id _ | .one | .top _ => none
  | .bot Γ => unarySlot k j Γ.length
  | .par Γ .. =>
      if k = 0 ∧ j < Γ.length + 2 then some (min j Γ.length) else none
  | .tensor Γ Δ .. =>
      if k = 0 ∧ j < Γ.length + 1 then
        some (if j < Γ.length then j else Γ.length + Δ.length)
      else if k = 1 ∧ j < Δ.length + 1 then some (Γ.length + j) else none
  | .plusL Γ .. | .plusR Γ .. | .mu Γ .. | .nu Γ .. =>
      unarySlot k j (Γ.length + 1)
  | .with Γ .. => if k < 2 ∧ j < Γ.length + 1 then some j else none
  | .exchange Γ Δ .. =>
      if k = 0 ∧ j < Γ.length + 2 + Δ.length then
        some (if j = Γ.length then j + 1 else if j = Γ.length + 1 then j - 1 else j)
      else none
  | .cut Γ Δ .. =>
      if k = 0 ∧ j < Γ.length then some j
      else if k = 1 ∧ j < Δ.length then some (Γ.length + j) else none

theorem parent_exists {Γ ps : _} (r : Rule Γ ps) (noCut : r.isCut = false)
    {k j : Nat} {Δ : List Closed} (premise : ps[k]? = some Δ) (hj : j < Δ.length) :
    ∃ i, r.parent k j = some i ∧ i < Γ.length := by
  cases r <;> cases k with
  | zero =>
    all_goals simp [isCut] at noCut
    all_goals simp at premise
    all_goals subst Δ
    all_goals try simp at hj
    all_goals first
      | solve | simp [parent, unarySlot, hj]
      | solve | simp [parent, unarySlot, hj]; omega
      | solve | simp [parent, hj]; exact Nat.lt_succ_of_le (Nat.min_le_right _ _)
      | solve | simp [parent, hj]; split <;> omega
      | rename_i G D _ _
        have hj' : j < G.length + 2 + D.length := by omega
        simp [parent, hj']
        split
        · omega
        · split <;> omega
  | succ k =>
    all_goals cases k with
    | zero =>
      all_goals simp [isCut] at noCut
      all_goals simp at premise
      all_goals subst Δ
      all_goals try simp at hj
      all_goals simp [parent, unarySlot, hj]
      all_goals omega
    | succ k =>
      all_goals simp [isCut] at noCut
      all_goals simp at premise

end Rule

/-- A node label for a nonwellfounded pre-proof. Its immediate premise
sequents are part of its rule instance, not inferred by formula equality. -/
structure RuleInstance where
  conclusion : List Closed
  premises : List (List Closed)
  rule : Rule conclusion premises

/-- A rooted, ordered nonwellfounded derivation in address form. Extending an
address by a natural number chooses that premise port. -/
structure Preproof where
  node : List Nat → Option RuleInstance
  root : RuleInstance
  atRoot : node [] = some root
  children : ∀ (u : List Nat) (k : Nat),
    (node (u ++ [k])).map RuleInstance.conclusion =
      (node u).bind (fun r => r.premises[k]?)

namespace Preproof

def subtree (t : Preproof) (u : List Nat) : List Nat → Option RuleInstance :=
  fun v => t.node (u ++ v)

/-- This is finiteness of distinct labelled subproofs, expressed via a finite
cover by actual addresses. There is no choice of back-links in the statement. -/
def Regular (t : Preproof) : Prop :=
  ∃ samples : List (List Nat), ∀ u r, t.node u = some r →
    ∃ v ∈ samples, t.node v = some r ∧ t.subtree u = t.subtree v

def CutFree (t : Preproof) : Prop :=
  ∀ u r, t.node u = some r → r.rule.isCut = false

def address (port : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => address port n ++ [port n]

structure Branch (t : Preproof) where
  port : Nat → Nat
  label : Nat → RuleInstance
  follows : ∀ n, t.node (address port n) = some (label n)

namespace Branch

theorem premise {t : Preproof} (b : Branch t) (n : Nat) :
    (b.label n).premises[b.port n]? = some (b.label (n + 1)).conclusion := by
  have h := t.children (address b.port n) (b.port n)
  rw [b.follows n] at h
  change (t.node (address b.port (n + 1))).map _ = _ at h
  rw [b.follows (n + 1)] at h
  exact h.symm

theorem parent_exists {t : Preproof} (b : Branch t) (cutFree : t.CutFree)
    (n j : Nat) (hj : j < (b.label (n + 1)).conclusion.length) :
    ∃ i, (b.label n).rule.parent (b.port n) j = some i ∧
      i < (b.label n).conclusion.length :=
  (b.label n).rule.parent_exists (cutFree _ _ (b.follows n)) (b.premise n) hj

end Branch

/-- A thread may start at any finite depth. Bounds and ancestral steps
apply starting at that time. -/
structure Thread {t : Preproof} (b : Branch t) (start : Nat) where
  slot : Nat → Nat
  bounded : ∀ n, start ≤ n → slot n < (b.label n).conclusion.length
  ancestor : ∀ n, start ≤ n →
    (b.label n).rule.parent (b.port n) (slot (n + 1)) = some (slot n)

namespace Thread

def atFormula {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) (n : Nat) : Option Closed :=
  (b.label n).conclusion[τ.slot n]?

def principalAt {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) (n : Nat) : Prop :=
  (b.label n).rule.principal = some (τ.slot n)

def recurring {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) (a : Closed) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ k ≤ n ∧ τ.atFormula n = some a

def infinitelyPrincipal {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ k ≤ n ∧ τ.principalAt n

/-- Prepend one ancestor to a thread along a cut-free branch. The continuation
after its old start is exactly the original occurrence sequence. -/
theorem extendOne {t : Preproof} {b : Branch t} (h : t.CutFree) {k : Nat}
    (τ : Thread b (k + 1)) :
    ∃ σ : Thread b k, ∀ n, k + 1 ≤ n → σ.slot n = τ.slot n := by
  obtain ⟨i, hi, hlen⟩ := b.parent_exists h k (τ.slot (k + 1))
    (τ.bounded (k + 1) (Nat.le_refl _))
  let s := fun n => if n = k then i else τ.slot n
  have hs : ∀ n, k + 1 ≤ n → s n = τ.slot n := by
    intro n hn
    have : n ≠ k := by omega
    simp [s, this]
  refine ⟨⟨s, ?_, ?_⟩, hs⟩
  · intro n hn
    by_cases hn' : n = k
    · simpa [s, hn'] using hlen
    · rw [hs n (by omega)]
      exact τ.bounded n (by omega)
  · intro n hn
    by_cases hn' : n = k
    · subst n
      rw [hs (k + 1) (Nat.le_refl _)]
      simpa [s] using hi
    · rw [hs n (by omega), hs (n + 1) (by omega)]
      exact τ.ancestor n (by omega)

theorem extendToRoot {t : Preproof} {b : Branch t} (h : t.CutFree) {k : Nat}
    (τ : Thread b k) :
    ∃ σ : Thread b 0, ∀ n, k ≤ n → σ.slot n = τ.slot n := by
  induction k with
  | zero => exact ⟨τ, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨ρ, hρ⟩ := extendOne h τ
    obtain ⟨σ, hσ⟩ := ih ρ
    exact ⟨σ, fun n hn => (hσ n (by omega)).trans (hρ n hn)⟩

theorem recurring_iff_of_tail {t : Preproof} {b : Branch t} {k l : Nat}
    {τ : Thread b k} {σ : Thread b l}
    (h : ∀ n, max k l ≤ n → τ.slot n = σ.slot n) (a : Closed) :
    τ.recurring a ↔ σ.recurring a := by
  constructor <;> intro hr N
  · obtain ⟨n, hn, _, hval⟩ := hr (max N (max k l))
    exact ⟨n, by omega, by omega, by simpa [atFormula, h n (by omega)] using hval⟩
  · obtain ⟨n, hn, _, hval⟩ := hr (max N (max k l))
    exact ⟨n, by omega, by omega, by simpa [atFormula, h n (by omega)] using hval⟩

theorem infinitelyPrincipal_iff_of_tail {t : Preproof} {b : Branch t} {k l : Nat}
    {τ : Thread b k} {σ : Thread b l}
    (h : ∀ n, max k l ≤ n → τ.slot n = σ.slot n) :
    τ.infinitelyPrincipal ↔ σ.infinitelyPrincipal := by
  constructor <;> intro hp N
  · obtain ⟨n, hn, _, hv⟩ := hp (max N (max k l))
    exact ⟨n, by omega, by omega, by simpa [principalAt, h n (by omega)] using hv⟩
  · obtain ⟨n, hn, _, hv⟩ := hp (max N (max k l))
    exact ⟨n, by omega, by omega, by simpa [principalAt, h n (by omega)] using hv⟩

end Thread

end Preproof

end MuMALL
