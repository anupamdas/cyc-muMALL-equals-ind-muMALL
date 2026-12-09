import MuMALL.HESGrouping
import MuMALL.ProfileLanguage

/-! Reading a priority-sorted catalogue as the consecutive equal-priority
blocks of a common priority range. -/

namespace MuMALL.Profile.StateCatalogue

variable {S : Type}

def atPriority (priority : S → Nat) (states : List S) (k : Nat) : List S :=
  states.filter (fun s => decide (priority s = k))

theorem mem_atPriority {priority : S → Nat} {states : List S} {k : Nat} {s : S} :
    s ∈ atPriority priority states k ↔ s ∈ states ∧ priority s = k := by
  simp [atPriority]

private theorem partitionLargest (priority : S → Nat) (k : Nat) :
    ∀ (xs : List S), xs.Pairwise (fun a b => priority a ≤ priority b) →
      (∀ x ∈ xs, priority x ≤ k) →
      xs.filter (fun x => decide (priority x < k)) ++ atPriority priority xs k = xs
  | [], _, _ => rfl
  | x :: xs, hs, hle => by
    have hx := hle x (by simp)
    have ht : ∀ y ∈ xs, priority y ≤ k := fun y h => hle y (by simp [h])
    have htSorted := (List.pairwise_cons.mp hs).2
    by_cases hlt : priority x < k
    · have hn : priority x ≠ k := Nat.ne_of_lt hlt
      simp only [List.filter_cons, decide_eq_true_eq, hlt, if_true, atPriority, hn, if_false,
        List.cons_append]
      exact congrArg (List.cons x) (partitionLargest priority k xs htSorted ht)
    · have heq : priority x = k := by omega
      have hall : ∀ y ∈ x :: xs, priority y = k := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact heq
        · have hyx := (List.pairwise_cons.mp hs).1 y hy
          have hyk := ht y hy
          omega
      have lower : (x :: xs).filter (fun y => decide (priority y < k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp [hall y hy]
      have upper : (x :: xs).filter (fun y => decide (priority y = k)) = x :: xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp [hall y hy]
      rw [atPriority, lower, upper, List.nil_append]

theorem concat_priority_filters (priority : S → Nat) :
    ∀ (bound : Nat) (states : List S),
      states.Pairwise (fun x y => priority x ≤ priority y) →
      (∀ s ∈ states, priority s < bound) →
      (List.range bound).flatMap (atPriority priority states) = states
  | 0, [], _, _ => rfl
  | 0, x :: xs, _, hb => False.elim (Nat.not_lt_zero _ (hb x (by simp)))
  | n + 1, states, hs, hb => by
    let lo := states.filter (fun s => decide (priority s < n))
    have hlo (s : S) (h : s ∈ lo) : priority s < n := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp h).2
    have hsort : lo.Pairwise (fun x y => priority x ≤ priority y) :=
      hs.sublist List.filter_sublist
    have hlower := concat_priority_filters priority n lo hsort hlo
    have hpreserve (k : Nat) (hk : k < n) :
        atPriority priority states k = atPriority priority lo k := by
      unfold atPriority lo
      rw [List.filter_filter]
      apply congrArg (fun p => List.filter p states)
      funext s
      by_cases h : priority s = k
      · simp [h, hk]
      · simp [h]
    have heq : (List.range n).flatMap (atPriority priority states) =
        (List.range n).flatMap (atPriority priority lo) := by
      simp only [List.flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro k h
      exact hpreserve k (List.mem_range.mp h)
    rw [List.range_succ, List.flatMap_append, heq, hlower]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      partitionLargest priority n states hs
        (fun s h => Nat.le_of_lt_succ (hb s h))

def priorityBlock (priority : S → Nat) (states : List S) (k : Nat) :
    HES.HomogeneousBlock where
  sign := signAt k
  count := (atPriority priority states k).length

def priorityBlocks (priority : S → Nat) (states : List S) (bound : Nat) :
    List HES.HomogeneousBlock :=
  (List.range bound).map (priorityBlock priority states)

theorem signs_atPriority (priority : S → Nat) (states : List S) (k : Nat) :
    (atPriority priority states k).map (fun s => signAt (priority s)) =
      (priorityBlock priority states k).signs := by
  change (atPriority priority states k).map (fun s => signAt (priority s)) =
    List.replicate (atPriority priority states k).length (signAt k)
  rw [← List.map_const]
  apply List.map_congr_left
  intro s hs
  rw [(mem_atPriority.mp hs).2]
  rfl

private theorem expand_priority_list (priority : S → Nat) (states : List S) (ks : List Nat) :
    HES.expandBlocks (ks.map (priorityBlock priority states)) =
      (ks.flatMap (atPriority priority states)).map (fun s => signAt (priority s)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, HES.expandBlocks, List.flatMap_cons, List.map_append]
    rw [signs_atPriority, ih]

/-- The ordinary sign list of the catalogue splits into its priority blocks
over any finite range containing all priorities. -/
theorem signs_priorityBlocks {priority : S → Nat} (c : StateCatalogue S priority)
    (bound : Nat) (hb : ∀ s, priority s < bound) :
    HES.expandBlocks (priorityBlocks priority c.states bound) = c.signs := by
  unfold priorityBlocks signs
  rw [expand_priority_list, concat_priority_filters priority bound c.states c.sorted
    (fun s _ => hb s)]

end MuMALL.Profile.StateCatalogue
