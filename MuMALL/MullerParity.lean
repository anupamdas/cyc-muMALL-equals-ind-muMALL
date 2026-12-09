import MuMALL.Monitor

/-! Deterministic Muller tests reduce to deterministic parity tests by
a latest-appearance record. The record stores the rank of each state
in recency order. Smaller ranks are more recent. -/

namespace MuMALL.Monitor

universe u

private def assignments (n : Nat) (xs : List α) : List (Fin n → α) :=
  match n with
  | 0 => [Fin.elim0]
  | n + 1 =>
    xs.flatMap (fun a => (assignments n xs).map (fun f => Fin.cases a f))

private theorem mem_assignments (xs : List α) (all : ∀ x, x ∈ xs)
    (n : Nat) (f : Fin n → α) : f ∈ assignments n xs := by
  induction n with
  | zero =>
    simp only [assignments, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, all _, fun i => f i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

structure Muller (Letter : Type u) where
  count : Nat
  initial : Fin count
  step : Fin count → Letter → Fin count
  designated : (Fin count → Prop) → Prop

namespace Muller

variable {Letter : Type u}

def run (m : Muller Letter) (w : Nat → Letter) : Nat → Fin m.count
  | 0 => m.initial
  | n + 1 => m.step (run m w n) (w n)

def Accepts (m : Muller Letter) (w : Nat → Letter) : Prop :=
  m.designated (fun x => Recurrent (fun n => m.run w n = x))

abbrev Rank (n : Nat) := Fin n → Fin n

private def move (f : Rank n) (x y : Fin n) : Fin n :=
  if h : y = x then ⟨0, Nat.zero_lt_of_lt x.isLt⟩
  else if hlt : (f y).val < (f x).val then
    ⟨(f y).val + 1, Nat.lt_of_le_of_lt (by omega) (f x).isLt⟩
  else f y

private theorem move_injective {f : Rank n}
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) (x : Fin n) :
    ∀ ⦃y z⦄, move f x y = move f x z → y = z := by
  intro y z h
  by_cases hy : y = x
  · subst y
    by_cases hz : z = x
    · exact hz.symm
    · have hlt : (f z).val < (f x).val ∨ (f x).val ≤ (f z).val := Nat.lt_or_ge ..
      have hnz : (f x).val ≠ (f z).val := by
        intro he
        exact hz ((hf (Fin.ext he)).symm)
      have hv : (move f x x).val = (move f x z).val := congrArg Fin.val h
      rcases hlt with hlt | hge
      · simp [move, hz, hlt] at hv
      · simp [move, hz, show ¬ (f z).val < (f x).val by omega] at hv
        omega
  · by_cases hz : z = x
    · subst z
      have hlt : (f y).val < (f x).val ∨ (f x).val ≤ (f y).val := Nat.lt_or_ge ..
      have hny : (f x).val ≠ (f y).val := by
        intro he
        exact hy ((hf (Fin.ext he)).symm)
      have hv : (move f x y).val = (move f x x).val := congrArg Fin.val h
      rcases hlt with hlt | hge
      · simp [move, hy, hlt] at hv
      · simp [move, hy, show ¬ (f y).val < (f x).val by omega] at hv
        omega
    · have hv : (move f x y).val = (move f x z).val := congrArg Fin.val h
      have hyx : (f y).val ≠ (f x).val := fun e => hy (hf (Fin.ext e))
      have hzx : (f z).val ≠ (f x).val := fun e => hz (hf (Fin.ext e))
      by_cases hyl : (f y).val < (f x).val <;>
        by_cases hzl : (f z).val < (f x).val <;>
        simp [move, hy, hz, hyl, hzl] at hv
      all_goals
        first
        | exact hf (Fin.ext (by omega))
        | omega

private theorem move_preserves_prefix (f : Rank n) (x y : Fin n) {k : Nat}
    (hx : (f x).val ≤ k) : (move f x y).val ≤ k ↔ (f y).val ≤ k := by
  by_cases he : y = x
  · subst y
    simp [move, hx]
  · by_cases hh : (f y).val < (f x).val <;> simp [move, he, hh] <;> omega

private theorem move_nondecreasing (f : Rank n) {x y : Fin n} (hne : y ≠ x) :
    (f y).val ≤ (move f x y).val := by
  by_cases h : (f y).val < (f x).val <;> simp [move, hne, h]

private theorem move_increases (f : Rank n) {x y : Fin n} (hne : y ≠ x)
    (h : (f y).val < (f x).val) :
    (f y).val < (move f x y).val := by
  simp [move, hne, h]

private theorem mono_stabilizes (v : Nat → Nat) (cutoff cap : Nat)
    (hle : ∀ n, cutoff ≤ n → v n ≤ cap)
    (hm : ∀ n, cutoff ≤ n → v n ≤ v (n + 1)) :
    ∃ i, cutoff ≤ i ∧ ∀ j, i ≤ j → v j = v i := by
  have sorted : ∀ i j, cutoff ≤ i → i ≤ j → v i ≤ v j := by
    intro i j hk hij
    have by_add : ∀ t, v i ≤ v (i+t) := by
      intro t
      induction t with
      | zero => exact Nat.le_refl _
      | succ t ih =>
        exact Nat.le_trans ih (hm (i + t) (by omega))
    simpa only [Nat.add_sub_of_le hij] using by_add (j-i)
  classical
  induction cap generalizing cutoff with
  | zero => exact ⟨cutoff, Nat.le_refl _, fun j hj => by
      have h1 := hle j hj
      have h2 := hle cutoff (Nat.le_refl _)
      omega⟩
  | succ cap ih =>
    by_cases he : ∃ i, cutoff ≤ i ∧ v i = cap + 1
    · obtain ⟨i, hc, hv⟩ := he
      refine ⟨i, hc, fun j hj => ?_⟩
      have h1 := sorted i j hc hj
      have h2 := hle j (Nat.le_trans hc hj)
      omega
    · apply ih cutoff
      · intro n hn
        have hh := hle n hn
        have hne : v n ≠ cap + 1 := fun e => he ⟨n, hn, e⟩
        omega
      · exact hm
      · exact sorted

private def ranks (m : Muller Letter) (w : Nat → Letter) : Nat → Rank m.count
  | 0 => id
  | n + 1 => move (ranks m w n) (m.run w (n + 1))

private theorem ranks_injective (m : Muller Letter) (w : Nat → Letter) (i : Nat) :
    ∀ ⦃x y⦄, ranks m w i x = ranks m w i y → x = y := by
  induction i with
  | zero => intro x y h; exact h
  | succ i ih => exact move_injective ih (m.run w (i+1))

private def hitRank (m : Muller Letter) (w : Nat → Letter) (i : Nat) : Nat :=
  (ranks m w i (m.run w (i + 1))).val

private def Prefix (m : Muller Letter) (w : Nat → Letter) (i k : Nat) (x : Fin m.count) :=
  (ranks m w i x).val ≤ k

private theorem prefix_stable (m : Muller Letter) (w : Nat → Letter) (i k : Nat)
    (h : ∀ j, i ≤ j → hitRank m w j ≤ k) (x : Fin m.count) :
    ∀ j, i ≤ j → (Prefix m w j k x ↔ Prefix m w i k x) := by
  have by_add : ∀ t, Prefix m w (i + t) k x ↔ Prefix m w i k x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (move_preserves_prefix _ _ x (h (i+t) (by omega))).trans ih
  intro j hj
  simpa only [Nat.add_sub_of_le hj] using by_add (j-i)

private theorem recurrent_prefix_eq (m : Muller Letter) (w : Nat → Letter)
    (i k : Nat) (hupper : ∀ j, i ≤ j → hitRank m w j ≤ k)
    (hrec : Recurrent (fun n => hitRank m w n = k)) :
    (fun x => Recurrent (fun n => m.run w n = x)) =
      (fun x => Prefix m w i k x) := by
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨j, hj, he⟩ := hx (i + 1)
    have hji : i ≤ j - 1 := by omega
    apply (prefix_stable m w i k hupper x (j-1) hji).mp
    unfold Prefix
    have hv := hupper (j-1) hji
    unfold hitRank at hv
    have hs : j - 1 + 1 = j := by omega
    rw [hs, he] at hv
    exact hv
  · intro hx
    classical
    apply Classical.byContradiction
    intro hn
    obtain ⟨j, hj⟩ := (not_recurrent_iff _).mp hn
    have hpres : ∀ n, i ≤ n → (ranks m w n x).val ≤ k :=
      fun n hn => (prefix_stable m w i k hupper x n hn).mpr hx
    obtain ⟨l, hl, hconstant⟩ := mono_stabilizes (fun n => (ranks m w n x).val)
      (max i j) k
      (fun n hn => hpres n (by omega))
      (fun n hn => move_nondecreasing _ (fun he => hj (n+1) (by omega) he.symm))
    obtain ⟨n, hnl, hnrec⟩ := hrec l
    have hi : i ≤ n := by omega
    have hne : x ≠ m.run w (n+1) :=
      fun he => hj (n+1) (by omega) he.symm
    have hlte : (ranks m w n x).val < (ranks m w n (m.run w (n+1))).val := by
      have hval := hpres n hi
      have hneq : (ranks m w n x).val ≠ (ranks m w n (m.run w (n+1))).val :=
        fun he => hne (ranks_injective m w n (Fin.ext he))
      unfold hitRank at hnrec
      omega
    have hinc : (ranks m w n x).val < (ranks m w (n+1) x).val :=
      move_increases _ hne hlte
    have h0 := hconstant n hnl
    have h1 := hconstant (n+1) (by omega)
    simp only at h0 h1
    omega

private theorem greatest_recurrent_of_bound (f : Nat → Nat)
    (hex : ∃ k, Recurrent (fun n => f n = k)) (cap : Nat)
    (hbound : ∀ k, Recurrent (fun n => f n = k) → k ≤ cap) :
    ∃ k, Recurrent (fun n => f n = k) ∧
      ∀ j, Recurrent (fun n => f n = j) → j ≤ k := by
  classical
  induction cap with
  | zero =>
    obtain ⟨k, hk⟩ := hex
    have he := hbound k hk
    exact ⟨k, hk, fun j hj => by have hb := hbound j hj; omega⟩
  | succ cap ih =>
    by_cases he : Recurrent (fun n => f n = cap + 1)
    · exact ⟨cap + 1, he, hbound⟩
    · apply ih
      intro j hj
      have hb := hbound j hj
      have hjne : j ≠ cap + 1 := by
        intro h
        subst j
        exact he hj
      omega

private theorem hitRank_finite (m : Muller Letter) (w : Nat → Letter) :
    ∃ k, k < m.count ∧ Recurrent (fun n => hitRank m w n = k) ∧
      ∃ cutoff, ∀ n, cutoff ≤ n → hitRank m w n ≤ k := by
  let f := hitRank m w
  have hbound : ∀ i, f i < m.count := fun _ => Fin.isLt _
  have hrange : ∀ i, f i ∈ List.range m.count := fun i => List.mem_range.mpr (hbound i)
  obtain ⟨q, _, hq⟩ := recurrent_of_finite_range f (List.range m.count) hrange
  obtain ⟨k, hk, hmax⟩ := greatest_recurrent_of_bound f ⟨q, hq⟩ m.count
    (fun j hj => by obtain ⟨i, _, he⟩ := hj 0; exact Nat.le_of_lt (he ▸ hbound i))
  have hkBound : k < m.count := by
    obtain ⟨i, _, he⟩ := hk 0
    exact he ▸ hbound i
  have hnone : ∀ j ∈ List.range m.count, ¬ Recurrent (fun n => f n = j ∧ k < j) := by
    intro j _ hj
    have hj' : Recurrent (fun n => f n = j) := by
      intro n
      obtain ⟨i, hi, he, _⟩ := hj n
      exact ⟨i, hi, he⟩
    have hjle := hmax j hj'
    obtain ⟨i, hi, he, hlt⟩ := hj 0
    omega
  obtain ⟨cutoff, hc⟩ := finite_cutoff (List.range m.count) (fun j n => f n = j ∧ k < j)
    hnone
  refine ⟨k, hkBound, hk, cutoff, ?_⟩
  intro i hi
  have hh := hc (f i) (hrange i) i hi
  have hf : f i ≤ k := by
    by_cases h : k < f i
    · exact False.elim (hh ⟨rfl, h⟩)
    · omega
  exact hf

private noncomputable def indication (p : Prop) : Nat :=
  @ite Nat p (Classical.propDecidable p) 0 1

private theorem indication_le (p : Prop) : indication p ≤ 1 := by
  unfold indication
  split <;> omega

private theorem indication_parity (p : Prop) (n : Nat) :
    (2 * n + indication p) % 2 = 0 ↔ p := by
  rw [Nat.mul_add_mod]
  unfold indication
  split <;> simp_all

private structure Record (n : Nat) where
  current : Fin n
  order : Rank n
  tag : Fin (2 * n + 2)

private def enumFin (n : Nat) : List (Fin n) := List.ofFn id

private theorem mem_enumFin (n : Nat) (i : Fin n) : i ∈ enumFin n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private def records (n : Nat) : List (Record n) :=
  (enumFin n).flatMap (fun current =>
    (assignments n (enumFin n)).flatMap (fun order =>
      (enumFin (2*n+2)).map (fun tag => ⟨current, order, tag⟩)))

private theorem mem_records (n : Nat) (s : Record n) : s ∈ records n := by
  rcases s with ⟨q, f, k⟩
  simp only [records, List.mem_flatMap, List.mem_map]
  exact ⟨q, mem_enumFin _ _, f, mem_assignments _ (mem_enumFin n) n f, k, mem_enumFin _ _, rfl⟩

private noncomputable def recordStep (m : Muller Letter) (s : Record m.count)
    (letter : Letter) : Record m.count :=
  let q := m.step s.current letter
  let k := (s.order q).val
  let b := indication (m.designated (fun x => (s.order x).val ≤ k))
  ⟨q, move s.order q, ⟨2 * (m.count-k) + b, by
    have hb := indication_le (m.designated (fun x => (s.order x).val ≤ k))
    omega⟩⟩

/-- Latest-appearance-record conversion to least-priority parity acceptance. -/
noncomputable def toDPA (m : Muller Letter) : DPA Letter where
  State := Record m.count
  states := records m.count
  exhaustive := mem_records m.count
  initial := ⟨m.initial, id, ⟨0, by omega⟩⟩
  step := recordStep m
  priority s := s.tag.val

private theorem run_projections (m : Muller Letter) (w : Nat → Letter) (n : Nat) :
    let s := m.toDPA.runFrom m.toDPA.initial w n
    s.current = m.run w n ∧ s.order = ranks m w n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hc := ih.1
    have ho := ih.2
    change (m.toDPA.runFrom m.toDPA.initial w n).current = m.run w n at hc
    change (m.toDPA.runFrom m.toDPA.initial w n).order = ranks m w n at ho
    let s := m.toDPA.runFrom m.toDPA.initial w n
    change m.step s.current (w n) = m.run w (n+1) ∧
      move s.order (m.step s.current (w n)) = ranks m w (n+1)
    change s.current = m.run w n at hc
    change s.order = ranks m w n at ho
    rw [hc, ho]
    exact ⟨rfl, rfl⟩

private theorem run_priority (m : Muller Letter) (w : Nat → Letter) (n : Nat) :
    m.toDPA.priorities m.toDPA.initial w (n+1) =
      2 * (m.count - hitRank m w n) +
        indication (m.designated (fun x => Prefix m w n (hitRank m w n) x)) := by
  have hc := (run_projections m w n).1
  have ho := (run_projections m w n).2
  change (m.toDPA.runFrom m.toDPA.initial w n).current = m.run w n at hc
  change (m.toDPA.runFrom m.toDPA.initial w n).order = ranks m w n at ho
  change 2 * (m.count - ((m.toDPA.runFrom m.toDPA.initial w n).order
    (m.step (m.toDPA.runFrom m.toDPA.initial w n).current (w n))).val) + _ = _
  rw [hc, ho]
  rfl

theorem accepts_toDPA (m : Muller Letter) (w : Nat → Letter) :
    m.toDPA.Accepts w ↔ m.Accepts w := by
  obtain ⟨k, hkl, hrec, i, hupper⟩ := hitRank_finite m w
  let p := indication (m.Accepts w)
  let tag := 2 * (m.count - k) + p
  let priority := m.toDPA.priorities m.toDPA.initial w
  have hplateau : ∀ n, i ≤ n → hitRank m w n = k →
      indication (m.designated (fun x => Prefix m w n (hitRank m w n) x)) = p := by
    intro n hn he
    have hPrefix : (fun x => Prefix m w n k x) = (fun x => Prefix m w i k x) :=
      funext (fun x => propext (prefix_stable m w i k hupper x n hn))
    have hInf := recurrent_prefix_eq m w i k hupper hrec
    rw [he, hPrefix, ← hInf]
    rfl
  have htag : LeastRecurrent priority tag := by
    constructor
    · intro j
      obtain ⟨n, hn, he⟩ := hrec (max i j)
      refine ⟨n+1, by omega, ?_⟩
      change m.toDPA.priorities m.toDPA.initial w (n+1) = tag
      rw [run_priority, hplateau n (by omega) he, he]
    · intro j hj
      obtain ⟨n, hn, he⟩ := hj (i+1)
      have hs : n-1+1 = n := by omega
      have hn' : i ≤ n-1 := by omega
      have hval := hupper (n-1) hn'
      change m.toDPA.priorities m.toDPA.initial w n = j at he
      rw [← hs, run_priority] at he
      by_cases hk : hitRank m w (n-1) = k
      · rw [hplateau (n-1) hn' hk, hk] at he
        exact Nat.le_of_eq he
      · have hb := indication_le (m.Accepts w)
        unfold tag p
        omega
  have hpar := indication_parity (m.Accepts w) (m.count-k)
  constructor
  · rintro ⟨j, hj, hje⟩
    have he := htag.unique hj
    subst j
    exact hpar.mp hje
  · intro h
    exact ⟨tag, htag, hpar.mpr h⟩

end Muller
end MuMALL.Monitor
