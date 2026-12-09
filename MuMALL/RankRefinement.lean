import MuMALL.Persistence

/-! A deterministic tie-break for equal monitor priorities. It preserves
the sign of the least recurrent priority on any branch. -/

namespace MuMALL.Persistence

def refinedRank (width priority index : Nat) : Nat :=
  2 * (priority * width + index) + priority % 2

@[simp] theorem refinedRank_parity (width priority index : Nat) :
    refinedRank width priority index % 2 = priority % 2 := by
  unfold refinedRank
  omega

theorem refinedRank_lt {width p q i j : Nat} (h : p < q) (hi : i < width) :
    refinedRank width p i < refinedRank width q j := by
  have mul := Nat.mul_le_mul_right width (show p + 1 ≤ q by omega)
  rw [Nat.add_mul, Nat.one_mul] at mul
  have pp := Nat.mod_lt p (by decide : 0 < 2)
  have pq := Nat.zero_le (q % 2)
  unfold refinedRank
  omega

theorem refinedRank_inj {width p q i j : Nat}
    (hi : i < width) (hj : j < width)
    (eq : refinedRank width p i = refinedRank width q j) : p = q ∧ i = j := by
  have samePri : p = q := by
    rcases Nat.lt_trichotomy p q with less | h | more
    · exact False.elim ((Nat.ne_of_lt (refinedRank_lt less hi)) eq)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (refinedRank_lt more hj)) eq.symm)
  subst q
  unfold refinedRank at eq
  exact ⟨rfl, by omega⟩

private theorem exists_minimum {Q : Nat → Prop} (h : ∃ n, Q n) :
    ∃ n, Q n ∧ ∀ m, Q m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases h : ∃ m < n, Q m
    · obtain ⟨m, lt, hm⟩ := h
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => h ⟨m, lt, hm⟩)⟩

universe u v w x

variable {Vertex : Type u} {Step : Type v} {Role : Type w} {Value : Type x}
variable {P : Premises Vertex Step} (D : Equations P Role Value)

def Equations.refinePriority (width : Nat) (index : Vertex → Nat) : Equations P Role Value :=
  { D with rank := fun t r => refinedRank width (D.rank t r) (index t) }

theorem Equations.refined_injective {width : Nat} {index : Vertex → Nat}
    (bounds : ∀ t, index t < width) (distinct : ∀ {t u}, index t = index u → t = u) :
    ∀ r t u, (D.refinePriority width index).rank t r =
      (D.refinePriority width index).rank u r → t = u := by
  intro r t u h
  exact distinct (refinedRank_inj (bounds t) (bounds u) h).2

theorem Equations.refined_greatest_parity (width : Nat) (index : Vertex → Nat)
    (sign : ∀ t r, D.greatest t r → D.rank t r % 2 = 0) :
    ∀ t r, (D.refinePriority width index).greatest t r →
      (D.refinePriority width index).rank t r % 2 = 0 := by
  intro t r good
  simpa only [Equations.refinePriority, refinedRank_parity] using sign t r good

/-- A strictly increasing change to distinct raw priorities preserves
the branch hypothesis. It can freely distinguish ties within each priority. -/
theorem Equations.changedRank_progress (rank : Vertex → Role → Nat)
    (strict : ∀ t u r, D.rank t r < D.rank u r → rank t r < rank u r)
    (sign : ∀ t u r, D.rank t r = D.rank u r → D.greatest t r → D.greatest u r)
    (raw : D.progress) : ({ D with rank := rank } : Equations P Role Value).progress := by
  intro t b
  obtain ⟨r, z, stays, rec, greatest, min⟩ := raw t b
  let recurs (v : Vertex) := InfinitelyOften (fun n => P.source (b.step n) = v)
  have existsRank : ∃ i, ∃ v, recurs v ∧ rank v r = i :=
    ⟨rank z r, z, rec, rfl⟩
  obtain ⟨i, ⟨candidate, recurring, hval⟩, best⟩ := exists_minimum existsRank
  have least : ∀ v, recurs v → rank candidate r ≤ rank v r := by
    intro v hv
    exact hval ▸ best (rank v r) ⟨v, hv, rfl⟩
  have hraw := min candidate recurring
  have reverse : D.rank candidate r ≤ D.rank z r :=
    Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (least z rec) (strict z candidate r h))
  exact ⟨r, candidate, stays, recurring, sign z candidate r (Nat.le_antisymm hraw reverse) greatest,
    least⟩

/-- Reordering equally ranked coordinates preserves the branch hypothesis
provided greatest/least sign depends only on the original priority. -/
theorem Equations.refined_progress (width : Nat) (index : Vertex → Nat)
    (bounds : ∀ t, index t < width)
    (sign : ∀ t u r, D.rank t r = D.rank u r → D.greatest t r → D.greatest u r)
    (raw : D.progress) : (D.refinePriority width index).progress :=
  D.changedRank_progress _ (fun t _ _ lt => refinedRank_lt lt (bounds t)) sign raw

end MuMALL.Persistence
