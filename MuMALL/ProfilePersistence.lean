import MuMALL.Persistence
import MuMALL.ProofOrder

/-! Specialization of the persistence induction to the finitary sequent
calculus. A profile solver supplies its hierarchy equations and the
coinduction property. The contextual coinvariant is built in the syntactic proof order. -/

namespace MuMALL.ProfilePersistence

open Persistence

universe u v w

variable {Vertex : Type u} {Step : Type v} {Role : Type w}

def lawfulRows (roles : Vertex → List Role)
    (t : Vertex) (row : Role → ProofOrder) : Prop :=
  ProofOrder.derivable ((roles t).map row)

def contextCoinvariant [DecidableEq Role] (roles : Vertex → List Role)
    (t : Vertex) (row : Role → ProofOrder) (r : Role) : ProofOrder :=
  (ProofOrder.parList (((roles t).erase r).map row)).dual

theorem contextual_coin [DecidableEq Role] (roles : Vertex → List Role)
    (t : Vertex) (row : Role → ProofOrder) (r : Role) (c : ProofOrder)
    (hnodup : (roles t).Nodup) (hr : r ∈ roles t) :
    lawfulRows roles t (replace row r c) ↔ contextCoinvariant roles t row r ≤ c := by
  let R := (roles t).erase r
  have perm : (roles t).Perm (R ++ [r]) :=
    (List.perm_cons_erase hr).trans (List.perm_append_comm (l₁ := [r]) (l₂ := R))
  have mapPerm := perm.map (replace row r c)
  have same : R.map (replace row r c) = R.map row := by
    apply List.map_congr_left
    intro i hi
    apply replace_other
    intro eq
    exact hnodup.not_mem_erase (eq ▸ hi)
  rw [List.map_append, List.map_cons, List.map_nil, replace_same, same] at mapPerm
  have equiv : lawfulRows roles t (replace row r c) ↔ ProofOrder.derivable (R.map row ++ [c]) := ⟨ProofOrder.derivable_perm mapPerm, ProofOrder.derivable_perm mapPerm.symm⟩
  exact equiv.trans (ProofOrder.derivable_last_iff (R.map row) c)

variable {P : Premises Vertex Step}

def UsesContinuations (D : Equations P Role ProofOrder) : Prop :=
  ∀ t r inputs₁ inputs₂,
    (∀ a, D.base a → P.source a = t → D.continues r a →
      inputs₁ a r = inputs₂ a r) → D.rhs t inputs₁ r = D.rhs t inputs₂ r

/-- Algebraic obligations on the profile solver in the proof-order model.
The contextual coinvariant and stability of the other right-hand sides are
derived in this module. -/
structure ProfileSolver (D : Equations P Role ProofOrder) : Prop where
  fixed : ∀ pin v, v ∉ pin.live → D.solve pin v = pin.fixed v
  exact : ∀ pin live, (∀ v ∈ live, v ∈ pin.live) →
    D.solve (D.exact pin live) = D.solve pin
  other : ∀ pin z r c v i, i ≠ r →
    D.solve (D.stop pin z r c) v i = D.solve pin v i
  unfolding : ∀ pin v, v ∈ pin.live →
    D.solve pin v = D.rhs v (fun a => D.solve pin (P.target a))
  coinduction : ∀ pin z r c, z ∈ pin.live → D.present z r → D.greatest z r →
    (∀ v ∈ pin.live, D.present v r → D.rank z r ≤ D.rank v r) →
    c ≤ D.rhs z (fun a => D.solve (D.stop pin z r c) (P.target a)) r →
    c ≤ D.solve pin z r

/-- The local rule is stated directly in finitary provability of rows.
Its fresh entries must have their exact prescribed formulas. -/
def FinitaryLocal (D : Equations P Role ProofOrder) : Prop :=
  ∀ t inputs,
    (∀ a, D.base a → P.source a = t → D.lawful (P.target a) (inputs a)) →
    (∀ a, D.base a → P.source a = t → ∀ r, D.fresh r a →
      inputs a r = D.required (P.target a) r) →
    D.lawful t (D.rhs t inputs)

def ofProofOrder [DecidableEq Role] (D : Equations P Role ProofOrder)
    (roles : Vertex → List Role)
    (nodup : ∀ t, (roles t).Nodup)
    (present : ∀ t r, D.present t r ↔ r ∈ roles t)
    (lawful : D.lawful = lawfulRows roles)
    (coinvariant : D.coinvariant = contextCoinvariant roles)
    (below : D.below = (· ≤ ·))
    (uses : UsesContinuations D)
    (solution : ProfileSolver D)
    (localRule : FinitaryLocal D) : SolverLaws D where
  fixed := solution.fixed
  exact := solution.exact
  other := solution.other
  unfolding := solution.unfolding
  other_rhs := by
    intro pin z r c i hz hi
    rw [solution.unfolding pin z hz]
    exact uses z i _ _ (fun a _ _ _ => solution.other pin z r c (P.target a) i hi)
  coin := by
    intro t row r c hr
    rw [lawful, coinvariant, below]
    exact contextual_coin roles t row r c (nodup t) ((present t r).mp hr)
  coinduction := by
    intro pin z r c hz hp hgreat hrank
    rw [below]
    exact solution.coinduction pin z r c hz hp hgreat hrank
  localRule := localRule

end MuMALL.ProfilePersistence
