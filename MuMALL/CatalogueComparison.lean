import MuMALL.ComparisonCompiler
import MuMALL.RankRefinement

/-! A role may use the very same raw-priority catalogue as a block
refinement proof. The tie-breaking for persistence then leaves its order
of scalar equations unchanged. -/

namespace MuMALL.ProfilePersistence

open HES Persistence Profile

variable {Vertex Step Role : Type} {P : Premises Vertex Step}
variable {D : Equations P Role ProofOrder}

abbrev RoleCatalogues (D : Equations P Role ProofOrder) :=
  (r : Role) → StateCatalogue Vertex (fun t => D.rank t r)

namespace RoleCatalogues

noncomputable def rank (c : RoleCatalogues D) (t : Vertex) (r : Role) : Nat :=
  2 * ((c r).encode t).val + D.rank t r % 2

noncomputable def refined (c : RoleCatalogues D) : Equations P Role ProofOrder :=
  { D with rank := c.rank }

theorem rank_strict_raw (c : RoleCatalogues D) {t u : Vertex} {r : Role}
    (h : D.rank t r < D.rank u r) : c.rank t r < c.rank u r := by
  have strict : ((c r).encode t).val < ((c r).encode u).val := by
    apply Nat.lt_of_not_ge
    intro ge
    rcases Nat.lt_or_eq_of_le ge with lt | eq
    · have reverse := (c r).decode_sorted (i := (c r).encode u) (j := (c r).encode t) lt
      simp only [StateCatalogue.decode_encode] at reverse
      omega
    · have eqState := congrArg (c r).decode (Fin.ext eq)
      simp only [StateCatalogue.decode_encode] at eqState
      rw [eqState] at h
      exact Nat.lt_irrefl _ h
  unfold rank
  have := Nat.mod_lt (D.rank t r) (by decide : 0 < 2)
  omega

theorem progress (c : RoleCatalogues D)
    (sign : ∀ t u r, D.rank t r = D.rank u r → D.greatest t r → D.greatest u r)
    (raw : D.progress) : c.refined.progress :=
  D.changedRank_progress c.rank (fun _ _ _ h => c.rank_strict_raw h) sign raw

noncomputable def order (c : RoleCatalogues D)
    (greatestParity : ∀ r t, D.greatest t r → D.rank t r % 2 = 0) :
    CoordinateOrder c.refined := by
  refine {
    signs := fun r => (c r).signs
    vertex := fun r i => (c r).decode (CoordIndex.toIndex i)
    coord := fun r t => CoordIndex.fromIndex _ ((c r).encode t)
    coord_vertex := ?_
    vertex_coord := ?_
    increasing := ?_
    greatest := ?_
  }
  · intro r i
    simp
  · intro r t
    simp
  · intro r i j hij _ _
    change c.rank ((c r).decode (CoordIndex.toIndex i)) r <
      c.rank ((c r).decode (CoordIndex.toIndex j)) r
    simp only [rank, StateCatalogue.encode_decode, CoordIndex.val_to]
    have := Nat.mod_lt (D.rank ((c r).decode (CoordIndex.toIndex i)) r) (by decide : 0 < 2)
    omega
  · intro r i h
    have hp := greatestParity r ((c r).decode (CoordIndex.toIndex i)) h
    rw [CoordIndex.sign_get]
    change ((c r).states.map (fun t => StateCatalogue.signAt (D.rank t r))).get _ = _
    simp only [List.get_eq_getElem, List.getElem_map]
    change StateCatalogue.signAt (D.rank ((c r).decode (CoordIndex.toIndex i)) r) = _
    simp [StateCatalogue.signAt, hp]

theorem at_order (c : RoleCatalogues D) (signs) (r : Role)
    (i : Coord (c r).signs.length) (x : Tuple ProofOrder (c r).signs.length) :
    Tuple.get i x = (c r).valueAt x ((c.order signs).vertex r i) := by
  simp [order, StateCatalogue.valueAt]

theorem operator_allLive (c : RoleCatalogues D) (signs)
    (pins : Pins Vertex Role ProofOrder) (live : ∀ t, t ∈ pins.live) (r : Role)
    (expr : Vertex → Expr Vertex)
    (interprets : ∀ t (inputs : Vertex → ProofOrder),
      D.rhs t (fun a _ => inputs (P.target a)) r = (expr t).evalProofOrder inputs) :
    (c.order signs).operator pins r = (c r).operator expr := by
  funext x
  apply Tuple.by_coord
  intro i
  let t := (c.order signs).vertex r i
  rw [(c.order signs).get_operator]
  have lookup (v : Vertex) :
      Tuple.get ((c.order signs).coord r v) x = (c r).valueAt x v := by
    simp [order, StateCatalogue.valueAt, ← CoordIndex.flatten_to]
  simp only [live, decide_true, if_true, lookup]
  change D.rhs t (fun a _ => (c r).valueAt x (P.target a)) r =
    Tuple.get i ((c r).operator expr x)
  rw [interprets, c.at_order signs r i, StateCatalogue.operator_value]

/-- If each state is live, the fixed-priority role solver has exactly
the catalogue solution used in a block-copying proof. -/
theorem solution_allLive (c : RoleCatalogues D) (signs)
    (definable : (c.order signs).Definable)
    (pins : Pins Vertex Role ProofOrder) (live : ∀ t, t ∈ pins.live) (r : Role)
    (expr : Vertex → Expr Vertex)
    (interprets : ∀ t (inputs : Vertex → ProofOrder),
      D.rhs t (fun a _ => inputs (P.target a)) r = (expr t).evalProofOrder inputs) (v : Vertex) :
    ((c.order signs).realizedSystem definable).solve pins v r =
      (c r).valueAt ((c r).solve expr) v := by
  have realization := (c.order signs).realized definable
  have hsolve := realization.solved pins r
  let i := (c.order signs).coord r v
  have hO := c.operator_allLive signs pins live r expr interprets
  change HES.Hierarchy (c r).signs ((c.order signs).operator pins r)
    ((c.order signs).pack (((c.order signs).realizedSystem definable).solve pins) r) at hsolve
  rw [hO] at hsolve
  have hu := HES.unique (c r).signs hsolve ((c r).solve_hierarchy expr)
    ((c r).operator_mono expr)
  have component := congrArg (Tuple.get i) hu
  rw [(c.order signs).get_pack] at component
  change ((c.order signs).realizedSystem definable).solve pins
    ((c.order signs).vertex r i) r = Tuple.get i ((c r).solve expr) at component
  rw [c.at_order signs, show (c.order signs).vertex r i = v from
    (c.order signs).vertex_coord r v] at component
  exact component

end RoleCatalogues
end MuMALL.ProfilePersistence
