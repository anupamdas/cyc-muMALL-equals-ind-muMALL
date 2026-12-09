import MuMALL.ProfileHierarchy
import MuMALL.ProfileBound

/-! The end of a comparison argument. A certificate specifies the finite
decoration and proves its transitions, equations, parity condition, and
entries. The solution values are constructed from the declared formula
equations. In particular a certificate never assumes the target entailment. -/

namespace MuMALL.ProfilePersistence

open Persistence

/-- Passing all states as live makes the initial boundary vacuous. -/
def allLive (vertices : List Vertex) (defaultValue : Vertex → Role → Value) :
    Pins Vertex Role Value :=
  ⟨vertices, defaultValue⟩

theorem allLive_boundary {P : Premises Vertex Step} (D : Equations P Role Value)
    (vertices : List Vertex) (complete : ∀ t, t ∈ vertices)
    (defaultValue : Vertex → Role → Value) :
    D.boundary (allLive vertices defaultValue) := by
  intro a _ _ absent
  exact False.elim (absent (complete (P.target a)))

/-- Data sufficient to run persistence in the concrete finitary sequent
calculus. The right-hand side expression can only access continuing
positions. A birth value is prescribed separately. -/
structure ComparisonCertificate (old new : Closed) where
  Vertex : Type
  Step : Type
  Role : Type
  roleDecidable : DecidableEq Role
  premises : Premises Vertex Step
  equations : Equations premises Role ProofOrder
  order : CoordinateOrder equations
  definable : order.Definable
  roles : Vertex → List Role
  nodup : ∀ t, (roles t).Nodup
  present : ∀ t r, equations.present t r ↔ r ∈ roles t
  lawful : equations.lawful = lawfulRows roles
  coinvariant : equations.coinvariant = @contextCoinvariant Vertex Role roleDecidable roles
  below : equations.below = (· ≤ ·)
  usesConnectives : UsesContinuations equations
  checkedRules : FinitaryLocal equations
  checkedProgress : equations.progress
  pins : Pins Vertex Role ProofOrder
  boundary : (order.realizedSystem definable).boundary pins
  exactBirths : (order.realizedSystem definable).births pins
  entry : Vertex
  live : entry ∈ pins.live
  entryRow : (roles entry).map ((order.realizedSystem definable).solve pins entry) =
    [ProofOrder.ofFormula old.dual, ProofOrder.ofFormula new]

/-- Every checked comparison certificate yields the asserted finitary
entailment. The equations are solved in the order of formula classes. -/
theorem ComparisonCertificate.entails {A B : Closed} (c : ComparisonCertificate A B) :
    Entails A B := by
  letI : DecidableEq c.Role := c.roleDecidable
  let D := c.order.realizedSystem c.definable
  have valueSolver : ProfileSolver D := c.order.realized_solver c.definable c.usesConnectives
  have laws : SolverLaws D := ofProofOrder D c.roles c.nodup c.present c.lawful c.coinvariant
    c.below c.usesConnectives valueSolver c.checkedRules
  have original := persistence D laws c.checkedProgress c.pins c.boundary c.exactBirths c.entry c.live
  have rows : lawfulRows c.roles c.entry (D.solve c.pins c.entry) := by
    change c.equations.lawful c.entry (D.solve c.pins c.entry) at original
    rwa [c.lawful] at original
  unfold lawfulRows at rows
  change ProofOrder.derivable ((c.roles c.entry).map
    ((c.order.realizedSystem c.definable).solve c.pins c.entry)) at rows
  rw [c.entryRow] at rows
  exact (ProofOrder.derivable_ofFormula [A.dual, B]).mp rows

/-- A family of checked stage comparisons discharges the transfer part of
the masking induction. -/
theorem transfer_of_comparisons {Start : Type} (old : ProfileBound.Stage Start)
    (next : Closed → ProfileBound.Stage Start) (sign : ProfileBound.Sign)
    (body : Formula 1) (sites : List Start)
    (certificates : ∀ P, Entails (sign.bind body) P →
      (∀ s ∈ sites, Entails
        ((match sign with
         | .least => next P
         | .greatest => old).profile s) P) →
      ∀ s, Nonempty (ComparisonCertificate (old.profile s) ((next P).profile s))) :
    ∀ P, Entails (sign.bind body) P →
      (∀ s ∈ sites, Entails
        ((match sign with
         | .least => next P
         | .greatest => old).profile s) P) →
      ∀ s, Entails (old.profile s) ((next P).profile s) := by
  intro P pre birth s
  obtain ⟨certificate⟩ := certificates P pre birth s
  exact certificate.entails

end MuMALL.ProfilePersistence
