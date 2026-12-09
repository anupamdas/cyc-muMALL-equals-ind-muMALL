import MuMALL.TransferArena
import MuMALL.ComparisonCompiler

/-! Concrete comparison equations and their continuation support. The
boundary values of fresh groups are supplied by canonical profiles. -/

namespace MuMALL.TransferArena

open Profile

def mapPorts {V W : Type} (f : V → W) : Expr V → Expr W
  | .constant a => .constant a
  | .var x => .var (f x)
  | .tensor x y => .tensor (mapPorts f x) (mapPorts f y)
  | .par x y => .par (mapPorts f x) (mapPorts f y)
  | .with x y => .with (mapPorts f x) (mapPorts f y)
  | .plus x y => .plus (mapPorts f x) (mapPorts f y)

theorem portVariables_mapPorts {V W : Type} (f : V → W) (e : Expr V) :
    portVariables (mapPorts f e) = (portVariables e).map f := by
  induction e <;> simp [portVariables, mapPorts, *]

theorem evalProofOrder_congr {V : Type} (e : Expr V) (f g : V → ProofOrder)
    (agree : ∀ i ∈ portVariables e, f i = g i) :
    e.evalProofOrder f = e.evalProofOrder g := by
  induction e with
  | constant => rfl
  | var x => exact agree x (by simp [portVariables])
  | tensor x y ih₁ ih₂ | par x y ih₁ ih₂ | «with» x y ih₁ ih₂ | plus x y ih₁ ih₂ =>
    have hu := ih₁ (fun i hi => agree i (List.mem_append_left _ hi))
    have hv := ih₂ (fun i hi => agree i (List.mem_append_right _ hi))
    simp [Expr.evalProofOrder, hu, hv]

theorem evalProofOrder_mapPorts {V W : Type} (f : V → W) (e : Expr V) (v : W → ProofOrder) :
    (mapPorts f e).evalProofOrder v = e.evalProofOrder (fun i => v (f i)) := by
  induction e <;> simp [mapPorts, Expr.evalProofOrder, *]

namespace Context

variable {p : Presentation} {tests : TestFamily p} (ctx : Context p tests)

def edgeAt (v : ctx.Node) (k : Nat) : ctx.Edge :=
  (v, ⟨k % 2, Nat.mod_lt _ (by decide)⟩)

theorem edgeAt_port (v : ctx.Node) (k : Nat) (hk : k < 2) :
    (ctx.edgeAt v k).2.val = k := Nat.mod_eq_of_lt hk

def edgeContinues (r : Role p) (e : ctx.Edge) : Prop :=
  continues ctx.blocked ctx.binderFormula ctx.parameter e.1.val e.2.val r

def edgeBorn (r : Role p) (e : ctx.Edge) : Prop :=
  born ctx.blocked ctx.binderFormula ctx.parameter e.1.val e.2.val r

/-- The row expression uses arena edges as its variables. Reduction modulo
two is only a totalization of the index map: every used premise has index
zero or one by port_of_continues. -/
noncomputable def expression (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) : Expr ctx.Edge :=
  mapPorts (ctx.edgeAt v) (row ctx.blocked ctx.binderFormula ctx.parameter mask v.val r)

theorem expression_variables (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) {e : ctx.Edge}
    (h : e ∈ portVariables (ctx.expression mask v r)) :
    ctx.base e ∧ e.1 = v ∧ ctx.edgeContinues r e := by
  rw [expression, portVariables_mapPorts] at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  have hcont := row_uses_continuations _ _ _ _ _ _ hk
  have hp := port_of_continues _ _ _ _ _ _ hcont
  have hk_eq := ctx.edgeAt_port v k hp
  refine ⟨(base_iff _).mpr ⟨active_of_continues _ _ _ _ _ _ hcont, ?_⟩, rfl, ?_⟩
  · change ∃ t, p.step v.val.frame.node (ctx.edgeAt v k).2.val = some t
    rw [hk_eq]
    cases r <;> obtain ⟨t, ht, _⟩ := hcont <;> exact ⟨t, ht⟩
  · change continues ctx.blocked ctx.binderFormula ctx.parameter v.val
      (ctx.edgeAt v k).2.val r
    rwa [hk_eq]

/-- Concrete syntactic equations before choosing their hierarchy solution.
The solver argument is replaced by the checked coordinate compiler when the
persistence theorem is applied. -/
noncomputable def equations (mask : Assignment → Closed → Closed)
    (required : ctx.Node → Role p → ProofOrder)
    (solve : Persistence.Pins ctx.Node (Role p) ProofOrder → ctx.Node → Role p → ProofOrder) :
    Persistence.Equations ctx.premises (Role p) ProofOrder where
  catalogue := ctx.edges
  complete := ctx.mem_edges
  base := ctx.base
  continues := ctx.edgeContinues
  fresh := ctx.edgeBorn
  noFresh := fun {r e} => not_born_of_continues ctx.blocked ctx.binderFormula ctx.parameter e.1.val e.2.val r
  present := fun v => present v.val
  presentSource := fun {e r} => present_of_continues ctx.blocked ctx.binderFormula ctx.parameter e.1.val e.2.val r
  rank := fun v => priority v.val
  greatest := fun v r => (priority v.val r) % 2 = 0
  required := required
  below := (· ≤ ·)
  refl := HES.OrderLaws.refl
  lawful := ProfilePersistence.lawfulRows (fun v : ctx.Node => roles v.val)
  coinvariant := ProfilePersistence.contextCoinvariant (fun v : ctx.Node => roles v.val)
  rhs := fun v inputs r => (ctx.expression mask v r).evalProofOrder (fun a => inputs a r)
  solve := solve

theorem equations_uses_continuations (mask : Assignment → Closed → Closed)
    (required : ctx.Node → Role p → ProofOrder)
    (solve : Persistence.Pins ctx.Node (Role p) ProofOrder → ctx.Node → Role p → ProofOrder) :
    ProfilePersistence.UsesContinuations (ctx.equations mask required solve) := by
  intro v r inputs₁ inputs₂ h
  apply evalProofOrder_congr
  intro e he
  obtain ⟨hb, hv, hc⟩ := ctx.expression_variables mask v r he
  exact h e hb hv hc

theorem equations_expr (mask : Assignment → Closed → Closed)
    (required : ctx.Node → Role p → ProofOrder)
    (solve : Persistence.Pins ctx.Node (Role p) ProofOrder → ctx.Node → Role p → ProofOrder)
    (v : ctx.Node) (r : Role p) (inputs : ctx.Edge → Role p → ProofOrder) :
    (ctx.equations mask required solve).rhs v inputs r =
      (ctx.expression mask v r).evalProofOrder (fun e => inputs e r) := rfl

end Context
end MuMALL.TransferArena
