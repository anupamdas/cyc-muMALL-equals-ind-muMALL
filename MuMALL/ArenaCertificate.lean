import MuMALL.CatalogueComparison
import MuMALL.CertifiedComparison
import MuMALL.TransferEquations

/-! The actual transfer arena is instantiated in the finite persistence
theorem. Its prescribed newborn value is the canonical equation value at
the birth state, as required by the local proof rule. -/

namespace MuMALL.TransferArena.Context

open Profile ProfilePersistence Persistence

variable {p : Presentation} {tests : TestFamily p} (ctx : Context p tests)

noncomputable def roleCatalogue (r : Role p) :
    StateCatalogue ctx.Node (fun v => priority v.val r) := by
  classical
  exact StateCatalogue.fromList _ ctx.nodes ctx.mem_nodes

noncomputable def roleExpression (mask : Assignment → Closed → Closed) (v : ctx.Node)
    (r : Role p) : Expr ctx.Node :=
  mapPorts ctx.dst (ctx.expression mask v r)

noncomputable def roleValue (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) : ProofOrder :=
  (ctx.roleCatalogue r).valueAt
    ((ctx.roleCatalogue r).solve (fun u => ctx.roleExpression mask u r)) v

noncomputable def rawEquations (mask : Assignment → Closed → Closed) :
    Equations ctx.premises (Role p) ProofOrder :=
  ctx.equations mask (ctx.roleValue mask) (fun _ _ _ => ProofOrder.ofFormula .zero)

private theorem interpret_roleExpression (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) (inputs : ctx.Node → ProofOrder) :
    (ctx.rawEquations mask).rhs v (fun a _ => inputs (ctx.premises.target a)) r =
      (ctx.roleExpression mask v r).evalProofOrder inputs :=
  (evalProofOrder_mapPorts _ _ _).symm

/-- A local-rule proof and branch proof for the concrete transfer arena
give the concrete entry inequality. Root profiles are identified by the
entry value equality for canonical catalogue solutions. -/
theorem comparisonCertificate (mask : Assignment → Closed → Closed)
    (old new : Closed)
    (localProof : FinitaryLocal (ctx.rawEquations mask))
    (branchProgress : (ctx.rawEquations mask).progress)
    (entry : (roles ctx.root.val).map (ctx.roleValue mask ctx.root) =
      [ProofOrder.ofFormula old.dual, ProofOrder.ofFormula new]) :
    Nonempty (ComparisonCertificate old new) := by
  classical
  let raw := ctx.rawEquations mask
  let cat : RoleCatalogues raw := ctx.roleCatalogue
  have even : ∀ r t, raw.greatest t r → raw.rank t r % 2 = 0 :=
    fun _ _ h => h
  let ord := cat.order even
  have use : UsesContinuations cat.refined := ctx.equations_uses_continuations mask (ctx.roleValue mask) (fun _ _ _ => ProofOrder.ofFormula .zero)
  have defable : ord.Definable := ord.definable_of_expr (ctx.expression mask) (fun _ _ _ => rfl)
  let pins : Pins ctx.Node (Role p) ProofOrder :=
    allLive ctx.nodes (fun _ _ => ProofOrder.ofFormula .zero)
  have all : ∀ v, v ∈ pins.live := ctx.mem_nodes
  have same (v : ctx.Node) (r : Role p) :
      (ord.realizedSystem defable).solve pins v r = ctx.roleValue mask v r :=
    cat.solution_allLive even defable pins all r (fun u => ctx.roleExpression mask u r)
      (fun t input => ctx.interpret_roleExpression mask t r input) v
  refine ⟨{
    Vertex := ctx.Node
    Step := ctx.Edge
    Role := Role p
    roleDecidable := inferInstance
    premises := ctx.premises
    equations := cat.refined
    order := ord
    definable := defable
    roles := fun v => roles v.val
    nodup := fun v => roles_nodup v.val
    present := fun v => present_iff_mem_roles v.val
    lawful := rfl
    coinvariant := rfl
    below := rfl
    usesConnectives := use
    checkedRules := localProof
    checkedProgress := cat.progress (by
      intro t u r eq ht
      change raw.rank u r % 2 = 0
      exact eq ▸ ht) branchProgress
    pins := pins
    boundary := allLive_boundary _ ctx.nodes ctx.mem_nodes _
    exactBirths := ?_
    entry := ctx.root
    live := all _
    entryRow := ?_
  }⟩
  · intro a _ _ r _
    exact same (ctx.premises.target a) r
  · change (roles ctx.root.val).map ((ord.realizedSystem defable).solve pins ctx.root) = _
    rw [show (ord.realizedSystem defable).solve pins ctx.root = ctx.roleValue mask ctx.root
      from funext (same ctx.root)]
    exact entry

theorem comparison (mask : Assignment → Closed → Closed)
    (old new : Closed)
    (localProof : FinitaryLocal (ctx.rawEquations mask))
    (branchProgress : (ctx.rawEquations mask).progress)
    (entry : (roles ctx.root.val).map (ctx.roleValue mask ctx.root) =
      [ProofOrder.ofFormula old.dual, ProofOrder.ofFormula new]) : Entails old new := by
  obtain ⟨cert⟩ := ctx.comparisonCertificate mask old new localProof branchProgress entry
  exact cert.entails

end MuMALL.TransferArena.Context
