import MuMALL.ArenaCertificate

/-! Lift the checked closed-formula local rules on natural-number premise
ports to the proof-order valued comparison arena. -/

namespace MuMALL.TransferArena.Context

open Profile ProfilePersistence Persistence TransferPartition

variable {p : Presentation} {tests : TestFamily p} (ctx : Context p tests)

/-- The construction only needs the local rule at a reachable, active state.
Fresh slots are available at any finitary bound by the emitted parameter. -/
def PortLocal (mask : Assignment → Closed → Closed) : Prop :=
  ∀ v : ctx.Node, active v.val → ∀ input : Nat → Role p → Closed,
    (∀ port w, ctx.next v.val port = some w →
      Provable ((roles w).map (input port))) →
    (∀ port r, born ctx.blocked ctx.binderFormula ctx.parameter v.val port r →
      Entails (input port r) ctx.parameter) →
    Provable ((roles v.val).map (fun r =>
      (row ctx.blocked ctx.binderFormula ctx.parameter mask v.val r).eval
        (fun k => input k r)))

def BirthBound (mask : Assignment → Closed → Closed) : Prop :=
  ∀ e : ctx.Edge, ctx.base e → ∀ r, ctx.edgeBorn r e →
    ctx.roleValue mask (ctx.dst e) r ≤ ProofOrder.ofFormula ctx.parameter

private theorem inactive_singleton {v : Vertex p tests} (h : ¬ active v) :
    roles v = [.negative] := by
  have emptyTrue : empty (TransferPartition.selected v.frame) = true := by
    cases e : empty (TransferPartition.selected v.frame) <;> simp_all [active]
  rw [roles]
  suffices e : (List.finRange (width p + 1)).filter (hasColour v.frame) = [] by simp [e]
  apply List.filter_eq_nil_iff.mpr
  intro c _ hc
  obtain ⟨j, hj⟩ := (hasColour_iff v.frame c).mp hc
  have inRange : j ∈ List.finRange (p.label v.frame.node).conclusion.length := by
    have bound : j.val < (List.finRange (p.label v.frame.node).conclusion.length).length := by simp
    simpa using List.getElem_mem bound
  have gone := List.all_eq_true.mp emptyTrue j inRange
  simp [TransferPartition.selected, hj] at gone

private theorem born_step {v : Vertex p tests} {port : Nat} {r : Role p}
    (h : born ctx.blocked ctx.binderFormula ctx.parameter v port r) :
    ∃ t, p.step v.frame.node port = some t := by
  cases r with
  | negative => exact False.elim h
  | positive c =>
    obtain ⟨t, edge, _⟩ := h
    exact ⟨t, edge⟩

/-- The only proof-order conversions here are quotient representatives and
the exact agreement of the corresponding premise port. -/
theorem local_of_ports (mask : Assignment → Closed → Closed)
    (localRule : ctx.PortLocal mask) (newborn : ctx.BirthBound mask) :
    FinitaryLocal (ctx.rawEquations mask) := by
  classical
  intro v inputs premises birth
  change ProofOrder.derivable ((roles v.val).map (fun r =>
    (ctx.expression mask v r).evalProofOrder (fun e => inputs e r)))
  by_cases live : active v.val
  · let arg (k : Nat) (r : Role p) : Closed := ProofOrder.toFormula (inputs (ctx.edgeAt v k) r)
    have prem (port : Nat) (w : Vertex p tests)
        (step : ctx.next v.val port = some w) : Provable ((roles w).map (arg port)) := by
      have edge : ∃ t, p.step v.val.frame.node port = some t := by
        cases h : p.step v.val.frame.node port with
        | none => simp [next, target, h] at step
        | some t => exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := edge
      have within := port_bound ht
      let e := ctx.edgeAt v port
      have ep : e.2.val = port := ctx.edgeAt_port v port within
      have via : p.step e.1.val.frame.node e.2.val = some t := by
        change p.step v.val.frame.node e.2.val = some t
        rwa [ep]
      have ev : ctx.base e := (base_iff e).mpr ⟨live, t, via⟩
      have targetEq : (ctx.dst e).val = w := by
        have hdst := dst_of_step e live via
        change (ctx.dst e).val = advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest
          v.val e.2.val t at hdst
        rw [ep] at hdst
        have lookup : advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest
            v.val port t = w := by
          simpa [next, target, ht] using step
        exact hdst.trans lookup
      have child := premises e ev rfl
      change ProofOrder.derivable ((roles (ctx.dst e).val).map (inputs e)) at child
      rw [targetEq] at child
      have q := (ProofOrder.derivable_toFormula _).mp child
      simpa only [List.map_map, Function.comp_def, arg] using q
    have fresh (port : Nat) (r : Role p)
        (h : born ctx.blocked ctx.binderFormula ctx.parameter v.val port r) :
        Entails (arg port r) ctx.parameter := by
      let e := ctx.edgeAt v port
      obtain ⟨t, step⟩ := ctx.born_step h
      have ep : e.2.val = port := ctx.edgeAt_port v port (port_bound step)
      have hstep : p.step e.1.val.frame.node e.2.val = some t := by
        change p.step v.val.frame.node e.2.val = some t
        rwa [ep]
      have base : ctx.base e := (base_iff e).mpr ⟨live, t, hstep⟩
      have isBorn : ctx.edgeBorn r e := by
        change born ctx.blocked ctx.binderFormula ctx.parameter v.val e.2.val r
        rwa [ep]
      have eq := birth e base rfl r isBorn
      change inputs e r = ctx.roleValue mask (ctx.dst e) r at eq
      apply (ProofOrder.ofFormula_le _ _).mp
      rw [ProofOrder.of_to]
      exact eq.symm ▸ newborn e base r isBorn
    let result (r : Role p) := (row ctx.blocked ctx.binderFormula ctx.parameter mask v.val r).eval
      (fun k => arg k r)
    have closed : Provable ((roles v.val).map result) :=
      localRule v live arg prem fresh
    rw [show (roles v.val).map (fun r =>
        (ctx.expression mask v r).evalProofOrder (fun e => inputs e r)) =
      ((roles v.val).map result).map ProofOrder.ofFormula from ?_]
    · exact (ProofOrder.derivable_ofFormula _).mpr closed
    · simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro r _
      rw [expression, evalProofOrder_mapPorts, ← Expr.evalProofOrder_lift]
      congr 1
      funext k
      exact (ProofOrder.of_to _).symm
  · have emptyTrue : empty (TransferPartition.selected v.val.frame) = true := by
      cases e : empty (TransferPartition.selected v.val.frame) <;> simp_all [active]
    rw [inactive_singleton live]
    change ProofOrder.derivable [(ctx.expression mask v .negative).evalProofOrder
      (fun e => inputs e .negative)]
    have eq : (ctx.expression mask v .negative).evalProofOrder
        (fun e => inputs e .negative) = ProofOrder.ofFormula .one := by
      simp [expression, row, emptyTrue, mapPorts, Expr.evalProofOrder]
    rw [eq]
    exact (ProofOrder.derivable_ofFormula [.one]).mpr Provable.one

end MuMALL.TransferArena.Context
