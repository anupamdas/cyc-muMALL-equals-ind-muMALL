import MuMALL.TransferBirth

/-! Local inequalities at unary rules of the concrete transfer arena. -/

namespace MuMALL.TransferArena
open Profile TransferPartition

def emitted {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) : Role p → Option Closed
  | .negative =>
    if .negative = principalOwner v then none else (p.label v.frame.node).rule.unfolded.bind B
  | .positive c =>
    if .positive c = principalOwner v then
      (p.label v.frame.node).rule.unfolded.bind (roleAssignment B a P v.frame c)
    else none

def wrapEmission {p : Presentation} (r : Role p) (value : Closed) : Option Closed → Closed
  | none => value
  | some Q => match r with
    | .negative => .tensor Q.dual value
    | .positive _ => .par Q value

theorem unary_rhs {V : Type} {Γ ps : _} (r : Rule Γ ps) {Δ : Sequent}
    (h : ps = [Δ]) (active : Bool) (B : Assignment) (leaf : Closed) (Y : Nat → Expr V) :
    rightHandSide r active B leaf Y =
      match (if active then r.unfolded.bind B else none) with
      | some Q => .par (.constant Q) (Y 0)
      | none => Y 0 := by
  cases r <;> cases active <;> simp_all [rightHandSide, Rule.unfolded] <;> rfl

theorem unary_row {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) {Δ : Sequent}
    (h : (p.label v.frame.node).premises = [Δ])
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (r : Role p) (presentR : present v r) :
    (row B a P mask v r).eval (fun k => input k r) =
      wrapEmission r (inputAt B a P v input 0 r) (emitted B a P v r) := by
  classical
  cases r with
  | negative =>
    have hEm : (if owns (TransferPartition.selected v.frame) then
      (p.label v.frame.node).rule.unfolded.bind B else none) = emitted B a P v .negative := by
      rw [owns_selected]
      by_cases he : Role.negative = principalOwner v <;> simp [emitted, he]
    simp only [row, nonempty, Bool.false_eq_true, ↓reduceIte, unary_rhs _ h, hEm]
    cases emitted B a P v .negative <;>
      by_cases hc : continues B a P v 0 .negative <;>
      simp [hc, Expr.eval, inputAt, dualExpr, Formula.dual, wrapEmission]
  | positive c =>
    have hEmpty := fibre_nonempty presentR
    have hEm : (if owns (fibre v.frame c) then
      (p.label v.frame.node).rule.unfolded.bind (roleAssignment B a P v.frame c) else none) =
        emitted B a P v (.positive c) := by
      rw [owns_fibre]
      simp [emitted]
    simp only [row, hEmpty, Bool.false_eq_true, ↓reduceIte, unary_rhs _ h, hEm]
    cases emitted B a P v (.positive c) <;>
      by_cases hc : continues B a P v 0 (.positive c) <;>
      simp [hc, Expr.eval, inputAt, wrapEmission]

theorem unary_outputs {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) {Δ : Sequent}
    (h : (p.label v.frame.node).premises = [Δ])
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed) :
    (roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r)) =
      (roles v).map (fun r => wrapEmission r (inputAt B a P v input 0 r) (emitted B a P v r)) :=
  List.map_congr_left (fun r hr =>
    unary_row B a P v h nonempty mask input r ((present_iff_mem_roles v r).mpr hr))

theorem unary_outputs_no_emit {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) {Δ : Sequent}
    (h : (p.label v.frame.node).premises = [Δ])
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (quiet : ∀ r, emitted B a P v r = none) :
    (roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r)) =
      (roles v).map (inputAt B a P v input 0) := by
  rw [unary_outputs B a P v h nonempty mask input]
  exact List.map_congr_left (fun r _ => by simp [quiet r, wrapEmission])

theorem unary_outputs_old_emit {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) {Δ : Sequent}
    (h : (p.label v.frame.node).premises = [Δ])
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (owner : Colour p) (Q : Closed)
    (emi : ∀ r, emitted B a P v r =
      if r = .negative ∨ r = .positive owner then some Q else none) :
    (roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r)) =
      (roles v).map (fun r => if r = .negative then
        .tensor Q.dual (inputAt B a P v input 0 r) else if r = .positive owner then
        .par Q (inputAt B a P v input 0 r) else inputAt B a P v input 0 r) := by
  rw [unary_outputs B a P v h nonempty mask input]
  apply List.map_congr_left
  intro r _
  rw [emi]
  cases r with
  | negative => simp [wrapEmission]
  | positive c => by_cases hx : c = owner <;> simp [wrapEmission, hx]

theorem unary_outputs_new_emit {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) {Δ : Sequent}
    (h : (p.label v.frame.node).premises = [Δ])
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (owner : Colour p) (emi : ∀ r, emitted B a P v r =
      if r = .positive owner then some P else none) :
    (roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r)) =
      (roles v).map (fun r => if r = .positive owner then
        .par P (inputAt B a P v input 0 r) else inputAt B a P v input 0 r) := by
  rw [unary_outputs B a P v h nonempty mask input]
  apply List.map_congr_left
  intro r _
  rw [emi]
  cases r with
  | negative => simp [wrapEmission]
  | positive c => by_cases hx : c = owner <;> simp [wrapEmission, hx]

theorem shapes {Γ ps : _} (r : Rule Γ ps) (noCut : r.isCut = false) :
    ps = [] ∨ (∃ Δ, ps = [Δ]) ∨ (∃ mult, binaryKind r = some mult) := by
  cases r <;> simp_all [Rule.isCut, binaryKind]


theorem unary_local {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (mask : Assignment → Closed → Closed) {Δ : Sequent}
    (hPs : (p.label v.frame.node).premises = [Δ])
    (unblocked : B a = none)
    (input : Nat → Role p → Closed)
    (premise : ∀ port w, target B a P g v port = some w →
      Provable ((roles w).map (input port)))
    (birth : ∀ port r, born B a P v port r → Entails (input port r) P) :
    Provable ((roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r))) := by
  classical
  cases hEmpty : empty (TransferPartition.selected v.frame) with
  | true =>
    rw [roles_of_empty hEmpty]
    simpa [row, hEmpty, Expr.eval] using Provable.one
  | false =>
    obtain ⟨t, hstep⟩ := step_at_premise (v := v.frame.node) (port := 0) (Δ := Δ) (by simp [hPs])
    have hpre := premise 0 (advance B a P g v 0 t) (by simp [target, hstep])
    have hnorm := normalize_premise B a P g v 0 hstep input hpre
    have bnobirth (none : ∀ c, ¬TransferPartition.Born B a P v.frame 0 t c) :
        Provable ((roles v).map (inputAt B a P v input 0)) := by
      simpa [birthNames_of_noBirth B a P g v 0 hstep none] using hnorm
    have alias (quiet : ∀ r, emitted B a P v r = none)
        (none : ∀ c, ¬TransferPartition.Born B a P v.frame 0 t c) :
        Provable ((roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r))) := by
      rw [unary_outputs_no_emit B a P v hPs hEmpty mask input quiet]
      exact bnobirth none
    have noBirth
        (contra : ¬((p.label v.frame.node).rule.unfolded = some a ∧ B a = none ∧
          ∃ c, principalOwner v = .positive c ∧ v.frame.old c = false)) :
        ∀ c, ¬TransferPartition.Born B a P v.frame 0 t c := by
      intro c hc
      exact contra ((born_iff_unary_step B a P v 0 t hstep).mp ⟨c,hc⟩)
    cases ho : principalOwner v with
    | negative =>
      exact alias (fun r => by cases r <;> simp [emitted, ho]) (noBirth (by simp [ho]))
    | positive owner =>
      have presentOwner : Role.positive owner ∈ roles v := by
        simpa [ho] using (present_iff_mem_roles v _).mp (principalOwner_present v)
      cases hu : (p.label v.frame.node).rule.unfolded with
      | none =>
        apply alias (fun r => by cases r <;> simp [emitted, ho, hu])
        exact noBorn_of_unfolded_ne B a P v 0 t (by simp [hu])
      | some b =>
        cases hb : B b with
        | some Q =>
          have hne : b ≠ a := by
            rintro rfl
            rw [unblocked] at hb
            contradiction
          have hEmitter : ∀ r, emitted B a P v r =
              if r = .negative ∨ r = .positive owner then some Q else none := by
            intro r
            cases r with
            | negative => simp [emitted, ho, hu, hb]
            | positive c =>
              by_cases hc : c = owner
              · subst c
                cases hold : v.frame.old owner <;>
                  simp [emitted, ho, hu, hb, hold, roleAssignment, enlarge, hne]
              · simp [emitted, ho, hc]
          rw [unary_outputs_old_emit B a P v hPs hEmpty mask input owner Q hEmitter]
          exact Provable.Comparison.named_emit (roles v) (roles_nodup v)
            ((present_iff_mem_roles v Role.negative).mp trivial) presentOwner (by simp) _ Q
            (bnobirth (noBorn_of_unfolded_ne B a P v 0 t (by simp [hu,hne])))
        | none =>
          by_cases hba : b = a
          · subst b
            cases hm : v.frame.old owner with
            | true =>
              have quiet : ∀ r, emitted B a P v r = none := by
                intro r
                cases r with
                | negative => simp [emitted, ho, hu, unblocked]
                | positive c =>
                  by_cases hc : c = owner
                  · subst c
                    simp [emitted, ho, hu, unblocked, hm, roleAssignment]
                  · simp [emitted, ho, hc]
              exact alias quiet (noBirth (by simp [ho, hm]))
            | false =>
              have hborn := (born_iff_unary_step B a P v 0 t hstep).mpr
                ⟨hu,unblocked, owner,ho,hm⟩
              obtain ⟨cNew, hNew⟩ := hborn
              have hEmitter : ∀ r, emitted B a P v r =
                  if r = .positive owner then some P else none := by
                intro r
                cases r with
                | negative => simp [emitted, ho, hu, unblocked]
                | positive c =>
                  by_cases hc : c = owner
                  · subst c
                    simp [emitted, ho, hu, hm, roleAssignment, enlarge]
                  · simp [emitted, ho, hc]
              rw [unary_outputs_new_emit B a P v hPs hEmpty mask input owner hEmitter]
              rw [birthNames_eq_singleton B a P g v 0 t hstep hNew] at hnorm
              exact Provable.Comparison.named_birth (roles v) (roles_nodup v) presentOwner _
                hnorm (birth _ _ ((born_at_step_positive B a P v 0 hstep cNew).mpr hNew))
          · have quiet : ∀ r, emitted B a P v r = none := by
              intro r
              cases r with
              | negative => simp [emitted, ho, hu, hb]
              | positive c =>
                by_cases hc : c = owner
                · subst c
                  cases hm : v.frame.old owner <;>
                    simp [emitted, ho, hu, hb, hm, roleAssignment, enlarge, hba]
                · simp [emitted, ho, hc]
            exact alias quiet (noBorn_of_unfolded_ne B a P v 0 t (by simp [hu,hba]))

/-- Every local rule obligation of the concrete comparison arena. Fresh
inputs need only be below the designated parameter, and continuing
inputs are arbitrary. -/
theorem closed_local {p : Presentation} {tests : TestFamily p}
    (B : Formula.Mask) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (mask : Assignment → Closed → Closed)
    (hOld : mask (maskAssignment B) = Formula.mask B)
    (hNew : mask (enlarge (maskAssignment B) a P) = Formula.mask ((a,P)::B))
    (unblocked : maskAssignment B a = none)
    (noCut : (p.label v.frame.node).rule.isCut = false)
    (le : Entails (Formula.mask B a) P)
    (input : Nat → Role p → Closed)
    (premise : ∀ port w, target (maskAssignment B) a P g v port = some w →
      Provable ((roles w).map (input port)))
    (birth : ∀ port r, born (maskAssignment B) a P v port r → Entails (input port r) P) :
    Provable ((roles v).map (fun r => (row (maskAssignment B) a P mask v r).eval (fun k => input k r))) := by
  rcases shapes (p.label v.frame.node).rule noCut with leaf | ⟨Δ,h⟩ | ⟨mult,h⟩
  · exact terminal_local B a P v mask hOld hNew leaf le input
  · exact unary_local (maskAssignment B) a P g v mask h unblocked input premise birth
  · exact binary_local (maskAssignment B) a P g mult v h mask input premise

end MuMALL.TransferArena
