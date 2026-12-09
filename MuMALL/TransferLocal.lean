import MuMALL.TransferArena
import MuMALL.RawTerminal
import MuMALL.NamedComparison

/-! Finitary local proof obligations for the concrete transfer arena. -/

namespace MuMALL.TransferArena
open Profile TransferPartition

private theorem mem_range {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  simpa using List.getElem_mem h

theorem empty_iff_false {p : Presentation} (s : Marked p) :
    empty s = true ↔ ∀ j, s.marks j = false := by
  constructor
  · intro h j
    have hh := List.all_eq_true.mp h j (mem_range j)
    simpa using hh
  · intro h
    apply List.all_eq_true.mpr
    intro j _
    simp [h j]

theorem roles_of_empty {p : Presentation} {tests : TestFamily p} {v : Vertex p tests}
    (h : empty (TransferPartition.selected v.frame) = true) : roles v = [.negative] := by
  have eq : (List.finRange (width p + 1)).filter (hasColour v.frame) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c _ hc
    obtain ⟨j, hj⟩ := (hasColour_iff v.frame c).mp hc
    have hf := (empty_iff_false _).mp h j
    simp [TransferPartition.selected, hj] at hf
  simp [roles, eq]

theorem fibre_nonempty {p : Presentation} {s : Partition p} {c : Colour p}
    (h : hasColour s c = true) : empty (fibre s c) = false := by
  cases he : empty (fibre s c) with
  | false => rfl
  | true =>
    obtain ⟨j, hj⟩ := (hasColour_iff s c).mp h
    have hf := (empty_iff_false _).mp he j
    simp [fibre, hj] at hf

theorem terminal_rhs {V : Type} {Γ ps : _} (r : Rule Γ ps)
    (h : ps = []) (active : Bool) (B : Assignment) (leaf : Closed) (Y : Nat → Expr V) :
    rightHandSide r active B leaf Y = .constant leaf := by
  cases r <;> simp_all [rightHandSide]

/-- The local comparison of the actual arena equations at a leaf. -/
theorem terminal_local {p : Presentation} {tests : TestFamily p}
    (B : Formula.Mask) (a P : Closed) (v : Vertex p tests)
    (mask : Assignment → Closed → Closed)
    (hOld : mask (maskAssignment B) = Formula.mask B)
    (hNew : mask (enlarge (maskAssignment B) a P) = Formula.mask ((a,P)::B))
    (leaf : (p.label v.frame.node).premises = [])
    (le : Entails (Formula.mask B a) P) (input : Nat → Role p → Closed) :
    Provable ((roles v).map (fun r => (row (maskAssignment B) a P mask v r).eval (fun k => input k r))) := by
  classical
  cases he : empty (TransferPartition.selected v.frame) with
  | true =>
    rw [roles_of_empty he]
    simpa [row, he, Expr.eval] using Provable.one
  | false =>
    let names := (List.finRange (width p + 1)).filter (hasColour v.frame)
    have hc : ∀ j, j < (p.label v.frame.node).conclusion.length →
        ∀ c, ownerAt v.frame j = some c → c ∈ names := by
      intro j hj c h
      have hs := (hasColour_iff v.frame c).mpr ⟨⟨j,hj⟩, by simpa [ownerAt,hj] using h⟩
      simp [names, mem_range, hs]
    have hn : names.Nodup := by
      have h : (names.map Role.positive).Nodup := (List.nodup_cons.mp (roles_nodup v)).2
      exact List.Pairwise.of_map Role.positive (fun _ _ hne he => hne (congrArg Role.positive he)) h
    have hnrow : (row (maskAssignment B) a P mask v .negative).eval
        (fun k => input k .negative) =
        (raw (Formula.mask B) (TransferPartition.selected v.frame)).dual := by
      simp [row, he, terminal_rhs _ leaf, hOld, dualExpr, Expr.eval]
    have hpmap : names.map (fun c => (row (maskAssignment B) a P mask v (.positive c)).eval
        (fun k => input k (.positive c))) =
        names.map (fun c => raw (if v.frame.old c then Formula.mask B
          else Formula.mask ((a,P)::B)) (fibre v.frame c)) := by
      apply List.map_congr_left
      intro c hm
      have hx := fibre_nonempty (List.mem_filter.mp hm).2
      simp only [row, hx, Bool.false_eq_true, ↓reduceIte, terminal_rhs _ leaf, Expr.eval]
      cases hold : v.frame.old c <;> simp [roleAssignment, hold, hOld, hNew]
    change Provable ((Role.negative :: names.map Role.positive).map
      (fun r => (row (maskAssignment B) a P mask v r).eval (fun k => input k r)))
    rw [List.map_cons, List.map_map, hnrow]
    change Provable (_ :: names.map (fun c =>
      (row (maskAssignment B) a P mask v (.positive c)).eval (fun k => input k (.positive c))))
    rw [hpmap]
    exact TransferPartition.raw_terminal v.frame names hn hc B a P le

noncomputable def inputAt {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (input : Nat → Role p → Closed)
    (port : Nat) (r : Role p) : Closed := by
  classical
  exact if continues B a P v port r then input port r
    else match r with | .negative => .one | .positive _ => .bot

theorem continues_at_step_positive {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) {t : p.State}
    (h : p.step v.frame.node port = some t) (c : Colour p) :
    continues B a P v port (.positive c) ↔
      TransferPartition.Continues B a P v.frame port t c := by
  simp only [continues, h, Option.some.injEq, exists_eq_left']

theorem continues_at_step_negative {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) {t : p.State}
    (h : p.step v.frame.node port = some t) :
    continues B a P v port .negative ↔
      empty (transport B (TransferPartition.selected v.frame) port t) = false := by
  simp only [continues, h, Option.some.injEq, exists_eq_left']

theorem child_colour {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) (t : p.State) (c : Colour p) :
    present (advance B a P g v port t) (.positive c) ↔
      TransferPartition.Continues B a P v.frame port t c ∨
        TransferPartition.Born B a P v.frame port t c := by
  change hasColour (TransferPartition.advance B a P g v.frame port t) c = true ↔ _
  rw [hasColour_iff]
  constructor
  · rintro ⟨j, hj⟩
    cases ht : tagged B a P v.frame port j.val with
    | none => simp [TransferPartition.advance, ht] at hj
    | some cb =>
      obtain ⟨d,bornFlag⟩ := cb
      cases bornFlag with
      | false =>
        left
        have hd : d = c := by simpa [TransferPartition.advance, ht] using hj
        exact ⟨j, by simp [inherited, ht, hd]⟩
      | true =>
        right
        exact ⟨(by simpa [TransferPartition.advance, ht] using hj.symm), j, by simp [bornSlot, ht]⟩
  · rintro (⟨j, hj⟩ | ⟨rfl, j, hj⟩)
    · exact ⟨j, (advance_continue B a P g v.frame port t j hj).1⟩
    · exact ⟨j, advance_birth B a P g v.frame port t j hj⟩

theorem noBorn_of_unfolded_ne {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) (t : p.State)
    (h : (p.label v.frame.node).rule.unfolded ≠ some a) (c : Colour p) :
    ¬TransferPartition.Born B a P v.frame port t c := by
  rintro ⟨_, j, hj⟩
  obtain ⟨_, _, _, _, _, _, _, uh⟩ := (bornSlot_iff B a P v.frame port j.val).mp hj
  exact h uh


theorem born_at_step_positive {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) {t : p.State}
    (h : p.step v.frame.node port = some t) (c : Colour p) :
    born B a P v port (.positive c) ↔ TransferPartition.Born B a P v.frame port t c := by
  simp only [born, h, Option.some.injEq, exists_eq_left']

noncomputable def birthNames {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) (t : p.State) : List (Role p) := by
  classical
  exact (roles (advance B a P g v port t)).filter (fun r => decide (born B a P v port r))

/-- Normalize the premise to the parent's role order. A missing positive
piece is the par unit. If the old group has disappeared, there are no
positive pieces and the remaining negative entry is the theorem 1. -/
theorem normalize_premise {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) {t : p.State} (hstep : p.step v.frame.node port = some t)
    (input : Nat → Role p → Closed)
    (h : Provable ((roles (advance B a P g v port t)).map (input port))) :
    Provable ((roles v).map (inputAt B a P v input port) ++
      (birthNames B a P g v port t).map (input port)) := by
  classical
  let w := advance B a P g v port t
  let active := (roles w).filter (fun r => !decide (born B a P v port r))
  let births := birthNames B a P g v port t
  have eh : (roles w).Perm (active ++ births) := by
    simpa [active, births, birthNames, w] using
      (List.filter_append_perm (fun r => !decide (born B a P v port r)) (roles w)).symm
  have hc (c : Colour p) : (.positive c : Role p) ∈ active ↔ continues B a P v port (.positive c) := by
    rw [continues_at_step_positive B a P v port hstep]
    have rw1 : (.positive c : Role p) ∈ roles w ↔ _ :=
      (present_iff_mem_roles w _).symm.trans (child_colour B a P g v port t c)
    simp only [active, List.mem_filter, rw1, Bool.not_eq_true, decide_eq_false_iff_not,
      born_at_step_positive B a P v port hstep]
    constructor
    · rintro ⟨hC | hB, hn⟩
      · exact hC
      · simp [hB] at hn
    · exact fun hC => ⟨Or.inl hC, by simp [continues_not_born hC]⟩
  have hn : (.negative : Role p) ∈ active := by simp [active, born, roles]
  cases hEmpty : empty (transport B (TransferPartition.selected v.frame) port t) with
  | false =>
    have hneg := (continues_at_step_negative B a P v port hstep).mpr hEmpty
    have hall (r : Role p) : r ∈ active ↔ continues B a P v port r := by
      cases r with
      | negative => exact ⟨fun _ => hneg, fun _ => hn⟩
      | positive c => exact hc c
    have hsubset : ∀ r ∈ active, r ∈ roles v :=
      fun r hr => (present_iff_mem_roles v r).mp (present_of_continues B a P v port r ((hall r).mp hr))
    have hnA : active.Nodup := (roles_nodup w).filter _
    have hsrc : Provable (active.map (input port) ++ births.map (input port)) := by
      simpa only [List.map_append] using Provable.perm (eh.map (input port)) h
    have hp := Provable.padNamed (roles v) active (roles_nodup v) hnA hsubset (input port)
      (births.map (input port)) hsrc
    have agree :
        (roles v).map (fun r => if r ∈ active then input port r else Formula.bot) =
          (roles v).map (inputAt B a P v input port) := by
      apply List.map_congr_left
      intro r _
      cases r with
      | negative => simp [inputAt, hneg, hn]
      | positive c => simp [inputAt, hc c]
    rwa [agree] at hp
  | true =>
    have hw : empty (TransferPartition.selected w.frame) = true :=
      (advance_selected B a P g v.frame port t).symm ▸ hEmpty
    have hwR := roles_of_empty hw
    have hborn : births = [] := by simp [births, birthNames, ← show w = advance B a P g v port t from rfl, hwR, born]
    have hneg : ¬continues B a P v port .negative := by
      rw [continues_at_step_negative B a P v port hstep, hEmpty]
      decide
    have hpos (c : Colour p) : ¬continues B a P v port (.positive c) := by
      intro hC
      have hh := (child_colour B a P g v port t c).mpr
        (Or.inl ((continues_at_step_positive B a P v port hstep c).mp hC))
      have hm := (present_iff_mem_roles w (.positive c)).mp hh
      simp [hwR] at hm
    let src (r : Role p) : Closed := if r ∈ ([.negative] : List (Role p)) then .one else .bot
    have hp : Provable ((roles v).map src ++ []) := by
      apply Provable.padNamed (roles v) [.negative] (roles_nodup v) (by simp)
        (fun r hr => by
          have he : r = .negative := by simpa using hr
          subst r
          exact (present_iff_mem_roles v _).mp trivial) (fun _ => Formula.one) []
      simpa using Provable.one
    have hm : (roles v).map src = (roles v).map (inputAt B a P v input port) := by
      apply List.map_congr_left
      intro r _
      cases r with
      | negative => simp [src, inputAt, hneg]
      | positive c => simp [src, inputAt, hpos c]
    rw [hm] at hp
    simpa [births, hborn] using hp

theorem birthNames_of_noBirth {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) {t : p.State} (hstep : p.step v.frame.node port = some t)
    (none : ∀ c, ¬TransferPartition.Born B a P v.frame port t c) :
    birthNames B a P g v port t = [] := by
  classical
  apply List.filter_eq_nil_iff.mpr
  intro r _
  cases r with
  | negative => simp [born]
  | positive c => simp [born_at_step_positive B a P v port hstep c, none c]


/-- The owner of the principal occurrence is the corresponding positive
group, or the negative profile when the occurrence lies outside the group. -/
def principalOwner {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) : Role p :=
  match (p.label v.frame.node).rule.principal with
  | none => .negative
  | some i => match ownerAt v.frame i with
    | none => .negative
    | some c => .positive c

theorem principalOwner_present {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) :
    present v (principalOwner v) := by
  unfold principalOwner
  split
  · trivial
  · rename_i i _
    cases ho : ownerAt v.frame i with
    | none => exact True.intro
    | some c =>
      apply (hasColour_iff _ _).mpr
      by_cases h : i < (p.label v.frame.node).conclusion.length
      · exact ⟨⟨i,h⟩, by simpa [ownerAt,h] using ho⟩
      · simp [ownerAt,h] at ho

theorem owns_fibre {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) (c : Colour p) :
    owns (fibre v.frame c) = decide (Role.positive c = principalOwner v) := by
  change ((p.label v.frame.node).rule.principal.any (markedAt (fibre v.frame c))) = _
  cases h : (p.label v.frame.node).rule.principal with
  | none => simp [principalOwner, h]
  | some i =>
    cases hc : ownerAt v.frame i with
    | none => simp [principalOwner, h, markedAt_fibre, hc]
    | some d =>
      by_cases he : d = c
      · simp [principalOwner, h, markedAt_fibre, hc, he]
      · simp [principalOwner, h, markedAt_fibre, hc, he, Ne.symm he]

theorem owns_selected {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) :
    owns (TransferPartition.selected v.frame) = !decide (Role.negative = principalOwner v) := by
  change ((p.label v.frame.node).rule.principal.any (markedAt
    (TransferPartition.selected v.frame))) = _
  cases h : (p.label v.frame.node).rule.principal with
  | none => simp [principalOwner, h]
  | some i => cases hc : ownerAt v.frame i <;> simp [principalOwner, h, markedAt_selected, hc]

/-- True selects the multiplicative binary rule, false its additive analogue. -/
def binaryKind {Γ ps : _} : Rule Γ ps → Option Bool
  | .tensor .. => some true
  | .with .. => some false
  | _ => none

theorem binary_rhs {V : Type} {Γ ps : _} (r : Rule Γ ps) (mult active : Bool)
    (h : binaryKind r = some mult) (B : Assignment) (leaf : Closed) (Y : Nat → Expr V) :
    rightHandSide r active B leaf Y =
      if mult then (if active then .tensor (Y 0) (Y 1) else .par (Y 0) (Y 1))
      else (if active then .«with» (Y 0) (Y 1) else .plus (Y 0) (Y 1)) := by
  cases r <;> cases mult <;> simp_all [binaryKind, rightHandSide]

theorem binary_fields {Γ ps : _} (r : Rule Γ ps) {mult : Bool}
    (h : binaryKind r = some mult) :
    r.unfolded = none ∧ ∃ Δ Θ, ps = [Δ,Θ] := by
  cases r <;> simp_all [binaryKind, Rule.unfolded]

def binPrincipal (mult : Bool) : Closed → Closed → Closed :=
  if mult then Formula.tensor else Formula.«with»

def binSpectator (mult : Bool) : Closed → Closed → Closed :=
  if mult then Formula.par else Formula.plus

theorem binary_row {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (mult : Bool)
    (hk : binaryKind (p.label v.frame.node).rule = some mult)
    (nonempty : empty (TransferPartition.selected v.frame) = false)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (r : Role p) (presentR : present v r) :
    (row B a P mask v r).eval (fun k => input k r) =
      if r = principalOwner v then
        binPrincipal mult (inputAt B a P v input 0 r) (inputAt B a P v input 1 r)
      else binSpectator mult (inputAt B a P v input 0 r) (inputAt B a P v input 1 r) := by
  classical
  cases r with
  | negative =>
    simp only [row, nonempty, Bool.false_eq_true, ↓reduceIte,
      binary_rhs _ mult _ hk, owns_selected]
    by_cases h : Role.negative = principalOwner v <;>
      cases mult <;> simp [h, dualExpr, Expr.eval, inputAt, binPrincipal, binSpectator] <;>
      split <;> split <;> simp_all [dualExpr, Expr.eval, Formula.dual]
  | positive c =>
    have hh : empty (fibre v.frame c) = false := fibre_nonempty presentR
    simp only [row, hh, Bool.false_eq_true, ↓reduceIte,
      binary_rhs _ mult _ hk, owns_fibre]
    by_cases h : Role.positive c = principalOwner v <;>
      cases mult <;> simp [h, Expr.eval, inputAt, binPrincipal, binSpectator] <;>
      split <;> split <;> simp_all [Expr.eval]

theorem step_at_premise {p : Presentation} {v : p.State} {port : Nat} {Δ : Sequent}
    (h : (p.label v).premises[port]? = some Δ) :
    ∃ t, p.step v port = some t := by
  cases hs : p.step v port with
  | none =>
    have hp := p.agrees v port
    simp [hs, h] at hp
  | some t => exact ⟨t,rfl⟩

/-- Both ordinary binary comparison cases use the unique owner, and the
checked context-padding and sequent rules for named positions. -/
theorem binary_local {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g mult : Bool) (v : Vertex p tests)
    (hk : binaryKind (p.label v.frame.node).rule = some mult)
    (mask : Assignment → Closed → Closed) (input : Nat → Role p → Closed)
    (premise : ∀ port w, target B a P g v port = some w →
      Provable ((roles w).map (input port))) :
    Provable ((roles v).map (fun r => (row B a P mask v r).eval (fun k => input k r))) := by
  classical
  cases he : empty (TransferPartition.selected v.frame) with
  | true =>
    rw [roles_of_empty he]
    simpa [row, he, Expr.eval] using Provable.one
  | false =>
    obtain ⟨hu, Δ, Θ, hp⟩ := binary_fields (p.label v.frame.node).rule hk
    have pad (port : Nat) (ht : ∃ t, p.step v.frame.node port = some t) :
        Provable ((roles v).map (inputAt B a P v input port)) := by
      obtain ⟨t,hstep⟩ := ht
      have hpre := premise port (advance B a P g v port t) (by simp [target, hstep])
      have hn := noBorn_of_unfolded_ne B a P v port t (by simp [hu])
      have hpad := normalize_premise B a P g v port hstep input hpre
      simpa [birthNames_of_noBirth B a P g v port hstep hn] using hpad
    have h₀ := pad 0 (step_at_premise (Δ := Δ) (by simp [hp]))
    have h₁ := pad 1 (step_at_premise (Δ := Θ) (by simp [hp]))
    have owns := (present_iff_mem_roles v _).mp (principalOwner_present v)
    have hout : Provable ((roles v).map (fun r =>
        if r = principalOwner v then
          binPrincipal mult (inputAt B a P v input 0 r) (inputAt B a P v input 1 r)
        else binSpectator mult (inputAt B a P v input 0 r) (inputAt B a P v input 1 r))) := by
      cases mult
      · exact Provable.Comparison.named_additive (roles v) (roles_nodup v) owns _ _ h₀ h₁
      · exact Provable.Comparison.named_tensor (roles v) (roles_nodup v) owns _ _ h₀ h₁
    have heq := List.map_congr_left (l := roles v) (fun r hr =>
      binary_row B a P v mult hk he mask input r ((present_iff_mem_roles v r).mpr hr))
    exact heq.symm ▸ hout

end MuMALL.TransferArena
