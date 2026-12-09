import MuMALL.TransferOwners
import MuMALL.MonitorFamily
import MuMALL.Persistence

/-! The finite comparison arena records the exact ownership partition
and current deterministic monitor states. It is built from the actual
premise relation without choosing any trace or accepting branch. -/

namespace MuMALL.TransferArena

open Profile TransferPartition

abbrev Start (p : Presentation) := Bool × Marked p
abbrev TestFamily (p : Presentation) := Start p → Monitor.DPA.{0,0} (p.State × Nat)

def indices (p : Presentation) : Monitor.FiniteStates where
  State := Start p
  states := (markedCatalogue p).flatMap (fun s => [(false, s), (true, s)])
  exhaustive := by
    rintro ⟨b, s⟩
    apply List.mem_flatMap.mpr
    exact ⟨s, mem_markedCatalogue s, by cases b <;> simp⟩

abbrev Track {p : Presentation} (tests : TestFamily p) :=
  Monitor.DPA.FamilyState (indices p) tests

def Track.initial {p : Presentation} (tests : TestFamily p) (old : Bool) (s : Marked p) :
    Track tests :=
  ⟨(old, s), (tests (old, s)).initial⟩

def Track.read {p : Presentation} {tests : TestFamily p} (q : Track tests)
    (l : p.State × Nat) : Track tests :=
  ⟨q.1, (tests q.1).step q.2 l⟩

def Track.priority {p : Presentation} {tests : TestFamily p} (q : Track tests) : Nat :=
  (tests q.1).priority q.2

inductive Role (p : Presentation) where
  | negative
  | positive (name : Colour p)
  deriving DecidableEq

structure Vertex (p : Presentation) (tests : TestFamily p) where
  frame : Partition p
  negative : Track tests
  positive : Colour p → Track tests

def hasColour {p : Presentation} (s : Partition p) (c : Colour p) : Bool :=
  (List.finRange (p.label s.node).conclusion.length).any (fun j => s.owner j == some c)

private theorem mem_range {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  simpa using List.getElem_mem h

theorem hasColour_iff {p : Presentation} (s : Partition p) (c : Colour p) :
    hasColour s c = true ↔ ∃ j, s.owner j = some c := by
  simp only [hasColour, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, mem_range j, hj⟩⟩

def roles {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) : List (Role p) :=
  .negative :: ((List.finRange (width p + 1)).filter (hasColour v.frame)).map .positive

def present {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) :
    Role p → Prop
  | .negative => True
  | .positive c => hasColour v.frame c = true

theorem present_iff_mem_roles {p : Presentation} {tests : TestFamily p} (v : Vertex p tests)
    (r : Role p) : present v r ↔ r ∈ roles v := by
  cases r with
  | negative => simp [present, roles]
  | positive c => simp [present, roles, mem_range]

theorem roles_nodup {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) :
    (roles v).Nodup := by
  have hnodup : (List.finRange (width p + 1)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h ltEq
    have hval := congrArg Fin.val ltEq
    simp at hval
    omega
  apply List.nodup_cons.mpr
  refine ⟨by simp, ?_⟩
  have hh := hnodup.filter (hasColour v.frame)
  exact hh.map _ (fun a b hn he => hn (Role.positive.inj he))

def entry {p : Presentation} (tests : TestFamily p) (s : Marked p) : Vertex p tests where
  frame := start s
  negative := Track.initial tests true s
  positive := fun c => Track.initial tests false (fibre (start s) c)

noncomputable def advance {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) (t : p.State) : Vertex p tests := by
  classical
  let frame := TransferPartition.advance B a P g v.frame port t
  let letter := (v.frame.node, port)
  exact ⟨frame, v.negative.read letter,
    fun c => if TransferPartition.Continues B a P v.frame port t c
      then (v.positive c).read letter
      else Track.initial tests (frame.old c) (fibre frame c)⟩

noncomputable def target {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) : Option (Vertex p tests) :=
  (p.step v.frame.node port).map (advance B a P g v port)

theorem advance_positive_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) (t : p.State) (c : Colour p)
    (h : TransferPartition.Continues B a P v.frame port t c) :
    (advance B a P g v port t).positive c = (v.positive c).read (v.frame.node, port) := by
  classical
  simp [advance, h]

theorem advance_positive_born {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests)
    (port : Nat) (t : p.State) (c : Colour p)
    (h : TransferPartition.Born B a P v.frame port t c) :
    (advance B a P g v port t).positive c =
      Track.initial tests g (fibre (advance B a P g v port t).frame c) := by
  classical
  have hnc : ¬ TransferPartition.Continues B a P v.frame port t c :=
    fun hc => continues_not_born hc h
  have hm : (TransferPartition.advance B a P g v.frame port t).old c = g := by
    rw [h.1]
    exact advance_birth_mode B a P g _ _ _
  simp [advance, hnc, hm]

def priority {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) : Role p → Nat
  | .negative => v.negative.priority + 1
  | .positive c => (v.positive c).priority

def catalogue {p : Presentation} (tests : TestFamily p) : List (Vertex p tests) :=
  (TransferPartition.catalogue p).flatMap fun s =>
    let tracks := Monitor.DPA.familyStates (indices p) tests
    tracks.flatMap fun q => (vectors tracks (width p + 1)).map (Vertex.mk s q)

theorem mem_catalogue {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) :
    v ∈ catalogue tests :=
  List.mem_flatMap.mpr ⟨v.frame, TransferPartition.mem_catalogue _,
    List.mem_flatMap.mpr ⟨v.negative, Monitor.DPA.familyStates_exhaustive _ _ _,
      List.mem_map.mpr ⟨v.positive, mem_vectors _ (Monitor.DPA.familyStates_exhaustive _ _) _,
        by cases v; rfl⟩⟩⟩

/-- Genuine continuation follows the chosen premise. Numerical reuse is
tested separately by the allocation's birth predicate. -/
def continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) :
    Role p → Prop
  | .negative => ∃ t, p.step v.frame.node port = some t ∧
      empty (transport B (selected v.frame) port t) = false
  | .positive c => ∃ t, p.step v.frame.node port = some t ∧
      TransferPartition.Continues B a P v.frame port t c

def born {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) :
    Role p → Prop
  | .negative => False
  | .positive c => ∃ t, p.step v.frame.node port = some t ∧
      TransferPartition.Born B a P v.frame port t c

theorem not_born_of_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) (r : Role p) :
    continues B a P v port r → ¬ born B a P v port r := by
  cases r with
  | negative => simp [born]
  | positive c =>
    rintro ⟨t, ht, hcont⟩ ⟨t', ht', hborn⟩
    have hh := Option.some.inj (ht.symm.trans ht')
    subst t'
    exact continues_not_born hcont hborn

theorem present_of_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) (r : Role p) :
    continues B a P v port r → present v r := by
  cases r with
  | negative => simp [present]
  | positive c =>
    rintro ⟨t, _, j, hj⟩
    have ht : tagged B a P v.frame port j.val = some (c, false) := by
      cases htag : tagged B a P v.frame port j.val with
      | none => simp [inherited, htag] at hj
      | some cf =>
        rcases cf with ⟨c', f⟩
        cases f <;> simp_all [inherited]
    obtain ⟨i, _, hi, _, _⟩ := (tagged_some_iff B a P _ _ _ _ _).mp ht
    apply (hasColour_iff _ _).mpr
    by_cases hlen : i < (p.label v.frame.node).conclusion.length
    · exact ⟨⟨i, hlen⟩, by simpa [ownerAt, hlen] using hi⟩
    · simp [ownerAt, hlen] at hi

def dualExpr {V : Type} : Expr V → Expr V
  | .constant a => .constant a.dual
  | .var x => .var x
  | .tensor a b => .par (dualExpr a) (dualExpr b)
  | .par a b => .tensor (dualExpr a) (dualExpr b)
  | .with a b => .plus (dualExpr a) (dualExpr b)
  | .plus a b => .with (dualExpr a) (dualExpr b)

theorem eval_dualExpr {V : Type} (e : Expr V) (val : V → Closed) :
    (dualExpr e).eval val = (e.eval (fun v => (val v).dual)).dual := by
  induction e <;> simp [dualExpr, Expr.eval, Formula.dual, *]

/-- Equation expressions for the local sequent comparison. The only
variables are the continuing inputs at the indicated premise ports. -/
noncomputable def row {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (mask : Assignment → Closed → Closed)
    (v : Vertex p tests) (r : Role p) : Expr Nat := by
  classical
  let rule := (p.label v.frame.node).rule
  let Y := fun k => if continues B a P v k r then Expr.var k else Expr.constant .bot
  match r with
  | .negative =>
    let s := selected v.frame
    exact if empty s then .constant .one
      else dualExpr (rightHandSide rule (owns s) B (raw (mask B) s) Y)
  | .positive c =>
    let s := fibre v.frame c
    let α := roleAssignment B a P v.frame c
    exact if empty s then .constant .bot
      else rightHandSide rule (owns s) α (raw (mask α) s) Y


theorem premise_count {Γ ps} (r : Rule Γ ps) : ps.length ≤ 2 := by
  cases r <;> simp

theorem port_bound {p : Presentation} {v t : p.State} {port : Nat}
    (h : p.step v port = some t) : port < 2 := by
  have hp := p.agrees v port
  rw [h] at hp
  have hx : (p.label v).premises[port]? = some (p.label t).conclusion := hp.symm
  obtain ⟨hport, _⟩ := List.getElem?_eq_some_iff.mp hx
  exact Nat.lt_of_lt_of_le hport (premise_count (p.label v).rule)

def active {p : Presentation} {tests : TestFamily p} (v : Vertex p tests) : Prop :=
  empty (selected v.frame) = false

structure Context (p : Presentation) (tests : TestFamily p) where
  blocked : Assignment
  binderFormula : Closed
  parameter : Closed
  greatest : Bool
  marked : Marked p

namespace Context

variable {p : Presentation} {tests : TestFamily p}

def first (ctx : Context p tests) : Vertex p tests := entry tests ctx.marked

noncomputable def next (ctx : Context p tests) (v : Vertex p tests) (k : Nat) :
    Option (Vertex p tests) :=
  target ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest v k

/-- The arena is stopped at an empty selected group. All surviving states
are taken from finite paths from the genuine marked entry. -/
inductive Reachable (ctx : Context p tests) : Vertex p tests → Prop
  | root : Reachable ctx ctx.first
  | step {v w : Vertex p tests} (pre : Reachable ctx v) (nonempty : active v)
      (port : Fin 2) (next : ctx.next v port.val = some w) : Reachable ctx w

abbrev Node (ctx : Context p tests) := {v : Vertex p tests // ctx.Reachable v}

def root (ctx : Context p tests) : ctx.Node := ⟨ctx.first, .root⟩

noncomputable def nodes (ctx : Context p tests) : List ctx.Node := by
  classical
  exact (catalogue tests).filterMap (fun v => if h : ctx.Reachable v then some ⟨v, h⟩ else none)

theorem mem_nodes (ctx : Context p tests) (v : ctx.Node) : v ∈ ctx.nodes := by
  classical
  apply List.mem_filterMap.mpr
  exact ⟨v.val, mem_catalogue _, by simp [v.property]⟩

abbrev Edge (ctx : Context p tests) := ctx.Node × Fin 2

noncomputable def edges (ctx : Context p tests) : List ctx.Edge :=
  ctx.nodes.flatMap (fun v => (List.finRange 2).map (Prod.mk v))

theorem mem_edges (ctx : Context p tests) (e : ctx.Edge) : e ∈ ctx.edges :=
  List.mem_flatMap.mpr ⟨e.1, ctx.mem_nodes e.1,
    List.mem_map.mpr ⟨e.2, mem_range e.2, by cases e; rfl⟩⟩

def base (ctx : Context p tests) (e : ctx.Edge) : Prop :=
  active e.1.val ∧ (ctx.next e.1.val e.2.val).isSome = true

theorem base_iff {ctx : Context p tests} (e : ctx.Edge) :
    ctx.base e ↔ active e.1.val ∧ ∃ t, p.step e.1.val.frame.node e.2.val = some t := by
  cases hs : p.step e.1.val.frame.node e.2.val <;> simp [base, next, target, hs]

noncomputable def dst (ctx : Context p tests) (e : ctx.Edge) : ctx.Node := by
  classical
  let v := e.1
  exact if h : active v.val then
    match g : ctx.next v.val e.2.val with
    | none => v
    | some w => ⟨w, .step v.property h e.2 g⟩
  else v

noncomputable def premises (ctx : Context p tests) : Persistence.Premises ctx.Node ctx.Edge where
  source := Prod.fst
  target := ctx.dst

theorem dst_of_step {ctx : Context p tests} (e : ctx.Edge) {t : p.State}
    (hact : active e.1.val) (h : p.step e.1.val.frame.node e.2.val = some t) :
    (ctx.dst e).val =
      advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest e.1.val e.2.val t := by
  classical
  unfold dst
  simp only [dif_pos hact]
  have he : ctx.next e.1.val e.2.val =
      some (advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest e.1.val e.2.val t) :=
    by simp [next, target, h]
  split
  · rename_i hn
    rw [he] at hn
    contradiction
  · rename_i w hn
    exact Option.some.inj (hn.symm.trans he)

theorem advance_preserves_mode {ctx : Context p tests} {v : Vertex p tests}
    {port : Nat} {t : p.State} {c : Colour p}
    (h : TransferPartition.Continues ctx.blocked ctx.binderFormula ctx.parameter v.frame port t c) :
    (advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest v port t).frame.old c =
      v.frame.old c := by
  obtain ⟨j, hj⟩ := h
  exact (advance_continue ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest v.frame port t j hj).2

theorem reachable_trackers {ctx : Context p tests} {v : Vertex p tests} (h : ctx.Reachable v) :
    v.negative.1 = (true, ctx.marked) ∧
      ∀ c, (v.positive c).1.1 = v.frame.old c := by
  classical
  induction h with
  | root => exact ⟨rfl, fun _ => rfl⟩
  | @step v w pre nonempty port hn ih =>
    have hs : ∃ t, p.step v.frame.node port.val = some t := by
      cases hstep : p.step v.frame.node port.val with
      | none => simp [next, target, hstep] at hn
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hs
    have hw : w = advance ctx.blocked ctx.binderFormula ctx.parameter ctx.greatest v port.val t := by
      simpa [next, target, ht] using hn.symm
    subst w
    refine ⟨ih.1, ?_⟩
    intro c
    by_cases hc : TransferPartition.Continues ctx.blocked ctx.binderFormula ctx.parameter
        v.frame port.val t c
    · rw [advance_positive_continues _ _ _ _ _ _ _ _ hc, advance_preserves_mode hc]
      exact ih.2 c
    · simp [advance, hc, Track.initial]

end Context


theorem empty_false_iff {p : Presentation} (s : Marked p) :
    empty s = false ↔ ∃ j, s.marks j = true := by
  classical
  have htrue : empty s = true ↔ ∀ j, s.marks j = false := by
    simp [empty, List.all_eq_true, mem_range]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hh : empty s = true := htrue.mpr (fun j => by
      cases hy : s.marks j
      · rfl
      · exact False.elim (hn ⟨j, hy⟩))
    rw [h] at hh
    contradiction
  · rintro ⟨j, hj⟩
    cases he : empty s
    · rfl
    · have hh := htrue.mp he j
      rw [hj] at hh
      contradiction

theorem fibre_nonempty_iff {p : Presentation} (s : Partition p) (c : Colour p) :
    empty (fibre s c) = false ↔ hasColour s c = true := by
  rw [empty_false_iff, hasColour_iff]
  simp [fibre]

theorem active_of_present_positive {p : Presentation} {tests : TestFamily p}
    (v : Vertex p tests) (c : Colour p) (h : present v (.positive c)) : active v := by
  obtain ⟨j, hj⟩ := (hasColour_iff _ _).mp h
  exact (empty_false_iff _).mpr ⟨j, by simp [TransferPartition.selected, hj]⟩

theorem active_of_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) (r : Role p)
    (h : continues B a P v port r) : active v := by
  cases r with
  | positive c => exact active_of_present_positive _ _ (present_of_continues _ _ _ _ _ _ h)
  | negative =>
    obtain ⟨t, _, hn⟩ := h
    obtain ⟨j, hj⟩ := (empty_false_iff _).mp hn
    change (match (p.label v.frame.node).rule.parent port j.val with
      | none => false
      | some i => markedAt (selected v.frame) i && !(suppressed (p.label v.frame.node).rule B i)) =
        true at hj
    cases hp : (p.label v.frame.node).rule.parent port j.val with
    | none => simp [hp] at hj
    | some i =>
      rw [hp] at hj
      have hm := (Bool.and_eq_true_iff.mp hj).1
      by_cases hi : i < (p.label v.frame.node).conclusion.length
      · exact (empty_false_iff _).mpr ⟨⟨i, hi⟩, by simpa [markedAt, TransferPartition.selected, hi] using hm⟩
      · simp [markedAt, TransferPartition.selected, hi] at hm

theorem port_of_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat) (r : Role p)
    (h : continues B a P v port r) : port < 2 := by
  cases r <;> obtain ⟨t, ht, _⟩ := h <;> exact port_bound ht

theorem continues_iff_profile_transport {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (v : Vertex p tests) (port : Nat)
    (t : p.State) (c : Colour p) (ht : p.step v.frame.node port = some t) :
    continues B a P v port (.positive c) ↔
      empty (transport (roleAssignment B a P v.frame c) (fibre v.frame c) port t) = false := by
  rw [empty_false_iff]
  constructor
  · rintro ⟨u, hu, j, hj⟩
    have he := Option.some.inj (hu.symm.trans ht)
    subst u
    exact ⟨j, (inherited_iff_transport B a P _ _ _ _ _).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨t, ht, j, (inherited_iff_transport B a P _ _ _ _ _).mpr hj⟩

/-- When a role continues, the whole set of its currently marked occurrences
is the profile's own transported marked set. -/
theorem advance_fibre_of_continues {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (g : Bool) (v : Vertex p tests) (port : Nat)
    (t : p.State) (c : Colour p)
    (hc : TransferPartition.Continues B a P v.frame port t c) :
    fibre (advance B a P g v port t).frame c =
      transport (roleAssignment B a P v.frame c) (fibre v.frame c) port t :=
  advance_fibre_of_nonfresh B a P g _ _ _ _ (continues_not_fresh hc)

def portVariables {V : Type} : Expr V → List V
  | .constant _ => []
  | .var j => [j]
  | .tensor a b | .par a b | .with a b | .plus a b => portVariables a ++ portVariables b

theorem portVariables_dual {V : Type} (e : Expr V) :
    portVariables (dualExpr e) = portVariables e := by
  induction e <;> simp [portVariables, dualExpr, *]

private theorem rhs_portVariables {V : Type} {Γ ps} (r : Rule Γ ps) (owns : Bool)
    (B : Assignment) (leaf : Closed) (Y : Nat → Expr V) {k : V}
    (h : k ∈ portVariables (rightHandSide r owns B leaf Y)) :
    ∃ i, k ∈ portVariables (Y i) := by
  cases r with
  | tensor _ _ _ _ | «with» _ _ _ | cut _ _ _ =>
    cases owns <;> simp [rightHandSide, portVariables] at h <;>
      exact h.elim (fun hh => ⟨0, hh⟩) (fun hh => ⟨1, hh⟩)
  | mu _ E =>
    cases owns <;> cases hm : B (.mu E) <;>
      simp [rightHandSide, portVariables, hm] at h <;> exact ⟨0, h⟩
  | nu _ E =>
    cases owns <;> cases hm : B (.nu E) <;>
      simp [rightHandSide, portVariables, hm] at h <;> exact ⟨0, h⟩
  | _ => simp [rightHandSide, portVariables] at h <;> exact ⟨0, h⟩

theorem row_uses_continuations {p : Presentation} {tests : TestFamily p}
    (B : Assignment) (a P : Closed) (mask : Assignment → Closed → Closed)
    (v : Vertex p tests) (r : Role p) {k : Nat}
    (h : k ∈ portVariables (row B a P mask v r)) :
    continues B a P v k r := by
  classical
  let Y := fun j => if continues B a P v j r then Expr.var j else Expr.constant .bot
  have hmember : ∃ j, k ∈ portVariables (Y j) := by
    cases r with
    | negative =>
      change k ∈ portVariables (if empty (selected v.frame) then .constant .one else
        dualExpr (rightHandSide _ _ _ _ Y)) at h
      split at h
      · simp [portVariables] at h
      · rw [portVariables_dual] at h
        exact rhs_portVariables _ _ _ _ _ h
    | positive c =>
      change k ∈ portVariables (if empty (fibre v.frame c) then .constant .bot else
        rightHandSide _ _ _ _ Y) at h
      split at h
      · simp [portVariables] at h
      · exact rhs_portVariables _ _ _ _ _ h
  obtain ⟨j, hj⟩ := hmember
  dsimp [Y] at hj
  split at hj
  · rename_i hc
    have he : k = j := by simpa [portVariables] using hj
    subst k
    exact hc
  · simp [portVariables] at hj

end MuMALL.TransferArena
