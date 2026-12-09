import MuMALL.CyclicTrace
import MuMALL.Regular
import MuMALL.Monitor
import MuMALL.ProfileBound

/-! The concrete profile equations from the proof. A marked position is a
subset of the actual slots of the endsequent of a labelled subproof.
Automaton state is carried along a premise, rather than reinitialized there. -/

namespace MuMALL

namespace Rule

def unfolded {Γ ps} : Rule Γ ps → Option Closed
  | .mu _ E => some (.mu E)
  | .nu _ E => some (.nu E)
  | _ => none

end Rule

namespace Presentation

/-- The projection of a finite presentation viewed from any of its states. -/
def atState (p : Presentation) (s : p.State) : Presentation :=
  { p with entry := s }

@[simp] theorem atState_state (p : Presentation) (s : p.State) :
    (p.atState s).State = p.State := rfl

theorem atState_walk (p : Presentation) (s t : p.State) (u : List Nat) :
    (p.atState s).walk t u = p.walk t u := by
  induction u generalizing t with
  | nil => rfl
  | cons k rest ih =>
    change (p.step t k).bind (fun u => (p.atState s).walk u rest) =
      (p.step t k).bind (fun u => p.walk u rest)
    cases p.step t k with
    | none => rfl
    | some u => exact ih u

/-- States along a legal infinite premise path, including the chosen port. -/
structure PathFrom (p : Presentation) (s : p.State) where
  vertex : Nat → p.State
  port : Nat → Nat
  starts : vertex 0 = s
  follows : ∀ n, p.step (vertex n) (port n) = some (vertex (n + 1))

def PathFrom.word {p : Presentation} {s : p.State} (path : p.PathFrom s) :
    Nat → p.State × Nat := fun n => (path.vertex n, path.port n)

def PathFrom.toBranch {p : Presentation} {s : p.State} (path : p.PathFrom s) :
    (p.atState s).unfold.Branch where
  port := path.port
  label n := p.label (path.vertex n)
  follows n := by
    have hw : ∀ i, p.walk s (Preproof.address path.port i) = some (path.vertex i) := by
      intro i
      induction i with
      | zero => exact congrArg some path.starts.symm
      | succ i ih =>
        rw [show Preproof.address path.port (i + 1) =
          Preproof.address path.port i ++ [path.port i] from rfl,
          p.walk_append, ih]
        simp [walk, path.follows i]
    change ((p.atState s).walk s (Preproof.address path.port n)).map p.label = _
    rw [p.atState_walk, hw n]
    rfl

end Presentation

namespace Profile

/-- The mask is a partial assignment on closed binder formulas. -/
abbrev Assignment := Closed → Option Closed

abbrev Slots (p : Presentation) (s : p.State) :=
  Fin (p.label s).conclusion.length → Bool

structure Marked (p : Presentation) where
  node : p.State
  marks : Slots p node

def all (p : Presentation) (s : p.State) : Marked p :=
  ⟨s, fun _ => true⟩

def markedAt {p : Presentation} (s : Marked p) (j : Nat) : Bool :=
  if h : j < (p.label s.node).conclusion.length then s.marks ⟨j, h⟩ else false

def empty {p : Presentation} (s : Marked p) : Bool :=
  (List.finRange (p.label s.node).conclusion.length).all (fun i => !(s.marks i))

def selected {p : Presentation} (s : Marked p) : Sequent :=
  ((List.finRange (p.label s.node).conclusion.length).filter s.marks).map
    (fun i => (p.label s.node).conclusion[i.val])

def raw {p : Presentation} (maskSyntax : Closed → Closed) (s : Marked p) : Closed :=
  parAll ((selected s).map maskSyntax)

def owns {p : Presentation} (s : Marked p) : Bool :=
  (p.label s.node).rule.principal.any (markedAt s)

/-- Suppression only affects the edge of a selected principal unfolding.
Other selected occurrences remain available on that premise. -/
def suppressed {Γ ps} (r : Rule Γ ps) (a : Assignment) (j : Nat) : Bool :=
  r.principal == some j && r.unfolded.any (fun b => (a b).isSome)

def transport {p : Presentation} (a : Assignment) (s : Marked p) (port : Nat)
    (t : p.State) : Marked p :=
  ⟨t, fun j =>
    let r := (p.label s.node).rule
    match r.parent port j.val with
    | none => false
    | some i => markedAt s i && !(suppressed r a i)⟩

def Good {p : Presentation} (a : Assignment) (s : Marked p)
    (path : p.PathFrom s.node) : Prop :=
  ∃ τ : Preproof.Thread path.toBranch 0,
    markedAt s (τ.slot 0) = true ∧ τ.Progressing ∧
    ∀ n, (suppressed (p.label (path.vertex n)).rule a (τ.slot n)) = false

/-- Correctness of a chosen deterministic test on all legal path words of
this start. It has no requirements on malformed words. -/
def CorrectTest {p : Presentation} (a : Assignment) (s : Marked p)
    (monitor : Monitor.DPA (p.State × Nat)) : Prop :=
  ∀ path : p.PathFrom s.node, monitor.Accepts path.word ↔ Good a s path

def emptyAssignment : Assignment := fun _ => none

theorem all_monitor_accepts {p : Presentation} {s : p.State}
    (hc : (p.atState s).unfold.CutFree) (hv : (p.atState s).unfold.Progressing) :
    CorrectTest emptyAssignment (all p s) (Monitor.DPA.constant (p.State × Nat) true) := by
  intro path
  constructor
  · intro _
    obtain ⟨τ, hτ⟩ := hc.progressing_at_root hv path.toBranch
    refine ⟨τ, ?_, hτ, ?_⟩
    · have hB := τ.bounded 0 (Nat.le_refl _)
      change τ.slot 0 < (p.label (path.vertex 0)).conclusion.length at hB
      rw [path.starts] at hB
      change τ.slot 0 < (p.label s).conclusion.length at hB
      simp [all, markedAt, hB]
    · intro n
      cases hu : (p.label (path.vertex n)).rule.unfolded <;> simp [suppressed, emptyAssignment, hu]
  · intro _
    exact (Monitor.DPA.accepts_constant true path.word).mpr rfl

/-- The positive finite equation language needed by the profiles. -/
inductive Expr (Var : Type) where
  | constant : Closed → Expr Var
  | var : Var → Expr Var
  | tensor : Expr Var → Expr Var → Expr Var
  | par : Expr Var → Expr Var → Expr Var
  | with : Expr Var → Expr Var → Expr Var
  | plus : Expr Var → Expr Var → Expr Var

def Expr.toFormula {Var : Type} {n : Nat} (index : Var → Fin n) :
    Expr Var → Formula n
  | .constant a => a.widen
  | .var x => .var (index x)
  | .tensor x y => .tensor (x.toFormula index) (y.toFormula index)
  | .par x y => .par (x.toFormula index) (y.toFormula index)
  | .with x y => .with (x.toFormula index) (y.toFormula index)
  | .plus x y => .plus (x.toFormula index) (y.toFormula index)

def Expr.eval {Var : Type} (v : Var → Closed) : Expr Var → Closed
  | .constant a => a
  | .var x => v x
  | .tensor x y => .tensor (x.eval v) (y.eval v)
  | .par x y => .par (x.eval v) (y.eval v)
  | .with x y => .with (x.eval v) (y.eval v)
  | .plus x y => .plus (x.eval v) (y.eval v)

theorem Expr.eval_mono {Var : Type} {v w : Var → Closed} (expression : Expr Var)
    (h : ∀ x, Entails (v x) (w x)) : Entails (expression.eval v) (expression.eval w) := by
  induction expression with
  | constant => exact Entails.refl _
  | var x => exact h x
  | tensor _ _ ih₁ ih₂ => exact Entails.tensor ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact Entails.par ih₁ ih₂
  | «with» _ _ ih₁ ih₂ => exact Entails.«with» ih₁ ih₂
  | plus _ _ ih₁ ih₂ => exact Entails.plus ih₁ ih₂

def rightHandSide {Var : Type} {Γ ps} (r : Rule Γ ps) (active : Bool)
    (a : Assignment) (leaf : Closed) (Y : Nat → Expr Var) : Expr Var :=
  match r with
  | .id _ | .one | .top _ => .constant leaf
  | .tensor .. => if active then .tensor (Y 0) (Y 1) else .par (Y 0) (Y 1)
  | .with .. => if active then .with (Y 0) (Y 1) else .plus (Y 0) (Y 1)
  | .mu _ E =>
      if active then
        match a (.mu E) with
        | some P => .par (.constant P) (Y 0)
        | none => Y 0
      else Y 0
  | .nu _ E =>
      if active then
        match a (.nu E) with
        | some P => .par (.constant P) (Y 0)
        | none => Y 0
      else Y 0
  | .cut .. => .par (Y 0) (Y 1)
  | _ => Y 0

def boolVectors : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
    ((boolVectors n).map (fun f i => Fin.cases (motive := fun _ => Bool) false f i)) ++ ((boolVectors n).map (fun f i => Fin.cases (motive := fun _ => Bool) true f i))

theorem mem_boolVectors {n : Nat} (f : Fin n → Bool) : f ∈ boolVectors n := by
  induction n with
  | zero =>
    have he : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [boolVectors, he]
  | succ n ih =>
    let tail (i : Fin n) := f i.succ
    have hf : Fin.cases (f 0) tail = f := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail]
    have hm := ih tail
    cases hz : f 0
    · have h : Fin.cases false tail = f := by simpa [hz] using hf
      exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, hm, h⟩)
    · have h : Fin.cases true tail = f := by simpa [hz] using hf
      exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, hm, h⟩)

def markedCatalogue (p : Presentation) : List (Marked p) :=
  p.states.flatMap (fun s => (boolVectors (p.label s).conclusion.length).map (Marked.mk s))

theorem mem_markedCatalogue {p : Presentation} (x : Marked p) :
    x ∈ markedCatalogue p :=
  List.mem_flatMap.mpr ⟨x.node, p.exhaustive x.node,
    List.mem_map.mpr ⟨x.marks, mem_boolVectors x.marks, rfl⟩⟩

abbrev Decorated (p : Presentation) (m : Monitor.DPA (p.State × Nat)) :=
  Marked p × m.State

def decoratedCatalogue (p : Presentation) (m : Monitor.DPA (p.State × Nat)) :
    List (Decorated p m) :=
  (markedCatalogue p).flatMap (fun x => m.states.map (Prod.mk x))

theorem mem_decoratedCatalogue {p : Presentation} {m : Monitor.DPA (p.State × Nat)}
    (x : Decorated p m) : x ∈ decoratedCatalogue p m :=
  List.mem_flatMap.mpr ⟨x.1, mem_markedCatalogue x.1,
    List.mem_map.mpr ⟨x.2, m.exhaustive x.2, by cases x; rfl⟩⟩

def next {p : Presentation} {m : Monitor.DPA (p.State × Nat)} (a : Assignment)
    (x : Decorated p m) (port : Nat) : Option (Decorated p m) :=
  (p.step x.1.node port).map (fun t => (transport a x.1 port t, m.step x.2 (x.1.node, port)))

/-- One equation per decorated subtree. The monitor priority of a state
determines its block and is deliberately separate from this positive row. -/
def equation {p : Presentation} {m : Monitor.DPA (p.State × Nat)}
    (a : Assignment) (maskSyntax : Closed → Closed) (x : Decorated p m) :
    Expr (Decorated p m) :=
  if empty x.1 then .constant .bot else
    rightHandSide (p.label x.1.node).rule (owns x.1) a (raw maskSyntax x.1)
      (fun k => match next a x k with
        | none => .constant .bot
        | some y => if empty y.1 then .constant .bot else .var y)

end Profile
end MuMALL
