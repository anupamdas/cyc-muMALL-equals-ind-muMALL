import MuMALL.HES
import MuMALL.ProfilePersistence
import MuMALL.FormulaLanguage

/-! Algebra for stopping states in a fixed finite order of equation
coordinates. Dormant coordinates are retained as constant right-hand
sides. -/

namespace MuMALL.HES

universe u

def Coord.index : Coord n → Nat
  | .head => 0
  | .tail i => i.index + 1

def Coord.sign : (signs : List Sign) → Coord signs.length → Sign
  | s :: _, .head => s
  | _ :: signs, .tail i => i.sign signs

def Coord.decidableEq : (n : Nat) → DecidableEq (Coord n)
  | 0 => fun i _ => nomatch i
  | n + 1 => fun i j =>
    match i, j with
    | .head, .head => isTrue rfl
    | .head, .tail _ => isFalse (by intro h; cases h)
    | .tail _, .head => isFalse (by intro h; cases h)
    | .tail i, .tail j =>
      match decidableEq n i j with
      | isTrue h => isTrue (congrArg Coord.tail h)
      | isFalse h => isFalse (fun he => h (Coord.tail.inj he))

instance : DecidableEq (Coord n) := Coord.decidableEq n

def Coord.all : (n : Nat) → List (Coord n)
  | 0 => []
  | n + 1 => .head :: (all n).map .tail

theorem Coord.mem_all (i : Coord n) : i ∈ all n := by
  induction i with
  | head => simp [all]
  | tail i ih => simp [all, List.mem_map_of_mem ih]

variable {A : Type u} [LE A] [OrderLaws A]

omit [LE A] [OrderLaws A] in
theorem Tuple.by_coord {n} {x y : Tuple A n}
    (h : ∀ i : Coord n, Tuple.get i x = Tuple.get i y) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    exact Prod.ext (h .head) (ih (fun i => h (.tail i)))

omit [LE A] [OrderLaws A] in
@[simp] theorem Tuple.get_put_same {n} (i : Coord n) (v : A) (x : Tuple A n) :
    Tuple.get i (Tuple.put i v x) = v := by
  induction i with
  | head => rfl
  | tail i ih => exact ih x.2

omit [LE A] [OrderLaws A] in
theorem Tuple.get_put_other {n} (i j : Coord n) (v : A) (x : Tuple A n)
    (diff : j ≠ i) : Tuple.get j (Tuple.put i v x) = Tuple.get j x := by
  induction i with
  | head =>
    cases j with
    | head => exact False.elim (diff rfl)
    | tail j => rfl
  | tail i ih =>
    cases j with
    | head => rfl
    | tail j => exact ih j x.2 (fun eq => diff (congrArg Coord.tail eq))

def pinMany {n} (ls : List (Coord n)) (a : Tuple A n)
    (f : Tuple A n → Tuple A n) : Tuple A n → Tuple A n :=
  ls.foldr (fun i g => pin g i (Tuple.get i a)) f

omit [LE A] [OrderLaws A] in
theorem get_pinMany {n} (ls : List (Coord n)) (a : Tuple A n)
    (f : Tuple A n → Tuple A n) (x : Tuple A n) (i : Coord n) :
    Tuple.get i (pinMany ls a f x) =
      if i ∈ ls then Tuple.get i a else Tuple.get i (f x) := by
  induction ls with
  | nil => simp [pinMany]
  | cons j ls ih =>
    by_cases e : i = j
    · subst j
      simp [pinMany, pin]
    · change Tuple.get i (Tuple.put j (Tuple.get j a) (pinMany ls a f x)) = _
      rw [Tuple.get_put_other _ _ _ _ e, ih]
      simp [e]

namespace Language

variable (L : Language A)

theorem freezeMany (signs : List Sign) {f : Tuple A signs.length → Tuple A signs.length}
    {a : Tuple A signs.length} (ls : List (Coord signs.length))
    (hf : L.Def (.coords signs.length) (.coords signs.length) f)
    (ha : Hierarchy signs f a) :
    L.Def (.coords signs.length) (.coords signs.length) (pinMany ls a f) ∧
      Hierarchy signs (pinMany ls a f) a := by
  induction ls with
  | nil => exact ⟨hf, ha⟩
  | cons i tail ih =>
    refine ⟨?_, L.freezeExact signs ih.1 i ih.2⟩
    have comp := L.comp (f := Tuple.put i (Tuple.get i a))
      (g := pinMany tail a f) (L.definablePut i (Tuple.get i a)) ih.1
    exact comp

end Language

/-- Each earlier coordinate is constantly its specified stopped value.
No condition is imposed on coordinates at or after the distinguished one. -/
def EarlierConstant {n} (f : Tuple A n → Tuple A n) (i : Coord n) : Prop :=
  ∀ j : Coord n, j.index < i.index → ∃ k : A, ∀ x, Tuple.get j (f x) = k

/-- Coinduction at a greatest variable. All earlier variables are frozen
constants, so the ordinary outermost coinduction applies after substituting
those constants. -/
theorem closeGreatestAt : ∀ (signs : List Sign)
    {f : Tuple A signs.length → Tuple A signs.length}
    {a b : Tuple A signs.length} (i : Coord signs.length) (c : A),
    i.sign signs = .greatest →
    EarlierConstant f i →
    Hierarchy signs f a →
    Hierarchy signs (pin f i c) b →
    Tuple.Monotone f →
    c ≤ Tuple.get i (f b) →
    c ≤ Tuple.get i a
  | [], _, _, _, i, _, _, _, _, _, _, _ => nomatch i
  | s :: signs, f, a, b, .head, c, signEq, _, ha, hb, mono, post => by
    cases signEq
    exact closeOutermostGreatest signs ha hb mono post
  | s :: signs, f, a, b, .tail i, c, signEq, frozen, ha, hb, mono, post => by
    obtain ⟨k, constant⟩ := frozen .head (by simp [Coord.index])
    have firstA : a.1 = k := (congrArg Prod.fst (fixed (s :: signs) ha)).symm.trans (constant a)
    have firstB : b.1 = k := (congrArg Prod.fst (fixed (s :: signs) hb)).symm.trans (constant b)
    have innerA : Hierarchy signs (inner f k) a.2 := by
      obtain ⟨vals, _, points, _, exactTail⟩ := ha
      simpa only [← firstA, ← exactTail] using points a.1
    have innerB : Hierarchy signs (pin (inner f k) i c) b.2 := by
      obtain ⟨vals, _, points, _, exactTail⟩ := hb
      simpa only [← firstB, ← exactTail] using points b.1
    have innerFrozen : EarlierConstant (inner f k) i := by
      intro j hj
      obtain ⟨p, hp⟩ := frozen (.tail j) (Nat.succ_lt_succ hj)
      exact ⟨p, fun y => hp (k, y)⟩
    have innerPost : c ≤ Tuple.get i (inner f k b.2) := by
      rw [← firstB]
      exact post
    exact closeGreatestAt signs i c signEq innerFrozen innerA innerB
      (inner_monotone mono k) innerPost

end MuMALL.HES

namespace MuMALL.ProfilePersistence

open HES Persistence

universe u v w

variable {Vertex : Type u} {Step : Type v} {Role : Type w} {P : Premises Vertex Step}

namespace Coordinates

def tuple {A : Type} : (n : Nat) → (Coord n → A) → Tuple A n
  | 0, _ => PUnit.unit
  | n + 1, f => (f .head, tuple n (fun i => f (.tail i)))

@[simp] theorem get_tuple {A : Type} {n : Nat} (i : Coord n) (f : Coord n → A) :
    Tuple.get i (tuple n f) = f i := by
  induction i with
  | head => rfl
  | tail i ih => exact ih _

end Coordinates

/-- A fixed order of all vertex coordinates, one order for each role.
Refining equal-priority blocks to a strict order is legitimate by Bekić.
The integer rank may already include that tie-breaking refinement. -/
structure CoordinateOrder (D : Equations P Role ProofOrder) where
  signs : Role → List Sign
  vertex : ∀ r, Coord (signs r).length → Vertex
  coord : ∀ r, Vertex → Coord (signs r).length
  coord_vertex : ∀ r i, coord r (vertex r i) = i
  vertex_coord : ∀ r t, vertex r (coord r t) = t
  increasing : ∀ r i j, i.index < j.index → D.present (vertex r i) r →
    D.present (vertex r j) r → D.rank (vertex r i) r < D.rank (vertex r j) r
  greatest : ∀ r i, D.greatest (vertex r i) r → i.sign (signs r) = .greatest

namespace CoordinateOrder

variable {D : Equations P Role ProofOrder} (order : CoordinateOrder D)

def pack (row : Vertex → Role → ProofOrder) (r : Role) :
    Tuple ProofOrder (order.signs r).length :=
  Coordinates.tuple _ (fun i => row (order.vertex r i) r)

@[simp] theorem get_pack (row : Vertex → Role → ProofOrder) (r : Role)
    (i : Coord (order.signs r).length) :
    Tuple.get i (order.pack row r) = row (order.vertex r i) r := Coordinates.get_tuple _ _

noncomputable def operator (pins : Pins Vertex Role ProofOrder) (r : Role)
    (x : Tuple ProofOrder (order.signs r).length) :
    Tuple ProofOrder (order.signs r).length :=
  Coordinates.tuple _ (fun i =>
    let t := order.vertex r i
    if @decide (t ∈ pins.live) (Classical.propDecidable _) then
      D.rhs t (fun a _ => Tuple.get (order.coord r (P.target a)) x) r
    else pins.fixed t r)

theorem get_operator (pins : Pins Vertex Role ProofOrder) (r : Role)
    (x : Tuple ProofOrder (order.signs r).length) (i : Coord (order.signs r).length) :
    Tuple.get i (order.operator pins r x) =
      if @decide (order.vertex r i ∈ pins.live) (Classical.propDecidable _) then
        D.rhs (order.vertex r i) (fun a _ => Tuple.get (order.coord r (P.target a)) x) r
      else pins.fixed (order.vertex r i) r := by
  simp only [operator, Coordinates.get_tuple]

/-- Definability of a profile operator and correctness of its chosen
hierarchical solution. Definable equations admit such solutions by
MuMALL.HES.Language.solveNoParameters. -/
structure Realizes : Prop where
  definable : ∀ pin r, FormulaLanguage.language.Def
    (.coords (order.signs r).length) (.coords (order.signs r).length) (order.operator pin r)
  solved : ∀ pin r, Hierarchy (order.signs r) (order.operator pin r) (order.pack (D.solve pin) r)

theorem fixed_value (model : order.Realizes) (pin : Pins Vertex Role ProofOrder)
    (t : Vertex) (ht : t ∉ pin.live) :
    D.solve pin t = pin.fixed t := by
  funext r
  have eq := congrArg (Tuple.get (order.coord r t)) (HES.fixed _ (model.solved pin r))
  simpa [order.get_operator, order.vertex_coord, ht] using eq.symm

theorem unfold_value (model : order.Realizes) (uses : UsesContinuations D)
    (pin : Pins Vertex Role ProofOrder) (t : Vertex) (ht : t ∈ pin.live) :
    D.solve pin t = D.rhs t (fun a => D.solve pin (P.target a)) := by
  funext r
  have eq := congrArg (Tuple.get (order.coord r t)) (HES.fixed _ (model.solved pin r))
  have onlyThisRole : D.solve pin t r =
      D.rhs t (fun a _ => D.solve pin (P.target a) r) r := by
    simpa [order.get_operator, order.vertex_coord, ht] using eq.symm
  exact onlyThisRole.trans (uses t r _ _ (fun _ _ _ _ => rfl))

private theorem freeze_values (model : order.Realizes) (pin new : Pins Vertex Role ProofOrder)
    (r : Role) (sub : ∀ v ∈ new.live, v ∈ pin.live)
    (fixed : ∀ t, t ∉ new.live → new.fixed t r = D.solve pin t r) :
    ∀ t, D.solve new t r = D.solve pin t r := by
  classical
  let ls := (Coord.all (order.signs r).length).filter
    (fun i => decide (order.vertex r i ∉ new.live))
  have opEq : order.operator new r =
      pinMany ls (order.pack (D.solve pin) r) (order.operator pin r) := by
    funext x
    apply Tuple.by_coord
    intro i
    have listed : i ∈ ls ↔ order.vertex r i ∉ new.live := by
      simp [ls, Coord.mem_all]
    rw [get_pinMany]
    by_cases ht : order.vertex r i ∈ new.live
    · have old := sub _ ht
      have absent : i ∉ ls := fun h => (listed.mp h) ht
      simp [order.get_operator, ht, old, absent]
    · simp [order.get_operator, ht, listed.mpr ht, fixed _ ht]
  have frozen := (FormulaLanguage.language.freezeMany (order.signs r) ls
    (model.definable pin r) (model.solved pin r)).2
  have restored : Hierarchy (order.signs r) (order.operator new r)
      (order.pack (D.solve pin) r) := opEq.symm ▸ frozen
  have eq := HES.unique (order.signs r) (model.solved new r) restored
    (by intro x y h; exact FormulaLanguage.language.mono (model.definable new r) h)
  intro t
  simpa [order.vertex_coord] using congrArg (Tuple.get (order.coord r t)) eq

theorem value_solver (model : order.Realizes) (uses : UsesContinuations D) :
    ProfileSolver D := by
  classical
  constructor
  · exact order.fixed_value model
  · intro pin live sub
    funext t r
    exact order.freeze_values model pin (D.exact pin live) r sub (fun _ _ => rfl) t
  · intro pin z r c v i different
    exact order.freeze_values model pin (D.stop pin z r c) i
      (fun t h => ((D.mem_stop_iff pin z t r c).mp h).1)
      (fun t _ => by
        by_cases ht : t = z
        · subst t; simp [different]
        · rw [D.stop_fixed_else pin r c ht])
      v
  · exact order.unfold_value model uses
  · intro pin z r c hz hp hg hmin post
    let i := order.coord r z
    let stopped := D.stop pin z r c
    have hi : order.vertex r i = z := order.vertex_coord r z
    have opEq : order.operator stopped r = HES.pin (order.operator pin r) i c := by
      funext x
      apply Tuple.by_coord
      intro j
      by_cases same : j = i
      · subst j
        have hzStopped : z ∉ stopped.live := by simp [stopped]
        simp [order.get_operator, HES.pin, hi, hzStopped, stopped]
      · have different : order.vertex r j ≠ z := by
          intro eq
          apply same
          have eq' := congrArg (order.coord r) eq
          simpa only [order.coord_vertex] using eq'
        have mem : order.vertex r j ∈ stopped.live ↔ order.vertex r j ∈ pin.live := by
          simp [stopped, different]
        change Tuple.get j (order.operator stopped r x) =
          Tuple.get j (Tuple.put i c (order.operator pin r x))
        rw [Tuple.get_put_other _ _ _ _ same]
        by_cases live : order.vertex r j ∈ pin.live
        · simp [order.get_operator, live, mem.mpr live]
        · have absent : order.vertex r j ∉ stopped.live := fun h => live (mem.mp h)
          simp [order.get_operator, absent, live, stopped, D.stop_fixed_else pin r c different,
            congrFun (order.fixed_value model pin _ live) r]
    have frozen : EarlierConstant (order.operator pin r) i := by
      intro j hj
      by_cases alive : order.vertex r j ∈ pin.live
      · have missing : ¬ D.present (order.vertex r j) r := by
          intro present
          have rankLt := order.increasing r j i hj present (hi.symm ▸ hp)
          have rankLe := hmin (order.vertex r j) alive present
          rw [hi] at rankLt
          omega
        let zeroV := ProofOrder.ofFormula Formula.zero
        refine ⟨D.rhs (order.vertex r j) (fun _ _ => zeroV) r, ?_⟩
        intro x
        rw [order.get_operator]
        simp only [alive, decide_true, if_true]
        apply uses (order.vertex r j) r
        intro a _ src cont
        exact False.elim (missing (src ▸ D.presentSource cont))
      · exact ⟨pin.fixed (order.vertex r j) r, fun x => by simp [order.get_operator, alive]⟩
    have sign : i.sign (order.signs r) = .greatest :=
      order.greatest r i (hi.symm ▸ hg)
    have before : c ≤ Tuple.get i (order.operator pin r (order.pack (D.solve stopped) r)) := by
      rw [order.get_operator]
      simp only [hi, hz, decide_true, if_true, order.get_pack, order.vertex_coord]
      rw [uses z r (fun a _ => D.solve stopped (P.target a) r)
        (fun a => D.solve stopped (P.target a)) (fun _ _ _ _ => rfl)]
      exact post
    have hs : Hierarchy (order.signs r) (HES.pin (order.operator pin r) i c)
      (order.pack (D.solve stopped) r) := opEq ▸ model.solved stopped r
    have lo := closeGreatestAt (order.signs r) i c sign frozen (model.solved pin r) hs
      (by intro x y h; exact FormulaLanguage.language.mono (model.definable pin r) h) before
    simpa [hi] using lo


def withSolution (D : Equations P Role ProofOrder)
    (sol : Pins Vertex Role ProofOrder → Vertex → Role → ProofOrder) : Equations P Role ProofOrder :=
  {D with solve := sol}

def rebase (sol : Pins Vertex Role ProofOrder → Vertex → Role → ProofOrder) :
    CoordinateOrder (withSolution D sol) where
  signs := order.signs
  vertex := order.vertex
  coord := order.coord
  coord_vertex := order.coord_vertex
  vertex_coord := order.vertex_coord
  increasing := order.increasing
  greatest := order.greatest

def Definable : Prop :=
  ∀ pin r, FormulaLanguage.language.Def
    (.coords (order.signs r).length) (.coords (order.signs r).length) (order.operator pin r)

private theorem solution_exists (definable : order.Definable)
    (pin : Pins Vertex Role ProofOrder) (r : Role) :
    ∃ a, Hierarchy (order.signs r) (order.operator pin r) a :=
  FormulaLanguage.language.solveNoParameters (order.signs r) _ (definable pin r)

noncomputable def chooseSolve (definable : order.Definable)
    (pin : Pins Vertex Role ProofOrder) (t : Vertex) (r : Role) : ProofOrder :=
  Tuple.get (order.coord r t) (Classical.choose (order.solution_exists definable pin r))

noncomputable def realizedSystem (definable : order.Definable) : Equations P Role ProofOrder :=
  withSolution D (order.chooseSolve definable)

noncomputable def realizedOrder (definable : order.Definable) :
    CoordinateOrder (order.realizedSystem definable) :=
  order.rebase (order.chooseSolve definable)

theorem realized (definable : order.Definable) :
    (order.realizedOrder definable).Realizes := by
  refine ⟨definable, ?_⟩
  intro pin r
  have solution := Classical.choose_spec (order.solution_exists definable pin r)
  have same : (order.realizedOrder definable).pack
      ((order.realizedSystem definable).solve pin) r =
      Classical.choose (order.solution_exists definable pin r) := by
    apply Tuple.by_coord
    intro i
    rw [CoordinateOrder.get_pack]
    change Tuple.get (order.coord r (order.vertex r i)) _ = _
    rw [order.coord_vertex]
  rw [same]
  exact solution

/-- A definable finite system of profile equations has a solver in the
syntactic proof order, with the coinduction and constant-pinning laws required
by persistence. The equations carry a certificate of definability. -/
theorem realized_solver (definable : order.Definable) (uses : UsesContinuations D) :
    ProfileSolver (order.realizedSystem definable) :=
  (order.realizedOrder definable).value_solver (order.realized definable) uses

end CoordinateOrder
end MuMALL.ProfilePersistence
