import MuMALL.ProfileHierarchy
import MuMALL.ProfileLanguage

/-! Assemble the coordinate-order and definability certificates for a
finite comparison. Premise variables in a positive expression are read
at the target subproof of the indicated premise edge. -/

namespace MuMALL.ProfilePersistence

open HES Persistence

namespace CoordIndex

def toIndex {n : Nat} : Coord n → Fin (FormulaLanguage.slots (.coords n))
  | .head => ⟨0, Nat.zero_lt_succ _⟩
  | .tail i => (toIndex i).succ

def fromIndex : (n : Nat) → Fin (FormulaLanguage.slots (.coords n)) → Coord n
  | 0 => Fin.elim0
  | n + 1 => Fin.cases .head (fun i => .tail (fromIndex n i))

@[simp] theorem from_to (i : Coord n) : fromIndex n (toIndex i) = i := by
  induction i with
  | head => rfl
  | tail i ih => exact congrArg Coord.tail ih

@[simp] theorem to_from (n : Nat) (i : Fin (FormulaLanguage.slots (.coords n))) :
    toIndex (fromIndex n i) = i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => congrArg Fin.succ (ih j)) i
    apply Fin.ext
    rfl

@[simp] theorem val_to (i : Coord n) : (toIndex i).val = i.index := by
  induction i with
  | head => rfl
  | tail i ih => exact congrArg (· + 1) ih

@[simp] theorem flatten_to {A : Type} (i : Coord n) (x : Tuple A n) :
    FormulaLanguage.flatten (.coords n) x (toIndex i) = Tuple.get i x := by
  induction i with
  | head =>
    rw [show FormulaLanguage.flatten (.coords (_ + 1)) x =
      Fin.cases x.1 (FormulaLanguage.flatten (.coords _) x.2) from
      FormulaLanguage.flatten_scalar_prod _ _ _]
    rfl
  | tail i ih =>
    change FormulaLanguage.flatten (.prod .scalar _) (x.1, x.2) (toIndex i).succ = _
    rw [FormulaLanguage.flatten_scalar_prod]
    exact ih x.2

theorem sign_get (signs : List Sign) (i : Coord signs.length) :
    i.sign signs = signs.get (Fin.cast (Profile.StateCatalogue.slots_coords signs.length) (toIndex i)) := by
  induction signs with
  | nil => nomatch i
  | cons s rest ih =>
    cases i with
    | head => rfl
    | tail i => exact ih i

end CoordIndex

variable {Vertex Step Role : Type} {P : Premises Vertex Step}
variable {D : Equations P Role ProofOrder}

/-- Sort each role's states by its priority. Strictness is needed only on
present states, so the ranking can give absent positions arbitrary priorities. -/
noncomputable def CoordinateOrder.fromRankedStates (D : Equations P Role ProofOrder)
    (vertices : List Vertex) (complete : ∀ t, t ∈ vertices)
    (distinct : ∀ r x y, D.present x r → D.present y r → D.rank x r = D.rank y r → x = y)
    (greatestParity : ∀ r t, D.greatest t r → D.rank t r % 2 = 0) :
    CoordinateOrder D := by
  classical
  let cat (r : Role) := Profile.StateCatalogue.fromList (fun t => D.rank t r) vertices complete
  refine {
    signs := fun r => (cat r).signs
    vertex := fun r i => (cat r).decode (CoordIndex.toIndex i)
    coord := fun r t => CoordIndex.fromIndex _ ((cat r).encode t)
    coord_vertex := ?_
    vertex_coord := ?_
    increasing := ?_
    greatest := ?_
  }
  · intro r i
    simp
  · intro r t
    simp
  · intro r i j hij hi hj
    let x := (cat r).decode (CoordIndex.toIndex i)
    let y := (cat r).decode (CoordIndex.toIndex j)
    have hle : D.rank x r ≤ D.rank y r := (cat r).decode_sorted (by simpa using hij)
    have hne : D.rank x r ≠ D.rank y r := by
      intro h
      have eq : x = y := distinct r x y hi hj h
      have eq' := (cat r).decode_injective eq
      have idx := congrArg Fin.val eq'
      simp only [CoordIndex.val_to] at idx
      omega
    exact Nat.lt_of_le_of_ne hle hne
  · intro r i h
    have hp := greatestParity r ((cat r).decode (CoordIndex.toIndex i)) h
    rw [CoordIndex.sign_get]
    have eLen : (cat r).signs.length = (cat r).states.length := by
      simp [Profile.StateCatalogue.signs]
    change ((cat r).states.map (fun t => Profile.StateCatalogue.signAt (D.rank t r))).get _ = _
    simp only [List.get_eq_getElem, List.getElem_map]
    change Profile.StateCatalogue.signAt
      (D.rank ((cat r).decode (CoordIndex.toIndex i)) r) = _
    simp [Profile.StateCatalogue.signAt, hp]

/-- Every right-hand side given by a positive profile expression has the
definability required to solve the equations in the syntactic proof order. -/
theorem CoordinateOrder.definable_of_expr (order : CoordinateOrder D)
    (expr : Vertex → Role → Profile.Expr Step)
    (interprets : ∀ t r (inputs : Step → Role → ProofOrder),
      D.rhs t inputs r = (expr t r).evalProofOrder (fun a => inputs a r)) :
    order.Definable := by
  classical
  intro pins r
  let n := (order.signs r).length
  let X := Shape.coords n
  let index (a : Step) : Fin (FormulaLanguage.slots X) :=
    CoordIndex.toIndex (order.coord r (P.target a))
  let term (i : Fin (FormulaLanguage.slots X)) : Profile.Expr Step :=
    let t := order.vertex r (CoordIndex.fromIndex n i)
    if t ∈ pins.live then expr t r
    else .constant (ProofOrder.toFormula (pins.fixed t r))
  let code : FormulaLanguage.Code X X :=
    FormulaLanguage.tabulate X (fun i => (term i).toFormula index)
  have denotes : FormulaLanguage.evaluate (Y := X) code = order.operator pins r := by
    funext x
    apply Tuple.by_coord
    intro i
    have eqFlat :
        FormulaLanguage.flatten X (FormulaLanguage.evaluate (Y := X) code x) (CoordIndex.toIndex i) =
          FormulaLanguage.evaluate (Y := .scalar)
            (FormulaLanguage.flatten X code (CoordIndex.toIndex i)) x := by
      simp [FormulaLanguage.evaluate, FormulaLanguage.mapValue]
    rw [CoordIndex.flatten_to] at eqFlat
    rw [eqFlat]
    have codeAt : FormulaLanguage.flatten X code (CoordIndex.toIndex i) =
        (term (CoordIndex.toIndex i)).toFormula index :=
      congrFun (FormulaLanguage.flatten_tabulate X _) _
    rw [codeAt]
    rw [Profile.Expr.evaluate_code]
    simp only [term, CoordIndex.from_to, order.get_operator]
    by_cases alive : order.vertex r i ∈ pins.live
    · simp only [alive, if_true, decide_true, interprets]
      congr 1
      funext a
      exact CoordIndex.flatten_to _ _
    · simp [alive, Profile.Expr.evalProofOrder]
  rw [← denotes]
  exact FormulaLanguage.definable_formula_vector code

end MuMALL.ProfilePersistence
