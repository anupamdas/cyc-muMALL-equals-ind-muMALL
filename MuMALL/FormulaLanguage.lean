import MuMALL.ProofOrder

/-!
Concrete realization of HES definability by vectors of ordinary positive
formula terms. A scalar extremal fixed point is expressed by a formula binder.
-/

namespace MuMALL.FormulaLanguage

open HES

/-- Indices enumerate each left product factor before its right factor. -/
def slots : Shape → Nat
  | .unit => 0
  | .scalar => 1
  | .prod X Y => slots Y + slots X

def leftIndex (X Y : Shape) (i : Fin (slots X)) : Fin (slots (.prod X Y)) :=
  ⟨i.val, by have := i.isLt; change i.val < slots Y + slots X; omega⟩

def rightIndex (X Y : Shape) (i : Fin (slots Y)) : Fin (slots (.prod X Y)) :=
  ⟨slots X + i.val, by have := i.isLt; change slots X + i.val < slots Y + slots X; omega⟩

def flatten {A : Type} : (X : Shape) → Value A X → Fin (slots X) → A
  | .unit, _, i => Fin.elim0 i
  | .scalar, a, _ => a
  | .prod X Y, x, i =>
    if h : i.val < slots X then flatten X x.1 ⟨i.val, h⟩
    else flatten Y x.2 ⟨i.val - slots X, by
      have hi : i.val < slots Y + slots X := i.isLt
      omega⟩

def tabulate {A : Type} : (X : Shape) → (Fin (slots X) → A) → Value A X
  | .unit, _ => PUnit.unit
  | .scalar, f => f ⟨0, by decide⟩
  | .prod X Y, f => (tabulate X (f ∘ leftIndex X Y), tabulate Y (f ∘ rightIndex X Y))

@[simp] theorem flatten_left {A : Type} (X Y : Shape) (x : Value A X) (y : Value A Y)
    (i : Fin (slots X)) : flatten (.prod X Y) (x, y) (leftIndex X Y i) = flatten X x i := by
  simp [flatten, leftIndex, i.isLt]

@[simp] theorem flatten_right {A : Type} (X Y : Shape) (x : Value A X) (y : Value A Y)
    (i : Fin (slots Y)) : flatten (.prod X Y) (x, y) (rightIndex X Y i) = flatten Y y i := by
  have h : ¬slots X + i.val < slots X := by omega
  simp [flatten, rightIndex, h]
  all_goals
    apply congrArg (flatten Y y)
    apply Fin.ext
    change slots X + i.val - slots X = i.val
    omega

@[simp] theorem tabulate_flatten {A : Type} (X : Shape) (x : Value A X) :
    tabulate X (flatten X x) = x := by
  induction X with
  | unit => cases x; rfl
  | scalar => rfl
  | prod X Y ihX ihY =>
    change (tabulate X (flatten (.prod X Y) x ∘ leftIndex X Y),
      tabulate Y (flatten (.prod X Y) x ∘ rightIndex X Y)) = x
    cases x
    simp only [Function.comp_def, flatten_left, flatten_right, ihX, ihY]

@[simp] theorem flatten_tabulate {A : Type} (X : Shape) (f : Fin (slots X) → A) :
    flatten X (tabulate X f) = f := by
  funext i
  induction X with
  | unit => exact Fin.elim0 i
  | scalar =>
    change f ⟨0, by decide⟩ = f i
    congr 1
    apply Fin.ext
    change 0 = i.val
    have hi : i.val < 1 := i.isLt
    omega
  | prod X Y ihX ihY =>
    change (if h : i.val < slots X then
      flatten X (tabulate X (f ∘ leftIndex X Y)) ⟨i.val, h⟩
      else flatten Y (tabulate Y (f ∘ rightIndex X Y)) ⟨i.val - slots X, _⟩) = f i
    split
    · rename_i h
      rw [ihX]
      rfl
    · rename_i h
      rw [ihY]
      apply congrArg f
      apply Fin.ext
      change slots X + (i.val - slots X) = i.val
      omega

def mapValue {A C : Type} (X : Shape) (f : A → C) : Value A X → Value C X :=
  match X with
  | .unit => fun _ => PUnit.unit
  | .scalar => f
  | .prod X Y => fun x => (mapValue X f x.1, mapValue Y f x.2)

@[simp] theorem mapValue_mapValue {A C D : Type} (X : Shape) (f : A → C) (g : C → D)
    (x : Value A X) :
    mapValue X g (mapValue X f x) = mapValue X (fun a => g (f a)) x := by
  induction X with
  | unit => rfl
  | scalar => rfl
  | prod X Y ihX ihY => exact Prod.ext (ihX x.1) (ihY x.2)

@[simp] theorem mapValue_id {A : Type} (X : Shape) (x : Value A X) :
    mapValue X id x = x := by
  induction X with
  | unit => cases x; rfl
  | scalar => rfl
  | prod X Y ihX ihY => exact Prod.ext (ihX x.1) (ihY x.2)

theorem mapValue_congr {A C : Type} (X : Shape) {f g : A → C} (x : Value A X)
    (h : ∀ a, f a = g a) : mapValue X f x = mapValue X g x :=
  congrArg (fun f => mapValue X f x) (funext h)

@[simp] theorem flatten_mapValue {A C : Type} (X : Shape) (f : A → C) (x : Value A X) :
    flatten X (mapValue X f x) = f ∘ flatten X x := by
  funext i
  induction X with
  | unit => exact Fin.elim0 i
  | scalar => rfl
  | prod X Y ihX ihY =>
    simp only [flatten, mapValue, Function.comp_apply]
    split <;> simp only [ihX, ihY, Function.comp_apply]

@[simp] theorem mapValue_tabulate {A C : Type} (X : Shape) (f : A → C)
    (q : Fin (slots X) → A) :
    mapValue X f (tabulate X q) = tabulate X (f ∘ q) := by
  rw [← tabulate_flatten X (mapValue X f (tabulate X q)), flatten_mapValue, flatten_tabulate]

theorem flatten_le {A : Type} [LE A] (X : Shape) {x y : Value A X}
    (h : X.Le x y) (i : Fin (slots X)) : flatten X x i ≤ flatten X y i := by
  induction X with
  | unit => exact Fin.elim0 i
  | scalar => exact h
  | prod X Y ihX ihY =>
    simp only [flatten]
    split
    · exact ihX h.1 _
    · exact ihY h.2 _

theorem le_iff_flatten {A : Type} [LE A] (X : Shape) (x y : Value A X) :
    X.Le x y ↔ ∀ i, flatten X x i ≤ flatten X y i := by
  refine ⟨flatten_le X, ?_⟩
  induction X with
  | unit => intro; trivial
  | scalar => intro h; exact h ⟨0, by decide⟩
  | prod X Y ihX ihY =>
    intro h
    refine ⟨ihX x.1 y.1 ?_, ihY x.2 y.2 ?_⟩
    · intro i
      have hi := h (leftIndex X Y i)
      change flatten (.prod X Y) (x.1, x.2) (leftIndex X Y i) ≤
        flatten (.prod X Y) (y.1, y.2) (leftIndex X Y i) at hi
      simpa only [flatten_left] using hi
    · intro i
      have hi := h (rightIndex X Y i)
      change flatten (.prod X Y) (x.1, x.2) (rightIndex X Y i) ≤
        flatten (.prod X Y) (y.1, y.2) (rightIndex X Y i) at hi
      simpa only [flatten_right] using hi

theorem flatten_scalar_prod {A : Type} (P : Shape) (a : A) (p : Value A P) :
    flatten (.prod .scalar P) (a, p) = Fin.cases a (flatten P p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flatten, slots]
  · have h : ¬j.val + 1 < 1 := by omega
    simp [flatten, slots, h]

abbrev Code (X Y : Shape) := Value (Formula (slots X)) Y

noncomputable def liftValues (X : Shape) : Value Closed X → Value ProofOrder X :=
  mapValue X ProofOrder.ofFormula

noncomputable def representatives (X : Shape) : Value ProofOrder X → Value Closed X :=
  mapValue X ProofOrder.toFormula

@[simp] theorem liftValues_representatives (X : Shape) (a : Value ProofOrder X) :
    liftValues X (representatives X a) = a := by
  rw [liftValues, representatives, mapValue_mapValue]
  exact (mapValue_congr X a ProofOrder.of_to).trans (mapValue_id X a)

/-- Evaluate an ordinary open formula vector at values of the proof order. -/
noncomputable def evaluate {X Y : Shape} (c : Code X Y) (a : Value ProofOrder X) :
    Value ProofOrder Y :=
  mapValue Y (fun f => ProofOrder.ofFormula
    (Formula.subst (flatten X (representatives X a)) f)) c

theorem evaluate_mono_values (Y : Shape) (c : Value (Formula n) Y)
    {σ τ : Fin n → Closed} (h : ∀ i, Entails (σ i) (τ i)) :
    Y.Le (mapValue Y (fun f => ProofOrder.ofFormula (Formula.subst σ f)) c)
      (mapValue Y (fun f => ProofOrder.ofFormula (Formula.subst τ f)) c) := by
  induction Y with
  | unit => trivial
  | scalar => exact c.subst_mono h
  | prod X Y ihX ihY => exact ⟨ihX c.1, ihY c.2⟩

theorem evaluate_mono {X Y : Shape} (c : Code X Y) {a b : Value ProofOrder X}
    (h : X.Le a b) : Y.Le (evaluate c a) (evaluate c b) := by
  apply evaluate_mono_values
  intro i
  change ProofOrder.ofFormula (flatten X (representatives X a) i) ≤
    ProofOrder.ofFormula (flatten X (representatives X b) i)
  have e (x : Value ProofOrder X) :
      ProofOrder.ofFormula (flatten X (representatives X x) i) = flatten X x i := by
    have he := congrFun (flatten_mapValue X ProofOrder.ofFormula (representatives X x)) i
    change flatten X (liftValues X (representatives X x)) i =
      ProofOrder.ofFormula (flatten X (representatives X x) i) at he
    rw [liftValues_representatives] at he
    exact he.symm
  rw [e a, e b]
  exact flatten_le X h i

theorem evaluate_from_closed {X Y : Shape} (c : Code X Y) (a : Value Closed X) :
    evaluate c (liftValues X a) =
      mapValue Y (fun f => ProofOrder.ofFormula (Formula.subst (flatten X a) f)) c := by
  let v := representatives X (liftValues X a)
  have heq (i : Fin (slots X)) :
      ProofOrder.ofFormula (flatten X v i) = ProofOrder.ofFormula (flatten X a i) := by
    have he := congrArg (fun x => flatten X x i) (liftValues_representatives X (liftValues X a))
    change flatten X (mapValue X ProofOrder.ofFormula v) i =
      flatten X (mapValue X ProofOrder.ofFormula a) i at he
    simpa [Function.comp_apply] using he
  apply mapValue_congr Y c
  intro f
  apply ProofOrder.mk_eq
  · apply f.subst_mono
    intro i
    change ProofOrder.ofFormula (flatten X v i) ≤ ProofOrder.ofFormula (flatten X a i)
    rw [heq]
    exact OrderLaws.refl _
  · apply f.subst_mono
    intro i
    change ProofOrder.ofFormula (flatten X a i) ≤ ProofOrder.ofFormula (flatten X v i)
    rw [heq]
    exact OrderLaws.refl _

/-- Extensional definability of a formula-vector function. -/
def Definable (X Y : Shape) (f : Value ProofOrder X → Value ProofOrder Y) : Prop :=
  ∃ c : Code X Y, f = evaluate c

theorem definable_formula_vector {X Y : Shape} (c : Code X Y) :
    Definable X Y (evaluate c) := ⟨c, rfl⟩

theorem evaluate_variables {X Y : Shape} (ρ : Fin (slots Y) → Fin (slots X))
    (a : Value ProofOrder X) :
    evaluate (tabulate Y (Formula.var ∘ ρ)) a = tabulate Y (flatten X a ∘ ρ) := by
  unfold evaluate
  rw [mapValue_tabulate]
  apply congrArg (tabulate Y)
  funext i
  have hf := congrFun (flatten_mapValue X ProofOrder.ofFormula (representatives X a)) (ρ i)
  change flatten X (liftValues X (representatives X a)) (ρ i) =
    ProofOrder.ofFormula (flatten X (representatives X a) (ρ i)) at hf
  rw [liftValues_representatives] at hf
  exact hf.symm

theorem definable_id (X : Shape) : Definable X X id := by
  refine ⟨tabulate X Formula.var, ?_⟩
  funext a
  change a = evaluate (tabulate X (Formula.var ∘ id)) a
  rw [evaluate_variables]
  exact (tabulate_flatten X a).symm

theorem definable_constant (X Y : Shape) (v : Value ProofOrder Y) :
    Definable X Y (fun _ => v) := by
  refine ⟨mapValue Y (fun a : Closed => (a.widen : Formula (slots X))) (representatives Y v), ?_⟩
  funext a
  unfold evaluate
  rw [mapValue_mapValue]
  symm
  apply Eq.trans (b := liftValues Y (representatives Y v))
  · unfold liftValues
    apply mapValue_congr
    intro b
    simp
  · exact liftValues_representatives Y v

theorem definable_first (X Y : Shape) : Definable (.prod X Y) X Prod.fst := by
  refine ⟨tabulate X (Formula.var ∘ leftIndex X Y), ?_⟩
  funext a
  rw [evaluate_variables]
  change a.1 = tabulate X (flatten (.prod X Y) a ∘ leftIndex X Y)
  have h : flatten (.prod X Y) a ∘ leftIndex X Y = flatten X a.1 := by
    funext i
    exact flatten_left X Y a.1 a.2 i
  rw [h, tabulate_flatten]

theorem definable_second (X Y : Shape) : Definable (.prod X Y) Y Prod.snd := by
  refine ⟨tabulate Y (Formula.var ∘ rightIndex X Y), ?_⟩
  funext a
  rw [evaluate_variables]
  change a.2 = tabulate Y (flatten (.prod X Y) a ∘ rightIndex X Y)
  have h : flatten (.prod X Y) a ∘ rightIndex X Y = flatten Y a.2 := by
    funext i
    exact flatten_right X Y a.1 a.2 i
  rw [h, tabulate_flatten]

theorem definable_pair {X Y Z : Shape} {f : Value ProofOrder X → Value ProofOrder Y}
    {g : Value ProofOrder X → Value ProofOrder Z} (hf : Definable X Y f)
    (hg : Definable X Z g) : Definable X (.prod Y Z) (fun a => (f a, g a)) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cg, rfl⟩ := hg
  exact ⟨(cf, cg), rfl⟩

theorem definable_comp {X Y Z : Shape} {f : Value ProofOrder Y → Value ProofOrder Z}
    {g : Value ProofOrder X → Value ProofOrder Y} (hf : Definable Y Z f)
    (hg : Definable X Y g) : Definable X Z (fun a => f (g a)) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cg, rfl⟩ := hg
  refine ⟨mapValue Z (Formula.subst (flatten Y cg)) cf, ?_⟩
  funext a
  let σ := flatten X (representatives X a)
  let ca := mapValue Y (Formula.subst σ) cg
  have hca : evaluate cg a = liftValues Y ca := by
    unfold liftValues ca
    rw [mapValue_mapValue]
    rfl
  rw [hca, evaluate_from_closed cf ca]
  change mapValue Z (fun f => ProofOrder.ofFormula (Formula.subst (flatten Y ca) f)) cf =
    mapValue Z (fun f => ProofOrder.ofFormula (Formula.subst σ f))
      (mapValue Z (Formula.subst (flatten Y cg)) cf)
  rw [mapValue_mapValue]
  apply mapValue_congr Z cf
  intro c
  unfold ca
  rw [flatten_mapValue, Formula.subst_subst]

theorem evaluate_body {P : Shape} (c : Code (.prod .scalar P) .scalar)
    (p : Value ProofOrder P) :
    (fun t : ProofOrder => evaluate (Y := .scalar) c (t, p)) =
      ProofOrder.instantiate (c.subst (Formula.liftSubst (flatten P (representatives P p)))) := by
  funext t
  let σ := flatten P (representatives P p)
  change ProofOrder.ofFormula (c.subst (flatten (.prod .scalar P)
    (ProofOrder.toFormula t, representatives P p))) =
    ProofOrder.instantiate (c.subst (Formula.liftSubst σ)) t
  rw [flatten_scalar_prod, ← Formula.instantiate_subst_lift,
    ← ProofOrder.instantiate_ofFormula, ProofOrder.of_to]

theorem definable_bind {P : Shape} (s : HES.Sign) {f : ProofOrder × Value ProofOrder P → ProofOrder}
    (hf : Definable (.prod .scalar P) .scalar f) :
    ∃ a : Value ProofOrder P → ProofOrder, Definable P .scalar a ∧
      ∀ p, HES.ExtremalFixedPoint s (fun t => f (t, p)) (a p) := by
  obtain ⟨c, rfl⟩ := hf
  cases s with
  | least =>
    refine ⟨evaluate (X := P) (Y := .scalar) (.mu c), definable_formula_vector _, ?_⟩
    intro p
    rw [evaluate_body c p]
    exact ProofOrder.mu_extremalFixedPoint _
  | greatest =>
    refine ⟨evaluate (X := P) (Y := .scalar) (.nu c), definable_formula_vector _, ?_⟩
    intro p
    rw [evaluate_body c p]
    exact ProofOrder.nu_extremalFixedPoint _

/-- The concrete finite product language on the poset of finitary formulas. -/
noncomputable def language : HES.Language ProofOrder where
  Def := Definable
  mono := by rintro X Y f ⟨c, rfl⟩ a b h; exact evaluate_mono c h
  ident := definable_id
  constant := definable_constant
  first := definable_first
  second := definable_second
  pair := definable_pair
  comp := definable_comp
  bind := by
    intro P f s hf
    exact definable_bind (P := P) (f := f) s hf

/-- Every ordinary finite ordered system written as formula-vector syntax has
an exact hierarchy solution in the finitary proof order. -/
theorem equation_vector_solvable (signs : List HES.Sign)
    (c : Code (.coords signs.length) (.coords signs.length)) :
    ∃ a, HES.Hierarchy signs (evaluate c) a :=
  language.solveNoParameters signs (evaluate c) (definable_formula_vector c)

end MuMALL.FormulaLanguage
