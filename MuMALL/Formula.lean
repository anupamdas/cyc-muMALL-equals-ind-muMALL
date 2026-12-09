import Lean

/-!
# Formulas of propositional μMALL

`Formula n` has at most `n` free de Bruijn indices, numbered from zero.
Index zero is the most recently bound variable. The two polarities of an
atom share its natural-number name. A fixed-point variable has one syntactic
polarity. See Das, De and Saurin (FSCD 2022, Definitions 1 and 2) for the syntax.
-/

namespace MuMALL

inductive Formula : Nat → Type where
  | zero {n} : Formula n
  | top {n} : Formula n
  | bot {n} : Formula n
  | one {n} : Formula n
  | atom {n} : Nat → Bool → Formula n
  | var {n} : Fin n → Formula n
  | par {n} : Formula n → Formula n → Formula n
  | tensor {n} : Formula n → Formula n → Formula n
  | plus {n} : Formula n → Formula n → Formula n
  | «with» {n} : Formula n → Formula n → Formula n
  | mu {n} : Formula (n + 1) → Formula n
  | nu {n} : Formula (n + 1) → Formula n
  deriving DecidableEq, Repr

abbrev Closed := Formula 0
abbrev Sequent := List Closed

namespace Formula

/-- Linear negation is an operation on syntax, including open bodies. -/
def dual : Formula n → Formula n
  | .zero => .top
  | .top => .zero
  | .bot => .one
  | .one => .bot
  | .atom a p => .atom a (!p)
  | .var i => .var i
  | .par A B => .tensor A.dual B.dual
  | .tensor A B => .par A.dual B.dual
  | .plus A B => .«with» A.dual B.dual
  | .«with» A B => .plus A.dual B.dual
  | .mu A => .nu A.dual
  | .nu A => .mu A.dual

@[simp] theorem dual_dual (A : Formula n) : A.dual.dual = A := by
  induction A <;> simp [dual, *]

/-- Carry a renaming through a binder. The bound index remains fixed. -/
def liftRename (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

@[simp] theorem liftRename_zero (ρ : Fin n → Fin m) : liftRename ρ 0 = 0 := by
  simp [liftRename]

@[simp] theorem liftRename_succ (ρ : Fin n → Fin m) (i : Fin n) :
    liftRename ρ i.succ = (ρ i).succ := by
  simp [liftRename]

@[simp] theorem liftRename_id : liftRename (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem liftRename_comp (ρ : Fin n → Fin m) (τ : Fin m → Fin k) :
    liftRename τ ∘ liftRename ρ = liftRename (τ ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

/-- Rename each free index. -/
def rename (ρ : Fin n → Fin m) : Formula n → Formula m
  | .zero => .zero
  | .top => .top
  | .bot => .bot
  | .one => .one
  | .atom a p => .atom a p
  | .var i => .var (ρ i)
  | .par A B => .par (rename ρ A) (rename ρ B)
  | .tensor A B => .tensor (rename ρ A) (rename ρ B)
  | .plus A B => .plus (rename ρ A) (rename ρ B)
  | .«with» A B => .«with» (rename ρ A) (rename ρ B)
  | .mu A => .mu (rename (liftRename ρ) A)
  | .nu A => .nu (rename (liftRename ρ) A)

@[simp] theorem rename_id (A : Formula n) : rename id A = A := by
  induction A <;> simp [rename, *]

@[simp] theorem rename_rename (ρ : Fin n → Fin m) (τ : Fin m → Fin k)
    (A : Formula n) : rename τ (rename ρ A) = rename (τ ∘ ρ) A := by
  induction A generalizing m k <;> simp [rename, *]

@[simp] theorem dual_rename (ρ : Fin n → Fin m) (A : Formula n) :
    (rename ρ A).dual = rename ρ A.dual := by
  induction A generalizing m <;> simp [rename, dual, *]

/-- Shift the replacement formulas through a binder, leaving index zero bound. -/
def liftSubst (σ : Fin n → Formula m) : Fin (n + 1) → Formula (m + 1) :=
  Fin.cases (.var 0) (fun i => rename Fin.succ (σ i))

@[simp] theorem liftSubst_zero (σ : Fin n → Formula m) :
    liftSubst σ 0 = .var 0 := by
  simp [liftSubst]

@[simp] theorem liftSubst_succ (σ : Fin n → Formula m) (i : Fin n) :
    liftSubst σ i.succ = rename Fin.succ (σ i) := by
  simp [liftSubst]

/-- Simultaneous capture-avoiding substitution for the free variables. -/
def subst (σ : Fin n → Formula m) : Formula n → Formula m
  | .zero => .zero
  | .top => .top
  | .bot => .bot
  | .one => .one
  | .atom a p => .atom a p
  | .var i => σ i
  | .par A B => .par (subst σ A) (subst σ B)
  | .tensor A B => .tensor (subst σ A) (subst σ B)
  | .plus A B => .plus (subst σ A) (subst σ B)
  | .«with» A B => .«with» (subst σ A) (subst σ B)
  | .mu A => .mu (subst (liftSubst σ) A)
  | .nu A => .nu (subst (liftSubst σ) A)

/-- Replace the most recently bound index, lowering the remaining indices. -/
def instantiate (body : Formula (n + 1)) (replacement : Formula n) : Formula n :=
  subst (Fin.cases replacement Formula.var) body

@[simp] theorem liftSubst_var : liftSubst (@Formula.var n) = Formula.var := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [rename]

@[simp] theorem subst_var (A : Formula n) : subst Formula.var A = A := by
  induction A <;> simp [subst, *]

@[simp] theorem liftSubst_comp_liftRename (σ : Fin m → Formula k) (ρ : Fin n → Fin m) :
    liftSubst σ ∘ liftRename ρ = liftSubst (σ ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

@[simp] theorem subst_rename (σ : Fin m → Formula k) (ρ : Fin n → Fin m) (A : Formula n) :
    subst σ (rename ρ A) = subst (σ ∘ ρ) A := by
  induction A generalizing m k <;> simp [subst, rename, *, Function.comp_apply]

@[simp] theorem liftRename_comp_liftSubst (ρ : Fin m → Fin k) (σ : Fin n → Formula m) :
    rename (liftRename ρ) ∘ liftSubst σ = liftSubst (rename ρ ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.comp_apply, rename]
  · simp only [Function.comp_apply, liftSubst_succ, rename_rename]
    congr 1

@[simp] theorem rename_subst (ρ : Fin m → Fin k) (σ : Fin n → Formula m) (A : Formula n) :
    rename ρ (subst σ A) = subst (rename ρ ∘ σ) A := by
  induction A generalizing m k <;> simp [subst, rename, *, Function.comp_apply]

@[simp] theorem liftSubst_comp_liftSubst (τ : Fin m → Formula k) (σ : Fin n → Formula m) :
    subst (liftSubst τ) ∘ liftSubst σ = liftSubst (subst τ ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.comp_def, subst]
  · simp only [Function.comp_apply, liftSubst_succ, subst_rename, rename_subst]
    congr 1

@[simp] theorem subst_subst (τ : Fin m → Formula k) (σ : Fin n → Formula m) (A : Formula n) :
    subst τ (subst σ A) = subst (subst τ ∘ σ) A := by
  induction A generalizing m k <;> simp [subst, *, Function.comp_apply]

@[simp] theorem dual_comp_liftSubst (σ : Fin n → Formula m) :
    dual ∘ liftSubst σ = liftSubst (dual ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_apply, dual]

@[simp] theorem dual_subst (σ : Fin n → Formula m) (A : Formula n) :
    (subst σ A).dual = subst (dual ∘ σ) A.dual := by
  induction A generalizing m <;> simp [subst, dual, *, Function.comp_apply]

@[simp] theorem dual_instantiate (A : Formula (n + 1)) (C : Formula n) :
    (A.instantiate C).dual = A.dual.instantiate C.dual := by
  simp only [instantiate, dual_subst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_apply, dual]

/-- Syntactic node count, insensitive to variable names or renamings. -/
def size : Formula n → Nat
  | .par A B | .tensor A B | .plus A B | .«with» A B => A.size + B.size + 1
  | .mu A | .nu A => A.size + 1
  | _ => 1

@[simp] theorem size_rename (ρ : Fin n → Fin m) (A : Formula n) :
    (rename ρ A).size = A.size := by
  induction A generalizing m <;> simp [rename, size, *]

@[simp] theorem size_dual (A : Formula n) : A.dual.size = A.size := by
  induction A <;> simp [dual, size, *]

@[simp] theorem subst_renaming (ρ : Fin n → Fin m) (A : Formula n) :
    subst (Formula.var ∘ ρ) A = rename ρ A := by
  have lift_eq {a b : Nat} (ρ : Fin a → Fin b) : liftSubst (Formula.var ∘ ρ) =
      Formula.var ∘ liftRename ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_apply, rename]
  induction A generalizing m <;> simp [subst, rename, lift_eq, *]

/-- Shift each free variable by one. -/
def weaken (A : Formula n) : Formula (n + 1) := rename Fin.succ A

@[simp] theorem dual_weaken (A : Formula n) : A.weaken.dual = A.dual.weaken := by
  simp [weaken]

@[simp] theorem instantiate_weaken (A C : Formula n) : A.weaken.instantiate C = A := by
  simp only [instantiate, weaken, subst_rename]
  have h : (Fin.cases C Formula.var ∘ Fin.succ) = Formula.var := by
    funext i
    simp
  rw [h, subst_var]

@[simp] theorem instantiate_subst_lift (σ : Fin n → Formula m) (A : Formula (n + 1))
    (C : Formula m) : (subst (liftSubst σ) A).instantiate C = subst (Fin.cases C σ) A := by
  simp only [instantiate, subst_subst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.comp_apply, subst]
  · exact instantiate_weaken (σ j) C

/-- Regard a closed formula as living under any number of binders. -/
def widen (A : Closed) : Formula n := rename Fin.elim0 A

@[simp] theorem widen_zero (A : Closed) : A.widen = A := by
  change rename Fin.elim0 A = A
  have h : (Fin.elim0 : Fin 0 → Fin 0) = id := by
    funext i
    exact Fin.elim0 i
  rw [h, rename_id]

@[simp] theorem subst_widen (σ : Fin n → Formula m) (A : Closed) :
    subst σ (A.widen : Formula n) = (A.widen : Formula m) := by
  simp only [widen, subst_rename]
  have h : (σ ∘ Fin.elim0) = (fun i : Fin 0 => Formula.var (Fin.elim0 i)) := by
    funext i
    exact Fin.elim0 i
  rw [h]
  exact subst_renaming Fin.elim0 A

end Formula
end MuMALL
