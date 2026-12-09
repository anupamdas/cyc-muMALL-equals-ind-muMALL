import MuMALL.ProfileBound
import MuMALL.HES

/-! The proof order of ordinary closed μMALL formulas. Its extremal fixed points
exist for syntactically represented positive operators. -/

namespace MuMALL

private def SameProofValue (A B : Closed) : Prop :=
  Entails A B ∧ Entails B A

def proofSetoid : Setoid Closed where
  r := SameProofValue
  iseqv :=
    ⟨fun A => ⟨Entails.refl A, Entails.refl A⟩,
      fun h => ⟨h.2, h.1⟩,
      fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

abbrev ProofOrder := Quotient proofSetoid

namespace ProofOrder

def ofFormula (A : Closed) : ProofOrder := Quotient.mk _ A

theorem mk_eq {A B : Closed} (forward : Entails A B) (backward : Entails B A) :
    ofFormula A = ofFormula B := Quotient.sound ⟨forward, backward⟩

private theorem entails_congr {A A' B B' : Closed} (hA : proofSetoid.r A A')
    (hB : proofSetoid.r B B') : Entails A B = Entails A' B' :=
  propext ⟨fun h => (hA.2.trans h).trans hB.1,
    fun h => (hA.1.trans h).trans hB.2⟩

instance : LE ProofOrder where
  le :=
    Quotient.lift₂ Entails (fun _ _ _ _ hA hB => entails_congr hA hB)

@[simp] theorem ofFormula_le (A B : Closed) :
    ofFormula A ≤ ofFormula B ↔ Entails A B := Iff.rfl

instance : HES.OrderLaws ProofOrder where
  refl := Quotient.ind (fun A => Entails.refl A)
  trans := by
    intro A B C
    induction A using Quotient.ind
    induction B using Quotient.ind
    induction C using Quotient.ind
    exact Entails.trans
  antisymm := by
    intro A B
    induction A using Quotient.ind
    induction B using Quotient.ind
    exact mk_eq

noncomputable def toFormula (A : ProofOrder) : Closed :=
  Classical.choose (Quotient.exists_rep A)

@[simp] theorem of_to (A : ProofOrder) : ofFormula (toFormula A) = A :=
  Classical.choose_spec (Quotient.exists_rep A)

private theorem unary_congr (op : Closed → Closed)
    (mono : ∀ {A B}, Entails A B → Entails (op A) (op B))
    {A B : Closed} (h : proofSetoid.r A B) :
    ofFormula (op A) = ofFormula (op B) :=
  mk_eq (mono h.1) (mono h.2)

def unary (op : Closed → Closed)
    (mono : ∀ {A B}, Entails A B → Entails (op A) (op B)) :
    ProofOrder → ProofOrder :=
  Quotient.lift (fun A => ofFormula (op A)) (fun _ _ => unary_congr op mono)

def binary (op : Closed → Closed → Closed)
    (mono : ∀ {A A' B B'}, Entails A A' → Entails B B' →
      Entails (op A B) (op A' B')) : ProofOrder → ProofOrder → ProofOrder :=
  Quotient.lift₂ (fun A B => ofFormula (op A B)) (fun _ _ _ _ hA hB =>
    mk_eq (mono hA.1 hB.1) (mono hA.2 hB.2))

def dual : ProofOrder → ProofOrder :=
  Quotient.lift (fun A : Closed => ofFormula A.dual)
    (fun _ _ h => mk_eq h.2.dual h.1.dual)

def tensor : ProofOrder → ProofOrder → ProofOrder := binary Formula.tensor Entails.tensor
def par : ProofOrder → ProofOrder → ProofOrder := binary Formula.par Entails.par
def plus : ProofOrder → ProofOrder → ProofOrder := binary Formula.plus Entails.plus
def «with» : ProofOrder → ProofOrder → ProofOrder := binary Formula.«with» Entails.«with»

@[simp] theorem ofFormula_dual (A : Closed) :
    dual (ofFormula A) = ofFormula A.dual := rfl
@[simp] theorem ofFormula_tensor (A B : Closed) :
    tensor (ofFormula A) (ofFormula B) = ofFormula (.tensor A B) := rfl
@[simp] theorem ofFormula_par (A B : Closed) :
    par (ofFormula A) (ofFormula B) = ofFormula (.par A B) := rfl
@[simp] theorem ofFormula_plus (A B : Closed) :
    plus (ofFormula A) (ofFormula B) = ofFormula (.plus A B) := rfl
@[simp] theorem ofFormula_with (A B : Closed) :
    «with» (ofFormula A) (ofFormula B) = ofFormula (Formula.«with» A B) := rfl

def instantiate (body : Formula 1) : ProofOrder → ProofOrder :=
  unary body.instantiate body.instantiate_mono

@[simp] theorem instantiate_ofFormula (body : Formula 1) (A : Closed) :
    instantiate body (ofFormula A) = ofFormula (body.instantiate A) := rfl

theorem instantiate_mono (body : Formula 1) : HES.Mono (instantiate body) := by
  intro A B
  induction A using Quotient.ind
  induction B using Quotient.ind
  exact body.instantiate_mono

theorem mu_extremalFixedPoint (body : Formula 1) :
    HES.ExtremalFixedPoint .least (instantiate body) (ofFormula (.mu body)) where
  fixed := mk_eq (Entails.mu_prefixed body) (Entails.mu_postfixed body)
  least := by
    intro _ A
    induction A using Quotient.ind
    exact Entails.induction
  greatest := by intro hn; cases hn

theorem nu_extremalFixedPoint (body : Formula 1) :
    HES.ExtremalFixedPoint .greatest (instantiate body) (ofFormula (.nu body)) where
  fixed := mk_eq (Entails.nu_prefixed body) (Entails.nu_postfixed body)
  least := by intro hn; cases hn
  greatest := by
    intro _ A
    induction A using Quotient.ind
    exact Entails.coinduction


theorem mk_eq_iff {A B : Closed} :
    ofFormula A = ofFormula B ↔ Entails A B ∧ Entails B A :=
  ⟨Quotient.exact, fun h => mk_eq h.1 h.2⟩

private theorem replaceAt (pre suffix : Sequent) {A B : Closed}
    (h : Entails A B) (d : Provable (pre ++ A :: suffix)) :
    Provable (pre ++ B :: suffix) := by
  have aLast : (pre ++ A :: suffix).Perm ((pre ++ suffix) ++ [A]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [A]) (l₂ := pre ++ suffix))
  have bLast : ((pre ++ suffix) ++ [B]).Perm (pre ++ B :: suffix) :=
    List.perm_append_comm.trans (List.perm_middle (a := B) (l₁ := pre) (l₂ := suffix)).symm
  exact Provable.perm bLast
    (Provable.cut (Provable.perm aLast d) (Provable.swap h))

private theorem transport {Γ Δ : Sequent} (same : Γ.map ofFormula = Δ.map ofFormula)
    (pre : Sequent) (h : Provable (pre ++ Γ)) : Provable (pre ++ Δ) := by
  induction Γ generalizing Δ pre with
  | nil =>
    cases Δ with
    | nil => exact h
    | cons B Δ => simp at same
  | cons A Γ ih =>
    cases Δ with
    | nil => simp at same
    | cons B Δ =>
      have heq : ofFormula A = ofFormula B ∧ Γ.map ofFormula = Δ.map ofFormula := by
        simpa only [List.map_cons, List.cons.injEq] using same
      have subst := replaceAt pre Γ (mk_eq_iff.mp heq.1).1 h
      have tail := ih heq.2 (pre ++ [B])
        (by simpa only [List.append_assoc, List.singleton_append] using subst)
      simpa only [List.append_assoc, List.singleton_append] using tail

/-- Provability of a list of classes in the finitary proof order. -/
def derivable (Γ : List ProofOrder) : Prop :=
  ∃ Δ : Sequent, Δ.map ofFormula = Γ ∧ Provable Δ

@[simp] theorem derivable_ofFormula (Γ : Sequent) :
    derivable (Γ.map ofFormula) ↔ Provable Γ :=
  ⟨(fun ⟨_, same, h⟩ => transport same [] h), fun h => ⟨Γ, rfl, h⟩⟩

theorem representativeMap (Γ : List ProofOrder) :
    (Γ.map toFormula).map ofFormula = Γ := by simp [List.map_map, Function.comp_def]

theorem derivable_toFormula (Γ : List ProofOrder) :
    derivable Γ ↔ Provable (Γ.map toFormula) := by
  rw [← derivable_ofFormula, representativeMap]

theorem derivable_perm {Γ Δ : List ProofOrder} (perm : Γ.Perm Δ) :
    derivable Γ → derivable Δ := by
  rw [derivable_toFormula, derivable_toFormula]
  exact Provable.perm (perm.map toFormula)

def parList : List ProofOrder → ProofOrder
  | [] => ofFormula .bot
  | t :: ts => par t (parList ts)

@[simp] theorem parList_ofFormula (Γ : Sequent) :
    parList (Γ.map ofFormula) = ofFormula (parAll Γ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, parList, parAll, ih, ofFormula_par]

/-- For one distinguished value, the dual of the par of its context is the
coinvariant whose comparison is exactly the original sequent. -/
theorem derivable_last_iff (Γ : List ProofOrder) (A : ProofOrder) :
    derivable (Γ ++ [A]) ↔ (parList Γ).dual ≤ A := by
  induction A using Quotient.ind with
  | _ A =>
    let Δ := Γ.map toFormula
    have hΓ : Δ.map ofFormula = Γ := representativeMap Γ
    change derivable (Γ ++ List.map ofFormula [A]) ↔ (parList Γ).dual ≤ ofFormula A
    rw [← hΓ, ← List.map_append, derivable_ofFormula, parList_ofFormula,
      ofFormula_dual, ofFormula_le]
    change Provable (Δ ++ [A]) ↔ Provable [(parAll Δ).dual.dual, A]
    rw [Formula.dual_dual]
    constructor
    · intro h
      have h' : Provable ([A] ++ Δ) := Provable.perm List.perm_append_comm h
      exact Provable.swap (Provable.packPar [A] Δ h')
    · intro h
      have h' : Provable ([A] ++ Δ) := Provable.unpackPar [A] Δ (Provable.swap h)
      exact Provable.perm List.perm_append_comm h'

end ProofOrder
end MuMALL
