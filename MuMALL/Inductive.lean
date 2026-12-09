import MuMALL.Formula

/-!
# The finitary sequent calculus μMALL_ind

Contexts in the one-sided sequent calculus keep occurrence multiplicities.
The greatest fixed point has a coinduction rule. See Das, De and Saurin
(FSCD 2022, Figure 2 and §3.1) for the rules.
-/

namespace MuMALL

open Formula

inductive Provable : Sequent → Prop where
  | ax (A : Closed) : Provable [A, A.dual]
  | cut {Γ Δ : Sequent} {A : Closed} :
      Provable (Γ ++ [A]) → Provable (Δ ++ [A.dual]) → Provable (Γ ++ Δ)
  | exchange {Γ Δ : Sequent} {A B : Closed} :
      Provable (Γ ++ [B, A] ++ Δ) → Provable (Γ ++ [A, B] ++ Δ)
  | par {Γ : Sequent} {A B : Closed} :
      Provable (Γ ++ [A, B]) → Provable (Γ ++ [.par A B])
  | tensor {Γ Δ : Sequent} {A B : Closed} :
      Provable (Γ ++ [A]) → Provable (Δ ++ [B]) → Provable (Γ ++ Δ ++ [.tensor A B])
  | plusLeft {Γ : Sequent} {A B : Closed} :
      Provable (Γ ++ [A]) → Provable (Γ ++ [.plus A B])
  | plusRight {Γ : Sequent} {A B : Closed} :
      Provable (Γ ++ [B]) → Provable (Γ ++ [.plus A B])
  | «with» {Γ : Sequent} {A B : Closed} :
      Provable (Γ ++ [A]) → Provable (Γ ++ [B]) → Provable (Γ ++ [.«with» A B])
  | one : Provable [.one]
  | bot {Γ : Sequent} : Provable Γ → Provable (Γ ++ [.bot])
  | top (Γ : Sequent) : Provable (Γ ++ [.top])
  | mu {Γ : Sequent} {body : Formula 1} :
      Provable (Γ ++ [body.instantiate (.mu body)]) → Provable (Γ ++ [.mu body])
  | coinduction {Γ : Sequent} {body : Formula 1} {C : Closed} :
      Provable (Γ ++ [C]) → Provable [C.dual, body.instantiate C] → Provable (Γ ++ [.nu body])

namespace Provable

theorem perm_prefix {Γ Δ : Sequent} (h : Γ.Perm Δ) (pre : Sequent) :
    Provable (pre ++ Γ) → Provable (pre ++ Δ) := by
  induction h generalizing pre with
  | nil => exact id
  | cons A _ ih =>
    intro d
    have d' := ih (pre ++ [A]) (by simpa only [List.append_assoc, List.singleton_append] using d)
    simpa only [List.append_assoc, List.singleton_append] using d'
  | swap A B Δ =>
    intro d
    have d' : Provable (pre ++ [B, A] ++ Δ) := by simpa [List.append_assoc] using d
    simpa [List.append_assoc] using (Provable.exchange (Γ := pre) (Δ := Δ) d')
  | trans _ _ ih₁ ih₂ =>
    exact fun d => ih₂ pre (ih₁ pre d)

/-- Full list permutation is admissible by the primitive adjacent exchange rule. -/
theorem perm {Γ Δ : Sequent} (h : Γ.Perm Δ) : Provable Γ → Provable Δ := by
  simpa using perm_prefix h []

theorem swap {A B : Closed} : Provable [A,B] → Provable [B,A] := by
  exact perm (List.Perm.swap B A [])

theorem ax_dual (A : Closed) : Provable [A.dual, A] := by
  simpa using ax A.dual

end Provable

/-- The syntactic provability preorder on closed formulas. -/
def Entails (A B : Closed) : Prop := Provable [A.dual, B]

namespace Entails

theorem refl (A : Closed) : Entails A A := Provable.ax_dual A

theorem trans {A B C : Closed} (h₁ : Entails A B) (h₂ : Entails B C) : Entails A C :=
  Provable.cut (Γ := [A.dual]) (Δ := [C]) (A := B) h₁ (Provable.swap h₂)

theorem dual {A B : Closed} (h : Entails A B) : Entails B.dual A.dual := by
  simpa only [Entails, Formula.dual_dual] using (Provable.swap h)

theorem of_one {A : Closed} (h : Entails .one A) : Provable [A] :=
  Provable.cut (Γ := []) (Δ := [A]) (A := .one) Provable.one (Provable.swap h)

theorem from_one {A : Closed} (h : Provable [A]) : Entails .one A :=
  Provable.swap (Provable.bot h)

theorem tensor {A A' B B' : Closed} (hA : Entails A A') (hB : Entails B B') :
    Entails (.tensor A B) (.tensor A' B') := by
  let C := Formula.tensor A' B'
  have d : Provable [A.dual, B.dual, C] := Provable.tensor (Γ := [A.dual]) (Δ := [B.dual]) hA hB
  have e : Provable [C, A.dual, B.dual] :=
    Provable.perm ((List.Perm.swap C B.dual []).cons A.dual |>.trans
      (List.Perm.swap C A.dual [B.dual])) d
  exact Provable.swap (Provable.par (Γ := [C]) e)

theorem par {A A' B B' : Closed} (hA : Entails A A') (hB : Entails B B') :
    Entails (.par A B) (.par A' B') := by
  simpa [Formula.dual] using (tensor hA.dual hB.dual).dual

theorem plus_left (A B : Closed) : Entails A (.plus A B) :=
  Provable.plusLeft (Γ := [A.dual]) (refl _)

theorem plus_right (A B : Closed) : Entails B (.plus A B) :=
  Provable.plusRight (Γ := [B.dual]) (refl _)

theorem plus_elim {A B C : Closed} (hA : Entails A C) (hB : Entails B C) :
    Entails (.plus A B) C :=
  Provable.swap (Provable.«with» (Γ := [C]) (Provable.swap hA) (Provable.swap hB))

theorem plus {A A' B B' : Closed} (hA : Entails A A') (hB : Entails B B') :
    Entails (.plus A B) (.plus A' B') :=
  plus_elim (hA.trans (plus_left A' B')) (hB.trans (plus_right A' B'))

theorem with_intro {A B C : Closed} (hA : Entails C A) (hB : Entails C B) :
    Entails C (.«with» A B) := Provable.«with» (Γ := [C.dual]) hA hB

theorem with_left (A B : Closed) : Entails (.«with» A B) A := by
  simpa [Formula.dual] using (plus_left A.dual B.dual).dual

theorem with_right (A B : Closed) : Entails (.«with» A B) B := by
  simpa [Formula.dual] using (plus_right A.dual B.dual).dual

theorem «with» {A A' B B' : Closed} (hA : Entails A A') (hB : Entails B B') :
    Entails (.«with» A B) (.«with» A' B') :=
  with_intro ((with_left A B).trans hA) ((with_right A B).trans hB)

theorem coinduction {body : Formula 1} {C : Closed}
    (h : Entails C (body.instantiate C)) : Entails C (.nu body) :=
  Provable.coinduction (Γ := [C.dual]) (refl _) h

theorem induction {body : Formula 1} {C : Closed}
    (h : Entails (body.instantiate C) C) : Entails (.mu body) C := by
  have d : Entails C.dual (body.dual.instantiate C.dual) := by
    simpa only [Formula.dual_instantiate] using h.dual
  simpa [Formula.dual] using (coinduction d).dual

theorem mu_prefixed (body : Formula 1) : Entails (body.instantiate (.mu body)) (.mu body) :=
  Provable.mu (Γ := [(body.instantiate (.mu body)).dual]) (refl _)

theorem nu_postfixed (body : Formula 1) : Entails (.nu body) (body.instantiate (.nu body)) := by
  have d := (mu_prefixed body.dual).dual
  simpa [Formula.dual_instantiate, Formula.dual] using d

end Entails

namespace Formula

/-- Positivity of syntax in every free variable, including beneath binders. -/
theorem subst_mono (A : Formula n) {σ τ : Fin n → Closed}
    (h : ∀ i, Entails (σ i) (τ i)) : Entails (A.subst σ) (A.subst τ) := by
  induction A with
  | zero | top | bot | one | atom => exact Entails.refl _
  | var i => exact h i
  | par _ _ ih₁ ih₂ => exact Entails.par (ih₁ h) (ih₂ h)
  | tensor _ _ ih₁ ih₂ => exact Entails.tensor (ih₁ h) (ih₂ h)
  | plus _ _ ih₁ ih₂ => exact Entails.plus (ih₁ h) (ih₂ h)
  | «with» _ _ ih₁ ih₂ => exact Entails.«with» (ih₁ h) (ih₂ h)
  | mu A ih =>
    let C := Formula.mu (A.subst (liftSubst τ))
    suffices Entails (Formula.mu (A.subst (liftSubst σ))) C from this
    apply Entails.induction
    have hh : ∀ i, Entails (Fin.cases C σ i) (Fin.cases C τ i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Entails.refl, h]
    have hh' := ih hh
    rw [← instantiate_subst_lift, ← instantiate_subst_lift] at hh'
    exact hh'.trans (Entails.mu_prefixed _)
  | nu A ih =>
    let C := Formula.nu (A.subst (liftSubst σ))
    suffices Entails C (Formula.nu (A.subst (liftSubst τ))) from this
    apply Entails.coinduction
    have hh : ∀ i, Entails (Fin.cases C σ i) (Fin.cases C τ i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Entails.refl, h]
    have hh' := ih hh
    rw [← instantiate_subst_lift, ← instantiate_subst_lift] at hh'
    exact (Entails.nu_postfixed _).trans hh'

theorem instantiate_mono (body : Formula 1) {A B : Closed} (h : Entails A B) :
    Entails (body.instantiate A) (body.instantiate B) := by
  apply subst_mono
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simpa using h

end Formula

namespace Entails

theorem mu_postfixed (body : Formula 1) : Entails (.mu body) (body.instantiate (.mu body)) :=
  Entails.induction (body.instantiate_mono (mu_prefixed body))

theorem nu_prefixed (body : Formula 1) : Entails (body.instantiate (.nu body)) (.nu body) :=
  Entails.coinduction (body.instantiate_mono (nu_postfixed body))

end Entails
end MuMALL
