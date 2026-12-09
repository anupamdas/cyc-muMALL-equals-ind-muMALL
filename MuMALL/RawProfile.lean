import MuMALL.Mask
import MuMALL.Profile
import MuMALL.LocalComparison

/-!
The raw formulas of the profile construction and their behaviour under a
syntactic mask. The singleton formula from a body site has a trailing par
unit under the common list-fold convention for par.
-/

namespace MuMALL
open Formula

namespace Provable

theorem unpackBinaryPar {Γ : Sequent} {A B : Closed}
    (h : Provable (Γ ++ [.par A B])) : Provable (Γ ++ [A,B]) := by
  exact Provable.cut (A := .par A B) h
    (Provable.tensor (Γ := [A]) (Δ := [B]) (Provable.ax A) (Provable.ax B))

theorem unpackParAt (pre Δ tail : Sequent) (h : Provable (pre ++ [parAll Δ] ++ tail)) :
    Provable (pre ++ Δ ++ tail) := by
  have hs := (List.perm_append_comm (l₁ := [parAll Δ]) (l₂ := tail)).append_left pre
  have h1 : Provable ((pre ++ tail) ++ [parAll Δ]) :=
    Provable.perm (by simpa only [List.append_assoc] using hs) h
  have h2 := unpackPar (pre ++ tail) Δ h1
  have hs' := (List.perm_append_comm (l₁ := tail) (l₂ := Δ)).append_left pre
  exact Provable.perm (by simpa only [List.append_assoc] using hs') h2

end Provable

namespace Entails

theorem par_bot_le (A : Closed) : Entails (.par A .bot) A := by
  exact Provable.swap (Provable.tensor (Γ := [A]) (Δ := []) (Provable.ax A) Provable.one)

theorem bot_par_le (A : Closed) : Entails (.par .bot A) A := by
  exact Provable.swap (Provable.tensor (Γ := []) (Δ := [A]) Provable.one (Provable.ax A))

theorem le_par_bot (A : Closed) : Entails A (.par A .bot) :=
  Provable.par (Γ := [A.dual]) (Provable.bot (refl A))

theorem le_bot_par (A : Closed) : Entails A (.par .bot A) :=
  Provable.par (Γ := [A.dual]) (Provable.perm ((List.Perm.swap .bot A []).cons A.dual)
    (Provable.bot (refl A)))

theorem parAll_mapped_mono {A : Type} (xs : List A) (P Q : A → Closed)
    (h : ∀ x ∈ xs, Entails (P x) (Q x)) :
    Entails (parAll (xs.map P)) (parAll (xs.map Q)) := by
  induction xs with
  | nil => exact refl _
  | cons a rest ih =>
    exact par (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem parAll_perm {Γ Δ : Sequent} (perm : Γ.Perm Δ) :
    Entails (parAll Γ) (parAll Δ) := by
  apply Provable.packPar [(parAll Γ).dual] Δ
  exact Provable.perm (perm.cons _) (Provable.unpackPar [(parAll Γ).dual] Γ (refl _))

theorem par_parAll_le {Γ Δ : Sequent} :
    Entails (.par (parAll Γ) (parAll Δ)) (parAll (Γ ++ Δ)) := by
  let C := Formula.par (parAll Γ) (parAll Δ)
  have h₁ : Provable ([C.dual] ++ [parAll Γ, parAll Δ]) :=
    Provable.unpackBinaryPar (Γ := [C.dual]) (A := parAll Γ) (B := parAll Δ) (refl C)
  have h₂ := Provable.unpackParAt [C.dual] Γ [parAll Δ] h₁
  have h₃ := Provable.unpackPar ([C.dual] ++ Γ) Δ h₂
  exact Provable.packPar [C.dual] (Γ ++ Δ) (by simpa only [List.append_assoc] using h₃)

theorem parAll_le_par {Γ Δ : Sequent} :
    Entails (parAll (Γ ++ Δ)) (.par (parAll Γ) (parAll Δ)) := by
  let C := parAll (Γ ++ Δ)
  have h₁ := Provable.unpackPar [C.dual] (Γ ++ Δ) (refl C)
  have h₂ := Provable.packPar ([C.dual] ++ Γ) Δ
    (by simpa only [List.append_assoc] using h₁)
  have perm := (List.perm_append_comm (l₁ := Γ) (l₂ := [parAll Δ])).append_left [C.dual]
  have h₃ := Provable.perm (by simpa only [List.append_assoc] using perm) h₂
  have h₄ := Provable.packPar [C.dual, parAll Δ] Γ h₃
  apply Provable.par (Γ := [C.dual])
  exact Provable.perm ((List.Perm.swap (parAll Γ) (parAll Δ) []).cons C.dual) h₄

theorem par_preserves_with (P U V : Closed) :
    Entails (.«with» (.par P U) (.par P V)) (.par P (.«with» U V)) := by
  let C := Formula.«with» (.par P U) (.par P V)
  have hu := Provable.unpackBinaryPar (Γ := [C.dual]) (with_left (.par P U) (.par P V))
  have hv := Provable.unpackBinaryPar (Γ := [C.dual]) (with_right (.par P U) (.par P V))
  exact Provable.par (Γ := [C.dual]) (Provable.«with» (Γ := [C.dual,P]) hu hv)

theorem tensor_par_distr (P Q U W : Closed) :
    Entails (.tensor (.par P U) (.par Q W)) (.par (.par P Q) (.tensor U W)) := by
  let L := Formula.par P U
  let R := Formula.par Q W
  have hl : Provable ([L.dual,P] ++ [U]) :=
    Provable.unpackBinaryPar (Γ := [L.dual]) (A := P) (B := U) (refl L)
  have hr : Provable ([R.dual,Q] ++ [W]) :=
    Provable.unpackBinaryPar (Γ := [R.dual]) (A := Q) (B := W) (refl R)
  have hd := Provable.Comparison.tensor (by rfl) hl hr
  exact Provable.par (Γ := [.par L.dual R.dual]) hd

end Entails

namespace Profile

/-- Use the same assignment for suppression and raw terminal syntax. -/
def maskAssignment (B : Formula.Mask) : Assignment :=
  Formula.maskHit B

@[simp] theorem maskAssignment_nil : maskAssignment [] = emptyAssignment := rfl

theorem maskAssignment_cons (B : Formula.Mask) (a P : Closed) :
    maskAssignment ((a,P)::B) = fun f => if f = a then some P else maskAssignment B f := by
  funext f
  simp [maskAssignment, Formula.maskHit]

theorem raw_restore {p : Presentation} (s : Marked p) (B : Formula.Mask) (a : Closed) :
    raw (Formula.mask ((a, Formula.mask B a) :: B)) s = raw (Formula.mask B) s := by
  rw [show (Formula.mask ((a, Formula.mask B a) :: B) : Closed → Closed) =
    Formula.mask B from funext (Formula.mask_restore B a)]

theorem raw_mask_mono {p : Presentation} (s : Marked p) (B : Formula.Mask) (a C D : Closed)
    (h : Entails C D) :
    Entails (raw (Formula.mask ((a,C)::B)) s) (raw (Formula.mask ((a,D)::B)) s) := by
  apply Entails.parAll_mapped_mono
  intro x _
  exact Formula.mask_mono_closed B a C D h x

/-- Bound the raw formula of an actual singleton body site after blocking. -/
theorem raw_body_site {p : Presentation} (s : Marked p) (B : Formula.Mask)
    (a P : Closed) (E : Formula 1) (hB : ∀ q ∈ B, q.1.size ≤ a.size)
    (hE : E.size < a.size) (singleton : selected s = [E.instantiate a]) :
    Entails (raw (Formula.mask ((a,P)::B)) s) ((Formula.mask B E).instantiate P) := by
  rw [raw, singleton, List.map_cons, List.map_nil, Formula.mask_instantiate _ _ _ _ hB hE]
  exact Entails.par_bot_le _

end Profile
end MuMALL
