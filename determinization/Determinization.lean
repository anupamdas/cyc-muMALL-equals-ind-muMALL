import MuMALL.MullerParity
import AutomataTheory.Languages.DetMullerLang

/-! The bridge to Ching-Tsun Chou's formalisation of McNaughton's theorem.
Both representations run on a stream of letters indexed by the natural
numbers. The only changes are to the finiteness witness and to recurrence
notation. -/

namespace MuMALL.Monitor

open Filter

private theorem recurrent_iff_frequently (p : Nat → Prop) :
    Recurrent p ↔ ∃ᶠ k in atTop, p k :=
  frequently_atTop.symm

private def NBA.external {Letter : Type} (a : NBA.{0,0} Letter) : Automata.NA Letter where
  State := a.State
  init := a.initial
  next := a.step

private theorem NBA.accepts_external {Letter : Type} (a : NBA.{0,0} Letter)
    (w : Nat → Letter) :
    a.external.BuchiAccept a.marked w ↔ a.Accepts w := by
  constructor
  · rintro ⟨r, hr, hmark⟩
    exact ⟨r, hr, (recurrent_iff_frequently _).mpr hmark⟩
  · rintro ⟨r, hr, hmark⟩
    exact ⟨r, hr, (recurrent_iff_frequently _).mp hmark⟩

private theorem NBA.externalFinite {Letter : Type} (a : NBA.{0,0} Letter) :
    Finite a.external.State := by
  classical
  letI : Fintype a.external.State :=
    ⟨a.states.toFinset, fun s => List.mem_toFinset.mpr (a.exhaustive s)⟩
  exact Finite.of_fintype _

private def reindexMuller {Letter : Type} (d : Automata.DA Letter) (n : Nat)
    (e : d.State ≃ Fin n) (designated : Set (Set d.State)) : Muller Letter where
  count := n
  initial := e d.init
  step q l := e (d.next (e.symm q) l)
  designated s := (fun q => s (e q)) ∈ designated

private theorem reindex_run {Letter : Type} (d : Automata.DA Letter)
    (n : Nat) (e : d.State ≃ Fin n) (a : Set (Set d.State))
    (w : Nat → Letter) (i : Nat) :
    (reindexMuller d n e a).run w i = e (d.DetRun w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change e (d.next (e.symm ((reindexMuller d n e a).run w i)) (w i)) =
      e (d.DetRun w (i+1))
    rw [ih, e.symm_apply_apply]
    rfl

private theorem reindex_acceptance {Letter : Type} (d : Automata.DA Letter)
    (n : Nat) (e : d.State ≃ Fin n) (a : Set (Set d.State)) (w : Nat → Letter) :
    (reindexMuller d n e a).Accepts w ↔ d.MullerAccept a w := by
  change (fun q => Recurrent (fun i => (reindexMuller d n e a).run w i = e q)) ∈ a ↔
    InfOcc (d.DetRun w) ∈ a
  have he :
      (fun q => Recurrent (fun i => (reindexMuller d n e a).run w i = e q)) =
      InfOcc (d.DetRun w) := by
    funext q
    apply propext
    simp only [InfOcc, reindex_run, e.apply_eq_iff_eq]
    exact recurrent_iff_frequently _
  rw [he]

theorem NBA.exists_determinized {Letter : Type} (a : NBA.{0,0} Letter) :
    ∃ d : DPA.{0,0} Letter, a.DeterminizedBy d := by
  classical
  cases isEmpty_or_nonempty Letter with
  | inl h =>
    exact ⟨DPA.constant Letter false, fun w => False.elim (h.false (w 0))⟩
  | inr h =>
    letI : Inhabited Letter := ⟨Classical.choice h⟩
    let language : Set (Stream' Letter) := a.Accepts
    have hreg : OmegaRegLang language := by
      refine ⟨a.external, a.marked, a.externalFinite, ?_⟩
      exact Set.ext (fun w => a.accepts_external w)
    obtain ⟨d, acc, hfinite, heq⟩ := omega_reg_lang_imp_det_muller_lang hreg
    letI : Finite d.State := hfinite
    letI := Fintype.ofFinite d.State
    let e := Fintype.equivFin d.State
    let m := reindexMuller d (Fintype.card d.State) e acc
    refine ⟨m.toDPA, ?_⟩
    intro w
    rw [m.accepts_toDPA]
    have h := Set.ext_iff.mp heq w
    exact (reindex_acceptance d _ e acc w).trans h

theorem ThreadTest.exists_dpa {Letter : Type} (a : ThreadTest.{0,0} Letter) :
    ∃ d : DPA.{0,0} Letter, ∀ w, d.Accepts w ↔ a.Accepts w := by
  obtain ⟨d, hd⟩ := a.toNBA.exists_determinized
  exact ⟨d, fun w => (hd w).trans (a.accepts_toNBA w)⟩

end MuMALL.Monitor
