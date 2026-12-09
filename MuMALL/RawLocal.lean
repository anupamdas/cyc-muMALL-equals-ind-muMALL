import MuMALL.RawProfile

/-! Local pre-fixed inequalities for the all-blocked profile. -/

namespace MuMALL
namespace Profile
open Formula

/-- Ordered selection from a list by natural-number slot. -/
def pick : Sequent → (Nat → Bool) → Sequent
  | [], _ => []
  | A::Γ, marks => (if marks 0 then [A] else []) ++ pick Γ (fun i => marks (i+1))

theorem pick_congr (Γ : Sequent) {mark₁ mark₂ : Nat → Bool}
    (h : ∀ i, i < Γ.length → mark₁ i = mark₂ i) : pick Γ mark₁ = pick Γ mark₂ := by
  induction Γ generalizing mark₁ mark₂ with
  | nil => rfl
  | cons A Γ ih =>
    change (if mark₁ 0 then [A] else []) ++ pick Γ (fun i => mark₁ (i+1)) =
      (if mark₂ 0 then [A] else []) ++ pick Γ (fun i => mark₂ (i+1))
    rw [h 0 (by simp), ih (fun i hi => h (i+1) (by simpa using hi))]

theorem pick_append (Γ Δ : Sequent) (mark : Nat → Bool) :
    pick (Γ ++ Δ) mark = pick Γ mark ++ pick Δ (fun i => mark (Γ.length + i)) := by
  induction Γ generalizing mark with
  | nil => simp [pick]
  | cons A Γ ih =>
    simp [pick, ih, List.append_assoc, Nat.add_right_comm]

theorem pick_finRange (Γ : Sequent) (mark : Nat → Bool) :
    pick Γ mark = ((List.finRange Γ.length).filter (fun i => mark i.val)).map
      (fun i => Γ[i.val]) := by
  induction Γ generalizing mark with
  | nil => simp [pick]
  | cons A Γ ih =>
    change pick (A::Γ) mark =
      ((List.finRange (Γ.length+1)).filter (fun i => mark i.val)).map (fun i => (A::Γ)[i.val])
    simp only [List.finRange_succ, List.filter_cons, List.filter_map, List.map_map]
    rw [pick, ih]
    cases h : mark 0 <;> simp [h, Function.comp_def]

theorem selected_pick {p : Presentation} (s : Marked p) :
    selected s = pick (p.label s.node).conclusion (markedAt s) := by
  rw [pick_finRange, selected]
  have hf : (fun (i : Fin (p.label s.node).conclusion.length) => markedAt s i.val) = s.marks :=
    funext (fun i => by simp [markedAt, i.isLt])
  rw [hf]

/-- Transport of one natural-number slot at a concrete rule. -/
def transportMark {Γ ps : _} (r : Rule Γ ps) (a : Assignment) (mark : Nat → Bool)
    (port j : Nat) : Bool :=
  match r.parent port j with
  | none => false
  | some i => mark i && !(suppressed r a i)

theorem selected_transport {p : Presentation} (s : Marked p) (a : Assignment)
    (port : Nat) (t : p.State) :
    selected (transport a s port t) =
      pick (p.label t).conclusion (transportMark (p.label s.node).rule a (markedAt s) port) := by
  rw [selected_pick]
  apply pick_congr
  intro i hi
  change i < (p.label t).conclusion.length at hi
  simp [markedAt, transport, transportMark, hi]
  rfl

def packed (B : Formula.Mask) (Γ : Sequent) (mark : Nat → Bool) : Closed :=
  parAll ((pick Γ mark).map (Formula.mask B))

@[simp] theorem raw_eq_packed {p : Presentation} (s : Marked p) (B : Formula.Mask) :
    raw (Formula.mask B) s = packed B (p.label s.node).conclusion (markedAt s) := by
  rw [raw, selected_pick]
  rfl

theorem packed_snoc (B : Formula.Mask) (Γ : Sequent) (mark : Nat → Bool) (A : Closed) :
    packed B (Γ ++ [A]) mark =
      parAll ((pick Γ mark).map (Formula.mask B) ++
        (if mark Γ.length then [Formula.mask B A] else [])) := by
  unfold packed
  rw [pick_append, List.map_append]
  cases h : mark Γ.length <;> simp [pick, h]

theorem packed_two (B : Formula.Mask) (Γ : Sequent) (mark : Nat → Bool) (A D : Closed) :
    packed B (Γ ++ [A,D]) mark =
      parAll ((pick Γ mark).map (Formula.mask B) ++
        (if mark Γ.length then [Formula.mask B A] else []) ++
        (if mark (Γ.length+1) then [Formula.mask B D] else [])) := by
  unfold packed
  rw [pick_append, List.map_append]
  cases h : mark Γ.length <;> cases h' : mark (Γ.length+1) <;>
    simp [pick, h, h', List.append_assoc]

/-- Raw premise formula before choosing an automaton state. -/
def packedPremise {Γ ps : _} (r : Rule Γ ps) (B : Formula.Mask) (mark : Nat → Bool) (port : Nat) :
    Closed :=
  packed B (ps[port]?.getD []) (transportMark r (maskAssignment B) mark port)

/-- The right-hand side in the all-blocked case evaluated at packed raw premises. -/
def rawRow {Γ ps : _} (r : Rule Γ ps) (B : Formula.Mask) (mark : Nat → Bool) : Closed :=
  (rightHandSide r (r.principal.any mark) (maskAssignment B) (packed B Γ mark)
      (fun i => .constant (packedPremise r B mark i)) : Expr Unit).eval (fun _ => .bot)


theorem packed_congr (B : Formula.Mask) (Γ : Sequent) {m m' : Nat → Bool}
    (hm : ∀ j, j < Γ.length → m j = m' j) : packed B Γ m = packed B Γ m' := by
  rw [packed, packed, pick_congr Γ hm]

theorem packed_snoc_congr (B : Formula.Mask) (Γ : Sequent) (m m' : Nat → Bool) (A : Closed)
    (side : ∀ j, j < Γ.length → m' j = m j) (main : m' Γ.length = m Γ.length) :
    packed B (Γ ++ [A]) m' = packed B (Γ ++ [A]) m := by
  rw [packed_snoc, packed_snoc, pick_congr Γ side, main]

theorem packed_snoc_drop (B : Formula.Mask) (Γ : Sequent) (m m' : Nat → Bool) (A : Closed)
    (side : ∀ j, j < Γ.length → m' j = m j) (main : m' Γ.length = false) :
    packed B (Γ ++ [A]) m' = packed B Γ m := by
  rw [packed_snoc, pick_congr Γ side, main]
  simp [packed]

theorem packed_snoc_active (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool) (A : Closed)
    (main : m Γ.length = true) :
    packed B (Γ ++ [A]) m = parAll ((pick Γ m).map (Formula.mask B) ++ [Formula.mask B A]) := by
  simp [packed_snoc, main]

theorem packed_snoc_passive (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool) (A : Closed)
    (main : m Γ.length = false) :
    packed B (Γ ++ [A]) m = packed B Γ m :=
  packed_snoc_drop B Γ m m A (fun _ _ => rfl) main

end Profile

namespace Entails

theorem parAll_snoc_le (Γ : Sequent) (A : Closed) :
    Entails (parAll (Γ ++ [A])) (.par (parAll Γ) A) :=
  parAll_le_par.trans (par (refl _) (par_bot_le A))

theorem le_parAll_snoc (Γ : Sequent) (A : Closed) :
    Entails (.par (parAll Γ) A) (parAll (Γ ++ [A])) :=
  (par (refl _) (le_par_bot A)).trans (par_parAll_le (Γ := Γ) (Δ := [A]))

theorem parAll_snoc_mono (Γ : Sequent) {A D : Closed} (h : Entails A D) :
    Entails (parAll (Γ ++ [A])) (parAll (Γ ++ [D])) :=
  (parAll_snoc_le Γ A).trans ((par (refl _) h).trans (le_parAll_snoc Γ D))

theorem parAll_snoc_bot (Γ : Sequent) : Entails (parAll Γ) (parAll (Γ ++ [.bot])) :=
  (le_par_bot _).trans (le_parAll_snoc Γ .bot)

theorem parAll_pack_pair (Γ : Sequent) (A D : Closed) :
    Entails (parAll (Γ ++ [A,D])) (parAll (Γ ++ [.par A D])) := by
  let C := parAll (Γ ++ [A,D])
  apply Provable.packPar [C.dual]
  have h := Provable.unpackPar [C.dual] (Γ ++ [A,D]) (refl C)
  exact Provable.par (Γ := [C.dual] ++ Γ) (by simpa [List.append_assoc] using h)

theorem par_comm (A D : Closed) : Entails (.par A D) (.par D A) := by
  let C := Formula.par A D
  have h := Provable.unpackBinaryPar (Γ := [C.dual]) (A := A) (B := D) (refl C)
  exact Provable.par (Γ := [C.dual])
    (Provable.perm ((List.Perm.swap D A []).cons C.dual) h)

end Entails

namespace Profile

theorem rawRow_bot (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ : Sequent) (m : Nat → Bool) :
    Entails (rawRow (Rule.bot Γ) B m) (packed B (Γ ++ [.bot]) m) := by
  have hs : ∀ j, j < Γ.length →
      transportMark (Rule.bot Γ) (maskAssignment B) m 0 j = m j := by
    intro j hj
    simp [transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.unfolded, hj]
  simp only [rawRow, rightHandSide, Expr.eval, packedPremise,
    List.getElem?_cons_zero, Option.getD_some]
  rw [packed_congr B Γ hs, packed_snoc, Formula.mask_bot hB]
  cases hm : m Γ.length
  · simpa [packed, hm] using Entails.refl (packed B Γ m)
  · simpa [packed, hm] using Entails.parAll_snoc_bot ((pick Γ m).map (Formula.mask B))

theorem rawRow_par (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ : Sequent)
    (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.par Γ A D) B m) (packed B (Γ ++ [.par A D]) m) := by
  let r := Rule.par Γ A D
  let m' := transportMark r (maskAssignment B) m 0
  have hs : ∀ j, j < Γ.length → m' j = m j := by
    intro j hj
    simp [m', r, transportMark, Rule.parent, suppressed, Rule.unfolded,
      show j < Γ.length + 2 by omega, Nat.min_eq_left (Nat.le_of_lt hj)]
  have h₀ : m' Γ.length = m Γ.length := by
    simp [m', r, transportMark, Rule.parent, suppressed, Rule.unfolded]
  have h₁ : m' (Γ.length + 1) = m Γ.length := by
    simp [m', r, transportMark, Rule.parent, suppressed, Rule.unfolded, Nat.min_eq_right]
  change Entails (packed B (Γ ++ [A,D]) m') _
  rw [packed_two, packed_snoc, pick_congr Γ hs, h₀, h₁, Formula.mask_par hB]
  cases hm : m Γ.length
  · simp [hm, Entails.refl]
  · simpa [hm, List.append_assoc] using
      Entails.parAll_pack_pair ((pick Γ m).map (Formula.mask B)) (Formula.mask B A) (Formula.mask B D)

private theorem rawRow_plusCore (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool) (A U V : Closed)
    (h : Entails (Formula.mask B A) (Formula.mask B (.plus U V))) :
    Entails (packed B (Γ ++ [A]) m) (packed B (Γ ++ [.plus U V]) m) := by
  rw [packed_snoc, packed_snoc]
  cases hm : m Γ.length
  · simp [hm, Entails.refl]
  · simpa [hm] using Entails.parAll_snoc_mono ((pick Γ m).map (Formula.mask B)) h

theorem rawRow_plusL (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ : Sequent)
    (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.plusL Γ A D) B m) (packed B (Γ ++ [.plus A D]) m) := by
  let m' := transportMark (Rule.plusL Γ A D) (maskAssignment B) m 0
  change Entails (packed B (Γ ++ [A]) m') _
  have hs : ∀ j, j < Γ.length → m' j = m j := by
    intro j hj
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.unfolded,
      show j < Γ.length + 1 by omega]
  have hp : m' Γ.length = m Γ.length := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.unfolded]
  rw [packed_snoc_congr B Γ m m' A hs hp]
  exact rawRow_plusCore B Γ m A A D (by rw [Formula.mask_plus hB]; exact Entails.plus_left _ _)

theorem rawRow_plusR (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ : Sequent)
    (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.plusR Γ A D) B m) (packed B (Γ ++ [.plus A D]) m) := by
  let m' := transportMark (Rule.plusR Γ A D) (maskAssignment B) m 0
  change Entails (packed B (Γ ++ [D]) m') _
  have hs : ∀ j, j < Γ.length → m' j = m j := by
    intro j hj
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.unfolded,
      show j < Γ.length + 1 by omega]
  have hp : m' Γ.length = m Γ.length := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.unfolded]
  rw [packed_snoc_congr B Γ m m' D hs hp]
  exact rawRow_plusCore B Γ m D A D (by rw [Formula.mask_plus hB]; exact Entails.plus_right _ _)


theorem rawRow_with (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ : Sequent)
    (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.with Γ A D) B m) (packed B (Γ ++ [.with A D]) m) := by
  let r := Rule.with Γ A D
  let m₀ := transportMark r (maskAssignment B) m 0
  let m₁ := transportMark r (maskAssignment B) m 1
  have hs (i : Nat) (hi : i < 2) (j : Nat) (hj : j < Γ.length + 1) :
      transportMark r (maskAssignment B) m i j = m j := by
    simp [r, transportMark, Rule.parent, suppressed, Rule.unfolded, hi, hj]
  have h₀ := packed_snoc_congr B Γ m m₀ A (fun j hj => hs 0 (by decide) j (by omega))
    (hs 0 (by decide) Γ.length (by omega))
  have h₁ := packed_snoc_congr B Γ m m₁ D (fun j hj => hs 1 (by decide) j (by omega))
    (hs 1 (by decide) Γ.length (by omega))
  change Entails (((if m Γ.length then
    .«with» (.constant (packed B (Γ ++ [A]) m₀)) (.constant (packed B (Γ ++ [D]) m₁))
    else .plus (.constant (packed B (Γ ++ [A]) m₀)) (.constant (packed B (Γ ++ [D]) m₁))) :
      Expr Unit).eval (fun _ => .bot)) _
  rw [h₀, h₁]
  cases hm : m Γ.length
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, packed_snoc_passive B Γ m _ hm, Expr.eval]
    exact Entails.plus_elim (Entails.refl _) (Entails.refl _)
  · simp only [hm, ↓reduceIte, packed_snoc_active B Γ m _ hm, Formula.mask_with hB, Expr.eval]
    let G := (pick Γ m).map (Formula.mask B)
    exact (Entails.«with» (Entails.parAll_snoc_le G _) (Entails.parAll_snoc_le G _)).trans
      ((Entails.par_preserves_with (parAll G) _ _).trans (Entails.le_parAll_snoc G _))

private theorem rawRow_unfold_core (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool)
    (A P : Closed) (hit : Formula.maskHit B A = some P) :
    Entails (if m Γ.length then .par P (packed B Γ m) else packed B Γ m)
      (packed B (Γ ++ [A]) m) := by
  cases hm : m Γ.length
  · rw [packed_snoc_passive B Γ m A hm]
    simpa [hm] using Entails.refl (packed B Γ m)
  · rw [packed_snoc_active B Γ m A hm, Formula.mask_of_hit hit]
    simpa [hm, packed] using
      (Entails.par_comm P (packed B Γ m)).trans
        (Entails.le_parAll_snoc ((pick Γ m).map (Formula.mask B)) P)

theorem rawRow_mu (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool) (E : Formula 1)
    (P : Closed) (hit : Formula.maskHit B (.mu E) = some P) :
    Entails (rawRow (Rule.mu Γ E) B m) (packed B (Γ ++ [.mu E]) m) := by
  let m' := transportMark (Rule.mu Γ E) (maskAssignment B) m 0
  have hs (j : Nat) (hj : j < Γ.length) : m' j = m j := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.principal,
      show j < Γ.length + 1 by omega, show Γ.length ≠ j by omega]
  have hp : m' Γ.length = false := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.principal,
      Rule.unfolded, maskAssignment, hit]
  simp only [rawRow, rightHandSide, Rule.principal, Option.any_some, packedPremise,
    List.getElem?_cons_zero, Option.getD_some, maskAssignment, hit]
  change Entails
    (((if m Γ.length then Expr.par (Expr.constant P) (Expr.constant (packed B
      (Γ ++ [E.instantiate (.mu E)]) m')) else Expr.constant (packed B
      (Γ ++ [E.instantiate (.mu E)]) m')) : Expr Unit).eval (fun _ => .bot)) _
  rw [packed_snoc_drop B Γ m m' _ hs hp]
  cases hm : m Γ.length <;> simpa [hm, Expr.eval] using rawRow_unfold_core B Γ m (.mu E) P hit

theorem rawRow_nu (B : Formula.Mask) (Γ : Sequent) (m : Nat → Bool) (E : Formula 1)
    (P : Closed) (hit : Formula.maskHit B (.nu E) = some P) :
    Entails (rawRow (Rule.nu Γ E) B m) (packed B (Γ ++ [.nu E]) m) := by
  let m' := transportMark (Rule.nu Γ E) (maskAssignment B) m 0
  have hs (j : Nat) (hj : j < Γ.length) : m' j = m j := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.principal,
      show j < Γ.length + 1 by omega, show Γ.length ≠ j by omega]
  have hp : m' Γ.length = false := by
    simp [m', transportMark, Rule.parent, Rule.unarySlot, suppressed, Rule.principal,
      Rule.unfolded, maskAssignment, hit]
  simp only [rawRow, rightHandSide, Rule.principal, Option.any_some, packedPremise,
    List.getElem?_cons_zero, Option.getD_some, maskAssignment, hit]
  change Entails
    (((if m Γ.length then Expr.par (Expr.constant P) (Expr.constant (packed B
      (Γ ++ [E.instantiate (.nu E)]) m')) else Expr.constant (packed B
      (Γ ++ [E.instantiate (.nu E)]) m')) : Expr Unit).eval (fun _ => .bot)) _
  rw [packed_snoc_drop B Γ m m' _ hs hp]
  cases hm : m Γ.length <;> simpa [hm, Expr.eval] using rawRow_unfold_core B Γ m (.nu E) P hit

theorem rawRow_tensor (B : Formula.Mask) (hB : Formula.BinderMask B) (Γ Δ : Sequent)
    (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.tensor Γ Δ A D) B m) (packed B (Γ ++ Δ ++ [.tensor A D]) m) := by
  let r := Rule.tensor Γ Δ A D
  let m₀ := transportMark r (maskAssignment B) m 0
  let m₁ := transportMark r (maskAssignment B) m 1
  have hs₀ (j : Nat) (hj : j < Γ.length) : m₀ j = m j := by
    simp [r, m₀, transportMark, Rule.parent, suppressed, Rule.unfolded,
      show j < Γ.length + 1 by omega, hj]
  have hs₁ (j : Nat) (hj : j < Δ.length) : m₁ j = m (Γ.length+j) := by
    simp [r, m₁, transportMark, Rule.parent, suppressed, Rule.unfolded,
      show j < Δ.length + 1 by omega]
  have hm₀ : m₀ Γ.length = m (Γ.length + Δ.length) := by
    simp [r, m₀, transportMark, Rule.parent, suppressed, Rule.unfolded]
  have hm₁ : m₁ Δ.length = m (Γ.length + Δ.length) := by
    simp [r, m₁, transportMark, Rule.parent, suppressed, Rule.unfolded]
  change Entails (((if m (Γ.length+Δ.length) then
    .tensor (.constant (packed B (Γ ++ [A]) m₀)) (.constant (packed B (Δ ++ [D]) m₁))
    else .par (.constant (packed B (Γ ++ [A]) m₀)) (.constant (packed B (Δ ++ [D]) m₁))) :
      Expr Unit).eval (fun _ => .bot)) _
  rw [packed_snoc, packed_snoc, packed_snoc, hm₀, hm₁, pick_congr Γ hs₀,
    pick_congr Δ hs₁, pick_append, List.map_append, List.length_append, Formula.mask_tensor hB]
  let left := (pick Γ m).map (Formula.mask B)
  let right := (pick Δ (fun j => m (Γ.length+j))).map (Formula.mask B)
  cases hm : m (Γ.length+Δ.length)
  · simpa [hm, left, right, Expr.eval] using (Entails.par_parAll_le (Γ := left) (Δ := right))
  · have d := (Entails.tensor (Entails.parAll_snoc_le left (Formula.mask B A))
        (Entails.parAll_snoc_le right (Formula.mask B D))).trans
      ((Entails.tensor_par_distr (parAll left) (parAll right) (Formula.mask B A)
        (Formula.mask B D)).trans
        ((Entails.par (Entails.par_parAll_le (Γ := left) (Δ := right)) (Entails.refl _)).trans
          (Entails.le_parAll_snoc (left ++ right) (.tensor (Formula.mask B A) (Formula.mask B D)))))
    simpa [hm, left, right, Expr.eval] using d


theorem pick_middle (Γ Δ : Sequent) (A D : Closed) (m : Nat → Bool) :
    pick (Γ ++ [A,D] ++ Δ) m =
      pick Γ m ++ (if m Γ.length then [A] else []) ++
      (if m (Γ.length+1) then [D] else []) ++
      pick Δ (fun j => m (Γ.length + 2 + j)) := by
  simp [pick_append, pick, List.append_assoc, Nat.add_assoc]
  apply pick_congr
  intro j _
  congr 1
  omega

theorem rawRow_exchange (B : Formula.Mask) (Γ Δ : Sequent) (m : Nat → Bool) (A D : Closed) :
    Entails (rawRow (Rule.exchange Γ Δ A D) B m) (packed B (Γ ++ [A,D] ++ Δ) m) := by
  let r := Rule.exchange Γ Δ A D
  let m' := transportMark r (maskAssignment B) m 0
  have hpre (j : Nat) (hj : j < Γ.length) : m' j = m j := by
    simp [r, m', transportMark, Rule.parent, suppressed, Rule.unfolded,
      show j < Γ.length + 2 + Δ.length by omega, show j ≠ Γ.length by omega,
      show j ≠ Γ.length + 1 by omega]
  have htail (j : Nat) (hj : j < Δ.length) : m' (Γ.length+2+j) = m (Γ.length+2+j) := by
    simp [r, m', transportMark, Rule.parent, suppressed, Rule.unfolded,
      show Γ.length+2+j < Γ.length+2+Δ.length by omega, show Γ.length+2+j ≠ Γ.length by omega,
      show Γ.length+2+j ≠ Γ.length+1 by omega]
  have h₀ : m' Γ.length = m (Γ.length+1) := by
    simp [r, m', transportMark, Rule.parent, suppressed, Rule.unfolded, show Γ.length < Γ.length+2+Δ.length by omega]
  have h₁ : m' (Γ.length+1) = m Γ.length := by
    simp [r, m', transportMark, Rule.parent, suppressed, Rule.unfolded,
      show Γ.length+1 < Γ.length+2+Δ.length by omega]
  change Entails (packed B (Γ ++ [D,A] ++ Δ) m') (packed B (Γ ++ [A,D] ++ Δ) m)
  apply Entails.parAll_perm
  apply List.Perm.map
  rw [pick_middle, pick_middle, pick_congr Γ hpre, h₀, h₁,
    pick_congr Δ htail]
  simpa only [List.append_assoc] using
    ((List.perm_append_comm
      (l₁ := if m (Γ.length+1) then [D] else [])
      (l₂ := if m Γ.length then [A] else [])).append_right
      (pick Δ (fun j => m (Γ.length + 2 + j)))).append_left (pick Γ m)

/-- The all-blocked right-hand side is bounded by the raw formula of the
conclusion, for every selected set in every cut-free rule. -/
theorem rawRow_le {Γ ps : _} (r : Rule Γ ps) (B : Formula.Mask) (m : Nat → Bool)
    (hB : Formula.BinderMask B) (hf : r.isCut = false)
    (hb : ∀ a, r.unfolded = some a → ∃ P, Formula.maskHit B a = some P) :
    Entails (rawRow r B m) (packed B Γ m) := by
  cases r with
  | id | one | top => exact Entails.refl _
  | bot Γ => exact rawRow_bot B hB Γ m
  | par Γ A D => exact rawRow_par B hB Γ m A D
  | plusL Γ A D => exact rawRow_plusL B hB Γ m A D
  | plusR Γ A D => exact rawRow_plusR B hB Γ m A D
  | «with» Γ A D => exact rawRow_with B hB Γ m A D
  | tensor Γ Δ A D => exact rawRow_tensor B hB Γ Δ m A D
  | exchange Γ Δ A D => exact rawRow_exchange B Γ Δ m A D
  | mu Γ E =>
    obtain ⟨P,hit⟩ := hb (.mu E) rfl
    exact rawRow_mu B Γ m E P hit
  | nu Γ E =>
    obtain ⟨P,hit⟩ := hb (.nu E) rfl
    exact rawRow_nu B Γ m E P hit
  | cut => simp [Rule.isCut] at hf


theorem selected_eq_nil {p : Presentation} {s : Marked p} (h : empty s = true) :
    selected s = [] := by
  have hf : (List.finRange (p.label s.node).conclusion.length).filter s.marks = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi him
    have hh := List.all_eq_true.mp h i hi
    simp [him] at hh
  simp [selected, hf]

theorem raw_empty {p : Presentation} {s : Marked p} (h : empty s = true) (B : Formula.Mask) :
    raw (Formula.mask B) s = .bot := by
  simp [raw, selected_eq_nil h, parAll]

theorem raw_transport {p : Presentation} (B : Formula.Mask) (s : Marked p) {i : Nat}
    {t : p.State} (h : p.step s.node i = some t) :
    raw (Formula.mask B) (transport (maskAssignment B) s i t) =
      packedPremise (p.label s.node).rule B (markedAt s) i := by
  have hp := p.agrees s.node i
  rw [h] at hp
  have hconcl : (p.label s.node).premises[i]?.getD [] = (p.label t).conclusion := by
    rw [← hp]
    rfl
  rw [raw, selected_transport, packedPremise, hconcl]
  rfl

theorem rightHandSide_eval_ext {V W : Type} {Γ ps} (r : Rule Γ ps) (active : Bool)
    (a : Assignment) (leaf : Closed) (f : Nat → Expr V) (g : Nat → Expr W)
    (ρ : V → Closed) (σ : W → Closed) (h : ∀ i, (f i).eval ρ = (g i).eval σ) :
    (rightHandSide r active a leaf f).eval ρ = (rightHandSide r active a leaf g).eval σ := by
  cases r <;> cases active <;> simp [rightHandSide, Expr.eval, h]
  all_goals split <;> simp [Expr.eval, h]

/-- For every state of every monitor, the tuple of raw formulas is
pre-fixed when all unfolding rules in the input have been blocked. -/
theorem equation_raw_le {p : Presentation} {m : Monitor.DPA (p.State × Nat)}
    (B : Formula.Mask) (hB : Formula.BinderMask B) (x : Decorated p m)
    (hf : (p.label x.1.node).rule.isCut = false)
    (hb : ∀ a, (p.label x.1.node).rule.unfolded = some a → ∃ P, Formula.maskHit B a = some P) :
    Entails ((equation (maskAssignment B) (Formula.mask B) x).eval
      (fun y => raw (Formula.mask B) y.1)) (raw (Formula.mask B) x.1) := by
  cases he : empty x.1 with
  | true =>
    rw [raw_empty he]
    simpa [equation, he, Expr.eval] using Entails.refl Formula.bot
  | false =>
    have childEq (i : Nat) :
        ((match next (maskAssignment B) x i with
          | none => .constant .bot
          | some y => if empty y.1 then .constant .bot else .var y) : Expr (Decorated p m)).eval
            (fun y => raw (Formula.mask B) y.1) =
          packedPremise (p.label x.1.node).rule B (markedAt x.1) i := by
      cases hs : p.step x.1.node i with
      | none =>
        have hp := p.agrees x.1.node i
        rw [hs] at hp
        simp [next, hs, Expr.eval, packedPremise, ← hp, packed, pick, parAll]
      | some t =>
        simp only [next, hs, Option.map_some]
        let y : Decorated p m :=
          (transport (maskAssignment B) x.1 i t, m.step x.2 (x.1.node, i))
        change ((if empty y.1 then Expr.constant .bot else Expr.var y) :
          Expr (Decorated p m)).eval (fun y => raw (Formula.mask B) y.1) = _
        by_cases hempty : empty y.1 = true
        · rw [if_pos hempty, Expr.eval, ← raw_transport B x.1 hs]
          exact (raw_empty hempty B).symm
        · rw [if_neg hempty, Expr.eval]
          exact raw_transport B x.1 hs
    rw [equation, he]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [raw_eq_packed]
    let r := (p.label x.1.node).rule
    have hrow := rightHandSide_eval_ext r (owns x.1) (maskAssignment B)
      (packed B (p.label x.1.node).conclusion (markedAt x.1))
      (fun i => match next (maskAssignment B) x i with
        | none => .constant .bot
        | some y => if empty y.1 then .constant .bot else .var y)
      (fun i => Expr.constant (packedPremise r B (markedAt x.1) i) : Nat → Expr Unit)
      (fun y => raw (Formula.mask B) y.1) (fun _ => .bot) childEq
    exact hrow.symm ▸ rawRow_le r B (markedAt x.1) hB hf hb

theorem pick_none (Γ : Sequent) : pick Γ (fun _ => false) = [] := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [pick, ih]

theorem pick_single {Γ : Sequent} {j : Nat} {A : Closed} (h : Γ[j]? = some A) :
    pick Γ (fun i => i == j) = [A] := by
  induction Γ generalizing j with
  | nil => simp at h
  | cons B Γ ih =>
    cases j with
    | zero =>
      simp at h
      subst B
      simp [pick, pick_none]
    | succ j =>
      have h' : Γ[j]? = some A := by simpa using h
      simpa [pick, Nat.beq_eq] using ih h'

def singleton (p : Presentation) (s : p.State) (j : Nat) : Marked p :=
  ⟨s, fun i => i.val == j⟩

theorem selected_singleton {p : Presentation} {s : p.State} {j : Nat} {A : Closed}
    (h : (p.label s).conclusion[j]? = some A) :
    selected (singleton p s j) = [A] := by
  rw [selected_pick]
  have hm : ∀ i, i < (p.label s).conclusion.length →
      markedAt (singleton p s j) i = (i == j) := by
    intro i hi
    simp [markedAt, singleton, hi]
  change pick (p.label s).conclusion (markedAt (singleton p s j)) = [A]
  rw [pick_congr _ hm]
  exact pick_single h

end Profile
end MuMALL
