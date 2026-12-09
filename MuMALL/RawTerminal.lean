import MuMALL.RawLocal
import MuMALL.TransferPartition

/-! At a terminal node, each marked occurrence belongs to exactly one
positive group. Packing the raw groups uses a permutation of occurrences
and pointwise replacement, even when equal formulas occur more than once. -/

namespace MuMALL
namespace Profile

private theorem flatMap_concat_perm {A B : Type} (xs : List A) (f g : A → List B) :
    (xs.flatMap (fun a => f a ++ g a)).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    have hs := (List.perm_append_comm (l₁ := g a) (l₂ := xs.flatMap f)).append_right
      (xs.flatMap g) |>.append_left (f a)
    exact (ih.append_left (f a ++ g a)).trans (by simpa only [List.append_assoc] using hs)

private theorem flatMap_one {A B : Type} [DecidableEq A] (xs : List A) (nodup : xs.Nodup)
    (chosen : A) (value : B) :
    (xs.flatMap (fun a => if chosen = a then [value] else [])) =
      if chosen ∈ xs then [value] else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases List.nodup_cons.mp nodup with ⟨hh, ht⟩
    by_cases he : chosen = a
    · subst chosen
      simp [List.flatMap_cons, ih ht, hh]
    · simp [List.flatMap_cons, ih ht, he]

/-- Grouping by ownership preserves precisely the selected occurrences,
including their multiplicity. The actual slots decide the permutation. -/
theorem pick_partition_perm {Color : Type} [DecidableEq Color] (Γ : Sequent)
    (names : List Color) (nodup : names.Nodup) (owner : Nat → Option Color)
    (covers : ∀ i, i < Γ.length → ∀ c, owner i = some c → c ∈ names) :
    (names.flatMap (fun c => pick Γ (fun i => decide (owner i = some c)))).Perm
      (pick Γ (fun i => (owner i).isSome)) := by
  induction Γ generalizing owner with
  | nil => simp [pick]
  | cons A Γ ih =>
    let retained : Color → Sequent := fun c => if owner 0 = some c then [A] else []
    let tails : Color → Sequent := fun c => pick Γ (fun i => decide (owner (i+1) = some c))
    have hp :=
      flatMap_concat_perm names retained tails
    have ht := ih (fun i => owner (i+1)) (fun i hi c hc => covers (i+1) (by simpa using hi) c hc)
    have hr : names.flatMap retained = if (owner 0).isSome then [A] else [] := by
      cases h : owner 0 with
      | none => simp [retained, h]
      | some c =>
        have hc := covers 0 (by simp) c h
        simpa [retained, h, hc] using flatMap_one names nodup c A
    rw [hr] at hp
    simpa [pick, retained, tails] using hp.trans (ht.append_left _)

end Profile

namespace Provable

private theorem packParAt (pre Δ tail : Sequent) (h : Provable (pre ++ Δ ++ tail)) :
    Provable (pre ++ [parAll Δ] ++ tail) := by
  have hp := (List.perm_append_comm (l₁ := Δ) (l₂ := tail)).append_left pre
  have h₁ : Provable ((pre ++ tail) ++ Δ) :=
    Provable.perm (by simpa only [List.append_assoc] using hp) h
  have h₂ := packPar (pre ++ tail) Δ h₁
  have hq := (List.perm_append_comm (l₁ := tail) (l₂ := [parAll Δ])).append_left pre
  exact Provable.perm (by simpa only [List.append_assoc] using hq) h₂

private theorem packGroups (groups : List Sequent) (pre : Sequent)
    (h : Provable (pre ++ groups.flatten)) : Provable (pre ++ groups.map parAll) := by
  induction groups generalizing pre with
  | nil => exact h
  | cons g groups ih =>
    have h₁ := packParAt pre g groups.flatten (by simpa only [List.append_assoc] using h)
    have h₂ := ih (pre ++ [parAll g]) h₁
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h₂

private theorem ContextComparison.concat {Γ Δ Γ' Δ' : Sequent}
    (h : ContextComparison Γ Δ) (i : ContextComparison Γ' Δ') :
    ContextComparison (Γ ++ Γ') (Δ ++ Δ') := by
  induction h with
  | nil => exact i
  | cons le _ ih => exact .cons le ih

private theorem context_map {A : Type} (Γ : List A) (P Q : A → Closed)
    (h : ∀ x ∈ Γ, Entails (P x) (Q x)) :
    ContextComparison (Γ.map P) (Γ.map Q) := by
  induction Γ with
  | nil => exact .nil
  | cons A Γ ih => exact .cons (h A (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem context_group_map {Color : Type} [DecidableEq Color] (names : List Color)
    (group : Color → Sequent) (P : Closed → Closed) (Q : Color → Closed → Closed)
    (h : ∀ c ∈ names, ∀ A ∈ group c, Entails (P A) (Q c A)) :
    ContextComparison ((names.flatMap group).map P) (names.flatMap (fun c => (group c).map (Q c))) := by
  induction names with
  | nil => exact .nil
  | cons c names ih =>
    simp only [List.flatMap_cons, List.map_append]
    exact (context_map (group c) P (Q c) (h c (by simp))).concat
      (ih (fun c hc => h c (by simp [hc])))

/-- The local terminal comparison, with a separate monotone output for each
group. This applies to compound identities, both nullary units, and empty
groups, using exactly the same occurrence permutation. -/
theorem compareRawTerminal {Color : Type} [DecidableEq Color] (Γ : Sequent)
    (names : List Color) (nodup : names.Nodup) (owner : Nat → Option Color)
    (covers : ∀ i, i < Γ.length → ∀ c, owner i = some c → c ∈ names)
    (P : Closed → Closed) (Q : Color → Closed → Closed)
    (le : ∀ c ∈ names, ∀ A ∈ Profile.pick Γ (fun i => decide (owner i = some c)),
      Entails (P A) (Q c A)) :
    Provable ([(parAll ((Profile.pick Γ (fun i => (owner i).isSome)).map P)).dual] ++
      names.map (fun c =>
        parAll ((Profile.pick Γ (fun i => decide (owner i = some c))).map (Q c)))) := by
  let group (c : Color) := Profile.pick Γ (fun i => decide (owner i = some c))
  let chosen := (Profile.pick Γ (fun i => (owner i).isSome)).map P
  let head := [(parAll chosen).dual]
  have iden : Provable (head ++ chosen) :=
    Provable.perm List.perm_append_comm (Provable.parIdentity chosen)
  have perm : chosen.Perm ((names.flatMap group).map P) :=
    (Profile.pick_partition_perm Γ names nodup owner covers).symm.map P
  have hin : Provable (head ++ (names.flatMap group).map P) :=
    Provable.perm (perm.append_left head) iden
  have hout := (context_group_map names group P Q le).replaceAll head hin
  have hflat : (names.map (fun c => (group c).map (Q c))).flatten =
      names.flatMap (fun c => (group c).map (Q c)) := rfl
  rw [← hflat] at hout
  simpa only [List.map_map, Function.comp_apply] using packGroups _ head hout

end Provable

namespace TransferPartition
open Profile

theorem raw_partition_selected {p : Presentation} (s : Partition p) (B : Closed → Closed) :
    raw B (selected s) = parAll ((pick (p.label s.node).conclusion
      (fun j => (ownerAt s j).isSome)).map B) := by
  rw [raw, Profile.selected_pick]
  change parAll ((pick (p.label s.node).conclusion (markedAt (selected s))).map B) = _
  have h : markedAt (selected s) = fun j => (ownerAt s j).isSome :=
    funext (markedAt_selected s)
  rw [h]

theorem raw_partition_fibre {p : Presentation} (s : Partition p) (c : Colour p)
    (B : Closed → Closed) :
    raw B (fibre s c) = parAll ((pick (p.label s.node).conclusion
      (fun j => decide (ownerAt s j = some c))).map B) := by
  rw [raw, Profile.selected_pick]
  change parAll ((pick (p.label s.node).conclusion (markedAt (fibre s c))).map B) = _
  have h : markedAt (fibre s c) = fun j => decide (ownerAt s j = some c) := by
    funext j
    rw [markedAt_fibre]
    cases h : ownerAt s j with
    | none => simp [h]
    | some d =>
      by_cases he : d = c <;> simp [h, he]
  rw [h]

/-- At a leaf the old profile's negation and the exact raw values of its
positive partition form a finitary sequent. The mask bound is used only on
new-system groups. -/
theorem raw_terminal {p : Presentation} (s : Partition p) (names : List (Colour p))
    (nodup : names.Nodup)
    (cover : ∀ j, j < (p.label s.node).conclusion.length →
      ∀ c, ownerAt s j = some c → c ∈ names)
    (B : Formula.Mask) (a P : Closed) (le : Entails (Formula.mask B a) P) :
    Provable ([(raw (Formula.mask B) (selected s)).dual] ++
      names.map (fun c =>
        raw (if s.old c then Formula.mask B else Formula.mask ((a,P)::B)) (fibre s c))) := by
  simpa only [raw_partition_selected, raw_partition_fibre] using
    (Provable.compareRawTerminal (p.label s.node).conclusion names nodup (ownerAt s) cover
      (Formula.mask B) (fun c => if s.old c then Formula.mask B else Formula.mask ((a,P)::B))
      (by
        intro c _ A _
        cases ho : s.old c
        · have h := Formula.mask_mono_closed B a (Formula.mask B a) P le A
          rw [Formula.mask_restore] at h
          simpa [ho] using h
        · simpa [ho] using Entails.refl (Formula.mask B A)))

end TransferPartition
end MuMALL
