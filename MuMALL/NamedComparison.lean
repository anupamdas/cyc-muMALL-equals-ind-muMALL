import MuMALL.LocalComparison

/-! Sequent rules for uniformly listed named positions, including positions
whose branch contribution is the par unit. Distinguishing the owner by
name makes these rules independent of the displayed order of the positions. -/

namespace MuMALL
namespace Provable

theorem insertBot (pre tail : Sequent) (d : Provable (pre ++ tail)) :
    Provable (pre ++ [.bot] ++ tail) := by
  have h := (List.perm_append_comm (l₁ := tail) (l₂ := [Formula.bot])).append_left pre
  exact Provable.perm (by simpa only [List.append_assoc] using h) (Provable.bot d)

theorem removeBot (pre tail : Sequent) (d : Provable (pre ++ [.bot] ++ tail)) :
    Provable (pre ++ tail) := by
  have h := (List.perm_append_comm (l₁ := [Formula.bot]) (l₂ := tail)).append_left pre
  have d' : Provable ((pre ++ tail) ++ [.bot]) :=
    Provable.perm (by simpa only [List.append_assoc] using h) d
  simpa using Provable.cut (Γ := pre ++ tail) (Δ := []) (A := .bot) d' Provable.one

theorem padAbsent (entries : List (Option Closed)) (pre : Sequent)
    (d : Provable (pre ++ entries.filterMap id)) :
    Provable (pre ++ entries.map (fun x => x.getD .bot)) := by
  induction entries generalizing pre with
  | nil => exact d
  | cons x rest ih =>
    cases x with
    | none =>
      have h := ih pre d
      simpa [List.append_assoc] using insertBot pre (rest.map (fun x => x.getD .bot)) h
    | some A =>
      have d' : Provable ((pre ++ [A]) ++ rest.filterMap id) := by
        simpa [List.append_assoc] using d
      simpa [List.append_assoc] using ih (pre ++ [A]) d'

theorem unpadAbsent (entries : List (Option Closed)) (pre : Sequent)
    (d : Provable (pre ++ entries.map (fun x => x.getD .bot))) :
    Provable (pre ++ entries.filterMap id) := by
  induction entries generalizing pre with
  | nil => exact d
  | cons x rest ih =>
    cases x with
    | none =>
      have h := removeBot pre (rest.map (fun x => x.getD .bot)) (by simpa [List.append_assoc] using d)
      exact ih pre h
    | some A =>
      have d' : Provable ((pre ++ [A]) ++ rest.map (fun x => x.getD .bot)) := by
        simpa [List.append_assoc] using d
      simpa [List.append_assoc] using ih (pre ++ [A]) d'

private theorem count_if_mem_of_nodup {Name : Type} [DecidableEq Name] (a : Name)
    {xs : List Name} (hn : xs.Nodup) : xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hn
    by_cases e : b = a
    · subst b
      simp [ih ht, hb]
    · rw [List.count_cons_of_ne e, ih ht]
      simp [Ne.symm e]

private theorem perm_of_same_nodup_members {Name : Type} [DecidableEq Name] {xs ys : List Name}
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  simp [count_if_mem_of_nodup a hx, count_if_mem_of_nodup a hy, hm a]

theorem padNamed {Name : Type} [DecidableEq Name] (big small : List Name)
    (hbig : big.Nodup) (hsmall : small.Nodup) (incl : ∀ r ∈ small, r ∈ big)
    (val : Name → Closed) (trail : Sequent)
    (d : Provable (small.map val ++ trail)) :
    Provable (big.map (fun r => if r ∈ small then val r else .bot) ++ trail) := by
  let allowed (r : Name) := decide (r ∈ small)
  let tracked := big.filter allowed
  have nt : tracked.Nodup := hbig.filter allowed
  have hp : small.Perm tracked := perm_of_same_nodup_members hsmall nt
    (fun r => by simp [tracked, allowed]; exact incl r)
  let slots := big.map (fun r => if r ∈ small then some (val r) else none)
  have hf : slots.filterMap id = tracked.map val := by
    have gen (names : List Name) :
        (names.map (fun r => if r ∈ small then some (val r) else none)).filterMap id =
          (names.filter (fun r => decide (r ∈ small))).map val := by
      induction names with
      | nil => rfl
      | cons r names ih => by_cases hm : r ∈ small <;> simp [hm, ih, Function.comp_def]
    exact gen big
  have hm : (slots.map fun x => x.getD .bot) =
      big.map (fun r => if r ∈ small then val r else .bot) := by
    dsimp [slots]
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    by_cases hr : r ∈ small <;> simp [hr]
  have hsrc : Provable (trail ++ slots.filterMap id) := by
    rw [hf]
    exact Provable.perm ((hp.map val |>.append_right trail).trans List.perm_append_comm) d
  have res := padAbsent slots trail hsrc
  rw [hm] at res
  exact Provable.perm List.perm_append_comm res

namespace Comparison

private theorem owner_last {Name : Type} [DecidableEq Name] (roles : List Name)
    {r : Name} (hr : r ∈ roles) : roles.Perm (roles.erase r ++ [r]) :=
  (List.perm_cons_erase hr).trans (by
    simpa using (List.perm_append_comm (l₁ := [r]) (l₂ := roles.erase r)))

private theorem zipped_map {Name : Type} (roles : List Name) (F : Closed → Closed → Closed)
    (l r : Name → Closed) :
    (roles.map l).zipWith F (roles.map r) = roles.map (fun a => F (l a) (r a)) := by
  induction roles <;> simp_all

private theorem named_rule {Name : Type} [DecidableEq Name] (roles : List Name)
    (nodup : roles.Nodup) {owner : Name} (owns : owner ∈ roles)
    (L R : Name → Closed) (principal spectator : Closed → Closed → Closed)
    (combine : ∀ {Γ Δ : Sequent},
      Γ.length = Δ.length → ∀ {U V : Closed},
      Provable (Γ ++ [U]) → Provable (Δ ++ [V]) →
      Provable (Γ.zipWith spectator Δ ++ [principal U V]))
    (hl : Provable (roles.map L)) (hr : Provable (roles.map R)) :
    Provable (roles.map (fun r =>
      if r = owner then principal (L r) (R r) else spectator (L r) (R r))) := by
  let rest := roles.erase owner
  have perm : roles.Perm (rest ++ [owner]) := owner_last roles owns
  have hl' : Provable (rest.map L ++ [L owner]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      Provable.perm (perm.map L) hl
  have hr' : Provable (rest.map R ++ [R owner]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      Provable.perm (perm.map R) hr
  let out (r : Name) := if r = owner then principal (L r) (R r) else spectator (L r) (R r)
  have eq : (rest ++ [owner]).map out =
      (rest.map L).zipWith spectator (rest.map R) ++ [principal (L owner) (R owner)] := by
    rw [List.map_append, zipped_map]
    have hrst : rest.map out = rest.map (fun a => spectator (L a) (R a)) := by
      apply List.map_congr_left
      intro r h
      have he : r ≠ owner := fun he => nodup.not_mem_erase (he ▸ h)
      simp [out, he]
    simp [hrst, out]
  apply Provable.perm (perm.map out).symm
  rw [eq]
  exact combine (by simp) hl' hr'

theorem named_tensor {Name : Type} [DecidableEq Name] (roles : List Name)
    (nodup : roles.Nodup) {owner : Name} (owns : owner ∈ roles)
    (L R : Name → Closed) (hl : Provable (roles.map L)) (hr : Provable (roles.map R)) :
    Provable (roles.map (fun r =>
      if r = owner then .tensor (L r) (R r) else .par (L r) (R r))) :=
  named_rule roles nodup owns L R Formula.tensor Formula.par
    tensor hl hr

theorem named_additive {Name : Type} [DecidableEq Name] (roles : List Name)
    (nodup : roles.Nodup) {owner : Name} (owns : owner ∈ roles)
    (L R : Name → Closed) (hl : Provable (roles.map L)) (hr : Provable (roles.map R)) :
    Provable (roles.map (fun r =>
      if r = owner then .«with» (L r) (R r) else .plus (L r) (R r))) :=
  named_rule roles nodup owns L R Formula.«with» Formula.plus
    additive hl hr

theorem named_birth {Name : Type} [DecidableEq Name] (roles : List Name)
    (nodup : roles.Nodup) {owner : Name} (owns : owner ∈ roles)
    (input : Name → Closed) {V P : Closed}
    (h : Provable (roles.map input ++ [V])) (le : Entails V P) :
    Provable (roles.map (fun r => if r = owner then .par P (input r) else input r)) := by
  let rest := roles.erase owner
  have pm := owner_last roles owns
  have h' : Provable (rest.map input ++ [input owner,V]) :=
    Provable.perm (by simpa [List.append_assoc] using (pm.map input).append_right [V]) h
  have conclusion := birth h' le
  let output (r : Name) := if r = owner then Formula.par P (input r) else input r
  apply Provable.perm (pm.map output).symm
  have hs : rest.map output = rest.map input := by
    apply List.map_congr_left
    intro r hr
    have he : r ≠ owner := fun he => nodup.not_mem_erase (he ▸ hr)
    simp [output, he]
  rw [List.map_append, hs]
  simpa [output] using conclusion

theorem named_emit {Name : Type} [DecidableEq Name] (roles : List Name) (nodup : roles.Nodup)
    {negative owner : Name} (neg : negative ∈ roles) (owns : owner ∈ roles) (different : negative ≠ owner)
    (input : Name → Closed) (B : Closed) (h : Provable (roles.map input)) :
    Provable (roles.map (fun r =>
      if r = negative then .tensor B.dual (input r)
      else if r = owner then .par B (input r) else input r)) := by
  let rest := (roles.erase negative).erase owner
  have ownerIn : owner ∈ roles.erase negative := List.mem_erase_of_ne (Ne.symm different) |>.mpr owns
  have pm : roles.Perm (rest ++ [negative,owner]) := by
    have h₁ := owner_last roles neg
    have h₂ := (owner_last (roles.erase negative) ownerIn).append_right [negative]
    have h₃ := (List.Perm.swap negative owner []).append_left rest
    simpa [rest, List.append_assoc] using h₁.trans (h₂.trans
      (by simpa [rest, List.append_assoc] using h₃))
  have h' : Provable (rest.map input ++ [input negative,input owner]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using Provable.perm (pm.map input) h
  have conclusion := emit (B := B) h'
  let output (r : Name) := if r = negative then Formula.tensor B.dual (input r)
    else if r = owner then Formula.par B (input r) else input r
  apply Provable.perm (pm.map output).symm
  have hs : rest.map output = rest.map input := by
    apply List.map_congr_left
    intro r hr
    have hr₁ : r ≠ negative :=
      fun he => nodup.not_mem_erase (he ▸ List.mem_of_mem_erase hr)
    have hr₂ : r ≠ owner :=
      fun he => (nodup.erase _).not_mem_erase (he ▸ hr)
    simp [output, hr₁, hr₂]
  simpa [hs, output, Ne.symm different] using conclusion

end Comparison
end Provable
end MuMALL
