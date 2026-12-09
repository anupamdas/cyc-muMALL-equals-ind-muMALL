import MuMALL.Profile

/-! The all-marked, unmasked start. The candidate value `1` is
post-fixed for its positive system, using only ordinary finitary rules. -/

namespace MuMALL

namespace Rule

theorem nonempty_of_cutFree {Γ ps} (r : Rule Γ ps) (h : r.isCut = false) :
    0 < Γ.length := by
  cases r <;> simp_all [isCut] <;> omega

theorem principal_in_range {Γ ps} (r : Rule Γ ps) {i : Nat} (h : r.principal = some i) :
    i < Γ.length := by
  cases r <;> simp_all [principal] <;> omega

theorem leaf_provable {Γ ps} (r : Rule Γ ps) (h : ps = []) : Provable Γ := by
  cases r <;> simp at h
  · exact .ax _
  · exact .one
  · exact .top _

end Rule

namespace Profile

private theorem fromSlots (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i.val]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (List.finRange (xs.length + 1)).map (fun i => (x :: xs)[i.val]) = x :: xs
    rw [List.finRange_succ, List.map_cons, List.map_map]
    change x :: (List.finRange xs.length).map (fun i => xs[i.val]) = x :: xs
    rw [ih]

private theorem filter_everything (xs : List α) :
    xs.filter (fun _ => true) = xs := by
  induction xs <;> simp_all

theorem selected_all (p : Presentation) (s : p.State) :
    selected (all p s) = (p.label s).conclusion := by
  unfold selected all
  simp only [filter_everything]
  exact fromSlots _

theorem raw_all (p : Presentation) (s : p.State) :
    raw id (all p s) = parAll (p.label s).conclusion := by
  simp [raw, selected_all]

theorem all_contains {p : Presentation} {s : p.State} {j : Nat}
    (h : j < (p.label s).conclusion.length) : markedAt (all p s) j = true := by
  simp [markedAt, all, h]

theorem empty_all_false {p : Presentation} {s : p.State}
    (h : 0 < (p.label s).conclusion.length) : empty (all p s) = false := by
  unfold empty all
  change ((List.finRange (p.label s).conclusion.length).all (fun _ => false)) = false
  generalize (p.label s).conclusion.length = n at h ⊢
  cases n with
  | zero => omega
  | succ n => simp [List.finRange_succ]

theorem owns_all {p : Presentation} {s : p.State}
    (h : (p.label s).rule.principal.isSome = true) : owns (all p s) = true := by
  unfold owns
  cases he : (p.label s).rule.principal with
  | none => simp [he] at h
  | some i =>
    exact show (p.label s).rule.principal.any (markedAt (all p s)) = true from by
      rw [he]
      exact all_contains ((p.label s).rule.principal_in_range he)

theorem not_suppressed {Γ ps} (r : Rule Γ ps) (j : Nat) :
    suppressed r emptyAssignment j = false := by
  cases h : r.unfolded <;> simp [suppressed, h, emptyAssignment]

theorem full_transport {p : Presentation} {s t : p.State} {k : Nat}
    (noCut : (p.label s).rule.isCut = false) (premise : p.step s k = some t) :
    transport emptyAssignment (all p s) k t = all p t := by
  have hp := (p.agrees s k).symm
  rw [premise] at hp
  change (p.label s).premises[k]? = some (p.label t).conclusion at hp
  let r := (p.label s).rule
  have heq : (fun (j : Fin (p.label t).conclusion.length) =>
      match r.parent k j.val with
      | none => false
      | some i => markedAt (all p s) i && !(suppressed r emptyAssignment i)) =
        (fun _ => true) := by
    funext j
    obtain ⟨i, hi, hlen⟩ := r.parent_exists noCut hp j.isLt
    rw [hi]
    simp [not_suppressed, all_contains hlen]
  exact congrArg (Marked.mk t) heq

theorem option_premise_some {p : Presentation} {s : p.State} {k : Nat}
    (h : k < (p.label s).premises.length) : ∃ t, p.step s k = some t := by
  cases hs : p.step s k with
  | none =>
    have ha := p.agrees s k
    rw [hs] at ha
    have hp : (p.label s).premises[k]? = some (p.label s).premises[k] :=
      List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩
    rw [hp] at ha
    contradiction
  | some t => exact ⟨t, rfl⟩

theorem full_rhs {Var : Type} {Γ ps} (r : Rule Γ ps)
    (noCut : r.isCut = false) (active : Bool)
    (owner : r.principal.isSome = true → active = true)
    (Y : Nat → Expr Var) (values : Var → Closed)
    (hY : ∀ k, k < ps.length → (Y k).eval values = .one) :
    Entails .one ((rightHandSide r active emptyAssignment (parAll Γ) Y).eval values) := by
  cases r with
  | id a =>
    exact Entails.from_one (Provable.packPar [] [a,a.dual] (.ax _))
  | one => exact Entails.from_one (Provable.packPar [] [.one] .one)
  | top Γ =>
    change Entails .one (parAll (Γ ++ [.top]))
    have h : Provable (Γ ++ [Formula.top]) := Provable.top Γ
    exact Entails.from_one (Provable.packPar [] _ h)
  | cut _ _ _ => simp [Rule.isCut] at noCut
  | tensor Γ Δ a b =>
    have ha : active = true := owner rfl
    simpa [rightHandSide, Expr.eval, ha, hY 0 (by simp), hY 1 (by simp)] using
      Entails.one_tensor_one
  | «with» Γ a b =>
    have ha : active = true := owner rfl
    simpa [rightHandSide, Expr.eval, ha, hY 0 (by simp), hY 1 (by simp)] using
      Entails.one_with_one
  | mu Γ E | nu Γ E =>
    simpa [rightHandSide, emptyAssignment, hY 0 (by simp)] using Entails.refl .one
  | _ => simpa [rightHandSide, hY 0 (by simp)] using Entails.refl .one

theorem full_rhs_postfixed_on {p : Presentation}
    (hc : ∀ s, (p.label s).rule.isCut = false) (s : p.State)
    (m : Monitor.DPA (p.State × Nat)) (q : m.State)
    (candidate : Decorated p m → Closed)
    (hCandidate : ∀ s q, candidate (all p s, q) = .one) :
    Entails .one ((equation emptyAssignment id (all p s, q)).eval candidate) := by
  have he := empty_all_false ((p.label s).rule.nonempty_of_cutFree (hc s))
  unfold equation
  simp only [he, Bool.false_eq_true, if_false, raw_all]
  apply full_rhs _ (hc s) _ (fun h => owns_all h)
  intro k hk
  obtain ⟨t, ht⟩ := option_premise_some hk
  have ht' := empty_all_false ((p.label t).rule.nonempty_of_cutFree (hc t))
  simp only [next, show (all p s).node = s from rfl, ht]
  simp [Option.map, full_transport (hc s) ht, ht', Expr.eval, hCandidate]

theorem full_rhs_postfixed {p : Presentation}
    (hc : ∀ s, (p.label s).rule.isCut = false) (s : p.State)
    (m : Monitor.DPA (p.State × Nat)) (q : m.State) :
    Entails .one ((equation emptyAssignment id (all p s, q)).eval (fun _ => .one)) :=
  full_rhs_postfixed_on hc s m q _ (fun _ _ => rfl)

end Profile
end MuMALL
