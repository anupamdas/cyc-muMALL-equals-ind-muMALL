import MuMALL.ArenaCertificate
import MuMALL.CatalogueCopying
import MuMALL.ProfileSolutions
import MuMALL.ProfileDualCatalogue

/-! Projection of genuine comparison positions to the profile equations they
copy. A family of tests supplies a common finite state type for fresh starts. -/

namespace MuMALL.TransferArena

open Profile TransferPartition

theorem rhs_reindex {A C : Type} {Γ ps} (r : Rule Γ ps) (b : Bool)
    (a : Assignment) (F : Closed) (f : Nat → Expr A) (π : A → C) :
    (rightHandSide r b a F f).reindex π =
      rightHandSide r b a F (fun k => (f k).reindex π) := by
  cases r <;> simp only [rightHandSide, Expr.reindex]
  all_goals
    split <;> (first | rfl | split <;> rfl)

theorem dual_reindex {A C : Type} (f : Expr A) (π : A → C) :
    (dualExpr f).reindex π = dualExpr (f.reindex π) := by
  induction f <;> simp [dualExpr, Expr.reindex, *]

namespace Context

variable {p : Presentation} {tests : TestFamily p}

def commonTest (ctx : Context p tests) : Monitor.DPA (p.State × Nat) :=
  Monitor.DPA.family (indices p) tests (false, ctx.marked)

abbrev ProfileState (ctx : Context p tests) :=
  Profile.Decorated p ctx.commonTest

def profileAssignment (ctx : Context p tests) (r : Role p) (x : ctx.ProfileState) : Assignment :=
  match r with
  | .negative => ctx.blocked
  | .positive _ => if x.2.1.1 then ctx.blocked else
      enlarge ctx.blocked ctx.binderFormula ctx.parameter

def profilePriority (ctx : Context p tests) (r : Role p) (x : ctx.ProfileState) : Nat :=
  match r with
  | .negative => ctx.commonTest.priority x.2 + 1
  | .positive _ => ctx.commonTest.priority x.2

def profileEquation (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (r : Role p) (x : ctx.ProfileState) : Expr ctx.ProfileState :=
  let a := ctx.profileAssignment r x
  let e := equation a (mask a) x
  match r with
  | .negative => dualExpr e
  | .positive _ => e

def project (ctx : Context p tests) (r : Role p) (v : ctx.Node) : ctx.ProfileState :=
  match r with
  | .negative => (selected v.val.frame, v.val.negative)
  | .positive c => (fibre v.val.frame c, v.val.positive c)

theorem projection_priority (ctx : Context p tests) (r : Role p) (v : ctx.Node) :
    priority v.val r = ctx.profilePriority r (ctx.project r v) := by
  cases r <;> rfl

noncomputable def portNode (ctx : Context p tests) (v : ctx.Node) (k : Nat) : ctx.Node :=
  ctx.dst (ctx.edgeAt v k)

noncomputable def arenaEquation (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (r : Role p) (v : ctx.Node) : Expr ctx.Node :=
  (row ctx.blocked ctx.binderFormula ctx.parameter mask v.val r).reindex (ctx.portNode v)

theorem arenaEquation_roleExpression (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (r : Role p) (v : ctx.Node) : ctx.arenaEquation mask r v = ctx.roleExpression mask v r := by
  unfold arenaEquation roleExpression expression
  let e := row ctx.blocked ctx.binderFormula ctx.parameter mask v.val r
  show e.reindex (ctx.portNode v) = mapPorts ctx.dst (mapPorts (ctx.edgeAt v) e)
  induction e <;> simp [Expr.reindex, mapPorts, portNode, *]

theorem positive_assignment (ctx : Context p tests) (v : ctx.Node) (c : Colour p) :
    ctx.profileAssignment (.positive c) (ctx.project (.positive c) v) =
      roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c := by
  have hm := (reachable_trackers v.property).2 c
  change (if (v.val.positive c).1.1 then ctx.blocked else
    enlarge ctx.blocked ctx.binderFormula ctx.parameter) = _
  rw [hm]
  rfl

theorem positive_project_step (ctx : Context p tests) (v : ctx.Node) (c : Colour p)
    (k : Nat) {t : p.State} (hact : active v.val)
    (h : p.step v.val.frame.node k = some t)
    (hcontinue : TransferPartition.Continues ctx.blocked ctx.binderFormula ctx.parameter
      v.val.frame k t c) :
    ctx.project (.positive c) (ctx.portNode v k) =
      (transport (roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c)
        (fibre v.val.frame c) k t, (v.val.positive c).read (v.val.frame.node, k)) := by
  have hk := port_bound h
  unfold portNode
  have heq : ctx.edgeAt v k = (v, ⟨k, hk⟩) := Prod.ext rfl (Fin.ext (ctx.edgeAt_port v k hk))
  rw [heq]
  change (fibre ((ctx.dst (v, ⟨k, hk⟩)).val.frame) c,
    ((ctx.dst (v, ⟨k, hk⟩)).val.positive c)) = _
  have he := ctx.dst_of_step (v, ⟨k, hk⟩) hact h
  rw [he]
  exact Prod.ext
    (advance_fibre_of_nonfresh _ _ _ _ _ _ _ _ (continues_not_fresh hcontinue))
    (advance_positive_continues _ _ _ _ _ _ _ _ hcontinue)

private theorem positive_operand (ctx : Context p tests) (v : ctx.Node) (c : Colour p)
    (k : Nat) (hact : active v.val) :
    by
      classical
      exact
        ((if continues ctx.blocked ctx.binderFormula ctx.parameter v.val k (.positive c)
          then (Expr.var k : Expr Nat) else .constant .bot).reindex (ctx.portNode v)).reindex
          (ctx.project (.positive c)) =
        (match Profile.next
           (roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c)
           (ctx.project (.positive c) v) k with
        | none => .constant .bot
        | some y => if empty y.1 then .constant .bot else .var y) := by
  classical
  let a := roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c
  cases hs : p.step v.val.frame.node k with
  | none =>
    have hn : ¬ continues ctx.blocked ctx.binderFormula ctx.parameter v.val k (.positive c) := by
      rintro ⟨t, ht, _⟩
      rw [hs] at ht
      contradiction
    simp [hn, Expr.reindex, Profile.next, project, fibre, hs]
  | some t =>
    have hNext : Profile.next a (ctx.project (.positive c) v) k =
        some (transport a (fibre v.val.frame c) k t,
          (v.val.positive c).read (v.val.frame.node, k)) := by
      change (p.step v.val.frame.node k).map _ = _
      rw [hs]
      rfl
    have hiff := continues_iff_profile_transport ctx.blocked ctx.binderFormula ctx.parameter v.val k t c hs
    change _ = (match Profile.next a (ctx.project (.positive c) v) k with
      | none => (Expr.constant .bot : Expr ctx.ProfileState)
      | some y => if empty y.1 then Expr.constant .bot else Expr.var y)
    rw [hNext]
    by_cases hr : continues ctx.blocked ctx.binderFormula ctx.parameter v.val k (.positive c)
    · obtain ⟨u, hu, hcont⟩ := hr
      have he := Option.some.inj (hu.symm.trans hs)
      subst u
      have hresume : continues ctx.blocked ctx.binderFormula ctx.parameter v.val k (.positive c) :=
        ⟨t, hs, hcont⟩
      have hn := hiff.mp hresume
      change empty (transport a (fibre v.val.frame c) k t) = false at hn
      simp only [if_pos hresume, Expr.reindex, hn, Bool.false_eq_true, if_false]
      exact congrArg Expr.var (ctx.positive_project_step v c k hact hs hcont)
    · have hn : empty (transport a (fibre v.val.frame c) k t) = true := by
        cases he : empty (transport a (fibre v.val.frame c) k t) with
        | false => exact False.elim (hr (hiff.mpr he))
        | true => rfl
      simp [hr, hn, Expr.reindex]

/-- Every positive position copies exactly the expressions of its current
monitor profile throughout the comparison arena. -/
theorem positive_commutes (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (c : Colour p) :
    (ctx.arenaEquation mask (.positive c) v).reindex (ctx.project (.positive c)) =
      ctx.profileEquation mask (.positive c) (ctx.project (.positive c) v) := by
  classical
  unfold arenaEquation row profileEquation
  rw [ctx.positive_assignment]
  dsimp only
  unfold equation
  by_cases he : empty (fibre v.val.frame c) = true
  · simp [he, Expr.reindex, project]
  · have hfalse : empty (fibre v.val.frame c) = false := by
      cases hh : empty (fibre v.val.frame c)
      · rfl
      · exact False.elim (he hh)
    have hact := active_of_present_positive v.val c ((fibre_nonempty_iff _ _).mp hfalse)
    simp only [project, he, Bool.false_eq_true, if_false, rhs_reindex]
    congr 1
    funext k
    have hport := ctx.positive_operand v c k hact
    change _ = (match Profile.next (m := ctx.commonTest)
      (roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c)
      (fibre v.val.frame c, v.val.positive c) k with
      | none => (Expr.constant .bot : Expr ctx.ProfileState)
      | some y => if empty y.1 then .constant .bot else .var y) at hport
    cases hn : Profile.next (m := ctx.commonTest)
        (roleAssignment ctx.blocked ctx.binderFormula ctx.parameter v.val.frame c)
        (fibre v.val.frame c, v.val.positive c) k with
    | none => simpa only [hn] using hport
    | some y =>
      cases he : empty y.1 <;>
        simpa only [hn, he, Bool.false_eq_true, if_false, if_true] using hport

theorem negative_project_step (ctx : Context p tests) (v : ctx.Node)
    (k : Nat) {t : p.State} (hact : active v.val)
    (h : p.step v.val.frame.node k = some t) :
    ctx.project .negative (ctx.portNode v k) =
      (transport ctx.blocked (TransferPartition.selected v.val.frame) k t,
        v.val.negative.read (v.val.frame.node, k)) := by
  have hk := port_bound h
  unfold portNode
  have heq : ctx.edgeAt v k = (v, ⟨k, hk⟩) := Prod.ext rfl (Fin.ext (ctx.edgeAt_port v k hk))
  rw [heq]
  change (TransferPartition.selected ((ctx.dst (v, ⟨k, hk⟩)).val.frame),
    (ctx.dst (v, ⟨k, hk⟩)).val.negative) = _
  rw [ctx.dst_of_step (v, ⟨k, hk⟩) hact h]
  exact Prod.ext (advance_selected _ _ _ _ _ _ _) rfl

private theorem negative_operand (ctx : Context p tests) (v : ctx.Node)
    (k : Nat) (hact : active v.val) :
    by
      classical
      exact
        ((if continues ctx.blocked ctx.binderFormula ctx.parameter v.val k .negative
          then (Expr.var k : Expr Nat) else .constant .bot).reindex (ctx.portNode v)).reindex
          (ctx.project .negative) =
        (match Profile.next ctx.blocked (ctx.project .negative v) k with
        | none => .constant .bot
        | some y => if empty y.1 then .constant .bot else .var y) := by
  classical
  cases hs : p.step v.val.frame.node k with
  | none =>
    have hn : ¬ continues ctx.blocked ctx.binderFormula ctx.parameter v.val k .negative := by
      rintro ⟨t, ht, _⟩
      rw [hs] at ht
      contradiction
    simp [hn, Expr.reindex, Profile.next, project, TransferPartition.selected, hs]
  | some t =>
    have hNext : Profile.next ctx.blocked (ctx.project .negative v) k =
        some (transport ctx.blocked (TransferPartition.selected v.val.frame) k t,
          v.val.negative.read (v.val.frame.node, k)) := by
      change (p.step v.val.frame.node k).map _ = _
      rw [hs]
      rfl
    rw [hNext]
    cases he : empty (transport ctx.blocked (TransferPartition.selected v.val.frame) k t) with
    | false =>
      have hc : continues ctx.blocked ctx.binderFormula ctx.parameter v.val k .negative :=
        ⟨t, hs, he⟩
      simp only [if_pos hc, Expr.reindex, he, Bool.false_eq_true, if_false]
      exact congrArg Expr.var (ctx.negative_project_step v k hact hs)
    | true =>
      have hn : ¬ continues ctx.blocked ctx.binderFormula ctx.parameter v.val k .negative := by
        rintro ⟨u, hu, hc⟩
        have htu := Option.some.inj (hs.symm.trans hu)
        subst u
        change empty (transport ctx.blocked (TransferPartition.selected v.val.frame) k t) = false at hc
        rw [he] at hc
        contradiction
      simp [hn, he, Expr.reindex]

theorem negative_commutes (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (v : ctx.Node) :
    (ctx.arenaEquation mask .negative v).reindex (ctx.project .negative) =
      ctx.profileEquation mask .negative (ctx.project .negative v) := by
  classical
  unfold arenaEquation row profileEquation profileAssignment equation
  by_cases he : empty (TransferPartition.selected v.val.frame) = true
  · simp [he, Expr.reindex, dualExpr, project, Formula.dual]
  · have hact : active v.val := by
      change empty (TransferPartition.selected v.val.frame) = false
      cases hh : empty (TransferPartition.selected v.val.frame)
      · rfl
      · exact False.elim (he hh)
    simp only [project, he, Bool.false_eq_true, if_false, dual_reindex, rhs_reindex]
    apply congrArg dualExpr
    congr 1
    funext k
    have hport := ctx.negative_operand v k hact
    change _ = (match Profile.next (m := ctx.commonTest) ctx.blocked
      (TransferPartition.selected v.val.frame, v.val.negative) k with
      | none => (Expr.constant .bot : Expr ctx.ProfileState)
      | some y => if empty y.1 then .constant .bot else .var y) at hport
    cases hn : Profile.next (m := ctx.commonTest) ctx.blocked
        (TransferPartition.selected v.val.frame, v.val.negative) k with
    | none => simpa only [hn] using hport
    | some y =>
      cases he : empty y.1 <;>
        simpa only [hn, he, Bool.false_eq_true, if_false, if_true] using hport

theorem role_commutes (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) :
    (ctx.roleExpression mask v r).reindex (ctx.project r) =
      ctx.profileEquation mask r (ctx.project r v) := by
  rw [← ctx.arenaEquation_roleExpression]
  cases r with
  | negative => exact ctx.negative_commutes mask v
  | positive c => exact ctx.positive_commutes mask v c

noncomputable def profileCatalogue (ctx : Context p tests) (r : Role p) :
    StateCatalogue ctx.ProfileState (ctx.profilePriority r) := by
  classical
  exact StateCatalogue.fromList _ (decoratedCatalogue p ctx.commonTest) mem_decoratedCatalogue

def priorityBound (ctx : Context p tests) (r : Role p) : Nat :=
  ((decoratedCatalogue p ctx.commonTest).map (ctx.profilePriority r)).foldr max 0 + 1

private theorem le_max_of_member {xs : List Nat} {k : Nat} (h : k ∈ xs) :
    k ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h'
    · subst x
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem priority_lt_bound (ctx : Context p tests) (r : Role p) (x : ctx.ProfileState) :
    ctx.profilePriority r x < ctx.priorityBound r :=
  Nat.lt_succ_of_le (le_max_of_member (List.mem_map.mpr ⟨x, mem_decoratedCatalogue x, rfl⟩))

noncomputable def commonValue (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (r : Role p) (x : ctx.ProfileState) : ProofOrder :=
  (ctx.profileCatalogue r).valueAt ((ctx.profileCatalogue r).solve (ctx.profileEquation mask r)) x

/-- The exact comparison-arena value is the exact value of its current
monitor-profile state. -/
theorem roleValue_profile (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (r : Role p) :
    ctx.roleValue mask v r = ctx.commonValue mask r (ctx.project r v) := by
  apply StateCatalogue.solve_copy_reindex (ctx.project r) (ctx.projection_priority r)
    (ctx.profileCatalogue r) (ctx.roleCatalogue r) (ctx.priorityBound r)
    (ctx.priority_lt_bound r)
    (fun v => ctx.projection_priority r v ▸ ctx.priority_lt_bound r (ctx.project r v))
    (ctx.profileEquation mask r) (fun v => ctx.roleExpression mask v r)
    (fun v => ctx.role_commutes mask v r)

def embed (ctx : Context p tests) (key : Start p) (x : Decorated p (tests key)) :
    ctx.ProfileState := (x.1, ⟨key, x.2⟩)

theorem next_embed (ctx : Context p tests) (key : Start p) (a : Assignment)
    (x : Decorated p (tests key)) (k : Nat) :
    Profile.next a (ctx.embed key x) k =
      (Profile.next a x k).map (ctx.embed key) := by
  unfold Profile.next
  cases hs : p.step x.1.node k <;> simp [embed, hs] <;> rfl

theorem equation_embed (ctx : Context p tests) (key : Start p) (a : Assignment)
    (mask : Closed → Closed) (x : Decorated p (tests key)) :
    (equation a mask x).reindex (ctx.embed key) = equation a mask (ctx.embed key x) := by
  unfold equation
  by_cases h : empty x.1 = true
  · simp [embed, h, Expr.reindex]
  · have h' : empty (ctx.embed key x).1 ≠ true := h
    simp only [h, h', Bool.false_eq_true, if_false, rhs_reindex]
    congr 1
    funext k
    rw [ctx.next_embed key a x k]
    cases he : Profile.next a x k with
    | none => rfl
    | some y =>
      cases hem : empty y.1 <;> simp [hem, embed, Expr.reindex]

def assignmentOfKey (ctx : Context p tests) (key : Start p) : Assignment :=
  if key.1 then ctx.blocked else enlarge ctx.blocked ctx.binderFormula ctx.parameter

theorem commonValue_individual_positive (ctx : Context p tests)
    (mask : Assignment → Closed → Closed) (c : Colour p) (key : Start p)
    (x : Decorated p (tests key)) :
    ctx.commonValue mask (.positive c) (ctx.embed key x) =
      (Profile.catalogue p (tests key)).valueAt
        ((Profile.catalogue p (tests key)).solve
          (equation (ctx.assignmentOfKey key) (mask (ctx.assignmentOfKey key)))) x := by
  symm
  apply StateCatalogue.solve_copy_reindex (ctx.embed key)
    (fun x : Decorated p (tests key) => show (tests key).priority x.2 =
      ctx.profilePriority (.positive c) (ctx.embed key x) from rfl)
    (ctx.profileCatalogue (.positive c)) (Profile.catalogue p (tests key))
    (ctx.priorityBound (.positive c)) (ctx.priority_lt_bound (.positive c))
    (fun x => ctx.priority_lt_bound (.positive c) (ctx.embed key x))
    (ctx.profileEquation mask (.positive c))
    (equation (ctx.assignmentOfKey key) (mask (ctx.assignmentOfKey key)))
  intro x
  exact ctx.equation_embed key (ctx.assignmentOfKey key) (mask (ctx.assignmentOfKey key)) x

theorem roleValue_individual_positive (ctx : Context p tests)
    (mask : Assignment → Closed → Closed) (v : ctx.Node) (c : Colour p) (key : Start p)
    (s : Marked p)
    (starts : ctx.project (.positive c) v = ctx.embed key (s, (tests key).initial)) :
    ctx.roleValue mask v (.positive c) =
      ProofOrder.ofFormula (Profile.value (ctx.assignmentOfKey key)
        (mask (ctx.assignmentOfKey key)) s (tests key)) := by
  rw [ctx.roleValue_profile, starts, ctx.commonValue_individual_positive]
  simp only [Profile.value, ProofOrder.of_to]

theorem dualExpr_negate {S : Type} (e : Expr S) : dualExpr e = e.negate := by
  induction e <;> simp [dualExpr, Expr.negate, *]

theorem commonValue_individual_negative (ctx : Context p tests)
    (mask : Assignment → Closed → Closed) (key : Start p) (x : Decorated p (tests key)) :
    ctx.commonValue mask .negative (ctx.embed key x) =
      ((Profile.catalogue p (tests key)).valueAt
        ((Profile.catalogue p (tests key)).solve (equation ctx.blocked (mask ctx.blocked))) x).dual := by
  let e := equation ctx.blocked (mask ctx.blocked) (m := tests key)
  let c := Profile.catalogue p (tests key)
  have hr : c.shift.valueAt (c.shift.solve (fun t => (e t).negate)) x =
      ctx.commonValue mask .negative (ctx.embed key x) := by
    apply StateCatalogue.solve_copy_reindex (ctx.embed key)
      (fun x : Decorated p (tests key) => show (tests key).priority x.2 + 1 =
        ctx.profilePriority .negative (ctx.embed key x) from rfl)
      (ctx.profileCatalogue .negative) c.shift
      (ctx.priorityBound .negative) (ctx.priority_lt_bound .negative)
      (fun x => ctx.priority_lt_bound .negative (ctx.embed key x))
      (ctx.profileEquation mask .negative) (fun t => (e t).negate)
    intro x
    rw [← dualExpr_negate, dual_reindex]
    rw [show e x = equation ctx.blocked (mask ctx.blocked) x from rfl, ctx.equation_embed]
    rfl
  exact hr.symm.trans (c.solve_negate_shift e x)

theorem roleValue_individual_negative (ctx : Context p tests) (mask : Assignment → Closed → Closed)
    (v : ctx.Node) (key : Start p) (s : Marked p)
    (starts : ctx.project .negative v = ctx.embed key (s, (tests key).initial)) :
    ctx.roleValue mask v .negative =
      ProofOrder.ofFormula (Profile.value ctx.blocked (mask ctx.blocked) s (tests key)).dual := by
  rw [ctx.roleValue_profile, starts, ctx.commonValue_individual_negative]
  simp only [← ProofOrder.ofFormula_dual, Profile.value, ProofOrder.of_to]

end Context
end MuMALL.TransferArena
