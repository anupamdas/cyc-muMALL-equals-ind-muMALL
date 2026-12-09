import MuMALL.Cyclic
import MuMALL.Trace

namespace MuMALL.Preproof

namespace Thread

/-- A progressing thread is principal infinitely often, with a greatest
fixed point as its smallest recurrent formula in the subformula order. -/
def Progressing {t : Preproof} {b : Branch t} {k : Nat} (τ : Thread b k) : Prop :=
  τ.infinitelyPrincipal ∧
    ∃ a, τ.recurring a ∧ a.binder = some .greatest ∧
      ∀ c, τ.recurring c → a.ClosedBelow c

theorem progressing_iff_of_tail {t : Preproof} {b : Branch t} {k l : Nat}
    {τ : Thread b k} {σ : Thread b l}
    (h : ∀ n, max k l ≤ n → τ.slot n = σ.slot n) :
    τ.Progressing ↔ σ.Progressing := by
  constructor
  · rintro ⟨hp, a, ha, hna, hsub⟩
    exact ⟨(infinitelyPrincipal_iff_of_tail h).mp hp, a, (recurring_iff_of_tail h a).mp ha,
      hna, fun c hc => hsub c ((recurring_iff_of_tail h c).mpr hc)⟩
  · rintro ⟨hp, a, ha, hna, hsub⟩
    exact ⟨(infinitelyPrincipal_iff_of_tail h).mpr hp, a, (recurring_iff_of_tail h a).mpr ha,
      hna, fun c hc => hsub c ((recurring_iff_of_tail h c).mp hc)⟩

end Thread

/-- A preproof is progressing when every infinite branch has a progressing thread. -/
def Progressing (t : Preproof) : Prop :=
  ∀ b : t.Branch, ∃ k, ∃ τ : Thread b k, τ.Progressing

theorem CutFree.progressing_at_root {t : Preproof} (hc : t.CutFree) (hProgressing : t.Progressing)
    (b : t.Branch) : ∃ τ : Thread b 0, τ.Progressing := by
  obtain ⟨k, τ, hp⟩ := hProgressing b
  obtain ⟨σ, hs⟩ := τ.extendToRoot hc
  refine ⟨σ, (Thread.progressing_iff_of_tail ?_).mpr hp⟩
  intro n hn
  exact hs n (by omega)

end MuMALL.Preproof

namespace MuMALL.Rule

/-- The event of an occurrence at one named rule instance. -/
def traceEvent {Γ ps} (r : Rule Γ ps) (i : Nat) : Trace.Event :=
  if r.principal = some i then
    match r with
    | .mu .. => .least
    | .nu .. => .greatest
    | _ => .descend
  else .passive

theorem traceEvent_ne_passive {Γ ps} (r : Rule Γ ps) (i : Nat) :
    r.traceEvent i ≠ .passive ↔ r.principal = some i := by
  by_cases h : r.principal = some i
  · cases r <;> simp [traceEvent, h]
  · simp [traceEvent, h]

private theorem trace_passive {Γ ps} (r : Rule Γ ps) {i : Nat} {a b : Closed}
    (hn : r.principal ≠ some i) (he : a = b) :
    closedTraceSignature.AllowsStep (r.traceEvent i) a b := by
  simp [traceEvent, hn, Trace.Signature.AllowsStep, he]

private theorem optionGuard {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p <;> simp_all

private theorem passive_suffix {Γ : List Closed} {A B : List Closed} {i : Nat}
    {a b : Closed} (hlen : i < Γ.length)
    (ha : (Γ ++ A)[i]? = some a) (hb : (Γ ++ B)[i]? = some b) : a = b := by
  rw [List.getElem?_append_left hlen] at ha hb
  exact Option.some.inj (ha.symm.trans hb)

private theorem get_append_here {α : Type} (Γ : List α) (a : α) (Δ : List α) :
    (Γ ++ (a :: Δ))[Γ.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem get_append_next {α : Type} (Γ : List α) (a b : α) (Δ : List α) :
    (Γ ++ (a :: b :: Δ))[Γ.length + 1]? = some b := by
  rw [List.getElem?_append_right (by omega)]
  rw [show Γ.length + 1 - Γ.length = 1 by omega]
  rfl

private theorem singleton_suffix {Γ : List Closed} {X Y a b : Closed} {i : Nat}
    (h : i < Γ.length + 1)
    (ha : (Γ ++ [X])[i]? = some a) (hb : (Γ ++ [Y])[i]? = some b) :
    (i < Γ.length ∧ a = b) ∨ (i = Γ.length ∧ a = X ∧ b = Y) := by
  by_cases hlo : i < Γ.length
  · exact Or.inl ⟨hlo, passive_suffix hlo ha hb⟩
  · have he : i = Γ.length := by omega
    subst i
    rw [get_append_here] at ha hb
    exact Or.inr ⟨rfl, (Option.some.inj ha).symm, (Option.some.inj hb).symm⟩

private theorem unary_context {Γ : List Closed} {X Y a b : Closed} {k i j : Nat}
    (ha : (Γ ++ [X])[i]? = some a) (hb : (Γ ++ [Y])[j]? = some b)
    (hp : unarySlot k j (Γ.length + 1) = some i) :
    (i < Γ.length ∧ a = b) ∨ (i = Γ.length ∧ a = X ∧ b = Y) := by
  unfold unarySlot at hp
  obtain ⟨⟨_, hlen⟩, rfl⟩ := optionGuard hp
  exact singleton_suffix hlen ha hb

private theorem descends_binary_l (a b : Closed) (op : Trace.Binary) :
    (Trace.Raw.Below a.shape (.binary op a.shape b.shape)) ∧
    a.size < a.size + b.size + 1 := by
  exact ⟨.left .here, by omega⟩

private theorem descends_binary_r (a b : Closed) (op : Trace.Binary) :
    (Trace.Raw.Below b.shape (.binary op a.shape b.shape)) ∧
    b.size < a.size + b.size + 1 := by
  exact ⟨.right .here, by omega⟩

/-- Rule-by-rule compatibility of occurrence ancestry and formula traces. -/
theorem traceStep_allowed {Γ ps} (r : Rule Γ ps) {k i j : Nat} {Δ : List Closed} {a b : Closed}
    (premise : ps[k]? = some Δ) (ha : Γ[i]? = some a) (hb : Δ[j]? = some b)
    (hp : r.parent k j = some i) :
    closedTraceSignature.AllowsStep (r.traceEvent i) a b := by
  cases r with
  | id A => simp at premise
  | one => simp at premise
  | top G => simp at premise
  | bot G =>
    simp only [Rule.parent, unarySlot] at hp
    obtain ⟨⟨rfl, hlen⟩, rfl⟩ := optionGuard hp
    simp at premise
    subst Δ
    rw [List.getElem?_append_left hlen] at ha
    exact trace_passive _ (by simp [Rule.principal]; omega) (Option.some.inj (ha.symm.trans hb))
  | plusL G A B =>
    have hk : k = 0 := by
      cases k <;> simp_all
    subst k
    simp at premise
    subst Δ
    rcases unary_context ha hb hp with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
    · exact trace_passive _ (by simp [Rule.principal]; omega) he
    · simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
        Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_l _ B .plus
  | plusR G A B =>
    have hk : k = 0 := by
      cases k <;> simp_all
    subst k
    simp at premise
    subst Δ
    rcases unary_context ha hb hp with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
    · exact trace_passive _ (by simp [Rule.principal]; omega) he
    · simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
        Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_r A _ .plus
  | mu G body =>
    have hk : k = 0 := by
      cases k <;> simp_all
    subst k
    simp at premise
    subst Δ
    rcases unary_context ha hb hp with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
    · exact trace_passive _ (by simp [Rule.principal]; omega) he
    · simp [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature, Formula.binder]
  | nu G body =>
    have hk : k = 0 := by
      cases k <;> simp_all
    subst k
    simp at premise
    subst Δ
    rcases unary_context ha hb hp with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
    · exact trace_passive _ (by simp [Rule.principal]; omega) he
    · simp [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature, Formula.binder]
  | par G A B =>
    simp only [Rule.parent] at hp
    obtain ⟨⟨rfl, hlen⟩, hmin⟩ := optionGuard hp
    simp at premise
    subst Δ
    by_cases hlt : j < G.length
    · rw [Nat.min_eq_left (by omega)] at hmin
      subst i
      exact trace_passive _ (by simp [Rule.principal]; omega) (passive_suffix hlt ha hb)
    · rw [Nat.min_eq_right (by omega)] at hmin
      subst i
      rw [get_append_here] at ha
      have hA : a = .par A B := (Option.some.inj ha).symm
      subst a
      by_cases hj : j = G.length
      · subst j
        rw [get_append_here] at hb
        have : b = A := (Option.some.inj hb).symm
        subst b
        simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_l A B .par
      · have hj' : j = G.length + 1 := by omega
        subst j
        rw [get_append_next] at hb
        have : b = B := (Option.some.inj hb).symm
        subst b
        simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_r A B .par
  | «with» G A B =>
    simp only [Rule.parent] at hp
    obtain ⟨⟨hport, hlen⟩, rfl⟩ := optionGuard hp
    by_cases hk : k = 0
    · subst k
      simp at premise
      subst Δ
      rcases singleton_suffix hlen ha hb with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
      · exact trace_passive _ (by simp [Rule.principal]; omega) he
      · simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_l _ B .with
    · have hk' : k = 1 := by omega
      subst k
      simp at premise
      subst Δ
      rcases singleton_suffix hlen ha hb with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
      · exact trace_passive _ (by simp [Rule.principal]; omega) he
      · simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_r A _ .with
  | tensor G D A B =>
    simp only [List.append_assoc] at ha
    simp only [Rule.parent] at hp
    split at hp
    · rename_i hleft
      obtain ⟨rfl, hlen⟩ := hleft
      simp at premise
      subst Δ
      by_cases hj : j < G.length
      · simp [hj] at hp
        subst i
        exact trace_passive _ (by simp [Rule.principal]; omega) (passive_suffix hj ha hb)
      · simp [hj] at hp
        subst i
        have hj' : j = G.length := by omega
        subst j
        have hG : G.length ≤ G.length + D.length := by omega
        rw [List.getElem?_append_right hG] at ha
        have harr : G.length + D.length - G.length = D.length := by omega
        rw [harr, get_append_here] at ha
        rw [get_append_here] at hb
        have hA : a = .tensor A B := (Option.some.inj ha).symm
        have hB : b = A := (Option.some.inj hb).symm
        subst a
        subst b
        simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_l A B .tensor
    · obtain ⟨⟨rfl, hlen⟩, rfl⟩ := optionGuard hp
      simp at premise
      subst Δ
      have hG : G.length ≤ G.length + j := by omega
      rw [List.getElem?_append_right hG] at ha
      have harr : G.length + j - G.length = j := by omega
      rw [harr] at ha
      rcases singleton_suffix hlen ha hb with ⟨hlt, he⟩ | ⟨rfl, rfl, rfl⟩
      · exact trace_passive _ (by simp [Rule.principal]; omega) he
      · simpa [traceEvent, Rule.principal, Trace.Signature.AllowsStep, closedTraceSignature,
          Formula.ClosedBelow, Formula.shape, Formula.size] using descends_binary_r A _ .tensor
  | cut G D A =>
    apply trace_passive _ (by simp [Rule.principal])
    simp only [Rule.parent] at hp
    split at hp
    · rename_i hleft
      obtain ⟨rfl, hlen⟩ := hleft
      simp at hp premise
      subst i
      subst Δ
      exact passive_suffix hlen ha hb
    · obtain ⟨⟨rfl, hlen⟩, rfl⟩ := optionGuard hp
      simp at premise
      subst Δ
      rw [List.getElem?_append_right (show G.length ≤ G.length + j by omega),
        show G.length + j - G.length = j by omega] at ha
      rw [List.getElem?_append_left hlen] at hb
      exact Option.some.inj (ha.symm.trans hb)
  | exchange G D A B =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ha
    apply trace_passive _ (by simp [Rule.principal])
    simp only [Rule.parent] at hp
    obtain ⟨⟨rfl, hlen⟩, hi⟩ := optionGuard hp
    simp at premise
    subst Δ
    by_cases h0 : j = G.length
    · subst j
      simp at hi
      subst i
      rw [get_append_next] at ha
      rw [get_append_here] at hb
      exact Option.some.inj (ha.symm.trans hb)
    · by_cases h1 : j = G.length + 1
      · subst j
        have hne : G.length + 1 ≠ G.length := by omega
        simp [hne] at hi
        subst i
        rw [get_append_here] at ha
        rw [get_append_next] at hb
        exact Option.some.inj (ha.symm.trans hb)
      · simp [h0, h1] at hi
        subst i
        by_cases hlo : j < G.length
        · exact passive_suffix hlo ha hb
        · have hge : G.length ≤ j := by omega
          rw [List.getElem?_append_right hge] at ha hb
          obtain ⟨d, hd⟩ : ∃ d, j - G.length = d + 2 := ⟨j - G.length - 2, by omega⟩
          rw [hd] at ha hb
          simp at ha hb
          exact Option.some.inj (ha.symm.trans hb)

end MuMALL.Rule

namespace MuMALL.Preproof

namespace Thread

variable {t : Preproof} {b : Branch t} {k : Nat} (τ : Thread b k)

def formulaAt (n : Nat) (h : k ≤ n) : Closed :=
  (b.label n).conclusion[τ.slot n]'(τ.bounded n h)

theorem atFormula_eq (n : Nat) (h : k ≤ n) : τ.atFormula n = some (τ.formulaAt n h) :=
  List.getElem?_eq_getElem (τ.bounded n h)

/-- Read the formula and event sequence of the thread from its chosen start. -/
def asRun : Trace.Run closedTraceSignature where
  formula n := τ.formulaAt (k + n) (by omega)
  event n := (b.label (k + n)).rule.traceEvent (τ.slot (k + n))
  stepsAllowed n :=
    Rule.traceStep_allowed (b.label (k + n)).rule (b.premise (k + n))
      (τ.atFormula_eq (k + n) (by omega))
      (τ.atFormula_eq (k + n + 1) (by omega))
      (τ.ancestor (k + n) (by omega))

theorem recurring_iff_asRun (a : Closed) : τ.recurring a ↔ τ.asRun.Recurrent a := by
  constructor
  · intro h N
    obtain ⟨n, hn, hk, hv⟩ := h (k + N)
    have hlookup : τ.atFormula (k + (n - k)) = some (τ.asRun.formula (n - k)) :=
      τ.atFormula_eq _ (by omega)
    have hadd : k + (n - k) = n := by omega
    rw [hadd] at hlookup
    exact ⟨n - k, by omega, Option.some.inj (hlookup.symm.trans hv)⟩
  · intro h N
    obtain ⟨n, hn, hv⟩ := h N
    have hlookup : τ.atFormula (k + n) = some (τ.asRun.formula n) :=
      τ.atFormula_eq _ (by omega)
    exact ⟨k + n, by omega, by omega, hlookup.trans (congrArg some hv)⟩

theorem infinitelyPrincipal_iff_asRun :
    τ.infinitelyPrincipal ↔ Trace.InfOften (fun n => τ.asRun.event n ≠ .passive) := by
  constructor
  · intro h N
    obtain ⟨n, hn, _, hv⟩ := h (k + N)
    refine ⟨n - k, by omega, ?_⟩
    change (b.label (k + (n - k))).rule.traceEvent (τ.slot (k + (n - k))) ≠ .passive
    rw [show k + (n - k) = n by omega]
    exact ((b.label n).rule.traceEvent_ne_passive _).mpr hv
  · intro h N
    obtain ⟨n, hn, hv⟩ := h N
    exact ⟨k + n, by omega, by omega, ((b.label (k + n)).rule.traceEvent_ne_passive _).mp hv⟩

/-- The abstract minimum-recurrent proof applies to exactly the progressing
occurrences of the pre-proof presentation. -/
theorem progressing_iff_asRun : τ.Progressing ↔ τ.asRun.Progressing := by
  constructor
  · rintro ⟨hp, a, ha, hna, hsub⟩
    exact ⟨τ.infinitelyPrincipal_iff_asRun.mp hp, a, (τ.recurring_iff_asRun a).mp ha,
      hna, fun c hc => hsub c ((τ.recurring_iff_asRun c).mpr hc)⟩
  · rintro ⟨hp, a, ha, hna, hsub⟩
    exact ⟨τ.infinitelyPrincipal_iff_asRun.mpr hp, a, (τ.recurring_iff_asRun a).mpr ha,
      hna, fun c hc => hsub c ((τ.recurring_iff_asRun c).mp hc)⟩

end Thread

theorem Regular.formula_cover {t : Preproof} (h : t.Regular) :
    ∃ formulas : List Closed,
      ∀ u r, t.node u = some r → ∀ a ∈ r.conclusion, a ∈ formulas := by
  obtain ⟨samples, hs⟩ := h
  refine ⟨samples.flatMap (fun u => (t.node u).elim [] RuleInstance.conclusion), ?_⟩
  intro u r hu a ha
  obtain ⟨v, hv, hvr, _⟩ := hs u r hu
  exact List.mem_flatMap.mpr ⟨v, hv, by simpa [hvr] using ha⟩

theorem Thread.run_formula_cover {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) (h : t.Regular) :
    ∃ formulas : List Closed, ∀ n, τ.asRun.formula n ∈ formulas := by
  obtain ⟨formulas, hf⟩ := h.formula_cover
  refine ⟨formulas, ?_⟩
  intro n
  apply hf (address b.port (k + n)) (b.label (k + n)) (b.follows _)
  exact List.getElem_mem (τ.bounded (k + n) (by omega))

/-- The size test on an actual occurrence thread of a regular pre-proof. -/
theorem Thread.progressing_iff_sizeTest {t : Preproof} {b : Branch t} {k : Nat}
    (τ : Thread b k) (h : t.Regular) : τ.Progressing ↔ τ.asRun.SizeTest := by
  obtain ⟨formulas, hf⟩ := τ.run_formula_cover h
  exact τ.progressing_iff_asRun.trans (τ.asRun.progressing_iff_sizeTest formulas (fun n _ => hf n))

end MuMALL.Preproof
