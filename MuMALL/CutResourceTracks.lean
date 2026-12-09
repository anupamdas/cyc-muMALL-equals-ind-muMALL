import MuMALL.CutSegments

namespace MuMALL.CutReduction.Fragment

variable {boundary : List Sequent} {Γ Δ : Sequent}

theorem appendToFront_decorates (A : Closed) (p : Fragment boundary (Γ ++ [A]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (appendToFront A p).ruleTree (j+1) := by
  have effect := moveLeft_decorates [] Γ [] A p j (by simp; omega)
  have idx : movingLeftIndex 0 Γ.length j = j + 1 := by
    simp [movingLeftIndex, h]
  simpa only [appendToFront, ruleTree_transport, List.length_nil, idx] using effect

theorem frontToAppend_decorates (A : Closed) (p : Fragment boundary (A :: Γ))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree (j+1) (frontToAppend A p).ruleTree j := by
  have effect := moveRight_decorates [] Γ [] A (transport (by simp <;> rfl) p) (j+1) (by simp; omega)
  have idx : movingRightIndex 0 Γ.length (j+1) = j := by
    have range : j+1 ≤ Γ.length := by omega
    simp [movingRightIndex, range]
  simpa only [frontToAppend, ruleTree_transport, List.length_nil, idx] using effect

private theorem suffix_passive_ancestry (n j : Nat) (lt : j < n) :
    (if 0 = (0 : Nat) ∧ j < n + 1 then some j else none) = some j := by
  simp [show j < n + 1 by omega]

private theorem plusL_decorates (A B : Closed) (p : Fragment boundary (Γ ++ [A]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (unary (Rule.plusL Γ A B) rfl p).ruleTree j := by
  apply PassiveDecoration.unary
  · exact suffix_passive_ancestry _ _ h
  · simp [Rule.principal, Nat.ne_of_gt h]

private theorem plusR_decorates (A B : Closed) (p : Fragment boundary (Γ ++ [B]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (unary (Rule.plusR Γ A B) rfl p).ruleTree j := by
  apply PassiveDecoration.unary
  · exact suffix_passive_ancestry _ _ h
  · simp [Rule.principal, Nat.ne_of_gt h]

private theorem mu_decorates (body : Formula 1)
    (p : Fragment boundary (Γ ++ [body.instantiate (.mu body)]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (unary (Rule.mu Γ body) rfl p).ruleTree j := by
  apply PassiveDecoration.unary
  · exact suffix_passive_ancestry _ _ h
  · simp [Rule.principal, Nat.ne_of_gt h]

private theorem par_decorates (A B : Closed) (p : Fragment boundary (Γ ++ [A,B]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (unary (Rule.par Γ A B) rfl p).ruleTree j := by
  apply PassiveDecoration.unary
  · simp [Rule.parent, show j < Γ.length + 2 by omega, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [Rule.principal, Nat.ne_of_gt h]

theorem foldResource_decorates (cuts : List Closed)
    (p : Fragment boundary
       (Γ ++ [.plus .bot (.plus (cutAlternatives cuts)
         (.par (resource cuts) (resource cuts)))]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (foldResource cuts p).ruleTree (j+1) := by
  let p' : Fragment boundary (Γ ++ [(resourceBody cuts).instantiate (.mu (resourceBody cuts))]) :=
    transport (by rw [resourceBody_instantiate] <;> rfl) p
  have a := mu_decorates (resourceBody cuts) p' h
  have b := appendToFront_decorates (resource cuts) (unary (Rule.mu Γ (resourceBody cuts)) rfl p') h
  simpa only [foldResource, p', ruleTree_transport] using a.trans b

theorem combineResource_decorates (cuts : List Closed)
    (p : Fragment boundary (resource cuts :: resource cuts :: Γ))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree (j+2) (combineResource cuts p).ruleTree (j+1) := by
  let Q := resource cuts
  let p₁ : Fragment boundary (Q :: (Γ ++ [Q])) := moveRight [Q] Γ [] Q
    (transport (by simp <;> rfl) p)
  let p₂ := frontToAppend (Γ := Γ ++ [Q]) Q p₁
  let p₃ : Fragment boundary (Γ ++ [Q, Q]) :=
    transport (by simp [List.append_assoc] <;> rfl) p₂
  let p₄ := unary (Rule.par Γ Q Q) rfl p₃
  let p₅ := unary (Rule.plusR Γ (cutAlternatives cuts) (.par Q Q)) rfl p₄
  let p₆ := unary (Rule.plusR Γ .bot (.plus (cutAlternatives cuts) (.par Q Q))) rfl p₅
  have a := moveRight_decorates [Q] Γ [] Q (transport (by simp <;> rfl) p) (j+2) (by simp; omega)
  have aIdx : movingRightIndex 1 Γ.length (j+2) = j + 1 := by
    have bound : j + 2 ≤ 1 + Γ.length := by omega
    simp [movingRightIndex, bound]
  have aa : PassiveDecoration p.ruleTree (j+2) p₁.ruleTree (j+1) := by
    simpa only [p₁, ruleTree_transport, List.length_cons, List.length_nil, aIdx] using a
  have b := frontToAppend_decorates Q p₁ (j := j) (by simp; omega)
  have c := par_decorates Q Q p₃ h
  have d := plusR_decorates (cutAlternatives cuts) (.par Q Q) p₄ h
  have e := plusR_decorates .bot (.plus (cutAlternatives cuts) (.par Q Q)) p₅ h
  have f := foldResource_decorates cuts p₆ h
  have bc : PassiveDecoration p₁.ruleTree (j+1) p₄.ruleTree j := by
    have cc : PassiveDecoration p₂.ruleTree j p₄.ruleTree j := by
      simpa only [p₃, ruleTree_transport] using c
    exact b.trans cc
  exact aa.trans (bc.trans (d.trans (e.trans f)))

theorem injectAlternative_decorates (cuts : List Closed) (A : Closed)
    (member : A ∈ cuts) (p : Fragment boundary (Γ ++ [.tensor A A.dual]))
    {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (injectAlternative cuts A member p).ruleTree j := by
  induction cuts with
  | nil => simp at member
  | cons C more ih =>
    by_cases eq : A = C
    · subst C
      rw [injectAlternative, dif_pos rfl]
      exact plusL_decorates (.tensor A A.dual) (cutAlternatives more) p h
    · rw [injectAlternative, dif_neg eq]
      let p' := injectAlternative more A ((List.mem_cons.mp member).resolve_left eq) p
      exact (ih _).trans (plusR_decorates (.tensor C C.dual) (cutAlternatives more) p' h)

theorem replacePair_decorates (cuts : List Closed) (A : Closed) (member : A ∈ cuts)
    (p : Fragment boundary (Γ ++ [.tensor A A.dual])) {j : Nat} (h : j < Γ.length) :
    PassiveDecoration p.ruleTree j (replacePair cuts A member p).ruleTree (j+1) := by
  let Q := resource cuts
  let p₁ := injectAlternative cuts A member p
  let p₂ := unary (Rule.plusL Γ (cutAlternatives cuts) (.par Q Q)) rfl p₁
  let p₃ := unary (Rule.plusR Γ .bot (.plus (cutAlternatives cuts) (.par Q Q))) rfl p₂
  exact (injectAlternative_decorates cuts A member p h).trans
    ((plusL_decorates (cutAlternatives cuts) (.par Q Q) p₁ h).trans
      ((plusR_decorates .bot (.plus (cutAlternatives cuts) (.par Q Q)) p₂ h).trans
        (foldResource_decorates cuts p₃ h)))

theorem twoContextTensor_decorates (cuts : List Closed) (A B : Closed)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [B]))
    {j : Nat} (h : j < Γ.length + Δ.length + 3) :
    PassiveDecoration
      (binary (Rule.tensor (resource cuts :: Γ) (resource cuts :: Δ) A B) rfl p q).ruleTree j
      (twoContextTensor cuts A B p q).ruleTree (movingLeftIndex 1 Γ.length j) := by
  let Q := resource cuts
  let core := binary (Rule.tensor (Q :: Γ) (Q :: Δ) A B) rfl p q
  have effect := moveLeft_decorates [Q] Γ (Δ ++ [.tensor A B]) Q
      (transport (by simp [List.append_assoc] <;> rfl) core) j (by simp; omega)
  simpa only [twoContextTensor, core, ruleTree_transport, List.length_cons, List.length_nil]
    using effect

theorem tensorResource_decorates (cuts : List Closed) (A B : Closed)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [B]))
    {j i : Nat} (h : j < Γ.length + Δ.length + 3) (indices : movingLeftIndex 1 Γ.length j = i+2)
    (bound : i < (Γ ++ Δ ++ [Formula.tensor A B]).length) :
    PassiveDecoration
      (binary (Rule.tensor (resource cuts :: Γ) (resource cuts :: Δ) A B) rfl p q).ruleTree j
      (tensorResource cuts A B p q).ruleTree (i+1) := by
  have a := twoContextTensor_decorates cuts A B p q h
  rw [indices] at a
  exact a.trans (combineResource_decorates cuts (twoContextTensor cuts A B p q) bound)

theorem simulateCut_decorates (cuts : List Closed) (A : Closed) (member : A ∈ cuts)
    (p : Fragment boundary (resource cuts :: Γ ++ [A]))
    (q : Fragment boundary (resource cuts :: Δ ++ [A.dual]))
    {j i : Nat} (h : j < Γ.length + Δ.length + 3) (indices : movingLeftIndex 1 Γ.length j = i+2)
    (bound : i < (Γ ++ Δ).length) :
    PassiveDecoration
      (binary (Rule.tensor (resource cuts :: Γ) (resource cuts :: Δ) A A.dual) rfl p q).ruleTree j
      (simulateCut cuts A member p q).ruleTree (i+1) := by
  let Q := resource cuts
  let mid := twoContextTensor cuts A A.dual p q
  let mid' : Fragment boundary ((Q :: Q :: Γ ++ Δ) ++ [.tensor A A.dual]) :=
    transport (by simp [List.append_assoc] <;> rfl) mid
  let replaced := replacePair cuts A member mid'
  let combined := combineResource cuts replaced
  have a := twoContextTensor_decorates cuts A A.dual p q h
  rw [indices] at a
  have midway : PassiveDecoration mid.ruleTree (i+2) replaced.ruleTree (i+3) := by
    have hd := replacePair_decorates cuts A member mid' (j := i+2) (by
      simp only [List.cons_append, List.length_cons, List.length_append] at bound ⊢
      omega)
    simpa only [mid', ruleTree_transport] using hd
  have b := combineResource_decorates cuts replaced (j := i+1) (by
    change i + 1 < ((Q :: Γ) ++ Δ).length
    rw [List.length_append, List.length_cons]
    rw [List.length_append] at bound
    omega)
  have c := combineResource_decorates cuts combined bound
  exact a.trans (midway.trans (b.trans c))

end MuMALL.CutReduction.Fragment
