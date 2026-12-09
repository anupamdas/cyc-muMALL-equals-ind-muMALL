import MuMALL.Inductive

namespace MuMALL

namespace CutReduction

/-- The disjunction collecting the multiplicative dual pairs needed at cuts. -/
def cutAlternatives : List Closed → Closed
  | [] => .zero
  | A :: rest => .plus (.tensor A A.dual) (cutAlternatives rest)

/-- The argument of the least fixed point encoding the reusable cut formulas. -/
def resourceBody (cuts : List Closed) : Formula 1 :=
  .plus .bot (.plus (cutAlternatives cuts).weaken (.par (.var 0) (.var 0)))

/-- The fixed-point encoding of the reusable disjunction of cut formulas. -/
def resource (cuts : List Closed) : Closed :=
  .mu (resourceBody cuts)

theorem resourceBody_instantiate (cuts : List Closed) (A : Closed) :
    (resourceBody cuts).instantiate A =
      .plus .bot (.plus (cutAlternatives cuts) (.par A A)) := by
  change Formula.plus .bot (.plus ((cutAlternatives cuts).weaken.instantiate A) (.par A A)) = _
  rw [Formula.instantiate_weaken]

theorem dual_resourceBody_instantiate (cuts : List Closed) (A : Closed) :
    ((resourceBody cuts).dual).instantiate A =
      .«with» .one (.«with» (cutAlternatives cuts).dual (.tensor A A)) := by
  simp only [resourceBody, Formula.dual, Formula.dual_weaken]
  change Formula.«with» .one (.«with» ((cutAlternatives cuts).dual.weaken.instantiate A) (.tensor A A)) = _
  rw [Formula.instantiate_weaken]

/-- The dual of the disjunction is proved by the identities for its entries. -/
theorem cutAlternatives_dual_provable (cuts : List Closed) :
    Provable [(cutAlternatives cuts).dual] := by
  induction cuts with
  | nil =>
    exact Provable.top []
  | cons A rest ih =>
    change Provable [.«with» (.par A.dual A.dual.dual) (cutAlternatives rest).dual]
    exact Provable.«with» (Γ := []) (Provable.par (Γ := []) (Provable.ax A.dual)) ih

private theorem botAtFront {F : Closed} (h : Provable [F]) : Provable [.bot, F] :=
  Provable.exchange (Γ := []) (Δ := []) (Provable.bot h)

/-- The auxiliary formula is dischargeable by coinduction with coinvariant `1`. -/
theorem resource_dual_provable (cuts : List Closed) :
    Provable [(resource cuts).dual] := by
  change Provable [.nu (resourceBody cuts).dual]
  refine Provable.coinduction (Γ := []) (C := .one) Provable.one ?_
  rw [dual_resourceBody_instantiate]
  apply Provable.«with» (Γ := [.bot]) (botAtFront Provable.one)
  apply Provable.«with» (Γ := [.bot]) (botAtFront (cutAlternatives_dual_provable cuts))
  exact botAtFront (Provable.tensor (Γ := []) (Δ := []) Provable.one Provable.one)

/-- Any finitary proof of an augmented sequent yields one of the original sequent. -/
theorem remove_resource (cuts : List Closed) {Γ : List Closed}
    (h : Provable (Γ ++ [resource cuts])) : Provable Γ := by
  simpa using
    (Provable.cut (Γ := Γ) (Δ := []) (A := resource cuts) h (resource_dual_provable cuts))

/-- The same discharge lemma in the front-context convention of the tree rewrite. -/
theorem remove_resource_front (cuts : List Closed) {Γ : Sequent}
    (h : Provable (resource cuts :: Γ)) : Provable Γ :=
  remove_resource cuts (Provable.perm (List.perm_append_singleton _ _).symm h)

end CutReduction

end MuMALL
