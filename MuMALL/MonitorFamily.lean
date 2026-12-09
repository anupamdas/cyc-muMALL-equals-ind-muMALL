import MuMALL.Monitor

/-! A finite family of deterministic tests can be carried by a single
finite alphabet of states. A new group enters the component corresponding
to its own starting test, and a continuing group keeps that component. -/

namespace MuMALL.Monitor.DPA

universe u v w

variable {Letter : Type u}

def rebase (a : DPA Letter) (q : a.State) : DPA Letter :=
  { a with initial := q }

@[simp] theorem rebase_runFrom (a : DPA Letter) (q s : a.State)
    (w : Nat → Letter) (n : Nat) :
    (a.rebase q).runFrom s w n = a.runFrom s w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a.step ((a.rebase q).runFrom s w n) (w n) = a.step (a.runFrom s w n) (w n)
    rw [ih]

@[simp] theorem accepts_rebase_iff (a : DPA Letter) (q : a.State) (w : Nat → Letter) :
    (a.rebase q).Accepts w ↔ a.AcceptsFrom q w := by
  have h : (a.rebase q).priorities q w = a.priorities q w := by
    funext n
    change a.priority ((a.rebase q).runFrom q w n) = a.priority (a.runFrom q w n)
    rw [rebase_runFrom]
  change (∃ k, LeastRecurrent ((a.rebase q).priorities q w) k ∧ k % 2 = 0) ↔
    (∃ k, LeastRecurrent (a.priorities q w) k ∧ k % 2 = 0)
  rw [h]

variable (indices : FiniteStates.{v}) (tests : indices.State → DPA.{u,w} Letter)

def FamilyState := Σ i : indices.State, (tests i).State

def familyStates : List (FamilyState indices tests) :=
  indices.states.flatMap fun i => (tests i).states.map (fun s => ⟨i, s⟩)

theorem familyStates_exhaustive (s : FamilyState indices tests) :
    s ∈ familyStates indices tests := by
  rcases s with ⟨i, q⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, indices.exhaustive i, List.mem_map.mpr ⟨q, (tests i).exhaustive q, rfl⟩⟩

def family (initial : indices.State) : DPA.{u,max v w} Letter where
  State := FamilyState indices tests
  states := familyStates indices tests
  exhaustive := familyStates_exhaustive indices tests
  initial := ⟨initial, (tests initial).initial⟩
  step s a := ⟨s.1, (tests s.1).step s.2 a⟩
  priority s := (tests s.1).priority s.2

theorem family_runFrom (initial i : indices.State) (q : (tests i).State)
    (w : Nat → Letter) (n : Nat) :
    (family indices tests initial).runFrom ⟨i, q⟩ w n =
      ⟨i, (tests i).runFrom q w n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (family indices tests initial).step
      ((family indices tests initial).runFrom ⟨i, q⟩ w n) (w n) = _
    rw [ih]
    rfl

theorem family_acceptsFrom (initial i : indices.State) (q : (tests i).State)
    (w : Nat → Letter) :
    (family indices tests initial).AcceptsFrom ⟨i, q⟩ w ↔ (tests i).AcceptsFrom q w := by
  have h : (family indices tests initial).priorities ⟨i, q⟩ w = (tests i).priorities q w := by
    funext n
    unfold priorities
    rw [family_runFrom]
    rfl
  unfold AcceptsFrom
  rw [h]

theorem family_accepts (i : indices.State) (w : Nat → Letter) :
    (family indices tests i).Accepts w ↔ (tests i).Accepts w :=
  family_acceptsFrom indices tests i i (tests i).initial w

end MuMALL.Monitor.DPA
