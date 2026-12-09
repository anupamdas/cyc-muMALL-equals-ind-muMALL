import MuMALL.Profile

/-! Finitely many group names suffice in the concrete comparison. The
same name can be used again only after it has no continuing slots on the
chosen premise. Occurrence membership and continuation are distinct. -/

namespace MuMALL.TransferPartition

open Profile

def width (p : Presentation) : Nat :=
  (p.states.map (fun t => (p.label t).conclusion.length)).foldr max 0

private theorem le_foldr_max_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · simpa only [List.foldr_cons, he] using Nat.le_max_left x (xs.foldr max 0)
    · exact Nat.le_trans (ih ht) (Nat.le_max_right x (xs.foldr max 0))

theorem bound (p : Presentation) (t : p.State) :
    (p.label t).conclusion.length ≤ width p :=
  le_foldr_max_of_mem (List.mem_map.mpr ⟨t, p.exhaustive t, rfl⟩)

abbrev Colour (p : Presentation) := Fin (width p + 1)

/-- An ownership partition of the selected slots. A role is either old
or new uniformly on all its slots. Empty fibre modes are immaterial. -/
structure Partition (p : Presentation) where
  node : p.State
  owner : Fin (p.label node).conclusion.length → Option (Colour p)
  old : Colour p → Bool

def selected {p : Presentation} (s : Partition p) : Marked p :=
  ⟨s.node, fun j => (s.owner j).isSome⟩

def fibre {p : Presentation} (s : Partition p) (c : Colour p) : Marked p :=
  ⟨s.node, fun j => s.owner j == some c⟩

def ownerAt {p : Presentation} (s : Partition p) (j : Nat) : Option (Colour p) :=
  if hj : j < (p.label s.node).conclusion.length then s.owner ⟨j, hj⟩ else none

theorem markedAt_selected {p : Presentation} (s : Partition p) (j : Nat) :
    markedAt (selected s) j = (ownerAt s j).isSome := by
  by_cases hj : j < (p.label s.node).conclusion.length <;>
    simp [markedAt, selected, ownerAt, hj]

theorem markedAt_fibre {p : Presentation} (s : Partition p) (c : Colour p) (j : Nat) :
    markedAt (fibre s c) j = (ownerAt s j == some c) := by
  by_cases hj : j < (p.label s.node).conclusion.length <;>
    simp [markedAt, fibre, ownerAt, hj]

def start {p : Presentation} (s : Marked p) : Partition p :=
  ⟨s.node, (fun j => if s.marks j then some 0 else none), fun _ => false⟩

theorem start_selected {p : Presentation} (s : Marked p) :
    selected (start s) = s := by
  cases s with
  | mk n marks =>
    apply congrArg (Marked.mk n)
    funext j
    change (if marks j then some (0 : Colour p) else none).isSome = marks j
    cases marks j <;> rfl

def enlarge (B : Assignment) (a P : Closed) : Assignment :=
  fun f => if f = a then some P else B f

theorem suppressed_enlarge {Γ ps} (r : Rule Γ ps) (B : Assignment) (a P : Closed)
    (i : Nat) (h : suppressed r B i = true) :
    suppressed r (enlarge B a P) i = true := by
  cases hu : r.unfolded with
  | none => simp [suppressed, hu] at h
  | some f =>
    by_cases hf : f = a
    · simp [suppressed, hu, hf, enlarge] at h ⊢
      exact h.1
    · simpa [suppressed, hu, hf, enlarge] using h

/-- A surviving marked slot carries its previous colour and a flag recording
whether this edge transfers it to a freshly started group. -/
def tagged {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port j : Nat) : Option (Colour p × Bool) :=
  let r := (p.label s.node).rule
  (r.parent port j).bind (fun i =>
    if suppressed r B i then none
    else (ownerAt s i).map (fun c => (c, !s.old c && suppressed r (enlarge B a P) i)))

def inherited {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port j : Nat) : Option (Colour p) :=
  (tagged B a P s port j).bind (fun (c, birth) => if birth then none else some c)

def bornSlot {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port j : Nat) : Bool :=
  (tagged B a P s port j).any Prod.snd

private theorem cover_length {α : Type} [DecidableEq α] {source target : List α}
    (nodup : source.Nodup) (subset : ∀ x ∈ source, x ∈ target) :
    source.length ≤ target.length := by
  induction source generalizing target with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp nodup
    have ha := subset a (by simp)
    have hh : ∀ x ∈ xs, x ∈ target.erase a := by
      intro x hx
      have hna : x ≠ a := fun he => hf (he ▸ hx)
      exact (List.mem_erase_of_ne hna).mpr (subset x (by simp [hx]))
    have hb := ih ht hh
    rw [List.length_erase_of_mem ha] at hb
    have hnonzero : 0 < target.length := by
      obtain ⟨j, _⟩ := List.mem_iff_get.mp ha
      exact Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    simp only [List.length_cons]
    omega

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  simpa using List.getElem_mem h

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  have ht := congrArg Fin.val he
  simpa using (show False by simp at ht; omega)

theorem fresh_available {p : Presentation} (t : p.State)
    (inherited : Fin (p.label t).conclusion.length → Option (Colour p)) :
    ∃ c : Colour p, ∀ j, inherited j ≠ some c := by
  classical
  apply Classical.byContradiction
  intro h
  let used := (List.finRange ((p.label t).conclusion.length)).map inherited
  let colours := (List.finRange (width p + 1)).map (some : Colour p → Option (Colour p))
  have hnd : colours.Nodup := (finRange_nodup _).map _ (fun a b hn he => hn (Option.some.inj he))
  have hsub : ∀ x ∈ colours, x ∈ used := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    have hex : ∃ j, inherited j = some c := by
      apply Classical.byContradiction
      intro hnone
      exact h ⟨c, fun j hj => hnone ⟨j, hj⟩⟩
    obtain ⟨j, hj⟩ := hex
    exact List.mem_map.mpr ⟨j, mem_finRange j, hj⟩
  have hle := cover_length hnd hsub
  have hb := bound p t
  simp [colours, used] at hle
  omega

noncomputable def fresh {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (port : Nat) (t : p.State) : Colour p :=
  Classical.choose (fresh_available t (fun j => inherited B a P s port j.val))

theorem fresh_not_inherited {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (port : Nat) (t : p.State)
    (j : Fin (p.label t).conclusion.length) :
    inherited B a P s port j.val ≠ some (fresh B a P s port t) :=
  Classical.choose_spec (fresh_available t (fun j => inherited B a P s port j.val)) j

/-- Retain the numbers of continuing owners and reserve a disjoint number
for the newborn. A previously dead role can reuse that number. -/
noncomputable def advance {p : Presentation} (B : Assignment) (a P : Closed) (g : Bool)
    (s : Partition p) (port : Nat) (t : p.State) : Partition p :=
  let c₀ := fresh B a P s port t
  ⟨t, (fun j => (tagged B a P s port j.val).map (fun (c, birth) => if birth then c₀ else c)),
    fun c => if c = c₀ then g else s.old c⟩

theorem advance_selected {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State) :
    selected (advance B a P g s port t) = transport B (selected s) port t := by
  apply congrArg (Marked.mk t)
  funext j
  change ((tagged B a P s port j.val).map _).isSome =
    match (p.label s.node).rule.parent port j.val with
    | none => false
    | some i => markedAt (selected s) i && !(suppressed (p.label s.node).rule B i)
  unfold tagged
  cases he : (p.label s.node).rule.parent port j.val with
  | none => simp [he]
  | some i =>
    cases hs : suppressed (p.label s.node).rule B i <;>
      cases ho : ownerAt s i <;> simp [he, markedAt_selected, hs, ho]

theorem advance_birth {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Fin (p.label t).conclusion.length) (h : bornSlot B a P s port j.val = true) :
    (advance B a P g s port t).owner j = some (fresh B a P s port t) := by
  cases he : tagged B a P s port j.val with
  | none => simp [bornSlot, he] at h
  | some cb =>
    rcases cb with ⟨c, flag⟩
    have ht : flag = true := by simpa [bornSlot, he] using h
    simp [advance, he, ht]

theorem advance_continue {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Fin (p.label t).conclusion.length) {c : Colour p}
    (h : inherited B a P s port j.val = some c) :
    (advance B a P g s port t).owner j = some c ∧
    (advance B a P g s port t).old c = s.old c := by
  have hne : c ≠ fresh B a P s port t := by
    intro he
    exact fresh_not_inherited B a P s port t j (he ▸ h)
  cases he : tagged B a P s port j.val with
  | none => simp [inherited, he] at h
  | some cb =>
    rcases cb with ⟨w, flag⟩
    cases flag <;> simp_all [advance, inherited, he]

theorem advance_birth_mode {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State) :
    (advance B a P g s port t).old (fresh B a P s port t) = g := by
  simp [advance]

theorem tagged_some_iff {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port j : Nat) (c : Colour p) (birth : Bool) :
    tagged B a P s port j = some (c, birth) ↔
      ∃ i, (p.label s.node).rule.parent port j = some i ∧ ownerAt s i = some c ∧
        suppressed (p.label s.node).rule B i = false ∧
        (!s.old c && suppressed (p.label s.node).rule (enlarge B a P) i) = birth := by
  unfold tagged
  cases he : (p.label s.node).rule.parent port j with
  | none => simp [he]
  | some i =>
    cases hb : suppressed (p.label s.node).rule B i <;>
      cases hc : ownerAt s i <;> simp_all <;>
      intro h <;> subst_vars <;> simp_all

theorem bornSlot_iff {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (port j : Nat) :
    bornSlot B a P s port j = true ↔
      ∃ i c, (p.label s.node).rule.parent port j = some i ∧
        ownerAt s i = some c ∧ suppressed (p.label s.node).rule B i = false ∧
        s.old c = false ∧ (p.label s.node).rule.principal = some i ∧
        (p.label s.node).rule.unfolded = some a := by
  have htag : bornSlot B a P s port j = true ↔ ∃ c, tagged B a P s port j = some (c, true) := by
    cases he : tagged B a P s port j with
    | none => simp [bornSlot, he]
    | some cb =>
      rcases cb with ⟨c, f⟩
      cases f <;> simp [bornSlot, he]
  rw [htag]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨i, hp, ho, hB, hflag⟩ := (tagged_some_iff B a P s port j c true).mp h
    have hf := Bool.and_eq_true_iff.mp hflag
    have hn := hf.2
    let r := (p.label s.node).rule
    have hdata : r.principal = some i ∧ r.unfolded = some a := by
      cases hu : r.unfolded with
      | none => simp [suppressed, r, hu] at hn
      | some b =>
        by_cases he : b = a
        · subst b
          exact ⟨by simpa [suppressed, r, hu, enlarge] using hn, rfl⟩
        · have hsame : suppressed r (enlarge B a P) i = suppressed r B i := by
            simp [suppressed, hu, enlarge, he]
          have hh : suppressed r B i = true := hsame ▸ hn
          exact Bool.noConfusion (hh.symm.trans hB)
    exact ⟨i, c, hp, ho, hB, by simpa using hf.1, hdata.1, hdata.2⟩
  · rintro ⟨i, c, hp, ho, hB, hmode, hmain, hun⟩
    refine ⟨c, (tagged_some_iff B a P s port j c true).mpr ⟨i, hp, ho, hB, ?_⟩⟩
    simp [hmode, suppressed, hmain, hun, enlarge]

private theorem parent_unfolding_injective {Γ ps} (r : Rule Γ ps)
    {a : Closed} (hu : r.unfolded = some a) {k i j₁ j₂ : Nat}
    (h₁ : r.parent k j₁ = some i) (h₂ : r.parent k j₂ = some i) : j₁ = j₂ := by
  cases r <;> simp only [Rule.unfolded, reduceCtorEq] at hu
  all_goals
    simp only [Rule.parent, Rule.unarySlot] at h₁ h₂
    split at h₁
    · split at h₂
      · simp_all
      · contradiction
    · contradiction

theorem bornSlot_unique {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (port : Nat) {j₁ j₂ : Nat}
    (h₁ : bornSlot B a P s port j₁ = true)
    (h₂ : bornSlot B a P s port j₂ = true) : j₁ = j₂ := by
  obtain ⟨i₁, _, hp₁, _, _, _, hmain₁, hun₁⟩ := (bornSlot_iff B a P s port j₁).mp h₁
  obtain ⟨i₂, _, hp₂, _, _, _, hmain₂, _⟩ := (bornSlot_iff B a P s port j₂).mp h₂
  have he := Option.some.inj (hmain₁.symm.trans hmain₂)
  exact parent_unfolding_injective _ hun₁ hp₁ (he.symm ▸ hp₂)

def roleAssignment {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (c : Colour p) : Assignment :=
  if s.old c then B else enlarge B a P

/-- The inherited occurrences of a group are exactly the premise
occurrences obtained by its own blocked transport. -/
theorem inherited_iff_transport {p : Presentation} (B : Assignment) (a P : Closed)
    (s : Partition p) (port : Nat) (t : p.State)
    (j : Fin (p.label t).conclusion.length) (c : Colour p) :
    inherited B a P s port j.val = some c ↔
      (transport (roleAssignment B a P s c) (fibre s c) port t).marks j = true := by
  let r := (p.label s.node).rule
  change _ ↔ (match r.parent port j.val with
    | none => false
    | some i => markedAt (fibre s c) i && !(suppressed r (roleAssignment B a P s c) i)) = true
  cases he : r.parent port j.val with
  | none => simp [inherited, tagged, r, he]
  | some i =>
    have hm := markedAt_fibre s c i
    have hmono (hb : suppressed r B i = true) : suppressed r (enlarge B a P) i = true :=
      suppressed_enlarge r B a P i hb
    change _ ↔ (markedAt (fibre s c) i && !(suppressed r (roleAssignment B a P s c) i)) = true
    rw [hm]
    cases hc : ownerAt s i with
    | none => simp [inherited, tagged, r, he, hc]
    | some d =>
      by_cases hdc : d = c
      · subst d
        cases hmode : s.old c <;>
          cases hB : suppressed r B i <;>
          cases hA : suppressed r (enlarge B a P) i <;>
          simp [inherited, tagged, r, he, hc, roleAssignment, hmode, hB, hA] <;>
          exact Bool.noConfusion ((hmono hB).symm.trans hA)
      · cases hB : suppressed r B i <;>
          cases hA : suppressed r (enlarge B a P) i <;>
          cases hm : s.old d <;>
          simp [inherited, tagged, r, he, hc, roleAssignment, hdc, hB, hA, hm]

theorem advance_fibre_of_nonfresh {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State) (c : Colour p)
    (h : c ≠ fresh B a P s port t) :
    fibre (advance B a P g s port t) c = transport (roleAssignment B a P s c) (fibre s c) port t := by
  apply congrArg (Marked.mk t)
  funext j
  have he := inherited_iff_transport B a P s port t j c
  change ((advance B a P g s port t).owner j == some c) = _
  have eqTrue : ((advance B a P g s port t).owner j == some c) = true ↔
      inherited B a P s port j.val = some c := by
    cases ht : tagged B a P s port j.val with
    | none => simp [advance, inherited, ht]
    | some cb =>
      rcases cb with ⟨c', flag⟩
      cases flag <;> simp [advance, inherited, ht, h, Ne.symm h]
  exact Bool.eq_iff_iff.mpr (eqTrue.trans he)

/-- When the fresh role has any slot, that group is the reconstructed
singleton body slot. -/
theorem advance_fresh_fibre {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Fin (p.label t).conclusion.length)
    (h : bornSlot B a P s port j.val = true) :
    fibre (advance B a P g s port t) (fresh B a P s port t) =
      ⟨t, fun i => i == j⟩ := by
  apply congrArg (Marked.mk t)
  funext i
  change ((advance B a P g s port t).owner i == some (fresh B a P s port t)) = (i == j)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro ha
    cases ht : tagged B a P s port i.val with
    | none => simp [advance, ht] at ha
    | some cb =>
      rcases cb with ⟨c, flag⟩
      cases flag
      · have hEq : c = fresh B a P s port t := by simpa [advance, ht] using ha
        have hcontra := fresh_not_inherited B a P s port t i
        simp [inherited, ht, hEq] at hcontra
      · apply Fin.ext
        apply bornSlot_unique B a P s port _ h
        simp [bornSlot, ht]
  · intro he
    subst i
    exact advance_birth B a P g s port t j h


/-- All independently labelled vectors over a finite catalogue. -/
def vectors {α : Type} (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => xs.flatMap (fun x => (vectors xs n).map
      (fun f i => Fin.cases (motive := fun _ => α) x f i))

theorem mem_vectors {α : Type} (xs : List α) (hex : ∀ x, x ∈ xs)
    {n : Nat} (f : Fin n → α) : f ∈ vectors xs n := by
  induction n with
  | zero =>
    have h : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [vectors, h]
  | succ n ih =>
    let tail : Fin n → α := fun i => f i.succ
    have he : Fin.cases (motive := fun _ => α) (f 0) tail = f := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail]
    exact List.mem_flatMap.mpr ⟨f 0, hex _, List.mem_map.mpr ⟨tail, ih tail, he⟩⟩

def colourChoices (p : Presentation) : List (Option (Colour p)) :=
  none :: (List.finRange (width p + 1)).map some

theorem mem_colourChoices (p : Presentation) (c : Option (Colour p)) :
    c ∈ colourChoices p := by
  cases c
  · simp [colourChoices]
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem_finRange _, rfl⟩)

def catalogue (p : Presentation) : List (Partition p) :=
  p.states.flatMap (fun node =>
    (vectors (colourChoices p) (p.label node).conclusion.length).flatMap (fun owner =>
      (boolVectors (width p + 1)).map (Partition.mk node owner)))

theorem mem_catalogue {p : Presentation} (s : Partition p) : s ∈ catalogue p :=
  List.mem_flatMap.mpr ⟨s.node, p.exhaustive _,
    List.mem_flatMap.mpr ⟨s.owner, mem_vectors _ (mem_colourChoices p) s.owner,
      List.mem_map.mpr ⟨s.old, mem_boolVectors s.old, by cases s; rfl⟩⟩⟩

/-- Continuation requires a retained occurrence on this edge. This may
fail even if the same numerical name is used in the premise. -/
def Continues {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port : Nat) (t : p.State) (c : Colour p) : Prop :=
  ∃ j : Fin (p.label t).conclusion.length, inherited B a P s port j.val = some c

def Born {p : Presentation} (B : Assignment) (a P : Closed) (s : Partition p)
    (port : Nat) (t : p.State) (c : Colour p) : Prop :=
  c = fresh B a P s port t ∧
    ∃ j : Fin (p.label t).conclusion.length, bornSlot B a P s port j.val = true

theorem continues_not_fresh {p : Presentation} {B : Assignment} {a P : Closed}
    {s : Partition p} {port : Nat} {t : p.State} {c : Colour p}
    (h : Continues B a P s port t c) : c ≠ fresh B a P s port t := by
  rintro rfl
  obtain ⟨j, hj⟩ := h
  exact fresh_not_inherited B a P s port t j hj

theorem continues_not_born {p : Presentation} {B : Assignment} {a P : Closed}
    {s : Partition p} {port : Nat} {t : p.State} {c : Colour p}
    (h : Continues B a P s port t c) : ¬ Born B a P s port t c :=
  fun hb => continues_not_fresh h hb.1

theorem ownerAt_of_index {p : Presentation} (s : Partition p)
    (i : Fin (p.label s.node).conclusion.length) : ownerAt s i.val = s.owner i := by
  simp [ownerAt, i.isLt]

theorem ownerAt_advance_continue {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Nat) (hj : j < (p.label t).conclusion.length) {c : Colour p}
    (h : inherited B a P s port j = some c) :
    ownerAt (advance B a P g s port t) j = some c ∧
      (advance B a P g s port t).old c = s.old c ∧ Continues B a P s port t c := by
  have hw := advance_continue B a P g s port t ⟨j, hj⟩ h
  exact ⟨(ownerAt_of_index (advance B a P g s port t) ⟨j, hj⟩).trans hw.1, hw.2,
    ⟨⟨j, hj⟩, h⟩⟩

theorem ownerAt_advance_birth {p : Presentation} (B : Assignment) (a P : Closed)
    (g : Bool) (s : Partition p) (port : Nat) (t : p.State)
    (j : Nat) (hj : j < (p.label t).conclusion.length)
    (h : bornSlot B a P s port j = true) :
    ownerAt (advance B a P g s port t) j = some (fresh B a P s port t) ∧
      (advance B a P g s port t).old (fresh B a P s port t) = g ∧
      Born B a P s port t (fresh B a P s port t) := by
  have hw := advance_birth B a P g s port t ⟨j, hj⟩ h
  exact ⟨(ownerAt_of_index (advance B a P g s port t) ⟨j, hj⟩).trans hw,
    advance_birth_mode B a P g s port t, rfl, ⟨⟨j, hj⟩, h⟩⟩

end MuMALL.TransferPartition
