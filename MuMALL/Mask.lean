import MuMALL.Inductive

/-! A mask tests the original formula, returning matching assignments opaquely. -/

namespace MuMALL
namespace Formula

/-- A partial renaming retains the indices on which it is defined. -/
def liftPartial (ρ : Fin n → Option (Fin m)) : Fin (n + 1) → Option (Fin (m + 1)) :=
  Fin.cases (some 0) (fun i => (ρ i).map Fin.succ)

@[simp] theorem liftPartial_zero (ρ : Fin n → Option (Fin m)) : liftPartial ρ 0 = some 0 := by
  simp [liftPartial]

@[simp] theorem liftPartial_succ (ρ : Fin n → Option (Fin m)) (i : Fin n) :
    liftPartial ρ i.succ = (ρ i).map Fin.succ := by
  simp [liftPartial]

/-- A partial renaming fails when an undefined free index is used. -/
def tryRename (ρ : Fin n → Option (Fin m)) : Formula n → Option (Formula m)
  | .zero => some .zero
  | .top => some .top
  | .bot => some .bot
  | .one => some .one
  | .atom a p => some (.atom a p)
  | .var i => (ρ i).map Formula.var
  | .par A B => (tryRename ρ A).bind fun a => (tryRename ρ B).map (Formula.par a)
  | .tensor A B => (tryRename ρ A).bind fun a => (tryRename ρ B).map (Formula.tensor a)
  | .plus A B => (tryRename ρ A).bind fun a => (tryRename ρ B).map (Formula.plus a)
  | .«with» A B => (tryRename ρ A).bind fun a => (tryRename ρ B).map (Formula.«with» a)
  | .mu A => (tryRename (liftPartial ρ) A).map Formula.mu
  | .nu A => (tryRename (liftPartial ρ) A).map Formula.nu

@[simp] theorem liftPartial_comp_liftRename (σ : Fin m → Option (Fin k)) (ρ : Fin n → Fin m) :
    liftPartial σ ∘ liftRename ρ = liftPartial (σ ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_apply]

@[simp] theorem tryRename_rename (σ : Fin m → Option (Fin k)) (ρ : Fin n → Fin m) (A : Formula n) :
    tryRename σ (rename ρ A) = tryRename (σ ∘ ρ) A := by
  induction A generalizing m k <;> simp [tryRename, rename, *, Function.comp_apply]

@[simp] theorem liftPartial_some (ρ : Fin n → Fin m) :
    liftPartial (some ∘ ρ) = some ∘ liftRename ρ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_apply]

@[simp] theorem tryRename_total (ρ : Fin n → Fin m) (A : Formula n) :
    tryRename (some ∘ ρ) A = some (rename ρ A) := by
  induction A generalizing m <;> simp [tryRename, rename, *, Function.comp_apply]

@[simp] theorem tryRename_widen (ρ : Fin n → Option (Fin m)) (A : Closed) :
    tryRename ρ (A.widen : Formula n) = some (A.widen : Formula m) := by
  simp only [widen, tryRename_rename]
  have h : ρ ∘ Fin.elim0 = some ∘ (Fin.elim0 : Fin 0 → Fin m) := by
    funext i
    exact Fin.elim0 i
  rw [h, tryRename_total]

@[simp] theorem liftPartial_comp_bind (σ : Fin n → Option (Fin m)) (τ : Fin m → Option (Fin k)) :
    (fun i => (liftPartial σ i).bind (liftPartial τ)) =
      liftPartial (fun i => (σ i).bind τ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · cases h : σ j <;> simp [h]

theorem tryRename_bind (A : Formula n) (σ : Fin n → Option (Fin m)) (τ : Fin m → Option (Fin k)) :
    (tryRename σ A).bind (tryRename τ) = tryRename (fun i => (σ i).bind τ) A := by
  induction A generalizing m k with
  | zero | top | bot | one | atom => rfl
  | var i => cases h : σ i <;> simp [tryRename, h]
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    simp only [tryRename, ← hu σ τ, ← hv σ τ]
    cases h₁ : tryRename σ u <;> cases h₂ : tryRename σ v <;> simp [h₁, h₂, tryRename]
  | mu A ih | nu A ih =>
    simp only [tryRename, ← liftPartial_comp_bind, ← ih (liftPartial σ) (liftPartial τ)]
    cases h : tryRename (liftPartial σ) A <;> simp [h, tryRename]

theorem rename_of_tryRename (ρ : Fin n → Option (Fin m)) (A : Formula n) (B : Formula m)
    (h : tryRename ρ A = some B) (t : Fin n → Fin m) (ht : ∀ i j, ρ i = some j → t i = j) :
    rename t A = B := by
  induction A generalizing m with
  | zero | top | bot | one | atom => simpa [tryRename, rename] using h
  | var i =>
    cases hi : ρ i with
    | none => simp [tryRename, hi] at h
    | some j => simpa [tryRename, hi, rename, ht i j hi] using h
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    cases h₁ : tryRename ρ u <;> cases h₂ : tryRename ρ v <;> simp [tryRename, h₁, h₂] at h
    subst B
    simp [rename, hu _ _ h₁ t ht, hv _ _ h₂ t ht]
  | mu A ih | nu A ih =>
    cases hA : tryRename (liftPartial ρ) A with
    | none => simp [tryRename, hA] at h
    | some P =>
      simp [tryRename, hA] at h
      subst B
      have ht' : ∀ i j, liftPartial ρ i = some j → liftRename t i = j := by
        intro i
        refine Fin.cases ?_ (fun z => ?_) i
        · simp
        · cases hz : ρ z <;> simp [hz, ht z]
      simp [rename, ih _ _ hA _ ht']

/-- A renamed formula can be closed only if the original was that same closed formula. -/
theorem tryRename_reflect_closed {ρ : Fin n → Option (Fin m)} {A : Formula n} {b : Closed}
    (h : tryRename ρ A = some (b.widen : Formula m)) : A = (b.widen : Formula n) := by
  have hClose : tryRename (fun _ : Fin n => (none : Option (Fin 0))) A = some b := by
    have k := tryRename_bind A ρ (fun _ : Fin m => (none : Option (Fin 0)))
    rw [h] at k
    have hn : (fun i => (ρ i).bind (fun _ : Fin m => (none : Option (Fin 0)))) = fun _ => none := by
      funext i
      cases ρ i <;> rfl
    rw [hn] at k
    simpa using k.symm
  have closeRestore := tryRename_bind A (fun _ : Fin n => (none : Option (Fin 0)))
    (some ∘ (Fin.elim0 : Fin 0 → Fin n))
  rw [hClose] at closeRestore
  simp only [Option.some_bind, tryRename_total] at closeRestore
  have hrestore : tryRename (fun _ : Fin n => (none : Option (Fin n))) A =
      some (b.widen : Formula n) := closeRestore.symm
  simpa using rename_of_tryRename _ _ _ hrestore id (by simp)

/-- Filling each undefined index with a closed formula. -/
def plugAssignment (ρ : Fin n → Option (Fin m)) (C : Closed) (i : Fin n) : Formula m :=
  match ρ i with
  | some j => .var j
  | none => C.widen

def plug (ρ : Fin n → Option (Fin m)) (C : Closed) (A : Formula n) : Formula m :=
  subst (plugAssignment ρ C) A

@[simp] theorem rename_closed (ρ : Fin n → Fin m) (A : Closed) :
    rename ρ (A.widen : Formula n) = (A.widen : Formula m) := by
  simp only [widen, rename_rename]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp] theorem liftSubst_plugAssignment (ρ : Fin n → Option (Fin m)) (C : Closed) :
    liftSubst (plugAssignment ρ C) = plugAssignment (liftPartial ρ) C := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [plugAssignment]
  · cases h : ρ j <;> simp [h, plugAssignment, rename]

@[simp] theorem plug_widen (ρ : Fin n → Option (Fin m)) (C A : Closed) :
    plug ρ C (A.widen : Formula n) = (A.widen : Formula m) := by
  simp [plug]

theorem plug_eq_of_tryRename {ρ : Fin n → Option (Fin m)} (C : Closed)
    {A : Formula n} {D : Formula m} (h : tryRename ρ A = some D) : plug ρ C A = D := by
  induction A generalizing m with
  | zero | top | bot | one | atom => simpa [tryRename, plug, subst] using h
  | var i => cases hi : ρ i <;> simpa [tryRename, plug, subst, plugAssignment, hi] using h
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    cases h₁ : tryRename ρ u <;> cases h₂ : tryRename ρ v <;> simp [tryRename, h₁, h₂] at h
    subst D
    have H₁ := hu h₁
    have H₂ := hv h₂
    simp [plug, subst] at H₁ H₂ ⊢
    exact ⟨H₁, H₂⟩
  | mu A ih | nu A ih =>
    cases hA : tryRename (liftPartial ρ) A <;> simp [tryRename, hA] at h
    subst D
    have H := ih hA
    simpa [plug, subst] using H

@[simp] theorem size_widen (A : Closed) : (A.widen : Formula n).size = A.size := by
  simp [widen]

theorem size_eq_of_tryRename {ρ : Fin n → Option (Fin m)} {A : Formula n} {D : Formula m}
    (h : tryRename ρ A = some D) : D.size = A.size := by
  induction A generalizing m with
  | zero | top | bot | one | atom =>
    simp [tryRename] at h
    subst D
    rfl
  | var i =>
    cases hi : ρ i <;> simp [tryRename, hi] at h
    subst D
    rfl
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    cases h₁ : tryRename ρ u <;> cases h₂ : tryRename ρ v <;> simp [tryRename, h₁, h₂] at h
    subst D
    simp [size, hu h₁, hv h₂]
  | mu A ih | nu A ih =>
    cases hA : tryRename (liftPartial ρ) A <;> simp [tryRename, hA] at h
    subst D
    simp [size, ih hA]

theorem match_closed_of_tryRename {ρ : Fin n → Option (Fin m)} {A : Formula n} {D : Formula m}
    (h : tryRename ρ A = some D) (b : Closed) :
    A = (b.widen : Formula n) ↔ D = (b.widen : Formula m) := by
  constructor
  · intro hA
    subst A
    simpa using h.symm
  · intro hD
    rw [hD] at h
    exact tryRename_reflect_closed h


/-- Distinguishes a variable from a formula with a fixed root constructor. -/
def isVar : Formula n → Bool
  | .var _ => true
  | _ => false

@[simp] theorem plug_mu (ρ : Fin n → Option (Fin m)) (C : Closed) (A : Formula (n + 1)) :
    plug ρ C (.mu A) = .mu (plug (liftPartial ρ) C A) := by
  simp [plug, subst]

@[simp] theorem plug_nu (ρ : Fin n → Option (Fin m)) (C : Closed) (A : Formula (n + 1)) :
    plug ρ C (.nu A) = .nu (plug (liftPartial ρ) C A) := by
  simp [plug, subst]

theorem plug_size_of_failure {ρ : Fin n → Option (Fin m)} (C : Closed) (A : Formula n)
    (h : tryRename ρ A = none) :
    C.size ≤ (plug ρ C A).size ∧ (A.isVar = false → C.size < (plug ρ C A).size) := by
  induction A generalizing m with
  | zero | top | bot | one | atom => simp [tryRename] at h
  | var i =>
    cases hi : ρ i <;> simp [tryRename, hi] at h
    simp [plug, subst, plugAssignment, isVar, hi]
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    cases h₁ : tryRename ρ u with
    | none =>
      have l := (hu h₁).1
      simp [plug, subst] at l
      simp [plug, subst, size, isVar]
      omega
    | some u' =>
      cases h₂ : tryRename ρ v <;> simp [tryRename, h₁, h₂] at h
      have l := (hv h₂).1
      simp [plug, subst] at l
      simp [plug, subst, size, isVar]
      omega
  | mu A ih | nu A ih =>
    cases hA : tryRename (liftPartial ρ) A <;> simp [tryRename, hA] at h
    have l := (ih hA).1
    simp [size, isVar]
    omega

/-- A finite list of closed syntax keys paired with opaque closed replacements. -/
abbrev Mask := List (Closed × Closed)

def maskHit : Mask → Formula n → Option Closed
  | [], _ => none
  | (key, val) :: tail, A => if A = (key.widen : Formula n) then some val else maskHit tail A

private def maskRes (B : Mask) (A : Formula n) (fallback : Unit → Formula n) : Formula n :=
  match maskHit B A with
  | some P => P.widen
  | none => fallback ()

/-- Replace an exact closed key before visiting any of its children. -/
def mask (B : Mask) : Formula n → Formula n
  | .par U V => maskRes B (.par U V) fun _ => .par (mask B U) (mask B V)
  | .tensor U V => maskRes B (.tensor U V) fun _ => .tensor (mask B U) (mask B V)
  | .plus U V => maskRes B (.plus U V) fun _ => .plus (mask B U) (mask B V)
  | .«with» U V => maskRes B (.«with» U V) fun _ => .«with» (mask B U) (mask B V)
  | .mu U => maskRes B (.mu U) fun _ => .mu (mask B U)
  | .nu U => maskRes B (.nu U) fun _ => .nu (mask B U)
  | .zero => maskRes B .zero fun _ => .zero
  | .one => maskRes B .one fun _ => .one
  | .top => maskRes B .top fun _ => .top
  | .bot => maskRes B .bot fun _ => .bot
  | .atom a p => maskRes B (.atom a p) fun _ => .atom a p
  | .var i => maskRes B (.var i) fun _ => .var i

private def mapChildren (f : (k : Nat) → Formula k → Formula k) : Formula n → Formula n
  | .par U V => .par (f _ U) (f _ V)
  | .tensor U V => .tensor (f _ U) (f _ V)
  | .plus U V => .plus (f _ U) (f _ V)
  | .«with» U V => .«with» (f _ U) (f _ V)
  | .mu U => .mu (f _ U)
  | .nu U => .nu (f _ U)
  | .zero => .zero
  | .one => .one
  | .top => .top
  | .bot => .bot
  | .atom a p => .atom a p
  | .var i => .var i

private theorem mask_unfold (B : Mask) (A : Formula n) : mask B A =
    match maskHit B A with
    | some P => P.widen
    | none => mapChildren (fun _ => mask B) A := by
  cases A <;> simp [mask, maskRes, mapChildren]

theorem maskHit_none {B : Mask} {A : Formula n}
    (h : ∀ p ∈ B, A ≠ (p.1.widen : Formula n)) : maskHit B A = none := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    cases p with
    | mk k v =>
      rw [maskHit, if_neg (h (k,v) (by simp))]
      exact ih (fun p hp => h _ (by simp [hp]))

theorem maskHit_large {B : Mask} {A : Formula n}
    (h : ∀ p ∈ B, p.1.size < A.size) : maskHit B A = none := by
  apply maskHit_none
  intro p hp hEq
  have := h p hp
  simp [hEq] at this

@[simp] theorem maskHit_var (B : Mask) (i : Fin n) : maskHit B (.var i) = none := by
  apply maskHit_none
  intro p _ h
  have h' := tryRename_widen (fun _ : Fin n => (none : Option (Fin 0))) p.1
  simp [← h, tryRename] at h'

theorem maskHit_eq_of_tryRename {ρ : Fin n → Option (Fin m)} {A : Formula n} {D : Formula m}
    (B : Mask) (h : tryRename ρ A = some D) : maskHit B A = maskHit B D := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    cases p with
    | mk k v => simp [maskHit, match_closed_of_tryRename h k, ih]

/-- Outside a replaced variable itself, a substitution at a smaller body position
    preserves which old mask is selected at the root. -/
theorem maskHit_plug_nonVar (B : Mask) (a P : Closed) (hB : ∀ p ∈ B, p.1.size ≤ a.size)
    (ρ : Fin n → Option (Fin m)) (A : Formula n) (hA : A.size < a.size)
    (hVar : A.isVar = false) : maskHit ((a,P)::B) (plug ρ a A) = maskHit B A := by
  cases h : tryRename ρ A with
  | none =>
    have hBig := (plug_size_of_failure a A h).2 hVar
    rw [maskHit_large (by
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hBig
      · exact Nat.lt_of_le_of_lt (hB p hp) hBig)]
    symm
    apply maskHit_none
    intro p _ hEq
    simp [hEq] at h
  | some D =>
    rw [plug_eq_of_tryRename a h, maskHit]
    have hs := size_eq_of_tryRename h
    have hNot : D ≠ (a.widen : Formula m) := by
      intro e
      simp [e] at hs
      omega
    rw [if_neg hNot]
    exact (maskHit_eq_of_tryRename B h).symm

/-- Plugging a new key into a smaller body commutes with masking, provided that
    the right hand side plugs the new opaque value. -/
theorem mask_plug (B : Mask) (a P : Closed) (hB : ∀ p ∈ B, p.1.size ≤ a.size)
    (ρ : Fin n → Option (Fin m)) (A : Formula n) (hA : A.size < a.size) :
    mask ((a,P)::B) (plug ρ a A) = plug ρ P (mask B A) := by
  induction A generalizing m with
  | var i =>
    rw [mask_unfold B, maskHit_var]
    cases hi : ρ i with
    | none =>
      simp only [plug, subst, plugAssignment, hi, mapChildren]
      rw [mask_unfold, maskHit, if_pos rfl]
    | some j =>
      simp only [plug, subst, plugAssignment, hi, mapChildren]
      rw [mask_unfold, maskHit_var]
      rfl
  | zero | top | bot | one | atom =>
    rw [mask_unfold ((a,P)::B), mask_unfold B, maskHit_plug_nonVar B a P hB ρ _ hA rfl]
    split <;> simp [plug, subst, mapChildren]
  | par u v hu hv | tensor u v hu hv | plus u v hu hv | «with» u v hu hv =>
    rw [mask_unfold ((a,P)::B), mask_unfold B, maskHit_plug_nonVar B a P hB ρ _ hA rfl]
    split
    · simp
    · have hu' := hu ρ (by simp [size] at hA; omega)
      have hv' := hv ρ (by simp [size] at hA; omega)
      simp [plug, subst, mapChildren] at hu' hv' ⊢
      exact ⟨hu', hv'⟩
  | mu U ih | nu U ih =>
    rw [mask_unfold ((a,P)::B), mask_unfold B, maskHit_plug_nonVar B a P hB ρ _ hA rfl]
    split
    · simp
    · have ih' := ih (liftPartial ρ) (by simp [size] at hA; omega)
      simpa [plug, subst, mapChildren] using ih'

theorem instantiate_eq_plug (A : Formula 1) (P : Closed) :
    A.instantiate P = plug (fun _ : Fin 1 => (none : Option (Fin 0))) P A := by
  unfold instantiate plug
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simp [plugAssignment]

/-- First identity in (2) of the manuscript. The old keys have size at most
    the size of the newly blocked closed formula. -/
theorem mask_instantiate (B : Mask) (a P : Closed) (A : Formula 1)
    (hB : ∀ p ∈ B, p.1.size ≤ a.size) (hA : A.size < a.size) :
    mask ((a,P)::B) (A.instantiate a) = (mask B A).instantiate P := by
  simpa only [instantiate_eq_plug] using
    mask_plug B a P hB (fun _ => (none : Option (Fin 0))) A hA


private theorem mask_rename_step (B : Mask) (ρ : Fin n → Fin m) (A : Formula n)
    (h : mapChildren (fun _ => mask B) (rename ρ A) =
         rename ρ (mapChildren (fun _ => mask B) A)) :
    mask B (rename ρ A) = rename ρ (mask B A) := by
  rw [mask_unfold B (rename ρ A), mask_unfold B A,
    ← maskHit_eq_of_tryRename B (tryRename_total ρ A)]
  split
  · simp
  · exact h

theorem mask_rename (B : Mask) (ρ : Fin n → Fin m) (A : Formula n) :
    mask B (rename ρ A) = rename ρ (mask B A) := by
  induction A generalizing m <;> apply mask_rename_step <;> simp [rename, mapChildren, *]

@[simp] theorem mask_widen (B : Mask) (A : Closed) :
    mask B (A.widen : Formula n) = ((mask B A).widen : Formula n) := by
  simp [widen, mask_rename]

private theorem mask_restore_step (B : Mask) (a : Closed) (A : Formula n)
    (h : mapChildren (fun _ => mask ((a, mask B a)::B)) A =
         mapChildren (fun _ => mask B) A) :
    mask ((a, mask B a)::B) A = mask B A := by
  by_cases hEq : A = (a.widen : Formula n)
  · subst A
    rw [mask_unfold ((a,mask B a)::B), maskHit, if_pos rfl, mask_widen]
  · rw [mask_unfold B A, mask_unfold ((a,mask B a)::B) A, maskHit, if_neg hEq, h]

/-- Second identity in (2). Blocking a formula at its current masked value
    preserves the masked value of every formula. -/
theorem mask_restore (B : Mask) (a : Closed) (A : Formula n) :
    mask ((a,mask B a)::B) A = mask B A := by
  induction A <;> apply mask_restore_step <;> simp [mapChildren, *]

@[simp] theorem mask_nil (A : Formula n) : mask [] A = A := by
  induction A <;> rw [mask_unfold, maskHit] <;> simp [mapChildren, *]

theorem mask_mu_of_fresh (B : Mask) (A : Formula 1)
    (h : ∀ p ∈ B, p.1 ≠ (.mu A : Closed)) :
    mask B (.mu A : Closed) = .mu (mask B A) := by
  rw [mask_unfold, maskHit_none (by simpa [ne_comm] using h)]
  rfl

theorem mask_nu_of_fresh (B : Mask) (A : Formula 1)
    (h : ∀ p ∈ B, p.1 ≠ (.nu A : Closed)) :
    mask B (.nu A : Closed) = .nu (mask B A) := by
  rw [mask_unfold, maskHit_none (by simpa [ne_comm] using h)]
  rfl

/-- Pointwise comparison of one replacement survives all formula constructors. -/
theorem mask_mono (B : Mask) (a C D : Closed) (h : Entails C D)
    (A : Formula n) (σ : Fin n → Closed) :
    Entails ((mask ((a,C)::B) A).subst σ) ((mask ((a,D)::B) A).subst σ) := by
  have step {k : Nat} (A : Formula k) (σ : Fin k → Closed)
      (hmiss : Entails ((mapChildren (fun _ => mask ((a,C)::B)) A).subst σ)
                      ((mapChildren (fun _ => mask ((a,D)::B)) A).subst σ)) :
      Entails ((mask ((a,C)::B) A).subst σ) ((mask ((a,D)::B) A).subst σ) := by
    rw [mask_unfold ((a,C)::B), mask_unfold ((a,D)::B), maskHit, maskHit]
    by_cases hEq : A = (a.widen : Formula k)
    · simpa [hEq] using h
    · rw [if_neg hEq, if_neg hEq]
      split
      · apply Entails.refl
      · exact hmiss
  induction A with
  | zero | top | bot | one | atom | var =>
    apply step
    exact Entails.refl _
  | par _ _ ih₁ ih₂ => exact step _ σ (Entails.par (ih₁ σ) (ih₂ σ))
  | tensor _ _ ih₁ ih₂ => exact step _ σ (Entails.tensor (ih₁ σ) (ih₂ σ))
  | plus _ _ ih₁ ih₂ => exact step _ σ (Entails.plus (ih₁ σ) (ih₂ σ))
  | «with» _ _ ih₁ ih₂ => exact step _ σ (Entails.«with» (ih₁ σ) (ih₂ σ))
  | mu A ih =>
    apply step
    apply Entails.induction
    have hb := ih (Fin.cases (.mu ((mask ((a,D)::B) A).subst (liftSubst σ))) σ)
    rw [← instantiate_subst_lift, ← instantiate_subst_lift] at hb
    exact hb.trans (Entails.mu_prefixed _)
  | nu A ih =>
    apply step
    apply Entails.coinduction
    have hb := ih (Fin.cases (.nu ((mask ((a,C)::B) A).subst (liftSubst σ))) σ)
    rw [← instantiate_subst_lift, ← instantiate_subst_lift] at hb
    exact (Entails.nu_postfixed _).trans hb

theorem mask_mono_closed (B : Mask) (a C D : Closed) (h : Entails C D) (A : Closed) :
    Entails (mask ((a,C)::B) A) (mask ((a,D)::B) A) := by
  simpa using mask_mono B a C D h A Formula.var


/-- Masking a matching closed root returns that assignment verbatim. -/
theorem mask_of_hit {B : Mask} {A P : Closed} (h : maskHit B A = some P) :
    mask B A = P := by
  rw [mask_unfold, h]
  exact widen_zero P

theorem maskHit_some_of_mem {B : Mask} {a P : Closed} (h : (a,P) ∈ B) :
    ∃ Q, maskHit B a = some Q := by
  induction B with
  | nil => simp at h
  | cons q B ih =>
    obtain ⟨k,v⟩ := q
    by_cases hk : a = k
    · exact ⟨v, by simp [maskHit, hk]⟩
    · have ht : (a,P) ∈ B := by simpa [hk] using h
      simpa [maskHit, hk] using ih ht

/-- Only these root constructors are eligible as unfolding-site keys. -/
def isFixedPoint : Formula n → Bool
  | .mu _ | .nu _ => true
  | _ => false

@[simp] theorem isFixedPoint_rename (ρ : Fin n → Fin m) (A : Formula n) :
    (rename ρ A).isFixedPoint = A.isFixedPoint := by
  cases A <;> rfl

def BinderMask (B : Mask) : Prop := ∀ p ∈ B, p.1.isFixedPoint = true

theorem maskHit_none_of_nonBinder {B : Mask} (hB : BinderMask B) (A : Formula n)
    (hA : A.isFixedPoint = false) : maskHit B A = none := by
  apply maskHit_none
  intro p hp he
  have H := hB p hp
  rw [he, widen, isFixedPoint_rename, H] at hA
  cases hA

theorem mask_par {B : Mask} (hB : BinderMask B) (A D : Formula n) :
    mask B (.par A D) = .par (mask B A) (mask B D) := by
  rw [mask_unfold, maskHit_none_of_nonBinder hB _ rfl]
  rfl

theorem mask_tensor {B : Mask} (hB : BinderMask B) (A D : Formula n) :
    mask B (.tensor A D) = .tensor (mask B A) (mask B D) := by
  rw [mask_unfold, maskHit_none_of_nonBinder hB _ rfl]
  rfl

theorem mask_plus {B : Mask} (hB : BinderMask B) (A D : Formula n) :
    mask B (.plus A D) = .plus (mask B A) (mask B D) := by
  rw [mask_unfold, maskHit_none_of_nonBinder hB _ rfl]
  rfl

theorem mask_with {B : Mask} (hB : BinderMask B) (A D : Formula n) :
    mask B (.«with» A D) = .«with» (mask B A) (mask B D) := by
  rw [mask_unfold, maskHit_none_of_nonBinder hB _ rfl]
  rfl

theorem mask_bot {B : Mask} (hB : BinderMask B) :
    mask B (.bot : Formula n) = .bot := by
  rw [mask_unfold, maskHit_none_of_nonBinder hB _ rfl]
  rfl

end Formula
end MuMALL
