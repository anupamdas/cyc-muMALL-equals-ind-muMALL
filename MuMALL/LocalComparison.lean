import MuMALL.ProfileBound

/-! Finitary sequent templates for the comparison construction. Context
formulas on a premise are arbitrary unless a displayed inequality is required
for a newly started group. -/

namespace MuMALL

namespace Provable

theorem replaceLast {Γ : Sequent} {A B : Closed}
    (h : Provable (Γ ++ [A])) (le : Entails A B) : Provable (Γ ++ [B]) :=
  Provable.cut h (Provable.swap le)

theorem replace {Γ Δ : Sequent} {A B : Closed}
    (h : Provable (Γ ++ [A] ++ Δ)) (le : Entails A B) :
    Provable (Γ ++ [B] ++ Δ) := by
  have p₁ : (Γ ++ [A] ++ Δ).Perm (Γ ++ Δ ++ [A]) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := [A]) (l₂ := Δ)).append_left Γ
  have p₂ : (Γ ++ Δ ++ [B]).Perm (Γ ++ [B] ++ Δ) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := Δ) (l₂ := [B])).append_left Γ
  exact Provable.perm p₂ (replaceLast (Provable.perm p₁ h) le)

inductive ContextComparison : Sequent → Sequent → Prop
  | nil : ContextComparison [] []
  | cons {A B : Closed} {Γ Δ : Sequent} : Entails A B →
      ContextComparison Γ Δ → ContextComparison (A :: Γ) (B :: Δ)

theorem ContextComparison.replaceAll {Γ Δ : Sequent}
    (comparison : ContextComparison Γ Δ) (background : Sequent)
    (h : Provable (background ++ Γ)) : Provable (background ++ Δ) := by
  induction comparison generalizing background with
  | nil => exact h
  | @cons A B Γ Δ le comp ih =>
    have ha : Provable ((background ++ [A]) ++ Γ) := by
      simpa only [List.append_assoc, List.singleton_append] using h
    have hb := Provable.replace (Γ := background) (Δ := Γ) (A := A) ha le
    have hd := ih (background ++ [B]) hb
    simpa only [List.append_assoc, List.singleton_append] using hd

theorem zipPlusLeft {Γ Δ : Sequent} (len : Γ.length = Δ.length) :
    ContextComparison Γ (Γ.zipWith Formula.plus Δ) := by
  induction Γ generalizing Δ with
  | nil => exact .nil
  | cons A Γ ih =>
    cases Δ with
    | nil => simp at len
    | cons B Δ =>
      exact .cons (Entails.plus_left A B) (ih (by simpa using len))

theorem zipPlusRight {Γ Δ : Sequent} (len : Γ.length = Δ.length) :
    ContextComparison Δ (Γ.zipWith Formula.plus Δ) := by
  induction Γ generalizing Δ with
  | nil =>
    cases Δ with
    | nil => exact .nil
    | cons _ _ => simp at len
  | cons A Γ ih =>
    cases Δ with
    | nil => simp at len
    | cons B Δ =>
      exact .cons (Entails.plus_right A B) (ih (by simpa using len))

theorem zipPar {Γ Δ : Sequent} (len : Γ.length = Δ.length) (background : Sequent)
    (h : Provable (background ++ Γ ++ Δ)) :
    Provable (background ++ Γ.zipWith Formula.par Δ) := by
  induction Γ generalizing Δ background with
  | nil =>
    cases Δ with
    | nil => simpa using h
    | cons _ _ => simp at len
  | cons A Γ ih =>
    cases Δ with
    | nil => simp at len
    | cons B Δ =>
      have ha : ((A :: Γ) ++ B :: Δ).Perm ([A, B] ++ Γ ++ Δ) := by
        have hh := (List.perm_append_comm (l₁ := Γ) (l₂ := [B])).append_right Δ
        simpa [List.append_assoc] using hh.cons A
      have hperm : (background ++ (A :: Γ) ++ B :: Δ).Perm
          ((background ++ [A, B]) ++ Γ ++ Δ) := by
        simpa only [List.append_assoc] using ha.append_left background
      have hb := ih (by simpa using len) (background ++ [A, B]) (Provable.perm hperm h)
      let Z := Γ.zipWith Formula.par Δ
      have hc : Provable ((background ++ Z) ++ [A, B]) := by
        have hswap := (List.perm_append_comm (l₁ := [A,B]) (l₂ := Z)).append_left background
        exact Provable.perm (by simpa only [List.append_assoc] using hswap) hb
      have hd := Provable.par (Γ := background ++ Z) hc
      have hswap := (List.perm_append_comm (l₁ := Z) (l₂ := [Formula.par A B])).append_left background
      simpa only [List.zipWith_cons_cons, List.append_assoc, List.singleton_append] using
        Provable.perm (by simpa only [List.append_assoc] using hswap) hd

/-- Restore an absent context role with the par unit, without contracting
or identifying any of the surviving positions. -/
theorem padWithBot {Role : Type} (roles : List Role) (live : Role → Bool)
    (value : Role → Closed) (background : Sequent)
    (h : Provable (background ++ (roles.filter live).map value)) :
    Provable (background ++ roles.map (fun r => if live r then value r else .bot)) := by
  induction roles generalizing background with
  | nil => exact h
  | cons r roles ih =>
    cases he : live r with
    | false =>
      have tail : Provable (background ++ (roles.filter live).map value) := by
        simpa [he] using h
      let T := roles.map (fun r => if live r then value r else Formula.bot)
      have e : Provable ((background ++ T) ++ [.bot]) := .bot (ih background tail)
      have perm := (List.perm_append_comm (l₁ := T) (l₂ := [Formula.bot])).append_left background
      simp only [List.map_cons, he, Bool.false_eq_true, if_false]
      exact Provable.perm (by simpa only [List.append_assoc, List.singleton_append] using perm) e
    | true =>
      have tail : Provable ((background ++ [value r]) ++ (roles.filter live).map value) := by
        simpa [List.append_assoc, he] using h
      simpa [List.append_assoc, he] using ih (background ++ [value r]) tail

namespace Comparison

/-- The owner combines its two distinguished operands by tensor. Every
other role combines its contexts by par, still respecting multiplicity. -/
theorem tensor {Γ Δ : Sequent} (len : Γ.length = Δ.length) {U V : Closed}
    (L : Provable (Γ ++ [U])) (R : Provable (Δ ++ [V])) :
    Provable (Γ.zipWith Formula.par Δ ++ [.tensor U V]) := by
  let T := Formula.tensor U V
  have d : Provable (Γ ++ Δ ++ [T]) := Provable.tensor L R
  have p : (Γ ++ Δ ++ [T]).Perm ([T] ++ Γ ++ Δ) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := Γ ++ Δ) (l₂ := [T]))
  have h := zipPar len [T] (Provable.perm p d)
  exact Provable.perm List.perm_append_comm h

/-- In each branch the spectators use the matching additive injection.
The owner's two operands are then combined by additive conjunction. -/
theorem additive {Γ Δ : Sequent} (len : Γ.length = Δ.length) {U V : Closed}
    (L : Provable (Γ ++ [U])) (R : Provable (Δ ++ [V])) :
    Provable (Γ.zipWith Formula.plus Δ ++ [.«with» U V]) := by
  have lFront : Provable ([U] ++ Γ) := Provable.perm List.perm_append_comm L
  have rFront : Provable ([V] ++ Δ) := Provable.perm List.perm_append_comm R
  have l := (zipPlusLeft len).replaceAll [U] lFront
  have r := (zipPlusRight len).replaceAll [V] rFront
  exact Provable.«with» (Provable.perm List.perm_append_comm l)
    (Provable.perm List.perm_append_comm r)

/-- An added group at a blocked unfolding can be used only via its exact
value, which is below the emitted parameter. -/
theorem birth {Γ : Sequent} {R V P : Closed}
    (d : Provable (Γ ++ [R,V])) (birthValue : Entails V P) :
    Provable (Γ ++ [.par P R]) := by
  have hd := replaceLast (Γ := Γ ++ [R])
    (by simpa only [List.append_assoc, List.singleton_append] using d) birthValue
  have perm : (Γ ++ [R,P]).Perm (Γ ++ [P,R]) :=
    (List.Perm.swap P R []).append_left Γ
  exact Provable.par (Provable.perm perm (by simpa [List.append_assoc] using hd))

/-- The two emissions at an already blocked binder pair by identity. -/
theorem emit {Γ : Sequent} {U V B : Closed} (d : Provable (Γ ++ [U,V])) :
    Provable (Γ ++ [.tensor B.dual U, .par B V]) := by
  let T := Formula.tensor B.dual U
  have d' : Provable ((Γ ++ [V]) ++ [U]) := by
    simpa only [List.append_assoc, List.singleton_append] using
      Provable.perm ((List.Perm.swap V U []).append_left Γ) d
  have ht := Provable.tensor (Γ := [B]) (Δ := Γ ++ [V]) (Provable.ax B) d'
  have hswap : ([B] ++ Γ ++ [V] ++ [T]).Perm (Γ ++ [T] ++ [B,V]) := by
    have hp : ([B] ++ Γ ++ [V] ++ [T]).Perm (Γ ++ [B,V,T]) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_append_comm (l₁ := [B]) (l₂ := Γ)).append_right [V,T]
    have hq : (Γ ++ [B,V,T]).Perm (Γ ++ [T] ++ [B,V]) := by
      simpa only [List.append_assoc, List.singleton_append] using ((List.Perm.swap T V []).cons B |>.trans (List.Perm.swap T B [V])).append_left Γ
    exact hp.trans hq
  have hw : Provable ((Γ ++ [T]) ++ [B,V]) :=
    Provable.perm hswap (by simpa only [List.append_assoc] using ht)
  simpa only [List.append_assoc, List.singleton_append] using
    Provable.par (Γ := Γ ++ [T]) hw

end Comparison
end Provable
end MuMALL
