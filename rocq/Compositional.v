(** Closure of a total translation under arbitrary finite proof contexts.
    A boundary can itself be a cyclic component. Above the boundary the
    equations may share subproofs, and use every rule shared by the two
    calculi, including cut. The height counts only this finite outer part. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Polynomial.
Import ListNotations.
Set Implicit Arguments.

Definition checked_proof_of (g : sequent) (t : tree) : Prop :=
  root t = g /\ check t = true.

Inductive covered (boundary : sequent -> Prop) (G : system) : nat -> nat -> Prop :=
| cover_boundary d i e :
    nth_error G i = Some e -> boundary (lhs e) -> covered boundary G (S d) i
| cover_shared d i e r :
    nth_error G i = Some e -> Equations.label e = CFin r ->
    Forall (covered boundary G d) (Equations.children e) -> covered boundary G (S d) i.

Fixpoint graft (solve : sequent -> option tree) (depth : nat) (G : system) (i : nat)
    : option tree :=
  match depth with
  | 0 => None
  | S d => match nth_error G i with
    | None => None
    | Some e =>
      match solve (lhs e) with
      | Some t => Some t
      | None =>
        match Equations.label e with
        | CFin r => replay_finite (fun j _ => graft solve d G j) r (lhs e) (Equations.children e)
        | CNu => None end
      end
    end
  end.

Lemma replay_complete G g r ids ps rec :
    closed_seq g = true -> step r g ps -> Forall2 (refers G) ids ps ->
    (forall i s, In i ids -> refers G i s ->
      exists p, rec i s = Some p /\ checked_proof_of s p) ->
    exists p, replay_finite rec r g ids = Some p /\ checked_proof_of g p.
Proof.
  intros C L F H. unfold replay_finite. rewrite (premises_complete L).
  assert (K : check_local r g ps = true) by (apply check_local_spec; auto).
  destruct F as [|i s is ss R F].
  - exists (Leaf r g); split; [reflexivity|]. split; [reflexivity|exact K].
  - destruct F as [|j t js ts S F].
    + destruct (H i s ltac:(now left) R) as (p & E & V & W).
      rewrite E. exists (Unary r g p); split; [reflexivity|]. split; [reflexivity|].
      cbn [check]. now rewrite V, W, K.
    + destruct F as [|k u ks us T F].
      * destruct (H i s ltac:(now left) R) as (p & E & V & W).
        destruct (H j t ltac:(right; now left) S) as (q & E' & V' & W').
        rewrite E,E'. exists (Binary r g p q); split; [reflexivity|]. split; [reflexivity|].
        cbn [check]. now rewrite V, W, V', W', K.
      * inversion L.
Qed.

(** The premise about the boundary solver is a separate, reusable theorem for
    a chosen source class. Coverage itself mentions only source equations,
    their edges, and membership of boundary sequents. *)
Theorem graft_total boundary G solve
    (solver_sound : forall g p, solve g = Some p -> checked_proof_of g p)
    (solver_total : forall g, boundary g -> exists p, solve g = Some p)
    (wf : forall e, In e G -> equation_well_formed G e) :
    forall d i, covered boundary G d i -> forall e, nth_error G i = Some e ->
      exists p, graft solve d G i = Some p /\ checked_proof_of (lhs e) p.
Proof.
  induction d as [|d IH]; intros i T e E; [inversion T|].
  cbn [graft]; rewrite E. destruct (solve (lhs e)) as [p|] eqn:Q.
  { exists p; split; auto. }
  inversion T as [d' i' e' N B|d' i' e' r N A Children]; subst;
    rewrite E in N; inversion N; subst e'.
  - destruct (solver_total _ B) as [p P]; congruence.
  - rewrite A. pose proof (wf e (nth_error_In G _ E)) as [C [ps [L F]]].
    rewrite A in L; inversion L; subst.
    eapply replay_complete; eauto.
    intros j s InChildren [u [U Lhs]].
    apply Forall_forall with (x := j) in Children; auto.
    destruct (IH _ Children _ U) as (p & P & Root & Checked).
    exists p; split; [exact P|]. unfold checked_proof_of; congruence || intuition congruence.
Qed.

Definition poly_boundary (g : sequent) : Prop := exists p, g = [binder p].
Definition graft_polynomial := graft polynomial_nu.

Theorem graft_polynomial_total G d i e :
  local_check G i = true -> nth_error G i = Some e -> covered poly_boundary G d i ->
  exists p, graft_polynomial d G i = Some p /\ root p = lhs e /\ check p = true.
Proof.
  intros L N C. apply local_check_spec in L as [_ W].
  exact (@graft_total poly_boundary G polynomial_nu polynomial_nu_sound
    (fun g P => match P with ex_intro _ p E =>
       eq_ind_r (fun h => exists q, polynomial_nu h = Some q)
         (ex_intro _ (convert p) (proj1 (polynomial_nu_total p))) E end)
     W d i C e N).
Qed.

(** This wrapper also checks the answer when no coverage witness was supplied. *)
Definition compositional depth G i :=
  match nth_error G i with
  | Some e => if local_check G i then
      match graft_polynomial depth G i with
      | Some p => Equations.checked_at (lhs e) p | None => None end
    else None
  | None => None end.

Theorem compositional_sound depth G i p : compositional depth G i = Some p ->
  exists e, nth_error G i = Some e /\ root p = lhs e /\ check p = true.
Proof.
  unfold compositional; destruct (nth_error G i) as [e|] eqn:E; try discriminate.
  destruct (local_check G i); try discriminate.
  destruct (graft_polynomial depth G i) as [q|]; try discriminate.
  intro H; apply checked_at_sound in H as [V [W _]]; exists e; auto.
Qed.

Theorem compositional_total G d i e :
  local_check G i = true -> nth_error G i = Some e -> covered poly_boundary G d i ->
  exists p, compositional d G i = Some p /\ checked_proof_of (lhs e) p.
Proof.
  intros L N C. destruct (@graft_polynomial_total G d i e L N C) as (p & P & V & W).
  exists p; split; [|now split]. unfold compositional; rewrite N,L,P; unfold Equations.checked_at.
  rewrite V, W, (proj2 (sequent_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Print Assumptions graft_total.
Print Assumptions compositional_total.

(** A numerical ranking is an alternative certificate well suited to explicit
    graphs. Only equations in [region] are constrained; edges below a boundary
    impose no requirements. Rank-bounded coverage applies at the graph-size
    budget used by the application. *)
Definition ranks_context (boundary : sequent -> Prop) (G : system)
    (region : nat -> Prop) (rank : nat -> nat) : Prop :=
  forall i, region i -> exists e, nth_error G i = Some e /\
    (boundary (lhs e) \/ exists r, Equations.label e = CFin r /\
      forall j, In j (Equations.children e) -> region j /\ rank j < rank i).

Theorem covered_from_ranking boundary G region rank :
  ranks_context boundary G region rank ->
  forall d i, region i -> rank i < d -> covered boundary G d i.
Proof.
  intros R. induction d as [|d IH]; intros i I D; [inversion D|].
  destruct (R i I) as (e & E & [B | [r [A H]]]).
  - exact (cover_boundary _ _ _ _ E B).
  - eapply cover_shared; [exact E|exact A|]. apply Forall_forall.
    intros j J; apply H in J as [T L]. apply IH; auto.
    apply Nat.lt_le_trans with (rank i); [exact L|now apply Nat.lt_succ_r].
Qed.

Theorem compositional_ranked_total G region rank i e :
  local_check G i = true -> nth_error G i = Some e -> region i ->
  rank i <= length G -> ranks_context poly_boundary G region rank ->
  exists p, compositional (S (length G)) G i = Some p /\ checked_proof_of (lhs e) p.
Proof.
  intros L N I B R. eapply compositional_total; [exact L|exact N|].
  eapply covered_from_ranking; [exact R|exact I|now apply Nat.lt_succ_r].
Qed.

Print Assumptions compositional_ranked_total.
