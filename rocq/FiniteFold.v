(** Interpreting a finite graph context containing arbitrary greatest
    unfoldings. Its boundary can contain independently translated cyclic
    components. The ranking/accessibility condition concerns only the graph. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Polynomial Totality.
Import ListNotations.
Set Implicit Arguments.

Inductive open_edge (G : system) (stop : sequent -> bool) (j i : nat) : Prop :=
| child_edge e :
    nth_error G i = Some e -> stop (lhs e) = false ->
    In j (Equations.children e) -> open_edge G stop j i.

(** A finite, decidable sufficient certificate for accessibility. The
    [Acc] theorem below also works with a directly supplied structural
    well-foundedness proof, without any numeric budget. *)
Fixpoint finite_contextb (stop : sequent -> bool) (d : nat) (G : system) (i : nat) : bool :=
  match d with
  | 0 => false
  | S k =>
    match nth_error G i with
    | None => false
    | Some e => stop (lhs e) || forallb (finite_contextb stop k G) (Equations.children e)
    end
  end.

Theorem finite_contextb_accessible stop G : forall d i,
    finite_contextb stop d G i = true -> Acc (open_edge G stop) i.
Proof.
  induction d as [|k IH]; intros i C; [discriminate|].
  cbn [finite_contextb] in C.
  destruct (nth_error G i) as [e|] eqn:E; try discriminate.
  constructor; intros j [f F O J]. rewrite E in F; inversion F; subst f.
  rewrite O in C. apply IH. now apply forallb_forall with (x := j) in C.
Qed.

Definition no_boundary (_ : sequent) := false.
Definition polynomial_boundary (g : sequent) : bool :=
  match g with
  | [FNu b] => match recognize b with Some _ => true | None => false end
  | _ => false
  end.

Lemma polynomial_boundary_derives g : polynomial_boundary g = true -> derives g.
Proof.
  destruct g as [|f [|a g]]; try discriminate; destruct f; try discriminate.
  cbn [polynomial_boundary]. destruct (recognize f) as [p|] eqn:E; try discriminate.
  intros _. apply recognize_sound in E; subst f. change (derives [binder p]).
  rewrite <- convert_root. apply check_sound, convert_checked.
Qed.

Lemma assemble_finite r g ps : closed_seq g = true -> Kernel.step r g ps ->
  Forall derives ps -> derives g.
Proof.
  intros C S V. destruct V as [|s ps Ds V].
  - exact (dLeaf C S).
  - destruct V as [|t ps Dt V].
    + exact (dUnary C S Ds).
    + destruct V; [exact (dBinary C S Ds Dt)|inversion S].
Qed.

Lemma referred_derivations G ids ps :
  Forall2 (refers G) ids ps ->
  (forall j, In j ids -> forall e, nth_error G j = Some e -> derives (lhs e)) ->
  Forall derives ps.
Proof.
  intro R. induction R as [|i p ids ps [e [N E]] F IH]; intro K; constructor.
  - subst p; eapply K; [now left|exact N].
  - apply IH; intros j J u U; apply (K j); [now right|exact U].
Qed.

Section Fold.
Variable fold_nu : forall b g, closed_seq (FNu b :: g) = true ->
       derives (inst b (FNu b) :: g) -> derives (FNu b :: g).

Theorem interpret_accessible G stop
    (wf : forall e, In e G -> equation_well_formed G e)
    (boundary : forall s, stop s = true -> derives s)
    i (wel : Acc (open_edge G stop) i) :
  forall e, nth_error G i = Some e -> derives (lhs e).
Proof.
  induction wel as [i edges IH]; intros e N.
  destruct (stop (lhs e)) eqn:B; [now apply boundary|].
  destruct (wf e (nth_error_In G _ N)) as [C [ps [L F]]].
  assert (D : Forall derives ps).
  { eapply referred_derivations; [exact F|].
    intros j J u U. eapply IH; [econstructor; eauto|exact U]. }
  inversion L; subst.
  - eapply assemble_finite; eauto.
  - match goal with E : FNu _ :: _ = lhs e |- _ => rewrite <- E in * end.
    apply fold_nu; [exact C|now inversion D].
Qed.
End Fold.

Require Import MuFunctor.

(** All assumptions in these two theorems concern the input graph. *)
Theorem finite_acyclic_derives G i e :
    local_check G i = true -> nth_error G i = Some e ->
    Acc (open_edge G no_boundary) i -> derives (lhs e).
Proof.
  intros W N H; apply local_check_spec in W as [_ W].
  exact (@interpret_accessible nu_fold_admissible G no_boundary W
    (fun s E => ltac:(discriminate)) i H e N).
Qed.

Theorem finite_over_polynomial_derives G i e :
    local_check G i = true -> nth_error G i = Some e ->
    Acc (open_edge G polynomial_boundary) i -> derives (lhs e).
Proof.
  intros W N H; apply local_check_spec in W as [_ W].
  exact (@interpret_accessible nu_fold_admissible G polynomial_boundary W
    polynomial_boundary_derives i H e N).
Qed.

Definition finite_context_translation G i e d (W : local_check G i = true)
    (N : nth_error G i = Some e) (C : finite_contextb polynomial_boundary d G i = true) :
    { t : tree | root t = lhs e /\ check t = true } :=
  @realize_derivation (lhs e) (@finite_over_polynomial_derives G i e W N
    (@finite_contextb_accessible polynomial_boundary G d i C)).

Print Assumptions finite_acyclic_derives.
Print Assumptions finite_over_polynomial_derives.
Print Assumptions finite_context_translation.

(** Direct executable interpretation of the same fragment. In a finite nu
    step the functor construction consumes the translated child proof. No
    search through encodings is involved. *)
Require Import Compositional.

Fixpoint fold_graph (d : nat) (G : system) (i : nat) : option tree :=
  match d with
  | 0 => None
  | S k =>
    match nth_error G i with
    | Some e =>
      match polynomial_nu (lhs e) with
      | Some p => Some p
      | None =>
        match Equations.label e with
        | CFin r => replay_finite (fun j _ => fold_graph k G j) r (lhs e) (Equations.children e)
        | CNu =>
          match lhs e, Equations.children e with
          | FNu b :: g, [j] =>
            match fold_graph k G j with Some t => try_nu_fold b g t | None => None end
          | _,_ => None end
        end
      end
    | None => None end
  end.

Lemma poly_none g : polynomial_nu g = None -> polynomial_boundary g = false.
Proof.
  destruct g as [|f [|a g]]; try reflexivity; destruct f; try reflexivity.
  cbn [polynomial_nu polynomial_boundary]; destruct (recognize f); cbn; intros; try discriminate; reflexivity.
Qed.

Theorem fold_graph_total G (wf : forall e, In e G -> equation_well_formed G e) :
  forall d i e, finite_contextb polynomial_boundary d G i = true ->
     nth_error G i = Some e ->
     exists p, fold_graph d G i = Some p /\ root p = lhs e /\ check p = true.
Proof.
  induction d as [|k IH]; intros i e C N; [discriminate|].
  cbn [fold_graph]; rewrite N. destruct (polynomial_nu (lhs e)) as [p|] eqn:P.
  { exists p; split; [reflexivity|now apply polynomial_nu_sound]. }
  cbn [finite_contextb] in C. rewrite N, (poly_none _ P) in C; cbn [orb] in C.
  pose proof (wf e (nth_error_In G _ N)) as [S [ps [L F]]].
  assert (H : forall j s, In j (Equations.children e) -> refers G j s ->
            exists p, fold_graph k G j = Some p /\ checked_proof_of s p).
  { intros j s J [f [E W]]. subst s. apply IH with (e := f); auto.
    now apply forallb_forall with (x := j) in C. }
  inversion L as [r g qs NR St|b g]; subst.
  - eapply replay_complete; eauto.
  - match goal with E : FNu _ :: _ = lhs e |- _ => rewrite <- E in * end.
    inversion F as [|j h js hs Ref Rest]; subst; inversion Rest; subst.
    match goal with E : [_] = Equations.children e |- _ => rewrite <- E in * end.
    destruct (H j _ ltac:(now left) Ref) as (p & V & R & T). rewrite V.
    now apply try_nu_fold_total.
Qed.

Definition finite_fold G i :=
  let d := S (length G) in
  if finite_contextb polynomial_boundary d G i then fold_graph d G i else None.

Theorem finite_fold_total G i e : local_check G i = true ->
  nth_error G i = Some e -> finite_contextb polynomial_boundary (S (length G)) G i = true ->
  exists p, finite_fold G i = Some p /\ root p = lhs e /\ check p = true.
Proof.
  intros W N C. unfold finite_fold; rewrite C. apply local_check_spec in W as [_ W].
  eapply fold_graph_total; eauto.
Qed.

Print Assumptions finite_fold_total.

From Coq Require Import Relations.Relation_Operators Wellfounded.Transitive_Closure Lia.

Lemma accessible_irreflexive {A} (R : A -> A -> Prop) i (a : Acc R i) : ~ R i i.
Proof. induction a as [i _ H]; intro S; exact (H i S S). Qed.

Lemma referred_index G ids ps :
  Forall2 (refers G) ids ps -> forall j, In j ids -> j < length G.
Proof.
  induction 1 as [|i g ids ps [e [N _]] F IH]; intros j J; [contradiction|].
  destruct J as [<-|J]; auto. apply nth_error_Some; congruence.
Qed.

Lemma edge_index G stop
    (W : forall e, In e G -> equation_well_formed G e) j i :
    clos_trans nat (open_edge G stop) j i -> j < length G.
Proof.
  induction 1 as [j i [e N B J]|a b c H A I K]; auto.
  destruct (W e (nth_error_In G _ N)) as [_ [ps [_ F]]].
  eapply referred_index; eauto.
Qed.

(** An accessible root cannot lie on a nonempty dependency loop. Remove
    it from the finite supply of remaining nodes before recursing on any
    child. This proves the automatic height bound even with shared nodes. *)
Lemma finite_context_bound G stop : forall d bag i,
    In i bag -> length bag <= d -> (forall j, In j bag -> j < length G) ->
    Acc (open_edge G stop) i ->
    (forall j, clos_trans nat (open_edge G stop) j i -> In j bag) ->
    finite_contextb stop d G i = true.
Proof.
  induction d as [|d IH]; intros bag i I L B A Below.
  { destruct bag; [contradiction|cbn in L; lia]. }
  assert (ix := B i I). apply nth_error_Some in ix.
  destruct (nth_error G i) as [e|] eqn:N; [|contradiction].
  cbn [finite_contextb]; rewrite N. destruct (stop (lhs e)) eqn:S; [reflexivity|].
  cbn [orb]. apply forallb_forall; intros j J.
  assert (E : open_edge G stop j i) by (econstructor; eauto).
  assert (T : clos_trans nat (open_edge G stop) j i) by (now constructor 1).
  pose proof (accessible_irreflexive (Acc_clos_trans nat _ _ A)) as NoLoop.
  apply IH with (bag := remove Nat.eq_dec i bag).
  - apply in_in_remove; [intro X; subst; contradiction|now apply Below].
  - pose proof (remove_length_lt Nat.eq_dec bag i I); lia.
  - intros u U; apply in_remove in U as [U _]; auto.
  - eapply Acc_inv; eauto.
  - intros k K. assert (V : clos_trans nat (open_edge G stop) k i)
      by (eapply t_trans; eauto).
    apply in_in_remove; [intro X; subst; contradiction|now apply Below].
Qed.

Theorem finite_contextb_complete G stop i : local_check G i = true ->
    Acc (open_edge G stop) i -> finite_contextb stop (S (length G)) G i = true.
Proof.
  intros W A. apply local_check_spec in W as [I W].
  eapply finite_context_bound with (bag := seq 0 (length G)); auto.
  - apply in_seq; lia.
  - rewrite length_seq; lia.
  - intros j J; apply in_seq in J; lia.
  - intros j J; apply in_seq; split; [lia|]. cbn. exact (@edge_index G stop W j i J).
Qed.

Theorem accessible_finite_fold G i e : local_check G i = true ->
    nth_error G i = Some e -> Acc (open_edge G polynomial_boundary) i ->
    exists p, finite_fold G i = Some p /\ root p = lhs e /\ check p = true.
Proof.
  intros W N A. eapply finite_fold_total; eauto using finite_contextb_complete.
Qed.

Print Assumptions accessible_finite_fold.
