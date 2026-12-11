(** Examples of the extracted proof-producing algebra and graph recursion. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel MuFunctor EquationTerms EquationEvidence PersistenceCompiler.
Import ListNotations.
Set Implicit Arguments.

Module ScalarEliminationExample.

(** X =nu 1 & Y, Y =nu X. The second solution in the first equation is
    obtained by solving the inner equation with X as an open parameter. *)
Definition body := FWith FOne (FVar 0).
Definition rows := [(true,FVar 1)].
Definition no_parameters (_ : nat) := FZero.
Lemma no_free : closed_env no_parameters.
Proof. intro i; reflexivity. Qed.

Definition y_at_one : formula := FNu FOne.

Lemma one_entails_one : ProofTerms.Ent FOne FOne.
Proof. apply ProofTerms.ent_id; reflexivity. Defined.

Lemma one_entails_y : ProofTerms.Ent FOne y_at_one.
Proof. unfold y_at_one. apply ProofTerms.ent_coind; try reflexivity.
       exact one_entails_one. Defined.

Lemma aux : ProofTerms.Ent FOne (FWith FOne y_at_one).
Proof.
  apply (ProofTerms.flip_head _ _ []).
  refine (ProofTerms.dBinary _ (sWith [FBot] FOne y_at_one) _ _).
  - reflexivity.
  - apply (ProofTerms.flip_head _ _ []). exact one_entails_one.
  - apply (ProofTerms.flip_head _ _ []). exact one_entails_y.
Defined.

Definition solve_example :=
  ProofTerms.emit (@close_greatest_outer body rows no_parameters FOne no_free eq_refl aux).

Example solved_example_root :
  root solve_example = [FBot; FNu (FWith FOne (FNu (FVar 1)))].
Proof. unfold solve_example. now rewrite ProofTerms.emit_root. Qed.

Example solved_example_checked : check solve_example = true.
Proof. apply ProofTerms.emit_checked. Qed.

Print Assumptions solve_example.

End ScalarEliminationExample.

Module ReturningRoleExample.

(** A small concrete instance of the persistence interface. The only
    equation is the greatest alias X = X. Its checked output uses
    the premise at the temporarily pinned value 1. *)
Definition self := Port 0 0 0.
Definition arena := Arena [self] [0] (fun v r => (v =? 0) && (r =? 0))
   (fun r _ => r =? 0) (fun _ _ => 0).
Lemma winner_z xs z r : winning_role arena xs z r -> z=0.
Proof.
  intro W. pose proof (winner_present W) as H. cbn in H.
  now apply andb_true_iff in H as [H _]; apply Nat.eqb_eq in H.
Qed.

(** Stop only a vertex where the certificate identifies a rule. Outside
    live vertices the unchanged value matters at exits. *)
Definition sample_pins := (list nat * (nat -> bool))%type.
Definition plive (p : sample_pins) := fst p.
Definition pval (p : sample_pins) v :=
  if snd p v then FOne else FNu (FVar 0).
Definition prow p v := ProofTerms.derives [pval p v].
Definition pexact (p : sample_pins) (xs : list nat) : sample_pins := (xs,snd p).
Definition pcoin (p : sample_pins) (z _ : nat) : sample_pins :=
  (drop z (plive p), fun v => Nat.eqb v z || snd p v).

Definition sample_algebra : equation_algebra arena.
Proof.
  refine {| Pins := sample_pins; active := plive;
    admissible := fun p => forall v, In v (plive p) -> v=0;
    Goal := prow; Rhs := prow; exact_pin := pexact;
    premises_ready := fun _ v => v=0;
    coinvariant_pin := pcoin |}.
  - reflexivity.
  - intros p xs A S v V; now apply A, S.
  - exact (fun _ _ _ _ d => d).
  - exact (fun _ _ _ _ d => d).
  - intros p v A H; now apply A.
  - intros p v -> H. exact (H self (or_introl eq_refl) eq_refl).
  - exact (fun _ _ _ d => d).
  - reflexivity.
  - intros p z r A W v V. apply A. now apply in_drop in V as [V _].
  - intros p z r A W. now apply winner_z in W.
  - intros p z r W; unfold prow,pval,pcoin; cbn. rewrite Nat.eqb_refl.
    exact (@ProofTerms.dLeaf ROne [FOne] eq_refl sOne).
  - intros p z r v V U D. apply Nat.eqb_neq in V. unfold prow,pval,pcoin; cbn.
    now rewrite V.
  - intros [xs flag] z r W D. unfold prow,pval,pcoin in *; cbn in *.
    rewrite Nat.eqb_refl in D. destruct (flag z); [exact D|].
    refine (@ProofTerms.dBinary (RCoind FOne) [FNu (FVar 0)] [FOne] [FBot; FOne] eq_refl (sCoind [] (FVar 0) FOne eq_refl) D _).
    exact (@ProofTerms.dUnary RBot [FBot;FOne] [FOne] eq_refl (sBot [FOne]) D).
Defined.

Lemma closed_walks : closed_walk_roles arena.
Proof.
  intros t w W N. destruct w as [|e tail]; [contradiction|].
  inversion W as [|x xs v E X]; subst.
  cbn in E. destruct E as [<-|[]]. exists 0,0. split.
  - exists self; split; [now left|reflexivity].
  - split; [now left|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros; reflexivity|intros; apply Nat.le_refl].
Qed.

Definition go := ([0], fun _ : nat => false) : sample_pins.

Definition execute : ProofTerms.derives [FNu (FVar 0)].
Proof.
  refine (@compile arena sample_algebra go 0 (persistence_from_closed_walks closed_walks) _ _ _).
  - intros v [<-|[]]. reflexivity.
  - intros e I A F. exfalso. destruct I as [<-|[]]. apply F. now left.
  - now left.
Defined.

Definition cyclic_example := ProofTerms.emit execute.
Example cyclic_example_checked : check cyclic_example = true.
Proof. apply ProofTerms.emit_checked. Qed.
Example cyclic_example_root : root cyclic_example = [FNu (FVar 0)].
Proof. apply ProofTerms.emit_root. Qed.

Print Assumptions cyclic_example.

End ReturningRoleExample.

Module ExactPinExample.

(** Mixed equations X =nu Y, Y =mu X. Constant row operators are
    solved directly, and the greatest identity operator uses coinduction.
    Freezing Y at its solution supplies the same solution at X. *)
Definition val := { a : formula | scoped 0 a = true }.
Definition ff (x : val) := proj1_sig x.
Definition ent (x y : val) := ProofTerms.Ent (ff x) (ff y).
Definition same (x : val) : ent x x := ProofTerms.ent_id _ (proj2_sig x).
Definition chain (x y z : val) (L : ent x y) (R : ent y z) : ent x z :=
  ProofTerms.ent_trans _ _ _ L R.
Definition g : val := exist _ (FNu (FVar 0)) eq_refl.

Definition const_point s c : @scalar_point val ent s (fun _ => c) c.
Proof.
  refine {| unfold_up := same c; unfold_down := same c |}.
  destruct s; intros x d; exact d.
Defined.

Definition greatest_id : @scalar_point val ent true (fun x => x) g.
Proof.
  refine {| unfold_up := same g; unfold_down := same g |}.
  intros c H. unfold ent,ff in *. apply (ProofTerms.ent_coind (FVar 0)).
  - reflexivity.
  - exact (proj2_sig c).
  - exact H.
Defined.

Definition swap_rows (r : @tuple val 2) : @tuple val 2 :=
  (fst (snd r), (fst r,tt)).
Definition signs := [true;false].
Definition result : @tuple val 2 := (g,(g,tt)).

Definition swap_hierarchy : @hierarchy val ent signs swap_rows result.
Proof.
  exists (fun t => (t,tt)).
  refine (((_,_),_),eq_refl).
  - intros x y E. exact (E,tt).
  - intro t. exists (fun _ => tt).
    exact ((((fun _ _ _ => tt), (fun _ => tt)),const_point false t),eq_refl).
  - exact greatest_id.
Defined.

Definition same_hierarchy :
  @hierarchy val ent signs (@pin val 2 swap_rows 1 g) result.
Proof.
  exists (fun _ => (g,tt)).
  refine (((_,_),_),eq_refl).
  - intros x y E. exact (same g,tt).
  - intro t. exists (fun _ => tt).
    exact ((((fun _ _ _ => tt), (fun _ => tt)),const_point false g),eq_refl).
  - exact (const_point true g).
Defined.

Definition swap_monotone : @monotone val ent 2 swap_rows.
Proof.
  intros x y E. exact (fst (snd E),(fst E,tt)).
Defined.

Definition solve_inner_pins : @inner_pins val ent signs swap_rows.
Proof.
  intro t. split; [|exact (fun _ => (fun _ _ => existT _ tt tt,tt))].
  intros [|i] c.
  - exists (c,tt). exists (fun _ => tt).
    exact ((((fun _ _ _ => tt), (fun _ => tt)),const_point false c),eq_refl).
  - exists (t,tt). exists (fun _ => tt).
    exact ((((fun _ _ _ => tt), (fun _ => tt)),const_point false t),eq_refl).
Defined.

Definition pin_proof : tree :=
  let evidence := @freeze_exact val g ent same chain signs swap_rows result result 1
                   swap_hierarchy same_hierarchy swap_monotone solve_inner_pins in
  ProofTerms.emit (fst (fst evidence)).

Example pin_proof_checked : check pin_proof = true.
Proof. apply ProofTerms.emit_checked. Qed.
Example pin_proof_root : root pin_proof = [FMu (FVar 0); FNu (FVar 0)].
Proof. apply ProofTerms.emit_root. Qed.

Print Assumptions pin_proof.

End ExactPinExample.
