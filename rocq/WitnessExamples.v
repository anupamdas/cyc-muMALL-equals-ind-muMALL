(** A mixed-priority example for native extraction of the proof terms. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel CompileEquations EquationSolverCorrect EquationBlockCorrect WitnessPin WitnessCopy ProofBuildCorrect PersistenceCompiler WitnessCoinduction WitnessPorts WitnessReplay.
Require Import Equations MarkedProfiles MaskSyntax MaskingSchedule WitnessProfiles WitnessFull WitnessTerminal.
Import ListNotations.

Definition mixed_rows : list row :=
  [Row 0 0 (EWith (Constant FOne) (Reference 1));
   Row 1 1 (EPlus (Reference 0) (Constant FBot))].

Lemma mixed_names : NoDup (map name mixed_rows).
Proof. cbn; repeat constructor; cbn; intuition discriminate. Qed.

Lemma mixed_closed : Forall row_closed mixed_rows.
Proof. repeat constructor. Qed.

Definition mixed_pin_proofs : list tree :=
  let both := @freeze_many_solution [1] mixed_rows [] mixed_names mixed_closed (Forall_nil _) in
  [proj1_sig (fst both 0);proj1_sig (snd both 0);
   proj1_sig (fst both 1);proj1_sig (snd both 1)].

Definition copy_key k := match k with 2 => 0 | 3 => 1 | _ => k end.

Definition copied_nu : copied_block copy_key.
Proof.
  refine (@Build_copied_block copy_key
    [Row 0 0 (EWith (Constant FOne) (Reference 1))]
    [Row 0 0 (EWith (Constant FOne) (Reference 3)); Row 2 0 (EWith (Constant FOne) (Reference 1))]
    true _ _ _ _).
  - repeat constructor.
  - repeat constructor.
  - intros [|[|[|[|k]]]]; cbn; intuition discriminate.
  - intros r [<-|[<-|[]]]; reflexivity.
Defined.

Definition copied_mu : copied_block copy_key.
Proof.
  refine (@Build_copied_block copy_key
    [Row 1 1 (EPlus (Reference 0) (Constant FBot))]
    [Row 1 1 (EPlus (Reference 2) (Constant FBot)); Row 3 1 (EPlus (Reference 0) (Constant FBot))]
    false _ _ _ _).
  - repeat constructor.
  - repeat constructor.
  - intros [|[|[|[|k]]]]; cbn; intuition discriminate.
  - intros r [<-|[<-|[]]]; reflexivity.
Defined.

Definition mixed_copy_proofs : list tree.
Proof.
  set (bs := [copied_nu;copied_mu]).
  assert (ON : NoDup (map name (original_rows bs))) by (cbn; repeat constructor; cbn; intuition discriminate).
  assert (CN : NoDup (map name (duplicate_rows bs))) by (cbn; repeat constructor; cbn; intuition discriminate).
  assert (OR : Forall row_closed (original_rows bs)) by repeat constructor.
  assert (CR : Forall row_closed (duplicate_rows bs)) by repeat constructor.
  pose proof (@copy_solutions copy_key bs [] [] ON CN OR CR (Forall_nil _) (Forall_nil _)
       (fun _ _ => eq_refl)) as Both.
  exact (flat_map (fun k => [proj1_sig (fst Both k);proj1_sig (snd Both k)]) [0;1;2;3]).
Defined.

(** A greatest fixed point with a genuine back edge. *)
Definition loop_port : port := Port 0 1 0.
Definition loop_present v r := (v =? 0) && (r =? 0).
Definition loop_arena : arena :=
  Arena [loop_port] [0] loop_present (fun _ _ => true) (fun _ _ => 0).
Definition loop_rows r :=
  if r =? 0 then [Row 0 0 (EWith (Constant FOne) (Reference 0))] else [].

Definition loop_data : arena_rows loop_arena.
Proof.
  refine (@Build_arena_rows loop_arena [0] _ _ loop_rows _ _ _ _ _ _).
  - intros e [<-|[]]; now left.
  - repeat constructor. tauto.
  - intros [|r]; cbn; repeat constructor; tauto.
  - intros [|r]; cbn [loop_rows]; repeat constructor.
  - intros [|v] [|r]; cbn; intuition discriminate.
  - intros [|r] v; cbn; tauto.
  - intros [|r] z; cbn; [intros [<-|[]]; reflexivity|intros []].
  - intros [|r]; cbn; repeat constructor.
Defined.

Lemma loop_progress : finite_persistence loop_arena.
Proof.
  apply persistence_from_closed_walks. intros v w W N.
  destruct w as [|e w]; [contradiction|].
  assert (E : e = loop_port).
  { inversion W; subst; cbn in *; intuition congruence. }
  subst e. exists 0,0. repeat split; cbn; auto.
  exists loop_port; cbn; auto.
Qed.

Definition loop_local : port_rule loop_data.
Proof.
  intros v V vals Closed Prem Back. assert (v = 0) by (destruct V as [A|[]]; symmetry; exact A). subst v.
  change (Derivation [FWith FOne (at_value (vals 0) 0)]).
  apply with_derivation with (g:=[]).
  - exists (Leaf ROne [FOne]); apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
  - exact (Prem loop_port (or_introl eq_refl) eq_refl).
Defined.

Definition loop_replay_proof : tree :=
  proj1_sig (@replay_witness loop_arena loop_data loop_local 0 loop_progress (or_introl eq_refl)).

Lemma loop_replay_goal : root loop_replay_proof = [FNu (FWith FOne (FVar 0))].
Proof.
  pose proof (proj1 (proj2_sig (@replay_witness loop_arena loop_data loop_local 0 loop_progress
                    (or_introl eq_refl)))) as W.
  change (Permutation (root loop_replay_proof) [FNu (FWith FOne (FVar 0))]) in W.
  apply Permutation_length_1_inv. symmetry; exact W.
Qed.

Definition nu_example := FNu (FWith FOne (FVar 0)).
Definition nu_equations :=
  [Equation [nu_example] CNu [1];
   Equation [FWith FOne nu_example] (CFin RWith) [2;0];
   Equation [FOne] (CFin ROne) []].

Lemma nu_local : local_check nu_equations 0 = true.
Proof. reflexivity. Qed.
Lemma nu_cutfree : cut_free_system nu_equations.
Proof. apply no_cut_labels; reflexivity. Qed.
Lemma nu_schedule : mask_schedule nu_equations [] [(nu_example,FOne)].
Proof.
  apply (@next_schedule nu_equations nu_example [] [] FOne). exact (initial_schedule nu_equations).
Qed.
Lemma nu_closed_mask : closed_mask [(nu_example,FOne)].
Proof. constructor; [reflexivity|constructor]. Qed.

Definition profile_example_proofs : list tree :=
  [proj1_sig (@full_profile_bound nu_equations 0 nu_local nu_cutfree);
   proj1_sig (@terminal_profile_bound nu_equations 0 [(nu_example,FOne)] (whole nu_equations 0)
       nu_local nu_cutfree nu_schedule nu_closed_mask (@whole_legal nu_equations 0 ltac:(simpl; lia)))].
