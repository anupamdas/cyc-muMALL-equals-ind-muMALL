(** Native example that runs an actual one-step masking comparison on
    cyclic equations. The test uses the precise finite persistence check. *)
From Coq Require Import List.
Require Import Kernel Equations ProofBuild ProofBuildCorrect EquationBlockCorrect
  MarkedProfiles MaskSyntax WitnessEquations WitnessProfiles WitnessFull WitnessSimulation
  WitnessCharts WitnessCompareGraph WitnessArena WitnessUnfoldPort WitnessComparison.
Import ListNotations.

Definition greatest_loop_formula := FNu (FVar 0).
Definition greatest_loop_system := [Equation [greatest_loop_formula] CNu [0]].
Definition greatest_loop_mark := whole greatest_loop_system 0.

Lemma greatest_loop_local : local_check greatest_loop_system 0 = true.
Proof. reflexivity. Qed.
Lemma greatest_loop_cut_free : cut_free_system greatest_loop_system.
Proof. apply no_cut_labels; reflexivity. Qed.
Lemma greatest_loop_mark_legal : legal_mark greatest_loop_system greatest_loop_mark.
Proof. apply whole_legal; auto with arith. Qed.
Lemma greatest_loop_live : nonempty greatest_loop_mark = true.
Proof. reflexivity. Qed.
Lemma greatest_loop_fresh : ~ In greatest_loop_formula (keys []).
Proof. intros []. Qed.

Definition arrow_top a (C : scoped 0 a = true) : Arrow a FTop.
Proof.
  exists (reorder [dual a;FTop] (Leaf RTop [FTop;dual a])).
  apply reorder_correct. eapply certifies_change; [apply Permutation.perm_swap|].
  apply certifies_as_perm,checked_leaf; [cbn [closed_seq forallb scoped]; now rewrite Substitution.scoped_dual,C|apply sTop].
Defined.

Definition native_comparison (F : monitor_finiteness) : option tree.
Proof.
  set (C := @make_setup greatest_loop_system 0 [] greatest_loop_formula FTop greatest_loop_mark
      greatest_loop_local F greatest_loop_mark_legal).
  set (graph := @make_comparison_graph greatest_loop_system C 0 greatest_loop_local greatest_loop_fresh).
  assert (Birth : @birth_proofs greatest_loop_system C).
  { intros k K. apply arrow_top,closed_value. constructor. }
  assert (Lift : Arrow (mask [] greatest_loop_formula) FTop) by (apply arrow_top; reflexivity).
  exact (option_map (@proj1_sig tree _)
      (@compare_after_check greatest_loop_system C graph 0 greatest_loop_local greatest_loop_fresh
        (Forall_nil _) eq_refl greatest_loop_cut_free greatest_loop_live Lift Birth)).
Defined.

Require Import CutResource WitnessCutFreeProgress.

Definition branching_loop_formula := FNu (FWith FOne (FVar 0)).
Definition branching_loop_system :=
  [Equation [branching_loop_formula] CNu [1];
   Equation [FWith FOne branching_loop_formula] (CFin RWith) [2;0];
   Equation [FOne] (CFin ROne) []].

Example branching_loop_well_formed : local_check branching_loop_system 0 = true.
Proof. vm_compute; reflexivity. Qed.

Definition mixed_loop_formula := FNu (FMu (FWith FOne (FVar 1))).
Definition mixed_loop_system :=
  [Equation [mixed_loop_formula] CNu [1];
   Equation [FMu (FWith FOne mixed_loop_formula)] (CFin RMu) [2];
   Equation [FWith FOne mixed_loop_formula] (CFin RWith) [3;0];
   Equation [FOne] (CFin ROne) []].

Example mixed_loop_well_formed : local_check mixed_loop_system 0 = true.
Proof. vm_compute; reflexivity. Qed.

Definition cut_loop_system :=
  [Equation [greatest_loop_formula] CNu [1];
   Equation [greatest_loop_formula] (CFin (RCut 1 FBot)) [2;3];
   Equation [FBot;greatest_loop_formula] (CFin RBot) [0];
   Equation [FOne] (CFin ROne) []].

Definition expanded_cut_loop :=
  cut_resource_system cut_loop_system (fresh_generators cut_loop_system (cut_formulas cut_loop_system)).

Example cut_loop_well_formed : local_check cut_loop_system 0 = true.
Proof. vm_compute; reflexivity. Qed.
