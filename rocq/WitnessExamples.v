(** A mixed-priority example for native extraction of the proof terms. *)
From Coq Require Import List.
Require Import Kernel CompileEquations EquationSolverCorrect EquationBlockCorrect WitnessPin.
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
