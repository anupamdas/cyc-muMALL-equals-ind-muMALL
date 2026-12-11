(** A mixed-priority example for native extraction of the proof terms. *)
From Coq Require Import List.
Require Import Kernel CompileEquations EquationSolverCorrect EquationBlockCorrect WitnessPin WitnessCopy.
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
