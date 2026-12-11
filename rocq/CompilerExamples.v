(** Exercise the full construction even on inputs where graph replay can
    already produce a shorter proof. *)
From Coq Require Import List.
Require Import Kernel Equations DirectedConversion CutResource.
Import ListNotations.

Definition mixed_return : system :=
  let a := FNu (FMu (FVar 1)) in
  [Equation [a] CNu [1]; Equation [FMu a] (CFin RMu) [0]].

Definition exchange_return : system :=
  let a := FNu (FVar 0) in
  [Equation [a;a] CNu [1]; Equation [a;a] (CFin (REx 0)) [0]].

Definition cut_cycle : system :=
  let a := FNu (FVar 0) in
  [Equation [a] CNu [1];
   Equation [a] (CFin (RCut 0 FOne)) [2;3];
   Equation [FOne] (CFin ROne) [];
   Equation [FBot;a] (CFin RBot) [0]].

(** The progressing occurrence starts at the cut premise. *)
Definition cut_to_cycle : system :=
  let a := FNu (FVar 0) in
  [Equation [a] (CFin (RCut 0 a)) [1;2];
   Equation [a] CNu [1];
   Equation [dual a;a] (CFin RAx) []].

Example full_construction_with :
  option_map check (manuscript_convert stream_equations 0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example full_construction_mixed :
  option_map check (manuscript_convert mixed_return 0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example full_construction_exchange :
  option_map check (manuscript_convert exchange_return 0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example cut_resource_local :
  let gs := fresh_generators cut_cycle (cut_formulas cut_cycle) in
  local_check (cut_resource_system cut_cycle gs) 0 = true /\
  check (discharge gs) = true.
Proof. vm_compute. split; reflexivity. Qed.
