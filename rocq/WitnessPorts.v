(** Local proofs work with arbitrary values of continuing premise rows.
    These operations assemble the binary rules and the two kinds of
    blocked principal step. *)
From Coq Require Import List Sorting.Permutation.
Require Import Kernel ProofBuild ProofBuildCorrect WitnessEquations WitnessCoinduction.
Import ListNotations.
Set Implicit Arguments.

Definition derive_par a b g (P : Derivation (a::b::g)) : Derivation (FPar a b::g) :=
  exist _ (intro_par a b (proj1_sig P)) (intro_par_correct (proj2_sig P)).

Definition derive_bot g (P : Derivation g) : Derivation (FBot::g) :=
  exist _ (intro_bot (proj1_sig P)) (intro_bot_correct (proj2_sig P)).

Definition tensor_derivation a b g h (P : Derivation (a::g)) (Q : Derivation (b::h)) :
  Derivation (FTensor a b::g++h) :=
  exist _ (intro_tensor a b (proj1_sig P) (proj1_sig Q))
    (intro_tensor_correct (proj2_sig P) (proj2_sig Q)).

Definition with_derivation a b g (P : Derivation (a::g)) (Q : Derivation (b::g)) :
  Derivation (FWith a b::g) :=
  exist _ (intro_with a b (proj1_sig P) (proj1_sig Q))
    (intro_with_correct (proj2_sig P) (proj2_sig Q)).

Definition merge_pars {A} (xs : list A) l r g :
  Derivation (map l xs++map r xs++g) ->
  Derivation (map (fun i => FPar (l i) (r i)) xs++g).
Proof.
  revert g; induction xs as [|i xs IH]; intros g P; [exact P|]. cbn [map app] in *.
  apply exchange_derivation with
    (g:=map (fun j => FPar (l j) (r j)) xs ++ FPar (l i) (r i)::g).
  { symmetry; apply Permutation_middle. }
  apply IH. rewrite app_assoc.
  apply exchange_derivation with (g:=FPar (l i) (r i)::(map l xs++map r xs)++g).
  { apply Permutation_middle. }
  rewrite <- app_assoc. apply derive_par.
  apply exchange_derivation with (g:=l i::map l xs++r i::map r xs++g).
  - constructor. symmetry; apply Permutation_middle.
  - exact P.
Defined.

Definition port_tensor {A} (side : list A) a b l r
    (P : Derivation (a::map l side)) (Q : Derivation (b::map r side)) :
    Derivation (FTensor a b :: map (fun i => FPar (l i) (r i)) side).
Proof.
  apply exchange_derivation with (g:=map (fun i => FPar (l i) (r i)) side ++ [FTensor a b]);
    [symmetry; apply perm_last|].
  apply merge_pars. apply exchange_derivation with (g:=FTensor a b::map l side++map r side).
  - rewrite app_assoc; apply perm_last.
  - exact (tensor_derivation P Q).
Defined.

Definition left_injection a b (A : scoped 0 a = true) (B : scoped 0 b = true) : Arrow a (FPlus a b).
Proof.
  exists (reorder [dual a;FPlus a b] (intro_plus true a b (identity_on a))).
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply intro_plus_correct; [exact A|exact B|].
  eapply certifies_change; [apply perm_swap|now apply certifies_as_perm,identity_correct].
Defined.

Definition right_injection a b (A : scoped 0 a = true) (B : scoped 0 b = true) : Arrow b (FPlus a b).
Proof.
  exists (reorder [dual b;FPlus a b] (intro_plus false a b (identity_on b))).
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply intro_plus_correct; [exact A|exact B|].
  eapply certifies_change; [apply perm_swap|now apply certifies_as_perm,identity_correct].
Defined.

Definition port_with {A} (side : list A) a b l r
    (P : Derivation (a::map l side)) (Q : Derivation (b::map r side)) :
    Derivation (FWith a b :: map (fun i => FPlus (l i) (r i)) side).
Proof.
  assert (L : forall i, In i side -> scoped 0 (l i) = true).
  { intros i I. apply (@formula_in_certified (a::map l side) (proj1_sig P));
      [right; now apply in_map|exact (proj2_sig P)]. }
  assert (R : forall i, In i side -> scoped 0 (r i) = true).
  { intros i I. apply (@formula_in_certified (b::map r side) (proj1_sig Q));
      [right; now apply in_map|exact (proj2_sig Q)]. }
  apply with_derivation.
  - apply exchange_derivation with (g:=map (fun i => FPlus (l i) (r i)) side++[a]);
      [symmetry; apply perm_last|].
    apply rewrite_derivations with (f:=l); [intros i I; apply left_injection; auto|].
    eapply exchange_derivation; [apply perm_last|exact P].
  - apply exchange_derivation with (g:=map (fun i => FPlus (l i) (r i)) side++[b]);
      [symmetry; apply perm_last|].
    apply rewrite_derivations with (f:=r); [intros i I; apply right_injection; auto|].
    eapply exchange_derivation; [apply perm_last|exact Q].
Defined.

Definition port_birth body a rest g (P : Arrow body a) (Q : Derivation (body::rest::g)) :
    Derivation (FPar a rest::g) := derive_par (rewrite_derivation P Q).

Definition port_blocked a u v g (A : scoped 0 a = true) (P : Derivation (u::v::g)) :
    Derivation (FTensor (dual a) u::FPar a v::g).
Proof.
  assert (I := exist (fun p => certifies_perm [dual a;a] p) (identity_on a)
                 (certifies_as_perm (identity_correct a A))).
  set (Q := tensor_derivation I P).
  apply exchange_derivation with (g:=FPar a v::FTensor (dual a) u::g); [apply perm_swap|].
  apply derive_par. apply exchange_derivation with (g:=FTensor (dual a) u::a::v::g).
  - exact (@Permutation_middle formula [a;v] g (FTensor (dual a) u)).
  - exact Q.
Defined.

Print Assumptions port_tensor.
Print Assumptions port_with.
Print Assumptions port_birth.
Print Assumptions port_blocked.
