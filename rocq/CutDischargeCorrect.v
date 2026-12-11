(** The resource used to eliminate cyclic cuts has a finitary dual proof. *)
From Coq Require Import List Bool Arith.PeanoNat Sorting.Permutation.
Require Import Kernel Substitution ProofBuild ProofBuildCorrect CutResource.
Import ListNotations.
Set Implicit Arguments.

Lemma tokens_closed cuts : closed_seq cuts = true -> closed_seq (tokens cuts) = true.
Proof.
  induction cuts as [|a rest IH]; [reflexivity|].
  rewrite closed_cons; intros [A R].
  change (closed_seq (FTensor a (dual a)::tokens rest) = true).
  apply closed_cons; split; [cbn [scoped]; now rewrite scoped_dual,A|now apply IH].
Qed.

Lemma token_duals_correct cuts : closed_seq cuts = true ->
  certifies_perm [dual (join_list (tokens cuts))] (token_duals cuts).
Proof.
  induction cuts as [|a rest IH].
  - intro C. apply certifies_as_perm,checked_leaf; [reflexivity|apply sTop].
  - rewrite closed_cons. intros [A R].
    assert (P : certifies_perm [FPar (dual a) a]
                   (intro_par (dual a) a (identity_on a))).
    { apply intro_par_correct,certifies_as_perm. now apply identity_correct. }
    destruct rest as [|b rest].
    + cbn [tokens map join_list token_duals dual]. rewrite dual_involutive. exact P.
    + specialize (IH R).
      change (certifies_perm [FWith (dual (FTensor a (dual a)))
                    (dual (join_list (tokens (b::rest))))]
                 (intro_with (dual (FTensor a (dual a)))
                    (dual (join_list (tokens (b::rest))))
                    (intro_par (dual a) a (identity_on a)) (token_duals (b::rest)))).
      apply intro_with_correct; [|exact IH].
      cbn [dual]. now rewrite dual_involutive.
Qed.

Lemma resource_one_correct : certifies_perm [FOne] (Leaf ROne [FOne]).
Proof. apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne]. Qed.

Theorem discharge_correct cuts : closed_seq cuts = true ->
  certifies_perm [dual (resource cuts)] (discharge cuts).
Proof.
  intro C. pose proof (join_list_closed _ (tokens_closed cuts C)) as J.
  set (j := join_list (tokens cuts)) in *.
  unfold discharge,resource. fold j.
  apply (@cut_on_correct FOne [] [FNu (dual (resource_body j))]);
    [exact resource_one_correct|].
  apply certifies_as_perm,coind_tree_correct.
  - rewrite scoped_dual. assert (S : scoped 1 j = true).
    { eapply scoped_weaken; [apply Nat.le_0_l|exact J]. }
    cbn [resource_body scoped]. now rewrite S.
  - assert (S : scoped 0 (dual j) = true) by now rewrite scoped_dual.
    unfold entailment_permutation,inst. cbn [resource_body dual subst_closed].
    rewrite subst_closed_id by exact S.
    apply intro_bot_correct,intro_with_correct; [exact resource_one_correct|].
    apply intro_with_correct; [exact (token_duals_correct cuts C)|].
    exact (@intro_tensor_correct FOne FOne [] [] _ _ resource_one_correct resource_one_correct).
Qed.

Theorem remove_resource_correct cuts g p : closed_seq cuts = true ->
  certifies_perm (g ++ [resource cuts]) p ->
  certifies g (reorder g (cut_on (resource cuts) p (discharge cuts))).
Proof.
  intros C P. apply reorder_correct. rewrite <- (app_nil_r g) at 1.
  apply cut_on_correct; [|now apply discharge_correct].
  eapply certifies_change; [symmetry; apply perm_last|exact P].
Qed.
