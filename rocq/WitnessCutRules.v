(** Check the local inferences of the cut expansion before assigning indices
    to its nodes. A hole stands for the old conclusion with one resource. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations ProofBuild ProofBuildCorrect Substitution ParityMonitor
  CutResource CutDischargeCorrect.
Import ListNotations.
Set Implicit Arguments.

Section Fragments.
Context (G : system) (cuts : list formula).
Local Notation Q := (resource cuts).
Local Notation seq_of := (fragment_seq G cuts).

Fixpoint local_fragment d : Prop :=
  match d with
  | Hole i => i < length G
  | FLeaf r g => cyclic_step r g []
  | FUnary r g p => cyclic_step r g [seq_of p] /\ local_fragment p
  | FBinary r g p q => cyclic_step r g [seq_of p;seq_of q] /\ local_fragment p /\ local_fragment q
  end.

Lemma exchanges_fragment g l a r d : seq_of d = g++l++a::r -> local_fragment d ->
  seq_of (exchanges G cuts (length g) (length l) d) = g++a::l++r /\
  local_fragment (exchanges G cuts (length g) (length l) d).
Proof.
  revert r d. induction l as [|x l IH] using rev_ind; intros r d E Good.
  - cbn [length exchanges app] in *; auto.
  - replace (length (l++[x])) with (S (length l)) by (rewrite length_app; cbn; lia).
    cbn [exchanges].
    assert (S : seq_of d = (g++l)++x::a::r).
    { rewrite E,<- !app_assoc. reflexivity. }
    replace (length g+length l) with (length (g++l)) by now rewrite length_app.
    rewrite S,adjacent_at.
    replace ((l++[x])++r) with (l++x::r) by (rewrite <- app_assoc; reflexivity).
    apply IH.
    + cbn [fragment_seq]. now rewrite <- app_assoc.
    + cbn [local_fragment]. split; [|exact Good]. rewrite S.
      apply csFinite; [discriminate|constructor].
Qed.

Lemma order_from_fragment wanted g tail d :
  Permutation tail wanted -> seq_of d = g++tail -> local_fragment d ->
  seq_of (order_from G cuts (length g) wanted d) = g++wanted /\
  local_fragment (order_from G cuts (length g) wanted d).
Proof.
  revert g tail d. induction wanted as [|a wanted IH]; intros g tail d Perm E Good.
  - apply Permutation_sym,Permutation_nil in Perm as ->. auto.
  - assert (I : In a tail) by (eapply Permutation_in; [symmetry; exact Perm|now left]).
    destruct (seek_split a tail I) as [l [r [-> Seek]]].
    cbn [order_from]. rewrite E,split_rest,Seek.
    assert (Remaining : Permutation (l++r) wanted).
    { apply Permutation_cons_inv with (a:=a).
      transitivity (l++a::r); [apply Permutation_middle|exact Perm]. }
    pose proof (@exchanges_fragment g l a r d E Good) as [Root Checked].
    replace (g++a::l++r) with ((g++[a])++(l++r)) in Root by now rewrite <- app_assoc.
    replace (S (length g)) with (length (g++[a])) by (rewrite length_app; cbn; lia).
    pose proof (@IH (g++[a]) (l++r) _ Remaining Root Checked) as [Out GoodOut].
    rewrite <- app_assoc in Out. exact (conj Out GoodOut).
Qed.

Lemma order_fragment wanted d :
  Permutation (seq_of d) wanted -> local_fragment d ->
  seq_of (order G cuts wanted d) = wanted /\ local_fragment (order G cuts wanted d).
Proof. intros E D. exact (@order_from_fragment wanted [] _ d E eq_refl D). Qed.

Lemma resource_instance : closed_seq cuts = true ->
  inst (resource_body (join_list (tokens cuts))) Q =
  FPlus FBot (FPlus (join_list (tokens cuts)) (FPar Q Q)).
Proof.
  intro C. pose proof (join_list_closed _ (tokens_closed cuts C)) as J.
  unfold inst. cbn [resource_body subst_closed]. now rewrite subst_closed_id by exact J.
Qed.

Lemma discard_fragment g d : closed_seq cuts = true -> seq_of d = g -> local_fragment d ->
  seq_of (discard cuts g d) = Q::g /\ local_fragment (discard cuts g d).
Proof.
  intros C E D. split; [reflexivity|].
  unfold discard,unfold_resource,unary. cbn [local_fragment fragment_seq]. rewrite E.
  repeat split; try exact D; apply csFinite; try discriminate.
  - unfold resource at 1. rewrite <- resource_instance by exact C. constructor.
  - constructor.
  - constructor.
Qed.

Lemma split_resource_fragment g d : closed_seq cuts = true -> seq_of d = Q::Q::g -> local_fragment d ->
  seq_of (split_resource cuts g d) = Q::g /\ local_fragment (split_resource cuts g d).
Proof.
  intros C E D. split; [reflexivity|].
  unfold split_resource,unfold_resource,unary. cbn [local_fragment fragment_seq]. rewrite E.
  repeat split; try exact D; apply csFinite; try discriminate.
  - unfold resource at 1. rewrite <- resource_instance by exact C. constructor.
  - constructor.
  - constructor.
  - constructor.
Qed.

Lemma select_token_fragment a fs g d : In a fs -> seq_of d = a::g -> local_fragment d ->
  seq_of (select_token a fs g d) = join_list fs::g /\ local_fragment (select_token a fs g d).
Proof.
  revert d. induction fs as [|x [|y fs] IH]; intros d I E D; [contradiction| |].
  - destruct I as [<-|[]]. exact (conj E D).
  - cbn [select_token join_list]. destruct (formula_eqb a x) eqn:S.
    + apply formula_eqb_spec in S as <-. cbn [unary fragment_seq local_fragment].
      split; [reflexivity|]. split; [|exact D]. rewrite E. apply csFinite; [discriminate|constructor].
    + assert (Member : In a (y::fs)).
      { destruct I as [<-|I]; [now rewrite formula_eqb_refl in S|exact I]. }
      destruct (IH d Member E D) as [Root Checked]. cbn [unary fragment_seq local_fragment].
      split; [reflexivity|]. split; [|exact Checked].
      change (cyclic_step (CFin RPlusR) (FPlus x (join_list (y::fs))::g)
        [seq_of (select_token a (y::fs) g d)]).
      rewrite Root. apply csFinite; [discriminate|constructor].
Qed.

Lemma spend_fragment a g d : closed_seq cuts = true -> In a cuts ->
  seq_of d = FTensor a (dual a)::g -> local_fragment d ->
  seq_of (spend cuts a g d) = Q::g /\ local_fragment (spend cuts a g d).
Proof.
  intros C A E D. split; [reflexivity|].
  assert (I : In (FTensor a (dual a)) (tokens cuts)) by (unfold tokens; apply in_map_iff; now exists a).
  pose proof (@select_token_fragment _ _ _ _ I E D) as [Root Good].
  unfold spend,unfold_resource,unary. cbn [local_fragment fragment_seq]. rewrite Root.
  repeat split; try exact Good; apply csFinite; try discriminate.
  - unfold resource at 1. rewrite <- resource_instance by exact C. constructor.
  - constructor.
  - constructor.
Qed.

End Fragments.

Print Assumptions order_fragment.
Print Assumptions split_resource_fragment.
Print Assumptions spend_fragment.
