(** An occurrence in the carried context does not cross the resource
    unfolding. Only its position changes when the resource is duplicated. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges ProofBuild ProofBuildCorrect CutResource
  WitnessCutRules WitnessFragmentPaths.
Import ListNotations.
Set Implicit Arguments.

Definition side_slot (g : sequent) i := 0 < i < S (length g).

Section ContextFlows.
Context (G : system) (cuts : list formula).
Local Notation flow := (prefix_flow G cuts).
Local Notation seq_of := (fragment_seq G cuts).
Local Notation Good := (local_fragment G cuts).
Local Notation Q := (resource cuts).

Lemma side_flow_trans a b c g :
  flow a b (side_slot g) (fun n => n) ->
  flow b c (side_slot g) (fun n => n) ->
  flow a c (side_slot g) (fun n => n).
Proof. intros A B. eapply flow_compose; [exact A|exact B|auto]. Qed.

Lemma plus_left_side a b g d : seq_of d = a::g ->
  flow (unary RPlusL (FPlus a b::g) d) d (side_slot g) (fun n => n).
Proof.
  intro E. apply flow_link. intros [|i] [Pos Small]; [lia|]. cbn beta.
  rewrite E.
  split; [exact Small|].
  unfold cyclic_parent. cbn [cyclic_premises premises label lhs nth_error length].
  rewrite (proj2 (Nat.ltb_lt _ _) Small). split; reflexivity.
Qed.

Lemma plus_right_side a b g d : seq_of d = b::g ->
  flow (unary RPlusR (FPlus a b::g) d) d (side_slot g) (fun n => n).
Proof.
  intro E. apply flow_link. intros [|i] [Pos Small]; [lia|]. cbn beta.
  rewrite E. split; [exact Small|].
  unfold cyclic_parent. cbn [cyclic_premises premises label lhs nth_error length].
  rewrite (proj2 (Nat.ltb_lt _ _) Small). split; reflexivity.
Qed.

Lemma par_side a b g d : seq_of d = a::b::g ->
  flow (unary RPar (FPar a b::g) d) d (side_slot g) S.
Proof.
  intro E. apply flow_link. intros [|i] [Pos Small]; [lia|].
  rewrite E.
  assert (B : S (S i) < S (S (length g))) by lia. split; [exact B|].
  unfold cyclic_parent. cbn [cyclic_premises premises label lhs nth_error length].
  rewrite (proj2 (Nat.ltb_lt _ _) B). split; reflexivity.
Qed.

Lemma unfold_side g d : closed_seq cuts = true ->
  seq_of d = FPlus FBot (FPlus (join_list (tokens cuts)) (FPar Q Q))::g ->
  flow (unfold_resource cuts g d) d (side_slot g) (fun n => n).
Proof.
  intros C E. apply flow_link. intros [|i] [Pos Small]; [lia|]. cbn beta.
  rewrite E. split; [exact Small|].
  unfold cyclic_parent. cbn [cyclic_premises premises label lhs nth_error].
  change ((if S i <? length (inst (resource_body (join_list (tokens cuts))) Q::g)
           then Some (S i) else None) = Some (S i) /\
    occurrence_event (Equation (Q::g) (CFin RMu) []) (S i) = None).
  rewrite resource_instance by exact C. cbn [length].
  rewrite (proj2 (Nat.ltb_lt _ _) Small). split; reflexivity.
Qed.

Lemma select_token_side a fs g d : In a fs -> seq_of d = a::g -> Good d ->
  flow (select_token a fs g d) d (side_slot g) (fun n => n).
Proof.
  induction fs as [|x [|y ys] IH]; intros I Seq D; [contradiction|apply flow_identity|].
  cbn [select_token]. destruct (formula_eqb a x) eqn:E.
  - apply formula_eqb_spec in E as ->. now apply plus_left_side.
  - assert (A : In a (y::ys)).
    { destruct I as [<-|A]; [now rewrite formula_eqb_refl in E|exact A]. }
    change (flow (unary RPlusR (FPlus x (join_list (y::ys))::g)
      (select_token a (y::ys) g d)) d (side_slot g) (fun n => n)).
    destruct (@select_token_fragment G cuts a (y::ys) g d A Seq D) as [Seq1 _].
    eapply side_flow_trans; [now apply plus_right_side|now apply IH].
Qed.

Lemma spend_side a g d :
  closed_seq cuts = true -> In a cuts -> seq_of d = FTensor a (dual a)::g -> Good d ->
  flow (spend cuts a g d) d (side_slot g) (fun n => n).
Proof.
  intros C I Seq D. unfold spend.
  eapply side_flow_trans; [apply unfold_side; [exact C|reflexivity]|].
  eapply side_flow_trans; [apply plus_right_side; reflexivity|].
  assert (J : In (FTensor a (dual a)) (tokens cuts)).
  { unfold tokens; apply in_map_iff; now exists a. }
  destruct (@select_token_fragment G cuts (FTensor a (dual a)) (tokens cuts) g d J Seq D) as [Seq1 _].
  eapply side_flow_trans; [now apply plus_left_side|now apply select_token_side].
Qed.

Lemma split_side g d :
  closed_seq cuts = true -> seq_of d = Q::Q::g ->
  flow (split_resource cuts g d) d (side_slot g) S.
Proof.
  intros C E. unfold split_resource.
  eapply flow_compose with (f:=fun n => n) (g:=S).
  - apply unfold_side; [exact C|reflexivity].
  - eapply flow_compose with (f:=fun n => n) (g:=S).
    + apply plus_right_side; reflexivity.
    + eapply flow_compose with (f:=fun n => n) (g:=S).
      * apply plus_right_side; reflexivity.
      * now apply par_side.
      * auto.
    + auto.
  - auto.
Qed.

End ContextFlows.

Print Assumptions spend_side.
Print Assumptions split_side.
