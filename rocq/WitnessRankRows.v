(** Group rows by integer priority. Sorting keeps the order within a
    priority, so a blockwise copy theorem applies to the actual solver. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation Sorting.Sorted.
Require Import Kernel CompileEquations EquationBlockCorrect WitnessEquations WitnessCopy
  WitnessProfiles WitnessPriority.
Import ListNotations.
Set Implicit Arguments.

Definition at_rank p := filter (fun r => rank r =? p).
Definition rank_blocks cap rs := flat_map (fun p => at_rank p rs) (seq 0 cap).

Lemma at_rank_in p rs r : In r (at_rank p rs) <-> In r rs /\ rank r = p.
Proof. unfold at_rank; now rewrite filter_In,Nat.eqb_eq. Qed.

Lemma inserted_at_rank p r rs :
  at_rank p (insert_row r rs) = if rank r =? p then r::at_rank p rs else at_rank p rs.
Proof.
  unfold at_rank. induction rs as [|s rs IH]; [reflexivity|].
  cbn [insert_row]. destruct (rank r <=? rank s) eqn:Order; [reflexivity|].
  cbn [filter]. rewrite IH.
  destruct (rank r =? p) eqn:R, (rank s =? p) eqn:Q; try reflexivity.
  apply Nat.leb_gt in Order. apply Nat.eqb_eq in R,Q. lia.
Qed.

Lemma sorted_at_rank rs p : at_rank p (sort_rows rs) = at_rank p rs.
Proof. induction rs as [|r rs IH]; [reflexivity|]. cbn [sort_rows]; now rewrite inserted_at_rank,IH. Qed.

Lemma insert_row_order r rs : StronglySorted (fun v w => rank v <= rank w) rs ->
  StronglySorted (fun v w => rank v <= rank w) (insert_row r rs).
Proof.
  induction 1 as [|s rs Sorted IH Bounds]; cbn [insert_row]; [repeat constructor|].
  destruct (rank r <=? rank s) eqn:B.
  - apply Nat.leb_le in B. constructor; [now constructor|]. constructor; [exact B|].
    apply Forall_forall. intros t T. exact (Nat.le_trans _ _ _ B (proj1 (Forall_forall _ _) Bounds t T)).
  - apply Nat.leb_gt in B. constructor; [exact IH|].
    eapply Permutation_Forall; [apply insert_row_permutation|]. now constructor; [lia|].
Qed.

Lemma sort_rows_order rs : StronglySorted (fun v w => rank v <= rank w) (sort_rows rs).
Proof. induction rs; cbn [sort_rows]; [constructor|now apply insert_row_order]. Qed.

Lemma rank_order_strict rs :
  NoDup (map rank rs) -> StronglySorted (fun r s => rank r <= rank s) rs ->
  StronglySorted (fun r s => rank r < rank s) rs.
Proof.
  intros N S; induction S as [|r rs S IH Upper]; [constructor|].
  inversion N as [|? ? Lower D]; subst. constructor; [now apply IH|].
  apply Forall_forall. intros v V. pose proof (proj1 (Forall_forall _ _) Upper v V) as Le.
  assert (Not : rank r <> rank v) by (intro E; apply Lower; rewrite E; now apply in_map).
  cbv beta in Le |- *; lia.
Qed.

Lemma equal_rank_buckets rs ts :
  StronglySorted (fun r s => rank r <= rank s) rs ->
  StronglySorted (fun r s => rank r <= rank s) ts ->
  (forall p, at_rank p rs = at_rank p ts) -> rs = ts.
Proof.
  revert ts. induction rs as [|r rs IH]; intros [|t ts] SR ST Buckets; [reflexivity| | |].
  - specialize (Buckets (rank t)); unfold at_rank in Buckets; cbn [filter] in Buckets.
    now rewrite Nat.eqb_refl in Buckets.
  - specialize (Buckets (rank r)); unfold at_rank in Buckets; cbn [filter] in Buckets.
    now rewrite Nat.eqb_refl in Buckets.
  - inversion SR as [|? ? S L]; subst. inversion ST as [|? ? T R]; subst.
    assert (Rt : In r (t::ts)).
    { assert (H : In r (at_rank (rank r) (r::rs))) by (apply at_rank_in; split; [now left|reflexivity]).
      rewrite Buckets in H. now apply at_rank_in in H as [H _]. }
    assert (Tr : In t (r::rs)).
    { assert (H : In t (at_rank (rank t) (t::ts))) by (apply at_rank_in; split; [now left|reflexivity]).
      rewrite <- Buckets in H. now apply at_rank_in in H as [H _]. }
    assert (Eq : rank r = rank t).
    { apply Nat.le_antisymm.
      - destruct Tr as [<-|V]; [lia|exact (proj1 (Forall_forall _ _) L t V)].
      - destruct Rt as [<-|V]; [lia|exact (proj1 (Forall_forall _ _) R r V)]. }
    assert (Same : r = t).
    { specialize (Buckets (rank t)); unfold at_rank at 1 2 in Buckets.
      cbn [filter] in Buckets; rewrite Eq,!Nat.eqb_refl in Buckets. congruence. }
    subst t; f_equal. apply IH; [exact S|exact T|].
    intro p; specialize (Buckets p). unfold at_rank at 1 2 in Buckets; cbn [filter] in Buckets.
    unfold at_rank. destruct (rank r =? p); congruence.
Qed.

Lemma sorted_blocks ns rs :
  StronglySorted lt ns -> StronglySorted (fun r s => rank r <= rank s) (flat_map (fun p => at_rank p rs) ns).
Proof.
  induction 1 as [|p ps Sorted IH S]; cbn [flat_map]; [constructor|].
  assert (Rank : forall x, In x (at_rank p rs) -> rank x = p) by (intros x X; now apply at_rank_in in X as [_ X]).
  revert Rank. generalize (at_rank p rs) as block.
  intros block Same. induction block as [|r block IHb]; [exact IH|].
  constructor.
  - apply IHb. intros x X. apply Same; now right.
  - apply Forall_forall. intros x I. rewrite (Same r (or_introl eq_refl)).
    apply in_app_or in I as [I|I].
    + rewrite (Same x (or_intror I)); lia.
    + apply in_flat_map in I as [q [Q I]].
      apply at_rank_in in I as [_ ->]. pose proof (proj1 (Forall_forall _ _) S q Q); lia.
Qed.

Lemma sorted_seq start n : StronglySorted lt (seq start n).
Proof.
  revert start; induction n as [|n IH]; intro start; cbn [seq]; [constructor|].
  constructor; [apply IH|]. apply Forall_forall. intros x X; apply in_seq in X; lia.
Qed.

Lemma filter_block ns rs p : NoDup ns ->
  at_rank p (flat_map (fun q => at_rank q rs) ns) = if in_dec Nat.eq_dec p ns then at_rank p rs else [].
Proof.
  intro N; induction N as [|q ns Not N IH]; [reflexivity|].
  cbn [flat_map]. unfold at_rank at 1; rewrite filter_app. fold (at_rank p (flat_map (fun q => at_rank q rs) ns)).
  rewrite IH.
  destruct (Nat.eq_dec q p) as [->|D].
  - assert (Same : filter (fun r => rank r =? p) (at_rank p rs) = at_rank p rs).
    { apply forallb_filter_id. unfold at_rank. apply forallb_filter. }
    rewrite Same. destruct (in_dec Nat.eq_dec p ns); [contradiction|].
    destruct (in_dec Nat.eq_dec p (p::ns)); [now rewrite app_nil_r|exfalso; auto with datatypes].
  - assert (E : filter (fun r => rank r =? p) (at_rank q rs) = []).
    { transitivity (filter (fun _ : row => false) (at_rank q rs)); [|apply filter_false].
      apply filter_ext_in. intros r R. apply at_rank_in in R as [_ Eq]. rewrite Eq. now apply Nat.eqb_neq. }
    rewrite E; cbn [app]. destruct (in_dec Nat.eq_dec p ns), (in_dec Nat.eq_dec p (q::ns)); auto.
    + exfalso; apply n; now right.
    + exfalso; destruct i as [E'|I]; contradiction.
Qed.

Lemma sort_rows_blocks cap rs : (forall r, In r rs -> rank r < cap) ->
  sort_rows rs = rank_blocks cap rs.
Proof.
  intro B. apply equal_rank_buckets; [apply sort_rows_order|apply sorted_blocks,sorted_seq|].
  intro p; rewrite sorted_at_rank. unfold rank_blocks. rewrite filter_block by apply seq_NoDup.
  destruct (in_dec Nat.eq_dec p (seq 0 cap)) as [I|I]; [reflexivity|].
  unfold at_rank. transitivity (filter (fun _ : row => false) rs); [|apply filter_false].
  apply filter_ext_in. intros r R; apply Nat.eqb_neq. intro E; apply I,in_seq; subst; split; [lia|auto].
Qed.

Print Assumptions sort_rows_blocks.

Lemma sort_ordered_identity rs :
  StronglySorted (fun r s => rank r <= rank s) rs -> sort_rows rs = rs.
Proof.
  induction 1 as [|r [|s rs] Sorted IH Bounds]; [reflexivity|reflexivity|].
  cbn [sort_rows]. change (insert_row r (sort_rows (s::rs)) = r::s::rs).
  rewrite IH. cbn [insert_row].
  assert (Le := Forall_inv Bounds).
  now rewrite (proj2 (Nat.leb_le _ _) Le).
Qed.
