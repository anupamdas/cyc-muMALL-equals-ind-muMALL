(** Build a grouped copy in the order used by persistence replay. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation Sorting.Sorted.
Require Import Kernel CompileEquations EquationBlockCorrect EquationSolverCorrect EquationPinCorrect
  WitnessPriority WitnessBlocks WitnessCopy WitnessEquations WitnessLocal WitnessRankRows.
Import ListNotations.
Set Implicit Arguments.

Lemma filtered_names_nodup rs f : NoDup (map name rs) -> NoDup (map name (filter f rs)).
Proof.
  induction rs as [|x xs IH]; [constructor|].
  inversion 1 as [|? ? N D]; subst. cbn [filter].
  destruct (f x); [|now apply IH]. cbn [map]. constructor; [|now apply IH].
  intro I. apply in_map_iff in I as [y [E I]]. apply filter_In in I as [I _].
  apply N. rewrite <- E; now apply in_map.
Qed.

Section Buckets.
Context (width cap : nat) (priority : nat -> nat) (kept : nat -> bool) (body : nat -> expr).
Context (original : list row) (pi : nat -> nat).

Definition key_copy v := Row v (refine_rank width (priority v) v) (body v).
Definition allowed p v := kept v && (priority v =? p).
Definition copies_of p := map key_copy (filter (allowed p) (seq 0 width)).
Definition copies_on ps := flat_map copies_of ps.
Definition all_copied := copies_on (seq 0 cap).

Lemma copies_of_names p : map name (copies_of p) = filter (allowed p) (seq 0 width).
Proof. unfold copies_of. now rewrite map_map,map_id. Qed.

Lemma copy_member p v :
  In v (map name (copies_of p)) <-> v < width /\ kept v = true /\ priority v = p.
Proof.
  rewrite copies_of_names,filter_In,in_seq. unfold allowed. rewrite andb_true_iff,Nat.eqb_eq.
  split; [intros [[_ I] [K E]]; auto|intros [I [K E]]; repeat split; auto; lia].
Qed.

Lemma row_copy_member p r :
  In r (copies_of p) <-> r = key_copy (name r) /\ name r < width /\ kept (name r) = true /\ priority (name r) = p.
Proof.
  unfold copies_of. rewrite in_map_iff. split.
  - intros [k [<- I]]. apply filter_In in I as [I E].
    apply in_seq in I as [_ I]; apply andb_true_iff in E as [K E]; apply Nat.eqb_eq in E.
    repeat split; auto.
  - intros [E [I [K P]]]. exists (name r); split; [symmetry; exact E|].
    apply filter_In; split; [apply in_seq; lia|]. unfold allowed. now rewrite K,P,Nat.eqb_refl.
Qed.

Lemma copies_on_names ps : map name (copies_on ps) = flat_map (fun p => map name (copies_of p)) ps.
Proof. unfold copies_on. induction ps; cbn [flat_map]; [reflexivity|]. now rewrite map_app,IHps. Qed.

Lemma copies_names_unique ps : NoDup ps -> NoDup (map name (copies_on ps)).
Proof.
  rewrite copies_on_names. induction 1 as [|p ps Not N IH]; cbn [flat_map]; [constructor|].
  apply append_disjoint_nodup; [rewrite copies_of_names; apply NoDup_filter,seq_NoDup|exact IH|].
  intros v I J. apply copy_member in I as [_ [_ P]].
  apply in_flat_map in J as [q [Q K]]. apply copy_member in K as [_ [_ R]].
  congruence.
Qed.

Lemma copied_names v : (forall k, k < width -> kept k = true -> priority k < cap) ->
  In v (map name all_copied) <-> v < width /\ kept v = true.
Proof.
  intro B. unfold all_copied. rewrite copies_on_names,in_flat_map. split.
  - intros [p [_ K]]. apply copy_member in K as [I [P _]]. auto.
  - intros [I K]. exists (priority v); split; [apply in_seq; specialize (B _ I K); lia|].
    apply copy_member; auto.
Qed.

Lemma sorted_filter_strict {X} (R : X -> X -> Prop) (f : X -> bool) xs :
  StronglySorted R xs -> StronglySorted R (filter f xs).
Proof.
  induction 1 as [|x xs S IH A]; cbn [filter]; [constructor|].
  destruct (f x); [|exact IH]. constructor; [exact IH|].
  apply Forall_forall. intros y Y; apply filter_In in Y as [Y _].
  exact (proj1 (Forall_forall _ _) A y Y).
Qed.

Lemma copied_block_order p : StronglySorted (fun r s => rank r < rank s) (copies_of p).
Proof.
  unfold copies_of,allowed.
  pose proof (@sorted_filter_strict nat lt (fun v => kept v && (priority v =? p))
    (seq 0 width) (sorted_seq 0 width)) as S.
  assert (P : forall v, In v (filter (fun v => kept v && (priority v =? p)) (seq 0 width)) -> priority v = p).
  { intros v V; apply filter_In in V as [_ V]; apply andb_true_iff in V as [_ E]; now apply Nat.eqb_eq. }
  revert S P. generalize (filter (fun v => kept v && (priority v =? p)) (seq 0 width)) as vs.
  intros vs S0 P0. induction S0 as [|v vs T IH U]; cbn [map]; [constructor|].
  constructor.
  - apply IH. intros u U0; apply P0; now right.
  - apply Forall_map,Forall_forall. intros u U0.
    unfold key_copy; cbn [rank].
    rewrite (P0 v (or_introl eq_refl)),(P0 u (or_intror U0)).
    pose proof (proj1 (Forall_forall _ _) U u U0) as Z. unfold refine_rank; lia.
Qed.

Lemma copied_system_order ps : StronglySorted lt ps ->
  StronglySorted (fun r s => rank r < rank s) (copies_on ps).
Proof.
  induction 1 as [|p ps S IH All]; cbn [copies_on flat_map]; [constructor|].
  assert (Block : StronglySorted (fun r s => rank r < rank s) (copies_of p)) by apply copied_block_order.
  assert (Here : forall r, In r (copies_of p) -> name r < width /\ rank r = refine_rank width p (name r)).
  { intros r R; apply row_copy_member in R as [E [K [_ P]]]. split; [exact K|].
    rewrite E at 1. cbn [key_copy rank]. now rewrite P. }
  revert Block Here. generalize (copies_of p) as bucket.
  intros bucket Order Here. induction Order as [|r rs Order IH0 Min]; [exact IH|].
  constructor.
  - apply IH0. intros z Z; apply Here; now right.
  - apply Forall_forall. intros z Z; apply in_app_or in Z as [Z|Z].
    + exact (proj1 (Forall_forall _ _) Min z Z).
    + apply in_flat_map in Z as [q [Q R]]. apply row_copy_member in R as [E [Bound [_ P]]].
      destruct (Here r (or_introl eq_refl)) as [W Rank].
      rewrite Rank,E at 1. cbn [key_copy rank]. rewrite P.
      apply rank_refine_lt; [exact W|exact (proj1 (Forall_forall _ _) All q Q)].
Qed.

Hypothesis OriginalSorted : StronglySorted (fun r s => rank r <= rank s) original.
Hypothesis OriginalBounded : forall r, In r original -> rank r < cap.
Hypothesis OriginalUnique : NoDup (map name original).
Hypothesis OriginalClosed : Forall row_closed original.
Hypothesis CopiesClosed : forall v, v < width -> kept v = true -> constants_closed (body v).
Hypothesis Projects : forall p v, In v (map name (copies_of p)) <-> In (pi v) (map name (at_rank p original)).
Hypothesis ProjectsRhs : forall v x, v < width -> kept v = true ->
  In x original -> name x = pi v -> rhs x = rename_expr pi (body v).

Definition copy_bucket (p : nat) : copied_block pi.
Proof.
  refine (@Build_copied_block pi (at_rank p original) (copies_of p) (Nat.even p) _ _ _ _).
  - apply Forall_forall; intros r R. apply at_rank_in in R as [_ P]. unfold even_rank; now rewrite P.
  - apply Forall_forall; intros r R. apply row_copy_member in R as [E [_ [_ P]]].
    unfold even_rank; rewrite E. cbn [key_copy rank]. now rewrite refine_rank_even,P.
  - exact (Projects p).
  - intros r R. assert (Key := proj1 (Projects p (name r)) (in_map name _ _ R)).
    assert (Named : name (lookup_row (at_rank p original) (pi (name r))) = pi (name r)).
    { apply lookup_row_name; [apply filtered_names_nodup,OriginalUnique|exact Key]. }
    assert (O : In (lookup_row (at_rank p original) (pi (name r))) original).
    { apply (@at_rank_in p),lookup_row_present; [apply filtered_names_nodup,OriginalUnique|exact Key]. }
    apply row_copy_member in R as [E [W [K _]]]. symmetry.
    assert (Rhs : rhs r = body (name r)) by (rewrite E at 1; reflexivity).
    rewrite Rhs. apply ProjectsRhs; assumption.
Defined.

Lemma bucket_original ps :
  original_rows (map copy_bucket ps) = flat_map (fun p => at_rank p original) ps.
Proof. unfold original_rows. rewrite !flat_map_concat_map,map_map. reflexivity. Qed.
Lemma bucket_copied ps :
  duplicate_rows (map copy_bucket ps) = copies_on ps.
Proof. unfold duplicate_rows,copies_on. rewrite !flat_map_concat_map,map_map. reflexivity. Qed.

Definition compare_grouped_copy : CopyEquivalence pi (valuation original []) (valuation all_copied []).
Proof.
  set (bs := map copy_bucket (seq 0 cap)).
  assert (O : original_rows bs = original).
  { unfold bs. rewrite bucket_original. change (rank_blocks cap original = original).
    rewrite <- sort_rows_blocks; [now apply sort_ordered_identity|exact OriginalBounded]. }
  assert (D : duplicate_rows bs = all_copied) by (apply bucket_copied).
  rewrite <- O, <- D.
  apply copy_solutions; try (rewrite O; assumption).
  - rewrite D; apply copies_names_unique,seq_NoDup.
  - rewrite D. apply Forall_forall. intros r R. unfold all_copied,copies_on in R.
    apply in_flat_map in R as [p [_ R]]. apply row_copy_member in R as [E [W [K _]]].
    rewrite E. apply CopiesClosed; assumption.
  - constructor.
  - constructor.
  - intros k _; reflexivity.
Defined.
End Buckets.

Print Assumptions compare_grouped_copy.
