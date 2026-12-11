(** Instantiate grouped copying for every role of the comparison arena. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation Sorting.Sorted.
Require Import Kernel Substitution Equations Edges ParityMonitor MarkedProfiles MaskSyntax MaskingSchedule
  CompileEquations EquationBlockCorrect EquationSolverCorrect ProofBuildCorrect PersistenceCompiler
  WitnessEquations WitnessBlocks WitnessPin WitnessCopy WitnessProfiles WitnessFull WitnessCharts WitnessCompareGraph WitnessArena
  WitnessRouting WitnessRankRows WitnessBucketCopy WitnessPriority WitnessReplay WitnessDual.
Import ListNotations.
Set Implicit Arguments.

Lemma internal_rhs G B s ks child : closed_mask B -> closed_seq (selected G s) = true ->
  (forall p, internal_expr ks (child p)) -> internal_expr ks (rhs_for G B s child).
Proof.
  intros M C K.
  assert (Raw : scoped 0 (raw G B s) = true).
  { apply par_list_closed,closed_forall. intros a I. apply in_map_iff in I as [f [<- I]].
    apply mask_scope; [exact M|exact (proj1 (closed_forall _) C f I)]. }
  unfold rhs_for; cbv zeta. set (e := equation_at G (site s)).
  destruct (nonempty s); [|reflexivity]. destruct (label e) as [r|]; [destruct r|];
    try solve [cbn [internal_expr]; auto]; try solve [destruct (owns s); cbn [internal_expr]; auto].
  all: destruct (unfolded e) as [f|]; [|apply K]; destruct (assigned B f) as [b|] eqn:E; [|apply K];
    destruct (owns s); cbn [internal_expr]; auto.
  all: split; [eapply assigned_scope; eauto|apply K].
Qed.

Lemma chart_rows_internal G root (c : profile_chart G) :
  local_check G root = true -> closed_mask (chart_mask c) -> internal_rows (chart_rows c).
Proof.
  intros L B; apply Forall_forall. intros r R.
  apply chart_row_data in R as [V Eq].
  set (k := name r). fold k in V,Eq. rewrite Eq at 1. cbn [rhs].
  set (s := chart_mark c k).
  set (xs := map name (chart_rows c)).
  assert (M : legal_mark G s) by (apply chart_at_legal,V).
  destruct (nonempty s) eqn:Empty.
  2:{ unfold rhs_for; cbv zeta; now rewrite Empty. }
  set (child := fun p => if in_dec Nat.eq_dec p (ports_at G s) then chart_operand c k p else Constant FBot).
  assert (Same : rhs_for G (chart_mask c) s (chart_operand c k) = rhs_for G (chart_mask c) s child).
  { eapply rhs_for_agrees; [exact L|exact (proj1 M)|]. intros p Live P.
    unfold child. destruct (in_dec Nat.eq_dec p (ports_at G s)); [reflexivity|contradiction]. }
  rewrite Same. apply internal_rhs; [exact B|apply (@selected_closed G root),L|].
  intro p. unfold child. destruct (in_dec Nat.eq_dec p (ports_at G s)) as [P|P]; [|reflexivity].
  rewrite (@chart_operand_go G c k p V Empty P). destruct (nonempty (chart_mark c (chart_go c k p))); [|reflexivity].
  cbn [internal_expr]. unfold xs,chart_rows. eapply Permutation_in; [apply profile_names|].
  apply in_seq; split; [lia|exact (proj1 (@chart_go_step G c k p V Empty P))].
Qed.

Section CopiedRows.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))).
Context (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Definition source_rows r :=
  let rows := chart_rows (@canonical_chart G C r) in
  if r =? 0 then map dual_row rows else rows.
Definition role_width := length (comparison_nodes graph).
Definition priority_cap r := S (fold_right Nat.max 0 (map rank (source_rows r))).
Definition rhs_base v r :=
  rhs_for G (chart_mask (@canonical_chart G C r))
    (chart_mark (@canonical_chart G C r) (canonical_index graph v r)) (row_operand graph v r).
Definition rhs_copy r v := if r =? 0 then dual_expr (rhs_base v r) else rhs_base v r.
Definition keep_row r v := role_present graph v r.
Definition copied_role_rows r :=
  @all_copied role_width (priority_cap r) (fun v => unrefined_priority graph v r)
    (keep_row r) (rhs_copy r).

Lemma role_source_names r : map name (source_rows r) = map name (chart_rows (@canonical_chart G C r)).
Proof. unfold source_rows. destruct (r =? 0); [apply dual_map_names|reflexivity]. Qed.

Lemma role_source_unique r : NoDup (map name (source_rows r)).
Proof. rewrite role_source_names; apply profile_names_unique. Qed.

Lemma role_source_key r k :
  In k (map name (source_rows r)) <-> chart_valid (@canonical_chart G C r) k.
Proof.
  rewrite role_source_names. pose proof (profile_names (chart_data (@canonical_chart G C r))) as E.
  change (Permutation (seq 0 (chart_count (@canonical_chart G C r))) (map name (chart_rows (@canonical_chart G C r)))) in E.
  split.
  - intro I. eapply Permutation_in in I; [|symmetry; exact E]. apply in_seq in I as [_ I]; exact I.
  - intro I. eapply Permutation_in; [exact E|]. apply in_seq; unfold chart_valid in I; lia.
Qed.

Lemma role_source_rank r x : In x (source_rows r) ->
  rank x = if r =? 0 then S (chart_colour (@canonical_chart G C r) (name x))
                      else chart_colour (@canonical_chart G C r) (name x).
Proof.
  unfold source_rows. destruct (r =? 0).
  - intros I; apply in_map_iff in I as [z [<- Z]]. apply chart_row_data in Z as [_ Eq].
    cbn [dual_row name rank]. now rewrite Eq at 1.
  - intros I; apply chart_row_data in I as [_ Eq]. now rewrite Eq at 1.
Qed.

Lemma role_source_bound r x : In x (source_rows r) -> rank x < priority_cap r.
Proof.
  intro I. unfold priority_cap. enough (rank x <= fold_right Nat.max 0 (map rank (source_rows r))) by lia.
  assert (H : In (rank x) (map rank (source_rows r))) by now apply in_map.
  clear -H. induction (map rank (source_rows r)) as [|a l IH]; [contradiction|].
  destruct H as [<-|H]; cbn [fold_right]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [exact (IH H)|apply Nat.le_max_r].
Qed.

Lemma live_row_priority_bound r v : v < role_width -> keep_row r v = true ->
  unrefined_priority graph v r < priority_cap r.
Proof.
  intros _ V. pose proof (@canonical_valid G C graph root Local Fresh v r V) as K. apply role_source_key in K.
  apply in_map_iff in K as [x [Name X]]. pose proof (@role_source_rank r x X) as Eq.
  unfold unrefined_priority. now rewrite <- Name, <- Eq; apply role_source_bound.
Qed.

Lemma original_projection_member r p v :
  In v (map name (@copies_of role_width (fun w => unrefined_priority graph w r) (keep_row r) (rhs_copy r) p)) <->
  In (row_projection graph r v) (map name (at_rank p (source_rows r))).
Proof.
  rewrite copy_member. split.
  - intros [V [K P]]. unfold row_projection. change (role_present graph v r = true) in K. rewrite K.
    pose proof (@canonical_valid G C graph root Local Fresh v r K) as I. apply role_source_key in I.
    apply in_map_iff in I as [x [N X]]. apply in_map_iff. exists x; split; [exact N|]. apply at_rank_in; split; [exact X|].
    rewrite (@role_source_rank r x X),N. exact P.
  - intros I. apply in_map_iff in I as [x [E I]]. apply at_rank_in in I as [X P].
    assert (K : role_present graph v r = true).
    { unfold row_projection in E. destruct (role_present graph v r); [reflexivity|].
      exfalso. assert (Z : In (chart_count (@canonical_chart G C r)) (map name (source_rows r)))
        by (rewrite <- E; now apply in_map).
      apply role_source_key in Z. unfold chart_valid in Z; lia. }
    rewrite (@role_source_rank r x X) in P. unfold row_projection in E. rewrite K in E.
    rewrite E in P. split; [exact (proj2 (@present_index G C graph v r K))|].
    split; [exact K|exact P].
Qed.

Lemma copied_rhs_projects r v x : v < role_width -> keep_row r v = true ->
  In x (source_rows r) -> name x = row_projection graph r v ->
  rhs x = rename_expr (row_projection graph r) (rhs_copy r v).
Proof.
  intros W P X E. change (role_present graph v r = true) in P. unfold row_projection in E. rewrite P in E.
  assert (H : forall c (J : chart_valid (@canonical_chart G C r) c), c = canonical_index graph v r ->
     rhs_for G (chart_mask (@canonical_chart G C r))
      (chart_mark (@canonical_chart G C r) c) (chart_operand (@canonical_chart G C r) c) =
     rename_expr (row_projection graph r) (rhs_base v r)).
  { intros c J ->. unfold rhs_base. rewrite rename_row_rhs.
    apply (@rhs_for_agrees G root); [exact Local|exact (proj1 (@chart_at_legal _ _ _ J))|].
    intros p Live Port.
    pose proof (@live_comparison_port G C graph root Local Fresh v r p P Live Port) as Out.
    rewrite (@operand_projection G C graph root Local Fresh v r p P Out).
    now apply chart_operand_go. }
  unfold source_rows in X. unfold rhs_copy.
  destruct (r =? 0) eqn:R.
  - apply in_map_iff in X as [z [<- Z]]. apply chart_row_data in Z as [J Eq].
    cbn [dual_row name rhs] in *. rewrite dual_rename_expr,Eq at 1.
    apply f_equal. exact (H (name z) J E).
  - apply chart_row_data in X as [J Eq]. rewrite Eq at 1.
    exact (H (name x) J E).
Qed.

Lemma role_mask_closed r : In r (@role_names G C) ->
  closed_mask (chart_mask (@canonical_chart G C r)).
Proof.
  intro R. unfold canonical_chart. destruct (r =? 0) eqn:Z.
  - now rewrite negative_mask.
  - unfold role_names in R. apply in_seq in R as [_ I].
    assert (Pa : exists q, nth_error (@role_pairs G C) r = Some q).
    { destruct (nth_error (@role_pairs G C) r) as [q|] eqn:E; [eauto|].
      apply nth_error_None in E; lia. }
    destruct Pa as [[c t] E].
    assert (Pair : @role_pair G C r = (c,t)) by (apply (nth_error_nth _ _ _ E)).
    assert (T : In t (comparison_origins G (introduced C))).
    { destruct r as [|r]; [discriminate|].
      cbn [role_pairs nth_error] in E. apply nth_error_In in E.
      now apply in_prod_iff in E as [_ E]. }
    rewrite Pair. cbn [snd]. rewrite (proj1 (@positive_fields G C t T)).
    unfold origin_policy. destruct (_ && _); [exact Closed|now constructor].
Qed.


Lemma dual_constants_closed e : constants_closed (dual_expr e) <-> constants_closed e.
Proof. induction e; cbn [dual_expr constants_closed]; rewrite ?scoped_dual; intuition. Qed.

Lemma canonical_closed r : In r (@role_names G C) -> Forall row_closed (source_rows r).
Proof.
  intro R. pose proof (@profile_rows_closed G root _ _ _ (chart_data (@canonical_chart G C r))
       Local (@role_mask_closed r R)) as S.
  unfold source_rows. destruct (r =? 0); [|exact S].
  apply Forall_map; eapply Forall_impl; [|exact S].
  intros z Z. apply dual_constants_closed,Z.
Qed.

Lemma dual_order rs : StronglySorted (fun r s => rank r <= rank s) rs ->
  StronglySorted (fun r s => rank r <= rank s) (map dual_row rs).
Proof.
  induction 1 as [|r rs S IH B]; cbn [map]; [constructor|].
  constructor; [exact IH|]. apply Forall_map; eapply Forall_impl; [|exact B].
  intros s H. exact (proj1 (Nat.succ_le_mono _ _) H).
Qed.

Lemma canonical_order r : StronglySorted (fun r s => rank r <= rank s) (source_rows r).
Proof.
  unfold source_rows. assert (S : StronglySorted (fun r s => rank r <= rank s) (chart_rows (@canonical_chart G C r))).
  { unfold chart_rows,profile_rows. apply sort_rows_order. }
  destruct (r =? 0); [now apply dual_order|exact S].
Qed.

Lemma copied_constant_scope r v : v < role_width -> keep_row r v = true -> constants_closed (rhs_copy r v).
Proof.
  intros _ P. pose proof (proj1 (@present_index G C graph v r P)) as R.
  unfold rhs_copy. assert (Scope : constants_closed (rhs_base v r)).
  { apply row_expr_closed.
    - now apply role_mask_closed.
    - exact (@selected_closed G root _ Local).
    - intros p. unfold row_operand. now destruct (role_continue graph r (edge_for graph v p)). }
  destruct (r =? 0); [now apply dual_constants_closed|exact Scope].
Qed.

Definition compare_role r (R : In r (@role_names G C)) :
  CopyEquivalence (row_projection graph r) (valuation (source_rows r) []) (valuation (copied_role_rows r) []) :=
  @compare_grouped_copy role_width (priority_cap r) (fun v => unrefined_priority graph v r)
     (keep_row r) (rhs_copy r) (source_rows r) (row_projection graph r)
     (canonical_order r) (@role_source_bound r) (role_source_unique r) (@canonical_closed r R)
     (@copied_constant_scope r) (@original_projection_member r) (@copied_rhs_projects r).

Lemma copied_role_member r v :
  In v (map name (copied_role_rows r)) <-> role_present graph v r = true.
Proof.
  unfold copied_role_rows. rewrite copied_names by exact (@live_row_priority_bound r).
  split; [intros [_ P]; exact P|intro P].
  split; [exact (proj2 (@present_index G C graph v r P))|exact P].
Qed.

Lemma role_rows_all_closed r : Forall row_closed (copied_role_rows r).
Proof.
  apply Forall_forall; intros z I.
  unfold copied_role_rows,all_copied,copies_on in I. apply in_flat_map in I as [p [_ I]].
  apply row_copy_member in I as [E [W [K _]]].
  rewrite E. apply (@copied_constant_scope r); assumption.
Qed.

Lemma role_rows_rank r z : In z (copied_role_rows r) ->
  rank z = priority (strict_arena graph) (name z) r.
Proof.
  unfold copied_role_rows,all_copied,copies_on. intros I; apply in_flat_map in I as [p [_ Z]].
  apply row_copy_member in Z as [E _].
  rewrite E at 1. reflexivity.
Qed.

Definition row_arena_data : arena_rows (strict_arena graph).
Proof.
  refine (@Build_arena_rows _ (vertex_names graph) _ _ copied_role_rows _ role_rows_all_closed
      _ _ role_rows_rank _).
  - intros e E. change (In e (numbered_ports graph)) in E.
    apply numbered_port_data in E as [V [P T]]. rewrite T.
    pose proof (proj1 (@indexed_step G C graph _ _ V P)) as W.
    apply in_seq. unfold vertex_exists in W; lia.
  - apply seq_NoDup.
  - intro r. apply copies_names_unique,seq_NoDup.
  - intros v r; exact (@copied_role_member r v).
  - intros r v P; apply copied_role_member in P.
    pose proof (proj2 (@present_index G C graph v r P)) as W.
    apply in_seq; unfold vertex_exists in W; lia.
  - intro r. apply copied_system_order,sorted_seq.
Defined.

Lemma role_row_lookup v r : role_present graph v r = true ->
  rhs (base_row row_arena_data r v) = rhs_copy r v.
Proof.
  intro P. pose proof (proj2 (@present_index G C graph v r P)) as V.
  unfold base_row. cbn [role_rows row_arena_data].
  set (z := @key_copy role_width (fun k => unrefined_priority graph k r) (rhs_copy r) v).
  assert (I : In z (copied_role_rows r)).
  { unfold copied_role_rows,all_copied,copies_on. apply in_flat_map.
    exists (unrefined_priority graph v r); split.
    - apply in_seq. split; [lia|exact (@live_row_priority_bound r v V P)].
    - apply row_copy_member. repeat split; [exact V|exact P]. }
  pose proof (@lookup_row_hit (copied_role_rows r) z ltac:(apply copies_names_unique,seq_NoDup) I) as H.
  exact (f_equal rhs H).
Qed.

Definition true_chart_value v r :=
  let X := chart_value (@canonical_chart G C r) (canonical_index graph v r) in
  if r =? 0 then dual X else X.

Lemma source_row_value v r : role_present graph v r = true ->
  value (source_rows r) [] (row_projection graph r v) = true_chart_value v r.
Proof.
  intro P. pose proof (@canonical_valid G C graph root Local Fresh v r P) as Site.
  pose proof (proj1 (@present_index G C graph v r P)) as Role.
  pose proof (@role_mask_closed r Role) as B.
  unfold source_rows,row_projection,true_chart_value. rewrite P. destruct (r =? 0); [|reflexivity].
  apply value_dual.
  - now apply (@chart_rows_internal G root),B.
  - unfold chart_valid,chart_count,chart_vertices in Site. unfold chart_rows; eapply Permutation_in; [apply profile_names|].
    apply in_seq; lia.
Qed.

Definition base_to_chart v r (P : role_present graph v r = true) :
  Arrow (base_value row_arena_data r v) (true_chart_value v r).
Proof.
  rewrite <- (@source_row_value v r P).
  exact (snd (@compare_role r (proj1 (@present_index G C graph v r P))) v).
Defined.

Definition chart_to_base v r (P : role_present graph v r = true) :
  Arrow (true_chart_value v r) (base_value row_arena_data r v).
Proof.
  rewrite <- (@source_row_value v r P).
  exact (fst (@compare_role r (proj1 (@present_index G C graph v r P))) v).
Defined.

End CopiedRows.

Print Assumptions base_to_chart.
