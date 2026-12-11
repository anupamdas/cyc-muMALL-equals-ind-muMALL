(** In a cut-free presentation, marking the whole root keeps every slot.
    A constant even monitor therefore gives a greatest profile block. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges DDSRules FiniteFold PeriodicDDS ParityMonitor MarkedProfiles
  EquationTerms CompileEquations EquationSolverCorrect EquationBlockCorrect ProofBuild ProofBuildCorrect
  CutResource MaskSyntax MaskingSchedule MaskingCompiler MaskingCorrect WitnessEquations
  WitnessPin WitnessBlocks WitnessProfiles WitnessFinite.
Import ListNotations.
Set Implicit Arguments.

Definition cut_free_system G := forall e k f, In e G -> label e <> CFin (RCut k f).

Lemma no_cut_labels G : cut_formulas G = [] -> cut_free_system G.
Proof.
  intros Empty e k f I E. assert (J : In f (cut_formulas G)).
  { unfold cut_formulas. apply nodup_In,in_flat_map. exists e; split; [exact I|]. rewrite E; now left. }
  now rewrite Empty in J.
Qed.

Lemma nonempty_cutfree_step r g ps : cyclic_step r g ps ->
  (forall k f, r <> CFin (RCut k f)) -> g <> [].
Proof.
  intros C. destruct C as [r g ps NonCoind S|b x]; [|discriminate].
  destruct S; try discriminate.
  - intros No. exfalso. exact (No _ _ eq_refl).
  - destruct x; discriminate.
Qed.

Lemma whole_nonempty G root i : local_check G root = true -> cut_free_system G ->
  i < length G -> nonempty (whole G i) = true.
Proof.
  intros L N B; apply local_check_spec in L as [_ L]. set (e := equation_at G i).
  assert (I : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (L e I) as [_ [ps [S _]]].
  pose proof (@nonempty_cutfree_step _ _ _ S (fun k f => N e k f I)) as H.
  unfold nonempty,whole; cbn [slots]; fold e. destruct (lhs e); [contradiction|reflexivity].
Qed.

Lemma ports_premise G root s p : local_check G root = true -> site s < length G -> In p (ports_at G s) ->
  exists ps, cyclic_step (label (equation_at G (site s))) (source_seq G s) ps /\
    nth_error ps p = Some (lhs (equation_at G (follow_port G (Letter (site s) p)))).
Proof.
  intros L I P; apply local_check_spec in L as [_ L]. set (e := equation_at G (site s)) in *.
  assert (M : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (L e M) as [_ [ps [S R]]]. exists ps; split; [exact S|].
  unfold ports_at in P. fold e in P. apply in_seq in P.
  unfold follow_port; cbn [letter_node letter_port]; fold e. set (dst := nth p (children e) 0).
  assert (N : nth_error (children e) p = Some dst) by (unfold dst; apply nth_error_nth'; lia).
  assert (D : dst < length G) by (eapply referred_index; [exact R|unfold dst; apply nth_In; lia]).
  assert (Q : nth_error G dst = Some (equation_at G dst)) by (apply nth_error_nth'; exact D).
  exact (@reference_premise G (children e) ps R p dst (equation_at G dst) N Q).
Qed.

Lemma cutfree_parent e ps p g j : cyclic_step (label e) (lhs e) ps ->
  (forall k f, label e <> CFin (RCut k f)) -> nth_error ps p = Some g -> j < length g ->
  exists i, cyclic_parent e p j = Some i /\ i < length (lhs e).
Proof.
  intros Step NoCut At Lt. unfold cyclic_parent.
  rewrite (proj2 (cyclic_premises_spec _ _ _) Step),At,(proj2 (Nat.ltb_lt _ _) Lt).
  destruct e as [l rule ids]. cbn [label lhs] in *.
  destruct Step as [r l ps N S|b l]; [destruct S|];
    try solve [exfalso; apply (NoCut _ _ eq_refl)];
    try solve [exfalso; eapply N; reflexivity].
  all: destruct p as [|[|p]]; cbn [nth_error] in At; try discriminate;
    try solve [destruct p; discriminate]; injection At as <-.
  all: cbn [length] in *; try solve [eexists; split; [reflexivity|lia]].
  all: rewrite ?length_app in *; cbn [length] in *.
  - destruct (j =? length x); [|destruct (j =? S (length x))];
      (eexists; split; [reflexivity|lia]).
  - destruct j; cbn [Nat.eqb]; (eexists; split; [reflexivity|lia]).
  - destruct j; cbn [Nat.eqb]; (eexists; split; [reflexivity|lia]).
Qed.

Lemma full_marks_propagate G root i p : local_check G root = true -> cut_free_system G ->
  i < length G -> In p (ports_at G (whole G i)) ->
  propagate G [] (whole G i) p = whole G (follow_port G (Letter i p)).
Proof.
  intros L C I P. set (e := equation_at G i).
  assert (K : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (@ports_premise G root (whole G i) p L I P) as [ps [S At]].
  cbn [whole site source_seq] in S,At. fold e in S.
  set (dst := follow_port G (Letter i p)). fold dst in At.
  assert (W : forall j, j < length (lhs (equation_at G dst)) ->
     exists k, cyclic_parent e p j = Some k /\ k < length (lhs e)).
  { intros j J. exact (@cutfree_parent e ps p _ j S (fun k f => C e k f K) At J). }
  change (Marked dst (slots (propagate G [] (whole G i) p)) = whole G dst).
  rewrite propagate_filter. unfold premise_mark,whole; cbv zeta. cbn [site slots]. fold e dst.
  f_equal.
  transitivity (filter (fun _ => true) (seq 0 (length (lhs (equation_at G dst))))); [|apply filter_true].
  apply filter_ext_in. intros j J; apply in_seq in J.
  destruct (W j ltac:(lia)) as [k [V B]]. rewrite V.
  assert (A : has_nat k (seq 0 (length (lhs e))) = true).
  { unfold has_nat; apply existsb_exists. exists k; split; [apply in_seq; lia|apply Nat.eqb_refl]. }
  assert (N : blocked (keys []) e = false) by (unfold blocked; now destruct (unfolded e)).
  now rewrite N,A.
Qed.

Definition full_marking G d := exists i, i < length G /\
  marking d = whole G i /\ state d = FixedMonitor true.

Lemma full_reachable G root : local_check G root = true -> cut_free_system G ->
  forall d, reachable_from (decoration_successors G [] (fun _ q => q))
       (Decorated (whole G root) (FixedMonitor true)) d -> full_marking G d.
Proof.
  intros L C d R. pose proof (proj1 (local_check_spec _ _) L) as [I _].
  induction R as [x X|x y X [i [J [M S]]] Y].
  - destruct X as [<-|[]]. exists root; auto.
  - apply in_map_iff in Y as [p [<- P]]. unfold live_ports in P. rewrite M in P.
    destruct (nonempty (whole G i)); [|contradiction].
    exists (follow_port G (Letter i p)). cbn [step_decoration marking state].
    rewrite M,S. split; [exact (@port_target_bound G root (whole G i) p L J P)|].
    split; [exact (@full_marks_propagate G root i p L C J P)|reflexivity].
Qed.

Definition full_profile G root (L : local_check G root = true) :
  discovered_profile G [] (fun _ q => q) (Decorated (whole G root) (FixedMonitor true)) :=
  @discover_profile G root [] (fun _ q => q) (whole G root) (FixedMonitor true) L
     (@whole_legal G root (proj1 (proj1 (local_check_spec _ _) L))) (fixed_monitor_finite G true).

Definition full_env G B step seed (P : discovered_profile G B step seed) :=
  tabulate (map name (profile_rows P)) (fun _ => FOne).

Lemma child_of_full_profile G root (L : local_check G root = true) (C : cut_free_system G)
    d p : In d (vertices_of (full_profile G root L)) -> In p (live_ports G d) ->
    eval_expr (profile_child (full_profile G root L) d p) (full_env (full_profile G root L) ++ []) = FOne.
Proof.
  set (P := full_profile G root L). intros I E.
  pose proof (vertex_successor P d p I E) as J.
  apply (vertex_spec P) in J. destruct (@full_reachable G root L C _ J) as [i [K [Mark State]]].
  unfold profile_child; cbv zeta. rewrite Mark,(@whole_nonempty G root i L C K).
  set (k := profile_key P (step_decoration G [] (fun _ q => q) d p)).
  change (eval (at_value (full_env P++[])) (FVar k) = FOne). rewrite eval_var.
  unfold full_env; apply tabulate_at. eapply Permutation_in; [apply profile_names|].
  apply in_seq; split; [lia|]. apply nth_error_Some.
  unfold k. rewrite (@profile_child_key G [] (fun _ q => q) _ P d p I E). discriminate.
Qed.

Definition ports_number r :=
  match r with
  | CFin RAx | CFin ROne | CFin RTop => 0
  | CFin (RTensor _) | CFin RWith | CFin (RCut _ _) | CFin (RCoind _) => 2
  | _ => 1
  end.

Lemma cyclic_step_arity r g ps : cyclic_step r g ps -> length ps = ports_number r.
Proof. destruct 1 as [r g ps _ S|]; [destruct S|]; reflexivity. Qed.

Lemma full_raw G i : raw G [] (whole G i) = par_list (lhs (equation_at G i)).
Proof.
  unfold raw,raw_slots. rewrite select_whole. f_equal.
  transitivity (map (fun f => f) (lhs (equation_at G i))); [apply map_ext,mask_nil|apply map_id].
Qed.

Lemma leaf_profile_step r g : certifies g (Leaf r g) ->
  certifies_perm [FBot;par_list g] (intro_bot (pack g (Leaf r g))).
Proof.
  intro W; apply intro_bot_correct,(@pack_correct g []). rewrite app_nil_r; now apply certifies_as_perm.
Qed.

Lemma full_profile_step G root i child vals : local_check G root = true -> cut_free_system G ->
  i < length G -> (forall p, In p (ports_at G (whole G i)) -> eval_expr (child p) vals = FOne) ->
  certifies_perm [FBot;eval_expr (rhs_for G [] (whole G i) child) vals] (full_step G (whole G i)).
Proof.
  intros L Cut I H. pose proof (@whole_nonempty G root i L Cut I) as Nonempty.
  assert (Own : owns (whole G i) = true).
  { unfold owns,has_nat,whole in *. cbn [nonempty slots] in *.
    destruct (lhs (equation_at G i)) as [|f fs]; [discriminate|reflexivity]. }
  apply local_check_spec in L as [_ L]. set (e := equation_at G i).
  assert (NodeIn : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (L e NodeIn) as [Scope [ps [S Ref]]].
  assert (Arity : length (children e) = ports_number (label e)).
  { rewrite <- (@cyclic_step_arity _ _ _ S). clear -Ref. induction Ref; cbn; auto. }
  assert (Child : forall p, p < ports_number (label e) -> eval_expr (child p) vals = FOne).
  { intros p Bound. apply H. unfold ports_at. change (In p (seq 0 (length (children e)))).
    apply in_seq; rewrite Arity; lia. }
  assert (LeafCert : forall r, label e = CFin r -> ports_number (label e) = 0 -> certifies (lhs e) (Leaf r (lhs e))).
  { intros r Eq N. assert (A : length ps = 0) by now rewrite (@cyclic_step_arity _ _ _ S).
    destruct ps; cbn in A; [|discriminate]. rewrite Eq in S.
    apply checked_leaf; [exact Scope|now inversion S]. }
  assert (Raw : scoped 0 (raw G [] (whole G i)) = true) by (rewrite full_raw; now apply par_list_closed).
  unfold full_step,rhs_for; cbv zeta. cbn [whole site]. fold e.
  rewrite Nonempty,Own. destruct (label e) as [r|] eqn:R; [destruct r|].
  all: try solve [exfalso; exact (Cut e _ _ NodeIn R)].
  all: try solve [destruct (unfolded e); cbn [assigned]; rewrite Child by (cbn [ports_number]; lia);
    now apply certifies_as_perm,identity_correct].
  all: try solve [rewrite Child by (cbn [ports_number]; lia); now apply certifies_as_perm,identity_correct].
  all: try solve [rewrite eval_constant by exact Raw; rewrite full_raw;
    apply leaf_profile_step,LeafCert; reflexivity].
  - change (certifies_perm [FBot;FTensor (eval_expr (child 0) vals) (eval_expr (child 1) vals)]
                            (intro_bot (intro_tensor FOne FOne one one))).
    rewrite !Child by (cbn [ports_number]; lia). apply intro_bot_correct,(@intro_tensor_correct _ _ [] []);
      apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne|reflexivity|apply sOne].
  - change (certifies_perm [FBot;FWith (eval_expr (child 0) vals) (eval_expr (child 1) vals)]
                            (intro_bot (intro_with FOne FOne one one))).
    rewrite !Child by (cbn [ports_number]; lia). apply intro_bot_correct,(@intro_with_correct _ _ []);
      apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne|reflexivity|apply sOne].
  - rewrite eval_constant by exact Raw. rewrite full_raw.
    inversion S as [r g premises NonCoind Step|]; subst. inversion Step; subst. fold e. rewrite <- H0.
    apply intro_bot_correct,certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
Qed.

Definition full_profile_bound G root (L : local_check G root = true) (Cut : cut_free_system G) :
  Arrow FOne (compiled_profile_value (full_profile G root L)).
Proof.
  set (P := full_profile G root L). set (rs := profile_rows P).
  assert (NU : NoDup (map name (rs++[]))) by (rewrite app_nil_r; apply profile_names_unique).
  assert (Closed : Forall row_closed (rs++[])) by
    (rewrite app_nil_r; apply (@profile_rows_closed G root); [exact L|constructor]).
  assert (Even : Forall (fun r => even_rank r = true) rs).
  { apply Forall_forall. intros r I. apply in_profile_rows in I as [K Eq].
    set (d := nth (name r) (vertices_of P) (Decorated (whole G root) (FixedMonitor true))).
    assert (D : In d (vertices_of P)) by (unfold d; now apply nth_In).
    apply (vertex_spec P) in D. destruct (@full_reachable G root L Cut d D) as [j [J [M S]]].
    rewrite Eq at 1. change (Nat.even (colour (state d)) = true). now rewrite S. }
  pose proof (@simultaneous_bound true rs [] [] (fun _ => FOne) NU Closed Even
                 (Forall_nil _) (fun _ _ => eq_refl)) as Bound.
  unfold compiled_profile_value. rewrite !app_nil_r in Bound. apply Bound; [|apply profile_has_entry].
  intros r I. apply in_profile_rows in I as [K Eq].
  set (d := nth (name r) (vertices_of P) (Decorated (whole G root) (FixedMonitor true))).
  assert (D : In d (vertices_of P)) by (unfold d; now apply nth_In).
  set (i := site (marking d)).
  assert (Info : i < length G /\ marking d = whole G i).
  { pose proof D as V. apply (vertex_spec P) in V.
    destruct (@full_reachable G root L Cut d V) as [j [J [Mark _]]].
    unfold i. now rewrite Mark. }
  destruct Info as [I Mk].
  rewrite Eq at 1. change (Arrow FOne (eval_expr (rhs_for G [] (marking d) (profile_child P d)) (full_env P))).
  rewrite <- (app_nil_r (full_env P)).
  rewrite Mk. exists (reorder [FBot;eval_expr (rhs_for G [] (whole G i) (profile_child P d))
                     (full_env P++[])] (full_step G (whole G i))).
  apply reorder_correct. eapply full_profile_step; [exact L|exact Cut|exact I|].
  intros p Port. apply (@child_of_full_profile G root L Cut d p); [exact D|].
  unfold live_ports. rewrite Mk,(@whole_nonempty G root i L Cut I). exact Port.
Defined.

Print Assumptions full_profile_bound.
