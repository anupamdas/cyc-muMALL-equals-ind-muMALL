(** The least-block bound once all unfolded binders have been stopped. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Substitution Equations Edges ParityMonitor MarkedProfiles MaskSyntax MaskingSchedule
  EquationTerms CompileEquations ProofBuild ProofBuildCorrect EquationSolverCorrect EquationBlockCorrect MaskingCompiler
  WitnessEquations WitnessPin WitnessBlocks WitnessProfiles WitnessFull WitnessRaw.
Import ListNotations.
Set Implicit Arguments.

Lemma pack_terminal a parent p : certifies_perm (a::parent) p ->
  certifies_perm [a;par_list parent] (pack parent p).
Proof.
  intro P. eapply certifies_change; [apply perm_swap|]. apply pack_correct.
  eapply certifies_change; [apply perm_last|exact P].
Qed.

Lemma terminal_tensor_owned a b g h :
  closed_seq (a::g) = true -> closed_seq (b::h) = true ->
  let l := dual (par_list (a::g)) in
  let r := dual (par_list (b::h)) in
  let parent := FTensor a b::g++h in
  certifies_perm [FPar l r;par_list parent]
    (pack parent (intro_par l r (intro_tensor a b (par_identity (a::g)) (par_identity (b::h))))).
Proof.
  intros G H l r parent. apply pack_terminal,intro_par_correct.
  eapply certifies_change with (g:=FTensor a b::(l::g)++(r::h)).
  - cbn [app]. transitivity (l::FTensor a b::g++r::h).
    + apply perm_swap.
    + constructor. symmetry. exact (@Permutation_middle formula (FTensor a b::g) h r).
  - apply intro_tensor_correct;
      eapply certifies_change; [apply perm_swap|now apply par_identity_correct
                             |apply perm_swap|now apply par_identity_correct].
Qed.

Lemma terminal_tensor_passive g h :
  closed_seq g = true -> closed_seq h = true ->
  certifies_perm [FTensor (dual (par_list g)) (dual (par_list h));par_list (g++h)]
    (pack (g++h) (intro_tensor (dual (par_list g)) (dual (par_list h)) (par_identity g) (par_identity h))).
Proof. intros; apply pack_terminal,intro_tensor_correct; now apply par_identity_correct. Qed.

Lemma terminal_with_owned a b g :
  closed_seq (a::g) = true -> closed_seq (b::g) = true ->
  let l := dual (par_list (a::g)) in
  let r := dual (par_list (b::g)) in
  let parent := FWith a b::g in
  certifies_perm [FPlus l r;par_list parent]
    (pack parent (intro_with a b (intro_plus true l r (par_identity (a::g)))
                                (intro_plus false l r (par_identity (b::g))))).
Proof.
  intros A B l r parent. apply pack_terminal.
  eapply certifies_change; [apply perm_swap|]. apply intro_with_correct with (g:=FPlus l r::g).
  all: eapply certifies_change; [apply perm_swap|]; apply intro_plus_correct;
    try solve [apply par_identity_correct; assumption]; unfold l,r; rewrite scoped_dual; now apply par_list_closed.
Qed.

Lemma terminal_with_passive g : closed_seq g = true ->
  let a := dual (par_list g) in
  certifies_perm [FWith a a;par_list g]
    (intro_with a a (pack g (par_identity g)) (pack g (par_identity g))).
Proof. intros C a; apply intro_with_correct; apply pack_terminal; now apply par_identity_correct. Qed.

Lemma terminal_assigned a g :
  scoped 0 a = true -> closed_seq g = true ->
  certifies_perm [FTensor (dual a) (dual (par_list g));par_list (a::g)]
    (pack (a::g) (intro_tensor (dual a) (dual (par_list g)) (identity_on a) (par_identity g))).
Proof.
  intros A G; apply pack_terminal. apply (@intro_tensor_correct _ _ [a] g);
    auto using par_identity_correct,certifies_as_perm,identity_correct.
Qed.

Lemma terminal_plus_owned (l : bool) a b g :
  scoped 0 a = true -> scoped 0 b = true ->
  let q := (if l then a else b)::g in
  closed_seq q = true ->
  certifies_perm [dual (par_list q);par_list (FPlus a b::g)]
    (pack (FPlus a b::g) (intro_plus l a b (par_identity q))).
Proof.
  intros A B q Q. apply pack_terminal.
  eapply certifies_change; [apply perm_swap|]. apply intro_plus_correct; [exact A|exact B|].
  eapply certifies_change; [apply perm_swap|now apply par_identity_correct].
Qed.

Lemma terminal_bot_owned g : closed_seq g = true ->
  certifies_perm [dual (par_list g);par_list (FBot::g)]
    (pack (FBot::g) (intro_bot (par_identity g))).
Proof.
  intro C; apply pack_terminal. eapply certifies_change; [apply perm_swap|].
  apply intro_bot_correct,par_identity_correct,C.
Qed.

Lemma eval_row_par a b vals :
  eval_expr (EPar a b) vals = FPar (eval_expr a vals) (eval_expr b vals).
Proof. reflexivity. Qed.
Lemma eval_row_tensor a b vals :
  eval_expr (ETensor a b) vals = FTensor (eval_expr a vals) (eval_expr b vals).
Proof. reflexivity. Qed.
Lemma eval_row_plus a b vals :
  eval_expr (EPlus a b) vals = FPlus (eval_expr a vals) (eval_expr b vals).
Proof. reflexivity. Qed.
Lemma eval_row_with a b vals :
  eval_expr (EWith a b) vals = FWith (eval_expr a vals) (eval_expr b vals).
Proof. reflexivity. Qed.

Lemma raw_slots_closed G root B s : local_check G root = true -> closed_mask B ->
  closed_seq (raw_slots G B s) = true.
Proof.
  intros L M. unfold raw_slots. apply closed_forall. intros a I.
  apply in_map_iff in I as [f [<- I]]. apply mask_scope; [exact M|].
  eapply (proj1 (closed_forall _)); [exact (@selected_closed G root s L)|exact I].
Qed.

Local Ltac simplify_inherited H :=
  cbn [andb negb Nat.eqb] in H; rewrite ?andb_true_r,?andb_false_r in H;
  lazymatch type of H with
  | context [masked_pick ?B ?g (fun i => ?keep (S i) && true)] =>
      let E := fresh "Inherited" in
      assert (E : masked_pick B g (fun i => keep (S i) && true) =
                  masked_pick B g (fun i => keep (S i)))
        by (apply masked_pick_ext; intros; apply andb_true_r);
      rewrite E in H; clear E
  end.

Lemma raw_candidate_local G root B s (L : local_check G root = true) :
  cut_free_system G -> mask_schedule G [] B -> closed_mask B -> legal_mark G s ->
  forall child vals,
    (forall p, In p (ports_at G s) -> eval_expr (child p) vals = raw G B (propagate G B s p)) ->
    certifies_perm [dual (eval_expr (rhs_for G B s child) vals);raw G B s] (terminal_step G B s).
Proof.
  intros Cut Sched Closed [I Legal] child vals Children.
  pose proof (@raw_slots_closed G root B s L Closed) as RawC.
  destruct (nonempty s) eqn:Live.
  2:{ unfold terminal_step,rhs_for; cbv zeta. rewrite Live,eval_constant by reflexivity.
      unfold raw,raw_slots,selected,nonempty in *. destruct (slots s); [|discriminate].
      apply certifies_as_perm,identity_correct; reflexivity. }
  set (e := equation_at G (site s)).
  pose proof (proj2 (proj1 (local_check_spec _ _) L)) as Checked.
  assert (E : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (Checked e E) as [C [ps [Step Refs]]].
  assert (Arity : length (children e) = length ps).
  { clear -Refs; induction Refs; cbn; auto. }
  assert (Port : forall p g, nth_error ps p = Some g -> In p (ports_at G s)).
  { intros p g H. unfold ports_at. fold e. apply in_seq. rewrite Arity.
    assert (p < length ps) by (apply nth_error_Some; congruence). lia. }
  set (parent := raw_slots G B s) in *.
  set (piece := fun p => raw_slots G B (propagate G B s p)).
  assert (PieceClosed : forall p, closed_seq (piece p) = true) by (intro; apply (@raw_slots_closed G root); assumption).
  assert (Val : forall p g, nth_error ps p = Some g -> eval_expr (child p) vals = par_list (piece p)).
  { intros; apply Children. eauto using Port. }
  assert (Parent : parent = masked_pick B (lhs e) (marked_at s))
    by (unfold parent; apply raw_slots_pick; split; assumption).
  assert (Piece : forall p g, nth_error ps p = Some g ->
                piece p = masked_pick B g (parent_kept B e (marked_at s) p)).
  { intros p g H; apply (@raw_slots_port G root B s p ps g L I Step H). eauto using Port. }
  assert (Syn : cyclic_premises (label e) (lhs e) = Some ps) by now apply cyclic_premises_spec.
  destruct (@mask_structural B (@key_is_binder G B [] Sched)) as (MBot&MPar&MTensor&MPlus&MWith).
  unfold rhs_for,terminal_step; cbv zeta. fold e parent piece. unfold raw.
  fold parent. rewrite Live. change (owns s) with (marked_at s 0).
  set (keep := marked_at s) in *.
  remember (label e) as label0 eqn:Tag in Step; remember (lhs e) as g eqn:Seq in Step.
  destruct Step as [r g ps N Step|b g].
  1: destruct Step.
  all: try solve [exfalso; exact (Cut e _ _ E (eq_sym Tag))].
  all: try solve [exfalso; eapply N; reflexivity].
  all: rewrite <- Tag.
  all: try solve [rewrite eval_constant by (apply par_list_closed; exact RawC);
      apply certifies_as_perm,identity_correct,par_list_closed; exact RawC].
  all: rewrite <- Seq in Parent.
  all: try (pose proof (Val 0 _ eq_refl) as Val0).
  all: try (pose proof (Val 1 _ eq_refl) as Val1).
  all: try (pose proof (Piece 0 _ eq_refl) as Piece0).
  all: try (pose proof (Piece 1 _ eq_refl) as Piece1).
  all: try (rewrite (@parent_masked_pick B e keep 0 _ _ Syn eq_refl), <- Tag in Piece0).
  all: try (rewrite (@parent_masked_pick B e keep 1 _ _ Syn eq_refl), <- Tag in Piece1).
  all: try cbv beta iota zeta in Piece0; try cbv beta iota zeta in Piece1; cbv beta iota zeta.
  all: fold (piece 0) (piece 1).
  all: try rewrite Val0.
  { apply pack_terminal. eapply certifies_change; [|apply par_identity_correct,PieceClosed].
      constructor. rewrite Parent,Piece0. symmetry. apply masked_pick_exchange. }
  { rewrite <- Seq; cbn zeta iota.
      rewrite !masked_pick_cons in Piece0. rewrite masked_pick_cons in Parent.
      destruct (keep 0) eqn:K; cbn [pred] in Piece0; rewrite ?K in Piece0.
      * rewrite Parent,Piece0,MPar. apply pack_terminal.
        eapply certifies_change; [apply perm_swap|]. apply intro_par_correct.
        eapply certifies_change; [|apply par_identity_correct].
        -- transitivity (mask B a::dual (par_list (mask B a::mask B b::masked_pick B x (fun i => keep (S i))))::
              mask B b::masked_pick B x (fun i => keep (S i))).
           ++ apply perm_swap.
           ++ constructor. apply perm_swap.
        -- rewrite <- Piece0. apply PieceClosed.
      * rewrite <- Piece0 in Parent. rewrite Parent. apply pack_terminal,par_identity_correct,PieceClosed. }
  { rewrite masked_pick_cons,masked_pick_append in Parent.
      rewrite masked_pick_cons in Piece0,Piece1. cbn [Nat.eqb] in Piece0,Piece1.
      set (g := masked_pick B x (fun i => keep (S i))) in *.
      set (h := masked_pick B y (fun i => keep (S (length x+i)))) in *.
      assert (Y : masked_pick B y (fun i => keep (length x+S i)) = h).
      { apply masked_pick_ext. intros i J; now rewrite Nat.add_succ_r. }
      rewrite Y in Piece1. destruct (keep 0) eqn:K.
      * rewrite eval_row_tensor,Val0,Val1,Parent,Piece0,Piece1,MTensor.
        cbn [nth dual]. apply terminal_tensor_owned; [rewrite <- Piece0|rewrite <- Piece1]; apply PieceClosed.
      * rewrite eval_row_par,Val0,Val1,Parent,Piece0,Piece1.
        apply terminal_tensor_passive; [rewrite <- Piece0|rewrite <- Piece1]; apply PieceClosed. }
  { assert (U : blocked (keys B) e = false) by (unfold blocked,unfolded; now rewrite <- Tag).
      rewrite U,masked_pick_cons in Piece0. simplify_inherited Piece0.
      rewrite masked_pick_cons in Parent. rewrite <- Seq; cbn zeta iota.
      destruct (keep 0).
      * rewrite Parent,Piece0,MPlus. apply (@terminal_plus_owned true).
        -- apply mask_scope; [exact Closed|]. rewrite <- Seq in C. cbn [closed_seq forallb scoped] in C.
           repeat rewrite andb_true_iff in C; tauto.
        -- apply mask_scope; [exact Closed|]. rewrite <- Seq in C. cbn [closed_seq forallb scoped] in C.
           repeat rewrite andb_true_iff in C; tauto.
        -- rewrite <- Piece0. apply PieceClosed.
      * rewrite <- Piece0 in Parent. rewrite Parent. apply pack_terminal,par_identity_correct,PieceClosed. }
  { assert (U : blocked (keys B) e = false) by (unfold blocked,unfolded; now rewrite <- Tag).
      rewrite U,masked_pick_cons in Piece0. simplify_inherited Piece0.
      rewrite masked_pick_cons in Parent. rewrite <- Seq; cbn zeta iota.
      destruct (keep 0).
      * rewrite Parent,Piece0,MPlus. apply (@terminal_plus_owned false).
        -- apply mask_scope; [exact Closed|]. rewrite <- Seq in C. cbn [closed_seq forallb scoped] in C.
           repeat rewrite andb_true_iff in C; tauto.
        -- apply mask_scope; [exact Closed|]. rewrite <- Seq in C. cbn [closed_seq forallb scoped] in C.
           repeat rewrite andb_true_iff in C; tauto.
        -- rewrite <- Piece0. apply PieceClosed.
      * rewrite <- Piece0 in Parent. rewrite Parent. apply pack_terminal,par_identity_correct,PieceClosed. }
  { assert (U : blocked (keys B) e = false) by (unfold blocked,unfolded; now rewrite <- Tag).
      rewrite U,masked_pick_cons in Piece0,Piece1. simplify_inherited Piece0; simplify_inherited Piece1.
      rewrite masked_pick_cons in Parent.
      destruct (keep 0).
      * rewrite eval_row_with,Val0,Val1,Parent,Piece0,Piece1,MWith.
        cbn [nth dual]. apply terminal_with_owned; [rewrite <- Piece0|rewrite <- Piece1]; apply PieceClosed.
      * rewrite eval_row_plus,Val0,Val1,Parent,Piece0,Piece1.
        apply terminal_with_passive; rewrite <- Piece0; apply PieceClosed. }
  { rewrite masked_pick_cons,MBot in Parent. rewrite <- Piece0 in Parent.
      destruct (keep 0); rewrite Parent; [apply terminal_bot_owned|apply pack_terminal,par_identity_correct];
        apply PieceClosed. }
    all:
      lazymatch type of Seq with
      | ?a :: _ = lhs ?eqn =>
          assert (U : unfolded eqn = Some a) by (unfold unfolded; now rewrite <- Tag,<- Seq);
          destruct (@blocked_terminal G B eqn Sched E a U) as [v [V Block]];
          assert (Assign : mask B a = v) by (cbn [mask]; now rewrite V)
      end;
      rewrite Block,masked_pick_cons in Piece0; simplify_inherited Piece0;
      rewrite masked_pick_cons in Parent; rewrite U,V;
      destruct (keep 0) eqn:K.
    all: rewrite <- Piece0 in Parent.
    all: try solve [
      rewrite eval_row_par,eval_constant,Val0,Parent,Assign;
      [cbn [nth dual]; apply terminal_assigned; [eapply assigned_scope; eauto|apply PieceClosed]
      |eapply assigned_scope; eauto]].
    all: rewrite Val0,Parent;
      apply pack_terminal,par_identity_correct,PieceClosed.
Qed.

Definition terminal_profile G root B s (L : local_check G root = true) (M : legal_mark G s) :
  discovered_profile G B (fun _ q => q) (Decorated s (FixedMonitor false)) :=
  @discover_profile G root B (fun _ q => q) s (FixedMonitor false) L M (fixed_monitor_finite G false).

Lemma terminal_profile_state G B s (P : discovered_profile G B (fun _ q => q) (Decorated s (FixedMonitor false))) d :
  In d (vertices_of P) -> state d = FixedMonitor false.
Proof.
  intro I; apply (vertex_spec P) in I.
  induction I as [x [<-|[]]|x y X IH Y]; [reflexivity|].
  apply in_map_iff in Y as [p [<- _]]. exact IH.
Qed.

Definition terminal_candidate G B step seed (P : discovered_profile G B step seed) k :=
  raw G B (marking (nth k (vertices_of P) seed)).
Definition terminal_candidates G B step seed (P : discovered_profile G B step seed) :=
  tabulate (map name (profile_rows P)) (terminal_candidate P).

Lemma terminal_child_value G B step seed (P : discovered_profile G B step seed) d p :
  In d (vertices_of P) -> In p (live_ports G d) ->
  eval_expr (profile_child P d p) (terminal_candidates P) = raw G B (propagate G B (marking d) p).
Proof.
  intros D Port. pose proof (@profile_child_key G B step seed P d p D Port) as At.
  set (next := step_decoration G B step d p) in *.
  set (k := profile_key P next) in *.
  assert (Key : In k (map name (profile_rows P))).
  { eapply Permutation_in; [apply profile_names|]. apply in_seq; split; [lia|].
    apply nth_error_Some; congruence. }
  change (eval_expr (if nonempty (marking next) then Reference k else Constant FBot) (terminal_candidates P) =
    raw G B (marking next)).
  destruct (nonempty (marking next)) eqn:N.
  - change (eval (at_value (terminal_candidates P)) (FVar k) = raw G B (marking next)).
    rewrite eval_var. unfold terminal_candidates. rewrite <- (app_nil_r (tabulate (map name (profile_rows P)) (terminal_candidate P))).
    rewrite tabulate_at by exact Key.
    unfold terminal_candidate. now rewrite (nth_error_nth _ _ _ At).
  - rewrite eval_constant by reflexivity. unfold nonempty,raw,raw_slots,selected in *.
    destruct (slots (marking next)); [reflexivity|discriminate].
Qed.

Definition terminal_profile_bound G root B s
  (L : local_check G root = true) (Cut : cut_free_system G) (Sched : mask_schedule G [] B)
  (C : closed_mask B) (M : legal_mark G s) :
  Arrow (compiled_profile_value (@terminal_profile G root B s L M)) (raw G B s).
Proof.
  set (P := @terminal_profile G root B s L M).
  set (rs := profile_rows P).
  assert (U : NoDup (map name (rs++[]))) by (rewrite app_nil_r; apply profile_names_unique).
  assert (Scope : Forall row_closed (rs++[])) by
    (rewrite app_nil_r; apply (@profile_rows_closed G root); assumption).
  assert (Signs : Forall (fun r => even_rank r = false) rs).
  { apply Forall_forall; intros r I. apply in_profile_rows in I as [K Eq].
    set (d := nth (name r) (vertices_of P) (Decorated s (FixedMonitor false))).
    assert (D : In d (vertices_of P)) by (unfold d; now apply nth_In).
    rewrite Eq at 1. change (Nat.even (colour (state d)) = false).
    now rewrite (@terminal_profile_state G B s P d D). }
  assert (Candidate : forall k, scoped 0 (terminal_candidate P k) = true).
  { intro k; apply par_list_closed; unfold terminal_candidate.
    apply (@raw_slots_closed G root); assumption. }
  pose proof (@simultaneous_bound false rs [] [] (terminal_candidate P) U Scope Signs
    (Forall_nil _) (fun k _ => Candidate k)) as Bound.
  rewrite !app_nil_r in Bound. unfold compiled_profile_value.
  replace (raw G B s) with (terminal_candidate P 0).
  2:{ unfold terminal_candidate. rewrite (nth_error_nth _ _ _ (entry_vertex P)); reflexivity. }
  apply Bound; [|apply profile_has_entry].
  intros r I. apply in_profile_rows in I as [K Eq].
  set (d := nth (name r) (vertices_of P) (Decorated s (FixedMonitor false))).
  assert (D : In d (vertices_of P)) by (unfold d; now apply nth_In).
  assert (Legal : legal_mark G (marking d)).
  { apply (vertex_spec P) in D.
    exact (proj1 (@profile_reachable_data G root B (fun _ q => q) s (FixedMonitor false) L M d D)). }
  rewrite Eq at 2.
  change (Arrow (eval_expr (rhs_for G B (marking d) (profile_child P d)) (terminal_candidates P))
                (raw G B (marking d))).
  exists (reorder [dual (eval_expr (rhs_for G B (marking d) (profile_child P d)) (terminal_candidates P));
                  raw G B (marking d)] (terminal_step G B (marking d))).
  apply reorder_correct. eapply raw_candidate_local; [exact L|exact Cut|exact Sched|exact C|exact Legal|].
  intros p J. destruct (nonempty (marking d)) eqn:Live.
  - apply terminal_child_value; [exact D|]. unfold live_ports. now rewrite Live.
  - assert (Gone : nonempty (marking (step_decoration G B (fun _ q => q) d p)) = false).
    { unfold nonempty in *. destruct (slots (marking d)) eqn:E; [|discriminate].
      cbn [step_decoration marking]. rewrite propagate_filter. unfold premise_mark; cbv zeta.
      rewrite E. lazymatch goal with
      | |- context [filter ?f ?xs] =>
          assert (Nil : filter f xs = []) by
            (transitivity (filter (fun _ : nat => false) xs); [|apply filter_false]; apply filter_ext; intro i;
             destruct (cyclic_parent (equation_at G (site (marking d))) p i); reflexivity);
          now rewrite Nil
      end. }
    unfold profile_child; cbv zeta. rewrite Gone,eval_constant by reflexivity.
    unfold nonempty in Gone. cbn [step_decoration marking] in Gone.
    unfold raw,raw_slots,selected. destruct (slots (propagate G B (marking d) p)); [reflexivity|discriminate].
Defined.

Print Assumptions terminal_profile_bound.
