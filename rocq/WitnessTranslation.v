(** Assemble the manuscript's translator. The remaining graph-theoretic
    premise is stated for the concrete comparisons actually replayed. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Edges FiniteFold Polynomial ProofBuild ProofBuildCorrect
  MarkedProfiles MaskSyntax MaskingSchedule ParityMonitor CompileEquations EquationBlockCorrect
  DirectedConversion SimulationAssembly Transfer CutResource CutDischargeCorrect PersistenceCompiler
  WitnessEquations WitnessCoinduction WitnessProfiles WitnessFull WitnessCharts
  WitnessPin WitnessMasking WitnessSimulation WitnessCompareGraph WitnessArena WitnessUnfoldPort WitnessComparison
  WitnessPersistenceCheck.
Import ListNotations.
Set Implicit Arguments.

Lemma empty_chart G root (L : local_check G root = true) (c : profile_chart G)
  (Closed : closed_mask (chart_mask c)) (Empty : nonempty (chart_start c) = false) :
  chart_value c 0 = FBot.
Proof.
  unfold chart_value. set (P := chart_data c).
  set (r := profile_row P 0).
  assert (R : name r = 0) by reflexivity.
  assert (I : In r (chart_rows c)).
  { apply in_profile_rows. rewrite R. split; [apply chart_entry_valid|reflexivity]. }
  rewrite <- R at 1.
  apply (@constant_coordinate _ [] r FBot).
  - apply profile_names_unique.
  - exact (@profile_rows_closed G root _ _ _ P L Closed).
  - constructor.
  - exact I.
  - unfold r. cbn [profile_row rhs]. change (rhs_for G (chart_mask c) (chart_mark c 0) (chart_operand c 0) = Constant FBot).
    rewrite chart_entry_mark. unfold rhs_for; cbv zeta. now rewrite Empty.
  - reflexivity.
Qed.

Section Translation.
Context (G : system) (root : nat) (Local : local_check G root = true) (F : monitor_finiteness).

Definition configured B a p s (M : legal_mark G s) := @make_setup G root B a p s Local F M.

Definition comparison_on B a p s M (Fresh : ~ In a (keys B)) :=
  @make_comparison_graph G (@configured B a p s M) root Local Fresh.

Definition concrete_persistence : Prop :=
  forall B a rest p s (M : legal_mark G s) (Sched : mask_schedule G (a::rest) B),
  closed_mask B -> scoped 0 p = true -> nonempty s = true ->
  let graph := @comparison_on B a p s M (proj1 (proj2 (schedule_lookup Sched))) in
  finite_persistence (strict_arena graph).

Definition transfer_from_comparison (Cut : cut_free_system G) (Persistence : concrete_persistence) :
  transfer_witnesses G (@simulation_value G root Local F).
Proof.
  intros B a rest p s M Sched Closed Lift Birth.
  set (Fresh := proj1 (proj2 (schedule_lookup Sched))).
  assert (P : scoped 0 p = true).
  { exact (proj2 (entailment_scoped (certifies_as_perm (proj2_sig Lift)))). }
  set (C := @configured B a p s M).
  set (graph := @comparison_on B a p s M Fresh).
  assert (Orig : chart_value (negative_chart C) 0 = @simulation_value G root Local F B s).
  { unfold C,configured,make_setup; cbn [negative_chart]. apply make_chart_value. }
  assert (New : chart_value (positive_chart C 0) 0 = @simulation_value G root Local F ((a,p)::B) s).
  { unfold C,configured,make_setup; cbn [positive_chart].
    pose proof (proj2 (proj2 (@make_origin_chart_fields G root B a p s 0 Local F M (or_introl eq_refl)))) as W.
    unfold origin_policy,origin_start in W; cbn [Nat.eqb negb] in W.
    now rewrite andb_false_r in W. }
  rewrite <- Orig,<- New.
  destruct (nonempty s) eqn:Live.
  - assert (B0 : @birth_proofs G C).
    { intros i I. unfold C,configured,make_setup in I |- *; cbn [positive_chart introduced proposed] in *.
      assert (Start : In (S i) (comparison_origins G a)) by (right; now apply in_map).
      rewrite (proj2 (proj2 (@make_origin_chart_fields G root B a p s (S i) Local F M Start))).
      unfold origin_policy,origin_start,upper_shape in *. cbn [Nat.eqb negb andb].
      rewrite andb_true_r. exact (Birth i I). }
    assert (Persist := @Persistence B a rest p s M Sched Closed P Live).
    apply (@comparison_from_replay G C graph root Local Fresh Closed P Live).
    exact (@replay_checked G C graph root Local Fresh Closed P Cut Lift B0 Persist).
  - assert (Neg : chart_value (negative_chart C) 0 = FBot).
    { apply (@empty_chart G root Local); [exact Closed|exact Live]. }
    assert (Pos : chart_value (positive_chart C 0) 0 = FBot).
    { apply (@empty_chart G root Local).
      - unfold C,configured,make_setup; cbn [positive_chart make_origin_chart make_chart chart_mask].
        unfold origin_policy; cbn [Nat.eqb negb]. rewrite andb_false_r. now constructor.
      - exact Live. }
    rewrite Neg,Pos. apply arrow_id; reflexivity.
Defined.

Definition simulate_cutfree_binders (Cut : cut_free_system G) (B : binder_order G <> [])
    (P : concrete_persistence) : {t : tree | certifies (endsequent G root) t}.
Proof.
  destruct (@assemble_witness G root Local Cut F B (@transfer_from_comparison Cut P)) as [t T].
  exists (reorder (endsequent G root) t). now apply reorder_correct.
Defined.

End Translation.

Print Assumptions transfer_from_comparison.
Print Assumptions simulate_cutfree_binders.

(** These predicates are obligations, with no axiom declaration. The
    theorem below also handles cyclic cuts once normalization is verified. *)
Definition progressing_comparisons (F : monitor_finiteness) : Prop :=
  forall G i (Accept : progressingb G i = true), cut_free_system G -> binder_order G <> [] ->
    @concrete_persistence G i (@accepted_local G i Accept) F.

Definition translate_acyclic G i (Accept : progressingb G i = true) (NoBinder : binder_order G = []) :
    {t : tree | certifies (endsequent G i) t}.
Proof.
  pose proof (@accepted_local G i Accept) as Local.
  pose proof (@empty_binders_replay G i Accept NoBinder) as Good.
  assert (InG : i < length G) by exact (proj1 (proj1 (local_check_spec _ _) Local)).
  pose proof (@nth_error_nth' equation G i (Equation [] (CFin RTop) []) InG) as At.
  pose proof (@finite_fold_total G i (equation_at G i) Local At Good) as Total.
  destruct (finite_fold G i) as [t|] eqn:E.
  - exists t. destruct Total as [w [W [Root Check]]]. injection W as <-. exact (conj Root Check).
  - exfalso. destruct Total as [w [W _]]; discriminate.
Defined.

Definition translate_cutfree (F : monitor_finiteness) (P : progressing_comparisons F) G i
    (Accept : progressingb G i = true) (Cut : cut_free_system G) :
    {t : tree | certifies (endsequent G i) t}.
Proof.
  destruct (list_eq_dec formula_dec (binder_order G) []) as [E|E].
  - exact (@translate_acyclic G i Accept E).
  - exact (@simulate_cutfree_binders G i (@accepted_local G i Accept) F Cut E (@P G i Accept Cut E)).
Defined.

Definition translate_with_normalization (F : monitor_finiteness) (P : progressing_comparisons F)
    (Normalize : cut_resource_preserves) G i (Accept : progressingb G i = true) :
    {t : tree | certifies (endsequent G i) t}.
Proof.
  destruct (cut_formulas G) as [|a xs] eqn:Cut.
  - apply (@translate_cutfree F P G i Accept),no_cut_labels,Cut.
  - set (gen := fresh_generators G (a::xs)).
    set (expanded := cut_resource_system G gen).
    pose proof (@Normalize G i a xs Accept Cut) as [E [NoCut [_ End]]]. fold gen expanded in E,NoCut,End.
    destruct (@translate_cutfree F P expanded i E (@no_cut_labels expanded NoCut)) as [t T].
    exists (reorder (endsequent G i) (cut_on (resource gen) t (discharge gen))).
    apply remove_resource_correct.
    + exact (@resource_generators_closed G i (a::xs) (@accepted_local G i Accept) Cut).
    + rewrite <- End. now apply certifies_as_perm.
Defined.

Print Assumptions translate_with_normalization.
