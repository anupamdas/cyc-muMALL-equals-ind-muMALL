(** Print each specification alongside its axiom audit. Run from rocq/_build
    with [rocq compile Audit.v] after checking the project. *)
Require Import Kernel PolynomialEquations SideCycle FiniteFold PeriodicDDS
  PeriodicCriterion OmniscienceThreads ClockBridge FairSearch Converter.

Check Kernel.check_sound.
Print Assumptions Kernel.check_sound.
Check PolynomialEquations.translate_source.
Print Assumptions PolynomialEquations.translate_source.
Check SideCycle.translate_source.
Print Assumptions SideCycle.translate_source.
Check accessible_finite_fold.
Print Assumptions accessible_finite_fold.
Check periodic_manuscript_criterion.
Print Assumptions periodic_manuscript_criterion.
Check rejected_manuscript_branch.
Print Assumptions rejected_manuscript_branch.
Check graph_reflection_implies_LPO.
Print Assumptions graph_reflection_implies_LPO.
Check fast_at_sound.
Print Assumptions fast_at_sound.
Check translate_spec.
Print Assumptions translate_spec.
Check search_iff_provable.
Print Assumptions search_iff_provable.
Check translate_finite_region.
Print Assumptions translate_finite_region.
Print FullFiniteConversion.
Print FullManuscriptConversion.
Check finite_conversion_suffices.
Print Assumptions finite_conversion_suffices.

Require Import EquationTerms EquationEvidence PersistenceCompiler DirectedExamples.

Check persistence_from_closed_walks.
Print Assumptions persistence_from_closed_walks.
Check PersistenceCompiler.compile.
Print Assumptions PersistenceCompiler.compile.
Check eliminate_unfold.
Print Assumptions eliminate_unfold.
Check close_greatest_outer.
Print Assumptions close_greatest_outer.
Check freeze_exact.
Print Assumptions freeze_exact.
Check homogeneous_block.
Print Assumptions homogeneous_block.
Check copy_least.
Print Assumptions copy_least.
Check copy_greatest.
Print Assumptions copy_greatest.

Require Import ParityMonitor ArenaReplay DirectedConversion.

Print lasso_correctness.
Print directed_conversion_complete.
Check trace_buchi_bounded.
Print Assumptions trace_buchi_bounded.
Check returning_agrees.
Print Assumptions returning_agrees.
Check manuscript_convert_sound.
Print Assumptions manuscript_convert_sound.
Check directed_convert_sound.
Print Assumptions directed_convert_sound.
Check directed_convert_finite_context.
Print Assumptions directed_convert_finite_context.

Require Import ProofBuildCorrect EquationSolverCorrect EquationBlockCorrect
  EquationPinCorrect MaskSyntax MaskingCorrect CutDischargeCorrect SimulationAssembly.
Print Assumptions reorder_correct.
Print Assumptions map_ent_correct.
Print Assumptions inferred_correct.
Print Assumptions infer_bound_correct.
Print Assumptions head_body_apply.
Print Assumptions valuation_cons.
Print Assumptions block_bound_correct.
Print Assumptions pin_block_correct.
Print Assumptions pin_exact_homogeneous.
Print Assumptions mask_variable_inst.
Print Assumptions mask_subst_small.
Check upper_bound_correct.
Print Assumptions upper_bound_correct.
Check compile_cutfree_assembly.
Print Assumptions compile_cutfree_assembly.
Print Assumptions discharge_correct.
Print Assumptions remove_resource_correct.
Print Assumptions empty_binders_replay.
Print cutfree_profile_bounds.
Print cut_resource_preserves.
Check directed_complete_from_profile_bounds.
Print Assumptions directed_complete_from_profile_bounds.
Check certified_directed_convert.
Print Assumptions certified_directed_convert.

Require Import WitnessEquations WitnessPin WitnessBlocks WitnessCopy WitnessFinite WitnessProfiles
  WitnessCoinduction WitnessPorts.
Check compare_solutions.
Print Assumptions compare_solutions.
Check freeze_many_solution.
Print Assumptions freeze_many_solution.
Check simultaneous_bound.
Print Assumptions simultaneous_bound.
Check discover.
Print Assumptions discover.
Check copy_solutions.
Print Assumptions copy_solutions.
Check coinduction_at_head.
Print Assumptions coinduction_at_head.
Print Assumptions profile_rows_closed.
Print Assumptions port_tensor.
Print Assumptions port_with.

Require Import WitnessFull WitnessThreads WitnessPriority WitnessReplay WitnessExamples.
Check full_profile_bound.
Print Assumptions full_profile_bound.
Check least_unfolding_excluded.
Print Assumptions least_unfolding_excluded.
Print Assumptions refined_walk_roles.
Check replay_witness.
Print Assumptions replay_witness.
Print Assumptions loop_replay_goal.

Require Import WitnessRaw WitnessTerminal WitnessMasking WitnessLocal WitnessTags WitnessSimulation.
Print Assumptions discover_value_irrelevant.
Check terminal_profile_bound.
Print Assumptions terminal_profile_bound.
Check build_upper.
Print Assumptions build_upper.
Print Assumptions port_leaf.
Print Assumptions add_newborn_spec.
Print Assumptions inherited_owned.
Check assemble_witness.
Print Assumptions assemble_witness.

Require Import WitnessDecoration.
Check advance_colours_spec.
Print Assumptions advance_colours_spec.
Print Assumptions advance_marks_exact.

Require Import WitnessCharts WitnessCompareGraph WitnessCompareFinite WitnessDual WitnessArena
  WitnessRankRows WitnessRouting WitnessBucketCopy WitnessRoleRows WitnessPortInput WitnessPortFormula
  WitnessLocalRules WitnessUnfoldPort WitnessPersistenceCheck WitnessComparison WitnessTranslation.
Print Assumptions reachable_partition.
Print Assumptions indexed_comparison.
Print Assumptions value_dual.
Print Assumptions operand_projection.
Print Assumptions compare_grouped_copy.
Check base_to_chart.
Print Assumptions base_to_chart.
Check padded_premise.
Print Assumptions padded_premise.
Check fix_shape.
Print Assumptions fix_shape.
Check comparison_local.
Print Assumptions comparison_local.
Check check_persistence_spec.
Print Assumptions check_persistence_spec.
Check compare_after_check.
Print Assumptions compare_after_check.
Print concrete_persistence.
Check simulate_cutfree_binders.
Print Assumptions simulate_cutfree_binders.
Check translate_with_normalization.
Print Assumptions translate_with_normalization.

Require Import WitnessLassoPath WitnessMonitor WitnessTrack WitnessCycleSign.
Print Assumptions comparison_lasso_path.
Print Assumptions periodic_monitor_correct.
Print Assumptions continued_track.
Print Assumptions switched_track.
Print Assumptions negative_or_old_even.

Require Import WitnessHistory WitnessMaskedThread WitnessBuchi WitnessThreadPath WitnessOwner
  WitnessTraceAcceptance WitnessSettling WitnessLiveRun WitnessCutFreeProgress.
Print Assumptions trace_run_decodes.
Print Assumptions trace_run_encodes.
Print Assumptions least_switches_stop.
Print Assumptions settling_yields.
Check monitor_supplies_persistence.
Print Assumptions monitor_supplies_persistence.
Check translate_cutfree_with_monitor.
Print Assumptions translate_cutfree_with_monitor.
Check convert_cutfree_checked.
Print Assumptions convert_cutfree_checked.
Check translate_normalizing_with_monitor.
Print Assumptions translate_normalizing_with_monitor.

Require Import WitnessCutLayout WitnessCutRules WitnessCutExpand.
Check expanded_entry_sequence.
Print Assumptions expanded_entry_sequence.
Check expand_local.
Print Assumptions expand_local.

Require Import WitnessCutStitch WitnessCutClassification WitnessMacroProgress WitnessCutTrace WitnessFullSimulation.
Print Assumptions cut_resource_endsequent.
Print Assumptions cut_expansion_locally_checked.
Print Assumptions cut_expansion_cut_free.
Print Assumptions macro_expansion_preserves_progress.
Print Assumptions expand_refines.
Check cut_normalization.
Print Assumptions cut_normalization.
Check translate_full_with_monitor.
Print Assumptions translate_full_with_monitor.
Check translate_manuscript_progress.
Print Assumptions translate_manuscript_progress.
Check convert_full_accepts.
Print Assumptions convert_full_accepts.
