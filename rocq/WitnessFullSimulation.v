(** The full simulation factors through the verified cut expansion.
    Extraction retains the cut compiler and the proof-producing replay. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Edges Progress MarkedProfiles ParityMonitor PeriodicDDS PeriodicCriterion
  CutResource SimulationAssembly DirectedConversion ProofBuildCorrect
  WitnessCutStitch WitnessCutClassification WitnessMacroProgress WitnessCutPaths
  WitnessCutLinks WitnessCutTrace WitnessSimulation WitnessCutFreeProgress.
Import ListNotations.
Set Implicit Arguments.

Lemma edge_endpoints G e : In e (graph_edges G) ->
  psource e < length G /\ ptarget e < length G.
Proof.
  intro I. apply graph_edges_spec in I as (i&v&p&j&w&At&Step&Child&->).
  split; cbn [psource ptarget]; apply nth_error_Some; congruence.
Qed.

Theorem cut_expansion_progressing G root :
  progressingb G root = true ->
  progressingb (cut_resource_system G (fresh_generators G (cut_formulas G))) root = true.
Proof.
  unfold progressingb at 1. rewrite andb_true_iff.
  intros [Local Progress]. unfold progressingb. apply andb_true_iff; split.
  - exact (@cut_expansion_locally_checked G root Local).
  - eapply macro_expansion_preserves_progress with (old:=graph_edges G) (entries:=length G).
    + exact Progress.
    + apply edge_endpoints.
    + exact (proj1 (proj1 (local_check_spec _ _) (@cut_expansion_locally_checked G root Local))).
    + exact (@cut_fresh_target_increases G root Local).
    + apply (@cut_expansion_is_macro G root Local).
      intros e E. apply expand_refines.
      * exact (@resource_generators_closed G root _ Local eq_refl).
      * now apply fresh_resource_is_new.
      * intros k a K. exact (@cut_member G e k a E K).
      * exact (proj2 (proj1 (local_check_spec G root) Local) e E).
Qed.

Theorem cut_normalization : cut_resource_preserves.
Proof.
  intros G root a xs Accept Cut. cbv zeta. rewrite <- Cut.
  pose proof (@accepted_local G root Accept) as Local.
  repeat split.
  - exact (@cut_expansion_progressing G root Accept).
  - exact (@cut_expansion_cut_free G root Local).
  - exact (@cut_expansion_has_binder G root a xs Local Cut).
  - exact (@cut_resource_endsequent G root Local).
Qed.

Definition translate_full_with_monitor (F : monitor_finiteness) (Correct : lasso_correctness) G root
  (Accept : progressingb G root = true) : {t : tree | certifies (endsequent G root) t} :=
  @translate_normalizing_with_monitor F Correct cut_normalization G root Accept.

Definition translate_manuscript_progress (F : monitor_finiteness) (Correct : lasso_correctness) G root
  (Local : local_check G root = true) (Progressing : manuscript_progress G root) :
  {t : tree | certifies (endsequent G root) t}.
Proof.
  apply (@translate_full_with_monitor F Correct G root).
  apply periodic_manuscript_criterion. split; [exact Local|].
  intros run Branch _. exact (Progressing run Branch).
Defined.

(** Direct replay of an already suitable coinvariant is cheaper for
    simple inputs. For all other inputs the full theorem constructs a
    proof through the finite comparison systems. *)
Definition translate_by_replay (F : monitor_finiteness) (Correct : lasso_correctness) G root
  (Accept : progressingb G root = true) : {t : tree | certifies (endsequent G root) t}.
Proof.
  destruct (direct (S (length G)) G root) as [t|] eqn:D.
  - exists t. destruct (@direct_with_sound (fun _ => None) (S (length G)) G root t D)
      as [e [At [Root [Check _]]]].
    split; [|exact Check].
    unfold endsequent,equation_at. now rewrite (nth_error_nth _ _ _ At).
  - exact (@translate_full_with_monitor F Correct G root Accept).
Defined.

Definition convert_on_verdict (F : monitor_finiteness) (Correct : lasso_correctness) G root
    b (Verdict : progressingb G root = b) : option {t : tree | certifies (endsequent G root) t}.
Proof.
  destruct b; [|exact None]. exact (Some (@translate_by_replay F Correct G root Verdict)).
Defined.

Definition convert_full_checked (F : monitor_finiteness) (Correct : lasso_correctness) G root :
  option {t : tree | certifies (endsequent G root) t} :=
  @convert_on_verdict F Correct G root (progressingb G root) eq_refl.

Lemma verdict_matches_result F Correct G root b (E : progressingb G root = b) :
  (match @convert_on_verdict F Correct G root b E with Some _ => true | None => false end) = b.
Proof. destruct b; reflexivity. Qed.

Theorem convert_full_accepts (F : monitor_finiteness) (Correct : lasso_correctness) G root :
  (match @convert_full_checked F Correct G root with Some _ => true | None => false end) =
  progressingb G root.
Proof.
  unfold convert_full_checked. apply verdict_matches_result.
Qed.

Print Assumptions cut_normalization.
Print Assumptions translate_full_with_monitor.
Print Assumptions translate_manuscript_progress.
Print Assumptions convert_full_checked.
Print Assumptions convert_full_accepts.
