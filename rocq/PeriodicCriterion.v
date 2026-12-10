(** Exact scope of the finite decision procedure in the manuscript's
    subformula semantics. The second conjunct ranges over all ultimately
    periodic branches and asks for an actual infinite occurrence thread. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Equations Progress Edges PeriodWords PeriodicDDS PeriodRealization SizeToDDS.
Set Implicit Arguments.

Theorem periodic_manuscript_criterion G root :
  progressingb G root = true <->
  local_check G root = true /\
  forall run, edge_branch (graph_edges G) root run -> eventually_periodic run ->
              manuscript_thread G run.
Proof.
  unfold progressingb. rewrite andb_true_iff. split.
  - intros [L C]; split; auto. intros run B U.
    apply (@size_thread_manuscript G root run L B).
    eapply accepted_periodic_threads; eauto.
  - intros [L H]; split; auto. apply periodic_graph_progress.
    + apply local_check_spec in L as [L _]; exact L.
    + intros e E. apply graph_edges_spec in E as (i&v&k&j&f&V&K&F&->).
      cbn; split; apply nth_error_Some; congruence.
    + apply branch_threads_to_periods. intros run B U.
      eapply manuscript_on_periodic; eauto.
Qed.

Print Assumptions periodic_manuscript_criterion.
