(** A size-test witness surviving the old mask cannot keep crossing the
    newly blocked least binder. The argument uses its explicit cutoff. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Sorted Sorting.Permutation.
Require Import Kernel Equations Edges Progress DDSRules PeriodWords PeriodicDDS ParityMonitor
  MarkedProfiles MaskingSchedule ProofBuildCorrect RawSubformula SizeToDDS WitnessThreads.
Import ListNotations.
Set Implicit Arguments.

Definition unblocked_size_steps G B run start h slots hits :=
  forall n, exists ev,
    In (slots n,slots (S n),ev) (plinks (run (start+n))) /\
    (slots n <> 0 \/ blocked (keys B) (equation_at G (psource (run (start+n)))) = false) /\
    observed h ev = Some (hits n).

Lemma observed_true_is_greatest h ev :
  observed h ev = Some true -> ev = Some (h,true).
Proof.
  destruct ev as [[k flag]|]; [|discriminate].
  cbn [observed]. destruct (h <=? k); [|discriminate].
  injection 1 as E. apply andb_true_iff in E as [-> K]. now apply Nat.eqb_eq in K as <-.
Qed.

Lemma unfolding_event_shape e i k sign :
  occurrence_event e i = Some (k,sign) ->
  i = 0 /\ exists a, unfolded e = Some a /\ formula_size a = k.
Proof.
  destruct e as [g r cs]; destruct i,r as [r|],g as [|f g]; cbn [occurrence_event label lhs]; try discriminate.
  all: try (destruct r; try discriminate).
  all: destruct f; try discriminate; injection 1 as <- <-;
    split; [reflexivity|eexists; split; reflexivity].
Qed.

Lemma actual_equation G e : In e (graph_edges G) ->
  DDSRules.equation_at G (psource e) = ParityMonitor.equation_at G (psource e).
Proof.
  intro W. apply graph_edges_spec in W as (i&eq&k&j&f&At&T&D&Go).
  rewrite Go. cbn [psource]. unfold DDSRules.equation_at,ParityMonitor.equation_at.
  rewrite At. now rewrite (nth_error_nth _ _ _ At).
Qed.

Lemma size_cutoff_after_schedule G root run B a rest start h slots hits :
  edge_branch (graph_edges G) root run -> mask_schedule G (a::rest) B ->
  unblocked_size_steps G B run start h slots hits ->
  (forall j, exists n, j <= n /\ hits n = true) ->
  formula_size a <= h.
Proof.
  intros [_ [Edges _]] [Order [Sorted Smaller]] Steps Accept.
  destruct (Accept 0) as [n [_ Hit]].
  destruct (Steps n) as [ev [Link [Open Event]]]. rewrite Hit in Event.
  apply observed_true_is_greatest in Event as ->.
  pose proof (link_event G _ _ _ _ (Edges (start+n)) Link) as E.
  rewrite (@actual_equation _ _ (Edges (start+n))) in E.
  destruct (@unfolding_event_shape (equation_at G (psource (run (start+n)))) (slots n) h true (eq_sym E))
    as [Zero [g [U H]]].
  assert (G0 : In g (binder_order G)).
  { apply binder_order_spec. exists (equation_at G (psource (run (start+n)))); split; [|exact U].
    pose proof (Edges (start+n)) as Ed. apply graph_edges_spec in Ed as (i&e&p&j&f&At&T&D&Go).
    rewrite Go; cbn [psource]. unfold equation_at. rewrite (nth_error_nth _ _ _ At).
    now apply nth_error_In in At. }
  assert (Unblocked : ~ In g (keys B)).
  { intros I; destruct Open as [Nonzero|Blocked]; [contradiction|].
    unfold blocked in Blocked. rewrite U in Blocked.
    assert (True : existsb (formula_eqb g) (keys B) = true).
    { apply existsb_exists. exists g; split; [exact I|apply formula_eqb_refl]. }
    congruence. }
  assert (Pending : In g (a::rest)).
  { assert (K : In g (keys B++a::rest)) by (eapply Permutation_in; [symmetry; exact Order|exact G0]).
    apply in_app_or in K as [K|K]; [contradiction|exact K]. }
  rewrite <- H. destruct Pending as [<-|T]; [apply Nat.le_refl|].
  inversion Sorted as [|? ? S A]; subst. exact (proj1 (Forall_forall _ _) A _ T).
Qed.

Theorem least_cutoff_excludes_mask_crossing G root run B b rest start h slots hits :
  local_check G root = true -> edge_branch (graph_edges G) root run ->
  mask_schedule G (FMu b::rest) B ->
  unblocked_size_steps G B run start h slots hits ->
  (forall j, exists n, j <= n /\ hits n = true) ->
  forall n,
    formula_at G (psource (run (start+n))) (slots n) = FMu b ->
    occurrence_event (equation_at G (psource (run (start+n)))) (slots n) <>
      Some (formula_size (FMu b),false).
Proof.
  intros L Path Schedule Steps Inf n Eq.
  pose proof (@size_cutoff_after_schedule G root run B (FMu b) rest start h slots hits Path Schedule Steps Inf) as Bound.
  pose proof Path as [_ [Edges _]].
  rewrite <- (@actual_equation _ _ (Edges (start+n))).
  apply (@least_unfolding_excluded G root run start h slots hits b L Path); auto.
  intro k; destruct (Steps k) as [ev [Link [_ O]]].
  unfold atomic_trace. exists (slots k),(slots (S k)),ev. cbn [origin dest cutoff hit]. auto.
Qed.

Print Assumptions least_cutoff_excludes_mask_crossing.
