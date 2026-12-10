(** Reflection from the finite progress check to the general manuscript
    criterion entails LPO. Instantiate the general graph and thread
    definitions at the two-clock system and transport the slot positions
    through the same labelled edges used by the finite checker. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Focus Progress Edges DDSRules PeriodWords PeriodicDDS.
Require Import Omniscience OmniscienceTest OmniscienceThreads.
Import ListNotations.
Import TwoClocks ClockThreads.
Set Implicit Arguments.

Definition clock_run (b:nat -> bool) t :=
  let w := at_time b t in
  let v := fst (at_time b (S t)) in
  PEdge (fst w) v (port_links (row (fst w)) (snd w) (length (lhs (row v)))).

Lemma clock_row b t : nth_error graph (fst (at_time b t)) =
    Some (row (fst (at_time b t))).
Proof.
  unfold at_time. pose proof (proj2 (clock_bounds t)) as H.
  set (i:=t mod 7) in *; set (bit:=b(t/7)); clearbody i bit.
  cases_phase i; destruct bit; reflexivity.
Qed.

Lemma graph_row b t : equation_at graph (fst (at_time b t)) = row (fst (at_time b t)).
Proof. unfold equation_at; now rewrite clock_row. Qed.

Lemma clock_run_branch b : edge_branch (graph_edges graph) 0 (clock_run b).
Proof.
  split; [apply route_root|]. split; [|intro t; reflexivity].
  intro t; apply graph_edges_spec.
  exists (fst (at_time b t)),(row (fst (at_time b t))),(snd (at_time b t)),
         (fst (at_time b (S t))),(row (fst (at_time b (S t)))).
  repeat split; auto using clock_row,route_is_branch.
Qed.

Lemma clock_principal b t i : principal (equation_at graph (psource (clock_run b t))) i =
  principal_at (at_time b t) i.
Proof.
  cbn [clock_run psource]. rewrite graph_row. unfold at_time.
  pose proof (proj2 (clock_bounds t)) as H. set (j:=t mod 7) in *; set (bit:=b(t/7)).
  clearbody j bit. cases_phase j; destruct bit; destruct i; reflexivity.
Qed.

Lemma clock_subformula a f : In a (subformulas f) -> ClockThreads.below a f.
Proof.
  induction f; cbn [subformulas]; intros [<-|T]; try solve [constructor]; try contradiction;
    try (apply in_app_iff in T as [T|T]); eauto using sub_par_l,sub_par_r,sub_tens_l,
      sub_tens_r,sub_plus_l,sub_plus_r,sub_with_l,sub_with_r,sub_mu,sub_nu.
Qed.

Lemma clock_slot b t i : i < length (lhs (equation_at graph (psource (clock_run b t)))) ->
  current_formula b t i = Some (formula_at graph (psource (clock_run b t)) i).
Proof.
  cbn [clock_run psource]. unfold current_formula,formula_at. rewrite graph_row.
  intro B. apply nth_error_nth' with (d:=FZero); exact B.
Qed.

Theorem general_thread_on_clocks b :
    PeriodicDDS.manuscript_thread graph (clock_run b) -> ClockThreads.manuscript_thread b.
Proof.
  intros (d & q & body & bounded & links & princ & rec & least).
  set (s:=fun t => q (t-d)).
  assert (now_at : forall n, s(d+n)=q n) by (intro n; unfold s; f_equal; lia).
  assert (tail : forall (P:nat->Prop), (forall n,P(d+n)) -> forall t,d<=t -> P t).
  { intros P H t L. replace t with (d+(t-d)) by lia. apply H. }
  assert (formula_eq : forall n, current_formula b (d+n) (s(d+n)) =
      Some (formula_at graph (psource (clock_run b (d+n))) (q n))).
  { intro n; rewrite now_at; apply clock_slot,bounded. }
  exists d,s; split.
  - apply tail. intro n. eexists; apply formula_eq.
  - split.
    + apply tail. intro n. rewrite <-Nat.add_succ_r, !now_at.
      destruct (links n) as [ev T]. apply port_links_spec in T as [_ [T _]]. exact T.
    + split.
      * intro N; destruct (princ N) as (n & L & T).
        exists (d+n); split; [lia|]. split; [lia|]. rewrite now_at, <-clock_principal. exact T.
      * exists body; split.
        -- intro N. destruct (rec N) as (n & L & T). exists (d+n).
           split; [lia|]. split; [lia|]. now rewrite formula_eq,T.
        -- intros x R; apply clock_subformula,least. intro N.
           destruct (R (d+N)) as (t & D & L & F). exists (t-d); split; [lia|].
           specialize (formula_eq (t-d)).
           replace (d+(t-d)) with t in formula_eq |- * by lia. congruence.
Qed.

Theorem graph_reflection_implies_LPO :
    (forall G root, progressingb G root = true -> manuscript_progress G root) -> LPO.
Proof.
  intro reflect. apply ClockThreads.semantic_reflection_implies_LPO.
  intros pass b; apply general_thread_on_clocks.
  exact (reflect graph 0 pass _ (clock_run_branch b)).
Qed.

Print Assumptions general_thread_on_clocks.
Print Assumptions graph_reflection_implies_LPO.
