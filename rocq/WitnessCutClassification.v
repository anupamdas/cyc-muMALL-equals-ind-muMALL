(** The stitched system is cut-free, and an expanded cut contributes an
    unfolded least fixed point. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations ProofBuild CompileEquations ParityMonitor MarkedProfiles MaskingSchedule SimulationAssembly
  CutResource WitnessCompareFinite WitnessCutLayout WitnessCutRules WitnessCutExpand
  WitnessCutStitch WitnessCutNoCuts.
Import ListNotations.
Set Implicit Arguments.

Lemma cut_stitch_coverage G cuts rows last :
  stitch_all (map (expand G cuts) G) 0 (length G) = (rows,last) ->
  forall e, In e (cut_resource_system G cuts) -> exists i, In (i,e) rows.
Proof.
  intros E e M. unfold cut_resource_system in M. rewrite E in M.
  apply in_map_iff in M as [i [Value Range]].
  pose proof (@cut_stitch_bindings G cuts rows last E) as P.
  assert (Key : In i (map fst rows)) by (eapply Permutation_in; [symmetry; exact P|exact Range]).
  apply in_map_iff in Key as [[j d] [<- K]]. cbn [fst] in *.
  assert (N : NoDup (map fst rows)) by (eapply Permutation_NoDup; [symmetry; exact P|apply seq_NoDup]).
  rewrite (@get_unique_pair _ rows (Equation [] (CFin ROne) []) j d N K) in Value.
  subst e. now exists j.
Qed.

Theorem cut_expansion_cut_free G root :
  local_check G root = true ->
  cut_formulas (cut_resource_system G (fresh_generators G (cut_formulas G))) = [].
Proof.
  intros Local.
  pose proof (proj2 (proj1 (local_check_spec _ _) Local)) as WF.
  set (gen := fresh_generators G (cut_formulas G)).
  unfold cut_formulas at 1.
  destruct (stitch_all (map (expand G gen) G) 0 (length G)) as [rows last] eqn:E.
  assert (All : forall e, In e (cut_resource_system G gen) -> ordinary_rule (label e)).
  { intros e I. destruct (@cut_stitch_coverage G gen rows last E e I) as [i At].
    assert (Here : In (label e) (map (fun x => label (snd x)) rows)).
    { apply in_map_iff. exists (i,e); auto. }
    pose proof (@stitch_forest_rules (map (expand G gen) G) 0 (length G)) as Rules.
    rewrite E in Rules. rewrite Rules in Here.
    apply in_flat_map in Here as [d [Elem Used]].
    apply in_map_iff in Elem as [old [<- Old]].
    apply (@Forall_forall _ ordinary_rule (fragment_rules (expand G gen old))).
    - now apply expand_ordinary,WF.
    - exact Used. }
  assert (Empty : flat_map (fun e => match label e with CFin (RCut _ a) => [a] | _ => [] end)
    (cut_resource_system G gen) = []).
  { apply length_zero_iff_nil. destruct (flat_map _ _) as [|a x] eqn:F; [reflexivity|].
    exfalso. assert (M : In a (flat_map
      (fun e => match label e with CFin (RCut _ f) => [f] | _ => [] end) (cut_resource_system G gen)))
      by (rewrite F; now left).
    apply in_flat_map in M as [e [I J]]. pose proof (All e I) as No.
    destruct (label e) eqn:L; [destruct r|]; try contradiction. exact (No _ _ eq_refl). }
  now rewrite Empty.
Qed.

Lemma failing_fragment G cuts : ~ local_fragment G cuts (fail).
Proof.
  intro D. apply cyclic_premises_spec in D. discriminate.
Qed.

Lemma exchanges_reflect G cuts p n d :
  local_fragment G cuts (exchanges G cuts p n d) ->
  local_fragment G cuts d /\ incl (fragment_rules d) (fragment_rules (exchanges G cuts p n d)).
Proof.
  revert d. induction n as [|n IH]; intros d Local; [now split|].
  cbn [exchanges] in *. destruct (adjacent (p+n) (fragment_seq G cuts d)).
  - destruct (IH _ Local) as [[_ L] I]. split; [exact L|].
    intros r R; apply I; now right.
  - exfalso. exact (@failing_fragment G cuts Local).
Qed.

Lemma order_reflect G cuts want index d :
  local_fragment G cuts (order_from G cuts index want d) ->
  local_fragment G cuts d /\ incl (fragment_rules d) (fragment_rules (order_from G cuts index want d)).
Proof.
  revert index d. induction want as [|a want IH]; intros index d Local; [now split|].
  cbn [order_from] in *. destruct (seek a (skipn index (fragment_seq G cuts d))).
  - destruct (IH _ _ Local) as [L I]. destruct (@exchanges_reflect G cuts index n d L) as [R K].
    split; [exact R|eapply incl_tran; eauto].
  - exfalso. exact (@failing_fragment G cuts Local).
Qed.

Lemma verified_cut_emits_mu G gen e k a : label e = CFin (RCut k a) ->
  equation_well_formed G e -> local_fragment G gen (expand G gen e) ->
  In (CFin RMu) (fragment_rules (expand G gen e)).
Proof.
  intros Label WF Local. destruct (@well_formed_cut_ports G e k a WF Label) as [i [j IJ]].
  unfold expand in *. rewrite Label,IJ in Local |- *.
  apply (proj2 (@order_reflect G gen _ 0 _ Local)). now left.
Qed.

Theorem cut_expansion_has_binder G root a cuts :
  local_check G root = true -> cut_formulas G = a::cuts ->
  binder_order (cut_resource_system G (fresh_generators G (cut_formulas G))) <> [].
Proof.
  intros Local Cut Empty.
  set (gen := fresh_generators G (cut_formulas G)).
  assert (M : In a (cut_formulas G)) by (rewrite Cut; now left).
  unfold cut_formulas in M. apply nodup_In,in_flat_map in M as [old [Old Apart]].
  destruct (label old) as [r|] eqn:CutRule; [destruct r|]; try contradiction.
  pose proof (proj2 (proj1 (local_check_spec _ _) Local) _ Old) as WF.
  pose proof (@resource_generators_closed G root (cut_formulas G) Local eq_refl) as Closed.
  destruct (@expand_local G gen old Closed (fun k a0 => @cut_member G old k a0 Old) WF) as [_ L].
  pose proof (@verified_cut_emits_mu G gen old _ _ CutRule WF L) as Mu.
  assert (F : In (CFin RMu) (flat_map fragment_rules (map (expand G gen) G))).
  { apply in_flat_map. exists (expand G gen old). split; [now apply in_map|exact Mu]. }
  destruct (stitch_all (map (expand G gen) G) 0 (length G)) as [rows last] eqn:E.
  pose proof (@stitch_forest_rules (map (expand G gen) G) 0 (length G)) as Rules.
  rewrite E in Rules. rewrite <- Rules in F. apply in_map_iff in F as [[i e] [Label At]].
  cbn [snd] in Label.
  pose proof (@cut_stitch_reads G gen rows last E i e At) as Read.
  assert (Elem : In e (cut_resource_system G gen)) by now apply nth_error_In in Read.
  pose proof (proj2 (proj1 (local_check_spec _ _)
    (@cut_expansion_locally_checked G root Local)) _ Elem) as [_ [ps [Rule _]]].
  apply cyclic_premises_spec in Rule. rewrite Label in Rule. cbn [cyclic_premises premises] in Rule.
  destruct (lhs e) as [|f fs] eqn:S; [discriminate|]. destruct f; try discriminate.
  pose proof (proj2 (binder_order_spec (cut_resource_system G gen) (FMu f)) ltac:(exists e; split; [exact Elem|unfold unfolded; now rewrite Label,S])) as P.
  fold gen in Empty. rewrite Empty in P. contradiction.
Qed.

Print Assumptions cut_expansion_cut_free.
Print Assumptions cut_expansion_has_binder.
