(** Extend the local fragment checks to the numbered system. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations ProofBuild ProofBuildCorrect Substitution ParityMonitor
  CompileEquations SimulationAssembly DirectedConversion CutResource CutDischargeCorrect
  WitnessCompareFinite WitnessCutLayout WitnessCutRules WitnessCutExpand.
Import ListNotations.
Set Implicit Arguments.

Lemma cut_member G e k a : In e G -> label e = CFin (RCut k a) ->
  In a (fresh_generators G (cut_formulas G)).
Proof.
  intros E L. unfold fresh_generators. apply in_or_app; left.
  unfold cut_formulas. apply nodup_In,in_flat_map. exists e. rewrite L. split; [exact E|now left].
Qed.

Lemma cut_resource_closed cuts : closed_seq cuts = true -> scoped 0 (resource cuts) = true.
Proof.
  intro C. pose proof (join_list_closed _ (tokens_closed cuts C)) as J.
  unfold resource,resource_body. cbn [scoped].
  assert (P : scoped 1 (join_list (tokens cuts)) = true) by (exact (@scoped_weaken _ 0 1 (Nat.le_0_l _) J)).
  now rewrite P.
Qed.

Lemma cyclic_premises_closed r g ps :
  cyclic_step r g ps -> closed_seq g = true ->
  Forall (fun p => closed_seq p = true) ps.
Proof.
  intros R. destruct R as [r g ps N S|b g].
  - destruct S as [a|x y a A|x y a b|x a b|x y a b|x a b|x a b|x a b| |x|x|x b|x b c C].
    all: try solve [intro; constructor].
    + rewrite closed_append. intros [L R]. repeat constructor; apply closed_cons; now rewrite ?scoped_dual.
    + intro C. constructor; [|constructor]. eapply closed_perm; [|exact C].
      apply Permutation_app_head,perm_swap.
    + rewrite !closed_cons. cbn [scoped]. rewrite andb_true_iff. intros [[A B] R].
      constructor; [|constructor]. apply closed_cons. split; [exact A|now apply closed_cons].
    + rewrite closed_cons,closed_append. cbn [scoped]. rewrite andb_true_iff.
      intros [[A B] [L R]]. repeat constructor; apply closed_cons; auto.
    + rewrite closed_cons. cbn [scoped]. rewrite andb_true_iff. intros [[A _] C].
      repeat constructor; apply closed_cons; auto.
    + rewrite closed_cons. cbn [scoped]. rewrite andb_true_iff. intros [[_ B] C].
      repeat constructor; apply closed_cons; auto.
    + rewrite closed_cons. cbn [scoped]. rewrite andb_true_iff. intros [[A B] C].
      repeat constructor; apply closed_cons; auto.
    + rewrite closed_cons. intros [_ R]; now repeat constructor.
    + rewrite closed_cons. intros [B R]. constructor; [|constructor].
      apply closed_cons; split; [|exact R]. apply scoped_inst; exact B.
    + exfalso; now apply (N c).
  - rewrite closed_cons. intros [B R]. constructor; [|constructor].
    apply closed_cons; split; [|exact R]. apply scoped_inst; exact B.
Qed.

Lemma _stitch_fragment_well_formed G cuts output d reserved next r rows last :
  stitch d reserved next = (r,rows,last) ->
  (forall i, i < length G -> refers output i (fragment_seq G cuts (Hole i))) ->
  (forall i e, In (i,e) rows -> nth_error output i = Some e) ->
  closed_seq (fragment_seq G cuts d) = true ->
  local_fragment G cuts d ->
  refers output r (fragment_seq G cuts d) /\
  forall i e, In (i,e) rows -> equation_well_formed output e.
Proof.
  revert reserved next r rows last.
  induction d as [hole|label seq|label seq d IH|label seq p IH q JH];
    intros reserved next r rows last Stitch Holes Read Scope Rules.
  - cbn [stitch] in Stitch. injection Stitch as <- <- <-.
    split; [now apply Holes|contradiction].
  - destruct reserved as [id|]; cbn [stitch] in Stitch;
      injection Stitch as <- <- <-;
      (split; [eexists; split; [apply Read; now left|reflexivity]|]).
    all: intros i e [H|[]]; injection H as <- <-.
    all: split; [exact Scope|exists []; split; [exact Rules|constructor]].
  - cbn [stitch] in Stitch.
    destruct (match reserved with Some id => (id,next) | None => (next,S next) end) as [here start] eqn:Alloc.
    destruct (stitch d None start) as [[dst tail] stop] eqn:E.
    injection Stitch as <- <- <-.
    destruct Rules as [Rule Good]. assert (C : closed_seq (fragment_seq G cuts d) = true).
    { pose proof (cyclic_premises_closed Rule Scope) as H. now inversion H. }
    destruct (@IH None start dst tail stop E Holes (fun i e K => Read i e (or_intror K)) C Good) as [Ref WF].
    split.
    + eexists; split; [apply Read; now left|reflexivity].
    + intros i e [H|T]; [|now apply WF in T].
      injection H as <- <-. split; [exact Scope|].
      exists [fragment_seq G cuts d]. split; [exact Rule|now repeat constructor].
  - cbn [stitch] in Stitch.
    destruct (match reserved with Some id => (id,next) | None => (next,S next) end) as [here start] eqn:Alloc.
    destruct (stitch p None start) as [[left ls] mid] eqn:E.
    destruct (stitch q None mid) as [[right rs] stop] eqn:F.
    injection Stitch as <- <- <-.
    destruct Rules as [Rule [GoodP GoodQ]].
    pose proof (cyclic_premises_closed Rule Scope) as H.
    inversion H as [|? ? C U]; subst. inversion U as [|? ? D T]; subst.
    assert (RL : forall i e, In (i,e) ls -> nth_error output i = Some e).
    { intros i e I. apply Read. right; apply in_or_app; now left. }
    assert (RR : forall i e, In (i,e) rs -> nth_error output i = Some e).
    { intros i e I. apply Read. right; apply in_or_app; now right. }
    destruct (@IH None start left ls mid E Holes RL C GoodP) as [RefP WFP].
    destruct (@JH None mid right rs stop F Holes RR D GoodQ) as [RefQ WFQ].
    split.
    + eexists; split; [apply Read; now left|reflexivity].
    + intros i e [Eq|T0].
      * injection Eq as <- <-. split; [exact Scope|].
        exists [fragment_seq G cuts p;fragment_seq G cuts q]. split; [exact Rule|now repeat constructor].
      * apply in_app_or in T0 as [I|I]; [now apply WFP in I|now apply WFQ in I].
Qed.

Lemma stitch_forest_well_formed G cuts output ds first next rows last :
  stitch_all ds first next = (rows,last) ->
  Forall (fun d => closed_seq (fragment_seq G cuts d) = true /\ local_fragment G cuts d) ds ->
  (forall i, i < length G -> refers output i (fragment_seq G cuts (Hole i))) ->
  (forall i e, In (i,e) rows -> nth_error output i = Some e) ->
  forall i e, In (i,e) rows -> equation_well_formed output e.
Proof.
  revert first next rows last. induction ds as [|d ds IH]; intros first next rows last E All Ref Read i e Member.
  - cbn [stitch_all] in E. now injection E as <- <-.
  - cbn [stitch_all] in E. destruct (stitch d (Some first) next) as [[j es] mid] eqn:R.
    destruct (stitch_all ds (S first) mid) as [fs stop] eqn:F. injection E as <- <-.
    inversion All as [|? ? [C Good] Rest]; subst.
    apply in_app_or in Member as [M|M].
    + assert (Reader : forall k x, In (k,x) es -> nth_error output k = Some x)
        by (intros k x I; apply Read,in_or_app; now left).
      destruct (@_stitch_fragment_well_formed G cuts output d _ _ _ _ _ R Ref Reader C Good) as [_ WF].
      now apply WF in M.
    + eapply IH; [exact F|exact Rest|exact Ref| |exact M].
      intros k x I; apply Read,in_or_app; now right.
Qed.

Lemma cut_stitch_bindings G cuts rows last :
  stitch_all (map (expand G cuts) G) 0 (length G) = (rows,last) ->
  Permutation (map fst rows) (seq 0 last).
Proof.
  intro E.
  assert (Roots : Forall has_root (map (expand G cuts) G)).
  { apply Forall_forall; intros d I. apply in_map_iff in I as [e [<- _]]. apply has_expand_root. }
  pose proof (@stitch_all_layout _ 0 (length G) Roots) as H.
  rewrite E in H. destruct H as [B Layout]. rewrite length_map in Layout.
  pose proof (@interval_concat 0 (length G) last (Nat.le_0_l _) B) as Q.
  rewrite !Nat.sub_0_r in Q. now rewrite Q in Layout.
Qed.

Lemma cut_stitch_reads G cuts rows last :
  stitch_all (map (expand G cuts) G) 0 (length G) = (rows,last) ->
  forall i e, In (i,e) rows -> nth_error (cut_resource_system G cuts) i = Some e.
Proof.
  intros E i e M. unfold cut_resource_system. rewrite E.
  pose proof (@cut_stitch_bindings G cuts rows last E) as P.
  assert (B : i < last).
  { assert (Q : In i (seq 0 last)).
    { eapply Permutation_in; [exact P|exact (in_map fst _ _ M)]. }
    apply in_seq in Q; lia. }
  assert (D : NoDup (map fst rows)) by (eapply Permutation_NoDup; [symmetry; exact P|apply seq_NoDup]).
  rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) B).
  cbn [Nat.add option_map]. now rewrite (@get_unique_pair _ rows (Equation [] (CFin ROne) []) _ _ D M).
Qed.

Lemma expanded_roots G root :
  local_check G root = true ->
  let gen := fresh_generators G (cut_formulas G) in
  forall i e, nth_error G i = Some e ->
  exists d, nth_error (cut_resource_system G gen) i = Some d /\ lhs d = lhs e++[resource gen].
Proof.
  intros Local gen i e At.
  destruct (@expanded_entry_sequence G gen i e At) as [d [Read R]]. exists d; split; [exact Read|].
  rewrite R.
  assert (I : In e G) by now apply nth_error_In in At.
  exact (proj1 (@expand_local G gen e (@resource_generators_closed G root _ Local eq_refl)
    (fun k a => @cut_member G e k a I) (proj2 (proj1 (local_check_spec G root) Local) e I))).
Qed.

Theorem cut_resource_endsequent G root :
  local_check G root = true ->
  let gen := fresh_generators G (cut_formulas G) in
  endsequent (cut_resource_system G gen) root = endsequent G root ++ [resource gen].
Proof.
  intros Local gen. pose proof (proj1 (proj1 (local_check_spec _ _) Local)) as B.
  assert (At : nth_error G root = Some (ParityMonitor.equation_at G root)).
  { unfold ParityMonitor.equation_at; now apply nth_error_nth'. }
  destruct (@expanded_roots G root Local root _ At) as [e [New Seq]].
  unfold endsequent,ParityMonitor.equation_at in *. now rewrite (nth_error_nth _ _ _ New).
Qed.

Theorem cut_expansion_locally_checked G root :
  local_check G root = true ->
  let gen := fresh_generators G (cut_formulas G) in
  local_check (cut_resource_system G gen) root = true.
Proof.
  intros Local gen. unfold local_check in Local.
  pose proof (proj1 (local_check_spec G root) ltac:(exact Local)) as [B WF].
  assert (C : closed_seq gen = true) by (apply (@resource_generators_closed G root _ Local eq_refl)).
  set (output := cut_resource_system G gen).
  assert (Ref : forall i, i < length G -> refers output i (fragment_seq G gen (Hole i))).
  { intros i I. assert (N : nth_error G i = Some (ParityMonitor.equation_at G i)).
    { unfold ParityMonitor.equation_at; now apply nth_error_nth'. }
    exact (@expanded_roots G root Local i _ N). }
  assert (R : root < length output).
  { destruct (Ref root B) as [e [At _]]. apply nth_error_Some. congruence. }
  apply local_check_spec; split; [exact R|]. 
  destruct (stitch_all (map (expand G gen) G) 0 (length G)) as [rows last] eqn:Stitch.
  assert (Read := @cut_stitch_reads G gen rows last Stitch).
  fold output in Read.
  assert (Good : Forall (fun d => closed_seq (fragment_seq G gen d) = true /\ local_fragment G gen d)
    (map (expand G gen) G)).
  { apply Forall_forall. intros f F. apply in_map_iff in F as [e [<- E]].
    destruct (@expand_local G gen e C (fun k a => @cut_member G e k a E) (WF e E)) as [Seq Rule].
    split; [rewrite Seq; apply closed_append; split; [exact (proj1 (WF e E))|]|exact Rule].
    apply closed_cons; split; [now apply cut_resource_closed|reflexivity]. }
  pose proof (@stitch_forest_well_formed G gen output _ _ _ _ _ Stitch Good Ref Read) as S.
  intros e I. unfold output,cut_resource_system in I. rewrite Stitch in I.
  apply in_map_iff in I as [i [Value Range]].
  pose proof (@cut_stitch_bindings G gen rows last Stitch) as P.
  assert (Key : In i (map fst rows)) by (eapply Permutation_in; [symmetry; exact P|exact Range]).
  apply in_map_iff in Key as [[j d] [<- K]]. cbn [fst] in *.
  assert (Unique : NoDup (map fst rows)) by (eapply Permutation_NoDup; [symmetry; exact P|apply seq_NoDup]).
  rewrite (@get_unique_pair _ rows (Equation [] (CFin ROne) []) j d Unique K) in Value.
  subst e. exact (S _ _ K).
Qed.

Print Assumptions cut_resource_endsequent.
Print Assumptions cut_expansion_locally_checked.
