(** Collapse paths between reserved indices into paths of original
    equations, retaining the occurrence-link witnesses for each fragment. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Wf_nat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Progress PeriodWords ParityMonitor CompileEquations
  CutResource SimulationAssembly WitnessCutLayout WitnessCutRules WitnessCutExpand WitnessCutStitch
  WitnessFragmentPaths WitnessFragmentStitch WitnessMacroProgress WitnessCutLinks.
Import ListNotations.
Set Implicit Arguments.

Lemma forest_selected ds first next rows last offset d :
  Forall has_root ds ->
  stitch_all ds first next = (rows,last) -> nth_error ds offset = Some d ->
  exists before sub after,
    next <= before /\ incl sub rows /\
    stitch d (Some (first+offset)) before = (first+offset,sub,after).
Proof.
  revert first next rows last offset d.
  induction ds as [|d ds IH]; intros first next rows last [|offset] term Roots Stitch At; try discriminate.
  all: inversion Roots as [|? ? H All]; subst.
  all: cbn [stitch_all] in Stitch;
       destruct (stitch d (Some first) next) as [[i ls] mid] eqn:S0;
       destruct (stitch_all ds (S first) mid) as [rs stop] eqn:T;
       injection Stitch as E0 E1; subst rows last.
  all: pose proof (@reserved_stitch_layout d first next H) as Alloc; rewrite S0 in Alloc.
  - cbn [nth_error] in At. injection At as ->.
    destruct Alloc as [-> _]. exists next,ls,mid. rewrite Nat.add_0_r. repeat split; auto using Nat.le_refl.
    intros x X; apply in_or_app; now left.
  - destruct Alloc as [_ [B _]].
    destruct (@IH (S first) mid rs stop offset term All T At) as [b [sub [after [P [Q Z]]]]].
    exists b,sub,after. split; [lia|]. split.
    + intros x I; apply in_or_app; now right; apply Q.
    + replace (first+S offset) with (S first+offset) by lia. exact Z.
Qed.

Lemma cut_pair_at G gen rows last i e :
  stitch_all (map (expand G gen) G) 0 (length G) = (rows,last) ->
  nth_error (cut_resource_system G gen) i = Some e -> In (i,e) rows.
Proof.
  intros S0 At.
  assert (Z : i < last).
  { assert (N : i < length (cut_resource_system G gen)) by (apply nth_error_Some; congruence).
    unfold cut_resource_system in N. rewrite S0,length_map,length_seq in N. exact N. }
  pose proof (@cut_stitch_bindings G gen rows last S0) as Layout.
  assert (P : In i (map fst rows)).
  { eapply Permutation_in; [symmetry; exact Layout|]. apply in_seq; lia. }
  apply in_map_iff in P as [[j f] [<- R]]. cbn [fst] in *.
  pose proof (@cut_stitch_reads G gen rows last S0 j f R) as W.
  rewrite At in W; now injection W as <-.
Qed.

Lemma stitch_forward G gen fragment reserved next r rows last :
  local_fragment G gen fragment ->
  (forall s, reserved = Some s -> s < next) ->
  stitch fragment reserved next = (r,rows,last) ->
  forall i e dst, In (i,e) rows -> In dst (children e) -> length G <= dst -> i < dst.
Proof.
  revert reserved next r rows last.
  induction fragment as [h|label g|label g d IH|label g p IH q JH];
    intros reserved next r rows last Good Reserved Stitch i e dst Member Child New.
  all: try solve [cbn [stitch] in Stitch; injection Stitch as <- <- <-; contradiction].
  all: pose proof (@placed_before_children reserved next Reserved) as Bound.
  all: cbn [stitch] in Stitch;
       destruct (placement reserved next) as [here start] eqn:Place;
       pose proof Place as P; unfold placement in P; rewrite P in Stitch;
       cbn [fst snd] in Bound.
  - injection Stitch as A B C; subst r rows last. destruct Member as [X|[]].
    injection X as <- <-. contradiction.
  - destruct (stitch d None start) as [[child tail] stop] eqn:Entry.
    injection Stitch as A B C; subst r rows last.
    destruct Good as [_ D]. destruct Member as [X|I].
    + injection X as <- <-. destruct Child as [<-|[]].
      destruct (@stitch_hole_or_new G gen d start child tail stop D Entry) as [Old | ->]; lia.
    + exact (@IH None start child tail stop D ltac:(discriminate) Entry i e dst I Child New).
  - destruct (stitch p None start) as [[left ls] mid] eqn:L.
    destruct (stitch q None mid) as [[right rs] stop] eqn:R.
    injection Stitch as A B C; subst r rows last.
    pose proof (@fresh_stitch_layout p start) as Y. rewrite L in Y. destruct Y as [Middle _].
    destruct Good as [_ [D E]]. destruct Member as [X|I].
    + injection X as <- <-. destruct Child as [<-|[<-|[]]].
      * destruct (@stitch_hole_or_new G gen p start left ls mid D L) as [Old | ->]; lia.
      * destruct (@stitch_hole_or_new G gen q mid right rs stop E R) as [Old | ->]; lia.
    + apply in_app_or in I as [I|I].
      * exact (@IH None start left ls mid D ltac:(discriminate) L i e dst I Child New).
      * exact (@JH None mid right rs stop E ltac:(discriminate) R i e dst I Child New).
Qed.

Lemma stitch_forest_forward G gen ds first next rows last :
  Forall has_root ds -> Forall (local_fragment G gen) ds ->
  first+length ds <= next -> stitch_all ds first next = (rows,last) ->
  forall i e d, In (i,e) rows -> In d (children e) -> length G <= d -> i < d.
Proof.
  revert first next rows last.
  induction ds as [|f fs IH]; intros first next rows last Roots Good Cover Stitch i e d Here Child B.
  - cbn [stitch_all] in Stitch. injection Stitch as <- <-. contradiction.
  - inversion Roots as [|? ? F RF]; subst. inversion Good as [|? ? D RD]; subst.
    cbn [stitch_all] in Stitch. destruct (stitch f (Some first) next) as [[j ls] mid] eqn:L.
    destruct (stitch_all fs (S first) mid) as [rs stop] eqn:R.
    injection Stitch as E0 E1; subst rows last.
    pose proof (@reserved_stitch_layout f first next F) as H. rewrite L in H.
    destruct H as [_ [Middle _]]. cbn [length] in Cover.
    apply in_app_or in Here as [I|I].
    + exact (@stitch_forward G gen f (Some first) next j ls mid D
        ltac:(intros x X; injection X as <-; lia) L i e d I Child B).
    + exact (@IH (S first) mid rs stop RF RD ltac:(lia) R i e d I Child B).
Qed.

Section Normalized.
Context (G : system) (root : nat) (Local : local_check G root = true).
Local Definition gen := fresh_generators G (cut_formulas G).
Local Definition output := cut_resource_system G gen.

Lemma expanded_fragment_inferences e : In e G -> local_fragment G gen (expand G gen e).
Proof.
  intro I. pose proof (proj2 (proj1 (local_check_spec _ _) Local) e I) as Good.
  exact (proj2 (@expand_local G gen e (@resource_generators_closed G root _ Local eq_refl)
      (fun k a => @cut_member G e k a I) Good)).
Qed.

Lemma cut_fresh_target_increases e : In e (graph_edges output) ->
  length G <= ptarget e -> psource e < ptarget e.
Proof.
  intros E Fresh. apply graph_edges_spec in E as (i&eq&p&j&child&Start&Port&J&->).
  destruct (stitch_all (map (expand G gen) G) 0 (length G)) as [rows last] eqn:S0.
  assert (Roots : Forall has_root (map (expand G gen) G)).
  { apply Forall_forall. intros d I. apply in_map_iff in I as [q [<- _]]. apply has_expand_root. }
  assert (Good : Forall (local_fragment G gen) (map (expand G gen) G)).
  { apply Forall_forall. intros d I. apply in_map_iff in I as [q [<- Q]]. now apply expanded_fragment_inferences. }
  cbn [psource ptarget] in *. apply nth_error_In in Port.
  exact (@stitch_forest_forward G gen _ _ _ _ _ Roots Good ltac:(rewrite length_map; cbn [Nat.add]; apply Nat.le_refl)
    S0 i eq j (@cut_pair_at G gen rows last i eq S0 Start) Port Fresh).
Qed.

Theorem cut_expansion_is_macro :
  (forall e, In e G -> fragment_refines G gen e (expand G gen e)) ->
  macro_expansion (graph_edges G) (graph_edges output) (length G).
Proof.
  intros Certified.
  destruct (stitch_all (map (expand G gen) G) 0 (length G)) as [rows last] eqn:S0.
  assert (Roots : Forall has_root (map (expand G gen) G)).
  { apply Forall_forall. intros d I. apply in_map_iff in I as [q [<- _]]. apply has_expand_root. }
  assert (Read : forall j e, In (j,e) rows -> nth_error output j = Some e).
  { exact (@cut_stitch_reads G gen rows last S0). }
  assert (Holes : forall j, j < length G -> refers output j (fragment_seq G gen (Hole j))).
  { intros j J. apply (@expanded_roots G root Local).
    unfold equation_at; now apply nth_error_nth'. }
  intros src path.
  remember (length path) as n eqn:Length.
  revert path src Length. induction n as [n IH] using lt_wf_ind.
  intros path src Length dst S D R.
  destruct path as [|edge tail].
  - inversion R; subst. exists []; split; constructor.
  - set (e := equation_at G src).
    assert (At : nth_error G src = Some e) by (unfold e,equation_at; now apply nth_error_nth').
    assert (Entry : nth_error (map (expand G gen) G) src = Some (expand G gen e))
      by now rewrite nth_error_map,At.
    assert (InG : In e G) by (now apply nth_error_In in At).
    destruct (@forest_selected _ _ _ _ _ _ _ Roots S0 Entry) as [next [sub [end0 [Lower [Incl Stitch]]]]].
    cbn [Nat.add] in Stitch.
    destruct (@fragment_consumes_route G gen output (expand G gen e) _ _ _ _ _ _ _ Stitch
      (expanded_fragment_inferences e InG) Lower Holes
      (fun i f Elem => Read i f (Incl _ Elem)) R D ltac:(discriminate))
      as [hole [prefix [suffix [local [J [Split [After [Path Tables]]]]]]]].
    assert (NZ : prefix <> []).
    { pose proof (@fragment_path_nonempty G gen _ _ _ Path (has_expand_root G gen e)) as N.
      intros ->. destruct local; [contradiction|discriminate]. }
    assert (Short : length suffix < n).
    { rewrite Length,Split,length_app. destruct prefix; [contradiction|cbn [length]; lia]. }
    destruct (@IH (length suffix) Short suffix hole eq_refl dst J D After) as [small [Route Steps]].
    destruct (Certified e InG _ _ Path) as [p [Target Carry]].
    set (old := PEdge src hole (port_links e p (length (lhs (equation_at G hole))))).
    assert (Member : In old (graph_edges G)).
    { apply graph_edges_spec. exists src,e,p,hole,(equation_at G hole). repeat split; auto.
      unfold equation_at; now apply nth_error_nth'. }
    exists (old::small). split.
    + econstructor; [exact Member|reflexivity|exact Route].
    + rewrite Split. constructor; [exact NZ| |exact Steps].
      intros x y ev k b E O. destruct (Carry _ _ _ _ _ E O) as [ls W].
      exists ls. eapply witness_links_equal; [symmetry; exact Tables|exact W].
Qed.

End Normalized.

Print Assumptions cut_fresh_target_increases.
Print Assumptions cut_expansion_is_macro.
