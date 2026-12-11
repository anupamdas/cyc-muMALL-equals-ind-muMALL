(** A branch between old equations traverses a complete fragment before its
    next visit to a reserved index. The local path retains the chosen port. *)
From Coq Require Import List Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodWords CutResource CompileEquations
  WitnessCutLayout WitnessCutRules WitnessCutStitch WitnessFragmentPaths.
Import ListNotations.
Set Implicit Arguments.

Definition placement reserved next := match reserved with Some i => (i,next) | None => (next,S next) end.

Lemma placed_before_children reserved next :
  (forall i, reserved = Some i -> i < next) ->
  fst (placement reserved next) < snd (placement reserved next).
Proof. intros B. destruct reserved as [i|]; cbn [placement fst snd]; [now apply B|lia]. Qed.

Lemma placed_bound reserved next : next <= snd (placement reserved next).
Proof. destruct reserved; cbn [placement snd]; lia. Qed.

Lemma stitch_head d reserved next i rows last :
  stitch d reserved next = (i,rows,last) -> has_root d ->
  i = fst (placement reserved next).
Proof.
  destruct d; cbn [stitch has_root]; [tauto| | |].
  all: unfold placement; destruct (match reserved with Some j => (j,next) | None => (next,S next) end) as [head0 k].
  - injection 1 as <-; reflexivity.
  - destruct (stitch d None k) as [[j es] m]. injection 1 as <-; reflexivity.
  - destruct (stitch d1 None k) as [[j es] m]. destruct (stitch d2 None m) as [[u fs] z].
    injection 1 as <-; reflexivity.
Qed.

Lemma stitch_hole_or_new G cuts d next i rows last :
  local_fragment G cuts d -> stitch d None next = (i,rows,last) ->
  i < length G \/ i = next.
Proof.
  intros Local H. destruct d.
  - cbn [stitch] in H. injection H as <- <- <-. now left.
  - right. exact (@stitch_head (FLeaf r g) None next i rows last H I).
  - right. exact (@stitch_head (FUnary r g d) None next i rows last H I).
  - right. exact (@stitch_head (FBinary r g d1 d2) None next i rows last H I).
Qed.

Lemma stitch_fragment_entry G cuts output d reserved next i rows last :
  stitch d reserved next = (i,rows,last) ->
  local_fragment G cuts d ->
  (forall j, j < length G -> refers output j (fragment_seq G cuts (Hole j))) ->
  (forall j e, In (j,e) rows -> nth_error output j = Some e) ->
  refers output i (fragment_seq G cuts d).
Proof.
  intro Stitch. destruct d; cbn [stitch fragment_seq] in Stitch |- *;
    intros Local Holes Read.
  - injection Stitch as <- <- <-. now apply Holes.
  - destruct (placement reserved next) as [here start] eqn:P.
    unfold placement in P. rewrite P in Stitch. injection Stitch as <- <- <-.
    eexists. split; [apply Read; now left|reflexivity].
  - destruct (placement reserved next) as [here start] eqn:P.
    unfold placement in P. rewrite P in Stitch. destruct (stitch d None start) as [[dst tail] stop] eqn:Q.
    injection Stitch as <- <- <-.
    eexists. split; [apply Read; now left|reflexivity].
  - destruct (placement reserved next) as [here start] eqn:P.
    unfold placement in P. rewrite P in Stitch.
    destruct (stitch d1 None start) as [[left ls] mid]; destruct (stitch d2 None mid) as [[right rs] stop].
    injection Stitch as <- <- <-.
    eexists. split; [apply Read; now left|reflexivity].
Qed.

Lemma edge_out_of output i r g kids arc :
  nth_error output i = Some (Equation g r kids) -> In arc (graph_edges output) -> psource arc = i ->
  exists port dst row, nth_error kids port = Some dst /\ nth_error output dst = Some row /\
    ptarget arc = dst /\ plinks arc = port_links (Equation g r []) port (length (lhs row)).
Proof.
  intros H E S. apply graph_edges_spec in E as (u&e&p&j&f&At&P&T&->).
  cbn [psource ptarget plinks] in *. subst u. rewrite H in At. injection At as <-.
  exists p,j,f; auto.
Qed.

Lemma route_first es i arc path dst : route es i (arc::path) dst ->
  In arc es /\ psource arc = i /\ route es (ptarget arc) path dst.
Proof. inversion 1; subst; auto. Qed.

Lemma fragment_consumes_route G cuts output d reserved next i rows last path dst :
  stitch d reserved next = (i,rows,last) ->
  local_fragment G cuts d -> length G <= next ->
  (forall j, j < length G -> refers output j (fragment_seq G cuts (Hole j))) ->
  (forall j e, In (j,e) rows -> nth_error output j = Some e) ->
  route (graph_edges output) i path dst -> dst < length G ->
  (path = [] -> reserved = None) ->
  exists hole prefix tail local,
    hole < length G /\ path = prefix++tail /\ route (graph_edges output) hole tail dst /\
    fragment_path G cuts d hole local /\ map plinks prefix = map plinks local.
Proof.
  revert reserved next i rows last path dst.
  induction d as [h|r g|r g d IH|r g p IH q JH];
    intros reserved next i rows last path dst Stitch Good Bound Holes Read Route Dest Start.
  all: try solve [cbn [stitch] in Stitch; injection Stitch as <- <- <-;
    exists h,[],path,[]; repeat split; auto; constructor].
  all: destruct path as [|arc path].
  all: try solve [
    assert (R0 : reserved = None) by (apply Start; reflexivity);
    pose proof (@stitch_head _ reserved next _ _ _ Stitch I) as Head;
    rewrite R0 in Head; cbn [placement fst] in Head;
    assert (D0 : i = dst) by (inversion Route; reflexivity);
    exfalso; lia].
  - cbn [stitch] in Stitch.
    destruct (match reserved with Some x => (x,next) | None => (next,S next) end) as [here start].
    injection Stitch as A B0 C0. subst i rows last.
    destruct (@route_first _ _ _ _ _ Route) as [E [Source Rest]].
    assert (H : nth_error output here = Some (Equation g r [])) by (apply Read; now left).
    destruct (@edge_out_of output here r g [] arc H E Source) as [p [kid [row [P _]]]].
    now destruct p.
  - cbn [stitch] in Stitch.
    destruct (placement reserved next) as [here start] eqn:P. pose proof P as P0. unfold placement in P0.
    rewrite P0 in Stitch. destruct (stitch d None start) as [[kid tail] stop] eqn:K.
    injection Stitch as A B0 C0. subst i rows last.
    destruct (@route_first _ _ _ _ _ Route) as [E [Source Rest]].
    assert (H : nth_error output here = Some (Equation g r [kid])) by (apply Read; now left).
    destruct (@edge_out_of output here r g [kid] arc H E Source) as [port [v [row [Port [At [Target Link]]]]]].
    destruct port as [|[|port]]; cbn [nth_error] in Port; try discriminate.
    injection Port as Same; subst v. rewrite Target in Rest.
    destruct Good as [_ D].
    assert (S : length G <= start).
    { pose proof (@placed_bound reserved next) as B. now rewrite P in B; cbn [snd] in B; lia. }
    assert (R : forall j e, In (j,e) tail -> nth_error output j = Some e)
      by (intros j e I; apply Read; now right).
    destruct (@stitch_fragment_entry G cuts output d None start kid tail stop K D Holes R)
      as [child [AtChild Seq]]. rewrite At in AtChild. injection AtChild as <-.
    destruct (@IH None start kid tail stop path dst K D S Holes R Rest Dest (fun _ => eq_refl))
      as [hole [pre [end0 [loc [B [Eq [Remainder [F M]]]]]]]].
    exists hole,(arc::pre),end0,(fragment_edge r g 0 (fragment_seq G cuts d)::loc).
    repeat split; auto using fragment_path_unary.
    + cbn [app]. now rewrite <- Eq.
    + cbn [map fragment_edge plinks]. now rewrite Link,Seq,M.
  - cbn [stitch] in Stitch.
    destruct (placement reserved next) as [here start] eqn:P. pose proof P as P0. unfold placement in P0.
    rewrite P0 in Stitch.
    destruct (stitch p None start) as [[left ls] middle] eqn:L.
    destruct (stitch q None middle) as [[right rs] stop] eqn:R.
    injection Stitch as A B0 C0. subst i rows last.
    destruct (@route_first _ _ _ _ _ Route) as [E [Source Rest]].
    assert (H : nth_error output here = Some (Equation g r [left;right])) by (apply Read; now left).
    destruct (@edge_out_of output here r g [left;right] arc H E Source) as [port [v [row [Port [At [Target Link]]]]]].
    destruct Good as [_ [G1 G2]].
    assert (Range : length G <= start).
    { pose proof (@placed_bound reserved next) as B. rewrite P in B; cbn [snd] in B; lia. }
    assert (Mid : start <= middle).
    { pose proof (@fresh_stitch_layout p start) as Q. rewrite L in Q; exact (proj1 Q). }
    assert (RL : forall j e, In (j,e) ls -> nth_error output j = Some e)
      by (intros j e I; apply Read; right; apply in_or_app; now left).
    assert (RR : forall j e, In (j,e) rs -> nth_error output j = Some e)
      by (intros j e I; apply Read; right; apply in_or_app; now right).
    destruct port as [|[|[|port]]]; cbn [nth_error] in Port; try discriminate.
    + injection Port as Same; subst v. rewrite Target in Rest.
      destruct (@stitch_fragment_entry G cuts output p None start left ls middle L G1 Holes RL)
        as [child [AtChild Seq]]. rewrite At in AtChild. injection AtChild as <-.
      destruct (@IH None start left ls middle path dst L G1 Range Holes RL Rest Dest (fun _ => eq_refl))
        as [hole [pre [end0 [loc [B [Eq [Remainder [F M]]]]]]]].
      exists hole,(arc::pre),end0,(fragment_edge r g 0 (fragment_seq G cuts p)::loc).
      repeat split; auto using fragment_path_left.
      * cbn [app]. now rewrite <- Eq.
      * cbn [map fragment_edge plinks]. now rewrite Link,Seq,M.
    + injection Port as Same; subst v. rewrite Target in Rest.
      destruct (@stitch_fragment_entry G cuts output q None middle right rs stop R G2 Holes RR)
        as [child [AtChild Seq]]. rewrite At in AtChild. injection AtChild as <-.
      destruct (@JH None middle right rs stop path dst R G2 ltac:(lia) Holes RR Rest Dest (fun _ => eq_refl))
        as [hole [pre [end0 [loc [B [Eq [Remainder [F M]]]]]]]].
      exists hole,(arc::pre),end0,(fragment_edge r g 1 (fragment_seq G cuts q)::loc).
      repeat split; auto using fragment_path_right.
      * cbn [app]. now rewrite <- Eq.
      * cbn [map fragment_edge plinks]. now rewrite Link,Seq,M.
Qed.

Print Assumptions fragment_consumes_route.
