(** Progressiveness is preserved by finite path expansions that keep the
    endpoints and all cutoff observations of each original occurrence link. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Progress PeriodWords PeriodicDDS PeriodRealization WitnessMonitor.
Import ListNotations.
Set Implicit Arguments.

Definition carries_links (e : pedge) (path : list pedge) :=
  forall i j ev h b, In (i,j,ev) (plinks e) -> observed h ev = Some b ->
    exists ls, witness_path h path ls i j b.

Inductive macro_walk : list pedge -> list pedge -> Prop :=
| macro_empty : macro_walk [] []
| macro_cons e old block expanded :
    block <> [] -> carries_links e block ->
    macro_walk old expanded -> macro_walk (e::old) (block++expanded).

Lemma macro_walk_nonempty old expanded : macro_walk old expanded ->
  expanded <> [] -> old <> [].
Proof. destruct 1; [contradiction|discriminate]. Qed.

Lemma append_witness h es fs eslots fslots i j k b c :
  witness_path h es eslots i j b -> witness_path h fs fslots j k c ->
  witness_path h (es++fs) (eslots++fslots) i k (b||c).
Proof.
  intros A B. induction A; [exact B|].
  cbn [app]. rewrite <- orb_assoc. eauto using witness_cons.
Qed.

Lemma macro_keeps_witness h old new ls i j m :
  macro_walk old new -> witness_path h old ls i j m ->
  exists ms, witness_path h new ms i j m.
Proof.
  intros Expand. revert ls i j m. induction Expand as [|e old block new NE Carry R IH];
    intros ls i j m W.
  - inversion W; subst. exists []; constructor.
  - inversion W as [|? ? ? u ev tail ? b c Link Hit T]; subst.
    destruct (@Carry i u ev h b Link Hit) as [pre P].
    destruct (@IH tail u j c T) as [post Q].
    exists (pre++post); eauto using append_witness.
Qed.

Lemma witness_snoc_split h es e ls i j m :
  witness_path h (es++[e]) ls i j m ->
  exists mid before b ev hit, witness_path h es before i mid b /\
    In (mid,j,ev) (plinks e) /\ observed h ev = Some hit /\ m = b||hit.
Proof.
  revert ls i j m. induction es as [|f es IH]; intros ls i j m W; cbn [app] in W.
  - inversion W as [|? ? ? u ev tail ? b c Link Hit T]; subst.
    inversion T; subst. exists i,[],false,ev,b. repeat split; auto using witness_empty.
    now rewrite orb_false_r.
  - inversion W as [|? ? ? u ev tail ? b c Link Hit T]; subst.
    destruct (@IH tail u j c T) as [mid [pre [c0 [sv [hit [P [End [Obs ->]]]]]]]].
    exists mid,((i,u,ev)::pre),(b||c0),sv,hit. repeat split; eauto using witness_cons.
    apply orb_assoc.
Qed.

Lemma witness_raw h w ls i j b : witness_path h (word_edges w) ls i j b ->
  raw_trace w (Cell h i j b).
Proof.
  revert ls i j b. induction w as [e|w IH e]; intros ls i j b W.
  - destruct (@witness_snoc_split h [] e ls i j b W) as (mid&before&v&ev&hit&P&L&O&->).
    inversion P; subst. cbn [raw_trace orb]. exists mid,j,ev. auto.
  - cbn [word_edges] in W.
    destruct (@witness_snoc_split h (word_edges w) e ls i j b W) as (mid&before&v&ev&hit&P&L&O&->).
    cbn [raw_trace]. exists (Cell h i mid v),(Cell h mid j hit). split; [exact (@IH before i mid v P)|].
    split; [unfold atomic_trace; cbn; now exists mid,j,ev|].
    apply joins_spec; cbn; repeat split; reflexivity.
Qed.

Lemma uniform_macro old new :
  macro_walk (word_edges old) (word_edges new) ->
  uniform_periodic_run old -> uniform_periodic_run new.
Proof.
  intros M [h [q [b [ls [Witness Live]]]]].
  apply uniform_periodic_spec. exists h,q,b; split; [|exact Live].
  intro n. pose proof (@decode_path h old _ _ (Witness n)) as W.
  destruct (@macro_keeps_witness h _ _ _ _ _ _ M W) as [ms H].
  exact (@witness_raw h new ms _ _ _ H).
Qed.

Lemma route_cut es start xs ys dest : route es start (xs++ys) dest ->
  exists mid, route es start xs mid /\ route es mid ys dest.
Proof.
  revert start. induction xs as [|e xs IH]; intros start R; cbn [app] in R.
  - exists start; split; [constructor|exact R].
  - inversion R as [|? ? ? ? E J T]; subst.
    destruct (IH _ T) as [mid [P Q]]. exists mid. split; eauto using route_cons.
Qed.

Lemma edges_of_route es start xs dest : route es start xs dest -> xs <> [] ->
  exists w s, denotes es w s /\ word_edges w = xs /\ first s = start /\ last s = dest.
Proof.
  revert start dest. induction xs as [|e xs IH] using rev_ind; intros start dest R NE; [contradiction|].
  destruct (@route_cut _ _ xs [e] _ R) as [mid [P S]].
  inversion S as [|? ? ? ? E J T]; subst. inversion T; subst.
  destruct xs as [|a xs].
  - inversion P; subst. exists (one_edge e),(base (all_cells es) e). split; [now constructor|].
    cbn [word_edges base first last]; auto.
  - destruct (@IH _ _ P ltac:(discriminate)) as [w [s [W [Eq [F L]]]]].
    exists (append_edge w e),(extend (all_cells es) s e). cbn [word_edges extend first last].
    repeat split; auto.
    + apply denote_more; [exact W|exact E|exact L].
    + now rewrite Eq.
Qed.

Lemma route_reachable_node es start xs dest : route es start xs dest -> reachable_node es start dest.
Proof.
  intro R. destruct xs as [|x xs].
  - inversion R; now left.
  - destruct (@edges_of_route _ _ _ _ R ltac:(discriminate)) as [w [s [D [_ [F L]]]]].
    right. exists s. split; [apply path_words; now exists w|]. split; congruence.
Qed.

Lemma window_route es root run offset len : edge_branch es root run ->
  route es (psource (run offset)) (map run (seq offset len)) (psource (run (offset+len))).
Proof.
  intro B. revert offset. induction len as [|len IH]; intro offset.
  - rewrite Nat.add_0_r; constructor.
  - cbn [seq map]. replace (offset+S len) with (S offset+len) by lia.
    econstructor.
    + exact (proj1 (proj2 B) offset).
    + reflexivity.
    + rewrite (proj2 (proj2 B) offset). apply IH.
Qed.

Lemma branch_returns_to_entry big roots edges root run :
  edge_branch edges root run ->
  (forall e, In e edges -> psource e < big) ->
  (forall e, In e edges -> roots <= ptarget e -> psource e < ptarget e) ->
  forall start, exists t, start <= t /\ psource (run t) < roots.
Proof.
  intros [_ [Edges Join]] Bound Forward start.
  assert (Seek : forall fuel n, big < psource (run n)+fuel ->
    exists t, n <= t /\ psource (run t) < roots).
  { induction fuel as [|fuel IH]; intros n Remaining.
    - specialize (Bound _ (Edges n)). lia.
    - destruct (Nat.lt_ge_cases (psource (run n)) roots) as [Hit|Step].
      + exists n; auto.
      + destruct (Nat.lt_ge_cases (psource (run (S n))) roots) as [Hit|Far].
        * exists (S n); auto.
        * rewrite <- Join in Far. pose proof (Forward _ (Edges n) Far) as H. rewrite Join in H.
          destruct (IH (S n) ltac:(lia)) as [t [N T]]. exists t; split; [lia|exact T]. }
  apply (@Seek (S big) start); lia.
Qed.

Definition macro_expansion (old new : list pedge) entries :=
  forall s path t, s < entries -> t < entries -> route new s path t ->
    exists small, route old s small t /\ macro_walk small path.

Theorem macro_expansion_preserves_progress old new entries vertices root :
  progressb entries old root = true ->
  (forall e, In e new -> psource e < vertices /\ ptarget e < vertices) ->
  root < vertices ->
  (forall e, In e new -> entries <= ptarget e -> psource e < ptarget e) ->
  macro_expansion old new entries ->
  progressb vertices new root = true.
Proof.
  intros Progress Bounds Root Forward Expand.
  apply periodic_graph_progress; [exact Root|exact Bounds|].
  apply branch_threads_to_periods. intros run Branch [start [p [Positive Period]]].
  pose proof (proj1 (proj1 (progressb_spec _ _ _) Progress)) as Entry.
  destruct (@branch_returns_to_entry vertices entries new root run Branch
    (fun e E => proj1 (Bounds e E)) Forward start) as [k [K IsEntry]].
  assert (Cycle : forall n, run (k+n+p) = run (k+n)).
  { intro n; replace (k+n+p) with (start+(k-start+n)+p) by lia.
    rewrite Period; f_equal; lia. }
  assert (At : psource (run k) = psource (run (k+p))).
  { specialize (Cycle 0). rewrite Nat.add_0_r in Cycle; congruence. }
  set (w0 := map run (seq k p)).
  assert (WE : w0 <> []).
  { intro E. pose proof (f_equal (@length pedge) E) as Z.
    unfold w0 in Z. rewrite length_map,length_seq in Z. cbn in Z; lia. }
  pose proof (@window_route new root run k p Branch) as Walk. fold w0 in Walk.
  rewrite <- At in Walk.
  pose proof (@window_route new root run 0 k Branch) as Prefix.
  rewrite Nat.add_0_l,(proj1 Branch) in Prefix.
  destruct (Expand _ _ _ Entry IsEntry Prefix) as [pre [Access _]].
  destruct (Expand _ _ _ IsEntry IsEntry Walk) as [small [OldWalk How]].
  assert (SE : small <> []) by (eapply macro_walk_nonempty; eauto).
  destruct (@edges_of_route _ _ _ _ OldWalk SE) as [ow [os [O [OldEq [OS OT]]]]].
  destruct (@edges_of_route _ _ _ _ Walk WE) as [nw [ns [N [NewEq _]]]].
  assert (U : uniform_periodic_run ow).
  { apply uniform_periodic_characterization in Progress as [_ [_ P]].
    apply (P ow os O); [congruence|]. rewrite OS. now apply (route_reachable_node Access). }
  assert (NewU : uniform_periodic_run nw).
  { apply (@uniform_macro ow nw); [now rewrite OldEq,NewEq|exact U]. }
  destruct (realize_period NewU) as [h [offset [slots [mark [Steps Live]]]]].
  assert (Read : forall n, run (k+n) = repeating nw n).
  { intro n. unfold repeating,span. rewrite NewEq.
    assert (Len : length w0 = p) by (unfold w0; now rewrite length_map,length_seq).
    rewrite Len. transitivity (run (k+n mod p)).
    - apply (@read_residue pedge (fun q => run (k+q)) p Positive).
      intro q. replace (k+(q+p)) with (k+q+p) by lia. apply Cycle.
    - symmetry. unfold w0. apply nth_seq_map. apply Nat.mod_upper_bound; lia. }
  exists h,(k+offset),slots,mark. split; [|exact Live].
  intro n. replace (k+offset+n) with (k+(offset+n)) by lia. now rewrite Read.
Qed.

Print Assumptions macro_expansion_preserves_progress.
