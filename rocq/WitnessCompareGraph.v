(** Reachable finite comparison states, with each live group pointing into
    its own profile chart. Fresh groups start at their chart's entry. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Compare_dec Lia.
Require Import Kernel Equations Edges FiniteFold Progress ProofBuildCorrect ParityMonitor MarkedProfiles
  CompileEquations EquationBlockCorrect MaskingSchedule MaskSyntax Transfer
  WitnessFinite WitnessProfiles WitnessRaw WitnessFull WitnessTags WitnessDecoration
  WitnessMasking WitnessSimulation WitnessCharts.
Import ListNotations.
Set Implicit Arguments.

Record comparison_setup G := Setup {
  before_mask : masking;
  introduced : formula;
  proposed : formula;
  entry_mark : marked;
  negative_chart : profile_chart G;
  positive_chart : nat -> profile_chart G;
  negative_mask : chart_mask negative_chart = before_mask;
  negative_entry : chart_start negative_chart = entry_mark;
  positive_fields : forall t, In t (comparison_origins G introduced) ->
    chart_mask (positive_chart t) = origin_policy before_mask introduced proposed t /\
    chart_start (positive_chart t) = origin_start entry_mark t
}.

Definition make_setup G root (B : masking) (a P : formula) s (L : local_check G root = true) (F : monitor_finiteness)
    (M : legal_mark G s) : comparison_setup G.
Proof.
  refine (@Setup G B a P s (@make_chart G root B s L F M)
    (fun t => @make_origin_chart G root B a P s t L F M) eq_refl eq_refl _).
  intros t T. destruct (@make_origin_chart_fields G root B a P s t L F M T) as [S [E _]]. auto.
Defined.

Record tagged_state := Tagged {
  neg_index : nat;
  colours : list (option nat);
  tracks : table (nat * nat)
}.

Definition tagged_state_dec (x y : tagged_state) : {x = y}+{x <> y}.
Proof.
  decide equality.
  - apply list_eq_dec. decide equality; [decide equality|]; apply Nat.eq_dec.
  - apply list_eq_dec. decide equality; apply Nat.eq_dec.
  - apply Nat.eq_dec.
Defined.

Definition track_table (ks : list nat) (f : nat -> nat * nat) :=
  map (fun k => (k,f k)) ks.
Lemma track_table_keys ks f : map fst (track_table ks f) = ks.
Proof. unfold track_table; now rewrite map_map,map_id. Qed.

Definition track_at v r := get (0,0) (tracks v) r.
Definition track_origin v r := fst (track_at v r).
Definition track_index v r := snd (track_at v r).
Definition positive_names G v := filter (fun r => has_nat r (colours_used (colours v))) (pool (max_width G)).
Definition owns_colour v r := In r (colours_used (colours v)).

Lemma positive_names_spec G v r : In r (positive_names G v) <->
  In r (pool (max_width G)) /\ owns_colour v r.
Proof. unfold positive_names,owns_colour; now rewrite filter_In,has_nat_member. Qed.

Definition tags_from G s := map (fun i => if marked_at s i then Some 1 else None)
    (seq 0 (length (source_seq G s))).

Lemma tag_origin G s i : i < length (source_seq G s) ->
  colour_at (tags_from G s) i = if marked_at s i then Some 1 else None.
Proof.
  intro I. unfold colour_at,tags_from. eapply nth_error_nth.
  rewrite nth_error_map,nth_error_seq. apply Nat.ltb_lt in I. now rewrite I.
Qed.

Lemma tags_from_length G s : length (tags_from G s) = length (source_seq G s).
Proof. unfold tags_from; now rewrite length_map,length_seq. Qed.

Lemma tag_marks G s : legal_mark G s -> marked_slots (tags_from G s) = slots s.
Proof.
  intros [_ S]. unfold marked_slots,tag_slots. rewrite tags_from_length.
  transitivity (filter (marked_at s) (seq 0 (length (source_seq G s)))).
  - apply filter_ext_in. intros i I. apply in_seq in I as [_ I].
    rewrite tag_origin by lia. now destruct (marked_at s i).
  - apply subset_filter; [apply seq_NoDup|exact S].
Qed.

Lemma tags_from_only G s r : In r (colours_used (tags_from G s)) -> r = 1.
Proof.
  rewrite used_in_slot,tags_from_length. intros [i [I T]].
  rewrite tag_origin in T by exact I. destruct (marked_at s i); congruence.
Qed.

Lemma entry_owned G s : owned_slots (tags_from G s) 1 = marked_slots (tags_from G s).
Proof.
  unfold owned_slots,marked_slots,tag_slots. apply filter_ext_in. intros i I.
  apply in_seq in I as [_ I]. rewrite tags_from_length in I.
  rewrite tag_origin by lia. now destruct (marked_at s i).
Qed.

Section Compare.
Context {G : system} (config : comparison_setup G) (root : nat).
Hypothesis Local : local_check G root = true.
Hypothesis Fresh : ~ In (introduced config) (keys (before_mask config)).

Definition left_mark v := chart_mark (negative_chart config) (neg_index v).
Definition right_chart v r := positive_chart config (track_origin v r).
Definition right_mark v r := chart_mark (right_chart v r) (track_index v r).
Definition follows_old v r := is_greatest (introduced config) && negb (track_origin v r =? 0).
Definition compare_ports v :=
  if nonempty (left_mark v) then ports_at G (left_mark v) else [].

Definition state_entry :=
  let v := Tagged 0 (tags_from G (entry_mark config)) [] in
  Tagged 0 (colours v) (track_table (positive_names G v) (fun _ => (0,0))).

Definition steps_tags v p :=
  advance_colours G (before_mask config) (introduced config) (proposed config)
    (left_mark v) p (colours v) (follows_old v).

Definition advanced_left v p := chart_go (negative_chart config) (neg_index v) p.
Definition born_colour v p r :=
  match snd (steps_tags v p) with Some c => c =? r | None => false end.
Definition next_track v p r :=
  if born_colour v p r then
    (S (site (chart_mark (negative_chart config) (advanced_left v p))),0)
  else (track_origin v r, chart_go (right_chart v r) (track_index v r) p).
Definition advanced_state v p :=
  let v' := Tagged (advanced_left v p) (fst (steps_tags v p)) [] in
  Tagged (neg_index v') (colours v') (track_table (positive_names G v') (next_track v p)).
Definition compare_successors v := map (advanced_state v) (compare_ports v).

Record tracked_correct v r : Prop := TrackCorrect {
  live_role_pool : In r (pool (max_width G));
  live_origin : In (track_origin v r) (comparison_origins G (introduced config));
  live_index : chart_valid (right_chart v r) (track_index v r);
  live_mark : right_mark v r = Marked (site (left_mark v)) (owned_slots (colours v) r)
}.

Record partition_correct v : Prop := PartitionCorrect {
  left_index_ok : chart_valid (negative_chart config) (neg_index v);
  colours_width : length (colours v) = length (source_seq G (left_mark v));
  all_marked : marked_slots (colours v) = slots (left_mark v);
  tracker_keys : map fst (tracks v) = positive_names G v;
  tracker_correct : forall r, owns_colour v r -> tracked_correct v r
}.

Lemma right_is_live v r : owns_colour v r -> tracked_correct v r -> nonempty (right_mark v r) = true.
Proof.
  intros I R. rewrite (live_mark R). unfold nonempty; cbn [slots].
  apply colour_present in I. destruct (owned_slots (colours v) r); [contradiction|reflexivity].
Qed.

Lemma right_policy v r : tracked_correct v r ->
  chart_mask (right_chart v r) =
  if follows_old v r then before_mask config else (introduced config,proposed config)::before_mask config.
Proof. intro R; exact (proj1 (@positive_fields G config (track_origin v r) (live_origin R))). Qed.

Lemma start_partition : partition_correct state_entry.
Proof.
  assert (LV : chart_valid (negative_chart config) 0) by apply chart_entry_valid.
  assert (LE : left_mark state_entry = entry_mark config).
  { unfold left_mark,state_entry; cbn [neg_index]. now rewrite chart_entry_mark,negative_entry. }
  assert (S : legal_mark G (entry_mark config)).
  { rewrite <- LE; apply chart_at_legal,LV. }
  constructor.
  - exact LV.
  - rewrite LE. apply tags_from_length.
  - rewrite LE. now apply tag_marks.
  - apply track_table_keys.
  - intros r R. assert (Name : r = 1) by (apply (@tags_from_only G (entry_mark config)); exact R).
    subst r. assert (Pool : In 1 (pool (max_width G))).
    { apply in_seq. apply used_in_slot in R as [i [I _]].
      cbn [state_entry colours] in I. rewrite tags_from_length in I. unfold source_seq in I.
      pose proof (width_at G (site (entry_mark config))); lia. }
    assert (Track : track_at state_entry 1 = (0,0)).
    { unfold track_at,state_entry; cbn [tracks]. unfold track_table. apply (@lookup_tabulate _ (fun _ => (0,0)) (0,0) _ 1).
      apply positive_names_spec. exact (conj Pool R). }
    assert (Tag : track_origin state_entry 1 = 0) by (unfold track_origin; now rewrite Track).
    assert (Ix : track_index state_entry 1 = 0) by (unfold track_index; now rewrite Track).
    assert (Origin : In 0 (comparison_origins G (introduced config))) by now left.
    constructor.
    + exact Pool.
    + now rewrite Tag.
    + unfold right_chart. rewrite Tag,Ix. apply chart_entry_valid.
    + unfold right_mark,right_chart. rewrite Tag,Ix,chart_entry_mark,(proj2 (@positive_fields G config 0 Origin)),LE.
      unfold state_entry; cbn [colours]. rewrite entry_owned,tag_marks by exact S.
      now destruct (entry_mark config).
Qed.

Lemma tag_ports v p : partition_correct v -> In p (compare_ports v) ->
  nonempty (left_mark v) = true /\ site (left_mark v) < length G /\ In p (ports_at G (left_mark v)).
Proof.
  intros V P. unfold compare_ports in P. destruct (nonempty (left_mark v)) eqn:N; [|contradiction].
  split; [reflexivity|]. split; [|exact P].
  exact (proj1 (@chart_at_legal G (negative_chart config) (neg_index v) (left_index_ok V))).
Qed.

Lemma left_moves v p : partition_correct v -> In p (compare_ports v) ->
  chart_valid (negative_chart config) (neg_index (advanced_state v p)) /\
  left_mark (advanced_state v p) = propagate G (before_mask config) (left_mark v) p.
Proof.
  intros V P. destruct (@tag_ports v p V P) as [Live [_ Port]]. split.
  - exact (proj1 (@chart_go_step G (negative_chart config) (neg_index v) p (left_index_ok V) Live Port)).
  - unfold left_mark at 1; cbn [advanced_state neg_index].
    unfold advanced_left. rewrite (@chart_go_mark _ _ (neg_index v) p (left_index_ok V) Live Port).
    now rewrite negative_mask.
Qed.

Lemma tag_step_spec v p : partition_correct v -> In p (compare_ports v) ->
  match snd (steps_tags v p) with
  | None => crosses_here G (introduced config) (left_mark v) (colours v) (follows_old v) = false /\
      fst (steps_tags v p) = old_vector G (before_mask config) (left_mark v) p (colours v) /\
      new_vector G (before_mask config) (introduced config) (proposed config)
        (left_mark v) p (colours v) (follows_old v) =
        old_vector G (before_mask config) (left_mark v) p (colours v)
  | Some r => crosses_here G (introduced config) (left_mark v) (colours v) (follows_old v) = true /\
      In r (pool (max_width G)) /\
      exists c tail,
        fst (steps_tags v p) = Some r::tail /\
        new_vector G (before_mask config) (introduced config) (proposed config)
          (left_mark v) p (colours v) (follows_old v) = None::tail /\
        old_vector G (before_mask config) (left_mark v) p (colours v) = Some c::tail /\
        ~ In r (colours_used tail)
  end.
Proof.
  intros V P. destruct (@tag_ports v p V P) as [_ [Site Port]].
  exact (@advance_colours_spec G root (before_mask config) (introduced config) (proposed config)
       (left_mark v) p (colours v) (follows_old v) Local Site Port Fresh).
Qed.

Lemma continued_slots v p r :
  partition_correct v -> In p (compare_ports v) -> snd (steps_tags v p) <> Some r ->
  owned_slots (colours (advanced_state v p)) r =
  owned_slots (new_vector G (before_mask config) (introduced config) (proposed config)
          (left_mark v) p (colours v) (follows_old v)) r.
Proof.
  intros V P Keep. pose proof (@tag_step_spec v p V P) as Spec.
  destruct (snd (steps_tags v p)) as [born|] eqn:Birth.
  - destruct Spec as [_ [_ (c&tl&Z&New&_&_)]].
    cbn [advanced_state colours]. rewrite Z,New. apply newborn_preserves. congruence.
  - destruct Spec as [_ [Z New]]. cbn [advanced_state colours]. now rewrite Z,New.
Qed.

Lemma inherited_active v p r :
  partition_correct v -> In p (compare_ports v) -> snd (steps_tags v p) <> Some r ->
  owns_colour (advanced_state v p) r -> owns_colour v r.
Proof.
  intros V P Keep R. unfold owns_colour in *.
  apply colour_present in R. rewrite (@continued_slots v p r V P Keep) in R.
  apply colour_present,used_in_slot in R as [j [J Own]].
  unfold new_vector in J,Own. rewrite inherit_vector_length in J.
  apply (@inherited_role _ _ _ _ _ j r J) in Own as [_ [i [_ [I _]]]].
  apply used_in_slot. exists i; split; [|exact I].
  unfold colour_at in I. destruct (lt_dec i (length (colours v))); [assumption|].
  rewrite nth_overflow in I by lia. discriminate.
Qed.

Lemma next_track_reads v p r :
  In r (pool (max_width G)) -> owns_colour (advanced_state v p) r ->
  track_at (advanced_state v p) r = next_track v p r.
Proof.
  intros Pool Retained. unfold track_at,advanced_state; cbn [tracks].
  unfold track_table. apply lookup_tabulate,positive_names_spec; exact (conj Pool Retained).
Qed.

Lemma born_tracks_start v p r :
  partition_correct v -> In p (compare_ports v) -> snd (steps_tags v p) = Some r ->
  owns_colour (advanced_state v p) r /\
  tracked_correct (advanced_state v p) r.
Proof.
  intros V Port Birth.
  pose proof (@tag_step_spec v p V Port) as Spec. rewrite Birth in Spec.
  destruct Spec as [Cross [Pool (old&tail&Env&New&Old&Unused)]].
  apply crosses_characterize in Cross as [Unfold [q [Marked OldPolicy]]].
  destruct (@tag_ports v p V Port) as [_ [Site PortAt]].
  destruct (@unfolded_at_port G root (left_mark v) (introduced config) p Local Site PortAt Unfold)
    as [Zero [Positive Parents]].
  subst p. destruct (@left_moves v 0 V Port) as [_ Neg].
  set (i := site (left_mark (advanced_state v 0))).
  assert (Body : In i (body_sites G (introduced config))).
  { unfold i. rewrite Neg. cbn [propagate site].
    unfold body_sites,uniq_nat. apply nodup_In,in_flat_map.
    exists (node_of G (left_mark v)); split; [unfold node_of,equation_at; now apply nth_In|].
    rewrite Unfold,formula_eqb_refl. unfold follow_port; cbn [letter_port letter_node].
    fold (node_of G (left_mark v)). unfold ports_at in PortAt; fold (node_of G (left_mark v)) in PortAt.
    destruct (children (node_of G (left_mark v))) as [|j js]; [contradiction|]. now left. }
  assert (Initial : In (S i) (comparison_origins G (introduced config))) by (right; now apply in_map).
  assert (R : owns_colour (advanced_state v 0) r).
  { unfold owns_colour; cbn [advanced_state colours]. rewrite Env. now left. }
  assert (Track : track_at (advanced_state v 0) r = (S i,0)).
  { rewrite (@next_track_reads v 0 r Pool R). unfold next_track,born_colour.
    now rewrite Birth,Nat.eqb_refl. }
  split; [exact R|]. constructor.
  - exact Pool.
  - unfold track_origin. now rewrite Track.
  - unfold track_index,right_chart,track_origin. rewrite Track; apply chart_entry_valid.
  - unfold right_mark,right_chart,track_index,track_origin. rewrite Track.
    cbn [fst snd]. rewrite chart_entry_mark,(proj2 (@positive_fields G config (S i) Initial)).
    cbn [advanced_state colours]. rewrite Env,newborn_owned by exact Unused. reflexivity.
Qed.

Lemma right_step v p r :
  partition_correct v -> In p (compare_ports v) -> snd (steps_tags v p) <> Some r ->
  owns_colour (advanced_state v p) r ->
  track_origin (advanced_state v p) r = track_origin v r /\
  track_index (advanced_state v p) r = chart_go (right_chart v r) (track_index v r) p /\
  tracked_correct (advanced_state v p) r.
Proof.
  intros V Port Keep R. pose proof (@inherited_active v p r V Port Keep R) as Old.
  pose proof (@tracker_correct v V r Old) as W.
  pose proof (live_role_pool W) as Pool.
  assert (Track : track_at (advanced_state v p) r =
    (track_origin v r, chart_go (right_chart v r) (track_index v r) p)).
  { rewrite (@next_track_reads v p r Pool R). unfold next_track,born_colour.
    destruct (snd (steps_tags v p)) as [q|]; [|reflexivity].
    assert (N : q <> r) by congruence. now rewrite (proj2 (Nat.eqb_neq q r) N). }
  assert (NewOrigin : track_origin (advanced_state v p) r = track_origin v r)
    by (unfold track_origin at 1; now rewrite Track).
  assert (NewIndex : track_index (advanced_state v p) r = chart_go (right_chart v r) (track_index v r) p)
    by (unfold track_index at 1; now rewrite Track).
  assert (RightPort : In p (ports_at G (right_mark v r))).
  { unfold ports_at. rewrite (live_mark W). cbn [site].
    exact (proj2 (proj2 (@tag_ports v p V Port))). }
  pose proof (@right_is_live v r Old W) as Live.
  destruct (@chart_go_step G (right_chart v r) (track_index v r) p (live_index W) Live RightPort)
    as [Index Movement].
  split; [exact NewOrigin|]. split; [exact NewIndex|]. constructor.
  - exact Pool.
  - rewrite NewOrigin. exact (live_origin W).
  - unfold right_chart at 1. now rewrite NewOrigin,NewIndex.
  - assert (SameChart : right_chart (advanced_state v p) r = right_chart v r)
      by (unfold right_chart; now rewrite NewOrigin).
    assert (NextRight : right_mark (advanced_state v p) r =
          propagate G (chart_mask (right_chart v r)) (right_mark v r) p).
    { unfold right_mark at 1. rewrite SameChart,NewIndex.
      exact (@chart_go_mark _ _ _ _ (live_index W) Live RightPort). }
    rewrite NextRight.
    pose proof (@left_moves v p V Port) as [_ Neg].
    assert (Site : site (right_mark v r) = site (left_mark v)) by (rewrite (live_mark W); reflexivity).
    assert (Slots : slots (right_mark v r) = owned_slots (colours v) r)
      by (rewrite (live_mark W); reflexivity).
    assert (S : forall j, colour_at (colours v) j = Some r ->
        new_stop G (before_mask config) (introduced config) (proposed config) (left_mark v) (follows_old v) j r =
        (blocked (keys (chart_mask (right_chart v r))) (equation_at G (site (right_mark v r))) && (j =? 0))).
    { intros j _. unfold new_stop,node_of. now rewrite (right_policy W),Site. }
    pose proof (@inherited_owned G (chart_mask (right_chart v r)) (right_mark v r) p
       (colours v) (new_stop G (before_mask config) (introduced config) (proposed config) (left_mark v) (follows_old v)) r Slots S) as H.
    rewrite Site in H.
    rewrite Neg. destruct (propagate G (chart_mask (right_chart v r)) (right_mark v r) p) as [s ks] eqn:E.
    assert (SiteNext : s = site (propagate G (before_mask config) (left_mark v) p)).
    { pose proof (f_equal site E) as F0. cbn [propagate site] in *. now rewrite Site in F0. }
    cbn [slots] in H. rewrite SiteNext,H,(@continued_slots v p r V Port Keep). reflexivity.
Qed.

Lemma advance_partition v p :
  partition_correct v -> In p (compare_ports v) -> partition_correct (advanced_state v p).
Proof.
  intros V P. pose proof (@tag_ports v p V P) as [Live [Site Port]].
  pose proof (@left_moves v p V P) as [Next Neg].
  pose proof (@tag_step_spec v p V P) as Spec.
  constructor.
  - exact Next.
  - rewrite Neg. unfold source_seq; cbn [propagate site]. fold (next_width G (left_mark v) p).
    cbn [advanced_state colours]. destruct (snd (steps_tags v p)) as [r|].
    + destruct Spec as [_ [_ (c&tl&Env&New&Old&_)]].
      rewrite Env. change (length (None::tl) = next_width G (left_mark v) p).
      rewrite <- New. apply inherit_vector_length.
    + destruct Spec as [_ [E _]]. rewrite E. apply inherit_vector_length.
  - rewrite Neg. cbn [advanced_state colours].
    apply (@advance_marks_exact G root (before_mask config) (introduced config) (proposed config)
       (left_mark v) p (colours v) (follows_old v) Local Site Port Fresh).
    symmetry. exact (all_marked V).
  - apply track_table_keys.
  - intros r R. destruct (Bool.bool_dec (born_colour v p r) true) as [Birth|Keep].
    + unfold born_colour in Birth. destruct (snd (steps_tags v p)) as [q|] eqn:E; [|discriminate].
      apply Nat.eqb_eq in Birth as ->. exact (proj2 (@born_tracks_start v p r V P E)).
    + assert (NotBorn : snd (steps_tags v p) <> Some r).
      { intro E; apply Keep; unfold born_colour; now rewrite E,Nat.eqb_refl. }
      exact (proj2 (proj2 (@right_step v p r V P NotBorn R))).
Qed.

Lemma reachable_partition v : reachable_from compare_successors state_entry v -> partition_correct v.
Proof.
  induction 1 as [v [<-|[]]|v w R IH S]; [apply start_partition|].
  apply in_map_iff in S as [p [<- P]]. now apply advance_partition.
Qed.

End Compare.

Print Assumptions reachable_partition.
