(** Finite exploration of marked proof profiles. A graph is explored only
    after its reachable sites and monitor states have a finite cover. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Progress FiniteFold ParityMonitor MarkedProfiles
  CompileEquations ProofBuildCorrect EquationSolverCorrect MaskSyntax MaskingSchedule WitnessFinite.
Import ListNotations.
Set Implicit Arguments.

Definition mark_universe G := flat_map (fun i =>
  map (Marked i) (subsets (seq 0 (length (lhs (equation_at G i)))))) (seq 0 (length G)).

Definition legal_mark G s := site s < length G /\
  In (slots s) (subsets (seq 0 (length (source_seq G s)))).

Lemma mark_universe_member G s : In s (mark_universe G) <-> legal_mark G s.
Proof.
  destruct s as [i ks]; unfold mark_universe,legal_mark,source_seq; cbn [site slots].
  rewrite in_flat_map; split.
  - intros [j [J I]]. apply in_map_iff in I as [choices [E I]]. inversion E; subst.
    apply in_seq in J; split; [lia|exact I].
  - intros [J I]. exists i; split; [apply in_seq; lia|now apply in_map].
Qed.

Lemma whole_legal G i : i < length G -> legal_mark G (whole G i).
Proof.
  intro H. split; [exact H|]. unfold whole,source_seq; cbn [site slots].
  generalize (seq 0 (length (lhs (equation_at G i)))) as l; induction l as [|h l IH].
  - now left.
  - cbn [subsets]. apply in_or_app; right; now apply in_map.
Qed.

Definition premise_mark G B s p :=
  let l := Letter (site s) p in
  let e := equation_at G (site s) in
  let width := length (lhs (equation_at G (follow_port G l))) in
  filter (fun j => match cyclic_parent e p j with
    | Some i => has_nat i (slots s) && negb (blocked (keys B) e && (i =? 0))
    | None => false end) (seq 0 width).

Lemma propagate_filter G B s p : slots (propagate G B s p) = premise_mark G B s p.
Proof.
  unfold propagate,premise_mark; cbv zeta. cbn [slots]. unfold unblocked_links; cbv zeta.
  cbn [letter_node letter_port]. unfold port_links.
  set (e := equation_at G (site s)); set (is_blocked := blocked (keys B) e).
  generalize (seq 0 (length (lhs (equation_at G (follow_port G (Letter (site s) p)))))) as seqs.
  destruct is_blocked; induction seqs as [|j js IH]; [reflexivity| |reflexivity|];
    cbn [flat_map filter]; destruct (cyclic_parent e p j) as [i|] eqn:E; try exact IH.
  - cbn [app filter]. destruct (i =? 0); cbn [negb andb flat_map];
      destruct (has_nat i (slots s)); cbn [andb app flat_map]; now rewrite IH.
  - cbn [andb app flat_map negb]. destruct (has_nat i (slots s)); cbn [andb app]; now rewrite IH.
Qed.

Lemma port_target_bound G root s p : local_check G root = true -> site s < length G ->
  In p (ports_at G s) -> follow_port G (Letter (site s) p) < length G.
Proof.
  intros L I P. apply local_check_spec in L as [_ L].
  set (e := equation_at G (site s)) in *.
  assert (V : In e G) by (unfold e,equation_at; now apply nth_In).
  destruct (L e V) as [_ [ps [_ Refs]]].
  unfold ports_at in P. fold e in P. apply in_seq in P.
  unfold follow_port; cbn [letter_port letter_node]. fold e.
  eapply referred_index; [exact Refs|]. apply nth_In; lia.
Qed.

Lemma propagate_legal G root B s p : local_check G root = true -> legal_mark G s ->
  In p (ports_at G s) -> legal_mark G (propagate G B s p).
Proof.
  intros L [I S] P. split.
  - eapply port_target_bound; eauto.
  - rewrite propagate_filter. unfold premise_mark,source_seq,propagate; cbv zeta.
    cbn [site]. apply filtered_subset.
Qed.

Definition alphabet G := flat_map (fun i => map (Letter i) (ports_at G (whole G i))) (seq 0 (length G)).

Lemma letter_in_alphabet G s p : site s < length G -> In p (ports_at G s) ->
  In (Letter (site s) p) (alphabet G).
Proof.
  intros I P; apply in_flat_map. exists (site s); split; [apply in_seq; lia|].
  apply in_map. exact P.
Qed.

Definition monitor_successors G (step : letter -> monitor -> monitor) q :=
  map (fun l => step l q) (alphabet G).

Definition step_decoration G B step d p := Decorated (propagate G B (marking d) p)
  (step (Letter (site (marking d)) p) (state d)).

Definition live_ports G d := if nonempty (marking d) then ports_at G (marking d) else [].

Definition decoration_successors G B step d := map (step_decoration G B step d) (live_ports G d).

Lemma profile_reachable_data G root B step s seed :
  local_check G root = true -> legal_mark G s -> forall d,
  reachable_from (decoration_successors G B step) (Decorated s seed) d ->
  legal_mark G (marking d) /\ reachable_from (monitor_successors G step) seed (state d).
Proof.
  intros L S d R. induction R as [x R|x y R [I M] V].
  - destruct R as [<-|[]]. split; [exact S|apply FiniteReach.start; now left].
  - apply in_map_iff in V as [p [<- P]]. unfold live_ports in P.
    destruct (nonempty (marking x)); [|contradiction]. split.
    + exact (@propagate_legal G root B (marking x) p L I P).
    + eapply FiniteReach.advance; [exact M|]. apply in_map_iff.
      exists (Letter (site (marking x)) p); split; [reflexivity|].
      apply letter_in_alphabet; [exact (proj1 I)|exact P].
Qed.

Lemma finite_decorations G root B step s seed :
  local_check G root = true -> legal_mark G s ->
  finite_reach (monitor_successors G step) seed ->
  finite_reach (decoration_successors G B step) (Decorated s seed).
Proof.
  intros L S [qs F]. exists (flat_map (fun m => map (Decorated m) qs) (mark_universe G)).
  intros d R. destruct (@profile_reachable_data G root B step s seed L S d R) as [I J].
  apply in_flat_map. exists (marking d); split; [now apply mark_universe_member|].
  apply in_map_iff. exists (state d); split; [now destruct d|now apply F].
Qed.

Definition profile_states G root B step s seed (L : local_check G root = true)
    (S : legal_mark G s) (F : finite_reach (monitor_successors G step) seed) :=
  @discover decoration decoration_dec (decoration_successors G B step) (Decorated s seed)
    (@finite_decorations G root B step s seed L S F).

Lemma fixed_monitor_finite G b :
  finite_reach (monitor_successors G (fun _ q => q)) (FixedMonitor b).
Proof.
  exists [FixedMonitor b]. induction 1 as [x X|x y X IH Y]; [exact X|].
  apply in_map_iff in Y as [l [<- _]]. exact IH.
Qed.

Record discovered_profile G B step seed := {
  vertices_of : list decoration;
  vertices_distinct : NoDup vertices_of;
  entry_vertex : nth_error vertices_of 0 = Some seed;
  vertex_spec : forall d,
    In d vertices_of <-> reachable_from (decoration_successors G B step) seed d
}.

Definition discover_profile G root B step s seed (L : local_check G root = true)
    (S : legal_mark G s) (F : finite_reach (monitor_successors G step) seed) :
    discovered_profile G B step (Decorated s seed).
Proof.
  destruct (@profile_states G root B step s seed L S F) as [ds [Distinct [Entry Reach]]].
  exact (@Build_discovered_profile G B step (Decorated s seed) ds Distinct Entry Reach).
Defined.

Lemma vertex_successor G B step seed (P : discovered_profile G B step seed) d p :
  In d (vertices_of P) -> In p (live_ports G d) ->
  In (step_decoration G B step d p) (vertices_of P).
Proof.
  intros I E; apply (vertex_spec P). eapply FiniteReach.advance with (x:=d).
  - now apply (vertex_spec P).
  - apply in_map; exact E.
Qed.

Definition profile_key G B step seed (P : discovered_profile G B step seed) :=
  fun d => position decoration_dec d (vertices_of P).

Definition profile_child G B step seed (P : discovered_profile G B step seed) d p :=
  let next := step_decoration G B step d p in
  if nonempty (marking next) then Reference (profile_key P next) else Constant FBot.

Definition profile_row G B step seed (P : discovered_profile G B step seed) i :=
  let d := nth i (vertices_of P) seed in
  Row i (colour (state d)) (rhs_for G B (marking d) (profile_child P d)).

Definition profile_rows G B step seed (P : discovered_profile G B step seed) :=
  sort_rows (map (profile_row P) (seq 0 (length (vertices_of P)))).

Definition compiled_profile_value G B step seed (P : discovered_profile G B step seed) :=
  value (profile_rows P) [] 0.

Lemma insert_row_permutation r rs : Permutation (r::rs) (insert_row r rs).
Proof.
  induction rs as [|a rs IH]; [reflexivity|]. cbn [insert_row].
  destruct (rank r <=? rank a); [reflexivity|].
  transitivity (a::r::rs); [apply perm_swap|now constructor].
Qed.

Lemma sort_rows_permutation rs : Permutation rs (sort_rows rs).
Proof.
  induction rs as [|a rs IH]; [reflexivity|]. cbn [sort_rows].
  transitivity (a::sort_rows rs); [now constructor|apply insert_row_permutation].
Qed.

Lemma profile_names G B step seed (P : discovered_profile G B step seed) :
  Permutation (seq 0 (length (vertices_of P))) (map name (profile_rows P)).
Proof.
  unfold profile_rows. pose proof (Permutation_map name (sort_rows_permutation
      (map (profile_row P) (seq 0 (length (vertices_of P)))))) as E.
  rewrite map_map in E. change (Permutation (map (fun x : nat => x) (seq 0 (length (vertices_of P))))
     (map name (sort_rows (map (profile_row P) (seq 0 (length (vertices_of P))))))) in E.
  now rewrite map_id in E.
Qed.

Lemma profile_names_unique G B step seed (P : discovered_profile G B step seed) :
  NoDup (map name (profile_rows P)).
Proof. eapply Permutation_NoDup; [apply profile_names|apply seq_NoDup]. Qed.

Lemma in_profile_rows G B step seed (P : discovered_profile G B step seed) r :
  In r (profile_rows P) <->
    name r < length (vertices_of P) /\ r = profile_row P (name r).
Proof.
  unfold profile_rows. split.
  - intro I. apply (@Permutation_in _ _ _ _ (Permutation_sym (sort_rows_permutation _))) in I.
    apply in_map_iff in I as [i [<- I]]. apply in_seq in I. cbn [profile_row name]. split; [lia|reflexivity].
  - intros [L E]. rewrite E at 1.
    eapply Permutation_in; [apply sort_rows_permutation|]. apply in_map,in_seq; lia.
Qed.

Lemma profile_has_entry G B step seed (P : discovered_profile G B step seed) :
  In 0 (map name (profile_rows P)).
Proof.
  eapply Permutation_in; [apply profile_names|]. apply in_seq; split; [lia|].
  pose proof (entry_vertex P) as E. apply nth_error_Some. congruence.
Qed.

Lemma profile_child_key G B step seed (P : discovered_profile G B step seed) d p :
  In d (vertices_of P) -> In p (live_ports G d) ->
  nth_error (vertices_of P) (profile_key P (step_decoration G B step d p)) =
    Some (step_decoration G B step d p).
Proof. intros I E; apply position_reads; now apply vertex_successor. Qed.

Lemma row_expr_closed G B s child : closed_mask B -> closed_seq (selected G s) = true ->
  (forall k, constants_closed (child k)) -> constants_closed (rhs_for G B s child).
Proof.
  intros M S C.
  assert (Raw : scoped 0 (raw G B s) = true).
  { apply par_list_closed,closed_forall. intros a I.
    apply in_map_iff in I as [f [<- I]]. apply mask_scope; [exact M|].
    now apply (proj1 (closed_forall _) S). }
  unfold rhs_for; cbv zeta. set (e := equation_at G (site s)).
  destruct (nonempty s); [|reflexivity]. destruct (label e) as [r|]; [destruct r|];
    try solve [cbn [constants_closed]; auto]; try solve [destruct (owns s); cbn [constants_closed]; auto].
  all: destruct (unfolded e) as [f|]; [|apply C]; destruct (assigned B f) as [b|] eqn:E; [|apply C];
    destruct (owns s); cbn [constants_closed]; auto using assigned_scope.
  all: try solve [apply C].
  all: split; [eapply assigned_scope; eauto|apply C].
Qed.

Lemma profile_rows_closed G root B step seed (P : discovered_profile G B step seed) :
  local_check G root = true -> closed_mask B -> Forall row_closed (profile_rows P).
Proof.
  intros L M. apply Forall_forall; intros r I. apply in_profile_rows in I as [K E].
  rewrite E. apply row_expr_closed; [exact M|now apply (@MaskingSchedule.selected_closed G root)|].
  intro k; unfold profile_child. now destruct (nonempty _).
Qed.

Print Assumptions profile_states.
