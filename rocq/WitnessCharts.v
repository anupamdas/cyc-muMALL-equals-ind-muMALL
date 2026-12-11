(** Finite profile charts used by the comparison. Each transition is
    tied to one premise port and retains its test state. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations ParityMonitor MarkedProfiles CompileEquations MaskSyntax MaskingSchedule
  WitnessFinite WitnessProfiles WitnessSimulation WitnessMasking.
Require Import Transfer.
Import ListNotations.
Set Implicit Arguments.

Record profile_chart (G : system) := Chart {
  chart_mask : masking;
  chart_start : marked;
  chart_seed : monitor;
  chart_transition : letter -> monitor -> monitor;
  chart_data : discovered_profile G chart_mask chart_transition (Decorated chart_start chart_seed);
  chart_sites_legal : forall d, In d (vertices_of chart_data) -> legal_mark G (marking d)
}.

Definition chart_vertices G (c : profile_chart G) := vertices_of (chart_data c).
Definition chart_count G (c : profile_chart G) := length (chart_vertices c).
Definition chart_state G (c : profile_chart G) k :=
  nth k (chart_vertices c) (Decorated (chart_start c) (chart_seed c)).
Definition chart_mark G (c : profile_chart G) k := marking (chart_state c k).
Definition chart_valid G (c : profile_chart G) k := k < chart_count c.
Definition chart_go G (c : profile_chart G) k p :=
  profile_key (chart_data c) (step_decoration G (chart_mask c) (chart_transition c) (chart_state c k) p).
Definition chart_rows G (c : profile_chart G) := profile_rows (chart_data c).
Definition chart_value G (c : profile_chart G) k := value (chart_rows c) [] k.
Definition chart_colour G (c : profile_chart G) k := colour (state (chart_state c k)).

Lemma chart_entry G (c : profile_chart G) :
  nth_error (chart_vertices c) 0 = Some (Decorated (chart_start c) (chart_seed c)).
Proof. apply entry_vertex. Qed.

Lemma chart_entry_valid G (c : profile_chart G) : chart_valid c 0.
Proof.
  unfold chart_valid,chart_count. apply nth_error_Some.
  rewrite chart_entry. discriminate.
Qed.

Lemma chart_entry_mark G (c : profile_chart G) : chart_mark c 0 = chart_start c.
Proof. unfold chart_mark,chart_state. now rewrite (nth_error_nth _ _ _ (chart_entry c)). Qed.

Lemma chart_at_legal G (c : profile_chart G) k :
  chart_valid c k -> legal_mark G (chart_mark c k).
Proof. intro K. apply (@chart_sites_legal G c (chart_state c k)),nth_In,K. Qed.

Lemma chart_go_step G (c : profile_chart G) k p :
  chart_valid c k -> nonempty (chart_mark c k) = true -> In p (ports_at G (chart_mark c k)) ->
  chart_valid c (chart_go c k p) /\
  chart_state c (chart_go c k p) = step_decoration G (chart_mask c) (chart_transition c) (chart_state c k) p.
Proof.
  intros K N P.
  assert (I : In (chart_state c k) (chart_vertices c)) by (apply nth_In,K).
  assert (Port : In p (live_ports G (chart_state c k))) by (unfold live_ports; fold (chart_mark c k); now rewrite N).
  pose proof (@profile_child_key G (chart_mask c) (chart_transition c) _ (chart_data c)
    (chart_state c k) p I Port) as At.
  fold (chart_go c k p) in At.
  split.
  - unfold chart_valid,chart_count,chart_vertices. apply nth_error_Some. now rewrite At.
  - unfold chart_state at 1. exact (nth_error_nth _ _ _ At).
Qed.

Lemma chart_go_mark G (c : profile_chart G) k p :
  chart_valid c k -> nonempty (chart_mark c k) = true -> In p (ports_at G (chart_mark c k)) ->
  chart_mark c (chart_go c k p) = propagate G (chart_mask c) (chart_mark c k) p.
Proof. intros K N P. unfold chart_mark at 1. now rewrite (proj2 (@chart_go_step _ c k p K N P)). Qed.

Definition chart_operand G (c : profile_chart G) k := profile_child (chart_data c) (chart_state c k).

Lemma chart_row_data G (c : profile_chart G) r :
  In r (chart_rows c) <->
  chart_valid c (name r) /\
  r = Row (name r) (chart_colour c (name r))
    (rhs_for G (chart_mask c) (chart_mark c (name r)) (chart_operand c (name r))).
Proof. apply in_profile_rows. Qed.

Lemma chart_operand_go G (c : profile_chart G) k p :
  chart_valid c k -> nonempty (chart_mark c k) = true -> In p (ports_at G (chart_mark c k)) ->
  chart_operand c k p =
    if nonempty (chart_mark c (chart_go c k p)) then Reference (chart_go c k p) else Constant FBot.
Proof.
  intros K N P. unfold chart_operand,profile_child; cbv zeta. fold (chart_go c k p).
  rewrite (@chart_go_mark _ c k p K N P). reflexivity.
Qed.

Definition make_chart G root (B : masking) s (L : local_check G root = true) (F : monitor_finiteness)
    (M : legal_mark G s) : profile_chart G.
Proof.
  set (p := @simulation_profile G root B s L M F).
  refine (@Chart G B s _ _ p _).
  intros d D. apply (vertex_spec p) in D.
  exact (proj1 (@profile_reachable_data G root B _ s _ L M d D)).
Defined.

Lemma make_chart_value G root B s L F M :
  chart_value (@make_chart G root B s L F M) 0 = @simulation_value G root L F B s.
Proof.
  unfold simulation_value. destruct (legal_mark_dec G s) as [M'|M']; [|contradiction].
  change (compiled_profile_value (@simulation_profile G root B s L M F) =
    compiled_profile_value (@simulation_profile G root B s L M' F)).
  apply discovered_value_eq,discover_profile_parameters.
Qed.

Definition comparison_origins G a := 0::map S (body_sites G a).
Definition origin_start s t := match t with 0 => s | S i => one_slot i end.
Definition origin_policy (B : masking) a P t :=
  if is_greatest a && negb (t =? 0) then B else (a,P)::B.

Definition make_origin_chart G root (B : masking) (a P : formula) s (t : nat)
    (L : local_check G root = true) (F : monitor_finiteness) (M : legal_mark G s) :
    profile_chart G.
Proof.
  destruct t as [|i].
  - exact (@make_chart G root (origin_policy B a P 0) s L F M).
  - destruct (in_dec Nat.eq_dec i (body_sites G a)) as [I|I].
    + exact (@make_chart G root (origin_policy B a P (S i)) (one_slot i) L F (@body_site_legal G root a i L I)).
    + exact (@make_chart G root (origin_policy B a P 0) s L F M).
Defined.

Lemma comparison_origin_legal G a t :
  In t (comparison_origins G a) ->
  t = 0 \/ exists i, t = S i /\ In i (body_sites G a).
Proof. unfold comparison_origins; intros [E|I]; [now left|right; apply in_map_iff in I; firstorder]. Qed.

Lemma make_origin_chart_fields G root B a P s t L F M :
  In t (comparison_origins G a) ->
  chart_mask (@make_origin_chart G root B a P s t L F M) = origin_policy B a P t /\
  chart_start (@make_origin_chart G root B a P s t L F M) = origin_start s t /\
  chart_value (@make_origin_chart G root B a P s t L F M) 0 =
    @simulation_value G root L F (origin_policy B a P t) (origin_start s t).
Proof.
  intro I; apply comparison_origin_legal in I as [->|[i [-> I]]].
  - cbn [make_origin_chart origin_start]. repeat split. apply make_chart_value.
  - cbn [make_origin_chart origin_start]. destruct (in_dec Nat.eq_dec i (body_sites G a)); [|contradiction].
    repeat split. apply make_chart_value.
Qed.
