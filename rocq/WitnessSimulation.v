(** Connect the masking induction to the discovered profile equations. *)
From Coq Require Import List Bool Arith.PeanoNat Sorting.Permutation.
Require Import Kernel Equations Edges FiniteFold ProofBuild ProofBuildCorrect EquationSolverCorrect EquationBlockCorrect
  ParityMonitor MarkedProfiles MaskSyntax MaskingSchedule SimulationAssembly DirectedConversion
  WitnessEquations WitnessFinite WitnessProfiles WitnessCoinduction WitnessFull
  WitnessRaw WitnessTerminal WitnessMasking WitnessLocal.
Import ListNotations.
Set Implicit Arguments.

Definition all_blocked G B :=
  forallb (fun a => existsb (formula_eqb a) (keys B)) (binder_order G).

Lemma all_blocked_final G B : mask_schedule G [] B -> all_blocked G B = true.
Proof.
  intros [Perm _]. rewrite app_nil_r in Perm.
  apply forallb_forall; intros a A. apply existsb_exists. exists a.
  split; [eapply Permutation_in; [symmetry; exact Perm|exact A]|apply ProofBuildCorrect.formula_eqb_refl].
Qed.

Lemma all_blocked_initial G : binder_order G <> [] -> all_blocked G [] = false.
Proof. unfold all_blocked. destruct (binder_order G); [contradiction|reflexivity]. Qed.

Definition test_mode G root B s : option bool :=
  if all_blocked G B then Some false else
  match B with [] => if marked_dec s (whole G root) then Some true else None | _ => None end.

Definition active_test G B s := trace_buchi G (keys B) (slots s).

Definition profile_seed G root B s : monitor :=
  match test_mode G root B s with
  | Some b => FixedMonitor b
  | None => initial (active_test G B s)
  end.

Definition profile_advance G root B s : letter -> monitor -> monitor :=
  match test_mode G root B s with
  | Some _ => fun _ q => q
  | None => piterman_step (active_test G B s)
  end.

(** The only external finite-state condition here is for the concrete
    executable monitor from [ParityMonitor]. No oracle supplies any tree. *)
Definition monitor_finiteness : Prop :=
  forall G N, bounded_buchi N ->
    finite_reach (monitor_successors G (piterman_step N)) (initial N).

Lemma profile_finiteness G root B s :
  monitor_finiteness -> legal_mark G s ->
  finite_reach (monitor_successors G (profile_advance G root B s)) (profile_seed G root B s).
Proof.
  intros Fin [I Mark]. unfold profile_advance,profile_seed.
  destruct (test_mode G root B s) as [b|]; [apply fixed_monitor_finite|].
  apply Fin. unfold active_test. apply trace_buchi_bounded.
  intros i Slot. assert (M : In i (seq 0 (length (source_seq G s)))).
  { pose proof (@subset_filter _ _ (seq_NoDup _ _) Mark) as F.
    rewrite <- F in Slot. now apply filter_In in Slot. }
  apply in_seq in M as [_ M]. eapply Nat.lt_le_trans; [exact M|apply width_at].
Qed.

Definition legal_mark_dec G s : {legal_mark G s}+{~ legal_mark G s}.
Proof.
  destruct (Nat.ltb (site s) (length G)) eqn:Site.
  - apply Nat.ltb_lt in Site.
    set (all := seq 0 (length (source_seq G s))).
    destruct (list_eq_dec Nat.eq_dec (filter (fun i => has_nat i (slots s)) all) (slots s)) as [E|E].
    + left. split; [exact Site|]. change (In (slots s) (Progress.subsets all)).
      rewrite <- E at 1. apply Progress.filtered_subset.
    + right. intros [_ S]. apply E,subset_filter; [apply seq_NoDup|exact S].
  - right. intros [I _]; apply Nat.ltb_lt in I. congruence.
Defined.

Definition simulation_profile G root B s
    (L : local_check G root = true) (M : legal_mark G s) (F : monitor_finiteness) :
    discovered_profile G B (profile_advance G root B s) (Decorated s (profile_seed G root B s)) :=
  @discover_profile G root B _ s _ L M (@profile_finiteness G root B s F M).

Definition simulation_value G root (L : local_check G root = true) (F : monitor_finiteness) B s :=
  match legal_mark_dec G s with
  | left M => compiled_profile_value (@simulation_profile G root B s L M F)
  | right _ => FZero
  end.

Lemma simulation_value_closed G root L F B s : scoped 0 (@simulation_value G root L F B s) = true.
Proof.
  unfold simulation_value. destruct (legal_mark_dec G s); [apply closed_value; constructor|reflexivity].
Qed.

Lemma discover_profile_parameters G root B step s seed
  (L L' : local_check G root = true) (M M' : legal_mark G s)
  (F F' : finite_reach (monitor_successors G step) seed) :
  vertices_of (@discover_profile G root B step s seed L M F) =
  vertices_of (@discover_profile G root B step s seed L' M' F').
Proof.
  pose proof (@discover_value_irrelevant decoration decoration_dec
    (decoration_successors G B step) (Decorated s seed)
    (@finite_decorations G root B step s seed L M F)
    (@finite_decorations G root B step s seed L' M' F')) as E.
  unfold discover_profile,profile_states.
  destruct (discover decoration_dec (finite_decorations root B L M F)) as [xs [N [I S]]].
  destruct (discover decoration_dec (finite_decorations root B L' M' F')) as [ys [D [J T]]].
  exact E.
Qed.

Lemma discovered_value_eq G B step seed (P Q : discovered_profile G B step seed) :
  vertices_of P = vertices_of Q -> compiled_profile_value P = compiled_profile_value Q.
Proof.
  intro E. unfold compiled_profile_value,profile_rows,profile_row,profile_child,profile_key.
  now rewrite E.
Qed.

Definition simulation_terminal G root (L : local_check G root = true)
  (C : cut_free_system G) (F : monitor_finiteness) :
  upper_terminal G (@simulation_value G root L F).
Proof.
  intros B s M Sched Closed. unfold simulation_value.
  destruct (legal_mark_dec G s) as [Site|Site]; [|contradiction].
  unfold simulation_profile. generalize (@profile_finiteness G root B s F Site) as Cover.
  unfold profile_advance,profile_seed,test_mode. rewrite (all_blocked_final Sched). intro Cover.
  pose proof (@terminal_profile_bound G root B s L C Sched Closed Site) as W.
  unfold terminal_profile in W. erewrite discovered_value_eq; [exact W|].
  apply discover_profile_parameters.
Defined.

Definition simulation_full G root (L : local_check G root = true)
  (C : cut_free_system G) (F : monitor_finiteness) (Nonempty : binder_order G <> []) :
  Arrow FOne (@simulation_value G root L F [] (whole G root)).
Proof.
  unfold simulation_value. destruct (legal_mark_dec G (whole G root)) as [Site|Site].
  2:{ exfalso. apply Site,whole_legal. exact (proj1 (proj1 (local_check_spec _ _) L)). }
  unfold simulation_profile. generalize (@profile_finiteness G root [] (whole G root) F Site) as Cover.
  unfold profile_advance,profile_seed,test_mode. rewrite (@all_blocked_initial G Nonempty).
  destruct (marked_dec (whole G root) (whole G root)); [|contradiction].
  intro Cover. pose proof (@full_profile_bound G root L C) as W.
  unfold full_profile in W. erewrite discovered_value_eq; [exact W|].
  apply discover_profile_parameters.
Defined.

Definition assemble_witness G root (L : local_check G root = true) (C : cut_free_system G)
  (F : monitor_finiteness) (Nonempty : binder_order G <> [])
  (Transfer : transfer_witnesses G (@simulation_value G root L F)) :
  Derivation (endsequent G root).
Proof.
  set (s := whole G root).
  set (V := @simulation_value G root L F).
  assert (Mark : legal_mark G s) by (apply whole_legal; exact (proj1 (proj1 (local_check_spec _ _) L))).
  pose proof (@build_upper G root V L (@simulation_value_closed G root L F)
    (@simulation_terminal G root L C F) Transfer (binder_order G) [] s Mark
    (initial_schedule G) (Forall_nil _)) as Upper.
  pose proof (arrow_trans (@simulation_full G root L C F Nonempty) Upper) as Both.
  unfold s in Both. rewrite full_raw in Both.
  set (g := endsequent G root).
  assert (D : Derivation [par_list g]).
  { apply rewrite_derivation with (a:=FOne) (g:=[]).
    - exact Both.
    - exists (Leaf ROne [FOne]); apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne]. }
  exists (unpack g (proj1_sig D)).
  rewrite <- (app_nil_r g) at 1. apply unpack_correct; [|exact (proj2_sig D)].
  pose proof (proj1 (local_check_spec _ _) L) as [I WF].
  apply (WF (equation_at G root)),nth_In,I.
Defined.

Print Assumptions assemble_witness.
