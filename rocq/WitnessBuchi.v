(** The size test records a position and can commit once to a cutoff.
    After commitment each step checks that cutoff and records whether it hit. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress ParityMonitor WitnessMonitor.
Import ListNotations.
Set Implicit Arguments.

Definition trace_width (sizes : list nat) := S (2 * length sizes).
Definition active_mode k hit := if hit : bool then 2+2*k else 1+2*k.

Lemma encode_slot w i m : m < w -> encode_state w i m / w = i.
Proof.
  intro H. unfold encode_state. rewrite Nat.add_comm,Nat.div_add by lia. rewrite Nat.div_small by exact H. lia.
Qed.

Lemma encode_mode w i m : m < w -> encode_state w i m mod w = m.
Proof.
  intro H. unfold encode_state. rewrite Nat.add_comm,Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Lemma active_mode_bound sizes k b : k < length sizes -> active_mode k b < trace_width sizes.
Proof. unfold active_mode,trace_width; destruct b; lia. Qed.

Lemma active_mode_index k b : (active_mode k b - 1) / 2 = k.
Proof.
  destruct b.
  - replace (active_mode k true - 1) with (1+k*2) by (unfold active_mode; lia).
    rewrite Nat.div_add by lia; reflexivity.
  - replace (active_mode k false - 1) with (0+k*2) by (unfold active_mode; lia).
    rewrite Nat.div_add by lia; reflexivity.
Qed.

Lemma active_mode_accept k b : (0 <? (active_mode k b)) && Nat.even (active_mode k b) = b.
Proof.
  assert (P : 0 <? active_mode k b = true) by (apply Nat.ltb_lt; unfold active_mode; destruct b; lia).
  rewrite P. change (Nat.even (active_mode k b) = b).
  unfold active_mode. destruct b; rewrite Nat.even_add,Nat.even_mul; reflexivity.
Qed.

Lemma cross_trace_view sizes ev k j q :
  In q (cross_trace sizes ev k j) <->
  exists hit, observed (nth k sizes 0) ev = Some hit /\ q = encode_state (trace_width sizes) j (active_mode k hit).
Proof.
  unfold cross_trace,active_mode,trace_width. destruct (observed (nth k sizes 0) ev) as [b|].
  - split; [intros [<-|[]]; now exists b|intros [h [E ->]]; injection E as <-; now left].
  - split; [contradiction|intros [? [E _]]; discriminate].
Qed.

Section Trace.
Context (G : system) (keys : list formula) (slots : list nat).
Local Notation N := (trace_buchi G keys slots).
Local Notation sizes := (cutoffs G).
Local Notation w := (trace_width sizes).
Local Notation Q := (encode_state w).

Lemma trace_waiting_start i : In i slots -> In (Q i 0) (starts N).
Proof. intro I; apply in_map_iff; now exists i. Qed.

Lemma trace_start_slot q : In q (starts N) -> In (q/w) slots.
Proof. cbn [trace_buchi starts]; intros I. apply in_map_iff in I as [i [<- J]]. now rewrite encode_slot by (unfold trace_width; lia). Qed.

Lemma trace_link_from_step l q q' : In q' (buchi_step N l q) ->
  exists ev, In (q/w,q'/w,ev) (unblocked_links G keys l).
Proof.
  unfold trace_buchi; cbn [buchi_step]. intro Step.
  apply in_flat_map in Step as [[[i j] ev] [Link Step]]. fold w in Step.
  destruct (i =? q/w) eqn:I; [apply Nat.eqb_eq in I as ->|contradiction].
  exists ev. destruct (q mod w) as [|m] eqn:E.
  - destruct Step as [<-|Step].
    + change (In (q/w, Q j 0 / w,ev) (unblocked_links G keys l)). now rewrite encode_slot by (unfold trace_width; lia).
    + apply in_flat_map in Step as [k [K S0]]. apply in_seq in K as [_ K].
      apply cross_trace_view in S0 as [h [_ ->]].
      now rewrite encode_slot by now apply active_mode_bound.
  - assert (K : m / 2 < length sizes).
    { pose proof (Nat.mod_upper_bound q w ltac:(unfold trace_width; lia)) as B.
      rewrite E in B. unfold trace_width in B. apply Nat.Div0.div_lt_upper_bound; lia. }
    apply cross_trace_view in Step as [h [_ ->]].
    now rewrite encode_slot by now apply active_mode_bound.
Qed.

Lemma trace_step_after_commit l i k h q' :
  k < length sizes -> In q' (buchi_step N l (Q i (active_mode k h))) ->
  exists j ev h',
    In (i,j,ev) (unblocked_links G keys l) /\
    observed (nth k sizes 0) ev = Some h' /\
    q' = Q j (active_mode k h').
Proof.
  intros K S0. unfold trace_buchi in S0; cbn [buchi_step] in S0. fold w in S0.
  rewrite encode_slot,encode_mode in S0 by now apply active_mode_bound.
  apply in_flat_map in S0 as [[[i' j] ev] [Link S0]].
  destruct (i' =? i) eqn:I; [apply Nat.eqb_eq in I as ->|contradiction].
  assert (M : active_mode k h = S (active_mode k h - 1)) by (destruct h; unfold active_mode; lia).
  rewrite M in S0 at 1. rewrite active_mode_index in S0.
  apply cross_trace_view in S0 as [h' [E R]]. now exists j,ev,h'.
Qed.

Lemma trace_waiting_step l i j ev :
  In (i,j,ev) (unblocked_links G keys l) -> In (Q j 0) (buchi_step N l (Q i 0)).
Proof.
  intro L. unfold trace_buchi; cbn [buchi_step]; fold w.
  rewrite encode_slot,encode_mode by (unfold trace_width; lia).
  apply in_flat_map. exists (i,j,ev); split; [exact L|now rewrite Nat.eqb_refl; left].
Qed.

Lemma trace_commit_step l i j ev k h :
  k < length sizes -> In (i,j,ev) (unblocked_links G keys l) ->
  observed (nth k sizes 0) ev = Some h -> In (Q j (active_mode k h)) (buchi_step N l (Q i 0)).
Proof.
  intros K L Hit. unfold trace_buchi; cbn [buchi_step]; fold w.
  rewrite encode_slot,encode_mode by (unfold trace_width; lia).
  apply in_flat_map. exists (i,j,ev); split; [exact L|].
  rewrite Nat.eqb_refl. right. apply in_flat_map. exists k; split; [apply in_seq; lia|].
  apply cross_trace_view; now exists h.
Qed.

Lemma trace_active_step l i j ev k h h' :
  k < length sizes -> In (i,j,ev) (unblocked_links G keys l) ->
  observed (nth k sizes 0) ev = Some h' ->
  In (Q j (active_mode k h')) (buchi_step N l (Q i (active_mode k h))).
Proof.
  intros K L Hit. unfold trace_buchi; cbn [buchi_step]; fold w.
  rewrite encode_slot,encode_mode by now apply active_mode_bound.
  apply in_flat_map. exists (i,j,ev); split; [exact L|].
  rewrite Nat.eqb_refl.
  assert (M : active_mode k h = S (active_mode k h - 1)) by (destruct h; unfold active_mode; lia).
  rewrite M at 1. rewrite active_mode_index. apply cross_trace_view; now exists h'.
Qed.

Lemma trace_active_accept i k h :
  k < length sizes -> accepting N (Q i (active_mode k h)) = h.
Proof. intro K; change ((0 <? (Q i (active_mode k h) mod w)) && Nat.even (Q i (active_mode k h) mod w) = h).
  rewrite encode_mode by now apply active_mode_bound. apply active_mode_accept.
Qed.

Lemma trace_accept_view q : accepting N q = true ->
  exists k, k < length sizes /\ q = Q (q/w) (active_mode k true).
Proof.
  change ((0 <? (q mod w)) && Nat.even (q mod w) = true ->
    exists k, k < length sizes /\ q = Q (q/w) (active_mode k true)).
  intros A. apply andb_true_iff in A as [P Even].
  apply Nat.ltb_lt in P. apply Nat.even_spec in Even as [n E].
  pose proof (Nat.mod_upper_bound q w ltac:(unfold trace_width; lia)) as B.
  pose proof (Nat.div_mod q w ltac:(unfold trace_width; lia)) as D.
  rewrite E in P,B.
  exists (n-1); split; [unfold trace_width in B; lia|].
  replace (active_mode (n-1) true) with (q mod w) by (change (q mod w = 2+2*(n-1)); rewrite E; lia).
  unfold encode_state. rewrite (Nat.mul_comm (q/w) w). exact D.
Qed.

Definition trace_size_witness word :=
  exists (s : nat -> nat) (start k : nat) (hit : nat -> bool),
    In (s 0) slots /\ k < length sizes /\
    (forall n, n < start -> exists ev,
      In (s n,s (S n),ev) (unblocked_links G keys (word n))) /\
    (forall n, exists ev,
      In (s (start+n),s (S (start+n)),ev) (unblocked_links G keys (word (start+n))) /\
      observed (nth k sizes 0) ev = Some (hit n)) /\
    (forall i, exists j, i <= j /\ hit j = true).

Lemma trace_committed_run word q start k h :
  (forall n, In (q (S n)) (buchi_step N (word n) (q n))) ->
  k < length sizes ->
  q start = Q (q start / w) (active_mode k h) ->
  forall n, q (start+n) = Q (q (start+n) / w) (active_mode k (accepting N (q (start+n)))).
Proof.
  intros Step K Entry n. assert (A : accepting N (q start) = h).
  { rewrite Entry at 1. now apply trace_active_accept. }
  induction n as [|n IH].
  - now rewrite Nat.add_0_r,A.
  - pose proof (Step (start+n)) as M. rewrite IH in M at 1.
    destruct (@trace_step_after_commit (word (start+n)) _ k _ _ K M) as [j [ev [h' [Link [Hit At]]]]].
    replace (start+S n) with (S (start+n)) by lia. rewrite At,encode_slot by now apply active_mode_bound.
    now rewrite trace_active_accept by exact K.
Qed.

Theorem trace_run_decodes word : accepting_run N word -> trace_size_witness word.
Proof.
  intros [q [Start [Step Live]]].
  destruct (Live 0) as [start [_ Accept]].
  destruct (trace_accept_view (q start) Accept) as [k [K StartActive]].
  pose proof (@trace_committed_run word q start k true Step K StartActive) as Active.
  set (s := fun n => q n / w).
  set (hit := fun n => accepting N (q (S (start+n)))).
  exists s,start,k,hit. repeat split; auto.
  - unfold s. now apply trace_start_slot.
  - intros n _. unfold s. now apply trace_link_from_step.
  - intro n. pose proof (Step (start+n)) as M. rewrite Active in M at 1.
    destruct (@trace_step_after_commit (word (start+n)) _ k _ _ K M) as [j [ev [h' [Link [Obs At]]]]].
    unfold s,hit. rewrite At,encode_slot by now apply active_mode_bound.
    now rewrite trace_active_accept by exact K; exists ev.
  - intro i. destruct (Live (S (start+i))) as [t [T AcceptAt]].
    exists (t-S start). split; [lia|]. unfold hit.
    now replace (S (start+(t-S start))) with t by lia.
Qed.

Theorem trace_run_encodes word : trace_size_witness word -> accepting_run N word.
Proof.
  intros [s [start [k [hit [Start [K [Before [After Live]]]]]]]].
  set (run := fun n => if n <=? start then Q (s n) 0
                      else Q (s n) (active_mode k (hit (n-S start)))).
  assert (Wait : forall n, n <= start -> run n = Q (s n) 0).
  { intros n L. unfold run. now rewrite (proj2 (Nat.leb_le _ _) L). }
  assert (Active : forall n, start < n -> run n = Q (s n) (active_mode k (hit (n-S start)))).
  { intros n L. unfold run. now rewrite (proj2 (Nat.leb_gt _ _) L). }
  exists run; split; [rewrite Wait by lia; now apply trace_waiting_start|]. split.
  - intro n. destruct (Nat.lt_trichotomy n start) as [Pre|[->|Post]].
    + rewrite !Wait by lia. destruct (Before n Pre) as [ev P].
      now apply (@trace_waiting_step (word n) _ _ _ P).
    + rewrite (Wait start ltac:(lia)),(Active (S start) ltac:(lia)). rewrite Nat.sub_diag.
      destruct (After 0) as [ev [P Hit]]. rewrite Nat.add_0_r in P.
      exact (@trace_commit_step (word start) _ _ _ k _ K P Hit).
    + rewrite !Active by lia. destruct (After (n-start)) as [ev [P Hit]].
      replace (start+(n-start)) with n in P by lia.
      replace (S n - S start) with (n-start) by lia.
      exact (@trace_active_step (word n) _ _ _ k _ _ K P Hit).
  - intro i. destruct (Live i) as [j [J Hit]].
    exists (S start+j); split; [lia|]. rewrite Active by lia.
    replace (S start+j-S start) with j by lia.
    now rewrite trace_active_accept by exact K.
Qed.

End Trace.

Print Assumptions trace_run_decodes.
Print Assumptions trace_run_encodes.
