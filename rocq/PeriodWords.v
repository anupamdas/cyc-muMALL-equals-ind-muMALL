(** Read a reachable finite loop as an ultimately periodic branch, then
    regroup the links of one eventually safe marked thread by loop periods. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Progress.
Import ListNotations.
Set Implicit Arguments.

Fixpoint word_edges (w : edgeword) : list pedge :=
  match w with one_edge e => [e] | append_edge v e => word_edges v ++ [e] end.
Definition span w := length (word_edges w).
Lemma span_single e : span (one_edge e) = 1.
Proof. reflexivity. Qed.
Lemma span_snoc w e : span (append_edge w e) = S (span w).
Proof. unfold span; cbn [word_edges]. rewrite length_app; simpl; lia. Qed.
Lemma span_pos w : 0 < span w.
Proof. destruct w; rewrite ?span_single, ?span_snoc; lia. Qed.

Definition edge_branch (es : list pedge) (root : nat) (run : nat -> pedge) : Prop :=
  psource (run 0) = root /\
  (forall n, In (run n) es) /\ (forall n, ptarget (run n) = psource (run (S n))).
Definition eventually_periodic (run : nat -> pedge) : Prop :=
  exists N P : nat, 0 < P /\ forall n, run (N+n+P) = run (N+n).
Definition size_thread (run : nat -> pedge) : Prop :=
  exists (h start : nat) (slot : nat -> nat) (mark : nat -> bool),
    (forall n, atomic_trace (run (start+n)) (Cell h (slot n) (slot (S n)) (mark n))) /\
    (forall k, exists n, k <= n /\ mark n = true).

Inductive route (es : list pedge) : nat -> list pedge -> nat -> Prop :=
| route_nil i : route es i [] i
| route_cons i e xs j : In e es -> psource e = i -> route es (ptarget e) xs j ->
                        route es i (e::xs) j.

Lemma route_join es i xs j (H : route es i xs j) :
  forall ys k, route es j ys k -> route es i (xs++ys) k.
Proof. induction H; intros ys k R; simpl; eauto using route_cons. Qed.

Lemma word_route es w s (D : denotes es w s) :
  route es (first s) (word_edges w) (last s).
Proof.
  induction D as [e E|w s e H IH E J].
  - cbn [word_edges base first last]. eauto using route_cons,route_nil.
  - cbn [word_edges extend first last]. eapply route_join; [exact IH|].
    eapply route_cons; [assumption|symmetry; assumption|constructor].
Qed.

Lemma route_first es i e xs j : route es i (e::xs) j -> psource e = i.
Proof. inversion 1; auto. Qed.
Lemma route_nth es i xs j (R : route es i xs j) : forall k e,
  nth_error xs k = Some e -> In e es /\
  (k = 0 -> psource e = i) /\ ptarget e =
    match nth_error xs (S k) with Some f => psource f | None => j end.
Proof.
  induction R as [i|i e xs j E I R IH]; intros [|k] f Q; try discriminate.
  - injection Q as <-. cbn [nth_error]. split; auto. split; auto.
    destruct xs; [inversion R; reflexivity|symmetry; now apply (route_first R)].
  - destruct (IH _ _ Q) as [F [_ J]]. split; auto. split; [discriminate|exact J].
Qed.

Definition dummy := PEdge 0 0 [].
Definition repeating w n := nth (n mod span w) (word_edges w) dummy.

Lemma repeating_inside w n j : j < span w ->
  repeating w (n * span w + j) = nth j (word_edges w) dummy.
Proof.
  intro J. unfold repeating.
  replace (n*span w+j) with (j+n*span w) by lia.
  rewrite Nat.mod_add by (pose proof (span_pos w); lia).
  now rewrite Nat.mod_small.
Qed.
Lemma repeating_period w n : repeating w (n+span w) = repeating w n.
Proof.
  unfold repeating. replace (n+span w) with (n+1*span w) by lia.
  now rewrite Nat.mod_add by (pose proof (span_pos w); lia).
Qed.

Theorem repeating_branch es w s (D : denotes es w s) (loop : first s = last s) :
  edge_branch es (first s) (repeating w).
Proof.
  pose proof (word_route D) as R. pose proof (span_pos w) as P.
  assert (inside : forall j, j < span w ->
      nth_error (word_edges w) j = Some (nth j (word_edges w) dummy)).
  { intros j J; now apply nth_error_nth'. }
  assert (zero : repeating w 0 = nth 0 (word_edges w) dummy).
  { unfold repeating. now rewrite Nat.mod_0_l by lia. }
  pose proof (@route_nth _ _ _ _ R 0 _ (inside 0 P)) as [_ [beg _]].
  split; [now rewrite zero; apply beg|]. split.
  - intro n. apply (proj1 (@route_nth _ _ _ _ R (n mod span w) _
         (inside _ (Nat.mod_upper_bound n (span w) ltac:(lia))))).
  - intro n. assert (bound := Nat.mod_upper_bound n (span w) ltac:(lia)).
    pose proof (@route_nth _ _ _ _ R _ _ (inside _ bound)) as [_ [_ End]].
    unfold repeating. replace (S n) with (n+1) by lia.
    rewrite <- Nat.add_mod_idemp_l by lia. rewrite Nat.add_1_r.
    destruct (Nat.lt_ge_cases (S (n mod span w)) (span w)) as [lt|ge].
    + rewrite (Nat.mod_small _ _ lt). now rewrite (inside _ lt) in End.
    + assert (F : S (n mod span w) = span w) by lia.
      rewrite F, Nat.mod_same by lia. rewrite F in End.
      assert (E : nth_error (word_edges w) (span w) = None) by (apply nth_error_None; unfold span; lia).
      rewrite E in End. rewrite End, beg, loop; auto.
Qed.

Fixpoint prepend (xs : list pedge) (run : nat -> pedge) (n : nat) : pedge :=
  match xs, n with [],i => run i | e::_,0 => e | _::ys,S i => prepend ys run i end.

Lemma prepend_tail xs run n : prepend xs run (length xs+n) = run n.
Proof. induction xs; simpl; auto. Qed.
Lemma prepend_branch es i xs j (R : route es i xs j) run :
  edge_branch es j run -> edge_branch es i (prepend xs run).
Proof.
  induction R as [i|i e xs j E I R IH]; intro B; [exact B|].
  destruct (IH B) as [H [member next]].
  split; [exact I|]. split; intros [|k]; cbn [prepend]; auto.
Qed.

Theorem periodic_branch es root w s (D : denotes es w s)
    (loop : first s = last s) (reach : reachable_node es root (first s)) :
  exists pre : list pedge, edge_branch es root (prepend pre (repeating w)) /\
                    eventually_periodic (prepend pre (repeating w)).
Proof.
  assert (make : forall pre, route es root pre (first s) ->
    edge_branch es root (prepend pre (repeating w)) /\ eventually_periodic (prepend pre (repeating w))).
  { intros pre R. split.
    - eapply prepend_branch; [exact R|now apply repeating_branch].
    - exists (length pre),(span w); split; [apply span_pos|]. intro n.
      replace (length pre+n+span w) with (length pre+(n+span w)) by lia.
      rewrite !prepend_tail; apply repeating_period. }
  destruct reach as [R | [p [P [R E]]]].
  - exists []; apply make; rewrite R; constructor.
  - apply path_words in P as [u U]. exists (word_edges u). apply make.
    rewrite <- R, <- E. exact (word_route U).
Qed.

(** [block_mark] records whether any position of the word saw a greatest
    unfolding at the threshold. *)
Fixpoint block_mark (w : edgeword) (start : nat) (mark : nat -> bool) : bool :=
  match w with
  | one_edge _ => mark start
  | append_edge v _ => block_mark v start mark || mark (start + span v)
  end.

Lemma block_hit w start mark j : j < span w -> mark (start+j) = true ->
  block_mark w start mark = true.
Proof.
  revert j; induction w as [e|v IH e]; intros j L Hit.
  - rewrite span_single in L. assert (j=0) by lia; subst; now rewrite Nat.add_0_r in Hit.
  - rewrite span_snoc in L. cbn [block_mark]. apply orb_true_iff.
    destruct (Nat.lt_ge_cases j (span v)) as [Q|Q].
    + left; eapply IH; eauto.
    + right; assert (j=span v) by lia; congruence.
Qed.

Lemma block_trace w h start slot mark :
  (forall i e, nth_error (word_edges w) i = Some e ->
     atomic_trace e (Cell h (slot (start+i)) (slot (S (start+i))) (mark (start+i)))) ->
  raw_trace w (Cell h (slot start) (slot (start+span w)) (block_mark w start mark)).
Proof.
  induction w as [e|v IH e]; intro steps.
  - specialize (steps 0 e eq_refl). rewrite Nat.add_0_r in steps.
    rewrite span_single, Nat.add_1_r; exact steps.
  - assert (prefix : raw_trace v
       (Cell h (slot start) (slot (start + span v)) (block_mark v start mark))).
    { apply IH; intros i f F; apply (steps i f). cbn [word_edges].
      rewrite nth_error_app1; auto. apply nth_error_Some; congruence. }
    assert (final : nth_error (word_edges (append_edge v e)) (span v) = Some e).
    { cbn [word_edges]. unfold span. rewrite nth_error_app2 by lia.
      now rewrite Nat.sub_diag. }
    specialize (steps _ _ final). rewrite span_snoc, Nat.add_succ_r.
    cbn [raw_trace block_mark].
    eexists _,_. split; [exact prefix|]. split; [exact steps|].
    now apply joins_spec.
Qed.

Theorem periodic_blocks pre w :
  size_thread (prepend pre (repeating w)) -> progressing_periodic_run w.
Proof.
  intros (h & start & slot & mark & step & live).
  pose proof (span_pos w) as positive.
  set (P := span w) in *.
  set (shift := length pre + (S start)*P - start).
  assert (align : start + shift = length pre + (S start)*P) by (unfold shift; nia).
  exists h, (fun n => slot (shift + n*P)), (fun n => block_mark w (shift+n*P) mark).
  split.
  - intro n. replace (shift+S n*P) with ((shift+n*P)+span w) by (fold P; nia).
    apply block_trace. intros i e E. specialize (step ((shift+n*P)+i)).
    assert (position : start + (shift+n*P+i) = length pre + ((S start+n)*P+i)) by nia.
    rewrite position, prepend_tail in step.
    assert (B : i < span w) by (unfold span; apply nth_error_Some; congruence).
    unfold P in step; rewrite repeating_inside in step by assumption.
    rewrite (nth_error_nth _ _ dummy E) in step. exact step.
  - intro k. destruct (live (shift+k*P)) as [j [Late Hit]].
    set (d := j-shift). set (n := d/P). set (r := d mod P).
    pose proof (Nat.div_mod d P ltac:(lia)) as Eq.
    fold n r in Eq.
    assert (Range : r < P) by (unfold r; apply Nat.mod_upper_bound; lia).
    assert (Index : shift+n*P+r = j) by (unfold d in Eq; nia).
    exists n. split.
    + unfold n. apply Nat.div_le_lower_bound; [lia|]. unfold d; nia.
    + apply (block_hit _ _ _ Range). now rewrite Index.
Qed.

Theorem branch_threads_to_periods es root
    (all : forall run, edge_branch es root run -> eventually_periodic run -> size_thread run) w s :
  denotes es w s -> first s = last s -> reachable_node es root (first s) -> progressing_periodic_run w.
Proof.
  intros D Loop Reach. destruct (periodic_branch D Loop Reach) as [pre [B E]].
  now apply (@periodic_blocks pre w), all.
Qed.

Print Assumptions branch_threads_to_periods.
