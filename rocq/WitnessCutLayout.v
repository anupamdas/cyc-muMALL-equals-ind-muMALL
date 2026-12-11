(** Numbering properties of the finite fragments used to expand cuts. *)
From Coq Require Import List Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations CompileEquations ProofBuild CutResource WitnessCompareFinite WitnessMonitor.
Import ListNotations.
Set Implicit Arguments.

Lemma interval_concat a b c : a <= b -> b <= c ->
  seq a (b-a) ++ seq b (c-b) = seq a (c-a).
Proof.
  intros B C. replace (c-a) with ((b-a)+(c-b)) by lia.
  rewrite seq_app. now replace (a+(b-a)) with b by lia.
Qed.

Lemma fresh_stitch_layout d next :
  let '(_,rows,last) := stitch d None next in
  next <= last /\ map fst rows = seq next (last-next).
Proof.
  revert next. induction d as [i|r g|r g p IH|r g p IH q JH]; intro next; cbn [stitch].
  - rewrite Nat.sub_diag. split; [lia|reflexivity].
  - split; [lia|]. replace (S next-next) with 1 by lia. reflexivity.
  - destruct (stitch p None (S next)) as [[x es] bound] eqn:E.
    specialize (IH (S next)). rewrite E in IH. destruct IH as [B K].
    split; [lia|]. cbn [map fst]. rewrite K.
    replace (bound-next) with (S (bound-S next)) by lia. reflexivity.
  - destruct (stitch p None (S next)) as [[x es] middle] eqn:E.
    destruct (stitch q None middle) as [[y fs] bound] eqn:F.
    specialize (IH (S next)). specialize (JH middle). rewrite E in IH; rewrite F in JH.
    destruct IH as [M A]. destruct JH as [B K].
    split; [lia|]. cbn [map fst]. rewrite map_app,A,K,interval_concat by lia.
    replace (bound-next) with (S (bound-S next)) by lia. reflexivity.
Qed.

Definition has_root d :=
  match d with Hole _ => False | _ => True end.

Lemma reserved_stitch_layout d i next : has_root d ->
  let '(root,rows,last) := stitch d (Some i) next in
  root = i /\ next <= last /\ map fst rows = i::seq next (last-next).
Proof.
  destruct d as [h|r g|r g p|r g p q]; cbn [has_root stitch]; intros Root; [contradiction| | |].
  - rewrite Nat.sub_diag. split; [reflexivity|split; [lia|reflexivity]].
  - destruct (stitch p None next) as [[x es] bound] eqn:E.
    pose proof (fresh_stitch_layout p next) as A. rewrite E in A. destruct A as [B K].
    repeat split; auto. cbn [map fst]; now rewrite K.
  - destruct (stitch p None next) as [[x es] middle] eqn:E.
    destruct (stitch q None middle) as [[y fs] bound] eqn:F.
    pose proof (fresh_stitch_layout p next) as A. pose proof (fresh_stitch_layout q middle) as B.
    rewrite E in A; rewrite F in B. destruct A as [M H]; destruct B as [L K].
    split; [reflexivity|]. split; [lia|].
    cbn [map fst]. now rewrite map_app,H,K,interval_concat by lia.
Qed.

Lemma reserved_stitch_root G cuts d i next : has_root d ->
  let '(_,rows,_) := stitch d (Some i) next in
  exists e, In (i,e) rows /\ lhs e = fragment_seq G cuts d.
Proof.
  destruct d as [h|r g|r g p|r g p q]; cbn [has_root stitch fragment_seq]; intro Root; [contradiction| | |].
  - exists (Equation g r []); split; [now left|reflexivity].
  - destruct (stitch p None next) as [[x es] bound].
    exists (Equation g r [x]); split; [now left|reflexivity].
  - destruct (stitch p None next) as [[x es] middle]. destruct (stitch q None middle) as [[y fs] bound].
    exists (Equation g r [x;y]); split; [now left|reflexivity].
Qed.

Theorem stitch_all_layout ds i next : Forall has_root ds ->
  let '(rows,last) := stitch_all ds i next in
  next <= last /\ Permutation (map fst rows) (seq i (length ds) ++ seq next (last-next)).
Proof.
  revert i next. induction ds as [|d ds IH]; intros i next Roots; cbn [stitch_all].
  - rewrite Nat.sub_diag. split; [lia|constructor].
  - inversion Roots as [|? ? D R]; subst.
    destruct (stitch d (Some i) next) as [[x es] middle] eqn:E.
    destruct (stitch_all ds (S i) middle) as [fs bound] eqn:F.
    pose proof (@reserved_stitch_layout d i next D) as A. rewrite E in A. destruct A as [_ [M K]].
    specialize (IH (S i) middle R). rewrite F in IH; destruct IH as [B W].
    split; [lia|]. rewrite map_app,K. cbn [length seq app].
    apply perm_skip. eapply Permutation_trans; [apply Permutation_app_head,W|].
    rewrite <- (@interval_concat next middle bound M B).
    rewrite !app_assoc. apply Permutation_app_tail,Permutation_app_comm.
Qed.

Lemma has_exchanges_root G cuts start n d : has_root d -> has_root (exchanges G cuts start n d).
Proof.
  revert d. induction n as [|n IH]; intros d D; [exact D|].
  cbn [exchanges]. destruct (adjacent (start+n) (fragment_seq G cuts d)); [apply IH|]; exact I.
Qed.

Lemma has_order_root G cuts wanted k d : has_root d -> has_root (order_from G cuts k wanted d).
Proof.
  revert k d. induction wanted as [|a rest IH]; intros k d D; [exact D|].
  cbn [order_from]. destruct (seek a (skipn k (fragment_seq G cuts d))); [apply IH,has_exchanges_root,D|exact I].
Qed.

Lemma has_expand_root G cuts e : has_root (expand G cuts e).
Proof.
  destruct e as [s r cs]. unfold expand. cbn [lhs label children].
  destruct r as [r|]; [destruct r|];
    destruct cs as [|ref1 [|ref2 [|ref3 refs]]]; cbn [has_root];
    try exact I; try (apply has_order_root; exact I).
  destruct s as [|t g]; [exact I|]; destruct t; cbn [has_root]; try exact I.
  apply has_order_root; exact I.
Qed.

Print Assumptions stitch_all_layout.

Lemma stitch_all_root_binding G cuts ds i next offset d :
  Forall has_root ds -> nth_error ds offset = Some d ->
  let '(rows,_) := stitch_all ds i next in
  exists e, In (i+offset,e) rows /\ lhs e = fragment_seq G cuts d.
Proof.
  revert i next offset d. induction ds as [|d ds IH]; intros i next [|offset] f Roots At; try discriminate.
  all: inversion Roots as [|? ? D R]; subst.
  all: cbn [stitch_all]; destruct (stitch d (Some i) next) as [[x es] middle] eqn:E;
      destruct (stitch_all ds (S i) middle) as [fs bound] eqn:F.
  - cbn [nth_error] in At. injection At as ->.
    pose proof (@reserved_stitch_root G cuts f i next D) as H. rewrite E in H.
    destruct H as [e [Member Seq]]. exists e; split; [|exact Seq].
    rewrite Nat.add_0_r. apply in_or_app. now left.
  - pose proof (@IH (S i) middle offset f R At) as H. rewrite F in H.
    destruct H as [e [Member Seq]]. exists e; split; [|exact Seq].
    replace (i+S offset) with (S i+offset) by lia. apply in_or_app. now right.
Qed.

Lemma expanded_entry_sequence G cuts i e :
  nth_error G i = Some e ->
  exists new, nth_error (cut_resource_system G cuts) i = Some new /\
    lhs new = fragment_seq G cuts (expand G cuts e).
Proof.
  intro At. unfold cut_resource_system.
  set (ds := map (expand G cuts) G).
  assert (D : Forall has_root ds).
  { apply Forall_forall; intros d I. unfold ds in I. apply in_map_iff in I as [v [<- _]]. apply has_expand_root. }
  destruct (stitch_all ds 0 (length G)) as [rows last] eqn:E.
  pose proof (@stitch_all_layout ds 0 (length G) D) as H. rewrite E in H. destruct H as [B Layout].
  unfold ds in Layout. rewrite length_map in Layout.

  assert (N1 : seq 0 (length G) ++ seq (length G) (last-length G) = seq 0 last).
  { pose proof (@interval_concat 0 (length G) last (Nat.le_0_l _) B) as T.
    now rewrite !Nat.sub_0_r in T. }
  rewrite N1 in Layout.
  assert (Uniq : NoDup (map fst rows)).
  { apply Permutation_NoDup with (l:=seq 0 last); [now symmetry|apply seq_NoDup]. }
  assert (F : nth_error ds i = Some (expand G cuts e)) by (unfold ds; now rewrite nth_error_map,At).
  pose proof (@stitch_all_root_binding G cuts ds 0 (length G) i _ D F) as Root.
  rewrite E in Root. destruct Root as [new [Entry Seq]]. cbn [Nat.add] in Entry.
  assert (I : i < last).
  { assert (I0 : i < length G) by (apply nth_error_Some; congruence). lia. }
  exists new; split; [|exact Seq].
  rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) I). cbn [Nat.add option_map].
  now rewrite (@get_unique_pair _ rows (Equation [] (CFin ROne) []) i new Uniq Entry).
Qed.

Print Assumptions expanded_entry_sequence.
