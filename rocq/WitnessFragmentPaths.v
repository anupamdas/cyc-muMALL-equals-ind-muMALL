(** Each path from a fragment's root to a hole records its actual
    occurrence links. Numerical node names are supplied separately by
    stitching. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodRealization CutResource WitnessMacroProgress.
Import ListNotations.
Set Implicit Arguments.

Definition fragment_edge r g p (h : sequent) := PEdge 0 0 (port_links (Equation g r []) p (length h)).

Section Paths.
Context (G : system) (cuts : list formula).
Local Notation seq_of := (fragment_seq G cuts).

Inductive fragment_path : fragment -> nat -> list pedge -> Prop :=
| fragment_path_hole i : fragment_path (Hole i) i []
| fragment_path_unary r g d i path : fragment_path d i path ->
    fragment_path (FUnary r g d) i (fragment_edge r g 0 (seq_of d)::path)
| fragment_path_left r g l d i path : fragment_path l i path ->
    fragment_path (FBinary r g l d) i (fragment_edge r g 0 (seq_of l)::path)
| fragment_path_right r g l d i path : fragment_path d i path ->
    fragment_path (FBinary r g l d) i (fragment_edge r g 1 (seq_of d)::path).

Definition prefix_flow outer inner (tracked : nat -> Prop) move :=
  forall i path, fragment_path outer i path ->
  exists pre tail, path = pre++tail /\ fragment_path inner i tail /\
    forall j h, tracked j -> exists ls, witness_path h pre ls j (move j) false.

Lemma flow_identity d P : prefix_flow d d P (fun n => n).
Proof. intros i path R. exists [],path; repeat split; auto. intros; exists []; constructor. Qed.

Lemma flow_compose a b c P Q f g :
  prefix_flow a b P f -> prefix_flow b c Q g -> (forall i, P i -> Q (f i)) ->
  prefix_flow a c P (fun n => g (f n)).
Proof.
  intros A B C i path R. destruct (A _ _ R) as [x [p [-> [I First]]]].
  destruct (B _ _ I) as [y [q [-> [J Last]]]].
  exists (x++y),q. repeat split; auto using app_assoc.
  intros j h E. destruct (First j h E) as [xs X]. destruct (Last (f j) h (C _ E)) as [ys Y].
  exists (xs++ys). exact (@append_witness h _ _ _ _ _ _ _ false false X Y).
Qed.

Lemma flow_unary r g d P f :
  (forall i, P i -> In (i,f i,None) (plinks (fragment_edge r g 0 (seq_of d)))) ->
  prefix_flow (FUnary r g d) d P f.
Proof.
  intros Links i path R. inversion R; subst.
  exists [fragment_edge r g 0 (seq_of d)],path0. repeat split; auto.
  intros j h H. exists [(j,f j,None)]. change (witness_path h [fragment_edge r g 0 (seq_of d)] [(j,f j,None)] j (f j) (false||false)).
  apply witness_cons; [now apply Links|reflexivity|constructor].
Qed.

Lemma flow_link r g d P f :
  (forall i, P i -> f i < length (seq_of d) /\
    cyclic_parent (Equation g r []) 0 (f i) = Some i /\
    occurrence_event (Equation g r []) i = None) ->
  prefix_flow (FUnary r g d) d P f.
Proof. intro E. apply flow_unary. intros i I. apply port_links_spec. now apply E. Qed.

Lemma flow_restrict d p P Q f g :
  prefix_flow d p P f -> (forall n, Q n -> P n /\ f n = g n) ->
  prefix_flow d p Q g.
Proof.
  intros A E i path R. destruct (A i path R) as [p0 [q [-> [H Flow]]]].
  exists p0,q. repeat split; auto. intros n h I. destruct (E n I) as [T <-]. now apply Flow.
Qed.

Lemma flow_rename d d' p p' P f :
  d = d' -> p = p' -> prefix_flow d p P f -> prefix_flow d' p' P f.
Proof. now intros <- <-. Qed.

End Paths.

Lemma witness_links_equal h xs ys ls i j b :
  map plinks xs = map plinks ys ->
  witness_path h xs ls i j b -> witness_path h ys ls i j b.
Proof.
  intros M W. revert ys M. induction W; intros [|f ys] M; cbn [map] in M;
    try discriminate; [constructor|].
  injection M as P Q. apply witness_cons; eauto. now rewrite <- P.
Qed.

Lemma monostep_link h e i j ev b :
  In (i,j,ev) (plinks e) -> observed h ev = Some b ->
  witness_path h [e] [(i,j,ev)] i j b.
Proof.
  intros L H. rewrite <- (orb_false_r b). eapply witness_cons; [exact L|exact H|constructor].
Qed.

Print Assumptions flow_compose.
