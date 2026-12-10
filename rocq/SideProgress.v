(** The executable finite progress test accepts the side-formula family.
    The threshold h can be arbitrarily large when the closed formula A is
    large. The proof tracks occurrence zero through every actual edge. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Progress Edges.
Require SideCycle.
Import ListNotations.
Set Implicit Arguments.

Definition marked (h : nat) : list plink := [(0,0,Some (h,true));(1,1,None)].
Definition plain : list plink := [(0,0,None);(1,1,None)].
Definition edges h := [PEdge 0 1 (marked h); PEdge 1 2 plain; PEdge 1 0 plain].

Lemma graph a : graph_edges (SideCycle.source a) = edges (formula_size (SideCycle.greatest a)).
Proof. reflexivity. Qed.

Lemma edge_zero h e (E : In e (edges h)) :
  exists m, atomic_trace e (Cell h 0 0 m) /\
    (m = false -> psource e = 1 /\ ptarget e <> 1).
Proof.
  destruct E as [<-|[<-|[<-|[]]]].
  - exists true; split; [|discriminate]. exists 0, 0, (Some (h,true)).
    cbn [marked plinks In observed hit dest origin cutoff]. rewrite Nat.leb_refl, Nat.eqb_refl; auto.
  - exists false; split; [|simpl; intuition discriminate]. exists 0,0,None; cbn; auto.
  - exists false; split; [|simpl; intuition discriminate]. exists 0,0,None; cbn; auto.
Qed.

Lemma word_zero h w s (D : denotes (edges h) w s) :
  exists m, raw_trace w (Cell h 0 0 m) /\ (m = false -> first s = 1 /\ last s <> 1).
Proof.
  induction D as [e E|w s e D [b [old Inv]] E join].
  - exact (@edge_zero h e E).
  - destruct (@edge_zero h e E) as [c [step End]].
    exists (b || c); split.
    + exists (Cell h 0 0 b),(Cell h 0 0 c); split; auto. split; auto. now apply joins_spec.
    + intro empty. apply orb_false_iff in empty as [B C].
      destruct (Inv B) as [_ L], (End C) as [I _]. congruence.
Qed.

Theorem progress_test a (H : scoped 0 a = true) :
  progressingb (SideCycle.source a) 0 = true.
Proof.
  unfold progressingb. rewrite SideCycle.source_locally_correct by assumption.
  cbn [andb]. rewrite graph. apply progressb_spec. split; [cbn;lia|].
  split.
  - intros e [<- | [<- | [<- | []]]]; cbn; lia.
  - intros s S Loop _. apply path_words in S as [w D].
    destruct (word_zero D) as [m [T Inv]]. destruct m.
    + exists (Cell (formula_size (SideCycle.greatest a)) 0 0 true); split; [|split; constructor].
      apply (proj2 (summary_occurrences D _ (@raw_mark_cutoff _ _ _ D _ T eq_refl))); exact T.
    + destruct (Inv eq_refl); congruence.
Qed.

Print Assumptions progress_test.
