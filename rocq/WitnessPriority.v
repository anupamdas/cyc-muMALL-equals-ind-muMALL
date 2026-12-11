(** Refine ties by vertex while preserving parity of the least recurrent
    priority. A winning row is then the first live row of its role. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import PersistenceCompiler.
Import ListNotations.
Set Implicit Arguments.

Definition refine_rank width rank v := rank * (2*width+1) + 2*v.

Lemma refine_rank_even width rank v : Nat.even (refine_rank width rank v) = Nat.even rank.
Proof.
  unfold refine_rank. rewrite Nat.even_add,!(Nat.even_mul 2),Nat.even_mul.
  rewrite (Nat.even_add (2*width) 1),(Nat.even_mul 2 width). cbn [Nat.even].
  destruct (Nat.even width), (Nat.even rank), (Nat.even v); reflexivity.
Qed.

Lemma rank_refine_lt width r s v w : v < width -> r < s ->
  refine_rank width r v < refine_rank width s w.
Proof.
  intros V R. unfold refine_rank.
  assert (E : (S r)*(2*width+1) <= s*(2*width+1)) by (apply Nat.mul_le_mono_r; lia).
  cbn [Nat.mul] in E. lia.
Qed.

Lemma rank_refine_injective width r s v w : v < width -> w < width ->
  refine_rank width r v = refine_rank width s w -> r = s /\ v = w.
Proof.
  intros V W E. destruct (Nat.lt_trichotomy r s) as [R|[->|R]].
  - pose proof (@rank_refine_lt width r s v w V R); lia.
  - unfold refine_rank in E; lia.
  - pose proof (@rank_refine_lt width s r w v W R); lia.
Qed.

Definition refined_arena width a :=
  Arena (ports a) (roles a) (present a) (continues a)
      (fun v r => refine_rank width (priority a v r) v).

Definition min_at (f : nat -> nat) xs (Nonempty : xs <> []) :
    {x | In x xs /\ forall y, In y xs -> f x <= f y}.
Proof.
  induction xs as [|x xs IH]; [contradiction|].
  destruct xs as [|y ys].
  { exists x. split; [now left|]. intros z [<-|[]]; apply Nat.le_refl. }
  destruct (IH ltac:(discriminate)) as [z [Z Min]].
  destruct (f x <=? f z) eqn:B.
  - exists x; split; [now left|]. apply Nat.leb_le in B.
    intros i [<-|I]; [apply Nat.le_refl|]. apply Nat.le_trans with (f z); auto.
  - exists z; split; [now right|]. apply Nat.leb_gt in B.
    intros i [<-|I]; [lia|now apply Min].
Defined.

Theorem refined_walk_roles_on_ports width a :
  (forall e, In e (ports a) -> source e < width) ->
  (forall e r, In e (ports a) -> continues a r e = true -> present a (source e) r = true) ->
  closed_walk_roles a -> closed_walk_roles (refined_arena width a).
Proof.
  intros Width Present Proof v w Path Nonempty. cbn [refined_arena ports] in Path.
  destruct (Proof v w Path Nonempty) as (z&r&(first&First&Z)&R&P&Even&Cont&Min).
  assert (Ports : forall e, In e w -> In e (ports a)).
  { intros e I. clear -Path I. induction Path; [contradiction|].
    destruct I as [<-|I0]; auto. }
  assert (Bounds : forall e, In e w -> source e < width) by (intros e H; now apply Width,Ports).
  assert (NotNil : map source w <> []) by (destruct w; [contradiction|discriminate]).
  destruct (@min_at (fun x => refine_rank width (priority a x r) x) (map source w) NotNil)
      as [m [M Small]].
  apply in_map_iff in M as [e [<- E]].
  assert (OldMin : priority a (source e) r = priority a z r).
  { pose proof (Min e E) as L. apply Nat.le_antisymm; [|exact L].
    apply Nat.nlt_ge. intro Bigger.
    pose proof (@rank_refine_lt width (priority a z r) (priority a (source e) r) z (source e)
                 ltac:(rewrite <- Z; now apply Bounds) Bigger) as Contra.
    assert (I : In z (map source w)) by (rewrite <- Z; now apply in_map).
    specialize (Small z I). lia. }
  exists (source e),r. repeat split; auto.
  - exists e; auto.
  - eapply Present; [now apply Ports|now apply Cont].
  - cbn [refined_arena priority]. now rewrite refine_rank_even,OldMin.
  - intros p I; apply Small,in_map,I.
Qed.

Theorem refined_walk_roles width a :
  (forall e, In e (ports a) -> source e < width) ->
  (forall e r, continues a r e = true -> present a (source e) r = true) ->
  closed_walk_roles a -> closed_walk_roles (refined_arena width a).
Proof.
  intros Width Present Walk. apply refined_walk_roles_on_ports; auto.
Qed.

Print Assumptions refined_walk_roles.
Print Assumptions refined_walk_roles_on_ports.
