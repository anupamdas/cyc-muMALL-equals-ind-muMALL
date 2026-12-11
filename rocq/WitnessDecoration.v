(** Transport the positive partition and introduce at most one fresh
    colour on a step. Old and new markings use the same slot indices. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress FiniteFold ParityMonitor MarkedProfiles
  MaskSyntax MaskingSchedule ProofBuildCorrect WitnessRaw WitnessProfiles WitnessFull WitnessTags.
Import ListNotations.
Set Implicit Arguments.

Definition node_of G s := equation_at G (site s).
Definition next_site G s p := follow_port G (Letter (site s) p).
Definition next_width G s p := length (lhs (equation_at G (next_site G s p))).

Definition old_stop G B s j (_ : nat) := blocked (keys B) (node_of G s) && (j =? 0).
Definition new_stop G B a P s (old : nat -> bool) j r :=
  blocked (keys (if old r then B else (a,P)::B)) (node_of G s) && (j =? 0).

Definition crosses_here G a s owners (old : nat -> bool) :=
  match unfolded (node_of G s), colour_at owners 0 with
  | Some f, Some r => formula_eqb a f && negb (old r)
  | _,_ => false
  end.

Definition old_vector G B s p owners :=
  inherit_vector (node_of G s) p (next_width G s p) owners (old_stop G B s).
Definition new_vector G B a P s p owners old :=
  inherit_vector (node_of G s) p (next_width G s p) owners (new_stop G B a P s old).
Definition advance_colours G B a P s p owners old :=
  add_newborn (max_width G) (new_vector G B a P s p owners old) (crosses_here G a s owners old).

Lemma same_colours xs ys : length xs = length ys ->
  (forall j, j < length xs -> colour_at xs j = colour_at ys j) -> xs = ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] L All; cbn [length] in L; try discriminate.
  - reflexivity.
  - assert (H : x = y) by (exact (All 0 ltac:(cbn [length]; lia))).
    subst y. f_equal. apply IH; [lia|]. intros j J. exact (All (S j) ltac:(cbn [length]; lia)).
Qed.

Lemma unfolded_at_port G root s a p : local_check G root = true -> site s < length G ->
  In p (ports_at G s) -> unfolded (node_of G s) = Some a ->
  p = 0 /\ 0 < next_width G s p /\
  forall j, j < next_width G s p -> cyclic_parent (node_of G s) p j = Some j.
Proof.
  intros L Site Port U. destruct (@ports_premise G root s p L Site Port) as [ps [Step Next]].
  pose proof (@unfolded_shape (node_of G s) a U) as (b&g&Seq&Shape).
  assert (Prem : ps = [inst b a::g]).
  { apply cyclic_premises_spec in Step. unfold source_seq in Step. fold (node_of G s) in Step.
    destruct Shape as [[Eq Tag]|[Eq Tag]];
      rewrite Tag,Seq,Eq in Step; rewrite Eq; now inversion Step. }
  subst ps. destruct p as [|p]; [|destruct p; discriminate].
  injection Next as Child.
  assert (Size : next_width G s 0 = S (length g)) by (unfold next_width,next_site; now rewrite <- Child).
  split; [reflexivity|]. split; [lia|]. intros j J.
  change (cyclic_step (label (node_of G s)) (lhs (node_of G s)) [inst b a::g]) in Step.
  unfold cyclic_parent. fold (node_of G s); rewrite (proj2 (cyclic_premises_spec _ _ _) Step).
  cbn [nth_error length]. rewrite (proj2 (Nat.ltb_lt j (S (length g))) ltac:(lia)).
  destruct Shape as [[_ ->]|[_ ->]]; reflexivity.
Qed.

Lemma blocked_extend G B a P s :
  blocked (keys ((a,P)::B)) (node_of G s) =
  match unfolded (node_of G s) with
  | Some f => formula_eqb a f || blocked (keys B) (node_of G s)
  | None => false
  end.
Proof.
  unfold blocked. destruct (unfolded (node_of G s)) as [f|]; [|reflexivity].
  cbn [keys map fst existsb]. destruct (formula_eqb f a) eqn:L, (formula_eqb a f) eqn:R;
    try reflexivity; apply formula_eqb_spec in L || apply formula_eqb_spec in R; subst;
    now rewrite formula_eqb_refl in *.
Qed.

Lemma crosses_characterize G a s owners old :
  crosses_here G a s owners old = true <->
  unfolded (node_of G s) = Some a /\
  exists r, colour_at owners 0 = Some r /\ old r = false.
Proof.
  unfold crosses_here. destruct (unfolded (node_of G s)) as [f|];
    destruct (colour_at owners 0) as [r|]; try (intuition discriminate).
  rewrite andb_true_iff,negb_true_iff,formula_eqb_spec. split.
  - intros [<- F]. split; [reflexivity|eauto].
  - intros [[= <-] [q [[= <-] F]]]; auto.
  - split; [discriminate|intros [_ [r [D _]]]; discriminate].
Qed.

Lemma crossing_old_unblocked G B a s :
  ~ In a (keys B) -> unfolded (node_of G s) = Some a ->
  blocked (keys B) (node_of G s) = false.
Proof.
  intros Fresh U. unfold blocked; rewrite U. apply not_true_iff_false. intro H.
  apply existsb_exists in H as [b [InB E]]. apply Fresh. now apply formula_eqb_spec in E as <-.
Qed.

Lemma inherited_same_without_cross G root B a P s p owners old :
  local_check G root = true -> site s < length G -> In p (ports_at G s) ->
  crosses_here G a s owners old = false ->
  new_vector G B a P s p owners old = old_vector G B s p owners.
Proof.
  intros Local Site Port NoCross; apply same_colours.
  - unfold new_vector,old_vector; now rewrite !inherit_vector_length.
  - intros j J. unfold new_vector in J; rewrite inherit_vector_length in J.
    unfold new_vector,old_vector. rewrite !inherit_vector_reads by exact J. unfold inherited_colour.
    destruct (cyclic_parent (node_of G s) p j) as [i|] eqn:Parent; [|reflexivity].
    destruct (colour_at owners i) as [r|] eqn:Own; [|reflexivity].
    unfold old_stop,new_stop. destruct (old r) eqn:R; [reflexivity|].
    rewrite blocked_extend. destruct (unfolded (node_of G s)) as [f|] eqn:U; [|now unfold blocked; rewrite U].
    destruct (formula_eqb a f) eqn:Eq; [|reflexivity].
    destruct i as [|i]; [|now rewrite !andb_false_r].
    unfold crosses_here in NoCross. now rewrite U,Own,Eq,R in NoCross.
Qed.

Lemma crossing_vectors G root B a P s p owners old :
  local_check G root = true -> site s < length G -> In p (ports_at G s) ->
  ~ In a (keys B) -> crosses_here G a s owners old = true ->
  exists r tail,
    old_vector G B s p owners = Some r::tail /\
    new_vector G B a P s p owners old = None::tail.
Proof.
  intros L I Port Fresh Cross.
  apply crosses_characterize in Cross as [U [r [Own R]]].
  destruct (@unfolded_at_port G root s a p L I Port U) as [Zero [Pos Parents]]. subst p.
  pose proof (@crossing_old_unblocked G B a s Fresh U) as Block.
  assert (OldHead : colour_at (old_vector G B s 0 owners) 0 = Some r).
  { unfold old_vector. rewrite inherit_vector_reads by exact Pos.
    unfold inherited_colour,old_stop. rewrite Parents,Own,Block by exact Pos. reflexivity. }
  assert (NewHead : colour_at (new_vector G B a P s 0 owners old) 0 = None).
  { unfold new_vector. rewrite inherit_vector_reads by exact Pos.
    unfold inherited_colour,new_stop. rewrite Parents,Own,R,blocked_extend,U,formula_eqb_refl by exact Pos.
    reflexivity. }
  assert (OldLen : length (old_vector G B s 0 owners) = next_width G s 0) by
    (unfold old_vector; apply inherit_vector_length).
  assert (NewLen : length (new_vector G B a P s 0 owners old) = next_width G s 0) by
    (unfold new_vector; apply inherit_vector_length).
  assert (Tail : forall j, S j < next_width G s 0 ->
    colour_at (new_vector G B a P s 0 owners old) (S j) =
    colour_at (old_vector G B s 0 owners) (S j)).
  { intros j J. unfold new_vector, old_vector. rewrite !inherit_vector_reads by exact J.
    unfold inherited_colour. rewrite Parents by exact J.
    destruct (colour_at owners (S j)); [|reflexivity].
    unfold old_stop,new_stop. cbn [Nat.eqb]. now rewrite !andb_false_r. }
  destruct (old_vector G B s 0 owners) as [|v tail]; [discriminate|].
  destruct (new_vector G B a P s 0 owners old) as [|w tail']; [cbn [length] in NewLen; lia|].
  cbn [colour_at nth] in OldHead,NewHead. subst v w.
  exists r,tail. split; [reflexivity|]. f_equal. apply same_colours.
  - cbn [length] in *; lia.
  - intros j J. apply Tail. cbn [length] in NewLen; lia.
Qed.

Lemma site_role_capacity G B a P s p owners old :
  length (new_vector G B a P s p owners old) <= max_width G.
Proof. unfold new_vector; rewrite inherit_vector_length; apply width_at. Qed.

Theorem advance_colours_spec G root B a P s p owners old :
  local_check G root = true -> site s < length G -> In p (ports_at G s) ->
  ~ In a (keys B) ->
  match snd (advance_colours G B a P s p owners old) with
  | None => crosses_here G a s owners old = false /\
      fst (advance_colours G B a P s p owners old) = old_vector G B s p owners /\
      new_vector G B a P s p owners old = old_vector G B s p owners
  | Some r => crosses_here G a s owners old = true /\
      In r (pool (max_width G)) /\
      exists c tail,
        fst (advance_colours G B a P s p owners old) = Some r::tail /\
        new_vector G B a P s p owners old = None::tail /\
        old_vector G B s p owners = Some c::tail /\
        ~ In r (colours_used tail)
  end.
Proof.
  intros L I Port Fresh. unfold advance_colours.
  destruct (crosses_here G a s owners old) eqn:Cross.
  - destruct (@crossing_vectors G root B a P s p owners old L I Port Fresh Cross) as (c&tail&Old&New).
    pose proof (site_role_capacity G B a P s p owners old) as Size.
    rewrite New in Size. destruct (@add_newborn_spec (max_width G) tail Size) as (r&R&Pool&Unused).
    rewrite New,R. cbn [fst snd]. repeat split; eauto 8.
  - cbn [add_newborn fst snd]. pose proof (@inherited_same_without_cross G root B a P s p owners old L I Port Cross).
    auto.
Qed.

Lemma marked_new_head r c tail :
  marked_slots (Some r::tail) = marked_slots (Some c::tail).
Proof.
  unfold marked_slots,tag_slots. cbn [length seq filter colour_at nth].
  f_equal. apply filter_ext_in. intros [|j] J; [apply in_seq in J; lia|reflexivity].
Qed.

Theorem advance_marks_exact G root B a P s p owners old :
  local_check G root = true -> site s < length G -> In p (ports_at G s) ->
  ~ In a (keys B) -> slots s = marked_slots owners ->
  marked_slots (fst (advance_colours G B a P s p owners old)) = slots (propagate G B s p).
Proof.
  intros L I Port Fresh Slots.
  pose proof (@advance_colours_spec G root B a P s p owners old L I Port Fresh) as Spec.
  pose proof (@inherited_transport G B s p owners (old_stop G B s) Slots (fun _ _ _ => eq_refl)) as Old.
  change (slots (propagate G B s p) = marked_slots (old_vector G B s p owners)) in Old.
  destruct (snd (advance_colours G B a P s p owners old)) eqn:S.
  - destruct Spec as [Cross [Pool (c&tail&V&New&E&Unused)]].
    rewrite Old,V,E. apply marked_new_head.
  - destruct Spec as [Cross [V New]]. now rewrite Old,V.
Qed.

Print Assumptions advance_colours_spec.
Print Assumptions advance_marks_exact.
