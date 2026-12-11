(** A finite cover for the comparison worklist. The cover is erased. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles CompileEquations
  WitnessFinite WitnessCharts WitnessTags WitnessCompareGraph.
Import ListNotations.
Set Implicit Arguments.

Fixpoint tuples {X : Type} (xs : list X) n :=
  match n with
  | 0 => [[]]
  | S k => flat_map (fun x => map (cons x) (tuples xs k)) xs
  end.

Lemma tuples_in {X} (xs ys : list X) : incl ys xs -> In ys (tuples xs (length ys)).
Proof.
  induction ys as [|y ys IH]; [intro; now left|]. intros I.
  cbn [length tuples]. apply in_flat_map. exists y; split; [apply I; now left|].
  apply in_map,IH. intros x X0; apply I; now right.
Qed.

Definition smaller_tuples {X} (xs : list X) n :=
  flat_map (tuples xs) (seq 0 (S n)).

Lemma smaller_tuples_in {X} (xs ys : list X) n :
  incl ys xs -> length ys <= n -> In ys (smaller_tuples xs n).
Proof.
  intros I L. apply in_flat_map. exists (length ys); split.
  - apply in_seq; lia.
  - now apply tuples_in.
Qed.

Lemma get_unique_pair {X} (xs : table X) (d : X) k x :
  NoDup (map fst xs) -> In (k,x) xs -> get d xs k = x.
Proof.
  induction xs as [|[i y] xs IH]; [contradiction|]. intros N [E|I].
  - injection E as -> ->. cbn [get]. now rewrite Nat.eqb_refl.
  - inversion N as [|? ? NotIn Rest]; subst. cbn [get].
    assert (B : (k =? i) = false).
    { apply Nat.eqb_neq. intro E; subst. apply NotIn. now apply (in_map fst) in I. }
    rewrite B. now apply IH.
Qed.

Section Cover.
Context {G : system} (C : comparison_setup G).

Definition colour_alphabet := None::map (@Some nat) (pool (max_width G)).
Definition track_indices := flat_map (fun t => map (pair t) (seq 0 (chart_count (positive_chart C t))))
                                    (comparison_origins G (introduced C)).
Definition track_alphabet := list_prod (pool (max_width G)) track_indices.
Definition compare_cover :=
  flat_map (fun k =>
    flat_map (fun owner => map (Tagged k owner) (smaller_tuples track_alphabet (max_width G)))
      (smaller_tuples colour_alphabet (max_width G)))
    (seq 0 (chart_count (negative_chart C))).

Lemma live_colour_alphabet v : partition_correct C v -> incl (colours v) colour_alphabet.
Proof.
  intros V [r|] I; [|now left]. right; apply in_map.
  assert (Own : owns_colour v r).
  { unfold owns_colour,colours_used. apply in_flat_map. exists (Some r); split; [exact I|now left]. }
  exact (live_role_pool (@tracker_correct G C v V r Own)).
Qed.

Lemma live_colour_count v : partition_correct C v -> length (colours v) <= max_width G.
Proof. intro V. rewrite (colours_width V). apply width_at. Qed.

Lemma track_nodup v : partition_correct C v -> NoDup (map fst (tracks v)).
Proof. intro V; rewrite (tracker_keys V). apply NoDup_filter,seq_NoDup. Qed.

Lemma live_track_count v : partition_correct C v -> length (tracks v) <= max_width G.
Proof.
  intro V. pose proof (tracker_keys V) as H.
  pose proof (f_equal (@length nat) H) as D. rewrite length_map in D.
  rewrite D. unfold positive_names. eapply Nat.le_trans; [apply filter_length_le|].
  unfold pool. now rewrite length_seq.
Qed.

Lemma live_track_alphabet v : partition_correct C v -> incl (tracks v) track_alphabet.
Proof.
  intros V [r [t j]] I.
  assert (Name : In r (positive_names G v)).
  { rewrite <- (tracker_keys V). apply (in_map fst) in I. exact I. }
  apply positive_names_spec in Name as [Pool Own].
  pose proof (@tracker_correct G C v V r Own) as W.
  assert (Point : track_at v r = (t,j))
    by (unfold track_at; apply get_unique_pair; [now apply track_nodup|exact I]).
  apply in_prod_iff; split; [exact Pool|].
  apply in_flat_map. exists t; split.
  - pose proof (live_origin W) as O. unfold track_origin in O. now rewrite Point in O.
  - apply in_map,in_seq. pose proof (live_index W) as K.
    unfold chart_valid,right_chart,track_index,track_origin in K. rewrite Point in K; cbn in K; lia.
Qed.

Lemma comparison_cover_valid v : partition_correct C v -> In v compare_cover.
Proof.
  intro V. unfold compare_cover. apply in_flat_map. exists (neg_index v); split.
  - apply in_seq; split; [lia|exact (left_index_ok V)].
  - apply in_flat_map. exists (colours v); split.
    + apply smaller_tuples_in; now apply live_colour_alphabet || now apply live_colour_count.
    + destruct v as [k os ts]; cbn [neg_index colours tracks]; apply in_map.
      apply smaller_tuples_in; [exact (@live_track_alphabet (Tagged k os ts) V)|exact (@live_track_count (Tagged k os ts) V)].
Qed.

Definition comparison_finite (root : nat) (L : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C))) : finite_reach (compare_successors C) (state_entry C).
Proof.
  exists compare_cover. intros v V; apply comparison_cover_valid.
  exact (@reachable_partition G C root L Fresh v V).
Qed.

Definition indexed_comparison root L Fresh :=
  @discover tagged_state tagged_state_dec (compare_successors C) (state_entry C) (@comparison_finite root L Fresh).

End Cover.

Print Assumptions indexed_comparison.
