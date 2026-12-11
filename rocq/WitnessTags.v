(** The finite ownership vector for one masking comparison. The vector
    records actual occurrence positions, including equal formulas. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Compare_dec Lia.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles
  WitnessProfiles WitnessRaw WitnessLocal.
Import ListNotations.
Set Implicit Arguments.

Definition colour_at (owners : list (option nat)) i := nth i owners None.
Definition pool capacity := seq 1 capacity.
Definition colours_used (owners : list (option nat)) :=
  flat_map (fun k => match k with Some r => [r] | None => [] end) owners.

Lemma used_in_slot owners r :
  In r (colours_used owners) <-> exists i, i < length owners /\ colour_at owners i = Some r.
Proof.
  unfold colours_used,colour_at. rewrite in_flat_map.
  split.
  - intros [tag [I R]]. destruct tag as [t|]; [|contradiction].
    destruct R as [<-|[]]. apply In_nth_error in I as [i H].
    exists i; split; [apply nth_error_Some; congruence|now apply nth_error_nth].
  - intros [i [I H]]. exists (Some r); split; [rewrite <- H; now apply nth_In|now left].
Qed.

Lemma used_length owners : length (colours_used owners) <= length owners.
Proof.
  unfold colours_used. induction owners as [|[r|] tail IH]; cbn [flat_map length app]; lia.
Qed.

Definition available capacity owners :=
  find (fun r => negb (has_nat r (colours_used owners))) (pool capacity).

Lemma available_spec capacity owners r :
  available capacity owners = Some r -> In r (pool capacity) /\ ~ In r (colours_used owners).
Proof.
  intro E. unfold available in E. apply find_some in E as [I J]. split; [exact I|].
  apply negb_true_iff in J. intro K. apply has_nat_member in K. congruence.
Qed.

Lemma available_for_birth capacity tail :
  length (None::tail) <= capacity -> exists r, available capacity (None::tail) = Some r.
Proof.
  intro Bound. destruct (available capacity (None::tail)) eqn:A; [eauto|]. exfalso.
  assert (Incl : incl (pool capacity) (colours_used tail)).
  { intros r I. unfold available in A.
    pose proof (@find_none _ _ _ A r I) as T. apply negb_false_iff,has_nat_member in T. exact T. }
  pose proof (@NoDup_incl_length _ _ _ (seq_NoDup capacity 1) Incl) as L.
  unfold pool in L. rewrite length_seq in L. pose proof (used_length tail). cbn [length] in Bound; lia.
Qed.

Definition tag_slots owners f := filter (fun i => f (colour_at owners i)) (seq 0 (length owners)).
Definition marked_slots owners := tag_slots owners (fun x => match x with Some _ => true | None => false end).
Definition owned_slots owners r := tag_slots owners (fun x => match x with
                                                  | Some c => c =? r | None => false end).

Lemma marked_slots_spec owners i :
  In i (marked_slots owners) <-> i < length owners /\ exists r, colour_at owners i = Some r.
Proof.
  unfold marked_slots,tag_slots. rewrite filter_In,in_seq. destruct (colour_at owners i) eqn:E.
  - split; [intros [[_ I] _]; split; [exact I|eauto]|intros [I _]; auto using Nat.le_0_l].
  - split; [intros [_ H]; discriminate|intros [_ [r H]]; discriminate].
Qed.

Lemma owned_slots_spec owners r i :
  In i (owned_slots owners r) <-> i < length owners /\ colour_at owners i = Some r.
Proof.
  unfold owned_slots,tag_slots. rewrite filter_In,in_seq. destruct (colour_at owners i) eqn:E.
  - rewrite Nat.eqb_eq. intuition congruence || lia.
  - split; [intros [_ H]; discriminate|intros [_ H]; discriminate].
Qed.

Lemma owned_partition owners r : owned_slots owners r = partition_slots (colour_at owners) (marked_slots owners) r.
Proof.
  unfold owned_slots,partition_slots,marked_slots,tag_slots.
  induction (seq 0 (length owners)) as [|i is IH]; [reflexivity|].
  cbn [filter]. destruct (colour_at owners i) as [c|] eqn:E; [|exact IH].
  cbn [filter]. now rewrite E,IH.
Qed.

Lemma colour_present owners r : owned_slots owners r <> [] <-> In r (colours_used owners).
Proof.
  rewrite used_in_slot. split.
  - destruct (owned_slots owners r) as [|i xs] eqn:E; [contradiction|].
    intros _. assert (I : In i (owned_slots owners r)) by (rewrite E; now left).
    apply owned_slots_spec in I. eauto.
  - intros [i [I V]] E.
    assert (M : In i (owned_slots owners r)) by now apply owned_slots_spec.
    now rewrite E in M.
Qed.

Definition inherited_colour e p owners (stops : nat -> nat -> bool) i :=
  match cyclic_parent e p i with
  | None => None
  | Some j =>
      match colour_at owners j with
      | None => None
      | Some r => if stops j r then None else Some r
      end
  end.

Definition inherit_vector e p width owners stops :=
  map (inherited_colour e p owners stops) (seq 0 width).

Lemma inherit_vector_length e p width owners stops :
  length (inherit_vector e p width owners stops) = width.
Proof. unfold inherit_vector; now rewrite length_map,length_seq. Qed.

Lemma inherit_vector_reads e p width owners stops i :
  i < width -> colour_at (inherit_vector e p width owners stops) i =
                inherited_colour e p owners stops i.
Proof.
  intro I. unfold colour_at,inherit_vector.
  assert (R : nth_error (map (inherited_colour e p owners stops) (seq 0 width)) i =
              Some (inherited_colour e p owners stops i)).
  { rewrite nth_error_map,nth_error_seq. apply Nat.ltb_lt in I. now rewrite I. }
  exact (nth_error_nth _ _ _ R).
Qed.

Definition add_newborn capacity inherited (new : bool) :=
  if new then
    match inherited with
    | None::tail =>
        match available capacity inherited with
        | Some role => (Some role::tail, Some role)
        | None => (inherited,None)
        end
    | _ => (inherited,None)
    end
  else (inherited,None).

Lemma add_newborn_spec capacity tail : length (None::tail) <= capacity ->
  exists r, add_newborn capacity (None::tail) true = (Some r::tail, Some r) /\
    In r (pool capacity) /\ ~ In r (colours_used tail).
Proof.
  intro B. destruct (@available_for_birth capacity tail B) as [r A].
  exists r; unfold add_newborn. rewrite A. split; [reflexivity|].
  exact (@available_spec capacity (None::tail) r A).
Qed.

Lemma inherited_role e p width owners stops j r :
  j < width -> colour_at (inherit_vector e p width owners stops) j = Some r <->
  j < width /\ exists i, cyclic_parent e p j = Some i /\
                colour_at owners i = Some r /\ stops i r = false.
Proof.
  intro J. rewrite inherit_vector_reads by exact J. unfold inherited_colour. split.
  - destruct (cyclic_parent e p j) as [i|] eqn:I; [|discriminate].
    destruct (colour_at owners i) as [q|] eqn:Q; [|discriminate].
    destruct (stops i q) eqn:T; [discriminate|]. injection 1 as <-. eauto 8.
  - intros [_ [i [I [O S]]]]. now rewrite I,O,S.
Qed.

Lemma inherited_transport G B s p owners stops :
  slots s = marked_slots owners ->
  (forall j r, colour_at owners j = Some r ->
      stops j r = (blocked (keys B) (equation_at G (site s)) && (j =? 0))) ->
  slots (propagate G B s p) =
    marked_slots (inherit_vector (equation_at G (site s)) p
      (length (lhs (equation_at G (follow_port G (Letter (site s) p))))) owners stops).
Proof.
  intros S Stop. rewrite propagate_filter. unfold premise_mark,marked_slots,tag_slots; cbv zeta.
  rewrite inherit_vector_length.
  apply filter_ext_in. intros j J; apply in_seq in J as [_ J].
  rewrite inherit_vector_reads by exact J. unfold inherited_colour.
  destruct (cyclic_parent (equation_at G (site s)) p j) as [i|] eqn:E; [|reflexivity].
  rewrite S. destruct (colour_at owners i) as [r|] eqn:C.
  - assert (I : i < length owners).
    { unfold colour_at in C. destruct (lt_dec i (length owners)); [exact l|].
      rewrite nth_overflow in C by lia; discriminate. }
    assert (M : has_nat i (marked_slots owners) = true).
    { apply has_nat_member,marked_slots_spec; eauto. }
    rewrite M,(Stop i r C). destruct (blocked (keys B) (equation_at G (site s)) && (i =? 0)); reflexivity.
  - assert (M : has_nat i (marked_slots owners) = false).
    { apply not_true_iff_false. rewrite has_nat_member,marked_slots_spec.
      intros [_ [r R]]; congruence. }
    now rewrite M.
Qed.

Print Assumptions available_for_birth.
Print Assumptions inherited_transport.

Lemma inherited_owned G B s p owners stops r :
  slots s = owned_slots owners r ->
  (forall j, colour_at owners j = Some r ->
     stops j r = (blocked (keys B) (equation_at G (site s)) && (j =? 0))) ->
  slots (propagate G B s p) =
    owned_slots (inherit_vector (equation_at G (site s)) p
      (length (lhs (equation_at G (follow_port G (Letter (site s) p))))) owners stops) r.
Proof.
  intros S Stop. rewrite propagate_filter. unfold premise_mark,owned_slots.
  unfold tag_slots; cbv zeta. rewrite inherit_vector_length.
  apply filter_ext_in. intros j J; apply in_seq in J as [_ J].
  rewrite inherit_vector_reads by exact J. unfold inherited_colour.
  destruct (cyclic_parent (equation_at G (site s)) p j) as [i|] eqn:E; [|reflexivity].
  rewrite S. destruct (colour_at owners i) as [q|] eqn:C.
  - assert (I : i < length owners).
    { unfold colour_at in C. destruct (lt_dec i (length owners)); [exact l|].
      rewrite nth_overflow in C by lia; discriminate. }
    destruct (Nat.eq_dec q r) as [<-|Diff].
    + assert (M : has_nat i (owned_slots owners q) = true) by (apply has_nat_member,owned_slots_spec; auto).
      rewrite M,(Stop i C). destruct (blocked (keys B) (equation_at G (site s)) && (i =? 0));
        cbn; now rewrite ?Nat.eqb_refl.
    + assert (M : has_nat i (owned_slots owners r) = false).
      { apply not_true_iff_false. rewrite has_nat_member,owned_slots_spec. intros [_ Q]; congruence. }
      rewrite M. apply Nat.eqb_neq in Diff. now destruct (stops i q); rewrite ?Diff.
  - assert (M : has_nat i (owned_slots owners r) = false).
    { apply not_true_iff_false. rewrite has_nat_member,owned_slots_spec. intros [_ Q]; congruence. }
    now rewrite M.
Qed.

Lemma newborn_owned tail r : ~ In r (colours_used tail) ->
  owned_slots (Some r::tail) r = [0].
Proof.
  intro N. unfold owned_slots,tag_slots. cbn [length seq filter colour_at nth].
  rewrite Nat.eqb_refl. f_equal.
  transitivity (filter (fun _ : nat => false) (seq 1 (length tail))); [|apply filter_false].
  apply filter_ext_in. intros i I. apply in_seq in I as [K L].
  destruct i as [|i]; [lia|]. cbn [colour_at nth].
  destruct (nth i tail None) as [q|] eqn:Q; [|reflexivity].
  apply Nat.eqb_neq. intros <-; apply N,used_in_slot. exists i; split; [lia|exact Q].
Qed.

Lemma newborn_preserves tail r q : r <> q ->
  owned_slots (Some r::tail) q = owned_slots (None::tail) q.
Proof.
  intro Ne. unfold owned_slots,tag_slots. cbn [length seq filter colour_at nth].
  rewrite (proj2 (Nat.eqb_neq r q) Ne).
  apply filter_ext_in. intros [|j] J; [apply in_seq in J; lia|reflexivity].
Qed.
