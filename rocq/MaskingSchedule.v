(** Invariants of the increasing-size schedule in [upper_bound]. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Compare_dec Lia Sorting.Permutation Sorting.Sorted.
Require Import Kernel Equations Edges ParityMonitor MarkedProfiles ProofBuildCorrect MaskSyntax.
Import ListNotations.
Set Implicit Arguments.

Definition size_le a b := formula_size a <= formula_size b.

Lemma insert_binder_permutation a xs : Permutation (a::xs) (insert_binder a xs).
Proof.
  induction xs as [|b xs IH]; [reflexivity|]. cbn [insert_binder].
  destruct (formula_size a <=? formula_size b); [reflexivity|].
  transitivity (b::a::xs); [apply perm_swap|now constructor].
Qed.

Lemma insert_binder_sorted a xs : StronglySorted size_le xs ->
  StronglySorted size_le (insert_binder a xs).
Proof.
  induction 1 as [|b xs S IH B]; cbn [insert_binder]; [repeat constructor|].
  destruct (formula_size a <=? formula_size b) eqn:E.
  - apply Nat.leb_le in E. constructor; [now constructor|]. constructor; [exact E|].
    apply Forall_forall. intros c I. apply Forall_forall with (x:=c) in B; [|exact I].
    unfold size_le in *; lia.
  - apply Nat.leb_gt in E. constructor; [exact IH|].
    eapply Permutation_Forall; [apply insert_binder_permutation|].
    constructor; [unfold size_le; lia|exact B].
Qed.

Lemma sort_binders_permutation xs : Permutation xs (fold_right insert_binder [] xs).
Proof.
  induction xs as [|a xs IH].
  - reflexivity.
  - transitivity (a::fold_right insert_binder [] xs); [now constructor|apply insert_binder_permutation].
Qed.

Lemma binder_order_permutation G :
  Permutation (nodup formula_dec (flat_map (fun e =>
    match unfolded e with Some a => [a] | None => [] end) G)) (binder_order G).
Proof. apply sort_binders_permutation. Qed.

Lemma sort_binders_sorted xs : StronglySorted size_le (fold_right insert_binder [] xs).
Proof.
  induction xs; [constructor|now apply insert_binder_sorted].
Qed.

Lemma binder_order_sorted G : StronglySorted size_le (binder_order G).
Proof. apply sort_binders_sorted. Qed.

Lemma binder_order_unique G : NoDup (binder_order G).
Proof. eapply Permutation_NoDup; [apply binder_order_permutation|apply NoDup_nodup]. Qed.

Lemma binder_order_spec G a : In a (binder_order G) <->
  exists e, In e G /\ unfolded e = Some a.
Proof.
  split.
  - intro I. eapply Permutation_in in I; [|symmetry; apply binder_order_permutation].
    apply nodup_In,in_flat_map in I as [e [I J]]. exists e; split; [exact I|].
    destruct (unfolded e) as [b|] eqn:E; [|contradiction].
    destruct J as [<-|[]]; reflexivity.
  - intros [e [I E]]. eapply Permutation_in; [apply binder_order_permutation|].
    apply nodup_In,in_flat_map. exists e; split; [exact I|]. now rewrite E; left.
Qed.

Lemma unfolded_shape e a : unfolded e = Some a ->
  exists b g, lhs e = a::g /\
    ((a = FMu b /\ label e = CFin RMu) \/ (a = FNu b /\ label e = CNu)).
Proof.
  destruct e as [[|f g] [r|] ps]; cbn [unfolded lhs label]; try discriminate;
    try (destruct r; try discriminate).
  all: destruct f; try discriminate; intros [= <-];
    do 2 eexists; split; [reflexivity|first [solve [left; split; reflexivity]|right; split; reflexivity]].
Qed.

Lemma binder_order_closed G root a : local_check G root = true ->
  In a (binder_order G) -> scoped 0 a = true.
Proof.
  intros L I; apply local_check_spec in L as [_ L].
  apply binder_order_spec in I as [e [I U]].
  apply unfolded_shape in U as [b [g [E _]]].
  pose proof (proj1 (L e I)) as C; rewrite E in C. now apply closed_cons in C as [C _].
Qed.

Lemma selected_closed G root s : local_check G root = true ->
  closed_seq (selected G s) = true.
Proof.
  intro L; apply local_check_spec in L as [_ L].
  unfold selected; apply closed_forall. intros f I.
  apply in_map_iff in I as [i [<- I]].
  destruct (lt_dec i (length (source_seq G s))) as [S|S].
  - apply closed_forall with (g:=source_seq G s); [|now apply nth_In].
    unfold source_seq,equation_at. destruct (lt_dec (site s) (length G)) as [J|J].
    + apply L,nth_In,J.
    + rewrite nth_overflow by lia. reflexivity.
  - rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma body_sites_selected G root a b i : local_check G root = true ->
  (a = FMu b \/ a = FNu b) -> In i (body_sites G a) ->
  selected G (one_slot i) = [inst b a].
Proof.
  intros L A I; apply local_check_spec in L as [_ L].
  unfold body_sites,uniq_nat in I. apply nodup_In,in_flat_map in I as [e [E I]].
  destruct (unfolded e) as [f|] eqn:U; [|contradiction].
  destruct (formula_eqb a f) eqn:B; [|contradiction]. apply formula_eqb_spec in B as <-.
  destruct (@unfolded_shape e a U) as [b' [g [H K]]].
  assert (P : cyclic_premises (label e) (lhs e) = Some [inst b a::g]).
  { rewrite H. destruct K as [[F R]|[F R]]; rewrite R,F.
    all: destruct A as [A|A]; rewrite F in A; inversion A; reflexivity. }
  destruct (L e E) as [_ [ps [S Rs]]]. apply cyclic_premises_spec in S.
  rewrite P in S. inversion S; subst ps.
  inversion Rs as [|j g' js gs J Js].
  match goal with E : _::_ = children e |- _ => rewrite <- E in I end.
  cbn in I. destruct I as [<-|[]].
  destruct J as [q [Q R]].
  unfold selected,one_slot,source_seq,equation_at; cbn [slots site map].
  now rewrite (nth_error_nth G j _ Q),R.
Qed.

Definition mask_schedule G todo B :=
  Permutation (keys B ++ todo) (binder_order G) /\
  StronglySorted size_le todo /\
  (forall a b, In a todo -> In b (keys B) -> size_le b a).

Lemma initial_schedule G : mask_schedule G (binder_order G) [].
Proof. split; [reflexivity|]. split; [apply binder_order_sorted|intros a b _ []]. Qed.

Lemma schedule_lookup G a rest B : mask_schedule G (a::rest) B ->
  In a (binder_order G) /\ ~ In a (keys B) /\
  (forall b, In b (keys B) -> In b (binder_order G) /\ size_le b a).
Proof.
  intros [P [S Size]].
  assert (A : In a (binder_order G)).
  { eapply Permutation_in; [exact P|]. apply in_or_app; right; now left. }
  assert (N : NoDup (a::keys B ++ rest)).
  { eapply Permutation_NoDup; [|apply binder_order_unique].
    symmetry. transitivity (keys B ++ a::rest); [apply Permutation_middle|exact P]. }
  split; [exact A|split].
  - inversion N as [|? ? F _]; subst. intro I. apply F,in_or_app; now left.
  - intros b I. split; [eapply Permutation_in; [exact P|apply in_or_app; now left]|].
    apply Size; [now left|exact I].
Qed.

Lemma next_schedule G a rest B p : mask_schedule G (a::rest) B ->
  mask_schedule G rest ((a,p)::B).
Proof.
  intros [P [S Limit]]. inversion S as [|? ? T Size]; subst. split.
  - cbn [keys map fst app]. transitivity (keys B ++ a::rest); [apply Permutation_middle|exact P].
  - split; [exact T|]. intros b c I [<-|J].
    + now apply Forall_forall with (x:=b) in Size.
    + apply Limit; [now right|exact J].
Qed.
