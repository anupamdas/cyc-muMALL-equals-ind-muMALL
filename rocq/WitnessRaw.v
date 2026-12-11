(** Selecting and transporting occurrences in the order of the sequent. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Progress ParityMonitor MarkedProfiles MaskSyntax
  MaskingSchedule WitnessProfiles WitnessFull.
Import ListNotations.
Set Implicit Arguments.

Fixpoint pick {A : Type} (xs : list A) (keep : nat -> bool) : list A :=
  match xs with
  | [] => []
  | x::tail =>
      let rest := pick tail (fun j => keep (S j)) in
      if keep 0 then x::rest else rest
  end.

Lemma pick_ext {A} (xs : list A) f g :
  (forall i, i < length xs -> f i = g i) -> pick xs f = pick xs g.
Proof.
  revert f g; induction xs as [|x xs IH]; [reflexivity|].
  intros f g H. cbn [pick].
  rewrite (H 0) by (cbn; lia). rewrite (IH (fun i => f (S i)) (fun i => g (S i))).
  - reflexivity.
  - intros i I; apply H; cbn; lia.
Qed.

Lemma pick_append {A} (xs ys : list A) f :
  pick (xs++ys) f = pick xs f ++ pick ys (fun i => f (length xs+i)).
Proof.
  revert f; induction xs as [|x xs IH]; [reflexivity|].
  intro f; cbn [app pick length]. rewrite IH. now destruct (f 0).
Qed.

Lemma pick_indexed {A} (xs : list A) f (default : A) :
  pick xs f = map (fun i => nth i xs default) (filter f (seq 0 (length xs))).
Proof.
  revert f; induction xs as [|x xs IH]; [reflexivity|].
  intro f; cbn [length seq filter pick].
  rewrite <- seq_shift. rewrite filter_map_swap. rewrite IH.
  destruct (f 0); cbn [map nth]; now rewrite map_map.
Qed.

Lemma has_nat_member k is : has_nat k is = true <-> In k is.
Proof. unfold has_nat. rewrite existsb_exists; setoid_rewrite Nat.eqb_eq. firstorder congruence. Qed.

Lemma subset_filter xs ys : NoDup xs ->
  In ys (subsets xs) -> filter (fun i => has_nat i ys) xs = ys.
Proof.
  intros N; revert ys. induction N as [|x xs NotIn Dup IH]; intros ys S.
  - destruct S as [<-|[]]; reflexivity.
  - cbn [subsets] in S. apply in_app_or in S as [T|T].
    + assert (I : ~ In x ys).
      { intro I. apply NotIn. rewrite <- (IH ys T) in I. now apply filter_In in I. }
      cbn [filter]. destruct (has_nat x ys) eqn:B.
      * apply has_nat_member in B; contradiction.
      * now rewrite IH.
    + apply in_map_iff in T as [zs [<- Z]]. cbn [filter has_nat existsb]. rewrite Nat.eqb_refl. cbn [orb].
      f_equal. transitivity (filter (fun i => has_nat i zs) xs); [|now apply IH].
      apply filter_ext_in; intros i I.
      assert (E : (i =? x) = false) by (apply Nat.eqb_neq; intro J; subst; contradiction).
      now rewrite E.
Qed.

Definition marked_at s i := has_nat i (slots s).
Definition masked_pick B g k := map (mask B) (pick g k).

Lemma selected_pick G s : legal_mark G s ->
  selected G s = pick (source_seq G s) (marked_at s).
Proof.
  intros [_ S]. unfold selected. rewrite (pick_indexed _ _ FZero).
  unfold marked_at. now rewrite subset_filter by (try apply seq_NoDup; exact S).
Qed.

Lemma raw_slots_pick G s B : legal_mark G s ->
  raw_slots G B s = masked_pick B (source_seq G s) (marked_at s).
Proof. intro S; unfold raw_slots,masked_pick; now rewrite selected_pick. Qed.

Definition parent_kept B e k p i :=
  match cyclic_parent e p i with
  | Some j => k j && negb (blocked (keys B) e && (j =? 0))
  | None => false
  end.

Lemma port_lhs G root s p ps g : local_check G root = true -> site s < length G ->
  cyclic_step (label (equation_at G (site s))) (source_seq G s) ps ->
  nth_error ps p = Some g -> In p (ports_at G s) ->
  lhs (equation_at G (follow_port G (Letter (site s) p))) = g.
Proof.
  intros L I S H P. destruct (@ports_premise G root s p L I P) as [qs [Step Q]].
  apply cyclic_premises_spec in S,Step. rewrite S in Step. inversion Step; congruence.
Qed.

Lemma raw_slots_port G root B s p ps g : local_check G root = true -> site s < length G ->
  cyclic_step (label (equation_at G (site s))) (source_seq G s) ps ->
  nth_error ps p = Some g -> In p (ports_at G s) ->
  raw_slots G B (propagate G B s p) =
    masked_pick B g (parent_kept B (equation_at G (site s)) (marked_at s) p).
Proof.
  intros L I S At P. unfold raw_slots,selected; rewrite propagate_filter.
  unfold premise_mark,source_seq,propagate; cbv zeta; cbn [site].
  rewrite (@port_lhs G root s p ps g L I S At P). unfold masked_pick.
  rewrite (pick_indexed g _ FZero). reflexivity.
Qed.

Lemma parent_kept_in B e k p ps g i :
  cyclic_premises (label e) (lhs e) = Some ps -> nth_error ps p = Some g ->
  i < length g -> parent_kept B e k p i =
  match label e with
  | CNu | CFin RMu | CFin RPlusL | CFin RPlusR | CFin RWith =>
      k i && negb (blocked (keys B) e && (i =? 0))
  | CFin RBot => k (S i)
  | CFin RPar => k (pred i)
  | CFin (RTensor z) => k (match i with 0 => 0 | S _ => if p =? 0 then i else z+i end)
  | CFin (REx z) => k (if i =? z then S z else if i =? S z then z else i)
  | CFin (RCut z _) =>
      match i with 0 => false | S j => k (if p =? 0 then j else z+j) end
  | _ => false
  end.
Proof.
  intros Step At I. unfold parent_kept,cyclic_parent.
  rewrite Step,At,(proj2 (Nat.ltb_lt _ _) I).
  destruct e as [s [r|] children]; cbn [label lhs] in *; [destruct r|];
    try reflexivity; try unfold blocked,unfolded; try rewrite andb_true_r; try reflexivity.
  all: destruct i; try reflexivity; now rewrite andb_true_r.
Qed.

Lemma masked_pick_cons B f g sel :
  masked_pick B (f::g) sel =
  if sel 0 then mask B f :: masked_pick B g (fun i => sel (S i))
  else masked_pick B g (fun i => sel (S i)).
Proof. unfold masked_pick; cbn [pick]; now destruct (sel 0). Qed.

Lemma masked_pick_append B g h sel :
  masked_pick B (g++h) sel =
  masked_pick B g sel ++ masked_pick B h (fun i => sel (length g+i)).
Proof. unfold masked_pick. now rewrite pick_append,map_app. Qed.

Lemma masked_pick_ext B g f h :
  (forall i, i < length g -> f i = h i) -> masked_pick B g f = masked_pick B g h.
Proof. intro H; unfold masked_pick. now rewrite (@pick_ext _ g f h). Qed.

Lemma masked_pick_closed B g sel : closed_mask B -> closed_seq g = true ->
  closed_seq (masked_pick B g sel) = true.
Proof.
  intros Bc; revert sel; induction g as [|a g IH]; [reflexivity|].
  intros sel C. apply ProofBuildCorrect.closed_cons in C as [A C].
  rewrite masked_pick_cons. destruct (sel 0); [apply ProofBuildCorrect.closed_cons; split|];
    auto using mask_scope.
Qed.

Lemma blocked_terminal G B e : mask_schedule G [] B -> In e G ->
  forall a, unfolded e = Some a -> exists v, assigned B a = Some v /\ blocked (keys B) e = true.
Proof.
  intros [P _] E a U. rewrite app_nil_r in P.
  assert (I : In a (keys B)).
  { eapply Permutation_in; [symmetry; exact P|]. apply binder_order_spec. eauto. }
  assert (K : forall c, In a (keys c) -> exists v, assigned c a = Some v).
  { intro c; induction c as [|[f v] c IH]; [contradiction|].
    cbn [keys map fst assigned] in *. intros [<-|H]; rewrite ?Kernel.formula_eqb_spec in *.
    - exists v; now rewrite ProofBuildCorrect.formula_eqb_refl.
    - destruct (formula_eqb a f); eauto. }
  destruct (K B I) as [v V]. exists v; split; [exact V|].
  unfold blocked. rewrite U. apply existsb_exists. exists a.
  split; [exact I|apply ProofBuildCorrect.formula_eqb_refl].
Qed.

Lemma key_is_binder G B todo : mask_schedule G todo B ->
  forall a, In a (keys B) -> exists b, a = FMu b \/ a = FNu b.
Proof.
  intros [P _] a I.
  assert (U : In a (binder_order G)) by (eapply Permutation_in; [exact P|apply in_or_app; now left]).
  apply binder_order_spec in U as [e [_ E]].
  apply unfolded_shape in E as [b [g [_ [[-> _]|[-> _]]]]]; eauto.
Qed.

Lemma mask_structural B : (forall a, In a (keys B) -> exists b, a = FMu b \/ a = FNu b) ->
  mask B FBot = FBot /\
  (forall a b, mask B (FPar a b) = FPar (mask B a) (mask B b)) /\
  (forall a b, mask B (FTensor a b) = FTensor (mask B a) (mask B b)) /\
  (forall a b, mask B (FPlus a b) = FPlus (mask B a) (mask B b)) /\
  (forall a b, mask B (FWith a b) = FWith (mask B a) (mask B b)).
Proof.
  intros H; repeat split; intros; cbn [mask]; rewrite assigned_no_key; try reflexivity.
  all: intro I; destruct (H _ I) as [x [E|E]]; discriminate.
Qed.

Definition swap_index k i :=
  if i =? k then S k else if i =? S k then k else i.

Lemma masked_pick_exchange B g h sel a b :
  Permutation (masked_pick B (g++a::b::h) sel)
    (masked_pick B (g++b::a::h) (fun i => sel (swap_index (length g) i))).
Proof.
  rewrite !masked_pick_append. apply Permutation_app.
  - apply Permutation_refl'; apply masked_pick_ext.
    intros i I; unfold swap_index.
    rewrite (proj2 (Nat.eqb_neq i (length g)) ltac:(lia)),
            (proj2 (Nat.eqb_neq i (S (length g))) ltac:(lia)); reflexivity.
  - rewrite !masked_pick_cons. unfold swap_index.
    rewrite !Nat.add_0_r,!Nat.add_1_r,!Nat.eqb_refl.
    rewrite (proj2 (Nat.eqb_neq (S (length g)) (length g)) ltac:(lia)).
    replace (masked_pick B h (fun i => sel
        (if length g + S (S i) =? length g then S (length g)
         else if length g + S (S i) =? S (length g) then length g else length g + S (S i))))
      with (masked_pick B h (fun i => sel (length g + S (S i)))).
    + destruct (sel (length g)), (sel (S (length g))); try reflexivity; apply perm_swap.
    + apply masked_pick_ext. intros i I.
      rewrite (proj2 (Nat.eqb_neq (length g+S (S i)) (length g)) ltac:(lia)),
              (proj2 (Nat.eqb_neq (length g+S (S i)) (S (length g))) ltac:(lia)); reflexivity.
Qed.

Lemma parent_masked_pick B e k p ps g : cyclic_premises (label e) (lhs e) = Some ps ->
  nth_error ps p = Some g ->
  let keep := match label e with
    | CNu | CFin RMu | CFin RPlusL | CFin RPlusR | CFin RWith =>
        fun i => k i && negb (blocked (keys B) e && (i =? 0))
    | CFin RBot => fun i => k (S i)
    | CFin RPar => fun i => k (pred i)
    | CFin (RTensor z) => fun i =>
        k (match i with 0 => 0 | S _ => if p =? 0 then i else z+i end)
    | CFin (REx z) => fun i => k (swap_index z i)
    | CFin (RCut z _) => fun i =>
        match i with 0 => false | S j => k (if p =? 0 then j else z+j) end
    | _ => fun _ => false
    end in
  masked_pick B g (parent_kept B e k p) = masked_pick B g keep.
Proof.
  intros S P; cbv zeta. apply masked_pick_ext. intros i I.
  rewrite (@parent_kept_in B e k p ps g i S P I).
  destruct (label e) as [r|]; [destruct r|]; reflexivity.
Qed.
