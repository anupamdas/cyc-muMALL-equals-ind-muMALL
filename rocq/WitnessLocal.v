(** Sequent assembly at a comparison port, indexed by occurrence slots. *)
From Coq Require Import List Bool Arith.PeanoNat Sorting.Permutation.
Require Import Kernel ProofBuild ProofBuildCorrect WitnessEquations WitnessCoinduction WitnessPorts.
Import ListNotations.
Set Implicit Arguments.

Definition pack_derivation fs g (P : Derivation (fs++g)) : Derivation (par_list fs::g) :=
  exist _ (pack fs (proj1_sig P)) (@pack_correct fs g (proj1_sig P) (proj2_sig P)).

Definition identity_slots fs (C : closed_seq fs = true) : Derivation (dual (par_list fs)::fs) :=
  exist _ (par_identity fs) (@par_identity_correct fs C).

Definition identity_derivation a (C : scoped 0 a = true) : Derivation [dual a;a] :=
  exist _ (identity_on a) (certifies_as_perm (identity_correct a C)).

Definition partition_slots (owner : nat -> option nat) slots r :=
  filter (fun i => match owner i with Some k => k =? r | None => false end) slots.

Lemma partition_slots_spec owner slots r i :
  In i (partition_slots owner slots r) <-> In i slots /\ owner i = Some r.
Proof.
  unfold partition_slots. rewrite filter_In.
  destruct (owner i) as [k|]; [rewrite Nat.eqb_eq|]; intuition congruence.
Qed.

Lemma append_disjoint_nodup {X} (xs ys : list X) : NoDup xs -> NoDup ys ->
  (forall x, In x xs -> ~ In x ys) -> NoDup (xs++ys).
Proof.
  intro N; induction N as [|x xs N D IH]; cbn [app]; intros Y Disjoint; [exact Y|].
  constructor.
  - intro I; apply in_app_or in I as [I|I]; [contradiction|exact (Disjoint x (or_introl eq_refl) I)].
  - apply IH; [exact Y|intros j J; exact (Disjoint j (or_intror J))].
Qed.

Lemma partition_slots_perm owner slots roles :
  NoDup roles -> NoDup slots ->
  (forall i, In i slots -> exists r, In r roles /\ owner i = Some r) ->
  Permutation slots (flat_map (partition_slots owner slots) roles).
Proof.
  intros R S Cover. apply NoDup_Permutation; [exact S| |].
  - clear Cover. induction R as [|r roles N D IH]; [constructor|]. cbn [flat_map].
    apply append_disjoint_nodup; [apply NoDup_filter,S|exact IH|].
    intros i I J. apply partition_slots_spec in I as [_ Own].
    apply in_flat_map in J as [q [Q J]]. apply partition_slots_spec in J as [_ W].
    assert (q = r) by congruence; subst; contradiction.
  - intros i. rewrite in_flat_map. split.
    + intro I. destruct (Cover i I) as [r [R0 O]]. exists r; split; [exact R0|now apply partition_slots_spec].
    + intros [r [_ I]]. now apply partition_slots_spec in I as [I _].
Qed.

Definition rewrite_partition (groups : list nat) (slots : nat -> list nat)
    (f : nat -> formula) (h : nat -> nat -> formula) g
    (P : forall r i, In r groups -> In i (slots r) -> Arrow (f i) (h r i)) :
  Derivation (flat_map (fun r => map f (slots r)) groups++g) ->
  Derivation (flat_map (fun r => map (h r) (slots r)) groups++g).
Proof.
  revert g P. induction groups as [|r groups IH]; [auto|].
  intros g P D. cbn [flat_map] in *.
  apply exchange_derivation with (g := flat_map (fun r => map (h r) (slots r)) groups ++
                                      (map (h r) (slots r)++g)).
  { rewrite !app_assoc. apply Permutation_app_tail,Permutation_app_comm. }
  apply IH; [intros j i J I; apply P; [now right|exact I]|].
  apply exchange_derivation with (g:=map (h r) (slots r)++
                                    (flat_map (fun j => map f (slots j)) groups++g)).
  { rewrite !app_assoc. apply Permutation_app_tail,Permutation_app_comm. }
  apply rewrite_derivations with (f:=f).
  - intros i I. apply P; [now left|exact I].
  - rewrite app_assoc. exact D.
Defined.

Definition pack_groups (groups : list sequent) g :
  Derivation (concat groups++g) -> Derivation (map par_list groups++g).
Proof.
  revert g. induction groups as [|f groups IH]; [auto|].
  intros g P. cbn [concat map app] in *.
  apply exchange_derivation with (g:=map par_list groups++par_list f::g).
  { symmetry; apply Permutation_middle. }
  apply IH. apply exchange_derivation with (g:=par_list f::concat groups++g).
  - apply Permutation_middle.
  - apply pack_derivation. now rewrite app_assoc.
Defined.

Definition port_leaf slots roles owner f h (R : NoDup roles) (S : NoDup slots)
  (Cover : forall i, In i slots -> exists r, In r roles /\ owner i = Some r)
  (C : closed_seq (map f slots) = true)
  (Lift : forall r i, In r roles -> In i (partition_slots owner slots r) -> Arrow (f i) (h r i)) :
  Derivation (dual (par_list (map f slots)) ::
    map (fun r => par_list (map (h r) (partition_slots owner slots r))) roles).
Proof.
  set (before := map f slots).
  set (d := dual (par_list before)).
  set (by_role := partition_slots owner slots).
  set (groups := map (fun r => map (h r) (by_role r)) roles).
  assert (Flat : concat groups = flat_map (fun r => map (h r) (by_role r)) roles).
  { unfold groups. clear -by_role h. induction roles; cbn [map concat flat_map]; congruence. }
  apply exchange_derivation with (g:=map par_list groups++[d]).
  { unfold groups. rewrite map_map. apply Permutation_sym,perm_last. }
  apply pack_groups. rewrite Flat. apply rewrite_partition with (f:=f); [exact Lift|].
  apply exchange_derivation with (g:=d::before).
  - transitivity (before++[d]); [apply perm_last|apply Permutation_app_tail].
    assert (LiftMap : flat_map (fun r => map f (by_role r)) roles =
                 map f (flat_map by_role roles)).
    { clear -by_role. induction roles; cbn [flat_map]; [reflexivity|]. now rewrite map_app,IHroles. }
    unfold before. rewrite LiftMap. apply Permutation_map.
    exact (@partition_slots_perm owner slots roles R S Cover).
  - exact (@identity_slots before C).
Defined.

Definition pad_roles {X} (roles : list X) (kept : X -> bool) f g :
  Derivation (map f (filter kept roles)++g) ->
  Derivation (map (fun r => if kept r then f r else FBot) roles++g).
Proof.
  revert g. induction roles as [|r rs IH]; [auto|].
  intros g P. cbn [filter map] in P |- *. destruct (kept r) eqn:K.
  - apply exchange_derivation with (g:=map (fun r => if kept r then f r else FBot) rs++f r::g).
    { symmetry; apply Permutation_middle. }
    apply IH. apply exchange_derivation with (g:=f r::map f (filter kept rs)++g).
    + apply Permutation_middle.
    + exact P.
  - apply derive_bot,IH,P.
Defined.

Print Assumptions port_leaf.
Print Assumptions pad_roles.
