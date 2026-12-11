(** An executable certificate test for finite persistence. It examines
    finite sets of live vertices, without enumerating proof trees. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Progress PersistenceCompiler.
Import ListNotations.
Set Implicit Arguments.

Definition returning_test a xs t :=
  let R := return_region (ports a) xs t in
  if has_internal (ports a) R then
    match PersistenceCompiler.pick a R with Some _ => true | None => false end
  else true.

Definition check_persistence a nodes :=
  forallb (fun live => forallb (returning_test a live) live) (subsets nodes).

Lemma restricted_reach es nodes xs t v :
  (forall e, In e es -> In (target e) nodes) ->
  reachable es (filter (fun x => member x xs) nodes) t v <-> reachable es xs t v.
Proof.
  intro Target. split; induction 1 as [x X|x y R IH Y].
  - constructor; exact X.
  - apply following_spec in Y as [e [E [S [T X]]]].
    apply filter_In in X as [_ I]. apply member_spec in I.
    eapply FiniteReach.advance; [exact IH|]. apply following_spec. exists e; auto.
  - constructor; exact X.
  - apply following_spec in Y as [e [E [S [T X]]]].
    eapply FiniteReach.advance; [exact IH|]. apply following_spec. exists e; repeat split; auto.
    apply filter_In; split; [rewrite <- T; now apply Target|now apply member_spec].
Qed.

Lemma restricted_region es nodes xs t :
  (forall e, In e es -> In (source e) nodes /\ In (target e) nodes) ->
  has_internal es (return_region es xs t) = true ->
  forall v, In v (return_region es (filter (fun x => member x xs) nodes) t) <->
            In v (return_region es xs t).
Proof.
  intros Ports H v. apply has_internal_spec in H as [e E].
  rewrite !return_spec.
  rewrite (@restricted_reach es nodes xs t v (fun f F => proj2 (Ports f F))),
     (@restricted_reach es nodes xs v t (fun f F => proj2 (Ports f F))),filter_In,member_spec.
  split; [tauto|intros [V [L R]]; repeat split; auto].
  assert (I : In v (return_region es xs t)) by (apply return_spec; auto).
  destruct (@region_has_source es xs t v e I E) as [f [[F _] <-]].
  exact (proj1 (Ports f F)).
Qed.

Lemma winning_role_same_vertices a xs ys z r :
  (forall k, In k xs <-> In k ys) -> winning_role a xs z r -> winning_role a ys z r.
Proof.
  intros M [Z R P E Min All]. constructor; auto.
  - now apply M.
  - intros v V Q. apply Min; [now apply M|exact Q].
  - intros e [F [S T]]. apply All; repeat split; auto; now apply M.
Qed.

Theorem check_persistence_spec a nodes :
  (forall e, In e (ports a) -> In (source e) nodes /\ In (target e) nodes) ->
  check_persistence a nodes = true <-> finite_persistence a.
Proof.
  intro Ports; split.
  - intros Test xs t I. cbv zeta. set (R := return_region (ports a) xs t). intro Internal.
    set (live := filter (fun x => member x xs) nodes).
    pose proof (@restricted_region (ports a) nodes xs t Ports Internal) as Equal.
    fold R live in Equal.
    assert (T : In t live).
    { assert (Z : In t R) by (apply return_spec; auto using reachable_refl).
      apply Equal,return_spec in Z as [Z _]. exact Z. }
    unfold check_persistence in Test. apply forallb_forall with (x:=live) in Test;
      [|apply filtered_subset]. apply forallb_forall with (x:=t) in Test; [|exact T].
    unfold returning_test in Test.
    assert (E : has_internal (ports a) (return_region (ports a) live t) = true).
    { apply has_internal_spec in Internal as [e [E0 [S U]]].
      apply has_internal_spec. exists e; repeat split; auto; now apply Equal. }
    rewrite E in Test. destruct (PersistenceCompiler.pick a (return_region (ports a) live t)) as [[z r]|] eqn:W;
      [|discriminate].
    exists z,r. eapply winning_role_same_vertices; [exact Equal|now apply pick_spec].
  - intros H. unfold check_persistence. apply forallb_forall; intros xs X; apply forallb_forall; intros t T.
    unfold returning_test. destruct (has_internal (ports a) (return_region (ports a) xs t)) eqn:E; [|reflexivity].
    destruct (pick_complete (H xs t T E)) as [q Q].
    now rewrite Q.
Qed.

Print Assumptions check_persistence_spec.
