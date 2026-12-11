(** Choosing a lasting positive role only requires a finite search before
    the last possible switch at a least binder. At a greatest binder a
    switch gives a lasting role immediately. The final closed-walk
    certificate has a finite decision procedure. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import PersistenceCompiler WitnessThreads WitnessLassoPath WitnessCycleSign.
Import ListNotations.
Set Implicit Arguments.

Record ownership (greatest : bool) := OwnerRun {
  owner_role : nat -> nat;
  owner_old : nat -> bool;
  owner_switch : nat -> bool;
  owner_birth : nat -> Prop;
  owner_continues : nat -> nat -> Prop;
  owner_initial : owner_birth 0;
  owner_stay : forall n, owner_switch n = false ->
    owner_role (S n) = owner_role n /\ owner_old (S n) = owner_old n /\ owner_continues n (owner_role n);
  owner_new : forall n, owner_switch n = true ->
    owner_birth (S n) /\ owner_old (S n) = greatest;
  owner_old_stays : forall n, owner_old n = true -> owner_switch n = false
}.

Definition lasting greatest (run : ownership greatest) t :=
  owner_birth run t /\
  (forall n, t <= n ->
    owner_role run n = owner_role run t /\
    owner_switch run n = false /\ owner_continues run n (owner_role run t)).

Lemma lasting_from greatest (run : ownership greatest) t :
  owner_birth run t ->
  (owner_old run t = true \/ forall n, t <= n -> owner_switch run n = false) ->
  lasting run t.
Proof.
  intros Birth Stay. split; [exact Birth|].
  assert (R : forall k, owner_role run (t+k) = owner_role run t /\ owner_old run (t+k) = owner_old run t).
  { induction k as [|k [R K]]; [now rewrite Nat.add_0_r|].
    replace (t+S k) with (S (t+k)) by lia.
    assert (S0 : owner_switch run (t+k) = false).
    { destruct Stay as [S0|S0]; [apply owner_old_stays; congruence|apply S0; lia]. }
    destruct (owner_stay run (t+k) S0) as [X [Y _]]. split; congruence. }
  intros n N. destruct (R (n-t)) as [A K]. replace (t+(n-t)) with n in A,K by lia.
  assert (S0 : owner_switch run n = false).
  { destruct Stay as [S0|S0]; [apply owner_old_stays; congruence|now apply S0]. }
  split; [exact A|]. split; [exact S0|].
  rewrite <- A. exact (proj2 (proj2 (owner_stay run n S0))).
Qed.

Lemma last_switch sw b : (forall n, b <= n -> sw n = false) ->
  (forall n, sw n = false) \/ exists i, sw i = true /\ forall n, i < n -> sw n = false.
Proof.
  induction b as [|b IH]; intro Tail; [left; intros; apply Tail; lia|].
  destruct (sw b) eqn:S0.
  - right. exists b; split; [exact S0|]. intros n N. apply Tail; lia.
  - apply IH. intros n N. destruct (Nat.eq_dec n b) as [->|E]; [exact S0|apply Tail; lia].
Qed.

Theorem settling_yields greatest (run : ownership greatest) (X : Prop) :
  X \/ ~X ->
  (greatest = false -> exists b, forall n, b <= n -> owner_switch run n = false) ->
  (forall t, lasting run t -> X) -> X.
Proof.
  intros Decision Least Accept.
  destruct greatest.
  - destruct Decision as [Good|No]; [exact Good|].
    assert (Stay : forall n, owner_switch run n = false).
    { intro n. destruct (owner_switch run n) eqn:S0; [|reflexivity].
      destruct (owner_new run n S0) as [Birth Old].
      exfalso. apply No,(Accept (S n)),lasting_from; [exact Birth|now left]. }
    apply (Accept 0),lasting_from; [apply owner_initial|right; auto].
  - destruct (Least eq_refl) as [b B]. destruct (@last_switch (owner_switch run) b B) as [None|[i [Yes Tail]]].
    + apply (Accept 0),lasting_from; [apply owner_initial|right; auto].
    + apply (Accept (S i)),lasting_from; [exact (proj1 (owner_new run i Yes))|right; exact Tail].
Qed.

Definition walk_winner_test a w (er : port * nat) :=
  let '(e,r) := er in
  let z := source e in
  present a z r && Nat.even (priority a z r) &&
  forallb (fun p => continues a r p && (priority a z r <=? priority a (source p) r)) w.

Lemma walk_winner_dec a w : closed_walk_winner a w \/ ~ closed_walk_winner a w.
Proof.
  assert (E : existsb (walk_winner_test a w) (list_prod w (roles a)) = true <-> closed_walk_winner a w).
  { rewrite existsb_exists. split.
    - intros [[e r] [H T]]. apply in_prod_iff in H as [E R].
      unfold walk_winner_test in T. rewrite !andb_true_iff,forallb_forall in T.
      destruct T as [[P B] T]. exists (source e),r. repeat split; auto.
      + now exists e.
      + intros p I. exact (proj1 (proj1 (andb_true_iff _ _) (T p I))).
      + intros p I. apply Nat.leb_le. exact (proj2 (proj1 (andb_true_iff _ _) (T p I))).
    - intros [z [r [[e [E <-]] [R [P [B [C L]]]]]]].
      exists (e,r); split; [now apply in_prod_iff|].
      unfold walk_winner_test. rewrite P,B. cbn [andb]. apply forallb_forall.
      intros p I. rewrite C by exact I. cbn [andb]. now apply Nat.leb_le,L. }
  destruct (existsb (walk_winner_test a w) (list_prod w (roles a))); [left; now apply E|right; intro H; now apply E in H].
Qed.

Lemma winner_from_tail a w r start :
  w <> [] -> In r (roles a) ->
  (forall n, start <= n -> present a (source (repeated_port w n)) r = true /\
    continues a r (repeated_port w n) = true) ->
  even_lasso (fun n => priority a (source (repeated_port w n)) r) ->
  closed_walk_winner a w.
Proof.
  intros E R Tail [k [Even [Inf [b Bound]]]].
  destruct (Inf (start+b)) as [n [N K]]. destruct (Tail n ltac:(lia)) as [P _].
  exists (source (repeated_port w n)),r. repeat split; auto.
  - exists (repeated_port w n). split; [now apply repeated_port_member|reflexivity].
  - now rewrite K.
  - intros e I. destruct (@repeated_port_visits w e start I) as [m [M <-]]. exact (proj2 (Tail m M)).
  - intros e I. destruct (@repeated_port_visits w e b I) as [m [M <-]]. rewrite K. now apply Bound.
Qed.

Print Assumptions settling_yields.
Print Assumptions winner_from_tail.
