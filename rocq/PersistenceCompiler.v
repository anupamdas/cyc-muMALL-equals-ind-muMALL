(** The finite recursive proof construction in the manuscript's persistence
    lemma. The ordering and syntax of the row equations belong to the
    algebra interface. This module chooses the places to use coinduction
    by inspecting the finite dependency graph. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Progress.
Import ListNotations.
Set Implicit Arguments.


Record port := Port { source : nat; index : nat; target : nat }.

Definition member (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Lemma member_spec x xs : member x xs = true <-> In x xs.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros [y [Y E]]. now apply Nat.eqb_eq in E; subst.
  - intro X; exists x. now rewrite Nat.eqb_refl.
Qed.

Definition following es xs v :=
  map target (filter (fun e => (source e =? v) && member (target e) xs) es).

Lemma following_spec es xs v w :
  In w (following es xs v) <->
  exists e, In e es /\ source e = v /\ target e = w /\ In w xs.
Proof.
  unfold following; rewrite in_map_iff. split.
  - intros [e [E H]]. apply filter_In in H as [I F].
    apply andb_true_iff in F as [S T]. apply Nat.eqb_eq in S.
    apply member_spec in T. exists e; subst; auto.
  - intros [e [I [S [T W]]]]. exists e; split; [exact T|].
    apply filter_In. split; [exact I|]. rewrite S,T,Nat.eqb_refl.
    now apply member_spec.
Qed.

Definition reachable es xs v w :=
  FiniteReach.reachable [v] (following es xs) w.

Definition reachability_wf es xs v :
  well_founded (@FiniteReach.grows nat [v] (following es xs)).
Proof.
  eapply (@FiniteReach.growth_wf nat Nat.eq_dec (v::xs) [v] (following es xs)).
  - intros u [<-|[]]. now left.
  - intros z _ w H. apply following_spec in H as [e [_ [_ [_ H]]]]. now right.
Qed.

Definition reaches es xs v w :=
  member w (@FiniteReach.closure nat Nat.eq_dec [v] (following es xs)
                      (reachability_wf es xs v)).

Lemma reaches_spec es xs v w : reaches es xs v w = true <-> reachable es xs v w.
Proof. unfold reaches, reachable. rewrite member_spec. apply FiniteReach.closure_spec. Qed.
Lemma reachable_refl es xs v : reachable es xs v v.
Proof. constructor. now left. Qed.
Lemma reachable_step es xs v e :
  reachable es xs v (source e) -> In e es -> In (target e) xs ->
  reachable es xs v (target e).
Proof.
  intros R E X. eapply FiniteReach.advance; [exact R|].
  apply following_spec. exists e; auto.
Qed.

Definition downstream es xs v :=
  filter (reaches es xs v) xs.
Definition return_region es xs v :=
  filter (fun w => reaches es xs v w && reaches es xs w v) xs.
Definition internal es xs e :=
  In e es /\ In (source e) xs /\ In (target e) xs.
Definition has_internal es xs :=
  existsb (fun e => member (source e) xs && member (target e) xs) es.

Lemma has_internal_spec es xs :
  has_internal es xs = true <-> exists e, internal es xs e.
Proof.
  unfold has_internal, internal. rewrite existsb_exists.
  setoid_rewrite andb_true_iff. setoid_rewrite member_spec. reflexivity.
Qed.

Lemma downstream_spec es xs v w :
  In w (downstream es xs v) <-> In w xs /\ reachable es xs v w.
Proof. unfold downstream; now rewrite filter_In, reaches_spec. Qed.

Lemma return_spec es xs v w :
  In w (return_region es xs v) <->
  In w xs /\ reachable es xs v w /\ reachable es xs w v.
Proof. unfold return_region; now rewrite filter_In, andb_true_iff, !reaches_spec. Qed.

Lemma strict_filter {A} (f : A -> bool) (xs : list A) u :
  In u xs -> f u = false -> length (filter f xs) < length xs.
Proof.
  induction xs as [|a xs I]; [contradiction|].
  intros [<-|J] E; cbn [filter length] in *.
  - rewrite E. pose proof (filter_length_le f xs); lia.
  - specialize (I J E). destruct (f a); cbn; lia.
Qed.

Definition drop (v : nat) := filter (fun x => negb (Nat.eqb v x)).
Lemma in_drop v xs x : In x (drop v xs) <-> In x xs /\ x <> v.
Proof.
  unfold drop. rewrite filter_In, Bool.negb_true_iff, Nat.eqb_neq.
  intuition congruence.
Qed.
Lemma drop_lt v xs : In v xs -> length (drop v xs) < length xs.
Proof. intro V; eapply strict_filter; [exact V|now rewrite Nat.eqb_refl]. Qed.

Record arena := Arena {
  ports : list port;
  roles : list nat;
  present : nat -> nat -> bool;
  continues : nat -> port -> bool;
  priority : nat -> nat -> nat
}.

Definition winner_test a xs (zr : nat * nat) : bool :=
  let '(z,r) := zr in
  present a z r && Nat.even (priority a z r) &&
  forallb (fun v => implb (present a v r) (priority a z r <=? priority a v r)) xs &&
  forallb (fun e => implb (member (source e) xs && member (target e) xs)
                         (continues a r e)) (ports a).

Record winning_role a xs z r : Prop := {
  winner_vertex : In z xs;
  winner_name : In r (roles a);
  winner_present : present a z r = true;
  winner_even : Nat.even (priority a z r) = true;
  winner_min : forall v, In v xs -> present a v r = true ->
                    priority a z r <= priority a v r;
  winner_continues : forall e, internal (ports a) xs e -> continues a r e = true
}.

Definition candidates a (xs : list nat) := list_prod xs (roles a).

Lemma winner_test_spec a xs z r :
  In (z,r) (candidates a xs) /\ winner_test a xs (z,r) = true <->
  winning_role a xs z r.
Proof.
  unfold candidates, winner_test.
  rewrite in_prod_iff, !andb_true_iff, !forallb_forall.
  split.
  - intros [[Z R] [[[P V] M] C]]. constructor; auto.
    + intros w W H. specialize (M _ W); rewrite H in M; now apply Nat.leb_le.
    + intros e [E [S T]]. specialize (C _ E).
      apply member_spec in S,T. now rewrite S,T in C.
  - intros [Z R P V M C]; repeat split; auto.
    + intros w W. destruct (present a w r) eqn:H; cbn; auto.
      apply Nat.leb_le; auto.
    + intros e E. destruct (member (source e) xs && member (target e) xs) eqn:H; cbn; auto.
      apply andb_true_iff in H as [S T]. apply member_spec in S,T. apply C; unfold internal; auto.
Qed.

Definition pick a xs := find (winner_test a xs) (candidates a xs).

Theorem pick_spec a xs z r :
  pick a xs = Some (z,r) -> winning_role a xs z r.
Proof.
  unfold pick. intro H. apply find_some in H. now apply winner_test_spec.
Qed.

Theorem pick_complete a xs :
  (exists z r, winning_role a xs z r) -> exists zr, pick a xs = Some zr.
Proof.
  intros [z [r H]]. apply winner_test_spec in H as [I W].
  unfold pick. destruct (find (winner_test a xs) (candidates a xs)) as [x|] eqn:F.
  - eauto.
  - pose proof (@find_none _ _ _ F _ I); congruence.
Qed.

(** The finite consequence of the monitor argument. This premise speaks
    only about port graphs and Boolean parity tests. It is sufficient to
    check just the returning subgraphs encountered by the algorithm. *)
Definition finite_persistence (a : arena) : Prop :=
  forall xs v, In v xs ->
    let region := return_region (ports a) xs v in
    has_internal (ports a) region = true ->
    exists z r, winning_role a region z r.

Section ProofTerms.
Context (a : arena).

(** [Goal p v] and [Rhs p v] contain proof terms in Type. They stand for
    derivations of the solved row and of the local right-hand side
    evaluated on the current premise rows. The interface exposes the
    exact algebraic proof transformations required by the construction. *)
Record equation_algebra := {
  Pins : Type;
  active : Pins -> list nat;
  admissible : Pins -> Prop;
  Goal : Pins -> nat -> Type;
  Rhs : Pins -> nat -> Type;
  exact_pin : Pins -> list nat -> Pins;
  exact_active : forall p xs, active (exact_pin p xs) = xs;
  exact_admissible : forall p xs, admissible p -> incl xs (active p) ->
                              admissible (exact_pin p xs);
  to_exact : forall p xs, incl xs (active p) ->
                      forall v, Goal p v -> Goal (exact_pin p xs) v;
  from_exact : forall p xs, incl xs (active p) ->
                      forall v, Goal (exact_pin p xs) v -> Goal p v;
  premises_ready : Pins -> nat -> Prop;
  active_ready : forall p v, admissible p -> In v (active p) -> premises_ready p v;
  local_rule : forall p v, premises_ready p v ->
           (forall e, In e (ports a) -> source e = v -> Goal p (target e)) -> Rhs p v;
  unfold_solution : forall p v, In v (active p) -> Rhs p v -> Goal p v;
  coinvariant_pin : Pins -> nat -> nat -> Pins;
  coin_active : forall p z r, active (coinvariant_pin p z r) = drop z (active p);
  coin_admissible : forall p z r, admissible p -> winning_role a (active p) z r ->
                              admissible (coinvariant_pin p z r);
  coin_ready : forall p z r, admissible p -> winning_role a (active p) z r ->
                           premises_ready (coinvariant_pin p z r) z;
  coin_identity : forall p z r, winning_role a (active p) z r ->
                            Goal (coinvariant_pin p z r) z;
  coin_boundary : forall p z r v, v <> z -> ~ In v (active p) ->
                              Goal p v -> Goal (coinvariant_pin p z r) v;
  coin_coinduction : forall p z r, winning_role a (active p) z r ->
                            Rhs (coinvariant_pin p z r) z -> Goal p z
}.

Context (alg : equation_algebra).
Local Abbreviation St := (Pins alg).
Local Abbreviation live := (active alg).
Local Abbreviation goal := (Goal alg).
Local Abbreviation rhs := (Rhs alg).

Definition boundary (p : St) : Type :=
  forall e, In e (ports a) -> In (source e) (live p) ->
            ~ In (target e) (live p) -> goal p (target e).

Definition go_through (p : St) (v : nat) : Type :=
  forall e, In e (ports a) -> source e = v -> goal p (target e).

Lemma missing_downstream xs t u :
  In t xs -> ~ reachable (ports a) xs u t ->
  length (downstream (ports a) xs u) < length xs.
Proof.
  intros T N. eapply strict_filter; [exact T|].
  apply Bool.not_true_iff_false. now rewrite reaches_spec.
Qed.

(** [n] decreases both when an exit is handled and when the chosen
    coinduction vertex is stopped. All recursive calls build actual proof
    terms. The proof of the finite progress condition is erased. *)
Fixpoint build (n : nat) (p : St) (t : nat)
    (measure : length (live p) <= n)
    (progress : finite_persistence a)
    (good : admissible alg p) (edges : boundary p)
    (at_t : In t (live p)) {struct n} : goal p t.
Proof.
  destruct n as [|n].
  { exfalso. destruct (live p); cbn in *; auto; lia. }
  set (es := ports a).
  set (xs := live p).
  set (region := return_region es xs t).
  assert (sub : incl region xs).
  { intros y Y. now apply return_spec in Y as [Y _]. }
  assert (t_region : In t region).
  { apply return_spec; auto using reachable_refl. }
  set (q := exact_pin alg p region).
  assert (q_live : live q = region) by apply exact_active.
  pose proof (@exact_admissible alg p region good sub) as Q.
  assert (q_edges : boundary q).
  { intros e E S T. apply to_exact; [exact sub|].
    rewrite q_live in S,T.
    destruct (in_dec Nat.eq_dec (target e) xs) as [U|U].
    - assert (no_return : ~ reachable es xs (target e) t).
      { intros Back; apply T, return_spec. split; [exact U|].
        apply return_spec in S as [_ [R _]]. split; [eapply reachable_step; eauto|exact Back]. }
      set (down := downstream es xs (target e)).
      assert (downsub : incl down xs).
      { intros y Y. now apply downstream_spec in Y as [Y _]. }
      set (exit_state := exact_pin alg p down).
      assert (exit_live : live exit_state = down) by apply exact_active.
      apply (@from_exact alg p down downsub (target e)).
      refine (@build n exit_state (target e) _ progress
                (@exact_admissible alg p down good downsub) _ _).
      + rewrite exit_live. pose proof (@missing_downstream xs t (target e) at_t no_return) as L.
        unfold down,es,xs in *. lia.
      + intros f F I J. apply to_exact; [exact downsub|].
        rewrite exit_live in I,J. apply downstream_spec in I as [I R].
        apply (edges f F I). intro FF. apply J, downstream_spec. split; auto.
        eapply reachable_step; eauto.
      + rewrite exit_live. apply downstream_spec; auto using reachable_refl.
    - apply (edges e E (sub _ S) U). }
  apply (@from_exact alg p region sub t).
  destruct (has_internal es region) eqn:H.
  2: {
    apply (@unfold_solution alg q t); [now rewrite q_live|].
    apply (@local_rule alg q t); [apply active_ready; [exact Q|now rewrite q_live]|].
    intros e E S; apply q_edges; auto.
    - rewrite S,q_live; exact t_region.
    - rewrite q_live. intros T. assert (X : has_internal es region = true).
      { apply has_internal_spec. exists e; unfold internal. now rewrite S. }
      congruence. }
  destruct (pick a region) as [[z r]|] eqn:W.
  2: { exfalso.
       destruct (pick_complete (progress xs t at_t H)) as [x E]; change (pick a region = Some x) in E; congruence. }
  pose proof (@pick_spec a region z r W) as W0.
  assert (Z : In z region) by exact (winner_vertex W0).
  assert (Wq : winning_role a (live q) z r) by now rewrite q_live.
  set (u := coinvariant_pin alg q z r).
  set (rest := drop z region).
  assert (u_live : live u = rest) by (unfold u,rest; now rewrite coin_active,q_live).
  assert (rest_sub : incl rest region).
  { intros v V. now apply in_drop in V as [V _]. }
  assert (small : length rest <= n).
  { unfold rest. apply Nat.lt_succ_r. apply Nat.lt_le_trans with (m:=length region).
    - now apply drop_lt.
    - unfold region. eapply Nat.le_trans; [apply filter_length_le|exact measure]. }
  pose proof (@coin_admissible alg q z r Q Wq) as A.
  assert (u_edges : boundary u).
  { intros e E S T. rewrite u_live in S,T.
    destruct (Nat.eq_dec (target e) z) as [->|N].
    - now apply coin_identity.
    - apply (@coin_boundary alg q z r (target e)); [exact N|rewrite q_live|].
      + intro I. apply T, in_drop; auto.
      + apply (q_edges e E).
        * rewrite q_live; now apply rest_sub.
        * rewrite q_live. intro I. apply T, in_drop; auto. }
  assert (z_coinduction : goal q z).
  { apply (@coin_coinduction alg q z r Wq).
    apply (@local_rule alg u z); [exact (@coin_ready alg q z r Q Wq)|].
    intros e E S. destruct (in_dec Nat.eq_dec (target e) rest) as [I|I].
    - refine (@build n u (target e) _ progress A u_edges _).
      + now rewrite u_live.
      + now rewrite u_live.
    - destruct (Nat.eq_dec (target e) z) as [->|N].
      + now apply coin_identity.
      + apply (@coin_boundary alg q z r (target e)); [exact N|rewrite q_live|].
        * intro J. apply I, in_drop; auto.
        * apply (q_edges e E).
          -- rewrite q_live,S. exact Z.
          -- rewrite q_live. intro J. apply I, in_drop; auto. }
  destruct (Nat.eq_dec t z) as [->|N]; [exact z_coinduction|].
  assert (finish_sub : incl rest (live q)) by now rewrite q_live.
  apply (@from_exact alg q rest finish_sub t).
  refine (@build n (exact_pin alg q rest) t _ progress
              (@exact_admissible alg q rest Q finish_sub) _ _).
  - now rewrite exact_active.
  - intros e E S T. rewrite exact_active in S,T.
    apply to_exact; [exact finish_sub|].
    destruct (Nat.eq_dec (target e) z) as [->|F]; [exact z_coinduction|].
    apply (q_edges e E (finish_sub _ S)).
    rewrite q_live. intro I. apply T, in_drop; auto.
  - rewrite exact_active. apply in_drop; auto.
Defined.

Definition compile p t (progress : finite_persistence a)
    (good : admissible alg p) (edges : boundary p) (at_t : In t (live p)) :=
  @build (length (live p)) p t (Nat.le_refl _) progress good edges at_t.

End ProofTerms.

Print Assumptions pick_spec.
Print Assumptions compile.


(** A certificate can equivalently refer to repeated finite walks. One tour
    visits every internal premise port of the current returning region. The
    construction below is constructive even though the role may differ
    from one region to another. *)
Inductive walk (es : list port) : nat -> list port -> nat -> Prop :=
| stay v : walk es v [] v
| take e ws v : In e es -> walk es (target e) ws v ->
                walk es (source e) (e::ws) v.

Lemma walk_append es s u v p q :
  walk es s p u -> walk es u q v -> walk es s (p++q) v.
Proof. intro P; induction P; cbn; auto using take. Qed.

Lemma walk_single es e : In e es -> walk es (source e) [e] (target e).
Proof. intro I. now apply take, stay. Qed.

Lemma reach_to_walk es xs s t :
  reachable es xs s t ->
  exists w, walk es s w t /\ Forall (fun e => In (target e) xs) w.
Proof.
  induction 1 as [v H|v u P [w [W F]] J].
  - destruct H as [<-|[]]. exists []; split; constructor.
  - apply following_spec in J as [e [E [S [T X]]]]. subst v u.
    exists (w++[e]); split.
    + eauto using walk_append, walk_single.
    + apply Forall_app; auto.
Qed.

Lemma reachable_trans es xs s u v :
  reachable es xs s u -> reachable es xs u v -> reachable es xs s v.
Proof.
  intros P H. induction H as [x [<-|[]]|x y _ IH E]; auto.
  eapply FiniteReach.advance; eauto.
Qed.

Lemma walk_reaches es xs s t w :
  walk es s w t -> Forall (fun e => In (target e) xs) w -> reachable es xs s t.
Proof.
  induction 1 as [v|e w v E H IH]; intro F.
  - apply reachable_refl.
  - inversion F as [|? ? X Y]; subst.
    eapply reachable_trans; [eapply reachable_step; eauto using reachable_refl|eauto].
Qed.

Lemma stop_in_walk es xs s t w :
  walk es s w t -> In s xs -> Forall (fun e => In (target e) xs) w -> In t xs.
Proof.
  induction 1; auto. intros _ F; inversion F; subst; auto.
Qed.

Lemma split_walk es s t w e : walk es s w t -> In e w ->
  exists pre post, w = pre++e::post /\ In e es /\
    walk es s pre (source e) /\ walk es (target e) post t.
Proof.
  induction 1 as [v|f w v F W IH]; [contradiction|].
  cbn; intros [H|H].
  - subst f. exists [], w. auto using stay.
  - destruct (IH H) as [pre [post [J [K [L M]]]]]. subst w.
    exists (f::pre), post. cbn; auto using take.
Qed.

Lemma Forall_middle {A} (P : A -> Prop) p a q :
  Forall P (p++a::q) -> Forall P p /\ P a /\ Forall P q.
Proof.
  rewrite Forall_app. intros [H F]. inversion F; subst. auto.
Qed.

Lemma walk_returns es xs t w e :
  In t xs -> walk es t w t -> Forall (fun e => In (target e) xs) w ->
  In e w -> internal es (return_region es xs t) e.
Proof.
  intros T W F I. destruct (@split_walk es t t w e W I) as (p&q&->&E&A&B).
  apply Forall_middle in F as (P&X&Q).
  assert (S : In (source e) xs) by eauto using stop_in_walk.
  assert (L : reachable es xs t (source e)) by eauto using walk_reaches.
  assert (R : reachable es xs (target e) t) by eauto using walk_reaches.
  unfold internal. split; [exact E|]. split; apply return_spec; split; auto.
  - split; auto.
    eapply reachable_trans; [eapply reachable_step; eauto using reachable_refl|exact R].
  - split; auto. now eapply reachable_step.
Qed.

Lemma tour_through es xs t e :
  internal es (return_region es xs t) e ->
  exists w, walk es t w t /\ Forall (fun e => In (target e) xs) w /\ In e w.
Proof.
  intros [E [S T]].
  apply return_spec in S as [_ [L _]], T as [X [_ R]].
  apply reach_to_walk in L as [p [P Pxs]], R as [q [Q Qxs]].
  exists (p++e::q); split.
  - apply (walk_append P). now apply take.
  - split; [apply Forall_app; auto|apply in_or_app; right; now left].
Qed.

Lemma common_tour es xs t chosen :
  (forall e, In e chosen -> internal es (return_region es xs t) e) ->
  exists w, walk es t w t /\ Forall (fun e => In (target e) xs) w /\ incl chosen w.
Proof.
  induction chosen as [|e tail IH]; intro A.
  - exists []; split; [constructor|]. split; [constructor|]. intros f F; contradiction.
  - destruct (@tour_through es xs t e (A e (or_introl eq_refl))) as [w1 [W1 [S1 I1]]].
    destruct (IH ltac:(intros f I; apply A; now right)) as [w2 [W2 [S2 I2]]].
    exists (w1++w2); split; [eauto using walk_append|].
    split; [apply Forall_app; auto|].
    intros f [<-|F]; apply in_or_app; auto.
Qed.

Lemma region_has_source es xs t v e :
  In v (return_region es xs t) -> internal es (return_region es xs t) e ->
  exists f, internal es (return_region es xs t) f /\ source f = v.
Proof.
  intros V [E [S T]].
  pose proof (proj1 (return_spec es xs t v) V) as [VX [L R]].
  pose proof (proj1 (return_spec es xs t (source e)) S) as [SX [L' _]].
  assert (From : reachable es xs v (source e)) by (eapply reachable_trans; eauto).
  destruct (reach_to_walk From) as [w [W F]].
  destruct w as [|f w].
  - inversion W; subst. exists e. unfold internal; auto.
  - inversion W as [|k rest u K H]; subst k rest u.
    inversion F as [|? ? TX Tail]; subst.
    exists f; split; auto.
    unfold internal. split; [exact K|]. split; auto.
    apply return_spec; split; [exact TX|]. split.
    + eapply reachable_step; eauto.
    + eapply reachable_trans; [eapply walk_reaches; eauto|].
      eapply reachable_trans.
      * eapply reachable_step; eauto using reachable_refl.
        now apply return_spec in T as [T _].
      * now apply return_spec in T as [_ [_ T]].
Qed.

Definition closed_walk_roles (a : arena) : Prop :=
  forall t w, walk (ports a) t w t -> w <> [] ->
  exists z r, (exists e, In e w /\ source e = z) /\
    In r (roles a) /\ present a z r = true /\ Nat.even (priority a z r) = true /\
    (forall e, In e w -> continues a r e = true) /\
    (forall e, In e w -> priority a z r <= priority a (source e) r).

Theorem persistence_from_closed_walks a :
  closed_walk_roles a -> finite_persistence a.
Proof.
  intros P xs t T region C.
  apply has_internal_spec in C as [e E].
  set (chosen := filter (fun f => member (source f) region && member (target f) region) (ports a)).
  assert (I : forall f, In f chosen <-> internal (ports a) region f).
  { intro f. unfold chosen,internal. now rewrite filter_In,andb_true_iff,!member_spec. }
  destruct (@common_tour (ports a) xs t chosen ltac:(intros f F; now apply I))
    as [w [W [X H]]].
  assert (Ew : In e w) by (apply H; now apply I).
  destruct (P t w W ltac:(intro J; subst w; contradiction))
    as (z&r&(f&F&<-)&R&Z&G&Cont&Min).
  exists (source f),r; constructor; auto.
  - apply (proj1 (proj2 (@walk_returns (ports a) xs t w f T W X F))).
  - intros v V _. destruct (@region_has_source (ports a) xs t v e V E) as [g [B <-]].
    apply Min,H,I,B.
  - intros g B; apply Cont,H,I,B.
Qed.

Print Assumptions persistence_from_closed_walks.
