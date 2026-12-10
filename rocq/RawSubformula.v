(** Syntactic propagation of a small subformula against an occurrence step.
    Substitution may create larger ancestors around each inserted fixed
    point. Every new subformula no larger than that fixed point occurs
    inside the inserted formula itself. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Focus Progress Edges DDSRules.
Import ListNotations.

Definition below (a b : formula) := In a (subformulas b).
Lemma below_refl a : below a a.
Proof. destruct a; unfold below; cbn; auto. Qed.

(** An instantiated subexpression either stays the same, is the inserted
    formula, or is strictly bigger than the inserted formula. The scoping
    hypothesis excludes any free variable beyond the removed binder. *)
Lemma substitution_shape b : forall d t, scoped (S d) b = true ->
  subst_closed d t b = b \/ subst_closed d t b = t \/
  formula_size t < formula_size (subst_closed d t b).
Proof.
  induction b; intros d t W; cbn [scoped] in W; cbn [subst_closed]; auto.
  - destruct (Nat.compare i d) eqn:E; auto.
    apply Nat.compare_gt_iff in E. apply Nat.ltb_lt in W. lia.
  - apply andb_true_iff in W as [L R].
    destruct (IHb1 d t L) as [A|[A|A]], (IHb2 d t R) as [B|[B|B]];
      rewrite ?A,?B; cbn [formula_size]; auto; right; right; lia.
  - apply andb_true_iff in W as [L R].
    destruct (IHb1 d t L) as [A|[A|A]], (IHb2 d t R) as [B|[B|B]];
      rewrite ?A,?B; cbn [formula_size]; auto; right; right; lia.
  - apply andb_true_iff in W as [L R].
    destruct (IHb1 d t L) as [A|[A|A]], (IHb2 d t R) as [B|[B|B]];
      rewrite ?A,?B; cbn [formula_size]; auto; right; right; lia.
  - apply andb_true_iff in W as [L R].
    destruct (IHb1 d t L) as [A|[A|A]], (IHb2 d t R) as [B|[B|B]];
      rewrite ?A,?B; cbn [formula_size]; auto; right; right; lia.
  - destruct (IHb (S d) t W) as [A|[A|A]]; rewrite ?A; cbn [formula_size]; auto; right; right; lia.
  - destruct (IHb (S d) t W) as [A|[A|A]]; rewrite ?A; cbn [formula_size]; auto; right; right; lia.
Qed.

Lemma substitution_small b : forall d t a, scoped (S d) b = true ->
  formula_size a <= formula_size t -> below a (subst_closed d t b) ->
  below a b \/ below a t.
Proof.
  induction b; intros d t a W Z H; try (left; exact H).
  { cbn [scoped] in W; apply Nat.ltb_lt in W. unfold below in H. cbn [subst_closed] in H.
    destruct (Nat.compare i d) eqn:E; auto.
    apply Nat.compare_gt_iff in E; lia. }
  all: unfold below in H; cbn [subst_closed subformulas] in H; destruct H as [E|H].
  all: try solve [
    let T := fresh "T" in
    pose proof (substitution_shape _ d t W) as T;
    cbn [subst_closed] in T; rewrite E in T;
    destruct T as [->|[->|T]]; [left;apply below_refl|right;apply below_refl|lia]].
  all: try solve [
    cbn [scoped] in W; apply andb_true_iff in W as [L R];
    apply in_app_iff in H as [H|H];
    [destruct (IHb1 d t a L Z H) as [B|B]|destruct (IHb2 d t a R Z H) as [B|B]];
    try (right;exact B); left; unfold below; cbn [subformulas]; right; apply in_app_iff; auto].
  all: destruct (IHb (S d) t a W Z H) as [B|B]; [left; unfold below; cbn [subformulas]; right;exact B|now right].
Qed.

Lemma unfold_no_new_small b binder a :
  (binder = FMu b \/ binder = FNu b) -> scoped 1 b = true ->
  formula_size a <= formula_size binder -> below a (inst b binder) -> below a binder.
Proof.
  intros K W Z H. apply (substitution_small b 0 binder a W Z) in H as [H|H]; auto.
  destruct K as [K|K]; subst binder; unfold below; cbn [subformulas]; right; exact H.
Qed.

Lemma principal_subformula g r refs ps k p j i a :
  closed_seq g = true -> cyclic_step r g ps -> nth_error ps k = Some p ->
  j < length p -> cyclic_parent (Equation g r refs) k j = Some i ->
  principal (Equation g r refs) i = true ->
  (forall s n, occurrence_event (Equation g r refs) i = Some (s,n) -> formula_size a <= s) ->
  below a (nth j p FZero) -> below a (nth i g FZero).
Proof.
  intros C D K J P Q W H.
  destruct i as [|i]; [|discriminate]. unfold cyclic_parent in P; cbn [label lhs] in P.
  rewrite (proj2 (cyclic_premises_spec _ _ _) D), K,
    (proj2 (Nat.ltb_lt _ _) J) in P.
  destruct D as [r g ps N D|b g].
  - destruct D as [t|x y t V|x y v w|x v w|x y v w|x v w|x v w|x v w| |x|x|x b|x b c V].
    all: try discriminate Q; try solve [destruct k; discriminate].
    all: try solve [exfalso; apply (N c); reflexivity].
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j as [|[|j]]; cbn in P; try discriminate; cbn in H.
      all: unfold below; cbn [nth subformulas]; right; apply in_app_iff; auto.
    + destruct k as [|[|[|k]]]; cbn in K; try discriminate; inversion K; subst;
        destruct j; cbn in P,H; try discriminate.
      all: try solve [unfold below; cbn [nth subformulas]; right; apply in_app_iff; auto].
      replace (length x+S j) with (S (length x+j)) in P by lia. discriminate.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; cbn in P,H; try discriminate.
      unfold below; cbn [nth subformulas]; right; apply in_app_iff; auto.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; cbn in P,H; try discriminate.
      unfold below; cbn [nth subformulas]; right; apply in_app_iff; auto.
    + destruct k as [|[|[|k]]]; cbn in K; try discriminate; inversion K; subst;
        destruct j; cbn in P,H; try discriminate;
        unfold below; cbn [nth subformulas]; right; apply in_app_iff; auto.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; cbn in P; try discriminate; cbn [nth] in H |- *.
      eapply unfold_no_new_small; [now left| | |exact H].
      * now apply andb_true_iff in C as [C _].
      * eapply W; reflexivity.
  - destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
    destruct j; cbn in P; try discriminate; cbn [nth] in H |- *.
    eapply unfold_no_new_small; [now right| | |exact H].
    + now apply andb_true_iff in C as [C _].
    + eapply W; reflexivity.
Qed.

Theorem backwards_subformula G r e i j ev a :
  local_check G r = true -> In e (graph_edges G) -> In (i,j,ev) (plinks e) ->
  (forall s n, ev = Some (s,n) -> formula_size a <= s) ->
  below a (formula_at G (ptarget e) j) -> below a (formula_at G (psource e) i).
Proof.
  intros V E L W H.
  destruct (principal (equation_at G (psource e)) i) eqn:Q.
  - apply graph_edges_spec in E as (u & b & k & v & c & N & J & U & ->).
    unfold formula_at,equation_at in *; cbn [psource ptarget] in *.
    rewrite N in Q |- *; rewrite U in H.
    apply port_links_spec in L as [B [P A]]. subst ev.
    apply local_check_spec in V as [_ V]. destruct (V _ (nth_error_In _ _ N)) as [C [ps [D R]]].
    pose proof (reference_premise _ _ _ R _ _ _ J U) as K.
    destruct b; eapply principal_subformula; eauto.
  - now rewrite (side_preserves G r e i j ev V E L Q).
Qed.

Print Assumptions unfold_no_new_small.
Print Assumptions backwards_subformula.
