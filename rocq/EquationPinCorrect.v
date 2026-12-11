(** Stopping coordinates of a homogeneous block at their solved values. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel EquationTerms ProofBuild CompileEquations ProofBuildCorrect
               EquationSolverCorrect EquationBlockCorrect.
Import ListNotations.
Set Implicit Arguments.

Lemma row_lookup {X} rs (f : row -> X) d r :
  NoDup (map name rs) -> In r rs -> get d (map (fun u => (name u,f u)) rs) (name r) = f r.
Proof.
  induction rs as [|u rs IH]; [contradiction|].
  intros N [<-|I]; cbn [map get]; [now rewrite Nat.eqb_refl|].
  inversion N as [|? ? F T]; subst.
  destruct (name r =? name u) eqn:E; [|now apply IH].
  apply Nat.eqb_eq in E. exfalso. apply F. rewrite <- E. now apply in_map.
Qed.

Lemma valuation_keys rs env : map fst (valuation rs env) = map name rs ++ map fst env.
Proof. unfold valuation; now rewrite map_app,solve_keys. Qed.

Lemma pin_keys pins a : map fst (values_of pins a) = pins.
Proof. unfold values_of; now rewrite map_map,map_id. Qed.

Lemma pin_values_closed pins a : closed_values a -> closed_values (values_of pins a).
Proof.
  intros C. unfold values_of,closed_values. apply Forall_map,Forall_forall.
  intros k _. now apply closed_values_env.
Qed.

Lemma among_spec k pins : among k pins = true <-> In k pins.
Proof.
  unfold among; rewrite existsb_exists. setoid_rewrite Nat.eqb_eq.
  split; [intros [j [I <-]]; exact I|intros I; now exists k].
Qed.

Lemma retained_keys pins rs :
  map name (without_keys pins rs) = filter (fun k => negb (among k pins)) (map name rs).
Proof.
  unfold without_keys. induction rs as [|r rs IH]; [reflexivity|].
  cbn [map filter]. now destruct (negb (among (name r) pins)); cbn [map]; rewrite IH.
Qed.

Lemma retained_spec pins rs k :
  In k (map name (without_keys pins rs)) <-> In k (map name rs) /\ ~ In k pins.
Proof.
  rewrite retained_keys,filter_In,negb_true_iff.
  apply and_iff_compat_l. rewrite <- among_spec. now destruct (among k pins).
Qed.

Lemma exact_preserved_value rs env pins k :
  ~ In k (map name (without_keys pins rs)) ->
  value (without_keys pins rs) (values_of pins (valuation rs env)++env) k = value rs env k.
Proof.
  intro N. rewrite value_outside by exact N. unfold at_value at 1.
  destruct (in_dec Nat.eq_dec k pins) as [K|K].
  - rewrite lookup_present by now rewrite pin_keys.
    now apply lookup_tabulate.
  - rewrite lookup_missing by now rewrite pin_keys.
    symmetry; apply value_outside. intro I; apply N,retained_spec; auto.
Qed.

Lemma flat_block_bound_correct g rs env cand prem :
  NoDup (map name rs) -> Forall row_closed rs -> Forall (fun r => even_rank r = g) rs ->
  closed_values env -> closed_values cand -> incl (map name rs) (map fst cand) ->
  (forall k, ~ In k (map name rs) -> at_value cand k = at_value env k) ->
  (forall r, In r rs -> directed_certificate g (at_value cand (name r))
     (eval_expr (rhs r) cand) (at_proof prem (name r))) ->
  forall k, In k (map name rs) -> directed_certificate g (at_value cand k) (value rs env k)
    (at_proof (block_bound g rs [] env cand prem) k).
Proof.
  intros D C S E V H Out Prem k I.
  assert (M : same_values (comparison_source [] env cand) cand).
  { intro j. destruct (in_dec Nat.eq_dec j (map fst cand)) as [J|J].
    - now apply source_at_candidate.
    - rewrite source_at_env; [symmetry; apply Out; auto|intros []|intro X; contradiction]. }
  pose proof (@block_bound_correct g rs [] env cand prem) as B.
  rewrite app_nil_r in B. apply B; auto.
  intros r R. rewrite (eval_expr_same (rhs r) M). now apply Prem.
Qed.

Lemma inferred_direction g rs env r : NoDup (map name rs) -> Forall row_closed rs ->
  closed_values env -> In r rs ->
  directed_certificate g (value rs env (name r)) (eval_expr (rhs r) (valuation rs env))
    ((if g then fst else snd) (inferred r rs env)).
Proof.
  intros D C E R. apply Forall_forall with (x:=r) in C; [|exact R].
  pose proof (@inferred_correct rs env r D R C (closed_values_env E)) as H.
  destruct g; [exact (proj1 H)|exact (proj2 H)].
Qed.

Lemma directed_expr_certificate g e s t h : closed_values s -> closed_values t ->
  (forall k, directed_evidence g s t h k) ->
  directed_certificate g (eval_expr e s) (eval_expr e t)
    (if g then expr_map e s t (evidence s t h) else expr_map e t s (evidence t s h)).
Proof. destruct g; intros S T P; apply expr_map_correct; assumption. Qed.

Theorem pin_block_correct g rs env pins :
  NoDup (map name rs) -> Forall row_closed rs -> Forall (fun r => even_rank r = g) rs ->
  closed_values env ->
  forall k, In k (map name (without_keys pins rs)) ->
  let a := value rs env k in
  let b := value (without_keys pins rs) (values_of pins (valuation rs env)++env) k in
  entailment_certificate a b (at_proof (fst (pin_block g rs env pins)) k) /\
  entailment_certificate b a (at_proof (snd (pin_block g rs env pins)) k).
Proof.
  intros Unique Closed Sign Scope k K. cbv zeta.
  unfold pin_block.
  set (a := valuation rs env).
  set (kept := without_keys pins rs).
  set (frozen := values_of pins a ++ env).
  set (b := valuation kept frozen).
  set (direction := fun zs e z => (if g then fst else snd) (inferred z zs e)).
  set (near := block_bound g kept [] frozen a
                  (map (fun r => (name r,direction rs env r)) kept)).
  assert (Outside : forall j, ~ In j (map name kept) -> at_value a j = at_value b j).
  { intros j J. symmetry; now apply exact_preserved_value. }
  assert (InKept : incl kept rs) by (intros z H; unfold kept,without_keys in H; now apply filter_In in H as []).
  assert (KeptKeys : incl (map name kept) (map name rs)) by
    (intros j J; now apply retained_spec in J as []).
  assert (Dup : NoDup (map name kept)) by (unfold kept; rewrite retained_keys; now apply NoDup_filter).
  assert (R : Forall row_closed kept).
  { apply Forall_forall. intros r I; apply Forall_forall with (x:=r) in Closed; auto. }
  assert (Sg : Forall (fun r => even_rank r = g) kept).
  { apply Forall_forall. intros r I; apply Forall_forall with (x:=r) in Sign; auto. }
  assert (Ca : closed_values a) by now apply valuation_closed.
  assert (Cf : closed_values frozen).
  { apply Forall_app; split; [now apply pin_values_closed|exact Scope]. }
  assert (Cb : closed_values b) by now apply valuation_closed.
  assert (Near : forall j, In j (map name kept) ->
      directed_certificate g (at_value a j) (at_value b j) (at_proof near j)).
  { intros j J. unfold near. apply flat_block_bound_correct; auto.
    - intros t T. unfold a; rewrite valuation_keys. apply in_or_app; auto.
    - intros t T. rewrite Outside by exact T. apply value_outside,T.
    - intros r I. unfold at_proof. rewrite row_lookup by assumption.
      apply inferred_direction; try assumption; now apply InKept. }
  assert (NearAll : forall j, directed_evidence g a b near j).
  { intro j; destruct (in_dec Nat.eq_dec j (map name kept)) as [J|J].
    - apply directed_evidence_from; [exact Ca|exact Cb|now apply Near].
    - apply directed_evidence_same; [exact Ca|exact Cb|now apply Outside]. }
  set (premise := fun r => if among (name r) pins then
      let c := at_value a (name r) in
      let x := eval_expr (rhs r) a in let y := eval_expr (rhs r) b in
      let w := direction rs env r in
      if g then trans c x y w (expr_map (rhs r) a b (evidence a b near))
      else trans y x c (expr_map (rhs r) b a (evidence b a near)) w
    else direction kept frozen r).
  set (far := block_bound g rs [] env b (map (fun r => (name r,premise r)) rs)).
  assert (Far : forall j, In j (map name rs) ->
      directed_certificate g (at_value b j) (at_value a j) (at_proof far j)).
  { intros j J. unfold far. apply flat_block_bound_correct; auto.
    - intros t I. unfold b,frozen. rewrite valuation_keys,map_app,pin_keys.
      destruct (in_dec Nat.eq_dec t pins) as [T|T].
      + apply in_or_app; right. apply in_or_app; now left.
      + apply in_or_app; left. now apply retained_spec.
    - intros t T. rewrite <- Outside; [now apply value_outside|intro I; exact (T (KeptKeys t I))].
    - intros r I. unfold at_proof. rewrite row_lookup by assumption.
      unfold premise. destruct (among (name r) pins) eqn:E.
      + apply among_spec in E.
        assert (V : at_value a (name r) = at_value b (name r)).
        { apply Outside; intro C; apply retained_spec in C as [_ C]; contradiction. }
        rewrite <- V. pose proof (@inferred_direction g rs env r Unique Closed Scope I) as H.
        pose proof (@directed_expr_certificate g (rhs r) a b near Ca Cb NearAll) as W.
        destruct g; cbn [directed_certificate] in *; apply trans_correct; now apply certifies_as_perm.
      + apply inferred_direction; auto. unfold kept,without_keys; apply filter_In.
        rewrite E; auto. }
  specialize (Near k K). specialize (Far k (KeptKeys k K)).
  destruct g; cbn [fst snd directed_certificate] in *; auto.
Qed.

Lemma among_remove_same pins x k : x <> k ->
  among k (remove Nat.eq_dec x pins) = among k pins.
Proof.
  intro N; destruct (among k pins) eqn:E.
  - apply among_spec,in_in_remove; [congruence|now apply among_spec].
  - apply Bool.not_true_iff_false; intro I.
    apply among_spec,in_remove in I as [I _]. apply among_spec in I. congruence.
Qed.

Lemma among_remove_self pins x : among x (remove Nat.eq_dec x pins) = false.
Proof.
  apply Bool.not_true_iff_false; intro I. apply among_spec,in_remove in I as [_ I].
  contradiction.
Qed.

Lemma forget_frozen_key rs pins x : ~ In x (map name rs) ->
  without_keys (remove Nat.eq_dec x pins) rs = without_keys pins rs.
Proof.
  intro F. unfold without_keys. apply filter_ext_in. intros r R.
  rewrite among_remove_same; [reflexivity|]. intros ->; apply F. now apply in_map.
Qed.

Lemma pinned_lookup pins a env k :
  at_value (values_of pins a ++ env) k = if among k pins then at_value a k else at_value env k.
Proof.
  unfold at_value at 1. destruct (among k pins) eqn:E.
  - apply among_spec in E. rewrite lookup_present by now rewrite pin_keys.
    now apply lookup_tabulate.
  - rewrite lookup_missing; [reflexivity|]. rewrite pin_keys.
    intro I; apply among_spec in I; congruence.
Qed.

Lemma freeze_head_env pins a a' env x : among x pins = true -> same_values a a' ->
  same_values (values_of pins a ++ env)
              (values_of (remove Nat.eq_dec x pins) a' ++ (x,at_value a x)::env).
Proof.
  intros X A k; rewrite !pinned_lookup.
  destruct (Nat.eq_dec x k) as [<-|N].
  - rewrite X,among_remove_self. cbn [at_value get]. now rewrite Nat.eqb_refl.
  - rewrite among_remove_same by exact N.
    destruct (among k pins); [apply A|]. cbn [at_value get].
    assert ((k =? x) = false) by (apply Nat.eqb_neq; congruence). now rewrite H.
Qed.

Theorem pin_exact_homogeneous g rs env pins :
  NoDup (map name rs) -> Forall row_closed rs ->
  Forall (fun r => even_rank r = g) rs -> closed_values env ->
  forall k, In k (map name (without_keys pins rs)) ->
  let a := value rs env k in
  let b := value (without_keys pins rs) (values_of pins (valuation rs env)++env) k in
  entailment_certificate a b (at_proof (fst (pin_exact_many rs env pins)) k) /\
  entailment_certificate b a (at_proof (snd (pin_exact_many rs env pins)) k).
Proof.
  revert env pins; induction rs as [|r rs IH]; intros env pins N R Sign C k K; [contradiction|].
  cbv zeta. cbn [pin_exact_many].
  set (x := name r).
  set (old := valuation (r::rs) env).
  set (kept := without_keys pins (r::rs)).
  set (new := valuation kept (values_of pins old++env)).
  change (In k (map name kept)) in K.
  destruct (forallb (fun j => formula_eqb (at_value old j) (at_value new j)) (map name kept)) eqn:E.
  - apply forallb_forall with (x:=k) in E; [|exact K]. apply formula_eqb_spec in E.
    cbn [fst snd]. unfold at_proof. rewrite lookup_tabulate by exact K.
    change (entailment_certificate (at_value old k) (at_value new k) (identity_on (at_value old k)) /\
            entailment_certificate (at_value new k) (at_value old k) (identity_on (at_value old k))).
    rewrite <- E. split; apply identity_correct; now apply closed_value.
  - inversion N as [|? ? Fresh ND]; subst.
    inversion R as [|? ? Cr Rtail]; subst.
    inversion Sign as [|z zs Sg Stail]; subst z zs.
    destruct (among x pins) eqn:X.
    + set (a_env := (x,at_value old x)::env).
      set (old_tail := valuation rs a_env).
      assert (A : same_values old old_tail) by (intro j; apply valuation_cons; auto using closed_values_env).
      assert (C' : closed_values a_env).
      { apply closed_values_prepend; [exact (@closed_value (r::rs) env x C)|exact C]. }
      assert (Kept : kept = without_keys (remove Nat.eq_dec x pins) rs).
      { unfold kept. rewrite forget_frozen_key by exact Fresh. unfold without_keys.
        cbn [filter]. fold x. now rewrite X. }
      assert (Caps : Forall row_closed kept).
      { rewrite Kept. apply Forall_forall; intros z I. apply filter_In in I as [I _].
        now apply Forall_forall with (x:=z) in Rtail. }
      assert (D : same_values new (valuation (without_keys (remove Nat.eq_dec x pins) rs)
                 (values_of (remove Nat.eq_dec x pins) old_tail++a_env))).
      { unfold new. rewrite <- Kept. apply valuation_same; [exact Caps|].
        now apply freeze_head_env. }
      change (entailment_certificate (at_value old k) (at_value new k)
                    (at_proof (fst (pin_exact_many rs a_env (remove Nat.eq_dec x pins))) k) /\
              entailment_certificate (at_value new k) (at_value old k)
                    (at_proof (snd (pin_exact_many rs a_env (remove Nat.eq_dec x pins))) k)).
      rewrite A,D. apply IH; auto. now rewrite <- Kept.
    + assert (T : forallb (fun z => Bool.eqb (even_rank r) (even_rank z)) rs = true).
      { apply forallb_forall. intros z I. apply Forall_forall with (x:=z) in Stail; [|exact I].
        now rewrite Sg,Stail,Bool.eqb_reflx. }
      rewrite T. apply pin_block_correct; auto. now rewrite Sg.
Qed.

Print Assumptions pin_block_correct.
Print Assumptions pin_exact_homogeneous.
