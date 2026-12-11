(** Constructive comparison between a hierarchy and a finite copy of it. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Substitution EquationTerms CompileEquations ProofBuild ProofBuildCorrect
  EquationSolverCorrect EquationBlockCorrect WitnessEquations WitnessPin WitnessBlocks.
Import ListNotations.
Set Implicit Arguments.

Fixpoint formula_index a fs :=
  match fs with
  | [] => 0
  | b::fs => if formula_eqb a b then 0 else S (formula_index a fs)
  end.

Lemma formula_index_present a fs : In a fs -> nth_error fs (formula_index a fs) = Some a.
Proof.
  induction fs as [|b fs IH]; [contradiction|]. cbn [formula_index].
  destruct (formula_eqb a b) eqn:E.
  - apply formula_eqb_spec in E as ->. reflexivity.
  - intros [<-|I]; [now rewrite formula_eqb_refl in E|now apply IH].
Qed.

Definition aggregate (g : bool) (fs : list formula) := if g then join_list fs else meet_list fs.

Lemma aggregate_closed g fs : closed_seq fs = true -> scoped 0 (aggregate g fs) = true.
Proof. destruct g; [apply join_list_closed|apply meet_list_closed]. Qed.

Definition aggregate_member g a fs (I : In a fs) (C : closed_seq fs = true) :
  Directed g a (aggregate g fs).
Proof.
  destruct g.
  - exists (join_inj fs (formula_index a fs)). apply join_inj_correct; [now apply formula_index_present|exact C].
  - exists (meet_proj fs (formula_index a fs)). apply meet_proj_correct; [now apply formula_index_present|exact C].
Defined.

Fixpoint map_members {A B} (xs : list A) : (forall x, In x xs -> B) -> list B :=
  match xs with
  | [] => fun _ => []
  | a::xs => fun f => f a (or_introl eq_refl) :: map_members xs (fun x I => f x (or_intror I))
  end.

Lemma map_members_forall2 {A B} (R : A -> B -> Prop) xs f :
  (forall x I, R x (f x I)) -> Forall2 R xs (@map_members A B xs f).
Proof. revert f; induction xs; cbn [map_members]; constructor; auto. Qed.

Definition aggregate_bound g a fs (C : scoped 0 a = true)
    (P : forall b, In b fs -> Directed g b a) : Directed g (aggregate g fs) a.
Proof.
  set (ps := map_members fs (fun b I => proj1_sig (P b I))).
  destruct g.
  - exists (reorder [dual (join_list fs);a] (join_from fs a ps)).
    apply reorder_correct,join_from_correct; [exact C|].
    unfold ps; apply map_members_forall2. intros x I; apply certifies_as_perm; exact (proj2_sig (P x I)).
  - exists (reorder [dual a;meet_list fs] (meet_into a fs ps)).
    apply reorder_correct,meet_into_correct; [exact C|].
    unfold ps; apply map_members_forall2. intros x I; apply certifies_as_perm; exact (proj2_sig (P x I)).
Defined.

Lemma renamed_evaluation pi e t : constants_closed e ->
  eval_expr (rename_expr pi e) t = eval (fun k => at_value t (pi k)) (encode [] e).
Proof.
  induction e; intro C; cbn [rename_expr encode constants_closed] in *.
  { unfold eval_expr,eval. cbn [encode]. now rewrite !subst_env_id. }
  { change (eval (at_value t) (FVar (pi k)) = eval (fun i => at_value t (pi i)) (FVar k)).
    now rewrite !eval_var. }
  all: destruct C as [C D]; specialize (IHe1 C); specialize (IHe2 D);
    unfold eval_expr,eval in *; cbn [rename_expr encode subst_env]; now rewrite IHe1,IHe2.
Qed.

Definition Projected g pi s t := forall k, Directed g (at_value s (pi k)) (at_value t k).

Definition project_expression g pi e s t (R : constants_closed e)
    (S : closed_values s) (T : closed_values t) (P : Projected g pi s t) :
    Directed g (eval_expr (rename_expr pi e) s) (eval_expr e t).
Proof.
  rewrite (renamed_evaluation pi e s R). unfold eval_expr.
  set (src := fun k => at_value s (pi k)).
  assert (C : closed_env src) by (intro k; now apply closed_values_env).
  destruct g.
  - exists (map_ent (encode [] e) src (at_value t) (fun k => proj1_sig (P k))).
    apply map_ent_correct; auto using closed_values_env. intros k _. exact (proj2_sig (P k)).
  - exists (map_ent (encode [] e) (at_value t) src (fun k => proj1_sig (P k))).
    apply map_ent_correct; auto using closed_values_env. intros k _. exact (proj2_sig (P k)).
Defined.

Definition CopyEquivalence pi s t := (Projected true pi s t * Projected false pi s t)%type.
Definition matches_outside pi s t rows :=
  forall k, ~ In k (map name rows) -> at_value t k = at_value s (pi k).

Record copied_block (pi : nat -> nat) := {
  original_block : list row;
  duplicate_block : list row;
  greatest_block : bool;
  original_sign : Forall (fun r => even_rank r = greatest_block) original_block;
  duplicate_sign : Forall (fun r => even_rank r = greatest_block) duplicate_block;
  member_projects : forall k, In k (map name duplicate_block) <-> In (pi k) (map name original_block);
  rhs_projects : forall r, In r duplicate_block ->
    rename_expr pi (rhs r) = rhs (lookup_row original_block (pi (name r)))
}.

Lemma lookup_row_name rs k : NoDup (map name rs) -> In k (map name rs) -> name (lookup_row rs k) = k.
Proof. intros N I; apply in_map_iff in I as [r [<- I]]. now rewrite lookup_row_hit. Qed.

Lemma closed_tabulated_env ks s env : (forall k, scoped 0 (s k) = true) -> closed_values env ->
  closed_values (tabulate ks s++env).
Proof. intros C E; apply Forall_app; split; [apply tabulate_closed; auto|exact E]. Qed.

Lemma projected_parameters pi (b : copied_block pi) rs env env' v :
  matches_outside pi env env' (duplicate_block b++rs) ->
  matches_outside pi (tabulate (map name (original_block b)) v++env)
      (tabulate (map name (duplicate_block b)) (fun k => v (pi k))++env') rs.
Proof.
  intros P k K.
  destruct (in_dec Nat.eq_dec k (map name (duplicate_block b))) as [I|I].
  - rewrite !tabulate_at; [reflexivity|now apply member_projects|exact I].
  - rewrite !tabulate_outside; [|now rewrite <- (@member_projects _ b k)|exact I].
    apply P. rewrite map_app,in_app_iff. tauto.
Qed.

Definition fibre_values pi rs vals k :=
  map (fun r => at_value vals (name r)) (fibre rs pi k).

Lemma fibre_values_closed pi rs vals k : closed_values vals ->
  closed_seq (fibre_values pi rs vals k) = true.
Proof.
  intro C. apply closed_forall. intros f I. apply in_map_iff in I as [r [<- _]].
  now apply closed_values_env.
Qed.

Lemma fibre_value_member pi rs vals r : In r rs ->
  In (at_value vals (name r)) (fibre_values pi rs vals (pi (name r))).
Proof.
  intro I. apply in_map_iff. exists r; split; [reflexivity|].
  unfold fibre. apply filter_In. now rewrite Nat.eqb_refl.
Qed.

Definition in_image {X} (f : X -> formula) xs v (I : In v (map f xs)) :
  {x | In x xs /\ f x = v}.
Proof.
  destruct (find (fun x => formula_eqb (f x) v) xs) as [x|] eqn:S.
  - exists x. apply find_some in S as [S V]. split; [exact S|now apply formula_eqb_spec].
  - exfalso. apply in_map_iff in I as [x [<- I]].
    pose proof (@find_none _ _ _ S _ I) as K. cbn beta in K. now rewrite formula_eqb_refl in K.
Defined.

Definition directed_flip g a b : Directed g a b -> Directed (negb g) b a.
Proof. now destruct g. Defined.

Definition copy_direction g pi s t : CopyEquivalence pi s t -> Projected g pi s t.
Proof. destruct g; [apply fst|apply snd]. Defined.

Definition both_directions g pi s t : Projected g pi s t -> Projected (negb g) pi s t ->
  CopyEquivalence pi s t.
Proof. destruct g; intros P Q; [exact (P,Q)|exact (Q,P)]. Defined.

Definition directed_tabulate g ks f h env (E : closed_values env)
    (D : forall k, In k ks -> Directed g (f k) (h k)) :
  DirectedValues g (tabulate ks f++env) (tabulate ks h++env).
Proof.
  intro j. destruct (in_dec Nat.eq_dec j ks) as [I|I].
  - rewrite !tabulate_at by exact I. exact (D j I).
  - rewrite !tabulate_outside by exact I. apply directed_id,closed_values_env,E.
Defined.

Definition copy_block_solutions pi (block : copied_block pi) rs ts env env' :
  NoDup (map name (original_block block++rs)) -> NoDup (map name (duplicate_block block++ts)) ->
  Forall row_closed (original_block block++rs) -> Forall row_closed (duplicate_block block++ts) ->
  closed_values env -> closed_values env' -> matches_outside pi env env' (duplicate_block block++ts) ->
  (forall s t, closed_values s -> closed_values t -> matches_outside pi s t ts ->
    CopyEquivalence pi (valuation rs s) (valuation ts t)) ->
  CopyEquivalence pi (valuation (original_block block++rs) env) (valuation (duplicate_block block++ts) env').
Proof.
  intros No Nc Ro Rc E E' Outside Inner.
  set (os := original_block block) in *.
  set (cs := duplicate_block block) in *.
  set (g := greatest_block block).
  set (O := valuation (os++rs) env).
  set (C := valuation (cs++ts) env').
  assert (Co : closed_values O) by now apply valuation_closed.
  assert (Cc : closed_values C) by now apply valuation_closed.
  assert (NO : NoDup (map name os)) by (rewrite map_app in No; now apply NoDup_app_remove_r in No).
  assert (NT : NoDup (map name ts)) by (rewrite map_app in Nc; now apply NoDup_app_remove_l in Nc).
  assert (RT : Forall row_closed ts) by now apply Forall_app in Rc as [_ Rc].
  set (os_env := fun f => tabulate (map name os) f++env).
  set (cs_env := fun f => tabulate (map name cs) f++env').
  set (orig := fun f => valuation rs (os_env f)).
  set (copied := fun f => valuation ts (cs_env f)).
  set (dup := fun (f : nat -> formula) j => f (pi j)).
  assert (Oscope : forall f, (forall k, scoped 0 (f k) = true) -> closed_values (os_env f))
    by (intros f F; now apply closed_tabulated_env).
  assert (Cscope : forall f, (forall k, scoped 0 (f k) = true) -> closed_values (cs_env f))
    by (intros f F; now apply closed_tabulated_env).
  assert (Cdup : forall f, (forall k, scoped 0 (f k) = true) -> closed_values (cs_env (dup f)))
    by (intros f F; apply Cscope; intro j; apply F).
  assert (Ix : forall f, (forall k, scoped 0 (f k) = true) ->
      CopyEquivalence pi (orig f) (copied (dup f))).
  { intros f F. apply Inner; auto.
    exact (@projected_parameters pi block ts env env' f Outside). }
  assert (SpecialO : same_values (orig (at_value O)) O) by now apply specialize_block_solution.
  assert (SpecialC : same_values (copied (at_value C)) C) by now apply specialize_block_solution.
  set (Q := copied (dup (at_value O))).
  assert (Qclose : closed_values Q) by (apply valuation_closed,Cdup; now apply closed_values_env).
  assert (OQ : CopyEquivalence pi O Q).
  { pose proof (Ix (at_value O) (closed_values_env Co)) as [P R].
    split; intro j; rewrite <- (SpecialO (pi j)); [exact (P j)|exact (R j)]. }
  assert (Rhs : forall r, In r cs -> constants_closed (rhs r)).
  { intros r I. apply Forall_forall with (x:=r) in Rc; [exact Rc|apply in_or_app; auto]. }
  assert (Projects : forall r, In r cs -> In (pi (name r)) (map name os)).
  { intros r I. apply (@member_projects _ block),in_map,I. }
  assert (Image : forall r, In r cs -> In (lookup_row os (pi (name r))) os).
  { intros r I; now apply lookup_row_present,Projects. }
  assert (Projection_rhs : forall r, In r cs ->
      rename_expr pi (rhs r) = rhs (lookup_row os (pi (name r)))) by exact (@rhs_projects _ block).
  assert (Near : forall j, In j (map name cs) -> Directed g (at_value O (pi j)) (at_value C j)).
  { apply (@simultaneous_bound g cs ts env' (dup (at_value O)) Nc Rc (duplicate_sign block) E');
      [intros; now apply closed_values_env|].
    intros r I. set (r0 := lookup_row os (pi (name r))).
    assert (InR : In r0 os) by now apply Image.
    assert (R0 : row_closed r0).
    { apply Forall_forall with (x:=r0) in Ro; [exact Ro|apply in_or_app; auto]. }
    assert (Named : name r0 = pi (name r)) by now apply lookup_row_name,Projects.
    assert (Step := @directed_unfold g (os++rs) env r0 No (in_or_app _ _ _ (or_introl InR)) R0 E).
    fold O in Step. unfold value in Step. fold O in Step. rewrite Named in Step.
    eapply directed_trans; [exact Step|].
    pose proof (@project_expression g pi (rhs r) O Q (Rhs r I) Co Qclose (copy_direction g OQ)) as X.
    now rewrite (Projection_rhs r I) in X. }
  set (fib := fibre_values pi cs C).
  set (m := fun j => aggregate g (fib j)).
  assert (Mclose : forall k, scoped 0 (m k) = true) by
    (intro j; apply aggregate_closed; now apply fibre_values_closed).
  set (U := orig m).
  set (V := copied (dup m)).
  assert (CU : closed_values U) by (apply valuation_closed; now apply Oscope).
  assert (CV : closed_values V) by (apply valuation_closed; now apply Cdup).
  pose proof (Ix m Mclose) as UV.
  assert (Cmember : forall k, In k (map name cs) -> Directed g (at_value C k) (m (pi k))).
  { intros k I. apply aggregate_member; [|now apply fibre_values_closed].
    apply in_map_iff in I as [r [<- I]]. now apply fibre_value_member. }
  assert (CVdir : DirectedValues g C V).
  { intro j. rewrite <- (SpecialC j).
    apply (@directed_params g ts (cs_env (at_value C)) (cs_env (dup m)) NT RT).
    - exact (Cscope _ (closed_values_env Cc)).
    - now apply Cdup.
    - now apply directed_tabulate. }
  assert (FarOuter : forall k, In k (map name os) -> Directed g (m k) (at_value O k)).
  { apply (@simultaneous_bound g os rs env m No Ro (original_sign block) E); auto.
    intros r I. apply aggregate_bound; [now apply eval_expr_closed|].
    intros f F. destruct (@in_image row (fun z => at_value C (name z)) (fibre cs pi (name r)) f F) as [z [Z <-]].
    apply filter_In in Z as [Z K]. apply Nat.eqb_eq in K.
    assert (S : rhs r = rename_expr pi (rhs z)).
    { now rewrite (Projection_rhs z Z),K,lookup_row_hit. }
    pose proof (@directed_unfold g (cs++ts) env' z Nc (in_or_app _ _ _ (or_introl Z)) (Rhs z Z) E') as Unfold.
    eapply directed_trans; [exact Unfold|].
    eapply directed_trans; [exact (@directed_expression g (rhs z) C V Cc CV CVdir)|].
    rewrite S.
    pose proof (@project_expression (negb g) pi (rhs z) U V (Rhs z Z) CU CV (copy_direction (negb g) UV)) as X.
    destruct g; exact X. }
  assert (Far : forall k, In k (map name cs) -> Directed (negb g) (at_value O (pi k)) (at_value C k)).
  { intros j I. apply directed_flip. eapply directed_trans; [now apply Cmember|].
    apply FarOuter. now apply (@member_projects _ block). }
  assert (Everywhere : forall sign,
      (forall j, In j (map name cs) -> Directed sign (at_value O (pi j)) (at_value C j)) ->
      Projected sign pi O C).
  { intros sign P j. eapply directed_trans; [exact (copy_direction sign OQ j)|].
    rewrite <- (SpecialC j).
    apply (@directed_params sign ts (cs_env (dup (at_value O))) (cs_env (at_value C)) NT RT).
    - exact (Cdup _ (closed_values_env Co)).
    - exact (Cscope _ (closed_values_env Cc)).
    - now apply directed_tabulate. }
  exact (@both_directions g pi O C (Everywhere g Near) (Everywhere (negb g) Far)).
Defined.

Definition original_rows pi (bs : list (copied_block pi)) := flat_map (@original_block pi) bs.
Definition duplicate_rows pi (bs : list (copied_block pi)) := flat_map (@duplicate_block pi) bs.

Definition copy_solutions pi (bs : list (copied_block pi)) env env' :
  NoDup (map name (original_rows bs)) -> NoDup (map name (duplicate_rows bs)) ->
  Forall row_closed (original_rows bs) -> Forall row_closed (duplicate_rows bs) ->
  closed_values env -> closed_values env' -> matches_outside pi env env' (duplicate_rows bs) ->
  CopyEquivalence pi (valuation (original_rows bs) env) (valuation (duplicate_rows bs) env').
Proof.
  revert env env'. induction bs as [|b bs IH]; intros env env' No Nc Ro Rc E E' M.
  - change (CopyEquivalence pi env env'). split; intro j; rewrite (M j ltac:(intros []));
      now apply directed_id,closed_values_env.
  - change (CopyEquivalence pi (valuation (original_block b++original_rows bs) env)
       (valuation (duplicate_block b++duplicate_rows bs) env')).
    apply copy_block_solutions; auto.
    intros s t S T Outside. apply IH; auto.
    + change (NoDup (map name (original_block b++original_rows bs))) in No.
      rewrite map_app in No. now apply NoDup_app_remove_l in No.
    + change (NoDup (map name (duplicate_block b++duplicate_rows bs))) in Nc.
      rewrite map_app in Nc. now apply NoDup_app_remove_l in Nc.
    + change (Forall row_closed (original_block b++original_rows bs)) in Ro.
      now apply Forall_app in Ro as [_ Ro].
    + change (Forall row_closed (duplicate_block b++duplicate_rows bs)) in Rc.
      now apply Forall_app in Rc as [_ Rc].
Defined.

Print Assumptions copy_block_solutions.
Print Assumptions copy_solutions.
