(** Proof certificates for varying fixed-point parameters and bounding
    a homogeneous block. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Substitution EquationTerms ProofBuild CompileEquations
               ProofBuildCorrect EquationSolverCorrect.
Import ListNotations.
Set Implicit Arguments.

Lemma uses_lift f : forall d k i,
  uses (d+k+i) (lift_free d k f) = uses (d+i) f.
Proof.
  induction f; intros d k j; cbn [uses lift_free]; try reflexivity;
    try solve [now rewrite (IHf1 d k j),(IHf2 d k j)];
    try solve [exact (IHf (S d) k j)].
  destruct (i <? d) eqn:E; cbn [uses].
  - apply Nat.ltb_lt in E.
    assert (D : (d+k+j =? i) = false) by (apply Nat.eqb_neq; lia).
    rewrite D. symmetry; apply Nat.eqb_neq; lia.
  - apply eq_true_iff_eq. rewrite !Nat.eqb_eq. split; lia.
Qed.

Lemma uses_plug f : forall d i xs,
  uses (d+length xs+i) f = false ->
  Forall (fun a => uses i a = false) xs ->
  uses (d+i) (plug d xs f) = false.
Proof.
  induction f; intros d j xs E X; cbn [uses plug] in *; try reflexivity;
    try solve [apply orb_false_iff in E as [L R];
               now rewrite (IHf1 _ _ _ L X),(IHf2 _ _ _ R X)];
    try solve [exact (IHf (S d) j xs E X)].
  destruct (i <? d) eqn:D.
  - cbn [uses]; apply Nat.ltb_lt in D; apply Nat.eqb_neq; lia.
  - destruct (nth_error xs (i-d)) eqn:T.
    + change (uses (0+d+j) (lift_free 0 d f) = false).
      rewrite uses_lift. apply Forall_forall with (x:=f) in X; [exact X|now apply nth_error_In in T].
    + cbn [uses]. apply Nat.ltb_ge in D. apply nth_error_None in T.
      apply Nat.eqb_neq in E. apply Nat.eqb_neq; lia.
Qed.

Lemma uses_scalar g b i : uses (S i) b = false ->
  uses i (scalar g b) = false.
Proof.
  intros E. unfold scalar. destruct (uses 0 b).
  - destruct (formula_eqb b (FVar 0)),g; exact E || reflexivity.
  - exact (@uses_plug b 0 i [FZero] E ltac:(repeat constructor)).
Qed.

Lemma optimized_support rs :
  forall i,
    Forall (fun sb => uses (length rs + i) (snd sb) = false) rs ->
    Forall (fun f => uses i f = false) (optimized_eliminate rs).
Proof.
  induction rs as [|[s b] rs IH]; intros i H; [constructor|].
  inversion H as [|x xs B R]; subst. cbn [snd] in B.
  cbn [optimized_eliminate].
  set (inner := optimized_eliminate rs).
  set (a := scalar s (plug 0 (rev inner) b)).
  assert (L : Forall (fun f => uses (S i) f = false) inner).
  { apply IH. replace (length rs+S i) with (length ((s,b)::rs)+i) by (cbn; lia).
    exact R. }
  assert (A : uses i a = false).
  { apply uses_scalar. change (uses (0+S i) (plug 0 (rev inner) b) = false).
    apply uses_plug.
    - unfold inner. rewrite length_rev,optimized_length. now rewrite Nat.add_succ_r.
    - now apply Forall_rev. }
  constructor; [exact A|].
  apply Forall_map. eapply Forall_impl; [|exact L].
  cbn. intros f E. exact (@uses_plug f 0 i [a] E ltac:(constructor; [exact A|constructor])).
Qed.

Lemma encode_bound ks a i :
  In i ks -> constants_closed a -> uses (length ks + i) (encode ks a) = false.
Proof.
  intros I C. induction a; cbn [encode constants_closed uses] in *.
  - eapply uses_scoped; [exact C|lia].
  - destruct (locate k ks) as [j|] eqn:L.
    + pose proof (@locate_some_index ks k j L). apply Nat.eqb_neq; lia.
    + apply locate_none in L. apply Nat.eqb_neq; intros E.
      replace k with i in L by lia. contradiction.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
  - destruct C; now rewrite IHa1,IHa2.
Qed.

Lemma open_bound_index rs i :
  Forall row_closed rs -> In i (map name rs) ->
  Forall (fun f => uses i f = false) (solve_open rs).
Proof.
  intros P I. unfold solve_open. rewrite solve_open_context_eliminate,app_nil_r.
  apply optimized_support.
  unfold encode_rows. rewrite length_map.
  apply Forall_map. apply Forall_forall.
  intros r R; cbn [snd].
  replace (length rs) with (length (rev (map name rs))) by now rewrite length_rev,length_map.
  apply encode_bound.
  - exact (@Permutation_in _ _ _ i (Permutation_rev (map name rs)) I).
  - now apply Forall_forall with (x:=r) in P.
Qed.

Definition closed_values (t : table formula) :=
  Forall (fun kv => scoped 0 (snd kv) = true) t.

Lemma closed_values_env t : closed_values t -> closed_env (at_value t).
Proof.
  intro D; induction D as [|[k v] ts V T IH]; intro i; cbn [at_value get]; auto.
  now destruct (i =? k).
Qed.

Lemma solve_closed rs env : closed_env (at_value env) -> closed_values (solve rs env).
Proof.
  intro E. unfold closed_values,solve. apply Forall_map,Forall_forall.
  intros [k f] _. cbn. apply scoped_env,E.
Qed.

Lemma valuation_closed rs env : closed_values env -> closed_values (valuation rs env).
Proof.
  intro C; unfold valuation,closed_values. apply Forall_app; split; [|exact C].
  apply solve_closed,closed_values_env,C.
Qed.

Lemma lookup_missing {X} (t : table X) (d : X) env k :
  ~ In k (map fst t) -> get d (t++env) k = get d env k.
Proof.
  induction t as [|[i x] t IH]; [reflexivity|].
  cbn [map fst app get]. intro E. destruct (k =? i) eqn:K.
  - apply Nat.eqb_eq in K as ->. exfalso; apply E; now left.
  - apply IH. intro H; apply E; now right.
Qed.

Lemma lookup_present {X} (t : table X) (d : X) env k :
  In k (map fst t) -> get d (t++env) k = get d t k.
Proof.
  induction t as [|[i x] t IH]; [contradiction|].
  cbn [map fst app get]. intros [<-|I].
  - now rewrite Nat.eqb_refl.
  - destruct (k =? i); [reflexivity|now apply IH].
Qed.

Lemma lookup_point {X} (t : table X) k :
  In k (map fst t) ->
  exists x, In (k,x) t /\ forall Y (f : X -> Y) (d : Y) env,
    get d (map (fun '(i,y) => (i,f y)) t++env) k = f x.
Proof.
  induction t as [|[i x] t IH]; [contradiction|].
  cbn [map fst]. intros E. destruct (Nat.eq_dec k i) as [->|N].
  - exists x; split; [now left|]. intros Y f d env.
    cbn [map app get]. now rewrite Nat.eqb_refl.
  - destruct E as [E|E]; [congruence|].
    destruct (IH E) as [y [I H]]. exists y; split; [now right|].
    intros Y f d env. cbn [map app get]; apply Nat.eqb_neq in N. now rewrite N.
Qed.

Lemma lookup_tabulate {X} (f : nat -> X) d ks k :
  In k ks -> get d (map (fun j => (j,f j)) ks) k = f k.
Proof.
  induction ks as [|j ks IH]; [contradiction|].
  intros [<-|I]; cbn [map get]; [now rewrite Nat.eqb_refl|].
  destruct (k =? j) eqn:E; [now apply Nat.eqb_eq in E as ->|now apply IH].
Qed.

Lemma open_keys rs : map fst (open_table rs) = map name rs.
Proof. unfold open_table; apply zip_keys; now rewrite length_map,open_length. Qed.

Lemma open_member rs k f : In (k,f) (open_table rs) -> In f (solve_open rs).
Proof.
  unfold open_table. intro I. apply in_combine_r in I; exact I.
Qed.

Definition evidence_correct s t h k :=
  entailment_certificate (at_value s k) (at_value t k) (evidence s t h k).

Lemma evidence_same s t h k :
  closed_env (at_value s) -> at_value s k = at_value t k -> evidence_correct s t h k.
Proof.
  intros E K. unfold evidence_correct,evidence. rewrite <- K, formula_eqb_refl.
  now apply identity_correct.
Qed.

Lemma evidence_from s t h k :
  closed_env (at_value s) ->
  entailment_certificate (at_value s k) (at_value t k) (at_proof h k) ->
  evidence_correct s t h k.
Proof.
  intros E P. unfold evidence_correct,evidence.
  destruct (formula_eqb (at_value s k) (at_value t k)) eqn:K; [|exact P].
  apply formula_eqb_spec in K. rewrite <- K. now apply identity_correct.
Qed.

Lemma map_values_correct rs s t w k :
  Forall row_closed rs -> closed_env (at_value s) -> closed_env (at_value t) ->
  (forall i, ~ In i (map name rs) ->
     entailment_certificate (at_value s i) (at_value t i) (w i)) ->
  In k (map name rs) ->
  entailment_certificate (value rs s k) (value rs t k) (at_proof (map_values rs s t w) k).
Proof.
  intros Closed S T W K.
  rewrite <- open_keys in K.
  destruct (lookup_point (open_table rs) k K) as [f [F L]].
  unfold value,valuation,solve,map_values,at_proof,at_value at 1 2.
  change (entailment_certificate
    (get FZero (map (fun '(k,b) => (k,eval (at_value s) b)) (open_table rs)++s) k)
    (get FZero (map (fun '(k,b) => (k,eval (at_value t) b)) (open_table rs)++t) k)
    (get bad_tree (map (fun '(k,b) => (k,map_ent b (at_value s) (at_value t) w))
                 (open_table rs)) k)).
  rewrite !L.
  pose proof (L tree (fun b => map_ent b (at_value s) (at_value t) w) bad_tree []) as M.
  rewrite app_nil_r in M. rewrite M.
  apply map_ent_correct; try assumption. intros i U. apply W. intro N.
  pose proof (@open_bound_index rs i Closed N) as A.
  apply Forall_forall with (x:=f) in A; [congruence|].
  now apply open_member with (k:=k).
Qed.

Lemma compose_tables_correct ks a b c p q i :
  In i ks -> evidence_correct a b p i -> evidence_correct b c q i ->
  entailment_certificate (at_value a i) (at_value c i)
    (at_proof (compose_tables ks a b c p q) i).
Proof.
  intros I P Q; unfold at_proof,compose_tables.
  rewrite lookup_tabulate by exact I.
  apply trans_correct; now apply certifies_as_perm.
Qed.

Lemma subst_env_support f : forall d u v,
  (forall i, uses (d+i) f = true -> u i = v i) ->
  subst_env d u f = subst_env d v f.
Proof.
  induction f; intros d u v E; cbn [subst_env]; try reflexivity;
    try solve [f_equal; [apply IHf1|apply IHf2]; intros j J; apply E; cbn [uses]; now rewrite J,?orb_true_r];
    try solve [f_equal; apply (IHf (S d)); intros j J; now apply E].
  destruct (i <? d) eqn:D; [reflexivity|].
  apply E. apply Nat.ltb_ge in D. cbn [uses]. apply Nat.eqb_eq; lia.
Qed.

Definition same_values s t := forall i, at_value s i = at_value t i.

Lemma eval_expr_same a s t : same_values s t -> eval_expr a s = eval_expr a t.
Proof. apply subst_env_ext. Qed.

Lemma value_outside rs env k : ~ In k (map name rs) -> value rs env k = at_value env k.
Proof.
  intro N. unfold value,valuation,at_value. apply lookup_missing. now rewrite solve_keys.
Qed.

Lemma valuation_same_outside rs s t :
  Forall row_closed rs ->
  (forall k, ~ In k (map name rs) -> at_value s k = at_value t k) ->
  forall i, In i (map name rs) -> value rs s i = value rs t i.
Proof.
  intros R E i I.
  assert (K : In i (map fst (open_table rs))) by now rewrite open_keys.
  destruct (@lookup_point formula (open_table rs) i K) as [f [F L]].
  unfold value,valuation,solve,at_value.
  rewrite !L. apply subst_env_support.
  intros j J. cbn in J. apply E. intro N.
  pose proof (@open_bound_index rs j R N) as A.
  apply Forall_forall with (x:=f) in A; [congruence|].
  now apply open_member with (k:=i).
Qed.

Lemma valuation_same rs s t :
  Forall row_closed rs -> same_values s t ->
  same_values (valuation rs s) (valuation rs t).
Proof.
  intros R E i. change (value rs s i = value rs t i).
  destruct (in_dec Nat.eq_dec i (map name rs)) as [I|N].
  - now apply valuation_same_outside.
  - now rewrite !value_outside.
Qed.

Lemma closed_value rs env i : closed_values env -> scoped 0 (value rs env i) = true.
Proof. intros C. apply closed_values_env,valuation_closed,C. Qed.

Lemma closed_values_prepend k c env :
  scoped 0 c = true -> closed_values env -> closed_values ((k,c)::env).
Proof. intros C E; now constructor. Qed.

Lemma valuation_inner pre inner env :
  NoDup (map name (pre++inner)) -> Forall row_closed (pre++inner) ->
  closed_values env ->
  same_values (valuation inner (valuation (pre++inner) env)) (valuation (pre++inner) env).
Proof.
  revert env; induction pre as [|r pre IH]; intros env N R C.
  - cbn [app] in *. intro k.
    destruct (in_dec Nat.eq_dec k (map name inner)) as [K|K].
    + apply valuation_same_outside; [exact R| |exact K].
      intros j J; exact (value_outside inner env j J).
    + exact (value_outside inner (valuation inner env) k K).
  - cbn [app] in *.
    inversion N as [|x xs N' ND]; subst.
    inversion R as [|x xs RC RR]; subst.
    assert (V : same_values (valuation (r::pre++inner) env)
                (valuation (pre++inner) ((name r,value (r::pre++inner) env (name r))::env))).
    { intro j; apply valuation_cons; auto using closed_values_env. }
    assert (RI : Forall row_closed inner) by (apply Forall_app in RR; tauto).
    intro k. rewrite (@valuation_same inner _ _ RI V k),V.
    apply IH; auto using closed_values_prepend,closed_value.
Qed.

Lemma lookup_redundant t env k : In k (map fst t) ->
  same_values (t ++ (k,at_value t k)::env) (t++env).
Proof.
  intro I; intros j.
  change (get FZero (t ++ (k,at_value t k)::env) j = get FZero (t++env) j).
  destruct (in_dec Nat.eq_dec j (map fst t)) as [J|J].
  - now rewrite !lookup_present.
  - rewrite !lookup_missing by exact J. cbn [get].
    destruct (j =? k) eqn:E; [apply Nat.eqb_eq in E as ->; contradiction|reflexivity].
Qed.

Definition directed_certificate (greatest : bool) a b p :=
  if greatest then entailment_certificate a b p else entailment_certificate b a p.
Definition directed_evidence (greatest : bool) s t h k :=
  if greatest then evidence_correct s t h k else evidence_correct t s h k.

Lemma directed_evidence_same g s t h k :
  closed_values s -> closed_values t -> at_value s k = at_value t k ->
  directed_evidence g s t h k.
Proof. destruct g; intros S T E; apply evidence_same; eauto using closed_values_env. Qed.

Lemma directed_evidence_from g s t h k :
  closed_values s -> closed_values t ->
  directed_certificate g (at_value s k) (at_value t k) (at_proof h k) ->
  directed_evidence g s t h k.
Proof. destruct g; intros S T E; apply evidence_from; eauto using closed_values_env. Qed.

Lemma directed_map_values g rs s t h i :
  Forall row_closed rs -> closed_values s -> closed_values t ->
  (forall j, ~ In j (map name rs) -> directed_evidence g s t h j) ->
  In i (map name rs) ->
  directed_certificate g (value rs s i) (value rs t i)
     (at_proof (if g then map_values rs s t (evidence s t h)
                     else map_values rs t s (evidence t s h)) i).
Proof.
  destruct g; intros R S T H K; apply map_values_correct;
    eauto using closed_values_env.
Qed.

Lemma expr_map_correct e s t w :
  closed_values s -> closed_values t ->
  (forall k, entailment_certificate (at_value s k) (at_value t k) (w k)) ->
  entailment_certificate (eval_expr e s) (eval_expr e t) (expr_map e s t w).
Proof.
  intros S T W. apply map_ent_correct; eauto using closed_values_env.
Qed.

Lemma block_bound_keys g rs inner env cand prem :
  map fst (block_bound g rs inner env cand prem) = map name rs.
Proof.
  destruct rs as [|r rs]; [reflexivity|]. cbn [block_bound map fst].
  destruct g; cbn [map fst]; unfold compose_tables; now rewrite map_map,map_id.
Qed.

Definition comparison_source inner env cand :=
  cand ++ valuation inner (cand++env).

Lemma comparison_closes inner env cand :
  closed_values env -> closed_values cand ->
  closed_values (comparison_source inner env cand).
Proof.
  intros E C; unfold comparison_source,closed_values.
  apply Forall_app; split; [exact C|].
  apply valuation_closed. now apply Forall_app.
Qed.

Lemma source_outside_inner inner env cand k :
  ~ In k (map name inner) ->
  at_value (comparison_source inner env cand) k = at_value (cand++env) k.
Proof.
  intro N. unfold comparison_source,valuation.
  unfold at_value.
  destruct (in_dec Nat.eq_dec k (map fst cand)) as [K|K].
  - now rewrite !lookup_present.
  - rewrite !lookup_missing by exact K.
    apply lookup_missing. now rewrite solve_keys.
Qed.

Lemma source_value_inner inner env cand k :
  Forall row_closed inner ->
  (forall i, In i (map name inner) -> ~ In i (map fst cand)) ->
  In k (map name inner) ->
  value inner (comparison_source inner env cand) k =
  at_value (comparison_source inner env cand) k.
Proof.
  intros R D K.
  rewrite (@valuation_same_outside inner _ (cand++env)) by
    (auto using source_outside_inner).
  unfold comparison_source,at_value,value. now rewrite lookup_missing by now apply D.
Qed.

Lemma source_same inner s t cand :
  Forall row_closed inner -> same_values (cand++s) (cand++t) ->
  same_values (comparison_source inner s cand) (comparison_source inner t cand).
Proof.
  intros R E i. unfold comparison_source,at_value.
  destruct (in_dec Nat.eq_dec i (map fst cand)) as [I|I].
  - now rewrite !lookup_present.
  - rewrite !lookup_missing by exact I. now apply valuation_same.
Qed.

Lemma source_at_candidate inner env cand k :
  In k (map fst cand) ->
  at_value (comparison_source inner env cand) k = at_value cand k.
Proof. unfold comparison_source,at_value; now apply lookup_present. Qed.

Lemma source_at_env inner env cand k :
  ~ In k (map name inner) ->
  (In k (map fst cand) -> at_value cand k = at_value env k) ->
  at_value (comparison_source inner env cand) k = at_value env k.
Proof.
  intros N E. rewrite source_outside_inner by exact N. unfold at_value at 1.
  destruct (in_dec Nat.eq_dec k (map fst cand)) as [K|K]; [rewrite lookup_present by exact K; exact (E K)|].
  now rewrite lookup_missing.
Qed.

Theorem block_bound_correct g block inner env cand prem :
  NoDup (map name (block++inner)) ->
  Forall row_closed (block++inner) ->
  Forall (fun z => even_rank z = g) block ->
  closed_values env -> closed_values cand ->
  incl (map name block) (map fst cand) ->
  (forall k, In k (map name inner) -> ~ In k (map fst cand)) ->
  (forall k, ~ In k (map name block) ->
             In k (map fst cand) -> at_value cand k = at_value env k) ->
  (forall r, In r block ->
     directed_certificate g (at_value cand (name r))
       (eval_expr (rhs r) (comparison_source inner env cand)) (at_proof prem (name r))) ->
  forall k, In k (map name block) ->
  directed_certificate g (at_value cand k) (value (block++inner) env k)
    (at_proof (block_bound g block inner env cand prem) k).
Proof.
  revert env; induction block as [|r block IH]; intros env ND R Sign E C Cover
    Disjoint Outside Prem k K; [contradiction|].
  cbn [app map] in ND,R,K,Cover,Outside,Prem.
  inversion ND as [|x tail Fresh Nt]; subst.
  inversion R as [|x tail Cr Rt]; subst.
  inversion Sign as [|z zs S St]; subst z zs; clear Sign.
  set (x := name r) in *.
  set (c := at_value cand x).
  set (y := (x,c)::env).
  set (tail := block++inner) in *.
  set (source := comparison_source inner env cand).
  set (midway := valuation tail y).
  set (all := valuation (r::tail) env).
  set (head := at_value all x).
  set (ending := (x,head)::env).
  set (ev := block_bound g block inner y cand prem).
  set (proof_m := if g then map_values inner source midway (evidence source midway ev)
                  else map_values inner midway source (evidence midway source ev)).
  assert (RI : Forall row_closed inner).
  { unfold tail in Rt; now apply Forall_app in Rt as [_ ?]. }
  assert (F : In x (map fst cand)) by (apply Cover; now left).
  assert (Cy : closed_values y).
  { apply closed_values_prepend; [apply closed_values_env,C|exact E]. }
  assert (Cs : closed_values source) by now apply comparison_closes.
  assert (Cm : closed_values midway) by now apply valuation_closed.
  assert (Ca : closed_values all) by now apply valuation_closed.
  assert (Ce : closed_values ending).
  { apply closed_values_prepend; [apply closed_values_env,Ca|exact E]. }
  assert (Mapped : map name tail = map name block ++ map name inner).
  { unfold tail. apply map_app. }
  assert (Sourced : same_values (comparison_source inner y cand) source).
  { apply source_same; [exact RI|]. now apply lookup_redundant. }
  assert (CAt : at_value source x = c) by now apply source_at_candidate.
  assert (MAt : at_value midway x = c).
  { unfold midway. change (value tail y x = c).
    rewrite value_outside by exact Fresh. unfold y,at_value; cbn [get]; now rewrite Nat.eqb_refl. }
  assert (Inherited : forall i, In i (map name block) ->
       directed_certificate g (at_value source i) (at_value midway i) (at_proof ev i)).
  {
    intros i I. unfold ev,midway,source.
    rewrite (@source_at_candidate inner env cand i) by (apply Cover; now right).
    apply IH; try assumption.
    - intros j L; apply Cover; now right.
    - intros j J L. unfold y,at_value at 2; cbn [get].
      destruct (j =? x) eqn:M.
      + now apply Nat.eqb_eq in M as ->.
      + apply Outside; [intros [<-|B]; [now rewrite Nat.eqb_refl in M|contradiction]|exact L].
    - intros z Z. rewrite (@eval_expr_same (rhs z) _ _ Sourced).
      apply Prem; now right.
  }
  assert (OutsideEq : forall i, ~ In i (map name inner) -> ~ In i (map name block) ->
      at_value source i = at_value midway i).
  {
    intros i I J. destruct (Nat.eq_dec i x) as [->|N].
    - now rewrite CAt,MAt.
    - unfold source,midway.
      rewrite (@source_at_env inner env cand i I).
      + change (at_value env i = value tail y i).
        rewrite value_outside by (rewrite Mapped,in_app_iff; tauto).
        unfold y,at_value; cbn [get]. apply Nat.eqb_neq in N. now rewrite N.
      + apply Outside. intros [L|L]; [apply N; symmetry|apply J]; exact L.
  }
  assert (Ev : forall i, ~ In i (map name inner) -> directed_evidence g source midway ev i).
  {
    intros i I. destruct (in_dec Nat.eq_dec i (map name block)) as [J|J].
    - apply directed_evidence_from; auto.
    - apply directed_evidence_same; auto.
  }
  assert (InnerProof : forall i, In i (map name inner) ->
       directed_certificate g (at_value source i) (at_value midway i) (at_proof proof_m i)).
  {
    intros i I. unfold proof_m.
    pose proof (@source_value_inner inner env cand i RI Disjoint I) as A.
    fold source in A. rewrite <- A.
    pose proof (@valuation_inner block inner y Nt Rt Cy i) as M.
    change (value inner midway i = at_value midway i) in M.
    rewrite <- M at 1.
    now apply directed_map_values.
  }
  assert (Comb : forall i, directed_evidence g source midway (ev++proof_m) i).
  {
    intro i. destruct (in_dec Nat.eq_dec i (map name inner)) as [I|I].
    - apply directed_evidence_from; auto.
      unfold at_proof at 1. rewrite lookup_missing by
        (unfold ev; rewrite block_bound_keys;
         intro J; apply (Disjoint i I),Cover; now right).
      now apply InnerProof.
    - destruct (in_dec Nat.eq_dec i (map name block)) as [J|J].
      + apply directed_evidence_from; auto.
        unfold at_proof at 1. rewrite lookup_present by (unfold ev; now rewrite block_bound_keys).
        now apply Inherited.
      + apply directed_evidence_same; auto.
  }
  set (u := eval_expr (rhs r) source).
  set (v := eval_expr (rhs r) midway).
  set (obligation := if g then trans c u v (at_proof prem x)
                         (expr_map (rhs r) source midway (evidence source midway (ev++proof_m)))
                    else trans v u c
                         (expr_map (rhs r) midway source (evidence midway source (ev++proof_m)))
                         (at_proof prem x)).
  set (step := infer_bound r tail env c obligation).
  assert (Bound : directed_certificate g c head step).
  {
    assert (H0 : directed_certificate g c u (at_proof prem x)).
    { apply Prem. now left. }
    assert (V : inst (head_body r tail env) c = v).
    {
      unfold v,midway,y. apply head_body_apply;
        auto using closed_values_env. exact (closed_values_env C x).
    }
    assert (Have : directed_certificate g c v obligation).
    {
      unfold obligation,u,v.
      destruct g; cbn [directed_certificate] in *; apply trans_correct;
        try (now apply certifies_as_perm);
        apply certifies_as_perm,expr_map_correct; assumption.
    }
    unfold step,head. change (directed_certificate g c (value (r::tail) env x)
                              (infer_bound r tail env c obligation)).
    pose proof (@infer_bound_correct r tail env c obligation
                     (closed_values_env C x) (closed_values_env E)) as Result.
    cbv zeta in Result. rewrite S,V in Result. apply Result.
    now destruct g; apply certifies_as_perm.
  }
  set (last := if g then map_values tail y ending (evidence y ending [(x,step)])
              else map_values tail ending y (evidence ending y [(x,step)])).
  assert (L : forall i, In i (map name tail) ->
     directed_certificate g (at_value midway i) (at_value all i) (at_proof last i)).
  {
    intros i I. unfold last,midway,all.
    rewrite (@valuation_cons r tail env ND Rt (closed_values_env E) i).
    change (directed_certificate g (value tail y i) (value tail ending i)
       (at_proof (if g then map_values tail y ending (evidence y ending [(x,step)])
                       else map_values tail ending y (evidence ending y [(x,step)])) i)).
    apply directed_map_values; auto.
    intros j J. destruct (Nat.eq_dec j x) as [->|N].
    - apply directed_evidence_from; auto. unfold y,ending,at_value at 1 2.
      unfold at_proof. cbn [get]. now rewrite Nat.eqb_refl.
    - apply directed_evidence_same; auto. unfold y,ending,at_value at 1 2.
      cbn [get]. apply Nat.eqb_neq in N. now rewrite N.
  }
  cbn [block_bound]. fold x c y tail source midway all ev proof_m u v obligation step ending last.
  destruct K as [<-|K].
  - unfold at_proof. cbn [get]. now rewrite Nat.eqb_refl.
  - unfold at_proof at 1. cbn [get].
    assert (B : (k =? x) = false).
    { apply Nat.eqb_neq; intros <-; apply Fresh. rewrite Mapped,in_app_iff; auto. }
    rewrite B.
    change (directed_certificate g (at_value cand k) (at_value all k)
      (at_proof (if g then compose_tables (map name block) source midway all ev last
                      else compose_tables (map name block) all midway source last ev) k)).
    rewrite <- (@source_at_candidate inner env cand k) by (apply Cover; now right).
    destruct g; cbn [directed_certificate].
    + apply compose_tables_correct; auto.
      * apply directed_evidence_from with (g:=true); auto.
      * apply directed_evidence_from with (g:=true); auto.
        apply L. now rewrite Mapped,in_app_iff; auto.
    + apply compose_tables_correct; auto.
      * apply directed_evidence_from with (g:=false); auto.
        apply L. now rewrite Mapped,in_app_iff; auto.
      * apply directed_evidence_from with (g:=false); auto.
Qed.

Print Assumptions block_bound_correct.
