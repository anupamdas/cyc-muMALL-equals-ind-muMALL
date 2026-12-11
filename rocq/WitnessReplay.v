(** Formula equations for the proof-producing persistence compiler.
    The key in each role's system is the vertex itself. Stopped equations
    become constant rows and keep their names and priority. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation Sorting.Sorted.
Require Import Kernel Substitution CompileEquations ProofBuild ProofBuildCorrect EquationSolverCorrect
  EquationBlockCorrect EquationPinCorrect PersistenceCompiler WitnessEquations WitnessPin WitnessBlocks WitnessCopy
  WitnessCoinduction.
Import ListNotations.
Set Implicit Arguments.

Record arena_rows (a : arena) := {
  arena_nodes : list nat;
  port_targets : forall e, In e (ports a) -> In (target e) arena_nodes;
  arena_role_names : NoDup (roles a);
  role_rows : nat -> list row;
  role_rows_unique : forall r, NoDup (map name (role_rows r));
  role_rows_closed : forall r, Forall row_closed (role_rows r);
  role_rows_present : forall v r, In v (map name (role_rows r)) <-> present a v r = true;
  role_rows_in_nodes : forall r v, In v (map name (role_rows r)) -> In v arena_nodes;
  role_row_priority : forall r k, In k (role_rows r) -> rank k = priority a (name k) r;
  role_rows_ordered : forall r, StronglySorted (fun z w => rank z < rank w) (role_rows r)
}.

Section Replay.
Context {a : arena} (data : arena_rows a).

Definition coordinates v := filter (present a v) (roles a).

Lemma coordinate_present v r : In r (coordinates v) <-> In r (roles a) /\ present a v r = true.
Proof. apply filter_In. Qed.

Definition base_value r v := value (role_rows data r) [] v.
Definition base_row r v := lookup_row (role_rows data r) v.

Definition replace_inactive live f z :=
  if member (name z) live then z else Row (name z) (rank z) (Constant (f (name z))).

Definition systems_at live f r := map (replace_inactive live (f r)) (role_rows data r).
Definition values_at live f r := valuation (systems_at live f r) [].

Lemma replace_inactive_name live f z : name (replace_inactive live f z) = name z.
Proof. unfold replace_inactive. now destruct (member (name z) live). Qed.

Lemma replace_inactive_rank live f z : rank (replace_inactive live f z) = rank z.
Proof. unfold replace_inactive. now destruct (member (name z) live). Qed.

Lemma systems_at_names live f r : map name (systems_at live f r) = map name (role_rows data r).
Proof. unfold systems_at; rewrite map_map. rewrite (map_ext _ name (replace_inactive_name live (f r))). reflexivity. Qed.

Lemma systems_at_unique live f r : NoDup (map name (systems_at live f r)).
Proof. rewrite systems_at_names; apply role_rows_unique. Qed.

Lemma systems_at_closed live f r :
  (forall r v, scoped 0 (f r v) = true) -> Forall row_closed (systems_at live f r).
Proof.
  intros C; unfold systems_at. apply Forall_map,Forall_forall. intros z Z.
  unfold replace_inactive. destruct (member (name z) live); [|apply C].
  exact ((proj1 (Forall_forall _ _) (role_rows_closed data r)) z Z).
Qed.

Lemma systems_at_row live f r v : present a v r = true ->
  In (replace_inactive live (f r) (base_row r v)) (systems_at live f r) /\ name (base_row r v) = v.
Proof.
  intro P. apply (role_rows_present data) in P.
  split.
  - apply in_map. apply lookup_row_present; [apply role_rows_unique|exact P].
  - apply lookup_row_name; [apply role_rows_unique|exact P].
Qed.

Lemma systems_at_constant live f r v :
  (forall r v, scoped 0 (f r v) = true) -> present a v r = true -> ~ In v live ->
  at_value (values_at live f r) v = f r v.
Proof.
  intros C P NotLive. destruct (@systems_at_row live f r v P) as [I Key].
  set (z := replace_inactive live (f r) (base_row r v)) in *.
  assert (Z : name z = v) by (unfold z; now rewrite replace_inactive_name,Key).
  change (value (systems_at live f r) [] v = f r v).
  rewrite <- Z at 1.
  refine (@constant_coordinate (systems_at live f r) [] z (f r v)
     (systems_at_unique live f r) (@systems_at_closed live f r C) (Forall_nil _) I _ (C r v)).
  unfold z,replace_inactive. rewrite Key. destruct (member v live) eqn:L; [|reflexivity].
  apply member_spec in L; contradiction.
Qed.

Record frame := {
  active_nodes : list nat;
  stopped_formula : nat -> nat -> formula;
  stopped_scope : forall r v, scoped 0 (stopped_formula r v) = true;
  recover : forall r v, option
    (Arrow (at_value (values_at active_nodes stopped_formula r) v) (base_value r v))
}.

Definition matrix p r := systems_at (active_nodes p) (stopped_formula p) r.
Definition current p r := values_at (active_nodes p) (stopped_formula p) r.
Definition component p r v := at_value (current p r) v.
Definition proof_at p v := Derivation (map (fun r => component p r v) (coordinates v)).
Definition row_output vals r v := eval_expr (rhs (base_row r v)) (vals r).
Definition local_goal vals v := Derivation (map (fun r => row_output vals r v) (coordinates v)).

Lemma current_closed p r : closed_values (current p r).
Proof. apply valuation_closed. constructor. Qed.

Lemma matrix_closed p r : Forall row_closed (matrix p r).
Proof. apply systems_at_closed,stopped_scope. Qed.

Definition frozen_nodes p xs := filter (fun k => negb (member k xs)) (active_nodes p).
Definition exact_constants p xs r v :=
  if member v (frozen_nodes p xs) then component p r v else stopped_formula p r v.

Lemma exact_constants_closed p xs r v : scoped 0 (exact_constants p xs r v) = true.
Proof.
  unfold exact_constants. destruct (member v (frozen_nodes p xs)).
  - apply closed_values_env,current_closed.
  - apply stopped_scope.
Qed.

Lemma frozen_nodes_spec p xs v :
  member v (frozen_nodes p xs) = member v (active_nodes p) && negb (member v xs).
Proof.
  apply eq_true_iff_eq. rewrite member_spec,andb_true_iff,member_spec. apply filter_In.
Qed.

Lemma exact_matrix p xs r : incl xs (active_nodes p) ->
  systems_at xs (exact_constants p xs) r = fix_many (frozen_nodes p xs) (current p r) (matrix p r).
Proof.
  intros Incl. rewrite fix_many_rows. unfold matrix,systems_at. rewrite map_map.
  apply map_ext; intro z. rewrite replace_inactive_name,replace_inactive_rank.
  change (replace_inactive xs (exact_constants p xs r) z =
     if member (name z) (frozen_nodes p xs)
     then Row (name z) (rank z) (Constant (component p r (name z)))
     else replace_inactive (active_nodes p) (stopped_formula p r) z).
  unfold exact_constants,replace_inactive. rewrite frozen_nodes_spec.
  destruct (member (name z) xs) eqn:X, (member (name z) (active_nodes p)) eqn:Y; try reflexivity.
  apply member_spec in X. specialize (Incl _ X). now apply member_spec in Incl; rewrite Incl in Y.
Qed.

Definition exact_comparison p xs (S : incl xs (active_nodes p)) r :
  Equivalence (current p r) (values_at xs (exact_constants p xs) r).
Proof.
  unfold values_at at 1. rewrite exact_matrix by exact S.
  apply freeze_many_solution; [apply systems_at_unique|apply matrix_closed|constructor].
Defined.

Definition included (xs ys : list nat) : {incl xs ys}+{~ incl xs ys}.
Proof.
  destruct (forallb (fun x => member x ys) xs) eqn:E.
  - left. intros x I. apply member_spec. now apply forallb_forall with (x:=x) in E.
  - right. intro H. assert (Q : forallb (fun x => member x ys) xs = true).
    { apply forallb_forall; intros x I; apply member_spec,H,I. }
    congruence.
Defined.

Definition exact_recover p xs r v : option (Arrow (at_value (values_at xs (exact_constants p xs) r) v) (base_value r v)).
Proof.
  destruct (included xs (active_nodes p)) as [S|S]; [|exact None].
  exact (option_map (fun q => arrow_trans (snd (@exact_comparison p xs S r) v) q) (recover p r v)).
Defined.

Definition stop_exact p xs : frame :=
  @Build_frame xs (exact_constants p xs) (exact_constants_closed p xs) (exact_recover p xs).

Definition from_exact_frame p xs (S : incl xs (active_nodes p)) v :
  proof_at (stop_exact p xs) v -> proof_at p v.
Proof.
  pose proof (@rewrite_derivations nat (coordinates v) _ _ []
    (fun r _ => snd (@exact_comparison p xs S r) v)) as W.
  now rewrite !app_nil_r in W.
Defined.

Definition to_exact_frame p xs (S : incl xs (active_nodes p)) v :
  proof_at p v -> proof_at (stop_exact p xs) v.
Proof.
  pose proof (@rewrite_derivations nat (coordinates v) _ _ []
    (fun r _ => fst (@exact_comparison p xs S r) v)) as W.
  now rewrite !app_nil_r in W.
Defined.

Definition ready p v := In v (arena_nodes data) /\ forall e r,
  In e (ports a) -> source e = v -> In r (coordinates (target e)) -> continues a r e = false ->
  exists w, recover p r (target e) = Some w.

Definition admissible_frame p := incl (active_nodes p) (arena_nodes data) /\
  forall v, In v (active_nodes p) -> ready p v.

Lemma exact_ready p xs (S : incl xs (active_nodes p)) v :
  ready p v -> ready (stop_exact p xs) v.
Proof.
  intros [I Ready]. split; [exact I|]. intros e r E V R C.
  destruct (Ready e r E V R C) as [w W].
  change (exists w', exact_recover p xs r (target e) = Some w').
  unfold exact_recover. destruct (included xs (active_nodes p)) as [F|F]; [|contradiction].
  rewrite W. eexists; reflexivity.
Qed.

Lemma exact_admissible_frame p xs :
  admissible_frame p -> incl xs (active_nodes p) -> admissible_frame (stop_exact p xs).
Proof.
  intros [Nodes Known] S. split; [intros v I; now apply Nodes,S|].
  intros v I. apply exact_ready; [exact S|now apply Known,S].
Qed.

Definition port_rule := forall v, In v (arena_nodes data) ->
  forall vals : nat -> table formula, (forall r, closed_values (vals r)) ->
  (forall e, In e (ports a) -> source e = v ->
      Derivation (map (fun r => at_value (vals r) (target e)) (coordinates (target e)))) ->
  (forall e r, In e (ports a) -> source e = v -> In r (coordinates (target e)) -> continues a r e = false ->
      Arrow (at_value (vals r) (target e)) (base_value r (target e))) ->
  local_goal vals v.

Definition local_frame (infer : port_rule) p v (Ready : ready p v) :
  (forall e, In e (ports a) -> source e = v -> proof_at p (target e)) -> local_goal (current p) v.
Proof.
  destruct Ready as [I R]. intro D. apply infer; [exact I|apply current_closed|exact D|].
  intros e r E V P C. specialize (R e r E V P C).
  destruct (recover p r (target e)) as [w|]; [exact w|].
  exfalso; destruct R as [w R]; discriminate.
Defined.

Definition fold_component p v r (I : In v (active_nodes p)) (Present : present a v r = true) :
  Arrow (row_output (current p) r v) (component p r v).
Proof.
  destruct (@systems_at_row (active_nodes p) (stopped_formula p) r v Present) as [Here Key].
  unfold replace_inactive in Here. apply member_spec in I. rewrite Key,I in Here.
  assert (C : row_closed (base_row r v)).
  { exact ((proj1 (Forall_forall _ _) (matrix_closed p r)) (base_row r v) Here). }
  pose proof (snd (@arrow_unfold (matrix p r) [] (base_row r v)
                     (systems_at_unique _ _ _) Here C (Forall_nil _))) as W.
  now rewrite Key in W.
Defined.

Definition active_unfold p v (I : In v (active_nodes p)) : local_goal (current p) v -> proof_at p v.
Proof.
  assert (W : forall r, In r (coordinates v) -> Arrow (row_output (current p) r v) (component p r v)).
  { intros r R. apply coordinate_present in R as [_ R]. now apply fold_component. }
  pose proof (@rewrite_derivations _ (coordinates v) _ _ [] W) as D. now rewrite !app_nil_r in D.
Defined.

Definition initial_constants (_ _ : nat) := FZero.

Lemma initial_matrix r : systems_at (arena_nodes data) initial_constants r = role_rows data r.
Proof.
  unfold systems_at. transitivity (map (fun z => z) (role_rows data r)); [|apply map_id].
  apply map_ext_in; intros z Z. unfold replace_inactive.
  assert (M : member (name z) (arena_nodes data) = true).
  { apply member_spec. apply (role_rows_in_nodes data r). now apply in_map. }
  now rewrite M.
Qed.

Definition initial_recovery r v :
  Arrow (at_value (values_at (arena_nodes data) initial_constants r) v) (base_value r v).
Proof. unfold values_at. rewrite initial_matrix. apply arrow_id,closed_value. constructor. Defined.

Definition initial_rows_frame : frame :=
  @Build_frame (arena_nodes data) initial_constants (fun _ _ => eq_refl)
       (fun r v => Some (initial_recovery r v)).

Lemma initial_admissible_frame : admissible_frame initial_rows_frame.
Proof. split; [apply incl_refl|]. intros v I. split; [exact I|]. intros. eexists; reflexivity. Qed.

Definition context_except p z r := map (fun q => component p q z) (drop r (coordinates z)).
Definition coinvariant p z r := dual (par_list (context_except p z r)).

Lemma context_except_closed p z r : closed_seq (context_except p z r) = true.
Proof.
  apply closed_forall. intros f I. apply in_map_iff in I as [q [<- _]].
  apply closed_values_env,current_closed.
Qed.

Lemma coinvariant_closed p z r : scoped 0 (coinvariant p z r) = true.
Proof. unfold coinvariant. rewrite scoped_dual. apply par_list_closed,context_except_closed. Qed.

Lemma drop_subset v xs : incl (drop v xs) xs.
Proof. intros w W; now apply in_drop in W as [W _]. Qed.

Definition coin_constants p z r q v :=
  if (q =? r) && (v =? z) then coinvariant p z r
  else exact_constants p (drop z (active_nodes p)) q v.

Lemma coin_constants_closed p z r q v : scoped 0 (coin_constants p z r q v) = true.
Proof. unfold coin_constants. destruct (_ && _); auto using coinvariant_closed,exact_constants_closed. Qed.

Lemma coin_other p z r q : q <> r ->
  systems_at (drop z (active_nodes p)) (coin_constants p z r) q = matrix (stop_exact p (drop z (active_nodes p))) q.
Proof.
  intro N. unfold matrix,stop_exact; cbn [active_nodes stopped_formula].
  unfold systems_at. apply map_ext; intro w. unfold replace_inactive,coin_constants.
  apply Nat.eqb_neq in N. now rewrite N.
Qed.

Lemma old_stops_unchanged p xs q v : ~ In v (active_nodes p) -> exact_constants p xs q v = stopped_formula p q v.
Proof.
  intro N. unfold exact_constants. rewrite frozen_nodes_spec. destruct (member v (active_nodes p)) eqn:E; [|reflexivity].
  apply member_spec in E; contradiction.
Qed.

Lemma coin_boundary_value p z r q v : present a v q = true ->
  v <> z -> ~ In v (active_nodes p) ->
  at_value (values_at (drop z (active_nodes p)) (coin_constants p z r) q) v = component p q v.
Proof.
  intros P N O. unfold component,current. rewrite !systems_at_constant; auto using coin_constants_closed,stopped_scope.
  - unfold coin_constants. apply Nat.eqb_neq in N. rewrite N,andb_false_r. now apply old_stops_unchanged.
  - intro I; now apply in_drop in I as [I _].
Qed.

Definition coin_recover p z r q v : option
  (Arrow (at_value (values_at (drop z (active_nodes p)) (coin_constants p z r) q) v) (base_value q v)).
Proof.
  destruct (Nat.eq_dec q r) as [Q|Q].
  - destruct (Nat.eq_dec v z) as [V|V]; [exact None|].
    destruct (in_dec Nat.eq_dec v (active_nodes p)) as [A|A]; [exact None|].
    destruct (Bool.bool_dec (present a v q) true) as [P|P]; [|exact None].
    rewrite (@coin_boundary_value p z r q v P V A). exact (recover p q v).
  - unfold values_at. rewrite coin_other by exact Q.
    exact (recover (stop_exact p (drop z (active_nodes p))) q v).
Defined.

Lemma cast_some {A : Type} (F : A -> Set) {x y : A} (E : x = y) (w : F y) :
  exists w', eq_rec_r (fun t => option (F t)) (Some w) E = Some w'.
Proof. destruct E; exists w; reflexivity. Qed.

Definition stop_coin p z r : frame :=
  @Build_frame (drop z (active_nodes p)) (coin_constants p z r) (coin_constants_closed p z r) (coin_recover p z r).

Lemma coin_frame_ready p z r v (Win : winning_role a (active_nodes p) z r) :
  In v (active_nodes p) -> ready p v -> ready (stop_coin p z r) v.
Proof.
  intros I [N Ready]. split; [exact N|]. intros e q E V Q C.
  change (exists w, coin_recover p z r q (target e) = Some w).
  unfold coin_recover. destruct (Nat.eq_dec q r) as [<-|Ne].
  - assert (Out : ~ In (target e) (active_nodes p)).
    { intro H. assert (Source : In (source e) (active_nodes p)) by now rewrite V.
      pose proof (@winner_continues a (active_nodes p) z q Win e (conj E (conj Source H))) as U.
      congruence. }
    destruct (Nat.eq_dec (target e) z) as [Same|D].
    { exfalso; apply Out. rewrite Same. exact (winner_vertex Win). }
    destruct (in_dec Nat.eq_dec (target e) (active_nodes p)); [contradiction|].
    assert (P : present a (target e) q = true) by (apply coordinate_present in Q; tauto).
    destruct (Bool.bool_dec (present a (target e) q) true); [|contradiction].
    destruct (Ready e q E V Q C) as [w W]. rewrite W. apply (@cast_some formula (fun f => Arrow f (base_value q (target e)))).
  - pose proof (@exact_ready p (drop z (active_nodes p)) (drop_subset _ _) v (conj N Ready)) as [_ Old].
    specialize (Old e q E V Q C). destruct Old as [w W].
    lazymatch goal with |- exists _, ?lhs = Some _ =>
      lazymatch lhs with context [recover ?f q (target e)] => rewrite W end
    end.
    apply (@cast_some (list row) (fun rs => Arrow (at_value (valuation rs []) (target e)) (base_value q (target e)))).
Qed.

Lemma coin_admissible_frame p z r : admissible_frame p -> winning_role a (active_nodes p) z r ->
  admissible_frame (stop_coin p z r).
Proof.
  intros [N A] Win. split.
  - intros v V; apply N. exact (@drop_subset z (active_nodes p) v V).
  - intros v V. pose proof (@drop_subset z (active_nodes p) v V) as I.
    apply coin_frame_ready; auto.
Qed.

Lemma coin_at_stop p z r q : present a z q = true -> In z (active_nodes p) ->
  component (stop_coin p z r) q z = if q =? r then coinvariant p z r else component p q z.
Proof.
  intros P I. unfold component at 1; unfold current,stop_coin; cbn [active_nodes stopped_formula].
  rewrite systems_at_constant; auto using coin_constants_closed.
  - unfold coin_constants. rewrite Nat.eqb_refl,andb_true_r.
    unfold exact_constants. rewrite frozen_nodes_spec,(proj2 (member_spec _ _) I).
    assert (D : member z (drop z (active_nodes p)) = false).
    { apply not_true_iff_false; rewrite member_spec,in_drop; tauto. }
    now rewrite D.
  - rewrite in_drop; tauto.
Qed.

Lemma drop_one_permutation r xs : NoDup xs -> In r xs -> Permutation xs (r::drop r xs).
Proof.
  induction xs as [|v xs IH]; [contradiction|].
  intros N I. inversion N as [|? ? Distinct Tail]; subst. cbn [drop filter].
  destruct (r =? v) eqn:E.
  - apply Nat.eqb_eq in E as ->. constructor. unfold drop.
    replace (filter (fun x => negb (v =? x)) xs) with xs; [reflexivity|].
    rewrite <- (filter_true xs) at 1. apply filter_ext_in. intros x X.
    symmetry. apply negb_true_iff,Nat.eqb_neq. intro F; subst; contradiction.
  - apply Nat.eqb_neq in E. destruct I as [I|I]; [congruence|].
    transitivity (v::r::drop r xs); [constructor; now apply IH|apply perm_swap].
Qed.

Lemma role_at_winner p z r : winning_role a (active_nodes p) z r -> In r (coordinates z).
Proof. intro W; apply coordinate_present; split; [exact (winner_name W)|exact (winner_present W)]. Qed.

Lemma remaining_roles p z r : winning_role a (active_nodes p) z r ->
  Permutation (coordinates z) (r::drop r (coordinates z)).
Proof. intros W; apply drop_one_permutation; [apply NoDup_filter; exact (arena_role_names data)|exact (@role_at_winner p z r W)]. Qed.

Definition coin_identity_frame p z r (Win : winning_role a (active_nodes p) z r) : proof_at (stop_coin p z r) z.
Proof.
  unfold proof_at. apply exchange_derivation with
    (g:=map (fun q => component (stop_coin p z r) q z) (r::drop r (coordinates z))).
  { apply Permutation_map. symmetry; exact (@remaining_roles p z r Win). }
  cbn [map]. rewrite coin_at_stop by (try apply (winner_present Win); apply (winner_vertex Win)).
  rewrite Nat.eqb_refl.
  replace (map (fun q => component (stop_coin p z r) q z) (drop r (coordinates z)))
    with (context_except p z r).
  - exists (par_identity (context_except p z r)). apply par_identity_correct,context_except_closed.
  - unfold context_except. apply map_ext_in; intros q Q. apply in_drop in Q as [Q D].
    apply coordinate_present in Q as [_ P]. rewrite coin_at_stop by (try exact P; apply (winner_vertex Win)).
    apply Nat.eqb_neq in D. now rewrite D.
Defined.

Definition coin_boundary_frame p z r v (N : v <> z) (Out : ~ In v (active_nodes p)) :
  proof_at p v -> proof_at (stop_coin p z r) v.
Proof.
  unfold proof_at. assert (E : map (fun q => component (stop_coin p z r) q v) (coordinates v) =
        map (fun q => component p q v) (coordinates v)).
  { apply map_ext_in; intros q Q. apply coordinate_present in Q as [_ P].
    exact (@coin_boundary_value p z r q v P N Out). }
  now rewrite E.
Defined.

Record row_position k rs := {
  before_row : list row;
  chosen_row : row;
  after_row : list row;
  row_position_list : rs = before_row++chosen_row::after_row;
  chosen_name : name chosen_row = k
}.

Definition choose_row k rs (I : In k (map name rs)) : row_position k rs.
Proof.
  induction rs as [|z zs IH]; [contradiction|]. cbn [map] in I.
  destruct (Nat.eq_dec (name z) k) as [K|K].
  - exact (@Build_row_position k (z::zs) [] z zs eq_refl K).
  - assert (J : In k (map name zs)) by (destruct I; congruence).
    destruct (IH J) as [before u after E H].
    apply (@Build_row_position k (z::zs) (z::before) u after); [|exact H].
    cbn [app]; now rewrite <- E.
Defined.

Lemma earlier_rank pre row0 tail : StronglySorted (fun v w => rank v < rank w) (pre++row0::tail) ->
  forall v, In v pre -> rank v < rank row0.
Proof.
  induction pre as [|u pre IH]; [intros _ _ []|]. cbn [app]; intros S v [<-|I];
    inversion S as [|? ? Rest First]; subst.
  - apply Forall_forall with (x:=row0) in First; [exact First|]. apply in_or_app; now right; left.
  - now apply IH.
Qed.

Lemma inactive_before_winner p z r pre row0 tail (Win : winning_role a (active_nodes p) z r) :
  role_rows data r = pre++row0::tail -> name row0 = z ->
  forall v, In v pre -> ~ In (name v) (active_nodes p).
Proof.
  intros R Z v I A.
  assert (S : StronglySorted (fun v w => rank v < rank w) (pre++row0::tail)) by
    (rewrite <- R; apply role_rows_ordered).
  assert (V : In v (role_rows data r)) by (rewrite R; apply in_or_app; now left).
  assert (Z0 : In row0 (role_rows data r)) by (rewrite R; apply in_or_app; right; now left).
  assert (P : present a (name v) r = true) by (apply (role_rows_present data),in_map,V).
  pose proof (@winner_min a (active_nodes p) z r Win (name v) A P) as Min.
  pose proof (@earlier_rank pre row0 tail S v I) as Lt.
  rewrite (@role_row_priority a data r v V),(@role_row_priority a data r row0 Z0),Z in Lt. lia.
Qed.

Lemma coin_unselected_row p z r w : name w <> z ->
  replace_inactive (drop z (active_nodes p)) (coin_constants p z r r) w =
  replace_inactive (active_nodes p) (stopped_formula p r) w.
Proof.
  intro N.
  assert (B : member (name w) (drop z (active_nodes p)) = member (name w) (active_nodes p)).
  { apply eq_true_iff_eq. rewrite !member_spec,in_drop; tauto. }
  unfold replace_inactive. rewrite B. destruct (member (name w) (active_nodes p)) eqn:M; [reflexivity|].
  unfold coin_constants; apply Nat.eqb_neq in N; rewrite N,andb_false_r,old_stops_unchanged; [reflexivity|].
  intro C. apply member_spec in C. congruence.
Qed.

Lemma coin_choice_matrices p z r pre row0 tail : In z (active_nodes p) ->
  role_rows data r = pre++row0::tail -> name row0 = z ->
  let before := map (replace_inactive (active_nodes p) (stopped_formula p r)) pre in
  let after := map (replace_inactive (active_nodes p) (stopped_formula p r)) tail in
  matrix p r = before++row0::after /\
  matrix (stop_coin p z r) r = before++Row z (rank row0) (Constant (coinvariant p z r))::after.
Proof.
  intros I Layout Key before after.
  assert (N : ~ In z (map name (pre++tail))).
  { pose proof (role_rows_unique data r) as ND. rewrite Layout,map_app in ND; cbn [map] in ND.
    rewrite Key in ND. rewrite map_app. eapply NoDup_remove_2; exact ND. }
  assert (Else : forall w, In w (pre++tail) -> name w <> z).
  { intros w W E; apply N; rewrite <- E; now apply in_map. }
  split.
  - unfold matrix,systems_at. rewrite Layout,map_app. cbn [map]. fold before after.
    unfold replace_inactive at 1. apply member_spec in I. now rewrite Key,I.
  - unfold matrix,stop_coin,systems_at; cbn [active_nodes stopped_formula].
    rewrite Layout,map_app. cbn [map].
    assert (B : map (replace_inactive (drop z (active_nodes p)) (coin_constants p z r r)) pre = before).
    { apply map_ext_in. intros w W. apply coin_unselected_row,Else,in_or_app; auto. }
    assert (A : map (replace_inactive (drop z (active_nodes p)) (coin_constants p z r r)) tail = after).
    { apply map_ext_in. intros w W. apply coin_unselected_row,Else,in_or_app; auto. }
    rewrite A,B. unfold replace_inactive at 1. rewrite Key.
    assert (D : member z (drop z (active_nodes p)) = false) by
      (apply not_true_iff_false; rewrite member_spec,in_drop; tauto).
    unfold coin_constants. now rewrite D,!Nat.eqb_refl.
Qed.

Definition fold_other_after_coin p z r q (K : In z (active_nodes p)) (Ne : q <> r)
    (P : present a z q = true) : Arrow (row_output (current (stop_coin p z r)) q z) (component p q z).
Proof.
  eapply arrow_trans; [|exact (@fold_component p z q K P)].
  unfold row_output. apply (@arrow_expression (rhs (base_row q z)) _ _ (current_closed _ _) (current_closed _ _)).
  unfold current,stop_coin; cbn [active_nodes stopped_formula]. unfold values_at at 1.
  rewrite coin_other by exact Ne.
  exact (snd (@exact_comparison p (drop z (active_nodes p)) (drop_subset _ _) q)).
Defined.

Definition finish_coin p z r (Win : winning_role a (active_nodes p) z r) :
  local_goal (current (stop_coin p z r)) z -> proof_at p z.
Proof.
  intro D. pose proof (winner_vertex Win) as Z.
  assert (K : In z (map name (role_rows data r))) by (apply (role_rows_present data); exact (winner_present Win)).
  destruct (@choose_row z (role_rows data r) K) as [pre row0 tail Layout Key].
  set (c := coinvariant p z r).
  set (before := map (replace_inactive (active_nodes p) (stopped_formula p r)) pre).
  set (after := map (replace_inactive (active_nodes p) (stopped_formula p r)) tail).
  destruct (@coin_choice_matrices p z r pre row0 tail Z Layout Key) as [Old New]. fold before after c in Old,New.
  assert (R0 : In row0 (role_rows data r)) by (rewrite Layout; apply in_or_app; right; now left).
  assert (Base : base_row r z = row0).
  { unfold base_row; rewrite <- Key. apply lookup_row_hit; [apply role_rows_unique|exact R0]. }
  assert (Rank : even_rank row0 = true).
  { unfold even_rank. rewrite (@role_row_priority a data r row0 R0),Key. exact (winner_even Win). }
  assert (Prefix : Forall constant_row before).
  { apply Forall_map,Forall_forall. intros w W.
    pose proof (@inactive_before_winner p z r pre row0 tail Win Layout Key w W) as H.
    unfold replace_inactive. destruct (member (name w) (active_nodes p)) eqn:In;
      [apply member_spec in In; contradiction|].
    exists (stopped_formula p r (name w)). split; [reflexivity|apply stopped_scope]. }
  set (env := constant_parameters before []).
  assert (E : closed_values env) by (apply constant_parameters_closed; [exact Prefix|constructor]).
  assert (Scope : scoped 0 c = true) by apply coinvariant_closed.
  assert (OldValues : same_values (current p r) (valuation (row0::after) env)).
  { unfold current,values_at. change (same_values (valuation (matrix p r) []) (valuation (row0::after) env)).
    rewrite Old. apply specialize_constant_prefix; auto.
    - rewrite <- Old; apply systems_at_unique.
    - rewrite <- Old; apply matrix_closed.
    - constructor. }
  assert (NewValues : same_values (current (stop_coin p z r) r) (valuation after ((z,c)::env))).
  { unfold current,values_at. change (same_values (valuation (matrix (stop_coin p z r) r) []) (valuation after ((z,c)::env))).
    set (stop := Row z (rank row0) (Constant c)) in New.
    assert (C : same_values (valuation (matrix (stop_coin p z r) r) []) (valuation (stop::after) env)).
    { rewrite New. apply specialize_constant_prefix; auto.
      - rewrite <- New; apply systems_at_unique.
      - rewrite <- New; apply matrix_closed.
      - constructor. }
    intro j. rewrite (C j).
    assert (N : NoDup (map name (stop::after))).
    { apply NoDup_app_remove_l with (l:=map name before). rewrite <- map_app,<- New. apply systems_at_unique. }
    assert (R : Forall row_closed after).
    { pose proof (matrix_closed (stop_coin p z r) r) as S. rewrite New in S.
      apply Forall_app in S as [_ S]. now apply Forall_inv_tail in S. }
    rewrite (@valuation_cons stop after env N R (closed_values_env E) j).
    now rewrite (@constant_head_value stop after env c eq_refl Scope E). }
  assert (ClosedRows : Forall row_closed (row0::after)).
  { pose proof (matrix_closed p r) as C0. rewrite Old in C0. now apply Forall_app in C0 as [_ C0]. }
  assert (Names : NoDup (map name after)).
  { pose proof (systems_at_unique (active_nodes p) (stopped_formula p) r) as N.
    change (NoDup (map name (matrix p r))) in N. rewrite Old,map_app in N.
    apply NoDup_app_remove_l in N. now inversion N. }
  set (head := row_output (current (stop_coin p z r)) r z).
  set (sides := drop r (coordinates z)).
  set (g := context_except p z r).
  assert (G : closed_seq g = true) by apply context_except_closed.
  assert (D0 : Derivation (head::map (fun q => row_output (current (stop_coin p z r)) q z) sides)).
  { change (Derivation (map (fun q => row_output (current (stop_coin p z r)) q z) (r::sides))).
    eapply exchange_derivation; [apply Permutation_map; exact (@remaining_roles p z r Win)|exact D]. }
  assert (D1 : Derivation (head::g)).
  { apply exchange_derivation with (g:=g++[head]); [symmetry; apply perm_last|].
    unfold g,context_except. apply rewrite_derivations with (f:=fun q => row_output (current (stop_coin p z r)) q z).
    - intros q Q. apply in_drop in Q as [Q N]. apply coordinate_present in Q as [_ Q].
      now apply fold_other_after_coin.
    - eapply exchange_derivation; [apply perm_last|exact D0]. }
  assert (H : head = eval_expr (rhs row0) (valuation after ((name row0,c)::env))).
  { unfold head,row_output. rewrite Base,Key. now apply eval_expr_same. }
  rewrite H in D1.
  pose proof (@coinduction_at_head row0 after env g Names (Forall_inv_tail ClosedRows)
      (Forall_inv ClosedRows) E G Rank) as Solve.
  unfold proof_at. apply exchange_derivation with (g:=component p r z::g).
  - unfold g,context_except. change (Permutation (map (fun q => component p q z) (r::sides)) (map (fun q => component p q z) (coordinates z))).
    apply Permutation_map. symmetry; exact (@remaining_roles p z r Win).
  - unfold component. rewrite (OldValues z),<- Key at 1. apply Solve,D1.
Defined.

Definition witness_algebra (local : port_rule) : equation_algebra a :=
  {| Pins := frame;
     active := active_nodes;
     admissible := admissible_frame;
     Goal := proof_at;
     Rhs := fun p => local_goal (current p);
     exact_pin := stop_exact;
     exact_active := fun _ _ => eq_refl;
     exact_admissible := exact_admissible_frame;
     to_exact := to_exact_frame;
     from_exact := from_exact_frame;
     premises_ready := ready;
     active_ready := fun p v H => proj2 H v;
     local_rule := local_frame local;
     unfold_solution := active_unfold;
     coinvariant_pin := stop_coin;
     coin_active := fun _ _ _ => eq_refl;
     coin_admissible := coin_admissible_frame;
     coin_ready := fun p z r H Win =>
        @coin_frame_ready p z r z Win (winner_vertex Win) (proj2 H z (winner_vertex Win));
     coin_identity := coin_identity_frame;
     coin_boundary := coin_boundary_frame;
     coin_coinduction := finish_coin |}.

Definition replay_witness (local : port_rule) v
    (progress : finite_persistence a) (Entry : In v (arena_nodes data)) : proof_at initial_rows_frame v.
Proof.
  apply (@PersistenceCompiler.compile a (witness_algebra local) initial_rows_frame v progress initial_admissible_frame).
  - intros e E S T. exfalso. apply T. now apply port_targets.
  - exact Entry.
Defined.

End Replay.

Print Assumptions replay_witness.
