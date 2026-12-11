(** Read the right-hand sides as a local sequent inference. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Substitution MaskSyntax MaskingSchedule ParityMonitor MarkedProfiles Transfer
  CompileEquations EquationBlockCorrect ProofBuildCorrect PersistenceCompiler
  WitnessEquations WitnessPin WitnessTerminal WitnessReplay WitnessLocal WitnessCoinduction WitnessPorts
  WitnessCharts WitnessTags WitnessRaw WitnessCompareGraph WitnessArena WitnessRouting WitnessRoleRows
  WitnessPortInput.
Import ListNotations.
Set Implicit Arguments.

Definition orient_expr (neg : bool) e := if neg then dual_expr e else e.
Definition orient_formula (neg : bool) f := if neg then dual f else f.

Definition scalar_rhs G B s neg (x : nat -> formula) :=
  let e := equation_at G (site s) in
  if nonempty s then
    match label e with
    | CFin (RTensor _) =>
        (if Bool.eqb (owns s) neg then FPar else FTensor) (x 0) (x 1)
    | CFin RWith =>
        (if Bool.eqb (owns s) neg then FPlus else FWith) (x 0) (x 1)
    | CNu | CFin RMu =>
        match unfolded e with
        | Some a => match assigned B a with
          | Some b => if owns s then (if neg then FTensor (dual b) else FPar b) (x 0) else x 0
          | None => x 0
          end
        | None => x 0
        end
    | CFin RAx | CFin ROne | CFin RTop => orient_formula neg (raw G B s)
    | _ => x 0
    end
  else orient_formula neg FBot.

Lemma eval_scalar_rhs G B s neg child env x :
  closed_mask B -> closed_seq (selected G s) = true ->
  (forall p, eval_expr (orient_expr neg (child p)) env = x p) ->
  eval_expr (orient_expr neg (rhs_for G B s child)) env = scalar_rhs G B s neg x.
Proof.
  intros C Scope E.
  assert (Raw : scoped 0 (raw G B s) = true).
  { apply par_list_closed,closed_forall. intros a A. apply in_map_iff in A as [f [<- F]].
    apply mask_scope; [exact C|exact (proj1 (closed_forall _) Scope f F)]. }
  unfold rhs_for,scalar_rhs; cbv zeta. set (e := equation_at G (site s)).
  destruct (nonempty s) eqn:N.
  2:{ destruct neg; cbn [orient_expr orient_formula dual_expr]; apply eval_constant; reflexivity. }
  destruct (label e) as [r|] eqn:L; [destruct r|];
    try solve [apply E]; try solve [destruct neg; cbn [orient_expr orient_formula dual_expr];
      apply eval_constant; rewrite ?scoped_dual; exact Raw].
  all: try solve [destruct neg,(owns s); cbn [Bool.eqb orient_expr dual_expr];
        rewrite ?eval_row_tensor,?eval_row_par,?eval_row_with,?eval_row_plus;
        cbn [orient_expr] in E; now rewrite !E].
  all: destruct (unfolded e) as [f|]; [destruct (assigned B f) as [b|] eqn:A; [destruct (owns s)|]|];
    try solve [apply E].
  all: assert (B0 : scoped 0 b = true) by (eapply assigned_scope; eauto);
    destruct neg; cbn [orient_expr dual_expr] in *;
    rewrite ?eval_row_tensor,?eval_row_par;
    rewrite eval_constant by (rewrite ?scoped_dual; exact B0);
    now rewrite E.
Qed.

Definition colour_dec (x y : option nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition minus_colour c cs := filter (fun k => if colour_dec c k then false else true) cs.

Lemma cut_out_colour c cs : NoDup cs -> In c cs -> Permutation cs (c::minus_colour c cs).
Proof.
  induction 1 as [|k cs H N IH]; [contradiction|]. intros [Eq|I].
  - subst k. unfold minus_colour. cbn [filter]. destruct (colour_dec c c); [|contradiction].
    constructor. apply Permutation_refl'. symmetry. apply forallb_filter_id,forallb_forall.
    intros k K. destruct (colour_dec c k); [subst; contradiction|reflexivity].
  - unfold minus_colour at 1. cbn [filter]. destruct (colour_dec c k); [subst; contradiction|].
    transitivity (k::c::minus_colour c cs); [constructor; now apply IH|apply perm_swap].
Qed.

Definition binary_parts (tensor : bool) (main : option nat) l r key :=
  if colour_dec main key then (if tensor then FTensor else FWith) (l key) (r key)
  else (if tensor then FPar else FPlus) (l key) (r key).

Definition assemble_binary tensor main colours l r
    (D : NoDup colours) (I : In main colours)
    (L : Derivation (map l colours)) (R : Derivation (map r colours)) :
  Derivation (map (binary_parts tensor main l r) colours).
Proof.
  set (rest := minus_colour main colours).
  pose proof (@cut_out_colour main colours D I) as E.
  apply exchange_derivation with
    (g:=map (binary_parts tensor main l r) (main::rest)).
  { apply Permutation_map; symmetry; exact E. }
  cbn [map]. unfold binary_parts at 1. destruct (colour_dec main main); [|contradiction].
  assert (F : map (binary_parts tensor main l r) rest =
            map (fun k => (if tensor then FPar else FPlus) (l k) (r k)) rest).
  { apply map_ext_in. intros k K; apply filter_In in K as [_ K]. unfold binary_parts.
    now destruct (colour_dec main k). }
  rewrite F.
  assert (Left : Derivation (l main::map l rest)).
  { change (Derivation (map l (main::rest))). apply exchange_derivation with (g:=map l colours); [now apply Permutation_map|exact L]. }
  assert (Right : Derivation (r main::map r rest)).
  { change (Derivation (map r (main::rest))). apply exchange_derivation with (g:=map r colours); [now apply Permutation_map|exact R]. }
  destruct tensor; [apply port_tensor|apply port_with]; assumption.
Defined.

Section LocalRows.
Context {G : system} {C : comparison_setup G} (graph : comparison_graph C).
Context (root : nat) (Local : local_check G root = true)
  (Fresh : ~ In (introduced C) (keys (before_mask C)))
  (Closed : closed_mask (before_mask C)) (Assigned : scoped 0 (proposed C) = true).

Definition atom_roles v := None::map (@Some nat) (sides_at graph v).
Definition colour_key v c := match c with None => 0 | Some k => positive_key graph v k end.
Definition sequent_part vals v p c :=
  match c with None => left_piece graph vals v p | Some k => right_piece graph vals v p k end.
Definition mark_part v c :=
  match c with None => left_mark C (at_vertex graph v) | Some k => right_mark C (at_vertex graph v) k end.
Definition mask_part v c :=
  match c with None => before_mask C
  | Some k => if follows_old C (at_vertex graph v) k
              then before_mask C else (introduced C,proposed C)::before_mask C end.
Definition minus_part (c : option nat) := match c with None => true | Some _ => false end.
Definition marked_head v := colour_at (colours (at_vertex graph v)) 0.
Definition shape_at vals v c := scalar_rhs G (mask_part v c) (mark_part v c) (minus_part c)
                                     (fun p => sequent_part vals v p c).

Lemma atom_role_keys v : map (colour_key v) (atom_roles v) = roles_at graph v.
Proof. unfold atom_roles,roles_at; cbn [map]. now rewrite map_map. Qed.

Lemma atom_roles_nodup v : NoDup (atom_roles v).
Proof.
  constructor.
  - intro X; apply in_map_iff in X as [c [E _]]; discriminate.
  - apply injective_map_nodup; [intros x y E; congruence|apply NoDup_filter,seq_NoDup].
Qed.

Lemma role_mark_fields v c : vertex_exists graph v -> In c (atom_roles v) ->
  role_present graph v (colour_key v c) = true /\
  (colour_key v c =? 0) = minus_part c /\
  chart_mark (@canonical_chart G C (colour_key v c)) (canonical_index graph v (colour_key v c)) = mark_part v c /\
  chart_mask (@canonical_chart G C (colour_key v c)) = mask_part v c.
Proof.
  intros V I. destruct c as [k|].
  - assert (K : In k (sides_at graph v)).
    { unfold atom_roles in I. destruct I as [D|D]; [discriminate|].
      apply in_map_iff in D as [l [[= <-] D]]; exact D. }
    pose proof (@named_role G C graph root Local Fresh v k V K) as R.
    destruct (@positive_key_reads G C graph root Local Fresh v k V K) as [N At].
    assert (Pair : @role_pair G C (positive_key graph v k) = (k,track_origin (at_vertex graph v) k))
      by (apply (nth_error_nth _ _ _ At)).
    pose proof (@at_vertex_state G C graph root Local Fresh v V) as Tv.
    apply positive_names_spec in K as [_ J].
    pose proof (@tracker_correct G C _ Tv k J) as F.
    cbn [colour_key minus_part mark_part mask_part]. split; [exact R|].
    apply Nat.eqb_neq in N. unfold canonical_chart,canonical_index. rewrite N,Pair.
    cbn [fst snd]; repeat split. exact (@right_policy G C _ _ F).
  - cbn [colour_key minus_part mark_part mask_part]. split; [now apply present_zero|].
    repeat split. exact (negative_mask C).
Qed.

Lemma sequent_piece_eval vals v p c :
  (forall r, closed_values (vals r)) ->
  eval_expr (orient_expr (minus_part c) (row_operand graph v (colour_key v c) p))
            (vals (colour_key v c)) = sequent_part vals v p c.
Proof.
  intro C0. destruct c as [k|]; cbn [colour_key minus_part orient_expr sequent_part].
  - unfold row_operand,right_piece,kept_input. destruct (role_continue graph (positive_key graph v k) (edge_for graph v p)).
    + exact (@eval_var (at_value (vals (positive_key graph v k))) (move_target graph v p)).
    + apply eval_constant; reflexivity.
  - unfold row_operand,left_piece. destruct (role_continue graph 0 (edge_for graph v p)).
    + exact (@eval_var (at_value (vals 0)) (move_target graph v p)).
    + apply eval_constant; reflexivity.
Qed.

Lemma role_row_shape vals v c :
  (forall r, closed_values (vals r)) -> vertex_exists graph v -> In c (atom_roles v) ->
  row_output (@row_arena_data G C graph root Local Fresh Closed Assigned) vals (colour_key v c) v =
  shape_at vals v c.
Proof.
  intros Scope V R. destruct (@role_mark_fields v c V R) as [P [Sign [Mark Mask]]].
  unfold row_output. rewrite (@role_row_lookup G C graph root Local Fresh Closed Assigned v (colour_key v c) P).
  unfold rhs_copy,rhs_base,shape_at. rewrite Sign,Mark,Mask.
  change (eval_expr (orient_expr (minus_part c)
      (rhs_for G (mask_part v c) (mark_part v c) (row_operand graph v (colour_key v c)))) (vals (colour_key v c)) = scalar_rhs G (mask_part v c) (mark_part v c) (minus_part c) (fun p => sequent_part vals v p c)).
  apply eval_scalar_rhs.
  - destruct c; cbn [mask_part]; [destruct (follows_old C (at_vertex graph v) n)|];
      auto; now constructor.
  - exact (@selected_closed G root _ Local).
  - intros p; now apply sequent_piece_eval.
Qed.

Definition shape_proof vals v := Derivation (map (shape_at vals v) (atom_roles v)).

Definition shape_to_goal vals v (Scope : forall r, closed_values (vals r)) (V : vertex_exists graph v) :
  shape_proof vals v -> local_goal (@row_arena_data G C graph root Local Fresh Closed Assigned) vals v.
Proof.
  intro D. unfold local_goal. apply exchange_derivation with
      (g:=map (fun r => row_output (@row_arena_data G C graph root Local Fresh Closed Assigned) vals r v) (roles_at graph v)).
  { apply Permutation_map. symmetry. now apply (@roles_at_coords G C graph root Local Fresh). }
  rewrite <- atom_role_keys,map_map.
  replace (map (fun i => row_output (@row_arena_data G C graph root Local Fresh Closed Assigned) vals (colour_key v i) v)
              (atom_roles v)) with (map (shape_at vals v) (atom_roles v)); [exact D|].
  apply map_ext_in. intros i I. symmetry. now apply role_row_shape.
Defined.

End LocalRows.
