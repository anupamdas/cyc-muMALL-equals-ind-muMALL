(** Finite Büchi and minimum-parity monitors. The transition function implements
    the compact Safra trees of Piterman, LMCS 3(3:5), 2007, §3. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress.
Import ListNotations.

Record letter := Letter { letter_node : nat; letter_port : nat }.
Record buchi := Buchi {
  state_count : nat;
  starts : list nat;
  accepting : nat -> bool;
  buchi_step : letter -> nat -> list nat
}.

Definition has_nat x := existsb (Nat.eqb x).
Definition without_nat xs ys := filter (fun y => negb (has_nat y xs)) ys.
Definition inside_nat xs ys := filter (fun y => has_nat y xs) ys.
Definition uniq_nat := nodup Nat.eq_dec.

Record branch_node := Branch { node_id : nat; parent_id : nat; node_label : list nat }.
Inductive monitor := FixedMonitor (accepts : bool)
                   | CompactTree (nodes : list branch_node) (colour : nat).

Definition branch_node_dec (a b : branch_node) : {a=b}+{a<>b}.
Proof. decide equality; [apply list_eq_dec | | ]; apply Nat.eq_dec. Defined.
Definition monitor_dec (a b : monitor) : {a=b}+{a<>b}.
Proof. decide equality; [apply Bool.bool_dec | apply Nat.eq_dec |
                         apply list_eq_dec, branch_node_dec]. Defined.

Definition colour m :=
  match m with FixedMonitor b => if b then 0 else 1 | CompactTree _ k => k end.
Definition state_set N xs := inside_nat xs (seq 0 (state_count N)).
Definition initial N :=
  match state_set N (starts N) with [] => FixedMonitor false
  | q => CompactTree [Branch 1 0 q] 0
  end.

Definition advance N l t :=
  map (fun x => Branch (node_id x) (parent_id x)
                       (state_set N (flat_map (buchi_step N l) (node_label x)))) t.
Definition max_id t := fold_right Nat.max 0 (map node_id t).

Fixpoint spawn (acc : nat -> bool) (nodes : list branch_node) (next_id : nat)
    : list branch_node :=
  match nodes with
  | [] => []
  | x::xs =>
    match filter acc (node_label x) with
    | [] => spawn acc xs next_id
    | q => Branch next_id (node_id x) q :: spawn acc xs (S next_id)
    end
  end.

Fixpoint prune (done todo : list branch_node) : list branch_node :=
  match todo with
  | [] => done
  | x::xs =>
      let par := parent_id x in
      let label := if par =? 0 then node_label x else
        let parent := find (fun y => node_id y =? par) done in
        let older := filter (fun y => parent_id y =? par) done in
        let valid := match parent with Some y => inside_nat (node_label y) (node_label x)
                       | None => [] end in
        without_nat (flat_map node_label older) valid in
      prune (done ++ [Branch (node_id x) par label]) xs
  end.

Definition resetting (nodes : list branch_node) (x : branch_node) :=
  let below := flat_map node_label
                 (filter (fun y => parent_id y =? node_id x) nodes) in
  match node_label x with [] => false | q => forallb (fun s => has_nat s below) q end.

Fixpoint prune_reset (green removed : list nat) (nodes : list branch_node) : list nat :=
  match nodes with
  | [] => removed
  | x::xs =>
      if (match node_label x with [] => true | _ => false end)
         || has_nat (parent_id x) green || has_nat (parent_id x) removed
      then prune_reset green (node_id x::removed) xs
      else prune_reset green removed xs
  end.
Definition lowest limit xs := fold_right Nat.min limit xs.
Definition compact_name removed i :=
  i - length (filter (fun j => j <? i) removed).

Definition piterman_step N l m :=
  match m with
  | FixedMonitor b => FixedMonitor b
  | CompactTree t _ =>
    let q := advance N l t in
    let nodes := prune [] (q ++ spawn (accepting N) q (S (max_id q))) in
    let green := map node_id (filter (resetting nodes) nodes) in
    let removed := prune_reset green [] nodes in
    if has_nat 1 removed then FixedMonitor false else
    let e := lowest (S (state_count N)) removed in
    let f := lowest (S (state_count N)) green in
    let c := if f <? e then 2 * (f - 1) else 2 * e - 3 in
    let rename := compact_name removed in
    CompactTree
      (map (fun x => Branch (rename (node_id x)) (rename (parent_id x)) (node_label x))
         (filter (fun x => negb (has_nat (node_id x) removed)) nodes)) c
  end.

Definition word_letter u v i :=
  if i <? length u then nth i u (Letter 0 0)
  else nth ((i-length u) mod length v) v (Letter 0 0).
Definition bounded_buchi N :=
  (forall q, In q (starts N) -> q < state_count N) /\
  (forall a q q', q < state_count N -> In q' (buchi_step N a q) -> q' < state_count N).
Definition buchi_lasso N u v :=
  exists run : nat -> nat,
    In (run 0) (starts N) /\
    (forall i, In (run (S i)) (buchi_step N (word_letter u v i) (run i))) /\
    (forall i, exists j, i <= j /\ accepting N (run j) = true).
Definition after_letters N u v i :=
  snd (Nat.iter i (fun '(j,m) => (S j,piterman_step N (word_letter u v j) m))
                (0,initial N)).
Definition parity_lasso N u v :=
  exists k, Nat.even k = true /\
    (forall i, exists j, i <= j /\ colour (after_letters N u v j) = k) /\
    (exists i, forall j, i <= j -> k <= colour (after_letters N u v j)).

(** The monitor interface used in the manuscript. This proposition makes
    no choice of a thread on an arbitrary infinite branch. *)
Definition lasso_correctness : Prop :=
  forall N u v, bounded_buchi N -> v <> [] ->
    buchi_lasso N u v <-> parity_lasso N u v.

Definition equation_at G i := nth i G (Equation [] (CFin RTop) []).
Definition follow_port G l := nth (letter_port l) (children (equation_at G (letter_node l))) 0.
Definition unfolded e :=
  match label e,lhs e with
  | CNu, (FNu _ as a)::_ | CFin RMu, (FMu _ as a)::_ => Some a
  | _,_ => None
  end.
Definition blocked keys e :=
  match unfolded e with
  | Some a => existsb (formula_eqb a) keys
  | None => false
  end.
Definition unblocked_links G keys l :=
  let e := equation_at G (letter_node l) in
  let ls := port_links e (letter_port l) (length (lhs (equation_at G (follow_port G l)))) in
  if blocked keys e then filter (fun '(i,_,_) => negb (i =? 0)) ls else ls.
Definition max_width G := fold_right Nat.max 0 (map (fun e => length (lhs e)) G).
Definition cutoffs G :=
  uniq_nat (flat_map (fun e => match unfolded e with
     | Some (FNu b) => [formula_size (FNu b)] | _ => [] end) G).

Definition encode_state width slot mode := slot * width + mode.
Definition cross_trace sizes ev i j :=
  match observed (nth i sizes 0) ev with
  | Some hit => [encode_state (S (2 * length sizes)) j (if hit then 2+2*i else 1+2*i)]
  | None => []
  end.

Definition trace_buchi G keys slots :=
  let sizes := cutoffs G in
  let choices := seq 0 (length sizes) in
  let width := S (2 * length sizes) in
  Buchi (max_width G * width) (map (fun i => encode_state width i 0) slots)
    (fun s => let m := s mod width in (0 <? m) && Nat.even m)
    (fun l s =>
      let slot := s / width in let mode := s mod width in
      flat_map (fun '(i,j,ev) =>
        if i =? slot then
          match mode with
          | 0 => encode_state width j 0 ::
                 flat_map (fun k => cross_trace sizes ev k j) choices
          | S k => cross_trace sizes ev (k / 2) j
          end
        else []) (unblocked_links G keys l)).

Lemma width_at G i : length (lhs (equation_at G i)) <= max_width G.
Proof.
  revert i; induction G as [|e rest IH]; intros [|i]; cbn; try lia.
  eapply Nat.le_trans; [apply IH|apply Nat.le_max_r].
Qed.

Lemma unblocked_link_bound G keys l i j ev :
  In (i,j,ev) (unblocked_links G keys l) -> j < max_width G.
Proof.
  unfold unblocked_links.
  destruct (blocked keys (equation_at G (letter_node l)));
    intro I; try apply filter_In in I as [I _];
    apply port_links_spec in I as [J _];
    (eapply Nat.lt_le_trans; [exact J|apply width_at]).
Qed.

Lemma encode_state_bound w slot mode limit :
  slot < limit -> mode < w -> encode_state w slot mode < limit * w.
Proof. unfold encode_state. nia. Qed.

Lemma cross_trace_bound sizes ev k j s limit :
  k < length sizes -> j < limit -> In s (cross_trace sizes ev k j) ->
  s < limit * S (2 * length sizes).
Proof.
  unfold cross_trace. intros K J.
  destruct (observed (nth k sizes 0) ev) as [b|]; [intros [<-|[]]|contradiction].
  apply encode_state_bound; [exact J|destruct b; lia].
Qed.

Theorem trace_buchi_bounded G keys slots :
  (forall j, In j slots -> j < max_width G) ->
  bounded_buchi (trace_buchi G keys slots).
Proof.
  intro I. split.
  - cbn [trace_buchi starts state_count]. intros s H.
    apply in_map_iff in H as [j [<- J]]. apply encode_state_bound; [now apply I|lia].
  - cbn [trace_buchi buchi_step state_count].
    intros l s s' _ H.
    apply in_flat_map in H as [[[i j] ev] [J H]].
    pose proof (unblocked_link_bound G keys l i j ev J) as K.
    destruct (i =? s / S (2 * length (cutoffs G))); [|contradiction].
    pose proof (Nat.mod_upper_bound s (S (2 * length (cutoffs G))) ltac:(lia)) as M.
    destruct (s mod S (2 * length (cutoffs G))) as [|n] eqn:E.
    + destruct H as [<-|H].
      * apply encode_state_bound; [exact K|lia].
      * apply in_flat_map in H as [k [J' H]]. apply in_seq in J'.
        eapply cross_trace_bound; eauto; lia.
    + eapply cross_trace_bound; [|exact K|exact H].
      apply Nat.Div0.div_lt_upper_bound; lia.
Qed.
