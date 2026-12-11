(** Evaluate the persistence construction on formula equations. Each role
    has its own hierarchy. A stopped vertex is a proved boundary sequent. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Progress ProofBuild CompileEquations PersistenceCompiler.
Import ListNotations.

Record frame := Frame {
  hierarchies : table (list row);
  fixed_values : table formula;
  current_values : table formula;
  stopped : table tree;
  return_to_entry : nat -> tree
}.
Definition frame_solution (hs : table (list row)) constants :=
  flat_map (fun '(_,rs) => solve rs constants) hs ++ constants.
Definition initial_frame hs :=
  let v := frame_solution hs [] in
  Frame hs [] v [] (fun i => identity_on (at_value v i)).

Record change := Change {
  changed : frame;
  down : nat -> tree;
  up : nat -> tree
}.
Definition same p :=
  let id i := identity_on (at_value (current_values p) i) in Change p id id.
Definition new_vertices es live reached :=
  FiniteReach.fresh Nat.eq_dec reached (flat_map (following es live) reached).

Fixpoint reachable_set fuel es live reached :=
  match fuel with
  | 0 => reached
  | S n =>
      match new_vertices es live reached with
      | [] => reached
      | x::xs => reachable_set n es live ((x::xs) ++ reached)
      end
  end.
Definition reach_from es live v := reachable_set (length live) es live [v].
Definition returning es live v :=
  filter (fun w => member w (reach_from es live v) &&
                    member v (reach_from es live w)) live.

Lemma new_vertices_spec es live reached z :
  In z (new_vertices es live reached) <->
  exists y, In y reached /\ In z (following es live y) /\ ~ In z reached.
Proof.
  unfold new_vertices. rewrite FiniteReach.fresh_spec, in_flat_map.
  firstorder.
Qed.

Lemma new_vertices_live es live reached z :
  In z (new_vertices es live reached) -> In z live.
Proof.
  intros H. apply new_vertices_spec in H as [y [_ [H _]]].
  apply following_spec in H as [e [_ [_ [_ L]]]]. exact L.
Qed.

Lemma reachable_set_sound es live fuel v reached :
  (forall z, In z reached -> reachable es live v z) ->
  forall z, In z (reachable_set fuel es live reached) -> reachable es live v z.
Proof.
  revert reached; induction fuel as [|n IH]; cbn; auto.
  intros reached H z. destruct (new_vertices es live reached) as [|x xs] eqn:E; auto.
  apply IH. intros w W. change (In w ((x::xs) ++ reached)) in W. apply in_app_iff in W as [W|W]; [|auto].
  rewrite <- E in W. apply new_vertices_spec in W as [y [Y [F _]]].
  eapply FiniteReach.advance; [apply H,Y|exact F].
Qed.

Lemma reachable_set_closed es live fuel reached :
  FiniteReach.missing Nat.eq_dec live reached <= fuel ->
  let out := reachable_set fuel es live reached in
  incl reached out /\ forall y z, In y out -> In z (following es live y) -> In z out.
Proof.
  assert (done : forall reached, new_vertices es live reached = [] ->
    forall y z, In y reached -> In z (following es live y) -> In z reached).
  {
    intros k E y z Y Z. destruct (in_dec Nat.eq_dec z k) as [I|N]; auto.
    assert (H : In z (new_vertices es live k)) by (apply new_vertices_spec; eauto).
    rewrite E in H. contradiction.
  }
  assert (decreases : forall reached x xs, new_vertices es live reached = x::xs ->
    FiniteReach.missing Nat.eq_dec live ((x::xs) ++ reached) <
    FiniteReach.missing Nat.eq_dec live reached).
  {
    intros k x xs E.
    assert (X : In x (new_vertices es live k)) by now rewrite E; left.
    apply Nat.le_lt_trans with (m:=FiniteReach.missing Nat.eq_dec live (x::k)).
    - apply FiniteReach.missing_mono. intros i [<-|I]; apply in_app_iff; [left; now left|now right].
    - apply FiniteReach.missing_lt.
      + eapply new_vertices_live; eauto.
      + apply new_vertices_spec in X as [y [_ [_ N]]]. exact N.
  }
  revert reached; induction fuel as [|n IH]; intros reached H; cbn.
  - destruct (new_vertices es live reached) eqn:E.
    + split; [apply incl_refl|exact (done reached E)].
    + pose proof (decreases _ _ _ E). lia.
  - destruct (new_vertices es live reached) as [|x xs] eqn:E.
    + split; [apply incl_refl|exact (done reached E)].
    + specialize (IH ((x::xs) ++ reached)).
      pose proof (decreases _ _ _ E).
      destruct IH as [I C]; [lia|]. split; [|exact C].
      intros y Y. apply I,in_app_iff. now right.
Qed.

Theorem reach_from_spec es live v z :
  In z (reach_from es live v) <-> reachable es live v z.
Proof.
  split.
  - unfold reach_from. eapply reachable_set_sound. intros w [<-|[]]. apply reachable_refl.
  - unfold reach_from. pose proof (reachable_set_closed es live (length live) [v]) as C.
    unfold FiniteReach.missing in C.
    destruct C as [I C]; [apply filter_length_le|].
    intros R. induction R as [w W|x y _ H F]; [apply I,W|eapply C; eauto].
Qed.

Theorem returning_agrees es live v :
  returning es live v = return_region es live v.
Proof.
  unfold returning,return_region. apply filter_ext; intro w.
  apply eq_true_iff_eq. rewrite !andb_true_iff, !member_spec, !reach_from_spec, !reaches_spec.
  reflexivity.
Qed.

Section Replay.
  Variable a : arena.
  Variable dimensions : nat -> list nat.
  Variable coordinate : nat -> nat -> nat.
  Variable local : nat -> table formula -> (nat -> tree) -> (nat -> tree) -> tree.

  Definition slots_at v := map (coordinate v) (dimensions v).
  Definition sequent_at (p : frame) v := map (at_value (current_values p)) (slots_at v).
  Definition by_role p r := get [] (hierarchies p) r.
  Definition row_at p v r := lookup_row (by_role p r) (coordinate v r).
  Definition output v := filter (fun e => source e =? v) (ports a).
  Definition cast v (before after : frame) (cmp : nat -> tree) proof :=
    let old := current_values before in let new := current_values after in
    reorder (sequent_at after v)
      (fold_left (fun t i => if formula_eqb (at_value old i) (at_value new i) then t
                          else rewrite_context (at_value old i) (at_value new i) t (cmp i))
         (slots_at v) proof).

  Definition pin_vertices vertices p (vary : option (nat * nat * formula)) boundary :=
    let old := current_values p in
    let frozen := flat_map slots_at vertices in
    let h key := match vary with
      | Some (v,r,c) => if key =? coordinate v r then c else at_value old key
      | None => at_value old key
      end in
    let env := map (fun key => (key,h key)) frozen ++ fixed_values p in
    let hs := map (fun '(r,rs) => (r,without_keys frozen rs)) (hierarchies p) in
    let new := frame_solution hs env in
    let proofs i :=
      match find (fun '(_,rs) => existsb (fun z => name z =? i) rs) hs with
      | Some (r,_) =>
          let rs := by_role p r in
          let pins := map name (filter (fun z => among (name z) frozen) rs) in
          match vary with
          | Some (_,chosen,_) =>
            if r =? chosen then ([],[]) else pin_exact_many rs (fixed_values p) pins
          | None => pin_exact_many rs (fixed_values p) pins
          end
      | None => ([],[])
      end in
    let forward i := if formula_eqb (at_value old i) (at_value new i)
                     then identity_on (at_value old i) else at_proof (fst (proofs i)) i in
    let backward i := if formula_eqb (at_value old i) (at_value new i)
                      then identity_on (at_value new i) else at_proof (snd (proofs i)) i in
    let q := Frame hs env new (map (fun j => (j,boundary j)) vertices ++ stopped p)
              (fun i =>
                 let b := at_value old i in
                 if formula_eqb (at_value new i) b then return_to_entry p i
                 else cut_on b (backward i) (return_to_entry p i)) in
    Change q backward forward.

  Definition pin_vertex p v varied at_stop :=
    pin_vertices [v] p (option_map (fun '(r,c) => (v,r,c)) varied) (fun _ => at_stop).

  Definition move_first p v r :=
    let rs := by_role p r in
    let z := row_at p v r in
    let ordered := filter (fun x => rank x <? rank z) rs ++
                      z :: filter (fun x => negb (rank x <? rank z) &&
                                             negb (name x =? name z)) rs in
    if index_of_row (name z) rs =? index_of_row (name z) ordered then same p else
    let hs := (r,ordered)::filter (fun '(i,_) => negb (i =? r)) (hierarchies p) in
    let old := current_values p in
    let new := frame_solution hs (fixed_values p) in
    let compare (_ : unit) := copy_values (length rs) rs ordered (fun i => i)
                               (fixed_values p) (fixed_values p) in
    let ab' i := if formula_eqb (at_value old i) (at_value new i)
                 then identity_on (at_value old i) else at_proof (fst (compare tt)) i in
    let ba' i := if formula_eqb (at_value old i) (at_value new i)
                 then identity_on (at_value new i) else at_proof (snd (compare tt)) i in
    Change (Frame hs (fixed_values p) new (stopped p)
              (fun i => if formula_eqb (at_value old i) (at_value new i) then return_to_entry p i
                      else cut_on (at_value old i) (ba' i) (return_to_entry p i))) ba' ab'.

  Definition replay_local p v ps :=
    let back i := return_to_entry p i in
    local v (current_values p) back (at_proof ps).

  Definition fold_rows old varied v leave comparison t :=
    let before := current_values old in
    let after := current_values varied in
    fold_left (fun proof role =>
      let r := row_at old v role in
      let x := eval_expr (rhs r) after in
      let y := eval_expr (rhs r) before in
      let z := at_value before (name r) in
      if formula_eqb x z then proof else
      let step := trans x y z (expr_map (rhs r) after before comparison)
                              (snd (inferred r (by_role old role) (fixed_values old))) in
      rewrite_context x z proof step)
      (filter (fun role => negb (leave role)) (dimensions v)) t.

  Definition premise_proofs (prove : nat -> tree) v :=
    map (fun e => (index e,prove (target e))) (output v).

  Fixpoint build fuel p live t : tree :=
    if member t live then
      match fuel with
      | 0 => bad_tree
      | S n =>
          let region := returning (ports a) live t in
          let outside := filter (fun v => negb (member v region)) live in
          let exits := nodup Nat.eq_dec
             (map target (filter (fun e => member (source e) region && member (target e) outside)
                              (ports a))) in
          let solved := map (fun v => (v,build n p live v)) exits in
          let restriction := pin_vertices outside p None (at_proof solved) in
          let inside := changed restriction in
          let result :=
            if has_internal (ports a) region then
              match pick a region with
              | None => bad_tree
              | Some (z,r) =>
                let order := move_first inside z r in
                let ordered := changed order in
                let zs := filter (fun q => negb (q =? r)) (dimensions z) in
                let g := map (fun q => at_value (current_values ordered) (coordinate z q)) zs in
                let c := dual (par_list g) in
                let smaller := drop z region in
                let temporary := pin_vertex ordered z (Some (r,c)) (par_identity g) in
                let pin := changed temporary in
                let ps := premise_proofs (build n pin smaller) z in
                let body := fold_rows ordered pin z (Nat.eqb r) (down temporary)
                              (replay_local pin z ps) in
                let actual := at_value (current_values ordered) (coordinate z r) in
                let row := row_at ordered z r in
                let head := infer_bound row (without (name row) (by_role ordered r))
                  (fixed_values ordered) c (pack g body) in
                let q := reorder (sequent_at ordered z) (unpack g (reorder [dual c;actual] head)) in
                if z =? t then cast t ordered inside (down order) q
                else
                  let fix_stop := pin_vertex ordered z None q in
                  cast t ordered inside (down order)
                    (cast t (changed fix_stop) ordered (down fix_stop)
                       (build n (changed fix_stop) smaller t))
              end
            else
              let ps := premise_proofs (fun j => at_proof (stopped inside) j) t in
              reorder (sequent_at inside t)
                (fold_rows inside inside t (fun _ => false)
                   (fun i => identity_on (at_value (current_values inside) i))
                   (replay_local inside t ps)) in
          cast t inside p (down restriction) result
      end
    else reorder (sequent_at p t) (at_proof (stopped p) t).
End Replay.
