(** The one-step masking comparison. The decoration keeps the negative
    profile and the independent positive groups, including their fresh ports. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations ProofBuild CompileEquations ParityMonitor
               MarkedProfiles PersistenceCompiler ArenaReplay.
Import ListNotations.

Record group := Group { role : nat; origin_profile : nat; profile_state : nat }.
Definition group_dec (a b : group) : {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Record vertex := Vertex { negative : nat; positive : list group }.
Definition vertex_dec (a b : vertex) : {a=b}+{a<>b}.
Proof. decide equality; [apply list_eq_dec,group_dec | apply Nat.eq_dec]. Defined.

Record transfer_input := TransferInput {
  graph : system;
  prior : masking;
  next_binder : formula;
  assignment : formula;
  plus_profile : profile;
  minus_profile : profile;
  body_profiles : table profile
}.

Definition is_greatest a := match a with FNu _ => true | _ => false end.
Definition extended x := (next_binder x,assignment x)::prior x.
Definition by_track x := get (plus_profile x) ((0,plus_profile x)::body_profiles x).
Definition uses_prior x g := is_greatest (next_binder x) && negb (origin_profile g =? 0).
Definition group_mask x g := if uses_prior x g then prior x else extended x.
Definition group_mark x g := mark_at (by_track x (origin_profile g)) (profile_state g).
Definition neg_mark x v := mark_at (minus_profile x) (negative v).
Definition group_for v r := find (fun g => role g =? r) (positive v).
Definition owner_group x v :=
  find (fun g => owns (group_mark x g)) (positive v).
Definition extend_pos x p g :=
  let profile := by_track x (origin_profile g) in
  let i := next_at profile (profile_state g) p in
  if nonempty (mark_at profile i) then [Group (role g) (origin_profile g) i] else [].
Definition fresh_colour x gs :=
  match find (fun r => negb (existsb (fun g => role g =? r) gs)) (seq 1 (max_width (graph x))) with
  | Some r => r | None => S (max_width (graph x)) end.
Fixpoint put_group g gs :=
  match gs with [] => [g]
  | j::tail => if role g <? role j then g::gs else j::put_group g tail end.

Definition fresh_owner x v :=
  let e := equation_at (graph x) (site (neg_mark x v)) in
  match unfolded e, owner_group x v with
  | Some a, Some g =>
      if formula_eqb a (next_binder x) && negb (uses_prior x g) then Some (role g) else None
  | _,_ => None
  end.
Definition successor x v p :=
  let j := next_at (minus_profile x) (negative v) p in
  let q := flat_map (extend_pos x p) (positive v) in
  match fresh_owner x v with
  | None => (Vertex j q,None)
  | Some r =>
      let i := site (mark_at (minus_profile x) j) in
      let k := fresh_colour x q in
      (Vertex j (put_group (Group k (S i) 0) q),Some (r,k))
  end.
Definition outgoing x v :=
  let s := neg_mark x v in if nonempty s then ports_at (graph x) s else [].
Definition vertex_bits x :=
  let pos := length (states (plus_profile x)) +
             fold_right (fun '(_,p) n => length (states p)+n) 0 (body_profiles x) in
  4 + length (states (minus_profile x)) + (S (max_width (graph x))) * (S pos).
Definition vertices x :=
  explore vertex_dec (fun v => map (fun p => fst (successor x v p)) (outgoing x v))
          (vertex_bits x) (Vertex 0 [Group 1 0 0]).
Definition dims v := 0 :: map role (positive v).
Definition rank_at x v r :=
  match group_for v r with
  | Some g => profile_rank (by_track x (origin_profile g)) (profile_state g)
  | None => S (profile_rank (minus_profile x) (negative v))
  end.
Definition prior_choice x v r :=
  match group_for v r with
  | Some g => (group_mask x g, group_mark x g)
  | None => (prior x,neg_mark x v)
  end.

Definition compare_slots (proofs : list (formula * tree)) : list formula :=
  map fst proofs.
Fixpoint pair_slots (proofs : list (formula * tree)) : tree :=
  match proofs with
  | [] => Leaf ROne [FOne]
  | [(_,p)] => p
  | (a,p)::rest => intro_tensor (dual a) (dual (par_list (compare_slots rest))) p (pair_slots rest)
  end.

Definition transfer_leaf x v lift :=
  let G := graph x in
  let s := neg_mark x v in
  let B := prior x in
  let A := mask B (next_binder x) in
  let proved i :=
    let f := nth i (source_seq G s) FZero in
    let a := mask B f in
    (a,match find (fun g => has_nat i (slots (group_mark x g))) (positive v) with
       | Some g => if uses_prior x g then identity_on a
                   else map_inst (mask_variable B (next_binder x) 0 f) A (assignment x) lift
       | None => bad_tree end) in
  fold_left (fun p g => pack (raw_slots G (group_mask x g) (group_mark x g)) p)
            (positive v) (pair_slots (map proved (slots s))).

Section Decoration.
  Variable x : transfer_input.
  Variable vs : list vertex.
  Let vertex_at i := nth i vs (Vertex 0 []).
  Let number v := position vertex_dec v vs.
  Let width := S (S (max_width (graph x))).
  Let ids := seq 0 (length vs).
  Let role_ids := seq 0 width.
  Let coordinates i r := i * width + r.
  Let dimensions i := dims (vertex_at i).

  Definition through i p := successor x (vertex_at i) p.
  Definition edge_to i p := number (fst (through i p)).
  Definition birth_at i p := snd (through i p).
  Definition continuing i p r :=
    let v := fst (through i p) in
    if r =? 0 then nonempty (neg_mark x v)
    else match birth_at i p, group_for v r with
         | Some (_,k), Some _ => negb (r =? k)
         | None, Some _ => true
         | _,_ => false
         end.

  Definition decorated_row i r :=
    let '(B,s) := prior_choice x (vertex_at i) r in
    let e := rhs_for (graph x) B s (fun p =>
      if continuing i p r then Reference (coordinates (edge_to i p) r) else Constant FBot) in
    Row (coordinates i r) (rank_at x (vertex_at i) r) (if r =? 0 then dual_expr e else e).

  Definition systems :=
    map (fun r => (r,sort_rows (map (fun i => decorated_row i r)
                                   (filter (fun i => has_nat r (dimensions i)) ids)))) role_ids.
  Definition arena_ports :=
    flat_map (fun i => map (fun p => Port i p (edge_to i p)) (outgoing x (vertex_at i))) ids.
  Definition transfer_arena :=
    Arena arena_ports role_ids (fun i r => has_nat r (dimensions i))
          (fun r e => continuing (source e) (index e) r)
          (fun i r => rank_at x (vertex_at i) r).

  Definition positive_profiles := (0,plus_profile x)::body_profiles x.
  Definition stride := S (fold_right Nat.max (length (states (minus_profile x)))
                           (map (fun '(_,p) => length (states p)) positive_profiles)).
  Definition track_key t j := t * stride + j.
  Definition project i r :=
    match group_for (vertex_at i) r with
    | Some g => track_key (origin_profile g) (profile_state g)
    | None => track_key 0 (negative (vertex_at i))
    end.
  Definition projection r k := project (k / width) r.

  Definition original_rows r :=
    let adapt t p := map (fun z => Row (track_key t (name z))
         (if r =? 0 then S (rank z) else rank z)
         (rename_expr (track_key t) (if r =? 0 then dual_expr (rhs z) else rhs z))) (rows p) in
    let all := if r =? 0 then adapt 0 (minus_profile x)
               else sort_rows (flat_map (fun '(t,p) => adapt t p) positive_profiles) in
    let image := map (fun i => project i r) (filter (fun i => has_nat r (dimensions i)) ids) in
    filter (fun z => has_nat (name z) image) all.

  Definition compare_copy r :=
    let original := original_rows r in
    copy_values (length original) original (get [] systems r) (projection r) [] [].

  Definition transfer_local
    (lift : tree) (births : nat -> tree) (original : table formula)
    (to_canonical : nat -> nat -> tree) i (vals : table formula)
    (back : nat -> tree) (prem : nat -> tree) :=
    let v := vertex_at i in
    let G := graph x in
    let s := neg_mark x v in
    let e := equation_at G (site s) in
    let rs := dimensions i in
    let piece p r := if continuing i p r then at_value vals (coordinates (edge_to i p) r)
                      else if r =? 0 then FOne else FBot in
    let pads p := fold_left (fun proof r => if continuing i p r then proof else intro_bot proof)
                            (map role (positive v)) (prem p) in
    let own := match owner_group x v with Some g => role g | None => 0 end in
    let other := filter (fun r => negb (r =? own)) rs in
    if nonempty s then
      match label e with
      | CFin ROne | CFin RAx | CFin RTop => transfer_leaf x v lift
      | CFin (RTensor _) =>
          let q := intro_tensor (piece 0 own) (piece 1 own) (pads 0) (pads 1) in
          fold_left (fun p r => intro_par (piece 0 r) (piece 1 r) p) other q
      | CFin RWith =>
          let add p := fold_left (fun q r => intro_plus (p =? 0) (piece 0 r) (piece 1 r) q)
                                 other (pads p) in
          intro_with (piece 0 own) (piece 1 own) (add 0) (add 1)
      | CNu | CFin RMu =>
          match birth_at i 0 with
          | Some (r,k) =>
              let j := edge_to i 0 in let key := coordinates j k in
              let body := site (neg_mark x (vertex_at j)) in
              let born := at_value vals key in
              let entry := at_value original key in
              let b := profile_value (by_track x (S body)) 0 in
              let cut_birth := if formula_eqb born b then births body else
                let into := to_canonical j k in
                let w := if formula_eqb born entry then into else cut_on entry (back key) into in
                trans born b (assignment x) w (births body) in
              intro_par (assignment x) (piece 0 r) (cut_on born (pads 0) cut_birth)
          | None =>
              match unfolded e with
              | Some a => match assigned (prior x) a with
                 | Some b =>
                     if owns s then
                       let q := intro_tensor (dual b) (piece 0 0) (identity_on b) (pads 0) in
                       intro_par b (piece 0 own) q
                     else pads 0
                 | None => pads 0 end
              | None => pads 0
              end
          end
      | _ => pads 0
      end
    else Leaf ROne [FOne].

  Definition replay_transfer (lift : tree) (births : nat -> tree) :=
    let p := initial_frame systems in
    let f i r :=
      let k := coordinates i r in
      let here := at_value (current_values p) k in
      let there := match group_for (vertex_at i) r with
        | Some g => profile_value (by_track x (origin_profile g)) (profile_state g)
        | None => dual (profile_value (minus_profile x) (negative (vertex_at i))) end in
      if formula_eqb here there then identity_on here
      else at_proof (snd (compare_copy r)) k in
    let q := build transfer_arena dimensions coordinates
                (transfer_local lift births (current_values p) f)
                (length vs) p ids 0 in
    let new := profile_value (plus_profile x) 0 in
    let old := dual (profile_value (minus_profile x) 0) in
    let convert r then_value t :=
      let entry := at_value (current_values p) (coordinates 0 r) in
      if formula_eqb entry then_value then t else rewrite_context entry then_value t (f 0 r) in
    reorder [old;new] (convert 1 new (convert 0 old q)).
End Decoration.

Definition transfer G root B a P s (lift : tree) (births : nat -> tree) :=
  let B' := (a,P)::B in
  let old := profile_at G root B s in
  let new := profile_at G root B' s in
  if nonempty s then
    let body := if is_greatest a then B else B' in
    let all := map (fun i => (S i,profile_at G root body (one_slot i))) (body_sites G a) in
    let x := TransferInput G B a P new old all in
    replay_transfer x (vertices x) lift births
  else identity_on FBot.
