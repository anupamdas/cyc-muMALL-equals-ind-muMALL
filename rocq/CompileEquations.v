(** Evidence-producing algebra for finite positive equation systems. The
    lookup keys stay fixed as rows are projected, permuted or pinned. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel EquationTerms ProofBuild Substitution.
Import ListNotations.

Definition table (X : Type) := list (nat * X).
Fixpoint get {X} (fallback : X) (xs : table X) (k : nat) : X :=
  match xs with [] => fallback
  | (j,v)::rest => if k =? j then v else get fallback rest k
  end.
Definition at_value (xs : table formula) := get FZero xs.
Definition at_proof (xs : table tree) := get bad_tree xs.

Fixpoint locate (k : nat) (xs : list nat) : option nat :=
  match xs with [] => None
  | j::rest => if k =? j then Some 0 else option_map S (locate k rest)
  end.

Inductive expr :=
| Constant (a : formula) | Reference (k : nat)
| EPar (a b : expr) | ETensor (a b : expr)
| EPlus (a b : expr) | EWith (a b : expr).
Fixpoint encode (binds : list nat) (a : expr) : formula :=
  match a with
  | Constant f => f
  | Reference k =>
      FVar (match locate k binds with Some i => i | None => length binds + k end)
  | EPar b c => FPar (encode binds b) (encode binds c)
  | ETensor b c => FTensor (encode binds b) (encode binds c)
  | EPlus b c => FPlus (encode binds b) (encode binds c)
  | EWith b c => FWith (encode binds b) (encode binds c)
  end.
Fixpoint dual_expr (a : expr) : expr :=
  match a with
  | Constant f => Constant (dual f)
  | Reference k => Reference k
  | EPar b c => ETensor (dual_expr b) (dual_expr c)
  | ETensor b c => EPar (dual_expr b) (dual_expr c)
  | EPlus b c => EWith (dual_expr b) (dual_expr c)
  | EWith b c => EPlus (dual_expr b) (dual_expr c)
  end.
Fixpoint rename_expr (rho : nat -> nat) (a : expr) : expr :=
  match a with
  | Constant f => Constant f
  | Reference k => Reference (rho k)
  | EPar b c => EPar (rename_expr rho b) (rename_expr rho c)
  | ETensor b c => ETensor (rename_expr rho b) (rename_expr rho c)
  | EPlus b c => EPlus (rename_expr rho b) (rename_expr rho c)
  | EWith b c => EWith (rename_expr rho b) (rename_expr rho c)
  end.

Definition eval_expr (a : expr) env := eval (at_value env) (encode [] a).
Definition expr_map a s t w := map_ent (encode [] a) (at_value s) (at_value t) w.

Record row := Row { name : nat; rank : nat; rhs : expr }.
Definition even_rank (r : row) := Nat.even (rank r).

Fixpoint insert_row (r : row) (rows : list row) : list row :=
  match rows with [] => [r]
  | h::rest => if rank r <=? rank h then r::rows else h::insert_row r rest
  end.
Fixpoint sort_rows (rows : list row) : list row :=
  match rows with [] => [] | r::rest => insert_row r (sort_rows rest) end.

Fixpoint uses (idx : nat) (b : formula) : bool :=
  match b with
  | FVar i => idx =? i
  | FPar c d | FTensor c d | FWith c d | FPlus c d => uses idx c || uses idx d
  | FMu c | FNu c => uses (S idx) c
  | _ => false
  end.
Definition scalar (greatest : bool) (b : formula) : formula :=
  if uses 0 b then
    if formula_eqb b (FVar 0) then if greatest then FTop else FZero
    else binder greatest b
  else plug 0 [FZero] b.
Definition outer_body (r : row) (rows : list row) (params : list nat) (inner : list formula) :=
  plug 0 (rev inner) (encode (rev (map name (r::rows)) ++ params) (rhs r)).
Fixpoint solve_open_context (rows : list row) (params : list nat) : list formula :=
  match rows with [] => []
  | r::rest =>
      let inner := solve_open_context rest (name r::params) in
      let a := scalar (even_rank r) (outer_body r rest params inner) in
      a :: map (plug 0 [a]) inner
  end.
Definition solve_open rows := solve_open_context rows [].
Definition open_table rows := combine (map name rows) (solve_open rows).
Definition solve rows env : table formula :=
  map (fun '(k,b) => (k,eval (at_value env) b)) (open_table rows).
Definition valuation rows env := solve rows env ++ env.

Definition heads rows env (r : row) := eval_expr (rhs r) (valuation rows env).
Definition value rows env k := at_value (valuation rows env) k.
Definition infer_bound r rest env (c : formula) (p : tree) : tree :=
  let b := subst_env 1 (at_value env) (outer_body r rest [] (solve_open_context rest [name r])) in
  let a := scalar (even_rank r) b in
  if uses 0 b then
    if formula_eqb b (FVar 0) then
      if even_rank r then reorder [dual c; FTop] (Leaf RTop [FTop;dual c])
      else Leaf RTop [FTop;c]
    else bound_scalar (even_rank r) a c p
  else if even_rank r then reorder [dual c;a] p
       else reorder [dual a;c] p.
Definition inferred r rows env : tree * tree :=
  let a := value rows env (name r) in let b := heads rows env r in
  if formula_eqb a b then (identity_on a,identity_on a)
  else unfold_pair a.

Definition evidence (s t : table formula) (proofs : table tree) i :=
  if formula_eqb (at_value s i) (at_value t i)
  then identity_on (at_value s i) else at_proof proofs i.
Definition map_values rows s t (p : nat -> tree) : table tree :=
  map (fun '(i,f) => (i,map_ent f (at_value s) (at_value t) p)) (open_table rows).
Definition compose_tables (ks : list nat) s t u p q : table tree :=
  map (fun i => (i,trans (at_value s i) (at_value t i) (at_value u i)
                    (evidence s t p i) (evidence t u q i))) ks.

Fixpoint block_bound (greatest : bool) (block inner : list row)
    (env candidate : table formula) (prem : table tree) : table tree :=
  match block with [] => []
  | r::rs =>
      let x := name r in let c := at_value candidate x in
      let y := (x,c)::env in
      let tail := rs ++ inner in
      let source := candidate ++ valuation inner (candidate ++ env) in
      let midway := valuation tail y in
      let inner_e := block_bound greatest rs inner y candidate prem in
      let m :=
        if greatest then map_values inner source midway (evidence source midway inner_e)
        else map_values inner midway source (evidence midway source inner_e) in
      let u := eval_expr (rhs r) source in
      let v := eval_expr (rhs r) midway in
      let p :=
        if greatest then trans c u v (at_proof prem x) (expr_map (rhs r) source midway
                         (evidence source midway (inner_e ++ m)))
        else trans v u c (expr_map (rhs r) midway source
                         (evidence midway source (inner_e ++ m))) (at_proof prem x) in
      let head_proof := infer_bound r tail env c p in
      let all := valuation (r::tail) env in
      let end_env := (x,at_value all x)::env in
      let end_e :=
        if greatest then map_values tail y end_env (evidence y end_env [(x,head_proof)])
        else map_values tail end_env y (evidence end_env y [(x,head_proof)]) in
      (x,head_proof) ::
        if greatest then compose_tables (map name rs) source midway all inner_e end_e
        else compose_tables (map name rs) all midway source end_e inner_e
  end.

Definition among k ks := existsb (Nat.eqb k) ks.
Definition without_keys ks := filter (fun r => negb (among (name r) ks)).
Definition without k := without_keys [k].
Definition values_of ns vals := map (fun i => (i,at_value vals i)) ns.

(** In a homogeneous block the old and new solutions can be compared
    by extremality, keeping every pinned coordinate at its old value. *)
Definition pin_block (greatest : bool) rows env pins :=
  let a := valuation rows env in
  let pinned := without_keys pins rows in
  let pinned_env := values_of pins a ++ env in
  let b := valuation pinned pinned_env in
  let comparison rs e r := (if greatest then fst else snd) (inferred r rs e) in
  let near := block_bound greatest pinned [] pinned_env a
    (map (fun r => (name r,comparison rows env r)) pinned) in
  let premise r :=
    if among (name r) pins then
      let c := at_value a (name r) in
      let x := eval_expr (rhs r) a in let y := eval_expr (rhs r) b in
      let w := comparison rows env r in
      if greatest
      then trans c x y w (expr_map (rhs r) a b (evidence a b near))
      else trans y x c (expr_map (rhs r) b a (evidence b a near)) w
    else comparison pinned pinned_env r in
  let far := block_bound greatest rows [] env b
    (map (fun r => (name r,premise r)) rows) in
  if greatest then (near,far) else (far,near).

(** Exact pinning in a mixed hierarchy. At an outer solution a, pin the
    inner values computed at a. To compare the two outer solutions, also
    compare the pinning carried out at the new outer solution b. *)
Fixpoint pin_exact_many (rows : list row) (env : table formula) (pins : list nat)
    : table tree * table tree :=
  match rows with [] => ([],[])
  | r::tail =>
      let node := name r in
      let a_all := valuation rows env in
      let a := at_value a_all node in
      let new_env := values_of pins a_all ++ env in
      let new_tail := without_keys pins tail in
      let b_rows := without_keys pins rows in
      let b_all := valuation b_rows new_env in
      let b := at_value b_all node in
      let ks := map name new_tail in
      if forallb (fun j => formula_eqb (at_value a_all j) (at_value b_all j)) (map name b_rows) then
        let ids := map (fun j => (j,identity_on (at_value a_all j))) (map name b_rows) in (ids,ids)
      else if among node pins then
        pin_exact_many tail ((node,a)::env) (remove Nat.eq_dec node pins)
      else
        let greatest := even_rank r in
        if forallb (fun z => Bool.eqb greatest (even_rank z)) tail then pin_block greatest rows env pins
        else
        let a_env := (node,a)::env in
        let a_new_env := (node,a)::new_env in
        let a_pin := valuation new_tail a_new_env in
        let '(ax,xa) := pin_exact_many tail a_env pins in
        let fa := eval_expr (rhs r) a_all in
        let ga := eval_expr (rhs r) a_pin in
        let a_eq := inferred r rows env in
        let a_g := trans a fa ga (fst a_eq) (expr_map (rhs r) a_all a_pin (evidence a_all a_pin ax)) in
        let g_a := trans ga fa a (expr_map (rhs r) a_pin a_all (evidence a_pin a_all xa)) (snd a_eq) in
        let near := infer_bound r new_tail new_env a (if greatest then a_g else g_a) in
        let b_env := (node,b)::env in
        let b_old := valuation tail b_env in
        let at_cb := (node,b)::values_of pins b_old ++ env in
        let at_c := (node,b)::new_env in
        let cb_pin := valuation new_tail at_cb in
        let '(bx,xb) := pin_exact_many tail b_env pins in
        let cb_cmp :=
          if greatest then map_values tail a_env b_env (evidence a_env b_env [(node,near)])
          else map_values tail b_env a_env (evidence b_env a_env [(node,near)]) in
        let far :=
          if greatest then
            let step := map_values new_tail at_c at_cb (evidence at_c at_cb cb_cmp) in
            let cp := compose_tables ks b_all cb_pin b_old step xb in
            let next := expr_map (rhs r) b_all b_old (evidence b_all b_old (cp++cb_cmp)) in
            let gb := eval_expr (rhs r) b_all in let fb := eval_expr (rhs r) b_old in
            infer_bound r tail env b
              (trans b gb fb (fst (inferred r b_rows new_env)) next)
          else
            let step := map_values new_tail at_cb at_c (evidence at_cb at_c cb_cmp) in
            let cp := compose_tables ks b_old cb_pin b_all bx step in
            let next := expr_map (rhs r) b_old b_all (evidence b_old b_all (cp++cb_cmp)) in
            let gb := eval_expr (rhs r) b_all in let fb := eval_expr (rhs r) b_old in
            infer_bound r tail env b
              (trans fb gb b next (snd (inferred r b_rows new_env))) in
        let ab := if greatest then near else far in
        let ba := if greatest then far else near in
        let nb_env := (node,b)::new_env in
        let m_ab := map_values new_tail a_new_env nb_env (evidence a_new_env nb_env [(node,ab)]) in
        let m_ba := map_values new_tail nb_env a_new_env (evidence nb_env a_new_env [(node,ba)]) in
        ((node,ab)::compose_tables ks a_all a_pin b_all ax m_ab,
         (node,ba)::compose_tables ks b_all a_pin a_all m_ba xa)
  end.

Definition pin_exact rows env k := pin_exact_many rows env [k].

Definition lookup_row rows i :=
  match find (fun r => name r =? i) rows with
  | Some r => r | None => Row i 0 (Constant FZero)
  end.
Definition block_of (p : nat) := filter (fun r => rank r =? p).
Definition after_block (p : nat) := filter (fun r => negb (rank r =? p)).
Definition duplicate (pi : nat -> nat) (rows : list row) (values : table formula) : table formula :=
  map (fun r => (name r, at_value values (pi (name r)))) rows.
Definition fibre (rs : list row) (pi : nat -> nat) k :=
  filter (fun r => pi (name r) =? k) rs.
Fixpoint index_of_row x (rs : list row) : nat :=
  match rs with [] => 0 | r::rest => if x =? name r then 0 else S (index_of_row x rest) end.

(** Blockwise comparison along the projection from copied keys. *)
Fixpoint copy_values (fuel : nat) (original copied : list row) (pi : nat -> nat)
    (env env' : table formula) : table tree * table tree :=
  match fuel,original with
  | S n,r::_ =>
      let p := rank r in let greatest := even_rank r in
      let os := block_of p original in let is := after_block p original in
      let cs := block_of p copied in let js := after_block p copied in
      let va := valuation original env in let vb := valuation copied env' in
      let vba := duplicate pi cs va in
      let va_all := duplicate pi copied va ++ env' in
      if forallb (fun r => formula_eqb (at_value va_all (name r)) (at_value vb (name r))) copied
      then let t := map (fun r => (name r,identity_on (at_value vb (name r)))) copied in (t,t)
      else
      let fib k := fibre cs pi k in
      let vals k := map (fun z => at_value vb (name z)) (fib k) in
      let reduced := map (fun z => (name z,
            if greatest then join_list (vals (name z)) else meet_list (vals (name z)))) os in
      let vreduced := duplicate pi cs reduced in
      let nba := valuation js (vba++env') in
      let nm := valuation is (reduced++env) in
      let nbm := valuation js (vreduced++env') in
      let '(up_a,down_a) := copy_values n is js pi (va++env) (vba++env') in
      let '(up_m,down_m) := copy_values n is js pi (reduced++env) (vreduced++env') in
      let lift_a := va_all in
      let lift_m := duplicate pi copied nm ++ env' in
      let near := block_bound greatest cs js env' vba
        (map (fun z =>
          let k := pi (name z) in let y := at_value va k in
          let rz := lookup_row original k in
          let ra := eval_expr (rhs rz) va in let rb := eval_expr (rhs z) nba in
          let ev := inferred rz original env in
          (name z, if greatest
            then trans y ra rb (fst ev) (expr_map (rhs z) lift_a nba (evidence lift_a nba up_a))
            else trans rb ra y (expr_map (rhs z) nba lift_a (evidence nba lift_a down_a)) (snd ev))) cs) in
      let glb := map (fun z =>
          let key := name z in let k := pi key in let i := index_of_row key (fib k) in
          (key, if greatest then join_inj (vals k) i else meet_proj (vals k) i)) cs in
      let vm_iso :=
        if greatest then map_values js (vb++env') (vreduced++env') (evidence vb nbm glb)
        else map_values js (vreduced++env') (vb++env') (evidence nbm vb glb) in
      let med := block_bound greatest os is env reduced
        (map (fun z =>
          let k := name z in let b := eval_expr (rhs z) nm in
          let each := map (fun q =>
            let j := name q in let old := at_value vb j in
            let rb := eval_expr (rhs q) vb in let rm := eval_expr (rhs q) nbm in
            let ev := inferred q copied env' in
            if greatest then
              trans old rm b
                (trans old rb rm (fst ev) (expr_map (rhs q) vb nbm (evidence vb nbm (glb++vm_iso))))
                (expr_map (rhs q) nbm lift_m (evidence nbm lift_m down_m))
            else
              trans b rm old (expr_map (rhs q) lift_m nbm (evidence lift_m nbm up_m))
                (trans rm rb old
                  (expr_map (rhs q) nbm vb (evidence nbm vb (glb++vm_iso))) (snd ev))) (fib k) in
          (k, if greatest then join_from (vals k) b each else meet_into b (vals k) each)) os) in
      let far := map (fun z =>
         let j := name z in let k := pi j in
         let a := at_value va k in let b := at_value vb j in let m := at_value reduced k in
         (j, if greatest
             then trans b m a (at_proof glb j) (at_proof med k)
             else trans a m b (at_proof med k) (at_proof glb j))) cs in
      let '(eq_up,eq_down) := if greatest then (near,far) else (far,near) in
      let change_up := map_values js (vba++env') (vb++env') (evidence nba vb eq_up) in
      let change_down := map_values js (vb++env') (vba++env') (evidence vb nba eq_down) in
      (eq_up ++ compose_tables (map name js) lift_a nba vb up_a change_up,
       eq_down ++ compose_tables (map name js) vb nba lift_a change_down down_a)
  | _,_ => ([],[])
  end.
