(** Deterministic sequent macros. The compiler checks the resulting
    primitive inference tree against the inductive kernel. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel EquationTerms Substitution.
Import ListNotations.

Definition bad_tree : tree := Leaf ROne [].

Fixpoint seek (a : formula) (g : sequent) : option nat :=
  match g with [] => None
  | b :: s => if formula_eqb a b then Some 0 else option_map S (seek a s)
  end.

Fixpoint erase (a : formula) (g : sequent) : sequent :=
  match g with [] => []
  | b :: s => if formula_eqb a b then s else b :: erase a s
  end.

Fixpoint erase_all (xs : sequent) (g : sequent) : sequent :=
  match xs with [] => g | x :: rest => erase_all rest (erase x g) end.

Fixpoint pull (start steps : nat) (t : tree) : tree :=
  match steps with
  | 0 => t
  | S k =>
    match adjacent (start+k) (root t) with
    | Some h => pull start k (Unary (REx (start+k)) h t)
    | None => bad_tree
    end
  end.

Fixpoint reorder_from (pre : nat) (want : sequent) (p : tree) : tree :=
  match want with
  | [] => p
  | a :: rest =>
    match seek a (skipn pre (root p)) with
    | Some k => reorder_from (S pre) rest (pull pre k p)
    | None => bad_tree
    end
  end.

Definition reorder g p :=
  if sequent_eqb g (root p) then p
  else let q := reorder_from 0 g p in
       if sequent_eqb g (root q) then q else bad_tree.

Definition intro_bot p := Unary RBot (FBot :: root p) p.
Definition intro_par a b p :=
  let g := erase_all [a;b] (root p) in
  Unary RPar (FPar a b :: g) (reorder (a::b::g) p).

Definition intro_tensor a b p q :=
  let g := erase a (root p) in let h := erase b (root q) in
  Binary (RTensor (length g)) (FTensor a b :: g ++ h)
    (reorder (a::g) p) (reorder (b::h) q).

Definition intro_with a b p q :=
  let g := erase a (root p) in
  Binary RWith (FWith a b :: g) (reorder (a::g) p) (reorder (b::g) q).

Definition intro_plus (left : bool) a b p :=
  let principal := if left then a else b in
  let g := erase principal (root p) in
  Unary (if left then RPlusL else RPlusR) (FPlus a b :: g)
    (reorder (principal::g) p).

Definition cut_on a p q :=
  let g := erase a (root p) in let h := erase (dual a) (root q) in
  Binary (RCut (length g) a) (g++h)
    (reorder (a::g) p) (reorder (dual a::h) q).

Definition identity_on a := Leaf RAx [dual a; a].

Fixpoint par_list xs :=
  match xs with [] => FBot | [a] => a | a :: rest => FPar a (par_list rest) end.

Fixpoint pack xs p :=
  match xs with
  | [] => intro_bot p
  | [a] => reorder (a :: erase a (root p)) p
  | a :: rest => intro_par a (par_list rest) (pack rest p)
  end.

Fixpoint par_identity xs :=
  match xs with
  | [] => Leaf ROne [FOne]
  | [a] => identity_on a
  | a :: rest => intro_tensor (dual a) (dual (par_list rest))
                  (identity_on a) (par_identity rest)
  end.

Definition unpack xs p := cut_on (par_list xs) p (par_identity xs).
Definition trans a b c p q := reorder [dual a; c] (cut_on b p q).
Definition rewrite_context a b p w := cut_on a p (reorder [dual a; b] w).

Definition ent_tensor_tree a b c d p q :=
  let t := intro_tensor c d p q in
  reorder [dual (FTensor a b); FTensor c d] (intro_par (dual a) (dual b) t).
Definition ent_par_tree a b c d p q :=
  let t := intro_tensor (dual a) (dual b) p q in
  reorder [dual (FPar a b); FPar c d] (intro_par c d t).
Definition ent_plus_tree a b c d p q :=
  reorder [dual (FPlus a b); FPlus c d]
    (intro_with (dual a) (dual b) (intro_plus true c d p) (intro_plus false c d q)).
Definition ent_with_tree a b c d p q :=
  reorder [dual (FWith a b); FWith c d]
    (intro_with c d (intro_plus true (dual a) (dual b) p)
                    (intro_plus false (dual a) (dual b) q)).

Definition coind_tree body c p :=
  reorder [dual c; FNu body]
    (Binary (RCoind c) [FNu body; dual c] (Leaf RAx [c;dual c])
      (reorder [dual c;inst body c] p)).
Definition ind_tree body c p :=
  let b := dual body in
  Binary (RCoind (dual c)) [FNu b;c] (identity_on c)
    (reorder [c;inst b (dual c)] p).
Definition mu_in_tree b :=
  let a := FMu b in let v := inst b a in
  reorder [dual v;a] (Unary RMu [a;dual v] (Leaf RAx [v;dual v])).
Definition nu_out_tree b :=
  let a := FNu b in let v := inst b a in
  Unary RMu [dual a;v] (identity_on v).

Fixpoint map_ent (f : formula) (s t : nat -> formula) (hyp : nat -> tree) : tree :=
  let a := eval s f in let b := eval t f in
  if formula_eqb a b then identity_on a else
  match f with
  | FVar i => hyp i
  | FTensor a b => ent_tensor_tree (eval s a) (eval s b) (eval t a) (eval t b)
                      (map_ent a s t hyp) (map_ent b s t hyp)
  | FPar a b => ent_par_tree (eval s a) (eval s b) (eval t a) (eval t b)
                      (map_ent a s t hyp) (map_ent b s t hyp)
  | FPlus a b => ent_plus_tree (eval s a) (eval s b) (eval t a) (eval t b)
                      (map_ent a s t hyp) (map_ent b s t hyp)
  | FWith a b => ent_with_tree (eval s a) (eval s b) (eval t a) (eval t b)
                      (map_ent a s t hyp) (map_ent b s t hyp)
  | FMu g =>
      let gs := subst_env 1 s g in let gt := subst_env 1 t g in
      let c := FMu gt in
      let w := map_ent g (consenv c s) (consenv c t)
                          (fun i => match i with 0 => identity_on c | S j => hyp j end) in
      ind_tree gs c (trans (inst gs c) (inst gt c) c w (mu_in_tree gt))
  | FNu g =>
      let gs := subst_env 1 s g in let gt := subst_env 1 t g in
      let c := FNu gs in
      let w := map_ent g (consenv c s) (consenv c t)
                          (fun i => match i with 0 => identity_on c | S j => hyp j end) in
      coind_tree gt c (trans c (inst gs c) (inst gt c) (nu_out_tree gs) w)
  | _ => identity_on a
  end.

Definition map_inst b a c w :=
  map_ent b (consenv a (fun _ => FZero)) (consenv c (fun _ => FZero))
            (fun i => match i with 0 => w | S _ => identity_on FZero end).
Definition unfold_pair (a : formula) : tree * tree :=
  match a with
  | FMu b =>
      let v := inst b a in let w := mu_in_tree b in
      (ind_tree b v (map_inst b v a w), w)
  | FNu b =>
      let v := inst b a in let w := nu_out_tree b in
      (w, coind_tree b v (map_inst b a v w))
  | _ => (identity_on a, identity_on a)
  end.
Definition bound_scalar (greatest : bool) a cand p :=
  match a with
  | FMu g => ind_tree g cand p
  | FNu g => coind_tree g cand p
  | _ => if greatest then reorder [dual cand;a] p else reorder [dual a;cand] p
  end.

Fixpoint meet_list xs :=
  match xs with [] => FTop | [a] => a | a::rest => FWith a (meet_list rest) end.
Fixpoint join_list xs :=
  match xs with [] => FZero | [a] => a | a::rest => FPlus a (join_list rest) end.
Fixpoint meet_into a xs (each : list tree) : tree :=
  match xs,each with
  | [],_ => Leaf RTop [FTop;dual a]
  | [b],p::_ => p
  | b::rest,p::ps => reorder [dual a;meet_list xs]
        (intro_with b (meet_list rest) p (meet_into a rest ps))
  | _,_ => bad_tree
  end.
Fixpoint join_from xs b (each : list tree) : tree :=
  match xs,each with
  | [],_ => Leaf RTop [FTop;b]
  | [a],p::_ => p
  | a::rest,p::ps => intro_with (dual a) (dual (join_list rest)) p (join_from rest b ps)
  | _,_ => bad_tree
  end.
Fixpoint join_inj xs (i : nat) : tree :=
  match xs with
  | [] => bad_tree
  | [a] => identity_on a
  | a::rest =>
     let f := join_list rest in
     match i with
     | 0 => reorder [dual a;join_list xs] (intro_plus true a f (identity_on a))
     | S j => reorder [dual (nth j rest FZero);join_list xs]
                         (intro_plus false a f (join_inj rest j))
     end
  end.
Definition meet_proj xs i :=
  reorder [dual (meet_list xs); nth i xs FTop] (join_inj (map dual xs) i).
