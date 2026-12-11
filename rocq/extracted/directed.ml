
type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val implb : bool -> bool -> bool **)

let implb b1 b2 =
  if b1 then b2 else true

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

type nat =
| O
| S of nat

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> nat **)

let rec length = function
| [] -> O
| _ :: l' -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type ('a, 'p) sigT =
| ExistT of 'a * 'p



(** val pred : nat -> nat **)

let pred n = match n with
| O -> n
| S u -> u

(** val add : nat -> nat -> nat **)

let rec add n m =
  match n with
  | O -> m
  | S p -> S (add p m)

(** val mul : nat -> nat -> nat **)

let rec mul n m =
  match n with
  | O -> O
  | S p -> add m (mul p m)

(** val sub : nat -> nat -> nat **)

let rec sub n m =
  match n with
  | O -> n
  | S k -> (match m with
            | O -> n
            | S l -> sub k l)

(** val bool_dec : bool -> bool -> bool **)

let bool_dec b1 b2 =
  if b1 then if b2 then true else false else if b2 then false else true

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Nat =
 struct
  (** val sub : nat -> nat -> nat **)

  let rec sub n m =
    match n with
    | O -> n
    | S k -> (match m with
              | O -> n
              | S l -> sub k l)

  (** val eqb : nat -> nat -> bool **)

  let rec eqb n m =
    match n with
    | O -> (match m with
            | O -> true
            | S _ -> false)
    | S n' -> (match m with
               | O -> false
               | S m' -> eqb n' m')

  (** val leb : nat -> nat -> bool **)

  let rec leb n m =
    match n with
    | O -> true
    | S n' -> (match m with
               | O -> false
               | S m' -> leb n' m')

  (** val ltb : nat -> nat -> bool **)

  let ltb n m =
    leb (S n) m

  (** val compare : nat -> nat -> comparison **)

  let rec compare n m =
    match n with
    | O -> (match m with
            | O -> Eq
            | S _ -> Lt)
    | S n' -> (match m with
               | O -> Gt
               | S m' -> compare n' m')

  (** val max : nat -> nat -> nat **)

  let rec max n m =
    match n with
    | O -> m
    | S n' -> (match m with
               | O -> n
               | S m' -> S (max n' m'))

  (** val min : nat -> nat -> nat **)

  let rec min n m =
    match n with
    | O -> O
    | S n' -> (match m with
               | O -> O
               | S m' -> S (min n' m'))

  (** val even : nat -> bool **)

  let rec even = function
  | O -> true
  | S n0 -> (match n0 with
             | O -> false
             | S n' -> even n')

  (** val divmod : nat -> nat -> nat -> nat -> nat * nat **)

  let rec divmod x y q u =
    match x with
    | O -> (q, u)
    | S x' ->
      (match u with
       | O -> divmod x' y (S q) y
       | S u' -> divmod x' y q u')

  (** val div : nat -> nat -> nat **)

  let div x y = match y with
  | O -> y
  | S y' -> fst (divmod x y' O y')

  (** val modulo : nat -> nat -> nat **)

  let modulo x = function
  | O -> x
  | S y' -> sub y' (snd (divmod x y' O y'))

  (** val eq_dec : nat -> nat -> bool **)

  let rec eq_dec n m =
    match n with
    | O -> (match m with
            | O -> true
            | S _ -> false)
    | S n0 -> (match m with
               | O -> false
               | S n1 -> eq_dec n0 n1)
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> []
| S len0 -> start :: (seq (S start) len0)

(** val nth : nat -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n l default =
  match n with
  | O -> (match l with
          | [] -> default
          | x :: _ -> x)
  | S m -> (match l with
            | [] -> default
            | _ :: l' -> nth m l' default)

(** val firstn : nat -> 'a1 list -> 'a1 list **)

let rec firstn n l =
  match n with
  | O -> []
  | S n0 -> (match l with
             | [] -> []
             | a :: l0 -> a :: (firstn n0 l0))

(** val skipn : nat -> 'a1 list -> 'a1 list **)

let rec skipn n l =
  match n with
  | O -> l
  | S n0 -> (match l with
             | [] -> []
             | _ :: l0 -> skipn n0 l0)

(** val hd : 'a1 -> 'a1 list -> 'a1 **)

let hd default = function
| [] -> default
| x :: _ -> x

(** val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let rec in_dec h a = function
| [] -> false
| a0 :: l0 -> let s = h a0 a in if s then true else in_dec h a l0

(** val nth_error : 'a1 list -> nat -> 'a1 option **)

let rec nth_error l = function
| O -> (match l with
        | [] -> None
        | x :: _ -> Some x)
| S n0 -> (match l with
           | [] -> None
           | _ :: l' -> nth_error l' n0)

(** val remove : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list **)

let rec remove eq_dec0 x = function
| [] -> []
| y :: tl ->
  if eq_dec0 x y then remove eq_dec0 x tl else y :: (remove eq_dec0 x tl)

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool **)

let rec list_eq_dec eq_dec0 l l' =
  match l with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | a :: l0 ->
    (match l' with
     | [] -> false
     | a0 :: l1 -> if eq_dec0 a a0 then list_eq_dec eq_dec0 l0 l1 else false)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| [] -> None
| x :: tl -> if f x then Some x else find f tl

(** val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec combine l l' =
  match l with
  | [] -> []
  | x :: tl ->
    (match l' with
     | [] -> []
     | y :: tl' -> (x, y) :: (combine tl tl'))

(** val list_prod : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec list_prod l l' =
  match l with
  | [] -> []
  | x :: t -> app (map (fun y -> (x, y)) l') (list_prod t l')

(** val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec nodup decA = function
| [] -> []
| x :: xs -> if in_dec decA x xs then nodup decA xs else x :: (nodup decA xs)

type formula =
| FZero
| FTop
| FBot
| FOne
| FAtom of nat * bool
| FVar of nat
| FPar of formula * formula
| FTensor of formula * formula
| FPlus of formula * formula
| FWith of formula * formula
| FMu of formula
| FNu of formula

type sequent = formula list

(** val scoped : nat -> formula -> bool **)

let rec scoped depth = function
| FVar i -> Nat.ltb i depth
| FPar (b, c) -> (&&) (scoped depth b) (scoped depth c)
| FTensor (b, c) -> (&&) (scoped depth b) (scoped depth c)
| FPlus (b, c) -> (&&) (scoped depth b) (scoped depth c)
| FWith (b, c) -> (&&) (scoped depth b) (scoped depth c)
| FMu b -> scoped (S depth) b
| FNu b -> scoped (S depth) b
| _ -> true

(** val closed_seq : sequent -> bool **)

let closed_seq g0 =
  forallb (scoped O) g0

(** val dual : formula -> formula **)

let rec dual = function
| FZero -> FTop
| FTop -> FZero
| FBot -> FOne
| FOne -> FBot
| FAtom (i, p) -> FAtom (i, (negb p))
| FVar i -> FVar i
| FPar (b, c) -> FTensor ((dual b), (dual c))
| FTensor (b, c) -> FPar ((dual b), (dual c))
| FPlus (b, c) -> FWith ((dual b), (dual c))
| FWith (b, c) -> FPlus ((dual b), (dual c))
| FMu b -> FNu (dual b)
| FNu b -> FMu (dual b)

(** val subst_closed : nat -> formula -> formula -> formula **)

let rec subst_closed d t a = match a with
| FVar i ->
  (match Nat.compare i d with
   | Eq -> t
   | Lt -> FVar i
   | Gt -> FVar (pred i))
| FPar (b, c) -> FPar ((subst_closed d t b), (subst_closed d t c))
| FTensor (b, c) -> FTensor ((subst_closed d t b), (subst_closed d t c))
| FPlus (b, c) -> FPlus ((subst_closed d t b), (subst_closed d t c))
| FWith (b, c) -> FWith ((subst_closed d t b), (subst_closed d t c))
| FMu b -> FMu (subst_closed (S d) t b)
| FNu b -> FNu (subst_closed (S d) t b)
| _ -> a

(** val inst : formula -> formula -> formula **)

let inst body0 t =
  subst_closed O t body0

(** val formula_dec : formula -> formula -> bool **)

let rec formula_dec f x =
  match f with
  | FZero -> (match x with
              | FZero -> true
              | _ -> false)
  | FTop -> (match x with
             | FTop -> true
             | _ -> false)
  | FBot -> (match x with
             | FBot -> true
             | _ -> false)
  | FOne -> (match x with
             | FOne -> true
             | _ -> false)
  | FAtom (id, pol) ->
    (match x with
     | FAtom (id0, pol0) ->
       if Nat.eq_dec id id0 then bool_dec pol pol0 else false
     | _ -> false)
  | FVar i -> (match x with
               | FVar i0 -> Nat.eq_dec i i0
               | _ -> false)
  | FPar (a, b) ->
    (match x with
     | FPar (a0, b0) -> if formula_dec a a0 then formula_dec b b0 else false
     | _ -> false)
  | FTensor (a, b) ->
    (match x with
     | FTensor (a0, b0) ->
       if formula_dec a a0 then formula_dec b b0 else false
     | _ -> false)
  | FPlus (a, b) ->
    (match x with
     | FPlus (a0, b0) -> if formula_dec a a0 then formula_dec b b0 else false
     | _ -> false)
  | FWith (a, b) ->
    (match x with
     | FWith (a0, b0) -> if formula_dec a a0 then formula_dec b b0 else false
     | _ -> false)
  | FMu body0 ->
    (match x with
     | FMu body1 -> formula_dec body0 body1
     | _ -> false)
  | FNu body0 ->
    (match x with
     | FNu body1 -> formula_dec body0 body1
     | _ -> false)

(** val sequent_dec : formula list -> formula list -> bool **)

let sequent_dec =
  list_eq_dec formula_dec

(** val premises_dec : formula list list -> formula list list -> bool **)

let premises_dec =
  list_eq_dec sequent_dec

(** val formula_eqb : formula -> formula -> bool **)

let formula_eqb a b =
  if formula_dec a b then true else false

(** val sequent_eqb : sequent -> sequent -> bool **)

let sequent_eqb g0 h =
  if sequent_dec g0 h then true else false

(** val premises_eqb : sequent list -> sequent list -> bool **)

let premises_eqb u v =
  if premises_dec u v then true else false

type rule =
| RAx
| RCut of nat * formula
| REx of nat
| RPar
| RTensor of nat
| RPlusL
| RPlusR
| RWith
| ROne
| RBot
| RTop
| RMu
| RCoind of formula

(** val adjacent : nat -> sequent -> sequent option **)

let rec adjacent i g0 =
  match i with
  | O ->
    (match g0 with
     | [] -> None
     | a :: l ->
       (match l with
        | [] -> None
        | b :: delta -> Some (b :: (a :: delta))))
  | S j ->
    (match g0 with
     | [] -> None
     | a :: delta -> option_map (fun x -> a :: x) (adjacent j delta))

(** val premises : rule -> sequent -> sequent list option **)

let premises r g0 =
  match r with
  | RAx ->
    (match g0 with
     | [] -> None
     | a :: l ->
       (match l with
        | [] -> None
        | b :: l0 ->
          (match l0 with
           | [] -> if formula_eqb (dual a) b then Some [] else None
           | _ :: _ -> None)))
  | RCut (k, a) ->
    if (&&) (Nat.leb k (length g0)) (scoped O a)
    then Some ((a :: (firstn k g0)) :: (((dual a) :: (skipn k g0)) :: []))
    else None
  | REx i -> option_map (fun h -> h :: []) (adjacent i g0)
  | RPar ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FPar (a, b) -> Some ((a :: (b :: s)) :: [])
        | _ -> None))
  | RTensor k ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FTensor (a, b) ->
          if Nat.leb k (length s)
          then Some ((a :: (firstn k s)) :: ((b :: (skipn k s)) :: []))
          else None
        | _ -> None))
  | RPlusL ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FPlus (a, _) -> Some ((a :: s) :: [])
        | _ -> None))
  | RPlusR ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FPlus (_, b) -> Some ((b :: s) :: [])
        | _ -> None))
  | RWith ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FWith (a, b) -> Some ((a :: s) :: ((b :: s) :: []))
        | _ -> None))
  | ROne ->
    (match g0 with
     | [] -> None
     | f :: l ->
       (match f with
        | FOne -> (match l with
                   | [] -> Some []
                   | _ :: _ -> None)
        | _ -> None))
  | RBot ->
    (match g0 with
     | [] -> None
     | f :: s -> (match f with
                  | FBot -> Some (s :: [])
                  | _ -> None))
  | RTop ->
    (match g0 with
     | [] -> None
     | f :: _ -> (match f with
                  | FTop -> Some []
                  | _ -> None))
  | RMu ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FMu b -> Some (((inst b (FMu b)) :: s) :: [])
        | _ -> None))
  | RCoind c ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FNu b ->
          if scoped O c
          then Some ((c :: s) :: (((dual c) :: ((inst b c) :: [])) :: []))
          else None
        | _ -> None))

type tree =
| Leaf of rule * sequent
| Unary of rule * sequent * tree
| Binary of rule * sequent * tree * tree

(** val root : tree -> sequent **)

let root = function
| Leaf (_, g0) -> g0
| Unary (_, g0, _) -> g0
| Binary (_, g0, _, _) -> g0

(** val check_local : rule -> sequent -> sequent list -> bool **)

let check_local r g0 ps =
  (&&) (closed_seq g0)
    (match premises r g0 with
     | Some qs -> premises_eqb qs ps
     | None -> false)

(** val check : tree -> bool **)

let rec check = function
| Leaf (r, g0) -> check_local r g0 []
| Unary (r, g0, t) -> (&&) (check_local r g0 ((root t) :: [])) (check t)
| Binary (r, g0, t, u) ->
  (&&) (check_local r g0 ((root t) :: ((root u) :: [])))
    ((&&) (check t) (check u))

(** val consenv : formula -> (nat -> formula) -> nat -> formula **)

let consenv c env = function
| O -> c
| S j -> env j

(** val subst_env : nat -> (nat -> formula) -> formula -> formula **)

let rec subst_env d env a = match a with
| FVar i -> if Nat.ltb i d then FVar i else env (sub i d)
| FPar (b, c) -> FPar ((subst_env d env b), (subst_env d env c))
| FTensor (b, c) -> FTensor ((subst_env d env b), (subst_env d env c))
| FPlus (b, c) -> FPlus ((subst_env d env b), (subst_env d env c))
| FWith (b, c) -> FWith ((subst_env d env b), (subst_env d env c))
| FMu b -> FMu (subst_env (S d) env b)
| FNu b -> FNu (subst_env (S d) env b)
| _ -> a

module ProofTerms =
 struct
  type derives =
  | Coq_dLeaf of rule * sequent
  | Coq_dUnary of rule * sequent * sequent * derives
  | Coq_dBinary of rule * sequent * sequent * sequent * derives * derives

  (** val emit : sequent -> derives -> tree **)

  let rec emit _ = function
  | Coq_dLeaf (r, g0) -> Leaf (r, g0)
  | Coq_dUnary (r, g0, s, e) -> Unary (r, g0, (emit s e))
  | Coq_dBinary (r, g0, s, t, e, f) -> Binary (r, g0, (emit s e), (emit t f))

  (** val load_tree : tree -> derives **)

  let rec load_tree = function
  | Leaf (r, g0) -> Coq_dLeaf (r, g0)
  | Unary (r, g0, p0) -> Coq_dUnary (r, g0, (root p0), (load_tree p0))
  | Binary (r, g0, p0, q) ->
    Coq_dBinary (r, g0, (root p0), (root q), (load_tree p0), (load_tree q))

  type coq_Ent = derives

  (** val local_exchange :
      formula list -> formula -> formula -> formula list -> derives -> derives **)

  let local_exchange x a b y h =
    Coq_dUnary ((REx (length x)), (app x (a :: (b :: y))),
      (app x (b :: (a :: y))), h)

  (** val flip_head :
      formula -> formula -> formula list -> derives -> derives **)

  let flip_head a b g0 =
    local_exchange [] a b g0

  (** val ent_id : formula -> coq_Ent **)

  let ent_id a =
    flip_head (dual a) a [] (Coq_dLeaf (RAx, (a :: ((dual a) :: []))))

  (** val ent_trans :
      formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent **)

  let ent_trans a b c p q =
    Coq_dBinary ((RCut ((S O), b)), ((dual a) :: (c :: [])),
      (b :: ((dual a) :: [])), ((dual b) :: (c :: [])),
      (flip_head b (dual a) [] p), q)

  (** val ent_dual : formula -> formula -> coq_Ent -> coq_Ent **)

  let ent_dual a b =
    flip_head b (dual a) []

  (** val ent_tensor :
      formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent ->
      coq_Ent **)

  let ent_tensor a b c d p q =
    Coq_dUnary (RPar, ((FPar ((dual a), (dual b))) :: ((FTensor (c,
      d)) :: [])), ((dual a) :: ((dual b) :: ((FTensor (c, d)) :: []))),
      (local_exchange ((dual a) :: []) (dual b) (FTensor (c, d)) []
        (flip_head (dual a) (FTensor (c, d)) ((dual b) :: []) (Coq_dBinary
          ((RTensor (S O)), ((FTensor (c,
          d)) :: ((dual a) :: ((dual b) :: []))), (c :: ((dual a) :: [])),
          (d :: ((dual b) :: [])), (flip_head c (dual a) [] p),
          (flip_head d (dual b) [] q))))))

  (** val ent_par :
      formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent ->
      coq_Ent **)

  let ent_par a b c d p q =
    ent_dual (FTensor ((dual c), (dual d))) (FTensor ((dual a), (dual b)))
      (ent_tensor (dual c) (dual d) (dual a) (dual b) (ent_dual a c p)
        (ent_dual b d q))

  (** val ent_plus :
      formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent ->
      coq_Ent **)

  let ent_plus a b c d p q =
    Coq_dBinary (RWith, ((FWith ((dual a), (dual b))) :: ((FPlus (c,
      d)) :: [])), ((dual a) :: ((FPlus (c, d)) :: [])), ((dual b) :: ((FPlus
      (c, d)) :: [])),
      (flip_head (dual a) (FPlus (c, d)) [] (Coq_dUnary (RPlusL, ((FPlus (c,
        d)) :: ((dual a) :: [])), (c :: ((dual a) :: [])),
        (flip_head c (dual a) [] p)))),
      (flip_head (dual b) (FPlus (c, d)) [] (Coq_dUnary (RPlusR, ((FPlus (c,
        d)) :: ((dual b) :: [])), (d :: ((dual b) :: [])),
        (flip_head d (dual b) [] q)))))

  (** val ent_with :
      formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent ->
      coq_Ent **)

  let ent_with a b c d p q =
    ent_dual (FPlus ((dual c), (dual d))) (FPlus ((dual a), (dual b)))
      (ent_plus (dual c) (dual d) (dual a) (dual b) (ent_dual a c p)
        (ent_dual b d q))

  (** val ent_coind : formula -> formula -> coq_Ent -> coq_Ent **)

  let ent_coind b c h =
    flip_head (dual c) (FNu b) [] (Coq_dBinary ((RCoind c), ((FNu
      b) :: ((dual c) :: [])), (c :: ((dual c) :: [])),
      ((dual c) :: ((inst b c) :: [])), (Coq_dLeaf (RAx,
      (c :: ((dual c) :: [])))), h))

  (** val ent_ind : formula -> formula -> coq_Ent -> coq_Ent **)

  let ent_ind b c h =
    Coq_dBinary ((RCoind (dual c)), ((FNu (dual b)) :: (c :: [])),
      ((dual c) :: (c :: [])),
      ((dual (dual c)) :: ((inst (dual b) (dual c)) :: [])), (ent_id c),
      (flip_head c (dual (inst b c)) [] h))

  (** val mu_pref : formula -> coq_Ent **)

  let mu_pref b =
    flip_head (dual (inst b (FMu b))) (FMu b) [] (Coq_dUnary (RMu, ((FMu
      b) :: ((dual (inst b (FMu b))) :: [])),
      ((inst b (FMu b)) :: ((dual (inst b (FMu b))) :: [])), (Coq_dLeaf (RAx,
      ((inst b (FMu b)) :: ((dual (inst b (FMu b))) :: []))))))

  (** val nu_post : formula -> coq_Ent **)

  let nu_post b =
    Coq_dUnary (RMu, ((FMu (dual b)) :: ((inst b (FNu b)) :: [])),
      ((inst (dual b) (FMu (dual b))) :: ((inst b (FNu b)) :: [])),
      (ent_id (inst b (FNu b))))

  (** val positive_env :
      formula -> (nat -> formula) -> (nat -> formula) -> (nat -> coq_Ent) ->
      coq_Ent **)

  let rec positive_env f s t h =
    match f with
    | FVar i -> h i
    | FPar (a, b) ->
      ent_par (subst_env O s a) (subst_env O s b) (subst_env O t a)
        (subst_env O t b) (positive_env a s t h) (positive_env b s t h)
    | FTensor (a, b) ->
      ent_tensor (subst_env O s a) (subst_env O s b) (subst_env O t a)
        (subst_env O t b) (positive_env a s t h) (positive_env b s t h)
    | FPlus (a, b) ->
      ent_plus (subst_env O s a) (subst_env O s b) (subst_env O t a)
        (subst_env O t b) (positive_env a s t h) (positive_env b s t h)
    | FWith (a, b) ->
      ent_with (subst_env O s a) (subst_env O s b) (subst_env O t a)
        (subst_env O t b) (positive_env a s t h) (positive_env b s t h)
    | FMu body0 ->
      let b = subst_env (S O) s body0 in
      let c = subst_env (S O) t body0 in
      ent_ind b (FMu c)
        (ent_trans (inst b (FMu c)) (inst c (FMu c)) (FMu c)
          (positive_env body0 (consenv (FMu c) s) (consenv (FMu c) t)
            (fun i0 ->
            match i0 with
            | O -> ent_id (consenv (FMu c) t O)
            | S n -> h n))
          (mu_pref c))
    | FNu body0 ->
      let b = subst_env (S O) s body0 in
      let c = subst_env (S O) t body0 in
      ent_coind c (FNu b)
        (ent_trans (FNu b) (inst b (FNu b)) (inst c (FNu b)) (nu_post b)
          (positive_env body0 (consenv (FNu b) s) (consenv (FNu b) t)
            (fun i0 ->
            match i0 with
            | O -> ent_id (consenv (FNu b) t O)
            | S n -> h n)))
    | x -> ent_id x

  (** val positive_inst :
      formula -> formula -> formula -> coq_Ent -> coq_Ent **)

  let positive_inst b x y h =
    positive_env b (consenv x (fun _ -> FZero)) (consenv y (fun _ -> FZero))
      (fun i0 ->
      match i0 with
      | O -> h
      | S n -> ent_id (consenv y (fun _ -> FZero) (S n)))

  (** val nu_pref : formula -> coq_Ent **)

  let nu_pref b =
    ent_coind b (inst b (FNu b))
      (positive_inst b (FNu b) (inst b (FNu b)) (nu_post b))

  (** val fold_terms : formula -> formula list -> derives -> derives **)

  let fold_terms b g0 h =
    let a = inst b (FNu b) in
    Coq_dBinary ((RCut ((length ((FNu b) :: [])), (dual a))), ((FNu b) :: g0),
    ((dual a) :: ((FNu b) :: [])), (a :: g0), (nu_pref b), h)
 end

(** val try_nu_fold : formula -> sequent -> tree -> tree option **)

let try_nu_fold b g0 p =
  let s = bool_dec (closed_seq ((FNu b) :: g0)) true in
  if s
  then let s0 = bool_dec (check p) true in
       if s0
       then let s1 = sequent_dec (root p) ((inst b (FNu b)) :: g0) in
            if s1
            then Some
                   (ProofTerms.emit ((FNu b) :: g0)
                     (ProofTerms.fold_terms b g0 (ProofTerms.load_tree p)))
            else None
       else None
  else None

(** val lift_free : nat -> nat -> formula -> formula **)

let rec lift_free depth amount a = match a with
| FVar i -> if Nat.ltb i depth then FVar i else FVar (add i amount)
| FPar (b, c) -> FPar ((lift_free depth amount b), (lift_free depth amount c))
| FTensor (b, c) ->
  FTensor ((lift_free depth amount b), (lift_free depth amount c))
| FPlus (b, c) ->
  FPlus ((lift_free depth amount b), (lift_free depth amount c))
| FWith (b, c) ->
  FWith ((lift_free depth amount b), (lift_free depth amount c))
| FMu b -> FMu (lift_free (S depth) amount b)
| FNu b -> FNu (lift_free (S depth) amount b)
| _ -> a

(** val plug : nat -> formula list -> formula -> formula **)

let rec plug depth xs a = match a with
| FVar i ->
  if Nat.ltb i depth
  then FVar i
  else (match nth_error xs (sub i depth) with
        | Some b -> lift_free O depth b
        | None -> FVar (sub i (length xs)))
| FPar (b, c) -> FPar ((plug depth xs b), (plug depth xs c))
| FTensor (b, c) -> FTensor ((plug depth xs b), (plug depth xs c))
| FPlus (b, c) -> FPlus ((plug depth xs b), (plug depth xs c))
| FWith (b, c) -> FWith ((plug depth xs b), (plug depth xs c))
| FMu b -> FMu (plug (S depth) xs b)
| FNu b -> FNu (plug (S depth) xs b)
| _ -> a

type equation_list = (bool * formula) list

(** val binder : bool -> formula -> formula **)

let binder greatest b =
  if greatest then FNu b else FMu b

(** val eliminate : equation_list -> formula list **)

let rec eliminate = function
| [] -> []
| p :: rest ->
  let (greatest, a) = p in
  let inner0 = eliminate rest in
  let fp = binder greatest (plug O (rev inner0) a) in
  fp :: (map (plug O (fp :: [])) inner0)

(** val eval : (nat -> formula) -> formula -> formula **)

let eval env =
  subst_env O env

(** val extend : formula list -> (nat -> formula) -> nat -> formula **)

let extend xs env i =
  match nth_error xs i with
  | Some b -> eval env b
  | None -> env (sub i (length xs))

(** val mu_out : formula -> ProofTerms.coq_Ent **)

let mu_out b =
  ProofTerms.ent_ind b (inst b (FMu b))
    (ProofTerms.positive_inst b (inst b (FMu b)) (FMu b)
      (ProofTerms.mu_pref b))

type mutual = ProofTerms.coq_Ent * ProofTerms.coq_Ent

(** val binder_unfold : bool -> formula -> mutual **)

let binder_unfold s b =
  if s
  then ((ProofTerms.nu_post b), (ProofTerms.nu_pref b))
  else ((mu_out b), (ProofTerms.mu_pref b))

(** val eliminate_unfold :
    (bool * formula) list -> nat -> bool -> formula -> formula -> (nat ->
    formula) -> mutual **)

let eliminate_unfold rows1 i s body0 result0 env =
  let rec f = function
  | [] -> (fun _ _ _ _ _ _ _ _ -> assert false (* absurd case *))
  | a :: l0 ->
    let iH = f l0 in
    (fun i0 s0 body1 _ env0 _ _ _ ->
    let (b, f0) = a in
    (match i0 with
     | O ->
       let inner0 = eliminate l0 in
       let b0 = subst_env (S O) env0 (plug O (rev inner0) f0) in
       binder_unfold b b0
     | S n ->
       let o = nth_error (eliminate l0) n in
       (match o with
        | Some f1 ->
          let f2 = binder b (plug O (rev (eliminate l0)) f0) in
          iH n s0 body1 f1 (extend (f2 :: []) env0) __ __ __
        | None -> assert false (* absurd case *))))
  in f rows1 i s body0 result0 env __ __ __

(** val close_greatest_outer :
    formula -> equation_list -> (nat -> formula) -> formula ->
    ProofTerms.coq_Ent -> ProofTerms.coq_Ent **)

let close_greatest_outer a rows1 env c u =
  ProofTerms.ent_coind
    (subst_env (S O) env (plug O (rev (eliminate rows1)) a)) c u

type 'a tuple = __

type ('a, 'below) ordered = __

(** val tuple_id : ('a1 -> 'a2) -> nat -> 'a1 tuple -> ('a1, 'a2) ordered **)

let rec tuple_id identity n x =
  match n with
  | O -> Obj.magic ()
  | S k ->
    Obj.magic ((identity (fst (Obj.magic x))),
      (tuple_id identity k (snd (Obj.magic x))))

(** val tuple_compose :
    ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> nat -> 'a1 tuple -> 'a1 tuple
    -> 'a1 tuple -> ('a1, 'a2) ordered -> ('a1, 'a2) ordered -> ('a1, 'a2)
    ordered **)

let rec tuple_compose compose n a b c p q =
  match n with
  | O -> Obj.magic ()
  | S n0 ->
    Obj.magic
      ((compose (fst (Obj.magic a)) (fst (Obj.magic b)) (fst (Obj.magic c))
         (fst (Obj.magic p)) (fst (Obj.magic q))),
      (tuple_compose compose n0 (snd (Obj.magic a)) (snd (Obj.magic b))
        (snd (Obj.magic c)) (snd (Obj.magic p)) (snd (Obj.magic q))))

(** val coordinate : 'a1 -> nat -> 'a1 tuple -> nat -> 'a1 **)

let rec coordinate default n x x0 =
  match n with
  | O -> default
  | S k ->
    (match x0 with
     | O -> fst (Obj.magic x)
     | S i -> coordinate default k (snd (Obj.magic x)) i)

(** val replace : nat -> nat -> 'a1 -> 'a1 tuple -> 'a1 tuple **)

let rec replace n x x0 x1 =
  match n with
  | O -> Obj.magic ()
  | S k ->
    (match x with
     | O -> Obj.magic (x0, (snd (Obj.magic x1)))
     | S i ->
       Obj.magic ((fst (Obj.magic x1)), (replace k i x0 (snd (Obj.magic x1)))))

(** val coordinate_order :
    'a1 -> ('a1 -> 'a2) -> nat -> 'a1 tuple -> 'a1 tuple -> nat -> ('a1, 'a2)
    ordered -> 'a2 **)

let rec coordinate_order default identity n x y i h =
  match n with
  | O -> identity default
  | S n0 ->
    (match i with
     | O -> fst (Obj.magic h)
     | S n1 ->
       coordinate_order default identity n0 (snd (Obj.magic x))
         (snd (Obj.magic y)) n1 (snd (Obj.magic h)))

(** val replace_order :
    nat -> nat -> 'a1 -> 'a1 -> 'a1 tuple -> 'a1 tuple -> 'a2 -> ('a1, 'a2)
    ordered -> ('a1, 'a2) ordered **)

let rec replace_order n i a b x y h t =
  match n with
  | O -> Obj.magic ()
  | S n0 ->
    (match i with
     | O -> Obj.magic (h, (snd (Obj.magic t)))
     | S n1 ->
       Obj.magic ((fst (Obj.magic t)),
         (replace_order n0 n1 a b (snd (Obj.magic x)) (snd (Obj.magic y)) h
           (snd (Obj.magic t)))))

type 'a operator = 'a tuple -> 'a tuple

type ('a, 'below) monotone =
  'a tuple -> 'a tuple -> ('a, 'below) ordered -> ('a, 'below) ordered

(** val inner : nat -> 'a1 operator -> 'a1 -> 'a1 operator **)

let inner _ f a row0 =
  snd (Obj.magic f (a, row0))

(** val outer : nat -> 'a1 operator -> ('a1 -> 'a1 tuple) -> 'a1 -> 'a1 **)

let outer _ f inn a =
  fst (Obj.magic f (a, (inn a)))

(** val pin : nat -> 'a1 operator -> nat -> 'a1 -> 'a1 operator **)

let pin n f i c vals =
  replace n i c (f vals)

type ('a, 'below) scalar_point = { unfold_up : 'below; unfold_down : 
                                   'below; scalar_bound : ('a -> __) }

(** val scalar_compare :
    ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool -> ('a1 -> 'a1) -> ('a1
    -> 'a1) -> 'a1 -> 'a1 -> ('a1, 'a2) scalar_point -> ('a1, 'a2)
    scalar_point -> ('a1 -> 'a2) -> 'a2 **)

let scalar_compare compose g0 f h a b f0 h0 c =
  if g0
  then let s = Obj.magic h0 in
       Obj.magic s.scalar_bound a (compose a (f a) (h a) f0.unfold_up (c a))
  else let s = Obj.magic f0 in
       Obj.magic s.scalar_bound b (compose (f b) (h b) b (c b) h0.unfold_down)

type ('a, 'below) hierarchy = __

(** val inner_monotone :
    ('a1 -> 'a2) -> nat -> 'a1 operator -> ('a1, 'a2) monotone -> 'a1 -> ('a1,
    'a2) monotone **)

let inner_monotone identity _ _ m a x y t =
  snd (Obj.magic m (a, x) (a, y) ((identity a), t))

(** val pin_monotone :
    ('a1 -> 'a2) -> nat -> 'a1 operator -> nat -> 'a1 -> ('a1, 'a2) monotone
    -> ('a1, 'a2) monotone **)

let pin_monotone identity n f i c m x y t =
  replace_order n i c c (f x) (f y) (identity c) (m x y t)

(** val compare_hierarchy :
    ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool list ->
    'a1 operator -> 'a1 operator -> 'a1 tuple -> 'a1 tuple -> ('a1, 'a2)
    hierarchy -> ('a1, 'a2) hierarchy -> ('a1, 'a2) monotone -> ('a1 tuple ->
    ('a1, 'a2) ordered) -> ('a1, 'a2) ordered **)

let rec compare_hierarchy identity compose signs0 f g0 a b src dst g1 r =
  match signs0 with
  | [] -> Obj.magic ()
  | a0 :: l0 ->
    let ExistT (x, p) = Obj.magic src in
    let (p0, _) = p in
    let (p1, s) = p0 in
    let (_, h) = p1 in
    let ExistT (x0, p2) = Obj.magic dst in
    let (p3, _) = p2 in
    let (p4, s0) = p3 in
    let (o, h0) = p4 in
    let tails = fun t ->
      compare_hierarchy identity compose l0
        (inner
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          f t)
        (inner
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          g0 t)
        (x t) (x0 t) (h t) (h0 t)
        (inner_monotone identity
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          g0 g1 t)
        (fun x1 -> snd (Obj.magic r (t, x1)))
    in
    let heads0 = fun t ->
      compose (fst (Obj.magic f (t, (x t)))) (fst (Obj.magic g0 (t, (x t))))
        (fst (Obj.magic g0 (t, (x0 t)))) (fst (Obj.magic r (t, (x t))))
        (fst (Obj.magic g1 (t, (x t)) (t, (x0 t)) ((identity t), (tails t))))
    in
    let h1 =
      scalar_compare compose a0
        (outer
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          f x)
        (outer
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          g0 x0)
        (fst (Obj.magic a)) (fst (Obj.magic b)) s s0 heads0
    in
    let (a1, _) = Obj.magic a in
    let (a2, _) = Obj.magic b in
    Obj.magic (h1,
      (tuple_compose compose (length l0) (snd (a1, (x a1))) (x0 a1)
        (snd (a2, (x0 a2))) (tails a1) (o a1 a2 h1)))

type ('a, 'below) inner_pins = __

(** val assemble_order :
    nat -> 'a1 tuple -> 'a1 tuple -> __ -> __ -> 'a2 -> ('a1, 'a2) ordered ->
    ('a1, 'a2) ordered **)

let assemble_order _ _ _ _ _ x x0 =
  Obj.magic (x, x0)

type ('a, 'below) equivalent = ('a, 'below) ordered * ('a, 'below) ordered

(** val freeze_exact :
    'a1 -> ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool
    list -> 'a1 operator -> 'a1 tuple -> 'a1 tuple -> nat -> ('a1, 'a2)
    hierarchy -> ('a1, 'a2) hierarchy -> ('a1, 'a2) monotone -> ('a1, 'a2)
    inner_pins -> ('a1, 'a2) equivalent **)

let rec freeze_exact default identity compose = function
| [] -> (fun _ _ _ _ _ _ _ _ -> ((Obj.magic ()), (Obj.magic ())))
| a :: l0 ->
  let iH = freeze_exact default identity compose l0 in
  (fun f a0 b i src dst m pins0 ->
  let ExistT (x, p) = Obj.magic src in
  let (p0, _) = p in
  let (p1, s) = p0 in
  let (o, h) = p1 in
  let ExistT (x0, p2) = Obj.magic dst in
  let (p3, _) = p2 in
  let (p4, s0) = p3 in
  let (o0, h0) = p4 in
  (match i with
   | O ->
     let x1 = fst (Obj.magic a0) in
     let y = fst (Obj.magic b) in
     let l = s0.unfold_down in
     let r = s0.unfold_up in
     let t = fun t ->
       let h1 = h0 t in
       ((compare_hierarchy identity compose l0
          (inner
            (let rec length0 = function
             | [] -> O
             | _ :: l' -> S (length0 l')
             in length0 l0)
            f t)
          (inner
            (let rec length0 = function
             | [] -> O
             | _ :: l' -> S (length0 l')
             in length0 l0)
            f t)
          (x t) (x0 t) (h t) h1
          (inner_monotone identity
            (let rec length0 = function
             | [] -> O
             | _ :: l' -> S (length0 l')
             in length0 l0)
            f m t)
          (fun x2 ->
          tuple_id identity (length l0)
            (inner
              (let rec length0 = function
               | [] -> O
               | _ :: l' -> S (length0 l')
               in length0 l0)
              f t x2))),
       (compare_hierarchy identity compose l0
         (inner
           (let rec length0 = function
            | [] -> O
            | _ :: l' -> S (length0 l')
            in length0 l0)
           f t)
         (inner
           (let rec length0 = function
            | [] -> O
            | _ :: l' -> S (length0 l')
            in length0 l0)
           f t)
         (x0 t) (x t) h1 (h t)
         (inner_monotone identity
           (let rec length0 = function
            | [] -> O
            | _ :: l' -> S (length0 l')
            in length0 l0)
           f m t)
         (fun x2 ->
         tuple_id identity (length l0)
           (inner
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             f t x2))))
     in
     ((assemble_order
        (let rec length0 = function
         | [] -> O
         | _ :: l' -> S (length0 l')
         in length0 l0)
        a0 b (x (fst (Obj.magic a0))) (x0 (fst (Obj.magic b))) l
        (tuple_compose compose
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          (x (fst (Obj.magic a0))) (x0 x1) (x0 (fst (Obj.magic b)))
          (fst (t x1)) (o0 x1 (fst (Obj.magic b)) l))),
     (assemble_order
       (let rec length0 = function
        | [] -> O
        | _ :: l' -> S (length0 l')
        in length0 l0)
       b a0 (x0 (fst (Obj.magic b))) (x (fst (Obj.magic a0))) r
       (tuple_compose compose
         (let rec length0 = function
          | [] -> O
          | _ :: l' -> S (length0 l')
          in length0 l0)
         (x0 (fst (Obj.magic b))) (x y) (x (fst (Obj.magic a0))) (snd (t y))
         (o y (fst (Obj.magic a0)) r))))
   | S n ->
     let x1 = fst (Obj.magic a0) in
     let c = coordinate default (length l0) (x x1) n in
     let ins_le = fun t h1 ->
       let p5 = Obj.magic pins0 t in
       let (s1, i0) = p5 in
       let s2 = s1 n (coordinate default (length l0) (x t) n) in
       let ExistT (x2, h2) = s2 in
       let e =
         iH
           (inner
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             f t)
           (x t) x2 n (h t) h2
           (inner_monotone identity
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             f m t)
           i0
       in
       tuple_compose compose (length l0) (x t) x2 (x0 t) (fst e)
         (compare_hierarchy identity compose l0
           (pin
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (inner
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f t)
             n (coordinate default (length l0) (x t) n))
           (inner
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (pin (length (a :: l0)) f (S n) c) t)
           x2 (x0 t) h2 (h0 t)
           (pin_monotone identity
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (fun row0 -> snd (Obj.magic f (t, row0))) n c
             (inner_monotone identity
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f m t))
           (fun p6 ->
           replace_order
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             n (coordinate default (length l0) (x t) n) c
             (inner
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f t p6)
             (snd (Obj.magic f (t, p6))) h1
             (tuple_id identity
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               (snd (Obj.magic f (t, p6))))))
     in
     let ins_ge = fun t h1 ->
       let p5 = Obj.magic pins0 t in
       let (s1, i0) = p5 in
       let s2 = s1 n (coordinate default (length l0) (x t) n) in
       let ExistT (x2, h2) = s2 in
       let e =
         iH
           (inner
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             f t)
           (x t) x2 n (h t) h2
           (inner_monotone identity
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             f m t)
           i0
       in
       tuple_compose compose (length l0) (x0 t) x2 (x t)
         (compare_hierarchy identity compose l0
           (inner
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (pin (length (a :: l0)) f (S n) c) t)
           (pin
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (inner
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f t)
             n (coordinate default (length l0) (x t) n))
           (x0 t) x2 (h0 t) h2
           (pin_monotone identity
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             (inner
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f t)
             n (coordinate default (length l0) (x t) n)
             (inner_monotone identity
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f m t))
           (fun p6 ->
           replace_order
             (let rec length0 = function
              | [] -> O
              | _ :: l' -> S (length0 l')
              in length0 l0)
             n c (coordinate default (length l0) (x t) n)
             (snd (Obj.magic f (t, p6)))
             (inner
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               f t p6)
             h1
             (tuple_id identity
               (let rec length0 = function
                | [] -> O
                | _ :: l' -> S (length0 l')
                in length0 l0)
               (inner
                 (let rec length0 = function
                  | [] -> O
                  | _ :: l' -> S (length0 l')
                  in length0 l0)
                 f t p6))))
         (snd e)
     in
     let f0 = outer (length l0) f x in
     let g0 = outer (length l0) f x0 in
     let upper = fun t l ->
       fst
         (Obj.magic m (t, (x t)) (t, (x0 t)) ((identity t),
           (ins_le t
             (coordinate_order default identity (length l0) (x t) (x x1) n
               (o t x1 l)))))
     in
     let lower = fun t l ->
       fst
         (Obj.magic m (t, (x0 t)) (t, (x t)) ((identity t),
           (ins_ge t
             (coordinate_order default identity (length l0) (x x1) (x t) n
               (o x1 t l)))))
     in
     let x_to_Gx =
       compose x1
         (outer
           (let rec length0 = function
            | [] -> O
            | _ :: l' -> S (length0 l')
            in length0 l0)
           f x (fst (Obj.magic a0)))
         (g0 x1) s.unfold_up (upper x1 (identity x1))
     in
     let gx_to_x =
       compose (g0 x1) (f0 x1) x1 (lower x1 (identity x1)) s.unfold_down
     in
     let e =
       if a
       then let x2 = fst (Obj.magic a0) in
            let c0 = coordinate default (length l0) (x x2) n in
            let y = fst (Obj.magic b) in
            let l =
              let s1 = Obj.magic s0 in Obj.magic s1.scalar_bound x2 x_to_Gx
            in
            (l,
            (let s1 = Obj.magic s in
             Obj.magic s1.scalar_bound y
               (compose y
                 (outer
                   (let rec length0 = function
                    | [] -> O
                    | _ :: l' -> S (length0 l')
                    in length0 l0)
                   (pin (length (true :: l0)) f (S n) c0) x0
                   (fst (Obj.magic b)))
                 (outer
                   (let rec length0 = function
                    | [] -> O
                    | _ :: l' -> S (length0 l')
                    in length0 l0)
                   f x y)
                 s0.unfold_up (lower y l))))
       else let x2 = fst (Obj.magic a0) in
            let y = fst (Obj.magic b) in
            let g1 = outer (length l0) f x0 in
            let r =
              let s1 = Obj.magic s0 in Obj.magic s1.scalar_bound x2 gx_to_x
            in
            ((let s1 = Obj.magic s in
              Obj.magic s1.scalar_bound y
                (compose
                  (outer
                    (let rec length0 = function
                     | [] -> O
                     | _ :: l' -> S (length0 l')
                     in length0 l0)
                    f x y)
                  (g1 y) y (upper y r) s0.unfold_down)),
            r)
     in
     let (b0, b1) = e in
     ((assemble_order
        (let rec length0 = function
         | [] -> O
         | _ :: l' -> S (length0 l')
         in length0 l0)
        a0 b (x (fst (Obj.magic a0))) (x0 (fst (Obj.magic b))) b0
        (tuple_compose compose
          (let rec length0 = function
           | [] -> O
           | _ :: l' -> S (length0 l')
           in length0 l0)
          (x (fst (Obj.magic a0))) (x0 (fst (Obj.magic a0)))
          (x0 (fst (Obj.magic b))) (ins_le (fst (Obj.magic a0)) (identity c))
          (o0 (fst (Obj.magic a0)) (fst (Obj.magic b)) b0))),
     (assemble_order
       (let rec length0 = function
        | [] -> O
        | _ :: l' -> S (length0 l')
        in length0 l0)
       b a0 (x0 (fst (Obj.magic b))) (x (fst (Obj.magic a0))) b1
       (tuple_compose compose
         (let rec length0 = function
          | [] -> O
          | _ :: l' -> S (length0 l')
          in length0 l0)
         (x0 (fst (Obj.magic b))) (x0 x1) (x (fst (Obj.magic a0)))
         (o0 (fst (Obj.magic b)) x1 b1)
         (ins_ge (fst (Obj.magic a0))
           (identity
             (coordinate default (length l0) (x (fst (Obj.magic a0))) n))))))))

(** val homogeneous_block :
    ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool -> bool
    list -> 'a1 operator -> 'a1 tuple -> ('a1, 'a2) hierarchy -> ('a1, 'a2)
    monotone -> 'a1 tuple -> __ **)

let rec homogeneous_block identity compose greatest signs0 f a h m c =
  match signs0 with
  | [] -> Obj.magic (fun _ -> ())
  | _ :: l0 ->
    let ExistT (x, p) = Obj.magic h in
    let (p0, _) = p in
    let (p1, s) = p0 in
    let (o, h0) = p1 in
    let (a0, _) = Obj.magic a in
    if greatest
    then let (a1, t) = Obj.magic c in
         Obj.magic (fun x0 ->
           let (b, o0) = x0 in
           let d =
             Obj.magic homogeneous_block identity compose greatest l0
               (Obj.magic inner
                 (let rec length0 = function
                  | [] -> O
                  | _ :: l' -> S (length0 l')
                  in length0 l0)
                 f a1)
               (Obj.magic x a1) (Obj.magic h0 a1)
               (inner_monotone identity
                 (let rec length0 = function
                  | [] -> O
                  | _ :: l' -> S (length0 l')
                  in length0 l0)
                 f m a1)
               (snd (a1, t)) o0
           in
           let c0 =
             let s0 = Obj.magic s in
             Obj.magic s0.scalar_bound a1
               (compose a1 (fst (Obj.magic f (a1, t)))
                 (outer
                   (let rec length0 = function
                    | [] -> O
                    | _ :: l' -> S (length0 l')
                    in length0 l0)
                   f x a1)
                 b
                 (fst (Obj.magic m (a1, t) (a1, (x a1)) ((identity a1), d))))
           in
           (c0,
           (tuple_compose compose (length l0) (snd (a1, t)) (x a1) (x a0) d
             (o a1 a0 c0))))
    else let (a1, t) = Obj.magic c in
         Obj.magic (fun x0 ->
           let (b, o0) = x0 in
           let d =
             Obj.magic homogeneous_block identity compose greatest l0
               (Obj.magic inner
                 (let rec length0 = function
                  | [] -> O
                  | _ :: l' -> S (length0 l')
                  in length0 l0)
                 f a1)
               (Obj.magic x a1) (Obj.magic h0 a1)
               (inner_monotone identity
                 (let rec length0 = function
                  | [] -> O
                  | _ :: l' -> S (length0 l')
                  in length0 l0)
                 f m a1)
               t o0
           in
           let c0 =
             let s0 = Obj.magic s in
             Obj.magic s0.scalar_bound a1
               (compose
                 (outer
                   (let rec length0 = function
                    | [] -> O
                    | _ :: l' -> S (length0 l')
                    in length0 l0)
                   f x a1)
                 (fst (Obj.magic f (a1, t))) a1
                 (fst (Obj.magic m (a1, (x a1)) (a1, t) ((identity a1), d)))
                 b)
           in
           (c0,
           (tuple_compose compose (length l0) (x a0) (x a1) t (o a0 a1 c0) d)))

(** val copy_least :
    ('a2 -> 'a2 -> 'a2 -> 'a4 -> 'a4 -> 'a4) -> ('a1 -> 'a2) -> ('a1 -> 'a1 ->
    'a3 -> 'a4) -> ('a1 -> 'a1) -> ('a2 -> 'a2) -> ('a2 -> 'a2 -> 'a4 -> 'a4)
    -> ('a1 -> 'a4) -> ('a1 -> 'a4) -> ('a2 -> 'a1) -> ('a2 -> 'a4) -> ('a1 ->
    'a2 -> 'a4 -> 'a3) -> 'a1 -> 'a2 -> ('a1, 'a3) scalar_point -> ('a2, 'a4)
    scalar_point -> 'a4 * 'a4 **)

let copy_least chainB copy copy_mono f g0 g_mono expand0 contract meet lower infer_meet a d f0 d0 =
  ((let m =
      infer_meet (f (meet d)) d
        (chainB (copy (f (meet d))) (g0 (copy (meet d))) d (expand0 (meet d))
          (chainB (g0 (copy (meet d))) (g0 d) d
            (g_mono (copy (meet d)) d (lower d)) d0.unfold_down))
    in
    chainB (copy a) (copy (meet d)) d
      (copy_mono a (meet d)
        (let s = Obj.magic f0 in Obj.magic s.scalar_bound (meet d) m))
      (lower d)),
    (let s = Obj.magic d0 in
     Obj.magic s.scalar_bound (copy a)
       (chainB (g0 (copy a)) (copy (f a)) (copy a) (contract a)
         (copy_mono (f a) a f0.unfold_down))))

(** val copy_greatest :
    ('a2 -> 'a2 -> 'a2 -> 'a4 -> 'a4 -> 'a4) -> ('a1 -> 'a2) -> ('a1 -> 'a1 ->
    'a3 -> 'a4) -> ('a1 -> 'a1) -> ('a2 -> 'a2) -> ('a2 -> 'a2 -> 'a4 -> 'a4)
    -> ('a1 -> 'a4) -> ('a1 -> 'a4) -> ('a2 -> 'a1) -> ('a2 -> 'a4) -> ('a1 ->
    'a2 -> 'a4 -> 'a3) -> 'a1 -> 'a2 -> ('a1, 'a3) scalar_point -> ('a2, 'a4)
    scalar_point -> 'a4 * 'a4 **)

let copy_greatest chainB copy copy_mono f g0 g_mono expand0 contract join upper infer_join a d f0 d0 =
  ((let s = Obj.magic d0 in
    Obj.magic s.scalar_bound (copy a)
      (chainB (copy a) (copy (f a)) (g0 (copy a))
        (copy_mono a (f a) f0.unfold_up) (expand0 a))),
    (let j =
       infer_join (f (join d)) d
         (chainB d (g0 d) (copy (f (join d))) d0.unfold_up
           (chainB (g0 d) (g0 (copy (join d))) (copy (f (join d)))
             (g_mono d (copy (join d)) (upper d)) (contract (join d))))
     in
     chainB d (copy (join d)) (copy a) (upper d)
       (copy_mono (join d) a
         (let s = Obj.magic f0 in Obj.magic s.scalar_bound (join d) j))))

module FiniteReach =
 struct
  (** val absent : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> bool **)

  let absent eqd known x =
    if in_dec eqd x known then false else true

  (** val fresh : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> 'a1 list **)

  let fresh eqd k q =
    nodup eqd (filter (absent eqd k) q)

  (** val fresh_batch :
      ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> 'a1 list **)

  let fresh_batch =
    fresh

  (** val gather :
      ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list -> 'a1
      list -> 'a1 list **)

  let rec gather eqd seeds next k q =
    let s = fresh_batch eqd k q in
    (match s with
     | [] -> k
     | a :: l ->
       let batch = a :: l in
       gather eqd seeds next (app batch k) (flat_map next batch))

  (** val certified :
      ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list **)

  let certified eqd seeds next =
    gather eqd seeds next [] seeds

  (** val closure :
      ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list **)

  let closure =
    certified
 end

type pevent = (nat * bool) option

type plink = (nat * nat) * pevent

type pedge = { psource : nat; ptarget : nat; plinks : plink list }

type cell = { cutoff : nat; origin : nat; dest : nat; hit : bool }

(** val cell_eq_dec : cell -> cell -> bool **)

let cell_eq_dec x y =
  let { cutoff = cutoff0; origin = origin0; dest = dest0; hit = hit0 } = x in
  let { cutoff = cutoff1; origin = origin1; dest = dest1; hit = hit1 } = y in
  if Nat.eq_dec cutoff0 cutoff1
  then if Nat.eq_dec origin0 origin1
       then if Nat.eq_dec dest0 dest1 then bool_dec hit0 hit1 else false
       else false
  else false

type segment = { first : nat; last : nat; table : cell list }

(** val segment_eq_dec : segment -> segment -> bool **)

let segment_eq_dec x y =
  let { first = first0; last = last0; table = table1 } = x in
  let { first = first1; last = last1; table = table2 } = y in
  if Nat.eq_dec first0 first1
  then if Nat.eq_dec last0 last1
       then list_eq_dec cell_eq_dec table1 table2
       else false
  else false

(** val memb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let memb eqd x l =
  if in_dec eqd x l then true else false

(** val link_slots : plink -> nat list **)

let link_slots = function
| (p, _) -> let (i, j) = p in i :: (j :: [])

(** val link_cuts : plink -> nat list **)

let link_cuts = function
| (_, p0) ->
  (match p0 with
   | Some p1 -> let (h, b) = p1 in if b then h :: [] else []
   | None -> [])

(** val slots_of : pedge list -> nat list **)

let slots_of edges =
  nodup Nat.eq_dec (flat_map link_slots (flat_map (fun p -> p.plinks) edges))

(** val cutoffs_of : pedge list -> nat list **)

let cutoffs_of edges =
  nodup Nat.eq_dec (flat_map link_cuts (flat_map (fun p -> p.plinks) edges))

(** val all_cells : pedge list -> cell list **)

let all_cells edges =
  let slots0 = slots_of edges in
  let cuts = cutoffs_of edges in
  flat_map (fun h ->
    flat_map (fun i ->
      flat_map (fun j -> { cutoff = h; origin = i; dest = j; hit =
        false } :: ({ cutoff = h; origin = i; dest = j; hit = true } :: []))
        slots0)
      slots0)
    cuts

(** val observed : nat -> pevent -> bool option **)

let observed h = function
| Some p ->
  let (s, nu) = p in
  if Nat.leb h s then Some ((&&) nu (Nat.eqb h s)) else None
| None -> Some false

(** val atomic : pedge -> cell -> bool **)

let atomic e c =
  existsb (fun l ->
    let (y, a) = l in
    let (i, j) = y in
    (&&) ((&&) (Nat.eqb i c.origin) (Nat.eqb j c.dest))
      (match observed c.cutoff a with
       | Some b -> eqb b c.hit
       | None -> false))
    e.plinks

(** val joins : cell -> cell -> cell -> bool **)

let joins out a b =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (Nat.eqb out.cutoff a.cutoff) (Nat.eqb out.cutoff b.cutoff))
          (Nat.eqb out.origin a.origin))
        (Nat.eqb a.dest b.origin))
      (Nat.eqb out.dest b.dest))
    (eqb out.hit ((||) a.hit b.hit))

(** val comp : cell list -> cell list -> cell -> bool **)

let comp left right out =
  existsb (fun a -> existsb (joins out a) right) left

(** val base : cell list -> pedge -> segment **)

let base cols e =
  { first = e.psource; last = e.ptarget; table = (filter (atomic e) cols) }

(** val extend0 : cell list -> segment -> pedge -> segment **)

let extend0 cols s e =
  { first = s.first; last = e.ptarget; table =
    (filter (comp s.table (base cols e).table) cols) }

(** val summaries : pedge list -> segment list **)

let summaries es =
  let cols = all_cells es in
  let seeds = map (base cols) es in
  let next = fun s ->
    map (extend0 cols s) (filter (fun e -> Nat.eqb s.last e.psource) es)
  in
  FiniteReach.closure segment_eq_dec seeds next

(** val slot_reach : cell list -> nat -> nat -> nat list **)

let slot_reach cs h src =
  let next = fun i ->
    map (fun c -> c.dest)
      (filter (fun c -> (&&) (Nat.eqb i c.origin) (Nat.eqb h c.cutoff)) cs)
  in
  FiniteReach.closure Nat.eq_dec (src :: []) next

(** val good_period : cell list -> bool **)

let good_period cs =
  existsb (fun c ->
    (&&) c.hit (memb Nat.eq_dec c.origin (slot_reach cs c.cutoff c.dest))) cs

(** val at_node : segment list -> nat -> nat -> bool **)

let at_node summaries0 root0 v =
  (||) (Nat.eqb root0 v)
    (existsb (fun s -> (&&) (Nat.eqb s.first root0) (Nat.eqb s.last v))
      summaries0)

(** val endpoints_bounded : nat -> pedge -> bool **)

let endpoints_bounded n e =
  (&&) (Nat.ltb e.psource n) (Nat.ltb e.ptarget n)

(** val progressb : nat -> pedge list -> nat -> bool **)

let progressb vertices0 edges root0 =
  (&&)
    ((&&) (Nat.ltb root0 vertices0)
      (forallb (endpoints_bounded vertices0) edges))
    (let paths = summaries edges in
     forallb (fun s ->
       if (&&) (Nat.eqb s.first s.last) (at_node paths root0 s.first)
       then good_period s.table
       else true) paths)

type port = { source : nat; index : nat; target : nat }

(** val member : nat -> nat list -> bool **)

let member x xs =
  existsb (Nat.eqb x) xs

(** val following : port list -> nat list -> nat -> nat list **)

let following es xs v =
  map (fun p -> p.target)
    (filter (fun e -> (&&) (Nat.eqb e.source v) (member e.target xs)) es)

(** val reaches : port list -> nat list -> nat -> nat -> bool **)

let reaches es xs v w =
  member w (FiniteReach.closure Nat.eq_dec (v :: []) (following es xs))

(** val downstream : port list -> nat list -> nat -> nat list **)

let downstream es xs v =
  filter (reaches es xs v) xs

(** val return_region : port list -> nat list -> nat -> nat list **)

let return_region es xs v =
  filter (fun w -> (&&) (reaches es xs v w) (reaches es xs w v)) xs

(** val has_internal : port list -> nat list -> bool **)

let has_internal es xs =
  existsb (fun e -> (&&) (member e.source xs) (member e.target xs)) es

(** val drop : nat -> nat list -> nat list **)

let drop v =
  filter (fun x -> negb (Nat.eqb v x))

type arena = { ports : port list; roles : nat list;
               present : (nat -> nat -> bool);
               continues : (nat -> port -> bool);
               priority : (nat -> nat -> nat) }

(** val winner_test : arena -> nat list -> (nat * nat) -> bool **)

let winner_test a xs = function
| (z, r) ->
  (&&)
    ((&&) ((&&) (a.present z r) (Nat.even (a.priority z r)))
      (forallb (fun v ->
        implb (a.present v r) (Nat.leb (a.priority z r) (a.priority v r))) xs))
    (forallb (fun e ->
      implb ((&&) (member e.source xs) (member e.target xs)) (a.continues r e))
      a.ports)

(** val candidates : arena -> nat list -> (nat * nat) list **)

let candidates a xs =
  list_prod xs a.roles

(** val pick : arena -> nat list -> (nat * nat) option **)

let pick a xs =
  find (winner_test a xs) (candidates a xs)

type equation_algebra = { active : (__ -> nat list);
                          exact_pin : (__ -> nat list -> __);
                          to_exact : (__ -> nat list -> __ -> nat -> __ -> __);
                          from_exact : (__ -> nat list -> __ -> nat -> __ ->
                                       __);
                          local_rule : (__ -> nat -> __ -> (port -> __ -> __
                                       -> __) -> __);
                          unfold_solution : (__ -> nat -> __ -> __ -> __);
                          coinvariant_pin : (__ -> nat -> nat -> __);
                          coin_identity : (__ -> nat -> nat -> __ -> __);
                          coin_boundary : (__ -> nat -> nat -> nat -> __ -> __
                                          -> __ -> __);
                          coin_coinduction : (__ -> nat -> nat -> __ -> __ ->
                                             __) }

type pins = __

type goal = __

type rhs = __

(** val to_exact :
    arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal **)

let to_exact _ e p xs v x =
  e.to_exact p xs __ v x

(** val from_exact :
    arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal **)

let from_exact _ e p xs v x =
  e.from_exact p xs __ v x

(** val local_rule :
    arena -> equation_algebra -> pins -> nat -> (port -> __ -> __ -> goal) ->
    rhs **)

let local_rule _ e p v x =
  e.local_rule p v __ x

(** val unfold_solution :
    arena -> equation_algebra -> pins -> nat -> rhs -> goal **)

let unfold_solution _ e p v x =
  e.unfold_solution p v __ x

(** val coin_identity :
    arena -> equation_algebra -> pins -> nat -> nat -> goal **)

let coin_identity _ e p z r =
  e.coin_identity p z r __

(** val coin_boundary :
    arena -> equation_algebra -> pins -> nat -> nat -> nat -> goal -> goal **)

let coin_boundary _ e p z r v x =
  e.coin_boundary p z r v __ __ x

(** val coin_coinduction :
    arena -> equation_algebra -> pins -> nat -> nat -> rhs -> goal **)

let coin_coinduction _ e p z r x =
  e.coin_coinduction p z r __ x

type boundary = port -> __ -> __ -> __ -> goal

(** val build :
    arena -> equation_algebra -> nat -> pins -> nat -> boundary -> goal **)

let rec build a alg n p t edges =
  match n with
  | O -> assert false (* absurd case *)
  | S n0 ->
    let es = a.ports in
    let xs = alg.active p in
    let region = return_region es xs t in
    let q = alg.exact_pin p region in
    let q_edges = fun e ->
      to_exact a alg p region e.target
        (let s = in_dec Nat.eq_dec e.target xs in
         if s
         then let down0 = downstream es xs e.target in
              let exit_state = alg.exact_pin p down0 in
              from_exact a alg p down0 e.target
                (build a alg n0 exit_state e.target (fun f _ _ _ ->
                  to_exact a alg p down0 f.target (edges f __ __ __)))
         else edges e __ __ __)
    in
    from_exact a alg p region t
      (let b = has_internal es region in
       if b
       then let o = pick a region in
            (match o with
             | Some p0 ->
               let (n1, n2) = p0 in
               let u = alg.coinvariant_pin q n1 n2 in
               let rest = drop n1 region in
               let u_edges = fun e ->
                 let s = Nat.eq_dec e.target n1 in
                 if s
                 then coin_identity a alg q n1 n2
                 else coin_boundary a alg q n1 n2 e.target (q_edges e)
               in
               let z_coinduction =
                 coin_coinduction a alg q n1 n2
                   (local_rule a alg u n1 (fun e _ _ ->
                     let s = in_dec Nat.eq_dec e.target rest in
                     if s
                     then build a alg n0 u e.target (fun e0 _ _ _ ->
                            u_edges e0)
                     else let s0 = Nat.eq_dec e.target n1 in
                          if s0
                          then coin_identity a alg q n1 n2
                          else coin_boundary a alg q n1 n2 e.target
                                 (q_edges e)))
               in
               let s = Nat.eq_dec t n1 in
               if s
               then z_coinduction
               else from_exact a alg q rest t
                      (build a alg n0 (alg.exact_pin q rest) t (fun e _ _ _ ->
                        to_exact a alg q rest e.target
                          (let s0 = Nat.eq_dec e.target n1 in
                           if s0 then z_coinduction else q_edges e)))
             | None -> assert false (* absurd case *))
       else unfold_solution a alg q t
              (local_rule a alg q t (fun e _ _ -> q_edges e)))

(** val compile :
    arena -> equation_algebra -> pins -> nat -> boundary -> goal **)

let compile a alg p t edges =
  build a alg (length (alg.active p)) p t edges

module ScalarEliminationExample =
 struct
  (** val body : formula **)

  let body =
    FWith (FOne, (FVar O))

  (** val rows : (bool * formula) list **)

  let rows =
    (true, (FVar (S O))) :: []

  (** val no_parameters : nat -> formula **)

  let no_parameters _ =
    FZero

  (** val y_at_one : formula **)

  let y_at_one =
    FNu FOne

  (** val one_entails_one : ProofTerms.coq_Ent **)

  let one_entails_one =
    ProofTerms.ent_id FOne

  (** val one_entails_y : ProofTerms.coq_Ent **)

  let one_entails_y =
    ProofTerms.ent_coind FOne FOne one_entails_one

  (** val aux : ProofTerms.coq_Ent **)

  let aux =
    ProofTerms.flip_head (dual FOne) (FWith (FOne, y_at_one)) []
      (ProofTerms.Coq_dBinary (RWith, ((FWith (FOne,
      y_at_one)) :: (FBot :: [])), (FOne :: (FBot :: [])),
      (y_at_one :: (FBot :: [])),
      (ProofTerms.flip_head FOne FBot [] one_entails_one),
      (ProofTerms.flip_head y_at_one FBot [] one_entails_y)))

  (** val solve_example : tree **)

  let solve_example =
    ProofTerms.emit
      ((dual FOne) :: ((eval no_parameters
                         (hd FZero (eliminate ((true, body) :: rows)))) :: []))
      (close_greatest_outer body rows no_parameters FOne aux)
 end

module ReturningRoleExample =
 struct
  (** val self : port **)

  let self =
    { source = O; index = O; target = O }

  (** val arena : arena **)

  let arena =
    { ports = (self :: []); roles = (O :: []); present = (fun v r ->
      (&&) (Nat.eqb v O) (Nat.eqb r O)); continues = (fun r _ -> Nat.eqb r O);
      priority = (fun _ _ -> O) }

  type sample_pins = nat list * (nat -> bool)

  (** val plive : sample_pins -> nat list **)

  let plive =
    fst

  (** val pexact : sample_pins -> nat list -> sample_pins **)

  let pexact p xs =
    (xs, (snd p))

  (** val pcoin : sample_pins -> nat -> nat -> sample_pins **)

  let pcoin p z _ =
    ((drop z (plive p)), (fun v -> (||) (Nat.eqb v z) (snd p v)))

  (** val sample_algebra : equation_algebra **)

  let sample_algebra =
    { active = (Obj.magic plive); exact_pin = (Obj.magic pexact); to_exact =
      (fun _ _ _ _ d -> d); from_exact = (fun _ _ _ _ d -> d); local_rule =
      (fun _ _ _ h -> h self __ __); unfold_solution = (fun _ _ _ d -> d);
      coinvariant_pin = (Obj.magic pcoin); coin_identity = (fun _ _ _ _ ->
      Obj.magic (ProofTerms.Coq_dLeaf (ROne, (FOne :: [])))); coin_boundary =
      (fun _ _ _ _ _ _ d -> d); coin_coinduction = (fun p z _ _ d ->
      let (_, b) = Obj.magic p in
      let b0 = b z in
      if b0
      then d
      else Obj.magic (ProofTerms.Coq_dBinary ((RCoind FOne), ((FNu (FVar
             O)) :: []), (FOne :: []), (FBot :: (FOne :: [])), (Obj.magic d),
             (ProofTerms.Coq_dUnary (RBot, (FBot :: (FOne :: [])),
             (FOne :: []), (Obj.magic d)))))) }

  (** val go : sample_pins **)

  let go =
    ((O :: []), (fun _ -> false))

  (** val execute : ProofTerms.derives **)

  let execute =
    Obj.magic compile arena sample_algebra go O (fun _ _ _ _ -> assert false
      (* absurd case *))

  (** val cyclic_example : tree **)

  let cyclic_example =
    ProofTerms.emit ((FNu (FVar O)) :: []) execute
 end

module ExactPinExample =
 struct
  type coq_val = formula

  (** val ff : coq_val -> formula **)

  let ff x =
    x

  type ent = ProofTerms.coq_Ent

  (** val same : coq_val -> ent **)

  let same =
    ProofTerms.ent_id

  (** val chain : coq_val -> coq_val -> coq_val -> ent -> ent -> ent **)

  let chain x y z l r =
    ProofTerms.ent_trans (ff x) (ff y) (ff z) l r

  (** val g : coq_val **)

  let g =
    FNu (FVar O)

  (** val const_point : bool -> coq_val -> (coq_val, ent) scalar_point **)

  let const_point _ c =
    { unfold_up = (same c); unfold_down = (same c); scalar_bound = (fun _ ->
      Obj.magic (fun d -> d)) }

  (** val greatest_id : (coq_val, ent) scalar_point **)

  let greatest_id =
    { unfold_up = (same g); unfold_down = (same g); scalar_bound = (fun c ->
      Obj.magic (fun h -> ProofTerms.ent_coind (FVar O) c h)) }

  (** val swap_rows : coq_val tuple -> coq_val tuple **)

  let swap_rows r =
    Obj.magic ((fst (snd (Obj.magic r))), ((fst (Obj.magic r)), ()))

  (** val signs : bool list **)

  let signs =
    true :: (false :: [])

  (** val result : coq_val tuple **)

  let result =
    Obj.magic (g, (g, ()))

  (** val swap_hierarchy : (coq_val, ent) hierarchy **)

  let swap_hierarchy =
    Obj.magic (ExistT ((fun t -> (t, ())), ((((fun _ _ e -> (e, ())),
      (fun t -> ExistT ((fun _ -> ()), ((((fun _ _ _ -> ()), (fun _ -> ())),
      (const_point false t)), __)))), greatest_id), __)))

  (** val same_hierarchy : (coq_val, ent) hierarchy **)

  let same_hierarchy =
    Obj.magic (ExistT ((fun _ -> (g, ())), ((((fun _ _ _ -> ((same g), ())),
      (fun _ -> ExistT ((fun _ -> ()), ((((fun _ _ _ -> ()), (fun _ -> ())),
      (const_point false g)), __)))), (const_point true g)), __)))

  (** val swap_monotone : (coq_val, ent) monotone **)

  let swap_monotone _ _ e =
    Obj.magic ((fst (snd (Obj.magic e))), ((fst (Obj.magic e)), ()))

  (** val solve_inner_pins : (coq_val, ent) inner_pins **)

  let solve_inner_pins =
    Obj.magic (fun t -> ((fun i0 c ->
      match i0 with
      | O ->
        ExistT ((c, ()), (ExistT ((fun _ -> ()), ((((fun _ _ _ -> ()),
          (fun _ -> ())), (const_point false c)), __))))
      | S _ ->
        ExistT ((t, ()), (ExistT ((fun _ -> ()), ((((fun _ _ _ -> ()),
          (fun _ -> ())), (const_point false t)), __))))),
      (fun _ -> ((fun _ _ -> ExistT ((), ())), ()))))

  (** val pin_proof : tree **)

  let pin_proof =
    let evidence0 =
      freeze_exact g same chain signs swap_rows result result (S O)
        swap_hierarchy same_hierarchy swap_monotone solve_inner_pins
    in
    ProofTerms.emit
      ((dual (ff (fst (Obj.magic result)))) :: ((ff (fst (Obj.magic result))) :: []))
      (fst (fst (Obj.magic evidence0)))
 end

type crule =
| CFin of rule
| CNu

type equation = { lhs : sequent; label : crule; children : nat list }

type system = equation list

(** val cyclic_premises : crule -> sequent -> sequent list option **)

let cyclic_premises r g0 =
  match r with
  | CFin k -> (match k with
               | RCoind _ -> None
               | _ -> premises k g0)
  | CNu ->
    (match g0 with
     | [] -> None
     | f :: s ->
       (match f with
        | FNu b -> Some (((inst b (FNu b)) :: s) :: [])
        | _ -> None))

(** val references_match : system -> nat list -> sequent list -> bool **)

let rec references_match g0 ids ps =
  match ids with
  | [] -> (match ps with
           | [] -> true
           | _ :: _ -> false)
  | i :: is ->
    (match ps with
     | [] -> false
     | p :: qs ->
       (match nth_error g0 i with
        | Some e -> (&&) (sequent_eqb e.lhs p) (references_match g0 is qs)
        | None -> false))

(** val equation_check : system -> equation -> bool **)

let equation_check g0 e =
  (&&) (closed_seq e.lhs)
    (match cyclic_premises e.label e.lhs with
     | Some ps -> references_match g0 e.children ps
     | None -> false)

(** val local_check : system -> nat -> bool **)

let local_check g0 i =
  (&&) (Nat.ltb i (length g0)) (forallb (equation_check g0) g0)

(** val cyclic_parent : equation -> nat -> nat -> nat option **)

let cyclic_parent e port0 child_slot =
  match cyclic_premises e.label e.lhs with
  | Some ps ->
    (match nth_error ps port0 with
     | Some p ->
       if Nat.ltb child_slot (length p)
       then (match e.label with
             | CFin r ->
               (match r with
                | RAx -> None
                | RCut (k, _) ->
                  (match child_slot with
                   | O -> None
                   | S j -> Some (if Nat.eqb port0 O then j else add k j))
                | REx k ->
                  Some
                    (if Nat.eqb child_slot k
                     then S k
                     else if Nat.eqb child_slot (S k) then k else child_slot)
                | RPar -> Some (pred child_slot)
                | RTensor k ->
                  (match child_slot with
                   | O -> Some O
                   | S _ ->
                     Some
                       (if Nat.eqb port0 O
                        then child_slot
                        else add k child_slot))
                | ROne -> None
                | RBot -> Some (S child_slot)
                | RTop -> None
                | RCoind _ -> None
                | _ -> Some child_slot)
             | CNu -> Some child_slot)
       else None
     | None -> None)
  | None -> None

(** val context_coinvariant : sequent -> formula **)

let rec context_coinvariant = function
| [] -> FOne
| a :: ds ->
  (match ds with
   | [] -> dual a
   | _ :: _ -> FTensor ((dual a), (context_coinvariant ds)))

(** val context_identity : sequent -> tree **)

let rec context_identity g0 = match g0 with
| [] -> Leaf (ROne, (FOne :: []))
| a :: ds ->
  (match ds with
   | [] -> Leaf (RAx, ((dual a) :: (a :: [])))
   | _ :: _ ->
     Binary ((RTensor (S O)), ((context_coinvariant g0) :: g0), (Leaf (RAx,
       ((dual a) :: (a :: [])))), (context_identity ds)))

(** val restore_slot : nat -> sequent -> tree -> tree option **)

let rec restore_slot k g0 p =
  match k with
  | O -> if sequent_eqb (root p) g0 then Some p else None
  | S j ->
    (match adjacent j g0 with
     | Some h ->
       option_map (fun x -> Unary ((REx j), g0, x)) (restore_slot j h p)
     | None -> None)

(** val pack_context : sequent -> sequent -> tree -> tree option **)

let rec pack_context g0 suffix p =
  match g0 with
  | [] -> Some (Unary (RBot, (FBot :: suffix), p))
  | a :: ds ->
    (match ds with
     | [] -> Some p
     | _ :: _ ->
       (match restore_slot (length ds) (app ds (a :: suffix)) p with
        | Some swapped ->
          (match pack_context ds (a :: suffix) swapped with
           | Some small ->
             let d = dual (context_coinvariant ds) in
             Some (Unary (RPar, ((FPar (a, d)) :: suffix), (Unary ((REx O),
             (a :: (d :: suffix)), small))))
           | None -> None)
        | None -> None))

(** val pack_obligation : sequent -> formula -> tree -> tree option **)

let pack_obligation g0 b p =
  match restore_slot (length g0) (app g0 (b :: [])) p with
  | Some q -> pack_context g0 (b :: []) q
  | None -> None

(** val checked_at : sequent -> tree -> tree option **)

let checked_at g0 p =
  if (&&) (sequent_eqb (root p) g0) (check p) then Some p else None

(** val replay_finite :
    (nat -> sequent -> tree option) -> rule -> sequent -> nat list -> tree
    option **)

let replay_finite rec0 r g0 ids =
  match premises r g0 with
  | Some l ->
    (match l with
     | [] -> (match ids with
              | [] -> Some (Leaf (r, g0))
              | _ :: _ -> None)
     | h :: l0 ->
       (match l0 with
        | [] ->
          (match ids with
           | [] -> None
           | i :: l1 ->
             (match l1 with
              | [] -> option_map (fun x -> Unary (r, g0, x)) (rec0 i h)
              | _ :: _ -> None))
        | k :: l1 ->
          (match l1 with
           | [] ->
             (match ids with
              | [] -> None
              | i :: l2 ->
                (match l2 with
                 | [] -> None
                 | j :: l3 ->
                   (match l3 with
                    | [] ->
                      (match rec0 i h with
                       | Some p ->
                         option_map (fun x -> Binary (r, g0, p, x)) (rec0 j k)
                       | None -> None)
                    | _ :: _ -> None)))
           | _ :: _ -> None)))
  | None -> None

(** val replay :
    (sequent -> tree option) -> nat -> system -> nat -> sequent -> tree option **)

let rec replay solve0 fuel g0 i g1 =
  match fuel with
  | O -> solve0 g1
  | S n ->
    (match nth_error g0 i with
     | Some e ->
       let recur = replay solve0 n g0 in
       let attempt =
         match e.label with
         | CFin r ->
           (match r with
            | RCoind _ -> None
            | _ -> replay_finite recur r g1 e.children)
         | CNu ->
           (match e.children with
            | [] -> None
            | k :: l ->
              (match l with
               | [] ->
                 (match g1 with
                  | [] -> None
                  | f :: ds ->
                    (match f with
                     | FNu b ->
                       let c = context_coinvariant ds in
                       let t = inst b c in
                       (match recur k (t :: ds) with
                        | Some d ->
                          option_map (fun x -> Binary ((RCoind c), g1,
                            (context_identity ds), x))
                            (pack_obligation ds t d)
                        | None -> None)
                     | _ -> None))
               | _ :: _ -> None))
       in
       (match attempt with
        | Some p -> Some p
        | None ->
          (match g1 with
           | [] -> solve0 []
           | a :: ds ->
             if formula_eqb a (context_coinvariant ds)
             then Some (context_identity ds)
             else solve0 g1))
     | None -> None)

(** val direct_with :
    (sequent -> tree option) -> nat -> system -> nat -> tree option **)

let direct_with solve0 fuel g0 i =
  match nth_error g0 i with
  | Some e ->
    if local_check g0 i
    then (match replay solve0 fuel g0 i e.lhs with
          | Some p -> checked_at e.lhs p
          | None -> None)
    else None
  | None -> None

(** val direct : nat -> system -> nat -> tree option **)

let direct =
  direct_with (fun _ -> None)

(** val stream_body : formula **)

let stream_body =
  FWith (FOne, (FVar O))

(** val stream_equations : equation list **)

let stream_equations =
  { lhs = ((FNu stream_body) :: []); label = CNu; children = ((S
    O) :: []) } :: ({ lhs = ((FWith (FOne, (FNu stream_body))) :: []); label =
    (CFin RWith); children = ((S (S O)) :: (O :: [])) } :: ({ lhs =
    (FOne :: []); label = (CFin ROne); children = [] } :: []))

(** val formula_size : formula -> nat **)

let rec formula_size = function
| FPar (b, c) -> S (add (formula_size b) (formula_size c))
| FTensor (b, c) -> S (add (formula_size b) (formula_size c))
| FPlus (b, c) -> S (add (formula_size b) (formula_size c))
| FWith (b, c) -> S (add (formula_size b) (formula_size c))
| FMu b -> S (formula_size b)
| FNu b -> S (formula_size b)
| _ -> S O

(** val occurrence_event : equation -> nat -> pevent **)

let occurrence_event e = function
| O ->
  (match e.label with
   | CFin r ->
     (match r with
      | RMu ->
        (match e.lhs with
         | [] -> None
         | f :: _ ->
           (match f with
            | FMu b -> Some ((formula_size (FMu b)), false)
            | _ -> None))
      | _ -> None)
   | CNu ->
     (match e.lhs with
      | [] -> None
      | f :: _ ->
        (match f with
         | FNu b -> Some ((formula_size (FNu b)), true)
         | _ -> None)))
| S _ -> None

(** val port_links : equation -> nat -> nat -> plink list **)

let port_links e port0 width =
  flat_map (fun j ->
    match cyclic_parent e port0 j with
    | Some i -> ((i, j), (occurrence_event e i)) :: []
    | None -> []) (seq O width)

(** val node_edges : system -> nat -> equation -> pedge list **)

let node_edges g0 src e =
  flat_map (fun k ->
    match nth_error e.children k with
    | Some dst ->
      (match nth_error g0 dst with
       | Some child ->
         { psource = src; ptarget = dst; plinks =
           (port_links e k (length child.lhs)) } :: []
       | None -> [])
    | None -> []) (seq O (length e.children))

(** val graph_edges : system -> pedge list **)

let graph_edges g0 =
  flat_map (fun src ->
    match nth_error g0 src with
    | Some e -> node_edges g0 src e
    | None -> []) (seq O (length g0))

(** val progressingb : system -> nat -> bool **)

let progressingb g0 i =
  (&&) (local_check g0 i) (progressb (length g0) (graph_edges g0) i)

type letter = { letter_node : nat; letter_port : nat }

type buchi = { state_count : nat; starts : nat list;
               accepting : (nat -> bool);
               buchi_step : (letter -> nat -> nat list) }

(** val has_nat : nat -> nat list -> bool **)

let has_nat x =
  existsb (Nat.eqb x)

(** val without_nat : nat list -> nat list -> nat list **)

let without_nat xs ys =
  filter (fun y -> negb (has_nat y xs)) ys

(** val inside_nat : nat list -> nat list -> nat list **)

let inside_nat xs ys =
  filter (fun y -> has_nat y xs) ys

(** val uniq_nat : nat list -> nat list **)

let uniq_nat =
  nodup Nat.eq_dec

type branch_node = { node_id : nat; parent_id : nat; node_label : nat list }

type monitor =
| FixedMonitor of bool
| CompactTree of branch_node list * nat

(** val branch_node_dec : branch_node -> branch_node -> bool **)

let branch_node_dec a b =
  let { node_id = node_id0; parent_id = parent_id0; node_label =
    node_label0 } = a
  in
  let { node_id = node_id1; parent_id = parent_id1; node_label =
    node_label1 } = b
  in
  if Nat.eq_dec node_id0 node_id1
  then if Nat.eq_dec parent_id0 parent_id1
       then list_eq_dec Nat.eq_dec node_label0 node_label1
       else false
  else false

(** val monitor_dec : monitor -> monitor -> bool **)

let monitor_dec a b =
  match a with
  | FixedMonitor accepts ->
    (match b with
     | FixedMonitor accepts0 -> bool_dec accepts accepts0
     | CompactTree (_, _) -> false)
  | CompactTree (nodes, colour0) ->
    (match b with
     | FixedMonitor _ -> false
     | CompactTree (nodes0, colour1) ->
       if list_eq_dec branch_node_dec nodes nodes0
       then Nat.eq_dec colour0 colour1
       else false)

(** val colour : monitor -> nat **)

let colour = function
| FixedMonitor b -> if b then O else S O
| CompactTree (_, k) -> k

(** val state_set : buchi -> nat list -> nat list **)

let state_set n xs =
  inside_nat xs (seq O n.state_count)

(** val initial : buchi -> monitor **)

let initial n =
  match state_set n n.starts with
  | [] -> FixedMonitor false
  | n0 :: l ->
    CompactTree (({ node_id = (S O); parent_id = O; node_label =
      (n0 :: l) } :: []), O)

(** val advance : buchi -> letter -> branch_node list -> branch_node list **)

let advance n l t =
  map (fun x -> { node_id = x.node_id; parent_id = x.parent_id; node_label =
    (state_set n (flat_map (n.buchi_step l) x.node_label)) }) t

(** val max_id : branch_node list -> nat **)

let max_id t =
  fold_right Nat.max O (map (fun b -> b.node_id) t)

(** val spawn :
    (nat -> bool) -> branch_node list -> nat -> branch_node list **)

let rec spawn acc nodes next_id =
  match nodes with
  | [] -> []
  | x :: xs ->
    (match filter acc x.node_label with
     | [] -> spawn acc xs next_id
     | n :: l ->
       { node_id = next_id; parent_id = x.node_id; node_label =
         (n :: l) } :: (spawn acc xs (S next_id)))

(** val prune : branch_node list -> branch_node list -> branch_node list **)

let rec prune done0 = function
| [] -> done0
| x :: xs ->
  let par = x.parent_id in
  let label0 =
    if Nat.eqb par O
    then x.node_label
    else let parent = find (fun y -> Nat.eqb y.node_id par) done0 in
         let older = filter (fun y -> Nat.eqb y.parent_id par) done0 in
         let valid =
           match parent with
           | Some y -> inside_nat y.node_label x.node_label
           | None -> []
         in
         without_nat (flat_map (fun b -> b.node_label) older) valid
  in
  prune
    (app done0 ({ node_id = x.node_id; parent_id = par; node_label =
      label0 } :: []))
    xs

(** val resetting : branch_node list -> branch_node -> bool **)

let resetting nodes x =
  let below =
    flat_map (fun b -> b.node_label)
      (filter (fun y -> Nat.eqb y.parent_id x.node_id) nodes)
  in
  (match x.node_label with
   | [] -> false
   | n :: l -> forallb (fun s -> has_nat s below) (n :: l))

(** val prune_reset : nat list -> nat list -> branch_node list -> nat list **)

let rec prune_reset green removed = function
| [] -> removed
| x :: xs ->
  if (||)
       ((||) (match x.node_label with
              | [] -> true
              | _ :: _ -> false)
         (has_nat x.parent_id green))
       (has_nat x.parent_id removed)
  then prune_reset green (x.node_id :: removed) xs
  else prune_reset green removed xs

(** val lowest : nat -> nat list -> nat **)

let lowest limit xs =
  fold_right Nat.min limit xs

(** val compact_name : nat list -> nat -> nat **)

let compact_name removed i =
  sub i (length (filter (fun j -> Nat.ltb j i) removed))

(** val piterman_step : buchi -> letter -> monitor -> monitor **)

let piterman_step n l = function
| FixedMonitor b -> FixedMonitor b
| CompactTree (t, _) ->
  let q = advance n l t in
  let nodes = prune [] (app q (spawn n.accepting q (S (max_id q)))) in
  let green = map (fun b -> b.node_id) (filter (resetting nodes) nodes) in
  let removed = prune_reset green [] nodes in
  if has_nat (S O) removed
  then FixedMonitor false
  else let e = lowest (S n.state_count) removed in
       let f = lowest (S n.state_count) green in
       let c =
         if Nat.ltb f e
         then mul (S (S O)) (sub f (S O))
         else sub (mul (S (S O)) e) (S (S (S O)))
       in
       let rename = compact_name removed in
       CompactTree
       ((map (fun x -> { node_id = (rename x.node_id); parent_id =
          (rename x.parent_id); node_label = x.node_label })
          (filter (fun x -> negb (has_nat x.node_id removed)) nodes)),
       c)

(** val equation_at : equation list -> nat -> equation **)

let equation_at g0 i =
  nth i g0 { lhs = []; label = (CFin RTop); children = [] }

(** val follow_port : equation list -> letter -> nat **)

let follow_port g0 l =
  nth l.letter_port (equation_at g0 l.letter_node).children O

(** val unfolded : equation -> formula option **)

let unfolded e =
  match e.label with
  | CFin r ->
    (match r with
     | RMu ->
       (match e.lhs with
        | [] -> None
        | a :: _ -> (match a with
                     | FMu _ -> Some a
                     | _ -> None))
     | _ -> None)
  | CNu ->
    (match e.lhs with
     | [] -> None
     | a :: _ -> (match a with
                  | FNu _ -> Some a
                  | _ -> None))

(** val blocked : formula list -> equation -> bool **)

let blocked keys0 e =
  match unfolded e with
  | Some a -> existsb (formula_eqb a) keys0
  | None -> false

(** val unblocked_links :
    equation list -> formula list -> letter -> ((nat * nat) * pevent) list **)

let unblocked_links g0 keys0 l =
  let e = equation_at g0 l.letter_node in
  let ls =
    port_links e l.letter_port
      (length (equation_at g0 (follow_port g0 l)).lhs)
  in
  if blocked keys0 e
  then filter (fun pat ->
         let (y, _) = pat in let (i, _) = y in negb (Nat.eqb i O)) ls
  else ls

(** val max_width : equation list -> nat **)

let max_width g0 =
  fold_right Nat.max O (map (fun e -> length e.lhs) g0)

(** val cutoffs : equation list -> nat list **)

let cutoffs g0 =
  uniq_nat
    (flat_map (fun e ->
      match unfolded e with
      | Some f ->
        (match f with
         | FNu b -> (formula_size (FNu b)) :: []
         | _ -> [])
      | None -> []) g0)

(** val encode_state : nat -> nat -> nat -> nat **)

let encode_state width slot mode =
  add (mul slot width) mode

(** val cross_trace : nat list -> pevent -> nat -> nat -> nat list **)

let cross_trace sizes ev i j =
  match observed (nth i sizes O) ev with
  | Some hit0 ->
    (encode_state (S (mul (S (S O)) (length sizes))) j
      (if hit0
       then add (S (S O)) (mul (S (S O)) i)
       else add (S O) (mul (S (S O)) i))) :: []
  | None -> []

(** val trace_buchi : equation list -> formula list -> nat list -> buchi **)

let trace_buchi g0 keys0 slots0 =
  let sizes = cutoffs g0 in
  let choices = seq O (length sizes) in
  let width = S (mul (S (S O)) (length sizes)) in
  { state_count = (mul (max_width g0) width); starts =
  (map (fun i -> encode_state width i O) slots0); accepting = (fun s ->
  let m = Nat.modulo s width in (&&) (Nat.ltb O m) (Nat.even m)); buchi_step =
  (fun l s ->
  let slot = Nat.div s width in
  let mode = Nat.modulo s width in
  flat_map (fun pat ->
    let (y, ev) = pat in
    let (i, j) = y in
    if Nat.eqb i slot
    then (match mode with
          | O ->
            (encode_state width j O) :: (flat_map (fun k ->
                                          cross_trace sizes ev k j) choices)
          | S k -> cross_trace sizes ev (Nat.div k (S (S O))) j)
    else []) (unblocked_links g0 keys0 l)) }

(** val bad_tree : tree **)

let bad_tree =
  Leaf (ROne, [])

(** val seek : formula -> sequent -> nat option **)

let rec seek a = function
| [] -> None
| b :: s ->
  if formula_eqb a b then Some O else option_map (fun x -> S x) (seek a s)

(** val erase : formula -> sequent -> sequent **)

let rec erase a = function
| [] -> []
| b :: s -> if formula_eqb a b then s else b :: (erase a s)

(** val erase_all : sequent -> sequent -> sequent **)

let rec erase_all xs g0 =
  match xs with
  | [] -> g0
  | x :: rest -> erase_all rest (erase x g0)

(** val pull : nat -> nat -> tree -> tree **)

let rec pull start steps t =
  match steps with
  | O -> t
  | S k ->
    (match adjacent (add start k) (root t) with
     | Some h -> pull start k (Unary ((REx (add start k)), h, t))
     | None -> bad_tree)

(** val reorder_from : nat -> sequent -> tree -> tree **)

let rec reorder_from pre want p =
  match want with
  | [] -> p
  | a :: rest ->
    (match seek a (skipn pre (root p)) with
     | Some k -> reorder_from (S pre) rest (pull pre k p)
     | None -> bad_tree)

(** val reorder : sequent -> tree -> tree **)

let reorder g0 p =
  if sequent_eqb g0 (root p)
  then p
  else let q = reorder_from O g0 p in
       if sequent_eqb g0 (root q) then q else bad_tree

(** val intro_bot : tree -> tree **)

let intro_bot p =
  Unary (RBot, (FBot :: (root p)), p)

(** val intro_par : formula -> formula -> tree -> tree **)

let intro_par a b p =
  let g0 = erase_all (a :: (b :: [])) (root p) in
  Unary (RPar, ((FPar (a, b)) :: g0), (reorder (a :: (b :: g0)) p))

(** val intro_tensor : formula -> formula -> tree -> tree -> tree **)

let intro_tensor a b p q =
  let g0 = erase a (root p) in
  let h = erase b (root q) in
  Binary ((RTensor (length g0)), ((FTensor (a, b)) :: (app g0 h)),
  (reorder (a :: g0) p), (reorder (b :: h) q))

(** val intro_with : formula -> formula -> tree -> tree -> tree **)

let intro_with a b p q =
  let g0 = erase a (root p) in
  Binary (RWith, ((FWith (a, b)) :: g0), (reorder (a :: g0) p),
  (reorder (b :: g0) q))

(** val intro_plus : bool -> formula -> formula -> tree -> tree **)

let intro_plus left a b p =
  let principal = if left then a else b in
  let g0 = erase principal (root p) in
  Unary ((if left then RPlusL else RPlusR), ((FPlus (a, b)) :: g0),
  (reorder (principal :: g0) p))

(** val cut_on : formula -> tree -> tree -> tree **)

let cut_on a p q =
  let g0 = erase a (root p) in
  let h = erase (dual a) (root q) in
  Binary ((RCut ((length g0), a)), (app g0 h), (reorder (a :: g0) p),
  (reorder ((dual a) :: h) q))

(** val identity_on : formula -> tree **)

let identity_on a =
  Leaf (RAx, ((dual a) :: (a :: [])))

(** val par_list : formula list -> formula **)

let rec par_list = function
| [] -> FBot
| a :: rest -> (match rest with
                | [] -> a
                | _ :: _ -> FPar (a, (par_list rest)))

(** val pack : formula list -> tree -> tree **)

let rec pack xs p =
  match xs with
  | [] -> intro_bot p
  | a :: rest ->
    (match rest with
     | [] -> reorder (a :: (erase a (root p))) p
     | _ :: _ -> intro_par a (par_list rest) (pack rest p))

(** val par_identity : formula list -> tree **)

let rec par_identity = function
| [] -> Leaf (ROne, (FOne :: []))
| a :: rest ->
  (match rest with
   | [] -> identity_on a
   | _ :: _ ->
     intro_tensor (dual a) (dual (par_list rest)) (identity_on a)
       (par_identity rest))

(** val unpack : formula list -> tree -> tree **)

let unpack xs p =
  cut_on (par_list xs) p (par_identity xs)

(** val trans : formula -> formula -> formula -> tree -> tree -> tree **)

let trans a b c p q =
  reorder ((dual a) :: (c :: [])) (cut_on b p q)

(** val rewrite_context : formula -> formula -> tree -> tree -> tree **)

let rewrite_context a b p w =
  cut_on a p (reorder ((dual a) :: (b :: [])) w)

(** val ent_tensor_tree :
    formula -> formula -> formula -> formula -> tree -> tree -> tree **)

let ent_tensor_tree a b c d p q =
  let t = intro_tensor c d p q in
  reorder ((dual (FTensor (a, b))) :: ((FTensor (c, d)) :: []))
    (intro_par (dual a) (dual b) t)

(** val ent_par_tree :
    formula -> formula -> formula -> formula -> tree -> tree -> tree **)

let ent_par_tree a b c d p q =
  let t = intro_tensor (dual a) (dual b) p q in
  reorder ((dual (FPar (a, b))) :: ((FPar (c, d)) :: [])) (intro_par c d t)

(** val ent_plus_tree :
    formula -> formula -> formula -> formula -> tree -> tree -> tree **)

let ent_plus_tree a b c d p q =
  reorder ((dual (FPlus (a, b))) :: ((FPlus (c, d)) :: []))
    (intro_with (dual a) (dual b) (intro_plus true c d p)
      (intro_plus false c d q))

(** val ent_with_tree :
    formula -> formula -> formula -> formula -> tree -> tree -> tree **)

let ent_with_tree a b c d p q =
  reorder ((dual (FWith (a, b))) :: ((FWith (c, d)) :: []))
    (intro_with c d (intro_plus true (dual a) (dual b) p)
      (intro_plus false (dual a) (dual b) q))

(** val coind_tree : formula -> formula -> tree -> tree **)

let coind_tree body0 c p =
  reorder ((dual c) :: ((FNu body0) :: [])) (Binary ((RCoind c), ((FNu
    body0) :: ((dual c) :: [])), (Leaf (RAx, (c :: ((dual c) :: [])))),
    (reorder ((dual c) :: ((inst body0 c) :: [])) p)))

(** val ind_tree : formula -> formula -> tree -> tree **)

let ind_tree body0 c p =
  let b = dual body0 in
  Binary ((RCoind (dual c)), ((FNu b) :: (c :: [])), (identity_on c),
  (reorder (c :: ((inst b (dual c)) :: [])) p))

(** val mu_in_tree : formula -> tree **)

let mu_in_tree b =
  let a = FMu b in
  let v = inst b a in
  reorder ((dual v) :: (a :: [])) (Unary (RMu, (a :: ((dual v) :: [])), (Leaf
    (RAx, (v :: ((dual v) :: []))))))

(** val nu_out_tree : formula -> tree **)

let nu_out_tree b =
  let a = FNu b in
  let v = inst b a in Unary (RMu, ((dual a) :: (v :: [])), (identity_on v))

(** val map_ent :
    formula -> (nat -> formula) -> (nat -> formula) -> (nat -> tree) -> tree **)

let rec map_ent f s t hyp =
  let a = eval s f in
  let b = eval t f in
  if formula_eqb a b
  then identity_on a
  else (match f with
        | FVar i -> hyp i
        | FPar (a0, b0) ->
          ent_par_tree (eval s a0) (eval s b0) (eval t a0) (eval t b0)
            (map_ent a0 s t hyp) (map_ent b0 s t hyp)
        | FTensor (a0, b0) ->
          ent_tensor_tree (eval s a0) (eval s b0) (eval t a0) (eval t b0)
            (map_ent a0 s t hyp) (map_ent b0 s t hyp)
        | FPlus (a0, b0) ->
          ent_plus_tree (eval s a0) (eval s b0) (eval t a0) (eval t b0)
            (map_ent a0 s t hyp) (map_ent b0 s t hyp)
        | FWith (a0, b0) ->
          ent_with_tree (eval s a0) (eval s b0) (eval t a0) (eval t b0)
            (map_ent a0 s t hyp) (map_ent b0 s t hyp)
        | FMu g0 ->
          let gs = subst_env (S O) s g0 in
          let gt = subst_env (S O) t g0 in
          let c = FMu gt in
          let w =
            map_ent g0 (consenv c s) (consenv c t) (fun i ->
              match i with
              | O -> identity_on c
              | S j -> hyp j)
          in
          ind_tree gs c (trans (inst gs c) (inst gt c) c w (mu_in_tree gt))
        | FNu g0 ->
          let gs = subst_env (S O) s g0 in
          let gt = subst_env (S O) t g0 in
          let c = FNu gs in
          let w =
            map_ent g0 (consenv c s) (consenv c t) (fun i ->
              match i with
              | O -> identity_on c
              | S j -> hyp j)
          in
          coind_tree gt c (trans c (inst gs c) (inst gt c) (nu_out_tree gs) w)
        | _ -> identity_on a)

(** val map_inst : formula -> formula -> formula -> tree -> tree **)

let map_inst b a c w =
  map_ent b (consenv a (fun _ -> FZero)) (consenv c (fun _ -> FZero))
    (fun i -> match i with
              | O -> w
              | S _ -> identity_on FZero)

(** val unfold_pair : formula -> tree * tree **)

let unfold_pair a = match a with
| FMu b ->
  let v = inst b a in
  let w = mu_in_tree b in ((ind_tree b v (map_inst b v a w)), w)
| FNu b ->
  let v = inst b a in
  let w = nu_out_tree b in (w, (coind_tree b v (map_inst b a v w)))
| _ -> ((identity_on a), (identity_on a))

(** val bound_scalar : bool -> formula -> formula -> tree -> tree **)

let bound_scalar greatest a cand p =
  match a with
  | FMu g0 -> ind_tree g0 cand p
  | FNu g0 -> coind_tree g0 cand p
  | _ ->
    if greatest
    then reorder ((dual cand) :: (a :: [])) p
    else reorder ((dual a) :: (cand :: [])) p

(** val meet_list : formula list -> formula **)

let rec meet_list = function
| [] -> FTop
| a :: rest ->
  (match rest with
   | [] -> a
   | _ :: _ -> FWith (a, (meet_list rest)))

(** val join_list : formula list -> formula **)

let rec join_list = function
| [] -> FZero
| a :: rest ->
  (match rest with
   | [] -> a
   | _ :: _ -> FPlus (a, (join_list rest)))

(** val meet_into : formula -> formula list -> tree list -> tree **)

let rec meet_into a xs each =
  match xs with
  | [] -> Leaf (RTop, (FTop :: ((dual a) :: [])))
  | b :: rest ->
    (match rest with
     | [] -> (match each with
              | [] -> bad_tree
              | p :: _ -> p)
     | _ :: _ ->
       (match each with
        | [] -> bad_tree
        | p :: ps ->
          reorder ((dual a) :: ((meet_list xs) :: []))
            (intro_with b (meet_list rest) p (meet_into a rest ps))))

(** val join_from : formula list -> formula -> tree list -> tree **)

let rec join_from xs b each =
  match xs with
  | [] -> Leaf (RTop, (FTop :: (b :: [])))
  | a :: rest ->
    (match rest with
     | [] -> (match each with
              | [] -> bad_tree
              | p :: _ -> p)
     | _ :: _ ->
       (match each with
        | [] -> bad_tree
        | p :: ps ->
          intro_with (dual a) (dual (join_list rest)) p (join_from rest b ps)))

(** val join_inj : formula list -> nat -> tree **)

let rec join_inj xs i =
  match xs with
  | [] -> bad_tree
  | a :: rest ->
    (match rest with
     | [] -> identity_on a
     | _ :: _ ->
       let f = join_list rest in
       (match i with
        | O ->
          reorder ((dual a) :: ((join_list xs) :: []))
            (intro_plus true a f (identity_on a))
        | S j ->
          reorder ((dual (nth j rest FZero)) :: ((join_list xs) :: []))
            (intro_plus false a f (join_inj rest j))))

(** val meet_proj : formula list -> nat -> tree **)

let meet_proj xs i =
  reorder ((dual (meet_list xs)) :: ((nth i xs FTop) :: []))
    (join_inj (map dual xs) i)

type 'x table0 = (nat * 'x) list

(** val get : 'a1 -> 'a1 table0 -> nat -> 'a1 **)

let rec get fallback xs k =
  match xs with
  | [] -> fallback
  | p :: rest ->
    let (j, v) = p in if Nat.eqb k j then v else get fallback rest k

(** val at_value : formula table0 -> nat -> formula **)

let at_value xs =
  get FZero xs

(** val at_proof : tree table0 -> nat -> tree **)

let at_proof xs =
  get bad_tree xs

(** val locate : nat -> nat list -> nat option **)

let rec locate k = function
| [] -> None
| j :: rest ->
  if Nat.eqb k j then Some O else option_map (fun x -> S x) (locate k rest)

type expr =
| Constant of formula
| Reference of nat
| EPar of expr * expr
| ETensor of expr * expr
| EPlus of expr * expr
| EWith of expr * expr

(** val encode : nat list -> expr -> formula **)

let rec encode binds = function
| Constant f -> f
| Reference k ->
  FVar (match locate k binds with
        | Some i -> i
        | None -> add (length binds) k)
| EPar (b, c) -> FPar ((encode binds b), (encode binds c))
| ETensor (b, c) -> FTensor ((encode binds b), (encode binds c))
| EPlus (b, c) -> FPlus ((encode binds b), (encode binds c))
| EWith (b, c) -> FWith ((encode binds b), (encode binds c))

(** val dual_expr : expr -> expr **)

let rec dual_expr = function
| Constant f -> Constant (dual f)
| Reference k -> Reference k
| EPar (b, c) -> ETensor ((dual_expr b), (dual_expr c))
| ETensor (b, c) -> EPar ((dual_expr b), (dual_expr c))
| EPlus (b, c) -> EWith ((dual_expr b), (dual_expr c))
| EWith (b, c) -> EPlus ((dual_expr b), (dual_expr c))

(** val rename_expr : (nat -> nat) -> expr -> expr **)

let rec rename_expr rho = function
| Constant f -> Constant f
| Reference k -> Reference (rho k)
| EPar (b, c) -> EPar ((rename_expr rho b), (rename_expr rho c))
| ETensor (b, c) -> ETensor ((rename_expr rho b), (rename_expr rho c))
| EPlus (b, c) -> EPlus ((rename_expr rho b), (rename_expr rho c))
| EWith (b, c) -> EWith ((rename_expr rho b), (rename_expr rho c))

(** val eval_expr : expr -> formula table0 -> formula **)

let eval_expr a env =
  eval (at_value env) (encode [] a)

(** val expr_map :
    expr -> formula table0 -> formula table0 -> (nat -> tree) -> tree **)

let expr_map a s t w =
  map_ent (encode [] a) (at_value s) (at_value t) w

type row = { name : nat; rank : nat; rhs0 : expr }

(** val even_rank : row -> bool **)

let even_rank r =
  Nat.even r.rank

(** val insert_row : row -> row list -> row list **)

let rec insert_row r rows1 = match rows1 with
| [] -> r :: []
| h :: rest ->
  if Nat.leb r.rank h.rank then r :: rows1 else h :: (insert_row r rest)

(** val sort_rows : row list -> row list **)

let rec sort_rows = function
| [] -> []
| r :: rest -> insert_row r (sort_rows rest)

(** val uses : nat -> formula -> bool **)

let rec uses idx = function
| FVar i -> Nat.eqb idx i
| FPar (c, d) -> (||) (uses idx c) (uses idx d)
| FTensor (c, d) -> (||) (uses idx c) (uses idx d)
| FPlus (c, d) -> (||) (uses idx c) (uses idx d)
| FWith (c, d) -> (||) (uses idx c) (uses idx d)
| FMu c -> uses (S idx) c
| FNu c -> uses (S idx) c
| _ -> false

(** val scalar : bool -> formula -> formula **)

let scalar greatest b =
  if uses O b
  then if formula_eqb b (FVar O)
       then if greatest then FTop else FZero
       else binder greatest b
  else plug O (FZero :: []) b

(** val outer_body :
    row -> row list -> nat list -> formula list -> formula **)

let outer_body r rows1 params inner0 =
  plug O (rev inner0)
    (encode (app (rev (map (fun r0 -> r0.name) (r :: rows1))) params) r.rhs0)

(** val solve_open_context : row list -> nat list -> formula list **)

let rec solve_open_context rows1 params =
  match rows1 with
  | [] -> []
  | r :: rest ->
    let inner0 = solve_open_context rest (r.name :: params) in
    let a = scalar (even_rank r) (outer_body r rest params inner0) in
    a :: (map (plug O (a :: [])) inner0)

(** val solve_open : row list -> formula list **)

let solve_open rows1 =
  solve_open_context rows1 []

(** val open_table : row list -> (nat * formula) list **)

let open_table rows1 =
  combine (map (fun r -> r.name) rows1) (solve_open rows1)

(** val solve : row list -> formula table0 -> formula table0 **)

let solve rows1 env =
  map (fun pat -> let (k, b) = pat in (k, (eval (at_value env) b)))
    (open_table rows1)

(** val valuation : row list -> formula table0 -> (nat * formula) list **)

let valuation rows1 env =
  app (solve rows1 env) env

(** val heads : row list -> formula table0 -> row -> formula **)

let heads rows1 env r =
  eval_expr r.rhs0 (valuation rows1 env)

(** val value : row list -> formula table0 -> nat -> formula **)

let value rows1 env k =
  at_value (valuation rows1 env) k

(** val infer_bound :
    row -> row list -> formula table0 -> formula -> tree -> tree **)

let infer_bound r rest env c p =
  let b =
    subst_env (S O) (at_value env)
      (outer_body r rest [] (solve_open_context rest (r.name :: [])))
  in
  let a = scalar (even_rank r) b in
  if uses O b
  then if formula_eqb b (FVar O)
       then if even_rank r
            then reorder ((dual c) :: (FTop :: [])) (Leaf (RTop,
                   (FTop :: ((dual c) :: []))))
            else Leaf (RTop, (FTop :: (c :: [])))
       else bound_scalar (even_rank r) a c p
  else if even_rank r
       then reorder ((dual c) :: (a :: [])) p
       else reorder ((dual a) :: (c :: [])) p

(** val inferred : row -> row list -> formula table0 -> tree * tree **)

let inferred r rows1 env =
  let a = value rows1 env r.name in
  let b = heads rows1 env r in
  if formula_eqb a b
  then ((identity_on a), (identity_on a))
  else unfold_pair a

(** val evidence :
    formula table0 -> formula table0 -> tree table0 -> nat -> tree **)

let evidence s t proofs i =
  if formula_eqb (at_value s i) (at_value t i)
  then identity_on (at_value s i)
  else at_proof proofs i

(** val map_values :
    row list -> formula table0 -> formula table0 -> (nat -> tree) -> tree
    table0 **)

let map_values rows1 s t p =
  map (fun pat ->
    let (i, f) = pat in (i, (map_ent f (at_value s) (at_value t) p)))
    (open_table rows1)

(** val compose_tables :
    nat list -> formula table0 -> formula table0 -> formula table0 -> tree
    table0 -> tree table0 -> tree table0 **)

let compose_tables ks s t u p q =
  map (fun i -> (i,
    (trans (at_value s i) (at_value t i) (at_value u i) (evidence s t p i)
      (evidence t u q i))))
    ks

(** val block_bound :
    bool -> row list -> row list -> formula table0 -> formula table0 -> tree
    table0 -> tree table0 **)

let rec block_bound greatest block inner0 env candidate prem =
  match block with
  | [] -> []
  | r :: rs ->
    let x = r.name in
    let c = at_value candidate x in
    let y = (x, c) :: env in
    let tail = app rs inner0 in
    let source0 = app candidate (valuation inner0 (app candidate env)) in
    let midway = valuation tail y in
    let inner_e = block_bound greatest rs inner0 y candidate prem in
    let m =
      if greatest
      then map_values inner0 source0 midway (evidence source0 midway inner_e)
      else map_values inner0 midway source0 (evidence midway source0 inner_e)
    in
    let u = eval_expr r.rhs0 source0 in
    let v = eval_expr r.rhs0 midway in
    let p =
      if greatest
      then trans c u v (at_proof prem x)
             (expr_map r.rhs0 source0 midway
               (evidence source0 midway (app inner_e m)))
      else trans v u c
             (expr_map r.rhs0 midway source0
               (evidence midway source0 (app inner_e m)))
             (at_proof prem x)
    in
    let head_proof = infer_bound r tail env c p in
    let all = valuation (r :: tail) env in
    let end_env = (x, (at_value all x)) :: env in
    let end_e =
      if greatest
      then map_values tail y end_env
             (evidence y end_env ((x, head_proof) :: []))
      else map_values tail end_env y
             (evidence end_env y ((x, head_proof) :: []))
    in
    (x,
    head_proof) :: (if greatest
                    then compose_tables (map (fun r0 -> r0.name) rs) source0
                           midway all inner_e end_e
                    else compose_tables (map (fun r0 -> r0.name) rs) all
                           midway source0 end_e inner_e)

(** val among : nat -> nat list -> bool **)

let among k ks =
  existsb (Nat.eqb k) ks

(** val without_keys : nat list -> row list -> row list **)

let without_keys ks =
  filter (fun r -> negb (among r.name ks))

(** val without : nat -> row list -> row list **)

let without k =
  without_keys (k :: [])

(** val values_of : nat list -> formula table0 -> (nat * formula) list **)

let values_of ns vals =
  map (fun i -> (i, (at_value vals i))) ns

(** val pin_block :
    bool -> row list -> formula table0 -> nat list -> tree table0 * tree
    table0 **)

let pin_block greatest rows1 env pins0 =
  let a = valuation rows1 env in
  let pinned = without_keys pins0 rows1 in
  let pinned_env = app (values_of pins0 a) env in
  let b = valuation pinned pinned_env in
  let comparison0 = fun rs e r ->
    if greatest then fst (inferred r rs e) else snd (inferred r rs e)
  in
  let near =
    block_bound greatest pinned [] pinned_env a
      (map (fun r -> (r.name, (comparison0 rows1 env r))) pinned)
  in
  let premise = fun r ->
    if among r.name pins0
    then let c = at_value a r.name in
         let x = eval_expr r.rhs0 a in
         let y = eval_expr r.rhs0 b in
         let w = comparison0 rows1 env r in
         if greatest
         then trans c x y w (expr_map r.rhs0 a b (evidence a b near))
         else trans y x c (expr_map r.rhs0 b a (evidence b a near)) w
    else comparison0 pinned pinned_env r
  in
  let far =
    block_bound greatest rows1 [] env b
      (map (fun r -> (r.name, (premise r))) rows1)
  in
  if greatest then (near, far) else (far, near)

(** val pin_exact_many :
    row list -> formula table0 -> nat list -> tree table0 * tree table0 **)

let rec pin_exact_many rows1 env pins0 =
  match rows1 with
  | [] -> ([], [])
  | r :: tail ->
    let node = r.name in
    let a_all = valuation rows1 env in
    let a = at_value a_all node in
    let new_env = app (values_of pins0 a_all) env in
    let new_tail = without_keys pins0 tail in
    let b_rows = without_keys pins0 rows1 in
    let b_all = valuation b_rows new_env in
    let b = at_value b_all node in
    let ks = map (fun r0 -> r0.name) new_tail in
    if forallb (fun j -> formula_eqb (at_value a_all j) (at_value b_all j))
         (map (fun r0 -> r0.name) b_rows)
    then let ids =
           map (fun j -> (j, (identity_on (at_value a_all j))))
             (map (fun r0 -> r0.name) b_rows)
         in
         (ids, ids)
    else if among node pins0
         then pin_exact_many tail ((node, a) :: env)
                (remove Nat.eq_dec node pins0)
         else let greatest = even_rank r in
              if forallb (fun z -> eqb greatest (even_rank z)) tail
              then pin_block greatest rows1 env pins0
              else let a_env = (node, a) :: env in
                   let a_new_env = (node, a) :: new_env in
                   let a_pin = valuation new_tail a_new_env in
                   let (ax, xa) = pin_exact_many tail a_env pins0 in
                   let fa = eval_expr r.rhs0 a_all in
                   let ga = eval_expr r.rhs0 a_pin in
                   let a_eq = inferred r rows1 env in
                   let a_g =
                     trans a fa ga (fst a_eq)
                       (expr_map r.rhs0 a_all a_pin (evidence a_all a_pin ax))
                   in
                   let g_a =
                     trans ga fa a
                       (expr_map r.rhs0 a_pin a_all (evidence a_pin a_all xa))
                       (snd a_eq)
                   in
                   let near =
                     infer_bound r new_tail new_env a
                       (if greatest then a_g else g_a)
                   in
                   let b_env = (node, b) :: env in
                   let b_old = valuation tail b_env in
                   let at_cb = (node, b) :: (app (values_of pins0 b_old) env)
                   in
                   let at_c = (node, b) :: new_env in
                   let cb_pin = valuation new_tail at_cb in
                   let (bx, xb) = pin_exact_many tail b_env pins0 in
                   let cb_cmp =
                     if greatest
                     then map_values tail a_env b_env
                            (evidence a_env b_env ((node, near) :: []))
                     else map_values tail b_env a_env
                            (evidence b_env a_env ((node, near) :: []))
                   in
                   let far =
                     if greatest
                     then let step =
                            map_values new_tail at_c at_cb
                              (evidence at_c at_cb cb_cmp)
                          in
                          let cp =
                            compose_tables ks b_all cb_pin b_old step xb
                          in
                          let next =
                            expr_map r.rhs0 b_all b_old
                              (evidence b_all b_old (app cp cb_cmp))
                          in
                          let gb = eval_expr r.rhs0 b_all in
                          let fb = eval_expr r.rhs0 b_old in
                          infer_bound r tail env b
                            (trans b gb fb (fst (inferred r b_rows new_env))
                              next)
                     else let step =
                            map_values new_tail at_cb at_c
                              (evidence at_cb at_c cb_cmp)
                          in
                          let cp =
                            compose_tables ks b_old cb_pin b_all bx step
                          in
                          let next =
                            expr_map r.rhs0 b_old b_all
                              (evidence b_old b_all (app cp cb_cmp))
                          in
                          let gb = eval_expr r.rhs0 b_all in
                          let fb = eval_expr r.rhs0 b_old in
                          infer_bound r tail env b
                            (trans fb gb b next
                              (snd (inferred r b_rows new_env)))
                   in
                   let ab = if greatest then near else far in
                   let ba = if greatest then far else near in
                   let nb_env = (node, b) :: new_env in
                   let m_ab =
                     map_values new_tail a_new_env nb_env
                       (evidence a_new_env nb_env ((node, ab) :: []))
                   in
                   let m_ba =
                     map_values new_tail nb_env a_new_env
                       (evidence nb_env a_new_env ((node, ba) :: []))
                   in
                   (((node,
                   ab) :: (compose_tables ks a_all a_pin b_all ax m_ab)),
                   ((node,
                   ba) :: (compose_tables ks b_all a_pin a_all m_ba xa)))

(** val lookup_row : row list -> nat -> row **)

let lookup_row rows1 i =
  match find (fun r -> Nat.eqb r.name i) rows1 with
  | Some r -> r
  | None -> { name = i; rank = O; rhs0 = (Constant FZero) }

(** val block_of : nat -> row list -> row list **)

let block_of p =
  filter (fun r -> Nat.eqb r.rank p)

(** val after_block : nat -> row list -> row list **)

let after_block p =
  filter (fun r -> negb (Nat.eqb r.rank p))

(** val duplicate :
    (nat -> nat) -> row list -> formula table0 -> formula table0 **)

let duplicate pi rows1 values =
  map (fun r -> (r.name, (at_value values (pi r.name)))) rows1

(** val fibre : row list -> (nat -> nat) -> nat -> row list **)

let fibre rs pi k =
  filter (fun r -> Nat.eqb (pi r.name) k) rs

(** val index_of_row : nat -> row list -> nat **)

let rec index_of_row x = function
| [] -> O
| r :: rest -> if Nat.eqb x r.name then O else S (index_of_row x rest)

(** val copy_values :
    nat -> row list -> row list -> (nat -> nat) -> formula table0 -> formula
    table0 -> tree table0 * tree table0 **)

let rec copy_values fuel original copied pi env env' =
  match fuel with
  | O -> ([], [])
  | S n ->
    (match original with
     | [] -> ([], [])
     | r :: _ ->
       let p = r.rank in
       let greatest = even_rank r in
       let os = block_of p original in
       let is = after_block p original in
       let cs = block_of p copied in
       let js = after_block p copied in
       let va = valuation original env in
       let vb = valuation copied env' in
       let vba = duplicate pi cs va in
       let va_all = app (duplicate pi copied va) env' in
       if forallb (fun r0 ->
            formula_eqb (at_value va_all r0.name) (at_value vb r0.name))
            copied
       then let t =
              map (fun r0 -> (r0.name, (identity_on (at_value vb r0.name))))
                copied
            in
            (t, t)
       else let fib = fun k -> fibre cs pi k in
            let vals = fun k -> map (fun z -> at_value vb z.name) (fib k) in
            let reduced =
              map (fun z -> (z.name,
                (if greatest
                 then join_list (vals z.name)
                 else meet_list (vals z.name))))
                os
            in
            let vreduced = duplicate pi cs reduced in
            let nba = valuation js (app vba env') in
            let nm = valuation is (app reduced env) in
            let nbm = valuation js (app vreduced env') in
            let (up_a, down_a) =
              copy_values n is js pi (app va env) (app vba env')
            in
            let (up_m, down_m) =
              copy_values n is js pi (app reduced env) (app vreduced env')
            in
            let lift_m = app (duplicate pi copied nm) env' in
            let near =
              block_bound greatest cs js env' vba
                (map (fun z ->
                  let k = pi z.name in
                  let y = at_value va k in
                  let rz = lookup_row original k in
                  let ra = eval_expr rz.rhs0 va in
                  let rb = eval_expr z.rhs0 nba in
                  let ev = inferred rz original env in
                  (z.name,
                  (if greatest
                   then trans y ra rb (fst ev)
                          (expr_map z.rhs0 va_all nba
                            (evidence va_all nba up_a))
                   else trans rb ra y
                          (expr_map z.rhs0 nba va_all
                            (evidence nba va_all down_a))
                          (snd ev))))
                  cs)
            in
            let glb =
              map (fun z ->
                let key = z.name in
                let k = pi key in
                let i = index_of_row key (fib k) in
                (key,
                (if greatest
                 then join_inj (vals k) i
                 else meet_proj (vals k) i)))
                cs
            in
            let vm_iso =
              if greatest
              then map_values js (app vb env') (app vreduced env')
                     (evidence vb nbm glb)
              else map_values js (app vreduced env') (app vb env')
                     (evidence nbm vb glb)
            in
            let med =
              block_bound greatest os is env reduced
                (map (fun z ->
                  let k = z.name in
                  let b = eval_expr z.rhs0 nm in
                  let each =
                    map (fun q ->
                      let j = q.name in
                      let old = at_value vb j in
                      let rb = eval_expr q.rhs0 vb in
                      let rm = eval_expr q.rhs0 nbm in
                      let ev = inferred q copied env' in
                      if greatest
                      then trans old rm b
                             (trans old rb rm (fst ev)
                               (expr_map q.rhs0 vb nbm
                                 (evidence vb nbm (app glb vm_iso))))
                             (expr_map q.rhs0 nbm lift_m
                               (evidence nbm lift_m down_m))
                      else trans b rm old
                             (expr_map q.rhs0 lift_m nbm
                               (evidence lift_m nbm up_m))
                             (trans rm rb old
                               (expr_map q.rhs0 nbm vb
                                 (evidence nbm vb (app glb vm_iso)))
                               (snd ev)))
                      (fib k)
                  in
                  (k,
                  (if greatest
                   then join_from (vals k) b each
                   else meet_into b (vals k) each)))
                  os)
            in
            let far =
              map (fun z ->
                let j = z.name in
                let k = pi j in
                let a = at_value va k in
                let b = at_value vb j in
                let m = at_value reduced k in
                (j,
                (if greatest
                 then trans b m a (at_proof glb j) (at_proof med k)
                 else trans a m b (at_proof med k) (at_proof glb j))))
                cs
            in
            if greatest
            then let change_up =
                   map_values js (app vba env') (app vb env')
                     (evidence nba vb near)
                 in
                 let change_down =
                   map_values js (app vb env') (app vba env')
                     (evidence vb nba far)
                 in
                 ((app near
                    (compose_tables (map (fun r0 -> r0.name) js) va_all nba vb
                      up_a change_up)),
                 (app far
                   (compose_tables (map (fun r0 -> r0.name) js) vb nba va_all
                     change_down down_a)))
            else let change_up =
                   map_values js (app vba env') (app vb env')
                     (evidence nba vb far)
                 in
                 let change_down =
                   map_values js (app vb env') (app vba env')
                     (evidence vb nba near)
                 in
                 ((app far
                    (compose_tables (map (fun r0 -> r0.name) js) va_all nba vb
                      up_a change_up)),
                 (app near
                   (compose_tables (map (fun r0 -> r0.name) js) vb nba va_all
                     change_down down_a))))

type masking = (formula * formula) list

(** val assigned : masking -> formula -> formula option **)

let rec assigned b a =
  match b with
  | [] -> None
  | p :: rest ->
    let (b0, c) = p in if formula_eqb a b0 then Some c else assigned rest a

(** val keys : masking -> formula list **)

let keys b =
  map fst b

(** val mask : masking -> formula -> formula **)

let rec mask b a =
  match assigned b a with
  | Some c -> c
  | None ->
    (match a with
     | FPar (b0, c) -> FPar ((mask b b0), (mask b c))
     | FTensor (b0, c) -> FTensor ((mask b b0), (mask b c))
     | FPlus (b0, c) -> FPlus ((mask b b0), (mask b c))
     | FWith (b0, c) -> FWith ((mask b b0), (mask b c))
     | FMu b0 -> FMu (mask b b0)
     | FNu b0 -> FNu (mask b b0)
     | _ -> a)

(** val mask_variable : masking -> formula -> nat -> formula -> formula **)

let rec mask_variable b a depth f =
  if formula_eqb a f
  then FVar depth
  else (match assigned b f with
        | Some c -> c
        | None ->
          (match f with
           | FPar (b0, c) ->
             FPar ((mask_variable b a depth b0), (mask_variable b a depth c))
           | FTensor (b0, c) ->
             FTensor ((mask_variable b a depth b0),
               (mask_variable b a depth c))
           | FPlus (b0, c) ->
             FPlus ((mask_variable b a depth b0), (mask_variable b a depth c))
           | FWith (b0, c) ->
             FWith ((mask_variable b a depth b0), (mask_variable b a depth c))
           | FMu b0 -> FMu (mask_variable b a (S depth) b0)
           | FNu b0 -> FNu (mask_variable b a (S depth) b0)
           | _ -> f))

type marked = { site : nat; slots : nat list }

(** val marked_dec : marked -> marked -> bool **)

let marked_dec a b =
  let { site = site0; slots = slots0 } = a in
  let { site = site1; slots = slots1 } = b in
  if Nat.eq_dec site0 site1
  then list_eq_dec Nat.eq_dec slots0 slots1
  else false

(** val nonempty : marked -> bool **)

let nonempty s =
  match s.slots with
  | [] -> false
  | _ :: _ -> true

(** val owns : marked -> bool **)

let owns s =
  has_nat O s.slots

(** val source_seq : equation list -> marked -> sequent **)

let source_seq g0 s =
  (equation_at g0 s.site).lhs

(** val whole : equation list -> nat -> marked **)

let whole g0 i =
  { site = i; slots = (seq O (length (equation_at g0 i).lhs)) }

(** val selected : equation list -> marked -> formula list **)

let selected g0 s =
  map (fun i -> nth i (source_seq g0 s) FZero) s.slots

(** val raw_slots : equation list -> masking -> marked -> formula list **)

let raw_slots g0 b s =
  map (mask b) (selected g0 s)

(** val raw : equation list -> masking -> marked -> formula **)

let raw g0 b s =
  par_list (raw_slots g0 b s)

(** val ports_at : equation list -> marked -> nat list **)

let ports_at g0 s =
  seq O (length (equation_at g0 s.site).children)

(** val propagate : equation list -> masking -> marked -> nat -> marked **)

let propagate g0 b s p =
  let l = { letter_node = s.site; letter_port = p } in
  let ps = unblocked_links g0 (keys b) l in
  { site = (follow_port g0 l); slots =
  (flat_map (fun pat ->
    let (y, _) = pat in
    let (i, j) = y in if has_nat i s.slots then j :: [] else []) ps) }

type decoration = { marking : marked; state : monitor }

(** val decoration_dec : decoration -> decoration -> bool **)

let decoration_dec a b =
  let { marking = marking0; state = state0 } = a in
  let { marking = marking1; state = state1 } = b in
  if marked_dec marking0 marking1 then monitor_dec state0 state1 else false

(** val layer :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> ('a1 list * 'a1 list) -> 'a1
    list * 'a1 list **)

let layer eqd next = function
| (seen, queue) ->
  let todo =
    nodup eqd
      (filter (fun x -> if in_dec eqd x seen then false else true)
        (flat_map next queue))
  in
  ((app seen todo), todo)

(** val layers :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> nat -> ('a1 list * 'a1 list)
    -> 'a1 list * 'a1 list **)

let rec layers eqd next bits job =
  match snd job with
  | [] -> job
  | _ :: _ ->
    (match bits with
     | O -> layer eqd next job
     | S n -> layers eqd next n (layers eqd next n job))

(** val explore :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> nat -> 'a1 -> 'a1 list **)

let explore eqd next bits start =
  fst (layers eqd next bits ((start :: []), (start :: [])))

(** val position : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> nat **)

let rec position eqd x = function
| [] -> O
| y :: ys -> if eqd x y then O else S (position eqd x ys)

(** val monitor_bits : nat -> nat **)

let monitor_bits n =
  let k = S n in
  add (add (mul (mul (S (S (S (S O)))) k) k) (mul (S (S (S (S O)))) k)) (S (S
    (S (S O))))

(** val profile_bits : equation list -> buchi -> nat **)

let profile_bits g0 n =
  add (add (length g0) (max_width g0)) (monitor_bits n.state_count)

(** val rhs_for :
    equation list -> masking -> marked -> (nat -> expr) -> expr **)

let rhs_for g0 b s child =
  let e = equation_at g0 s.site in
  if nonempty s
  then (match e.label with
        | CFin r ->
          (match r with
           | RAx -> Constant (raw g0 b s)
           | RTensor _ ->
             let x = child O in
             let x0 = child (S O) in
             if owns s then ETensor (x, x0) else EPar (x, x0)
           | RWith ->
             let x = child O in
             let x0 = child (S O) in
             if owns s then EWith (x, x0) else EPlus (x, x0)
           | ROne -> Constant (raw g0 b s)
           | RTop -> Constant (raw g0 b s)
           | RMu ->
             (match unfolded e with
              | Some a ->
                (match assigned b a with
                 | Some b0 ->
                   if owns s then EPar ((Constant b0), (child O)) else child O
                 | None -> child O)
              | None -> child O)
           | _ -> child O)
        | CNu ->
          (match unfolded e with
           | Some a ->
             (match assigned b a with
              | Some b0 ->
                if owns s then EPar ((Constant b0), (child O)) else child O
              | None -> child O)
           | None -> child O))
  else Constant FBot

type profile = { states : decoration list; transitions : nat list table0;
                 rows0 : row list; solution : formula table0 }

(** val get_dec : profile -> nat -> decoration **)

let get_dec p i =
  nth i p.states { marking = { site = O; slots = [] }; state = (FixedMonitor
    false) }

(** val mark_at : profile -> nat -> marked **)

let mark_at p i =
  (get_dec p i).marking

(** val next_at : profile -> nat -> nat -> nat **)

let next_at p i k =
  nth k (get [] p.transitions i) O

(** val profile_value : profile -> nat -> formula **)

let profile_value p =
  at_value p.solution

(** val profile_rank : profile -> nat -> nat **)

let profile_rank p i =
  colour (get_dec p i).state

(** val make_profile :
    equation list -> masking -> bool option -> marked -> profile **)

let make_profile g0 b constant s =
  let n = trace_buchi g0 (keys b) s.slots in
  let seed =
    match constant with
    | Some b0 -> FixedMonitor b0
    | None -> initial n
  in
  let next = fun d p ->
    let m = propagate g0 b d.marking p in
    { marking = m; state =
    (if nonempty m
     then piterman_step n { letter_node = d.marking.site; letter_port = p }
            d.state
     else FixedMonitor false) }
  in
  let ports0 = fun d ->
    if nonempty d.marking then ports_at g0 d.marking else []
  in
  let ds =
    explore decoration_dec (fun d -> map (next d) (ports0 d))
      (profile_bits g0 n) { marking = s; state = seed }
  in
  let ids = seq O (length ds) in
  let idx = fun d -> position decoration_dec d ds in
  let ns =
    combine ids (map (fun d -> map (fun p -> idx (next d p)) (ports0 d)) ds)
  in
  let rs =
    sort_rows
      (map (fun pat ->
        let (i, d) = pat in
        { name = i; rank = (colour d.state); rhs0 =
        (rhs_for g0 b d.marking (fun k ->
          let x = next d k in
          if nonempty x.marking then Reference (idx x) else Constant FBot)) })
        (combine ids ds))
  in
  { states = ds; transitions = ns; rows0 = rs; solution = (solve rs []) }

(** val insert_binder : formula -> formula list -> formula list **)

let rec insert_binder a bs = match bs with
| [] -> a :: []
| b :: tail ->
  if Nat.leb (formula_size a) (formula_size b)
  then a :: bs
  else b :: (insert_binder a tail)

(** val binder_order : equation list -> formula list **)

let binder_order g0 =
  fold_right insert_binder []
    (nodup formula_dec
      (flat_map (fun e ->
        match unfolded e with
        | Some a -> a :: []
        | None -> []) g0))

(** val body_sites : equation list -> formula -> nat list **)

let body_sites g0 a =
  uniq_nat
    (flat_map (fun e ->
      match unfolded e with
      | Some b -> if formula_eqb a b then firstn (S O) e.children else []
      | None -> []) g0)

(** val one_slot : nat -> marked **)

let one_slot i =
  { site = i; slots = (O :: []) }

(** val parity_policy :
    equation list -> nat -> masking -> marked -> bool option **)

let parity_policy g0 root0 b s =
  let unfolded0 = binder_order g0 in
  let no_greatest =
    forallb (fun a ->
      match a with
      | FNu _ -> existsb (formula_eqb a) (keys b)
      | _ -> true) unfolded0
  in
  (match b with
   | [] ->
     (match unfolded0 with
      | [] -> if no_greatest then Some false else None
      | _ :: _ ->
        if marked_dec s (whole g0 root0)
        then Some true
        else if no_greatest then Some false else None)
   | _ :: _ -> if no_greatest then Some false else None)

(** val profile_at : equation list -> nat -> masking -> marked -> profile **)

let profile_at g0 root0 b s =
  make_profile g0 b (parity_policy g0 root0 b s) s

type frame = { hierarchies : row list table0; fixed_values : formula table0;
               current_values : formula table0; stopped : tree table0;
               return_to_entry : (nat -> tree) }

(** val frame_solution :
    row list table0 -> formula table0 -> (nat * formula) list **)

let frame_solution hs constants =
  app (flat_map (fun pat -> let (_, rs) = pat in solve rs constants) hs)
    constants

(** val initial_frame : row list table0 -> frame **)

let initial_frame hs =
  let v = frame_solution hs [] in
  { hierarchies = hs; fixed_values = []; current_values = v; stopped = [];
  return_to_entry = (fun i -> identity_on (at_value v i)) }

type change = { changed : frame; down : (nat -> tree); up : (nat -> tree) }

(** val same0 : frame -> change **)

let same0 p =
  let id = fun i -> identity_on (at_value p.current_values i) in
  { changed = p; down = id; up = id }

(** val new_vertices : port list -> nat list -> nat list -> nat list **)

let new_vertices es live reached =
  FiniteReach.fresh Nat.eq_dec reached (flat_map (following es live) reached)

(** val reachable_set :
    nat -> port list -> nat list -> nat list -> nat list **)

let rec reachable_set fuel es live reached =
  match fuel with
  | O -> reached
  | S n ->
    (match new_vertices es live reached with
     | [] -> reached
     | x :: xs -> reachable_set n es live (app (x :: xs) reached))

(** val reach_from : port list -> nat list -> nat -> nat list **)

let reach_from es live v =
  reachable_set (length live) es live (v :: [])

(** val returning : port list -> nat list -> nat -> nat list **)

let returning es live v =
  filter (fun w ->
    (&&) (member w (reach_from es live v)) (member v (reach_from es live w)))
    live

(** val slots_at :
    (nat -> nat list) -> (nat -> nat -> nat) -> nat -> nat list **)

let slots_at dimensions coordinate0 v =
  map (coordinate0 v) (dimensions v)

(** val sequent_at :
    (nat -> nat list) -> (nat -> nat -> nat) -> frame -> nat -> formula list **)

let sequent_at dimensions coordinate0 p v =
  map (at_value p.current_values) (slots_at dimensions coordinate0 v)

(** val by_role : frame -> nat -> row list **)

let by_role p r =
  get [] p.hierarchies r

(** val row_at : (nat -> nat -> nat) -> frame -> nat -> nat -> row **)

let row_at coordinate0 p v r =
  lookup_row (by_role p r) (coordinate0 v r)

(** val output : arena -> nat -> port list **)

let output a v =
  filter (fun e -> Nat.eqb e.source v) a.ports

(** val cast :
    (nat -> nat list) -> (nat -> nat -> nat) -> nat -> frame -> frame -> (nat
    -> tree) -> tree -> tree **)

let cast dimensions coordinate0 v before after cmp proof =
  let old = before.current_values in
  let new0 = after.current_values in
  reorder (sequent_at dimensions coordinate0 after v)
    (fold_left (fun t i ->
      if formula_eqb (at_value old i) (at_value new0 i)
      then t
      else rewrite_context (at_value old i) (at_value new0 i) t (cmp i))
      (slots_at dimensions coordinate0 v) proof)

(** val pin_vertices :
    (nat -> nat list) -> (nat -> nat -> nat) -> nat list -> frame ->
    ((nat * nat) * formula) option -> (nat -> tree) -> change **)

let pin_vertices dimensions coordinate0 vertices0 p vary boundary0 =
  let old = p.current_values in
  let frozen = flat_map (slots_at dimensions coordinate0) vertices0 in
  let h = fun key ->
    match vary with
    | Some p0 ->
      let (p1, c) = p0 in
      let (v, r) = p1 in
      if Nat.eqb key (coordinate0 v r) then c else at_value old key
    | None -> at_value old key
  in
  let env = app (map (fun key -> (key, (h key))) frozen) p.fixed_values in
  let hs =
    map (fun pat -> let (r, rs) = pat in (r, (without_keys frozen rs)))
      p.hierarchies
  in
  let new0 = frame_solution hs env in
  let proofs = fun i ->
    match find (fun pat ->
            let (_, rs) = pat in existsb (fun z -> Nat.eqb z.name i) rs) hs with
    | Some p0 ->
      let (r, _) = p0 in
      let rs = by_role p r in
      let pins0 =
        map (fun r0 -> r0.name) (filter (fun z -> among z.name frozen) rs)
      in
      (match vary with
       | Some p1 ->
         let (p2, _) = p1 in
         let (_, chosen) = p2 in
         if Nat.eqb r chosen
         then ([], [])
         else pin_exact_many rs p.fixed_values pins0
       | None -> pin_exact_many rs p.fixed_values pins0)
    | None -> ([], [])
  in
  let forward = fun i ->
    if formula_eqb (at_value old i) (at_value new0 i)
    then identity_on (at_value old i)
    else at_proof (fst (proofs i)) i
  in
  let backward = fun i ->
    if formula_eqb (at_value old i) (at_value new0 i)
    then identity_on (at_value new0 i)
    else at_proof (snd (proofs i)) i
  in
  let q = { hierarchies = hs; fixed_values = env; current_values = new0;
    stopped = (app (map (fun j -> (j, (boundary0 j))) vertices0) p.stopped);
    return_to_entry = (fun i ->
    let b = at_value old i in
    if formula_eqb (at_value new0 i) b
    then p.return_to_entry i
    else cut_on b (backward i) (p.return_to_entry i)) }
  in
  { changed = q; down = backward; up = forward }

(** val pin_vertex :
    (nat -> nat list) -> (nat -> nat -> nat) -> frame -> nat ->
    (nat * formula) option -> tree -> change **)

let pin_vertex dimensions coordinate0 p v varied at_stop =
  pin_vertices dimensions coordinate0 (v :: []) p
    (option_map (fun pat -> let (r, c) = pat in ((v, r), c)) varied) (fun _ ->
    at_stop)

(** val move_first : (nat -> nat -> nat) -> frame -> nat -> nat -> change **)

let move_first coordinate0 p v r =
  let rs = by_role p r in
  let z = row_at coordinate0 p v r in
  let ordered0 =
    app (filter (fun x -> Nat.ltb x.rank z.rank) rs)
      (z :: (filter (fun x ->
              (&&) (negb (Nat.ltb x.rank z.rank))
                (negb (Nat.eqb x.name z.name)))
              rs))
  in
  if Nat.eqb (index_of_row z.name rs) (index_of_row z.name ordered0)
  then same0 p
  else let hs = (r,
         ordered0) :: (filter (fun pat ->
                        let (i, _) = pat in negb (Nat.eqb i r)) p.hierarchies)
       in
       let old = p.current_values in
       let new0 = frame_solution hs p.fixed_values in
       let compare0 = fun _ ->
         copy_values (length rs) rs ordered0 (fun i -> i) p.fixed_values
           p.fixed_values
       in
       let ab' = fun i ->
         if formula_eqb (at_value old i) (at_value new0 i)
         then identity_on (at_value old i)
         else at_proof (fst (compare0 ())) i
       in
       let ba' = fun i ->
         if formula_eqb (at_value old i) (at_value new0 i)
         then identity_on (at_value new0 i)
         else at_proof (snd (compare0 ())) i
       in
       { changed = { hierarchies = hs; fixed_values = p.fixed_values;
       current_values = new0; stopped = p.stopped; return_to_entry = (fun i ->
       if formula_eqb (at_value old i) (at_value new0 i)
       then p.return_to_entry i
       else cut_on (at_value old i) (ba' i) (p.return_to_entry i)) }; down =
       ba'; up = ab' }

(** val replay_local :
    (nat -> formula table0 -> (nat -> tree) -> (nat -> tree) -> tree) -> frame
    -> nat -> tree table0 -> tree **)

let replay_local local p v ps =
  let back = fun i -> p.return_to_entry i in
  local v p.current_values back (at_proof ps)

(** val fold_rows :
    (nat -> nat list) -> (nat -> nat -> nat) -> frame -> frame -> nat -> (nat
    -> bool) -> (nat -> tree) -> tree -> tree **)

let fold_rows dimensions coordinate0 old varied v leave comparison0 t =
  let before = old.current_values in
  let after = varied.current_values in
  fold_left (fun proof role0 ->
    let r = row_at coordinate0 old v role0 in
    let x = eval_expr r.rhs0 after in
    let y = eval_expr r.rhs0 before in
    let z = at_value before r.name in
    if formula_eqb x z
    then proof
    else let step =
           trans x y z (expr_map r.rhs0 after before comparison0)
             (snd (inferred r (by_role old role0) old.fixed_values))
         in
         rewrite_context x z proof step)
    (filter (fun role0 -> negb (leave role0)) (dimensions v)) t

(** val premise_proofs :
    arena -> (nat -> tree) -> nat -> (nat * tree) list **)

let premise_proofs a prove v =
  map (fun e -> (e.index, (prove e.target))) (output a v)

(** val build0 :
    arena -> (nat -> nat list) -> (nat -> nat -> nat) -> (nat -> formula
    table0 -> (nat -> tree) -> (nat -> tree) -> tree) -> nat -> frame -> nat
    list -> nat -> tree **)

let rec build0 a dimensions coordinate0 local fuel p live t =
  if member t live
  then (match fuel with
        | O -> bad_tree
        | S n ->
          let region = returning a.ports live t in
          let outside = filter (fun v -> negb (member v region)) live in
          let exits =
            nodup Nat.eq_dec
              (map (fun p0 -> p0.target)
                (filter (fun e ->
                  (&&) (member e.source region) (member e.target outside))
                  a.ports))
          in
          let solved =
            map (fun v -> (v,
              (build0 a dimensions coordinate0 local n p live v))) exits
          in
          let restriction =
            pin_vertices dimensions coordinate0 outside p None
              (at_proof solved)
          in
          let inside = restriction.changed in
          let result0 =
            if has_internal a.ports region
            then (match pick a region with
                  | Some p0 ->
                    let (z, r) = p0 in
                    let order0 = move_first coordinate0 inside z r in
                    let ordered0 = order0.changed in
                    let zs =
                      filter (fun q -> negb (Nat.eqb q r)) (dimensions z)
                    in
                    let g0 =
                      map (fun q ->
                        at_value ordered0.current_values (coordinate0 z q)) zs
                    in
                    let c = dual (par_list g0) in
                    let smaller = drop z region in
                    let temporary =
                      pin_vertex dimensions coordinate0 ordered0 z (Some (r,
                        c)) (par_identity g0)
                    in
                    let pin0 = temporary.changed in
                    let ps =
                      premise_proofs a
                        (build0 a dimensions coordinate0 local n pin0 smaller)
                        z
                    in
                    let body0 =
                      fold_rows dimensions coordinate0 ordered0 pin0 z
                        (Nat.eqb r) temporary.down
                        (replay_local local pin0 z ps)
                    in
                    let actual =
                      at_value ordered0.current_values (coordinate0 z r)
                    in
                    let row0 = row_at coordinate0 ordered0 z r in
                    let head =
                      infer_bound row0
                        (without row0.name (by_role ordered0 r))
                        ordered0.fixed_values c (pack g0 body0)
                    in
                    let q =
                      reorder (sequent_at dimensions coordinate0 ordered0 z)
                        (unpack g0
                          (reorder ((dual c) :: (actual :: [])) head))
                    in
                    if Nat.eqb z t
                    then cast dimensions coordinate0 t ordered0 inside
                           order0.down q
                    else let fix_stop =
                           pin_vertex dimensions coordinate0 ordered0 z None q
                         in
                         cast dimensions coordinate0 t ordered0 inside
                           order0.down
                           (cast dimensions coordinate0 t fix_stop.changed
                             ordered0 fix_stop.down
                             (build0 a dimensions coordinate0 local n
                               fix_stop.changed smaller t))
                  | None -> bad_tree)
            else let ps =
                   premise_proofs a (fun j -> at_proof inside.stopped j) t
                 in
                 reorder (sequent_at dimensions coordinate0 inside t)
                   (fold_rows dimensions coordinate0 inside inside t (fun _ ->
                     false) (fun i ->
                     identity_on (at_value inside.current_values i))
                     (replay_local local inside t ps))
          in
          cast dimensions coordinate0 t inside p restriction.down result0)
  else reorder (sequent_at dimensions coordinate0 p t) (at_proof p.stopped t)

type group = { role : nat; origin_profile : nat; profile_state : nat }

(** val group_dec : group -> group -> bool **)

let group_dec a b =
  let { role = role0; origin_profile = origin_profile0; profile_state =
    profile_state0 } = a
  in
  let { role = role1; origin_profile = origin_profile1; profile_state =
    profile_state1 } = b
  in
  if Nat.eq_dec role0 role1
  then if Nat.eq_dec origin_profile0 origin_profile1
       then Nat.eq_dec profile_state0 profile_state1
       else false
  else false

type vertex = { negative : nat; positive : group list }

(** val vertex_dec : vertex -> vertex -> bool **)

let vertex_dec a b =
  let { negative = negative0; positive = positive0 } = a in
  let { negative = negative1; positive = positive1 } = b in
  if Nat.eq_dec negative0 negative1
  then list_eq_dec group_dec positive0 positive1
  else false

type transfer_input = { graph : system; prior : masking;
                        next_binder : formula; assignment : formula;
                        plus_profile : profile; minus_profile : profile;
                        body_profiles : profile table0 }

(** val is_greatest : formula -> bool **)

let is_greatest = function
| FNu _ -> true
| _ -> false

(** val extended : transfer_input -> (formula * formula) list **)

let extended x =
  (x.next_binder, x.assignment) :: x.prior

(** val by_track : transfer_input -> nat -> profile **)

let by_track x =
  get x.plus_profile ((O, x.plus_profile) :: x.body_profiles)

(** val uses_prior : transfer_input -> group -> bool **)

let uses_prior x g0 =
  (&&) (is_greatest x.next_binder) (negb (Nat.eqb g0.origin_profile O))

(** val group_mask : transfer_input -> group -> masking **)

let group_mask x g0 =
  if uses_prior x g0 then x.prior else extended x

(** val group_mark : transfer_input -> group -> marked **)

let group_mark x g0 =
  mark_at (by_track x g0.origin_profile) g0.profile_state

(** val neg_mark : transfer_input -> vertex -> marked **)

let neg_mark x v =
  mark_at x.minus_profile v.negative

(** val group_for : vertex -> nat -> group option **)

let group_for v r =
  find (fun g0 -> Nat.eqb g0.role r) v.positive

(** val owner_group : transfer_input -> vertex -> group option **)

let owner_group x v =
  find (fun g0 -> owns (group_mark x g0)) v.positive

(** val extend_pos : transfer_input -> nat -> group -> group list **)

let extend_pos x p g0 =
  let profile0 = by_track x g0.origin_profile in
  let i = next_at profile0 g0.profile_state p in
  if nonempty (mark_at profile0 i)
  then { role = g0.role; origin_profile = g0.origin_profile; profile_state =
         i } :: []
  else []

(** val fresh_colour : transfer_input -> group list -> nat **)

let fresh_colour x gs =
  match find (fun r -> negb (existsb (fun g0 -> Nat.eqb g0.role r) gs))
          (seq (S O) (max_width x.graph)) with
  | Some r -> r
  | None -> S (max_width x.graph)

(** val put_group : group -> group list -> group list **)

let rec put_group g0 gs = match gs with
| [] -> g0 :: []
| j :: tail ->
  if Nat.ltb g0.role j.role then g0 :: gs else j :: (put_group g0 tail)

(** val fresh_owner : transfer_input -> vertex -> nat option **)

let fresh_owner x v =
  let e = equation_at x.graph (neg_mark x v).site in
  (match unfolded e with
   | Some a ->
     (match owner_group x v with
      | Some g0 ->
        if (&&) (formula_eqb a x.next_binder) (negb (uses_prior x g0))
        then Some g0.role
        else None
      | None -> None)
   | None -> None)

(** val successor :
    transfer_input -> vertex -> nat -> vertex * (nat * nat) option **)

let successor x v p =
  let j = next_at x.minus_profile v.negative p in
  let q = flat_map (extend_pos x p) v.positive in
  (match fresh_owner x v with
   | Some r ->
     let i = (mark_at x.minus_profile j).site in
     let k = fresh_colour x q in
     ({ negative = j; positive =
     (put_group { role = k; origin_profile = (S i); profile_state = O } q) },
     (Some (r, k)))
   | None -> ({ negative = j; positive = q }, None))

(** val outgoing : transfer_input -> vertex -> nat list **)

let outgoing x v =
  let s = neg_mark x v in if nonempty s then ports_at x.graph s else []

(** val vertex_bits : transfer_input -> nat **)

let vertex_bits x =
  let pos =
    add (length x.plus_profile.states)
      (fold_right (fun pat n -> let (_, p) = pat in add (length p.states) n) O
        x.body_profiles)
  in
  add (add (S (S (S (S O)))) (length x.minus_profile.states))
    (mul (S (max_width x.graph)) (S pos))

(** val vertices : transfer_input -> vertex list **)

let vertices x =
  explore vertex_dec (fun v ->
    map (fun p -> fst (successor x v p)) (outgoing x v)) (vertex_bits x)
    { negative = O; positive = ({ role = (S O); origin_profile = O;
    profile_state = O } :: []) }

(** val dims : vertex -> nat list **)

let dims v =
  O :: (map (fun g0 -> g0.role) v.positive)

(** val rank_at : transfer_input -> vertex -> nat -> nat **)

let rank_at x v r =
  match group_for v r with
  | Some g0 -> profile_rank (by_track x g0.origin_profile) g0.profile_state
  | None -> S (profile_rank x.minus_profile v.negative)

(** val prior_choice : transfer_input -> vertex -> nat -> masking * marked **)

let prior_choice x v r =
  match group_for v r with
  | Some g0 -> ((group_mask x g0), (group_mark x g0))
  | None -> (x.prior, (neg_mark x v))

(** val compare_slots : (formula * tree) list -> formula list **)

let compare_slots proofs =
  map fst proofs

(** val pair_slots : (formula * tree) list -> tree **)

let rec pair_slots = function
| [] -> Leaf (ROne, (FOne :: []))
| p0 :: rest ->
  let (a, p) = p0 in
  (match rest with
   | [] -> p
   | _ :: _ ->
     intro_tensor (dual a) (dual (par_list (compare_slots rest))) p
       (pair_slots rest))

(** val transfer_leaf : transfer_input -> vertex -> tree -> tree **)

let transfer_leaf x v lift =
  let g0 = x.graph in
  let s = neg_mark x v in
  let b = x.prior in
  let a = mask b x.next_binder in
  let proved = fun i ->
    let f = nth i (source_seq g0 s) FZero in
    let a0 = mask b f in
    (a0,
    (match find (fun g1 -> has_nat i (group_mark x g1).slots) v.positive with
     | Some g1 ->
       if uses_prior x g1
       then identity_on a0
       else map_inst (mask_variable b x.next_binder O f) a x.assignment lift
     | None -> bad_tree))
  in
  fold_left (fun p g1 ->
    pack (raw_slots g0 (group_mask x g1) (group_mark x g1)) p) v.positive
    (pair_slots (map proved s.slots))

(** val through :
    transfer_input -> vertex list -> nat -> nat -> vertex * (nat * nat) option **)

let through x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  (fun i p -> successor x (vertex_at i) p)

(** val edge_to : transfer_input -> vertex list -> nat -> nat -> nat **)

let edge_to x vs =
  let number = fun v -> position vertex_dec v vs in
  (fun i p -> number (fst (through x vs i p)))

(** val birth_at :
    transfer_input -> vertex list -> nat -> nat -> (nat * nat) option **)

let birth_at x vs i p =
  snd (through x vs i p)

(** val continuing :
    transfer_input -> vertex list -> nat -> nat -> nat -> bool **)

let continuing x vs i p r =
  let v = fst (through x vs i p) in
  if Nat.eqb r O
  then nonempty (neg_mark x v)
  else (match birth_at x vs i p with
        | Some p0 ->
          let (_, k) = p0 in
          (match group_for v r with
           | Some _ -> negb (Nat.eqb r k)
           | None -> false)
        | None -> (match group_for v r with
                   | Some _ -> true
                   | None -> false))

(** val decorated_row : transfer_input -> vertex list -> nat -> nat -> row **)

let decorated_row x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let width = S (S (max_width x.graph)) in
  let coordinates = fun i r -> add (mul i width) r in
  (fun i r ->
  let (b, s) = prior_choice x (vertex_at i) r in
  let e =
    rhs_for x.graph b s (fun p ->
      if continuing x vs i p r
      then Reference (coordinates (edge_to x vs i p) r)
      else Constant FBot)
  in
  { name = (coordinates i r); rank = (rank_at x (vertex_at i) r); rhs0 =
  (if Nat.eqb r O then dual_expr e else e) })

(** val systems : transfer_input -> vertex list -> (nat * row list) list **)

let systems x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let width = S (S (max_width x.graph)) in
  let ids = seq O (length vs) in
  let role_ids = seq O width in
  let dimensions = fun i -> dims (vertex_at i) in
  map (fun r -> (r,
    (sort_rows
      (map (fun i -> decorated_row x vs i r)
        (filter (fun i -> has_nat r (dimensions i)) ids)))))
    role_ids

(** val arena_ports : transfer_input -> vertex list -> port list **)

let arena_ports x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let ids = seq O (length vs) in
  flat_map (fun i ->
    map (fun p -> { source = i; index = p; target = (edge_to x vs i p) })
      (outgoing x (vertex_at i)))
    ids

(** val transfer_arena : transfer_input -> vertex list -> arena **)

let transfer_arena x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let width = S (S (max_width x.graph)) in
  let role_ids = seq O width in
  let dimensions = fun i -> dims (vertex_at i) in
  { ports = (arena_ports x vs); roles = role_ids; present = (fun i r ->
  has_nat r (dimensions i)); continues = (fun r e ->
  continuing x vs e.source e.index r); priority = (fun i r ->
  rank_at x (vertex_at i) r) }

(** val positive_profiles : transfer_input -> (nat * profile) list **)

let positive_profiles x =
  (O, x.plus_profile) :: x.body_profiles

(** val stride : transfer_input -> nat **)

let stride x =
  S
    (fold_right Nat.max (length x.minus_profile.states)
      (map (fun pat -> let (_, p) = pat in length p.states)
        (positive_profiles x)))

(** val track_key : transfer_input -> nat -> nat -> nat **)

let track_key x t j =
  add (mul t (stride x)) j

(** val project : transfer_input -> vertex list -> nat -> nat -> nat **)

let project x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  (fun i r ->
  match group_for (vertex_at i) r with
  | Some g0 -> track_key x g0.origin_profile g0.profile_state
  | None -> track_key x O (vertex_at i).negative)

(** val projection : transfer_input -> vertex list -> nat -> nat -> nat **)

let projection x vs =
  let width = S (S (max_width x.graph)) in
  (fun r k -> project x vs (Nat.div k width) r)

(** val original_rows : transfer_input -> vertex list -> nat -> row list **)

let original_rows x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let ids = seq O (length vs) in
  let dimensions = fun i -> dims (vertex_at i) in
  (fun r ->
  let adapt = fun t p ->
    map (fun z -> { name = (track_key x t z.name); rank =
      (if Nat.eqb r O then S z.rank else z.rank); rhs0 =
      (rename_expr (track_key x t)
        (if Nat.eqb r O then dual_expr z.rhs0 else z.rhs0)) })
      p.rows0
  in
  let all =
    if Nat.eqb r O
    then adapt O x.minus_profile
    else sort_rows
           (flat_map (fun pat -> let (t, p) = pat in adapt t p)
             (positive_profiles x))
  in
  let image =
    map (fun i -> project x vs i r)
      (filter (fun i -> has_nat r (dimensions i)) ids)
  in
  filter (fun z -> has_nat z.name image) all)

(** val compare_copy :
    transfer_input -> vertex list -> nat -> tree table0 * tree table0 **)

let compare_copy x vs r =
  let original = original_rows x vs r in
  copy_values (length original) original (get [] (systems x vs) r)
    (projection x vs r) [] []

(** val transfer_local :
    transfer_input -> vertex list -> tree -> (nat -> tree) -> formula table0
    -> (nat -> nat -> tree) -> nat -> formula table0 -> (nat -> tree) -> (nat
    -> tree) -> tree **)

let transfer_local x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let width = S (S (max_width x.graph)) in
  let coordinates = fun i r -> add (mul i width) r in
  let dimensions = fun i -> dims (vertex_at i) in
  (fun lift births original to_canonical i vals back prem ->
  let v = vertex_at i in
  let g0 = x.graph in
  let s = neg_mark x v in
  let e = equation_at g0 s.site in
  let rs = dimensions i in
  let piece = fun p r ->
    if continuing x vs i p r
    then at_value vals (coordinates (edge_to x vs i p) r)
    else if Nat.eqb r O then FOne else FBot
  in
  let pads = fun p ->
    fold_left (fun proof r ->
      if continuing x vs i p r then proof else intro_bot proof)
      (map (fun g1 -> g1.role) v.positive) (prem p)
  in
  let own = match owner_group x v with
            | Some g1 -> g1.role
            | None -> O in
  let other = filter (fun r -> negb (Nat.eqb r own)) rs in
  if nonempty s
  then (match e.label with
        | CFin r ->
          (match r with
           | RAx -> transfer_leaf x v lift
           | RTensor _ ->
             let q =
               intro_tensor (piece O own) (piece (S O) own) (pads O)
                 (pads (S O))
             in
             fold_left (fun p r0 -> intro_par (piece O r0) (piece (S O) r0) p)
               other q
           | RWith ->
             let add0 = fun p ->
               fold_left (fun q r0 ->
                 intro_plus (Nat.eqb p O) (piece O r0) (piece (S O) r0) q)
                 other (pads p)
             in
             intro_with (piece O own) (piece (S O) own) (add0 O) (add0 (S O))
           | ROne -> transfer_leaf x v lift
           | RTop -> transfer_leaf x v lift
           | RMu ->
             (match birth_at x vs i O with
              | Some p ->
                let (r0, k) = p in
                let j = edge_to x vs i O in
                let key = coordinates j k in
                let body0 = (neg_mark x (vertex_at j)).site in
                let born = at_value vals key in
                let entry = at_value original key in
                let b = profile_value (by_track x (S body0)) O in
                let cut_birth =
                  if formula_eqb born b
                  then births body0
                  else let into = to_canonical j k in
                       let w =
                         if formula_eqb born entry
                         then into
                         else cut_on entry (back key) into
                       in
                       trans born b x.assignment w (births body0)
                in
                intro_par x.assignment (piece O r0)
                  (cut_on born (pads O) cut_birth)
              | None ->
                (match unfolded e with
                 | Some a ->
                   (match assigned x.prior a with
                    | Some b ->
                      if owns s
                      then let q =
                             intro_tensor (dual b) (piece O O) (identity_on b)
                               (pads O)
                           in
                           intro_par b (piece O own) q
                      else pads O
                    | None -> pads O)
                 | None -> pads O))
           | _ -> pads O)
        | CNu ->
          (match birth_at x vs i O with
           | Some p ->
             let (r, k) = p in
             let j = edge_to x vs i O in
             let key = coordinates j k in
             let body0 = (neg_mark x (vertex_at j)).site in
             let born = at_value vals key in
             let entry = at_value original key in
             let b = profile_value (by_track x (S body0)) O in
             let cut_birth =
               if formula_eqb born b
               then births body0
               else let into = to_canonical j k in
                    let w =
                      if formula_eqb born entry
                      then into
                      else cut_on entry (back key) into
                    in
                    trans born b x.assignment w (births body0)
             in
             intro_par x.assignment (piece O r)
               (cut_on born (pads O) cut_birth)
           | None ->
             (match unfolded e with
              | Some a ->
                (match assigned x.prior a with
                 | Some b ->
                   if owns s
                   then let q =
                          intro_tensor (dual b) (piece O O) (identity_on b)
                            (pads O)
                        in
                        intro_par b (piece O own) q
                   else pads O
                 | None -> pads O)
              | None -> pads O)))
  else Leaf (ROne, (FOne :: [])))

(** val replay_transfer :
    transfer_input -> vertex list -> tree -> (nat -> tree) -> tree **)

let replay_transfer x vs =
  let vertex_at = fun i -> nth i vs { negative = O; positive = [] } in
  let width = S (S (max_width x.graph)) in
  let ids = seq O (length vs) in
  let coordinates = fun i r -> add (mul i width) r in
  let dimensions = fun i -> dims (vertex_at i) in
  (fun lift births ->
  let p = initial_frame (systems x vs) in
  let f = fun i r ->
    let k = coordinates i r in
    let here = at_value p.current_values k in
    let there =
      match group_for (vertex_at i) r with
      | Some g0 ->
        profile_value (by_track x g0.origin_profile) g0.profile_state
      | None -> dual (profile_value x.minus_profile (vertex_at i).negative)
    in
    if formula_eqb here there
    then identity_on here
    else at_proof (snd (compare_copy x vs r)) k
  in
  let q =
    build0 (transfer_arena x vs) dimensions coordinates
      (transfer_local x vs lift births p.current_values f) (length vs) p ids O
  in
  let new0 = profile_value x.plus_profile O in
  let old = dual (profile_value x.minus_profile O) in
  let convert0 = fun r then_value t ->
    let entry = at_value p.current_values (coordinates O r) in
    if formula_eqb entry then_value
    then t
    else rewrite_context entry then_value t (f O r)
  in
  reorder (old :: (new0 :: [])) (convert0 (S O) new0 (convert0 O old q)))

(** val transfer :
    equation list -> nat -> (formula * formula) list -> formula -> formula ->
    marked -> tree -> (nat -> tree) -> tree **)

let transfer g0 root0 b a p s lift births =
  let b' = (a, p) :: b in
  let old = profile_at g0 root0 b s in
  let new0 = profile_at g0 root0 b' s in
  if nonempty s
  then let body0 = if is_greatest a then b else b' in
       let all =
         map (fun i -> ((S i), (profile_at g0 root0 body0 (one_slot i))))
           (body_sites g0 a)
       in
       let x = { graph = g0; prior = b; next_binder = a; assignment = p;
         plus_profile = new0; minus_profile = old; body_profiles = all }
       in
       replay_transfer x (vertices x) lift births
  else identity_on FBot

(** val terminal_step : equation list -> masking -> marked -> tree **)

let terminal_step g0 b s =
  let e = equation_at g0 s.site in
  let parent = raw_slots g0 b s in
  let ss = fun i -> propagate g0 b s i in
  let child = fun i -> raw_slots g0 b (ss i) in
  let p = fun i -> par_identity (child i) in
  let n = fun i -> dual (par_list (child i)) in
  let operand = fun i -> nth O (child i) FZero in
  let bin = fun a b0 ->
    match e.lhs with
    | [] -> (a, b0)
    | f :: _ ->
      (match f with
       | FZero -> (a, b0)
       | FTop -> (a, b0)
       | FBot -> (a, b0)
       | FOne -> (a, b0)
       | FAtom (_, _) -> (a, b0)
       | FVar _ -> (a, b0)
       | FPar (x, y) -> ((mask b x), (mask b y))
       | FPlus (x, y) -> ((mask b x), (mask b y))
       | _ -> (a, b0))
  in
  if nonempty s
  then (match e.label with
        | CFin r ->
          (match r with
           | RAx -> identity_on (par_list parent)
           | RPar ->
             let (a, b0) = bin FZero FZero in
             pack parent (if owns s then intro_par a b0 (p O) else p O)
           | RTensor _ ->
             if owns s
             then let q =
                    intro_tensor (operand O) (operand (S O)) (p O) (p (S O))
                  in
                  pack parent (intro_par (n O) (n (S O)) q)
             else pack parent (intro_tensor (n O) (n (S O)) (p O) (p (S O)))
           | RPlusL ->
             let (a, b0) = bin FZero FZero in
             let l =
               match e.label with
               | CFin r0 -> (match r0 with
                             | RPlusL -> true
                             | _ -> false)
               | CNu -> false
             in
             pack parent (if owns s then intro_plus l a b0 (p O) else p O)
           | RPlusR ->
             let (a, b0) = bin FZero FZero in
             let l =
               match e.label with
               | CFin r0 -> (match r0 with
                             | RPlusL -> true
                             | _ -> false)
               | CNu -> false
             in
             pack parent (if owns s then intro_plus l a b0 (p O) else p O)
           | RWith ->
             if owns s
             then pack parent
                    (intro_with (operand O) (operand (S O))
                      (intro_plus true (n O) (n (S O)) (p O))
                      (intro_plus false (n O) (n (S O)) (p (S O))))
             else intro_with (n O) (n (S O)) (pack parent (p O))
                    (pack parent (p (S O)))
           | ROne -> identity_on (par_list parent)
           | RBot -> pack parent (if owns s then intro_bot (p O) else p O)
           | RTop -> identity_on (par_list parent)
           | RMu ->
             if owns s
             then let a = nth O parent FZero in
                  pack parent
                    (intro_tensor (dual a) (n O) (identity_on a) (p O))
             else pack parent (p O)
           | _ -> pack parent (p O))
        | CNu ->
          if owns s
          then let a = nth O parent FZero in
               pack parent (intro_tensor (dual a) (n O) (identity_on a) (p O))
          else pack parent (p O))
  else identity_on FBot

(** val terminal_bound : equation list -> nat -> masking -> marked -> tree **)

let terminal_bound g0 root0 b s =
  let p = profile_at g0 root0 b s in
  let rs = p.rows0 in
  let value0 = fun i -> raw g0 b (mark_at p i) in
  let cand = map (fun r -> (r.name, (value0 r.name))) rs in
  let pre =
    map (fun r -> (r.name,
      (reorder ((dual (eval_expr r.rhs0 cand)) :: ((value0 r.name) :: []))
        (terminal_step g0 b (mark_at p r.name)))))
      rs
  in
  at_proof (block_bound false rs [] [] cand pre) O

(** val one : tree **)

let one =
  Leaf (ROne, (FOne :: []))

(** val full_step : equation list -> marked -> tree **)

let full_step g0 s =
  let e = equation_at g0 s.site in
  (match e.label with
   | CFin r ->
     (match r with
      | RAx -> intro_bot (pack e.lhs (Leaf (RAx, e.lhs)))
      | RTensor _ -> intro_bot (intro_tensor FOne FOne one one)
      | RWith -> intro_bot (intro_with FOne FOne one one)
      | ROne -> intro_bot one
      | RTop -> intro_bot (pack e.lhs (Leaf (RTop, e.lhs)))
      | _ -> identity_on FOne)
   | CNu -> identity_on FOne)

(** val full_bound : equation list -> profile -> tree **)

let full_bound g0 p =
  let rs = p.rows0 in
  let cand = map (fun r -> (r.name, FOne)) rs in
  let post =
    map (fun r -> (r.name,
      (reorder (FBot :: ((eval_expr r.rhs0 cand) :: []))
        (full_step g0 (mark_at p r.name)))))
      rs
  in
  at_proof (block_bound true rs [] [] cand post) O

(** val raw_mono :
    equation list -> (formula * formula) list -> formula -> formula -> formula
    -> marked -> tree -> tree **)

let raw_mono g0 b a p q s p0 =
  let pair = fun f ->
    let n = mask ((a, p) :: b) f in
    (n, (map_inst (mask_variable b a O f) p q p0))
  in
  let d = raw g0 ((a, q) :: b) s in
  reorder ((dual (raw g0 ((a, p) :: b) s)) :: (d :: []))
    (pack (raw_slots g0 ((a, q) :: b) s)
      (pair_slots (map pair (selected g0 s))))

(** val upper_bound :
    equation list -> nat -> formula list -> masking -> marked -> tree **)

let rec upper_bound g0 root0 todo b s =
  match todo with
  | [] -> terminal_bound g0 root0 b s
  | a :: rest ->
    let a0 = mask b a in
    let sites = body_sites g0 a in
    let (out, inn) = unfold_pair a0 in
    let finish = fun p lift births ->
      let b' = (a, p) :: b in
      let k = profile_value (profile_at g0 root0 b' s) O in
      cut_on k (transfer g0 root0 b a p s lift births)
        (upper_bound g0 root0 rest b' s)
    in
    (match a0 with
     | FMu b0 ->
       let entries =
         map (fun i ->
           let sk = one_slot i in
           let b' = (a, a0) :: b in
           let v = profile_value (profile_at g0 root0 b' sk) O in
           (i,
           (trans v (inst b0 a0) a0 (upper_bound g0 root0 rest b' sk) inn)))
           sites
       in
       finish a0 (identity_on a0) (at_proof entries)
     | FNu b0 ->
       let entries =
         map (fun i -> profile_value (profile_at g0 root0 b (one_slot i)) O)
           sites
       in
       let summands = a0 :: entries in
       let p = join_list summands in
       let lift = join_inj summands O in
       let birth =
         at_proof
           (combine sites
             (map (join_inj summands) (seq (S O) (length sites))))
       in
       let b' = (a, p) :: b in
       let fP = inst b0 p in
       let inaug = trans a0 (inst b0 a0) fP out (map_inst b0 a0 p lift) in
       let inputs =
         map (fun i ->
           let entry = one_slot i in
           let k = profile_value (profile_at g0 root0 b' entry) O in
           cut_on k (transfer g0 root0 b a p entry lift birth)
             (upper_bound g0 root0 rest b' entry))
           sites
       in
       let lower = coind_tree b0 p (join_from summands fP (inaug :: inputs))
       in
       cut_on (raw g0 b' s) (finish p lift birth)
         (raw_mono g0 b a p a0 s lower)
     | _ -> bad_tree)

(** val compile_cutfree_raw : equation list -> nat -> tree **)

let compile_cutfree_raw g0 i =
  let g1 = (equation_at g0 i).lhs in
  let start = whole g0 i in
  let profile0 = make_profile g0 [] (Some true) start in
  let p = full_bound g0 profile0 in
  let q = upper_bound g0 i (binder_order g0) [] start in
  let t = cut_on (profile_value profile0 O) p q in
  let without_one = cut_on FOne one t in reorder g1 (unpack g1 without_one)

(** val cut_formulas : equation list -> formula list **)

let cut_formulas g0 =
  nodup formula_dec
    (flat_map (fun e ->
      match e.label with
      | CFin r -> (match r with
                   | RCut (_, a) -> a :: []
                   | _ -> [])
      | CNu -> []) g0)

(** val next_atom : formula -> nat **)

let rec next_atom = function
| FAtom (n, _) -> S n
| FPar (b, c) -> Nat.max (next_atom b) (next_atom c)
| FTensor (b, c) -> Nat.max (next_atom b) (next_atom c)
| FPlus (b, c) -> Nat.max (next_atom b) (next_atom c)
| FWith (b, c) -> Nat.max (next_atom b) (next_atom c)
| FMu b -> next_atom b
| FNu b -> next_atom b
| _ -> O

(** val fresh_generators : equation list -> formula list -> formula list **)

let fresh_generators g0 cuts =
  let fresh0 =
    fold_right Nat.max O
      (map next_atom (app cuts (flat_map (fun e -> e.lhs) g0)))
  in
  app cuts ((FAtom (fresh0, true)) :: [])

(** val tokens : formula list -> formula list **)

let tokens as_ =
  map (fun a -> FTensor (a, (dual a))) as_

(** val resource_body : formula -> formula **)

let resource_body j =
  FPlus (FBot, (FPlus (j, (FPar ((FVar O), (FVar O))))))

(** val resource : formula list -> formula **)

let resource as_ =
  FMu (resource_body (join_list (tokens as_)))

type fragment =
| Hole of nat
| FLeaf of crule * sequent
| FUnary of crule * sequent * fragment
| FBinary of crule * sequent * fragment * fragment

(** val fragment_seq : system -> formula list -> fragment -> formula list **)

let fragment_seq g0 cuts =
  let q = resource cuts in
  (fun d ->
  match d with
  | Hole i -> app (equation_at g0 i).lhs (q :: [])
  | FLeaf (_, g1) -> g1
  | FUnary (_, g1, _) -> g1
  | FBinary (_, g1, _, _) -> g1)

(** val fail : fragment **)

let fail =
  FLeaf ((CFin ROne), [])

(** val exchanges :
    system -> formula list -> nat -> nat -> fragment -> fragment **)

let rec exchanges g0 cuts start distance d =
  match distance with
  | O -> d
  | S j ->
    (match adjacent (add start j) (fragment_seq g0 cuts d) with
     | Some g1 ->
       exchanges g0 cuts start j (FUnary ((CFin (REx (add start j))), g1, d))
     | None -> fail)

(** val order_from :
    system -> formula list -> nat -> sequent -> fragment -> fragment **)

let rec order_from g0 cuts start wanted d =
  match wanted with
  | [] -> d
  | a :: as_ ->
    (match seek a (skipn start (fragment_seq g0 cuts d)) with
     | Some j ->
       order_from g0 cuts (S start) as_ (exchanges g0 cuts start j d)
     | None -> fail)

(** val order : system -> formula list -> sequent -> fragment -> fragment **)

let order g0 cuts g1 d =
  order_from g0 cuts O g1 d

(** val unary : rule -> sequent -> fragment -> fragment **)

let unary r x x0 =
  FUnary ((CFin r), x, x0)

(** val unfold_resource :
    formula list -> formula list -> fragment -> fragment **)

let unfold_resource cuts =
  let q = resource cuts in (fun s d -> unary RMu (q :: s) d)

(** val discard : formula list -> formula list -> fragment -> fragment **)

let discard cuts =
  let ts = tokens cuts in
  let j = join_list ts in
  let q = resource cuts in
  let pair = FPar (q, q) in
  let choices = FPlus (j, pair) in
  let body0 = FPlus (FBot, choices) in
  (fun s d ->
  unfold_resource cuts s
    (unary RPlusL (body0 :: s) (unary RBot (FBot :: s) d)))

(** val split_resource :
    formula list -> formula list -> fragment -> fragment **)

let split_resource cuts =
  let ts = tokens cuts in
  let j = join_list ts in
  let q = resource cuts in
  let pair = FPar (q, q) in
  let choices = FPlus (j, pair) in
  let body0 = FPlus (FBot, choices) in
  (fun s d ->
  unfold_resource cuts s
    (unary RPlusR (body0 :: s)
      (unary RPlusR (choices :: s) (unary RPar (pair :: s) d))))

(** val select_token :
    formula -> formula list -> formula list -> fragment -> fragment **)

let rec select_token a fs s d =
  match fs with
  | [] -> fail
  | f :: fs0 ->
    (match fs0 with
     | [] -> d
     | _ :: _ ->
       if formula_eqb a f
       then unary RPlusL ((FPlus (f, (join_list fs0))) :: s) d
       else unary RPlusR ((FPlus (f, (join_list fs0))) :: s)
              (select_token a fs0 s d))

(** val spend :
    formula list -> formula -> formula list -> fragment -> fragment **)

let spend cuts =
  let ts = tokens cuts in
  let j = join_list ts in
  let q = resource cuts in
  let pair = FPar (q, q) in
  let choices = FPlus (j, pair) in
  let body0 = FPlus (FBot, choices) in
  (fun a s d ->
  unfold_resource cuts s
    (unary RPlusR (body0 :: s)
      (unary RPlusL (choices :: s)
        (select_token (FTensor (a, (dual a))) ts s d))))

(** val expand : system -> formula list -> equation -> fragment **)

let expand g0 cuts =
  let q = resource cuts in
  (fun e ->
  let s = e.lhs in
  let extra = app s (q :: []) in
  let r = e.label in
  (match r with
   | CFin r0 ->
     (match r0 with
      | RAx ->
        (match e.children with
         | [] -> order g0 cuts extra (discard cuts s (FLeaf (r, s)))
         | i :: l ->
           (match l with
            | [] -> FUnary (r, extra, (Hole i))
            | j :: l0 ->
              (match l0 with
               | [] -> FBinary (r, extra, (Hole i), (Hole j))
               | _ :: _ -> fail)))
      | RCut (k, a) ->
        (match e.children with
         | [] -> FLeaf (r, extra)
         | i :: l ->
           (match l with
            | [] -> FUnary (r, extra, (Hole i))
            | j :: l0 ->
              (match l0 with
               | [] ->
                 let l1 = app (firstn k s) (q :: []) in
                 let h = app (skipn k s) (q :: []) in
                 let f = FTensor (a, (dual a)) in
                 let base0 = FBinary ((CFin (RTensor (length l1))),
                   (f :: (app l1 h)), (Hole i), (Hole j))
                 in
                 let opened =
                   spend cuts a (q :: (q :: s))
                     (order g0 cuts (f :: (q :: (q :: s))) base0)
                 in
                 order g0 cuts extra
                   (split_resource cuts s
                     (split_resource cuts (q :: s) opened))
               | _ :: _ -> fail)))
      | RTensor k ->
        (match e.children with
         | [] -> FLeaf (r, extra)
         | i :: l ->
           (match l with
            | [] -> FUnary (r, extra, (Hole i))
            | j :: l0 ->
              (match l0 with
               | [] ->
                 (match s with
                  | [] -> FBinary (r, extra, (Hole i), (Hole j))
                  | f :: g1 ->
                    (match f with
                     | FTensor (a, b) ->
                       let l1 = app (firstn k g1) (q :: []) in
                       let h = app (skipn k g1) (q :: []) in
                       let base0 = FBinary ((CFin (RTensor (length l1))),
                         ((FTensor (a, b)) :: (app l1 h)), (Hole i), (Hole j))
                       in
                       order g0 cuts extra
                         (split_resource cuts s
                           (order g0 cuts (q :: (q :: s)) base0))
                     | _ -> FBinary (r, extra, (Hole i), (Hole j))))
               | _ :: _ -> fail)))
      | ROne ->
        (match e.children with
         | [] -> order g0 cuts extra (discard cuts s (FLeaf (r, s)))
         | i :: l ->
           (match l with
            | [] -> FUnary (r, extra, (Hole i))
            | j :: l0 ->
              (match l0 with
               | [] -> FBinary (r, extra, (Hole i), (Hole j))
               | _ :: _ -> fail)))
      | _ ->
        (match e.children with
         | [] -> FLeaf (r, extra)
         | i :: l ->
           (match l with
            | [] -> FUnary (r, extra, (Hole i))
            | j :: l0 ->
              (match l0 with
               | [] -> FBinary (r, extra, (Hole i), (Hole j))
               | _ :: _ -> fail))))
   | CNu ->
     (match e.children with
      | [] -> FLeaf (r, extra)
      | i :: l ->
        (match l with
         | [] -> FUnary (r, extra, (Hole i))
         | j :: l0 ->
           (match l0 with
            | [] -> FBinary (r, extra, (Hole i), (Hole j))
            | _ :: _ -> fail)))))

(** val stitch :
    fragment -> nat option -> nat -> (nat * equation table0) * nat **)

let rec stitch d reserved next =
  match d with
  | Hole i -> ((i, []), next)
  | _ ->
    (match reserved with
     | Some j ->
       (match d with
        | Hole i -> ((i, []), next)
        | FLeaf (r, g0) ->
          ((j, ((j, { lhs = g0; label = r; children = [] }) :: [])), next)
        | FUnary (r, g0, p) ->
          let (p0, k) = stitch p None next in
          let (i, ps) = p0 in
          ((j, ((j, { lhs = g0; label = r; children = (i :: []) }) :: ps)), k)
        | FBinary (r, g0, p, q) ->
          let (p0, k) = stitch p None next in
          let (i, ps) = p0 in
          let (p1, l) = stitch q None k in
          let (j0, qs) = p1 in
          ((j, ((j, { lhs = g0; label = r; children =
          (i :: (j0 :: [])) }) :: (app ps qs))), l))
     | None ->
       let after = S next in
       (match d with
        | Hole i -> ((i, []), next)
        | FLeaf (r, g0) ->
          ((next, ((next, { lhs = g0; label = r; children = [] }) :: [])),
            after)
        | FUnary (r, g0, p) ->
          let (p0, k) = stitch p None after in
          let (i, ps) = p0 in
          ((next, ((next, { lhs = g0; label = r; children =
          (i :: []) }) :: ps)), k)
        | FBinary (r, g0, p, q) ->
          let (p0, k) = stitch p None after in
          let (i, ps) = p0 in
          let (p1, l) = stitch q None k in
          let (j, qs) = p1 in
          ((next, ((next, { lhs = g0; label = r; children =
          (i :: (j :: [])) }) :: (app ps qs))), l)))

(** val stitch_all :
    fragment list -> nat -> nat -> (nat * equation) list * nat **)

let rec stitch_all ds i next =
  match ds with
  | [] -> ([], next)
  | d :: rest ->
    let (p, k) = stitch d (Some i) next in
    let (_, es) = p in
    let (rs, l) = stitch_all rest (S i) k in ((app es rs), l)

(** val cut_resource_system : system -> formula list -> equation list **)

let cut_resource_system g0 cuts =
  let (all, n) = stitch_all (map (expand g0 cuts) g0) O (length g0) in
  map (get { lhs = []; label = (CFin ROne); children = [] } all) (seq O n)

(** val token_duals : formula list -> tree **)

let rec token_duals = function
| [] -> Leaf (RTop, (FTop :: []))
| a :: rest ->
  let p = intro_par (dual a) a (identity_on a) in
  (match rest with
   | [] -> p
   | _ :: _ ->
     intro_with (dual (FTensor (a, (dual a))))
       (dual (join_list (tokens rest))) p (token_duals rest))

(** val discharge : formula list -> tree **)

let discharge cuts =
  let one0 = Leaf (ROne, (FOne :: [])) in
  let j = join_list (tokens cuts) in
  let dup = intro_tensor FOne FOne one0 one0 in
  let kept =
    intro_with FOne (FWith ((dual j), (FTensor (FOne, FOne)))) one0
      (intro_with (dual j) (FTensor (FOne, FOne)) (token_duals cuts) dup)
  in
  cut_on FOne one0 (coind_tree (dual (resource_body j)) FOne (intro_bot kept))

type polynomial =
| Hole0
| Unit
| Truth
| Times of polynomial * polynomial
| Meet of polynomial * polynomial
| Sum of polynomial * polynomial

(** val fill : polynomial -> formula -> formula **)

let rec fill p x =
  match p with
  | Hole0 -> x
  | Unit -> FOne
  | Truth -> FTop
  | Times (a, b) -> FTensor ((fill a x), (fill b x))
  | Meet (a, b) -> FWith ((fill a x), (fill b x))
  | Sum (a, b) -> FPlus ((fill a x), (fill b x))

(** val binder0 : polynomial -> formula **)

let binder0 p =
  FNu (fill p (FVar O))

(** val lift2 :
    ('a1 -> 'a2 -> 'a3) -> 'a1 option -> 'a2 option -> 'a3 option **)

let lift2 f x y =
  match x with
  | Some a -> (match y with
               | Some b -> Some (f a b)
               | None -> None)
  | None -> None

(** val recognize : formula -> polynomial option **)

let rec recognize = function
| FTop -> Some Truth
| FOne -> Some Unit
| FVar i -> (match i with
             | O -> Some Hole0
             | S _ -> None)
| FTensor (a, b0) ->
  lift2 (fun x x0 -> Times (x, x0)) (recognize a) (recognize b0)
| FPlus (a, b0) ->
  lift2 (fun x x0 -> Sum (x, x0)) (recognize a) (recognize b0)
| FWith (a, b0) ->
  lift2 (fun x x0 -> Meet (x, x0)) (recognize a) (recognize b0)
| _ -> None

(** val body_proof : polynomial -> tree **)

let rec body_proof p = match p with
| Truth -> Leaf (RTop, (FTop :: []))
| Times (a, b) ->
  Binary ((RTensor O), ((fill p FOne) :: []), (body_proof a), (body_proof b))
| Meet (a, b) ->
  Binary (RWith, ((fill p FOne) :: []), (body_proof a), (body_proof b))
| Sum (a, _) -> Unary (RPlusL, ((fill p FOne) :: []), (body_proof a))
| _ -> Leaf (ROne, (FOne :: []))

(** val convert : polynomial -> tree **)

let convert p =
  let a = fill p FOne in
  Binary ((RCoind FOne), ((binder0 p) :: []), (Leaf (ROne, (FOne :: []))),
  (Unary (RBot, (FBot :: (a :: [])), (body_proof p))))

(** val polynomial_nu : sequent -> tree option **)

let polynomial_nu = function
| [] -> None
| f :: l ->
  (match f with
   | FNu b ->
     (match l with
      | [] -> option_map convert (recognize b)
      | _ :: _ -> None)
   | _ -> None)

(** val finite_contextb :
    (sequent -> bool) -> nat -> system -> nat -> bool **)

let rec finite_contextb stop d g0 i =
  match d with
  | O -> false
  | S k ->
    (match nth_error g0 i with
     | Some e ->
       (||) (stop e.lhs) (forallb (finite_contextb stop k g0) e.children)
     | None -> false)

(** val polynomial_boundary : sequent -> bool **)

let polynomial_boundary = function
| [] -> false
| f :: l ->
  (match f with
   | FNu b ->
     (match l with
      | [] -> (match recognize b with
               | Some _ -> true
               | None -> false)
      | _ :: _ -> false)
   | _ -> false)

(** val fold_graph : nat -> system -> nat -> tree option **)

let rec fold_graph d g0 i =
  match d with
  | O -> None
  | S k ->
    (match nth_error g0 i with
     | Some e ->
       (match polynomial_nu e.lhs with
        | Some p -> Some p
        | None ->
          (match e.label with
           | CFin r ->
             replay_finite (fun j _ -> fold_graph k g0 j) r e.lhs e.children
           | CNu ->
             (match e.lhs with
              | [] -> None
              | f :: g1 ->
                (match f with
                 | FNu b ->
                   (match e.children with
                    | [] -> None
                    | j :: l ->
                      (match l with
                       | [] ->
                         (match fold_graph k g0 j with
                          | Some t -> try_nu_fold b g1 t
                          | None -> None)
                       | _ :: _ -> None))
                 | _ -> None))))
     | None -> None)

(** val finite_fold : equation list -> nat -> tree option **)

let finite_fold g0 i =
  let d = S (length g0) in
  if finite_contextb polynomial_boundary d g0 i
  then fold_graph d g0 i
  else None

(** val endsequent : equation list -> nat -> sequent **)

let endsequent g0 i =
  (equation_at g0 i).lhs

(** val manuscript_candidate : equation list -> nat -> tree option **)

let manuscript_candidate g0 i =
  match cut_formulas g0 with
  | [] -> Some (compile_cutfree_raw g0 i)
  | f :: l ->
    let generators = fresh_generators g0 (f :: l) in
    let expanded = cut_resource_system g0 generators in
    if local_check expanded i
    then Some
           (reorder (endsequent g0 i)
             (cut_on (resource generators) (compile_cutfree_raw expanded i)
               (discharge generators)))
    else None

(** val checked_tree : sequent -> tree -> tree option **)

let checked_tree =
  checked_at

(** val manuscript_convert : equation list -> nat -> tree option **)

let manuscript_convert g0 i =
  match manuscript_candidate g0 i with
  | Some p -> checked_tree (endsequent g0 i) p
  | None -> None

(** val compile_accepted : equation list -> nat -> tree option **)

let compile_accepted g0 i =
  let g1 = endsequent g0 i in
  (match finite_fold g0 i with
   | Some p -> checked_tree g1 p
   | None ->
     (match direct (S (length g0)) g0 i with
      | Some p -> checked_tree g1 p
      | None -> manuscript_convert g0 i))

(** val directed_convert : system -> nat -> tree option **)

let directed_convert g0 i =
  if progressingb g0 i then compile_accepted g0 i else None

(** val mixed_return : system **)

let mixed_return =
  let a = FNu (FMu (FVar (S O))) in
  { lhs = (a :: []); label = CNu; children = ((S O) :: []) } :: ({ lhs = ((FMu
  a) :: []); label = (CFin RMu); children = (O :: []) } :: [])

(** val exchange_return : system **)

let exchange_return =
  let a = FNu (FVar O) in
  { lhs = (a :: (a :: [])); label = CNu; children = ((S
  O) :: []) } :: ({ lhs = (a :: (a :: [])); label = (CFin (REx O)); children =
  (O :: []) } :: [])

(** val cut_cycle : system **)

let cut_cycle =
  let a = FNu (FVar O) in
  { lhs = (a :: []); label = CNu; children = ((S O) :: []) } :: ({ lhs =
  (a :: []); label = (CFin (RCut (O, FOne))); children = ((S (S O)) :: ((S (S
  (S O))) :: [])) } :: ({ lhs = (FOne :: []); label = (CFin ROne); children =
  [] } :: ({ lhs = (FBot :: (a :: [])); label = (CFin RBot); children =
  (O :: []) } :: [])))

(** val cut_to_cycle : system **)

let cut_to_cycle =
  let a = FNu (FVar O) in
  { lhs = (a :: []); label = (CFin (RCut (O, a))); children = ((S O) :: ((S (S
  O)) :: [])) } :: ({ lhs = (a :: []); label = CNu; children = ((S
  O) :: []) } :: ({ lhs = ((dual a) :: (a :: [])); label = (CFin RAx);
  children = [] } :: []))
