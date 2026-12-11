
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

  (** val even : nat -> bool **)

  let rec even = function
  | O -> true
  | S n0 -> (match n0 with
             | O -> false
             | S n' -> even n')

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
 end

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

let eliminate_unfold rows0 i s body0 result0 env =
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
  in f rows0 i s body0 result0 env __ __ __

(** val close_greatest_outer :
    formula -> equation_list -> (nat -> formula) -> formula ->
    ProofTerms.coq_Ent -> ProofTerms.coq_Ent **)

let close_greatest_outer a rows0 env c u =
  ProofTerms.ent_coind
    (subst_env (S O) env (plug O (rev (eliminate rows0)) a)) c u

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

let inner _ f a row =
  snd (Obj.magic f (a, row))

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
    let heads = fun t ->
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
        (fst (Obj.magic a)) (fst (Obj.magic b)) s s0 heads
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
             (fun row -> snd (Obj.magic f (t, row))) n c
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

let copy_least chainB copy copy_mono f g0 g_mono expand contract meet lower infer_meet a d f0 d0 =
  ((let m =
      infer_meet (f (meet d)) d
        (chainB (copy (f (meet d))) (g0 (copy (meet d))) d (expand (meet d))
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

let copy_greatest chainB copy copy_mono f g0 g_mono expand contract join upper infer_join a d f0 d0 =
  ((let s = Obj.magic d0 in
    Obj.magic s.scalar_bound (copy a)
      (chainB (copy a) (copy (f a)) (g0 (copy a))
        (copy_mono a (f a) f0.unfold_up) (expand a))),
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

  (** val gather :
      ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list -> 'a1
      list -> 'a1 list **)

  let rec gather eqd seeds next k q =
    let add0 = fresh eqd k q in
    (match add0 with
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
         then let down = downstream es xs e.target in
              let exit_state = alg.exact_pin p down in
              from_exact a alg p down e.target
                (build a alg n0 exit_state e.target (fun f _ _ _ ->
                  to_exact a alg p down f.target (edges f __ __ __)))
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
    let evidence =
      freeze_exact g same chain signs swap_rows result result (S O)
        swap_hierarchy same_hierarchy swap_monotone solve_inner_pins
    in
    ProofTerms.emit
      ((dual (ff (fst (Obj.magic result)))) :: ((ff (fst (Obj.magic result))) :: []))
      (fst (fst (Obj.magic evidence)))
 end
