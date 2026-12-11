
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

type ('a, 'b) arrow = 'a -> 'b

type ('a, 'r) reflexive = 'a -> 'r

(** val flip_Reflexive : ('a1, 'a2) reflexive -> ('a1, 'a2) reflexive **)

let flip_Reflexive h =
  h

(** val arrow_Reflexive_obligation_1 : ('a1, 'a1) arrow **)

let arrow_Reflexive_obligation_1 x =
  x

(** val arrow_Reflexive : (__, __) arrow **)

let arrow_Reflexive =
  arrow_Reflexive_obligation_1

type ('a, 'r) proper = 'r

type ('a, 'r) properProxy = 'r

type ('a, 'b, 'r, 'x) respectful = 'a -> 'a -> 'r -> 'x

(** val reflexive_eq_dom_reflexive :
    ('a1, 'a2) reflexive -> ('a3 -> 'a1) -> 'a3 -> 'a3 -> 'a2 **)

let reflexive_eq_dom_reflexive h x _ y =
  h (x y)

(** val reflexive_partial_app_morphism :
    ('a1 -> 'a2) -> ('a1 -> 'a2, ('a1, 'a2, 'a3, 'a4) respectful) proper ->
    'a1 -> ('a1, 'a3) properProxy -> ('a2, 'a4) proper **)

let reflexive_partial_app_morphism _ h x h0 =
  h x x h0

(** val reflexive_proper :
    ('a1, 'a2) reflexive -> 'a1 -> ('a1, 'a2) proper **)

let reflexive_proper h =
  h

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

(** val concat : 'a1 list list -> 'a1 list **)

let rec concat = function
| [] -> []
| x :: l0 -> app x (concat l0)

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

let closed_seq g =
  forallb (scoped O) g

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

let inst body t =
  subst_closed O t body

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
  | FMu body ->
    (match x with
     | FMu body0 -> formula_dec body body0
     | _ -> false)
  | FNu body ->
    (match x with
     | FNu body0 -> formula_dec body body0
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

let sequent_eqb g h =
  if sequent_dec g h then true else false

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

let rec adjacent i g =
  match i with
  | O ->
    (match g with
     | [] -> None
     | a :: l ->
       (match l with
        | [] -> None
        | b :: delta -> Some (b :: (a :: delta))))
  | S j ->
    (match g with
     | [] -> None
     | a :: delta -> option_map (fun x -> a :: x) (adjacent j delta))

(** val premises : rule -> sequent -> sequent list option **)

let premises r g =
  match r with
  | RAx ->
    (match g with
     | [] -> None
     | a :: l ->
       (match l with
        | [] -> None
        | b :: l0 ->
          (match l0 with
           | [] -> if formula_eqb (dual a) b then Some [] else None
           | _ :: _ -> None)))
  | RCut (k, a) ->
    if (&&) (Nat.leb k (length g)) (scoped O a)
    then Some ((a :: (firstn k g)) :: (((dual a) :: (skipn k g)) :: []))
    else None
  | REx i -> option_map (fun h -> h :: []) (adjacent i g)
  | RPar ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FPar (a, b) -> Some ((a :: (b :: s)) :: [])
        | _ -> None))
  | RTensor k ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FTensor (a, b) ->
          if Nat.leb k (length s)
          then Some ((a :: (firstn k s)) :: ((b :: (skipn k s)) :: []))
          else None
        | _ -> None))
  | RPlusL ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FPlus (a, _) -> Some ((a :: s) :: [])
        | _ -> None))
  | RPlusR ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FPlus (_, b) -> Some ((b :: s) :: [])
        | _ -> None))
  | RWith ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FWith (a, b) -> Some ((a :: s) :: ((b :: s) :: []))
        | _ -> None))
  | ROne ->
    (match g with
     | [] -> None
     | f :: l ->
       (match f with
        | FOne -> (match l with
                   | [] -> Some []
                   | _ :: _ -> None)
        | _ -> None))
  | RBot ->
    (match g with
     | [] -> None
     | f :: s -> (match f with
                  | FBot -> Some (s :: [])
                  | _ -> None))
  | RTop ->
    (match g with
     | [] -> None
     | f :: _ -> (match f with
                  | FTop -> Some []
                  | _ -> None))
  | RMu ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FMu b -> Some (((inst b (FMu b)) :: s) :: [])
        | _ -> None))
  | RCoind c ->
    (match g with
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
| Leaf (_, g) -> g
| Unary (_, g, _) -> g
| Binary (_, g, _, _) -> g

(** val check_local : rule -> sequent -> sequent list -> bool **)

let check_local r g ps =
  (&&) (closed_seq g)
    (match premises r g with
     | Some qs -> premises_eqb qs ps
     | None -> false)

(** val check : tree -> bool **)

let rec check = function
| Leaf (r, g) -> check_local r g []
| Unary (r, g, t) -> (&&) (check_local r g ((root t) :: [])) (check t)
| Binary (r, g, t, u) ->
  (&&) (check_local r g ((root t) :: ((root u) :: [])))
    ((&&) (check t) (check u))

type crule =
| CFin of rule
| CNu

type equation = { lhs : sequent; label : crule; children : nat list }

type system = equation list

(** val cyclic_premises : crule -> sequent -> sequent list option **)

let cyclic_premises r g =
  match r with
  | CFin k -> (match k with
               | RCoind _ -> None
               | _ -> premises k g)
  | CNu ->
    (match g with
     | [] -> None
     | f :: s ->
       (match f with
        | FNu b -> Some (((inst b (FNu b)) :: s) :: [])
        | _ -> None))

(** val references_match : system -> nat list -> sequent list -> bool **)

let rec references_match g ids ps =
  match ids with
  | [] -> (match ps with
           | [] -> true
           | _ :: _ -> false)
  | i :: is ->
    (match ps with
     | [] -> false
     | p :: qs ->
       (match nth_error g i with
        | Some e -> (&&) (sequent_eqb e.lhs p) (references_match g is qs)
        | None -> false))

(** val equation_check : system -> equation -> bool **)

let equation_check g e =
  (&&) (closed_seq e.lhs)
    (match cyclic_premises e.label e.lhs with
     | Some ps -> references_match g e.children ps
     | None -> false)

(** val local_check : system -> nat -> bool **)

let local_check g i =
  (&&) (Nat.ltb i (length g)) (forallb (equation_check g) g)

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

let rec context_identity g = match g with
| [] -> Leaf (ROne, (FOne :: []))
| a :: ds ->
  (match ds with
   | [] -> Leaf (RAx, ((dual a) :: (a :: [])))
   | _ :: _ ->
     Binary ((RTensor (S O)), ((context_coinvariant g) :: g), (Leaf (RAx,
       ((dual a) :: (a :: [])))), (context_identity ds)))

(** val restore_slot : nat -> sequent -> tree -> tree option **)

let rec restore_slot k g p =
  match k with
  | O -> if sequent_eqb (root p) g then Some p else None
  | S j ->
    (match adjacent j g with
     | Some h ->
       option_map (fun x -> Unary ((REx j), g, x)) (restore_slot j h p)
     | None -> None)

(** val pack_context : sequent -> sequent -> tree -> tree option **)

let rec pack_context g suffix p =
  match g with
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

let pack_obligation g b p =
  match restore_slot (length g) (app g (b :: [])) p with
  | Some q -> pack_context g (b :: []) q
  | None -> None

(** val checked_at : sequent -> tree -> tree option **)

let checked_at g p =
  if (&&) (sequent_eqb (root p) g) (check p) then Some p else None

(** val replay_finite :
    (nat -> sequent -> tree option) -> rule -> sequent -> nat list -> tree
    option **)

let replay_finite rec0 r g ids =
  match premises r g with
  | Some l ->
    (match l with
     | [] -> (match ids with
              | [] -> Some (Leaf (r, g))
              | _ :: _ -> None)
     | h :: l0 ->
       (match l0 with
        | [] ->
          (match ids with
           | [] -> None
           | i :: l1 ->
             (match l1 with
              | [] -> option_map (fun x -> Unary (r, g, x)) (rec0 i h)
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
                         option_map (fun x -> Binary (r, g, p, x)) (rec0 j k)
                       | None -> None)
                    | _ :: _ -> None)))
           | _ :: _ -> None)))
  | None -> None

(** val replay :
    (sequent -> tree option) -> nat -> system -> nat -> sequent -> tree option **)

let rec replay solve0 fuel g i g0 =
  match fuel with
  | O -> solve0 g0
  | S n ->
    (match nth_error g i with
     | Some e ->
       let recur = replay solve0 n g in
       let attempt =
         match e.label with
         | CFin r ->
           (match r with
            | RCoind _ -> None
            | _ -> replay_finite recur r g0 e.children)
         | CNu ->
           (match e.children with
            | [] -> None
            | k :: l ->
              (match l with
               | [] ->
                 (match g0 with
                  | [] -> None
                  | f :: ds ->
                    (match f with
                     | FNu b ->
                       let c = context_coinvariant ds in
                       let t = inst b c in
                       (match recur k (t :: ds) with
                        | Some d ->
                          option_map (fun x -> Binary ((RCoind c), g0,
                            (context_identity ds), x))
                            (pack_obligation ds t d)
                        | None -> None)
                     | _ -> None))
               | _ :: _ -> None))
       in
       (match attempt with
        | Some p -> Some p
        | None ->
          (match g0 with
           | [] -> solve0 []
           | a :: ds ->
             if formula_eqb a (context_coinvariant ds)
             then Some (context_identity ds)
             else solve0 g0))
     | None -> None)

(** val direct_with :
    (sequent -> tree option) -> nat -> system -> nat -> tree option **)

let direct_with solve0 fuel g i =
  match nth_error g i with
  | Some e ->
    if local_check g i
    then (match replay solve0 fuel g i e.lhs with
          | Some p -> checked_at e.lhs p
          | None -> None)
    else None
  | None -> None

(** val direct : nat -> system -> nat -> tree option **)

let direct =
  direct_with (fun _ -> None)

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

(** val subsets : 'a1 list -> 'a1 list list **)

let rec subsets = function
| [] -> [] :: []
| x :: tl -> let todo = subsets tl in app todo (map (fun x0 -> x :: x0) todo)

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

(** val extend : cell list -> segment -> pedge -> segment **)

let extend cols s e =
  { first = s.first; last = e.ptarget; table =
    (filter (comp s.table (base cols e).table) cols) }

(** val summaries : pedge list -> segment list **)

let summaries es =
  let cols = all_cells es in
  let seeds = map (base cols) es in
  let next = fun s ->
    map (extend cols s) (filter (fun e -> Nat.eqb s.last e.psource) es)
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

let progressb vertices edges root0 =
  (&&)
    ((&&) (Nat.ltb root0 vertices)
      (forallb (endpoints_bounded vertices) edges))
    (let paths = summaries edges in
     forallb (fun s ->
       if (&&) (Nat.eqb s.first s.last) (at_node paths root0 s.first)
       then good_period s.table
       else true) paths)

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

let node_edges g src e =
  flat_map (fun k ->
    match nth_error e.children k with
    | Some dst ->
      (match nth_error g dst with
       | Some child ->
         { psource = src; ptarget = dst; plinks =
           (port_links e k (length child.lhs)) } :: []
       | None -> [])
    | None -> []) (seq O (length e.children))

(** val graph_edges : system -> pedge list **)

let graph_edges g =
  flat_map (fun src ->
    match nth_error g src with
    | Some e -> node_edges g src e
    | None -> []) (seq O (length g))

(** val progressingb : system -> nat -> bool **)

let progressingb g i =
  (&&) (local_check g i) (progressb (length g) (graph_edges g) i)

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
  | Coq_dLeaf (r, g) -> Leaf (r, g)
  | Coq_dUnary (r, g, s, e) -> Unary (r, g, (emit s e))
  | Coq_dBinary (r, g, s, t, e, f) -> Binary (r, g, (emit s e), (emit t f))

  (** val load_tree : tree -> derives **)

  let rec load_tree = function
  | Leaf (r, g) -> Coq_dLeaf (r, g)
  | Unary (r, g, p0) -> Coq_dUnary (r, g, (root p0), (load_tree p0))
  | Binary (r, g, p0, q) ->
    Coq_dBinary (r, g, (root p0), (root q), (load_tree p0), (load_tree q))

  type coq_Ent = derives

  (** val local_exchange :
      formula list -> formula -> formula -> formula list -> derives -> derives **)

  let local_exchange x a b y h =
    Coq_dUnary ((REx (length x)), (app x (a :: (b :: y))),
      (app x (b :: (a :: y))), h)

  (** val flip_head :
      formula -> formula -> formula list -> derives -> derives **)

  let flip_head a b g =
    local_exchange [] a b g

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
    | FMu body ->
      let b = subst_env (S O) s body in
      let c = subst_env (S O) t body in
      ent_ind b (FMu c)
        (ent_trans (inst b (FMu c)) (inst c (FMu c)) (FMu c)
          (positive_env body (consenv (FMu c) s) (consenv (FMu c) t)
            (fun i0 ->
            match i0 with
            | O -> ent_id (consenv (FMu c) t O)
            | S n -> h n))
          (mu_pref c))
    | FNu body ->
      let b = subst_env (S O) s body in
      let c = subst_env (S O) t body in
      ent_coind c (FNu b)
        (ent_trans (FNu b) (inst b (FNu b)) (inst c (FNu b)) (nu_post b)
          (positive_env body (consenv (FNu b) s) (consenv (FNu b) t)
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

  let fold_terms b g h =
    let a = inst b (FNu b) in
    Coq_dBinary ((RCut ((length ((FNu b) :: [])), (dual a))), ((FNu b) :: g),
    ((dual a) :: ((FNu b) :: [])), (a :: g), (nu_pref b), h)
 end

(** val try_nu_fold : formula -> sequent -> tree -> tree option **)

let try_nu_fold b g p =
  let s = bool_dec (closed_seq ((FNu b) :: g)) true in
  if s
  then let s0 = bool_dec (check p) true in
       if s0
       then let s1 = sequent_dec (root p) ((inst b (FNu b)) :: g) in
            if s1
            then Some
                   (ProofTerms.emit ((FNu b) :: g)
                     (ProofTerms.fold_terms b g (ProofTerms.load_tree p)))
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

(** val binder : bool -> formula -> formula **)

let binder greatest b =
  if greatest then FNu b else FMu b

(** val eval : (nat -> formula) -> formula -> formula **)

let eval env =
  subst_env O env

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

let rec erase_all xs g =
  match xs with
  | [] -> g
  | x :: rest -> erase_all rest (erase x g)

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

let reorder g p =
  if sequent_eqb g (root p)
  then p
  else let q = reorder_from O g p in
       if sequent_eqb g (root q) then q else bad_tree

(** val intro_bot : tree -> tree **)

let intro_bot p =
  Unary (RBot, (FBot :: (root p)), p)

(** val intro_par : formula -> formula -> tree -> tree **)

let intro_par a b p =
  let g = erase_all (a :: (b :: [])) (root p) in
  Unary (RPar, ((FPar (a, b)) :: g), (reorder (a :: (b :: g)) p))

(** val intro_tensor : formula -> formula -> tree -> tree -> tree **)

let intro_tensor a b p q =
  let g = erase a (root p) in
  let h = erase b (root q) in
  Binary ((RTensor (length g)), ((FTensor (a, b)) :: (app g h)),
  (reorder (a :: g) p), (reorder (b :: h) q))

(** val intro_with : formula -> formula -> tree -> tree -> tree **)

let intro_with a b p q =
  let g = erase a (root p) in
  Binary (RWith, ((FWith (a, b)) :: g), (reorder (a :: g) p),
  (reorder (b :: g) q))

(** val intro_plus : bool -> formula -> formula -> tree -> tree **)

let intro_plus left a b p =
  let principal = if left then a else b in
  let g = erase principal (root p) in
  Unary ((if left then RPlusL else RPlusR), ((FPlus (a, b)) :: g),
  (reorder (principal :: g) p))

(** val cut_on : formula -> tree -> tree -> tree **)

let cut_on a p q =
  let g = erase a (root p) in
  let h = erase (dual a) (root q) in
  Binary ((RCut ((length g), a)), (app g h), (reorder (a :: g) p),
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

let coind_tree body c p =
  reorder ((dual c) :: ((FNu body) :: [])) (Binary ((RCoind c), ((FNu
    body) :: ((dual c) :: [])), (Leaf (RAx, (c :: ((dual c) :: [])))),
    (reorder ((dual c) :: ((inst body c) :: [])) p)))

(** val ind_tree : formula -> formula -> tree -> tree **)

let ind_tree body c p =
  let b = dual body in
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
        | FMu g ->
          let gs = subst_env (S O) s g in
          let gt = subst_env (S O) t g in
          let c = FMu gt in
          let w =
            map_ent g (consenv c s) (consenv c t) (fun i ->
              match i with
              | O -> identity_on c
              | S j -> hyp j)
          in
          ind_tree gs c (trans (inst gs c) (inst gt c) c w (mu_in_tree gt))
        | FNu g ->
          let gs = subst_env (S O) s g in
          let gt = subst_env (S O) t g in
          let c = FNu gs in
          let w =
            map_ent g (consenv c s) (consenv c t) (fun i ->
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
  | FMu g -> ind_tree g cand p
  | FNu g -> coind_tree g cand p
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

(** val eval_expr : expr -> formula table0 -> formula **)

let eval_expr a env =
  eval (at_value env) (encode [] a)

(** val expr_map :
    expr -> formula table0 -> formula table0 -> (nat -> tree) -> tree **)

let expr_map a s t w =
  map_ent (encode [] a) (at_value s) (at_value t) w

type row = { name : nat; rank : nat; rhs : expr }

(** val even_rank : row -> bool **)

let even_rank r =
  Nat.even r.rank

(** val insert_row : row -> row list -> row list **)

let rec insert_row r rows = match rows with
| [] -> r :: []
| h :: rest ->
  if Nat.leb r.rank h.rank then r :: rows else h :: (insert_row r rest)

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

let outer_body r rows params inner =
  plug O (rev inner)
    (encode (app (rev (map (fun r0 -> r0.name) (r :: rows))) params) r.rhs)

(** val solve_open_context : row list -> nat list -> formula list **)

let rec solve_open_context rows params =
  match rows with
  | [] -> []
  | r :: rest ->
    let inner = solve_open_context rest (r.name :: params) in
    let a = scalar (even_rank r) (outer_body r rest params inner) in
    a :: (map (plug O (a :: [])) inner)

(** val solve_open : row list -> formula list **)

let solve_open rows =
  solve_open_context rows []

(** val open_table : row list -> (nat * formula) list **)

let open_table rows =
  combine (map (fun r -> r.name) rows) (solve_open rows)

(** val solve : row list -> formula table0 -> formula table0 **)

let solve rows env =
  map (fun pat -> let (k, b) = pat in (k, (eval (at_value env) b)))
    (open_table rows)

(** val valuation : row list -> formula table0 -> (nat * formula) list **)

let valuation rows env =
  app (solve rows env) env

(** val heads : row list -> formula table0 -> row -> formula **)

let heads rows env r =
  eval_expr r.rhs (valuation rows env)

(** val value : row list -> formula table0 -> nat -> formula **)

let value rows env k =
  at_value (valuation rows env) k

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

let inferred r rows env =
  let a = value rows env r.name in
  let b = heads rows env r in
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

let map_values rows s t p =
  map (fun pat ->
    let (i, f) = pat in (i, (map_ent f (at_value s) (at_value t) p)))
    (open_table rows)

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

let rec block_bound greatest block inner env candidate prem =
  match block with
  | [] -> []
  | r :: rs ->
    let x = r.name in
    let c = at_value candidate x in
    let y = (x, c) :: env in
    let tail = app rs inner in
    let source0 = app candidate (valuation inner (app candidate env)) in
    let midway = valuation tail y in
    let inner_e = block_bound greatest rs inner y candidate prem in
    let m =
      if greatest
      then map_values inner source0 midway (evidence source0 midway inner_e)
      else map_values inner midway source0 (evidence midway source0 inner_e)
    in
    let u = eval_expr r.rhs source0 in
    let v = eval_expr r.rhs midway in
    let p =
      if greatest
      then trans c u v (at_proof prem x)
             (expr_map r.rhs source0 midway
               (evidence source0 midway (app inner_e m)))
      else trans v u c
             (expr_map r.rhs midway source0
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

(** val lookup_row : row list -> nat -> row **)

let lookup_row rows i =
  match find (fun r -> Nat.eqb r.name i) rows with
  | Some r -> r
  | None -> { name = i; rank = O; rhs = (Constant FZero) }

(** val fibre : row list -> (nat -> nat) -> nat -> row list **)

let fibre rs pi k =
  filter (fun r -> Nat.eqb (pi r.name) k) rs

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

let equation_at g i =
  nth i g { lhs = []; label = (CFin RTop); children = [] }

(** val follow_port : equation list -> letter -> nat **)

let follow_port g l =
  nth l.letter_port (equation_at g l.letter_node).children O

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

let unblocked_links g keys0 l =
  let e = equation_at g l.letter_node in
  let ls =
    port_links e l.letter_port (length (equation_at g (follow_port g l)).lhs)
  in
  if blocked keys0 e
  then filter (fun pat ->
         let (y, _) = pat in let (i, _) = y in negb (Nat.eqb i O)) ls
  else ls

(** val max_width : equation list -> nat **)

let max_width g =
  fold_right Nat.max O (map (fun e -> length e.lhs) g)

(** val cutoffs : equation list -> nat list **)

let cutoffs g =
  uniq_nat
    (flat_map (fun e ->
      match unfolded e with
      | Some f ->
        (match f with
         | FNu b -> (formula_size (FNu b)) :: []
         | _ -> [])
      | None -> []) g)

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

let trace_buchi g keys0 slots0 =
  let sizes = cutoffs g in
  let choices = seq O (length sizes) in
  let width = S (mul (S (S O)) (length sizes)) in
  { state_count = (mul (max_width g) width); starts =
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
    else []) (unblocked_links g keys0 l)) }

(** val cut_formulas : equation list -> formula list **)

let cut_formulas g =
  nodup formula_dec
    (flat_map (fun e ->
      match e.label with
      | CFin r -> (match r with
                   | RCut (_, a) -> a :: []
                   | _ -> [])
      | CNu -> []) g)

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

let fresh_generators g cuts =
  let fresh0 =
    fold_right Nat.max O
      (map next_atom (app cuts (flat_map (fun e -> e.lhs) g)))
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

let fragment_seq g cuts =
  let q = resource cuts in
  (fun d ->
  match d with
  | Hole i -> app (equation_at g i).lhs (q :: [])
  | FLeaf (_, g0) -> g0
  | FUnary (_, g0, _) -> g0
  | FBinary (_, g0, _, _) -> g0)

(** val fail : fragment **)

let fail =
  FLeaf ((CFin ROne), [])

(** val exchanges :
    system -> formula list -> nat -> nat -> fragment -> fragment **)

let rec exchanges g cuts start distance d =
  match distance with
  | O -> d
  | S j ->
    (match adjacent (add start j) (fragment_seq g cuts d) with
     | Some g0 ->
       exchanges g cuts start j (FUnary ((CFin (REx (add start j))), g0, d))
     | None -> fail)

(** val order_from :
    system -> formula list -> nat -> sequent -> fragment -> fragment **)

let rec order_from g cuts start wanted d =
  match wanted with
  | [] -> d
  | a :: as_ ->
    (match seek a (skipn start (fragment_seq g cuts d)) with
     | Some j -> order_from g cuts (S start) as_ (exchanges g cuts start j d)
     | None -> fail)

(** val order : system -> formula list -> sequent -> fragment -> fragment **)

let order g cuts g0 d =
  order_from g cuts O g0 d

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
  let body = FPlus (FBot, choices) in
  (fun s d ->
  unfold_resource cuts s (unary RPlusL (body :: s) (unary RBot (FBot :: s) d)))

(** val split_resource :
    formula list -> formula list -> fragment -> fragment **)

let split_resource cuts =
  let ts = tokens cuts in
  let j = join_list ts in
  let q = resource cuts in
  let pair = FPar (q, q) in
  let choices = FPlus (j, pair) in
  let body = FPlus (FBot, choices) in
  (fun s d ->
  unfold_resource cuts s
    (unary RPlusR (body :: s)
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
  let body = FPlus (FBot, choices) in
  (fun a s d ->
  unfold_resource cuts s
    (unary RPlusR (body :: s)
      (unary RPlusL (choices :: s)
        (select_token (FTensor (a, (dual a))) ts s d))))

(** val expand : system -> formula list -> equation -> fragment **)

let expand g cuts =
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
         | [] -> order g cuts extra (discard cuts s (FLeaf (r, s)))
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
                     (order g cuts (f :: (q :: (q :: s))) base0)
                 in
                 order g cuts extra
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
                  | f :: g0 ->
                    (match f with
                     | FTensor (a, b) ->
                       let l1 = app (firstn k g0) (q :: []) in
                       let h = app (skipn k g0) (q :: []) in
                       let base0 = FBinary ((CFin (RTensor (length l1))),
                         ((FTensor (a, b)) :: (app l1 h)), (Hole i), (Hole j))
                       in
                       order g cuts extra
                         (split_resource cuts s
                           (order g cuts (q :: (q :: s)) base0))
                     | _ -> FBinary (r, extra, (Hole i), (Hole j))))
               | _ :: _ -> fail)))
      | ROne ->
        (match e.children with
         | [] -> order g cuts extra (discard cuts s (FLeaf (r, s)))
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
        | FLeaf (r, g) ->
          ((j, ((j, { lhs = g; label = r; children = [] }) :: [])), next)
        | FUnary (r, g, p) ->
          let (p0, k) = stitch p None next in
          let (i, ps) = p0 in
          ((j, ((j, { lhs = g; label = r; children = (i :: []) }) :: ps)), k)
        | FBinary (r, g, p, q) ->
          let (p0, k) = stitch p None next in
          let (i, ps) = p0 in
          let (p1, l) = stitch q None k in
          let (j0, qs) = p1 in
          ((j, ((j, { lhs = g; label = r; children =
          (i :: (j0 :: [])) }) :: (app ps qs))), l))
     | None ->
       let after = S next in
       (match d with
        | Hole i -> ((i, []), next)
        | FLeaf (r, g) ->
          ((next, ((next, { lhs = g; label = r; children = [] }) :: [])),
            after)
        | FUnary (r, g, p) ->
          let (p0, k) = stitch p None after in
          let (i, ps) = p0 in
          ((next, ((next, { lhs = g; label = r; children =
          (i :: []) }) :: ps)), k)
        | FBinary (r, g, p, q) ->
          let (p0, k) = stitch p None after in
          let (i, ps) = p0 in
          let (p1, l) = stitch q None k in
          let (j, qs) = p1 in
          ((next, ((next, { lhs = g; label = r; children =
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

let cut_resource_system g cuts =
  let (all, n) = stitch_all (map (expand g cuts) g) O (length g) in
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

type arrow0 = tree

type arrows = nat -> arrow0

(** val arrow_id : formula -> arrow0 **)

let arrow_id =
  identity_on

(** val arrow_trans :
    formula -> formula -> formula -> arrow0 -> arrow0 -> arrow0 **)

let arrow_trans =
  trans

(** val arrows_id : formula table0 -> arrows **)

let arrows_id s k =
  arrow_id (at_value s k)

(** val arrows_trans :
    formula table0 -> formula table0 -> formula table0 -> arrows -> arrows ->
    arrows **)

let arrows_trans s t u p q k =
  arrow_trans (at_value s k) (at_value t k) (at_value u k) (p k) (q k)

(** val arrows_cons :
    nat -> formula -> formula -> formula table0 -> formula table0 -> arrow0 ->
    arrows -> arrows **)

let arrows_cons k _ _ _ _ p q j =
  let b0 = Nat.eqb j k in if b0 then p else q j

(** val arrow_expression :
    expr -> formula table0 -> formula table0 -> arrows -> arrow0 **)

let arrow_expression =
  expr_map

(** val arrow_unfold :
    row list -> formula table0 -> row -> arrow0 * arrow0 **)

let arrow_unfold rs env r =
  ((fst (inferred r rs env)), (snd (inferred r rs env)))

(** val arrow_bound :
    row -> row list -> formula table0 -> formula -> __ -> __ **)

let arrow_bound r rs env c h =
  Obj.magic infer_bound r rs env c h

type row_comparison =
  row -> row -> __ -> __ -> __ -> formula table0 -> __ -> arrow0

(** val compare_solutions :
    row list -> row list -> formula table0 -> formula table0 -> arrows ->
    row_comparison -> arrows **)

let rec compare_solutions l ts0 env env' l0 _H5 =
  match l with
  | [] -> (match ts0 with
           | [] -> l0
           | _ :: _ -> assert false (* absurd case *))
  | a :: l1 ->
    (match ts0 with
     | [] -> assert false (* absurd case *)
     | r :: l2 ->
       let a0 = value (a :: l1) env a.name in
       let b = value (r :: l2) env' r.name in
       let v = fun t -> valuation l1 ((a.name, t) :: env) in
       let w = fun t -> valuation l2 ((r.name, t) :: env') in
       let recursive = fun u v0 env0 -> _H5 u v0 __ __ __ env0 __ in
       let tail = fun c d p ->
         compare_solutions l1 l2 ((a.name, c) :: env) ((r.name, d) :: env')
           (arrows_cons a.name c d env env' p l0) (fun u v0 _ _ _ env0 _ ->
           recursive u v0 env0)
       in
       let rhs1 = fun c ->
         arrow_trans (eval_expr a.rhs (v c)) (eval_expr a.rhs (w c))
           (eval_expr r.rhs (w c))
           (arrow_expression a.rhs (v c) (w c) (tail c c (arrow_id c)))
           (_H5 a r __ __ __ (w c) __)
       in
       let h =
         let b0 = even_rank a in
         if b0
         then let f = arrow_bound r l2 env' a0 in
              Obj.magic f
                (arrow_trans a0 (eval_expr a.rhs (v a0))
                  (eval_expr r.rhs (valuation l2 ((r.name, a0) :: env')))
                  (fst (arrow_unfold (a :: l1) env a)) (rhs1 a0))
         else let f = arrow_bound a l1 env b in
              Obj.magic f
                (arrow_trans
                  (eval_expr a.rhs (valuation l1 ((a.name, b) :: env)))
                  (eval_expr r.rhs (w b)) b (rhs1 b)
                  (snd (arrow_unfold (r :: l2) env' r)))
       in
       (fun k -> tail a0 b h k))

(** val identical_row_comparison :
    row list -> row -> row -> formula table0 -> arrow0 **)

let identical_row_comparison _ r _ env =
  arrow_id (eval_expr r.rhs env)

(** val map_solution_parameters :
    row list -> formula table0 -> formula table0 -> arrows -> arrows **)

let map_solution_parameters rs s t p =
  compare_solutions rs rs s t p (fun x x0 _ _ _ x1 _ ->
    identical_row_comparison rs x x0 x1)

(** val fix_row : nat -> formula -> row -> row **)

let fix_row k a r =
  if Nat.eqb k r.name
  then { name = r.name; rank = r.rank; rhs = (Constant a) }
  else r

(** val fix_rows : nat -> formula -> row list -> row list **)

let fix_rows k a =
  map (fix_row k a)

(** val compare_fixed_rows :
    row list -> formula table0 -> nat -> formula -> formula -> arrow0 ->
    arrows **)

let compare_fixed_rows rs env k a b h =
  compare_solutions (fix_rows k a rs) (fix_rows k b rs) env env
    (arrows_id env) (fun r _ _ _ _ vals _ ->
    let x = lookup_row rs r.name in
    let b0 = Nat.eqb k x.name in
    if b0 then h else arrow_id (eval_expr x.rhs vals))

type equivalence = arrows * arrows

(** val freeze_solution : row list -> formula table0 -> nat -> equivalence **)

let freeze_solution rs env k =
  let rec f = function
  | [] ->
    (fun env0 _ _ _ ->
      ((arrows_id (valuation (fix_rows k (value [] env0 k) []) env0)),
      (arrows_id (valuation [] env0))))
  | a :: l0 ->
    let iH = f l0 in
    (fun env0 _ _ _ ->
    let x = a.name in
    let a0 = value (a :: l0) env0 x in
    let v = fun t -> valuation l0 ((x, t) :: env0) in
    let s = Nat.eq_dec k x in
    if s
    then let s0 = { name = x; rank = a.rank; rhs = (Constant a0) } in
         let b = value (s0 :: l0) env0 x in
         let p = arrow_unfold (s0 :: l0) env0 s0 in
         let (a1, a2) = p in
         ((fun j ->
         map_solution_parameters l0 ((x, a0) :: env0) ((x, b) :: env0)
           (arrows_cons x a0 b env0 env0 a2 (arrows_id env0)) j),
         (fun j ->
         map_solution_parameters l0 ((x, b) :: env0) ((x, a0) :: env0)
           (arrows_cons x b a0 env0 env0 a1 (arrows_id env0)) j))
    else let frozen = at_value (v a0) k in
         let ts = fix_rows k frozen l0 in
         let b = value (a :: ts) env0 x in
         let w = fun t -> valuation ts ((x, t) :: env0) in
         let mapV = fun t u h ->
           map_solution_parameters l0 ((x, t) :: env0) ((x, u) :: env0)
             (arrows_cons x t u env0 env0 h (arrows_id env0))
         in
         let mapW = fun t u h ->
           map_solution_parameters ts ((x, t) :: env0) ((x, u) :: env0)
             (arrows_cons x t u env0 env0 h (arrows_id env0))
         in
         let fromOld = fun t tA ->
           arrows_trans (v t)
             (valuation (fix_rows k (value l0 ((x, t) :: env0) k) l0) ((x,
               t) :: env0))
             (w t) (fst (iH ((x, t) :: env0) __ __ __))
             (compare_fixed_rows l0 ((x, t) :: env0) k (at_value (v t) k)
               frozen (mapV t a0 tA k))
         in
         let toOld = fun t aT ->
           arrows_trans (w t)
             (valuation (fix_rows k (at_value (v t) k) l0) ((x, t) :: env0))
             (v t)
             (compare_fixed_rows l0 ((x, t) :: env0) k frozen
               (at_value (v t) k) (mapV a0 t aT k))
             (snd (iH ((x, t) :: env0) __ __ __))
         in
         let h = arrow_unfold (a :: l0) env0 a in
         let (a1, a2) = h in
         let h0 = arrow_unfold (a :: ts) env0 a in
         let (a3, a4) = h0 in
         let aB =
           let b0 = even_rank a in
           if b0
           then let lo =
                  let bound = arrow_bound a ts env0 a0 in
                  Obj.magic bound
                    (arrow_trans a0 (eval_expr a.rhs (v a0))
                      (eval_expr a.rhs (valuation ts ((a.name, a0) :: env0)))
                      a1
                      (arrow_expression a.rhs (v a0) (w a0)
                        (fromOld a0 (arrow_id a0))))
                in
                (lo,
                (let bound = arrow_bound a l0 env0 b in
                 Obj.magic bound
                   (arrow_trans b (eval_expr a.rhs (w b))
                     (eval_expr a.rhs (valuation l0 ((a.name, b) :: env0))) a3
                     (arrow_expression a.rhs (w b) (v b) (toOld b lo)))))
           else let hi =
                  let bound = arrow_bound a ts env0 a0 in
                  Obj.magic bound
                    (arrow_trans
                      (eval_expr a.rhs (valuation ts ((a.name, a0) :: env0)))
                      (eval_expr a.rhs (v a0)) a0
                      (arrow_expression a.rhs (w a0) (v a0)
                        (toOld a0 (arrow_id a0)))
                      a2)
                in
                ((let bound = arrow_bound a l0 env0 b in
                  Obj.magic bound
                    (arrow_trans
                      (eval_expr a.rhs (valuation l0 ((a.name, b) :: env0)))
                      (eval_expr a.rhs (w b)) b
                      (arrow_expression a.rhs (v b) (w b) (fromOld b hi)) a4)),
                hi)
         in
         let (a5, a6) = aB in
         ((fun j ->
         arrow_trans (at_value (v a0) j) (at_value (w a0) j)
           (at_value (w b) j) (fromOld a0 (arrow_id a0) j) (mapW a0 b a5 j)),
         (fun j ->
         arrow_trans (at_value (w b) j) (at_value (w a0) j)
           (at_value (v a0) j) (mapW b a0 a6 j) (toOld a0 (arrow_id a0) j))))
  in f rs env __ __ __

(** val freeze_many_at :
    nat list -> formula table0 -> row list -> formula table0 -> equivalence ->
    equivalence **)

let rec freeze_many_at keys0 vals rs env x =
  match keys0 with
  | [] -> x
  | a :: l0 ->
    let a0 = at_value vals a in
    let b = value rs env a in
    let (a1, a2) = x in
    let e = freeze_solution rs env a in
    let (a3, a4) = e in
    let fA = compare_fixed_rows rs env a a0 b (a1 a) in
    let fB = compare_fixed_rows rs env a b a0 (a2 a) in
    freeze_many_at l0 vals (fix_rows a (at_value vals a) rs) env
      ((arrows_trans vals (valuation rs env)
         (valuation (fix_rows a a0 rs) env) a1
         (arrows_trans (valuation rs env)
           (valuation (fix_rows a (value rs env a) rs) env)
           (valuation (fix_rows a a0 rs) env) a3 fB)),
      (arrows_trans (valuation (fix_rows a a0 rs) env)
        (valuation (fix_rows a b rs) env) vals fA
        (arrows_trans (valuation (fix_rows a (value rs env a) rs) env)
          (valuation rs env) vals a4 a2)))

(** val freeze_many_solution :
    nat list -> row list -> formula table0 -> equivalence **)

let freeze_many_solution keys0 rs env =
  let vals = valuation rs env in
  freeze_many_at keys0 vals rs env ((arrows_id vals), (arrows_id vals))

type directed = tree

(** val directed_id : bool -> formula -> directed **)

let directed_id _ =
  arrow_id

(** val directed_trans :
    bool -> formula -> formula -> formula -> directed -> directed -> directed **)

let directed_trans g a b c p q =
  if g then arrow_trans a b c p q else arrow_trans c b a q p

type directedValues = nat -> directed

(** val directed_params :
    bool -> row list -> formula table0 -> formula table0 -> directedValues ->
    directedValues **)

let directed_params g rs s t p =
  if g
  then map_solution_parameters rs s t p
  else map_solution_parameters rs t s p

(** val directed_expression :
    bool -> expr -> formula table0 -> formula table0 -> directedValues ->
    directed **)

let directed_expression g e s t p =
  if g then arrow_expression e s t p else arrow_expression e t s p

(** val directed_unfold :
    bool -> row list -> formula table0 -> row -> directed **)

let directed_unfold g rs env r =
  if g then fst (arrow_unfold rs env r) else snd (arrow_unfold rs env r)

(** val tabulate : nat list -> (nat -> formula) -> (nat * formula) list **)

let tabulate ks f =
  map (fun k -> (k, (f k))) ks

(** val simultaneous_bound :
    bool -> row list -> row list -> formula table0 -> (nat -> formula) -> (row
    -> __ -> directed) -> nat -> directed **)

let simultaneous_bound g block inner env cand p k =
  let xs = tabulate (map (fun r -> r.name) block) cand in
  let prem_for = fun i ->
    if in_dec Nat.eq_dec i (map (fun r -> r.name) block)
    then p (lookup_row block i) __
    else bad_tree
  in
  let prem = map (fun j -> (j, (prem_for j))) (map (fun r -> r.name) block) in
  at_proof (block_bound g block inner env xs prem) k

(** val formula_index : formula -> formula list -> nat **)

let rec formula_index a = function
| [] -> O
| b :: fs0 -> if formula_eqb a b then O else S (formula_index a fs0)

(** val aggregate : bool -> formula list -> formula **)

let aggregate g fs =
  if g then join_list fs else meet_list fs

(** val aggregate_member : bool -> formula -> formula list -> directed **)

let aggregate_member g a fs =
  if g
  then join_inj fs (formula_index a fs)
  else meet_proj fs (formula_index a fs)

(** val map_members : 'a1 list -> ('a1 -> __ -> 'a2) -> 'a2 list **)

let rec map_members xs x =
  match xs with
  | [] -> []
  | a :: xs0 -> (x a __) :: (map_members xs0 (fun x0 _ -> x x0 __))

(** val aggregate_bound :
    bool -> formula -> formula list -> (formula -> __ -> directed) -> directed **)

let aggregate_bound g a fs p =
  if g
  then let ps = map_members fs (fun b _ -> p b __) in
       reorder ((dual (join_list fs)) :: (a :: [])) (join_from fs a ps)
  else let ps = map_members fs (fun b _ -> p b __) in
       reorder ((dual a) :: ((meet_list fs) :: [])) (meet_into a fs ps)

type projected = nat -> directed

(** val project_expression :
    bool -> (nat -> nat) -> expr -> formula table0 -> formula table0 ->
    projected -> directed **)

let project_expression g pi e s t p =
  let src = fun k -> at_value s (pi k) in
  if g
  then map_ent (encode [] e) src (at_value t) p
  else map_ent (encode [] e) (at_value t) src p

type copyEquivalence = projected * projected

type copied_block = { original_block : row list; duplicate_block : row list;
                      greatest_block : bool }

(** val fibre_values :
    (nat -> nat) -> row list -> formula table0 -> nat -> formula list **)

let fibre_values pi rs vals k =
  map (fun r -> at_value vals r.name) (fibre rs pi k)

(** val in_image : ('a1 -> formula) -> 'a1 list -> formula -> 'a1 **)

let in_image f xs v =
  let o = find (fun x -> formula_eqb (f x) v) xs in
  (match o with
   | Some x -> x
   | None -> assert false (* absurd case *))

(** val directed_flip : bool -> formula -> formula -> directed -> directed **)

let directed_flip _ _ _ h =
  h

(** val copy_direction :
    bool -> (nat -> nat) -> formula table0 -> formula table0 ->
    copyEquivalence -> projected **)

let copy_direction g _ _ _ =
  if g then fst else snd

(** val both_directions :
    bool -> (nat -> nat) -> formula table0 -> formula table0 -> projected ->
    projected -> copyEquivalence **)

let both_directions g _ _ _ p q =
  if g then (p, q) else (q, p)

(** val directed_tabulate :
    bool -> nat list -> (nat -> formula) -> (nat -> formula) -> formula table0
    -> (nat -> __ -> directed) -> directedValues **)

let directed_tabulate g ks _ _ env d j =
  let s = in_dec Nat.eq_dec j ks in
  if s then d j __ else directed_id g (at_value env j)

(** val copy_block_solutions :
    (nat -> nat) -> copied_block -> row list -> row list -> formula table0 ->
    formula table0 -> (formula table0 -> formula table0 -> __ -> __ -> __ ->
    copyEquivalence) -> copyEquivalence **)

let copy_block_solutions pi block rs ts env env' inner =
  let os = block.original_block in
  let cs = block.duplicate_block in
  let g = block.greatest_block in
  let o = valuation (app os rs) env in
  let c = valuation (app cs ts) env' in
  let os_env = fun f -> app (tabulate (map (fun r -> r.name) os) f) env in
  let cs_env = fun f -> app (tabulate (map (fun r -> r.name) cs) f) env' in
  let orig = fun f -> valuation rs (os_env f) in
  let copied = fun f -> valuation ts (cs_env f) in
  let dup = fun f j -> f (pi j) in
  let ix = fun f -> inner (os_env f) (cs_env (dup f)) __ __ __ in
  let q = copied (dup (at_value o)) in
  let oQ = ix (at_value o) in
  let near = fun x ->
    simultaneous_bound g cs ts env' (dup (at_value o)) (fun r _ ->
      let r0 = lookup_row os (pi r.name) in
      let step = directed_unfold g (app os rs) env r0 in
      directed_trans g (dup (at_value o) r.name) (eval_expr r0.rhs o)
        (eval_expr r.rhs
          (valuation ts
            (app (tabulate (map (fun r1 -> r1.name) cs) (dup (at_value o)))
              env')))
        step (project_expression g pi r.rhs o q (copy_direction g pi o q oQ)))
      x
  in
  let fib = fibre_values pi cs c in
  let m = fun j -> aggregate g (fib j) in
  let u = orig m in
  let v = copied (dup m) in
  let uV = ix m in
  let cmember = fun k -> aggregate_member g (at_value c k) (fib (pi k)) in
  let cVdir = fun j ->
    directed_params g ts (cs_env (at_value c)) (cs_env (dup m))
      (directed_tabulate g (map (fun r -> r.name) cs) (at_value c) (dup m)
        env' (fun k _ -> cmember k))
      j
  in
  let farOuter = fun x ->
    simultaneous_bound g os rs env m (fun r _ ->
      aggregate_bound g
        (eval_expr r.rhs
          (valuation rs (app (tabulate (map (fun r0 -> r0.name) os) m) env)))
        (fib r.name) (fun f _ ->
        let s = in_image (fun z -> at_value c z.name) (fibre cs pi r.name) f
        in
        let unfold = directed_unfold g (app cs ts) env' s in
        directed_trans g (at_value c s.name)
          (eval_expr s.rhs (valuation (app cs ts) env'))
          (eval_expr r.rhs
            (valuation rs (app (tabulate (map (fun r0 -> r0.name) os) m) env)))
          unfold
          (directed_trans g (eval_expr s.rhs (valuation (app cs ts) env'))
            (eval_expr s.rhs v)
            (eval_expr r.rhs
              (valuation rs
                (app (tabulate (map (fun r0 -> r0.name) os) m) env)))
            (directed_expression g s.rhs c v cVdir)
            (project_expression (negb g) pi s.rhs u v
              (copy_direction (negb g) pi (orig m) (copied (dup m)) uV)))))
      x
  in
  let far = fun j ->
    directed_flip g (at_value c j) (at_value o (pi j))
      (directed_trans g (at_value c j) (m (pi j)) (at_value o (pi j))
        (cmember j) (farOuter (pi j)))
  in
  let everywhere = fun sign p j ->
    directed_trans sign (at_value o (pi j)) (at_value q j) (at_value c j)
      (copy_direction sign pi o q oQ j)
      (directed_params sign ts (cs_env (dup (at_value o)))
        (cs_env (at_value c))
        (directed_tabulate sign (map (fun r -> r.name) cs) (dup (at_value o))
          (at_value c) env' p)
        j)
  in
  both_directions g pi o c (everywhere g (fun x _ -> near x))
    (everywhere (negb g) (fun j _ -> far j))

(** val original_rows : (nat -> nat) -> copied_block list -> row list **)

let original_rows _ bs =
  flat_map (fun c -> c.original_block) bs

(** val duplicate_rows : (nat -> nat) -> copied_block list -> row list **)

let duplicate_rows _ bs =
  flat_map (fun c -> c.duplicate_block) bs

(** val copy_solutions :
    (nat -> nat) -> copied_block list -> formula table0 -> formula table0 ->
    copyEquivalence **)

let rec copy_solutions pi bs env env' =
  match bs with
  | [] ->
    ((fun j -> directed_id true (at_value env (pi j))), (fun j ->
      directed_id false (at_value env (pi j))))
  | a :: l0 ->
    copy_block_solutions pi a (original_rows pi l0) (duplicate_rows pi l0) env
      env' (fun s t _ _ _ -> copy_solutions pi l0 s t)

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

type rhs0 = __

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
    rhs0 **)

let local_rule _ e p v x =
  e.local_rule p v __ x

(** val unfold_solution :
    arena -> equation_algebra -> pins -> nat -> rhs0 -> goal **)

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
    arena -> equation_algebra -> pins -> nat -> nat -> rhs0 -> goal **)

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

type derivation = tree

(** val exchange_derivation :
    formula list -> formula list -> derivation -> derivation **)

let exchange_derivation _ _ d =
  d

(** val rewrite_derivation :
    formula -> formula -> formula list -> arrow0 -> derivation -> derivation **)

let rewrite_derivation a b _ p d =
  rewrite_context a b d p

(** val rewrite_derivations :
    'a1 list -> ('a1 -> formula) -> ('a1 -> formula) -> formula list -> ('a1
    -> __ -> arrow0) -> derivation -> derivation **)

let rec rewrite_derivations xs f h g p d =
  match xs with
  | [] -> d
  | a :: l0 ->
    exchange_derivation (app (map h l0) ((h a) :: g))
      ((h a) :: (app (map h l0) g))
      (rewrite_derivations l0 f h ((h a) :: g) (fun j _ -> p j __)
        (exchange_derivation ((h a) :: (app (map f l0) g))
          (app (map f l0) ((h a) :: g))
          (rewrite_derivation (f a) (h a) (app (map f l0) g) (p a __) d)))

(** val constant_parameters :
    row list -> (nat * formula) list -> (nat * formula) list **)

let rec constant_parameters prefix env =
  match prefix with
  | [] -> env
  | r :: rs ->
    (match r.rhs with
     | Constant a -> constant_parameters rs ((r.name, a) :: env)
     | _ -> constant_parameters rs env)

(** val coinduction_at_head :
    row -> row list -> formula table0 -> sequent -> derivation -> derivation **)

let coinduction_at_head r rs env g =
  let c = dual (par_list g) in
  let b = eval_expr r.rhs (valuation rs ((r.name, c) :: env)) in
  (fun h ->
  let prem = reorder ((dual c) :: (b :: [])) (pack g h) in
  let bound = arrow_bound r rs env c in
  let a = Obj.magic bound prem in unpack g a)

(** val derive_par :
    formula -> formula -> formula list -> derivation -> derivation **)

let derive_par a b _ p =
  intro_par a b p

(** val derive_bot : sequent -> derivation -> derivation **)

let derive_bot _ =
  intro_bot

(** val tensor_derivation :
    formula -> formula -> formula list -> formula list -> derivation ->
    derivation -> derivation **)

let tensor_derivation a b _ _ p q =
  intro_tensor a b p q

(** val with_derivation :
    formula -> formula -> formula list -> derivation -> derivation ->
    derivation **)

let with_derivation a b _ p q =
  intro_with a b p q

(** val merge_pars :
    'a1 list -> ('a1 -> formula) -> ('a1 -> formula) -> formula list ->
    derivation -> derivation **)

let rec merge_pars xs l r g p =
  match xs with
  | [] -> p
  | a :: l0 ->
    exchange_derivation
      (app (map (fun j -> FPar ((l j), (r j))) l0) ((FPar ((l a),
        (r a))) :: g))
      ((FPar ((l a),
      (r a))) :: (app (map (fun i -> FPar ((l i), (r i))) l0) g))
      (merge_pars l0 l r ((FPar ((l a), (r a))) :: g)
        (exchange_derivation ((FPar ((l a),
          (r a))) :: (app (app (map l l0) (map r l0)) g))
          (app (app (map l l0) (map r l0)) ((FPar ((l a), (r a))) :: g))
          (derive_par (l a) (r a) (app (map l l0) (app (map r l0) g))
            (exchange_derivation
              ((l a) :: (app (map l l0) ((r a) :: (app (map r l0) g))))
              ((l a) :: ((r a) :: (app (map l l0) (app (map r l0) g)))) p))))

(** val port_tensor :
    'a1 list -> formula -> formula -> ('a1 -> formula) -> ('a1 -> formula) ->
    derivation -> derivation -> derivation **)

let port_tensor side a b l r p q =
  exchange_derivation
    (app (map (fun i -> FPar ((l i), (r i))) side) ((FTensor (a, b)) :: []))
    ((FTensor (a, b)) :: (map (fun i -> FPar ((l i), (r i))) side))
    (merge_pars side l r ((FTensor (a, b)) :: [])
      (exchange_derivation ((FTensor (a,
        b)) :: (app (map l side) (map r side)))
        (app (map l side) (app (map r side) ((FTensor (a, b)) :: [])))
        (tensor_derivation a b (map l side) (map r side) p q)))

(** val left_injection : formula -> formula -> arrow0 **)

let left_injection a b =
  reorder ((dual a) :: ((FPlus (a, b)) :: []))
    (intro_plus true a b (identity_on a))

(** val right_injection : formula -> formula -> arrow0 **)

let right_injection a b =
  reorder ((dual b) :: ((FPlus (a, b)) :: []))
    (intro_plus false a b (identity_on b))

(** val port_with :
    'a1 list -> formula -> formula -> ('a1 -> formula) -> ('a1 -> formula) ->
    derivation -> derivation -> derivation **)

let port_with side a b l r p q =
  with_derivation a b (map (fun i -> FPlus ((l i), (r i))) side)
    (exchange_derivation
      (app (map (fun i -> FPlus ((l i), (r i))) side) (a :: []))
      (a :: (map (fun i -> FPlus ((l i), (r i))) side))
      (rewrite_derivations side l (fun i -> FPlus ((l i), (r i))) (a :: [])
        (fun i _ -> left_injection (l i) (r i))
        (exchange_derivation (a :: (map l side)) (app (map l side) (a :: []))
          p)))
    (exchange_derivation
      (app (map (fun i -> FPlus ((l i), (r i))) side) (b :: []))
      (b :: (map (fun i -> FPlus ((l i), (r i))) side))
      (rewrite_derivations side r (fun i -> FPlus ((l i), (r i))) (b :: [])
        (fun i _ -> right_injection (l i) (r i))
        (exchange_derivation (b :: (map r side)) (app (map r side) (b :: []))
          q)))

(** val port_birth :
    formula -> formula -> formula -> formula list -> arrow0 -> derivation ->
    derivation **)

let port_birth body a rest g p q =
  derive_par a rest g (rewrite_derivation body a (rest :: g) p q)

(** val port_blocked :
    formula -> formula -> formula -> formula list -> derivation -> derivation **)

let port_blocked a u v g p =
  let i = identity_on a in
  let q = tensor_derivation (dual a) u (a :: []) (v :: g) i p in
  exchange_derivation ((FPar (a, v)) :: ((FTensor ((dual a), u)) :: g))
    ((FTensor ((dual a), u)) :: ((FPar (a, v)) :: g))
    (derive_par a v ((FTensor ((dual a), u)) :: g)
      (exchange_derivation ((FTensor ((dual a), u)) :: (a :: (v :: g)))
        (a :: (v :: ((FTensor ((dual a), u)) :: g))) q))

type arena_rows = { arena_nodes : nat list; role_rows : (nat -> row list) }

(** val coordinates : arena -> nat -> nat list **)

let coordinates a v =
  filter (a.present v) a.roles

(** val base_value : arena -> arena_rows -> nat -> nat -> formula **)

let base_value _ data r v =
  value (data.role_rows r) [] v

(** val base_row : arena -> arena_rows -> nat -> nat -> row **)

let base_row _ data r v =
  lookup_row (data.role_rows r) v

(** val replace_inactive : nat list -> (nat -> formula) -> row -> row **)

let replace_inactive live f z =
  if member z.name live
  then z
  else { name = z.name; rank = z.rank; rhs = (Constant (f z.name)) }

(** val systems_at :
    arena -> arena_rows -> nat list -> (nat -> nat -> formula) -> nat -> row
    list **)

let systems_at _ data live f r =
  map (replace_inactive live (f r)) (data.role_rows r)

(** val values_at :
    arena -> arena_rows -> nat list -> (nat -> nat -> formula) -> nat ->
    (nat * formula) list **)

let values_at a data live f r =
  valuation (systems_at a data live f r) []

type frame = { active_nodes : nat list;
               stopped_formula : (nat -> nat -> formula);
               recover : (nat -> nat -> arrow0 option) }

(** val matrix : arena -> arena_rows -> frame -> nat -> row list **)

let matrix a data p r =
  systems_at a data p.active_nodes p.stopped_formula r

(** val current :
    arena -> arena_rows -> frame -> nat -> (nat * formula) list **)

let current a data p r =
  values_at a data p.active_nodes p.stopped_formula r

(** val component : arena -> arena_rows -> frame -> nat -> nat -> formula **)

let component a data p r v =
  at_value (current a data p r) v

type proof_at = derivation

(** val row_output :
    arena -> arena_rows -> (nat -> formula table0) -> nat -> nat -> formula **)

let row_output a data vals r v =
  eval_expr (base_row a data r v).rhs (vals r)

type local_goal = derivation

(** val frozen_nodes :
    arena -> arena_rows -> frame -> nat list -> nat list **)

let frozen_nodes _ _ p xs =
  filter (fun k -> negb (member k xs)) p.active_nodes

(** val exact_constants :
    arena -> arena_rows -> frame -> nat list -> nat -> nat -> formula **)

let exact_constants a data p xs r v =
  if member v (frozen_nodes a data p xs)
  then component a data p r v
  else p.stopped_formula r v

(** val exact_comparison :
    arena -> arena_rows -> frame -> nat list -> nat -> equivalence **)

let exact_comparison a data p xs r =
  freeze_many_solution (frozen_nodes a data p xs) (matrix a data p r) []

(** val included : nat list -> nat list -> bool **)

let included xs ys =
  let b = forallb (fun x -> member x ys) xs in if b then true else false

(** val exact_recover :
    arena -> arena_rows -> frame -> nat list -> nat -> nat -> arrow0 option **)

let exact_recover a data p xs r v =
  let s = included xs p.active_nodes in
  if s
  then option_map (fun q ->
         arrow_trans
           (at_value (values_at a data xs (exact_constants a data p xs) r) v)
           (at_value (current a data p r) v) (base_value a data r v)
           (snd (exact_comparison a data p xs r) v) q)
         (p.recover r v)
  else None

(** val stop_exact : arena -> arena_rows -> frame -> nat list -> frame **)

let stop_exact a data p xs =
  { active_nodes = xs; stopped_formula = (exact_constants a data p xs);
    recover = (exact_recover a data p xs) }

(** val from_exact_frame :
    arena -> arena_rows -> frame -> nat list -> nat -> proof_at -> proof_at **)

let from_exact_frame a data p xs v =
  rewrite_derivations (coordinates a v) (fun r ->
    at_value (values_at a data xs (exact_constants a data p xs) r) v)
    (fun r -> at_value (current a data p r) v) [] (fun r _ ->
    snd (exact_comparison a data p xs r) v)

(** val to_exact_frame :
    arena -> arena_rows -> frame -> nat list -> nat -> proof_at -> proof_at **)

let to_exact_frame a data p xs v =
  rewrite_derivations (coordinates a v) (fun r ->
    at_value (current a data p r) v) (fun r ->
    at_value (values_at a data xs (exact_constants a data p xs) r) v) []
    (fun r _ -> fst (exact_comparison a data p xs r) v)

type port_rule =
  nat -> __ -> (nat -> formula table0) -> __ -> (port -> __ -> __ ->
  derivation) -> (port -> nat -> __ -> __ -> __ -> __ -> arrow0) -> local_goal

(** val local_frame :
    arena -> arena_rows -> port_rule -> frame -> nat -> (port -> __ -> __ ->
    proof_at) -> local_goal **)

let local_frame a data infer p v d =
  infer v __ (current a data p) __ d (fun e r _ _ _ _ ->
    let o = p.recover r e.target in
    (match o with
     | Some a0 -> a0
     | None -> assert false (* absurd case *)))

(** val fold_component :
    arena -> arena_rows -> frame -> nat -> nat -> arrow0 **)

let fold_component a data p v r =
  snd (arrow_unfold (matrix a data p r) [] (base_row a data r v))

(** val active_unfold :
    arena -> arena_rows -> frame -> nat -> local_goal -> proof_at **)

let active_unfold a data p v =
  let w = fun r -> fold_component a data p v r in
  rewrite_derivations (coordinates a v) (fun r ->
    row_output a data (current a data p) r v) (fun r ->
    component a data p r v) [] (fun r _ -> w r)

(** val initial_constants : nat -> nat -> formula **)

let initial_constants _ _ =
  FZero

(** val initial_recovery : arena -> arena_rows -> nat -> nat -> arrow0 **)

let initial_recovery a data r v =
  arrow_id (base_value a data r v)

(** val initial_rows_frame : arena -> arena_rows -> frame **)

let initial_rows_frame a data =
  { active_nodes = data.arena_nodes; stopped_formula = initial_constants;
    recover = (fun r v -> Some (initial_recovery a data r v)) }

(** val context_except :
    arena -> arena_rows -> frame -> nat -> nat -> formula list **)

let context_except a data p z r =
  map (fun q -> component a data p q z) (drop r (coordinates a z))

(** val coinvariant :
    arena -> arena_rows -> frame -> nat -> nat -> formula **)

let coinvariant a data p z r =
  dual (par_list (context_except a data p z r))

(** val coin_constants :
    arena -> arena_rows -> frame -> nat -> nat -> nat -> nat -> formula **)

let coin_constants a data p z r q v =
  if (&&) (Nat.eqb q r) (Nat.eqb v z)
  then coinvariant a data p z r
  else exact_constants a data p (drop z p.active_nodes) q v

(** val coin_recover :
    arena -> arena_rows -> frame -> nat -> nat -> nat -> nat -> arrow0 option **)

let coin_recover a data p z r q v =
  let s = Nat.eq_dec q r in
  if s
  then let s0 = Nat.eq_dec v z in
       if s0
       then None
       else let s1 = in_dec Nat.eq_dec v p.active_nodes in
            if s1
            then None
            else let s2 = bool_dec (a.present v q) true in
                 if s2 then p.recover q v else None
  else (stop_exact a data p (drop z p.active_nodes)).recover q v

(** val stop_coin : arena -> arena_rows -> frame -> nat -> nat -> frame **)

let stop_coin a data p z r =
  { active_nodes = (drop z p.active_nodes); stopped_formula =
    (coin_constants a data p z r); recover = (coin_recover a data p z r) }

(** val coin_identity_frame :
    arena -> arena_rows -> frame -> nat -> nat -> proof_at **)

let coin_identity_frame a data p z r =
  exchange_derivation
    (map (fun q -> component a data (stop_coin a data p z r) q z)
      (r :: (drop r (coordinates a z))))
    (map (fun r0 -> component a data (stop_coin a data p z r) r0 z)
      (coordinates a z))
    (par_identity (context_except a data p z r))

(** val coin_boundary_frame :
    arena -> arena_rows -> frame -> nat -> nat -> nat -> proof_at -> proof_at **)

let coin_boundary_frame _ _ _ _ _ _ h =
  h

type row_position = { before_row : row list; chosen_row : row;
                      after_row : row list }

(** val choose_row : nat -> row list -> row_position **)

let rec choose_row k = function
| [] -> assert false (* absurd case *)
| a :: l0 ->
  let s = Nat.eq_dec a.name k in
  if s
  then { before_row = []; chosen_row = a; after_row = l0 }
  else let r = choose_row k l0 in
       let { before_row = before_row0; chosen_row = chosen_row0; after_row =
         after_row0 } = r
       in
       { before_row = (a :: before_row0); chosen_row = chosen_row0;
       after_row = after_row0 }

(** val fold_other_after_coin :
    arena -> arena_rows -> frame -> nat -> nat -> nat -> arrow0 **)

let fold_other_after_coin a data p z r q =
  arrow_trans
    (row_output a data (current a data (stop_coin a data p z r)) q z)
    (row_output a data (current a data p) q z) (component a data p q z)
    (arrow_expression (base_row a data q z).rhs
      (current a data (stop_coin a data p z r) q) (current a data p q)
      (snd (exact_comparison a data p (drop z p.active_nodes) q)))
    (fold_component a data p z q)

(** val finish_coin :
    arena -> arena_rows -> frame -> nat -> nat -> local_goal -> proof_at **)

let finish_coin a data p z r d =
  let r0 = choose_row z (data.role_rows r) in
  let { before_row = before_row0; chosen_row = chosen_row0; after_row =
    after_row0 } = r0
  in
  let before =
    map (replace_inactive p.active_nodes (p.stopped_formula r)) before_row0
  in
  let after =
    map (replace_inactive p.active_nodes (p.stopped_formula r)) after_row0
  in
  let env = constant_parameters before [] in
  let head = row_output a data (current a data (stop_coin a data p z r)) r z
  in
  let sides = drop r (coordinates a z) in
  let g = context_except a data p z r in
  let d0 =
    exchange_derivation
      (map (fun q ->
        row_output a data (current a data (stop_coin a data p z r)) q z)
        (coordinates a z))
      (map (fun q ->
        row_output a data (current a data (stop_coin a data p z r)) q z)
        (r :: sides))
      d
  in
  let d1 =
    exchange_derivation (app g (head :: [])) (head :: g)
      (rewrite_derivations (drop r (coordinates a z)) (fun q ->
        row_output a data (current a data (stop_coin a data p z r)) q z)
        (fun q -> component a data p q z) (head :: []) (fun q _ ->
        fold_other_after_coin a data p z r q)
        (exchange_derivation
          (head :: (map (fun q ->
                     row_output a data
                       (current a data (stop_coin a data p z r)) q z)
                     (drop r (coordinates a z))))
          (app
            (map (fun q ->
              row_output a data (current a data (stop_coin a data p z r)) q z)
              (drop r (coordinates a z)))
            (head :: []))
          d0))
  in
  let solve0 = coinduction_at_head chosen_row0 after env g in
  exchange_derivation ((component a data p r z) :: g)
    (map (fun r1 -> component a data p r1 z) (coordinates a z))
    (reflexive_proper
      (Obj.magic (fun x x0 x1 _ ->
        reflexive_eq_dom_reflexive (flip_Reflexive (fun _ -> arrow_Reflexive))
          x x0 x1))
      __ ((at_value (current a data p r) z) :: g)
      ((at_value (valuation (chosen_row0 :: after) env) z) :: g) __
      (reflexive_proper
        (Obj.magic (fun x x0 x1 _ ->
          reflexive_eq_dom_reflexive
            (flip_Reflexive (fun _ -> arrow_Reflexive)) x x0 x1))
        __ ((at_value (valuation (chosen_row0 :: after) env) z) :: g)
        ((at_value (valuation (chosen_row0 :: after) env) chosen_row0.name) :: g)
        __ (solve0 d1)))

(** val witness_algebra :
    arena -> arena_rows -> port_rule -> equation_algebra **)

let witness_algebra a data local =
  { active = (Obj.magic (fun f -> f.active_nodes)); exact_pin =
    (Obj.magic stop_exact a data); to_exact =
    (Obj.magic (fun x x0 _ -> to_exact_frame a data x x0)); from_exact =
    (Obj.magic (fun x x0 _ -> from_exact_frame a data x x0)); local_rule =
    (Obj.magic (fun x x0 _ -> local_frame a data local x x0));
    unfold_solution = (Obj.magic (fun x x0 _ -> active_unfold a data x x0));
    coinvariant_pin = (Obj.magic stop_coin a data); coin_identity =
    (Obj.magic (fun x x0 x1 _ -> coin_identity_frame a data x x0 x1));
    coin_boundary =
    (Obj.magic (fun x x0 x1 x2 _ _ -> coin_boundary_frame a data x x0 x1 x2));
    coin_coinduction =
    (Obj.magic (fun x x0 x1 _ -> finish_coin a data x x0 x1)) }

(** val replay_witness :
    arena -> arena_rows -> port_rule -> nat -> proof_at **)

let replay_witness a data local v =
  Obj.magic compile a (witness_algebra a data local)
    (initial_rows_frame a data) v (fun _ _ _ _ -> assert false
    (* absurd case *))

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

let source_seq g s =
  (equation_at g s.site).lhs

(** val whole : equation list -> nat -> marked **)

let whole g i =
  { site = i; slots = (seq O (length (equation_at g i).lhs)) }

(** val selected : equation list -> marked -> formula list **)

let selected g s =
  map (fun i -> nth i (source_seq g s) FZero) s.slots

(** val raw_slots : equation list -> masking -> marked -> formula list **)

let raw_slots g b s =
  map (mask b) (selected g s)

(** val raw : equation list -> masking -> marked -> formula **)

let raw g b s =
  par_list (raw_slots g b s)

(** val ports_at : equation list -> marked -> nat list **)

let ports_at g s =
  seq O (length (equation_at g s.site).children)

(** val propagate : equation list -> masking -> marked -> nat -> marked **)

let propagate g b s p =
  let l = { letter_node = s.site; letter_port = p } in
  let ps = unblocked_links g (keys b) l in
  { site = (follow_port g l); slots =
  (flat_map (fun pat ->
    let (y, _) = pat in
    let (i, j) = y in if has_nat i s.slots then j :: [] else []) ps) }

type decoration = { marking : marked; state : monitor }

(** val decoration_dec : decoration -> decoration -> bool **)

let decoration_dec a b =
  let { marking = marking0; state = state0 } = a in
  let { marking = marking1; state = state1 } = b in
  if marked_dec marking0 marking1 then monitor_dec state0 state1 else false

(** val position : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> nat **)

let rec position eqd x = function
| [] -> O
| y :: ys -> if eqd x y then O else S (position eqd x ys)

(** val rhs_for :
    equation list -> masking -> marked -> (nat -> expr) -> expr **)

let rhs_for g b s child =
  let e = equation_at g s.site in
  if nonempty s
  then (match e.label with
        | CFin r ->
          (match r with
           | RAx -> Constant (raw g b s)
           | RTensor _ ->
             let x = child O in
             let x0 = child (S O) in
             if owns s then ETensor (x, x0) else EPar (x, x0)
           | RWith ->
             let x = child O in
             let x0 = child (S O) in
             if owns s then EWith (x, x0) else EPlus (x, x0)
           | ROne -> Constant (raw g b s)
           | RTop -> Constant (raw g b s)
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

(** val insert_binder : formula -> formula list -> formula list **)

let rec insert_binder a bs = match bs with
| [] -> a :: []
| b :: tail ->
  if Nat.leb (formula_size a) (formula_size b)
  then a :: bs
  else b :: (insert_binder a tail)

(** val binder_order : equation list -> formula list **)

let binder_order g =
  fold_right insert_binder []
    (nodup formula_dec
      (flat_map (fun e ->
        match unfolded e with
        | Some a -> a :: []
        | None -> []) g))

(** val body_sites : equation list -> formula -> nat list **)

let body_sites g a =
  uniq_nat
    (flat_map (fun e ->
      match unfolded e with
      | Some b -> if formula_eqb a b then firstn (S O) e.children else []
      | None -> []) g)

(** val one_slot : nat -> marked **)

let one_slot i =
  { site = i; slots = (O :: []) }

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

let rec finite_contextb stop d g i =
  match d with
  | O -> false
  | S k ->
    (match nth_error g i with
     | Some e ->
       (||) (stop e.lhs) (forallb (finite_contextb stop k g) e.children)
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

let rec fold_graph d g i =
  match d with
  | O -> None
  | S k ->
    (match nth_error g i with
     | Some e ->
       (match polynomial_nu e.lhs with
        | Some p -> Some p
        | None ->
          (match e.label with
           | CFin r ->
             replay_finite (fun j _ -> fold_graph k g j) r e.lhs e.children
           | CNu ->
             (match e.lhs with
              | [] -> None
              | f :: g0 ->
                (match f with
                 | FNu b ->
                   (match e.children with
                    | [] -> None
                    | j :: l ->
                      (match l with
                       | [] ->
                         (match fold_graph k g j with
                          | Some t -> try_nu_fold b g0 t
                          | None -> None)
                       | _ :: _ -> None))
                 | _ -> None))))
     | None -> None)

(** val finite_fold : equation list -> nat -> tree option **)

let finite_fold g i =
  let d = S (length g) in
  if finite_contextb polynomial_boundary d g i then fold_graph d g i else None

(** val discover :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> 'a1 -> 'a1 list **)

let discover eqd next seed =
  let s = FiniteReach.certified eqd (seed :: []) next in
  let tail =
    filter (fun x -> if eqd x seed then false else true) (nodup eqd s)
  in
  seed :: tail

(** val step_decoration :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> nat -> decoration **)

let step_decoration g b step d p =
  { marking = (propagate g b d.marking p); state =
    (step { letter_node = d.marking.site; letter_port = p } d.state) }

(** val live_ports : equation list -> decoration -> nat list **)

let live_ports g d =
  if nonempty d.marking then ports_at g d.marking else []

(** val decoration_successors :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> decoration list **)

let decoration_successors g b step d =
  map (step_decoration g b step d) (live_ports g d)

(** val profile_states :
    system -> nat -> masking -> (letter -> monitor -> monitor) -> marked ->
    monitor -> decoration list **)

let profile_states g _ b step s seed =
  discover decoration_dec (decoration_successors g b step) { marking = s;
    state = seed }

type discovered_profile =
  decoration list
  (* singleton inductive, whose constructor was Build_discovered_profile *)

(** val discover_profile :
    system -> nat -> masking -> (letter -> monitor -> monitor) -> marked ->
    monitor -> discovered_profile **)

let discover_profile =
  profile_states

(** val profile_key :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> decoration -> nat **)

let profile_key _ _ _ _ p d =
  position decoration_dec d p

(** val profile_child :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> decoration -> nat -> expr **)

let profile_child g b step seed p d p0 =
  let next = step_decoration g b step d p0 in
  if nonempty next.marking
  then Reference (profile_key g b step seed p next)
  else Constant FBot

(** val profile_row :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> nat -> row **)

let profile_row g b step seed p i =
  let d = nth i p seed in
  { name = i; rank = (colour d.state); rhs =
  (rhs_for g b d.marking (profile_child g b step seed p d)) }

(** val profile_rows :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> row list **)

let profile_rows g b step seed p =
  sort_rows (map (profile_row g b step seed p) (seq O (length p)))

(** val compiled_profile_value :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> formula **)

let compiled_profile_value g b step seed p =
  value (profile_rows g b step seed p) [] O

(** val is_greatest : formula -> bool **)

let is_greatest = function
| FNu _ -> true
| _ -> false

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

(** val terminal_step : equation list -> masking -> marked -> tree **)

let terminal_step g b s =
  let e = equation_at g s.site in
  let parent = raw_slots g b s in
  let ss = fun i -> propagate g b s i in
  let child = fun i -> raw_slots g b (ss i) in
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

(** val one : tree **)

let one =
  Leaf (ROne, (FOne :: []))

(** val full_step : equation list -> marked -> tree **)

let full_step g s =
  let e = equation_at g s.site in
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

(** val raw_mono :
    equation list -> (formula * formula) list -> formula -> formula -> formula
    -> marked -> tree -> tree **)

let raw_mono g b a p q s p0 =
  let pair = fun f ->
    let n = mask ((a, p) :: b) f in
    (n, (map_inst (mask_variable b a O f) p q p0))
  in
  let d = raw g ((a, q) :: b) s in
  reorder ((dual (raw g ((a, p) :: b) s)) :: (d :: []))
    (pack (raw_slots g ((a, q) :: b) s)
      (pair_slots (map pair (selected g s))))

(** val full_profile : system -> nat -> discovered_profile **)

let full_profile g root0 =
  discover_profile g root0 [] (fun _ q -> q) (whole g root0) (FixedMonitor
    true)

(** val full_env :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> (nat * formula) list **)

let full_env g b step seed p =
  tabulate (map (fun r -> r.name) (profile_rows g b step seed p)) (fun _ ->
    FOne)

(** val full_profile_bound : system -> nat -> arrow0 **)

let full_profile_bound g root0 =
  let p = full_profile g root0 in
  let rs =
    profile_rows g [] (fun _ q -> q) { marking = (whole g root0); state =
      (FixedMonitor true) } p
  in
  let x = fun r ->
    let d =
      nth r.name p { marking = (whole g root0); state = (FixedMonitor true) }
    in
    let i = d.marking.site in
    reflexive_partial_app_morphism (Obj.magic __)
      (reflexive_partial_app_morphism (Obj.magic __)
        (reflexive_proper
          (Obj.magic (fun x x0 x1 _ ->
            reflexive_eq_dom_reflexive (fun x2 x3 x4 _ ->
              reflexive_eq_dom_reflexive (fun x5 x6 x7 _ ->
                reflexive_eq_dom_reflexive
                  (flip_Reflexive (fun _ -> arrow_Reflexive)) x5 x6 x7)
                x2 x3 x4)
              x x0 x1))
          __)
        true __)
      FOne __
      (eval_expr r.rhs
        (valuation [] (tabulate (map (fun r0 -> r0.name) rs) (fun _ -> FOne))))
      (eval_expr
        (profile_row g [] (fun _ q -> q) { marking = (whole g root0); state =
          (FixedMonitor true) } p r.name).rhs
        (valuation [] (tabulate (map (fun r0 -> r0.name) rs) (fun _ -> FOne))))
      __
      (reorder
        (FBot :: ((eval_expr
                    (rhs_for g [] (whole g i)
                      (profile_child g [] (fun _ q -> q) { marking =
                        (whole g root0); state = (FixedMonitor true) } p d))
                    (app
                      (full_env g [] (fun _ q -> q) { marking =
                        (whole g root0); state = (FixedMonitor true) } p)
                      [])) :: []))
        (full_step g (whole g i)))
  in
  let x0 = O in
  simultaneous_bound true rs [] [] (fun _ -> FOne) (fun r _ -> x r) x0

(** val marked_at : marked -> nat -> bool **)

let marked_at s i =
  has_nat i s.slots

(** val terminal_profile :
    system -> nat -> masking -> marked -> discovered_profile **)

let terminal_profile g root0 b s =
  discover_profile g root0 b (fun _ q -> q) s (FixedMonitor false)

(** val terminal_candidate :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> nat -> formula **)

let terminal_candidate g b _ seed p k =
  raw g b (nth k p seed).marking

(** val terminal_candidates :
    equation list -> masking -> (letter -> monitor -> monitor) -> decoration
    -> discovered_profile -> (nat * formula) list **)

let terminal_candidates g b step seed p =
  tabulate (map (fun r -> r.name) (profile_rows g b step seed p))
    (terminal_candidate g b step seed p)

(** val terminal_profile_bound :
    system -> nat -> masking -> marked -> arrow0 **)

let terminal_profile_bound g root0 b s =
  let p = terminal_profile g root0 b s in
  let rs =
    profile_rows g b (fun _ q -> q) { marking = s; state = (FixedMonitor
      false) } p
  in
  let x = fun r ->
    let d = nth r.name p { marking = s; state = (FixedMonitor false) } in
    reflexive_partial_app_morphism (Obj.magic __)
      (reflexive_partial_app_morphism (Obj.magic __)
        (reflexive_proper
          (Obj.magic (fun x x0 x1 _ ->
            reflexive_eq_dom_reflexive (fun x2 x3 x4 _ ->
              reflexive_eq_dom_reflexive (fun x5 x6 x7 _ ->
                reflexive_eq_dom_reflexive
                  (flip_Reflexive (fun _ -> arrow_Reflexive)) x5 x6 x7)
                x2 x3 x4)
              x x0 x1))
          __)
        false __)
      (terminal_candidate g b (fun _ q -> q) { marking = s; state =
        (FixedMonitor false) } p r.name)
      __
      (eval_expr r.rhs
        (valuation []
          (tabulate (map (fun r0 -> r0.name) rs)
            (terminal_candidate g b (fun _ q -> q) { marking = s; state =
              (FixedMonitor false) } p))))
      (eval_expr
        (profile_row g b (fun _ q -> q) { marking = s; state = (FixedMonitor
          false) } p r.name).rhs
        (valuation []
          (tabulate (map (fun r0 -> r0.name) rs)
            (terminal_candidate g b (fun _ q -> q) { marking = s; state =
              (FixedMonitor false) } p))))
      __
      (reorder
        ((dual
           (eval_expr
             (rhs_for g b d.marking
               (profile_child g b (fun _ q -> q) { marking = s; state =
                 (FixedMonitor false) } p d))
             (terminal_candidates g b (fun _ q -> q) { marking = s; state =
               (FixedMonitor false) } p))) :: ((raw g b d.marking) :: []))
        (terminal_step g b d.marking))
  in
  let x0 = O in
  simultaneous_bound false rs [] []
    (terminal_candidate g b (fun _ q -> q) { marking = s; state =
      (FixedMonitor false) } p)
    (fun r _ -> x r) x0

(** val mixed_rows : row list **)

let mixed_rows =
  { name = O; rank = O; rhs = (EWith ((Constant FOne), (Reference (S
    O)))) } :: ({ name = (S O); rank = (S O); rhs = (EPlus ((Reference O),
    (Constant FBot))) } :: [])

(** val mixed_pin_proofs : tree list **)

let mixed_pin_proofs =
  let both = freeze_many_solution ((S O) :: []) mixed_rows [] in
  (fst both O) :: ((snd both O) :: ((fst both (S O)) :: ((snd both (S O)) :: [])))

(** val copy_key : nat -> nat **)

let copy_key k = match k with
| O -> k
| S n ->
  (match n with
   | O -> k
   | S n0 ->
     (match n0 with
      | O -> O
      | S n1 -> (match n1 with
                 | O -> S O
                 | S _ -> k)))

(** val copied_nu : copied_block **)

let copied_nu =
  { original_block = ({ name = O; rank = O; rhs = (EWith ((Constant FOne),
    (Reference (S O)))) } :: []); duplicate_block = ({ name = O; rank = O;
    rhs = (EWith ((Constant FOne), (Reference (S (S (S O)))))) } :: ({ name =
    (S (S O)); rank = O; rhs = (EWith ((Constant FOne), (Reference (S
    O)))) } :: [])); greatest_block = true }

(** val copied_mu : copied_block **)

let copied_mu =
  { original_block = ({ name = (S O); rank = (S O); rhs = (EPlus ((Reference
    O), (Constant FBot))) } :: []); duplicate_block = ({ name = (S O); rank =
    (S O); rhs = (EPlus ((Reference (S (S O))), (Constant
    FBot))) } :: ({ name = (S (S (S O))); rank = (S O); rhs = (EPlus
    ((Reference O), (Constant FBot))) } :: [])); greatest_block = false }

(** val mixed_copy_proofs : tree list **)

let mixed_copy_proofs =
  let bs = copied_nu :: (copied_mu :: []) in
  let both = copy_solutions copy_key bs [] [] in
  flat_map (fun k -> (fst both k) :: ((snd both k) :: [])) (O :: ((S O) :: ((S
    (S O)) :: ((S (S (S O))) :: []))))

(** val loop_port : port **)

let loop_port =
  { source = O; index = (S O); target = O }

(** val loop_present : nat -> nat -> bool **)

let loop_present v r =
  (&&) (Nat.eqb v O) (Nat.eqb r O)

(** val loop_arena : arena **)

let loop_arena =
  { ports = (loop_port :: []); roles = (O :: []); present = loop_present;
    continues = (fun _ _ -> true); priority = (fun _ _ -> O) }

(** val loop_rows : nat -> row list **)

let loop_rows r =
  if Nat.eqb r O
  then { name = O; rank = O; rhs = (EWith ((Constant FOne), (Reference
         O))) } :: []
  else []

(** val loop_data : arena_rows **)

let loop_data =
  { arena_nodes = (O :: []); role_rows = loop_rows }

(** val loop_local :
    nat -> (nat -> formula table0) -> (port -> __ -> __ -> derivation) ->
    (port -> nat -> __ -> __ -> __ -> __ -> arrow0) -> local_goal **)

let loop_local _ vals prem _ =
  with_derivation FOne (at_value (vals O) O) [] (Leaf (ROne, (FOne :: [])))
    (prem loop_port __ __)

(** val loop_replay_proof : tree **)

let loop_replay_proof =
  replay_witness loop_arena loop_data (fun x _ x0 _ -> loop_local x x0) O

(** val nu_example : formula **)

let nu_example =
  FNu (FWith (FOne, (FVar O)))

(** val nu_equations : equation list **)

let nu_equations =
  { lhs = (nu_example :: []); label = CNu; children = ((S
    O) :: []) } :: ({ lhs = ((FWith (FOne, nu_example)) :: []); label = (CFin
    RWith); children = ((S (S O)) :: (O :: [])) } :: ({ lhs = (FOne :: []);
    label = (CFin ROne); children = [] } :: []))

(** val profile_example_proofs : tree list **)

let profile_example_proofs =
  (full_profile_bound nu_equations O) :: ((terminal_profile_bound nu_equations
                                            O ((nu_example, FOne) :: [])
                                            (whole nu_equations O)) :: [])

(** val endsequent : equation list -> nat -> sequent **)

let endsequent g i =
  (equation_at g i).lhs

type transfer_witnesses =
  masking -> formula -> formula list -> formula -> marked -> __ -> __ -> __ ->
  arrow0 -> (nat -> __ -> arrow0) -> arrow0

type upper_terminal = masking -> marked -> __ -> __ -> __ -> arrow0

(** val arrow_join :
    'a1 list -> ('a1 -> formula) -> formula -> ('a1 -> __ -> arrow0) -> arrow0 **)

let rec arrow_join xs f a p =
  match xs with
  | [] -> Leaf (RTop, (FTop :: (a :: [])))
  | a0 :: l0 ->
    (match l0 with
     | [] -> p a0 __
     | x :: l ->
       let a1 = p a0 __ in
       let a2 = arrow_join l0 f a (fun j _ -> p j __) in
       let b = dual (f a0) in
       let c = dual (join_list (map f (x :: l))) in
       reorder ((FWith (b, c)) :: (a :: [])) (intro_with b c a1 a2))

(** val arrow_join_entry : formula list -> nat -> formula -> arrow0 **)

let arrow_join_entry fs i _ =
  join_inj fs i

(** val arrow_mask :
    system -> nat -> masking -> formula -> marked -> formula -> formula ->
    arrow0 -> arrow0 **)

let arrow_mask g _ b a s p q p0 =
  raw_mono g b a p q s p0

(** val arrow_nu : formula -> formula -> arrow0 -> arrow0 **)

let arrow_nu =
  coind_tree

(** val arrow_body : formula -> formula -> formula -> arrow0 -> arrow0 **)

let arrow_body =
  map_inst

(** val build_upper :
    system -> nat -> (masking -> marked -> formula) -> upper_terminal ->
    transfer_witnesses -> formula list -> masking -> marked -> arrow0 **)

let rec build_upper g root0 v terminal transfer todo b s =
  match todo with
  | [] -> terminal b s __ __ __
  | a :: l0 ->
    let next = fun p t ->
      build_upper g root0 v terminal transfer l0 ((a, p) :: b) t
    in
    let finish = fun p t lift birth ->
      arrow_trans (v b t) (v ((a, p) :: b) t) (raw g ((a, p) :: b) t)
        (transfer b a l0 p t __ __ __ lift birth) (next p t)
    in
    (match a with
     | FMu body ->
       let f = mask b body in
       let a0 = FMu f in
       finish a0 s (arrow_id a0) (fun i _ ->
         arrow_trans (v (((FMu body), a0) :: b) (one_slot i))
           (raw g (((FMu body), a0) :: b) (one_slot i)) a0
           (next a0 (one_slot i)) (snd (unfold_pair a0)))
     | FNu body ->
       let f = mask b body in
       let a0 = FNu f in
       let sites = body_sites g (FNu body) in
       let ss = a0 :: (map (fun i -> v b (one_slot i)) sites) in
       let p = join_list ss in
       let lift = arrow_join_entry ss O a0 in
       let birth = fun i ->
         arrow_join_entry ss (S (position Nat.eq_dec i sites))
           (v b (one_slot i))
       in
       let body0 =
         let items = None :: (map (fun x -> Some x) sites) in
         let part = fun i ->
           match i with
           | Some i0 -> v b (one_slot i0)
           | None -> a0
         in
         arrow_join items part (inst f p) (fun x _ ->
           match x with
           | Some n -> finish p (one_slot n) lift (fun i _ -> birth i)
           | None ->
             arrow_trans (part None) (inst f (binder true f)) (inst f p)
               (fst (unfold_pair a0)) (arrow_body f (binder true f) p lift))
       in
       let bound = arrow_nu f p body0 in
       arrow_trans (v b s) (raw g (((FNu body), p) :: b) s)
         (raw g (((FNu body), a0) :: b) s)
         (finish p s lift (fun i _ -> birth i))
         (arrow_mask g root0 b (FNu body) s p a0 bound)
     | _ -> assert false (* absurd case *))

(** val pack_derivation :
    formula list -> formula list -> derivation -> derivation **)

let pack_derivation fs _ p =
  pack fs p

(** val identity_slots : sequent -> derivation **)

let identity_slots =
  par_identity

(** val partition_slots :
    (nat -> nat option) -> nat list -> nat -> nat list **)

let partition_slots owner slots0 r =
  filter (fun i -> match owner i with
                   | Some k -> Nat.eqb k r
                   | None -> false)
    slots0

(** val rewrite_partition :
    nat list -> (nat -> nat list) -> (nat -> formula) -> (nat -> nat ->
    formula) -> formula list -> (nat -> nat -> __ -> __ -> arrow0) ->
    derivation -> derivation **)

let rec rewrite_partition groups slots0 f h g p h0 =
  match groups with
  | [] -> h0
  | a :: l0 ->
    exchange_derivation
      (app (flat_map (fun r -> map (h r) (slots0 r)) l0)
        (app (map (h a) (slots0 a)) g))
      (app
        (app (map (h a) (slots0 a))
          (flat_map (fun r -> map (h r) (slots0 r)) l0))
        g)
      (rewrite_partition l0 slots0 f h (app (map (h a) (slots0 a)) g)
        (fun j i _ _ -> p j i __ __)
        (exchange_derivation
          (app (map (h a) (slots0 a))
            (app (flat_map (fun j -> map f (slots0 j)) l0) g))
          (app (flat_map (fun r -> map f (slots0 r)) l0)
            (app (map (h a) (slots0 a)) g))
          (rewrite_derivations (slots0 a) f (h a)
            (app (flat_map (fun j -> map f (slots0 j)) l0) g) (fun i _ ->
            p a i __ __) h0)))

(** val pack_groups :
    sequent list -> formula list -> derivation -> derivation **)

let rec pack_groups l g h =
  match l with
  | [] -> h
  | a :: l0 ->
    exchange_derivation (app (map par_list l0) ((par_list a) :: g))
      ((par_list a) :: (app (map par_list l0) g))
      (pack_groups l0 ((par_list a) :: g)
        (exchange_derivation ((par_list a) :: (app (concat l0) g))
          (app (concat l0) ((par_list a) :: g))
          (pack_derivation a (app (concat l0) g) h)))

(** val port_leaf :
    nat list -> nat list -> (nat -> nat option) -> (nat -> formula) -> (nat ->
    nat -> formula) -> (nat -> nat -> __ -> __ -> arrow0) -> derivation **)

let port_leaf slots0 roles0 owner f h lift =
  let before = map f slots0 in
  let d = dual (par_list before) in
  let by_role = partition_slots owner slots0 in
  let groups = map (fun r -> map (h r) (by_role r)) roles0 in
  exchange_derivation (app (map par_list groups) (d :: []))
    (d :: (map (fun r -> par_list (map (h r) (by_role r))) roles0))
    (pack_groups groups (d :: [])
      (rewrite_partition roles0 by_role f h (d :: []) lift
        (exchange_derivation (d :: before)
          (app (flat_map (fun r -> map f (by_role r)) roles0) (d :: []))
          (identity_slots before))))

(** val pad_roles :
    'a1 list -> ('a1 -> bool) -> ('a1 -> formula) -> formula list ->
    derivation -> derivation **)

let rec pad_roles roles0 kept f g h =
  match roles0 with
  | [] -> h
  | a :: l0 ->
    let b = kept a in
    if b
    then exchange_derivation
           (app (map (fun r -> if kept r then f r else FBot) l0) ((f a) :: g))
           (app ((f a) :: (map (fun r -> if kept r then f r else FBot) l0)) g)
           (pad_roles l0 kept f ((f a) :: g)
             (exchange_derivation ((f a) :: (app (map f (filter kept l0)) g))
               (app (map f (filter kept l0)) ((f a) :: g)) h))
    else derive_bot
           (let rec app0 l m =
              match l with
              | [] -> m
              | a0 :: l1 -> a0 :: (app0 l1 m)
            in app0 (map (fun r -> if kept r then f r else FBot) l0) g)
           (pad_roles l0 kept f g h)

(** val all_blocked : equation list -> masking -> bool **)

let all_blocked g b =
  forallb (fun a -> existsb (formula_eqb a) (keys b)) (binder_order g)

(** val test_mode :
    equation list -> nat -> masking -> marked -> bool option **)

let test_mode g root0 b s =
  if all_blocked g b
  then Some false
  else (match b with
        | [] -> if marked_dec s (whole g root0) then Some true else None
        | _ :: _ -> None)

(** val active_test : equation list -> masking -> marked -> buchi **)

let active_test g b s =
  trace_buchi g (keys b) s.slots

(** val profile_seed :
    equation list -> nat -> masking -> marked -> monitor **)

let profile_seed g root0 b s =
  match test_mode g root0 b s with
  | Some b0 -> FixedMonitor b0
  | None -> initial (active_test g b s)

(** val profile_advance :
    equation list -> nat -> masking -> marked -> letter -> monitor -> monitor **)

let profile_advance g root0 b s =
  match test_mode g root0 b s with
  | Some _ -> (fun _ q -> q)
  | None -> piterman_step (active_test g b s)

(** val legal_mark_dec : equation list -> marked -> bool **)

let legal_mark_dec g s =
  let b = Nat.ltb s.site (length g) in
  if b
  then let all = seq O (length (source_seq g s)) in
       list_eq_dec Nat.eq_dec (filter (fun i -> has_nat i s.slots) all)
         s.slots
  else false

(** val simulation_profile :
    system -> nat -> masking -> marked -> discovered_profile **)

let simulation_profile g root0 b s =
  discover_profile g root0 b (profile_advance g root0 b s) s
    (profile_seed g root0 b s)

(** val simulation_value : system -> nat -> masking -> marked -> formula **)

let simulation_value g root0 b s =
  if legal_mark_dec g s
  then compiled_profile_value g b (profile_advance g root0 b s) { marking = s;
         state = (profile_seed g root0 b s) } (simulation_profile g root0 b s)
  else FZero

(** val simulation_terminal : system -> nat -> masking -> marked -> arrow0 **)

let simulation_terminal g root0 b s =
  let s0 = legal_mark_dec g s in
  if s0
  then terminal_profile_bound g root0 b s
  else assert false (* absurd case *)

(** val simulation_full : system -> nat -> arrow0 **)

let simulation_full g root0 =
  let s = legal_mark_dec g (whole g root0) in
  if s
  then let s0 = marked_dec (whole g root0) (whole g root0) in
       if s0
       then full_profile_bound g root0
       else assert false (* absurd case *)
  else assert false (* absurd case *)

(** val assemble_witness :
    system -> nat -> transfer_witnesses -> derivation **)

let assemble_witness g root0 transfer =
  let s = whole g root0 in
  let v = simulation_value g root0 in
  let upper =
    build_upper g root0 v (fun x x0 _ _ _ -> simulation_terminal g root0 x x0)
      transfer (binder_order g) [] s
  in
  let both =
    arrow_trans FOne (simulation_value g root0 [] (whole g root0))
      (raw g [] s) (simulation_full g root0) upper
  in
  let g0 = endsequent g root0 in
  let d =
    rewrite_derivation FOne (par_list g0) [] both (Leaf (ROne, (FOne :: [])))
  in
  unpack g0 d

type profile_chart = { chart_mask : masking; chart_start : marked;
                       chart_seed : monitor;
                       chart_transition : (letter -> monitor -> monitor);
                       chart_data : discovered_profile }

(** val chart_vertices : system -> profile_chart -> decoration list **)

let chart_vertices _ c =
  c.chart_data

(** val chart_count : system -> profile_chart -> nat **)

let chart_count g c =
  length (chart_vertices g c)

(** val chart_state : system -> profile_chart -> nat -> decoration **)

let chart_state g c k =
  nth k (chart_vertices g c) { marking = c.chart_start; state = c.chart_seed }

(** val chart_mark : system -> profile_chart -> nat -> marked **)

let chart_mark g c k =
  (chart_state g c k).marking

(** val chart_go : system -> profile_chart -> nat -> nat -> nat **)

let chart_go g c k p =
  profile_key g c.chart_mask c.chart_transition { marking = c.chart_start;
    state = c.chart_seed } c.chart_data
    (step_decoration g c.chart_mask c.chart_transition (chart_state g c k) p)

(** val chart_rows : system -> profile_chart -> row list **)

let chart_rows g c =
  profile_rows g c.chart_mask c.chart_transition { marking = c.chart_start;
    state = c.chart_seed } c.chart_data

(** val chart_value : system -> profile_chart -> nat -> formula **)

let chart_value g c k =
  value (chart_rows g c) [] k

(** val chart_colour : system -> profile_chart -> nat -> nat **)

let chart_colour g c k =
  colour (chart_state g c k).state

(** val make_chart : system -> nat -> masking -> marked -> profile_chart **)

let make_chart g root0 b s =
  let p = simulation_profile g root0 b s in
  { chart_mask = b; chart_start = s; chart_seed = (profile_seed g root0 b s);
  chart_transition = (profile_advance g root0 b s); chart_data = p }

(** val comparison_origins : equation list -> formula -> nat list **)

let comparison_origins g a =
  O :: (map (fun x -> S x) (body_sites g a))

(** val origin_policy : masking -> formula -> formula -> nat -> masking **)

let origin_policy b a p t =
  if (&&) (is_greatest a) (negb (Nat.eqb t O)) then b else (a, p) :: b

(** val make_origin_chart :
    system -> nat -> masking -> formula -> formula -> marked -> nat ->
    profile_chart **)

let make_origin_chart g root0 b a p s = function
| O -> make_chart g root0 (origin_policy b a p O) s
| S n ->
  let s0 = in_dec Nat.eq_dec n (body_sites g a) in
  if s0
  then make_chart g root0 (origin_policy b a p (S n)) (one_slot n)
  else make_chart g root0 (origin_policy b a p O) s

(** val colour_at : nat option list -> nat -> nat option **)

let colour_at owners i =
  nth i owners None

(** val pool : nat -> nat list **)

let pool capacity =
  seq (S O) capacity

(** val colours_used : nat option list -> nat list **)

let colours_used owners =
  flat_map (fun k -> match k with
                     | Some r -> r :: []
                     | None -> []) owners

(** val available : nat -> nat option list -> nat option **)

let available capacity owners =
  find (fun r -> negb (has_nat r (colours_used owners))) (pool capacity)

(** val inherited_colour :
    equation -> nat -> nat option list -> (nat -> nat -> bool) -> nat -> nat
    option **)

let inherited_colour e p owners stops i =
  match cyclic_parent e p i with
  | Some j ->
    (match colour_at owners j with
     | Some r -> if stops j r then None else Some r
     | None -> None)
  | None -> None

(** val inherit_vector :
    equation -> nat -> nat -> nat option list -> (nat -> nat -> bool) -> nat
    option list **)

let inherit_vector e p width owners stops =
  map (inherited_colour e p owners stops) (seq O width)

(** val add_newborn :
    nat -> nat option list -> bool -> nat option list * nat option **)

let add_newborn capacity inherited = function
| true ->
  (match inherited with
   | [] -> (inherited, None)
   | y :: tail ->
     (match y with
      | Some _ -> (inherited, None)
      | None ->
        (match available capacity inherited with
         | Some role -> (((Some role) :: tail), (Some role))
         | None -> (inherited, None))))
| false -> (inherited, None)

(** val node_of : equation list -> marked -> equation **)

let node_of g s =
  equation_at g s.site

(** val next_site : equation list -> marked -> nat -> nat **)

let next_site g s p =
  follow_port g { letter_node = s.site; letter_port = p }

(** val next_width : equation list -> marked -> nat -> nat **)

let next_width g s p =
  length (equation_at g (next_site g s p)).lhs

(** val new_stop :
    equation list -> masking -> formula -> formula -> marked -> (nat -> bool)
    -> nat -> nat -> bool **)

let new_stop g b a p s old j r =
  (&&) (blocked (keys (if old r then b else (a, p) :: b)) (node_of g s))
    (Nat.eqb j O)

(** val crosses_here :
    equation list -> formula -> marked -> nat option list -> (nat -> bool) ->
    bool **)

let crosses_here g a s owners old =
  match unfolded (node_of g s) with
  | Some f ->
    (match colour_at owners O with
     | Some r -> (&&) (formula_eqb a f) (negb (old r))
     | None -> false)
  | None -> false

(** val new_vector :
    equation list -> masking -> formula -> formula -> marked -> nat -> nat
    option list -> (nat -> bool) -> nat option list **)

let new_vector g b a p s p0 owners old =
  inherit_vector (node_of g s) p0 (next_width g s p0) owners
    (new_stop g b a p s old)

(** val advance_colours :
    equation list -> masking -> formula -> formula -> marked -> nat -> nat
    option list -> (nat -> bool) -> nat option list * nat option **)

let advance_colours g b a p s p0 owners old =
  add_newborn (max_width g) (new_vector g b a p s p0 owners old)
    (crosses_here g a s owners old)

type comparison_setup = { before_mask : masking; introduced : formula;
                          proposed : formula; entry_mark : marked;
                          negative_chart : profile_chart;
                          positive_chart : (nat -> profile_chart) }

(** val make_setup :
    system -> nat -> masking -> formula -> formula -> marked ->
    comparison_setup **)

let make_setup g root0 b a p s =
  { before_mask = b; introduced = a; proposed = p; entry_mark = s;
    negative_chart = (make_chart g root0 b s); positive_chart = (fun t ->
    make_origin_chart g root0 b a p s t) }

type tagged_state = { neg_index : nat; colours : nat option list;
                      tracks : (nat * nat) table0 }

(** val tagged_state_dec : tagged_state -> tagged_state -> bool **)

let tagged_state_dec x y =
  let { neg_index = neg_index0; colours = colours0; tracks = tracks0 } = x in
  let { neg_index = neg_index1; colours = colours1; tracks = tracks1 } = y in
  if Nat.eq_dec neg_index0 neg_index1
  then if list_eq_dec (fun x0 y0 ->
            match x0 with
            | Some a ->
              (match y0 with
               | Some n -> Nat.eq_dec a n
               | None -> false)
            | None -> (match y0 with
                       | Some _ -> false
                       | None -> true))
            colours0 colours1
       then list_eq_dec (fun x0 y0 ->
              let (a, b) = x0 in
              let (n, p) = y0 in
              if Nat.eq_dec a n
              then let (a0, b0) = b in
                   let (n0, n1) = p in
                   if Nat.eq_dec a0 n0 then Nat.eq_dec b0 n1 else false
              else false) tracks0 tracks1
       else false
  else false

(** val track_table :
    nat list -> (nat -> nat * nat) -> (nat * (nat * nat)) list **)

let track_table ks f =
  map (fun k -> (k, (f k))) ks

(** val track_at : tagged_state -> nat -> nat * nat **)

let track_at v r =
  get (O, O) v.tracks r

(** val track_origin : tagged_state -> nat -> nat **)

let track_origin v r =
  fst (track_at v r)

(** val track_index : tagged_state -> nat -> nat **)

let track_index v r =
  snd (track_at v r)

(** val positive_names : equation list -> tagged_state -> nat list **)

let positive_names g v =
  filter (fun r -> has_nat r (colours_used v.colours)) (pool (max_width g))

(** val tags_from : equation list -> marked -> nat option list **)

let tags_from g s =
  map (fun i -> if marked_at s i then Some (S O) else None)
    (seq O (length (source_seq g s)))

(** val left_mark : system -> comparison_setup -> tagged_state -> marked **)

let left_mark g config v =
  chart_mark g config.negative_chart v.neg_index

(** val right_chart :
    system -> comparison_setup -> tagged_state -> nat -> profile_chart **)

let right_chart _ config v r =
  config.positive_chart (track_origin v r)

(** val right_mark :
    system -> comparison_setup -> tagged_state -> nat -> marked **)

let right_mark g config v r =
  chart_mark g (right_chart g config v r) (track_index v r)

(** val follows_old :
    system -> comparison_setup -> tagged_state -> nat -> bool **)

let follows_old _ config v r =
  (&&) (is_greatest config.introduced) (negb (Nat.eqb (track_origin v r) O))

(** val compare_ports :
    system -> comparison_setup -> tagged_state -> nat list **)

let compare_ports g config v =
  if nonempty (left_mark g config v)
  then ports_at g (left_mark g config v)
  else []

(** val state_entry : system -> comparison_setup -> tagged_state **)

let state_entry g config =
  let v = { neg_index = O; colours = (tags_from g config.entry_mark); tracks =
    [] }
  in
  { neg_index = O; colours = v.colours; tracks =
  (track_table (positive_names g v) (fun _ -> (O, O))) }

(** val steps_tags :
    system -> comparison_setup -> tagged_state -> nat -> nat option list * nat
    option **)

let steps_tags g config v p =
  advance_colours g config.before_mask config.introduced config.proposed
    (left_mark g config v) p v.colours (follows_old g config v)

(** val advanced_left :
    system -> comparison_setup -> tagged_state -> nat -> nat **)

let advanced_left g config v p =
  chart_go g config.negative_chart v.neg_index p

(** val born_colour :
    system -> comparison_setup -> tagged_state -> nat -> nat -> bool **)

let born_colour g config v p r =
  match snd (steps_tags g config v p) with
  | Some c -> Nat.eqb c r
  | None -> false

(** val next_track :
    system -> comparison_setup -> tagged_state -> nat -> nat -> nat * nat **)

let next_track g config v p r =
  if born_colour g config v p r
  then ((S
         (chart_mark g config.negative_chart (advanced_left g config v p)).site),
         O)
  else ((track_origin v r),
         (chart_go g (right_chart g config v r) (track_index v r) p))

(** val advanced_state :
    system -> comparison_setup -> tagged_state -> nat -> tagged_state **)

let advanced_state g config v p =
  let v' = { neg_index = (advanced_left g config v p); colours =
    (fst (steps_tags g config v p)); tracks = [] }
  in
  { neg_index = v'.neg_index; colours = v'.colours; tracks =
  (track_table (positive_names g v') (next_track g config v p)) }

(** val compare_successors :
    system -> comparison_setup -> tagged_state -> tagged_state list **)

let compare_successors g config v =
  map (advanced_state g config v) (compare_ports g config v)

(** val indexed_comparison :
    system -> comparison_setup -> nat -> tagged_state list **)

let indexed_comparison g c _ =
  discover tagged_state_dec (compare_successors g c) (state_entry g c)

(** val refine_rank : nat -> nat -> nat -> nat **)

let refine_rank width rank0 v =
  add (mul rank0 (add (mul (S (S O)) width) (S O))) (mul (S (S O)) v)

(** val refined_arena : nat -> arena -> arena **)

let refined_arena width a =
  { ports = a.ports; roles = a.roles; present = a.present; continues =
    a.continues; priority = (fun v r ->
    refine_rank width (a.priority v r) v) }

(** val pair_nat_dec : (nat * nat) -> (nat * nat) -> bool **)

let pair_nat_dec x y =
  let (a, b) = x in
  let (n, n0) = y in if Nat.eq_dec a n then Nat.eq_dec b n0 else false

type comparison_graph =
  tagged_state list
  (* singleton inductive, whose constructor was CompareGraph *)

(** val make_comparison_graph :
    system -> comparison_setup -> nat -> comparison_graph **)

let make_comparison_graph =
  indexed_comparison

(** val vertex_names :
    system -> comparison_setup -> comparison_graph -> nat list **)

let vertex_names _ _ graph =
  seq O (length graph)

(** val at_vertex :
    system -> comparison_setup -> comparison_graph -> nat -> tagged_state **)

let at_vertex g c graph v =
  nth v graph (state_entry g c)

(** val vertex_key :
    system -> comparison_setup -> comparison_graph -> tagged_state -> nat **)

let vertex_key _ _ graph v =
  position tagged_state_dec v graph

(** val role_pairs : system -> comparison_setup -> (nat * nat) list **)

let role_pairs g c =
  (O,
    O) :: (list_prod (pool (max_width g)) (comparison_origins g c.introduced))

(** val role_names : system -> comparison_setup -> nat list **)

let role_names g c =
  seq O (length (role_pairs g c))

(** val role_pair : system -> comparison_setup -> nat -> nat * nat **)

let role_pair g c r =
  nth r (role_pairs g c) (O, O)

(** val pair_key : system -> comparison_setup -> (nat * nat) -> nat **)

let pair_key g c p =
  position pair_nat_dec p (role_pairs g c)

(** val positive_key :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat **)

let positive_key g c graph v c0 =
  pair_key g c (c0, (track_origin (at_vertex g c graph v) c0))

(** val move_target :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat **)

let move_target g c graph v p =
  vertex_key g c graph (advanced_state g c (at_vertex g c graph v) p)

(** val numbered_ports :
    system -> comparison_setup -> comparison_graph -> port list **)

let numbered_ports g c graph =
  flat_map (fun v ->
    map (fun p -> { source = v; index = p; target =
      (move_target g c graph v p) })
      (compare_ports g c (at_vertex g c graph v)))
    (vertex_names g c graph)

(** val role_present :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> bool **)

let role_present g c graph v r =
  (&&) (Nat.ltb v (length graph))
    (if Nat.eqb r O
     then true
     else (match nth_error (role_pairs g c) r with
           | Some p ->
             let (c0, t) = p in
             (&&) (has_nat c0 (positive_names g (at_vertex g c graph v)))
               (Nat.eqb (track_origin (at_vertex g c graph v) c0) t)
           | None -> false))

(** val role_continue :
    system -> comparison_setup -> comparison_graph -> nat -> port -> bool **)

let role_continue g c graph r e =
  (&&) (role_present g c graph e.target r)
    (if Nat.eqb r O
     then nonempty (left_mark g c (at_vertex g c graph e.target))
     else negb
            (born_colour g c (at_vertex g c graph e.source) e.index
              (fst (role_pair g c r))))

(** val canonical_chart :
    system -> comparison_setup -> nat -> profile_chart **)

let canonical_chart g c r =
  if Nat.eqb r O
  then c.negative_chart
  else c.positive_chart (snd (role_pair g c r))

(** val canonical_index :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat **)

let canonical_index g c graph v r =
  if Nat.eqb r O
  then (at_vertex g c graph v).neg_index
  else track_index (at_vertex g c graph v) (fst (role_pair g c r))

(** val unrefined_priority :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat **)

let unrefined_priority g c graph v r =
  let c0 =
    chart_colour g (canonical_chart g c r) (canonical_index g c graph v r)
  in
  if Nat.eqb r O then S c0 else c0

(** val comparison_arena :
    system -> comparison_setup -> comparison_graph -> arena **)

let comparison_arena g c graph =
  { ports = (numbered_ports g c graph); roles = (role_names g c); present =
    (role_present g c graph); continues = (role_continue g c graph);
    priority = (unrefined_priority g c graph) }

(** val strict_arena :
    system -> comparison_setup -> comparison_graph -> arena **)

let strict_arena g c graph =
  refined_arena (length graph) (comparison_arena g c graph)

(** val edge_for :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> port **)

let edge_for g c graph v p =
  { source = v; index = p; target = (move_target g c graph v p) }

(** val row_operand :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat ->
    expr **)

let row_operand g c graph v r p =
  if role_continue g c graph r (edge_for g c graph v p)
  then Reference (move_target g c graph v p)
  else Constant FBot

(** val row_projection :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat **)

let row_projection g c graph r v =
  if role_present g c graph v r
  then canonical_index g c graph v r
  else chart_count g (canonical_chart g c r)

(** val at_rank : nat -> row list -> row list **)

let at_rank p =
  filter (fun r -> Nat.eqb r.rank p)

(** val key_copy : nat -> (nat -> nat) -> (nat -> expr) -> nat -> row **)

let key_copy width priority0 body v =
  { name = v; rank = (refine_rank width (priority0 v) v); rhs = (body v) }

(** val allowed : (nat -> nat) -> (nat -> bool) -> nat -> nat -> bool **)

let allowed priority0 kept p v =
  (&&) (kept v) (Nat.eqb (priority0 v) p)

(** val copies_of :
    nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> nat -> row list **)

let copies_of width priority0 kept body p =
  map (key_copy width priority0 body)
    (filter (allowed priority0 kept p) (seq O width))

(** val copies_on :
    nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> nat list -> row
    list **)

let copies_on width priority0 kept body ps =
  flat_map (copies_of width priority0 kept body) ps

(** val all_copied :
    nat -> nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list **)

let all_copied width cap priority0 kept body =
  copies_on width priority0 kept body (seq O cap)

(** val copy_bucket :
    nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list -> (nat
    -> nat) -> nat -> copied_block **)

let copy_bucket width priority0 kept body original _ p =
  { original_block = (at_rank p original); duplicate_block =
    (copies_of width priority0 kept body p); greatest_block = (Nat.even p) }

(** val compare_grouped_copy :
    nat -> nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list
    -> (nat -> nat) -> copyEquivalence **)

let compare_grouped_copy width cap priority0 kept body original pi =
  let bs = map (copy_bucket width priority0 kept body original pi) (seq O cap)
  in
  copy_solutions pi bs [] []

(** val dual_row : row -> row **)

let dual_row r =
  { name = r.name; rank = (S r.rank); rhs = (dual_expr r.rhs) }

(** val source_rows : system -> comparison_setup -> nat -> row list **)

let source_rows g c r =
  let rows = chart_rows g (canonical_chart g c r) in
  if Nat.eqb r O then map dual_row rows else rows

(** val role_width : system -> comparison_setup -> comparison_graph -> nat **)

let role_width _ _ =
  length

(** val priority_cap : system -> comparison_setup -> nat -> nat **)

let priority_cap g c r =
  S (fold_right Nat.max O (map (fun r0 -> r0.rank) (source_rows g c r)))

(** val rhs_base :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> expr **)

let rhs_base g c graph v r =
  rhs_for g (canonical_chart g c r).chart_mask
    (chart_mark g (canonical_chart g c r) (canonical_index g c graph v r))
    (row_operand g c graph v r)

(** val rhs_copy :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> expr **)

let rhs_copy g c graph r v =
  if Nat.eqb r O
  then dual_expr (rhs_base g c graph v r)
  else rhs_base g c graph v r

(** val keep_row :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> bool **)

let keep_row g c graph r v =
  role_present g c graph v r

(** val copied_role_rows :
    system -> comparison_setup -> comparison_graph -> nat -> row list **)

let copied_role_rows g c graph r =
  all_copied (role_width g c graph) (priority_cap g c r) (fun v ->
    unrefined_priority g c graph v r) (keep_row g c graph r)
    (rhs_copy g c graph r)

(** val compare_role :
    system -> comparison_setup -> comparison_graph -> nat -> nat ->
    copyEquivalence **)

let compare_role g c graph _ r =
  compare_grouped_copy (role_width g c graph) (priority_cap g c r) (fun v ->
    unrefined_priority g c graph v r) (keep_row g c graph r)
    (rhs_copy g c graph r) (source_rows g c r) (row_projection g c graph r)

(** val row_arena_data :
    system -> comparison_setup -> comparison_graph -> nat -> arena_rows **)

let row_arena_data g c graph _ =
  { arena_nodes = (vertex_names g c graph); role_rows =
    (copied_role_rows g c graph) }

(** val true_chart_value :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> formula **)

let true_chart_value g c graph v r =
  let x =
    chart_value g (canonical_chart g c r) (canonical_index g c graph v r)
  in
  if Nat.eqb r O then dual x else x

(** val base_to_chart :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat ->
    arrow0 **)

let base_to_chart g c graph root0 v r =
  snd (compare_role g c graph root0 r) v

(** val sides_at :
    system -> comparison_setup -> comparison_graph -> nat -> nat list **)

let sides_at g c graph v =
  positive_names g (at_vertex g c graph v)

(** val roles_at :
    system -> comparison_setup -> comparison_graph -> nat -> nat list **)

let roles_at g c graph v =
  O :: (map (positive_key g c graph v) (sides_at g c graph v))

(** val vals_at : (nat -> formula table0) -> nat -> nat -> formula **)

let vals_at vals v r =
  at_value (vals r) v

(** val kept_input :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat ->
    bool **)

let kept_input g c graph v p c0 =
  role_continue g c graph (positive_key g c graph v c0)
    (edge_for g c graph v p)

(** val no_fresh :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat ->
    bool **)

let no_fresh g c graph v p c0 =
  negb (born_colour g c (at_vertex g c graph v) p c0)

(** val left_piece :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat -> formula **)

let left_piece g c graph vals v p =
  if role_continue g c graph O (edge_for g c graph v p)
  then vals_at vals (move_target g c graph v p) O
  else FOne

(** val right_piece :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat -> nat -> formula **)

let right_piece g c graph vals v p c0 =
  if kept_input g c graph v p c0
  then vals_at vals (move_target g c graph v p) (positive_key g c graph v c0)
  else FBot

(** val fresh_piece :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat -> formula list **)

let fresh_piece g c graph vals v p =
  match snd (steps_tags g c (at_vertex g c graph v) p) with
  | Some c0 ->
    (vals_at vals (move_target g c graph v p)
      (positive_key g c graph (move_target g c graph v p) c0)) :: []
  | None -> []

type premise_at = derivation

(** val padded_premise :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> nat -> premise_at -> derivation **)

let padded_premise g c graph _ vals v p d =
  let j = move_target g c graph v p in
  let b = nonempty (left_mark g c (at_vertex g c graph j)) in
  if b
  then exchange_derivation
         (app (map (right_piece g c graph vals v p) (sides_at g c graph v))
           ((vals_at vals j O) :: (fresh_piece g c graph vals v p)))
         ((vals_at vals j O) :: (app
                                  (map (right_piece g c graph vals v p)
                                    (sides_at g c graph v))
                                  (fresh_piece g c graph vals v p)))
         (pad_roles (sides_at g c graph v) (kept_input g c graph v p)
           (fun r ->
           vals_at vals (move_target g c graph v p)
             (positive_key g c graph v r))
           ((vals_at vals j O) :: (fresh_piece g c graph vals v p))
           (let live = filter (no_fresh g c graph v p) (sides_at g c graph j)
            in
            let use' = fun c0 -> vals_at vals j (positive_key g c graph j c0)
            in
            exchange_derivation
              (app (map use' live)
                ((vals_at vals j O) :: (fresh_piece g c graph vals v p)))
              (app
                (map (fun r ->
                  vals_at vals (move_target g c graph v p)
                    (positive_key g c graph v r))
                  (filter (kept_input g c graph v p) (sides_at g c graph v)))
                ((vals_at vals j O) :: (fresh_piece g c graph vals v p)))
              (exchange_derivation
                ((vals_at vals j O) :: (app (map use' live)
                                         (fresh_piece g c graph vals v p)))
                (app (map use' live)
                  ((vals_at vals j O) :: (fresh_piece g c graph vals v p)))
                (exchange_derivation
                  ((vals_at vals j O) :: (map use' (sides_at g c graph j)))
                  ((vals_at vals j O) :: (app (map use' live)
                                           (fresh_piece g c graph vals v p)))
                  (exchange_derivation
                    (map (vals_at vals j)
                      (coordinates (strict_arena g c graph) j))
                    ((vals_at vals j O) :: (map use' (sides_at g c graph j)))
                    d)))))
  else exchange_derivation
         (app (map (right_piece g c graph vals v p) (sides_at g c graph v))
           (FOne :: []))
         (FOne :: (app
                    (map (right_piece g c graph vals v p)
                      (sides_at g c graph v))
                    []))
         (pad_roles (sides_at g c graph v) (kept_input g c graph v p)
           (fun r ->
           vals_at vals (move_target g c graph v p)
             (positive_key g c graph v r))
           (FOne :: []) (Leaf (ROne, (FOne :: []))))

(** val orient_formula : bool -> formula -> formula **)

let orient_formula neg f =
  if neg then dual f else f

(** val scalar_rhs :
    equation list -> masking -> marked -> bool -> (nat -> formula) -> formula **)

let scalar_rhs g b s neg x =
  let e = equation_at g s.site in
  if nonempty s
  then (match e.label with
        | CFin r ->
          (match r with
           | RAx -> orient_formula neg (raw g b s)
           | RTensor _ ->
             let x0 = x O in
             let x1 = x (S O) in
             if eqb (owns s) neg then FPar (x0, x1) else FTensor (x0, x1)
           | RWith ->
             let x0 = x O in
             let x1 = x (S O) in
             if eqb (owns s) neg then FPlus (x0, x1) else FWith (x0, x1)
           | ROne -> orient_formula neg (raw g b s)
           | RTop -> orient_formula neg (raw g b s)
           | RMu ->
             (match unfolded e with
              | Some a ->
                (match assigned b a with
                 | Some b0 ->
                   if owns s
                   then let x0 = x O in
                        if neg then FTensor ((dual b0), x0) else FPar (b0, x0)
                   else x O
                 | None -> x O)
              | None -> x O)
           | _ -> x O)
        | CNu ->
          (match unfolded e with
           | Some a ->
             (match assigned b a with
              | Some b0 ->
                if owns s
                then let x0 = x O in
                     if neg then FTensor ((dual b0), x0) else FPar (b0, x0)
                else x O
              | None -> x O)
           | None -> x O))
  else orient_formula neg FBot

(** val colour_dec : nat option -> nat option -> bool **)

let colour_dec x y =
  match x with
  | Some a -> (match y with
               | Some n -> Nat.eq_dec a n
               | None -> false)
  | None -> (match y with
             | Some _ -> false
             | None -> true)

(** val minus_colour : nat option -> nat option list -> nat option list **)

let minus_colour c cs =
  filter (fun k -> if colour_dec c k then false else true) cs

(** val binary_parts :
    bool -> nat option -> (nat option -> formula) -> (nat option -> formula)
    -> nat option -> formula **)

let binary_parts tensor main l r key =
  if colour_dec main key
  then let x = l key in
       let x0 = r key in if tensor then FTensor (x, x0) else FWith (x, x0)
  else let x = l key in
       let x0 = r key in if tensor then FPar (x, x0) else FPlus (x, x0)

(** val assemble_binary :
    bool -> nat option -> nat option list -> (nat option -> formula) -> (nat
    option -> formula) -> derivation -> derivation -> derivation **)

let assemble_binary tensor main colours0 l r l0 r0 =
  let rest = minus_colour main colours0 in
  exchange_derivation (map (binary_parts tensor main l r) (main :: rest))
    (map (binary_parts tensor main l r) colours0)
    (let s = colour_dec main main in
     if s
     then let left =
            exchange_derivation (map l colours0) (map l (main :: rest)) l0
          in
          let right =
            exchange_derivation (map r colours0) (map r (main :: rest)) r0
          in
          if tensor
          then port_tensor rest (l main) (r main) l r left right
          else port_with rest (l main) (r main) l r left right
     else assert false (* absurd case *))

(** val atom_roles :
    system -> comparison_setup -> comparison_graph -> nat -> nat option list **)

let atom_roles g c graph v =
  None :: (map (fun x -> Some x) (sides_at g c graph v))

(** val sequent_part :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat -> nat option -> formula **)

let sequent_part g c graph vals v p = function
| Some k -> right_piece g c graph vals v p k
| None -> left_piece g c graph vals v p

(** val mark_part :
    system -> comparison_setup -> comparison_graph -> nat -> nat option ->
    marked **)

let mark_part g c graph v = function
| Some k -> right_mark g c (at_vertex g c graph v) k
| None -> left_mark g c (at_vertex g c graph v)

(** val mask_part :
    system -> comparison_setup -> comparison_graph -> nat -> nat option ->
    masking **)

let mask_part g c graph v = function
| Some k ->
  if follows_old g c (at_vertex g c graph v) k
  then c.before_mask
  else (c.introduced, c.proposed) :: c.before_mask
| None -> c.before_mask

(** val minus_part : nat option -> bool **)

let minus_part = function
| Some _ -> false
| None -> true

(** val marked_head :
    system -> comparison_setup -> comparison_graph -> nat -> nat option **)

let marked_head g c graph v =
  colour_at (at_vertex g c graph v).colours O

(** val shape_at :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat option -> formula **)

let shape_at g c graph vals v c0 =
  scalar_rhs g (mask_part g c graph v c0) (mark_part g c graph v c0)
    (minus_part c0) (fun p -> sequent_part g c graph vals v p c0)

type shape_proof = derivation

(** val shape_to_goal :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> shape_proof -> local_goal **)

let shape_to_goal g c graph root0 vals v d =
  exchange_derivation
    (map (fun r ->
      row_output (strict_arena g c graph) (row_arena_data g c graph root0)
        vals r v)
      (roles_at g c graph v))
    (map (fun r ->
      row_output (strict_arena g c graph) (row_arena_data g c graph root0)
        vals r v)
      (coordinates (strict_arena g c graph) v))
    d

(** val slot_mask_witness :
    masking -> formula -> formula -> formula -> arrow0 -> arrow0 **)

let slot_mask_witness b a p f lift =
  map_inst (mask_variable b a O f) (mask b a) p lift

(** val left_at :
    system -> comparison_setup -> comparison_graph -> nat -> marked **)

let left_at g c graph v =
  left_mark g c (at_vertex g c graph v)

(** val equation_for :
    system -> comparison_setup -> comparison_graph -> nat -> equation **)

let equation_for g c graph v =
  equation_at g (left_at g c graph v).site

(** val rule_for :
    system -> comparison_setup -> comparison_graph -> nat -> crule **)

let rule_for g c graph v =
  (equation_for g c graph v).label

type premise_family = nat -> __ -> premise_at

type colour_premise = derivation

(** val arrange_premise :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> nat -> premise_family -> colour_premise **)

let arrange_premise g c graph root0 vals v p f =
  padded_premise g c graph root0 vals v p (f p __)

(** val no_birth_premise :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> nat -> premise_family -> derivation **)

let no_birth_premise =
  arrange_premise

(** val empty_shape :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> shape_proof **)

let empty_shape _ _ _ _ _ _ =
  Leaf (ROne, (FOne :: []))

(** val binary_shape :
    system -> comparison_setup -> comparison_graph -> nat -> bool -> (nat ->
    formula table0) -> nat -> premise_family -> shape_proof **)

let binary_shape g c graph root0 tensor vals v prem =
  let left = no_birth_premise g c graph root0 vals v O prem in
  let right = no_birth_premise g c graph root0 vals v (S O) prem in
  assemble_binary tensor (marked_head g c graph v) (atom_roles g c graph v)
    (sequent_part g c graph vals v O) (sequent_part g c graph vals v (S O))
    left right

(** val unary_shape :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> premise_family -> shape_proof **)

let unary_shape g c graph root0 vals v prem =
  no_birth_premise g c graph root0 vals v O prem

(** val leaf_shape :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> arrow0 -> shape_proof **)

let leaf_shape g c graph _ _ v lift =
  let old_slots = (left_at g c graph v).slots in
  let owner = colour_at (at_vertex g c graph v).colours in
  let f = fun j -> nth j (source_seq g (left_at g c graph v)) FZero in
  let input = fun j -> mask c.before_mask (f j) in
  let output = fun k j -> mask (mask_part g c graph v (Some k)) (f j) in
  let each = fun k i ->
    let b = follows_old g c (at_vertex g c graph v) k in
    if b
    then arrow_id (mask c.before_mask (f i))
    else slot_mask_witness c.before_mask c.introduced c.proposed (f i) lift
  in
  port_leaf old_slots (sides_at g c graph v) owner input output
    (fun k i _ _ -> each k i)

type reverse_input = port -> nat -> __ -> __ -> __ -> __ -> arrow0

type birth_proofs = nat -> __ -> arrow0

(** val side_rest :
    system -> comparison_setup -> comparison_graph -> nat -> nat -> nat option
    list **)

let side_rest g c graph v k =
  map (fun x -> Some x) (drop k (sides_at g c graph v))

(** val focus_premise :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> nat -> premise_family -> derivation **)

let focus_premise g c graph root0 vals v k p =
  exchange_derivation
    (app (map (sequent_part g c graph vals v O) (atom_roles g c graph v))
      (fresh_piece g c graph vals v O))
    (app
      (map (sequent_part g c graph vals v O) (None :: ((Some
        k) :: (side_rest g c graph v k))))
      (fresh_piece g c graph vals v O))
    (arrange_premise g c graph root0 vals v O p)

(** val finish_focus :
    system -> comparison_setup -> comparison_graph -> (nat -> formula table0)
    -> nat -> nat -> formula -> formula -> derivation -> shape_proof **)

let finish_focus g c graph vals v k _ _ d =
  exchange_derivation
    (map (shape_at g c graph vals v) (None :: ((Some
      k) :: (side_rest g c graph v k))))
    (map (shape_at g c graph vals v) (atom_roles g c graph v)) d

(** val unchanged_fix :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> premise_family -> shape_proof **)

let unchanged_fix g c graph root0 vals v prem =
  no_birth_premise g c graph root0 vals v O prem

(** val recover_birth :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> nat -> reverse_input -> birth_proofs -> arrow0 **)

let recover_birth g c graph root0 vals v n back birth =
  let j = move_target g c graph v O in
  let r = positive_key g c graph j n in
  arrow_trans (vals_at vals j r)
    (base_value (strict_arena g c graph) (row_arena_data g c graph root0) r
      (edge_for g c graph v O).target)
    c.proposed (back (edge_for g c graph v O) r __ __ __ __)
    (arrow_trans
      (base_value (strict_arena g c graph) (row_arena_data g c graph root0) r
        (edge_for g c graph v O).target)
      (true_chart_value g c graph j r) c.proposed
      (base_to_chart g c graph root0 j r)
      (let i = (left_at g c graph j).site in birth i __))

(** val fix_shape :
    system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
    table0) -> nat -> premise_family -> reverse_input -> birth_proofs ->
    shape_proof **)

let fix_shape g c graph root0 vals v prem back birth =
  let o = unfolded (equation_for g c graph v) in
  (match o with
   | Some f ->
     let o0 = marked_head g c graph v in
     (match o0 with
      | Some n ->
        let o1 = assigned c.before_mask f in
        (match o1 with
         | Some f0 ->
           let d = focus_premise g c graph root0 vals v n prem in
           finish_focus g c graph vals v n (FTensor ((dual f0),
             (sequent_part g c graph vals v O None))) (FPar (f0,
             (sequent_part g c graph vals v O (Some n))))
             (port_blocked f0 (sequent_part g c graph vals v O None)
               (sequent_part g c graph vals v O (Some n))
               (map (sequent_part g c graph vals v O)
                 (side_rest g c graph v n))
               d)
         | None ->
           let b =
             (&&) (formula_eqb f c.introduced)
               (negb (follows_old g c (at_vertex g c graph v) n))
           in
           if b
           then let o2 = snd (steps_tags g c (at_vertex g c graph v) O) in
                (match o2 with
                 | Some n0 ->
                   let d = focus_premise g c graph root0 vals v n prem in
                   let into =
                     recover_birth g c graph root0 vals v n0 back birth
                   in
                   finish_focus g c graph vals v n
                     (sequent_part g c graph vals v O None) (FPar (c.proposed,
                     (sequent_part g c graph vals v O (Some n))))
                     (exchange_derivation ((FPar (c.proposed,
                       (sequent_part g c graph vals v O (Some n)))) :: (
                       (sequent_part g c graph vals v O None) :: (map
                                                                   (sequent_part
                                                                    g c graph
                                                                    vals v O)
                                                                   (side_rest
                                                                    g c graph
                                                                    v n))))
                       ((sequent_part g c graph vals v O None) :: ((FPar
                       (c.proposed,
                       (sequent_part g c graph vals v O (Some n)))) :: 
                       (map (sequent_part g c graph vals v O)
                         (side_rest g c graph v n))))
                       (port_birth
                         (vals_at vals (move_target g c graph v O)
                           (positive_key g c graph (move_target g c graph v O)
                             n0))
                         c.proposed (sequent_part g c graph vals v O (Some n))
                         ((sequent_part g c graph vals v O None) :: (map
                                                                    (sequent_part
                                                                    g c graph
                                                                    vals v O)
                                                                    (side_rest
                                                                    g c graph
                                                                    v n)))
                         into
                         (exchange_derivation
                           ((sequent_part g c graph vals v O None) :: (
                           (sequent_part g c graph vals v O (Some n)) :: 
                           (app
                             (map (sequent_part g c graph vals v O)
                               (side_rest g c graph v n))
                             ((vals_at vals (move_target g c graph v O)
                                (positive_key g c graph
                                  (move_target g c graph v O) n0)) :: []))))
                           ((vals_at vals (move_target g c graph v O)
                              (positive_key g c graph
                                (move_target g c graph v O) n0)) :: (
                           (sequent_part g c graph vals v O (Some n)) :: (
                           (sequent_part g c graph vals v O None) :: 
                           (map (sequent_part g c graph vals v O)
                             (side_rest g c graph v n)))))
                           d)))
                 | None -> assert false (* absurd case *))
           else unchanged_fix g c graph root0 vals v prem)
      | None -> unchanged_fix g c graph root0 vals v prem)
   | None -> unchanged_fix g c graph root0 vals v prem)

(** val returning_test : arena -> nat list -> nat -> bool **)

let returning_test a xs t =
  let r = return_region a.ports xs t in
  if has_internal a.ports r
  then (match pick a r with
        | Some _ -> true
        | None -> false)
  else true

(** val check_persistence : arena -> nat list -> bool **)

let check_persistence a nodes =
  forallb (fun live -> forallb (returning_test a live) live) (subsets nodes)

(** val comparison_local :
    system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
    birth_proofs -> nat -> (nat -> formula table0) -> (port -> __ -> __ ->
    derivation) -> (port -> nat -> __ -> __ -> __ -> __ -> arrow0) ->
    local_goal **)

let comparison_local g c graph root0 lift birth v vals d back =
  let prem = fun p -> d (edge_for g c graph v p) __ __ in
  shape_to_goal g c graph root0 vals v
    (let b = nonempty (left_at g c graph v) in
     if b
     then let c0 = rule_for g c graph v in
          (match c0 with
           | CFin r ->
             (match r with
              | RAx -> leaf_shape g c graph root0 vals v lift
              | RCut (_, _) -> assert false (* absurd case *)
              | RTensor _ ->
                binary_shape g c graph root0 true vals v (fun p _ -> prem p)
              | RWith ->
                binary_shape g c graph root0 false vals v (fun p _ -> prem p)
              | ROne -> leaf_shape g c graph root0 vals v lift
              | RTop -> leaf_shape g c graph root0 vals v lift
              | RMu ->
                fix_shape g c graph root0 vals v (fun p _ -> prem p) back
                  birth
              | RCoind _ -> assert false (* absurd case *)
              | _ -> unary_shape g c graph root0 vals v (fun p _ -> prem p))
           | CNu ->
             fix_shape g c graph root0 vals v (fun p _ -> prem p) back birth)
     else empty_shape g c graph root0 vals v)

(** val replay_checked :
    system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
    birth_proofs -> proof_at **)

let replay_checked g c graph root0 lift birth =
  replay_witness (strict_arena g c graph) (row_arena_data g c graph root0)
    (fun x _ x0 _ -> comparison_local g c graph root0 lift birth x x0) O

(** val replay_after_check :
    system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
    birth_proofs -> proof_at option **)

let replay_after_check g c graph root0 lift birth =
  let s =
    bool_dec
      (check_persistence (strict_arena g c graph) (vertex_names g c graph))
      true
  in
  if s then Some (replay_checked g c graph root0 lift birth) else None

(** val comparison_from_replay :
    system -> comparison_setup -> comparison_graph -> nat -> proof_at ->
    arrow0 **)

let comparison_from_replay g c graph root0 proofTree =
  let r = positive_key g c graph O (S O) in
  let d =
    exchange_derivation
      (map (fun r0 ->
        component (strict_arena g c graph) (row_arena_data g c graph root0)
          (initial_rows_frame (strict_arena g c graph)
            (row_arena_data g c graph root0))
          r0 O)
        (coordinates (strict_arena g c graph) O))
      (map (fun r0 ->
        component (strict_arena g c graph) (row_arena_data g c graph root0)
          (initial_rows_frame (strict_arena g c graph)
            (row_arena_data g c graph root0))
          r0 O)
        (O :: (r :: [])))
      proofTree
  in
  let first0 = base_to_chart g c graph root0 O O in
  let second = base_to_chart g c graph root0 O r in
  let f =
    rewrite_derivation
      (base_value (strict_arena g c graph) (row_arena_data g c graph root0) O
        O)
      (dual (chart_value g c.negative_chart O))
      ((base_value (strict_arena g c graph) (row_arena_data g c graph root0) r
         O) :: [])
      first0 d
  in
  let fF =
    exchange_derivation
      ((dual (chart_value g c.negative_chart O)) :: ((base_value
                                                       (strict_arena g c
                                                         graph)
                                                       (row_arena_data g c
                                                         graph root0)
                                                       r O) :: []))
      ((base_value (strict_arena g c graph) (row_arena_data g c graph root0) r
         O) :: ((dual (chart_value g c.negative_chart O)) :: []))
      f
  in
  let d0 =
    rewrite_derivation
      (base_value (strict_arena g c graph) (row_arena_data g c graph root0) r
        O)
      (chart_value g (c.positive_chart O) O)
      ((dual (chart_value g c.negative_chart O)) :: []) second fF
  in
  reorder
    ((dual (chart_value g c.negative_chart O)) :: ((chart_value g
                                                     (c.positive_chart O) O) :: []))
    d0

(** val compare_after_check :
    system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
    birth_proofs -> arrow0 option **)

let compare_after_check g c graph root0 lift birth =
  option_map (comparison_from_replay g c graph root0)
    (replay_after_check g c graph root0 lift birth)

(** val configured :
    system -> nat -> masking -> formula -> formula -> marked ->
    comparison_setup **)

let configured =
  make_setup

(** val comparison_on :
    system -> nat -> masking -> formula -> formula -> marked ->
    comparison_graph **)

let comparison_on g root0 b a p s =
  make_comparison_graph g (configured g root0 b a p s) root0

(** val transfer_from_comparison :
    system -> nat -> masking -> formula -> formula list -> formula -> marked
    -> arrow0 -> (nat -> __ -> arrow0) -> arrow0 **)

let transfer_from_comparison g root0 b a _ p s lift birth =
  let c = configured g root0 b a p s in
  let graph = comparison_on g root0 b a p s in
  let b0 = nonempty s in
  if b0
  then let b1 = fun i -> birth i __ in
       comparison_from_replay g c graph root0
         (replay_checked g c graph root0 lift (fun i _ -> b1 i))
  else arrow_id FBot

(** val simulate_cutfree_binders : system -> nat -> tree **)

let simulate_cutfree_binders g root0 =
  let d =
    assemble_witness g root0 (fun x x0 x1 x2 x3 _ _ _ ->
      transfer_from_comparison g root0 x x0 x1 x2 x3)
  in
  reorder (endsequent g root0) d

(** val translate_acyclic : system -> nat -> tree **)

let translate_acyclic g i =
  let o = finite_fold g i in
  (match o with
   | Some t -> t
   | None -> assert false (* absurd case *))

(** val translate_cutfree : system -> nat -> tree **)

let translate_cutfree g i =
  let s = list_eq_dec formula_dec (binder_order g) [] in
  if s then translate_acyclic g i else simulate_cutfree_binders g i

(** val translate_with_normalization : system -> nat -> tree **)

let translate_with_normalization g i =
  let l = cut_formulas g in
  (match l with
   | [] -> translate_cutfree g i
   | f :: l0 ->
     let gen = fresh_generators g (f :: l0) in
     let expanded = cut_resource_system g gen in
     let s = translate_cutfree expanded i in
     reorder (endsequent g i) (cut_on (resource gen) s (discharge gen)))

(** val translate_cutfree_with_monitor : system -> nat -> tree **)

let translate_cutfree_with_monitor =
  translate_cutfree

(** val convert_cutfree_checked : equation list -> nat -> tree option **)

let convert_cutfree_checked g root0 =
  let b = progressingb g root0 in
  if b
  then let l = cut_formulas g in
       (match l with
        | [] -> Some (translate_cutfree_with_monitor g root0)
        | _ :: _ -> None)
  else None

(** val translate_normalizing_with_monitor : system -> nat -> tree **)

let translate_normalizing_with_monitor =
  translate_with_normalization

(** val greatest_loop_formula : formula **)

let greatest_loop_formula =
  FNu (FVar O)

(** val greatest_loop_system : equation list **)

let greatest_loop_system =
  { lhs = (greatest_loop_formula :: []); label = CNu; children =
    (O :: []) } :: []

(** val greatest_loop_mark : marked **)

let greatest_loop_mark =
  whole greatest_loop_system O

(** val arrow_top : formula -> arrow0 **)

let arrow_top a =
  reorder ((dual a) :: (FTop :: [])) (Leaf (RTop, (FTop :: ((dual a) :: []))))

(** val native_comparison : __ -> tree option **)

let native_comparison _ =
  let c =
    make_setup greatest_loop_system O [] greatest_loop_formula FTop
      greatest_loop_mark
  in
  let graph = make_comparison_graph greatest_loop_system c O in
  let birth = fun k ->
    arrow_top (chart_value greatest_loop_system (c.positive_chart (S k)) O)
  in
  let lift = arrow_top (mask [] greatest_loop_formula) in
  option_map (fun e -> e)
    (compare_after_check greatest_loop_system c graph O lift (fun k _ ->
      birth k))

(** val branching_loop_formula : formula **)

let branching_loop_formula =
  FNu (FWith (FOne, (FVar O)))

(** val branching_loop_system : equation list **)

let branching_loop_system =
  { lhs = (branching_loop_formula :: []); label = CNu; children = ((S
    O) :: []) } :: ({ lhs = ((FWith (FOne, branching_loop_formula)) :: []);
    label = (CFin RWith); children = ((S (S O)) :: (O :: [])) } :: ({ lhs =
    (FOne :: []); label = (CFin ROne); children = [] } :: []))

(** val mixed_loop_formula : formula **)

let mixed_loop_formula =
  FNu (FMu (FWith (FOne, (FVar (S O)))))

(** val mixed_loop_system : equation list **)

let mixed_loop_system =
  { lhs = (mixed_loop_formula :: []); label = CNu; children = ((S
    O) :: []) } :: ({ lhs = ((FMu (FWith (FOne, mixed_loop_formula))) :: []);
    label = (CFin RMu); children = ((S (S O)) :: []) } :: ({ lhs = ((FWith
    (FOne, mixed_loop_formula)) :: []); label = (CFin RWith); children = ((S
    (S (S O))) :: (O :: [])) } :: ({ lhs = (FOne :: []); label = (CFin ROne);
    children = [] } :: [])))

(** val cut_loop_system : equation list **)

let cut_loop_system =
  { lhs = (greatest_loop_formula :: []); label = CNu; children = ((S
    O) :: []) } :: ({ lhs = (greatest_loop_formula :: []); label = (CFin (RCut
    ((S O), FBot))); children = ((S (S O)) :: ((S (S (S
    O))) :: [])) } :: ({ lhs = (FBot :: (greatest_loop_formula :: []));
    label = (CFin RBot); children = (O :: []) } :: ({ lhs = (FOne :: []);
    label = (CFin ROne); children = [] } :: [])))

(** val expanded_cut_loop : equation list **)

let expanded_cut_loop =
  cut_resource_system cut_loop_system
    (fresh_generators cut_loop_system (cut_formulas cut_loop_system))

(** val translate_full_with_monitor : system -> nat -> tree **)

let translate_full_with_monitor =
  translate_normalizing_with_monitor

(** val translate_by_replay : system -> nat -> tree **)

let translate_by_replay g root0 =
  let o = direct (S (length g)) g root0 in
  (match o with
   | Some t -> t
   | None -> translate_full_with_monitor g root0)

(** val convert_on_verdict : system -> nat -> bool -> tree option **)

let convert_on_verdict g root0 = function
| true -> Some (translate_by_replay g root0)
| false -> None

(** val convert_full_checked : equation list -> nat -> tree option **)

let convert_full_checked g root0 =
  convert_on_verdict g root0 (progressingb g root0)
