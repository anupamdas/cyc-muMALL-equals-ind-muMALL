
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

let cyclic_parent e port child_slot =
  match cyclic_premises e.label e.lhs with
  | Some ps ->
    (match nth_error ps port with
     | Some p ->
       if Nat.ltb child_slot (length p)
       then (match e.label with
             | CFin r ->
               (match r with
                | RAx -> None
                | RCut (k, _) ->
                  (match child_slot with
                   | O -> None
                   | S j -> Some (if Nat.eqb port O then j else add k j))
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
                       (if Nat.eqb port O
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

let rec replay solve fuel g i g0 =
  match fuel with
  | O -> solve g0
  | S n ->
    (match nth_error g i with
     | Some e ->
       let recur = replay solve n g in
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
           | [] -> solve []
           | a :: ds ->
             if formula_eqb a (context_coinvariant ds)
             then Some (context_identity ds)
             else solve g0))
     | None -> None)

(** val direct_with :
    (sequent -> tree option) -> nat -> system -> nat -> tree option **)

let direct_with solve fuel g i =
  match nth_error g i with
  | Some e ->
    if local_check g i
    then (match replay solve fuel g i e.lhs with
          | Some p -> checked_at e.lhs p
          | None -> None)
    else None
  | None -> None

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
  let { first = first0; last = last0; table = table0 } = x in
  let { first = first1; last = last1; table = table1 } = y in
  if Nat.eq_dec first0 first1
  then if Nat.eq_dec last0 last1
       then list_eq_dec cell_eq_dec table0 table1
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
  let slots = slots_of edges in
  let cuts = cutoffs_of edges in
  flat_map (fun h ->
    flat_map (fun i ->
      flat_map (fun j -> { cutoff = h; origin = i; dest = j; hit =
        false } :: ({ cutoff = h; origin = i; dest = j; hit = true } :: []))
        slots)
      slots)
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

let port_links e port width =
  flat_map (fun j ->
    match cyclic_parent e port j with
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

type polynomial =
| Hole
| Unit
| Truth
| Times of polynomial * polynomial
| Meet of polynomial * polynomial
| Sum of polynomial * polynomial

(** val fill : polynomial -> formula -> formula **)

let rec fill p x =
  match p with
  | Hole -> x
  | Unit -> FOne
  | Truth -> FTop
  | Times (a, b) -> FTensor ((fill a x), (fill b x))
  | Meet (a, b) -> FWith ((fill a x), (fill b x))
  | Sum (a, b) -> FPlus ((fill a x), (fill b x))

(** val binder : polynomial -> formula **)

let binder p =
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
             | O -> Some Hole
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
  Binary ((RCoind FOne), ((binder p) :: []), (Leaf (ROne, (FOne :: []))),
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

(** val subformulas : formula -> formula list **)

let rec subformulas a =
  a :: (match a with
        | FPar (b, c) -> app (subformulas b) (subformulas c)
        | FTensor (b, c) -> app (subformulas b) (subformulas c)
        | FPlus (b, c) -> app (subformulas b) (subformulas c)
        | FWith (b, c) -> app (subformulas b) (subformulas c)
        | FMu b -> subformulas b
        | FNu b -> subformulas b
        | _ -> [])

(** val side_invariant : sequent -> formula **)

let rec side_invariant = function
| [] -> FOne
| a :: rest ->
  (match rest with
   | [] -> dual a
   | _ :: _ -> FTensor ((dual a), (side_invariant rest)))

(** val focused_rules : formula list -> sequent -> rule list **)

let focused_rules hints = function
| [] -> []
| a :: s ->
  RAx :: (match a with
          | FTop -> RTop :: []
          | FBot -> RBot :: []
          | FOne -> ROne :: []
          | FPar (_, _) -> RPar :: []
          | FTensor (_, _) -> map (fun x -> RTensor x) (seq O (S (length s)))
          | FPlus (_, _) -> RPlusL :: (RPlusR :: [])
          | FWith (_, _) -> RWith :: []
          | FMu _ -> RMu :: []
          | FNu _ ->
            map (fun x -> RCoind x)
              (nodup formula_dec
                ((side_invariant s) :: (FOne :: (FTop :: hints))))
          | _ -> [])

(** val first_success : ('a1 -> 'a2 option) -> 'a1 list -> 'a2 option **)

let rec first_success f = function
| [] -> None
| x :: rest ->
  (match f x with
   | Some y -> Some y
   | None -> first_success f rest)

(** val use_rule :
    (sequent -> tree option) -> sequent -> rule -> tree option **)

let use_rule solve g r =
  match premises r g with
  | Some l ->
    (match l with
     | [] -> Some (Leaf (r, g))
     | a :: l0 ->
       (match l0 with
        | [] -> option_map (fun x -> Unary (r, g, x)) (solve a)
        | b :: l1 ->
          (match l1 with
           | [] ->
             (match solve a with
              | Some x ->
                option_map (fun x0 -> Binary (r, g, x, x0)) (solve b)
              | None -> None)
           | _ :: _ -> None)))
  | None -> None

(** val at_position :
    nat -> sequent -> (sequent -> tree option) -> tree option **)

let rec at_position i g f =
  match i with
  | O -> f g
  | S k ->
    (match adjacent k g with
     | Some h ->
       option_map (fun x -> Unary ((REx k), g, x)) (at_position k h f)
     | None -> None)

(** val universal_nu : sequent -> tree option **)

let universal_nu g =
  let close = fun s ->
    match s with
    | [] -> None
    | y :: side ->
      (match y with
       | FZero -> None
       | FTop -> None
       | FBot -> None
       | FOne -> None
       | FAtom (_, _) -> None
       | FVar _ -> None
       | FPar (_, _) -> None
       | FTensor (_, _) -> None
       | FPlus (_, _) -> None
       | FWith (_, _) -> None
       | FMu _ -> None
       | FNu body0 ->
         (match body0 with
          | FZero -> None
          | FTop -> None
          | FBot -> None
          | FOne -> None
          | FAtom (_, _) -> None
          | FVar i ->
            (match i with
             | O ->
               Some (Binary ((RCoind FTop), s, (Leaf (RTop, (FTop :: side))),
                 (Leaf (RAx, (FZero :: (FTop :: []))))))
             | S _ -> None)
          | _ -> None))
  in
  first_success (fun i -> at_position i g close) (seq O (length g))

(** val focus_visit :
    nat -> formula list -> sequent list -> sequent -> tree option **)

let rec focus_visit depth hints ancestors g =
  match depth with
  | O -> None
  | S d ->
    if existsb (sequent_eqb g) ancestors
    then None
    else let search_head = fun goal ->
           first_success
             (use_rule (focus_visit d hints (g :: ancestors)) goal)
             (focused_rules hints goal)
         in
         first_success (fun i -> at_position i g search_head)
           (seq O (length g))

(** val checked_at0 : sequent -> tree option -> tree option **)

let checked_at0 g = function
| Some t -> if (&&) (check t) (sequent_eqb (root t) g) then Some t else None
| None -> None

(** val focus : nat -> formula list -> sequent -> tree option **)

let focus depth hints g =
  checked_at0 g (focus_visit depth hints [] g)

(** val next_pair : (nat * nat) -> nat * nat **)

let next_pair = function
| (x, y) -> (match x with
             | O -> ((S y), O)
             | S j -> (j, (S y)))

(** val walk_pairs : nat -> (nat * nat) -> nat * nat **)

let rec walk_pairs n p =
  match n with
  | O -> p
  | S k -> walk_pairs k (next_pair p)

(** val unpack : nat -> nat * nat **)

let unpack n =
  walk_pairs n (O, O)

(** val read_formula : nat -> nat -> formula **)

let rec read_formula fuel n =
  match fuel with
  | O -> FZero
  | S d ->
    let (tag, v) = unpack n in
    let binary = fun f ->
      let (u, w) = unpack v in f (read_formula d u) (read_formula d w)
    in
    (match tag with
     | O -> FZero
     | S n0 ->
       (match n0 with
        | O -> FTop
        | S n1 ->
          (match n1 with
           | O -> FBot
           | S n2 ->
             (match n2 with
              | O -> FOne
              | S n3 ->
                (match n3 with
                 | O -> FAtom (v, true)
                 | S n4 ->
                   (match n4 with
                    | O -> FAtom (v, false)
                    | S n5 ->
                      (match n5 with
                       | O -> FVar v
                       | S n6 ->
                         (match n6 with
                          | O -> binary (fun x x0 -> FPar (x, x0))
                          | S n7 ->
                            (match n7 with
                             | O -> binary (fun x x0 -> FTensor (x, x0))
                             | S n8 ->
                               (match n8 with
                                | O -> binary (fun x x0 -> FPlus (x, x0))
                                | S n9 ->
                                  (match n9 with
                                   | O -> binary (fun x x0 -> FWith (x, x0))
                                   | S n10 ->
                                     (match n10 with
                                      | O -> FMu (read_formula d v)
                                      | S n11 ->
                                        (match n11 with
                                         | O -> FNu (read_formula d v)
                                         | S _ -> FZero)))))))))))))

(** val search_from : (nat -> 'a1 option) -> nat -> 'a1 **)

let rec search_from candidate i =
  let o = candidate i in
  (match o with
   | Some a -> a
   | None -> search_from candidate (S i))

(** val search : (nat -> 'a1 option) -> 'a1 **)

let search candidate =
  search_from candidate O

(** val choices : formula list -> sequent -> rule list **)

let choices alphabet g =
  app (focused_rules alphabet g)
    (app (map (fun x -> REx x) (seq O (length g)))
      (flat_map (fun a -> map (fun k -> RCut (k, a)) (seq O (S (length g))))
        alphabet))

(** val solve_depth : formula list -> nat -> sequent -> tree option **)

let rec solve_depth alphabet d g =
  match d with
  | O -> None
  | S k ->
    if closed_seq g
    then first_success (use_rule (solve_depth alphabet k) g)
           (choices alphabet g)
    else None

(** val alphabet_at : formula list -> nat -> formula list **)

let alphabet_at hints n =
  nodup formula_dec (app hints (map (read_formula n) (seq O (S n))))

(** val round : formula list -> sequent -> nat -> tree option **)

let round hints g n =
  solve_depth (alphabet_at hints n) (S n) g

(** val fair_proof : formula list -> sequent -> tree **)

let fair_proof hints g =
  search (round hints g)

(** val body : formula -> formula **)

let body a =
  FWith (a, (FVar O))

(** val greatest : formula -> formula **)

let greatest a =
  FNu (body a)

(** val row_s : formula -> equation **)

let row_s a =
  { lhs = ((greatest a) :: ((dual a) :: [])); label = CNu; children = ((S
    O) :: []) }

(** val identity : formula -> tree **)

let identity a =
  Leaf (RAx, (a :: ((dual a) :: [])))

(** val coinvariant_step : formula -> tree **)

let coinvariant_step a =
  Unary ((REx O), ((dual a) :: ((FWith (a, a)) :: [])), (Binary (RWith,
    ((FWith (a, a)) :: ((dual a) :: [])), (identity a), (identity a))))

(** val convert0 : formula -> tree **)

let convert0 a =
  Binary ((RCoind a), (row_s a).lhs, (identity a), (coinvariant_step a))

(** val recognize0 : sequent -> tree option **)

let recognize0 = function
| [] -> None
| f :: l ->
  (match f with
   | FNu body0 ->
     (match body0 with
      | FWith (a, b) ->
        (match b with
         | FVar i ->
           (match i with
            | O ->
              (match l with
               | [] -> None
               | q :: l0 ->
                 (match l0 with
                  | [] ->
                    if (&&) (scoped O a) (formula_eqb (dual a) q)
                    then Some (convert0 a)
                    else None
                  | _ :: _ -> None))
            | S _ -> None)
         | _ -> None)
      | _ -> None)
   | _ -> None)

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

(** val goal_at : system -> nat -> sequent **)

let goal_at g i =
  match nth_error g i with
  | Some e -> e.lhs
  | None -> []

(** val passes : equation list -> nat -> bool **)

let passes g i =
  progressb (length g) (graph_edges g) i

(** val hints_for : system -> formula list **)

let hints_for g =
  nodup formula_dec
    (filter (scoped O) (flat_map (fun e -> flat_map subformulas e.lhs) g))

(** val fast_at : nat -> system -> nat -> tree option **)

let fast_at depth g i =
  let g0 = goal_at g i in
  checked_at0 g0
    (match universal_nu g0 with
     | Some t -> Some t
     | None ->
       (match recognize0 g0 with
        | Some t -> Some t
        | None ->
          (match finite_fold g i with
           | Some p -> Some p
           | None ->
             let solve = focus depth (hints_for g) in
             (match direct_with solve (S (length g)) g i with
              | Some p -> Some p
              | None -> solve g0))))

(** val enumerate_at : system -> nat -> tree **)

let enumerate_at g i =
  fair_proof (hints_for g) (goal_at g i)

(** val try_depths : nat list -> system -> nat -> tree option **)

let rec try_depths ds g i =
  match ds with
  | [] -> None
  | d :: rest ->
    (match fast_at d g i with
     | Some p -> Some p
     | None -> try_depths rest g i)

(** val translate : system -> nat -> tree **)

let translate g i =
  match try_depths ((S (S (S O))) :: ((S (S (S (S (S O))))) :: ((S (S (S (S (S
          (S (S (S O)))))))) :: []))) g i with
  | Some p -> p
  | None -> enumerate_at g i
