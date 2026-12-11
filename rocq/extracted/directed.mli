
type __ = Obj.t

val implb : bool -> bool -> bool

val negb : bool -> bool

type nat =
| O
| S of nat

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type ('a, 'p) sigT =
| ExistT of 'a * 'p



val pred : nat -> nat

val add : nat -> nat -> nat

val sub : nat -> nat -> nat

val bool_dec : bool -> bool -> bool

module Nat :
 sig
  val sub : nat -> nat -> nat

  val eqb : nat -> nat -> bool

  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool

  val compare : nat -> nat -> comparison

  val even : nat -> bool

  val eq_dec : nat -> nat -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val hd : 'a1 -> 'a1 list -> 'a1

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val nth_error : 'a1 list -> nat -> 'a1 option

val rev : 'a1 list -> 'a1 list

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val list_prod : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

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

val scoped : nat -> formula -> bool

val closed_seq : sequent -> bool

val dual : formula -> formula

val subst_closed : nat -> formula -> formula -> formula

val inst : formula -> formula -> formula

val formula_dec : formula -> formula -> bool

val sequent_dec : formula list -> formula list -> bool

val premises_dec : formula list list -> formula list list -> bool

val formula_eqb : formula -> formula -> bool

val premises_eqb : sequent list -> sequent list -> bool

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

val adjacent : nat -> sequent -> sequent option

val premises : rule -> sequent -> sequent list option

type tree =
| Leaf of rule * sequent
| Unary of rule * sequent * tree
| Binary of rule * sequent * tree * tree

val root : tree -> sequent

val check_local : rule -> sequent -> sequent list -> bool

val check : tree -> bool

val consenv : formula -> (nat -> formula) -> nat -> formula

val subst_env : nat -> (nat -> formula) -> formula -> formula

module ProofTerms :
 sig
  type derives =
  | Coq_dLeaf of rule * sequent
  | Coq_dUnary of rule * sequent * sequent * derives
  | Coq_dBinary of rule * sequent * sequent * sequent * derives * derives

  val emit : sequent -> derives -> tree

  type coq_Ent = derives

  val local_exchange :
    formula list -> formula -> formula -> formula list -> derives -> derives

  val flip_head : formula -> formula -> formula list -> derives -> derives

  val ent_id : formula -> coq_Ent

  val ent_trans :
    formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent

  val ent_dual : formula -> formula -> coq_Ent -> coq_Ent

  val ent_tensor :
    formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent

  val ent_par :
    formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent

  val ent_plus :
    formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent

  val ent_with :
    formula -> formula -> formula -> formula -> coq_Ent -> coq_Ent -> coq_Ent

  val ent_coind : formula -> formula -> coq_Ent -> coq_Ent

  val ent_ind : formula -> formula -> coq_Ent -> coq_Ent

  val mu_pref : formula -> coq_Ent

  val nu_post : formula -> coq_Ent

  val positive_env :
    formula -> (nat -> formula) -> (nat -> formula) -> (nat -> coq_Ent) ->
    coq_Ent

  val positive_inst : formula -> formula -> formula -> coq_Ent -> coq_Ent

  val nu_pref : formula -> coq_Ent
 end

val lift_free : nat -> nat -> formula -> formula

val plug : nat -> formula list -> formula -> formula

type equation_list = (bool * formula) list

val binder : bool -> formula -> formula

val eliminate : equation_list -> formula list

val eval : (nat -> formula) -> formula -> formula

val extend : formula list -> (nat -> formula) -> nat -> formula

val mu_out : formula -> ProofTerms.coq_Ent

type mutual = ProofTerms.coq_Ent * ProofTerms.coq_Ent

val binder_unfold : bool -> formula -> mutual

val eliminate_unfold :
  (bool * formula) list -> nat -> bool -> formula -> formula -> (nat ->
  formula) -> mutual

val close_greatest_outer :
  formula -> equation_list -> (nat -> formula) -> formula ->
  ProofTerms.coq_Ent -> ProofTerms.coq_Ent

type 'a tuple = __

type ('a, 'below) ordered = __

val tuple_id : ('a1 -> 'a2) -> nat -> 'a1 tuple -> ('a1, 'a2) ordered

val tuple_compose :
  ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> nat -> 'a1 tuple -> 'a1 tuple ->
  'a1 tuple -> ('a1, 'a2) ordered -> ('a1, 'a2) ordered -> ('a1, 'a2) ordered

val coordinate : 'a1 -> nat -> 'a1 tuple -> nat -> 'a1

val replace : nat -> nat -> 'a1 -> 'a1 tuple -> 'a1 tuple

val coordinate_order :
  'a1 -> ('a1 -> 'a2) -> nat -> 'a1 tuple -> 'a1 tuple -> nat -> ('a1, 'a2)
  ordered -> 'a2

val replace_order :
  nat -> nat -> 'a1 -> 'a1 -> 'a1 tuple -> 'a1 tuple -> 'a2 -> ('a1, 'a2)
  ordered -> ('a1, 'a2) ordered

type 'a operator = 'a tuple -> 'a tuple

type ('a, 'below) monotone =
  'a tuple -> 'a tuple -> ('a, 'below) ordered -> ('a, 'below) ordered

val inner : nat -> 'a1 operator -> 'a1 -> 'a1 operator

val outer : nat -> 'a1 operator -> ('a1 -> 'a1 tuple) -> 'a1 -> 'a1

val pin : nat -> 'a1 operator -> nat -> 'a1 -> 'a1 operator

type ('a, 'below) scalar_point = { unfold_up : 'below; unfold_down : 
                                   'below; scalar_bound : ('a -> __) }

val scalar_compare :
  ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool -> ('a1 -> 'a1) -> ('a1 ->
  'a1) -> 'a1 -> 'a1 -> ('a1, 'a2) scalar_point -> ('a1, 'a2) scalar_point ->
  ('a1 -> 'a2) -> 'a2

type ('a, 'below) hierarchy = __

val inner_monotone :
  ('a1 -> 'a2) -> nat -> 'a1 operator -> ('a1, 'a2) monotone -> 'a1 -> ('a1,
  'a2) monotone

val pin_monotone :
  ('a1 -> 'a2) -> nat -> 'a1 operator -> nat -> 'a1 -> ('a1, 'a2) monotone ->
  ('a1, 'a2) monotone

val compare_hierarchy :
  ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool list -> 'a1
  operator -> 'a1 operator -> 'a1 tuple -> 'a1 tuple -> ('a1, 'a2) hierarchy
  -> ('a1, 'a2) hierarchy -> ('a1, 'a2) monotone -> ('a1 tuple -> ('a1, 'a2)
  ordered) -> ('a1, 'a2) ordered

type ('a, 'below) inner_pins = __

val assemble_order :
  nat -> 'a1 tuple -> 'a1 tuple -> __ -> __ -> 'a2 -> ('a1, 'a2) ordered ->
  ('a1, 'a2) ordered

type ('a, 'below) equivalent = ('a, 'below) ordered * ('a, 'below) ordered

val freeze_exact :
  'a1 -> ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool list
  -> 'a1 operator -> 'a1 tuple -> 'a1 tuple -> nat -> ('a1, 'a2) hierarchy ->
  ('a1, 'a2) hierarchy -> ('a1, 'a2) monotone -> ('a1, 'a2) inner_pins ->
  ('a1, 'a2) equivalent

val homogeneous_block :
  ('a1 -> 'a2) -> ('a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2) -> bool -> bool
  list -> 'a1 operator -> 'a1 tuple -> ('a1, 'a2) hierarchy -> ('a1, 'a2)
  monotone -> 'a1 tuple -> __

val copy_least :
  ('a2 -> 'a2 -> 'a2 -> 'a4 -> 'a4 -> 'a4) -> ('a1 -> 'a2) -> ('a1 -> 'a1 ->
  'a3 -> 'a4) -> ('a1 -> 'a1) -> ('a2 -> 'a2) -> ('a2 -> 'a2 -> 'a4 -> 'a4) ->
  ('a1 -> 'a4) -> ('a1 -> 'a4) -> ('a2 -> 'a1) -> ('a2 -> 'a4) -> ('a1 -> 'a2
  -> 'a4 -> 'a3) -> 'a1 -> 'a2 -> ('a1, 'a3) scalar_point -> ('a2, 'a4)
  scalar_point -> 'a4 * 'a4

val copy_greatest :
  ('a2 -> 'a2 -> 'a2 -> 'a4 -> 'a4 -> 'a4) -> ('a1 -> 'a2) -> ('a1 -> 'a1 ->
  'a3 -> 'a4) -> ('a1 -> 'a1) -> ('a2 -> 'a2) -> ('a2 -> 'a2 -> 'a4 -> 'a4) ->
  ('a1 -> 'a4) -> ('a1 -> 'a4) -> ('a2 -> 'a1) -> ('a2 -> 'a4) -> ('a1 -> 'a2
  -> 'a4 -> 'a3) -> 'a1 -> 'a2 -> ('a1, 'a3) scalar_point -> ('a2, 'a4)
  scalar_point -> 'a4 * 'a4

module FiniteReach :
 sig
  val absent : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> bool

  val fresh : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> 'a1 list

  val gather :
    ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list -> 'a1
    list -> 'a1 list

  val certified :
    ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list

  val closure :
    ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1 -> 'a1 list) -> 'a1 list
 end

type port = { source : nat; index : nat; target : nat }

val member : nat -> nat list -> bool

val following : port list -> nat list -> nat -> nat list

val reaches : port list -> nat list -> nat -> nat -> bool

val downstream : port list -> nat list -> nat -> nat list

val return_region : port list -> nat list -> nat -> nat list

val has_internal : port list -> nat list -> bool

val drop : nat -> nat list -> nat list

type arena = { ports : port list; roles : nat list;
               present : (nat -> nat -> bool);
               continues : (nat -> port -> bool);
               priority : (nat -> nat -> nat) }

val winner_test : arena -> nat list -> (nat * nat) -> bool

val candidates : arena -> nat list -> (nat * nat) list

val pick : arena -> nat list -> (nat * nat) option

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

val to_exact :
  arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal

val from_exact :
  arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal

val local_rule :
  arena -> equation_algebra -> pins -> nat -> (port -> __ -> __ -> goal) ->
  rhs

val unfold_solution : arena -> equation_algebra -> pins -> nat -> rhs -> goal

val coin_identity : arena -> equation_algebra -> pins -> nat -> nat -> goal

val coin_boundary :
  arena -> equation_algebra -> pins -> nat -> nat -> nat -> goal -> goal

val coin_coinduction :
  arena -> equation_algebra -> pins -> nat -> nat -> rhs -> goal

type boundary = port -> __ -> __ -> __ -> goal

val build :
  arena -> equation_algebra -> nat -> pins -> nat -> boundary -> goal

val compile : arena -> equation_algebra -> pins -> nat -> boundary -> goal

module ScalarEliminationExample :
 sig
  val body : formula

  val rows : (bool * formula) list

  val no_parameters : nat -> formula

  val y_at_one : formula

  val one_entails_one : ProofTerms.coq_Ent

  val one_entails_y : ProofTerms.coq_Ent

  val aux : ProofTerms.coq_Ent

  val solve_example : tree
 end

module ReturningRoleExample :
 sig
  val self : port

  val arena : arena

  type sample_pins = nat list * (nat -> bool)

  val plive : sample_pins -> nat list

  val pexact : sample_pins -> nat list -> sample_pins

  val pcoin : sample_pins -> nat -> nat -> sample_pins

  val sample_algebra : equation_algebra

  val go : sample_pins

  val execute : ProofTerms.derives

  val cyclic_example : tree
 end

module ExactPinExample :
 sig
  type coq_val = formula

  val ff : coq_val -> formula

  type ent = ProofTerms.coq_Ent

  val same : coq_val -> ent

  val chain : coq_val -> coq_val -> coq_val -> ent -> ent -> ent

  val g : coq_val

  val const_point : bool -> coq_val -> (coq_val, ent) scalar_point

  val greatest_id : (coq_val, ent) scalar_point

  val swap_rows : coq_val tuple -> coq_val tuple

  val signs : bool list

  val result : coq_val tuple

  val swap_hierarchy : (coq_val, ent) hierarchy

  val same_hierarchy : (coq_val, ent) hierarchy

  val swap_monotone : (coq_val, ent) monotone

  val solve_inner_pins : (coq_val, ent) inner_pins

  val pin_proof : tree
 end
