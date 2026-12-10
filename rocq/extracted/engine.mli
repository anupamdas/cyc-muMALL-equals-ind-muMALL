
val negb : bool -> bool

type nat =
| O
| S of nat

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)



val pred : nat -> nat

val add : nat -> nat -> nat

val sub : nat -> nat -> nat

val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

module Nat :
 sig
  val sub : nat -> nat -> nat

  val eqb : nat -> nat -> bool

  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool

  val compare : nat -> nat -> comparison

  val eq_dec : nat -> nat -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val nth_error : 'a1 list -> nat -> 'a1 option

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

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

val sequent_eqb : sequent -> sequent -> bool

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

type crule =
| CFin of rule
| CNu

type equation = { lhs : sequent; label : crule; children : nat list }

type system = equation list

val cyclic_premises : crule -> sequent -> sequent list option

val references_match : system -> nat list -> sequent list -> bool

val equation_check : system -> equation -> bool

val local_check : system -> nat -> bool

val cyclic_parent : equation -> nat -> nat -> nat option

val context_coinvariant : sequent -> formula

val context_identity : sequent -> tree

val restore_slot : nat -> sequent -> tree -> tree option

val pack_context : sequent -> sequent -> tree -> tree option

val pack_obligation : sequent -> formula -> tree -> tree option

val checked_at : sequent -> tree -> tree option

val replay_finite :
  (nat -> sequent -> tree option) -> rule -> sequent -> nat list -> tree
  option

val replay :
  (sequent -> tree option) -> nat -> system -> nat -> sequent -> tree option

val direct_with :
  (sequent -> tree option) -> nat -> system -> nat -> tree option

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

type pevent = (nat * bool) option

type plink = (nat * nat) * pevent

type pedge = { psource : nat; ptarget : nat; plinks : plink list }

type cell = { cutoff : nat; origin : nat; dest : nat; hit : bool }

val cell_eq_dec : cell -> cell -> bool

type segment = { first : nat; last : nat; table : cell list }

val segment_eq_dec : segment -> segment -> bool

val memb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val link_slots : plink -> nat list

val link_cuts : plink -> nat list

val slots_of : pedge list -> nat list

val cutoffs_of : pedge list -> nat list

val all_cells : pedge list -> cell list

val observed : nat -> pevent -> bool option

val atomic : pedge -> cell -> bool

val joins : cell -> cell -> cell -> bool

val comp : cell list -> cell list -> cell -> bool

val base : cell list -> pedge -> segment

val extend : cell list -> segment -> pedge -> segment

val summaries : pedge list -> segment list

val slot_reach : cell list -> nat -> nat -> nat list

val good_period : cell list -> bool

val at_node : segment list -> nat -> nat -> bool

val endpoints_bounded : nat -> pedge -> bool

val progressb : nat -> pedge list -> nat -> bool

val formula_size : formula -> nat

val occurrence_event : equation -> nat -> pevent

val port_links : equation -> nat -> nat -> plink list

val node_edges : system -> nat -> equation -> pedge list

val graph_edges : system -> pedge list

type polynomial =
| Hole
| Unit
| Truth
| Times of polynomial * polynomial
| Meet of polynomial * polynomial
| Sum of polynomial * polynomial

val fill : polynomial -> formula -> formula

val binder : polynomial -> formula

val lift2 : ('a1 -> 'a2 -> 'a3) -> 'a1 option -> 'a2 option -> 'a3 option

val recognize : formula -> polynomial option

val body_proof : polynomial -> tree

val convert : polynomial -> tree

val polynomial_nu : sequent -> tree option

val subformulas : formula -> formula list

val side_invariant : sequent -> formula

val focused_rules : formula list -> sequent -> rule list

val first_success : ('a1 -> 'a2 option) -> 'a1 list -> 'a2 option

val use_rule : (sequent -> tree option) -> sequent -> rule -> tree option

val at_position : nat -> sequent -> (sequent -> tree option) -> tree option

val universal_nu : sequent -> tree option

val focus_visit :
  nat -> formula list -> sequent list -> sequent -> tree option

val checked_at0 : sequent -> tree option -> tree option

val focus : nat -> formula list -> sequent -> tree option

val next_pair : (nat * nat) -> nat * nat

val walk_pairs : nat -> (nat * nat) -> nat * nat

val unpack : nat -> nat * nat

val read_formula : nat -> nat -> formula

val search_from : (nat -> 'a1 option) -> nat -> 'a1

val search : (nat -> 'a1 option) -> 'a1

val choices : formula list -> sequent -> rule list

val solve_depth : formula list -> nat -> sequent -> tree option

val alphabet_at : formula list -> nat -> formula list

val round : formula list -> sequent -> nat -> tree option

val fair_proof : formula list -> sequent -> tree

val body : formula -> formula

val greatest : formula -> formula

val row_s : formula -> equation

val identity : formula -> tree

val coinvariant_step : formula -> tree

val convert0 : formula -> tree

val recognize0 : sequent -> tree option

val consenv : formula -> (nat -> formula) -> nat -> formula

val subst_env : nat -> (nat -> formula) -> formula -> formula

module ProofTerms :
 sig
  type derives =
  | Coq_dLeaf of rule * sequent
  | Coq_dUnary of rule * sequent * sequent * derives
  | Coq_dBinary of rule * sequent * sequent * sequent * derives * derives

  val emit : sequent -> derives -> tree

  val load_tree : tree -> derives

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

  val fold_terms : formula -> formula list -> derives -> derives
 end

val try_nu_fold : formula -> sequent -> tree -> tree option

val finite_contextb : (sequent -> bool) -> nat -> system -> nat -> bool

val polynomial_boundary : sequent -> bool

val fold_graph : nat -> system -> nat -> tree option

val finite_fold : equation list -> nat -> tree option

val goal_at : system -> nat -> sequent

val passes : equation list -> nat -> bool

val hints_for : system -> formula list

val fast_at : nat -> system -> nat -> tree option

val enumerate_at : system -> nat -> tree

val try_depths : nat list -> system -> nat -> tree option

val translate : system -> nat -> tree
