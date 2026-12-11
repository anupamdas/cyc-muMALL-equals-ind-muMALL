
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

val mul : nat -> nat -> nat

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

  val max : nat -> nat -> nat

  val min : nat -> nat -> nat

  val even : nat -> bool

  val divmod : nat -> nat -> nat -> nat -> nat * nat

  val div : nat -> nat -> nat

  val modulo : nat -> nat -> nat

  val eq_dec : nat -> nat -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val nth : nat -> 'a1 list -> 'a1 -> 'a1

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val hd : 'a1 -> 'a1 list -> 'a1

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val nth_error : 'a1 list -> nat -> 'a1 option

val remove : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list

val rev : 'a1 list -> 'a1 list

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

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

  val fresh_batch : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> 'a1 list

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

val extend0 : cell list -> segment -> pedge -> segment

val summaries : pedge list -> segment list

val slot_reach : cell list -> nat -> nat -> nat list

val good_period : cell list -> bool

val at_node : segment list -> nat -> nat -> bool

val endpoints_bounded : nat -> pedge -> bool

val progressb : nat -> pedge list -> nat -> bool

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

val direct : nat -> system -> nat -> tree option

val stream_body : formula

val stream_equations : equation list

val formula_size : formula -> nat

val occurrence_event : equation -> nat -> pevent

val port_links : equation -> nat -> nat -> plink list

val node_edges : system -> nat -> equation -> pedge list

val graph_edges : system -> pedge list

val progressingb : system -> nat -> bool

type letter = { letter_node : nat; letter_port : nat }

type buchi = { state_count : nat; starts : nat list;
               accepting : (nat -> bool);
               buchi_step : (letter -> nat -> nat list) }

val has_nat : nat -> nat list -> bool

val without_nat : nat list -> nat list -> nat list

val inside_nat : nat list -> nat list -> nat list

val uniq_nat : nat list -> nat list

type branch_node = { node_id : nat; parent_id : nat; node_label : nat list }

type monitor =
| FixedMonitor of bool
| CompactTree of branch_node list * nat

val branch_node_dec : branch_node -> branch_node -> bool

val monitor_dec : monitor -> monitor -> bool

val colour : monitor -> nat

val state_set : buchi -> nat list -> nat list

val initial : buchi -> monitor

val advance : buchi -> letter -> branch_node list -> branch_node list

val max_id : branch_node list -> nat

val spawn : (nat -> bool) -> branch_node list -> nat -> branch_node list

val prune : branch_node list -> branch_node list -> branch_node list

val resetting : branch_node list -> branch_node -> bool

val prune_reset : nat list -> nat list -> branch_node list -> nat list

val lowest : nat -> nat list -> nat

val compact_name : nat list -> nat -> nat

val piterman_step : buchi -> letter -> monitor -> monitor

val equation_at : equation list -> nat -> equation

val follow_port : equation list -> letter -> nat

val unfolded : equation -> formula option

val blocked : formula list -> equation -> bool

val unblocked_links :
  equation list -> formula list -> letter -> ((nat * nat) * pevent) list

val max_width : equation list -> nat

val cutoffs : equation list -> nat list

val encode_state : nat -> nat -> nat -> nat

val cross_trace : nat list -> pevent -> nat -> nat -> nat list

val trace_buchi : equation list -> formula list -> nat list -> buchi

val bad_tree : tree

val seek : formula -> sequent -> nat option

val erase : formula -> sequent -> sequent

val erase_all : sequent -> sequent -> sequent

val pull : nat -> nat -> tree -> tree

val reorder_from : nat -> sequent -> tree -> tree

val reorder : sequent -> tree -> tree

val intro_bot : tree -> tree

val intro_par : formula -> formula -> tree -> tree

val intro_tensor : formula -> formula -> tree -> tree -> tree

val intro_with : formula -> formula -> tree -> tree -> tree

val intro_plus : bool -> formula -> formula -> tree -> tree

val cut_on : formula -> tree -> tree -> tree

val identity_on : formula -> tree

val par_list : formula list -> formula

val pack : formula list -> tree -> tree

val par_identity : formula list -> tree

val unpack : formula list -> tree -> tree

val trans : formula -> formula -> formula -> tree -> tree -> tree

val rewrite_context : formula -> formula -> tree -> tree -> tree

val ent_tensor_tree :
  formula -> formula -> formula -> formula -> tree -> tree -> tree

val ent_par_tree :
  formula -> formula -> formula -> formula -> tree -> tree -> tree

val ent_plus_tree :
  formula -> formula -> formula -> formula -> tree -> tree -> tree

val ent_with_tree :
  formula -> formula -> formula -> formula -> tree -> tree -> tree

val coind_tree : formula -> formula -> tree -> tree

val ind_tree : formula -> formula -> tree -> tree

val mu_in_tree : formula -> tree

val nu_out_tree : formula -> tree

val map_ent :
  formula -> (nat -> formula) -> (nat -> formula) -> (nat -> tree) -> tree

val map_inst : formula -> formula -> formula -> tree -> tree

val unfold_pair : formula -> tree * tree

val bound_scalar : bool -> formula -> formula -> tree -> tree

val meet_list : formula list -> formula

val join_list : formula list -> formula

val meet_into : formula -> formula list -> tree list -> tree

val join_from : formula list -> formula -> tree list -> tree

val join_inj : formula list -> nat -> tree

val meet_proj : formula list -> nat -> tree

type 'x table0 = (nat * 'x) list

val get : 'a1 -> 'a1 table0 -> nat -> 'a1

val at_value : formula table0 -> nat -> formula

val at_proof : tree table0 -> nat -> tree

val locate : nat -> nat list -> nat option

type expr =
| Constant of formula
| Reference of nat
| EPar of expr * expr
| ETensor of expr * expr
| EPlus of expr * expr
| EWith of expr * expr

val encode : nat list -> expr -> formula

val dual_expr : expr -> expr

val rename_expr : (nat -> nat) -> expr -> expr

val eval_expr : expr -> formula table0 -> formula

val expr_map :
  expr -> formula table0 -> formula table0 -> (nat -> tree) -> tree

type row = { name : nat; rank : nat; rhs0 : expr }

val even_rank : row -> bool

val insert_row : row -> row list -> row list

val sort_rows : row list -> row list

val uses : nat -> formula -> bool

val scalar : bool -> formula -> formula

val outer_body : row -> row list -> nat list -> formula list -> formula

val solve_open_context : row list -> nat list -> formula list

val solve_open : row list -> formula list

val open_table : row list -> (nat * formula) list

val solve : row list -> formula table0 -> formula table0

val valuation : row list -> formula table0 -> (nat * formula) list

val heads : row list -> formula table0 -> row -> formula

val value : row list -> formula table0 -> nat -> formula

val infer_bound : row -> row list -> formula table0 -> formula -> tree -> tree

val inferred : row -> row list -> formula table0 -> tree * tree

val evidence : formula table0 -> formula table0 -> tree table0 -> nat -> tree

val map_values :
  row list -> formula table0 -> formula table0 -> (nat -> tree) -> tree table0

val compose_tables :
  nat list -> formula table0 -> formula table0 -> formula table0 -> tree
  table0 -> tree table0 -> tree table0

val block_bound :
  bool -> row list -> row list -> formula table0 -> formula table0 -> tree
  table0 -> tree table0

val among : nat -> nat list -> bool

val without_keys : nat list -> row list -> row list

val without : nat -> row list -> row list

val values_of : nat list -> formula table0 -> (nat * formula) list

val pin_block :
  bool -> row list -> formula table0 -> nat list -> tree table0 * tree table0

val pin_exact_many :
  row list -> formula table0 -> nat list -> tree table0 * tree table0

val lookup_row : row list -> nat -> row

val block_of : nat -> row list -> row list

val after_block : nat -> row list -> row list

val duplicate : (nat -> nat) -> row list -> formula table0 -> formula table0

val fibre : row list -> (nat -> nat) -> nat -> row list

val index_of_row : nat -> row list -> nat

val copy_values :
  nat -> row list -> row list -> (nat -> nat) -> formula table0 -> formula
  table0 -> tree table0 * tree table0

type masking = (formula * formula) list

val assigned : masking -> formula -> formula option

val keys : masking -> formula list

val mask : masking -> formula -> formula

val mask_variable : masking -> formula -> nat -> formula -> formula

type marked = { site : nat; slots : nat list }

val marked_dec : marked -> marked -> bool

val nonempty : marked -> bool

val owns : marked -> bool

val source_seq : equation list -> marked -> sequent

val whole : equation list -> nat -> marked

val selected : equation list -> marked -> formula list

val raw_slots : equation list -> masking -> marked -> formula list

val raw : equation list -> masking -> marked -> formula

val ports_at : equation list -> marked -> nat list

val propagate : equation list -> masking -> marked -> nat -> marked

type decoration = { marking : marked; state : monitor }

val decoration_dec : decoration -> decoration -> bool

val layer :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> ('a1 list * 'a1 list) -> 'a1
  list * 'a1 list

val layers :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> nat -> ('a1 list * 'a1 list) ->
  'a1 list * 'a1 list

val explore :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> nat -> 'a1 -> 'a1 list

val position : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> nat

val monitor_bits : nat -> nat

val profile_bits : equation list -> buchi -> nat

val rhs_for : equation list -> masking -> marked -> (nat -> expr) -> expr

type profile = { states : decoration list; transitions : nat list table0;
                 rows0 : row list; solution : formula table0 }

val get_dec : profile -> nat -> decoration

val mark_at : profile -> nat -> marked

val next_at : profile -> nat -> nat -> nat

val profile_value : profile -> nat -> formula

val profile_rank : profile -> nat -> nat

val make_profile :
  equation list -> masking -> bool option -> marked -> profile

val insert_binder : formula -> formula list -> formula list

val binder_order : equation list -> formula list

val body_sites : equation list -> formula -> nat list

val one_slot : nat -> marked

val parity_policy : equation list -> nat -> masking -> marked -> bool option

val profile_at : equation list -> nat -> masking -> marked -> profile

type frame = { hierarchies : row list table0; fixed_values : formula table0;
               current_values : formula table0; stopped : tree table0;
               return_to_entry : (nat -> tree) }

val frame_solution : row list table0 -> formula table0 -> (nat * formula) list

val initial_frame : row list table0 -> frame

type change = { changed : frame; down : (nat -> tree); up : (nat -> tree) }

val same0 : frame -> change

val new_vertices : port list -> nat list -> nat list -> nat list

val reachable_set : nat -> port list -> nat list -> nat list -> nat list

val reach_from : port list -> nat list -> nat -> nat list

val returning : port list -> nat list -> nat -> nat list

val slots_at : (nat -> nat list) -> (nat -> nat -> nat) -> nat -> nat list

val sequent_at :
  (nat -> nat list) -> (nat -> nat -> nat) -> frame -> nat -> formula list

val by_role : frame -> nat -> row list

val row_at : (nat -> nat -> nat) -> frame -> nat -> nat -> row

val output : arena -> nat -> port list

val cast :
  (nat -> nat list) -> (nat -> nat -> nat) -> nat -> frame -> frame -> (nat ->
  tree) -> tree -> tree

val pin_vertices :
  (nat -> nat list) -> (nat -> nat -> nat) -> nat list -> frame ->
  ((nat * nat) * formula) option -> (nat -> tree) -> change

val pin_vertex :
  (nat -> nat list) -> (nat -> nat -> nat) -> frame -> nat -> (nat * formula)
  option -> tree -> change

val move_first : (nat -> nat -> nat) -> frame -> nat -> nat -> change

val replay_local :
  (nat -> formula table0 -> (nat -> tree) -> (nat -> tree) -> tree) -> frame
  -> nat -> tree table0 -> tree

val fold_rows :
  (nat -> nat list) -> (nat -> nat -> nat) -> frame -> frame -> nat -> (nat ->
  bool) -> (nat -> tree) -> tree -> tree

val premise_proofs : arena -> (nat -> tree) -> nat -> (nat * tree) list

val build0 :
  arena -> (nat -> nat list) -> (nat -> nat -> nat) -> (nat -> formula table0
  -> (nat -> tree) -> (nat -> tree) -> tree) -> nat -> frame -> nat list ->
  nat -> tree

type group = { role : nat; origin_profile : nat; profile_state : nat }

val group_dec : group -> group -> bool

type vertex = { negative : nat; positive : group list }

val vertex_dec : vertex -> vertex -> bool

type transfer_input = { graph : system; prior : masking;
                        next_binder : formula; assignment : formula;
                        plus_profile : profile; minus_profile : profile;
                        body_profiles : profile table0 }

val is_greatest : formula -> bool

val extended : transfer_input -> (formula * formula) list

val by_track : transfer_input -> nat -> profile

val uses_prior : transfer_input -> group -> bool

val group_mask : transfer_input -> group -> masking

val group_mark : transfer_input -> group -> marked

val neg_mark : transfer_input -> vertex -> marked

val group_for : vertex -> nat -> group option

val owner_group : transfer_input -> vertex -> group option

val extend_pos : transfer_input -> nat -> group -> group list

val fresh_colour : transfer_input -> group list -> nat

val put_group : group -> group list -> group list

val fresh_owner : transfer_input -> vertex -> nat option

val successor : transfer_input -> vertex -> nat -> vertex * (nat * nat) option

val outgoing : transfer_input -> vertex -> nat list

val vertex_bits : transfer_input -> nat

val vertices : transfer_input -> vertex list

val dims : vertex -> nat list

val rank_at : transfer_input -> vertex -> nat -> nat

val prior_choice : transfer_input -> vertex -> nat -> masking * marked

val compare_slots : (formula * tree) list -> formula list

val pair_slots : (formula * tree) list -> tree

val transfer_leaf : transfer_input -> vertex -> tree -> tree

val through :
  transfer_input -> vertex list -> nat -> nat -> vertex * (nat * nat) option

val edge_to : transfer_input -> vertex list -> nat -> nat -> nat

val birth_at :
  transfer_input -> vertex list -> nat -> nat -> (nat * nat) option

val continuing : transfer_input -> vertex list -> nat -> nat -> nat -> bool

val decorated_row : transfer_input -> vertex list -> nat -> nat -> row

val systems : transfer_input -> vertex list -> (nat * row list) list

val arena_ports : transfer_input -> vertex list -> port list

val transfer_arena : transfer_input -> vertex list -> arena

val positive_profiles : transfer_input -> (nat * profile) list

val stride : transfer_input -> nat

val track_key : transfer_input -> nat -> nat -> nat

val project : transfer_input -> vertex list -> nat -> nat -> nat

val projection : transfer_input -> vertex list -> nat -> nat -> nat

val original_rows : transfer_input -> vertex list -> nat -> row list

val compare_copy :
  transfer_input -> vertex list -> nat -> tree table0 * tree table0

val transfer_local :
  transfer_input -> vertex list -> tree -> (nat -> tree) -> formula table0 ->
  (nat -> nat -> tree) -> nat -> formula table0 -> (nat -> tree) -> (nat ->
  tree) -> tree

val replay_transfer :
  transfer_input -> vertex list -> tree -> (nat -> tree) -> tree

val transfer :
  equation list -> nat -> (formula * formula) list -> formula -> formula ->
  marked -> tree -> (nat -> tree) -> tree

val terminal_step : equation list -> masking -> marked -> tree

val terminal_bound : equation list -> nat -> masking -> marked -> tree

val one : tree

val full_step : equation list -> marked -> tree

val full_bound : equation list -> profile -> tree

val raw_mono :
  equation list -> (formula * formula) list -> formula -> formula -> formula
  -> marked -> tree -> tree

val upper_bound :
  equation list -> nat -> formula list -> masking -> marked -> tree

val compile_cutfree_raw : equation list -> nat -> tree

val cut_formulas : equation list -> formula list

val next_atom : formula -> nat

val fresh_generators : equation list -> formula list -> formula list

val tokens : formula list -> formula list

val resource_body : formula -> formula

val resource : formula list -> formula

type fragment =
| Hole of nat
| FLeaf of crule * sequent
| FUnary of crule * sequent * fragment
| FBinary of crule * sequent * fragment * fragment

val fragment_seq : system -> formula list -> fragment -> formula list

val fail : fragment

val exchanges : system -> formula list -> nat -> nat -> fragment -> fragment

val order_from :
  system -> formula list -> nat -> sequent -> fragment -> fragment

val order : system -> formula list -> sequent -> fragment -> fragment

val unary : rule -> sequent -> fragment -> fragment

val unfold_resource : formula list -> formula list -> fragment -> fragment

val discard : formula list -> formula list -> fragment -> fragment

val split_resource : formula list -> formula list -> fragment -> fragment

val select_token :
  formula -> formula list -> formula list -> fragment -> fragment

val spend : formula list -> formula -> formula list -> fragment -> fragment

val expand : system -> formula list -> equation -> fragment

val stitch : fragment -> nat option -> nat -> (nat * equation table0) * nat

val stitch_all : fragment list -> nat -> nat -> (nat * equation) list * nat

val cut_resource_system : system -> formula list -> equation list

val token_duals : formula list -> tree

val discharge : formula list -> tree

type polynomial =
| Hole0
| Unit
| Truth
| Times of polynomial * polynomial
| Meet of polynomial * polynomial
| Sum of polynomial * polynomial

val fill : polynomial -> formula -> formula

val binder0 : polynomial -> formula

val lift2 : ('a1 -> 'a2 -> 'a3) -> 'a1 option -> 'a2 option -> 'a3 option

val recognize : formula -> polynomial option

val body_proof : polynomial -> tree

val convert : polynomial -> tree

val polynomial_nu : sequent -> tree option

val finite_contextb : (sequent -> bool) -> nat -> system -> nat -> bool

val polynomial_boundary : sequent -> bool

val fold_graph : nat -> system -> nat -> tree option

val finite_fold : equation list -> nat -> tree option

val endsequent : equation list -> nat -> sequent

val manuscript_candidate : equation list -> nat -> tree option

val checked_tree : sequent -> tree -> tree option

val manuscript_convert : equation list -> nat -> tree option

val compile_accepted : equation list -> nat -> tree option

val directed_convert : system -> nat -> tree option

val mixed_return : system

val exchange_return : system

val cut_cycle : system

val cut_to_cycle : system
