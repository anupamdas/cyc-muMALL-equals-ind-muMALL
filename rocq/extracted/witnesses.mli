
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



val pred : nat -> nat

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

val sub : nat -> nat -> nat

val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

type ('a, 'b) arrow = 'a -> 'b

type ('a, 'r) reflexive = 'a -> 'r

val flip_Reflexive : ('a1, 'a2) reflexive -> ('a1, 'a2) reflexive

val arrow_Reflexive_obligation_1 : ('a1, 'a1) arrow

val arrow_Reflexive : (__, __) arrow

type ('a, 'r) proper = 'r

type ('a, 'r) properProxy = 'r

type ('a, 'b, 'r, 'x) respectful = 'a -> 'a -> 'r -> 'x

val reflexive_eq_dom_reflexive :
  ('a1, 'a2) reflexive -> ('a3 -> 'a1) -> 'a3 -> 'a3 -> 'a2

val reflexive_partial_app_morphism :
  ('a1 -> 'a2) -> ('a1 -> 'a2, ('a1, 'a2, 'a3, 'a4) respectful) proper -> 'a1
  -> ('a1, 'a3) properProxy -> ('a2, 'a4) proper

val reflexive_proper : ('a1, 'a2) reflexive -> 'a1 -> ('a1, 'a2) proper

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

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val nth_error : 'a1 list -> nat -> 'a1 option

val rev : 'a1 list -> 'a1 list

val concat : 'a1 list list -> 'a1 list

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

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

val subsets : 'a1 list -> 'a1 list list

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

val progressingb : system -> nat -> bool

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

val binder : bool -> formula -> formula

val eval : (nat -> formula) -> formula -> formula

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

val eval_expr : expr -> formula table0 -> formula

val expr_map :
  expr -> formula table0 -> formula table0 -> (nat -> tree) -> tree

type row = { name : nat; rank : nat; rhs : expr }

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

val lookup_row : row list -> nat -> row

val fibre : row list -> (nat -> nat) -> nat -> row list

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

type arrow0 = tree

type arrows = nat -> arrow0

val arrow_id : formula -> arrow0

val arrow_trans : formula -> formula -> formula -> arrow0 -> arrow0 -> arrow0

val arrows_id : formula table0 -> arrows

val arrows_trans :
  formula table0 -> formula table0 -> formula table0 -> arrows -> arrows ->
  arrows

val arrows_cons :
  nat -> formula -> formula -> formula table0 -> formula table0 -> arrow0 ->
  arrows -> arrows

val arrow_expression :
  expr -> formula table0 -> formula table0 -> arrows -> arrow0

val arrow_unfold : row list -> formula table0 -> row -> arrow0 * arrow0

val arrow_bound : row -> row list -> formula table0 -> formula -> __ -> __

type row_comparison =
  row -> row -> __ -> __ -> __ -> formula table0 -> __ -> arrow0

val compare_solutions :
  row list -> row list -> formula table0 -> formula table0 -> arrows ->
  row_comparison -> arrows

val identical_row_comparison :
  row list -> row -> row -> formula table0 -> arrow0

val map_solution_parameters :
  row list -> formula table0 -> formula table0 -> arrows -> arrows

val fix_row : nat -> formula -> row -> row

val fix_rows : nat -> formula -> row list -> row list

val compare_fixed_rows :
  row list -> formula table0 -> nat -> formula -> formula -> arrow0 -> arrows

type equivalence = arrows * arrows

val freeze_solution : row list -> formula table0 -> nat -> equivalence

val freeze_many_at :
  nat list -> formula table0 -> row list -> formula table0 -> equivalence ->
  equivalence

val freeze_many_solution :
  nat list -> row list -> formula table0 -> equivalence

type directed = tree

val directed_id : bool -> formula -> directed

val directed_trans :
  bool -> formula -> formula -> formula -> directed -> directed -> directed

type directedValues = nat -> directed

val directed_params :
  bool -> row list -> formula table0 -> formula table0 -> directedValues ->
  directedValues

val directed_expression :
  bool -> expr -> formula table0 -> formula table0 -> directedValues ->
  directed

val directed_unfold : bool -> row list -> formula table0 -> row -> directed

val tabulate : nat list -> (nat -> formula) -> (nat * formula) list

val simultaneous_bound :
  bool -> row list -> row list -> formula table0 -> (nat -> formula) -> (row
  -> __ -> directed) -> nat -> directed

val formula_index : formula -> formula list -> nat

val aggregate : bool -> formula list -> formula

val aggregate_member : bool -> formula -> formula list -> directed

val map_members : 'a1 list -> ('a1 -> __ -> 'a2) -> 'a2 list

val aggregate_bound :
  bool -> formula -> formula list -> (formula -> __ -> directed) -> directed

type projected = nat -> directed

val project_expression :
  bool -> (nat -> nat) -> expr -> formula table0 -> formula table0 ->
  projected -> directed

type copyEquivalence = projected * projected

type copied_block = { original_block : row list; duplicate_block : row list;
                      greatest_block : bool }

val fibre_values :
  (nat -> nat) -> row list -> formula table0 -> nat -> formula list

val in_image : ('a1 -> formula) -> 'a1 list -> formula -> 'a1

val directed_flip : bool -> formula -> formula -> directed -> directed

val copy_direction :
  bool -> (nat -> nat) -> formula table0 -> formula table0 -> copyEquivalence
  -> projected

val both_directions :
  bool -> (nat -> nat) -> formula table0 -> formula table0 -> projected ->
  projected -> copyEquivalence

val directed_tabulate :
  bool -> nat list -> (nat -> formula) -> (nat -> formula) -> formula table0
  -> (nat -> __ -> directed) -> directedValues

val copy_block_solutions :
  (nat -> nat) -> copied_block -> row list -> row list -> formula table0 ->
  formula table0 -> (formula table0 -> formula table0 -> __ -> __ -> __ ->
  copyEquivalence) -> copyEquivalence

val original_rows : (nat -> nat) -> copied_block list -> row list

val duplicate_rows : (nat -> nat) -> copied_block list -> row list

val copy_solutions :
  (nat -> nat) -> copied_block list -> formula table0 -> formula table0 ->
  copyEquivalence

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

type rhs0 = __

val to_exact :
  arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal

val from_exact :
  arena -> equation_algebra -> pins -> nat list -> nat -> goal -> goal

val local_rule :
  arena -> equation_algebra -> pins -> nat -> (port -> __ -> __ -> goal) ->
  rhs0

val unfold_solution : arena -> equation_algebra -> pins -> nat -> rhs0 -> goal

val coin_identity : arena -> equation_algebra -> pins -> nat -> nat -> goal

val coin_boundary :
  arena -> equation_algebra -> pins -> nat -> nat -> nat -> goal -> goal

val coin_coinduction :
  arena -> equation_algebra -> pins -> nat -> nat -> rhs0 -> goal

type boundary = port -> __ -> __ -> __ -> goal

val build :
  arena -> equation_algebra -> nat -> pins -> nat -> boundary -> goal

val compile : arena -> equation_algebra -> pins -> nat -> boundary -> goal

type derivation = tree

val exchange_derivation :
  formula list -> formula list -> derivation -> derivation

val rewrite_derivation :
  formula -> formula -> formula list -> arrow0 -> derivation -> derivation

val rewrite_derivations :
  'a1 list -> ('a1 -> formula) -> ('a1 -> formula) -> formula list -> ('a1 ->
  __ -> arrow0) -> derivation -> derivation

val constant_parameters :
  row list -> (nat * formula) list -> (nat * formula) list

val coinduction_at_head :
  row -> row list -> formula table0 -> sequent -> derivation -> derivation

val derive_par :
  formula -> formula -> formula list -> derivation -> derivation

val derive_bot : sequent -> derivation -> derivation

val tensor_derivation :
  formula -> formula -> formula list -> formula list -> derivation ->
  derivation -> derivation

val with_derivation :
  formula -> formula -> formula list -> derivation -> derivation -> derivation

val merge_pars :
  'a1 list -> ('a1 -> formula) -> ('a1 -> formula) -> formula list ->
  derivation -> derivation

val port_tensor :
  'a1 list -> formula -> formula -> ('a1 -> formula) -> ('a1 -> formula) ->
  derivation -> derivation -> derivation

val left_injection : formula -> formula -> arrow0

val right_injection : formula -> formula -> arrow0

val port_with :
  'a1 list -> formula -> formula -> ('a1 -> formula) -> ('a1 -> formula) ->
  derivation -> derivation -> derivation

val port_birth :
  formula -> formula -> formula -> formula list -> arrow0 -> derivation ->
  derivation

val port_blocked :
  formula -> formula -> formula -> formula list -> derivation -> derivation

type arena_rows = { arena_nodes : nat list; role_rows : (nat -> row list) }

val coordinates : arena -> nat -> nat list

val base_value : arena -> arena_rows -> nat -> nat -> formula

val base_row : arena -> arena_rows -> nat -> nat -> row

val replace_inactive : nat list -> (nat -> formula) -> row -> row

val systems_at :
  arena -> arena_rows -> nat list -> (nat -> nat -> formula) -> nat -> row
  list

val values_at :
  arena -> arena_rows -> nat list -> (nat -> nat -> formula) -> nat ->
  (nat * formula) list

type frame = { active_nodes : nat list;
               stopped_formula : (nat -> nat -> formula);
               recover : (nat -> nat -> arrow0 option) }

val matrix : arena -> arena_rows -> frame -> nat -> row list

val current : arena -> arena_rows -> frame -> nat -> (nat * formula) list

val component : arena -> arena_rows -> frame -> nat -> nat -> formula

type proof_at = derivation

val row_output :
  arena -> arena_rows -> (nat -> formula table0) -> nat -> nat -> formula

type local_goal = derivation

val frozen_nodes : arena -> arena_rows -> frame -> nat list -> nat list

val exact_constants :
  arena -> arena_rows -> frame -> nat list -> nat -> nat -> formula

val exact_comparison :
  arena -> arena_rows -> frame -> nat list -> nat -> equivalence

val included : nat list -> nat list -> bool

val exact_recover :
  arena -> arena_rows -> frame -> nat list -> nat -> nat -> arrow0 option

val stop_exact : arena -> arena_rows -> frame -> nat list -> frame

val from_exact_frame :
  arena -> arena_rows -> frame -> nat list -> nat -> proof_at -> proof_at

val to_exact_frame :
  arena -> arena_rows -> frame -> nat list -> nat -> proof_at -> proof_at

type port_rule =
  nat -> __ -> (nat -> formula table0) -> __ -> (port -> __ -> __ ->
  derivation) -> (port -> nat -> __ -> __ -> __ -> __ -> arrow0) -> local_goal

val local_frame :
  arena -> arena_rows -> port_rule -> frame -> nat -> (port -> __ -> __ ->
  proof_at) -> local_goal

val fold_component : arena -> arena_rows -> frame -> nat -> nat -> arrow0

val active_unfold :
  arena -> arena_rows -> frame -> nat -> local_goal -> proof_at

val initial_constants : nat -> nat -> formula

val initial_recovery : arena -> arena_rows -> nat -> nat -> arrow0

val initial_rows_frame : arena -> arena_rows -> frame

val context_except :
  arena -> arena_rows -> frame -> nat -> nat -> formula list

val coinvariant : arena -> arena_rows -> frame -> nat -> nat -> formula

val coin_constants :
  arena -> arena_rows -> frame -> nat -> nat -> nat -> nat -> formula

val coin_recover :
  arena -> arena_rows -> frame -> nat -> nat -> nat -> nat -> arrow0 option

val stop_coin : arena -> arena_rows -> frame -> nat -> nat -> frame

val coin_identity_frame :
  arena -> arena_rows -> frame -> nat -> nat -> proof_at

val coin_boundary_frame :
  arena -> arena_rows -> frame -> nat -> nat -> nat -> proof_at -> proof_at

type row_position = { before_row : row list; chosen_row : row;
                      after_row : row list }

val choose_row : nat -> row list -> row_position

val fold_other_after_coin :
  arena -> arena_rows -> frame -> nat -> nat -> nat -> arrow0

val finish_coin :
  arena -> arena_rows -> frame -> nat -> nat -> local_goal -> proof_at

val witness_algebra : arena -> arena_rows -> port_rule -> equation_algebra

val replay_witness : arena -> arena_rows -> port_rule -> nat -> proof_at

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

val position : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> nat

val rhs_for : equation list -> masking -> marked -> (nat -> expr) -> expr

val insert_binder : formula -> formula list -> formula list

val binder_order : equation list -> formula list

val body_sites : equation list -> formula -> nat list

val one_slot : nat -> marked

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

val discover : ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 list) -> 'a1 -> 'a1 list

val step_decoration :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  nat -> decoration

val live_ports : equation list -> decoration -> nat list

val decoration_successors :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  decoration list

val profile_states :
  system -> nat -> masking -> (letter -> monitor -> monitor) -> marked ->
  monitor -> decoration list

type discovered_profile =
  decoration list
  (* singleton inductive, whose constructor was Build_discovered_profile *)

val discover_profile :
  system -> nat -> masking -> (letter -> monitor -> monitor) -> marked ->
  monitor -> discovered_profile

val profile_key :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> decoration -> nat

val profile_child :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> decoration -> nat -> expr

val profile_row :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> nat -> row

val profile_rows :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> row list

val compiled_profile_value :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> formula

val is_greatest : formula -> bool

val compare_slots : (formula * tree) list -> formula list

val pair_slots : (formula * tree) list -> tree

val terminal_step : equation list -> masking -> marked -> tree

val one : tree

val full_step : equation list -> marked -> tree

val raw_mono :
  equation list -> (formula * formula) list -> formula -> formula -> formula
  -> marked -> tree -> tree

val full_profile : system -> nat -> discovered_profile

val full_env :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> (nat * formula) list

val full_profile_bound : system -> nat -> arrow0

val marked_at : marked -> nat -> bool

val terminal_profile :
  system -> nat -> masking -> marked -> discovered_profile

val terminal_candidate :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> nat -> formula

val terminal_candidates :
  equation list -> masking -> (letter -> monitor -> monitor) -> decoration ->
  discovered_profile -> (nat * formula) list

val terminal_profile_bound : system -> nat -> masking -> marked -> arrow0

val mixed_rows : row list

val mixed_pin_proofs : tree list

val copy_key : nat -> nat

val copied_nu : copied_block

val copied_mu : copied_block

val mixed_copy_proofs : tree list

val loop_port : port

val loop_present : nat -> nat -> bool

val loop_arena : arena

val loop_rows : nat -> row list

val loop_data : arena_rows

val loop_local :
  nat -> (nat -> formula table0) -> (port -> __ -> __ -> derivation) -> (port
  -> nat -> __ -> __ -> __ -> __ -> arrow0) -> local_goal

val loop_replay_proof : tree

val nu_example : formula

val nu_equations : equation list

val profile_example_proofs : tree list

val endsequent : equation list -> nat -> sequent

type transfer_witnesses =
  masking -> formula -> formula list -> formula -> marked -> __ -> __ -> __ ->
  arrow0 -> (nat -> __ -> arrow0) -> arrow0

type upper_terminal = masking -> marked -> __ -> __ -> __ -> arrow0

val arrow_join :
  'a1 list -> ('a1 -> formula) -> formula -> ('a1 -> __ -> arrow0) -> arrow0

val arrow_join_entry : formula list -> nat -> formula -> arrow0

val arrow_mask :
  system -> nat -> masking -> formula -> marked -> formula -> formula ->
  arrow0 -> arrow0

val arrow_nu : formula -> formula -> arrow0 -> arrow0

val arrow_body : formula -> formula -> formula -> arrow0 -> arrow0

val build_upper :
  system -> nat -> (masking -> marked -> formula) -> upper_terminal ->
  transfer_witnesses -> formula list -> masking -> marked -> arrow0

val pack_derivation : formula list -> formula list -> derivation -> derivation

val identity_slots : sequent -> derivation

val partition_slots : (nat -> nat option) -> nat list -> nat -> nat list

val rewrite_partition :
  nat list -> (nat -> nat list) -> (nat -> formula) -> (nat -> nat -> formula)
  -> formula list -> (nat -> nat -> __ -> __ -> arrow0) -> derivation ->
  derivation

val pack_groups : sequent list -> formula list -> derivation -> derivation

val port_leaf :
  nat list -> nat list -> (nat -> nat option) -> (nat -> formula) -> (nat ->
  nat -> formula) -> (nat -> nat -> __ -> __ -> arrow0) -> derivation

val pad_roles :
  'a1 list -> ('a1 -> bool) -> ('a1 -> formula) -> formula list -> derivation
  -> derivation

val all_blocked : equation list -> masking -> bool

val test_mode : equation list -> nat -> masking -> marked -> bool option

val active_test : equation list -> masking -> marked -> buchi

val profile_seed : equation list -> nat -> masking -> marked -> monitor

val profile_advance :
  equation list -> nat -> masking -> marked -> letter -> monitor -> monitor

val legal_mark_dec : equation list -> marked -> bool

val simulation_profile :
  system -> nat -> masking -> marked -> discovered_profile

val simulation_value : system -> nat -> masking -> marked -> formula

val simulation_terminal : system -> nat -> masking -> marked -> arrow0

val simulation_full : system -> nat -> arrow0

val assemble_witness : system -> nat -> transfer_witnesses -> derivation

type profile_chart = { chart_mask : masking; chart_start : marked;
                       chart_seed : monitor;
                       chart_transition : (letter -> monitor -> monitor);
                       chart_data : discovered_profile }

val chart_vertices : system -> profile_chart -> decoration list

val chart_count : system -> profile_chart -> nat

val chart_state : system -> profile_chart -> nat -> decoration

val chart_mark : system -> profile_chart -> nat -> marked

val chart_go : system -> profile_chart -> nat -> nat -> nat

val chart_rows : system -> profile_chart -> row list

val chart_value : system -> profile_chart -> nat -> formula

val chart_colour : system -> profile_chart -> nat -> nat

val make_chart : system -> nat -> masking -> marked -> profile_chart

val comparison_origins : equation list -> formula -> nat list

val origin_policy : masking -> formula -> formula -> nat -> masking

val make_origin_chart :
  system -> nat -> masking -> formula -> formula -> marked -> nat ->
  profile_chart

val colour_at : nat option list -> nat -> nat option

val pool : nat -> nat list

val colours_used : nat option list -> nat list

val available : nat -> nat option list -> nat option

val inherited_colour :
  equation -> nat -> nat option list -> (nat -> nat -> bool) -> nat -> nat
  option

val inherit_vector :
  equation -> nat -> nat -> nat option list -> (nat -> nat -> bool) -> nat
  option list

val add_newborn :
  nat -> nat option list -> bool -> nat option list * nat option

val node_of : equation list -> marked -> equation

val next_site : equation list -> marked -> nat -> nat

val next_width : equation list -> marked -> nat -> nat

val new_stop :
  equation list -> masking -> formula -> formula -> marked -> (nat -> bool) ->
  nat -> nat -> bool

val crosses_here :
  equation list -> formula -> marked -> nat option list -> (nat -> bool) ->
  bool

val new_vector :
  equation list -> masking -> formula -> formula -> marked -> nat -> nat
  option list -> (nat -> bool) -> nat option list

val advance_colours :
  equation list -> masking -> formula -> formula -> marked -> nat -> nat
  option list -> (nat -> bool) -> nat option list * nat option

type comparison_setup = { before_mask : masking; introduced : formula;
                          proposed : formula; entry_mark : marked;
                          negative_chart : profile_chart;
                          positive_chart : (nat -> profile_chart) }

val make_setup :
  system -> nat -> masking -> formula -> formula -> marked -> comparison_setup

type tagged_state = { neg_index : nat; colours : nat option list;
                      tracks : (nat * nat) table0 }

val tagged_state_dec : tagged_state -> tagged_state -> bool

val track_table : nat list -> (nat -> nat * nat) -> (nat * (nat * nat)) list

val track_at : tagged_state -> nat -> nat * nat

val track_origin : tagged_state -> nat -> nat

val track_index : tagged_state -> nat -> nat

val positive_names : equation list -> tagged_state -> nat list

val tags_from : equation list -> marked -> nat option list

val left_mark : system -> comparison_setup -> tagged_state -> marked

val right_chart :
  system -> comparison_setup -> tagged_state -> nat -> profile_chart

val right_mark : system -> comparison_setup -> tagged_state -> nat -> marked

val follows_old : system -> comparison_setup -> tagged_state -> nat -> bool

val compare_ports : system -> comparison_setup -> tagged_state -> nat list

val state_entry : system -> comparison_setup -> tagged_state

val steps_tags :
  system -> comparison_setup -> tagged_state -> nat -> nat option list * nat
  option

val advanced_left : system -> comparison_setup -> tagged_state -> nat -> nat

val born_colour :
  system -> comparison_setup -> tagged_state -> nat -> nat -> bool

val next_track :
  system -> comparison_setup -> tagged_state -> nat -> nat -> nat * nat

val advanced_state :
  system -> comparison_setup -> tagged_state -> nat -> tagged_state

val compare_successors :
  system -> comparison_setup -> tagged_state -> tagged_state list

val indexed_comparison :
  system -> comparison_setup -> nat -> tagged_state list

val refine_rank : nat -> nat -> nat -> nat

val refined_arena : nat -> arena -> arena

val pair_nat_dec : (nat * nat) -> (nat * nat) -> bool

type comparison_graph =
  tagged_state list
  (* singleton inductive, whose constructor was CompareGraph *)

val make_comparison_graph :
  system -> comparison_setup -> nat -> comparison_graph

val vertex_names : system -> comparison_setup -> comparison_graph -> nat list

val at_vertex :
  system -> comparison_setup -> comparison_graph -> nat -> tagged_state

val vertex_key :
  system -> comparison_setup -> comparison_graph -> tagged_state -> nat

val role_pairs : system -> comparison_setup -> (nat * nat) list

val role_names : system -> comparison_setup -> nat list

val role_pair : system -> comparison_setup -> nat -> nat * nat

val pair_key : system -> comparison_setup -> (nat * nat) -> nat

val positive_key :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat

val move_target :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat

val numbered_ports :
  system -> comparison_setup -> comparison_graph -> port list

val role_present :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> bool

val role_continue :
  system -> comparison_setup -> comparison_graph -> nat -> port -> bool

val canonical_chart : system -> comparison_setup -> nat -> profile_chart

val canonical_index :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat

val unrefined_priority :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat

val comparison_arena : system -> comparison_setup -> comparison_graph -> arena

val strict_arena : system -> comparison_setup -> comparison_graph -> arena

val edge_for :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> port

val row_operand :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat -> expr

val row_projection :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat

val at_rank : nat -> row list -> row list

val key_copy : nat -> (nat -> nat) -> (nat -> expr) -> nat -> row

val allowed : (nat -> nat) -> (nat -> bool) -> nat -> nat -> bool

val copies_of :
  nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> nat -> row list

val copies_on :
  nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> nat list -> row
  list

val all_copied :
  nat -> nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list

val copy_bucket :
  nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list -> (nat ->
  nat) -> nat -> copied_block

val compare_grouped_copy :
  nat -> nat -> (nat -> nat) -> (nat -> bool) -> (nat -> expr) -> row list ->
  (nat -> nat) -> copyEquivalence

val dual_row : row -> row

val source_rows : system -> comparison_setup -> nat -> row list

val role_width : system -> comparison_setup -> comparison_graph -> nat

val priority_cap : system -> comparison_setup -> nat -> nat

val rhs_base :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> expr

val rhs_copy :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> expr

val keep_row :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> bool

val copied_role_rows :
  system -> comparison_setup -> comparison_graph -> nat -> row list

val compare_role :
  system -> comparison_setup -> comparison_graph -> nat -> nat ->
  copyEquivalence

val row_arena_data :
  system -> comparison_setup -> comparison_graph -> nat -> arena_rows

val true_chart_value :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> formula

val base_to_chart :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat ->
  arrow0

val sides_at :
  system -> comparison_setup -> comparison_graph -> nat -> nat list

val roles_at :
  system -> comparison_setup -> comparison_graph -> nat -> nat list

val vals_at : (nat -> formula table0) -> nat -> nat -> formula

val kept_input :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat -> bool

val no_fresh :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat -> bool

val left_piece :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat -> formula

val right_piece :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat -> nat -> formula

val fresh_piece :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat -> formula list

type premise_at = derivation

val padded_premise :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> nat -> premise_at -> derivation

val orient_formula : bool -> formula -> formula

val scalar_rhs :
  equation list -> masking -> marked -> bool -> (nat -> formula) -> formula

val colour_dec : nat option -> nat option -> bool

val minus_colour : nat option -> nat option list -> nat option list

val binary_parts :
  bool -> nat option -> (nat option -> formula) -> (nat option -> formula) ->
  nat option -> formula

val assemble_binary :
  bool -> nat option -> nat option list -> (nat option -> formula) -> (nat
  option -> formula) -> derivation -> derivation -> derivation

val atom_roles :
  system -> comparison_setup -> comparison_graph -> nat -> nat option list

val sequent_part :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat -> nat option -> formula

val mark_part :
  system -> comparison_setup -> comparison_graph -> nat -> nat option ->
  marked

val mask_part :
  system -> comparison_setup -> comparison_graph -> nat -> nat option ->
  masking

val minus_part : nat option -> bool

val marked_head :
  system -> comparison_setup -> comparison_graph -> nat -> nat option

val shape_at :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat option -> formula

type shape_proof = derivation

val shape_to_goal :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> shape_proof -> local_goal

val slot_mask_witness :
  masking -> formula -> formula -> formula -> arrow0 -> arrow0

val left_at : system -> comparison_setup -> comparison_graph -> nat -> marked

val equation_for :
  system -> comparison_setup -> comparison_graph -> nat -> equation

val rule_for : system -> comparison_setup -> comparison_graph -> nat -> crule

type premise_family = nat -> __ -> premise_at

type colour_premise = derivation

val arrange_premise :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> nat -> premise_family -> colour_premise

val no_birth_premise :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> nat -> premise_family -> derivation

val empty_shape :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> shape_proof

val binary_shape :
  system -> comparison_setup -> comparison_graph -> nat -> bool -> (nat ->
  formula table0) -> nat -> premise_family -> shape_proof

val unary_shape :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> premise_family -> shape_proof

val leaf_shape :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> arrow0 -> shape_proof

type reverse_input = port -> nat -> __ -> __ -> __ -> __ -> arrow0

type birth_proofs = nat -> __ -> arrow0

val side_rest :
  system -> comparison_setup -> comparison_graph -> nat -> nat -> nat option
  list

val focus_premise :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> nat -> premise_family -> derivation

val finish_focus :
  system -> comparison_setup -> comparison_graph -> (nat -> formula table0) ->
  nat -> nat -> formula -> formula -> derivation -> shape_proof

val unchanged_fix :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> premise_family -> shape_proof

val recover_birth :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> nat -> reverse_input -> birth_proofs -> arrow0

val fix_shape :
  system -> comparison_setup -> comparison_graph -> nat -> (nat -> formula
  table0) -> nat -> premise_family -> reverse_input -> birth_proofs ->
  shape_proof

val returning_test : arena -> nat list -> nat -> bool

val check_persistence : arena -> nat list -> bool

val comparison_local :
  system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
  birth_proofs -> nat -> (nat -> formula table0) -> (port -> __ -> __ ->
  derivation) -> (port -> nat -> __ -> __ -> __ -> __ -> arrow0) -> local_goal

val replay_checked :
  system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
  birth_proofs -> proof_at

val replay_after_check :
  system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
  birth_proofs -> proof_at option

val comparison_from_replay :
  system -> comparison_setup -> comparison_graph -> nat -> proof_at -> arrow0

val compare_after_check :
  system -> comparison_setup -> comparison_graph -> nat -> arrow0 ->
  birth_proofs -> arrow0 option

val configured :
  system -> nat -> masking -> formula -> formula -> marked -> comparison_setup

val comparison_on :
  system -> nat -> masking -> formula -> formula -> marked -> comparison_graph

val transfer_from_comparison :
  system -> nat -> masking -> formula -> formula list -> formula -> marked ->
  arrow0 -> (nat -> __ -> arrow0) -> arrow0

val simulate_cutfree_binders : system -> nat -> tree

val translate_acyclic : system -> nat -> tree

val translate_cutfree : system -> nat -> tree

val translate_with_normalization : system -> nat -> tree

val translate_cutfree_with_monitor : system -> nat -> tree

val convert_cutfree_checked : equation list -> nat -> tree option

val translate_normalizing_with_monitor : system -> nat -> tree

val greatest_loop_formula : formula

val greatest_loop_system : equation list

val greatest_loop_mark : marked

val arrow_top : formula -> arrow0

val native_comparison : __ -> tree option

val branching_loop_formula : formula

val branching_loop_system : equation list

val mixed_loop_formula : formula

val mixed_loop_system : equation list

val cut_loop_system : equation list

val expanded_cut_loop : equation list

val translate_full_with_monitor : system -> nat -> tree

val translate_by_replay : system -> nat -> tree

val convert_on_verdict : system -> nat -> bool -> tree option

val convert_full_checked : equation list -> nat -> tree option
