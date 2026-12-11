# Constructing proof witnesses in Rocq

Prepared for Anupam Das by ChatGPT.

`Arrow A B` is a finite inductive proof of `A ⊸ B`, represented by a tree whose root is `[dual A; B]` and whose inferences pass the Rocq checker. A comparison of valuations returns one such witness per coordinate. Extraction retains the trees and the functions that construct them.

`compare_solutions` works for an arbitrary list of fixed-point signs. It uses the induction hypothesis to compare the inner equations under a proposed outer value, then uses the outer induction or coinduction rule. `freeze_solution` replaces one right-hand side by a constant at its solved value. It returns comparison proofs in both directions for all coordinates of any mixed hierarchy. `freeze_many_solution` applies the result repeatedly while retaining the original coordinate names and priorities. `simultaneous_bound` makes a proof from the premises of a homogeneous block bound.

`discover` uses a worklist to find precisely the reachable part of a finitely bounded decoration graph. A covering set proves termination in Rocq. It is absent from the extracted search over reachable states.

`copy_solutions` uses the meet or join over each fibre of the projection to compare mixed hierarchies. It constructs the comparison trees by induction on the priority blocks. `discover_profile` and `profile_rows_closed` certify the state graph and the scoped equations. `coinduction_at_head` builds a finitary proof at a chosen greatest row using the dual par of the other conclusions as coinvariant. `port_tensor` and `port_with` assemble the local comparison with a specified principal component.

`replay_witness` takes the equations for each role, a proof-producing local inference for each port, and a finite persistence certificate. It stops exits at exact values, finds a returning vertex, and constructs a coinductive proof there. The return role's coinvariant is the dual of the par of the other conclusions. The premises of `replay_witness` include closed equation systems in strict priority order and the exact recovery witnesses used at fresh inputs. `refined_walk_roles` preserves progress when priorities are refined to break ties by vertex.

`full_profile_bound` proves the lower bound at the fully marked root of a locally checked cut-free system, using the constant greatest profile and the tuple of analytic candidates all equal to `1`. `least_unfolding_excluded` proves a property of accepting threads needed for the transfer at a least binder. `progressing_lassos_supply_persistence` lifts eventual continuation on closed walks to the finite persistence condition used by replay.

The upper endpoint `terminal_profile_bound` computes a least solution below the raw masked sequent once every unfolded binder is blocked. `build_upper` executes the induction over binders, taking proof-producing one-step comparisons as a parameter. `assemble_witness` links the upper induction to the discovered profiles and discharges the par of the root sequent. The occupancy vector in `WitnessTags.v` preserves individual occurrence positions and supplies a fresh role whenever a body group is born.

The concrete comparison has its own checked finite graph in `WitnessCompareGraph.v`. A role keeps its colour and profile origin as it continues. `operand_projection` verifies which operand each decorated row copies, and `base_to_chart` gives an inductive proof from the copied value to the prescribed chart value. `comparison_local` builds the local sequent proof uniformly in the premise values, using the exact entry value when a group is born.

`simulate_cutfree_binders` returns a certified inductive tree from cut-free cyclic equations with unfolded binders, given finite persistence of each comparison it uses. Its proof also takes the finite-state property of the executable parity monitor as an explicit premise. `check_persistence_spec` proves that the finite check used by `compare_after_check` recognizes exactly the replay condition. The check enumerates finite sets of vertices and uses the resulting coinduction choices to build the proof.

`comparison_lasso_path` relates a returning comparison walk to a periodic branch of the original equations. `negative_or_old_even` gives the negative winner when the old test rejects. When it accepts, `trace_run_decodes` exposes an actual occurrence thread with a committed size cutoff. `occurrence_owners` follows its positive role through the comparison, and `settling_yields` obtains a lasting role constructively. At a least binder, only the finitely many steps before commitment need to be inspected for a switch. At a greatest binder, any switch establishes a lasting role, and the existence of a winner is decidable on the finite walk. `trace_run_encodes` then certifies acceptance by the lasting role's test. `monitor_supplies_persistence` passes these winners to replay.

## Cut-free specification

`translate_cutfree_with_monitor` takes two propositions about the executable monitor.

- `monitor_finiteness` gives a finite cover of states reachable from the initial state for every bounded Büchi automaton over the proof's ports.
- `lasso_correctness` relates acceptance by the Büchi automaton to the least recurring parity of the concrete `piterman_step` implementation on every ultimately periodic word.

Given those premises, a finite equation system `G`, a root index, `progressingb G root = true`, and `cut_free_system G`, the function returns `{t : tree | certifies (endsequent G root) t}`. The certificate asserts both exact equality of the root sequent and acceptance of the tree by the inductive proof checker. The two monitor propositions are parameters. There are no axiom declarations in this theorem.

`convert_cutfree_checked` performs the progressiveness and cut-free tests before translating. Extraction erases the proofs and retains the program that constructs the tree. The program replays the comparison equations and builds (co)induction steps. The resulting program constructs a single proof from the input.

Run `make -C rocq witnesses` to compile the proofs, check the resulting objects with `rocqchk`, and extract to OCaml. The native examples exercise mixed-priority pinning and copying, local cyclic replay, the endpoint bounds, a masking comparison, and an end-to-end translation of the equation for `νX.X`. They feed the resulting trees to the extracted inductive checker. Use `Audit.v` to inspect the theorem statements and their assumptions directly. The extracted branching example with endsequent `νX.(1 & X)` exceeded a 55-second limit on end-to-end conversion. The separate replay example for that formula completes. The build tests the one-equation loop end to end.

## Full specification

`translate_normalizing_with_monitor` has the same monitor premises and takes `cut_resource_preserves` as an additional proposition. It states the full simulation on finite equation inputs, including systems with cuts. `remove_resource_correct` already checks the final removal of the extra resource from the inductive proof. Rocq checks the local inferences in each expansion fragment and the assignment of reserved indices to their roots. The remaining proof connects the stitched fragments into a cut-free system and lifts occurrence threads along its branches. The [verification guide](DIRECT.md) describes the earlier converter.
