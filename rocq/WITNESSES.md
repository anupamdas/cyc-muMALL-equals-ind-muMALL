# Constructing proof witnesses in Rocq

Prepared for Anupam Das by ChatGPT.

`Arrow A B` is a finite inductive proof of `A ⊸ B`, represented by a tree whose root is `[dual A; B]` and whose inferences pass the Rocq checker. A comparison of valuations returns one such witness per coordinate. Extraction retains the trees and the functions that construct them.

`compare_solutions` works for an arbitrary list of fixed-point signs. It uses the induction hypothesis to compare the inner equations under a proposed outer value, then uses the outer induction or coinduction rule. `freeze_solution` replaces one right-hand side by a constant at its solved value. It returns comparison proofs in both directions for all coordinates of any mixed hierarchy. `freeze_many_solution` applies the result repeatedly while retaining the original coordinate names and priorities. `simultaneous_bound` makes a proof from the premises of a homogeneous block bound.

`discover` uses a worklist to find precisely the reachable part of a finitely bounded decoration graph. A covering set proves termination in Rocq. It is absent from the extracted search over reachable states.

`copy_solutions` uses the meet or join over each fibre of the projection to compare mixed hierarchies. It constructs the comparison trees by induction on the priority blocks. `discover_profile` and `profile_rows_closed` certify the state graph and the scoped equations. `coinduction_at_head` builds a finitary proof at a chosen greatest row using the dual par of the other conclusions as coinvariant. `port_tensor` and `port_with` assemble the local comparison with a specified principal component.

`replay_witness` takes the equations for each role, a proof-producing local inference for each port, and a finite persistence certificate. It stops exits at exact values, finds a returning vertex, and constructs a coinductive proof there. The return role's coinvariant is the dual of the par of the other conclusions. The premises of `replay_witness` include closed equation systems in strict priority order and the exact recovery witnesses used at fresh inputs. `refined_walk_roles` preserves progress when priorities are refined to break ties by vertex.

`full_profile_bound` proves the lower bound at the fully marked root of a locally checked cut-free system, using the constant greatest profile and the tuple of analytic candidates all equal to `1`. `least_unfolding_excluded` proves a property of accepting threads needed for the transfer at a least binder. `progressing_lassos_supply_persistence` lifts eventual continuation on closed walks to the finite persistence condition used by replay.

The upper endpoint `terminal_profile_bound` computes a least solution below the raw masked sequent once every unfolded binder is blocked. `build_upper` executes the induction over binders, taking proof-producing one-step comparisons as a parameter. `assemble_witness` links the upper induction to the discovered profiles and discharges the par of the root sequent. Its comparison argument remains an explicit hypothesis. The occupancy vector in `WitnessTags.v` preserves individual occurrence positions and supplies a fresh role whenever a body group is born.

The concrete comparison has its own checked finite graph in `WitnessCompareGraph.v`. A role keeps its colour and profile origin as it continues. `operand_projection` verifies which operand each decorated row copies, and `base_to_chart` gives an inductive proof from the copied value to the prescribed chart value. `comparison_local` builds the local sequent proof uniformly in the premise values, using the exact entry value when a group is born.

`simulate_cutfree_binders` returns a certified inductive tree from cut-free cyclic equations with unfolded binders, given finite persistence of each comparison it uses. Its proof also takes the finite-state property of the executable parity monitor as an explicit premise. `check_persistence_spec` proves that the finite check used by `compare_after_check` recognizes exactly the replay condition. The check enumerates finite sets of vertices and uses the resulting coinduction choices to build the proof.

Run `make -C rocq witnesses` to check and extract the proof terms to OCaml. The native examples check exact pinning, copying, cyclic replay, the endpoint profile bounds, and an actual masking comparison at a cyclic unfolding. Two obligations remain for the full simulation. A progressing cyclic input must supply finite persistence for its comparisons, and the cut expansion must preserve progress. The [verification guide](DIRECT.md) records the obligations for the earlier converter.


`translate_with_normalization` states the conditional full specification on the finite equation input. It also handles systems without unfolded binders via finite replay. Its two proof obligations beyond the monitor's finite-state property are `progressing_comparisons` and `cut_resource_preserves`. Both are ordinary propositions in the specification. No axiom supplies them.

`comparison_lasso_path` relates a returning comparison walk to a periodic branch of the original equations. `negative_or_old_even` supplies the negative winner on cycles where the old test rejects. `continued_track` and `switched_track` verify how a surviving occurrence stays in its group or enters a fresh one. `periodic_monitor_correct` applies the existing lasso correctness statement to ultimately periodic streams. The remaining persistence proof must use these results to exhibit an accepting positive group when the old test accepts.
