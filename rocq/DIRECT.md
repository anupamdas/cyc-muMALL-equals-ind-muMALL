# Compiling cyclic proofs to inductive proofs

Prepared for Anupam Das by ChatGPT.

This guide describes the earlier compiler. The [current verification guide](WITNESSES.md) specifies the proof-producing Rocq simulation and the extracted entry point used by the workbench.

`DirectedConversion.directed_convert` consumes a finite system of proof equations and a root index. It first checks the source with `progressingb`. Internally, `compile_accepted` can replay a finite region or close a simple return using its side context. Otherwise it computes an inductive proof by the construction in the manuscript. `manuscript_convert` exercises that construction directly. Both entry points return `Some t` only after checking the entire tree and comparing its conclusion to the source. [DirectedConversion.v](DirectedConversion.v)

| Stage | Executable definition |
| --- | --- |
| Capture occurrence ancestry using premise ports and sequent slots | `cyclic_parent`, `port_links` |
| Replace original cuts with a cut-free system carrying the resource $Q$ | `cut_resource_system`, `discharge` |
| Build trace Büchi transitions and compute compact Safra states | `trace_buchi`, `piterman_step` |
| Form the profile for a start and masking policy | `make_profile`, `rhs_for` |
| Solve prioritized equations and construct comparison evidence | `solve`, `block_bound`, `pin_exact`, `copy_values` |
| Compare successive masking policies, retaining the birth port of a fresh group | `successor`, `transfer_local`, `replay_transfer` |
| Stop a returning component at a coinduction point | `ArenaReplay.build` |
| Construct the final comparison and remove the context packing | `upper_bound`, `full_bound`, `compile_cutfree_raw` |

## The monitor contract

The letters along a branch are pairs of equation index and premise port. The nondeterministic automaton follows one descendant of a selected occurrence. It guesses a threshold size and a time from which all unfoldings on that thread respect the threshold. It records greatest unfoldings of exactly that size as Büchi visits. Blocked principal steps have no outgoing occurrence transition. Rocq proves the state bound needed to treat this as a finite automaton in `trace_buchi_bounded`. [ParityMonitor.v](ParityMonitor.v)

The deterministic monitor computes compact Safra trees using Piterman's transition construction. Acceptance uses the least priority recurring infinitely often. The external correctness statement available to an eventual completeness proof is `lasso_correctness`.

$$
  \forall N,u,v,\quad
  N\text{ bounded}\ \land\ v\ne []\quad\Longrightarrow\quad
  \operatorname{Buchi}(N,uv^\omega)\ \leftrightarrow\
  \operatorname{Parity}(\operatorname{piterman}(N),uv^\omega).
$$

The left-hand side asks for a run visiting accepting states infinitely often. The right-hand side asks for an even recurring minimum on the unique deterministic run. The transition is executable Rocq code retained by extraction. The displayed contract is a proposition that can be assumed independently of that computation. See [ParityMonitor.v](ParityMonitor.v) and [Piterman, 2007](https://doi.org/10.2168/LMCS-3(3:5)2007).

For each returning region, take a finite closed walk visiting every internal premise port and repeat it. Such a walk is built by taking paths to an internal port and back for each port. A name that continues eventually on this branch continues on every internal port. Its least recurring priority is the minimum of its priorities on the region. Rocq proves the finite sufficiency lemma `persistence_from_closed_walks`. The compiler calculates the region and picks such a name by a finite test. The correspondence between its reachability computation and the generic persistence proof is `returning_agrees`. [PersistenceCompiler.v](PersistenceCompiler.v) · [ArenaReplay.v](ArenaReplay.v)

The transfer argument applies the monitor contract only to a prefix followed by repetitions of this walk. If the old test rejects, the dual old role continues with even minimum. If it accepts, take an old progressing thread from its Büchi witness. At a newly blocked least binder the thread can cross its own blocked step only finitely often. A recurrent crossing would force a smaller recurrent greatest unfolding, already blocked by the size ordering. At a newly blocked greatest binder the first crossing puts the thread in an old-policy group permanently. In either case the eventual positive group has a progressing thread from its own start, so its deterministic monitor accepts there. This suffices for persistence along the repeated walk. The two-clock example explains why a witness on every arbitrary infinite branch is a stronger constructive demand. [Manuscript, Sections 3–6](../paper/regular-tree-proof.pdf) · [Progress note](PROGRESS.md)

## How the computation builds proof trees

The full-root profile has a constant even test. Every branch witness that begins later can be extended to a root occurrence because the graph is cut-free. At any start where all greatest unfoldings are blocked, the compiler uses a constant odd test. For a general marking, each row is keyed by its node, marked slots and inherited monitor state. The principal owner supplies tensor or additive conjunction. Other positions supply par or additive disjunction. An empty successor contributes the par unit. Blocking an owned unfolding emits the assigned formula and continues with the remaining marks. [MarkedProfiles.v](MarkedProfiles.v)

The equation solver uses Bekić elimination in priority order, with even priorities interpreted by greatest binders. Its terms are ordinary formulas. The algebra synthesizes primitive proofs of each unfolding, the fixed-point bound for a block, and the two comparisons needed when a variable is stopped at its solution or copied into a decorated arena. Positive functoriality, cut and exchange implement the comparisons. For a homogeneous block the copy argument aggregates the fibre by a finite meet for least binders and by a finite join for greatest binders. [ProofBuild.v](ProofBuild.v) · [CompileEquations.v](CompileEquations.v)

The comparison arena has one negative group with the old policy and positive groups partitioning the surviving slots. When an unfolding produces a fresh body group, the incoming port records its birth even if the group reuses a name. The local rule cuts the body value against its supplied bound, as in the manuscript. On a returning component the compiler chooses a continuing role at minimum even priority and moves its row first in that block. It stops that vertex temporarily at the dual par of the other components. Constructing the premises at the stopped values yields the coinduction obligation. Each recursive replay either moves to an exit that cannot return or removes a live vertex. [Transfer.v](Transfer.v) · [ArenaReplay.v](ArenaReplay.v)

The masking recursion processes unfolded binders by size. For a least binder it uses the masked formula as the assignment. For a greatest binder it takes the join of the masked formula and the older profile values at its body sites. Transfer at those sites and the next masking stage produce the coinduction premise for the join. With all binders blocked, a least block bound compares the profiles to the raw marked formulas. The full-root greatest block bound starts from $1$. Their comparison and par unpacking give the requested sequent. For input cuts the compiler performs this construction on the cut-resource expansion and discharges the resource by finite coinduction. An extra identity summand carries a fresh atom so that the resource is distinct from every original formula. [MaskingCompiler.v](MaskingCompiler.v) · [CutResource.v](CutResource.v)

## Verification and extraction

`manuscript_convert_sound` and `directed_convert_sound` certify every returned tree without axioms. `directed_conversion_complete` states that `directed_convert G i` returns `Some t` whenever `progressingb G i = true`. The [audit](Audit.v) prints this statement, the stage specifications, and the assumptions of the corresponding theorems.

| Checked theorem | Scope |
| --- | --- |
| `map_ent_correct`, `reorder_correct` | The concrete proof-building operations in [ProofBuildCorrect.v](ProofBuildCorrect.v) |
| `inferred_correct`, `head_body_apply`, `valuation_cons` | Unfolding a solved row in both directions and specializing its outer coordinate in [EquationSolverCorrect.v](EquationSolverCorrect.v) |
| `block_bound_correct`, `pin_exact_homogeneous` | Simultaneous bounds for a homogeneous outer block and correctness of `pin_exact_many` on homogeneous systems in [EquationBlockCorrect.v](EquationBlockCorrect.v) and [EquationPinCorrect.v](EquationPinCorrect.v) |
| `upper_bound_correct`, `compile_cutfree_assembly` | The masking induction on the increasing-size schedule and assembly of the cut-free output, given the required terminal, transfer and full-profile bounds in [MaskingCorrect.v](MaskingCorrect.v) |
| `discharge_correct`, `remove_resource_correct` | The finite proof of the dual cut resource and its use in [CutDischargeCorrect.v](CutDischargeCorrect.v) |
| `empty_binders_replay` | Accepted inputs without unfolded binders take the verified finite replay path in [SimulationAssembly.v](SimulationAssembly.v) |
| `directed_complete_from_profile_bounds` | Totality for the actual public entry point given `cutfree_profile_bounds` and `cut_resource_preserves` in [SimulationAssembly.v](SimulationAssembly.v) |

`cutfree_profile_bounds` requires the terminal and full-profile bounds and the transfer theorem for starts used by the masking recursion. `cut_resource_preserves` requires the specific expansion used by the program to pass the finite progress test, to be cut-free, to have an unfolded binder, and to have the original conclusion extended by the resource. The proof of these two statements remains open in this development. For transfer this includes mixed-hierarchy pinning and copying, the decorated local proof constructors, and the connection from an ultimately periodic branch to the continuing role used by replay.

`certified_directed_convert` has a proof-relevant result `{t : tree | certifies (endsequent G i) t}`. It uses `directed_convert` to calculate `t` and takes `directed_conversion_complete` as an explicit premise. Extracting the wrapper erases this premise and emits `assert false` in the `None` branch. The completeness proof is what would establish that this branch is unreachable on accepted sources. The intended determinization dependency is the lasso correctness proposition for the executable monitor. Extraction erases this proposition and retains the transition code. The checked-in extraction still exposes the option-valued converter while the totality premises are open. [SimulationAssembly.v](SimulationAssembly.v) · [ExtractDirected.v](ExtractDirected.v)

Run the commands below from the repository root. The native examples exercise the full construction for conjunction, mixed fixed points, exchange and a thread born at a cut. They also exercise the public converter on a cut inside a cycle. The browser tests invoke the extracted bundle through the same worker as the web page.

```sh
make -C rocq directed
make -C rocq test
```

The program constructs its certificate from the given equations. Both execution paths use finite state discovery, formula operations and recursive replay over the source. The browser can return an error when its stack or memory is exhausted. The full construction can be much more expensive than direct replay, even on small examples with many decorated returns.

In a native OCaml benchmark, forcing the full construction on the two-clock example and on the cut inside a cycle exceeded 35 seconds. The public entry point produced checked proofs of both examples through its shorter replay paths in the browser regression suite. The Rocq examples also check the cut-resource expansion and discharge separately.
