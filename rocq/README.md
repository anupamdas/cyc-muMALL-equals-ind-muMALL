# Constructive proof conversion in Rocq

Prepared for Anupam Das by ChatGPT.

The Rocq converter takes a finite system of cyclic μMALL proof equations and emits a finite tree of inductive inferences. The browser and command line run the automatically extracted program. The converter constructs coinvariants from the proof equations and checks the resulting tree against the requested endsequent.

Rocq proves the full simulation for progressing finite equation systems, including equations with cuts, from two explicit properties of the executable parity monitor. The verification guide states the theorem, its monitor premises, and how to reproduce the extraction. [Verification guide](../VERIFICATION.md) · [Proof construction](WITNESSES.md)

## Entering a proof

The following equations specify a branching cyclic proof. The third equation closes one premise by identity. The other premise returns to the first equation.

```text
s : |- nu X. (a & X), ~a = nu(t)
t : |- a & (nu X. (a & X)), ~a = with(base,s)
base : |- a, ~a = ax
```

The finite proof takes the coinvariant to be $a$. The left premise of coinduction is the identity $\vdash a,a^\perp$. For the right premise $\vdash a^\perp,a\mathbin{\&}a$, use two identities, the additive conjunction rule and exchange. The same construction works for every closed formula in place of $a$.

The first equation is the root by default. Write `root s` to select it by name. The syntax dialog in the application lists all rules, indices and connectives. References may point forwards or backwards. The editor typesets each equation as an inference, with clickable references to its premises. It typesets the inductive output as a finite tree with the coinvariant displayed at each coinduction. Large trees can be expanded one premise at a time. A running conversion can be stopped.

## Running and rebuilding

From the repository root, run the checked-in JavaScript bundle with Node. The command reads a file or standard input and writes a proof in JSON to standard output. The `atoms` array recovers the input names from the numeric identifiers in the tree.

```sh
node rocq/translate.cjs <<'EOF_PROOF'
s : |- nu X. X = nu(s)
EOF_PROOF
```

All proof processing runs in the browser. The worker can be terminated without losing the equations. To use the web interface locally, run `python3 -m http.server --directory web 8000` and open `http://localhost:8000/`. [GitHub Pages workbench](https://anupamdas.github.io/cyc-muMALL-equals-ind-muMALL/)

The checked build used Rocq 9.2, its standard library and independent checker, OCaml 5.3.0, ocamlfind, Yojson and js_of_ocaml 5.9.1. GNU Make and Node are also used. From a checkout with these tools installed, run:

```sh
make -C rocq check
make -C rocq test
```

The first command runs Rocq and `rocqchk`, including the declarations and assumption audits in [Audit.v](Audit.v). The second also rebuilds the browser bundle and runs the native and browser checks. Run `make -C rocq witnesses` to build and run the OCaml examples separately.

Both extraction drivers generate OCaml from the checked Rocq definitions. The browser uses [Extract.v](Extract.v) and the generated [engine.ml](extracted/engine.ml). The native examples use [ExtractWitnesses.v](ExtractWitnesses.v) and [witnesses.ml](extracted/witnesses.ml). The JavaScript bundle and the OCaml JSON bridge handle transport and display. Their callers can check the output independently with [Kernel.check](Kernel.v).

## Specification

A formula is raw de Bruijn syntax with decidable scope. Every input and output sequent consists of closed formulas. An atom has a numeric name and a polarity. Positive bound variables are self-dual in open syntax. Instantiation of a binder removes the bound index and substitutes a closed formula, also under further binders. A context is an ordered list of occurrences. The principal formula is at the head in the Rocq presentation. Exchange is an explicit adjacent swap. A cut or tensor carries the size of the left context and preserves both residual context orders. Identity is available at every closed formula.

A cyclic input consists of a finite list of labelled equations and a root index. A reference denotes the whole unfolding at an equation. Distinct ports and distinct occurrence slots retain their identities even when their sequents display identically. Every listed equation must be locally correct, including unused equations. Only branches reachable from the chosen root enter the progress test. The manuscript starts from a regular nonwellfounded tree. The Rocq theorem takes an explicit finite presentation of it. [Manuscript, Section 7](../paper/regular-tree-proof.pdf)

A finitary output is a tree with an explicit rule and sequent at every node. At a greatest fixed point the only primitive finitary introduction is coinduction. With head-principal order, the premises for $\vdash \nu X.F,\Gamma$ with coinvariant $C$ are $\vdash C,\Gamma$ and $\vdash C^\perp,F(C)$. The calculus includes cut. Checkers enforce scope, arity, formula equality, every premise sequent, and occurrence multiplicities.

| Claim to verify | Declaration | Source |
| --- | --- | --- |
| The executable local finitary rules agree with the declarative rule relation | `premises_sound`, `premises_complete` | [Kernel.v](Kernel.v) |
| Accepted finite trees derive their root, and every derivation has a certificate | `check_sound`, `check_complete` | [Kernel.v](Kernel.v) |
| Local equation checks account for every displayed rule and reference | `local_check_spec`, `graph_edges_spec` | [Equations.v](Equations.v), [Edges.v](Edges.v) |
| Positive functoriality and a proof-producing derived ν-unfolding for arbitrary nested bodies | `ProofTerms.positive_env`, `try_nu_fold_total` | [MuFunctor.v](MuFunctor.v) |
| Finite acceptance is equivalent to local correctness and a manuscript-progressing thread on every ultimately periodic branch | `periodic_manuscript_criterion` | [PeriodicCriterion.v](PeriodicCriterion.v) |
| Every accepted period has a coherent edge-by-edge occurrence witness, including paths stretching across multiple repetitions | `uniform_periodic_characterization`, `accepted_periodic_threads` | [Progress.v](Progress.v), [PeriodRealization.v](PeriodRealization.v) |
| A locally correct presentation satisfying manuscript progressiveness passes the finite test. Rejection gives a periodic branch without a progressing thread | `manuscript_progress_passes`, `rejected_manuscript_branch` | [PeriodicDDS.v](PeriodicDDS.v) |
| An accepted input for which general constructive branch-witness reflection would imply LPO | `graph_reflection_implies_LPO` | [ClockBridge.v](ClockBridge.v), [progress note](PROGRESS.md) |
| Direct total translation on acyclic regions with polynomial ν boundaries | `accessible_finite_fold` | [FiniteFold.v](FiniteFold.v) |
| Direct total translation of two families with genuine infinite branches | `translate_source` in each indicated file | [PolynomialEquations.v](PolynomialEquations.v), [SideCycle.v](SideCycle.v) |
| The executable monitor's marked Büchi state numbers stay within the finite set of states | `trace_buchi_bounded` | [ParityMonitor.v](ParityMonitor.v) |
| The compiler's executable returning-region calculation agrees with reachability in the persistence theorem | `returning_agrees` | [ArenaReplay.v](ArenaReplay.v) |
| Every returned proof is a checked derivation of the requested endsequent | `directed_convert_sound`, `manuscript_convert_sound` | [DirectedConversion.v](DirectedConversion.v) |
| The full simulation, including cuts, produces an inductive certificate under the two executable monitor premises | `translate_full_with_monitor` | [WitnessFullSimulation.v](WitnessFullSimulation.v) |
| The extracted entry point returns a certificate exactly on progressing inputs | `convert_full_accepts` | [WitnessFullSimulation.v](WitnessFullSimulation.v) |

The program first checks local rules and progressiveness on ultimately periodic branches. Simple inputs use direct replay with a context coinvariant. The general path expands cuts, solves marked equations, selects continuing roles in returning components, and constructs the coinduction premises. Both paths produce trees checked against the requested endsequent. The browser worker can be stopped during a long conversion. [Verification guide](WITNESSES.md)
