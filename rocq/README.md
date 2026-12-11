# Constructive proof conversion in Rocq

Prepared for Anupam Das by ChatGPT.

This directory contains an executable proof producer for propositional μMALL. Enter a finite system of cyclic proof equations in the [web application](https://mumall-proof-workbench.plushechidna8.chatgpt.site), or run the same program from the command line. The result is a finite tree of ordinary inductive rules. Every output is checked against the stated endsequent before it reaches the renderer.

**Status of the equivalence proof.** Rocq proves output soundness on every input, constructive termination for the source classes below, and completeness of the general search for each inductively provable sequent. One implication is outstanding: every system passing the finite progress check has an inductively provable endsequent. Its precise type is `FullFiniteConversion` in [Converter.v](Converter.v). It is a definition of the proposition to be proved. The corresponding statement with a thread witness on every arbitrary infinite branch is `FullManuscriptConversion`. The theorem `finite_conversion_suffices` shows that the former implies the latter. Both general constructive translation statements remain open in this development. The original unconditional theorem is in the [Lean development](../VERIFICATION.md).

## Entering a proof

The following equations specify a branching cyclic proof. The third equation closes one premise by identity. The other premise returns to the first equation.

```text
s : |- nu X. (a & X), ~a = nu(t)
t : |- a & (nu X. (a & X)), ~a = with(base,s)
base : |- a, ~a = ax
```

The finite proof takes the coinvariant to be $a$. The left premise of coinduction is the identity $\vdash a,a^\perp$. For the right premise $\vdash a^\perp,a\mathbin{\&}a$, use two identities, the additive conjunction rule and exchange. The same construction works for every closed formula in place of $a$.

The first equation is the root by default. Write `root s` to select it by name. The syntax dialog in the application lists all rules, indices and connectives. References may point forwards or backwards. The editor typesets each equation as an inference, with clickable references to its premises. It typesets the inductive output as a finite tree with the coinvariant displayed at each coinduction. Large trees can be expanded one premise at a time. A running search can be stopped.

## Running and rebuilding

From the repository root, run the checked-in JavaScript bundle with Node. The command reads a file or standard input and writes a proof in JSON to standard output. The `atoms` array recovers the input names from the numeric identifiers in the tree.

```sh
node rocq/translate.cjs <<'EOF_PROOF'
s : |- nu X. X = nu(s)
EOF_PROOF
```

To use the web interface locally, run `python3 -m http.server --directory web 8000` and open `http://localhost:8000/`. All proof processing runs in the browser. The worker can be terminated without losing the equations.

The checked build used Rocq 9.2, its standard library and independent checker, OCaml 5.3.0, ocamlfind, Yojson and js_of_ocaml 5.9.1. GNU Make and Node are also used. From a checkout with these tools installed, run:

```sh
make -C rocq check
make -C rocq test
```

The first command kernel-checks the development, runs the assumption audits, and runs `rocqchk` on the proof modules. The second extracts the OCaml program, recompiles the browser bundle and exercises that bundle. The generated [OCaml implementation](extracted/engine.ml) and [interface](extracted/engine.mli) are included. The build regenerates them from [Extract.v](Extract.v). The shipped bundle is [engine.js](../web/engine.js). No classical choice, excluded middle, proof irrelevance, functional extensionality or project-specific axiom is imported by the exported proofs. [Audit.v](Audit.v) prints the main specifications alongside their axiom audits. Audited declarations print `Closed under the global context`.

## Specification

A formula is raw de Bruijn syntax with decidable scope. Every input and output sequent consists of closed formulas. An atom has a numeric name and a polarity. Positive bound variables are self-dual in open syntax. Instantiation of a binder removes the bound index and substitutes a closed formula, also under further binders. A context is an ordered list of occurrences. The principal formula is at the head in the Rocq presentation. Exchange is an explicit adjacent swap. A cut or tensor carries the size of the left context and preserves both residual context orders. Identity is available at every closed formula.

A cyclic input consists of a finite list of labelled equations and a root index. A reference denotes the whole unfolding at an equation. Distinct ports and distinct occurrence slots retain their identities even when their sequents display identically. Every listed equation must be locally correct, including unused equations. Only branches reachable from the chosen root enter the progress test. This is a finite presentation suitable for user input. The manuscript and the Lean theorem start from a regular nonwellfounded tree.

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
| Complete proof search with unbounded cut formulas and coinvariants | `depth_sound`, `rounds_complete`, `fair_proof` | [FairSearch.v](FairSearch.v) |
| What remains to obtain unrestricted constructive totality | `search_iff_provable`, `unrestricted_search_obligation` | [Converter.v](Converter.v) |

## Proof-directed construction

[Compiling the proof without enumerating derivations](DIRECT.md) gives the finite automata interface and the algorithm read from the manuscript. The new extracted components construct formulas and proof terms by elimination of positive equations, exact pinning, and coinduction at a returning component. The current browser's general path still uses the search described below.

## How the program constructs a proof

1. It checks local equations and computes the finite progress condition. The test composes occurrence relations along finite paths. A reachable return can use several elementary loops and an occurrence may return to itself after several traversals of its period. Checking simple cycles separately would give incorrect answers. The [progress note](PROGRESS.md) gives the exact criterion and an explicit obstruction to constructing infinite branch witnesses.
2. It tries direct derivations. The compiler can replay a finite region of the input, including cut and arbitrary ν-unfoldings. To compile a ν-unfold it builds a finite functoriality and coinduction proof, even for a body with alternating nested binders. It also tries to follow cyclic returns with a coinvariant obtained from the side context. This latter attempt may fail and does not affect soundness.
3. When these constructions and bounded proof search do not return a tree, the program searches the finitary calculus by increasing proof height. At each stage the candidate alphabet includes closed subformulas from the graph and a growing enumeration of formula syntax. It tries all adjacent exchanges, context splits, cuts and coinductions using the stage's alphabet. A finite proof has finitely many parameters and a finite height. Rocq proves that some stage therefore finds a proof of each inductively provable sequent. The accessibility proof that licenses unbounded search is erased by extraction.
4. The output path reruns the extracted finite-tree checker and compares the conclusion with the requested root. The parser, OCaml JSON bridge, JavaScript worker, MathML display and compilers are outside the Rocq kernel. The browser runner and command line share the same generated mathematical code. Real runs are subject to available time, stack and memory.

The total direct fragment includes every acyclic reachable graph and every finite region above singleton sequents $\vdash \nu X.P(X)$ where $P ::= X \mid 1 \mid \top \mid P\otimes P \mid P\mathbin{\&}P \mid P\oplus P$. Cycles may pass through those boundary sequents. The output uses $1$ as their coinvariant. A separate direct family is $\vdash \nu X.(A\mathbin{\&}X),A^\perp$ for arbitrary closed $A$. These proofs assume properties of the source or its displayed syntax. They supply their own finite target derivations.

For unrestricted inputs, classical reasoning supplies an external explanation of termination. The trace language of a finite presentation is ω-regular, and a nonempty ω-regular language of counterexamples contains an ultimately periodic branch. With the manuscript's unfolding-size lemma and the existing Lean theorem, acceptance then yields finitary provability. The Rocq proof that each search stage is sound and that search is complete for finitary provability is constructive. The implication from finite acceptance to finitary provability itself remains to be proved constructively.
