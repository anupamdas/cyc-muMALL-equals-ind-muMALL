# Verifying the cyclic-to-inductive simulation in Rocq

Prepared for Anupam Das by ChatGPT.

The public theorem yields a **finite inductive proof tree** with the exact ordered endsequent of the given cyclic proof. It covers finite presentations with cuts. The reverse simulation used for equiprovability is Figure 4 of Das, De and Saurin. The manuscript proves the forward implication in terms of rooted subproofs and explains the finite-input Rocq statement in Section 7. [Manuscript](paper/regular-tree-proof.pdf) · [DDS](https://doi.org/10.4230/LIPIcs.FSCD.2022.20)

## Check and reproduce the build

The checked toolchain uses Rocq 9.2 with its standard library and independent checker, OCaml 5.3.0, ocamlfind, Yojson, js_of_ocaml 5.9.1, GNU Make and Node. From the repository root run

```sh
make -C rocq test
```

This compiles the source, runs `rocqchk`, prints the exported types and assumption audits, extracts OCaml, builds the browser engine and runs the native, CLI and worker tests. To run just the proof audit, use `make -C rocq check`. To build and test the native witness extraction, use `make -C rocq witnesses`. The standalone OCaml is generated in `rocq/_build/generated/`. [Build rules](rocq/Makefile) · [Audit](rocq/Audit.v) · [Generated OCaml](rocq/extracted/witnesses.ml)

## The public specification

| Definition or theorem | What to check |
| --- | --- |
| [`Kernel.derives` and `Kernel.check_sound`](rocq/Kernel.v) | The declarative inductive calculus and the soundness of its executable certificate checker. The checker checks ordered sequents, scope, rule premises and the coinvariant at each coinduction. |
| [`Equations.system`](rocq/Equations.v) and [`Edges.progressingb`](rocq/Edges.v) | The input is a finite list of equations with a designated root. Each rule has ordered premise ports. Occurrences are tracked by sequent slots. All equations must pass the local checks. Progressiveness is checked from the chosen root. |
| [`periodic_manuscript_criterion`](rocq/PeriodicCriterion.v) | The finite test succeeds exactly for locally correct inputs whose ultimately periodic branches have a progressing thread in the manuscript’s sense. |
| [`cut_normalization`](rocq/WitnessFullSimulation.v) | The expansion uses cut-free rules, appends the reusable resource to the original root, and preserves the finite progressiveness test. The final discharge is an inductive proof operation checked in [`CutDischargeCorrect.v`](rocq/CutDischargeCorrect.v). |
| [`translate_full_with_monitor`](rocq/WitnessFullSimulation.v) | Given the two monitor premises and `progressingb G root = true`, returns a tree `t` with evidence of `certifies (endsequent G root) t`. The certificate records exact root equality and `check t = true`. |
| [`translate_manuscript_progress`](rocq/WitnessFullSimulation.v) | Takes local correctness and the manuscript progressiveness hypothesis on every infinite branch of the supplied presentation. |
| [`convert_full_checked` and `convert_full_accepts`](rocq/WitnessFullSimulation.v) | Under the same monitor premises, the program returns a certificate exactly when the Boolean input check succeeds. |

## Constructive content and monitor premises

The cut normalization and proof-producing comparison and replay constructions use constructive Rocq logic. The exported simulation takes two explicit propositions about the concrete `piterman_step` function. [Detailed proof guide](rocq/WITNESSES.md)

1. [`monitor_finiteness`](rocq/WitnessSimulation.v) gives a finite cover of the reachable monitor states on the proof’s port alphabet for each bounded Büchi automaton. This supplies termination of reachable-profile discovery.
2. [`lasso_correctness`](rocq/ParityMonitor.v) identifies Büchi acceptance with even least recurring parity of the concrete monitor on each ultimately periodic word. Transfer uses this to find a continuing role for replay.

The two propositions are erased by extraction. The executable computes the monitor transitions and constructs the inductive tree from the input. The theorem’s assumptions concern total correctness for all accepted inputs. An individual output can be verified by checking the tree and its root with the finite proof checker. A clean `Print Assumptions` result means the terms rely on no global axioms. The theorem types show the two explicit premises. [Extraction driver](rocq/Extract.v) · [Theorem and audit](rocq/WitnessFullSimulation.v)

The all-branch progressiveness hypothesis implies finite acceptance constructively. The opposite direction on arbitrary branches entails LPO, as witnessed by the two-clock example. The proof of the simulation uses the equivalence on ultimately periodic branches. [Progress note](rocq/PROGRESS.md)

After coding the input and output by natural numbers, the desired simulation has arithmetical $\Pi^0_2$ form. For each input there is a certificate of the endsequent, with a dummy witness when the decidable input test fails. A classical proof formalized in Peano arithmetic could be constructivized by the negative translation and Friedman’s $A$-translation. The current Rocq proof constructs witnesses directly under the two monitor premises. [Manuscript, Section 7](paper/regular-tree-proof.pdf) · [Friedman](https://doi.org/10.1007/BFb0103100)

## Workbench

The workbench uses the JavaScript compilation of the extracted OCaml with a JSON bridge and a browser worker. It checks the output again before rendering it. To try a cut inside a cycle, choose **Cut on a ν-cycle**. Close the worker with **Stop** during an expensive construction. [GitHub Pages workbench](https://anupamdas.github.io/cyc-muMALL-equals-ind-muMALL/) · [Input and CLI](rocq/README.md) · [Browser bridge](rocq/browser/bridge.ml)
