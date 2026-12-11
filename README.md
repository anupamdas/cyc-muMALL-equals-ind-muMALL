# Cyclic and Inductive proofs coincide for muMALL

This repository gives a proof that cyclic and finite inductive proofs derive the same sequents of propositional μMALL. A cyclic proof is a progressing proof tree with finitely many distinct rooted subproofs.

Lean verifies the translation from cyclic proofs to inductive proofs, with cut allowed in both calculi. The proof first absorbs cuts into a single auxiliary formula, then translates cut-free cyclic proofs into finite inductive proofs. The manuscript uses the converse simulation from Figure 4 of [Das, De and Saurin](https://doi.org/10.4230/LIPIcs.FSCD.2022.20) to conclude equiprovability.

## Interactive proof conversion

The repository's workbench typesets named cyclic equations and the resulting inductive proof. Run the browser interface locally with `python3 -m http.server --directory web 8000` or use the same extracted program with `node rocq/translate.cjs`.

Rocq verifies the full simulation for finite systems of progressing cyclic equations, including cuts, given finite reachability and lasso correctness of the executable parity monitor. It constructs a checked inductive tree with the original endsequent. The browser and CLI run the automatically extracted program. [Rocq verification guide](rocq/WITNESSES.md) · [Build and input syntax](rocq/README.md) · [Two-clock example](rocq/PROGRESS.md)

## Manuscript and formalization

- Read the [manuscript](paper/regular-tree-proof.pdf) or its [LaTeX source](paper/regular-tree-proof.tex). Section 7 describes the Lean mechanization.
- The [verification guide](VERIFICATION.md) explains the statement, definitions, and build procedure. The public theorem statements are in [Specification.lean](MuMALL/Specification.lean).
- The unconditional theorem `MuMALL.cyclicToInductive` is defined in [ConcreteMonitor.lean](determinization/ConcreteMonitor.lean). Its [axiom audit](audit/full.txt) reports `propext`, `Classical.choice`, and `Quot.sound`.

## Build and check

Run `make -C rocq witnesses` to check the Rocq proofs and extract and test the OCaml converter. Run `make -C rocq engine` to rebuild the browser bundle.

With Elan installed, run the core check from the repository root. This build pins Lean 4.19.0 and takes finite Büchi determinization as a theorem parameter.

```sh
lake build
lake env lean Verify.lean
```

To check the unconditional theorem, use a fresh checkout and run the following commands from its root. The subproject pins Lean 4.24.0-rc1 and fetches the automata dependencies on the first build.

```sh
cd determinization
lake build
lake env lean Audit.lean
```

## Contributors

- **Anupam Das** guided the project.
- **ChatGPT** developed the cyclic-to-inductive argument, drafted and revised the manuscript, and produced the Lean and Rocq mechanizations and verification guides under Anupam Das’s guidance. The [manuscript](paper/regular-tree-proof.pdf) includes an AI declaration.
