# Cyclic and Inductive proofs coincide for muMALL

This repository gives a proof that cyclic and finite inductive proofs derive the same sequents of propositional μMALL. A cyclic proof is a progressing proof tree with finitely many distinct rooted subproofs.

Lean verifies the translation from cyclic proofs to inductive proofs, with cut allowed in both calculi. The proof first absorbs cuts into a single auxiliary formula, then translates cut-free cyclic proofs into finite inductive proofs. The manuscript uses the converse simulation from Figure 4 of [Das, De and Saurin](https://doi.org/10.4230/LIPIcs.FSCD.2022.20) to conclude equiprovability.

## Interactive proof conversion

Enter named cyclic proof equations and inspect both the cyclic derivation and the finite inductive proof in the [μMALL Proof Workbench](https://mumall-proof-workbench.plushechidna8.chatgpt.site). The program is extracted from Rocq to OCaml and compiled to JavaScript. It also runs from the command line with `node rocq/translate.cjs`.

The constructive Rocq development verifies every output, proves direct translation for acyclic proofs and several families of genuine cycles, and gives an exhaustive fallback for inductively provable sequents. Unrestricted totality from finite progress remains open in Rocq. A separate two-clock example shows that extracting a progressing thread on every arbitrary branch from a finite progress check would imply the limited principle of omniscience. [Rocq verification guide](rocq/README.md) · [Finite progress and the two-clock example](rocq/PROGRESS.md)

## Manuscript and formalization

- Read the [manuscript](paper/regular-tree-proof.pdf) or its [LaTeX source](paper/regular-tree-proof.tex). Section 7 describes the Lean mechanization.
- The [verification guide](VERIFICATION.md) explains the statement, definitions, and build procedure. The public theorem statements are in [Specification.lean](MuMALL/Specification.lean).
- The unconditional theorem `MuMALL.cyclicToInductive` is defined in [ConcreteMonitor.lean](determinization/ConcreteMonitor.lean). Its [axiom audit](audit/full.txt) reports `propext`, `Classical.choice`, and `Quot.sound`.

## Build and check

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
- **ChatGPT** developed the cyclic-to-inductive argument, drafted and revised the manuscript, and produced the Lean mechanization and verification guide under Anupam Das’s guidance. The [manuscript](paper/regular-tree-proof.pdf) includes an AI declaration.
