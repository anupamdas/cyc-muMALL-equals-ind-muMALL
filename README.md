# Cyclic and Inductive proofs coincide for muMALL
A proof that cyclic proofs over muMALL can be simulated by finite ones with (co)induction rules.

Here a cyclic proof is a regular progressing preproof. The Lean development checks this implication, including the reduction from general cyclic proofs to the cut-free case. The manuscript obtains equiprovability using the converse from Figure 4 of [Das, De and Saurin](https://doi.org/10.4230/LIPIcs.FSCD.2022.20).

## Files

- [Manuscript (PDF)](paper/regular-tree-proof.pdf) and [LaTeX source](paper/regular-tree-proof.tex). Section 7 describes the mechanization.
- [Verification guide](VERIFICATION.md) and [Lean definitions](MuMALL/Specification.lean).
- [Core audit](audit/core.txt) and [full audit](audit/full.txt).

## Build

With Elan installed, run the core check from the repository root. This build uses Lean 4.19.0.

```sh
lake build
lake env lean Verify.lean
```

For the unconditional theorem, use a fresh checkout and run the following commands. The subproject pins Lean 4.24.0-rc1 and its automata dependencies.

```sh
cd determinization
lake build
lake env lean Audit.lean
```

The axiom audit for `MuMALL.cyclicToInductive` reports `propext`, `Classical.choice`, and `Quot.sound`.

## Contributors

- **Anupam Das** guided the project.
- **ChatGPT** developed the Lean mechanization and prepared the manuscript and verification guide under Anupam Das’s guidance.
