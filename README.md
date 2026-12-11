# Cyclic and Inductive proofs coincide for muMALL

This repository gives a proof that cyclic and finite inductive proofs derive the same sequents of propositional μMALL. A cyclic proof is a progressing proof tree with finitely many distinct rooted subproofs. The forward simulation absorbs cuts into one dischargeable resource and translates the resulting cut-free cyclic proof by a construction of coinvariants. The converse is the simulation in Figure 4 of Das, De and Saurin. [Manuscript](paper/regular-tree-proof.pdf) · [LaTeX source](paper/regular-tree-proof.tex) · [DDS](https://doi.org/10.4230/LIPIcs.FSCD.2022.20)

## Rocq mechanisation

Given a finite system of progressing cyclic equations, including cuts, Rocq constructs a checked inductive tree with the original endsequent. The theorem takes finite reachability and lasso correctness of the concrete parity monitor as two explicit premises. The cut normalization, the remaining simulation and the tree checker are verified in Rocq. Section 7 of the manuscript explains the finite progressiveness test, the obstruction to constructive thread selection on arbitrary branches, and the arithmetical $\Pi^0_2$ form of the simulation. [Verification guide](VERIFICATION.md) · [Theorem](rocq/WitnessFullSimulation.v) · [Two-clock example](rocq/PROGRESS.md)

Run the full checker, extraction and regression tests with the toolchain listed in the guide.

```sh
make -C rocq test
```

## Proof workbench

Enter a cyclic proof as equations. The workbench typesets the equations and the finite inductive proof produced by the automatically extracted converter. [Open the workbench](https://anupamdas.github.io/cyc-muMALL-equals-ind-muMALL/) · [Input syntax and local use](rocq/README.md)

The CLI uses the same executable.

```sh
node rocq/translate.cjs equations.txt
```

## Contributors

- **Anupam Das** guided the project.
- **ChatGPT** developed the cyclic-to-inductive argument, drafted and revised the manuscript, and produced the Rocq mechanisation and proof converter under Anupam Das’s guidance.
