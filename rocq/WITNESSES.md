# Constructing proof witnesses in Rocq

Prepared for Anupam Das by ChatGPT.

`Arrow A B` is a finite inductive proof of `A ⊸ B`, represented by a tree whose root is `[dual A; B]` and whose inferences pass the Rocq checker. A comparison of valuations returns one such witness per coordinate. Extraction retains the trees and the functions that construct them.

`compare_solutions` works for an arbitrary list of fixed-point signs. It uses the induction hypothesis to compare the inner equations under a proposed outer value, then uses the outer induction or coinduction rule. `freeze_solution` replaces one right-hand side by a constant at its solved value. It returns comparison proofs in both directions for all coordinates of any mixed hierarchy. `freeze_many_solution` applies the result repeatedly while retaining the original coordinate names and priorities. `simultaneous_bound` makes a proof from the premises of a homogeneous block bound.

`discover` uses a worklist to find precisely the reachable part of a finitely bounded decoration graph. A covering set proves termination in Rocq. It is absent from the extracted search over reachable states.

Run `make -C rocq witnesses` to check the definitions with Rocq and execute the extracted, proof-producing mixed-priority pinning example. The full cyclic-to-inductive theorem remains in progress. The [verification guide](DIRECT.md) records the obligations for the existing converter.
