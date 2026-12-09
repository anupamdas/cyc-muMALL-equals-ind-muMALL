# Verifying determinization

This subproject uses Lean 4.24.0-rc1 and pins the AutomataTheory library to commit `f196548710ce1ba8e7d4aa73b1cf846248ecfcb8`. Its McNaughton theorem gives a deterministic Muller automaton for every finite nondeterministic Büchi automaton. The bridge checks that the two libraries use the same run and recurrence conditions. A machine-checked latest-appearance-record construction in `../MuMALL/MullerParity.lean` converts the resulting Muller automaton to one using least recurrent even priority.

From a fresh copy of the project, run the following commands in this directory. The first build may take time to fetch and compile Mathlib dependencies.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build
lake env lean Audit.lean
```

An existing Mathlib cache can speed up the build. The optional cache command before `lake build` is `lake exe cache get Mathlib.Tactic`. The cache supports `USE_FRO_CACHE=1` as an alternative download endpoint. The subproject and its parent use different Lean versions, so use separate project copies if you want to keep both sets of compiled files.

The principal result here is `MuMALL.cyclicToInductive`. It proves that every cyclically provable sequent has a finite inductive proof. The cut-free specialization is `MuMALL.cutFreeTranslation`. Both use `MuMALL.finiteBuchiDeterminization`, and the general result also uses the proved cut normalization in `MuMALL.Result`. Read the main verification guide for the exact specification of regularity, occurrence ancestry and progressiveness. The conditional helper declarations remain available for checking the dependencies individually.

The local axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound` for McNaughton's theorem, the latest-appearance-record conversion, the determinization bridge, and the two assembly theorems.
