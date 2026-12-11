From Coq Require Import Extraction ExtrOcamlBasic.
Require Import Kernel EquationTerms EquationEvidence PersistenceCompiler DirectedExamples DirectedConversion CompilerExamples.

Extraction Language OCaml.
Extraction "generated/directed.ml"
  Kernel.root Kernel.check
  DirectedConversion.directed_convert DirectedConversion.manuscript_convert
  Equations.stream_equations mixed_return exchange_return cut_cycle cut_to_cycle
  EquationTerms.eliminate EquationTerms.eliminate_unfold EquationTerms.close_greatest_outer
  EquationEvidence.compare_hierarchy EquationEvidence.freeze_exact
  EquationEvidence.homogeneous_block EquationEvidence.copy_least EquationEvidence.copy_greatest
  PersistenceCompiler.compile
  ScalarEliminationExample.solve_example ReturningRoleExample.cyclic_example ExactPinExample.pin_proof.
