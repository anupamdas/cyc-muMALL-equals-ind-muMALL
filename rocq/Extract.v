From Coq Require Import Extraction ExtrOcamlBasic.
Require Import Kernel Equations Edges Converter.
Extraction Language OCaml.
(* Keep unbounded Peano naturals. No mathematical operation is replaced
   by bounded machine arithmetic in the extracted proof engine. *)
Extraction "generated/engine.ml" local_check equation_check Converter.passes
  Converter.fast_at Converter.enumerate_at Converter.translate check.
