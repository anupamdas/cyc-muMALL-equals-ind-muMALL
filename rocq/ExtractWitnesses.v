From Coq Require Import Extraction ExtrOcamlBasic.
Require Import Kernel WitnessExamples.
Extraction Language OCaml.
Extraction "generated/witnesses.ml" check mixed_pin_proofs mixed_copy_proofs loop_replay_proof profile_example_proofs.
