open Witnesses

let () =
  if not (List.for_all check (mixed_pin_proofs @ mixed_copy_proofs)) then
    failwith "A derived comparison failed the proof checker";
  Printf.printf "%d checked comparison proofs for exact mixed-priority pinning\n"
    (List.length mixed_pin_proofs);
  Printf.printf "%d checked comparison proofs for copying a mixed hierarchy\n"
    (List.length mixed_copy_proofs);
  if not (check loop_replay_proof) then
    failwith "The proof extracted from the cyclic replay failed the checker";
  print_endline "Checked inductive proof of nu X. (1 & X) from a cyclic arena";
  if not (List.for_all check profile_example_proofs) then
    failwith "A profile bound failed the proof checker";
  print_endline "Checked both endpoint profile bounds on the cyclic example";
  (match native_comparison (Obj.repr ()) with
   | Some proof when check proof -> print_endline "Checked the full masking comparison on a cyclic unfolding"
   | _ -> failwith "The native masking comparison failed");
  (match convert_cutfree_checked greatest_loop_system O with
   | Some proof when check proof && root proof = [greatest_loop_formula] ->
       print_endline "Converted cut-free cyclic equations into a checked inductive proof"
   | _ -> failwith "The cut-free translator failed");
  let check_conversion graph formula description =
    match convert_full_checked graph O with
    | Some proof when check proof && root proof = [formula] -> print_endline description
    | _ -> failwith description
  in
  check_conversion branching_loop_system branching_loop_formula
    "Converted the branching cyclic equations";
  check_conversion mixed_loop_system mixed_loop_formula
    "Converted cyclic equations with both fixed-point rules";
  if cut_formulas expanded_cut_loop <> [] || not (progressingb expanded_cut_loop O) then
    failwith "The expanded cut cycle failed its input checks";
  print_endline "Expanded a cut on a progressing cycle into progressing cut-free equations";
  check_conversion cut_loop_system greatest_loop_formula
    "Converted a progressing cycle containing a cut";
  match convert_full_checked greatest_loop_system (S O) with
  | None -> ()
  | Some _ -> failwith "The converter accepted an out-of-range root"
