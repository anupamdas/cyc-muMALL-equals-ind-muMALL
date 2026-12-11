open Directed

let rec count = function
  | Leaf _ -> 1
  | Unary (_, _, p) -> 1 + count p
  | Binary (_, _, p, q) -> 1 + count p + count q

let verify name expected proof =
  if root proof <> expected || not (check proof) then
    failwith ("Invalid certificate for " ^ name)
  else Printf.printf "%s: %d checked inferences\n" name (count proof)

let verify_conversion convert name expected graph =
  match convert graph O with
  | Some proof -> verify name expected proof
  | None -> failwith ("The converter returned no certificate for " ^ name)

let () =
  verify "Returning greatest equation" [FNu (FVar O)] ReturningRoleExample.cyclic_example;
  verify "Nested greatest equations" [FBot; FNu (FWith (FOne, FNu (FVar (S O))))]
    ScalarEliminationExample.solve_example;
  verify "Exact pin of the inner equation" [FMu (FVar O); FNu (FVar O)]
    ExactPinExample.pin_proof;
  let nu_id = FNu (FVar O) in
  verify_conversion manuscript_convert "With return through the manuscript compiler"
    [FNu (FWith (FOne, FVar O))] stream_equations;
  verify_conversion manuscript_convert "Mixed return through the manuscript compiler"
    [FNu (FMu (FVar (S O)))] mixed_return;
  verify_conversion manuscript_convert "Exchange return through the manuscript compiler"
    [nu_id; nu_id] exchange_return;
  verify_conversion directed_convert "Public conversion of a cyclic proof with cut"
    [nu_id] cut_cycle;
  verify_conversion manuscript_convert "Thread born at a cut through the manuscript compiler"
    [nu_id] cut_to_cycle
