open Directed

let rec count = function
  | Leaf _ -> 1
  | Unary (_, _, p) -> 1 + count p
  | Binary (_, _, p, q) -> 1 + count p + count q

let verify name expected proof =
  if root proof <> expected || not (check proof) then
    failwith ("Invalid certificate for " ^ name)
  else Printf.printf "%s: %d checked inferences\n" name (count proof)

let () =
  verify "Returning greatest equation" [FNu (FVar O)] ReturningRoleExample.cyclic_example;
  verify "Nested greatest equations" [FBot; FNu (FWith (FOne, FNu (FVar (S O))))]
    ScalarEliminationExample.solve_example;
  verify "Exact pin of the inner equation" [FMu (FVar O); FNu (FVar O)]
    ExactPinExample.pin_proof
