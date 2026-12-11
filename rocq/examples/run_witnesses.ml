open Witnesses

let () =
  if not (List.for_all check (mixed_pin_proofs @ mixed_copy_proofs)) then
    failwith "A derived comparison failed the proof checker";
  Printf.printf "%d checked comparison proofs for exact mixed-priority pinning\n"
    (List.length mixed_pin_proofs);
  Printf.printf "%d checked comparison proofs for copying a mixed hierarchy\n"
    (List.length mixed_copy_proofs)
