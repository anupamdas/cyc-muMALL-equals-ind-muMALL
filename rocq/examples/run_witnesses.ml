open Witnesses

let () =
  if not (List.for_all check mixed_pin_proofs) then
    failwith "A derived comparison failed the proof checker";
  Printf.printf "%d checked comparison proofs for exact mixed-priority pinning\n"
    (List.length mixed_pin_proofs)
