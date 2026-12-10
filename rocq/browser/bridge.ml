(* The transport converts JSON to extracted datatypes. All proof rules,
   progress tests and proof search are implemented in the extracted engine. *)
open Engine
open Js_of_ocaml
module J = Yojson.Basic

let error s = raise (Invalid_argument s)
let rec nat_of_int_acc n acc =
  if n = 0 then acc else nat_of_int_acc (n - 1) (S acc)
let nat_of_int n = if n < 0 then error "negative index" else nat_of_int_acc n O
let rec int_of_nat_acc acc = function
  | O -> acc | S n -> int_of_nat_acc (acc + 1) n
let int_of_nat n = int_of_nat_acc 0 n
let index limit = function
  | `Int i when i >= 0 && i <= limit -> nat_of_int i
  | _ -> error "index outside the input range"
let num n = `Int (int_of_nat n)
let list f = function `List xs -> List.map f xs | _ -> error "expected a list"
let field name = function
  | `Assoc xs -> (try List.assoc name xs with Not_found -> error ("missing " ^ name))
  | _ -> error "expected an object"

let rec formula depth = function
  | `List [`String "zero"] -> FZero | `List [`String "one"] -> FOne
  | `List [`String "bot"] -> FBot | `List [`String "top"] -> FTop
  | `List [`String "atom"; n; `Bool b] -> FAtom (index 200000 n, b)
  | `List [`String "var"; n] -> FVar (index (depth - 1) n)
  | `List [`String "par"; a; b] -> FPar (formula depth a, formula depth b)
  | `List [`String "tensor"; a; b] -> FTensor (formula depth a, formula depth b)
  | `List [`String "plus"; a; b] -> FPlus (formula depth a, formula depth b)
  | `List [`String "with"; a; b] -> FWith (formula depth a, formula depth b)
  | `List [`String "nu"; a] -> FNu (formula (depth+1) a)
  | `List [`String "mu"; a] -> FMu (formula (depth+1) a)
  | _ -> error "malformed formula"

let tag name args = `List (`String name :: args)
let rec formula_json = function
  | FZero -> tag "zero" [] | FOne -> tag "one" []
  | FTop -> tag "top" [] | FBot -> tag "bot" []
  | FVar n -> tag "var" [num n] | FAtom (n,p) -> tag "atom" [num n; `Bool p]
  | FPar (a,b) -> tag "par" [formula_json a;formula_json b]
  | FTensor (a,b) -> tag "tensor" [formula_json a;formula_json b]
  | FPlus (a,b) -> tag "plus" [formula_json a;formula_json b]
  | FWith (a,b) -> tag "with" [formula_json a;formula_json b]
  | FMu a -> tag "mu" [formula_json a] | FNu a -> tag "nu" [formula_json a]

let cyclic_rule width = function
  | `List [`String "one"] -> CFin ROne | `List [`String "top"] -> CFin RTop
  | `List [`String "ax"] -> CFin RAx | `List [`String "bot"] -> CFin RBot
  | `List [`String "plusL"] -> CFin RPlusL | `List [`String "plusR"] -> CFin RPlusR
  | `List [`String "with"] -> CFin RWith | `List [`String "par"] -> CFin RPar
  | `List [`String "mu"] -> CFin RMu | `List [`String "nu"] -> CNu
  | `List [`String "cut"; k; a] -> CFin (RCut (index width k,formula 0 a))
  | `List [`String "tensor"; k] -> CFin (RTensor (index width k))
  | `List [`String "ex"; i] -> CFin (REx (index width i))
  | _ -> error "unknown cyclic rule"

let rule_json = function
  | RAx -> tag "ax" [] | ROne -> tag "one" [] | RBot -> tag "bot" []
  | RTop -> tag "top" [] | RPlusL -> tag "plusL" [] | RPlusR -> tag "plusR" []
  | RWith -> tag "with" [] | RPar -> tag "par" [] | RMu -> tag "mu" []
  | RTensor k -> tag "tensor" [num k] | REx i -> tag "ex" [num i]
  | RCut (k,a) -> tag "cut" [num k;formula_json a]
  | RCoind a -> tag "coind" [formula_json a]
let rec tree_json tree =
  let r,g,kids = match tree with
    | Leaf (r,g) -> r,g,[] | Unary (r,g,p) -> r,g,[p]
    | Binary (r,g,p,q) -> r,g,[p;q] in
  `Assoc ["rule",rule_json r; "seq",`List (List.map formula_json g);
          "children",`List (List.map tree_json kids)]

let graph json =
  let nodes = match field "nodes" json with `List ns -> ns | _ -> error "expected equations" in
  let size = List.length nodes in
  let node n =
    let lhs = list (formula 0) (field "seq" n) in
    { lhs; label=cyclic_rule (List.length lhs) (field "rule" n);
      children=list (index (size-1)) (field "refs" n) } in
  List.map node nodes, index (size-1) (field "root" json)

let status code msg = `Assoc ["status",`String code; "message",`String msg]
let result g r t =
  if check t && sequent_eqb (root t) (goal_at g r) then
    `Assoc ["status",`String "ok"; "tree",tree_json t]
  else error "independent output check failed"
let current = ref None
let prepare input =
  current := None;
  let sys,r = graph (J.from_string (Js.to_string input)) in
  if not (local_check sys r) then
    let row = List.find_index (fun e -> not (equation_check sys e)) sys in
    let message = match row with
      | Some i -> Printf.sprintf "Equation %d: the rule does not have the displayed premises or conclusion." (i+1)
      | None -> "The root does not name an equation." in
    status "rejected" message
  else if not (passes sys r) then status "rejected" "A reachable loop has no progressing thread when repeated."
  else begin current := Some (sys,r); status "ready" "The equations passed the local and finite progress checks." end
let with_graph f = match !current with Some (g,r) -> f g r | None -> error "no accepted graph"
let quick depth = with_graph (fun g r ->
  match fast_at (nat_of_int depth) g r with
  | Some t -> result g r t | None -> status "working" "Searching for a finite derivation.")
let exhaustive () = with_graph (fun g r -> result g r (enumerate_at g r))
let reply f x =
  let answer =
    try f x with
    | Invalid_argument msg -> status "error" msg
    | Stack_overflow -> status "error" "The proof exceeded the browser stack."
    | Out_of_memory -> status "error" "The proof exceeded the available memory."
    | exn -> status "error" (Printexc.to_string exn)
  in Js.string (J.to_string answer)
let () =
  Js.export "muPrepare" (Js.wrap_callback (reply prepare));
  Js.export "muQuick" (Js.wrap_callback (reply quick));
  Js.export "muExhaustive" (Js.wrap_callback (reply exhaustive))
