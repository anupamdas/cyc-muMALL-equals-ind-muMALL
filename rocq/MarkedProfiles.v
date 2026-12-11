(** A profile equation belongs to a starting marking with an inherited
    monitor state. The two premises of a binary rule keep separate ports. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations Edges ParityMonitor ProofBuild CompileEquations.
Import ListNotations.

Definition masking := list (formula * formula).
Fixpoint assigned (B : masking) a :=
  match B with [] => None
  | (b,c)::rest => if formula_eqb a b then Some c else assigned rest a
  end.
Definition keys (B : masking) := map fst B.

Fixpoint mask (B : masking) a :=
  match assigned B a with Some c => c | None =>
  match a with
  | FMu b => FMu (mask B b)
  | FNu b => FNu (mask B b)
  | FPar b c => FPar (mask B b) (mask B c)
  | FTensor b c => FTensor (mask B b) (mask B c)
  | FWith b c => FWith (mask B b) (mask B c)
  | FPlus b c => FPlus (mask B b) (mask B c)
  | _ => a
  end end.

Fixpoint mask_variable (B : masking) a depth f :=
  if formula_eqb a f then FVar depth else
  match assigned B f with Some c => c | None =>
  match f with
  | FMu b => FMu (mask_variable B a (S depth) b)
  | FNu b => FNu (mask_variable B a (S depth) b)
  | FPar b c => FPar (mask_variable B a depth b) (mask_variable B a depth c)
  | FTensor b c => FTensor (mask_variable B a depth b) (mask_variable B a depth c)
  | FWith b c => FWith (mask_variable B a depth b) (mask_variable B a depth c)
  | FPlus b c => FPlus (mask_variable B a depth b) (mask_variable B a depth c)
  | _ => f
  end end.

Record marked := Marked { site : nat; slots : list nat }.
Definition marked_dec (a b : marked) : {a=b}+{a<>b}.
Proof. decide equality; [apply list_eq_dec | ]; apply Nat.eq_dec. Defined.
Definition nonempty s := match slots s with [] => false | _ => true end.
Definition owns s := has_nat 0 (slots s).
Definition source_seq G s := lhs (equation_at G (site s)).
Definition whole G i := Marked i (seq 0 (length (lhs (equation_at G i)))).
Definition selected G s := map (fun i => nth i (source_seq G s) FZero) (slots s).
Definition raw_slots G B s := map (mask B) (selected G s).
Definition raw G B s := par_list (raw_slots G B s).
Definition ports_at G s := seq 0 (length (children (equation_at G (site s)))).
Definition propagate G B s p :=
  let l := Letter (site s) p in
  let ps := unblocked_links G (keys B) l in
  Marked (follow_port G l) (flat_map (fun '(i,j,_) =>
    if has_nat i (slots s) then [j] else []) ps).

Record decoration := Decorated { marking : marked; state : monitor }.
Definition decoration_dec (a b : decoration) : {a=b}+{a<>b}.
Proof. decide equality; [apply monitor_dec | apply marked_dec]. Defined.

(** Discover reachable states by breadth-first layers. Iteration for at
    most 2^bits layers does not construct that integer in unary. *)
Section Explore.
  Context {X : Type} (eqd : forall a b : X, {a=b}+{a<>b}).
  Variable next : X -> list X.
  Definition layer (job : list X * list X) :=
    let '(seen,queue) := job in
    let todo := nodup eqd (filter (fun x => if in_dec eqd x seen then false else true)
                                (flat_map next queue)) in
    (seen ++ todo,todo).
  Fixpoint layers bits (job : list X * list X) :=
    match snd job with [] => job | _ =>
      match bits with
      | 0 => layer job
      | S n => layers n (layers n job)
      end
    end.
  Definition explore bits start := fst (layers bits ([start],[start])).
End Explore.

Fixpoint position {X} (eqd : forall x y : X, {x=y}+{x<>y}) (x : X) xs :=
  match xs with [] => 0
  | y::ys => if eqd x y then 0 else S (position eqd x ys)
  end.
(* Names are compact, labels are subsets of [0,n), and the priority
   is bounded by the compact-tree construction. Count those finite data
   along with the underlying node and marked subset. *)
Definition monitor_bits n := let k := S n in 4*k*k+4*k+4.
Definition profile_bits G N := length G + max_width G + monitor_bits (state_count N).

Definition rhs_for G B s (child : nat -> expr) :=
  let e := equation_at G (site s) in
  if nonempty s then
    match label e with
    | CFin (RTensor _) => (if owns s then ETensor else EPar) (child 0) (child 1)
    | CFin RWith => (if owns s then EWith else EPlus) (child 0) (child 1)
    | CNu | CFin RMu =>
        match unfolded e with
        | Some a =>
          match assigned B a with Some b =>
            if owns s then EPar (Constant b) (child 0) else child 0
          | None => child 0 end
        | None => child 0
        end
    | CFin RAx | CFin ROne | CFin RTop => Constant (raw G B s)
    | _ => child 0
    end
  else Constant FBot.

Record profile := Profile {
  states : list decoration;
  transitions : table (list nat);
  rows : list row;
  solution : table formula
}.
Definition get_dec p i := nth i (states p) (Decorated (Marked 0 []) (FixedMonitor false)).
Definition mark_at p i := marking (get_dec p i).
Definition next_at p i k := nth k (get [] (transitions p) i) 0.
Definition profile_value p := at_value (solution p).
Definition profile_rank p i := colour (state (get_dec p i)).

Definition make_profile G B (constant : option bool) s :=
  let N := trace_buchi G (keys B) (slots s) in
  let seed := match constant with Some b => FixedMonitor b | None => initial N end in
  let next d p :=
    let m := propagate G B (marking d) p in
    Decorated m (if nonempty m then
       piterman_step N (Letter (site (marking d)) p) (state d)
       else FixedMonitor false) in
  let ports d := if nonempty (marking d) then ports_at G (marking d) else [] in
  let ds := explore decoration_dec (fun d => map (next d) (ports d))
                           (profile_bits G N) (Decorated s seed) in
  let ids := seq 0 (length ds) in
  let idx d := position decoration_dec d ds in
  let ns := combine ids (map (fun d => map (fun p => idx (next d p)) (ports d)) ds) in
  let rs := sort_rows (map (fun '(i,d) =>
    Row i (colour (state d))
      (rhs_for G B (marking d) (fun k =>
        let x := next d k in if nonempty (marking x) then Reference (idx x)
                                else Constant FBot))) (combine ids ds)) in
  Profile ds ns rs (solve rs []).

Fixpoint insert_binder a bs :=
  match bs with [] => [a]
  | b::tail => if formula_size a <=? formula_size b then a::bs else b::insert_binder a tail
  end.
Definition binder_order G :=
  fold_right insert_binder [] (nodup formula_dec (flat_map (fun e =>
    match unfolded e with Some a => [a] | None => [] end) G)).

Definition body_sites G a :=
  uniq_nat (flat_map (fun e =>
    match unfolded e with
    | Some b => if formula_eqb a b then firstn 1 (children e) else []
    | None => []
    end) G).
Definition one_slot i := Marked i [0].
Definition parity_policy G root B s :=
  let unfolded := binder_order G in
  let no_greatest := forallb (fun a =>
       match a with FNu _ => existsb (formula_eqb a) (keys B) | _ => true end) unfolded in
  match B,unfolded with
  | [],_::_ =>
      if marked_dec s (whole G root) then Some true
      else if no_greatest then Some false else None
  | _,_ => if no_greatest then Some false else None
  end.
Definition profile_at G root B s := make_profile G B (parity_policy G root B s) s.
