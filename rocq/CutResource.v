(** Expand a cyclic cut into a finite cut-free fragment with a fresh
    resource on each old premise. The holes are original equation indices. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations ProofBuild CompileEquations ParityMonitor.
Import ListNotations.

Definition cut_formulas G :=
  nodup formula_dec (flat_map (fun e =>
    match label e with CFin (RCut _ a) => [a] | _ => [] end) G).
Fixpoint next_atom a :=
  match a with
  | FAtom n _ => S n
  | FMu b | FNu b => next_atom b
  | FPar b c | FTensor b c | FPlus b c | FWith b c => Nat.max (next_atom b) (next_atom c)
  | _ => 0
  end.

(** The extra summand supplies a fresh atom. Consequently the resource
    cannot be confused with any original occurrence by an exchange macro. *)
Definition fresh_generators G cuts :=
  let fresh := fold_right Nat.max 0 (map next_atom (cuts ++ flat_map lhs G)) in
  cuts ++ [FAtom fresh true].

Definition tokens (as_ : list formula) := map (fun a => FTensor a (dual a)) as_.
Definition resource_body j := FPlus FBot (FPlus j (FPar (FVar 0) (FVar 0))).
Definition resource as_ := FMu (resource_body (join_list (tokens as_))).

Inductive fragment :=
| Hole (i : nat)
| FLeaf (r : crule) (g : sequent)
| FUnary (r : crule) (g : sequent) (p : fragment)
| FBinary (r : crule) (g : sequent) (p q : fragment).

Section Expand.
  Variable G : system.
  Variable cuts : list formula.
  Let ts := tokens cuts.
  Let J := join_list ts.
  Let Q := resource cuts.
  Let pair := FPar Q Q.
  Let choices := FPlus J pair.
  Let body := FPlus FBot choices.

  Definition fragment_seq d :=
    match d with Hole i => lhs (equation_at G i) ++ [Q]
    | FLeaf _ g | FUnary _ g _ | FBinary _ g _ _ => g end.
  Definition fail := FLeaf (CFin ROne) [].

  Fixpoint exchanges start distance d :=
    match distance with
    | 0 => d
    | S j =>
        match adjacent (start+j) (fragment_seq d) with
        | Some g => exchanges start j (FUnary (CFin (REx (start+j))) g d)
        | None => fail
        end
    end.
  Fixpoint order_from start (wanted : sequent) d :=
    match wanted with
    | [] => d
    | a::as_ =>
        match seek a (skipn start (fragment_seq d)) with
        | Some j => order_from (S start) as_ (exchanges start j d)
        | None => fail end
    end.
  Definition order g d := order_from 0 g d.
  Definition unary r := FUnary (CFin r).
  Definition unfold_resource s d := unary RMu (Q::s) d.

  Definition discard s d :=
    unfold_resource s (unary RPlusL (body::s) (unary RBot (FBot::s) d)).
  Definition split_resource s d :=
    unfold_resource s (unary RPlusR (body::s)
        (unary RPlusR (choices::s) (unary RPar (pair::s) d))).

  Fixpoint select_token a fs s d :=
    match fs with
    | [] => fail
    | [f] => d
    | f::fs =>
        if formula_eqb a f then unary RPlusL (FPlus f (join_list fs)::s) d
        else unary RPlusR (FPlus f (join_list fs)::s) (select_token a fs s d)
    end.
  Definition spend a s d :=
    unfold_resource s
      (unary RPlusR (body::s)
        (unary RPlusL (choices::s) (select_token (FTensor a (dual a)) ts s d))).

  Definition expand e :=
    let s := lhs e in
    let extra := s ++ [Q] in
    let r := label e in
    match r, children e, s with
    | CFin RAx, [], _ | CFin ROne, [], _ =>
        order extra (discard s (FLeaf r s))
    | CFin (RTensor k), [i;j], FTensor a b :: g =>
        let l := firstn k g ++ [Q] in let h := skipn k g ++ [Q] in
        let base := FBinary (CFin (RTensor (length l))) (FTensor a b :: l ++ h) (Hole i) (Hole j) in
        order extra (split_resource s (order (Q::Q::s) base))
    | CFin (RCut k a), [i;j], _ =>
        let l := firstn k s ++ [Q] in let h := skipn k s ++ [Q] in
        let f := FTensor a (dual a) in
        let base := FBinary (CFin (RTensor (length l))) (f :: l ++ h) (Hole i) (Hole j) in
        let opened := spend a (Q::Q::s) (order (f::Q::Q::s) base) in
        order extra (split_resource s (split_resource (Q::s) opened))
    | _, [], _ => FLeaf r extra
    | _, [i], _ => FUnary r extra (Hole i)
    | _, [i;j], _ => FBinary r extra (Hole i) (Hole j)
    | _, _, _ => fail
    end.
End Expand.

Fixpoint stitch d (reserved : option nat) next
    : nat * table equation * nat :=
  match d with
  | Hole i => (i,[],next)
  | _ =>
      let '(here,after) := match reserved with Some j => (j,next) | None => (next,S next) end in
      match d with
      | Hole i => (i,[],next)
      | FLeaf r g => (here,[(here,Equation g r [])],after)
      | FUnary r g p =>
          let '(i,ps,k) := stitch p None after in
          (here,(here,Equation g r [i])::ps,k)
      | FBinary r g p q =>
          let '(i,ps,k) := stitch p None after in
          let '(j,qs,l) := stitch q None k in
          (here,(here,Equation g r [i;j])::ps++qs,l)
      end
  end.

Fixpoint stitch_all ds i next :=
  match ds with
  | [] => ([],next)
  | d::rest =>
      let '(_,es,k) := stitch d (Some i) next in
      let '(rs,l) := stitch_all rest (S i) k in
      (es ++ rs,l)
  end.
Definition cut_resource_system G cuts :=
  let '(all,n) := stitch_all (map (expand G cuts) G) 0 (length G) in
  map (get (Equation [] (CFin ROne) []) all) (seq 0 n).

Fixpoint token_duals cuts :=
  match cuts with
  | [] => Leaf RTop [FTop]
  | a::rest =>
      let p := intro_par (dual a) a (identity_on a) in
      match rest with
      | [] => p
      | _ => intro_with (dual (FTensor a (dual a))) (dual (join_list (tokens rest)))
                         p (token_duals rest)
      end
  end.
Definition discharge cuts :=
  let one := Leaf ROne [FOne] in
  let j := join_list (tokens cuts) in
  let dup := intro_tensor FOne FOne one one in
  let kept := intro_with FOne (FWith (dual j) (FTensor FOne FOne)) one
                    (intro_with (dual j) (FTensor FOne FOne) (token_duals cuts) dup) in
  cut_on FOne one (coind_tree (dual (resource_body j)) FOne (intro_bot kept)).
