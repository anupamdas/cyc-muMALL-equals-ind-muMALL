(** The all-blocked upper bound, the full-root lower bound, and the
    induction over unfolded binders. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Equations ProofBuild CompileEquations ParityMonitor MarkedProfiles Transfer.
Import ListNotations.

Definition terminal_step G B s :=
  let e := equation_at G (site s) in
  let parent := raw_slots G B s in
  let ss i := propagate G B s i in
  let child i := raw_slots G B (ss i) in
  let p i := par_identity (child i) in
  let n i := dual (par_list (child i)) in
  let operand i := nth 0 (child i) FZero in
  let bin a b := match lhs e with
    | FPar x y::_ | FPlus x y::_ => (mask B x,mask B y)
    | _ => (a,b) end in
  if nonempty s then
    match label e with
    | CFin RAx | CFin ROne | CFin RTop => identity_on (par_list parent)
    | CFin (RTensor _) =>
        if owns s then
          let q := intro_tensor (operand 0) (operand 1) (p 0) (p 1) in
          pack parent (intro_par (n 0) (n 1) q)
        else pack parent (intro_tensor (n 0) (n 1) (p 0) (p 1))
    | CFin RWith =>
        if owns s then
          pack parent (intro_with (operand 0) (operand 1)
             (intro_plus true (n 0) (n 1) (p 0)) (intro_plus false (n 0) (n 1) (p 1)))
        else intro_with (n 0) (n 1) (pack parent (p 0)) (pack parent (p 1))
    | CNu | CFin RMu =>
        if owns s then
          let a := nth 0 parent FZero in
          pack parent (intro_tensor (dual a) (n 0) (identity_on a) (p 0))
        else pack parent (p 0)
    | CFin RPar =>
        let '(a,b) := bin FZero FZero in
        pack parent (if owns s then intro_par a b (p 0) else p 0)
    | CFin RPlusL | CFin RPlusR =>
        let '(a,b) := bin FZero FZero in
        let l := match label e with CFin RPlusL => true | _ => false end in
        pack parent (if owns s then intro_plus l a b (p 0) else p 0)
    | CFin RBot => pack parent (if owns s then intro_bot (p 0) else p 0)
    | _ => pack parent (p 0)
    end
  else identity_on FBot.

Definition terminal_bound G root B s :=
  let p := profile_at G root B s in
  let rs := rows p in
  let value i := raw G B (mark_at p i) in
  let cand := map (fun r => (name r,value (name r))) rs in
  let pre := map (fun r =>
     (name r,reorder [dual (eval_expr (rhs r) cand);value (name r)]
                     (terminal_step G B (mark_at p (name r))))) rs in
  at_proof (block_bound false rs [] [] cand pre) 0.

Definition one : tree := Leaf ROne [FOne].
Definition full_step G s :=
  let e := equation_at G (site s) in
  match label e with
  | CFin (RTensor _) => intro_bot (intro_tensor FOne FOne one one)
  | CFin RWith => intro_bot (intro_with FOne FOne one one)
  | CFin RAx => intro_bot (pack (lhs e) (Leaf RAx (lhs e)))
  | CFin RTop => intro_bot (pack (lhs e) (Leaf RTop (lhs e)))
  | CFin ROne => intro_bot one
  | _ => identity_on FOne
  end.
Definition full_bound G (p : profile) :=
  let rs := rows p in
  let cand := map (fun r => (name r,FOne)) rs in
  let post := map (fun r =>
     (name r,reorder [FBot;eval_expr (rhs r) cand] (full_step G (mark_at p (name r))))) rs in
  at_proof (block_bound true rs [] [] cand post) 0.

Definition raw_mono G B a P Q (s : marked) p :=
  let pair f :=
    let n := mask ((a,P)::B) f in
    (n,map_inst (mask_variable B a 0 f) P Q p) in
  let D := raw G ((a,Q)::B) s in
  reorder [dual (raw G ((a,P)::B) s);D]
    (pack (raw_slots G ((a,Q)::B) s) (pair_slots (map pair (selected G s)))).

Fixpoint upper_bound G root todo B s : tree :=
  match todo with
  | [] => terminal_bound G root B s
  | a::rest =>
      let A := mask B a in
      let sites := body_sites G a in
      let '(out,inn) := unfold_pair A in
      let finish P lift births :=
        let B' := (a,P)::B in
        let K := profile_value (profile_at G root B' s) 0 in
        cut_on K (transfer G root B a P s lift births) (upper_bound G root rest B' s) in
      match A with
      | FMu b =>
        let entries := map (fun i =>
          let sk := one_slot i in
          let B' := (a,A)::B in
          let v := profile_value (profile_at G root B' sk) 0 in
          (i,trans v (inst b A) A (upper_bound G root rest B' sk) inn)) sites in
        finish A (identity_on A) (at_proof entries)
      | FNu b =>
        let entries := map (fun i => profile_value (profile_at G root B (one_slot i)) 0) sites in
        let summands := A :: entries in
        let P := join_list summands in
        let lift := join_inj summands 0 in
        let birth := at_proof (combine sites (map (join_inj summands) (seq 1 (length sites)))) in
        let B' := (a,P)::B in
        let fP := inst b P in
        let inaug := trans A (inst b A) fP out (map_inst b A P lift) in
        let inputs := map (fun i =>
          let entry := one_slot i in
          let K := profile_value (profile_at G root B' entry) 0 in
          cut_on K (transfer G root B a P entry lift birth)
                  (upper_bound G root rest B' entry)) sites in
        let lower := coind_tree b P (join_from summands fP (inaug::inputs)) in
        cut_on (raw G B' s) (finish P lift birth) (raw_mono G B a P A s lower)
      | _ => bad_tree
      end
  end.

Definition compile_cutfree_raw G i :=
  let g := lhs (equation_at G i) in
  let start := whole G i in
  let profile := make_profile G [] (Some true) start in
  let p := full_bound G profile in
  let q := upper_bound G i (binder_order G) [] start in
  let t := cut_on (profile_value profile 0) p q in
  let without_one := cut_on FOne one t in
  reorder g (unpack g without_one).
