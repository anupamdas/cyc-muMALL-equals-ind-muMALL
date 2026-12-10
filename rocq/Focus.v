(** Fast finite proof search for the side conditions of coinduction.
    Each exchange used to select a principal formula is recorded in the
    result.  The exhaustive enumerator covers cuts and coinvariants outside
    this search vocabulary. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel.
Import ListNotations.

Fixpoint subformulas (a : formula) : list formula :=
  a :: match a with
       | FPar b c | FTensor b c | FWith b c | FPlus b c =>
           subformulas b ++ subformulas c
       | FMu b | FNu b => subformulas b
       | _ => []
       end.

Fixpoint side_invariant (s : sequent) : formula :=
  match s with
  | [] => FOne
  | [a] => dual a
  | a :: rest => FTensor (dual a) (side_invariant rest)
  end.

Definition focused_rules (hints : list formula) (g : sequent) : list rule :=
  match g with
  | [] => []
  | a :: s =>
    RAx :: match a with
    | FOne => [ROne] | FBot => [RBot] | FTop => [RTop]
    | FPar _ _ => [RPar] | FWith _ _ => [RWith]
    | FPlus _ _ => [RPlusL; RPlusR]
    | FTensor _ _ => map RTensor (seq 0 (S (length s)))
    | FMu _ => [RMu]
    | FNu _ => map RCoind
        (nodup formula_dec (side_invariant s :: FOne :: FTop :: hints))
    | _ => [] end
  end.

Fixpoint first_success {A B : Type} (f : A -> option B) (xs : list A) : option B :=
  match xs with
  | [] => None
  | x :: rest => match f x with Some y => Some y | None => first_success f rest end
  end.

Definition use_rule (solve : sequent -> option tree) (g : sequent) (r : rule) :=
  match premises r g with
  | Some [] => Some (Leaf r g)
  | Some [a] => option_map (Unary r g) (solve a)
  | Some [a;b] =>
      match solve a with None => None | Some x =>
        option_map (Binary r g x) (solve b) end
  | _ => None end.

(** Bring position i to the head by exactly i adjacent exchanges. *)
Fixpoint at_position (i : nat) (g : sequent)
    (f : sequent -> option tree) : option tree :=
  match i with
  | 0 => f g
  | S k => match adjacent k g with
    | Some h => option_map (Unary (REx k) g) (at_position k h f)
    | None => None end
  end.

(** The formula nu X.X admits the coinvariant top with any side context.
    Prefer this short derivation when the binder occurs as a whole slot. *)
Definition universal_nu (g : sequent) : option tree :=
  let close := fun s => match s with
    | FNu (FVar 0) :: side =>
      Some (Binary (RCoind FTop) s (Leaf RTop (FTop :: side))
                   (Leaf RAx [FZero; FTop]))
    | _ => None end in
  first_success (fun i => at_position i g close) (seq 0 (length g)).

Fixpoint focus_visit (depth : nat) (hints : list formula)
   (ancestors : list sequent) (g : sequent) : option tree :=
  match depth with
  | 0 => None
  | S d =>
    if existsb (sequent_eqb g) ancestors then None else
    let search_head := fun goal =>
      first_success (use_rule (focus_visit d hints (g :: ancestors)) goal)
                   (focused_rules hints goal) in
    first_success (fun i => at_position i g search_head) (seq 0 (length g))
  end.

Definition checked_at (g : sequent) (p : option tree) : option tree :=
  match p with
  | Some t => if check t && sequent_eqb (root t) g then Some t else None
  | None => None end.

Lemma checked_at_spec g p t :
  checked_at g p = Some t -> check t = true /\ root t = g.
Proof.
  destruct p as [u|]; cbn; [|discriminate].
  destruct (check u && sequent_eqb (root u) g) eqn:E; [|discriminate].
  intro H. inversion H; subst. apply andb_true_iff in E as [H1 H2].
  now apply sequent_eqb_spec in H2.
Qed.

Definition focus depth hints g := checked_at g (focus_visit depth hints [] g).
