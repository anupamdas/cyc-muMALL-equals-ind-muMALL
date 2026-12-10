(** Finite systems of proof equations. A reference denotes a whole
    subderivation. A premise port and a slot in that premise determine
    the parent occurrence; equality of formulas never determines ancestry. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel.
Import ListNotations.

Inductive crule := CFin (r : rule) | CNu.
Record equation := Equation { lhs : sequent; label : crule; children : list nat }.
Definition system := list equation.

Definition cyclic_premises (r : crule) (g : sequent) : option (list sequent) :=
  match r with
  | CFin (RCoind _) => None
  | CFin k => premises k g
  | CNu =>
      match g with
      | FNu b :: s => Some [inst b (FNu b) :: s]
      | _ => None
      end
  end.

Fixpoint references_match (G : system) (ids : list nat) (ps : list sequent) : bool :=
  match ids, ps with
  | [], [] => true
  | i :: is, p :: qs =>
      match nth_error G i with
      | Some e => sequent_eqb (lhs e) p && references_match G is qs
      | None => false
      end
  | _, _ => false
  end.

Definition equation_check (G : system) (e : equation) : bool :=
  closed_seq (lhs e) &&
  match cyclic_premises (label e) (lhs e) with
  | Some ps => references_match G (children e) ps
  | None => false
  end.
Definition local_check (G : system) (i : nat) : bool :=
  (i <? length G) && forallb (equation_check G) G.

Inductive cyclic_step : crule -> sequent -> list sequent -> Prop :=
| csFinite r g ps : (forall c, r <> RCoind c) -> step r g ps ->
    cyclic_step (CFin r) g ps
| csNu b g : cyclic_step CNu (FNu b :: g) [inst b (FNu b) :: g].

Lemma cyclic_premises_spec r g ps :
  cyclic_premises r g = Some ps <-> cyclic_step r g ps.
Proof.
  split.
  - destruct r as [r|].
    + destruct r; try discriminate; simpl; intro H;
        apply csFinite; try discriminate; now apply premises_sound.
    + destruct g as [|a s]; try discriminate. destruct a; try discriminate.
      inversion 1; constructor.
  - intros H; destruct H as [r g ps D H|]; [|reflexivity].
    destruct r; try (apply premises_complete; assumption).
    exfalso; now apply (D coinv).
Qed.

Definition refers (G : system) (i : nat) (p : sequent) : Prop :=
  exists e, nth_error G i = Some e /\ lhs e = p.

Lemma references_spec G ids ps :
  references_match G ids ps = true <-> Forall2 (refers G) ids ps.
Proof.
  revert ps; induction ids as [|i ids IH]; intros [|p ps]; cbn.
  - split; auto; constructor.
  - split; [discriminate|inversion 1].
  - split; [discriminate|inversion 1].
  - destruct (nth_error G i) as [e|] eqn:E.
    + rewrite andb_true_iff, sequent_eqb_spec, IH. split.
      * intros [H K]. constructor; [exists e; auto|exact K].
      * intros T; inversion T as [|i' p' is qs R Rs]; subst.
        destruct R as [v [V W]]. rewrite E in V. inversion V; auto.
    + split; [discriminate|]. intro T; inversion T as [|i' p' is qs R Rs]; subst.
      destruct R as [v [V _]]. congruence.
Qed.

Definition equation_well_formed (G : system) (e : equation) : Prop :=
  closed_seq (lhs e) = true /\
  exists ps, cyclic_step (label e) (lhs e) ps /\ Forall2 (refers G) (children e) ps.

Lemma equation_check_spec G e :
  equation_check G e = true <-> equation_well_formed G e.
Proof.
  unfold equation_check, equation_well_formed; rewrite andb_true_iff.
  destruct (cyclic_premises (label e) (lhs e)) as [ps|] eqn:E.
  - rewrite references_spec. split.
    + intros [C R]; split; auto. exists ps; split; auto. now apply cyclic_premises_spec.
    + intros [C [qs [H R]]]. apply cyclic_premises_spec in H. rewrite E in H. inversion H; subst; auto.
  - split; [intros [_ H]; discriminate|].
    intros [_ [qs [H _]]]; apply cyclic_premises_spec in H. rewrite E in H. inversion H; subst; auto.
Qed.

Theorem local_check_spec G i :
  local_check G i = true <->
  i < length G /\ forall e, In e G -> equation_well_formed G e.
Proof.
  unfold local_check; rewrite andb_true_iff, Nat.ltb_lt, forallb_forall.
  split; intros [I H]; split; auto; intros e E; apply equation_check_spec; auto.
Qed.

(** Guard both indices against the actual premise before computing the map.
    Positions numbered from zero. A cut introduces slot zero of each premise
    with no parent. Both exposed par operands descend from slot zero. *)
Definition cyclic_parent (e : equation) (port child_slot : nat) : option nat :=
  match cyclic_premises (label e) (lhs e) with
  | Some ps =>
      match nth_error ps port with
      | Some p =>
          if child_slot <? length p then
            match label e with
            | CNu | CFin RMu | CFin RPlusL | CFin RPlusR | CFin RWith =>
                Some child_slot
            | CFin RBot => Some (S child_slot)
            | CFin RPar => Some (pred child_slot)
            | CFin (RTensor k) =>
                match child_slot with
                | 0 => Some 0
                | S _ => Some (if port =? 0 then child_slot else k + child_slot)
                end
            | CFin (REx k) =>
                Some (if child_slot =? k then S k
                      else if child_slot =? S k then k else child_slot)
            | CFin (RCut k _) =>
                match child_slot with
                | 0 => None
                | S j => Some (if port =? 0 then j else k + j)
                end
            | _ => None
            end
          else None
      | None => None
      end
  | None => None
  end.

(** Equal formulas in different slots still exchange distinct occurrences.
    The cut is new at slot zero, also when its formula equals a side formula. *)
Example exchange_equal_occurrences :
  let e := Equation [FOne;FOne] (CFin (REx 0)) [0] in
  (cyclic_parent e 0 0, cyclic_parent e 0 1) = (Some 1, Some 0).
Proof. reflexivity. Qed.
Example cut_ancestry :
  let e := Equation [FOne;FBot] (CFin (RCut 1 FOne)) [0;0] in
  (cyclic_parent e 0 0, cyclic_parent e 1 0,
   cyclic_parent e 0 1, cyclic_parent e 1 1) = (None,None,Some 0,Some 1).
Proof. reflexivity. Qed.
Example par_ancestry :
  let e := Equation [FPar FOne FOne;FOne] (CFin RPar) [0] in
  (cyclic_parent e 0 0, cyclic_parent e 0 1, cyclic_parent e 0 2) =
  (Some 0, Some 0, Some 1).
Proof. reflexivity. Qed.

(** A closed sequent of side formulas g has a canonical coinvariant
    C = tensor of their duals (or 1 for the empty context). The following
    constructors exhibit C,g and package a proof of B(C),g into a proof
    of the coinduction obligation C^perp,B(C). All permutations expand
    to adjacent exchange. *)
Fixpoint context_coinvariant (g : sequent) : formula :=
  match g with
  | [] => FOne
  | [a] => dual a
  | a :: ds => FTensor (dual a) (context_coinvariant ds)
  end.
Fixpoint context_identity (g : sequent) : tree :=
  match g with
  | [] => Leaf ROne [FOne]
  | [a] => Leaf RAx [dual a; a]
  | a :: ds => Binary (RTensor 1) (context_coinvariant g :: g)
                      (Leaf RAx [dual a; a]) (context_identity ds)
  end.

(** Given a derivation with slot k moved to the front, restore order. *)
Fixpoint restore_slot (k : nat) (g : sequent) (p : tree) : option tree :=
  match k with
  | 0 => if sequent_eqb (root p) g then Some p else None
  | S j =>
      match adjacent j g with
      | Some h => option_map (Unary (REx j) g) (restore_slot j h p)
      | None => None
      end
  end.

Fixpoint pack_context (g suffix : sequent) (p : tree) : option tree :=
  match g with
  | [] => Some (Unary RBot (FBot :: suffix) p)
  | [a] => Some p
  | a :: ds =>
      match restore_slot (length ds) (ds ++ a :: suffix) p with
      | None => None
      | Some swapped =>
          match pack_context ds (a :: suffix) swapped with
          | None => None
          | Some small =>
              let d := dual (context_coinvariant ds) in
              Some (Unary RPar (FPar a d :: suffix)
                          (Unary (REx 0) (a :: d :: suffix) small))
          end
      end
  end.

Definition pack_obligation (g : sequent) (b : formula) (p : tree) : option tree :=
  match restore_slot (length g) (g ++ [b]) p with
  | Some q => pack_context g [b] q
  | None => None
  end.

Definition checked_at (g : sequent) (p : tree) : option tree :=
  if sequent_eqb (root p) g && check p then Some p else None.

Lemma checked_at_sound g p q :
  checked_at g p = Some q -> root q = g /\ check q = true /\ derives g.
Proof.
  unfold checked_at; destruct (sequent_eqb (root p) g && check p) eqn:E;
    intro H; try discriminate. inversion H; subst q.
  apply andb_true_iff in E as [R C]; apply sequent_eqb_spec in R.
  split; [exact R|]. split; [exact C|]. rewrite <- R; now apply check_sound.
Qed.

Definition replay_finite (rec : nat -> sequent -> option tree)
    (r : rule) (g : sequent) (ids : list nat) : option tree :=
  match premises r g, ids with
  | Some [], [] => Some (Leaf r g)
  | Some [h], [i] => option_map (Unary r g) (rec i h)
  | Some [h;k], [i;j] =>
      match rec i h with
      | Some p => option_map (Binary r g p) (rec j k)
      | None => None
      end
  | _, _ => None
  end.

(** Replay the equations on sequents specialized at a chosen coinvariant.
    At a greatest unfolding follow its actual premise on B(C),g. A return
    to the original node now has conclusion C,g, closed by context_identity.
    An independently supplied solver can discharge other specialized leaves.
    Every returned candidate is checked at the root by [direct_with]. *)
Fixpoint replay (solve : sequent -> option tree) (fuel : nat) (G : system)
    (i : nat) (g : sequent) : option tree :=
  match fuel with
  | 0 => solve g
  | S n =>
    match nth_error G i with
    | None => None
    | Some e =>
      let recur := replay solve n G in
      let attempt :=
        match label e, children e, g with
        | CFin (RCoind _), _, _ => None
        | CFin r, refs, _ => replay_finite recur r g refs
        | CNu, [k], FNu b :: ds =>
          let c := context_coinvariant ds in
          let t := inst b c in
          match recur k (t :: ds) with
          | Some d =>
              option_map (Binary (RCoind c) g (context_identity ds))
                         (pack_obligation ds t d)
          | None => None
          end
        | _, _, _ => None
        end in
      match attempt with
      | Some p => Some p
      | None =>
          match g with
          | a :: ds =>
              if formula_eqb a (context_coinvariant ds)
              then Some (context_identity ds) else solve g
          | [] => solve []
          end
      end
    end
  end.

Definition direct_with (solve : sequent -> option tree) (fuel : nat)
    (G : system) (i : nat) : option tree :=
  match nth_error G i with
  | Some e =>
      if local_check G i then
        match replay solve fuel G i (lhs e) with
        | Some p => checked_at (lhs e) p
        | None => None
        end
      else None
  | None => None
  end.

Definition direct := direct_with (fun _ => None).

Theorem direct_with_sound solve fuel G i p :
  direct_with solve fuel G i = Some p ->
  exists e, nth_error G i = Some e /\ root p = lhs e /\ check p = true /\ derives (lhs e).
Proof.
  unfold direct_with. destruct (nth_error G i) as [e|] eqn:E; [|discriminate].
  destruct (local_check G i); [|discriminate].
  destruct (replay solve fuel G i (lhs e)) as [q|]; [|discriminate].
  intro H; apply checked_at_sound in H. exists e; auto.
Qed.

Example direct_nu_identity :
  option_map check (direct 3 [Equation [FNu (FVar 0)] CNu [0]] 0) = Some true.
Proof. reflexivity. Qed.

Definition stream_body := FWith FOne (FVar 0).
Definition stream_equations :=
  [Equation [FNu stream_body] CNu [1];
   Equation [FWith FOne (FNu stream_body)] (CFin RWith) [2;0];
   Equation [FOne] (CFin ROne) []].
Example direct_nu_with :
  option_map check (direct 4 stream_equations 0) = Some true.
Proof. reflexivity. Qed.

(** A single unfolding can preserve several, distinguishable resources.
    The resulting finite proof uses a tensor coinvariant and packs its
    par dual in the right-hand premise of the coinduction. *)
Example direct_context :
  let a := FAtom 0 true in let b := FAtom 1 true in
  let g := [FNu (FVar 0);a;b] in
  option_map check (direct 3 [Equation g CNu [0]] 0) = Some true.
Proof. reflexivity. Qed.

Print Assumptions local_check_spec.
Print Assumptions direct_with_sound.
