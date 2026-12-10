(** A complete enumeration of finitary derivations of a given sequent.
    Each index describes one inference skeleton and finite decoding budget.
    Sequents below the root are reconstructed from rules rather than guessed.
    Cantor numbers are convenient for the proof of exhaustive search; direct
    conversion takes precedence in the interactive program. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Cantor Lia.
Require Import Kernel.
Import ListNotations.
Set Implicit Arguments.

Definition pack (x y : nat) := Cantor.to_nat (x,y).
(** The library inverse iterates along Cantor diagonals. Accumulating the
    current pair keeps this scan tail-recursive in the extracted browser code. *)
Definition next_pair (p : nat * nat) : nat * nat :=
  let '(x,y) := p in match x with 0 => (S y,0) | S j => (j,S y) end.
Fixpoint walk_pairs (n : nat) (p : nat * nat) : nat * nat :=
  match n with 0 => p | S k => walk_pairs k (next_pair p) end.
Definition unpack (n : nat) := walk_pairs n (0,0).
Lemma walk_pairs_commute n : forall p,
    walk_pairs n (next_pair p) = next_pair (walk_pairs n p).
Proof. induction n; cbn [walk_pairs]; auto. Qed.
Lemma unpack_library n : unpack n = Cantor.of_nat n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (walk_pairs n (next_pair (0,0)) = next_pair (Cantor.of_nat n)).
  now rewrite walk_pairs_commute, <-IH.
Qed.
Lemma unpack_pack x y : unpack (pack x y) = (x,y).
Proof. rewrite unpack_library; apply Cantor.cancel_of_to. Qed.

Fixpoint fcode (a : formula) : nat :=
  match a with
  | FZero => pack 0 0 | FTop => pack 1 0 | FBot => pack 2 0 | FOne => pack 3 0
  | FAtom i true => pack 4 i | FAtom i false => pack 5 i | FVar i => pack 6 i
  | FPar b c => pack 7 (pack (fcode b) (fcode c))
  | FTensor b c => pack 8 (pack (fcode b) (fcode c))
  | FPlus b c => pack 9 (pack (fcode b) (fcode c))
  | FWith b c => pack 10 (pack (fcode b) (fcode c))
  | FMu b => pack 11 (fcode b) | FNu b => pack 12 (fcode b)
  end.

Fixpoint fheight (a : formula) : nat :=
  match a with
  | FPar b c | FTensor b c | FPlus b c | FWith b c => S (max (fheight b) (fheight c))
  | FMu b | FNu b => S (fheight b)
  | _ => 1
  end.

Fixpoint read_formula (fuel n : nat) : formula :=
  match fuel with
  | 0 => FZero
  | S d =>
    let '(tag,v) := unpack n in
    let binary f := let '(u,w) := unpack v in f (read_formula d u) (read_formula d w) in
    match tag with
    | 0 => FZero | 1 => FTop | 2 => FBot | 3 => FOne
    | 4 => FAtom v true | 5 => FAtom v false | 6 => FVar v
    | 7 => binary FPar | 8 => binary FTensor | 9 => binary FPlus | 10 => binary FWith
    | 11 => FMu (read_formula d v) | 12 => FNu (read_formula d v)
    | _ => FZero
    end
  end.

Lemma read_formula_code a : forall d, fheight a <= d -> read_formula d (fcode a) = a.
Proof.
  induction a; intros [|d] H; cbn [fheight] in H; try lia;
    try destruct pol; cbn [fcode read_formula]; rewrite !unpack_pack; f_equal; auto; try (apply IHa1; lia); try (apply IHa2; lia); try (apply IHa; lia).
Qed.

Definition rcode (r : rule) : nat :=
  match r with
  | RAx => pack 0 0 | ROne => pack 1 0 | RTop => pack 2 0 | RBot => pack 3 0
  | RPar => pack 4 0 | RTensor k => pack 5 k | RPlusL => pack 6 0 | RPlusR => pack 7 0
  | RWith => pack 8 0 | RMu => pack 9 0 | REx i => pack 10 i
  | RCoind c => pack 11 (fcode c) | RCut k a => pack 12 (pack k (fcode a))
  end.

Definition rheight (r : rule) :=
  match r with RCut _ a | RCoind a => fheight a | _ => 0 end.

Definition read_rule d n :=
  let '(tag,v) := unpack n in
  match tag with
  | 0 => RAx | 1 => ROne | 2 => RTop | 3 => RBot | 4 => RPar | 5 => RTensor v
  | 6 => RPlusL | 7 => RPlusR | 8 => RWith | 9 => RMu | 10 => REx v
  | 11 => RCoind (read_formula d v)
  | 12 => let '(k,u) := unpack v in RCut k (read_formula d u)
  | _ => RAx
  end.

Lemma read_rule_code r d : rheight r <= d -> read_rule d (rcode r) = r.
Proof.
  destruct r; cbn [rheight rcode]; intro H; unfold read_rule; rewrite !unpack_pack;
    now try rewrite read_formula_code.
Qed.

Fixpoint tcode (t : tree) : nat :=
  match t with
  | Leaf r _ => pack (rcode r) 0
  | Unary r _ p => pack (rcode r) (tcode p)
  | Binary r _ p q => pack (rcode r) (pack (tcode p) (tcode q))
  end.
Fixpoint theight (t : tree) : nat :=
  match t with
  | Leaf r _ => S (rheight r)
  | Unary r _ p => S (max (rheight r) (theight p))
  | Binary r _ p q => S (max (rheight r) (max (theight p) (theight q)))
  end.

Fixpoint rebuild (fuel : nat) (g : sequent) (n : nat) : option tree :=
  match fuel with
  | 0 => None
  | S d =>
    let '(rnum,subs) := unpack n in
    let r := read_rule d rnum in
    match premises r g with
    | Some [] => Some (Leaf r g)
    | Some [s] => option_map (Unary r g) (rebuild d s subs)
    | Some [s;t] =>
       let '(u,v) := unpack subs in
       match rebuild d s u, rebuild d t v with
       | Some p, Some q => Some (Binary r g p q) | _, _ => None end
    | _ => None
    end
  end.

Lemma local_premises r g ps : check_local r g ps = true -> premises r g = Some ps.
Proof. intros H; apply check_local_spec in H as [_ H]; now apply premises_complete. Qed.

Lemma rebuild_code p : forall d, theight p <= d -> check p = true ->
  rebuild d (root p) (tcode p) = Some p.
Proof.
  induction p; intros [|d] H E; cbn [theight] in H; try lia;
    cbn [tcode root rebuild]; rewrite unpack_pack, read_rule_code by lia.
  - now rewrite (local_premises _ _ _ E).
  - cbn [check] in E. apply andb_true_iff in E as [L V].
    rewrite (local_premises _ _ _ L), IHp; auto; lia.
  - cbn [check] in E. apply andb_true_iff in E as [L V].
    apply andb_true_iff in V as [V W].
    rewrite (local_premises _ _ _ L), unpack_pack, IHp1, IHp2; auto; lia.
Qed.

Definition candidate_at (g : sequent) (n : nat) : option tree :=
  let '(d,k) := unpack n in
  match rebuild (S d) g k with
  | None => None
  | Some p => if sequent_eqb (root p) g && check p then Some p else None
  end.

Theorem candidate_sound g n p : candidate_at g n = Some p ->
  root p = g /\ check p = true.
Proof.
  unfold candidate_at. destruct (unpack n) as [d k].
  destruct (rebuild (S d) g k) as [t|]; try discriminate.
  destruct (sequent_eqb (root t) g && check t) eqn:E; try discriminate.
  intros [= <-]. apply andb_true_iff in E as [G V].
  apply sequent_eqb_spec in G; auto.
Qed.

Theorem candidate_complete g : derives g -> exists n p, candidate_at g n = Some p.
Proof.
  intros D; apply check_complete in D as [p [<- V]].
  exists (pack (theight p) (tcode p)), p. unfold candidate_at; rewrite unpack_pack.
  rewrite rebuild_code by (auto; lia).
  rewrite (proj2 (sequent_eqb_spec _ _) eq_refl), V; reflexivity.
Qed.

Print Assumptions candidate_sound.
Print Assumptions candidate_complete.
