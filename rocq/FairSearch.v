(** Complete bounded-depth backwards search. Unlike proof-code enumeration,
    this search generates only rules for the current goal. The alphabet
    enumerates formulas for cuts and for coinduction; exchange can realize
    every ordering of a context. A depth bound makes each round terminate. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Enumeration Focus Totality.
Import ListNotations.
Set Implicit Arguments.

Definition choices (alphabet : list formula) (g : sequent) : list rule :=
  focused_rules alphabet g ++
  map REx (seq 0 (length g)) ++
  flat_map (fun a => map (fun k => RCut k a) (seq 0 (S (length g)))) alphabet.

Lemma found_earlier {A B} (f : A -> option B) xs x y :
  In x xs -> f x = Some y -> exists z, first_success f xs = Some z.
Proof.
  intros I E. induction xs as [|a xs IH]; [contradiction|].
  cbn [first_success]. destruct (f a) as [z|] eqn:H; eauto.
  destruct I as [<-|I]; [congruence|auto].
Qed.

Definition parameters (r : rule) :=
  match r with RCut _ a | RCoind a => [a] | _ => [] end.

Lemma choice_covers r g ps alphabet :
  Kernel.step r g ps -> incl (parameters r) alphabet -> In r (choices alphabet g).
Proof.
  intros H A. destruct H; unfold choices.
  all: try (apply in_or_app; left; cbn [focused_rules]; simpl; tauto).
  - apply in_or_app; right; apply in_or_app; right. apply in_flat_map.
    exists a; split; [apply A; now left|]. apply in_map_iff. exists (length x); split; [reflexivity|]. apply in_seq. rewrite length_app; lia.
  - apply in_or_app; right; apply in_or_app; left. apply in_map, in_seq.
    rewrite length_app; cbn; lia.
  - apply in_or_app; left; cbn [focused_rules]; right; apply in_map, in_seq.
    rewrite length_app; lia.
  - apply in_or_app; left; cbn [focused_rules]; right; apply in_map.
    apply nodup_In. right; right; right. apply A; now left.
Qed.

Fixpoint all_parameters (p : tree) : list formula :=
  match p with
  | Leaf r _ => parameters r
  | Unary r _ q => parameters r ++ all_parameters q
  | Binary r _ q z => parameters r ++ (all_parameters q ++ all_parameters z)
  end.
Fixpoint proof_height (p : tree) : nat :=
  match p with Leaf _ _ => 1 | Unary _ _ q => S (proof_height q)
  | Binary _ _ q z => S (max (proof_height q) (proof_height z)) end.

(** Bounded search can return any first derivation, hence prove completeness
    using a predicate that also verifies every alternative it might choose. *)
Lemma use_rule_checked solve g r t :
  closed_seq g = true -> (forall s p, solve s = Some p -> root p = s /\ check p = true) ->
  use_rule solve g r = Some t -> root t = g /\ check t = true.
Proof.
  intros C sound. unfold use_rule.
  destruct (premises r g) as [[|a [|b [|c more]]]|] eqn:E; try discriminate.
  - intros [= <-]. split; [reflexivity|]. apply check_local_spec. auto using premises_sound.
  - destruct (solve a) as [p|] eqn:H; simpl; try discriminate. intros [= <-].
    destruct (sound _ _ H) as [R K]; split; [reflexivity|]. cbn [check]; rewrite R,K,andb_true_r.
    apply check_local_spec; auto using premises_sound.
  - destruct (solve a) as [p|] eqn:H; try discriminate.
    destruct (solve b) as [q|] eqn:J; simpl; try discriminate. intros [= <-].
    destruct (sound _ _ H) as [R K], (sound _ _ J) as [S L].
    split; [reflexivity|]. cbn [check]; rewrite R,S,K,L,andb_true_r.
    apply check_local_spec; auto using premises_sound.
Qed.

(* Checking closure at each goal also handles external raw syntax. *)
Fixpoint solve_depth alphabet d g : option tree :=
  match d with
  | 0 => None
  | S k => if closed_seq g then
      first_success (use_rule (solve_depth alphabet k) g) (choices alphabet g)
      else None
  end.

Lemma first_witness {A B} (f : A -> option B) xs y :
  first_success f xs = Some y -> exists x, In x xs /\ f x = Some y.
Proof.
  induction xs as [|a xs IH]; cbn; [discriminate|].
  destruct (f a) as [b|] eqn:E.
  - intros [= <-]; exists a; auto.
  - intro H; destruct (IH H) as [x [I V]]; exists x; auto.
Qed.

Lemma depth_sound alphabet d g t :
  solve_depth alphabet d g = Some t -> root t = g /\ check t = true.
Proof.
  revert g t. induction d; intros g t; cbn [solve_depth]; [discriminate|].
  destruct (closed_seq g) eqn:C; [|discriminate].
  intro E. apply first_witness in E as [r [R E]]. eapply use_rule_checked; eauto.
Qed.

Lemma depth_covers alphabet p :
  check p = true -> incl (all_parameters p) alphabet ->
  forall d, proof_height p <= d -> exists t, solve_depth alphabet d (root p) = Some t.
Proof.
  induction p as [r g|r g p IH|r g p IH q JH]; cbn [check all_parameters root proof_height];
     intros C A [|d] D; try lia.
  - apply check_local_spec in C as [G T]. cbn [solve_depth]. rewrite G.
    eapply found_earlier with (x:=r); [exact (choice_covers T A)|].
    unfold use_rule; now rewrite (premises_complete T).
  - apply andb_true_iff in C as [L K]. apply check_local_spec in L as [G T].
    destruct (IH K) with (d:=d) as [u U]; [intros a I; apply A,in_or_app; auto|lia|].
    cbn [solve_depth]; rewrite G. eapply found_earlier with (x:=r).
    + apply (choice_covers T). intros a I; apply A,in_or_app; auto.
    + unfold use_rule; now rewrite (premises_complete T),U.
  - apply andb_true_iff in C as [L K]; apply andb_true_iff in K as [P Q].
    apply check_local_spec in L as [G T]. destruct (IH P) with (d:=d) as [u U].
    + intros a I; apply A,in_or_app; right; apply in_or_app; auto.
    + lia.
    + destruct (JH Q) with (d:=d) as [v V].
      * intros a I; apply A,in_or_app; right; apply in_or_app; auto.
      * lia.
      * cbn [solve_depth]; rewrite G. eapply found_earlier with (x:=r).
        -- apply (choice_covers T). intros a I; apply A,in_or_app; auto.
        -- unfold use_rule; now rewrite (premises_complete T),U,V.
Qed.

Definition alphabet_at hints n :=
  nodup formula_dec (hints ++ map (read_formula n) (seq 0 (S n))).
Definition round hints g n := solve_depth (alphabet_at hints n) (S n) g.

Definition formula_budget a := max (fheight a) (fcode a).
Definition vocabulary_budget xs := fold_right max 0 (map formula_budget xs).

Lemma budget_bounds a xs : In a xs -> formula_budget a <= vocabulary_budget xs.
Proof.
  induction xs as [|b bs IH]; [contradiction|].
  intros [<-|I]; cbn [vocabulary_budget map fold_right]; [lia|].
  specialize (IH I). unfold vocabulary_budget in *; cbn; lia.
Qed.

Lemma alphabet_covers hints as_ n : vocabulary_budget as_ <= n ->
   incl as_ (alphabet_at hints n).
Proof.
  intros H a I. pose proof (budget_bounds _ _ I) as K. unfold formula_budget in K.
  unfold alphabet_at. apply nodup_In,in_or_app; right; apply in_map_iff.
  exists (fcode a); split; [apply read_formula_code; lia|apply in_seq; lia].
Qed.

Theorem rounds_complete hints g : derives g -> exists n t, round hints g n = Some t.
Proof.
  intro D. apply check_complete in D as [p [<- C]].
  pose (n := max (proof_height p) (vocabulary_budget (all_parameters p))).
  exists n. unfold round. apply depth_covers; [exact C|apply alphabet_covers|]; unfold n; lia.
Qed.

Definition fair_proof (hints : list formula) g (H : derives g) : {t : tree | root t = g /\ check t = true}.
Proof.
  destruct (@search tree (round hints g) (rounds_complete hints H)) as [t E].
  exists t. destruct E as [n E]. eapply depth_sound; exact E.
Defined.

Print Assumptions rounds_complete.
Print Assumptions fair_proof.
