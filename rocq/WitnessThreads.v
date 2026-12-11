(** Once a thread has committed to its Büchi cutoff, a least binder of
    at most that size cannot be unfolded on the thread. This gives a
    finite point after which it cannot change groups at the newly blocked
    least binder. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress DDSRules PeriodWords RawSubformula SizeToDDS
  PersistenceCompiler.
Import ListNotations.
Set Implicit Arguments.

Theorem least_unfolding_excluded G root run start h slots hits b :
  local_check G root = true -> edge_branch (graph_edges G) root run ->
  (forall n, atomic_trace (run (start+n)) (Cell h (slots n) (slots (S n)) (hits n))) ->
  (forall k, exists n, k <= n /\ hits n = true) ->
  formula_size (FMu b) <= h ->
  forall n, formula_at G (psource (run (start+n))) (slots n) = FMu b ->
    occurrence_event (equation_at G (psource (run (start+n)))) (slots n) <>
       Some (formula_size (FMu b),false).
Proof.
  intros Local [_ [Edges Join]] Atomic Live Small.
  set (e := fun n => run (start+n)).
  set (f := fun n => formula_at G (psource (e n)) (slots n)).
  assert (J : forall n, ptarget (e n) = psource (e (S n))).
  { intro n; unfold e; rewrite Nat.add_succ_r. apply Join. }
  assert (Links : forall n, exists ev, List.In (slots n,slots (S n),ev) (plinks (e n)) /\
                   observed h ev = Some (hits n)).
  { intro n; destruct (Atomic n) as (i&j&ev&I&A&B&T). cbn in A,B. subst i j. eauto. }
  assert (Back : forall a n m, n <= m -> formula_size a <= h -> below a (f m) -> below a (f n)).
  { intros a n m Le Size. induction Le as [|m Le IH]; [trivial|].
    intro F. apply IH. destruct (Links m) as [ev [In O]].
    apply (@backwards_subformula G root (e m) (slots m) (slots (S m)) ev a Local (Edges _) In).
    - intros k flag V. rewrite V in O. cbn [observed] in O.
      destruct (h <=? k) eqn:E; [apply Nat.leb_le in E; lia|discriminate].
    - now rewrite J. }
  intros n B Event. destruct (Links n) as [ev [In O]].
  pose proof (link_event G (e n) (slots n) (slots (S n)) ev (Edges _) In) as E.
  change (occurrence_event (equation_at G (psource (e n))) (slots n) =
          Some (formula_size (FMu b),false)) in Event.
  rewrite E,Event in O. cbn [observed] in O.
  destruct (h <=? formula_size (FMu b)) eqn:K; [|discriminate]. apply Nat.leb_le in K.
  destruct (Live n) as [m [M Hit]]. destruct (Links m) as [t [T V]].
  rewrite Hit in V. destruct t as [[k sign]|]; cbn [observed] in V; try discriminate.
  destruct (h <=? k); [|discriminate]. injection V as A.
  apply andb_true_iff in A as [-> N]. apply Nat.eqb_eq in N as <-.
  destruct (marked_formula G _ _ _ _ (Edges _) T) as [_ [g [H Size]]]. change (f m = FNu g) in H.
  assert (C : below (FNu g) (FMu b)).
  { rewrite <- B. apply (Back _ n m M); [lia|]. rewrite H. apply below_refl. }
  assert (Impossible : FNu g = FMu b) by (apply below_equal_size; [exact C|lia]).
  discriminate.
Qed.

Print Assumptions least_unfolding_excluded.

Definition repeated_port w n := nth (n mod length w) w (Port 0 0 0).

Lemma repeated_port_member w n : w <> [] -> In (repeated_port w n) w.
Proof.
  intro Nonempty; apply nth_In,Nat.mod_upper_bound. destruct w; cbn; congruence.
Qed.

Lemma repeated_port_visits w e t : In e w -> exists n, t <= n /\ repeated_port w n = e.
Proof.
  intro I. apply In_nth_error in I as [j N].
  assert (J : j < length w) by (apply nth_error_Some; now rewrite N).
  exists (j+t*length w); split; [nia|]. unfold repeated_port.
  rewrite Nat.mod_add by lia. rewrite Nat.mod_small by exact J.
  now rewrite (nth_error_nth w j _ N).
Qed.

Definition even_lasso priorities :=
  exists i, Nat.even i = true /\
    (forall n, exists m, n <= m /\ priorities m = i) /\
    (exists n, forall m, n <= m -> i <= priorities m).

Definition continuing_on_lasso a w :=
  exists r t, In r (roles a) /\
    (forall n, t <= n -> present a (source (repeated_port w n)) r = true /\
       continues a r (repeated_port w n) = true) /\
    even_lasso (fun n => priority a (source (repeated_port w n)) r).

Theorem progressing_lassos_supply_persistence a :
  (forall v w, walk (ports a) v w v -> w <> [] -> continuing_on_lasso a w) ->
  finite_persistence a.
Proof.
  intro L. apply persistence_from_closed_walks. intros v w Path Nonempty.
  destruct (L v w Path Nonempty) as (r&t&R&Continues&k&Even&Occur&b&Bound).
  destruct (Occur (t+b)) as [n [N Small]].
  destruct (Continues n ltac:(lia)) as [Present _].
  exists (source (repeated_port w n)),r. repeat split; auto.
  - exists (repeated_port w n). split; [now apply repeated_port_member|reflexivity].
  - now rewrite Small.
  - intros e E. destruct (@repeated_port_visits w e t E) as [m [M <-]].
    exact (proj2 (Continues m M)).
  - intros e E. destruct (@repeated_port_visits w e b E) as [m [M <-]].
    rewrite Small. now apply Bound.
Qed.

Print Assumptions progressing_lassos_supply_persistence.
