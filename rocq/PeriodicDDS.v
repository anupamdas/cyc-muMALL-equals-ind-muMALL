(** Progressiveness in the manuscript sense implies acceptance of the finite
    test. We only inspect a supplied thread on an ultimately periodic branch.
    The unique parent of a premise occurrence forces the sequence of slots
    and phases on that thread to repeat. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Focus Equations Progress Edges Orbit DDSRules PeriodWords.
Import ListNotations.
Set Implicit Arguments.

Definition inf_often (p : nat -> Prop) := forall k, exists n, k <= n /\ p n.

Lemma inf_tail p d : inf_often p -> inf_often (fun n => p (d+n)).
Proof.
  intros H k. destruct (H (d+k)) as [n [B E]].
  exists (n-d); split; [lia|]. replace (d+(n-d)) with n by lia; exact E.
Qed.

Lemma inf_from_tail p d : inf_often (fun n => p (d+n)) -> inf_often p.
Proof.
  intros H k. destruct (H k) as [n [B E]]; exists (d+n); split; [lia|exact E].
Qed.

Lemma repeated_period {A} (f:nat -> A) p
    (H:forall n, f(n+p)=f n) n k : f (n + k * p) = f n.
Proof.
  induction k as [|k IH]; [now rewrite Nat.add_0_r|].
  replace (n+S k*p) with ((n+k*p)+p) by lia. now rewrite H.
Qed.

Lemma read_residue {A} (f:nat->A) p (P:0<p)
    (H:forall n, f(n+p)=f n) n : f n = f (n mod p).
Proof.
  pose proof (@repeated_period A f p H (n mod p) (n/p)) as E.
  replace (n mod p+n/p*p) with n in E by (pose proof (Nat.div_mod n p ltac:(lia)); nia).
  exact E.
Qed.

Lemma residue_previous p n m (P:0<p) :
  S n mod p = S m mod p -> n mod p = m mod p.
Proof.
  intro E. replace (S n) with (n+1) in E by lia. replace (S m) with (m+1) in E by lia.
  rewrite <- (Nat.Div0.add_mod_idemp_l n 1 p), <- (Nat.Div0.add_mod_idemp_l m 1 p) in E.
  assert (B := Nat.mod_upper_bound n p ltac:(lia)).
  assert (C := Nat.mod_upper_bound m p ltac:(lia)).
  destruct (Nat.eq_dec (n mod p+1) p) as [N|N], (Nat.eq_dec (m mod p+1) p) as [M|M]; try lia.
  - rewrite N, Nat.Div0.mod_same, Nat.mod_small in E by lia; lia.
  - rewrite M, Nat.Div0.mod_same, Nat.mod_small in E by lia; lia.
  - rewrite (Nat.mod_small (n mod p+1) p), (Nat.mod_small (m mod p+1) p) in E by lia; lia.
Qed.

Definition nat_pair_dec (x y : nat * nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** A fixed finite phase plus a premise occurrence has a unique predecessor.
    The orbit lemma does not ask us to select a recurrent value of an
    arbitrary stream. *)
Lemma periodic_tail_slots (edges:nat->pedge) (p:nat) (P:0<p)
    (per:forall n, edges(n+p)=edges n)
    (q:nat->nat) (slots:list nat) (bound:forall n, In (q n) slots)
    (unique:forall n m, edges n=edges m -> q(S n)=q(S m) -> q n=q m) :
  exists d, 0<d /\ forall n, q(n+d)=q n /\ edges(n+d)=edges n.
Proof.
  set (key := fun n => (n mod p,q n)).
  set (cover := flat_map (fun i => map (fun s:nat => (i,s)) slots) (seq 0 p)).
  assert (C : forall n, In (key n) cover).
  { intro n. apply in_flat_map. exists (n mod p); split.
    - apply in_seq. pose proof (Nat.mod_upper_bound n p ltac:(lia)); lia.
    - unfold key. apply in_map_iff; exists (q n); auto. }
  assert (Back : forall n m, key (S n)=key (S m) -> key n=key m).
  { intros n m E. injection E; intros Eq Er.
    assert (R : n mod p=m mod p) by (now apply residue_previous).
    assert (J : edges n=edges m) by (rewrite (@read_residue _ edges p P per n), (@read_residue _ edges p P per m); congruence).
    unfold key. f_equal; auto. }
  destruct (@inverse_orbit_periodic _ nat_pair_dec cover key C Back) as [d [D J]].
  exists d; split; auto. intro n; specialize (J n).
  injection J; intros Eq Er. split; auto.
  rewrite (@read_residue _ edges p P per (n+d)), (@read_residue _ edges p P per n); congruence.
Qed.

Lemma next_principal {A} (f:nat->A) (pr:nat->bool)
  (side: forall n, pr n=false -> f(S n)=f n) k :
  (exists j, k<=j /\ pr j=true) ->
  exists j, k<=j /\ pr j=true /\ f j=f k.
Proof.
  assert (scan : forall d i, pr (i+d)=true ->
    exists j, i<=j /\ pr j=true /\ f j=f i).
  { induction d as [|d IH]; intros i T; [rewrite Nat.add_0_r in T; exists i; auto|].
    destruct (pr i) eqn:I; [exists i; auto|].
    replace (i+S d) with (S i+d) in T by lia.
    destruct (IH (S i) T) as [j [B [E F]]].
    exists j; split; [lia|]. split; auto. now rewrite F, side. }
  intros [j [L E]]. apply (scan (j-k)); replace (k+(j-k)) with j by lia; auto.
Qed.

Lemma subformula_size a f : In a (subformulas f) -> formula_size a <= formula_size f.
Proof.
  induction f; cbn [subformulas]; intros [<-|T]; try apply Nat.le_refl; try contradiction;
    cbn [formula_size]; try (apply in_app_iff in T; destruct T as [T|T]);
    first [specialize (IHf1 T) | specialize (IHf2 T) | specialize (IHf T)]; lia.
Qed.

(** Every index of a thread refers to an actual occurrence. The offset [d]
    permits a thread to start after the beginning of the branch, including at
    a formula introduced by a cut. The subformula test includes binder bodies. *)
Definition manuscript_thread G (run:nat->pedge) : Prop :=
  exists (d:nat) (q:nat->nat) (body:formula),
    (forall n, q n < length (lhs (equation_at G (psource (run(d+n)))))) /\
    (forall n, exists ev, In (q n, q (S n), ev) (plinks (run(d+n)))) /\
    inf_often (fun n => principal (equation_at G (psource (run(d+n)))) (q n)=true) /\
    inf_often (fun n => formula_at G (psource (run(d+n))) (q n) = FNu body) /\
    forall a, inf_often (fun n => formula_at G (psource (run(d+n))) (q n)=a) ->
              In (FNu body) (subformulas a).

Definition manuscript_progress G root : Prop :=
  forall run, edge_branch (graph_edges G) root run -> manuscript_thread G run.

Theorem manuscript_on_periodic G root run :
  local_check G root = true -> edge_branch (graph_edges G) root run ->
  eventually_periodic run -> manuscript_thread G run -> size_thread run.
Proof.
  intros local [_ [valid connected]] (offset&p&P&rep) (d&q&b&bounded&links&Hpr&Hnu&Hleast).
  set (edges := fun n => run (d+(offset+n))).
  set (slots := fun n => q (offset+n)).
  set (fm := fun n => formula_at G (psource (edges n)) (slots n)).
  set (pr := fun n => principal (equation_at G (psource (edges n))) (slots n)).
  set (ev := fun n => occurrence_event (equation_at G (psource (edges n))) (slots n)).
  assert (per : forall n, edges(n+p)=edges n).
  { intro n. unfold edges. replace (d+(offset+(n+p))) with (offset+(d+n)+p) by lia.
    rewrite rep; f_equal; lia. }
  assert (src : forall n, In (edges n) (graph_edges G)) by (intro n; apply valid).
  assert (E : forall n, In (slots n,slots(S n),ev n) (plinks (edges n))).
  { intro n. destruct (links (offset+n)) as [a A].
    specialize (link_event G (edges n) (q(offset+n)) (q(S(offset+n))) a (src n) A) as Eq.
    rewrite Eq in A. unfold slots,ev. unfold slots.
    now rewrite Nat.add_succ_r. }
  assert (bs : forall n, In (slots n) (slots_of (graph_edges G))).
  { intro n; unfold slots_of. apply nodup_In, in_flat_map.
    exists (slots n,slots (S n),ev n); split; [apply in_flat_map; eauto|simpl; auto]. }
  assert (back : forall n m, edges n=edges m -> slots(S n)=slots(S m) -> slots n=slots m).
  { intros n m Es Ss. pose proof (E n) as En. rewrite Es,Ss in En.
    eapply link_back_unique; eauto. }
  destruct (@periodic_tail_slots edges p P per slots _ bs back) as [r [R cycle]].
  assert (fp : forall n, fm(n+r)=fm n).
  { intro n. destruct (cycle n) as [Q J]. unfold fm; now rewrite Q,J. }
  assert (minimum : forall n, formula_size (FNu b)<= formula_size (fm n)).
  { intro n. apply subformula_size, Hleast. apply (@inf_from_tail _ offset).
    intro k. exists (n+k*r). split; [nia|].
    change (fm (n+k*r)=fm n). now apply repeated_period. }
  assert (pass : forall n, pr n=false -> fm(S n)=fm n).
  { intros n I. pose proof (@side_preserves G root (edges n) (slots n) (slots (S n))
                              (ev n) local (src n) (E n) I) as F.
    assert (J : ptarget (edges n) = psource (edges (S n))).
    { unfold edges. rewrite !Nat.add_succ_r. apply connected. }
    unfold fm. rewrite J in F. symmetry; exact F. }
  set (h := formula_size (FNu b)).
  set (mark := fun n => match ev n with
         | Some(s,nu) => nu && (h =? s)
         | None => false end).
  exists h,(d+offset),slots,mark. split.
  - intro n. replace (d+offset+n) with (d+(offset+n)) by lia.
    exists (slots n),(slots (S n)),(ev n). cbn [cutoff origin dest hit].
    split; [apply E|]. repeat split; unfold mark. destruct (ev n) as [[s nu]|] eqn:A; cbn [observed]; auto.
    assert (L : In (slots n,slots(S n),Some(s,nu)) (plinks (edges n))) by (rewrite <- A; apply E).
    pose proof (event_size G (edges n) (slots n) (slots(S n)) s nu (src n) L) as Sg.
    change (s=formula_size (fm n)) in Sg. rewrite (proj2 (Nat.leb_le h s)) by (unfold h; specialize (minimum n); lia).
    reflexivity.
  - intro k. pose proof (@inf_tail _ offset Hnu k) as [n [Kn Fn]].
    change (fm n = FNu b) in Fn.
    pose proof (@inf_tail _ offset Hpr n) as Ap.
    destruct (@next_principal _ fm pr pass n Ap) as [j [Nj [Pr Fj]]].
    rewrite Fn in Fj. pose proof (@nu_principal_event G root (edges j) (slots j)
      (slots(S j)) (ev j) b local (src j) (E j) Pr Fj) as Event.
    exists j; split; [lia|]. unfold mark,h; rewrite Event,Nat.eqb_refl; reflexivity.
Qed.

Theorem manuscript_progress_passes G root :
  local_check G root = true -> manuscript_progress G root -> progressingb G root = true.
Proof.
  intros L M. unfold progressingb; rewrite L; cbn [andb].
  apply periodic_graph_progress.
  - apply local_check_spec in L as [L _]; exact L.
  - intros e E. apply graph_edges_spec in E as (i&v&k&j&f&V&K&F&->).
    cbn; split; apply nth_error_Some; congruence.
  - apply branch_threads_to_periods. intros run B U.
    eapply manuscript_on_periodic; eauto.
Qed.

Print Assumptions manuscript_on_periodic.
Print Assumptions manuscript_progress_passes.

Theorem rejected_manuscript_branch G root :
  local_check G root = true -> progressingb G root = false ->
  exists (pre:list pedge) (w:edgeword),
    edge_branch (graph_edges G) root (prepend pre (repeating w)) /\
    ~ manuscript_thread G (prepend pre (repeating w)).
Proof.
  intros L H. unfold progressingb in H; rewrite L in H; cbn [andb] in H.
  assert (bounds : forall e, In e (graph_edges G) ->
    psource e < length G /\ ptarget e < length G).
  { intros e E; apply graph_edges_spec in E as (i&v&k&j&f&V&K&F&->).
    cbn; split; apply nth_error_Some; congruence. }
  pose proof (proj1 (proj1 (local_check_spec G root) L)) as root_bound.
  destruct (@rejected_period (length G) (graph_edges G) root root_bound bounds H)
    as (w&s&D&loop&reach&bad).
  destruct (periodic_branch D loop reach) as [pre [B U]].
  exists pre,w; split; auto. intro W. apply bad.
  eapply (@periodic_blocks pre w), manuscript_on_periodic; eauto.
Qed.

Print Assumptions rejected_manuscript_branch.
