(** A supplied size-test thread yields a progressing thread in the manuscript
    sense on any infinite branch. The thread is already given; no recurrent
    value of an arbitrary sequence is selected. Instead any two later
    marked formulas have the same size, and the later is below the earlier. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Focus Progress Edges DDSRules PeriodWords PeriodicDDS RawSubformula.
Import ListNotations.

Lemma below_equal_size a f : below a f -> formula_size a = formula_size f -> a = f.
Proof.
  destruct f; unfold below; cbn [subformulas]; intros [<-|H] E; auto; try contradiction;
    cbn [formula_size] in E; try (apply in_app_iff in H as [H|H]);
    apply subformula_size in H; lia.
Qed.

Lemma marked_formula G e i j h : In e (graph_edges G) ->
  In (i,j,Some (h,true)) (plinks e) ->
  principal (equation_at G (psource e)) i = true /\
  exists b, formula_at G (psource e) i = FNu b /\ formula_size (FNu b) = h.
Proof.
  intros E L. pose proof (link_event G _ _ _ _ E L) as P.
  unfold formula_at. destruct (equation_at G (psource e)) as [g r cs].
  destruct i, r as [r|], g as [|b ds]; cbn [occurrence_event label lhs] in P; try discriminate.
  all: try (destruct r; try discriminate).
  all: destruct b; try discriminate.
  all: inversion P; subst; cbn [nth].
  all: 
       split; [reflexivity|eexists; split; reflexivity].
Qed.

Lemma link_dest_bounded G a i j ev :
  In a (graph_edges G) -> In (i,j,ev) (plinks a) ->
  j < length (lhs (equation_at G (ptarget a))).
Proof.
  rewrite graph_edges_spec; intros (u&e&k&v&f&E&J&F&->) L. apply port_links_spec in L as [B _].
  unfold equation_at; cbn [ptarget]; now rewrite F.
Qed.

Theorem size_thread_manuscript G r run :
  local_check G r = true -> edge_branch (graph_edges G) r run ->
  size_thread run -> manuscript_thread G run.
Proof.
  intros Local [_ [V Conn]] (h&d&q&mark&Atomic&Live).
  set (edge := fun n => run (d+n)).
  set (fm := fun n => formula_at G (psource (edge n)) (q n)).
  set (pr := fun n => principal (equation_at G (psource (edge n))) (q n)).
  assert (E : forall n, In (edge n) (graph_edges G)) by (intro; apply V).
  assert (J : forall n, ptarget (edge n) = psource (edge (S n))).
  { intro n; unfold edge; rewrite Nat.add_succ_r; apply Conn. }
  assert (L : forall n, exists ev, In (q n,q(S n),ev) (plinks (edge n)) /\
                                   observed h ev = Some (mark n)).
  { intro n; destruct (Atomic n) as (i&j&ev&A&X&Y&O); cbn in X,Y; subst i j; eauto. }
  assert (M : forall n, mark n=true -> pr n = true /\
    exists b, fm n = FNu b /\ formula_size (FNu b) = h).
  { intros n K. destruct (L n) as [ev [Link O]]. rewrite K in O.
    destruct ev as [[s flag]|]; cbn [observed] in O; try discriminate.
    destruct (h <=? s) eqn:Z; try discriminate; injection O as O'.
    apply andb_true_iff in O' as [-> H]. apply Nat.eqb_eq in H. subst s.
    exact (marked_formula G _ _ _ _ (E n) Link). }
  assert (back1 : forall a n, formula_size a <= h -> below a (fm (S n)) -> below a (fm n)).
  { intros a n Small A. destruct (L n) as [ev [Link O]].
    eapply (backwards_subformula G r (edge n) (q n) (q(S n)) ev a Local (E n) Link).
    - intros s flag Ev; rewrite Ev in O; cbn [observed] in O.
      destruct (h <=? s) eqn:B; try discriminate. apply Nat.leb_le in B; lia.
    - now rewrite J. }
  assert (back : forall a n m, n<=m -> formula_size a <= h -> below a (fm m) -> below a (fm n)).
  { assert (I : forall k a n, formula_size a <= h -> below a (fm (n+k)) -> below a (fm n)).
    { induction k; intros a n Small A; [now rewrite Nat.add_0_r in A|].
      eapply back1; [exact Small|]. eapply IHk; [exact Small|].
      now replace (S n+k) with (n+S k) by lia. }
    intros a n m B Z A. eapply (I (m-n)); auto; now replace (n+(m-n)) with m by lia. }
  destruct (Live 1) as [t [T Hit]].
  destruct (M t Hit) as [_ [b [Anchor Size]]].
  assert (marks : forall n, t<=n -> mark n=true -> fm n=FNu b).
  { intros n B S. destruct (M n S) as [_ [b' [F Z]]].
    rewrite F. apply below_equal_size; [|lia]. rewrite <- Anchor.
    eapply (back _ t n); [lia|lia|]. rewrite F; apply below_refl. }
  exists (d+1),(fun n => q(S n)),b.
  assert (shift : forall n, d+1+n=d+S n) by (intro; lia).
  split.
  - intro n; rewrite shift. destruct (L n) as [ev [Link _]].
    pose proof (link_dest_bounded G (edge n) (q n) (q(S n)) ev (E n) Link) as B.
    now rewrite J in B.
  - split.
    + intro n; rewrite shift. destruct (L (S n)) as [ev [Link _]]. eauto.
    + split.
      * intro k. destruct (Live (S k)) as [n [B H]]. exists (n-1); split; [lia|].
        rewrite shift. replace (S (n-1)) with n by lia. exact (proj1 (M n H)).
      * split.
        -- intro k. destruct (Live (t+S k)) as [n [B H]]. exists (n-1); split; [lia|].
           rewrite shift. replace (S (n-1)) with n by lia; now apply marks; [lia|].
        -- intros a Rec. destruct (Rec t) as [n [N F]]. rewrite shift in F.
           destruct (Live (S n)) as [m [Late H]].
           specialize (marks m ltac:(lia) H). change (fm (S n) = a) in F; rewrite <- F.
           apply (back _ _ m); [lia|lia|]. rewrite marks; apply below_refl.
Qed.

Theorem periodic_thread_criterion G root run :
  local_check G root = true -> edge_branch (graph_edges G) root run ->
  eventually_periodic run -> (manuscript_thread G run <-> size_thread run).
Proof.
  intros L B P; split; [exact (@manuscript_on_periodic G root run L B P)|
                          exact (size_thread_manuscript G root run L B)].
Qed.

Print Assumptions size_thread_manuscript.
Print Assumptions periodic_thread_criterion.
