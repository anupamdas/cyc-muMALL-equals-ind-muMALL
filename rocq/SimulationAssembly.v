(** Exact prerequisites for totality at the extracted compiler's entry point. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Relations.Relation_Operators.
Require Import Kernel Equations Progress Edges FiniteFold ParityMonitor MarkedProfiles
  MaskingSchedule MaskingCompiler MaskingCorrect CutResource CutDischargeCorrect
  ProofBuild ProofBuildCorrect DirectedConversion.
Import ListNotations.
Set Implicit Arguments.

Definition positive_path es i j :=
  exists s, path_summary es s /\ first s = i /\ last s = j.

Lemma positive_path_join es i j k : positive_path es i j ->
  positive_path es j k -> positive_path es i k.
Proof.
  intros [s [S [I J]]] [t [T [F K]]]. revert k F K.
  induction T as [e E|v e T IH E C]; intros k F K.
  - exists (extend (all_cells es) s e); split; [apply snoc; cbn [base first last] in *; congruence || assumption|].
    cbn [extend first last base] in *. auto.
  - cbn [extend first last] in F,K. destruct (IH _ F eq_refl) as [p [P [A B]]].
    exists (extend (all_cells es) p e); split; [apply snoc; congruence || assumption|].
    cbn [extend first last]. auto.
Qed.

Lemma dependency_path G stop :
  (forall e, In e G -> equation_well_formed G e) ->
  forall i j, clos_trans nat (open_edge G stop) j i -> positive_path (graph_edges G) i j.
Proof.
  intros L i j R. induction R as [j i [e E B InChild]|j k i R R' IH IH'].
  - destruct (L e (nth_error_In G _ E)) as [_ [ps [_ Ref]]].
    pose proof (referred_index Ref _ InChild) as J. apply nth_error_Some in J.
    destruct (nth_error G j) as [v|] eqn:V; [|contradiction].
    apply In_nth_error in InChild as [port P].
    set (a := PEdge i j (port_links e port (length (lhs v)))).
    exists (base (all_cells (graph_edges G)) a); repeat split.
    apply single,graph_edges_spec. exists i,e,port,j,v; auto.
  - eapply positive_path_join; eauto.
Qed.

Lemma dependency_acc G stop i : local_check G i = true ->
  (forall s, path_summary (graph_edges G) s -> first s = last s ->
     reachable_node (graph_edges G) i (first s) -> False) ->
  Acc (open_edge G stop) i.
Proof.
  intros Local NoLoop. apply local_check_spec in Local as [I L].
  set (R := clos_trans nat (open_edge G stop)).
  assert (Acyclic : forall v, v = i \/ R v i -> ~ R v v).
  { intros v V E. apply dependency_path in E as [s [P [F T]]]; [|exact L].
    eapply NoLoop; [exact P|congruence|]. rewrite F. destruct V as [<-|V]; [now left|].
    right; now apply (@dependency_path G stop). }
  assert (AccBag : forall d bag v, length bag <= d -> In v bag ->
      (forall w, R w v -> In w bag) -> (v = i \/ R v i) -> Acc (open_edge G stop) v).
  { induction d as [|d IH]; intros bag v Size V Below AtRoot.
    - destruct bag; cbn in *; [contradiction|lia].
    - constructor. intros w Edge. assert (W : R w v) by now constructor 1.
      apply IH with (bag:=remove Nat.eq_dec v bag).
      + pose proof (remove_length_lt Nat.eq_dec bag v V); lia.
      + apply in_in_remove; [intro E; subst; now apply (Acyclic v AtRoot)|auto].
      + intros u U. assert (T : R u v) by (eapply t_trans; eauto).
        apply in_in_remove; [intro E; subst; now apply (Acyclic v AtRoot)|auto].
      + right. destruct AtRoot as [->|R']; [exact W|eapply t_trans; eauto]. }
  apply AccBag with (d:=length G) (bag:=seq 0 (length G)).
  - now rewrite length_seq.
  - apply in_seq; lia.
  - intros w W. apply in_seq; split; [lia|exact (@edge_index G stop L w i W)].
  - now left.
Qed.

Lemma empty_binders_cutoffs G : binder_order G = [] -> cutoffs_of (graph_edges G) = [].
Proof.
  intro Empty. destruct (cutoffs_of (graph_edges G)) as [|h hs] eqn:C; [reflexivity|].
  assert (J : In h (cutoffs_of (graph_edges G))) by (rewrite C; now left).
  unfold cutoffs_of in J. apply nodup_In,in_flat_map in J as [ln [H K]].
  apply in_flat_map in H as [ed [H E]].
  apply graph_edges_spec in H as (i & e & p & j & f & I & P & F & ->).
  destruct ln as [[src dest] a]. apply port_links_spec in E as [_ [_ Ev]].
  destruct a as [[size [|]]|]; try contradiction.
  assert (U : exists a, unfolded e = Some a).
  { unfold occurrence_event in Ev. destruct src; [|discriminate].
    destruct (label e) eqn:R; [destruct r; try discriminate|].
    all: destruct (lhs e) as [|v g] eqn:G'; [discriminate|]; destruct v; try discriminate;
      unfold unfolded; rewrite R,G'; eexists; reflexivity. }
  destruct U as [a U]. assert (A : In a (binder_order G)) by
    (apply binder_order_spec; exists e; eauto using nth_error_In).
  now rewrite Empty in A.
Qed.

Lemma empty_binders_replay G i : progressingb G i = true -> binder_order G = [] ->
  finite_contextb polynomial_boundary (S (length G)) G i = true.
Proof.
  unfold progressingb; rewrite andb_true_iff; intros [L P] E.
  apply progressb_spec in P as [_ [_ P]].
  apply finite_contextb_complete; [exact L|].
  apply dependency_acc; [exact L|]. intros s S Loop Reach.
  destruct (P s S Loop Reach) as [c [K _]].
  pose proof (empty_binders_cutoffs G E) as C.
  assert (A : all_cells (graph_edges G) = []) by (unfold all_cells; now rewrite C).
  destruct S; cbn [base extend table] in K; now rewrite A in K.
Qed.

Lemma resource_generators_closed G i cuts : local_check G i = true -> cut_formulas G = cuts ->
  closed_seq (fresh_generators G cuts) = true.
Proof.
  intros L <-. apply local_check_spec in L as [_ L].
  unfold fresh_generators. apply closed_append; split; [|reflexivity].
  apply closed_forall. intros a A. unfold cut_formulas in A.
  apply nodup_In,in_flat_map in A as [e [E A]].
  destruct (label e) as [r|] eqn:R; [destruct r; try contradiction|contradiction].
  destruct A as [<-|[]]. destruct (L e E) as [_ [ps [S _]]].
  apply cyclic_premises_spec in S. rewrite R in S.
  cbn [cyclic_premises premises] in S.
  destruct (_ && _) eqn:D; [|discriminate]. now apply andb_true_iff in D as [_ D].
Qed.

Definition cutfree_profile_bounds :=
  forall G i, progressingb G i = true -> cut_formulas G = [] -> binder_order G <> [] ->
     terminal_contract G i /\ transfer_contract G i /\ full_contract G i.

Definition cut_resource_preserves :=
  forall G i a cuts, progressingb G i = true -> cut_formulas G = a::cuts ->
    let gen := fresh_generators G (a::cuts) in
    let expand := cut_resource_system G gen in
    progressingb expand i = true /\ cut_formulas expand = [] /\ binder_order expand <> [] /\
    endsequent expand i = endsequent G i ++ [resource gen].

Lemma accepted_local G i : progressingb G i = true -> local_check G i = true.
Proof. unfold progressingb; now rewrite andb_true_iff; intros []. Qed.

Lemma directed_replay_or_manuscript G i : progressingb G i = true ->
  (exists p, manuscript_convert G i = Some p) -> exists p, directed_convert G i = Some p.
Proof.
  intros P M. unfold directed_convert,compile_accepted. rewrite P.
  pose proof (accepted_local G i P) as L.
  destruct (finite_fold G i) as [p|] eqn:F.
  - assert (A : finite_contextb polynomial_boundary (S (length G)) G i = true).
    { unfold finite_fold in F. destruct (finite_contextb _ _ _ _); [reflexivity|discriminate]. }
    destruct (nth_error G i) as [e|] eqn:E.
    + destruct (@finite_fold_total G i e L E A) as [t [T [R C]]].
      rewrite T in F; injection F as <-. exists t. apply checked_tree_accepts; [|exact C].
      unfold endsequent,equation_at. now rewrite (nth_error_nth G i _ E).
    + apply local_check_spec in L as [I _]; apply nth_error_None in E; lia.
  - destruct (direct (S (length G)) G i) as [p|] eqn:D; [|exact M].
    apply direct_with_sound in D as (e & E & R & C & _).
    exists p; apply checked_tree_accepts; [|exact C].
    unfold endsequent,equation_at. now rewrite (nth_error_nth G i _ E).
Qed.

Theorem directed_complete_from_profile_bounds :
  cutfree_profile_bounds -> cut_resource_preserves -> directed_conversion_complete.
Proof.
  intros Bounds Normalize G i P.
  destruct (binder_order G) eqn:B.
  - apply directed_convert_finite_context; [exact P|now apply empty_binders_replay].
  - apply directed_replay_or_manuscript; [exact P|].
    unfold manuscript_convert,manuscript_candidate.
    destruct (cut_formulas G) as [|a cuts] eqn:C.
    + assert (HasBinder : binder_order G <> []) by (rewrite B; discriminate).
      destruct (Bounds G i P C HasBinder) as [T [X F]].
      pose proof (@compile_cutfree_assembly G i (accepted_local G i P) HasBinder T X F) as A.
      exists (compile_cutfree_raw G i). apply checked_tree_accepts; [exact (proj1 A)|exact (proj2 A)].
    + destruct (Normalize G i a cuts P C) as [A [NoCut [HasBinder E]]].
      set (gen := fresh_generators G (a::cuts)) in *.
      set (expanded := cut_resource_system G gen) in *.
      pose proof (accepted_local expanded i A) as L. rewrite L.
      destruct (Bounds expanded i A NoCut HasBinder) as [T [X F]].
      pose proof (@compile_cutfree_assembly expanded i L HasBinder T X F) as U.
      pose proof (@resource_generators_closed G i (a::cuts) (accepted_local G i P) C) as Z.
      assert (Cert : certifies (endsequent G i)
                      (reorder (endsequent G i) (cut_on (resource gen)
                        (compile_cutfree_raw expanded i) (discharge gen)))).
      { apply remove_resource_correct; [exact Z|].
        apply certifies_as_perm. unfold endsequent in E at 1. now rewrite <- E. }
      eexists. apply checked_tree_accepts; [exact (proj1 Cert)|exact (proj2 Cert)].
Qed.

(** The option-valued program supplies the proof. Completeness justifies
    eliminating its failure branch on accepted inputs. *)
Definition certified_directed_convert (complete : directed_conversion_complete) G i
    (accepted : progressingb G i = true) : {t : tree | certifies (endsequent G i) t}.
Proof.
  destruct (directed_convert G i) as [t|] eqn:E.
  - exists t. apply directed_convert_sound in E as [_ [R [C _]]]. now split.
  - exfalso. destruct (complete G i accepted) as [t N]; congruence.
Defined.

Print Assumptions empty_binders_replay.
Print Assumptions directed_complete_from_profile_bounds.
Print Assumptions certified_directed_convert.
