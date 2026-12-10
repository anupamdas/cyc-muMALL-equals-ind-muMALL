(** Local connection between the occurrence-labelled edges and the
    sequent calculus. Formula positions are numbered from the head. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Progress Edges.
Import ListNotations.

Definition equation_at (G : system) (u : nat) : equation :=
  match nth_error G u with Some e => e | None => Equation [] (CFin RAx) [] end.
Definition formula_at (G : system) (u i : nat) : formula :=
  nth i (lhs (equation_at G u)) FZero.
Definition principal (e : equation) (i : nat) : bool :=
  match i, label e with
  | 0, CFin RAx | 0, CFin (REx _) | 0, CFin (RCut _ _) => false
  | 0, _ => true
  | _, _ => false
  end.

Lemma link_event G a i j ev :
  In a (graph_edges G) -> In (i,j,ev) (plinks a) ->
  ev = occurrence_event (equation_at G (psource a)) i.
Proof.
  rewrite graph_edges_spec. intros (u & e & k & v & f & E & J & F & ->).
  cbn [psource plinks]. unfold equation_at. rewrite E. intro H.
  now apply port_links_spec in H as [_ [_ <-]].
Qed.

Lemma link_back_unique G a i i' j ev ev' :
  In a (graph_edges G) -> In (i,j,ev) (plinks a) ->
  In (i',j,ev') (plinks a) -> i = i'.
Proof.
  rewrite graph_edges_spec. intros (u & e & k & v & f & E & J & F & ->) H H'.
  apply port_links_spec in H as [_ [P _]].
  apply port_links_spec in H' as [_ [Q _]]. congruence.
Qed.

Lemma event_size G a i j s n :
  In a (graph_edges G) -> In (i,j,Some (s,n)) (plinks a) ->
  s = formula_size (formula_at G (psource a) i).
Proof.
  intros A L. apply (link_event G _ _ _ _ A) in L.
  unfold formula_at. destruct (equation_at G (psource a)) as [g r ks].
  destruct i, r as [r|], g as [|b ds]; cbn [occurrence_event label lhs] in L; try discriminate.
  all: try (destruct r; try discriminate).
  all: destruct b; try discriminate; inversion L; reflexivity.
Qed.

Lemma reference_premise G ids ps :
  Forall2 (refers G) ids ps -> forall k v f,
  nth_error ids k = Some v -> nth_error G v = Some f ->
  nth_error ps k = Some (lhs f).
Proof.
  induction 1 as [|i p ids ps [e [I P]] R IH]; intros [|k] v f J F;
    cbn in *; try discriminate.
  - inversion J; subst. congruence.
  - eauto.
Qed.

Lemma indexed_left (xs ys : sequent) j : j < length xs ->
  nth j (xs++ys) FZero = nth j xs FZero.
Proof. intros H; now apply app_nth1. Qed.
Lemma indexed_right (xs ys : sequent) j :
  nth (length xs+j) (xs++ys) FZero = nth j ys FZero.
Proof. induction xs; cbn; auto. Qed.

Lemma exchange_index (xs : sequent) a b ys j :
  nth (if j =? length xs then S (length xs)
       else if j =? S (length xs) then length xs else j)
      (xs++a::b::ys) FZero = nth j (xs++b::a::ys) FZero.
Proof.
  revert j. induction xs as [|x xs IH]; intros [|j]; [reflexivity| |reflexivity|].
  - destruct j; reflexivity.
  - pose proof (IH j) as H. cbn.
    destruct (j =? length xs), (j =? S (length xs)); cbn in *; exact H.
Qed.

Lemma local_side g r refs ps k p j i :
  cyclic_step r g ps -> nth_error ps k = Some p -> j < length p ->
  cyclic_parent (Equation g r refs) k j = Some i ->
  principal (Equation g r refs) i = false -> nth i g FZero = nth j p FZero.
Proof.
  intros D K B P S. unfold cyclic_parent in P. cbn [label lhs] in P.
  rewrite (proj2 (cyclic_premises_spec _ _ _) D), K,
    (proj2 (Nat.ltb_lt _ _) B) in P.
  destruct D as [r g ps Nc D|b g].
  - destruct D as [a|x y a C|x y a b|x a b|x y a b|x a b|x a b|x a b| |x|x|x b|x b c C];
      cbn [principal label] in S; cbn in P.
    all: try solve [destruct k; discriminate].
    all: try solve [exfalso; apply (Nc c); reflexivity].
    + destruct k as [|[|k]]; cbn in K; try (destruct k; discriminate);
        inversion K; subst; destruct j as [|j]; cbn in P; try discriminate; inversion P; subst.
      * cbn. apply indexed_left; cbn in B; lia.
      * cbn. apply indexed_right.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst; inversion P; subst.
      apply exchange_index.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j as [|[|j]]; cbn in P; inversion P; subst; try discriminate; reflexivity.
    + destruct k as [|[|k]]; cbn in K; try (destruct k; discriminate); inversion K; subst;
        destruct j as [|j]; cbn in P; inversion P; subst; try discriminate.
      * cbn. apply indexed_left; cbn in B; lia.
      * replace (length x+Datatypes.S j) with (Datatypes.S (length x+j)) by lia. cbn; apply indexed_right.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; inversion P; subst; try discriminate; reflexivity.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; inversion P; subst; try discriminate; reflexivity.
    + destruct k as [|[|[|k]]]; cbn in K; try discriminate; inversion K; subst;
        destruct j; inversion P; subst; try discriminate; reflexivity.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst; inversion P; subst; reflexivity.
    + destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
      destruct j; inversion P; subst; try discriminate; reflexivity.
  - destruct k as [|[|k]]; cbn in K; try discriminate; inversion K; subst.
    destruct j; inversion P; subst; try discriminate; reflexivity.
Qed.

Lemma side_preserves G r a i j ev :
  local_check G r = true -> In a (graph_edges G) -> In (i,j,ev) (plinks a) ->
  principal (equation_at G (psource a)) i = false ->
  formula_at G (psource a) i = formula_at G (ptarget a) j.
Proof.
  intros H A L S. apply local_check_spec in H as [_ W].
  apply graph_edges_spec in A as (u & e & k & v & f & E & J & F & ->).
  unfold formula_at, equation_at in *. cbn [psource ptarget] in *. rewrite E in S. rewrite E,F.
  apply port_links_spec in L as [B [P _]].
  destruct (W _ (nth_error_In _ _ E)) as [_ [ps [D R]]].
  pose proof (reference_premise _ _ _ R _ _ _ J F) as K.
  destruct e; eapply local_side; eauto.
Qed.

Lemma principal_nu_local r g ps refs i b :
  cyclic_step r g ps -> principal (Equation g r refs) i = true ->
  nth i g FZero = FNu b ->
  occurrence_event (Equation g r refs) i = Some (formula_size (FNu b),true).
Proof.
  intros D P B; destruct i; [|discriminate].
  destruct D as [r g ps N H|b' g]; [|inversion B; reflexivity].
  destruct H; cbn [principal label] in P; cbn in B; try discriminate.
  exfalso; eapply N; reflexivity.
Qed.

Lemma nu_principal_event G r a i j ev b :
  local_check G r = true -> In a (graph_edges G) -> In (i,j,ev) (plinks a) ->
  principal (equation_at G (psource a)) i = true ->
  formula_at G (psource a) i = FNu b -> ev = Some (formula_size (FNu b),true).
Proof.
  intros H A L P B. rewrite (link_event G a i j ev A L).
  apply local_check_spec in H as [_ W].
  apply graph_edges_spec in A as (u & e & k & v & f & E & J & F & ->).
  unfold formula_at, equation_at in *. cbn [psource] in *. rewrite E in *.
  destruct (W _ (nth_error_In _ _ E)) as [_ [ps [D _]]].
  destruct e; eapply principal_nu_local; eauto.
Qed.

Print Assumptions side_preserves.
Print Assumptions nu_principal_event.
