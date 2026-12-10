(** Number the equations of the canonical polynomial source and verify them
    with the same local checker used at the web interface. The bridges below
    transport an arbitrary branch of the numbered input to [canonical_progressing]. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Polynomial.
Require Equations.
Import ListNotations.
Set Implicit Arguments.

Definition poly_dec (x y : polynomial) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition name_dec (x y : option polynomial) : {x=y}+{x<>y}.
Proof. decide equality. apply poly_dec. Defined.

Definition states p := None :: names p.

Fixpoint index (key : option polynomial) (xs : list (option polynomial)) : nat :=
  match xs with
  | [] => 0
  | u :: us => if name_dec u key then 0 else S (index key us)
  end.

Lemma index_found xs key : In key xs -> nth_error xs (index key xs) = Some key.
Proof.
  induction xs as [|u us IH]; [contradiction|]. intros [E|H]; cbn [index].
  - subst u. destruct (name_dec key key); [reflexivity|contradiction].
  - destruct (name_dec u key) as [->|N]; [reflexivity|exact (IH H)].
Qed.

Lemma exclude_hole p : ~ In (Some Hole) (names p).
Proof.
  induction p; cbn [names entry In]; intros [H|H]; try discriminate; try contradiction.
  all: apply in_app_or in H; intuition.
Qed.

Lemma successor_present p u v : In u (states p) -> In v (children p u) -> In v (states p).
Proof.
  destruct u as [q|]; unfold states; intros H E.
  - destruct H as [H|H]; [discriminate|]. right.
    eapply names_descend; [exact H|eapply ordinary_children; exact E].
  - destruct E as [<-|[]]; right; destruct p; cbn [names]; now left.
Qed.

Definition source_rule (u : option polynomial) : Equations.crule :=
  match u with
  | None | Some Hole => Equations.CNu
  | Some Unit => Equations.CFin ROne | Some Truth => Equations.CFin RTop
  | Some (Times _ _) => Equations.CFin (RTensor 0)
  | Some (Meet _ _) => Equations.CFin RWith
  | Some (Sum _ _) => Equations.CFin RPlusL
  end.

Definition numbered p u : Equations.equation :=
  Equations.Equation [label p u] (source_rule u)
    (map (fun v => index v (states p)) (children p u)).

Definition source p : Equations.system := map (numbered p) (states p).

Lemma row_at_index p u : In u (states p) ->
    nth_error (source p) (index u (states p)) = Some (numbered p u).
Proof. intro H. unfold source. rewrite nth_error_map, index_found; auto. Qed.

Lemma variable_closed p : scoped 0 (binder p) = true.
Proof. unfold binder; cbn [scoped]; now apply scoped_fill. Qed.

Lemma label_closed p u : closed_seq [label p u] = true.
Proof.
  unfold closed_seq. cbn [forallb]. destruct u; cbn [label]; rewrite andb_true_r.
  - apply scoped_fill; apply variable_closed.
  - apply variable_closed.
Qed.

Lemma source_step p u : In u (states p) ->
  Equations.cyclic_step (source_rule u) [label p u]
       (map (fun v => [label p v]) (children p u)).
Proof.
  destruct u as [q|]; intro H.
  - destruct q; cbn [children source_rule label fill map]; rewrite ?label_entry.
    + destruct H as [H|H]; [discriminate|exfalso; exact (exclude_hole p H)].
    + apply Equations.csFinite; [discriminate|constructor].
    + apply Equations.csFinite; [discriminate|constructor].
    + apply Equations.csFinite; [discriminate|exact (@sTensor [] [] _ _)].
    + apply Equations.csFinite; [discriminate|constructor].
    + apply Equations.csFinite; [discriminate|constructor].
  - cbn [children source_rule map]. rewrite label_entry, <- inst_fill.
    apply Equations.csNu.
Qed.

Lemma lookup_port p (vs : list (option polynomial)) :
    (forall v, In v vs -> In v (states p)) ->
    Forall2 (Equations.refers (source p))
         (map (fun v => index v (states p)) vs) (map (fun v => [label p v]) vs).
Proof.
  induction vs as [|v vs IH]; intro H; constructor.
  - exists (numbered p v); split; [apply row_at_index, H; now left|reflexivity].
  - apply IH; intros w W; apply H; now right.
Qed.

Theorem source_locally_correct p : Equations.local_check (source p) 0 = true.
Proof.
  apply Equations.local_check_spec; split.
  - unfold source,states; cbn [map length]; lia.
  - intros e E. apply in_map_iff in E as [u [<- U]].
    split; [apply label_closed|].
    exists (map (fun v => [label p v]) (children p u)); split; [now apply source_step|].
    apply lookup_port. intros v V. exact (@successor_present p u v U V).
Qed.

Definition name_of p i := nth i (states p) None.

Definition source_edge p i j := exists e, nth_error (source p) i = Some e /\
                                          In j (Equations.children e).

Lemma edge_names p i j : source_edge p i j ->
    In (name_of p j) (children p (name_of p i)).
Proof.
  intros [e [R J]]. unfold source in R; rewrite nth_error_map in R.
  destruct (nth_error (states p) i) as [u|] eqn:U; try discriminate.
  inversion R; subst e. apply in_map_iff in J as [v [<- V]].
  pose proof (nth_error_In _ _ U) as HU.
  pose proof (@index_found (states p) v (@successor_present p u v HU V)) as HV.
  unfold name_of. rewrite (nth_error_nth _ _ None U), (nth_error_nth _ _ None HV).
  exact V.
Qed.

Theorem source_progressing p (branch : nat -> nat)
    (edges : forall i, source_edge p (branch i) (branch (S i))) :
    (forall i, exists j, i <= j /\ label p (name_of p (branch j)) = binder p) /\
    (forall i, part (binder p) (label p (name_of p (branch i)))).
Proof.
  apply (canonical_progressing p (fun i => name_of p (branch i))).
  intro i; apply edge_names, edges.
Qed.

Theorem translate_source p :
  Equations.local_check (source p) 0 = true /\
  polynomial_nu (Equations.lhs (numbered p None)) = Some (convert p) /\
  root (convert p) = Equations.lhs (numbered p None) /\ check (convert p) = true.
Proof. split; [apply source_locally_correct|apply polynomial_nu_total]. Qed.

Print Assumptions source_progressing.
Print Assumptions translate_source.
