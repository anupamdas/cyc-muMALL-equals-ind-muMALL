(** Port-specific transitions for the finite path-summary checker. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Progress.
Import ListNotations.

Fixpoint formula_size (a : formula) : nat :=
  match a with
  | FPar b c | FTensor b c | FPlus b c | FWith b c =>
      S (formula_size b + formula_size c)
  | FMu b | FNu b => S (formula_size b)
  | _ => 1
  end.

Definition occurrence_event (e : equation) (slot : nat) : pevent :=
  match slot, label e, lhs e with
  | 0, CNu, (FNu b) :: _ => Some (formula_size (FNu b), true)
  | 0, CFin RMu, (FMu b) :: _ => Some (formula_size (FMu b), false)
  | _, _, _ => None
  end.

Definition port_links (e : equation) (port width : nat) : list plink :=
  flat_map (fun j =>
    match cyclic_parent e port j with
    | Some i => [(i, j, occurrence_event e i)]
    | None => []
    end) (seq 0 width).

Lemma port_links_spec e k w i j a :
  In (i,j,a) (port_links e k w) <->
  j < w /\ cyclic_parent e k j = Some i /\ occurrence_event e i = a.
Proof.
  unfold port_links. rewrite in_flat_map. split.
  - intros [j' [J L]]. apply in_seq in J.
    destruct (cyclic_parent e k j') as [i'|] eqn:P; [|contradiction].
    destruct L as [H|[]]. inversion H; subst; split; [lia|auto].
  - intros [J [P <-]]. exists j; split; [apply in_seq; lia|].
    rewrite P; now left.
Qed.

Definition node_edges (G : system) (src : nat) (e : equation) : list pedge :=
  flat_map (fun k =>
    match nth_error (children e) k with
    | None => []
    | Some dst =>
        match nth_error G dst with
        | None => []
        | Some child => [PEdge src dst (port_links e k (length (lhs child)))]
        end
    end) (seq 0 (length (children e))).

Definition graph_edges (G : system) : list pedge :=
  flat_map (fun src =>
    match nth_error G src with
    | Some e => node_edges G src e
    | None => []
    end) (seq 0 (length G)).

Lemma graph_edges_spec G edge :
  In edge (graph_edges G) <->
  exists i e k j f, nth_error G i = Some e /\
    nth_error (children e) k = Some j /\ nth_error G j = Some f /\
    edge = PEdge i j (port_links e k (length (lhs f))).
Proof.
  unfold graph_edges; rewrite in_flat_map. split.
  - intros [i [I H]].
    destruct (nth_error G i) as [e|] eqn:E; [|contradiction].
    unfold node_edges in H; apply in_flat_map in H as [k [K H]].
    destruct (nth_error (children e) k) as [j|] eqn:J; [|contradiction].
    destruct (nth_error G j) as [f|] eqn:F; [|contradiction].
    destruct H as [<-|[]]. exists i,e,k,j,f; auto.
  - intros (i & e & k & j & f & E & J & F & ->).
    exists i; split.
    + apply in_seq; split; [lia|]. simpl. apply nth_error_Some; congruence.
    + rewrite E; unfold node_edges; apply in_flat_map. exists k; split.
      * apply in_seq; split; [lia|]. simpl. apply nth_error_Some; congruence.
      * rewrite J,F; now left.
Qed.

Print Assumptions port_links_spec.
Print Assumptions graph_edges_spec.

Definition progressingb (G : system) (i : nat) : bool :=
  local_check G i && progressb (length G) (graph_edges G) i.

Theorem progressingb_spec G i :
  progressingb G i = true <->
  (i < length G /\ forall e, In e G -> equation_well_formed G e) /\
  finite_progress (length G) (graph_edges G) i.
Proof. unfold progressingb; now rewrite andb_true_iff, local_check_spec, progressb_spec. Qed.

Print Assumptions progressingb_spec.
