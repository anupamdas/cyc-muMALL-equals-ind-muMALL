(** Finite certificate for the two-clock example. Reachability induction
    checks a finite cover; finding the cover merely uses a finite worklist.
    A self-looping marked slot suffices for every period in this example. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Progress Edges Omniscience.
Import ListNotations.

Section Cover.
Variable es : list pedge.
Let cols := all_cells es.
Let seed := map (base cols) es.
Definition after s := map (extend cols s)
  (filter (fun e => last s =? psource e) es).

Definition smem s xs := memb segment_eq_dec s xs.

Fixpoint insert_all (xs known fresh : list segment) : list segment * list segment :=
  match xs with
  | [] => (known,fresh)
  | x::more => if smem x known then insert_all more known fresh
               else insert_all more (x::known) (x::fresh)
  end.

Fixpoint rounds fuel (known frontier : list segment) :=
  match fuel,frontier with
  | 0,_ | _,[] => known
  | S k,_ => let '(all,next) := insert_all (flat_map after frontier) known [] in
             rounds k all next
  end.

Definition cover fuel := rounds fuel seed seed.

Definition closed (xs : list segment) :=
  forallb (fun s => smem s xs) seed &&
  forallb (fun s => forallb (fun t => smem t xs) (after s)) xs.

Lemma all_covered xs s : closed xs = true -> path_summary es s -> In s xs.
Proof.
  intros C H; unfold closed in C; apply andb_true_iff in C as [B A].
  induction H as [e E|s e P I E J].
  - apply (memb_spec segment_eq_dec). apply (proj1 (forallb_forall _ _) B).
    apply in_map; exact E.
  - apply (memb_spec segment_eq_dec).
    apply (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) A s I)).
    apply in_map,filter_In; split; [exact E|now apply Nat.eqb_eq].
Qed.

Definition direct_hit cs := existsb (fun c => hit c && (origin c =? dest c)) cs.
Lemma direct_hit_good cs : direct_hit cs = true -> periodic_thread cs.
Proof.
  intros H. apply existsb_exists in H as [c [C H]].
  apply andb_true_iff in H as [H D]; apply Nat.eqb_eq in D.
  exists c; split; [exact C|]. split; [exact H|]. rewrite D. constructor.
Qed.

Definition cover_ok xs :=
  closed xs && forallb (fun s => implb (first s =? last s) (direct_hit (table s))) xs.

Lemma period_by_cover xs : cover_ok xs = true -> forall s,
  path_summary es s -> first s = last s -> periodic_thread (table s).
Proof.
  intros OK s P L. apply andb_true_iff in OK as [CL CS].
  pose proof (proj1 (forallb_forall _ _) CS s (all_covered _ _ CL P)) as H.
  change (implb (first s =? last s) (direct_hit (table s)) = true) in H. rewrite L,Nat.eqb_refl in H. now apply direct_hit_good.
Qed.
End Cover.

Definition two_edges := graph_edges TwoClocks.graph.
Definition two_cover := cover two_edges 32.

Lemma closed_cover : cover_ok two_edges two_cover = true.
Proof. vm_compute. reflexivity. Qed.

Theorem finite_two_clocks :
  finite_progress (length TwoClocks.graph) two_edges 0.
Proof.
  split; [change (0 < 12); lia|]. split.
  - assert (B : forallb (endpoints_bounded (length TwoClocks.graph)) two_edges = true)
      by reflexivity.
    intros e E. apply (proj1 (forallb_forall _ _) B) in E.
    unfold endpoints_bounded in E; now rewrite andb_true_iff, !Nat.ltb_lt in E.
  - intros s S L _. eapply period_by_cover; eauto using closed_cover.
Qed.

Theorem two_clocks_accepted : progressingb TwoClocks.graph 0 = true.
Proof.
  unfold progressingb; rewrite TwoClocks.local. apply progressb_spec, finite_two_clocks.
Qed.

Theorem finite_to_branchwise_implies_LPO :
  (progressingb TwoClocks.graph 0 = true -> forall b, TwoClocks.branch_witness b) ->
  TwoClocks.LPO.
Proof.
  intro H. apply TwoClocks.branchwise_progress_implies_LPO, H, two_clocks_accepted.
Qed.

Print Assumptions finite_to_branchwise_implies_LPO.

Theorem finite_to_edgewise_implies_LPO :
  (progressingb TwoClocks.graph 0 = true -> forall b, TwoClocks.edgewise_witness b) ->
  TwoClocks.LPO.
Proof.
  intros H. apply finite_to_branchwise_implies_LPO. intros A b.
  now apply TwoClocks.edgewise_boundary, H.
Qed.

Print Assumptions finite_to_edgewise_implies_LPO.
