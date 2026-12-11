(* Finite multipath test. All acceptance checks are on occurrence relations;
   parallel premises can therefore have different effects. *)
From Coq Require Import List Bool Arith.PeanoNat Arith.Wf_nat Lia.
Import ListNotations.
Set Implicit Arguments.

Module FiniteReach.
Section Closure.
Context {A : Type} (eqd : forall x y : A, {x = y} + {x <> y}).
Variable universe seeds : list A.
Variable next : A -> list A.
Hypothesis seeds_in : incl seeds universe.
Hypothesis next_in : forall x, In x universe -> incl (next x) universe.

Inductive reachable : A -> Prop :=
| start x : In x seeds -> reachable x
| advance x y : reachable x -> In y (next x) -> reachable y.

Lemma in_universe x : reachable x -> In x universe.
Proof. induction 1 as [x H|x y H IH Hy]; [exact (seeds_in _ H)|exact (next_in x IH y Hy)]. Qed.

Definition absent (known : list A) (x : A) :=
  if in_dec eqd x known then false else true.

Lemma absent_true k x : absent k x = true <-> ~ In x k.
Proof. unfold absent; destruct (in_dec eqd x k); intuition discriminate. Qed.

Definition missing (u known : list A) := length (filter (absent known) u).

Lemma missing_le u k x : missing u (x::k) <= missing u k.
Proof.
  induction u as [|y u IH]; [ apply Nat.le_refl | ].
  unfold missing in *. simpl filter.
  destruct (absent (x::k) y) eqn:E, (absent k y) eqn:F; simpl; try lia.
  apply absent_true in E. apply Bool.not_true_iff_false in F.
  exfalso. apply F, absent_true. intro H; apply E; now right.
Qed.

Lemma missing_lt u k x : In x u -> ~ In x k -> missing u (x::k) < missing u k.
Proof.
  intros Hin Hfresh. induction u as [|y u IH]; simpl in Hin; try contradiction.
  destruct Hin as [<-|Hin].
  - unfold missing; simpl filter.
    assert (E : absent k y = true) by (apply absent_true; assumption).
    assert (F : absent (y::k) y = false).
    { apply Bool.not_true_iff_false. intro H. apply absent_true in H. apply H. now left. }
    rewrite E, F; simpl. pose proof (missing_le u k y). unfold missing in *; lia.
  - specialize (IH Hin). unfold missing in *; simpl filter.
    destruct (absent (x::k) y) eqn:E, (absent k y) eqn:F; simpl; try lia.
    apply absent_true in E. apply Bool.not_true_iff_false in F.
    exfalso. apply F, absent_true. intro H; apply E; now right.
Qed.

Definition candidates k := seeds ++ flat_map next k.

(* The powerset-sized termination measure occurs only in Prop. The
   extracted worklist stops when no fresh successor remains. The
   extracted program never constructs the termination universe. *)
Definition grows (larger smaller : list A) : Prop :=
  incl smaller larger /\ exists x, reachable x /\ In x larger /\ ~ In x smaller.

Lemma missing_mono u k l : incl k l -> missing u l <= missing u k.
Proof.
  intros H. induction u as [|x u IH]; [apply Nat.le_refl|].
  unfold missing in *; simpl filter.
  destruct (absent l x) eqn:El, (absent k x) eqn:Ek; simpl; try lia.
  apply absent_true in El. apply Bool.not_true_iff_false in Ek.
  exfalso. apply Ek, absent_true. intro K; eauto.
Qed.

Lemma growth_wf : well_founded grows.
Proof.
  intros k; pattern k. apply (well_founded_induction (well_founded_ltof _ (missing universe))).
  intros known IH. constructor; intros more [Inc [x [Hr [Hmore Hfresh]]]].
  apply IH; unfold ltof.
  eapply Nat.le_lt_trans; [|apply (missing_lt universe known x); auto using in_universe].
  apply missing_mono. intros z [<-|Hz]; auto.
Qed.

Definition fresh k q := nodup eqd (filter (absent k) q).
Lemma fresh_spec k q x : In x (fresh k q) <-> In x q /\ ~ In x k.
Proof. unfold fresh; rewrite nodup_In, filter_In, absent_true; reflexivity. Qed.

Definition fresh_batch k q : {xs : list A | forall x, In x xs <-> In x q /\ ~ In x k} :=
  exist _ (fresh k q) (fresh_spec k q).

Definition accounts_for k q := forall x, In x (candidates k) -> In x k \/ In x q.

(* Each round expands only the states first discovered in that round.
   The measure is independent of the queue and erased during extraction. *)
Fixpoint gather k (accessible : Acc grows k) q
    (sound : forall z, In z k -> reachable z)
    (pending : forall z, In z q -> reachable z)
    (account : accounts_for k q) {struct accessible}
    : { result : list A | forall z, In z result <-> reachable z }.
Proof.
  destruct (fresh_batch k q) as [add Members].
  assert (enough : forall z, In z k \/ In z q -> In z (add++k)).
  { intros z [H|H]; apply in_or_app; [auto|].
    destruct (in_dec eqd z k) as [K|K]; auto. left. apply Members; auto. }
  assert (add_sound : forall z, In z add -> reachable z).
  { intros z H; apply Members in H as [H _]; auto. }
  destruct add as [|x xs].
  - exists k; intro z; split; [apply sound|].
    induction 1 as [v H|v z H IH Hz]; apply enough, account.
    + apply in_or_app; auto.
    + apply in_or_app; right; apply in_flat_map; eauto.
  - set (batch := x::xs).
    refine (@gather (batch++k) (Acc_inv accessible _) (flat_map next batch) _ _ _).
    + split.
      * intros z H; apply in_or_app; auto.
      * exists x. assert (X : In x (x::xs)) by (now left).
        split; [now apply add_sound|]. split; [apply in_or_app; auto|].
        now apply Members in X.
    + intros z H; apply in_app_iff in H as [B|K]; auto.
    + intros z H; apply in_flat_map in H as [v [B H]].
      eapply advance; eauto.
    + intros z H; apply in_app_iff in H as [S|H].
      * left; apply enough, account, in_or_app; auto.
      * apply in_flat_map in H as [v [V Z]]. apply in_app_iff in V as [V|V].
        -- right; apply in_flat_map; eauto.
        -- left; apply enough, account, in_or_app; right; apply in_flat_map; eauto.
Defined.

Lemma initial_accounts : accounts_for [] seeds.
Proof. intros x H; apply in_app_iff in H as [H|[]]; auto. Qed.
Definition certified (termination : well_founded grows) :=
  @gather [] (termination []) seeds (fun z H => False_rect _ H)
    (fun z H => start z H) initial_accounts.
Definition closure termination := proj1_sig (certified termination).
Theorem closure_spec termination z : In z (closure termination) <-> reachable z.
Proof. apply (proj2_sig (certified termination)). Qed.
End Closure.
End FiniteReach.

(* An edge runs from a conclusion to one *particular* premise. Every
   surviving (parent,child) occurrence pair has the event of its parent.
   A cut formula is born without a parent. It can start a tail thread. *)
Definition pevent := option (nat * bool).
Definition plink := (nat * nat * pevent)%type.
Record pedge := PEdge { psource : nat; ptarget : nat; plinks : list plink }.

Record cell := Cell { cutoff : nat; origin : nat; dest : nat; hit : bool }.
Definition cell_eq_dec (x y : cell) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec || apply Bool.bool_dec. Defined.

Record segment := Segment { first : nat; last : nat; table : list cell }.
Definition segment_eq_dec (x y : segment) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec || apply list_eq_dec, cell_eq_dec. Defined.

Definition memb {A} (eqd : forall x y : A, {x = y} + {x <> y}) x l :=
  if in_dec eqd x l then true else false.
Lemma memb_spec {A} eqd (x:A) l : memb eqd x l = true <-> In x l.
Proof. unfold memb; destruct (in_dec eqd x l); intuition discriminate. Qed.

Fixpoint subsets {A} (xs : list A) : list (list A) :=
  match xs with
  | [] => [[]]
  | x::tl => let todo := subsets tl in todo ++ map (cons x) todo
  end.

Lemma filtered_subset {A} f (xs : list A) : In (filter f xs) (subsets xs).
Proof.
  induction xs as [|x tl IH]; simpl; [ now left | ].
  destruct (f x); apply in_or_app; [right; apply in_map|left]; assumption.
Qed.

Definition link_slots (l:plink) := let '(i,j,_) := l in [i;j].
Definition link_cuts (l:plink) :=
  match l with (_,_,Some (h,true)) => [h] | _ => [] end.

Definition slots_of edges := nodup Nat.eq_dec (flat_map link_slots (flat_map plinks edges)).
Definition cutoffs_of edges := nodup Nat.eq_dec (flat_map link_cuts (flat_map plinks edges)).
Definition all_cells (edges : list pedge) :=
  let slots := slots_of edges in
  let cuts := cutoffs_of edges in
  flat_map (fun h => flat_map (fun i => flat_map (fun j =>
    [Cell h i j false; Cell h i j true]) slots) slots) cuts.

(* For a fixed threshold, crossing a smaller unfolding is forbidden.
   A true mark means that a greatest unfolding of the chosen size occurs
   on this particular thread segment. *)
Definition observed (h : nat) (a : pevent) : option bool :=
  match a with
  | None => Some false
  | Some (s, nu) => if Nat.leb h s then Some (nu && Nat.eqb h s) else None
  end.

Definition atomic (e:pedge) (c:cell) :=
  existsb (fun l => let '(i,j,a) := l in
    (Nat.eqb i (origin c) && Nat.eqb j (dest c)) &&
    match observed (cutoff c) a with
    | Some b => Bool.eqb b (hit c)
    | None => false
    end) (plinks e).

Definition joins (out a b : cell) : bool :=
  Nat.eqb (cutoff out) (cutoff a) &&
  Nat.eqb (cutoff out) (cutoff b) &&
  Nat.eqb (origin out) (origin a) &&
  Nat.eqb (dest a) (origin b) &&
  Nat.eqb (dest out) (dest b) &&
  Bool.eqb (hit out) (hit a || hit b).

Definition comp (left right : list cell) (out : cell) :=
  existsb (fun a => existsb (joins out a) right) left.

Definition base cols e := Segment (psource e) (ptarget e) (filter (atomic e) cols).
Definition extend cols s e := Segment (first s) (ptarget e)
  (filter (comp (table s) (table (base cols e))) cols).

Definition atomic_trace e c : Prop :=
  exists i j a, In (i,j,a) (plinks e) /\
    origin c = i /\ dest c = j /\ observed (cutoff c) a = Some (hit c).

Lemma atomic_spec e c : atomic e c = true <-> atomic_trace e c.
Proof.
  unfold atomic, atomic_trace. rewrite existsb_exists.
  split.
  - intros [[[i j] a] [H E]]. repeat rewrite andb_true_iff in E.
    destruct E as [[H1 H2] H3]; apply Nat.eqb_eq in H1, H2.
    destruct (observed (cutoff c) a) eqn:Ho; try discriminate.
    apply Bool.eqb_prop in H3. exists i,j,a. intuition congruence.
  - intros (i&j&a&H&Hi&Hj&Ha). exists (i,j,a). split; auto.
    simpl. rewrite Hi, Hj, !Nat.eqb_refl, Ha, Bool.eqb_reflx; reflexivity.
Qed.

Lemma joins_spec out a b : joins out a b = true <->
  cutoff out = cutoff a /\ cutoff out = cutoff b /\
  origin out = origin a /\ dest a = origin b /\ dest out = dest b /\
  hit out = (hit a || hit b).
Proof.
  unfold joins. repeat rewrite andb_true_iff. repeat rewrite Nat.eqb_eq.
  rewrite Bool.eqb_true_iff. tauto.
Qed.

Lemma comp_spec l r c : comp l r c = true <->
  exists a b, In a l /\ In b r /\ joins c a b = true.
Proof.
  unfold comp. rewrite existsb_exists. split.
  - intros [a [H T]]. apply existsb_exists in T as [b [J K]]. eauto.
  - intros [a [b [H [J K]]]]. exists a; split; auto. apply existsb_exists; eauto.
Qed.

Section Summaries.
Variable es : list pedge.
Let cols := all_cells es.
Let vertices := flat_map (fun e => [psource e; ptarget e]) es.
Let domain := flat_map (fun i => flat_map (fun j => map (Segment i j)
  (subsets cols)) vertices) vertices.
Let seeds := map (base cols) es.
Let next := fun s => map (extend cols s)
  (filter (fun e => Nat.eqb (last s) (psource e)) es).

Lemma in_domain i j f : In i vertices -> In j vertices ->
  In (Segment i j (filter f cols)) domain.
Proof.
  intros Hi Hj. apply in_flat_map. exists i; split; auto.
  apply in_flat_map. exists j; split; auto. apply in_map, filtered_subset.
Qed.

Lemma vertex_ends e : In e es -> In (psource e) vertices /\ In (ptarget e) vertices.
Proof.
  intro H; split; apply in_flat_map; exists e; simpl; auto.
Qed.

Lemma first_in s : In s domain -> In (first s) vertices.
Proof.
  intro H; apply in_flat_map in H as [i [Hi H]].
  apply in_flat_map in H as [j [Hj H]].
  apply in_map_iff in H as [cs [<- Hcs]]. exact Hi.
Qed.

Lemma seeds_in_domain : incl seeds domain.
Proof.
  intros s H; apply in_map_iff in H as [e [<- He]].
  destruct (vertex_ends e He). now apply in_domain.
Qed.

Lemma next_in_domain s : In s domain -> incl (next s) domain.
Proof.
  intros Hs t H. apply in_map_iff in H as [e [<- He]].
  apply filter_In in He as [He _]. apply in_domain; eauto using first_in.
  now apply (vertex_ends e He).
Qed.

Definition summaries := @FiniteReach.closure _ segment_eq_dec seeds next
    (@FiniteReach.growth_wf _ segment_eq_dec domain seeds next seeds_in_domain next_in_domain).

(* Arbitrarily long positive edge words, represented by their computed
   endpoints and occurrence effects. The middle node must match. *)
Inductive path_summary : segment -> Prop :=
| single e : In e es -> path_summary (base cols e)
| snoc s e : path_summary s -> In e es -> last s = psource e ->
    path_summary (extend cols s e).

Theorem summaries_spec s : In s summaries <-> path_summary s.
Proof.
  unfold summaries. rewrite FiniteReach.closure_spec.
  split.
  - induction 1 as [s H|s t H IH Ht].
    + apply in_map_iff in H as [e [<- He]]. constructor; auto.
    + apply in_map_iff in Ht as [e [<- He]]. apply filter_In in He as [He E].
      apply Nat.eqb_eq in E. now apply snoc.
  - induction 1 as [e He|s e H IH He E].
    + constructor 1; now apply in_map.
    + eapply FiniteReach.advance; [exact IH|]. apply in_map, filter_In. split; auto. now apply Nat.eqb_eq.
Qed.
End Summaries.

Section WithinPeriod.
Variable cs : list cell.
Variable h src : nat.
Let nodes := src :: flat_map (fun c => [origin c; dest c]) cs.
Let next := fun i => map dest (filter (fun c =>
  Nat.eqb i (origin c) && Nat.eqb h (cutoff c)) cs).

Lemma root_in_nodes : incl [src] nodes.
Proof. intros x [<-|F]; [now left|contradiction]. Qed.

Lemma dest_in_nodes i : In i nodes -> incl (next i) nodes.
Proof.
  intros _ j H. apply in_map_iff in H as [c [<- H]].
  apply filter_In in H as [H _]. right; apply in_flat_map; exists c; simpl; auto.
Qed.

Definition slot_reach := @FiniteReach.closure _ Nat.eq_dec [src] next
  (@FiniteReach.growth_wf _ Nat.eq_dec nodes [src] next root_in_nodes dest_in_nodes).

Inductive walk : nat -> Prop :=
| stay : walk src
| follow c : walk (origin c) -> In c cs -> cutoff c = h -> walk (dest c).

Lemma slot_reach_spec i : In i slot_reach <-> walk i.
Proof.
  unfold slot_reach; rewrite FiniteReach.closure_spec.
  split.
  - induction 1 as [x [<-|F]|x y H IH H1]; [constructor|contradiction|].
    apply in_map_iff in H1 as [c [<- H1]]. apply filter_In in H1 as [Hc Hb].
    apply andb_true_iff in Hb as [Ex Eh]. apply Nat.eqb_eq in Ex, Eh.
    subst x. apply follow; auto.
  - induction 1 as [|c H IH Hc Eh].
    + constructor 1; now left.
    + eapply FiniteReach.advance; [exact IH|]. apply in_map, filter_In.
      rewrite Eh, !Nat.eqb_refl; auto.
Qed.
End WithinPeriod.

Definition good_period cs :=
  existsb (fun c => hit c && memb Nat.eq_dec (origin c)
    (slot_reach cs (cutoff c) (dest c))) cs.

(* A periodic thread can take several repetitions to come back to the
   same occurrence. Starting at a marked crossing splits the closed walk
   into that one crossing and a (possibly empty) return walk. *)
Definition periodic_thread cs : Prop :=
  exists c, In c cs /\ hit c = true /\ walk cs (cutoff c) (dest c) (origin c).

Lemma good_period_spec cs : good_period cs = true <-> periodic_thread cs.
Proof.
  unfold good_period, periodic_thread. rewrite existsb_exists. split.
  - intros [c [H E]]. apply andb_true_iff in E as [E K].
    apply memb_spec, slot_reach_spec in K. eauto.
  - intros [c [H [E K]]]. exists c; split; auto. apply andb_true_iff.
    split; auto. now apply memb_spec, slot_reach_spec.
Qed.

Definition reachable_node es root v : Prop :=
  root = v \/ exists s, path_summary es s /\ first s = root /\ last s = v.
Definition at_node summaries root v := Nat.eqb root v ||
  existsb (fun s => Nat.eqb (first s) root && Nat.eqb (last s) v) summaries.

Lemma at_node_spec es root v : at_node (summaries es) root v = true <->
  reachable_node es root v.
Proof.
  unfold at_node, reachable_node. rewrite orb_true_iff, Nat.eqb_eq, existsb_exists.
  split; intros [H|H]; try (left; exact H); right.
  - destruct H as [s [Hs E]]. apply andb_true_iff in E as [R V].
    apply Nat.eqb_eq in R,V. apply summaries_spec in Hs; eauto.
  - destruct H as [s [Hs [R V]]]. exists s; split; [now apply summaries_spec|].
    rewrite R, V, !Nat.eqb_refl; reflexivity.
Qed.

Definition endpoints_bounded n e :=
  Nat.ltb (psource e) n && Nat.ltb (ptarget e) n.

Definition progressb (vertices:nat) (edges:list pedge) (root:nat) :=
  (Nat.ltb root vertices && forallb (endpoints_bounded vertices) edges) &&
  let paths := summaries edges in
  forallb (fun s => if Nat.eqb (first s) (last s) && at_node paths root (first s)
      then good_period (table s) else true) paths.

Definition finite_progress vertices edges root : Prop :=
  root < vertices /\
  (forall e, In e edges -> psource e < vertices /\ ptarget e < vertices) /\
  forall s, path_summary edges s -> first s = last s ->
    reachable_node edges root (first s) -> periodic_thread (table s).

Theorem progressb_spec vertices edges root :
  progressb vertices edges root = true <-> finite_progress vertices edges root.
Proof.
  unfold progressb, finite_progress. rewrite !andb_true_iff, Nat.ltb_lt, !forallb_forall.
  split.
  - intros [[Hr Hb] Hp]. split; auto. split.
    + intros e He. specialize (Hb e He). unfold endpoints_bounded in Hb.
      now rewrite andb_true_iff, !Nat.ltb_lt in Hb.
    + intros s Hs E Hn. apply summaries_spec in Hs. specialize (Hp s Hs).
      apply at_node_spec in Hn. rewrite Hn, E, Nat.eqb_refl in Hp. now apply good_period_spec.
  - intros [Hr [Hb Hp]]. split.
    + split; auto. intros e He. unfold endpoints_bounded.
      rewrite andb_true_iff, !Nat.ltb_lt; auto.
    + intros s Hs. destruct (Nat.eqb (first s) (last s)) eqn:E; simpl; auto.
      destruct (at_node (summaries edges) root (first s)) eqn:N; simpl; auto.
      apply good_period_spec, Hp; [now apply summaries_spec|now apply Nat.eqb_eq|now apply at_node_spec].
Qed.

(* Nonempty words are built by appending a single premise step. Witnesses
   in raw_trace choose concrete occurrence links, independently of the
   calculation of tables or the graph saturation. *)
Inductive edgeword : Type :=
| one_edge : pedge -> edgeword
| append_edge : edgeword -> pedge -> edgeword.

Fixpoint raw_trace (w:edgeword) (c:cell) : Prop :=
  match w with
  | one_edge e => atomic_trace e c
  | append_edge w e => exists a b, raw_trace w a /\ atomic_trace e b /\ joins c a b = true
  end.

Inductive denotes (es : list pedge) : edgeword -> segment -> Prop :=
| denote_one e : In e es -> denotes es (one_edge e) (base (all_cells es) e)
| denote_more w s e : denotes es w s -> In e es -> last s = psource e ->
    denotes es (append_edge w e) (extend (all_cells es) s e).

Lemma path_words es s : path_summary es s <-> exists w, denotes es w s.
Proof.
  split.
  - induction 1 as [e E|s e H [w D] E L]; eauto using denote_one, denote_more.
  - intros [w D]. induction D; eauto using single, snoc.
Qed.

Lemma cell_covered es c : In (cutoff c) (cutoffs_of es) ->
  In (origin c) (slots_of es) -> In (dest c) (slots_of es) -> In c (all_cells es).
Proof.
  destruct c as [h i j b]; simpl; intros H I J. unfold all_cells.
  apply in_flat_map. exists h; split; auto. apply in_flat_map.
  exists i; split; auto. apply in_flat_map. exists j; split; auto.
  destruct b; simpl; auto.
Qed.

Lemma atomic_slots es e c : In e es -> atomic_trace e c ->
  In (origin c) (slots_of es) /\ In (dest c) (slots_of es).
Proof.
  intros He (i&j&a&H&Hi&Hj&Ha). unfold slots_of. rewrite !nodup_In.
  assert (Hl : In (i,j,a) (flat_map plinks es)) by (apply in_flat_map; eauto).
  rewrite Hi, Hj. split; apply in_flat_map; exists (i,j,a); simpl; auto.
Qed.

Lemma raw_slots es w s (D: denotes es w s) c : raw_trace w c ->
  In (origin c) (slots_of es) /\ In (dest c) (slots_of es).
Proof.
  revert c. induction D as [e He|w s e Dw IH He Hse]; simpl; intros c H.
  - now apply (@atomic_slots es e c).
  - destruct H as (a&b&Ha&Hb&J). apply joins_spec in J as (_&_&I&_&K&_).
    destruct (IH a Ha). destruct (@atomic_slots es e b He Hb).
    rewrite I,K; auto.
Qed.

Lemma atom_in_table es e c : In e es -> In (cutoff c) (cutoffs_of es) ->
  (In c (table (base (all_cells es) e)) <-> atomic_trace e c).
Proof.
  intros He Hh; cbn [base table].
  rewrite filter_In, atomic_spec. split; [tauto|].
  intro H. split; auto. destruct (@atomic_slots es e c He H). now apply cell_covered.
Qed.

Theorem summary_occurrences es w s (D:denotes es w s) c :
  In (cutoff c) (cutoffs_of es) -> (In c (table s) <-> raw_trace w c).
Proof.
  revert c. induction D as [e He|w s e Dw IH He E]; intros c Hh.
  - exact (@atom_in_table es e c He Hh).
  - cbn [extend table]. rewrite filter_In, comp_spec. simpl raw_trace.
    split.
    + intros [_ [a [b [Ha [Hb J]]]]]. pose proof J as K.
      apply joins_spec in K as (KA&KB&_).
      rewrite KA in Hh. apply IH in Ha; auto.
      rewrite <- KA, KB in Hh. apply atom_in_table in Hb; eauto.
    + intros (a&b&Ha&Hb&J). pose proof J as K.
      apply joins_spec in K as (KA&KB&I&_&T&_).
      destruct (raw_slots Dw a Ha). destruct (@atomic_slots es e b He Hb).
      split. { apply cell_covered; auto; congruence. }
      exists a,b. split; [apply IH; [congruence|assumption]|].
      split; auto. apply atom_in_table; [assumption|congruence|assumption].
Qed.

Lemma raw_mark_cutoff es w s (D:denotes es w s) c :
  raw_trace w c -> hit c = true -> In (cutoff c) (cutoffs_of es).
Proof.
  revert c. induction D as [e He|w s e Dw IH He E]; intros c H T.
  - destruct H as (i&j&a&L&_&_&H).
    rewrite T in H. destruct a as [[v nu]|]; cbn [observed] in H; try discriminate.
    destruct (Nat.leb _ _) eqn:B; try discriminate.
    injection H; clear H; intro H. apply andb_true_iff in H as [-> H]. apply Nat.eqb_eq in H.
    unfold cutoffs_of. apply nodup_In, in_flat_map. exists (i,j,Some (v,true)).
    split; [apply in_flat_map; eauto|simpl; auto].
  - destruct H as (a&b&A&B&J). apply joins_spec in J as (HA&HB&_&_&_&J).
    rewrite J in T. apply orb_true_iff in T as [T|T]; [rewrite HA; eauto|].
    rewrite HB. destruct B as (i&j&ev&L&_&_&Q).
    rewrite T in Q; destruct ev as [[v nu]|]; cbn [observed] in Q; try discriminate.
    destruct (Nat.leb _ _) eqn:F; try discriminate.
    injection Q; clear Q; intro Q. apply andb_true_iff in Q as [-> Q]. apply Nat.eqb_eq in Q.
    unfold cutoffs_of. apply nodup_In, in_flat_map. exists (i,j,Some(v,true)).
    split; [apply in_flat_map; eauto|simpl; auto].
Qed.

(* Read a periodic branch at boundaries between repetitions of its nonempty
   period. A thread can start on the tail: any initial partial period can
   be discarded. Inside each block raw_trace picks actual occurrence links. *)
Definition progressing_periodic_run w : Prop :=
  exists (h:nat) (slots:nat -> nat) (marked:nat -> bool),
    (forall n, raw_trace w (Cell h (slots n) (slots (S n)) (marked n))) /\
    forall k, exists n, k <= n /\ marked n = true.

Section InfinitePeriod.
Variable cs:list cell.
Variable h:nat.
Variable slots : nat -> nat.
Variable marked : nat -> bool.
Let edge_at n := Cell h (slots n) (slots (S n)) (marked n).
Hypothesis has_edges : forall n, In (edge_at n) cs.
Hypothesis infinitely_marked : forall k, exists n, k<=n /\ marked n=true.

Lemma traversed n m : n <= m -> walk cs h (slots n) (slots m).
Proof.
  induction 1 as [|m E IH].
  - constructor.
  - apply (@follow cs h (slots n) (edge_at m)); auto.
Qed.

(* A constructive finite argument: in the absence of a marked return,
   the origin of each marked edge is permanently lost from the rest
   of the run. An unbounded supply of marks then exhausts the table. *)
Lemma recurrent_walk_good : periodic_thread cs.
Proof.
  destruct (good_period cs) eqn:G; [now apply good_period_spec|].
  assert (never : ~ periodic_thread cs).
  { intro F; apply good_period_spec in F; congruence. }
  exfalso. set (weight := FiniteReach.missing cell_eq_dec cs).
  assert (contradiction_after : forall seen : list cell, forall k,
    (forall n, k<=n -> ~ In (edge_at n) seen) -> False).
  { intro initial. pattern initial. apply (well_founded_induction (well_founded_ltof _ weight)).
    intros seen IH k fresh.
    destruct (infinitely_marked k) as [n [Kn M]].
    assert (decrease : ltof _ weight (edge_at n :: seen) seen)
      by (apply FiniteReach.missing_lt; auto).
    apply (IH (edge_at n :: seen) decrease (S n)).
    intros i Ni [Eq|Old]; [|apply (fresh i); [lia|exact Old]].
      apply never. exists (edge_at n). split; auto. split; auto.
      change (walk cs h (slots (S n)) (slots n)).
      assert (Os : slots n = slots i).
      { exact (f_equal origin Eq). }
      rewrite Os. apply traversed; auto. }
  apply (contradiction_after [] 0). simpl; auto.
Qed.
End InfinitePeriod.

Theorem periodic_run_detected es w s (D:denotes es w s) :
  progressing_periodic_run w -> periodic_thread (table s).
Proof.
  intros (h&q&m&H&I).
  destruct (I 0) as [n [_ T]]. pose proof (@raw_mark_cutoff es w s D _ (H n) T) as Hh.
  eapply recurrent_walk_good with (h:=h) (slots:=q) (marked:=m); eauto.
  intro j. apply (summary_occurrences D); auto.
Qed.

Theorem periodic_graph_progress vertices edges root :
  root < vertices ->
  (forall e, In e edges -> psource e < vertices /\ ptarget e < vertices) ->
  (forall w s, denotes edges w s -> first s = last s ->
     reachable_node edges root (first s) -> progressing_periodic_run w) ->
  progressb vertices edges root = true.
Proof.
  intros Hr Hb H. apply progressb_spec; split; auto. split; auto.
  intros s P E R. apply path_words in P as [w D].
  eapply periodic_run_detected; eauto.
Qed.

Lemma failing_member {A} (p : A -> bool) xs : forallb p xs = false ->
  exists x, In x xs /\ p x = false.
Proof.
  induction xs as [|x xs IH]; simpl; [discriminate|].
  rewrite andb_false_iff. intros [F|F].
  - exists x; simpl; auto.
  - destruct (IH F) as [y [Y E]]; exists y; simpl; auto.
Qed.

Theorem rejected_period vertices edges root :
  root < vertices ->
  (forall e, In e edges -> psource e < vertices /\ ptarget e < vertices) ->
  progressb vertices edges root = false ->
  exists w s, denotes edges w s /\ first s = last s /\
    reachable_node edges root (first s) /\ ~ progressing_periodic_run w.
Proof.
  intros Hr Hb E. apply Nat.ltb_lt in Hr.
  assert (B : forallb (endpoints_bounded vertices) edges = true).
  { apply forallb_forall; intros e He; unfold endpoints_bounded.
    rewrite andb_true_iff, !Nat.ltb_lt; auto. }
  unfold progressb in E. rewrite Hr, B in E. simpl in E.
  apply failing_member in E as [s [P F]]. apply summaries_spec, path_words in P as [w D].
  apply implb_false_iff in F as [T F]. apply andb_true_iff in T as [Eq R].
  apply Nat.eqb_eq in Eq. apply at_node_spec in R.
  exists w,s; repeat split; auto. intro H.
  pose proof (periodic_run_detected D H) as G. apply good_period_spec in G; congruence.
Qed.

Inductive cell_chain (cs:list cell) (h:nat) : nat -> list cell -> nat -> Prop :=
| empty_chain x : cell_chain cs h x [] x
| step_chain c rest z : In c cs -> cutoff c = h ->
    cell_chain cs h (dest c) rest z -> cell_chain cs h (origin c) (c::rest) z.

Lemma chain_append cs h i l j : cell_chain cs h i l j -> forall r k,
  cell_chain cs h j r k -> cell_chain cs h i (l++r) k.
Proof. induction 1; simpl; eauto using step_chain. Qed.

Lemma walk_chain cs h i j : walk cs h i j -> exists ls, cell_chain cs h i ls j.
Proof.
  induction 1 as [|c Hw [ls Hls] Hc Eq].
  - exists []; constructor.
  - exists (ls++[c]); eapply chain_append; eauto using step_chain,empty_chain.
Qed.

Lemma chain_first cs h i x xs j : cell_chain cs h i (x::xs) j -> origin x = i.
Proof. inversion 1; auto. Qed.

Lemma chain_next cs h i xs j : cell_chain cs h i xs j -> forall n d,
  n < length xs ->
  let c := nth n xs d in
  In c cs /\ cutoff c = h /\
    dest c = match nth_error xs (S n) with Some b => origin b | None => j end.
Proof.
  induction 1 as [x|c xs z Hc HC Hxs IH]; [simpl; lia|].
  intros [|n] d B.
  - cbn [nth nth_error]. destruct xs as [|b rest]; simpl.
    + inversion Hxs; subst; auto.
    + pose proof (chain_first Hxs); auto.
  - apply IH; cbn in B; lia.
Qed.

Lemma cell_cutoff es c : In c (all_cells es) -> In (cutoff c) (cutoffs_of es).
Proof.
  intro H. apply in_flat_map in H as [h [Hh H]].
  apply in_flat_map in H as [i [_ H]]. apply in_flat_map in H as [j [_ H]].
  destruct H as [<-|[<-|[]]]; assumption.
Qed.

Lemma table_cutoff es w s (D:denotes es w s) c :
  In c (table s) -> In (cutoff c) (cutoffs_of es).
Proof.
  destruct D; cbn [extend base table]; intro HH;
  apply filter_In in HH as [HH _]; now apply cell_cutoff.
Qed.

(* Conversely, repeating the marked closed walk produces an actual
   infinite thread at period boundaries. *)
Theorem detected_periodic_run es w s (D:denotes es w s) :
  periodic_thread (table s) -> progressing_periodic_run w.
Proof.
  intros (c&Hc&T&W). apply walk_chain in W as [ls W].
  pose proof (@step_chain (table s) (cutoff c) c ls (origin c) Hc eq_refl W) as full.
  set (period := length (c::ls)).
  assert (positive : period <> 0) by (unfold period; simpl; lia).
  set (edge := fun n => nth (n mod period) (c::ls) c).
  exists (cutoff c), (fun n => origin (edge n)), (fun n => hit (edge n)).
  split.
  - intro n. assert (B := Nat.mod_upper_bound n period positive).
    pose proof (@chain_next _ _ _ _ _ full (n mod period) c B) as Sg.
    fold (edge n) in Sg. destruct Sg as [I [Ht J]].
    assert (M : S n mod period = S (n mod period) mod period).
    { replace (S n) with (n+1) by lia. replace (S (n mod period)) with (n mod period+1) by lia.
      symmetry; apply Nat.Div0.add_mod_idemp_l. }
    assert (Link : dest (edge n) = origin (edge (S n))).
    { unfold edge at 2. rewrite M. destruct (Nat.lt_ge_cases (S (n mod period)) period) as [L|G].
      - rewrite Nat.mod_small by assumption.
        rewrite (nth_error_nth' _ c L) in J. exact J.
      - assert (F : S (n mod period) = period) by lia.
        rewrite F, Nat.Div0.mod_same.
        assert (P : nth_error (c::ls) (S (n mod period)) = None).
        { apply nth_error_None; fold period; lia. }
        rewrite P in J. exact J. }
    assert (K : Cell (cutoff c) (origin (edge n)) (origin (edge (S n))) (hit (edge n)) = edge n).
    { rewrite <- Link, <- Ht. now destruct (edge n). }
    rewrite K. apply (summary_occurrences D); auto. eapply table_cutoff; eauto.
  - intro k. exists (k*period). split.
    + unfold period; cbn [length]; nia.
    + unfold edge. rewrite Nat.Div0.mod_mul; exact T.
Qed.

Theorem periodic_characterization vertices edges root :
  progressb vertices edges root = true <->
  root < vertices /\
  (forall e, In e edges -> psource e < vertices /\ ptarget e < vertices) /\
  forall w s, denotes edges w s -> first s = last s ->
    reachable_node edges root (first s) -> progressing_periodic_run w.
Proof.
  split.
  - intros H. apply progressb_spec in H as [Hr [Hb H]].
    split; auto. split; auto. intros w s D E R.
    apply (detected_periodic_run D), H; auto. apply path_words; eauto.
  - intros (Hr&Hb&H). eauto using periodic_graph_progress.
Qed.

(* Uniform concrete threads. A proof of one existential in Prop per block
   would not in general provide a single function choosing the blocks.
   Here every block is finite. The search below chooses all its links
   constructively; links within one block are stored in reverse order. *)
Definition single_options h e : list (plink * cell) :=
  flat_map (fun l => let '(i,j,a) := l in
    match observed h a with
    | None => []
    | Some b => [(l, Cell h i j b)]
    end) (plinks e).

Lemma single_options_spec h e c :
  (exists l, In (l,c) (single_options h e)) <-> cutoff c = h /\ atomic_trace e c.
Proof.
  destruct c as [k i j m]; simpl. unfold single_options. split.
  - intros [l H]. apply in_flat_map in H as [[[x y] a] [L H]].
    destruct (observed h a) eqn:E; [|contradiction]. destruct H as [H|[]].
    inversion H; subst. split; auto. exists i,j,a; simpl; auto.
  - intros [<- (x&y&a&L&Ex&Ey&E)]. cbn in Ex,Ey,E; subst x y.
    exists (i,j,a). apply in_flat_map. exists (i,j,a). rewrite E; simpl; auto.
Qed.

Fixpoint concrete_options h w : list (list plink * cell) :=
  match w with
  | one_edge e => map (fun lc => ([fst lc],snd lc)) (single_options h e)
  | append_edge word e =>
      flat_map (fun prefix =>
        let '(links,a) := prefix in
        flat_map (fun step =>
          let '(l,b) := step in
          if Nat.eqb (dest a) (origin b)
          then [(l::links, Cell h (origin a) (dest b) (hit a || hit b))]
          else []) (single_options h e)) (concrete_options h word)
  end.

Lemma concrete_options_spec w h c :
  (exists links, In (links,c) (concrete_options h w)) <-> cutoff c = h /\ raw_trace w c.
Proof.
  revert c; induction w as [e|w IH e]; intro c; cbn [raw_trace concrete_options].
  - rewrite <- single_options_spec. split.
    + intros [ls H]. apply in_map_iff in H as [[l a] [E I]]. inversion E; subst; eauto.
    + intros [l I]. exists [l]. apply in_map_iff. exists (l,c); auto.
  - split.
    + intros [ls H]. apply in_flat_map in H as [[ks a] [Ka H]].
      apply in_flat_map in H as [[l b] [Lb H]].
      destruct (Nat.eqb (dest a) (origin b)) eqn:D; [|contradiction].
      destruct H as [H|[]]; inversion H; subst.
      apply Nat.eqb_eq in D. split; auto. exists a,b.
      assert (A : exists z, In (z,a) (concrete_options h w)) by eauto.
      assert (B : exists z, In (z,b) (single_options h e)) by eauto.
      apply IH in A as [Ha A]. apply single_options_spec in B as [Hb B].
      split; auto. split; auto. apply joins_spec; simpl; repeat split; auto.
    + intros [C (a&b&A&B&J)]. apply joins_spec in J as (Ha&Hb&Oi&E&Oj&M).
      assert (A' : cutoff a = h /\ raw_trace w a) by (split; auto; congruence).
      assert (B' : cutoff b = h /\ atomic_trace e b) by (split; auto; congruence).
      apply IH in A' as [ls L]. apply single_options_spec in B' as [l R].
      exists (l::ls). apply in_flat_map; exists (ls,a); split; auto.
      apply in_flat_map; exists (l,b); split; auto. rewrite E,Nat.eqb_refl.
      left; f_equal. destruct c as [hc i j m]; cbn in *; congruence.
Qed.

Definition select_chain w c : list plink :=
  match find (fun p => if cell_eq_dec (snd p) c then true else false)
          (concrete_options (cutoff c) w) with
  | None => []
  | Some p => fst p
  end.

Lemma select_chain_spec w c : raw_trace w c ->
  In (select_chain w c,c) (concrete_options (cutoff c) w).
Proof.
  intro H. assert (R : cutoff c = cutoff c /\ raw_trace w c) by auto.
  apply concrete_options_spec in R as [ls L]. unfold select_chain.
  destruct (find _ _) as [[ks a]|] eqn:F.
  - apply find_some in F as [F K]. destruct (cell_eq_dec a c) as [->|N]; auto.
    cbn in K; destruct (cell_eq_dec a c); congruence.
  - pose proof (find_none _ _ F (ls,c) L) as K; cbn in K.
    destruct (cell_eq_dec c c); congruence.
Qed.

Definition uniform_periodic_run w : Prop :=
  exists (h:nat) (q:nat->nat) (m:nat->bool) (links:nat->list plink),
    (forall n, In (links n, Cell h (q n) (q (S n)) (m n)) (concrete_options h w)) /\
    forall k, exists j, k <= j /\ m j = true.

Lemma uniform_periodic_spec w : progressing_periodic_run w <-> uniform_periodic_run w.
Proof.
  split.
  - intros (h&q&m&H&I). exists h,q,m,(fun n => select_chain w (Cell h (q n) (q (S n)) (m n))).
    split; auto; intro n; now apply select_chain_spec.
  - intros (h&q&m&l&H&I). exists h,q,m; split; auto. intro n.
    apply (concrete_options_spec w h (Cell h (q n) (q (S n)) (m n))). eauto.
Qed.

Theorem uniform_periodic_characterization vertices edges root :
  progressb vertices edges root = true <->
  root < vertices /\
  (forall e, In e edges -> psource e < vertices /\ ptarget e < vertices) /\
  forall w s, denotes edges w s -> first s = last s ->
    reachable_node edges root (first s) -> uniform_periodic_run w.
Proof.
  rewrite periodic_characterization. split; intros [B [E H]]; split; auto; split; auto;
    intros w s D C R; apply uniform_periodic_spec; eauto.
Qed.

Print Assumptions uniform_periodic_characterization.
Print Assumptions rejected_period.
