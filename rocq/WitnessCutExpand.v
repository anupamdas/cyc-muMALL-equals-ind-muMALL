(** Local expansion correctness for the original equation at each reserved
    index. The rule premises of a fragment are independent of its numbering. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations DDSRules ParityMonitor ProofBuildCorrect CutResource
  WitnessCutRules.
Import ListNotations.
Set Implicit Arguments.

Section Expansion.
Context (G : system) (cuts : list formula).
Local Notation Q := (resource cuts).
Local Notation seq_of := (fragment_seq G cuts).
Local Notation Good := (local_fragment G cuts).

Lemma fragment_hole i g : refers G i g ->
  seq_of (Hole i) = g++[Q] /\ Good (Hole i).
Proof.
  intros [e [At Seq]]. cbn [fragment_seq local_fragment].
  replace (equation_at G i) with e by (unfold equation_at; now rewrite (nth_error_nth _ _ _ At)).
  split; [now rewrite Seq|apply nth_error_Some; congruence].
Qed.

Lemma fragment_refs1 ids g : Forall2 (refers G) ids [g] ->
  exists i, ids = [i] /\ refers G i g.
Proof.
  inversion 1 as [|i a xs ys I R]; subst. inversion R; subst. now exists i.
Qed.

Lemma fragment_refs2 ids g h : Forall2 (refers G) ids [g;h] ->
  exists i j, ids = [i;j] /\ refers G i g /\ refers G j h.
Proof.
  inversion 1 as [|i a xs ys I R]; subst. destruct (fragment_refs1 R) as [j [-> J]].
  now exists i,j.
Qed.

Lemma extend_step_unary r g h : cyclic_step r g [h] -> cyclic_step r (g++[Q]) [h++[Q]].
Proof.
  intro S. inversion S as [k a ps N T|body tail]; subst.
  - inversion T; subst; try solve [discriminate].
    all: apply csFinite; [exact N|].
    all: try solve [cbn [app]; constructor].
    rewrite <- !app_assoc. apply sEx.
  - cbn [app]. constructor.
Qed.

Lemma fragment_unary r g ids h : cyclic_step r g [h] ->
  Forall2 (refers G) ids [h] ->
  exists i, ids = [i] /\ Good (FUnary r (g++[Q]) (Hole i)).
Proof.
  intros Step Refs. destruct (fragment_refs1 Refs) as [i [-> R]].
  destruct (fragment_hole R) as [Seq Ok]. exists i; split; [reflexivity|].
  cbn [local_fragment]. rewrite Seq. split; [now apply extend_step_unary|exact Ok].
Qed.

Lemma fragment_with g a b ids : Forall2 (refers G) ids [a::g;b::g] ->
  exists i j, ids = [i;j] /\ Good (FBinary (CFin RWith) (FWith a b::g++[Q]) (Hole i) (Hole j)).
Proof.
  intro Refs. destruct (fragment_refs2 Refs) as [i [j [-> [I J]]]].
  destruct (fragment_hole I) as [L Left]; destruct (fragment_hole J) as [R Right].
  exists i,j; split; [reflexivity|]. cbn [local_fragment]. rewrite L,R.
  repeat split; auto. apply csFinite; [discriminate|constructor].
Qed.

Lemma firstn_context (x y : sequent) : firstn (length x) (x++y) = x.
Proof. rewrite firstn_app,firstn_all,Nat.sub_diag. cbn [firstn]; now rewrite app_nil_r. Qed.

Lemma distributed_resources (x y : sequent) :
  Permutation ((x++[Q])++(y++[Q])) (Q::Q::x++y).
Proof.
  transitivity ((Q::x)++(Q::y)).
  - apply Permutation_app; apply Permutation_sym,perm_last.
  - cbn [app]. apply perm_skip,Permutation_sym,Permutation_middle.
Qed.

Lemma fragment_tensor x y a b ids : closed_seq cuts = true ->
  Forall2 (refers G) ids [a::x;b::y] ->
  let e := Equation (FTensor a b::x++y) (CFin (RTensor (length x))) ids in
  seq_of (expand G cuts e) = lhs e++[Q] /\ Good (expand G cuts e).
Proof.
  intros Closed Refs e. destruct (fragment_refs2 Refs) as [i [j [-> [I J]]]].
  destruct (fragment_hole I) as [L Left]; destruct (fragment_hole J) as [R Right].
  set (head := FTensor a b).
  set (base := FBinary (CFin (RTensor (length (x++[Q])))) (head::(x++[Q])++(y++[Q])) (Hole i) (Hole j)).
  assert (Base : Good base).
  { unfold base; cbn [local_fragment]. rewrite L,R. cbn [app]. repeat split; auto.
    apply csFinite; [discriminate|constructor]. }
  assert (G0 : Permutation (seq_of base) (Q::Q::head::x++y)).
  { change (Permutation (head::(x++[Q])++(y++[Q])) (Q::Q::head::x++y)).
    transitivity (head::Q::Q::x++y); [apply perm_skip,distributed_resources|].
    transitivity (Q::head::Q::x++y); [apply perm_swap|apply perm_skip,perm_swap]. }
  destruct (@order_fragment G cuts _ _ G0 Base) as [B0 B1].
  destruct (@split_resource_fragment G cuts (head::x++y) _ Closed B0 B1) as [Root GoodSplit].
  unfold e,expand; cbn [lhs label children]. rewrite firstn_context,split_rest. fold head base.
  apply order_fragment; [rewrite Root; apply perm_last|exact GoodSplit].
Qed.

Lemma fragment_cut x y a ids : closed_seq cuts = true -> In a cuts ->
  Forall2 (refers G) ids [a::x;dual a::y] ->
  let e := Equation (x++y) (CFin (RCut (length x) a)) ids in
  seq_of (expand G cuts e) = lhs e++[Q] /\ Good (expand G cuts e).
Proof.
  intros Closed InCuts Refs e. destruct (fragment_refs2 Refs) as [i [j [-> [I J]]]].
  destruct (fragment_hole I) as [L Left]; destruct (fragment_hole J) as [R Right].
  set (head := FTensor a (dual a)).
  set (base := FBinary (CFin (RTensor (length (x++[Q])))) (head::(x++[Q])++(y++[Q])) (Hole i) (Hole j)).
  assert (Base : Good base).
  { unfold base; cbn [local_fragment]. rewrite L,R. cbn [app]. repeat split; auto.
    apply csFinite; [discriminate|constructor]. }
  assert (G0 : Permutation (seq_of base) (head::Q::Q::x++y)) by (apply perm_skip,distributed_resources).
  destruct (@order_fragment G cuts _ _ G0 Base) as [B0 B1].
  destruct (@spend_fragment G cuts a (Q::Q::x++y) _ Closed InCuts B0 B1) as [R0 C0].
  destruct (@split_resource_fragment G cuts (Q::x++y) _ Closed R0 C0) as [R1 C1].
  destruct (@split_resource_fragment G cuts (x++y) _ Closed R1 C1) as [Root GoodSplit].
  unfold e,expand; cbn [lhs label children]. rewrite firstn_context,split_rest. fold head base.
  apply order_fragment; [rewrite Root; apply perm_last|exact GoodSplit].
Qed.

Lemma expand_unit r g : closed_seq cuts = true -> cyclic_step r g [] ->
  (r = CFin ROne \/ r = CFin RAx) ->
  let e := Equation g r [] in seq_of (expand G cuts e) = g++[Q] /\ Good (expand G cuts e).
Proof.
  intros Closed Rule Unit e. pose proof (@discard_fragment G cuts g (FLeaf r g) Closed eq_refl Rule) as [E GoodDiscard].
  assert (Order : Permutation (seq_of (discard cuts g (FLeaf r g))) (g++[Q])).
  { rewrite E; apply perm_last. }
  destruct Unit as [U|U]; subst r; exact (@order_fragment G cuts _ _ Order GoodDiscard).
Qed.

Theorem expand_local e :
  closed_seq cuts = true ->
  (forall k a, label e = CFin (RCut k a) -> In a cuts) ->
  equation_well_formed G e ->
  seq_of (expand G cuts e) = lhs e++[Q] /\ Good (expand G cuts e).
Proof.
  destruct e as [g r ids]; cbn [label lhs children]. intros Closed Members [_ [ps [Step Refs]]].
  change (cyclic_step r g ps) in Step. change (Forall2 (refers G) ids ps) in Refs.
  destruct Step as [r g ps N S|b g].
  2:{ destruct (@fragment_unary CNu _ ids _ (csNu b g) Refs) as [i [-> I]]; exact (conj eq_refl I). }
  destruct S as [a|x y a A|x y a b|x a b|x y a b|x a b|x a b|x a b| |x|x|x b|x b c C].
  - inversion Refs; subst. apply expand_unit; auto. apply csFinite; [exact N|constructor].
  - apply fragment_cut; [exact Closed|apply (Members (length x)); reflexivity|exact Refs].
  - assert (Rule : cyclic_step (CFin (REx (length x))) (x++a::b::y) [x++b::a::y]).
    { apply csFinite; [exact N|constructor]. }
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - assert (Rule : cyclic_step (CFin RPar) (FPar a b::x) [a::b::x]) by (apply csFinite; [exact N|constructor]).
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - now apply fragment_tensor.
  - assert (Rule : cyclic_step (CFin RPlusL) (FPlus a b::x) [a::x]) by (apply csFinite; [exact N|constructor]).
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - assert (Rule : cyclic_step (CFin RPlusR) (FPlus a b::x) [b::x]) by (apply csFinite; [exact N|constructor]).
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - destruct (fragment_with Refs) as [i [j [-> I]]]; exact (conj eq_refl I).
  - inversion Refs; subst. apply expand_unit; auto. apply csFinite; [exact N|constructor].
  - assert (Rule : cyclic_step (CFin RBot) (FBot::x) [x]) by (apply csFinite; [exact N|constructor]).
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - inversion Refs; subst. split; [reflexivity|]. cbn [expand lhs label children local_fragment].
    apply csFinite; [exact N|constructor].
  - assert (Rule : cyclic_step (CFin RMu) (FMu b::x) [inst b (FMu b)::x]) by (apply csFinite; [exact N|constructor]).
    destruct (fragment_unary Rule Refs) as [i [-> I]]; exact (conj eq_refl I).
  - exfalso; now apply (N c).
Qed.

End Expansion.

Print Assumptions expand_local.
