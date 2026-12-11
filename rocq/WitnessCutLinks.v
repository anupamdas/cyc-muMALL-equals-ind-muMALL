(** Compare the original port links with the links at the ends of the
    expansion fragments. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodRealization ParityMonitor
  ProofBuild ProofBuildCorrect CutResource WitnessCutLayout WitnessMacroProgress WitnessFragmentPaths
  WitnessCutRules WitnessCutExpand.
Import ListNotations.
Set Implicit Arguments.

Definition fragment_refines G gen e d :=
  forall child path, fragment_path G gen d child path ->
    exists p, nth_error (children e) p = Some child /\
      carries_links (fragment_edge (label e) (lhs e) p (lhs (equation_at G child))) path.

Lemma fragment_path_nonempty G gen d child path :
  fragment_path G gen d child path -> has_root d -> path <> [].
Proof. destruct 1; simpl; [contradiction|discriminate|discriminate|discriminate]. Qed.

Lemma same_rule_parents r g g' ps ps' p h h' j :
  cyclic_step r g ps -> cyclic_step r g' ps' ->
  nth_error ps p = Some h -> nth_error ps' p = Some h' ->
  j < length h -> j < length h' ->
  cyclic_parent (Equation g r []) p j = cyclic_parent (Equation g' r []) p j.
Proof.
  intros S S' P P' B B'.
  unfold cyclic_parent; cbn [label lhs].
  rewrite (proj2 (cyclic_premises_spec _ _ _) S),(proj2 (cyclic_premises_spec _ _ _) S'),P,P',
    (proj2 (Nat.ltb_lt _ _) B),(proj2 (Nat.ltb_lt _ _) B'). reflexivity.
Qed.

Lemma event_with_trailing r g ps Q i : cyclic_step r g ps ->
  occurrence_event (Equation g r []) i = occurrence_event (Equation (g++[Q]) r []) i.
Proof.
  intro R. destruct i; [|reflexivity]. destruct g as [|f g].
  - destruct r as [r|]; [destruct r; try reflexivity|];
      now apply cyclic_premises_spec in R.
  - destruct r as [r|]; [destruct r; try reflexivity|]; now destruct f.
Qed.

Lemma appended_port r g g' ps ps' p h h' j i ev :
  cyclic_step r g ps -> cyclic_step r g' ps' ->
  nth_error ps p = Some h -> nth_error ps' p = Some h' ->
  j < length h' ->
  occurrence_event (Equation g r []) i = occurrence_event (Equation g' r []) i ->
  In (i,j,ev) (plinks (fragment_edge r g p h)) ->
  In (i,j,ev) (plinks (fragment_edge r g' p h')).
Proof.
  intros R S P Q L Same E.
  apply port_links_spec in E as [Bound [Parent Event]].
  apply port_links_spec. split; [exact L|]. split; [|congruence].
  rewrite <- (@same_rule_parents _ _ _ _ _ _ _ _ _ R S P Q Bound L); exact Parent.
Qed.

Lemma reference_lhs G i g : refers G i g -> lhs (equation_at G i) = g.
Proof.
  intros [e [At Eq]]. unfold equation_at. now rewrite (nth_error_nth _ _ _ At).
Qed.

Lemma fragment_unary_refines G gen r g h i :
  cyclic_step r g [h] -> refers G i h ->
  fragment_refines G gen (Equation g r [i]) (FUnary r (g++[resource gen]) (Hole i)).
Proof.
  intros R Ref child path P. inversion P; subst.
  match goal with H : fragment_path _ _ (Hole _) _ _ |- _ => inversion H; subst end.
  exists 0; split; [reflexivity|]. unfold carries_links. intros a b ev k hit E Obs.
  pose proof (@reference_lhs G _ _ Ref) as Seq. rewrite Seq in E.
  change (In (a,b,ev) (plinks (fragment_edge r g 0 h))) in E.
  rewrite (proj1 (@fragment_hole G gen _ _ Ref)).
  assert (L : b < length (h++[resource gen])).
  { apply port_links_spec in E as [B _]. cbn [length] in B. rewrite length_app; cbn [length]; lia. }
  exists [(a,b,ev)]. apply monostep_link; [|exact Obs].
  eapply appended_port with (ps:=[h]) (ps':=[h++[resource gen]]).
  - exact R.
  - now apply extend_step_unary.
  - reflexivity.
  - reflexivity.
  - exact L.
  - exact (@event_with_trailing r g [h] (resource gen) a R).
  - exact E.
Qed.

Lemma fragment_with_refines G gen g a b l r :
  refers G l (a::g) -> refers G r (b::g) ->
  fragment_refines G gen (Equation (FWith a b::g) (CFin RWith) [l;r])
    (FBinary (CFin RWith) ((FWith a b::g)++[resource gen]) (Hole l) (Hole r)).
Proof.
  intros RefL RefR child path P. inversion P; subst.
  all: match goal with H : fragment_path _ _ (Hole _) _ _ |- _ => inversion H; subst end.
  all: match goal with
    | H : refers ?S ?v ?f |- context [fragment_seq ?S ?Gen (Hole ?v)] =>
      pose proof (@reference_lhs S _ _ H) as Seq;
      pose proof (proj1 (@fragment_hole S Gen _ _ H)) as HoleSeq
    end.
  - exists 0; split; [reflexivity|].
    intros i j ev k hit E Obs; cbn [label lhs] in E.
    rewrite Seq in E. rewrite HoleSeq.
    assert (B : j < length ((a::g)++[resource gen])).
    { apply port_links_spec in E as [B _]. cbn [length] in B. rewrite length_app; cbn [length]; lia. }
    exists [(i,j,ev)]. apply monostep_link; [|exact Obs].
    eapply (@appended_port (CFin RWith) (FWith a b::g) ((FWith a b::g)++[resource gen])
        [a::g;b::g] [(a::g)++[resource gen];(b::g)++[resource gen]] 0 _ _ _ _ _);
      [apply csFinite; [discriminate|constructor]|apply csFinite; [discriminate|constructor]|
       reflexivity|reflexivity|exact B|reflexivity|exact E].
  - exists 1; split; [reflexivity|].
    intros i j ev k hit E Obs; cbn [label lhs] in E.
    rewrite Seq in E. rewrite HoleSeq.
    assert (B : j < length ((b::g)++[resource gen])).
    { apply port_links_spec in E as [B _]. cbn [length] in B. rewrite length_app; cbn [length]; lia. }
    exists [(i,j,ev)]. apply monostep_link; [|exact Obs].
    eapply (@appended_port (CFin RWith) (FWith a b::g) ((FWith a b::g)++[resource gen])
        [a::g;b::g] [(a::g)++[resource gen];(b::g)++[resource gen]] 1 _ _ _ _ _);
      [apply csFinite; [discriminate|constructor]|apply csFinite; [discriminate|constructor]|
       reflexivity|reflexivity|exact B|reflexivity|exact E].
Qed.

Lemma exchanges_strip_path G gen start n d i path :
  fragment_path G gen (exchanges G gen start n d) i path ->
  exists tail, fragment_path G gen d i tail.
Proof.
  revert d path. induction n as [|n IH]; intros d path P; [now exists path|].
  cbn [exchanges] in P. destruct (adjacent (start+n) (fragment_seq G gen d)).
  - destruct (IH _ _ P) as [tail T]. inversion T; subst; eauto.
  - inversion P.
Qed.

Lemma order_strip_path G gen wanted start d i path :
  fragment_path G gen (order_from G gen start wanted d) i path ->
  exists tail, fragment_path G gen d i tail.
Proof.
  revert start d path. induction wanted as [|a wanted IH]; intros start d path P; [now exists path|].
  cbn [order_from] in P. destruct (seek a (skipn start (fragment_seq G gen d))).
  - destruct (IH _ _ _ P) as [tail T]. now apply exchanges_strip_path in T.
  - inversion P.
Qed.

Lemma unit_fragment_path G gen r g i path :
  fragment_path G gen (order G gen (g++[resource gen]) (discard gen g (FLeaf r g))) i path -> False.
Proof.
  unfold order. intro P. destruct (@order_strip_path G gen (g++[resource gen]) 0 _ _ _ P) as [tail T].
  unfold discard,unfold_resource,unary in T.
  inversion T; subst. match goal with H : fragment_path _ _ (FUnary _ _ _) _ _ |- _ => inversion H; subst end.
  match goal with H : fragment_path _ _ (FUnary (CFin RBot) _ _) _ _ |- _ => inversion H; subst end.
  match goal with H : fragment_path _ _ (FLeaf _ _) _ _ |- _ => inversion H end.
Qed.

Lemma atom_budget_member fs a : In a fs ->
  next_atom a <= fold_right Nat.max 0 (map next_atom fs).
Proof.
  induction fs as [|f fs IH]; [contradiction|].
  intros [<-|R]; cbn [map fold_right]; [apply Nat.le_max_l|eapply Nat.le_trans; [exact (IH R)|apply Nat.le_max_r]].
Qed.

Lemma join_atom_budget fs a : In a fs -> next_atom a <= next_atom (join_list fs).
Proof.
  induction fs as [|b [|c fs] IH]; [contradiction| |].
  - intros [<-|[]]; apply Nat.le_refl.
  - intros [<-|R]; cbn [join_list next_atom]; [apply Nat.le_max_l|].
    eapply Nat.le_trans; [exact (IH R)|apply Nat.le_max_r].
Qed.

Lemma fresh_resource_is_new G cuts e : In e G ->
  ~ In (resource (fresh_generators G cuts)) (lhs e).
Proof.
  intros E M. set (f := fold_right Nat.max 0 (map next_atom (cuts++flat_map lhs G))).
  assert (B : next_atom (resource (fresh_generators G cuts)) <= f).
  { unfold f. apply atom_budget_member,in_or_app; right; apply in_flat_map. now exists e. }
  set (token := FTensor (FAtom f true) (FAtom f false)).
  assert (T : In token (tokens (fresh_generators G cuts))).
  { unfold token,tokens. apply in_map_iff. exists (FAtom f true). split; [reflexivity|].
    unfold fresh_generators. fold f. apply in_or_app; right; now left. }
  pose proof (@join_atom_budget _ _ T) as J. unfold token in J. cbn [next_atom] in J. rewrite Nat.max_id in J.
  unfold resource,resource_body in B. cbn [next_atom] in B.
  pose proof (Nat.le_max_l (next_atom (join_list (tokens (fresh_generators G cuts)))) 0) as K.
  lia.
Qed.

Print Assumptions fresh_resource_is_new.
