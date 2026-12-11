(** Lift original occurrence threads through each concrete cut expansion. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Progress ParityMonitor ProofBuild ProofBuildCorrect CutResource
  WitnessCutRules WitnessCutExpand WitnessMacroProgress WitnessFragmentPaths
  WitnessCutExchange WitnessCutShuffle WitnessCutContext WitnessCutLinks WitnessCutBinaryLinks.
Import ListNotations.
Set Implicit Arguments.

Section Traces.
Context (G : system) (gen : list formula).
Local Notation Q := (resource gen).
Local Notation seq_of := (fragment_seq G gen).
Local Notation flow := (prefix_flow G gen).
Local Notation Good := (local_fragment G gen).

Lemma shifted_by_outer_split s d :
  closed_seq gen = true -> ~ In Q s -> seq_of d = Q::Q::s ->
  flow (order G gen (s++[Q]) (split_resource gen s d)) d
    (fun i => i < length s) (fun i => S (S i)).
Proof.
  intros C Fresh Seq. unfold order.
  pose proof (@order_moves_resource_right G gen [] s (split_resource gen s d) Fresh eq_refl) as Shift.
  pose proof (@split_side G gen s d C Seq) as Dup.
  assert (Right : forall i, i < length s -> push_slot 0 (length s) i = S i).
  { intros i I. unfold push_slot. cbn [Nat.add]. rewrite (proj2 (Nat.ltb_ge i 0) ltac:(lia)).
    now rewrite (proj2 (Nat.eqb_neq i (length s)) ltac:(lia)). }
  pose proof (@flow_restrict G gen _ _ _ (fun i => i < length s) _ (fun i => S i) Shift
    ltac:(intro i; cbn [length Nat.add]; intros; split; [lia|auto])) as A.
  assert (Inside : forall i, i < length s -> side_slot s (S i)).
  { intros i I. unfold side_slot. split; lia. }
  exact (@flow_compose G gen _ _ _ _ _ _ _ A Dup Inside).
Qed.

Lemma tensor_fragment_refines x y a b l r :
  closed_seq gen = true ->
  ~ In Q (FTensor a b::x++y) ->
  refers G l (a::x) -> refers G r (b::y) ->
  let e := Equation (FTensor a b::x++y) (CFin (RTensor (length x))) [l;r] in
  fragment_refines G gen e (expand G gen e).
Proof.
  intros C Fresh L R e.
  set (head := FTensor a b).
  set (s := head::x++y).
  set (TL := CFin (RTensor (length (x++[Q])))).
  set (ctx := head::(x++[Q])++(y++[Q])).
  set (base := FBinary TL ctx (Hole l) (Hole r)).
  destruct (@fragment_hole G gen _ _ L) as [LP LX].
  destruct (@fragment_hole G gen _ _ R) as [RP RX].
  assert (Base : Good base).
  { cbn [base local_fragment]. rewrite LP,RP. repeat split; auto.
    apply csFinite; [discriminate|constructor]. }
  assert (Perm : Permutation (seq_of base) (Q::Q::s)).
  { unfold base,ctx,s. cbn [fragment_seq].
    transitivity (head::Q::Q::x++y); [apply perm_skip,distributed_resources|].
    transitivity (Q::head::Q::x++y); [apply perm_swap|apply perm_skip,perm_swap]. }
  set (inner := order G gen (Q::Q::s) base).
  destruct (@order_fragment G gen _ _ Perm Base) as [Seq _]. fold inner in Seq.
  assert (FX : ~ In Q (head::x)).
  { intros [I|I]; apply Fresh; [now left|right; apply in_or_app; now left]. }
  assert (FY : ~ In Q y).
  { intros I; apply Fresh. right; apply in_or_app; now right. }
  assert (BaseSeq : seq_of base = []++(head::x)++Q::y++[Q]).
  { unfold base,ctx; cbn [fragment_seq app]. now rewrite <- app_assoc. }
  pose proof (@order_pulls_two_resources G gen [] (head::x) y base FX FY BaseSeq Base) as Inner.
  change (flow inner base
    (fun i => 2 <= i < 2+S (length x)+length y)
    (fun i => if i <? 2+S (length x) then i-2 else i-1)) in Inner.
  pose proof (@shifted_by_outer_split s inner C Fresh Seq) as Outer.
  assert (F : flow (order G gen (s++[Q]) (split_resource gen s inner)) base
    (fun i => i < length s) (tensor_position x)).
  { assert (W : forall i, i < length s -> 2 <= S (S i) < 2+S (length x)+length y).
    { unfold s; cbn [length]; rewrite length_app. lia. }
    pose proof (@flow_compose G gen _ _ _ _ _ _ _ Outer Inner W) as X.
    eapply flow_restrict; [exact X|]. intros i I; split; [exact I|].
    unfold tensor_position. destruct (i <? S (length x)) eqn:T.
    - apply Nat.ltb_lt in T. rewrite (proj2 (Nat.ltb_lt (S (S i)) (2+S (length x))) ltac:(lia)); lia.
    - apply Nat.ltb_ge in T. rewrite (proj2 (Nat.ltb_ge (S (S i)) (2+S (length x))) ltac:(lia)); lia. }
  assert (Expand : expand G gen e = order G gen (s++[Q]) (split_resource gen s inner)).
  { unfold e,expand; cbn [lhs label children]. now rewrite firstn_context,split_rest. }
  rewrite Expand. eapply (@wrapped_binary_refines G gen e _ TL ctx l r (tensor_position x)); [reflexivity|exact F|].
  intros p P; cbv zeta; intros i j ev E. destruct p as [|[|p]]; try lia; cbn [Nat.eqb] in *.
  - change (i < length s /\ In (tensor_position x i,j,ev) (plinks (fragment_edge TL ctx 0 (seq_of (Hole l))))).
    change (In (i,j,ev) (plinks (fragment_edge (CFin (RTensor (length x))) (FTensor a b::x++y) 0 (lhs (equation_at G l))))) in E.
    rewrite LP. rewrite (@reference_lhs G _ _ L) in E.
    exact (@tensor_port_link a b x y 0 j i Q ev ltac:(lia) E).
  - change (i < length s /\ In (tensor_position x i,j,ev) (plinks (fragment_edge TL ctx 1 (seq_of (Hole r))))).
    change (In (i,j,ev) (plinks (fragment_edge (CFin (RTensor (length x))) (FTensor a b::x++y) 1 (lhs (equation_at G r))))) in E.
    rewrite RP. rewrite (@reference_lhs G _ _ R) in E.
    exact (@tensor_port_link a b x y 1 j i Q ev ltac:(lia) E).
Qed.

Lemma cut_fragment_refines x y a l r :
  closed_seq gen = true -> In a gen -> scoped 0 a = true ->
  ~ In Q (x++y) ->
  refers G l (a::x) -> refers G r (dual a::y) ->
  let e := Equation (x++y) (CFin (RCut (length x) a)) [l;r] in
  fragment_refines G gen e (expand G gen e).
Proof.
  intros C A Scope Fresh L R e.
  set (head := FTensor a (dual a)).
  set (s := x++y).
  set (TL := CFin (RTensor (length (x++[Q])))).
  set (ctx := head::(x++[Q])++(y++[Q])).
  set (base := FBinary TL ctx (Hole l) (Hole r)).
  destruct (@fragment_hole G gen _ _ L) as [LP LX].
  destruct (@fragment_hole G gen _ _ R) as [RP RX].
  assert (Base : Good base).
  { cbn [base local_fragment]. rewrite LP,RP. repeat split; auto.
    apply csFinite; [discriminate|constructor]. }
  assert (Perm : Permutation (seq_of base) (head::Q::Q::s)).
  { unfold base,ctx,s. cbn [fragment_seq]. apply perm_skip,distributed_resources. }
  set (inner := order G gen (head::Q::Q::s) base).
  destruct (@order_fragment G gen _ _ Perm Base) as [Seq GoodInner]. fold inner in Seq,GoodInner.
  set (opened := spend gen a (Q::Q::s) inner).
  destruct (@spend_fragment G gen a (Q::Q::s) inner C A Seq GoodInner) as [Opened _]. fold opened in Opened.
  set (copy := split_resource gen (Q::s) opened).
  assert (Copy : seq_of copy = Q::Q::s) by reflexivity.
  pose proof (@shifted_by_outer_split s copy C Fresh Copy) as A0.
  pose proof (@split_side G gen (Q::s) opened C Opened) as A1. fold copy in A1.
  pose proof (@spend_side G gen a (Q::Q::s) inner C A Seq GoodInner) as A2. fold opened in A2.
  assert (FX : ~ In Q x) by (intro I; apply Fresh,in_or_app; now left).
  assert (FY : ~ In Q y) by (intro I; apply Fresh,in_or_app; now right).
  assert (BSeq : seq_of base = [head]++x++Q::y++[Q]).
  { unfold base,ctx; cbn [fragment_seq app]. now rewrite <- app_assoc. }
  pose proof (@order_pulls_two_resources G gen [head] x y base FX FY BSeq Base) as A3.
  assert (Start : inner = order_from G gen 1 (Q::Q::s) base).
  { unfold inner,order. cbn [order_from]. rewrite BSeq.
    cbn [app skipn seek]. rewrite formula_eqb_refl. cbn [exchanges]. now rewrite BSeq. }
  change (flow (order_from G gen 1 (Q::Q::s) base) base
    (fun i => 3 <= i < 3+length x+length y)
    (fun i => if i <? 3+length x then i-2 else i-1)) in A3.
  rewrite <- Start in A3.
  assert (F : flow (order G gen (s++[Q]) (split_resource gen s copy)) base
    (fun i => i < length s) (cut_position x)).
  { assert (B01 : forall i, i < length s -> side_slot (Q::s) (S (S i))).
    { unfold side_slot; cbn [length]; lia. }
    pose proof (@flow_compose G gen _ _ _ _ _ _ _ A0 A1 B01) as B0.
    assert (B12 : forall i, i < length s -> side_slot (Q::Q::s) (S (S (S i)))).
    { unfold side_slot; cbn [length]; lia. }
    pose proof (@flow_compose G gen _ _ _ _ _ _ _ B0 A2 B12) as B1.
    assert (B23 : forall i, i < length s -> 3 <= S (S (S i)) < 3+length x+length y).
    { unfold s; rewrite length_app; lia. }
    pose proof (@flow_compose G gen _ _ _ _ _ _ _ B1 A3 B23) as X.
    eapply flow_restrict; [exact X|]. intros i I; split; [exact I|]. cbn beta.
    unfold cut_position. destruct (i <? length x) eqn:T.
    - apply Nat.ltb_lt in T. rewrite (proj2 (Nat.ltb_lt (S (S (S i))) (3+length x)) ltac:(lia)); lia.
    - apply Nat.ltb_ge in T. rewrite (proj2 (Nat.ltb_ge (S (S (S i))) (3+length x)) ltac:(lia)); lia. }
  assert (Expand : expand G gen e = order G gen (s++[Q]) (split_resource gen s copy)).
  { unfold e,expand; cbn [lhs label children]. now rewrite firstn_context,split_rest. }
  rewrite Expand. eapply (@wrapped_binary_refines G gen e _ TL ctx l r (cut_position x)); [reflexivity|exact F|].
  intros p P; cbv zeta; intros i j ev E. destruct p as [|[|p]]; try lia; cbn [Nat.eqb] in *.
  - change (i < length s /\ In (cut_position x i,j,ev) (plinks (fragment_edge TL ctx 0 (seq_of (Hole l))))).
    change (In (i,j,ev) (plinks (fragment_edge (CFin (RCut (length x) a)) (x++y) 0 (lhs (equation_at G l))))) in E.
    rewrite LP. rewrite (@reference_lhs G _ _ L) in E.
    exact (@cut_port_link a x y 0 j i Q ev Scope ltac:(lia) E).
  - change (i < length s /\ In (cut_position x i,j,ev) (plinks (fragment_edge TL ctx 1 (seq_of (Hole r))))).
    change (In (i,j,ev) (plinks (fragment_edge (CFin (RCut (length x) a)) (x++y) 1 (lhs (equation_at G r))))) in E.
    rewrite RP. rewrite (@reference_lhs G _ _ R) in E.
    exact (@cut_port_link a x y 1 j i Q ev Scope ltac:(lia) E).
Qed.

Theorem expand_refines e :
  closed_seq gen = true ->
  ~ In Q (lhs e) ->
  (forall k a, label e = CFin (RCut k a) -> In a gen) ->
  equation_well_formed G e ->
  fragment_refines G gen e (expand G gen e).
Proof.
  destruct e as [g r ids]; cbn [lhs label children]. intros C Fresh InCuts [_ [ps [Step Ref]]].
  change (cyclic_step r g ps) in Step. change (Forall2 (refers G) ids ps) in Ref.
  destruct Step as [r g ps No S0|b g].
  2:{ destruct (fragment_refs1 Ref) as [i [-> I]].
      eapply fragment_unary_refines; [constructor|exact I]. }
  destruct S0 as [a|x y a Scope|x y a b|x a b|x y a b|x a b|x a b|x a b| |x|x|x b|x b c T].
  - inversion Ref; subst. intros i ps0 R. exfalso. exact (@unit_fragment_path G gen _ _ _ _ R).
  - destruct (fragment_refs2 Ref) as [i [j [-> [L R]]]].
    exact (@cut_fragment_refines x y a i j C (InCuts _ _ eq_refl) Scope Fresh L R).
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - destruct (fragment_refs2 Ref) as [i [j [-> [L R]]]].
    exact (@tensor_fragment_refines x y a b i j C Fresh L R).
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - destruct (fragment_refs2 Ref) as [i [j [-> [L R]]]]. now apply fragment_with_refines.
  - inversion Ref; subst. intros i ps0 R. exfalso. exact (@unit_fragment_path G gen _ _ _ _ R).
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - inversion Ref; subst. intros i ps0 R. inversion R.
  - destruct (fragment_refs1 Ref) as [i [-> I]].
    eapply fragment_unary_refines; [apply csFinite; [exact No|constructor]|exact I].
  - exfalso; now apply (No c).
Qed.

End Traces.

Print Assumptions expand_refines.
