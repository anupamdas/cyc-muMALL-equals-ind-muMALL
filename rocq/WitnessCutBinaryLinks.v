(** Numeric occurrence maps at the two tensor ports used by the expansion. *)
From Coq Require Import List Bool Arith.PeanoNat Lia.
Require Import Kernel Equations Edges Progress PeriodRealization ParityMonitor
  CutResource WitnessFragmentPaths WitnessCutLinks WitnessMacroProgress.
Import ListNotations.
Set Implicit Arguments.

Definition tensor_position (x : sequent) i := if i <? S (length x) then i else S i.
Definition cut_position (x : sequent) i := if i <? length x then S i else S (S i).

Lemma tensor_port_link u v x y p j z Q ev :
  p < 2 ->
  let premise := if p =? 0 then u::x else v::y in
  In (z,j,ev) (plinks (fragment_edge (CFin (RTensor (length x))) (FTensor u v::x++y) p premise)) ->
  z < length (FTensor u v::x++y) /\
  In (tensor_position x z,j,ev)
    (plinks (fragment_edge (CFin (RTensor (length (x++[Q]))))
      (FTensor u v::(x++[Q])++(y++[Q])) p (premise++[Q]))).
Proof.
  intros Port premise L. apply port_links_spec in L as [J [Parent Event]].
  assert (Old : cyclic_step (CFin (RTensor (length x))) (FTensor u v::x++y) [u::x;v::y]).
  { apply csFinite; [discriminate|constructor]. }
  assert (New : cyclic_step (CFin (RTensor (length (x++[Q]))))
    (FTensor u v::(x++[Q])++(y++[Q])) [(u::x)++[Q];(v::y)++[Q]]).
  { apply csFinite; [discriminate|constructor]. }
  assert (Wide : j < length (premise++[Q])) by (rewrite length_app; cbn [length]; lia).
  assert (NoneEvent : ev = None) by (destruct z; symmetry; exact Event).
  subst ev.
  destruct p as [|[|p]]; try lia; unfold premise in *; cbn [Nat.eqb] in *.
  all: unfold cyclic_parent in Parent; cbn [label lhs] in Parent;
       rewrite (proj2 (cyclic_premises_spec _ _ _) Old) in Parent;
       cbn [nth_error] in Parent;
       rewrite (proj2 (Nat.ltb_lt _ _) J) in Parent.
  all: assert (Bound : z < length (FTensor u v::x++y))
       by (destruct j; injection Parent as <-; cbn [length] in *; rewrite length_app; lia).
  all: split; [exact Bound|apply port_links_spec; split; [exact Wide|]].
  all: split; [unfold cyclic_parent; cbn [label lhs]; rewrite (proj2 (cyclic_premises_spec _ _ _) New);
       cbn [nth_error]; rewrite (proj2 (Nat.ltb_lt _ _) Wide)|now destruct (tensor_position x z)].
  all: destruct j as [|j]; injection Parent as <-; unfold tensor_position; cbn [Nat.eqb length] in *.
  - reflexivity.
  - rewrite (proj2 (Nat.ltb_lt _ _) J); reflexivity.
  - reflexivity.
  - rewrite length_app; cbn [length]. rewrite (proj2 (Nat.ltb_ge (length x + S j) (S (length x))) ltac:(lia)).
    f_equal; lia.
Qed.

Lemma cut_port_link a x y p j z Q ev :
  scoped 0 a = true -> p < 2 ->
  let premise := if p =? 0 then a::x else dual a::y in
  In (z,j,ev) (plinks (fragment_edge (CFin (RCut (length x) a)) (x++y) p premise)) ->
  z < length (x++y) /\
  In (cut_position x z,j,ev)
    (plinks (fragment_edge (CFin (RTensor (length (x++[Q]))))
      (FTensor a (dual a)::(x++[Q])++(y++[Q])) p (premise++[Q]))).
Proof.
  intros Closed Port premise L. apply port_links_spec in L as [J [Parent Event]].
  assert (Old : cyclic_step (CFin (RCut (length x) a)) (x++y) [a::x;dual a::y]).
  { apply csFinite; [discriminate|now constructor]. }
  assert (New : cyclic_step (CFin (RTensor (length (x++[Q]))))
    (FTensor a (dual a)::(x++[Q])++(y++[Q])) [(a::x)++[Q];(dual a::y)++[Q]]).
  { apply csFinite; [discriminate|constructor]. }
  assert (Wide : j < length (premise++[Q])) by (rewrite length_app; cbn [length]; lia).
  assert (NoneEvent : ev = None) by (destruct z; symmetry; exact Event).
  subst ev.
  destruct p as [|[|p]]; try lia; unfold premise in *; cbn [Nat.eqb] in *.
  all: unfold cyclic_parent in Parent; cbn [label lhs] in Parent;
       rewrite (proj2 (cyclic_premises_spec _ _ _) Old) in Parent;
       cbn [nth_error] in Parent;
       rewrite (proj2 (Nat.ltb_lt _ _) J) in Parent;
       destruct j as [|j]; [discriminate|].
  all: injection Parent as <-; cbn [length] in J; split; [rewrite length_app; lia|].
  all: apply port_links_spec; split; [exact Wide|];
       split; [unfold cyclic_parent; cbn [label lhs]; rewrite (proj2 (cyclic_premises_spec _ _ _) New);
       cbn [nth_error]; rewrite (proj2 (Nat.ltb_lt _ _) Wide)|now destruct (cut_position x _)].
  all: unfold cut_position; cbn [Nat.eqb].
  - now rewrite (proj2 (Nat.ltb_lt j (length x)) ltac:(lia)).
  - rewrite (proj2 (Nat.ltb_ge (length x+j) (length x)) ltac:(lia)).
    rewrite length_app; cbn [length]. f_equal; lia.
Qed.

Lemma carries_prepend h pre tail ps ts i mid j hit :
  witness_path h pre ps i mid false -> witness_path h tail ts mid j hit ->
  exists ls, witness_path h (pre++tail) ls i j hit.
Proof.
  intros P T. exists (ps++ts). exact (@append_witness h _ _ _ _ _ _ _ false hit P T).
Qed.

Lemma wrapped_binary_refines G gen e outer r g l d move :
  children e = [l;d] ->
  prefix_flow G gen outer (FBinary r g (Hole l) (Hole d))
    (fun z => z < length (lhs e)) move ->
  (forall p, p < 2 ->
    let child := if p =? 0 then l else d in
    forall i j ev,
    In (i,j,ev) (plinks (fragment_edge (label e) (lhs e) p (lhs (equation_at G child)))) ->
    i < length (lhs e) /\ In (move i,j,ev) (plinks (fragment_edge r g p (fragment_seq G gen (Hole child))))) ->
  fragment_refines G gen e outer.
Proof.
  intros Kids Flow Links child path Path.
  destruct (Flow _ _ Path) as [pre [tail [-> [T Pass]]]].
  inversion T; subst.
  all: match goal with H : fragment_path _ _ (Hole _) _ _ |- _ => inversion H; subst end.
  - exists 0; split; [now rewrite Kids|].
    intros i j ev h hit E M.
    destruct (@Links 0 ltac:(lia) i j ev E) as [B L].
    destruct (Pass i h B) as [ps Prefix].
    exact (@carries_prepend h _ _ _ _ _ _ _ _ Prefix (@monostep_link h _ _ _ _ _ L M)).
  - exists 1; split; [now rewrite Kids|].
    intros i j ev h hit E M.
    destruct (@Links 1 ltac:(lia) i j ev E) as [B L].
    destruct (Pass i h B) as [ps Prefix].
    exact (@carries_prepend h _ _ _ _ _ _ _ _ Prefix (@monostep_link h _ _ _ _ _ L M)).
Qed.

Print Assumptions tensor_port_link.
Print Assumptions cut_port_link.
