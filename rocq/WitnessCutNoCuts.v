(** The finite cut macros contain only cut-free inferences. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations ProofBuild ParityMonitor CompileEquations CutResource
  WitnessCutLayout WitnessCutExpand.
Import ListNotations.
Set Implicit Arguments.

Definition ordinary_rule r := forall k a, r <> CFin (RCut k a).

Fixpoint fragment_rules d :=
  match d with
  | Hole _ => []
  | FLeaf r _ => [r]
  | FUnary r _ p => r::fragment_rules p
  | FBinary r _ p q => r::fragment_rules p ++ fragment_rules q
  end.

Lemma stitch_rules d reserved next :
  let '(_,es,_) := stitch d reserved next in map (fun x => label (snd x)) es = fragment_rules d.
Proof.
  revert reserved next. induction d as [i|r g|r g p IH|r g p IH q JH]; intros reserved next;
    cbn [stitch fragment_rules]; try reflexivity.
  all: destruct (match reserved with Some j => (j,next) | None => (next,S next) end) as [i at0]; try reflexivity.
  all: destruct (stitch p None at0) as [[j ps] at1] eqn:P;
       specialize (IH None at0); rewrite P in IH;
       cbn [map snd label]; try now rewrite IH.
  destruct (stitch q None at1) as [[k qs] at2] eqn:Q.
  specialize (JH None at1); rewrite Q in JH.
  cbn [map snd label]. now rewrite map_app,IH,JH.
Qed.

Definition ordinary_fragment d := Forall ordinary_rule (fragment_rules d).

Lemma order_exchanges_ordinary G cuts p n d : ordinary_fragment d -> ordinary_fragment (exchanges G cuts p n d).
Proof.
  revert d. induction n as [|n IH]; intros d D; [exact D|].
  cbn [exchanges]. destruct (adjacent (p+n) (fragment_seq G cuts d)).
  - apply IH. constructor; [intros ? ?; discriminate|exact D].
  - repeat constructor. intros ? ?; discriminate.
Qed.

Lemma order_from_ordinary G cuts seq p d : ordinary_fragment d -> ordinary_fragment (order_from G cuts p seq d).
Proof.
  revert p d. induction seq; intros.
  - exact H.
  - cbn [order_from]. destruct (seek a (skipn p (fragment_seq G cuts d))).
    + apply IHseq,order_exchanges_ordinary,H.
    + repeat constructor. intros ? ?; discriminate.
Qed.

Lemma order_ordinary G cuts seq d : ordinary_fragment d -> ordinary_fragment (order G cuts seq d).
Proof. apply order_from_ordinary. Qed.

Lemma token_ordinary f fs g d : ordinary_fragment d -> ordinary_fragment (select_token f fs g d).
Proof.
  induction fs as [|a [|b bs] IH]; intro D; cbn [select_token].
  - repeat constructor. intros ? ?; discriminate.
  - exact D.
  - destruct (formula_eqb f a).
    + constructor; [intros ? ?; discriminate|exact D].
    + change (ordinary_fragment (FUnary (CFin RPlusR) (FPlus a (join_list (b::bs))::g)
                   (select_token f (b::bs) g d))).
      constructor; [intros ? ?; discriminate|now apply IH].
Qed.

Lemma split_ordinary cuts g d : ordinary_fragment d -> ordinary_fragment (split_resource cuts g d).
Proof.
  intros D. do 4 (constructor; [intros ? ?; discriminate|]). exact D.
Qed.

Lemma spend_ordinary cuts a g d : ordinary_fragment d -> ordinary_fragment (spend cuts a g d).
Proof.
  intros D. do 3 (constructor; [intros ? ?; discriminate|]). now apply token_ordinary.
Qed.

Lemma well_formed_cut_ports G e k a : equation_well_formed G e -> label e = CFin (RCut k a) ->
  exists i j, children e = [i;j].
Proof.
  intros [_ [ps [Step Ref]]] Label. apply cyclic_premises_spec in Step.
  rewrite Label in Step; cbn [cyclic_premises premises] in Step.
  destruct (_ && _); [|discriminate]. injection Step as <-.
  now apply fragment_refs2 in Ref as [i [j [-> _]]]; exists i,j.
Qed.

Lemma expand_ordinary G cuts e : equation_well_formed G e -> ordinary_fragment (expand G cuts e).
Proof.
  intro L. destruct e as [g label kids].
  assert (Cases : forall sp f, label = CFin (RCut sp f) -> exists i j, kids = [i;j]).
  { intros; exact (@well_formed_cut_ports G (Equation g label kids) sp f L H). }
  destruct label as [r|]; [destruct r|].
  all: try solve [
    destruct (Cases _ _ eq_refl) as [i [j ->]]; cbn [expand lhs label children];
    apply order_ordinary,split_ordinary,split_ordinary,spend_ordinary,order_ordinary;
    repeat constructor; intros ? ?; discriminate].
  all: destruct kids as [|id0 [|id1 [|id2 tail]]]; cbn [expand lhs label children];
      try solve [unfold ordinary_fragment; cbn [fragment_rules]; repeat constructor; intros ? ?; discriminate];
      try solve [apply order_ordinary; unfold ordinary_fragment; cbn [fragment_rules];
                  repeat constructor; intros ? ?; discriminate].
  destruct g as [|head gs]; [repeat constructor; intros ? ?; discriminate|].
  destruct head; try (repeat constructor; intros ? ?; discriminate).
  apply order_ordinary,split_ordinary,order_ordinary.
  repeat constructor; intros ? ?; discriminate.
Qed.

Lemma stitch_forest_rules ds first next :
  let '(es,_) := stitch_all ds first next in
  map (fun x => label (snd x)) es = flat_map fragment_rules ds.
Proof.
  revert first next. induction ds as [|d ds IH]; intros first next; cbn [stitch_all]; [reflexivity|].
  destruct (stitch d (Some first) next) as [[i es] mid] eqn:E.
  destruct (stitch_all ds (S first) mid) as [fs stop] eqn:F.
  pose proof (@stitch_rules d (Some first) next) as R. rewrite E in R.
  specialize (IH (S first) mid). rewrite F in IH.
  now rewrite map_app,R,IH.
Qed.

Print Assumptions expand_ordinary.
