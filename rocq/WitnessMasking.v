(** Proof-producing induction on the increasing-size masking schedule. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges FiniteFold Progress Substitution ParityMonitor MarkedProfiles Transfer
  MaskSyntax MaskingSchedule ProofBuild ProofBuildCorrect MaskingCompiler MaskingCorrect
  WitnessEquations WitnessFinite WitnessProfiles WitnessCoinduction WitnessFull WitnessTerminal.
Import ListNotations.
Set Implicit Arguments.

Lemma body_site_legal G root a i : local_check G root = true ->
  In i (body_sites G a) -> legal_mark G (one_slot i).
Proof.
  intros L I. pose proof (proj2 (proj1 (local_check_spec _ _) L)) as Local.
  unfold body_sites,uniq_nat in I. apply nodup_In,in_flat_map in I as [e [E J]].
  destruct (unfolded e) as [b|] eqn:U; [|contradiction].
  destruct (formula_eqb a b) eqn:Eq; [|contradiction]. apply formula_eqb_spec in Eq as <-.
  destruct (Local e E) as [_ [ps [Step Refs]]].
  split; cbn [one_slot site slots].
  - apply (@referred_index G (children e) ps Refs i).
    rewrite <- (firstn_skipn 1 (children e)); apply in_or_app; now left.
  - assert (P : exists a h, ps = [a::h]).
    { apply cyclic_premises_spec in Step.
      destruct (@unfolded_shape e a U) as [b [h [Lhs [[F R]|[F R]]]]];
        rewrite R,Lhs,F in Step; injection Step as <-; eauto. }
    destruct P as [f [h ->]]. inversion Refs as [|k q ks qs Ref Rest]; subst.
    inversion Rest; subst. rewrite <- H in J. cbn [firstn In] in J. destruct J as [<-|[]]. destruct Ref as [z [Z Q]].
    unfold source_seq,equation_at; cbn [one_slot site].
    rewrite (nth_error_nth _ _ _ Z),Q. cbn [length seq subsets].
    apply in_or_app; right; apply in_map.
    induction (seq 1 (length h)) as [|v vs IH]; [now left|apply in_or_app; now left].
Qed.

Definition upper_shape (V : masking -> marked -> formula) B a p i :=
  V (if is_greatest a then B else (a,p)::B) (one_slot i).

Definition transfer_witnesses G (V : masking -> marked -> formula) :=
  forall B a rest p s, legal_mark G s -> mask_schedule G (a::rest) B -> closed_mask B ->
    Arrow (mask B a) p ->
    (forall i, In i (body_sites G a) -> Arrow (@upper_shape V B a p i) p) ->
    Arrow (V B s) (V ((a,p)::B) s).

Definition upper_terminal G (V : masking -> marked -> formula) :=
  forall B s, legal_mark G s -> mask_schedule G [] B -> closed_mask B ->
    Arrow (V B s) (raw G B s).

Definition arrow_join {X : Type} (xs : list X) f a (A : scoped 0 a = true)
    (P : forall x, In x xs -> Arrow (f x) a) : Arrow (join_list (map f xs)) a.
Proof.
  induction xs as [|x xs IH].
  - exists (Leaf RTop [FTop;a]); apply checked_leaf.
    + cbn [closed_seq forallb scoped]; now rewrite A.
    + apply sTop.
  - destruct xs as [|y xs]; [apply P; now left|].
    destruct (P x (or_introl eq_refl)) as [p Cert].
    destruct (IH (fun j J => P j (or_intror J))) as [q Q].
    set (b := dual (f x)).
    set (c := dual (join_list (map f (y::xs)))).
    exists (reorder [FWith b c;a] (intro_with b c p q)).
    apply reorder_correct,(@intro_with_correct b c [a]); now apply certifies_as_perm.
Defined.

Definition arrow_join_entry fs i f (F : nth_error fs i = Some f) (C : closed_seq fs = true) :
  Arrow f (join_list fs) := exist _ (join_inj fs i) (@join_inj_correct fs i f F C).

Definition arrow_mask G root B a s p q (L : local_check G root = true) (C : closed_mask B)
  (P : Arrow p q) : Arrow (raw G ((a,p)::B) s) (raw G ((a,q)::B) s).
Proof.
  destruct P as [t T]. exists (raw_mono G B a p q s t). exact (@raw_mono_correct G root B a p q s t L C T).
Defined.

Definition arrow_nu b c (B : scoped 1 b = true) (P : Arrow c (inst b c)) : Arrow c (FNu b).
Proof. destruct P as [p D]. exists (coind_tree b c p). now apply coind_tree_correct,certifies_as_perm. Defined.

Definition arrow_body b p q (B : scoped 1 b = true) (P : Arrow p q) : Arrow (inst b p) (inst b q).
Proof. destruct P as [w W]. exists (map_inst b p q w); now apply map_inst_correct. Defined.

Section Upper.
Context (G : system) (root : nat) (V : masking -> marked -> formula).
Hypothesis Local : local_check G root = true.
Hypothesis ValueClosed : forall B s, scoped 0 (V B s) = true.
Hypothesis Terminal : upper_terminal G V.
Hypothesis Transfer : transfer_witnesses G V.

Definition build_upper todo B s :
  legal_mark G s -> mask_schedule G todo B -> closed_mask B -> Arrow (V B s) (raw G B s).
Proof.
  revert B s; induction todo as [|a rest IH]; intros B s Start Sched Closed.
  - now apply Terminal.
  - pose proof (schedule_lookup Sched) as [A [Fresh Earlier]].
    pose proof (@binder_order_closed G root a Local A) as Scope.
    assert (Keys : forall d, In d (keys B) -> scoped 0 d = true /\ size_le d a).
    { intros d I. destruct (Earlier d I) as [D L].
      split; [exact (@binder_order_closed G root d Local D)|exact L]. }
    assert (Next : forall p s,
        legal_mark G s -> scoped 0 p = true -> Arrow (V ((a,p)::B) s) (raw G ((a,p)::B) s)).
    { intros p t At P. apply IH; [exact At|now apply next_schedule|now constructor]. }
    assert (Finish : forall p s, legal_mark G s -> scoped 0 p = true ->
          Arrow (mask B a) p ->
          (forall i, In i (body_sites G a) -> Arrow (@upper_shape V B a p i) p) ->
          Arrow (V B s) (raw G ((a,p)::B) s)).
    { intros p t At P Lift Birth. eapply arrow_trans.
      - exact (@Transfer B a rest p t At Sched Closed Lift Birth).
      - exact (@Next p t At P). }
    assert (Sites : forall i, In i (body_sites G a) -> legal_mark G (one_slot i))
      by (intros; now apply (@body_site_legal G root a)).
    assert (Binder : exists b, a = FMu b \/ a = FNu b).
    { apply binder_order_spec in A as [e [_ U]].
      destruct (@unfolded_shape e a U) as [b [g [_ [[F _]|[F _]]]]]; eauto. }
    clear A.
    destruct a as [| | | |id sign|i|a b|a b|a b|a b|b|b];
      try solve [exfalso; destruct Binder as [c [D|D]]; discriminate].
    + assert (M : mask B (FMu b) = FMu (mask B b)) by (cbn [mask]; now rewrite assigned_no_key).
      set (f := mask B b). set (A := FMu f). change (mask B (FMu b) = A) in M.
      assert (F : scoped 1 f = true) by (apply mask_scope; assumption).
      assert (P : scoped 0 A = true) by exact F.
      assert (Same : raw G ((FMu b,A)::B) s = raw G B s) by (rewrite <- M; apply raw_assign_self).
      rewrite <- Same.
      apply (@Finish A s Start P).
      * rewrite M. now apply arrow_id.
      * intros i I. unfold upper_shape; cbn [is_greatest].
        eapply arrow_trans; [exact (@Next A (one_slot i) (Sites i I) P)|].
        rewrite (@masked_body G root B (FMu b) false b A i) by (try reflexivity; assumption).
        exists (snd (unfold_pair A)).
        exact (proj2 (@unfold_pair_correct false f F)).
    + assert (M : mask B (FNu b) = FNu (mask B b)) by (cbn [mask]; now rewrite assigned_no_key).
      set (f := mask B b). set (A := FNu f). change (mask B (FNu b) = A) in M.
      assert (F : scoped 1 f = true) by (apply mask_scope; assumption).
      assert (AClosed : scoped 0 A = true) by exact F.
      set (sites := body_sites G (FNu b)).
      set (ss := A::map (fun i => V B (one_slot i)) sites).
      set (p := join_list ss).
      assert (C : closed_seq ss = true).
      { apply closed_cons; split; [exact AClosed|]. apply closed_forall.
        intros z I. apply in_map_iff in I as [i [<- _]]. apply ValueClosed. }
      assert (P : scoped 0 p = true) by now apply join_list_closed.
      pose proof (@arrow_join_entry ss 0 A eq_refl C) as Lift.
      fold p in Lift.
      assert (L : Arrow (mask B (FNu b)) p) by (now rewrite M).
      assert (Birth : forall i, In i sites -> Arrow (V B (one_slot i)) p).
      { intros i I. unfold p. apply (@arrow_join_entry ss (S (position Nat.eq_dec i sites))); [|exact C].
        unfold ss; cbn [nth_error]. rewrite nth_error_map,position_reads by exact I. reflexivity. }
      assert (Body : Arrow p (inst f p)).
      { set (items := None::map (@Some nat) sites).
        set (part := fun i => match i with None => A | Some i => V B (one_slot i) end).
        assert (ItemFormulas : map part items = ss) by
          (unfold part,items,ss; cbn [map]; now rewrite map_map).
        unfold p at 1. rewrite <- ItemFormulas. apply (@arrow_join _ items part).
        - apply scoped_inst; assumption.
        - intros [i|] I.
          + assert (At : In i sites) by (destruct I as [D|D]; [discriminate|apply in_map_iff in D as [j [[= ->] J]]; exact J]).
            pose proof (@Finish p (one_slot i) (Sites i At) P L Birth) as W.
            rewrite (@masked_body G root B (FNu b) true b p i) in W by (try reflexivity; assumption).
            exact W.
          + eapply arrow_trans.
            * exists (fst (unfold_pair A)); exact (proj1 (@unfold_pair_correct true f F)).
            * apply arrow_body; assumption. }
      pose proof (@arrow_nu f p F Body) as Bound.
      assert (Same : raw G ((FNu b,A)::B) s = raw G B s) by (rewrite <- M; apply raw_assign_self).
      rewrite <- Same. eapply arrow_trans.
      * exact (@Finish p s Start P L Birth).
      * exact (@arrow_mask G root B (FNu b) s p A Local Closed Bound).
Defined.

End Upper.

Print Assumptions build_upper.
