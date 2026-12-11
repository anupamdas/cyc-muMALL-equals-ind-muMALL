(** Verification of the masking induction against the concrete profile and
    transfer operations. The remaining profile bounds are explicit premises. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Equations Edges Substitution EquationTerms ProofBuild CompileEquations
  ParityMonitor MarkedProfiles Transfer MaskingCompiler ProofBuildCorrect
  EquationSolverCorrect EquationBlockCorrect MaskSyntax MaskingSchedule.
Import ListNotations.
Set Implicit Arguments.

Lemma pair_slots_correct fs ps :
  Forall2 (fun f '(a,p) => entailment_permutation a f p) fs ps ->
  certifies_perm (dual (par_list (compare_slots ps))::fs) (pair_slots ps).
Proof.
  induction 1 as [|f [a p] fs ps F H IH].
  - apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
  - destruct ps as [|[b q] ps].
    + inversion H; subst. exact F.
    + change (certifies_perm (FTensor (dual a) (dual (par_list (compare_slots ((b,q)::ps))))::
                  [f]++fs) (intro_tensor (dual a) (dual (par_list (compare_slots ((b,q)::ps))))
                    p (pair_slots ((b,q)::ps)))).
      now apply intro_tensor_correct.
Qed.

Lemma masked_slots_mono B a p q t fs : closed_mask B -> closed_seq fs = true ->
  entailment_certificate p q t ->
  Forall2 (fun f '(x,w) => entailment_permutation x f w)
    (map (mask ((a,q)::B)) fs)
    (map (fun f => (mask ((a,p)::B) f,map_inst (mask_variable B a 0 f) p q t)) fs).
Proof.
  intros C F P; induction fs as [|f fs IH]; [constructor|].
  apply closed_cons in F as [F R]. constructor; [|now apply IH].
  apply certifies_as_perm.
  rewrite <- !(@mask_variable_inst B a f _ C 0 F).
  apply map_inst_correct; [now apply mask_variable_scope|exact P].
Qed.

Theorem raw_mono_correct G root B a P Q s p :
  local_check G root = true -> closed_mask B -> entailment_certificate P Q p ->
  entailment_certificate (raw G ((a,P)::B) s) (raw G ((a,Q)::B) s) (raw_mono G B a P Q s p).
Proof.
  intros L C Pq. unfold raw_mono,entailment_certificate. apply reorder_correct.
  eapply certifies_change; [apply perm_swap|]. unfold raw at 1.
  apply pack_correct. eapply certifies_change; [apply perm_last|].
  pose proof (@masked_slots_mono B a P Q p (selected G s) C (@selected_closed G root s L) Pq) as H.
  pose proof (pair_slots_correct H) as T. unfold compare_slots in T.
  rewrite map_map in T. exact T.
Qed.

Lemma profile_value_closed p :
  (exists rs, solution p = solve rs []) -> forall i, scoped 0 (profile_value p i) = true.
Proof.
  intros [rs S] i; unfold profile_value. rewrite S.
  apply closed_values_env,solve_closed. intro k; reflexivity.
Qed.

Lemma profile_at_closed G root B s i : scoped 0 (profile_value (profile_at G root B s) i) = true.
Proof. apply profile_value_closed. exists (rows (profile_at G root B s)); reflexivity. Qed.

Definition birth_value G root B a P i :=
  profile_value (profile_at G root (if is_greatest a then B else (a,P)::B) (one_slot i)) 0.

Inductive profile_start G root : marked -> Prop :=
| full_start : profile_start G root (whole G root)
| body_start a i : In i (body_sites G a) -> profile_start G root (one_slot i).

Definition terminal_contract G root :=
  forall B s, profile_start G root s -> closed_mask B -> mask_schedule G [] B ->
     entailment_permutation (profile_value (profile_at G root B s) 0)
       (raw G B s) (terminal_bound G root B s).

Definition transfer_contract G root :=
  forall B a rest P s lift births, profile_start G root s -> mask_schedule G (a::rest) B -> closed_mask B ->
     entailment_certificate (mask B a) P lift ->
     (forall i, In i (body_sites G a) -> entailment_certificate (birth_value G root B a P i) P (births i)) ->
     entailment_permutation (profile_value (profile_at G root B s) 0)
       (profile_value (profile_at G root ((a,P)::B) s) 0) (transfer G root B a P s lift births).

Lemma entailment_cut_correct a b c p q :
  entailment_permutation a b p -> entailment_permutation b c q ->
  entailment_permutation a c (cut_on b p q).
Proof.
  intros P Q. apply (@cut_on_correct b [dual a] [c]); [|exact Q].
  eapply certifies_change; [apply perm_swap|exact P].
Qed.

Lemma raw_assign_self G B a s : raw G ((a,mask B a)::B) s = raw G B s.
Proof.
  unfold raw,raw_slots. f_equal. apply map_ext; apply mask_ext_self.
Qed.

Lemma masked_body G root B a ch b P i :
  local_check G root = true -> a = binder ch b ->
  scoped 1 b = true -> closed_mask B ->
  (forall d, In d (keys B) -> scoped 0 d = true /\ size_le d a) ->
  In i (body_sites G a) -> raw G ((a,P)::B) (one_slot i) = inst (mask B b) P.
Proof.
  intros L A D C S I.
  unfold raw,raw_slots. rewrite (@body_sites_selected G root a b i L) by (destruct ch; auto).
  cbn [map par_list]. unfold inst. apply mask_subst_small; auto.
  rewrite A. destruct ch; cbn [binder formula_size]; lia.
Qed.

Lemma get_indexed_key {X} ks (xs : list X) k i v default :
  NoDup ks -> nth_error ks i = Some k -> nth_error xs i = Some v ->
  get default (combine ks xs) k = v.
Proof.
  revert xs i; induction ks as [|j ks IH]; intros [|z xs] [|i] N K V;
    cbn [nth_error] in K,V; try discriminate.
  - inversion K; inversion V; subst. cbn [combine get]. now rewrite Nat.eqb_refl.
  - inversion N as [|? ? F T]; subst. cbn [combine get].
    assert (k <> j) by (intros <-; apply F; now apply nth_error_In in K).
    apply Nat.eqb_neq in H. rewrite H. eapply IH; eauto.
Qed.

Lemma greatest_births G root B a A :
  scoped 0 A = true ->
  let sites := body_sites G a in
  let summands := A::map (fun i => profile_value (profile_at G root B (one_slot i)) 0) sites in
  let P := join_list summands in
  closed_seq summands = true /\
  entailment_certificate A P (join_inj summands 0) /\
  forall i, In i sites ->
    entailment_certificate (profile_value (profile_at G root B (one_slot i)) 0) P
      (at_proof (combine sites (map (join_inj summands) (seq 1 (length sites)))) i).
Proof.
  intros Scope sites ss P.
  assert (C : closed_seq ss = true).
  { apply closed_cons; split; [exact Scope|]. apply closed_forall.
    intros f I. apply in_map_iff in I as [i [<- _]]. apply profile_at_closed. }
  split; [exact C|split].
  - apply join_inj_correct; [reflexivity|exact C].
  - intros i I. apply In_nth_error in I as [j J].
    unfold at_proof. rewrite (@get_indexed_key tree sites _ i j (join_inj ss (S j)) bad_tree).
    + apply join_inj_correct; [|exact C]. unfold ss. cbn [nth_error]. now rewrite nth_error_map,J.
    + unfold sites,body_sites,uniq_nat; apply NoDup_nodup.
    + exact J.
    + rewrite nth_error_map,nth_error_seq.
      assert (L : (j <? length sites) = true).
      { apply Nat.ltb_lt,nth_error_Some. now rewrite J. }
      now rewrite L.
Qed.

Lemma forall2_map_joint {X A B} (R : A -> B -> Prop) (f : X -> A) (g : X -> B) xs :
  (forall x, In x xs -> R (f x) (g x)) -> Forall2 R (map f xs) (map g xs).
Proof.
  induction xs as [|x xs IH]; intro H; constructor.
  - apply H; now left.
  - apply IH. intros y I; apply H; now right.
Qed.

Section UpperBound.
  Variables (G : system) (root_idx : nat).
  Hypothesis Local : local_check G root_idx = true.
  Hypothesis Terminal : terminal_contract G root_idx.
  Hypothesis Transfer : transfer_contract G root_idx.

  Let V B s := profile_value (profile_at G root_idx B s) 0.

  Theorem upper_bound_correct todo B s :
    profile_start G root_idx s -> mask_schedule G todo B -> closed_mask B ->
    entailment_permutation (V B s) (raw G B s) (upper_bound G root_idx todo B s).
  Proof.
    revert B s; induction todo as [|a rest IH]; intros B s Start Sched Closed.
    - cbn [upper_bound]. now apply Terminal.
    - pose proof (schedule_lookup Sched) as [A [Fresh Earlier]].
      pose proof (@binder_order_closed G root_idx a Local A) as Scope.
      assert (Keys : forall d, In d (keys B) -> scoped 0 d = true /\ size_le d a).
      { intros d I. destruct (Earlier d I) as [D L]. split; [now apply (@binder_order_closed G root_idx)|exact L]. }
      assert (Finish : forall P t lift births,
          profile_start G root_idx t ->
          entailment_certificate (mask B a) P lift ->
          (forall i, In i (body_sites G a) -> entailment_certificate
               (birth_value G root_idx B a P i) P (births i)) ->
          entailment_permutation (V B t) (raw G ((a,P)::B) t)
            (cut_on (V ((a,P)::B) t) (transfer G root_idx B a P t lift births)
                 (upper_bound G root_idx rest ((a,P)::B) t))).
      { intros P t lift births At Lift Births. apply entailment_cut_correct.
        - now apply (@Transfer B a rest P t lift births).
        - apply IH; [exact At|now apply next_schedule|]. constructor; [|exact Closed].
          exact (proj2 (entailment_scoped (certifies_as_perm Lift))). }
      apply binder_order_spec in A as [e [_ U]].
      destruct (@unfolded_shape e a U) as [b [g [_ [[-> _]|[-> _]]]]].
      + assert (M : mask B (FMu b) = FMu (mask B b)).
        { cbn [mask]. now rewrite assigned_no_key. }
        set (A := FMu (mask B b)). fold A in M.
        assert (J : scoped 1 (mask B b) = true) by now apply mask_scope.
        assert (C : scoped 0 A = true) by exact J.
        assert (Raw : raw G ((FMu b,A)::B) s = raw G B s).
        { rewrite <- M. apply raw_assign_self. }
        cbn [upper_bound]. rewrite M,<- Raw. unfold A at 1.
        cbn zeta. apply Finish.
        * exact Start.
        * rewrite M. now apply identity_correct.
        * intros i I. unfold birth_value,at_proof; cbn [is_greatest].
          rewrite lookup_tabulate by exact I.
          apply trans_correct.
          -- rewrite <- (@masked_body G root_idx B (FMu b) false b A i) by
                 (try reflexivity; assumption).
             apply IH; [eapply body_start; exact I|now apply next_schedule|now constructor].
          -- apply certifies_as_perm. exact (proj2 (@unfold_pair_correct false (mask B b) J)).
      + assert (M : mask B (FNu b) = FNu (mask B b)).
        { cbn [mask]. now rewrite assigned_no_key. }
        set (A := FNu (mask B b)). fold A in M.
        assert (J : scoped 1 (mask B b) = true) by now apply mask_scope.
        assert (C : scoped 0 A = true) by exact J.
        assert (Raw : raw G ((FNu b,A)::B) s = raw G B s).
        { rewrite <- M. apply raw_assign_self. }
        pose proof (greatest_births G root_idx B (FNu b) A C) as [Cs [Ls Bs]].
        cbn [upper_bound]. rewrite M,<- Raw. unfold A at 1.
        cbn zeta.
        fold V in Cs,Ls,Bs |- *.
        set (sites := body_sites G (FNu b)) in *.
        set (ss := A::map (fun i => V B (one_slot i)) sites) in *.
        set (P := join_list ss) in *.
        set (lift := join_inj ss 0) in *.
        set (birth := at_proof (combine sites (map (join_inj ss) (seq 1 (length sites))))) in *.
        assert (L : entailment_certificate (mask B (FNu b)) P lift) by now rewrite M.
        assert (Birth : forall i, In i sites -> entailment_certificate
                   (birth_value G root_idx B (FNu b) P i) P (birth i)) by exact Bs.
        apply entailment_cut_correct.
        * now apply Finish.
        * apply certifies_as_perm. apply (@raw_mono_correct G root_idx); [exact Local|exact Closed|].
          apply coind_tree_correct; [exact J|].
          apply join_from_correct.
          -- apply scoped_inst; [exact J|now apply join_list_closed].
          -- constructor.
             ++ apply certifies_as_perm,trans_correct.
                ** apply certifies_as_perm. exact (proj1 (@unfold_pair_correct true (mask B b) J)).
                ** apply certifies_as_perm,map_inst_correct; assumption.
             ++ apply forall2_map_joint. intros i I.
                cbn beta.
                lazymatch goal with |- entailment_permutation _ _ ?t =>
                  change (entailment_permutation (V B (one_slot i)) (inst (mask B b) P) t)
                end.
                rewrite <- (@masked_body G root_idx B (FNu b) true b P i) by
                  (try reflexivity; assumption).
                apply Finish; [eapply body_start; exact I|exact L|exact Birth].
  Qed.
End UpperBound.

Lemma select_whole G i : selected G (whole G i) = lhs (equation_at G i).
Proof.
  unfold selected,whole,source_seq; cbn [site slots].
  generalize (lhs (equation_at G i)); intro g.
  apply nth_error_ext. intro k. rewrite nth_error_map,nth_error_seq,Nat.add_0_l.
  destruct (k <? length g) eqn:E; cbn [option_map].
  - apply Nat.ltb_lt in E. destruct (nth_error g k) as [f|] eqn:N.
    + now rewrite (nth_error_nth g k _ N).
    + apply nth_error_None in N; lia.
  - apply Nat.ltb_ge in E. symmetry; now apply nth_error_None.
Qed.

Definition full_contract G i :=
  let p := make_profile G [] (Some true) (whole G i) in
  entailment_permutation FOne (profile_value p 0) (full_bound G p).

Theorem compile_cutfree_assembly G i : local_check G i = true -> binder_order G <> [] ->
  terminal_contract G i -> transfer_contract G i -> full_contract G i ->
  certifies (lhs (equation_at G i)) (compile_cutfree_raw G i).
Proof.
  intros L Nonempty T R F. unfold compile_cutfree_raw. apply reorder_correct.
  set (g := lhs (equation_at G i)).
  set (p := make_profile G [] (Some true) (whole G i)). fold p in F.
  pose proof (@upper_bound_correct G i L T R (binder_order G) [] (whole G i)
                (full_start G i) (initial_schedule G) (Forall_nil _)) as U.
  assert (Raw : raw G [] (whole G i) = par_list g).
  { unfold raw,raw_slots. rewrite select_whole. f_equal.
    transitivity (map (fun f => f) g); [apply map_ext,mask_nil|apply map_id]. }
  rewrite Raw in U.
  assert (Same : profile_at G i [] (whole G i) = p).
  { unfold profile_at,parity_policy. destruct (binder_order G); [contradiction|].
    now destruct (marked_dec (whole G i) (whole G i)); [|contradiction]. }
  rewrite Same in U. fold p.
  assert (C : closed_seq g = true).
  { unfold g. rewrite <- select_whole. exact (@selected_closed G i (whole G i) L). }
  apply certifies_change with (g:=g++[]); [now rewrite app_nil_r|].
  apply unpack_correct; [exact C|].
  apply (@cut_on_correct FOne [] [par_list g]); [|now apply entailment_cut_correct].
  apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
Qed.

Print Assumptions upper_bound_correct.
Print Assumptions compile_cutfree_assembly.
