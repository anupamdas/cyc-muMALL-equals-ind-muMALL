(** Contracts for the concrete proof-producing sequent operations. *)
From Coq Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Require Import Kernel Substitution EquationTerms ProofBuild CompileEquations.
Import ListNotations.
Set Implicit Arguments.

Definition certifies (g : sequent) (p : tree) :=
  root p = g /\ check p = true.

Definition certifies_perm (g : sequent) (p : tree) :=
  Permutation (root p) g /\ check p = true.

Lemma certifies_as_perm g p : certifies g p -> certifies_perm g p.
Proof. intros [<- C]; split; auto. Qed.

Lemma certifies_change g h p :
  Permutation g h -> certifies_perm g p -> certifies_perm h p.
Proof. intros E [P C]; split; [now transitivity g|exact C]. Qed.

Lemma closed_cons a g : closed_seq (a::g) = true <->
  scoped 0 a = true /\ closed_seq g = true.
Proof. apply andb_true_iff. Qed.

Lemma closed_append g h : closed_seq (g++h) = true <->
  closed_seq g = true /\ closed_seq h = true.
Proof. unfold closed_seq; now rewrite forallb_app,andb_true_iff. Qed.

Lemma closed_forall g : closed_seq g = true <->
  forall a, In a g -> scoped 0 a = true.
Proof. apply forallb_forall. Qed.

Lemma closed_perm g h :
  Permutation g h -> closed_seq g = true -> closed_seq h = true.
Proof.
  rewrite !closed_forall. intros E C a I.
  apply C. exact (@Permutation_in _ h g a (Permutation_sym E) I).
Qed.

Lemma tree_closed p : check p = true -> closed_seq (root p) = true.
Proof.
  destruct p; cbn [check root]; intros H;
    repeat match type of H with (_ && _) = true => apply andb_true_iff in H as [H _] end;
    apply check_local_spec in H; exact (proj1 H).
Qed.

Lemma certifies_perm_closed g p :
  certifies_perm g p -> closed_seq g = true.
Proof. intros [E C]. eapply closed_perm; eauto using tree_closed. Qed.

Lemma checked_leaf r g : closed_seq g = true -> step r g [] ->
  certifies g (Leaf r g).
Proof. intros C S; split; [reflexivity|]. apply check_local_spec; auto. Qed.

Lemma checked_unary r g p h :
  closed_seq g = true -> step r g [h] -> certifies h p ->
  certifies g (Unary r g p).
Proof.
  intros C R [E T]; split; [reflexivity|].
  cbn [check]. rewrite E,T,andb_true_r. now apply check_local_spec.
Qed.

Lemma checked_binary r g p q h k :
  closed_seq g = true -> step r g [h;k] -> certifies h p -> certifies k q ->
  certifies g (Binary r g p q).
Proof.
  intros C R [E T] [F U]; split; [reflexivity|].
  cbn [check]. rewrite E,F,T,U,andb_true_r. now apply check_local_spec.
Qed.

Lemma formula_eqb_refl a : formula_eqb a a = true.
Proof. now apply formula_eqb_spec. Qed.

Lemma seek_split a g : In a g ->
  exists l r, g = l ++ a::r /\ seek a g = Some (length l).
Proof.
  induction g as [|b g IH]; [contradiction|]. cbn [seek].
  destruct (formula_eqb a b) eqn:E.
  - apply formula_eqb_spec in E as <-. intros _. now exists [],g.
  - intros [H|H].
    + subst b. now rewrite formula_eqb_refl in E.
    + destruct (IH H) as [l [r [G S]]].
      exists (b::l),r. cbn. now rewrite S,G.
Qed.

Lemma erase_split a g : In a g ->
  Permutation g (a :: erase a g).
Proof.
  induction g as [|b g IH]; [contradiction|]. cbn [erase].
  destruct (formula_eqb a b) eqn:E; intro H.
  - apply formula_eqb_spec in E as ->. reflexivity.
  - destruct H as [<-|H]; [now rewrite formula_eqb_refl in E|].
    transitivity (b::a::erase a g); [now constructor; apply IH|apply perm_swap].
Qed.

Lemma erase_residual a g h : Permutation g (a::h) ->
  Permutation (erase a g) h.
Proof.
  intro E; apply Permutation_cons_inv with (a:=a).
  transitivity g; [symmetry; apply erase_split|exact E].
  eapply Permutation_in; [symmetry; exact E|now left].
Qed.

Lemma erase_all_residual a g h : Permutation g (a++h) ->
  Permutation (erase_all a g) h.
Proof.
  revert g; induction a as [|b a IH]; cbn; auto.
  intros g E; apply IH,erase_residual,E.
Qed.

Lemma pull_correct g l a r p : certifies (g++l++a::r) p ->
  certifies (g++a::l++r) (pull (length g) (length l) p).
Proof.
  revert r p; induction l using rev_ind; intros r p H.
  - exact H.
  - replace (length (l++[x])) with (S (length l)) by (rewrite length_app; cbn; lia).
    cbn [pull].
    assert (E : root p = (g++l)++x::a::r).
    { rewrite (proj1 H), <- !app_assoc. reflexivity. }
    replace (length g + length l) with (length (g++l)) by now rewrite length_app.
    rewrite E,adjacent_at.
    assert (C : certifies (g++l++a::x::r)
                  (Unary (REx (length (g++l))) ((g++l)++a::x::r) p)).
    {
      rewrite app_assoc. apply checked_unary with (h:=(g++l)++x::a::r).
      - eapply closed_perm; [apply Permutation_app_head,perm_swap|].
        rewrite <- E; exact (tree_closed p (proj2 H)).
      - apply sEx.
      - exact (conj E (proj2 H)).
    }
    rewrite <- app_assoc. now apply IHl.
Qed.

Lemma reorder_from_correct want g s p :
  Permutation s want -> certifies (g++s) p ->
  certifies (g++want) (reorder_from (length g) want p).
Proof.
  revert g s p; induction want as [|a want IH]; intros g s p E C.
  - apply Permutation_sym in E; apply Permutation_nil in E as ->; exact C.
  - assert (I : In a s) by (eapply Permutation_in; [symmetry; exact E|now left]).
    destruct (seek_split a s I) as (l&r&->&K).
    cbn [reorder_from].
    rewrite (proj1 C),split_rest,K.
    assert (P : Permutation (l++r) want).
    { apply Permutation_cons_inv with (a:=a).
      transitivity (l++a::r); [apply Permutation_middle|exact E]. }
    replace (S (length g)) with (length (g++[a])) by (rewrite length_app; cbn; lia).
    change (certifies (g++[a]++want)
             (reorder_from (length (g++[a])) want (pull (length g) (length l) p))).
    rewrite app_assoc. apply IH with (s:=l++r); [exact P|].
    rewrite <- app_assoc. exact (@pull_correct g l a r p C).
Qed.

Theorem reorder_correct g p :
  certifies_perm g p -> certifies g (reorder g p).
Proof.
  intros [P C]. unfold reorder.
  destruct (sequent_eqb g (root p)) eqn:E.
  - apply sequent_eqb_spec in E as ->. now split.
  - pose proof (@reorder_from_correct g [] (root p) p P (conj eq_refl C)) as R.
    cbn in R.
    unfold certifies in R. rewrite (proj1 R).
    now rewrite (proj2 (sequent_eqb_spec g g) eq_refl).
Qed.

Lemma intro_bot_correct g p :
  certifies_perm g p -> certifies_perm (FBot::g) (intro_bot p).
Proof.
  intros [P C]. apply certifies_change with (g:=FBot::root p); [now constructor|].
  apply certifies_as_perm. apply checked_unary with (h:=root p).
  - apply tree_closed,C.
  - apply sBot.
  - now split.
Qed.

Lemma intro_par_correct a b g p :
  certifies_perm (a::b::g) p -> certifies_perm (FPar a b::g) (intro_par a b p).
Proof.
  intro H. unfold intro_par. set (s:=erase_all [a;b] (root p)).
  assert (E : Permutation s g) by (apply (erase_all_residual [a;b]); exact (proj1 H)).
  assert (P : certifies (a::b::s) (reorder (a::b::s) p)).
  { apply reorder_correct. eapply certifies_change; [do 2 constructor; symmetry; exact E|exact H]. }
  assert (C : closed_seq (a::b::s) = true).
  { exact (certifies_perm_closed (certifies_as_perm P)). }
  apply certifies_change with (g:=FPar a b::s); [now constructor|].
  apply certifies_as_perm. eapply checked_unary; [|apply sPar|exact P].
  apply closed_cons in C as [A C]. apply closed_cons in C as [B C].
  apply closed_cons; split; [cbn; now rewrite A,B|exact C].
Qed.

Lemma intro_tensor_correct a b g h p q :
  certifies_perm (a::g) p -> certifies_perm (b::h) q ->
  certifies_perm (FTensor a b::g++h) (intro_tensor a b p q).
Proof.
  intros P Q. unfold intro_tensor.
  set (s := erase a (root p)); set (t := erase b (root q)).
  assert (S : Permutation s g) by (apply erase_residual; exact (proj1 P)).
  assert (T : Permutation t h) by (apply erase_residual; exact (proj1 Q)).
  assert (A : certifies (a::s) (reorder (a::s) p)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact S|exact P]. }
  assert (B : certifies (b::t) (reorder (b::t) q)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact T|exact Q]. }
  apply certifies_change with (g:=FTensor a b::s++t);
    [constructor; now apply Permutation_app|].
  apply certifies_as_perm. eapply checked_binary; [|apply sTensor|exact A|exact B].
  pose proof (certifies_perm_closed (certifies_as_perm A)) as CA.
  pose proof (certifies_perm_closed (certifies_as_perm B)) as CB.
  apply closed_cons in CA as [CA CS]; apply closed_cons in CB as [CB CT].
  apply closed_cons; split; [cbn; now rewrite CA,CB|now apply closed_append].
Qed.

Lemma intro_with_correct a b g p q :
  certifies_perm (a::g) p -> certifies_perm (b::g) q ->
  certifies_perm (FWith a b::g) (intro_with a b p q).
Proof.
  intros P Q. unfold intro_with.
  set (s := erase a (root p)).
  assert (S : Permutation s g) by (apply erase_residual; exact (proj1 P)).
  assert (A : certifies (a::s) (reorder (a::s) p)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact S|exact P]. }
  assert (B : certifies (b::s) (reorder (b::s) q)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact S|exact Q]. }
  apply certifies_change with (g:=FWith a b::s); [now constructor|].
  apply certifies_as_perm. eapply checked_binary; [|apply sWith|exact A|exact B].
  pose proof (certifies_perm_closed (certifies_as_perm A)) as CA.
  pose proof (certifies_perm_closed (certifies_as_perm B)) as CB.
  apply closed_cons in CA as [CA CS]; apply closed_cons in CB as [CB CT].
  apply closed_cons; split; [cbn; now rewrite CA,CB|exact CS].
Qed.

Lemma intro_plus_correct (l : bool) a b g p :
  scoped 0 a = true -> scoped 0 b = true ->
  certifies_perm ((if l then a else b)::g) p ->
  certifies_perm (FPlus a b::g) (intro_plus l a b p).
Proof.
  intros A B P. unfold intro_plus.
  set (x := if l then a else b) in *.
  set (s := erase x (root p)).
  assert (S : Permutation s g) by (apply erase_residual; exact (proj1 P)).
  assert (C : certifies (x::s) (reorder (x::s) p)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact S|exact P]. }
  apply certifies_change with (g:=FPlus a b::s); [now constructor|].
  apply certifies_as_perm. eapply checked_unary; [| |exact C].
  - apply closed_cons; split; [cbn; now rewrite A,B|].
    pose proof (certifies_perm_closed (certifies_as_perm C)) as T.
    now apply closed_cons in T as [_ T].
  - unfold x. destruct l; constructor.
Qed.

Lemma cut_on_correct a g h p q :
  certifies_perm (a::g) p -> certifies_perm (dual a::h) q ->
  certifies_perm (g++h) (cut_on a p q).
Proof.
  intros P Q. unfold cut_on.
  set (s:=erase a (root p)); set (t:=erase (dual a) (root q)).
  assert (S : Permutation s g) by (apply erase_residual; exact (proj1 P)).
  assert (T : Permutation t h) by (apply erase_residual; exact (proj1 Q)).
  assert (A : certifies (a::s) (reorder (a::s) p)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact S|exact P]. }
  assert (B : certifies (dual a::t) (reorder (dual a::t) q)).
  { apply reorder_correct. eapply certifies_change; [constructor; symmetry; exact T|exact Q]. }
  pose proof (certifies_perm_closed (certifies_as_perm A)) as CA.
  pose proof (certifies_perm_closed (certifies_as_perm B)) as CB.
  apply closed_cons in CA as [CA CS]; apply closed_cons in CB as [CB CT].
  apply certifies_change with (g:=s++t); [now apply Permutation_app|].
  apply certifies_as_perm. eapply checked_binary; [now apply closed_append|now apply sCut|exact A|exact B].
Qed.

Lemma identity_correct a :
  scoped 0 a = true -> certifies [dual a;a] (identity_on a).
Proof.
  intros C. apply checked_leaf.
  - unfold closed_seq; cbn [forallb]; now rewrite scoped_dual,C.
  - rewrite <- (dual_involutive a) at 2. apply sAx.
Qed.

Lemma formula_in_certified g p a :
  In a g -> certifies_perm g p -> scoped 0 a = true.
Proof. intros I H. exact ((proj1 (closed_forall g) (certifies_perm_closed H)) a I). Qed.

Lemma pack_correct xs g p : certifies_perm (xs++g) p ->
  certifies_perm (par_list xs::g) (pack xs p).
Proof.
  revert g; induction xs as [|a xs IH]; intros g C.
  - apply intro_bot_correct,C.
  - destruct xs as [|b xs].
    + cbn [pack par_list]. set (s := erase a (root p)).
      assert (P : Permutation s g).
      { apply erase_residual; exact (proj1 C). }
      apply certifies_change with (g:=a::s); [now constructor|].
      apply certifies_as_perm,reorder_correct.
      eapply certifies_change; [constructor; symmetry; exact P|exact C].
    + cbn [pack par_list]. apply intro_par_correct.
      eapply certifies_change; [apply perm_swap|].
      apply (IH (a::g)).
      eapply certifies_change; [apply Permutation_middle|exact C].
Qed.

Lemma par_list_closed xs : closed_seq xs = true -> scoped 0 (par_list xs) = true.
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  intros H. apply closed_cons in H as [A S].
  destruct xs; [exact A|].
  change (scoped 0 a && scoped 0 (par_list (f::xs)) = true).
  now rewrite A,(IH S).
Qed.

Lemma par_identity_correct xs : closed_seq xs = true ->
  certifies_perm (dual (par_list xs)::xs) (par_identity xs).
Proof.
  induction xs as [|a xs IH].
  - intro C; apply certifies_as_perm,checked_leaf; [reflexivity|apply sOne].
  - intro C. apply closed_cons in C as [A C].
    destruct xs as [|b xs]; [apply certifies_as_perm,identity_correct,A|].
    change (certifies_perm
      (FTensor (dual a) (dual (par_list (b::xs)))::a::b::xs)
      (intro_tensor (dual a) (dual (par_list (b::xs))) (identity_on a) (par_identity (b::xs)))).
    apply (@intro_tensor_correct _ _ [a] (b::xs)).
    + apply certifies_as_perm,identity_correct,A.
    + apply IH,C.
Qed.

Lemma unpack_correct xs g p :
  closed_seq xs = true -> certifies_perm (par_list xs::g) p ->
  certifies_perm (xs++g) (unpack xs p).
Proof.
  intros C P. unfold unpack. eapply certifies_change; [apply Permutation_app_comm|].
  apply cut_on_correct with (a:=par_list xs); [exact P|now apply par_identity_correct].
Qed.

Lemma trans_correct a b c p q :
  certifies_perm [dual a;b] p -> certifies_perm [dual b;c] q ->
  certifies [dual a;c] (trans a b c p q).
Proof.
  intros P Q; unfold trans. apply reorder_correct.
  change (certifies_perm ([dual a]++[c]) (cut_on b p q)).
  apply cut_on_correct; [eapply certifies_change; [apply perm_swap|exact P]|exact Q].
Qed.

Lemma perm_last (a : formula) g : Permutation (a::g) (g++[a]).
Proof. rewrite <- (app_nil_r g) at 1. apply Permutation_middle. Qed.

Lemma rewrite_context_correct a b g p w :
  certifies_perm (a::g) p -> certifies_perm [dual a;b] w ->
  certifies_perm (b::g) (rewrite_context a b p w).
Proof.
  intros P W. unfold rewrite_context.
  apply certifies_change with (g:=g++[b]).
  { symmetry. rewrite <- (app_nil_r g) at 1. apply Permutation_middle. }
  apply cut_on_correct; [exact P|apply certifies_as_perm,reorder_correct,W].
Qed.

Definition entailment_certificate a b p := certifies [dual a;b] p.
Definition entailment_permutation a b p := certifies_perm [dual a;b] p.

Lemma entailment_scoped a b p :
  entailment_permutation a b p -> scoped 0 a = true /\ scoped 0 b = true.
Proof.
  intro P. pose proof (certifies_perm_closed P) as C.
  apply closed_cons in C as [A C]. apply closed_cons in C as [B _].
  rewrite scoped_dual in A; auto.
Qed.

Lemma ent_tensor_tree_correct a b c d p q :
  entailment_permutation a c p -> entailment_permutation b d q ->
  entailment_certificate (FTensor a b) (FTensor c d) (ent_tensor_tree a b c d p q).
Proof.
  intros P Q. unfold entailment_certificate,ent_tensor_tree. cbn [dual].
  apply reorder_correct. apply intro_par_correct.
  eapply certifies_change; [exact (perm_last (FTensor c d) [dual a;dual b])|].
  apply (@intro_tensor_correct _ _ [dual a] [dual b]).
  - eapply certifies_change; [apply perm_swap|exact P].
  - eapply certifies_change; [apply perm_swap|exact Q].
Qed.

Lemma ent_par_tree_correct a b c d p q :
  entailment_permutation a c p -> entailment_permutation b d q ->
  entailment_certificate (FPar a b) (FPar c d) (ent_par_tree a b c d p q).
Proof.
  intros P Q. unfold entailment_certificate,ent_par_tree. cbn [dual].
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply intro_par_correct.
  eapply certifies_change; [exact (perm_last (FTensor (dual a) (dual b)) [c;d])|].
  apply (@intro_tensor_correct _ _ [c] [d]); assumption.
Qed.

Lemma ent_plus_tree_correct a b c d p q :
  entailment_permutation a c p -> entailment_permutation b d q ->
  entailment_certificate (FPlus a b) (FPlus c d) (ent_plus_tree a b c d p q).
Proof.
  intros P Q. pose proof (entailment_scoped P) as [_ C].
  pose proof (entailment_scoped Q) as [_ D].
  unfold entailment_certificate,ent_plus_tree. cbn [dual].
  apply reorder_correct,intro_with_correct.
  - eapply certifies_change; [apply perm_swap|].
    apply (intro_plus_correct true); auto. eapply certifies_change; [apply perm_swap|exact P].
  - eapply certifies_change; [apply perm_swap|].
    apply (intro_plus_correct false); auto. eapply certifies_change; [apply perm_swap|exact Q].
Qed.

Lemma ent_with_tree_correct a b c d p q :
  entailment_permutation a c p -> entailment_permutation b d q ->
  entailment_certificate (FWith a b) (FWith c d) (ent_with_tree a b c d p q).
Proof.
  intros P Q. pose proof (entailment_scoped P) as [A _].
  pose proof (entailment_scoped Q) as [B _].
  rewrite <- (scoped_dual 0 a) in A; rewrite <- (scoped_dual 0 b) in B.
  unfold entailment_certificate,ent_with_tree. cbn [dual].
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply intro_with_correct.
  - eapply certifies_change; [apply perm_swap|]. now apply (intro_plus_correct true).
  - eapply certifies_change; [apply perm_swap|]. now apply (intro_plus_correct false).
Qed.

Lemma coind_tree_correct body c p :
  scoped 1 body = true -> entailment_permutation c (inst body c) p ->
  entailment_certificate c (FNu body) (coind_tree body c p).
Proof.
  intros C P. pose proof (entailment_scoped P) as [S I].
  unfold entailment_certificate,coind_tree.
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply certifies_as_perm. eapply checked_binary.
  - unfold closed_seq; cbn [scoped forallb]. now rewrite scoped_dual,C,S.
  - now apply sCoind.
  - apply checked_leaf; [unfold closed_seq; cbn; now rewrite scoped_dual,S|apply sAx].
  - apply reorder_correct,P.
Qed.

Lemma ind_tree_correct body c p :
  scoped 1 body = true -> entailment_permutation (inst body c) c p ->
  entailment_certificate (FMu body) c (ind_tree body c p).
Proof.
  intros C P. pose proof (entailment_scoped P) as [_ S].
  unfold entailment_certificate,ind_tree. cbn [dual].
  eapply checked_binary.
  - unfold closed_seq; cbn [scoped forallb]; now rewrite scoped_dual,C,S.
  - apply sCoind. now rewrite scoped_dual.
  - apply identity_correct,S.
  - rewrite dual_involutive. apply reorder_correct. rewrite <- dual_inst.
    eapply certifies_change; [apply perm_swap|exact P].
Qed.

Lemma mu_in_tree_correct b : scoped 1 b = true ->
  entailment_certificate (inst b (FMu b)) (FMu b) (mu_in_tree b).
Proof.
  intro B; unfold entailment_certificate,mu_in_tree.
  set (a:=FMu b); set (v:=inst b a).
  assert (A : scoped 0 a = true) by exact B.
  assert (V : scoped 0 v = true) by now apply scoped_inst.
  apply reorder_correct. eapply certifies_change; [apply perm_swap|].
  apply certifies_as_perm. eapply checked_unary; [|apply sMu|].
  - unfold closed_seq; cbn [forallb]; now rewrite A,scoped_dual,V.
  - apply checked_leaf; [unfold closed_seq; cbn [forallb]; now rewrite scoped_dual,V|apply sAx].
Qed.

Lemma nu_out_tree_correct b : scoped 1 b = true ->
  entailment_certificate (FNu b) (inst b (FNu b)) (nu_out_tree b).
Proof.
  intro B; unfold entailment_certificate,nu_out_tree.
  set (a:=FNu b); set (v:=inst b a).
  assert (A : scoped 0 a = true) by exact B.
  assert (V : scoped 0 v = true) by now apply scoped_inst.
  eapply checked_unary with (h:=[dual v;v]).
  - unfold closed_seq; cbn [forallb]; now rewrite scoped_dual,A,V.
  - change (step RMu (FMu (dual b)::[v]) [dual v::[v]]).
    unfold v,a. rewrite dual_inst. apply sMu.
  - apply identity_correct,V.
Qed.

Lemma eval_var s i : eval s (FVar i) = s i.
Proof.
  unfold eval; cbn [subst_env].
  assert (E : (i <? 0) = false) by (apply Nat.ltb_ge; lia).
  now rewrite E,Nat.sub_0_r.
Qed.

Lemma closed_consenv a e : scoped 0 a = true -> closed_env e ->
  closed_env (consenv a e).
Proof. intros A E [|i]; [exact A|apply E]. Qed.

Lemma map_ent_equal f s t :
  closed_env s -> eval s f = eval t f ->
  entailment_certificate (eval s f) (eval t f) (identity_on (eval s f)).
Proof. intros C <-; apply identity_correct,scoped_env,C. Qed.

Theorem map_ent_correct f : forall s t w,
  closed_env s -> closed_env t ->
  (forall i, uses i f = true -> entailment_certificate (s i) (t i) (w i)) ->
  entailment_certificate (eval s f) (eval t f) (map_ent f s t w).
Proof.
  induction f; intros s t w CS CT W; cbn [map_ent];
    destruct (formula_eqb (eval s _) (eval t _)) eqn:E;
    try solve [apply map_ent_equal; [exact CS|now apply formula_eqb_spec]].
  - now apply map_ent_equal.
  - rewrite !eval_var. apply W. apply Nat.eqb_refl.
  - apply ent_par_tree_correct;
    apply certifies_as_perm; [apply IHf1|apply IHf2]; try assumption;
    intros j J; apply W; cbn [uses]; now rewrite J,?orb_true_r.
  - apply ent_tensor_tree_correct;
    apply certifies_as_perm; [apply IHf1|apply IHf2]; try assumption;
    intros j J; apply W; cbn [uses]; now rewrite J,?orb_true_r.
  - apply ent_plus_tree_correct;
    apply certifies_as_perm; [apply IHf1|apply IHf2]; try assumption;
    intros j J; apply W; cbn [uses]; now rewrite J,?orb_true_r.
  - apply ent_with_tree_correct;
    apply certifies_as_perm; [apply IHf1|apply IHf2]; try assumption;
    intros j J; apply W; cbn [uses]; now rewrite J,?orb_true_r.
  - set (gs:=subst_env 1 s f); set (gt:=subst_env 1 t f).
    set (c:=FMu gt).
    assert (A : scoped 1 gs = true) by (apply scoped_env,CS).
    assert (B : scoped 1 gt = true) by (apply scoped_env,CT).
    change (eval s (FMu f)) with (FMu gs). change (eval t (FMu f)) with c.
    apply ind_tree_correct; [exact A|].
    apply certifies_as_perm,trans_correct.
    + apply certifies_as_perm. unfold gs,gt. rewrite !eval_binder_body by assumption.
      apply IHf; try (apply closed_consenv; assumption).
      intros [|i] J; [apply identity_correct,B|now apply W].
    + apply certifies_as_perm,mu_in_tree_correct,B.
  - set (gs:=subst_env 1 s f); set (gt:=subst_env 1 t f).
    set (c:=FNu gs).
    assert (A : scoped 1 gs = true) by (apply scoped_env,CS).
    assert (B : scoped 1 gt = true) by (apply scoped_env,CT).
    change (eval s (FNu f)) with c. change (eval t (FNu f)) with (FNu gt).
    apply coind_tree_correct; [exact B|].
    apply certifies_as_perm,trans_correct.
    + apply certifies_as_perm,nu_out_tree_correct,A.
    + apply certifies_as_perm. unfold gs,gt. rewrite !eval_binder_body by assumption.
      apply IHf; try (apply closed_consenv; assumption).
      intros [|i] J; [apply identity_correct,A|now apply W].
Qed.

Lemma map_inst_correct b a c p :
  scoped 1 b = true -> entailment_certificate a c p ->
  entailment_certificate (inst b a) (inst b c) (map_inst b a c p).
Proof.
  intros B P. pose proof (entailment_scoped (certifies_as_perm P)) as [A C].
  unfold map_inst.
  rewrite <- !unary_env by exact B.
  apply map_ent_correct; try (apply closed_consenv; [assumption|intro i; reflexivity]).
  intros [|i] _; [exact P|apply identity_correct; reflexivity].
Qed.

Lemma unfold_pair_correct (greatest : bool) b :
  scoped 1 b = true ->
  let a := binder greatest b in let v := inst b a in
  entailment_certificate a v (fst (unfold_pair a)) /\
  entailment_certificate v a (snd (unfold_pair a)).
Proof.
  intro B; destruct greatest; cbn [binder unfold_pair fst snd].
  - split; [apply nu_out_tree_correct,B|].
    apply coind_tree_correct; [exact B|].
    apply certifies_as_perm,map_inst_correct; auto using nu_out_tree_correct.
  - split; [|apply mu_in_tree_correct,B].
    apply ind_tree_correct; [exact B|].
    apply certifies_as_perm,map_inst_correct; auto using mu_in_tree_correct.
Qed.

Lemma join_list_closed fs : closed_seq fs = true -> scoped 0 (join_list fs) = true.
Proof.
  induction fs as [|a fs IH]; [reflexivity|]. intro C.
  apply closed_cons in C as [A C].
  destruct fs; [exact A|].
  change (scoped 0 a && scoped 0 (join_list (f::fs)) = true).
  now rewrite A,(IH C).
Qed.

Lemma meet_list_closed fs : closed_seq fs = true -> scoped 0 (meet_list fs) = true.
Proof.
  induction fs as [|a fs IH]; [reflexivity|]. intro C.
  apply closed_cons in C as [A C].
  destruct fs; [exact A|].
  change (scoped 0 a && scoped 0 (meet_list (f::fs)) = true).
  now rewrite A,(IH C).
Qed.

Lemma closed_duals fs : closed_seq (map dual fs) = closed_seq fs.
Proof.
  unfold closed_seq; induction fs as [|b fs IH]; cbn [map forallb]; auto.
  now rewrite scoped_dual,IH.
Qed.

Lemma dual_meet fs : dual (meet_list fs) = join_list (map dual fs).
Proof.
  induction fs as [|a fs IH]; [reflexivity|].
  destruct fs; cbn [meet_list dual map join_list] in *; congruence.
Qed.

Lemma dual_join fs : dual (join_list fs) = meet_list (map dual fs).
Proof.
  induction fs as [|a fs IH]; [reflexivity|].
  destruct fs; cbn [meet_list dual map join_list] in *; congruence.
Qed.

Lemma join_inj_correct fs i a :
  nth_error fs i = Some a -> closed_seq fs = true ->
  entailment_certificate a (join_list fs) (join_inj fs i).
Proof.
  revert i a; induction fs as [|b fs IH]; intros i a N C;
    [destruct i; discriminate|].
  apply closed_cons in C as [B C].
  destruct fs as [|c fs].
  - destruct i as [|i].
    + inversion N; subst. apply identity_correct,B.
    + destruct i; discriminate.
  -
    cbn [join_inj join_list].
    assert (K : scoped 0 (join_list (c::fs)) = true) by now apply join_list_closed.
    destruct i.
    + inversion N; subst. apply reorder_correct.
      eapply certifies_change; [apply perm_swap|].
      apply intro_plus_correct; auto.
      eapply certifies_change; [apply perm_swap|].
      now apply certifies_as_perm,identity_correct.
    + cbn [nth_error] in N.
      assert (E : nth i (c::fs) FZero = a) by now apply nth_error_nth.
      rewrite E. apply reorder_correct.
      eapply certifies_change; [apply perm_swap|].
      apply intro_plus_correct; auto.
      eapply certifies_change; [apply perm_swap|].
      now apply certifies_as_perm,IH.
Qed.

Lemma meet_proj_correct fs i a :
  nth_error fs i = Some a -> closed_seq fs = true ->
  entailment_certificate (meet_list fs) a (meet_proj fs i).
Proof.
  intros N C. unfold meet_proj.
  assert (E : nth i fs FTop = a) by now apply nth_error_nth.
  rewrite E. apply reorder_correct.
  rewrite dual_meet.
  eapply certifies_change; [apply perm_swap|].
  rewrite <- (dual_involutive a) at 1.
  apply certifies_as_perm,join_inj_correct.
  - now rewrite nth_error_map,N.
  - now rewrite closed_duals.
Qed.

Lemma meet_into_correct a fs ps :
  scoped 0 a = true ->
  Forall2 (fun b t => entailment_permutation a b t) fs ps ->
  entailment_permutation a (meet_list fs) (meet_into a fs ps).
Proof.
  intro A; induction 1 as [|b p bs ps H R IH].
  - eapply certifies_change; [apply perm_swap|].
    apply certifies_as_perm,checked_leaf.
    + unfold closed_seq; cbn [forallb scoped]; now rewrite scoped_dual,A.
    + apply sTop.
  - destruct bs; [exact H|].
    cbn [meet_into meet_list]; apply certifies_as_perm,reorder_correct.
    eapply certifies_change; [apply perm_swap|].
    apply intro_with_correct;
      eapply certifies_change; [apply perm_swap|exact H|apply perm_swap|exact IH].
Qed.

Lemma join_from_correct fs a ps :
  scoped 0 a = true ->
  Forall2 (fun b t => entailment_permutation b a t) fs ps ->
  entailment_permutation (join_list fs) a (join_from fs a ps).
Proof.
  intro A; induction 1 as [|b p bs ps H R IH].
  - apply certifies_as_perm,checked_leaf.
    + unfold closed_seq; cbn [forallb scoped dual]; now rewrite A.
    + apply sTop.
  - destruct bs; [exact H|].
    cbn [join_from join_list dual]. now apply intro_with_correct.
Qed.

Print Assumptions reorder_correct.
Print Assumptions map_ent_correct.
Print Assumptions unfold_pair_correct.
