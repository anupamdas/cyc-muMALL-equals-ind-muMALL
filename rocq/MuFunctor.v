(** Positive functoriality for arbitrary bodies, including nested binders.
    This derives greatest unfolding as a finitary inference. *)
From Coq Require Import List Bool Arith.PeanoNat.
Require Import Kernel Substitution.
Import ListNotations.

(** The derivations used in this construction live in Type. Local side
    conditions stay in Prop and disappear on extraction. *)
Module ProofTerms.
Inductive derives : sequent -> Type :=
| dLeaf {r g} : closed_seq g = true -> step r g [] -> derives g
| dUnary {r g s} : closed_seq g = true -> step r g [s] -> derives s -> derives g
| dBinary {r g s t} : closed_seq g = true -> step r g [s;t] ->
    derives s -> derives t -> derives g.

Fixpoint emit {g} (d : derives g) : tree :=
  match d with
  | @dLeaf r g _ _ => Leaf r g
  | @dUnary r g _ _ _ e => Unary r g (emit e)
  | @dBinary r g _ _ _ _ e f => Binary r g (emit e) (emit f)
  end.

Lemma emit_root g (d : derives g) : root (emit d) = g.
Proof. destruct d; reflexivity. Qed.

Lemma emit_checked g (d : derives g) : check (emit d) = true.
Proof.
  induction d; cbn [emit check]; rewrite ?emit_root, ?IHd, ?IHd1, ?IHd2,
    ?andb_true_r; apply check_local_spec; auto.
Qed.

Fixpoint load_tree (p : tree) : check p = true -> derives (root p).
Proof.
  destruct p as [r g|r g x|r g x y]; cbn [check root]; intro H.
  - apply check_local_spec in H as [C R]. exact (dLeaf C R).
  - apply andb_true_iff in H as [L X]. apply check_local_spec in L as [C R].
    exact (dUnary C R (load_tree x X)).
  - apply andb_true_iff in H as [L P]; apply andb_true_iff in P as [X Y].
    apply check_local_spec in L as [C R]. exact (dBinary C R (load_tree x X) (load_tree y Y)).
Defined.

Definition Ent (a b : formula) : Type := derives [dual a; b].
Lemma deriv_scoped g : derives g -> closed_seq g = true.
Proof. destruct 1; auto. Qed.
Lemma ent_scoped a b : Ent a b -> scoped 0 a = true /\ scoped 0 b = true.
Proof.
  intro H; apply deriv_scoped in H; unfold closed_seq in H; simpl in H.
  rewrite scoped_dual, andb_true_r, andb_true_iff in H; exact H.
Qed.

Lemma local_exchange x a b y :
  derives (x ++ b :: a :: y) -> derives (x ++ a :: b :: y).
Proof.
  intro H. refine (dUnary _ (sEx x y a b) H).
  apply deriv_scoped in H. unfold closed_seq in *. rewrite forallb_app in *.
  cbn [forallb] in *. repeat rewrite andb_true_iff in *; tauto.
Defined.
Lemma flip_head a b g : derives (b::a::g) -> derives (a::b::g).
Proof. exact (local_exchange [] a b g). Defined.

Ltac scope :=
  unfold closed_seq; cbn [forallb scoped];
  repeat rewrite scoped_dual; repeat rewrite andb_true_iff; tauto.

Lemma ent_id a : scoped 0 a = true -> Ent a a.
Proof.
  intro A; unfold Ent. apply flip_head. refine (dLeaf _ (sAx a)); scope.
Defined.

Lemma ent_trans a b c : Ent a b -> Ent b c -> Ent a c.
Proof.
  intros P Q. destruct (ent_scoped _ _ P) as [A B]; destruct (ent_scoped _ _ Q) as [_ C].
  unfold Ent in *. pose proof (sCut [dual a] [c] b B) as L; cbn in L.
  refine (dBinary _ L (flip_head _ _ _ P) Q); scope.
Defined.

Lemma ent_dual a b : Ent a b -> Ent (dual b) (dual a).
Proof. unfold Ent; rewrite dual_involutive; apply flip_head. Defined.

Lemma ent_tensor a b c d :
  Ent a c -> Ent b d -> Ent (FTensor a b) (FTensor c d).
Proof.
  intros P Q. destruct (ent_scoped _ _ P) as [A C]; destruct (ent_scoped _ _ Q) as [B D].
  unfold Ent in *. cbn [dual].
  eapply dUnary; [scope|apply sPar|].
  apply (local_exchange [dual a] (dual b) (FTensor c d) []).
  apply flip_head. pose proof (sTensor [dual a] [dual b] c d) as L; cbn in L.
  refine (dBinary _ L (flip_head _ _ _ P) (flip_head _ _ _ Q)); scope.
Defined.

Lemma ent_par a b c d : Ent a c -> Ent b d -> Ent (FPar a b) (FPar c d).
Proof.
  intros P Q. pose proof (ent_dual _ _ (ent_tensor _ _ _ _
    (ent_dual _ _ P) (ent_dual _ _ Q))) as H.
  cbn [dual] in H; repeat rewrite dual_involutive in H. exact H.
Defined.

Lemma ent_plus a b c d : Ent a c -> Ent b d -> Ent (FPlus a b) (FPlus c d).
Proof.
  intros P Q. destruct (ent_scoped _ _ P) as [A C]; destruct (ent_scoped _ _ Q) as [B D].
  unfold Ent in *. cbn [dual]. eapply dBinary; [scope|apply sWith| |].
  - apply flip_head. refine (dUnary _ (sPlusL [dual a] c d) (flip_head _ _ _ P)); scope.
  - apply flip_head. refine (dUnary _ (sPlusR [dual b] c d) (flip_head _ _ _ Q)); scope.
Defined.

Lemma ent_with a b c d : Ent a c -> Ent b d -> Ent (FWith a b) (FWith c d).
Proof.
  intros P Q. pose proof (ent_dual _ _ (ent_plus _ _ _ _
    (ent_dual _ _ P) (ent_dual _ _ Q))) as H.
  cbn [dual] in H; repeat rewrite dual_involutive in H. exact H.
Defined.

Lemma ent_coind b c :
  scoped 1 b = true -> scoped 0 c = true ->
  Ent c (inst b c) -> Ent c (FNu b).
Proof.
  intros B C H. unfold Ent in *. apply flip_head.
  refine (dBinary _ (sCoind [dual c] b c C) _ _); [scope| |exact H].
  refine (dLeaf _ (sAx c)); scope.
Defined.

Lemma ent_ind b c :
  scoped 1 b = true -> scoped 0 c = true ->
  Ent (inst b c) c -> Ent (FMu b) c.
Proof.
  intros B C H. unfold Ent in *. cbn [dual].
  assert (D : scoped 0 (dual c) = true) by now rewrite scoped_dual.
  refine (dBinary _ (sCoind [c] (dual b) (dual c) D) _ _).
  - scope.
  - now apply (ent_id c).
  - rewrite dual_involutive, <- dual_inst. now apply flip_head.
Defined.

Lemma mu_pref b :
  scoped 1 b = true -> Ent (inst b (FMu b)) (FMu b).
Proof.
  intro B. assert (C : scoped 0 (inst b (FMu b)) = true).
  { now apply scoped_inst. }
  unfold Ent. apply flip_head. eapply dUnary; [scope|apply sMu|].
  refine (dLeaf _ (sAx _)); scope.
Defined.

Lemma nu_post b :
  scoped 1 b = true -> Ent (FNu b) (inst b (FNu b)).
Proof.
  intro B. assert (C : scoped 0 (inst b (FNu b)) = true).
  { now apply scoped_inst. }
  unfold Ent. cbn [dual]. eapply dUnary; [scope|apply sMu|].
  change (derives [inst (dual b) (dual (FNu b)); inst b (FNu b)]).
  rewrite <- dual_inst. now apply (ent_id _).
Defined.

(** An environment always denotes closed formulas. Under a binder, extend
    both endpoint environments with the very same invariant and use identity
    for its freshly bound variable. *)
Theorem positive_env a : forall s t,
  (forall i, scoped 0 (s i) = true) -> (forall i, scoped 0 (t i) = true) ->
  (forall i, Ent (s i) (t i)) ->
  Ent (subst_env 0 s a) (subst_env 0 t a).
Proof.
  induction a; intros s t S T H; cbn [subst_env].
  all: try solve [apply ent_id; reflexivity].
  - rewrite (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l _)), Nat.sub_0_r. exact (H i).
  - apply ent_par; auto.
  - apply ent_tensor; auto.
  - apply ent_plus; auto.
  - apply ent_with; auto.
  - set (b := subst_env 1 s a). set (c := subst_env 1 t a).
    assert (B : scoped 1 b = true) by (unfold b; now apply scoped_env).
    assert (C : scoped 1 c = true) by (unfold c; now apply scoped_env).
    apply ent_ind; [exact B|exact C|].
    eapply ent_trans; [|exact (mu_pref c C)].
    change (Ent (inst (subst_env 1 s a) (FMu c)) (inst (subst_env 1 t a) (FMu c))).
    rewrite !inst_env by assumption.
    apply IHa.
    + intros [|i]; [exact C|apply S].
    + intros [|i]; [exact C|apply T].
    + intros [|i]; [apply ent_id; exact C|apply H].
  - set (b := subst_env 1 s a). set (c := subst_env 1 t a).
    assert (B : scoped 1 b = true) by (unfold b; now apply scoped_env).
    assert (C : scoped 1 c = true) by (unfold c; now apply scoped_env).
    apply ent_coind; [exact C|exact B|].
    eapply ent_trans; [exact (nu_post b B)|].
    change (Ent (inst (subst_env 1 s a) (FNu b)) (inst (subst_env 1 t a) (FNu b))).
    rewrite !inst_env by assumption.
    apply IHa.
    + intros [|i]; [exact B|apply S].
    + intros [|i]; [exact B|apply T].
    + intros [|i]; [apply ent_id; exact B|apply H].
Defined.

Lemma positive_inst b x y : scoped 1 b = true -> Ent x y ->
  Ent (inst b x) (inst b y).
Proof.
  intros B H; destruct (ent_scoped _ _ H) as [X Y].
  rewrite <- (unary_env b x B), <- (unary_env b y B). apply positive_env.
  - intros [|i]; [exact X|reflexivity].
  - intros [|i]; [exact Y|reflexivity].
  - intros [|i]; [exact H|apply ent_id; reflexivity].
Defined.

Theorem nu_pref b : scoped 1 b = true -> Ent (inst b (FNu b)) (FNu b).
Proof.
  intro B. apply ent_coind; [exact B|now apply scoped_inst|].
  now apply positive_inst, nu_post.
Defined.

Theorem fold_terms b g :
  closed_seq (FNu b :: g) = true ->
  derives (inst b (FNu b) :: g) -> derives (FNu b :: g).
Proof.
  intros C H. assert (B : scoped 1 b = true).
  { apply (proj1 (andb_true_iff _ _)) in C. exact (proj1 C). }
  set (a := inst b (FNu b)).
  assert (A : scoped 0 (dual a) = true).
  { rewrite scoped_dual; unfold a. now apply scoped_inst. }
  pose proof (sCut [FNu b] g (dual a) A) as L.
  rewrite dual_involutive in L. cbn [app] in L.
  apply (dBinary C L (nu_pref b B) H).
Defined.

End ProofTerms.

(** Convert a checked unfolding premise into an explicit finite proof.
    The executable computes a proof by structural recursion on the body. *)
Definition try_nu_fold (b : formula) (g : sequent) (p : tree) : option tree.
Proof.
  destruct (Bool.bool_dec (closed_seq (FNu b :: g)) true) as [C|N]; [|exact None].
  destruct (Bool.bool_dec (check p) true) as [V|N]; [|exact None].
  destruct (sequent_dec (root p) (inst b (FNu b) :: g)) as [R|N]; [|exact None].
  refine (Some (ProofTerms.emit (ProofTerms.fold_terms b g C _))).
  rewrite <- R. exact (ProofTerms.load_tree p V).
Defined.

Theorem try_nu_fold_total b g p :
  closed_seq (FNu b :: g) = true -> check p = true -> root p = inst b (FNu b) :: g ->
  exists q, try_nu_fold b g p = Some q /\ root q = FNu b :: g /\ check q = true.
Proof.
  intros C V R. unfold try_nu_fold.
  destruct (Bool.bool_dec (closed_seq (FNu b :: g)) true); [|contradiction].
  destruct (Bool.bool_dec (check p) true); [|contradiction].
  destruct (sequent_dec (root p) (inst b (FNu b) :: g)); [|contradiction].
  eexists; split; [reflexivity|]; split; [apply ProofTerms.emit_root|apply ProofTerms.emit_checked].
Qed.

Theorem nu_fold_admissible b g :
  closed_seq (FNu b :: g) = true ->
  derives (inst b (FNu b) :: g) -> derives (FNu b :: g).
Proof.
  intros C H; apply check_complete in H as [p [R V]].
  destruct (try_nu_fold_total b g p C V R) as [q [_ [G K]]].
  rewrite <- G; now apply check_sound.
Qed.

Print Assumptions ProofTerms.positive_env.
Print Assumptions try_nu_fold_total.
Print Assumptions nu_fold_admissible.
