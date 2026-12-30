(** standard facts about de Bruijn substitution, not specific to this theorem *)

From OmegaTheorem Require Import Definitions.

(* what `rename` uses inside a `λ` *)
Definition rename_in_lam (r : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => 0 | S m => S (r m) end.

(* what `subst` uses inside a `λ` *)
Definition subst_in_lam (f : nat -> term) : nat -> term :=
  fun n => match n with 0 => var 0 | S m => shift (f m) end.

(* what `beta` uses to put `Q` in place of variable `0` *)
Definition single (Q : term) : nat -> term :=
  fun n => match n with 0 => Q | S m => var m end.

Definition injective (r : nat -> nat) : Prop :=
  forall a b, r a = r b -> a = b.

Lemma injective_S : injective S.
Proof. intros a b H. injection H. auto. Qed.

Lemma injective_rename_in_lam r : injective r -> injective (rename_in_lam r).
Proof.
  intros Hr [| a] [| b] H; simpl in H; try discriminate; auto.
Qed.

(* functions that agree everywhere give the same result *)
Lemma rename_ext t : forall r q,
  (forall n, r n = q n) -> rename r t = rename q t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r q H; simpl.
  - now rewrite H.
  - now rewrite (IHs r q H), (IHu r q H).
  - f_equal. apply IHs. intros [| n]; simpl; auto.
Qed.

Lemma subst_ext t : forall f g,
  (forall n, f n = g n) -> subst f t = subst g t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros f g H; simpl.
  - apply H.
  - now rewrite (IHs f g H), (IHu f g H).
  - f_equal. apply IHs. intros [| n]; simpl; [| rewrite H]; reflexivity.
Qed.

(* two in a row are the same as the combined one *)
Lemma rename_rename t : forall r q,
  rename q (rename r t) = rename (fun n => q (r n)) t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r q; simpl.
  - reflexivity.
  - now rewrite IHs, IHu.
  - f_equal. rewrite IHs. apply rename_ext. intros [| n]; reflexivity.
Qed.

Lemma subst_rename t : forall r f,
  subst f (rename r t) = subst (fun n => f (r n)) t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r f; simpl.
  - reflexivity.
  - now rewrite IHs, IHu.
  - f_equal. rewrite IHs. apply subst_ext. intros [| n]; reflexivity.
Qed.

Lemma rename_subst t : forall f r,
  rename r (subst f t) = subst (fun n => rename r (f n)) t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros f r; simpl.
  - reflexivity.
  - now rewrite IHs, IHu.
  - f_equal. rewrite IHs. apply subst_ext. intros [| n]; [reflexivity |].
    unfold shift. rewrite !rename_rename. apply rename_ext. reflexivity.
Qed.

Lemma subst_subst t : forall f g,
  subst g (subst f t) = subst (fun n => subst g (f n)) t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros f g; simpl.
  - reflexivity.
  - now rewrite IHs, IHu.
  - f_equal. rewrite IHs. apply subst_ext. intros [| n]; [reflexivity |].
    unfold shift. rewrite subst_rename, rename_subst. reflexivity.
Qed.

(* replacing every variable by itself changes nothing *)
Lemma subst_var t : forall f, (forall n, f n = var n) -> subst f t = t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros f H; simpl.
  - apply H.
  - now rewrite (IHs f H), (IHu f H).
  - f_equal. apply IHs. intros [| n]; [| rewrite H]; reflexivity.
Qed.

(* `subst` before or after `beta` gives the same term *)
Lemma subst_beta f P Q :
  beta (subst (subst_in_lam f) P) (subst f Q) = subst f (beta P Q).
Proof.
  unfold beta. rewrite !subst_subst. apply subst_ext.
  intros [| n]; simpl; [reflexivity |].
  unfold shift. rewrite subst_rename. apply subst_var. reflexivity.
Qed.

(* a `step` survives `subst` and `rename` *)
Lemma step_subst M N : step M N -> forall f, step (subst f M) (subst f N).
Proof.
  induction 1 as [P Q | P1 P2 _ IH | P1 P2 Q _ IH | P Q1 Q2 _ IH]; intro f.
  - rewrite <- subst_beta. exact (step_beta _ _).
  - apply step_lam. apply IH.
  - apply step_appl. apply IH.
  - apply step_appr. apply IH.
Qed.

Lemma step_rename M N : step M N -> forall r, step (rename r M) (rename r N).
Proof.
  intros H r.
  assert (E : forall t, rename r t = subst (fun n => var (r n)) t).
  { intro t. rewrite <- (subst_var (rename r t) var) by reflexivity.
    apply subst_rename. }
  rewrite !E. apply step_subst. exact H.
Qed.

(** zero or more steps *)
Inductive steps : term -> term -> Prop :=
| steps_refl M     : steps M M
| steps_cons M N K : step M N -> steps N K -> steps M K.

Lemma steps_trans M N K : steps M N -> steps N K -> steps M K.
Proof.
  induction 1 as [M | M M' N Hstep _ IH]; intro H; [exact H |].
  apply (steps_cons M M'); [exact Hstep | apply IH; exact H].
Qed.

(* many steps can be done inside `F` if one can *)
Lemma steps_inside (F : term -> term) :
  (forall M N, step M N -> step (F M) (F N)) ->
  forall M N, steps M N -> steps (F M) (F N).
Proof.
  intros HF M N H.
  induction H as [M | M M' N Hstep _ IH]; [apply steps_refl |].
  apply (steps_cons (F M) (F M')); [apply HF; exact Hstep | exact IH].
Qed.

(* steps in what we substitute become steps in the result, once per copy *)
Lemma steps_subst t : forall f g,
  (forall n, steps (f n) (g n)) -> steps (subst f t) (subst g t).
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros f g H; simpl.
  - apply H.
  - apply (steps_trans _ (app (subst g s) (subst f u))).
    + apply (steps_inside (fun x => app x (subst f u))).
      * intros; now apply step_appl.
      * now apply IHs.
    + apply (steps_inside (fun x => app (subst g s) x)).
      * intros; now apply step_appr.
      * now apply IHu.
  - apply (steps_inside lam).
    + intros; now apply step_lam.
    + apply IHs. intros [| n]; [apply steps_refl |].
      apply (steps_inside shift); [| apply H].
      intros; now apply step_rename.
Qed.
