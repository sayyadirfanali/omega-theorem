(** what duplicators are, how to count them, and why `beta` never puts two side by side *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import Definitions Substitution.

(** number of free occurrences of variable `n` in `t` *)
Fixpoint count (n : nat) (t : term) : nat :=
  match t with
  | var m   => if Nat.eqb n m then 1 else 0
  | app s u => count n s + count n u
  | lam s   => count (S n) s
  end.

(* `x` occurs twice in `x x` *)
Example count_omega : count 0 (app (var 0) (var 0)) = 2.
Proof. reflexivity. Qed.

(* inner `x` in `λx. x (λx. x)` is a different variable *)
Example count_shadowed : count 0 (app (var 0) (lam (var 0))) = 1.
Proof. reflexivity. Qed.

(* inner `x` in `λx. x (λy. x)` is ours, just seen through `λ` *)
Example count_under : count 0 (app (var 0) (lam (var 1))) = 2.
Proof. reflexivity. Qed.

(** variables, applications and abstractions, each counted once *)
Fixpoint size (t : term) : nat :=
  match t with
  | var n   => S O
  | app s u => S (size s + size u)
  | lam s   => S (size s)
  end.

(** number of `λ` in `t` that are duplicators *)
Fixpoint count_duplicators (t : term) : nat :=
  match t with
  | var n   => 0
  | app s u => count_duplicators s + count_duplicators u
  | lam s   => (if Nat.leb (count 0 s) 1 then 0 else 1) + count_duplicators s
  end.

(** `Λ_ω` has the terms with no duplicators (Definition 4.3) *)
Inductive no_duplicator : term -> Prop :=
| nd_var n   : no_duplicator (var n)
| nd_lam P   : no_duplicator P -> count 0 P <= 1 -> no_duplicator (lam P)
| nd_app P Q : no_duplicator P -> no_duplicator Q -> no_duplicator (app P Q).

(** `Λ_Ω` has the terms with no two duplicators side by side (Definition 4.5) *)
Inductive no_duplicator_pair : term -> Prop :=
| np_var n    : no_duplicator_pair (var n)
| np_lam P    : no_duplicator_pair P -> no_duplicator_pair (lam P)
| np_appl P Q : no_duplicator_pair P -> no_duplicator Q -> no_duplicator_pair (app P Q)
| np_appr P Q : no_duplicator P -> no_duplicator_pair Q -> no_duplicator_pair (app P Q).

Goal size omega = 4.
Proof. reflexivity. Qed.

Goal count_duplicators omega = 1.
Proof. reflexivity. Qed.

Goal count_duplicators Omega = 2.
Proof. reflexivity. Qed.

(* `λx. x` is not a duplicator *)
Example id_no_duplicator : no_duplicator (lam (var 0)).
Proof. apply nd_lam; [constructor | simpl; lia]. Qed.

(* `λx. x x` is a duplicator *)
Example omega_has_duplicator : ~ no_duplicator omega.
Proof. unfold omega; intro H; inversion H; subst; simpl in *; lia. Qed.

(* `λx. x x (λz. z z)` has two duplicators, but one is inside the other *)
Goal no_duplicator_pair (lam (app (app (var 0) (var 0)) (lam (app (var 0) (var 0))))).
Proof.
  apply np_lam, np_appr.
  - apply nd_app; constructor.
  - apply np_lam, np_appl; constructor.
Qed.

(* `Ω` has two duplicators side by side *)
Goal ~ no_duplicator_pair Omega.
Proof.
  unfold Omega; intro H; inversion H; subst;
    now apply omega_has_duplicator.
Qed.

(** * What `rename` and `subst` do to `count`, `count_duplicators` and `size` *)

(* a variable that `r` never produces does not occur in `rename r t` *)
Lemma count_rename_absent t : forall n r,
  (forall m, r m <> n) -> count n (rename r t) = 0.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intros n r H; simpl.
  - destruct (Nat.eqb_spec n (r m)) as [E |]; [| reflexivity].
    now destruct (H m).
  - now rewrite (IHs n r H), (IHu n r H).
  - apply IHs. intros [| m]; [discriminate |].
    intro E. injection E. apply H.
Qed.

(** `shift t` never mentions variable `0`, so nothing is captured *)
Lemma count_shift_0 t : count 0 (shift t) = 0.
Proof. apply count_rename_absent. discriminate. Qed.

Lemma count_rename t : forall n r,
  injective r -> count (r n) (rename r t) = count n t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intros n r Hr; simpl.
  - destruct (Nat.eqb_spec (r n) (r m)) as [E | E];
      destruct (Nat.eqb_spec n m) as [E' | E']; try reflexivity.
    + destruct E'. now apply Hr.
    + destruct E. now rewrite E'.
  - now rewrite (IHs n r Hr), (IHu n r Hr).
  - exact (IHs (S n) (rename_in_lam r) (injective_rename_in_lam r Hr)).
Qed.

Lemma count_shift_S n t : count (S n) (shift t) = count n t.
Proof. exact (count_rename t n S injective_S). Qed.

Lemma duplicators_rename t : forall r,
  injective r -> count_duplicators (rename r t) = count_duplicators t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intros r Hr; simpl.
  - reflexivity.
  - now rewrite (IHs r Hr), (IHu r Hr).
  - pose proof (injective_rename_in_lam r Hr) as Hu.
    pose proof (count_rename s 0 (rename_in_lam r) Hu) as E1.
    pose proof (IHs (rename_in_lam r) Hu) as E2.
    unfold rename_in_lam in E1, E2. now rewrite E1, E2.
Qed.

Lemma duplicators_shift t : count_duplicators (shift t) = count_duplicators t.
Proof. exact (duplicators_rename t S injective_S). Qed.

Lemma size_rename t : forall r, size (rename r t) = size t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intro r; simpl.
  - reflexivity.
  - now rewrite IHs, IHu.
  - now rewrite IHs.
Qed.

(** `f` puts `Q` in place of variable `n` and lowers the variables above it by one *)
Definition replaces (n : nat) (Q : term) (f : nat -> term) : Prop :=
  (forall i, i < n -> f i = var i) /\
  f n = Q /\
  (forall i, n < i -> f i = var (pred i)).

Lemma replaces_single Q : replaces 0 Q (single Q).
Proof.
  repeat split.
  - intros i H. lia.
  - intros [| i] H; [lia | reflexivity].
Qed.

Lemma replaces_in_lam n Q f : replaces n Q f -> replaces (S n) (shift Q) (subst_in_lam f).
Proof.
  intros [Hlt [Heq Hgt]]. repeat split.
  - intros [| i] H; simpl; [reflexivity |].
    rewrite Hlt by lia. reflexivity.
  - simpl. now rewrite Heq.
  - intros [| i] H; [lia |]. simpl.
    rewrite Hgt by lia. destruct i as [| i]; [lia | reflexivity].
Qed.

(* try all the ways two indices can compare *)
Ltac compare_indices :=
  repeat match goal with
  | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b)
  end; lia.

(* occurrences in `t`, plus those in `Q` once per copy *)
Lemma count_subst t : forall m n Q f,
  replaces n Q f ->
  count m (subst f t) =
    count (if m <? n then m else S m) t + count n t * count m Q.
Proof.
  induction t as [k | s IHs u IHu | s IHs]; intros m n Q f H; simpl subst.
  - destruct H as [Hlt [Heq Hgt]]. cbn [count].
    destruct (Nat.lt_trichotomy k n) as [L | [E | G]].
    + rewrite Hlt by exact L. cbn [count].
      destruct (Nat.ltb_spec m n); compare_indices.
    + subst k. rewrite Heq.
      destruct (Nat.ltb_spec m n); compare_indices.
    + rewrite Hgt by exact G. cbn [count].
      destruct (Nat.ltb_spec m n); compare_indices.
  - cbn [count]. rewrite (IHs m n Q f H), (IHu m n Q f H). lia.
  - cbn [count].
    pose proof (IHs (S m) (S n) (shift Q) (subst_in_lam f) (replaces_in_lam n Q f H)) as E.
    unfold subst_in_lam in E. rewrite E, count_shift_S.
    change (S m <? S n) with (m <? n). now destruct (m <? n).
Qed.

(** duplicators of `t`, plus those of `Q` once per copy (Lemma 4.11) *)
Lemma duplicators_subst t : forall n Q f,
  replaces n Q f ->
  count_duplicators (subst f t) =
    count_duplicators t + count n t * count_duplicators Q.
Proof.
  induction t as [k | s IHs u IHu | s IHs]; intros n Q f H; simpl.
  - destruct H as [Hlt [Heq Hgt]].
    destruct (Nat.eqb_spec n k) as [E | E].
    + subst k. rewrite Heq. lia.
    + destruct (Nat.lt_trichotomy k n) as [L | [L | L]]; [| lia |].
      * now rewrite Hlt.
      * now rewrite Hgt.
  - rewrite (IHs n Q f H), (IHu n Q f H). lia.
  - pose proof (replaces_in_lam n Q f H) as Hu.
    pose proof (IHs (S n) (shift Q) (subst_in_lam f) Hu) as E1.
    pose proof (count_subst s 0 (S n) (shift Q) (subst_in_lam f) Hu) as E2.
    rewrite duplicators_shift in E1.
    (* `Q` was shifted, so it cannot mention the variable of this `λ` *)
    rewrite count_shift_0, Nat.mul_0_r, Nat.add_0_r in E2.
    simpl in E2. unfold subst_in_lam in E1, E2. rewrite E1, E2. lia.
Qed.

(* `Q` is added once per copy, and each copy replaces a variable of size `1` *)
Lemma size_subst t : forall n Q f,
  replaces n Q f ->
  size (subst f t) + count n t = size t + count n t * size Q.
Proof.
  induction t as [k | s IHs u IHu | s IHs]; intros n Q f H; simpl.
  - destruct H as [Hlt [Heq Hgt]].
    destruct (Nat.eqb_spec n k) as [E | E].
    + subst k. rewrite Heq. lia.
    + destruct (Nat.lt_trichotomy k n) as [L | [L | L]]; [| lia |].
      * now rewrite Hlt.
      * now rewrite Hgt.
  - pose proof (IHs n Q f H). pose proof (IHu n Q f H). lia.
  - pose proof (IHs (S n) (shift Q) (subst_in_lam f) (replaces_in_lam n Q f H)) as E.
    replace (size (shift Q)) with (size Q) in E
      by (symmetry; apply size_rename).
    unfold subst_in_lam in E. lia.
Qed.

(** * `beta` never creates two duplicators side by side (Lemma 4.7) *)

(* both ways of saying there are no duplicators agree (Remark 4.4) *)
Lemma no_duplicator_iff t : no_duplicator t <-> count_duplicators t = 0.
Proof.
  split.
  - induction 1 as [n | P _ IH Hc | P Q _ IHP _ IHQ]; simpl.
    + reflexivity.
    + destruct (Nat.leb_spec (count 0 P) 1); lia.
    + lia.
  - induction t as [n | s IHs u IHu | s IHs]; simpl; intro H.
    + apply nd_var.
    + apply nd_app; [apply IHs | apply IHu]; lia.
    + destruct (Nat.leb_spec (count 0 s) 1) as [Hc | Hc]; [| lia].
      apply nd_lam; [apply IHs; lia | exact Hc].
Qed.

(* `Λ_ω` is contained in `Λ_Ω` *)
Lemma no_duplicator_implies_no_pair t : no_duplicator t -> no_duplicator_pair t.
Proof.
  induction 1 as [n | P _ IH _ | P Q _ IHP HQ _].
  - apply np_var.
  - apply np_lam. exact IH.
  - apply np_appl; assumption.
Qed.

Lemma no_duplicator_rename t r :
  injective r -> no_duplicator t -> no_duplicator (rename r t).
Proof.
  intros Hr H. apply no_duplicator_iff in H. apply no_duplicator_iff.
  now rewrite duplicators_rename.
Qed.

Lemma no_duplicator_pair_rename t : no_duplicator_pair t ->
  forall r, injective r -> no_duplicator_pair (rename r t).
Proof.
  induction 1 as [n | P _ IH | P Q _ IH HQ | P Q HP _ IH]; intros r Hr; simpl.
  - apply np_var.
  - apply np_lam. exact (IH (rename_in_lam r) (injective_rename_in_lam r Hr)).
  - apply np_appl; [apply IH; exact Hr | now apply no_duplicator_rename].
  - apply np_appr; [now apply no_duplicator_rename | apply IH; exact Hr].
Qed.

(* neither `t` nor `Q` has duplicators (1 in Lemma 4.7) *)
Lemma no_duplicator_subst t n Q f :
  replaces n Q f -> no_duplicator t -> no_duplicator Q ->
  no_duplicator (subst f t).
Proof.
  intros H Ht HQ. apply no_duplicator_iff in Ht, HQ. apply no_duplicator_iff.
  rewrite (duplicators_subst t n Q f H), Ht, HQ. lia.
Qed.

(* `Q` disappears if its variable does not occur in `t` *)
Lemma no_duplicator_subst_absent t n Q f :
  replaces n Q f -> no_duplicator t -> count n t = 0 ->
  no_duplicator (subst f t).
Proof.
  intros H Ht Hc. apply no_duplicator_iff in Ht. apply no_duplicator_iff.
  rewrite (duplicators_subst t n Q f H), Ht, Hc. reflexivity.
Qed.

(* `Q` may have duplicators if it is used at most once (2 in Lemma 4.7) *)
Lemma no_duplicator_pair_subst_once t : no_duplicator t -> forall n Q f,
  replaces n Q f -> count n t <= 1 -> no_duplicator_pair Q -> no_duplicator_pair (subst f t).
Proof.
  induction 1 as [k | P _ IH _ | P1 P2 H1 IH1 H2 IH2];
    intros n Q f H Hc HQ; simpl.
  - destruct H as [Hlt [Heq Hgt]].
    destruct (Nat.lt_trichotomy k n) as [L | [E | G]].
    + rewrite Hlt by exact L. apply np_var.
    + subst k. rewrite Heq. exact HQ.
    + rewrite Hgt by exact G. apply np_var.
  - apply np_lam. apply (IH (S n) (shift Q) (subst_in_lam f)).
    + now apply replaces_in_lam.
    + exact Hc.
    + exact (no_duplicator_pair_rename Q HQ S injective_S).
  - simpl in Hc.
    assert (count n P1 = 0 \/ count n P2 = 0) as [E | E] by lia.
    + apply np_appr.
      * now apply (no_duplicator_subst_absent P1 n Q).
      * apply (IH2 n Q); [exact H | lia | exact HQ].
    + apply np_appl.
      * apply (IH1 n Q); [exact H | lia | exact HQ].
      * now apply (no_duplicator_subst_absent P2 n Q).
Qed.

(* `Q` may be copied freely if it has no duplicators (3 in Lemma 4.7) *)
Lemma no_duplicator_pair_subst t : no_duplicator_pair t -> forall n Q f,
  replaces n Q f -> no_duplicator Q -> no_duplicator_pair (subst f t).
Proof.
  induction 1 as [k | P _ IH | P1 P2 _ IH H2 | P1 P2 H1 _ IH];
    intros n Q f H HQ; simpl.
  - apply no_duplicator_implies_no_pair.
    apply (no_duplicator_subst (var k) n Q f); [exact H | apply nd_var | exact HQ].
  - apply np_lam. apply (IH (S n) (shift Q) (subst_in_lam f)).
    + now apply replaces_in_lam.
    + exact (no_duplicator_rename Q S injective_S HQ).
  - apply np_appl; [now apply (IH n Q) | now apply (no_duplicator_subst P2 n Q)].
  - apply np_appr; [now apply (no_duplicator_subst P1 n Q) | now apply (IH n Q)].
Qed.

(* running `(λx. P) Q` creates no duplicators if there were none *)
Lemma no_duplicator_beta P Q :
  no_duplicator (app (lam P) Q) -> no_duplicator (beta P Q).
Proof.
  intro H. inversion H as [| | L N HL HQ]; subst.
  inversion HL as [| P' HP Hc |]; subst.
  exact (no_duplicator_subst P 0 Q (single Q) (replaces_single Q) HP HQ).
Qed.

(** running `(λx. P) Q` never puts two duplicators side by side *)
Lemma no_duplicator_pair_beta P Q : no_duplicator_pair (app (lam P) Q) -> no_duplicator_pair (beta P Q).
Proof.
  intro H. inversion H as [| | L N HL HQ | L N HL HQ]; subst.
  - inversion HL as [| P' HP | |]; subst.
    exact (no_duplicator_pair_subst P HP 0 Q (single Q) (replaces_single Q) HQ).
  - inversion HL as [| P' HP Hc |]; subst.
    exact (no_duplicator_pair_subst_once P HP 0 Q (single Q) (replaces_single Q) Hc HQ).
Qed.

Lemma no_duplicator_pair_app M N : no_duplicator_pair (app M N) -> no_duplicator_pair M /\ no_duplicator_pair N.
Proof.
  intro H. inversion H; subst; split; auto using no_duplicator_implies_no_pair.
Qed.
