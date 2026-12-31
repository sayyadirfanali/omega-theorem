(* what duplicators are, how to count them, and why `beta` never creates a pair *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import Definitions Substitution.

(* number of free occurrences of variable `n` in `t` *)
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

(* variables, applications and abstractions, each counted once *)
Fixpoint size (t : term) : nat :=
  match t with
  | var n   => S O
  | app s u => S (size s + size u)
  | lam s   => S (size s)
  end.

(* number of `λ` in `t` that are duplicators *)
Fixpoint count_duplicators (t : term) : nat :=
  match t with
  | var n   => 0
  | app s u => count_duplicators s + count_duplicators u
  | lam s   => (if Nat.leb (count 0 s) 1 then 0 else 1) + count_duplicators s
  end.

(* no application in `t` has duplicators on both sides (Definition 4.5) *)
Fixpoint pair_free (t : term) : Prop :=
  match t with
  | var n   => True
  | app s u => pair_free s /\ pair_free u /\
      (count_duplicators s = 0 \/ count_duplicators u = 0)
  | lam s   => pair_free s
  end.

(* `λx. x` is not a duplicator *)
Goal count_duplicators (lam (var 0)) = 0.
Proof. reflexivity. Qed.

(* `λx. x x` is a duplicator *)
Goal count_duplicators (lam (app (var 0) (var 0))) = 1.
Proof. reflexivity. Qed.

(* `λx. x x (λz. z z)` has two duplicators, but one is inside the other *)
Goal pair_free (lam (app (app (var 0) (var 0)) (lam (app (var 0) (var 0))))).
Proof. simpl. repeat split; auto. Qed.

(* `(λx. x x) (λx. x x)` has one on each side *)
Goal ~ pair_free (app (lam (app (var 0) (var 0))) (lam (app (var 0) (var 0)))).
Proof. simpl. intros [_ [_ [H | H]]]; discriminate. Qed.

(* what `rename` and `subst` do to `count`, `count_duplicators` and `size` *)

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

(* `shift t` never mentions variable `0`, so nothing is captured *)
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

(* `f` puts `Q` in place of variable `n` and lowers the variables above it by one *)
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

(* duplicators of `t`, plus those of `Q` once per copy (Lemma 4.11) *)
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

(* duplicators after running `(λx. P) Q` *)
Lemma duplicators_beta P Q :
  count_duplicators (beta P Q) =
    count_duplicators P + count 0 P * count_duplicators Q.
Proof. exact (duplicators_subst P 0 Q (single Q) (replaces_single Q)). Qed.

(* size after running `(λx. P) Q` *)
Lemma size_beta P Q :
  size (beta P Q) + count 0 P = size P + count 0 P * size Q.
Proof. exact (size_subst P 0 Q (single Q) (replaces_single Q)). Qed.

(* `beta` never creates a duplicator pair (Lemma 4.7) *)

Lemma pair_free_rename t : forall r,
  injective r -> pair_free t -> pair_free (rename r t).
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r Hr H; simpl in H |- *.
  - exact I.
  - destruct H as [Hs [Hu Hd]].
    rewrite (duplicators_rename s r Hr), (duplicators_rename u r Hr).
    repeat split; [now apply IHs | now apply IHu | exact Hd].
  - exact (IHs (rename_in_lam r) (injective_rename_in_lam r Hr) H).
Qed.

Lemma pair_free_shift t : pair_free t -> pair_free (shift t).
Proof. exact (pair_free_rename t S injective_S). Qed.

(* either `Q` has no duplicators, or `t` has none and uses `Q` at most once *)
Lemma pair_free_subst t : forall n Q f,
  replaces n Q f -> pair_free t -> pair_free Q ->
  count_duplicators Q = 0 \/ (count_duplicators t = 0 /\ count n t <= 1) ->
  pair_free (subst f t).
Proof.
  induction t as [k | s IHs u IHu | s IHs];
    intros n Q f H Ht HQ Hc; simpl in Ht, Hc |- *.
  - destruct H as [Hlt [Heq Hgt]].
    destruct (Nat.lt_trichotomy k n) as [L | [E | G]].
    + rewrite Hlt by exact L. exact I.
    + subst k. rewrite Heq. exact HQ.
    + rewrite Hgt by exact G. exact I.
  - destruct Ht as [Hs [Hu Hd]]. repeat split.
    + apply (IHs n Q f H Hs HQ). lia.
    + apply (IHu n Q f H Hu HQ). lia.
    + rewrite (duplicators_subst s n Q f H), (duplicators_subst u n Q f H).
      destruct Hc as [HQ0 | [Hd0 Hn]].
      * (* copies of `Q` add no duplicators *)
        rewrite HQ0. lia.
      * (* `Q` goes to one side only, and the other has no duplicators *)
        assert (count n s = 0 \/ count n u = 0) as [E | E] by lia;
          [left | right]; rewrite E; lia.
  - apply (IHs (S n) (shift Q) (subst_in_lam f)).
    + now apply replaces_in_lam.
    + exact Ht.
    + now apply pair_free_shift.
    + rewrite duplicators_shift. lia.
Qed.

(* running `(λx. P) Q` creates no duplicators if there were none *)
Lemma no_duplicators_beta P Q :
  count_duplicators (app (lam P) Q) = 0 -> count_duplicators (beta P Q) = 0.
Proof.
  rewrite duplicators_beta. simpl. intro H.
  assert (count_duplicators P = 0 /\ count_duplicators Q = 0) as [HP HQ] by lia.
  rewrite HP, HQ. lia.
Qed.

(* running `(λx. P) Q` creates no duplicator pair if there was none *)
Lemma pair_free_beta P Q : pair_free (app (lam P) Q) -> pair_free (beta P Q).
Proof.
  intros [HP [HQ Hd]]. simpl in HP, Hd.
  apply (pair_free_subst P 0 Q (single Q) (replaces_single Q) HP HQ).
  revert Hd. destruct (Nat.leb_spec (count 0 P) 1); simpl; intro Hd; lia.
Qed.
