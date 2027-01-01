(* a term with an infinite reduction path contains `Ω` *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import Definitions Substitution Duplicators PairFree.

(* `P <| Q` means `P` is left after deleting parts of `Q` *)
Inductive substring : term -> term -> Prop :=
(* `x <| x` *)
| ss_var n            : substring (var n) (var n)

(* `P <| Q -> P <| λx. Q` *)
| ss_skip P Q         : substring (shift P) Q -> substring P (lam Q)

(* `P <| Q -> P <| Q Z` *)
| ss_appl P Q Z       : substring P Q -> substring P (app Q Z)

(* `P <| Q -> P <| Z Q` *)
| ss_appr P Q Z       : substring P Q -> substring P (app Z Q)

(* `P <| Q -> λx. P <| λx. Q` *)
| ss_lam P Q          : substring P Q -> substring (lam P) (lam Q)

(* `P1 <| Q1 -> P2 <| Q2 -> P1 P2 <| Q1 Q2` *)
| ss_app P1 P2 Q1 Q2  : substring P1 Q1 -> substring P2 Q2 ->
    substring (app P1 P2) (app Q1 Q2).

(* `λx. x x` *)
Definition omega := lam (app (var 0) (var 0)).

(* `(λx. x x) (λx. x x)` *)
Definition Omega := app omega omega.

(* Example 4.2 (iii) *)
Goal substring omega (lam (lam (app (app (var 0) (var 5)) (var 0)))).
Proof.
  apply ss_skip, ss_lam, ss_app; [apply ss_appl |]; constructor.
Qed.

(* Example 4.2 (ix) *)
Goal ~ substring omega (lam (app (var 0) (lam (var 0)))).
Proof.
  unfold omega.
  intro H.
  repeat match goal with
  | H : substring _ _ |- _ => cbv in H; inversion H; clear H; subst
  end.
Qed.

(* `M` has an infinite reduction path *)
Definition infinite (M : term) : Prop :=
  exists f : nat -> term, f 0 = M /\ forall i, step (f i) (f (S i)).

Example Omega_infinite : infinite Omega.
Proof.
  exists (fun _ => Omega); split; [reflexivity |].
  intros _; exact (step_beta _ _).
Qed.

(* a strongly normalising term has no infinite path *)
Lemma SN_not_infinite M : SN M -> ~ infinite M.
Proof.
  intro H.
  induction H as [M _ IH].
  intros [f [Hstart Hsteps]].
  subst M.
  apply (IH (f 1)).
  - exact (Hsteps 0).
  - exists (fun i => f (S i)).
    split; [reflexivity |].
    intro i; exact (Hsteps (S i)).
Qed.

(* `x` is a substring if it occurs at least once *)
Lemma substring_var t : forall n, 1 <= count n t -> substring (var n) t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intros n H; simpl in H.
  - destruct (Nat.eqb_spec n m) as [E | E]; [| lia].
    subst m. apply ss_var.
  - assert (1 <= count n s \/ 1 <= count n u) as [Hc | Hc] by lia.
    + apply ss_appl. now apply IHs.
    + apply ss_appr. now apply IHu.
  - apply ss_skip. exact (IHs (S n) H).
Qed.

(* `x x` is a substring if `x` occurs at least twice *)
Lemma substring_twice t : forall n,
  2 <= count n t -> substring (app (var n) (var n)) t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intros n H; simpl in H.
  - destruct (n =? m); lia.
  - assert (2 <= count n s \/ 2 <= count n u \/
            (1 <= count n s /\ 1 <= count n u)) as [Hc | [Hc | [Hs Hu]]] by lia.
    + apply ss_appl. now apply IHs.
    + apply ss_appr. now apply IHu.
    + apply ss_app; now apply substring_var.
  - apply ss_skip. exact (IHs (S n) H).
Qed.

(* a term without `ω` has no duplicators (Remark 4.4) *)
Lemma no_duplicators_or_omega t : count_duplicators t = 0 \/ substring omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. reflexivity.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    left. simpl. now rewrite Hs, Hu.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    simpl. destruct (Nat.leb_spec (count 0 s) 1) as [Hc | Hc].
    + left. exact Hs.
    + right. apply ss_lam. now apply substring_twice.
Qed.

(* a term without `Ω` is pair free, without LEM (Remark 4.6) *)
Lemma pair_free_or_Omega t : pair_free t \/ substring Omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. exact I.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    destruct (no_duplicators_or_omega s) as [Ds | Ds].
    + left. simpl. repeat split; auto.
    + destruct (no_duplicators_or_omega u) as [Du | Du].
      * left. simpl. repeat split; auto.
      * right. now apply ss_app.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    left. exact Hs.
Qed.

(* the other direction: deleting parts of a term never adds a use, a duplicator or a pair *)

Lemma count_substring P Q : substring P Q -> forall n, count n P <= count n Q.
Proof.
  induction 1 as [m | P Q _ IH | P Q Z _ IH | P Q Z _ IH | P Q _ IH
    | P1 P2 Q1 Q2 _ IH1 _ IH2]; intro n; simpl.
  - lia.
  - rewrite <- (count_shift_S n P). apply IH.
  - pose proof (IH n). lia.
  - pose proof (IH n). lia.
  - apply IH.
  - pose proof (IH1 n). pose proof (IH2 n). lia.
Qed.

Lemma duplicators_substring P Q :
  substring P Q -> count_duplicators P <= count_duplicators Q.
Proof.
  induction 1 as [m | P Q _ IH | P Q Z _ IH | P Q Z _ IH | P Q H IH
    | P1 P2 Q1 Q2 _ IH1 _ IH2]; simpl; try lia.
  - rewrite duplicators_shift in IH. lia.
  - pose proof (count_substring P Q H 0).
    destruct (Nat.leb_spec (count 0 P) 1), (Nat.leb_spec (count 0 Q) 1); lia.
Qed.

(* renaming does not hide a pair *)
Lemma pair_free_rename_inv t : forall r,
  injective r -> pair_free (rename r t) -> pair_free t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r Hr H; simpl in H |- *.
  - exact I.
  - destruct H as [Hs [Hu Hd]]. rewrite !duplicators_rename in Hd by exact Hr.
    repeat split; [now apply (IHs r) | now apply (IHu r) | exact Hd].
  - exact (IHs (rename_in_lam r) (injective_rename_in_lam r Hr) H).
Qed.

Lemma pair_free_substring P Q : substring P Q -> pair_free Q -> pair_free P.
Proof.
  induction 1 as [m | P Q _ IH | P Q Z _ IH | P Q Z _ IH | P Q _ IH
    | P1 P2 Q1 Q2 H1 IH1 H2 IH2]; simpl; intro H.
  - exact I.
  - exact (pair_free_rename_inv P S injective_S (IH H)).
  - now apply IH.
  - now apply IH.
  - now apply IH.
  - destruct H as [HQ1 [HQ2 Hd]].
    pose proof (duplicators_substring P1 Q1 H1).
    pose proof (duplicators_substring P2 Q2 H2).
    repeat split; [now apply IH1 | now apply IH2 | lia].
Qed.

(* a term embeds `ω` exactly when it has a duplicator *)
Theorem omega_iff t : substring omega t <-> 1 <= count_duplicators t.
Proof.
  split; intro H.
  - exact (duplicators_substring omega t H).
  - destruct (no_duplicators_or_omega t) as [E | E]; [lia | exact E].
Qed.

(* a term is pair free exactly when it does not embed `Ω` (Remark 4.6) *)
Theorem pair_free_iff t : pair_free t <-> ~ substring Omega t.
Proof.
  split; intro H.
  - intro HO. apply pair_free_substring in HO; [| exact H].
    destruct HO as [_ [_ [E | E]]]; discriminate E.
  - destruct (pair_free_or_Omega t) as [E | E]; [exact E | now destruct H].
Qed.

(* Omega Theorem (Theorem 4.13) *)
Theorem omega_theorem M : infinite M -> substring Omega M.
Proof.
  intro Hinf.
  destruct (pair_free_or_Omega M) as [H | H]; [| exact H].
  exfalso. exact (SN_not_infinite M (pair_free_SN M H) Hinf).
Qed.

(* prints `Closed under the global context` *)
Print Assumptions omega_theorem.
Print Assumptions omega_iff.
Print Assumptions pair_free_iff.