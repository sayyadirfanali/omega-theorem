(** the argument itself, and the Omega Theorem *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import
  Definitions Substitution StrongNormalisation Duplicators.

(** * The measure `(count_duplicators, size)` goes down *)

(** `M` has fewer duplicators than `N`, or no more of them and a smaller `size` *)
Definition smaller (M N : term) : Prop :=
  count_duplicators M < count_duplicators N \/
  (count_duplicators M <= count_duplicators N /\ size M < size N).

(* `smaller` cannot go down forever *)
Lemma smaller_wf : well_founded smaller.
Proof.
  assert (H : forall d s M,
    count_duplicators M < d -> size M < s -> Acc smaller M).
  { induction d as [| d IHd]; [lia |].
    induction s as [| s IHs]; [lia |].
    intros M Hd Hs. apply Acc_intro. intros N [HN | [HN1 HN2]].
    - apply (IHd (S (size N))); lia.
    - apply IHs; lia. }
  intro M. apply (H (S (count_duplicators M)) (S (size M))); lia.
Qed.

Lemma smaller_lam P : smaller P (lam P).
Proof. unfold smaller. simpl. lia. Qed.

Lemma smaller_appl M N : smaller M (app M N).
Proof. unfold smaller. simpl. lia. Qed.

Lemma smaller_appr M N : smaller N (app M N).
Proof. unfold smaller. simpl. lia. Qed.

Lemma smaller_apps Rs : forall M N,
  smaller M N -> smaller (apps M Rs) (apps N Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M N H; simpl; [exact H |].
  apply IH. unfold smaller in *. simpl. lia.
Qed.

Lemma smaller_in_head Rs : forall M N, smaller N M -> smaller N (apps M Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M N H; simpl; [exact H |].
  apply IH. unfold smaller in *. simpl. lia.
Qed.

(** running `(λx. P) Q` makes the measure go down, which is the heart of the theorem (Proposition 4.12) *)
Lemma smaller_beta P Q :
  no_duplicator_pair (app (lam P) Q) -> smaller (beta P Q) (app (lam P) Q).
Proof.
  intro H.
  pose proof (duplicators_subst P 0 Q (single Q) (replaces_single Q)) as Hd.
  pose proof (size_subst P 0 Q (single Q) (replaces_single Q)) as Hs.
  change (subst (single Q) P) with (beta P Q) in Hd, Hs.
  unfold smaller. rewrite Hd. simpl.
  destruct (Nat.leb_spec (count 0 P) 1) as [Hc | Hc].
  - (* `λx. P` is not a duplicator, so `Q` is not copied and `size` goes down *)
    right.
    assert (count 0 P = 0 \/ count 0 P = 1) as [E | E] by lia;
      rewrite E in *; lia.
  - (* `λx. P` is a duplicator, so `Q` has none and one duplicator is used up *)
    left.
    assert (E : count_duplicators Q = 0).
    { apply no_duplicator_iff.
      inversion H as [| | L N HL HQ | L N HL HQ]; subst; [exact HQ |].
      inversion HL; subst. lia. }
    rewrite E. lia.
Qed.

(* `M` has no duplicator pair if `M R1 ... Rn` has none *)
Lemma no_duplicator_pair_apps_head Rs : forall M, no_duplicator_pair (apps M Rs) -> no_duplicator_pair M.
Proof.
  induction Rs as [| R Rs IH]; intros M H; simpl in H; [exact H |].
  apply (no_duplicator_pair_app M R). apply IH. exact H.
Qed.

(* `M` can be replaced in `M R1 ... Rn` by any `M'` that is at least as good *)
Lemma no_duplicator_pair_apps Rs : forall M M',
  (no_duplicator M -> no_duplicator M') ->
  (no_duplicator_pair M -> no_duplicator_pair M') ->
  no_duplicator_pair (apps M Rs) -> no_duplicator_pair (apps M' Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M M' Hd Ho; simpl; [exact Ho |].
  apply IH; intro H.
  - inversion H; subst. apply nd_app; auto.
  - inversion H; subst; [apply np_appl | apply np_appr]; auto.
Qed.

(** * Terms in `Λ_Ω` are strongly normalising (Proposition 4.12) *)

(* every term is `λx. P` or `x P1 ... Pn` or `(λx. P) Q R1 ... Rn` *)
Lemma three_shapes M :
  (exists P, M = lam P) \/
  neutral M \/
  (exists P Q Rs, M = apps (app (lam P) Q) Rs).
Proof.
  induction M as [n | M IHM N _ | P _].
  - right. left. apply ne_var.
  - right. destruct IHM as [[P E] | [H | [P [Q [Rs E]]]]].
    + right. exists P, N, nil. now rewrite E.
    + left. now apply ne_app.
    + right. exists P, Q, (Rs ++ cons N nil)%list. rewrite E. clear E.
      generalize (app (lam P) Q) as H.
      induction Rs as [| R Rs IH]; intro H; simpl; [reflexivity | apply IH].
  - left. now exists P.
Qed.

(** direct induction on the measure, where the paper follows the strategy `F2` instead *)
Theorem no_duplicator_pair_SN M : no_duplicator_pair M -> SN M.
Proof.
  induction M as [M IH] using (well_founded_ind smaller_wf).
  intro H.
  destruct (three_shapes M) as [[P E] | [Hne | [P [Q [Rs E]]]]].
  - (* `λx. P` *)
    subst M. apply SN_lam. apply IH.
    + apply smaller_lam.
    + inversion H; assumption.
  - (* `x P1 ... Pn` *)
    destruct Hne as [n | M N Hne].
    + apply SN_var.
    + destruct (no_duplicator_pair_app M N H) as [HM HN].
      apply SN_neutral.
      * apply IH; [apply smaller_appl | exact HM].
      * apply IH; [apply smaller_appr | exact HN].
      * exact Hne.
  - (* `(λx. P) Q R1 ... Rn` *)
    subst M.
    pose proof (no_duplicator_pair_apps_head Rs _ H) as Hredex.
    apply SN_redex.
    + (* `Q` is strongly normalising *)
      apply IH.
      * apply smaller_in_head. apply smaller_appr.
      * apply (no_duplicator_pair_app (lam P) Q). exact Hredex.
    + (* so is the term after running the redex *)
      apply IH.
      * apply smaller_apps. apply smaller_beta. exact Hredex.
      * apply (no_duplicator_pair_apps Rs (app (lam P) Q)).
        -- apply no_duplicator_beta.
        -- apply no_duplicator_pair_beta.
        -- exact H.
Qed.

(** * Either `t` is in `Λ_Ω` or we can find `Ω` in it, without excluded middle (Remark 4.6) *)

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
Lemma no_duplicator_or_omega t : no_duplicator t \/ substring omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. apply nd_var.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    left. now apply nd_app.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    destruct (Nat.leb_spec (count 0 s) 1) as [Hc | Hc].
    + left. now apply nd_lam.
    + right. apply ss_lam. now apply substring_twice.
Qed.

(* a term without `Ω` has no two duplicators side by side (Remark 4.6) *)
Lemma no_duplicator_pair_or_Omega t : no_duplicator_pair t \/ substring Omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. apply np_var.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    destruct (no_duplicator_or_omega s) as [Ds | Ds].
    + left. now apply np_appr.
    + destruct (no_duplicator_or_omega u) as [Du | Du].
      * left. now apply np_appl.
      * right. now apply ss_app.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    left. now apply np_lam.
Qed.

(** * Omega Theorem (Theorem 4.13) *)

(** every term with an infinite reduction path contains `Ω` *)
Theorem omega_theorem_holds : omega_theorem.
Proof.
  intros M Hinf.
  destruct (no_duplicator_pair_or_Omega M) as [H | H].
  - exfalso. apply (SN_not_infinite M); [| exact Hinf].
    apply no_duplicator_pair_SN. exact H.
  - exact H.
Qed.

(* prints `Closed under the global context`, which means no axioms *)
Print Assumptions omega_theorem_holds.
