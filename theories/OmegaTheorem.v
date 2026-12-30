(** The argument itself, and the Omega theorem. *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import
  Definitions Substitution StrongNormalisation Duplicators.

(** * The pair (duplicators, size) goes down *)

(** `smaller M N`: fewer duplicators, or no more duplicators and smaller size *)
Definition smaller (M N : term) : Prop :=
  count_duplicators M < count_duplicators N \/
  (count_duplicators M <= count_duplicators N /\ size M < size N).

(* it cannot go down forever *)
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

(** The heart of the theorem (Proposition 4.12, cases 1 and 2). If no two
    duplicators are side by side, running `(λx. P) Q` makes the pair go down:

    - if `λx. P` is a duplicator, `Q` has none, so one duplicator is used up
      and none are copied;
    - if it is not, `Q` is not copied, so the term gets smaller. *)
Lemma smaller_beta P Q :
  no_omega (app (lam P) Q) -> smaller (beta P Q) (app (lam P) Q).
Proof.
  intro H.
  pose proof (duplicators_subst P 0 Q (single Q) (replaces_single Q)) as Hd.
  pose proof (size_subst P 0 Q (single Q) (replaces_single Q)) as Hs.
  change (subst (single Q) P) with (beta P Q) in Hd, Hs.
  unfold smaller. rewrite Hd. simpl.
  destruct (Nat.leb_spec (count 0 P) 1) as [Hc | Hc].
  - (* not a duplicator: used at most once *)
    right.
    assert (count 0 P = 0 \/ count 0 P = 1) as [E | E] by lia;
      rewrite E in *; lia.
  - (* a duplicator: `Q` has none *)
    left.
    assert (E : count_duplicators Q = 0).
    { apply no_duplicator_iff.
      inversion H as [| | L N HL HQ | L N HL HQ]; subst; [exact HQ |].
      inversion HL; subst. lia. }
    rewrite E. lia.
Qed.

(* `M R1 ... Rn`: these two carry facts about the front `M` over to the whole *)
Lemma no_omega_apps_head Rs : forall M, no_omega (apps M Rs) -> no_omega M.
Proof.
  induction Rs as [| R Rs IH]; intros M H; simpl in H; [exact H |].
  apply (no_omega_app M R). apply IH. exact H.
Qed.

(* replacing the front of `M R1 ... Rn` by something at least as good *)
Lemma no_omega_apps Rs : forall M M',
  (no_duplicator M -> no_duplicator M') ->
  (no_omega M -> no_omega M') ->
  no_omega (apps M Rs) -> no_omega (apps M' Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M M' Hd Ho; simpl; [exact Ho |].
  apply IH; intro H.
  - inversion H; subst. apply nc_app; auto.
  - inversion H; subst; [apply nO_appl | apply nO_appr]; auto.
Qed.

(** * Terms without `Ω` are strongly normalising (Proposition 4.12) *)

(* every term has one of the three shapes *)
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

(** The paper follows the perpetual strategy `F2` along an infinite path and
    reaches a contradiction. Here it is a direct induction on the pair
    (duplicators, size), which needs no strategy and no classical logic. *)
Theorem no_omega_SN M : no_omega M -> SN M.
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
    + destruct (no_omega_app M N H) as [HM HN].
      apply SN_neutral.
      * apply IH; [apply smaller_appl | exact HM].
      * apply IH; [apply smaller_appr | exact HN].
      * exact Hne.
  - (* `(λx. P) Q R1 ... Rn` *)
    subst M.
    pose proof (no_omega_apps_head Rs _ H) as Hredex.
    apply SN_redex.
    + (* `Q` stops *)
      apply IH.
      * apply smaller_in_head. apply smaller_appr.
      * apply (no_omega_app (lam P) Q). exact Hredex.
    + (* and so does the term after running the redex *)
      apply IH.
      * apply smaller_apps. apply smaller_beta. exact Hredex.
      * apply (no_omega_apps Rs (app (lam P) Q)).
        -- apply no_duplicator_beta.
        -- apply no_omega_beta.
        -- exact H.
Qed.

(** * Either there is no `Ω`, or we can find it (Remark 4.6)

    This is decided by walking through the term, so no excluded middle is
    needed. *)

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

(* if `x` occurs at least twice, then `x x` is a substring *)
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

Lemma no_duplicator_or_omega t : no_duplicator t \/ substring omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. apply nc_var.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    left. now apply nc_app.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    destruct (Nat.leb_spec (count 0 s) 1) as [Hc | Hc].
    + left. now apply nc_lam.
    + right. apply ss_lam. now apply substring_twice.
Qed.

Lemma no_omega_or_Omega t : no_omega t \/ substring Omega t.
Proof.
  induction t as [n | s IHs u IHu | s IHs].
  - left. apply nO_var.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_appl].
    destruct IHu as [Hu | Hu]; [| right; now apply ss_appr].
    destruct (no_duplicator_or_omega s) as [Ds | Ds].
    + left. now apply nO_appr.
    + destruct (no_duplicator_or_omega u) as [Du | Du].
      * left. now apply nO_appl.
      * right. now apply ss_app.
  - destruct IHs as [Hs | Hs]; [| right; now apply ss_skip].
    left. now apply nO_lam.
Qed.

(** * The Omega theorem (Theorem 4.13) *)

(** Every term with an infinite reduction path contains `Ω`. *)
Theorem omega_theorem_holds : omega_theorem.
Proof.
  intros M Hinf.
  destruct (no_omega_or_Omega M) as [H | H].
  - exfalso. apply (SN_not_infinite M); [| exact Hinf].
    apply no_omega_SN. exact H.
  - exact H.
Qed.

(* expected output: Closed under the global context *)
Print Assumptions omega_theorem_holds.
