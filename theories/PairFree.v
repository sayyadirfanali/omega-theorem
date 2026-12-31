(* a term with no duplicator pair is strongly normalising *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import
  Definitions Substitution StrongNormalisation Duplicators.

(* fewer duplicators, or no more of them and a smaller `size` *)
Definition smaller (M N : term) : Prop :=
  count_duplicators M < count_duplicators N
  \/ (count_duplicators M <= count_duplicators N /\ size M < size N).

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

(* running `(λx. P) Q` makes the measure go down, the crux of the proof (Proposition 4.12) *)
Lemma smaller_beta P Q :
  pair_free (app (lam P) Q) -> smaller (beta P Q) (app (lam P) Q).
Proof.
  intros [_ [_ Hd]]. simpl in Hd.
  pose proof (size_beta P Q) as Hs.
  unfold smaller. rewrite duplicators_beta. simpl.
  revert Hd.
  destruct (Nat.leb_spec (count 0 P) 1) as [Hc | Hc]; simpl; intro Hd.
  - (* `λx. P` is not a duplicator, so `Q` is not copied and `size` goes down *)
    right.
    assert (count 0 P = 0 \/ count 0 P = 1) as [E | E] by lia;
      rewrite E in Hs |- *; lia.
  - (* `λx. P` is a duplicator, so `Q` has none and one duplicator is used up *)
    left.
    assert (E : count_duplicators Q = 0) by lia.
    rewrite E. lia.
Qed.

(* `M` is pair free if `M R1 ... Rn` is *)
Lemma pair_free_apps_head Rs : forall M, pair_free (apps M Rs) -> pair_free M.
Proof.
  induction Rs as [| R Rs IH]; intros M H; simpl in H; [exact H |].
  destruct (IH (app M R) H) as [HM _]. exact HM.
Qed.

(* `M` can be replaced in `M R1 ... Rn` by any `M'` that is at least as good *)
Lemma pair_free_apps Rs : forall M M',
  (count_duplicators M = 0 -> count_duplicators M' = 0) ->
  (pair_free M -> pair_free M') ->
  pair_free (apps M Rs) -> pair_free (apps M' Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M M' Hd Hp; simpl; [exact Hp |].
  apply IH; simpl.
  - intro H. rewrite Hd by lia. lia.
  - intros [HM [HR [H | H]]]; repeat split; auto.
Qed.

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

(* direct induction on the measure, as `F2` in the paper is not constructive *)
Theorem pair_free_SN M : pair_free M -> SN M.
Proof.
  induction M as [M IH] using (well_founded_ind smaller_wf).
  intro H.
  destruct (three_shapes M) as [[P E] | [Hne | [P [Q [Rs E]]]]].
  - (* `λx. P` *)
    subst M. apply SN_lam. apply IH; [apply smaller_lam | exact H].
  - (* `x P1 ... Pn` *)
    destruct Hne as [n | M N Hne].
    + apply SN_var.
    + destruct H as [HM [HN _]].
      apply SN_neutral.
      * apply IH; [apply smaller_appl | exact HM].
      * apply IH; [apply smaller_appr | exact HN].
      * exact Hne.
  - (* `(λx. P) Q R1 ... Rn` *)
    subst M.
    pose proof (pair_free_apps_head Rs _ H) as Hredex.
    apply SN_redex.
    + (* `Q` is strongly normalising *)
      apply IH.
      * apply smaller_in_head. apply smaller_appr.
      * destruct Hredex as [_ [HQ _]]. exact HQ.
    + (* so is the term after running the redex *)
      apply IH.
      * apply smaller_apps. apply smaller_beta. exact Hredex.
      * apply (pair_free_apps Rs (app (lam P) Q)).
        -- apply no_duplicators_beta.
        -- apply pair_free_beta.
        -- exact H.
Qed.

(* prints `Closed under the global context` *)
Print Assumptions pair_free_SN.
