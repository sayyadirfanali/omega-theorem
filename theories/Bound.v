(* a pair free term `M` stops within `size M * copy M` steps *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import
  Definitions Substitution StrongNormalisation Duplicators PairFree OmegaTheorem Runs.

(* copies of the variable of each duplicator, multiplied together *)
Fixpoint copy (t : term) : nat :=
  match t with
  | var n   => 1
  | app s u => copy s * copy u
  | lam s   => Nat.max 1 (count 0 s) * copy s
  end.

(* `λx. x x` *)
Goal copy (lam (app (var 0) (var 0))) = 2.
Proof. reflexivity. Qed.

(* `λx. x` *)
Goal copy (lam (var 0)) = 1.
Proof. reflexivity. Qed.

Lemma copy_pos t : 1 <= copy t.
Proof. induction t as [n | s IHs u IHu | s IHs]; cbn [copy]; nia. Qed.

(* no duplicators, nothing to multiply *)
Lemma copy_no_duplicators t : count_duplicators t = 0 -> copy t = 1.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; simpl count_duplicators; cbn [copy]; intro H.
  - reflexivity.
  - rewrite IHs, IHu by lia. reflexivity.
  - rewrite IHs by lia. revert H.
    destruct (Nat.leb_spec (count 0 s) 1); lia.
Qed.

Lemma copy_rename t : forall r, injective r -> copy (rename r t) = copy t.
Proof.
  induction t as [n | s IHs u IHu | s IHs]; intros r Hr; simpl rename; cbn [copy].
  - reflexivity.
  - now rewrite (IHs r Hr), (IHu r Hr).
  - pose proof (injective_rename_in_lam r Hr) as Hu.
    pose proof (count_rename s 0 (rename_in_lam r) Hu) as E1.
    pose proof (IHs (rename_in_lam r) Hu) as E2.
    simpl in E1. unfold rename_in_lam in E1, E2. now rewrite E1, E2.
Qed.

(* `copy` of `t`, times `copy` of `Q` once per copy *)
Lemma copy_subst t : forall n Q f,
  replaces n Q f -> copy (subst f t) = copy t * copy Q ^ count n t.
Proof.
  induction t as [k | s IHs u IHu | s IHs]; intros n Q f H;
    simpl subst; cbn [copy count].
  - destruct H as [Hlt [Heq Hgt]].
    destruct (Nat.eqb_spec n k) as [E | E].
    + subst k. rewrite Heq. simpl. lia.
    + destruct (Nat.lt_trichotomy k n) as [L | [L | L]]; [| lia |].
      * now rewrite Hlt.
      * now rewrite Hgt.
  - rewrite (IHs n Q f H), (IHu n Q f H), Nat.pow_add_r. lia.
  - pose proof (replaces_in_lam n Q f H) as Hu.
    pose proof (IHs (S n) (shift Q) (subst_in_lam f) Hu) as E1.
    pose proof (count_subst s 0 (S n) (shift Q) (subst_in_lam f) Hu) as E2.
    replace (copy (shift Q)) with (copy Q) in E1
      by (symmetry; exact (copy_rename Q S injective_S)).
    rewrite count_shift_0, Nat.mul_0_r, Nat.add_0_r in E2.
    simpl in E2. unfold subst_in_lam in E1, E2. rewrite E1, E2. lia.
Qed.

(* `copy` after running `(λx. P) Q` *)
Lemma copy_beta P Q : copy (beta P Q) = copy P * copy Q ^ count 0 P.
Proof. exact (copy_subst P 0 Q (single Q) (replaces_single Q)). Qed.

(* `R1 ... Rn` add a fixed `r` to `size` and multiply `copy` by a fixed `u` *)
Lemma measure_apps Rs : exists r u, 1 <= u /\ forall M,
  size (apps M Rs) = size M + r /\ copy (apps M Rs) = copy M * u.
Proof.
  induction Rs as [| R Rs [r [u [Hu IH]]]].
  - exists 0, 1. split; [lia |]. intro M. simpl. lia.
  - exists (S (size R + r)), (copy R * u). split.
    + pose proof (copy_pos R). nia.
    + intro M. simpl apps. destruct (IH (app M R)) as [E1 E2].
      rewrite E1, E2. simpl size. cbn [copy]. lia.
Qed.

(* a run of `λx. P` is a run of `P` *)
Lemma run_lam k : forall P N, run k (lam P) N -> exists N', run k P N'.
Proof.
  induction k as [| k IH]; intros P N H.
  - exists P. apply run_refl.
  - inversion H as [| k' M' N1 K Hstep Hrun]; subst.
    inversion Hstep as [| P1 P2 H1 | |]; subst.
    destruct (IH P2 N Hrun) as [N' HN].
    exists N'. now apply (run_cons k P P2).
Qed.

(* a run of `M N` is a run of `M` and a run of `N`, if `M` is neutral *)
Lemma run_neutral k : forall M N K, neutral M -> run k (app M N) K ->
  exists i j M' N', run i M M' /\ run j N N' /\ k = i + j.
Proof.
  induction k as [| k IH]; intros M N K Hne H.
  - exists 0, 0, M, N. repeat split; apply run_refl.
  - inversion H as [| k' M0 N1 K0 Hstep Hrun]; subst.
    inversion Hstep as [P Q | | P1 P2 Q H1 | P Q1 Q2 H1]; subst.
    + inversion Hne.                   (* no redex at the front *)
    + destruct (IH P2 N K (neutral_step M P2 H1 Hne) Hrun)
        as [i [j [M' [N' [Hi [Hj E]]]]]].
      exists (S i), j, M', N'.
      repeat split; [now apply (run_cons i M P2) | exact Hj | lia].
    + destruct (IH M Q2 K Hne Hrun) as [i [j [M' [N' [Hi [Hj E]]]]]].
      exists i, (S j), M', N'.
      repeat split; [exact Hi | now apply (run_cons j N Q2) | lia].
Qed.

(* the arithmetic for `(λx. P) Q R1 ... Rn`, where `c` is the uses of `x` *)
(* `p`, `q` and `b` are the sizes of `P`, `Q` and `P[x := Q]` *)

(* `x` is not used, so there is room for the steps of `Q` too *)
Lemma room_unused i j p q r up uq u :
  1 <= up -> 1 <= uq -> 1 <= u ->
  i <= q * uq -> j <= (p + r) * (up * u) ->
  i + j + 1 <= (S (S p + q) + r) * (up * uq * u).
Proof.
  intros Hup Huq Hu Hi Hj.
  replace (up * uq * u) with (uq * (up * u)) by lia.
  assert (Hw : 1 <= up * u) by nia.
  revert Hj Hw. generalize (up * u) as w. intros w Hj Hw.
  assert (H1 : q * uq <= q * (uq * w)) by nia.
  assert (H2 : (p + r) * w <= (p + r) * (uq * w)) by nia.
  assert (H3 : 1 <= uq * w) by nia.
  nia.
Qed.

(* `Q` is copied `c` times, but `copy` is divided by `c` *)
Lemma room_used j b c p q r w :
  1 <= w -> 1 <= c -> b + c = p + c * q ->
  j <= (b + r) * w ->
  j + 1 <= (S (S p + q) + r) * (c * w).
Proof.
  intros Hw Hc Hb Hj.
  assert (H : b + r + 1 <= (S (S p + q) + r) * c) by nia.
  assert (H1 : (b + r + 1) * w <= (S (S p + q) + r) * c * w)
    by (now apply Nat.mul_le_mono_r).
  nia.
Qed.

(* every run from a pair free term is at most `size * copy` long *)
Theorem pair_free_bound M : forall k N,
  pair_free M -> run k M N -> k <= size M * copy M.
Proof.
  induction M as [M IH] using (well_founded_ind smaller_wf).
  intros k N H Hrun.
  destruct (three_shapes M) as [[P E] | [Hne | [P [Q [Rs E]]]]].
  - (* `λx. P` *)
    subst M. destruct (run_lam k P N Hrun) as [N' HN].
    pose proof (IH P (smaller_lam P) k N' H HN).
    simpl size. cbn [copy]. nia.
  - (* `x P1 ... Pn` *)
    destruct Hne as [n | M K Hne].
    + inversion Hrun as [| k' M' N1 K Hstep _]; subst; [lia | inversion Hstep].
    + destruct H as [HM [HK _]].
      destruct (run_neutral k M K N Hne Hrun) as [i [j [M' [K' [Hi [Hj E]]]]]].
      pose proof (IH M (smaller_appl M K) i M' HM Hi) as BM.
      pose proof (IH K (smaller_appr M K) j K' HK Hj) as BK.
      pose proof (copy_pos M). pose proof (copy_pos K).
      subst k. simpl size. cbn [copy]. nia.
  - (* `(λx. P) Q R1 ... Rn` *)
    subst M.
    pose proof (pair_free_apps_head Rs _ H) as Hredex.
    assert (Hs : smaller (apps (beta P Q) Rs) (apps (app (lam P) Q) Rs)).
    { apply smaller_apps. now apply smaller_beta. }
    assert (Hb : pair_free (apps (beta P Q) Rs)).
    { apply (pair_free_apps Rs (app (lam P) Q)); [| | exact H].
      - apply no_duplicators_beta.
      - apply pair_free_beta. }
    destruct Hredex as [_ [HQ Hd]]. simpl in Hd.
    destruct (measure_apps Rs) as [r [u [Hu Happs]]].
    destruct (Happs (app (lam P) Q)) as [E1 E2].
    destruct (Happs (beta P Q)) as [E3 E4].
    pose proof (size_beta P Q) as Hsize.
    rewrite copy_beta in E4.
    pose proof (copy_pos P) as HuP. pose proof (copy_pos Q) as HuQ.
    rewrite E1, E2. simpl size. cbn [copy].
    destruct (Nat.eq_dec (count 0 P) 0) as [Hc | Hc].
    + (* `x` is not used, so count the steps of `Q` separately *)
      destruct (run_redex_unused k P Q Rs N Hc Hrun)
        as [i [j [Q' [N' [Hi [Hj Hk]]]]]].
      assert (Hsq : smaller Q (apps (app (lam P) Q) Rs)).
      { apply smaller_in_head. apply smaller_appr. }
      pose proof (IH Q Hsq i Q' HQ Hi) as BQ.
      pose proof (IH _ Hs j N' Hb Hj) as BT.
      rewrite E3, E4, Hc, Nat.pow_0_r, Nat.mul_1_r in BT.
      rewrite Hc in Hsize |- *.
      replace (size (beta P Q)) with (size P) in BT by lia.
      apply (Nat.le_trans _ (i + j + 1)); [exact Hk |].
      replace (Nat.max 1 0 * copy P) with (copy P) by (simpl; lia).
      now apply room_unused.
    + (* `x` is used, so run the redex first *)
      destruct (run_redex_used k P Q Rs N) as [j [N' [Hj Hk]]]; [lia | exact Hrun |].
      pose proof (IH _ Hs j N' Hb Hj) as BT.
      rewrite E3, E4 in BT.
      apply (Nat.le_trans _ (j + 1)); [exact Hk |].
      replace (Nat.max 1 (count 0 P)) with (count 0 P) by lia.
      replace (count 0 P * copy P * copy Q * u)
        with (count 0 P * (copy P * copy Q * u)) by lia.
      (* `Q` is used once, or it has no duplicators *)
      assert (E : copy Q ^ count 0 P = copy Q).
      { destruct (Nat.eq_dec (count 0 P) 1) as [E | E].
        - rewrite E. apply Nat.pow_1_r.
        - assert (HQ0 : count_duplicators Q = 0).
          { revert Hd. destruct (Nat.leb_spec (count 0 P) 1); lia. }
          rewrite (copy_no_duplicators Q HQ0). apply Nat.pow_1_l. }
      rewrite E in BT.
      apply (room_used j (size (beta P Q))); [| lia | exact Hsize | exact BT].
      nia.
Qed.

(* a run longer than `size M * copy M` needs `Ω` *)
Theorem long_run_Omega M N k :
  run k M N -> size M * copy M < k -> substring Omega M.
Proof.
  intros Hrun Hk.
  destruct (pair_free_or_Omega M) as [H | H]; [| exact H].
  pose proof (pair_free_bound M k N H Hrun). lia.
Qed.

(* `copy` is at most exponential in `size` *)

(* number of free occurrences of all variables from `n` up *)
Fixpoint count_from (n : nat) (t : term) : nat :=
  match t with
  | var m   => if n <=? m then 1 else 0
  | app s u => count_from n s + count_from n u
  | lam s   => count_from (S n) s
  end.

Lemma count_from_S t : forall n, count_from n t = count n t + count_from (S n) t.
Proof.
  induction t as [m | s IHs u IHu | s IHs]; intro n; cbn [count_from count].
  - destruct (Nat.leb_spec n m), (Nat.leb_spec (S n) m), (Nat.eqb_spec n m); lia.
  - rewrite (IHs n), (IHu n). lia.
  - apply IHs.
Qed.

(* `3` uses are the best value for their `size`, as `3 ^ 7 = 3 ^ (2 * 3 + 1)` *)
Lemma pow_copy c : c ^ 7 <= 3 ^ (2 * c + 1).
Proof.
  destruct c as [| [| [| c]]]; [simpl; lia | simpl; lia | simpl; lia |].
  induction c as [| c IH]; [simpl; lia |].
  replace (2 * S (S (S (S c))) + 1) with (2 + (2 * S (S (S c)) + 1)) by lia.
  rewrite Nat.pow_add_r. change (3 ^ 2) with 9.
  apply (Nat.le_trans _ (9 * S (S (S c)) ^ 7)); [| now apply Nat.mul_le_mono_l].
  cbn [Nat.pow]. nia.
Qed.

(* each free variable still has room for a use *)
Lemma copy_size_free t : copy t ^ 7 * 3 ^ (2 * count_from 0 t) <= 3 ^ S (size t).
Proof.
  induction t as [n | s IHs u IHu | s IHs]; cbn [copy size count_from].
  - simpl. lia.
  - replace (2 * (count_from 0 s + count_from 0 u))
      with (2 * count_from 0 s + 2 * count_from 0 u) by lia.
    replace (S (S (size s + size u))) with (S (size s) + S (size u)) by lia.
    rewrite Nat.pow_mul_l, !Nat.pow_add_r.
    pose proof (Nat.mul_le_mono _ _ _ _ IHs IHu). lia.
  - rewrite (count_from_S s 0) in IHs.
    replace (2 * (count 0 s + count_from 1 s))
      with (2 * count 0 s + 2 * count_from 1 s) in IHs by lia.
    rewrite Nat.pow_add_r in IHs.
    assert (H : Nat.max 1 (count 0 s) ^ 7 <= 3 * 3 ^ (2 * count 0 s)).
    { destruct (count 0 s) as [| c]; [simpl; lia |].
      pose proof (pow_copy (S c)) as H. rewrite Nat.pow_add_r in H.
      replace (Nat.max 1 (S c)) with (S c) by lia.
      change (3 ^ 1) with 3 in H. lia. }
    rewrite Nat.pow_mul_l, (Nat.pow_succ_r' 3 (S (size s))).
    revert H IHs.
    generalize (Nat.max 1 (count 0 s) ^ 7) (copy s ^ 7) (3 ^ (2 * count 0 s))
      (3 ^ (2 * count_from 1 s)) (3 ^ S (size s)).
    intros a b c d e H IHs.
    apply (Nat.le_trans _ (3 * c * (b * d))); [| nia].
    replace (a * b * d) with (a * (b * d)) by lia.
    now apply Nat.mul_le_mono_r.
Qed.

(* `copy` is at most `3 ^ ((size + 1) / 7)`, about `1.17 ^ size` *)
Theorem copy_exponential t : copy t ^ 7 <= 3 ^ S (size t).
Proof.
  pose proof (copy_size_free t) as H.
  assert (1 <= 3 ^ (2 * count_from 0 t)) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  nia.
Qed.

(* `λx. x x x` reaches it exactly *)
Goal copy (lam (app (app (var 0) (var 0)) (var 0))) ^ 7 =
  3 ^ S (size (lam (app (app (var 0) (var 0)) (var 0)))).
Proof. reflexivity. Qed.

(* the same bound from `size` alone *)
Theorem pair_free_exponential M N k :
  pair_free M -> run k M N -> k ^ 7 <= size M ^ 7 * 3 ^ S (size M).
Proof.
  intros H Hrun.
  apply (Nat.le_trans _ ((size M * copy M) ^ 7)).
  - apply Nat.pow_le_mono_l. exact (pair_free_bound M k N H Hrun).
  - rewrite Nat.pow_mul_l. apply Nat.mul_le_mono_l. apply copy_exponential.
Qed.

(* prints `Closed under the global context` *)
Print Assumptions pair_free_bound.
Print Assumptions long_run_Omega.
Print Assumptions pair_free_exponential.