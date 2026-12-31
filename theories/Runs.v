(* running the redex at the front first never makes a reduction shorter (Lemma 3.18) *)

From Stdlib Require Import PeanoNat Lia.
From OmegaTheorem Require Import
  Definitions Substitution StrongNormalisation Duplicators.

(* `M` reaches `N` in exactly `k` steps *)
Inductive run : nat -> term -> term -> Prop :=
| run_refl M       : run 0 M M
| run_cons k M N K : step M N -> run k N K -> run (S k) M K.

Lemma run_trans j k M N K : run j M N -> run k N K -> run (j + k) M K.
Proof.
  induction 1 as [M | j M M' N Hstep _ IH]; intro H; simpl; [exact H |].
  apply (run_cons (j + k) M M'); [exact Hstep | apply IH; exact H].
Qed.

(* a run can be done inside `F` if one step can *)
Lemma run_inside (F : term -> term) :
  (forall M N, step M N -> step (F M) (F N)) ->
  forall k M N, run k M N -> run k (F M) (F N).
Proof.
  intros HF k M N H.
  induction H as [M | k M M' N Hstep _ IH]; [apply run_refl |].
  apply (run_cons k (F M) (F M')); [apply HF; exact Hstep | exact IH].
Qed.

(* a step in `Q` becomes one step per copy *)
Lemma run_subst t : forall n Q Q' f g,
  step Q Q' -> replaces n Q f -> replaces n Q' g ->
  run (count n t) (subst f t) (subst g t).
Proof.
  induction t as [k | s IHs u IHu | s IHs]; intros n Q Q' f g H Hf Hg; simpl.
  - destruct Hf as [Flt [Feq Fgt]], Hg as [Glt [Geq Ggt]].
    destruct (Nat.eqb_spec n k) as [E | E].
    + subst k. rewrite Feq, Geq.
      apply (run_cons 0 Q Q'); [exact H | apply run_refl].
    + destruct (Nat.lt_trichotomy k n) as [L | [L | L]]; [| lia |].
      * rewrite Flt, Glt by exact L. apply run_refl.
      * rewrite Fgt, Ggt by exact L. apply run_refl.
  - apply (run_trans _ _ _ (app (subst g s) (subst f u))).
    + apply (run_inside (fun x => app x (subst f u))).
      * intros; now apply step_appl.
      * now apply (IHs n Q Q').
    + apply (run_inside (fun x => app (subst g s) x)).
      * intros; now apply step_appr.
      * now apply (IHu n Q Q').
  - apply (run_inside lam).
    + intros; now apply step_lam.
    + apply (IHs (S n) (shift Q) (shift Q') (subst_in_lam f) (subst_in_lam g)).
      * now apply step_rename.
      * now apply replaces_in_lam.
      * now apply replaces_in_lam.
Qed.

(* `Q` does not matter if `x` is not used *)
Lemma subst_unused t : forall n Q Q' f g,
  replaces n Q f -> replaces n Q' g -> count n t = 0 -> subst f t = subst g t.
Proof.
  induction t as [k | s IHs u IHu | s IHs];
    intros n Q Q' f g Hf Hg Hc; simpl in Hc |- *.
  - destruct Hf as [Flt [_ Fgt]], Hg as [Glt [_ Ggt]].
    destruct (Nat.eqb_spec n k) as [E | E]; [discriminate |].
    destruct (Nat.lt_trichotomy k n) as [L | [L | L]]; [| lia |].
    + now rewrite Flt, Glt.
    + now rewrite Fgt, Ggt.
  - rewrite (IHs n Q Q' f g), (IHu n Q Q' f g); trivial; lia.
  - f_equal. apply (IHs (S n) (shift Q) (shift Q')); trivial;
      now apply replaces_in_lam.
Qed.

Lemma beta_unused P Q Q' : count 0 P = 0 -> beta P Q = beta P Q'.
Proof.
  exact (subst_unused P 0 Q Q' (single Q) (single Q')
    (replaces_single Q) (replaces_single Q')).
Qed.

(* a variable that is not used stays unused *)
Lemma count_step M N : step M N -> forall n, count n M = 0 -> count n N = 0.
Proof.
  induction 1 as [P Q | P1 P2 _ IH | P1 P2 Q _ IH | P Q1 Q2 _ IH];
    intros n Hc; simpl in Hc |- *.
  - pose proof (count_subst P n 0 Q (single Q) (replaces_single Q)) as E.
    simpl in E. change (subst (single Q) P) with (beta P Q) in E.
    rewrite E. assert (count (S n) P = 0 /\ count n Q = 0) as [HP HQ] by lia.
    rewrite HP, HQ. lia.
  - now apply IH.
  - rewrite (IH n) by lia. lia.
  - rewrite (IH n) by lia. lia.
Qed.

(* a run in `Q` can be done in `P[x := Q]` if `x` is used *)
Lemma run_beta i Q Q' : run i Q Q' -> forall P, 1 <= count 0 P ->
  exists j, i <= j /\ run j (beta P Q) (beta P Q').
Proof.
  induction 1 as [Q | i Q Q1 Q' Hstep _ IH]; intros P Hc.
  - exists 0. split; [lia | apply run_refl].
  - destruct (IH P Hc) as [j [Hj Hrun]].
    exists (count 0 P + j). split; [lia |].
    apply (run_trans _ _ _ (beta P Q1)); [| exact Hrun].
    exact (run_subst P 0 Q Q1 (single Q) (single Q1) Hstep
      (replaces_single Q) (replaces_single Q1)).
Qed.

(* where a step of `(λx. P) Q R1 ... Rn` can happen *)
Lemma step_redex_inv P Q Rs N : step (apps (app (lam P) Q) Rs) N ->
  N = apps (beta P Q) Rs \/
  (exists P', step P P' /\ N = apps (app (lam P') Q) Rs) \/
  (exists Q', step Q Q' /\ N = apps (app (lam P) Q') Rs) \/
  (exists Rs', step_args Rs Rs' /\ N = apps (app (lam P) Q) Rs').
Proof.
  intro H. apply step_apps_inv in H; [| discriminate].
  destruct H as [[M' [H E]] | [Rs' [H E]]]; subst N.
  - inversion H as [P0 Q0 | | P1 P2 Q0 H1 | P0 Q1 Q2 H1]; subst.
    + now left.
    + inversion H1 as [| P1' P2' H2 | |]; subst.
      right. left. now exists P2'.
    + right. right. left. now exists Q2.
  - right. right. right. now exists Rs'.
Qed.

(* `x` is not used, so a run is some steps in `Q`, the redex, and the rest *)
Lemma run_redex_unused k : forall P Q Rs N,
  count 0 P = 0 -> run k (apps (app (lam P) Q) Rs) N ->
  exists i j Q' N',
    run i Q Q' /\ run j (apps (beta P Q) Rs) N' /\ k <= i + j + 1.
Proof.
  induction k as [| k IH]; intros P Q Rs N Hc H.
  - exists 0, 0, Q, (apps (beta P Q) Rs).
    repeat split; [apply run_refl | apply run_refl | lia].
  - inversion H as [| k' M' N1 K Hstep Hrun]; subst.
    apply step_redex_inv in Hstep.
    destruct Hstep as [E | [[P' [H1 E]] | [[Q1 [H1 E]] | [Rs' [H1 E]]]]]; subst N1.
    + (* run the redex at the front *)
      exists 0, k, Q, N. repeat split; [apply run_refl | exact Hrun | lia].
    + (* a step inside `P` *)
      destruct (IH P' Q Rs N (count_step P P' H1 0 Hc) Hrun)
        as [i [j [Q' [N' [Hi [Hj Hk]]]]]].
      exists i, (S j), Q', N'. repeat split; [exact Hi | | lia].
      apply (run_cons j _ (apps (beta P' Q) Rs)); [| exact Hj].
      apply step_apps_head. now apply step_subst.
    + (* a step inside `Q` *)
      destruct (IH P Q1 Rs N Hc Hrun) as [i [j [Q' [N' [Hi [Hj Hk]]]]]].
      exists (S i), j, Q', N'. repeat split; [| | lia].
      * now apply (run_cons i Q Q1).
      * now rewrite (beta_unused P Q Q1 Hc).
    + (* a step inside one of the `Ri` *)
      destruct (IH P Q Rs' N Hc Hrun) as [i [j [Q' [N' [Hi [Hj Hk]]]]]].
      exists i, (S j), Q', N'. repeat split; [exact Hi | | lia].
      apply (run_cons j _ (apps (beta P Q) Rs')); [| exact Hj].
      now apply step_apps_args.
Qed.

(* `x` is used, so running the redex first loses at most one step *)
Lemma run_redex_used k : forall P Q Rs N,
  1 <= count 0 P -> run k (apps (app (lam P) Q) Rs) N ->
  exists j N', run j (apps (beta P Q) Rs) N' /\ k <= j + 1.
Proof.
  induction k as [| k IH]; intros P Q Rs N Hc H.
  - exists 0, (apps (beta P Q) Rs). split; [apply run_refl | lia].
  - inversion H as [| k' M' N1 K Hstep Hrun]; subst.
    apply step_redex_inv in Hstep.
    destruct Hstep as [E | [[P' [H1 E]] | [[Q1 [H1 E]] | [Rs' [H1 E]]]]]; subst N1.
    + (* run the redex at the front *)
      exists k, N. split; [exact Hrun | lia].
    + (* a step inside `P` *)
      assert (Hstep : forall Q, step (apps (beta P Q) Rs) (apps (beta P' Q) Rs)).
      { intro Q0. apply step_apps_head. now apply step_subst. }
      destruct (Nat.eq_dec (count 0 P') 0) as [Hc' | Hc'].
      * (* it deletes the last `x`, so do the steps of `Q` before it *)
        destruct (run_redex_unused k P' Q Rs N Hc' Hrun)
          as [i [j [Q' [N' [Hi [Hj Hk]]]]]].
        destruct (run_beta i Q Q' Hi P Hc) as [i' [Hle Hi']].
        exists (i' + S j), N'. split; [| lia].
        apply (run_trans _ _ _ (apps (beta P Q') Rs)).
        -- apply (run_inside (fun x => apps x Rs)); [| exact Hi'].
           intros; now apply step_apps_head.
        -- apply (run_cons j _ (apps (beta P' Q') Rs)); [apply Hstep |].
           now rewrite (beta_unused P' Q' Q Hc').
      * (* `x` is still used *)
        destruct (IH P' Q Rs N) as [j [N' [Hj Hk]]]; [lia | exact Hrun |].
        exists (S j), N'. split; [| lia].
        now apply (run_cons j _ (apps (beta P' Q) Rs)).
    + (* a step inside `Q`, which becomes one step per copy *)
      destruct (IH P Q1 Rs N Hc Hrun) as [j [N' [Hj Hk]]].
      assert (H2 : run 1 Q Q1).
      { apply (run_cons 0 Q Q1); [exact H1 | apply run_refl]. }
      destruct (run_beta 1 Q Q1 H2 P Hc) as [i [Hle Hi]].
      exists (i + j), N'. split; [| lia].
      apply (run_trans _ _ _ (apps (beta P Q1) Rs)); [| exact Hj].
      apply (run_inside (fun x => apps x Rs)); [| exact Hi].
      intros; now apply step_apps_head.
    + (* a step inside one of the `Ri` *)
      destruct (IH P Q Rs' N Hc Hrun) as [j [N' [Hj Hk]]].
      exists (S j), N'. split; [| lia].
      apply (run_cons j _ (apps (beta P Q) Rs')); [| exact Hj].
      now apply step_apps_args.
Qed.

(* prints `Closed under the global context` *)
Print Assumptions run_redex_unused.
Print Assumptions run_redex_used.