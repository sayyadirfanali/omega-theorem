(** strong normalisation, and how it behaves on the three shapes of terms *)

From OmegaTheorem Require Import Definitions Substitution.

(** strongly normalising (every reduction path stops) *)
Inductive SN (M : term) : Prop :=
| SN_intro : (forall N, step M N -> SN N) -> SN M.

(* a variable has no steps, so there is nothing to check *)
Lemma SN_var n : SN (var n).
Proof.
  apply SN_intro.
  intros N H.
  inversion H.
Qed.

(* whatever a strongly normalising term steps to is strongly normalising *)
Lemma SN_step M N : SN M -> step M N -> SN N.
Proof.
  intros [H] Hstep.
  apply H.
  exact Hstep.
Qed.

(* `λx. P` is strongly normalising if `P` is *)
Lemma SN_lam P : SN P -> SN (lam P).
Proof.
  intro H.
  induction H as [P _ IH].
  apply SN_intro.
  intros N Hstep.
  inversion Hstep; subst.
  apply IH.
  assumption.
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

(** `M` is `x P1 ... Pn` *)
Inductive neutral : term -> Prop :=
| ne_var n   : neutral (var n)
| ne_app M N : neutral M -> neutral (app M N).

(* a neutral term stays neutral after a `step` *)
Lemma neutral_step M N : step M N -> neutral M -> neutral N.
Proof.
  intro Hstep.
  induction Hstep; intro H; inversion H; subst.
  - inversion H1.                      (* `λx. P` is not neutral *)
  - apply ne_app. apply IHHstep. assumption.
  - apply ne_app. assumption.
Qed.

(* `M N` is strongly normalising if `M` and `N` are, and `M` is neutral *)
Lemma SN_neutral M N : SN M -> SN N -> neutral M -> SN (app M N).
Proof.
  intro HM. revert N.
  induction HM as [M HM IHM].
  intros N HN Hne.
  induction HN as [N HN IHN].
  apply SN_intro.
  intros K Hstep.
  inversion Hstep; subst.
  - inversion Hne.                     (* no redex at the front *)
  - apply IHM.                         (* a step inside `M` *)
    + assumption.
    + apply SN_intro. exact HN.
    + apply (neutral_step M); assumption.
  - apply IHN. assumption.             (* a step inside `N` *)
Qed.

(* same as `SN_step`, for many steps *)
Lemma SN_steps M N : steps M N -> SN M -> SN N.
Proof.
  induction 1 as [M | M M' N Hstep _ IH]; intro H; [exact H |].
  apply IH. apply (SN_step M); assumption.
Qed.

(** * Terms of the shape `(λx. P) Q R1 ... Rn` *)

(** `M R1 ... Rn` *)
Fixpoint apps (M : term) (Rs : list term) : term :=
  match Rs with
  | nil       => M
  | cons R Rs => apps (app M R) Rs
  end.

(** one of the arguments takes a step *)
Inductive step_args : list term -> list term -> Prop :=
| sa_here R R' Rs   : step R R' -> step_args (cons R Rs) (cons R' Rs)
| sa_there R Rs Rs' : step_args Rs Rs' -> step_args (cons R Rs) (cons R Rs').

(* `M` can step inside `M R1 ... Rn` *)
Lemma step_apps_head Rs : forall M M',
  step M M' -> step (apps M Rs) (apps M' Rs).
Proof.
  induction Rs as [| R Rs IH]; intros M M' H; simpl; [exact H |].
  apply IH. apply step_appl. exact H.
Qed.

(* so can any of the `Ri` *)
Lemma step_apps_args Rs Rs' :
  step_args Rs Rs' -> forall M, step (apps M Rs) (apps M Rs').
Proof.
  induction 1 as [R R' Rs H | R Rs Rs' _ IH]; intro M; simpl.
  - apply step_apps_head. apply step_appr. exact H.
  - apply IH.
Qed.

(* `M R1 ... Rn` steps in `M` or in one of the `Ri`, if `M` is not a `λ` *)
Lemma step_apps_inv Rs : forall M N,
  (forall P, M <> lam P) ->
  step (apps M Rs) N ->
  (exists M', step M M' /\ N = apps M' Rs) \/
  (exists Rs', step_args Rs Rs' /\ N = apps M Rs').
Proof.
  induction Rs as [| R Rs IH]; intros M N HM H; simpl in *.
  - left. now exists N.
  - destruct (IH (app M R) N) as [[M' [H1 E]] | [Rs' [H1 E]]];
      [discriminate | exact H | |]; subst N.
    + inversion H1 as [P Q EP | | P1 P2 Q H2 | P Q1 Q2 H2]; subst.
      * now destruct (HM P).
      * left. now exists P2.
      * right. exists (cons Q2 Rs). split; [now apply sa_here | reflexivity].
    + right. exists (cons R Rs'). split; [now apply sa_there | reflexivity].
Qed.

(** doing other steps before running the redex at the front leads nowhere new (Corollary 3.2) *)
Lemma SN_redex Q : SN Q ->
  forall P Rs, SN (apps (beta P Q) Rs) -> SN (apps (app (lam P) Q) Rs).
Proof.
  intro HQ. induction HQ as [Q HQ IHQ].
  intros P Rs HT.
  remember (apps (beta P Q) Rs) as T eqn:ET.
  revert P Rs ET. induction HT as [T HT IHT]. intros P Rs ET. subst T.
  apply SN_intro. intros N Hstep.
  apply step_apps_inv in Hstep; [| discriminate].
  destruct Hstep as [[M' [H E]] | [Rs' [H E]]]; subst N.
  - inversion H as [P0 Q0 | | P1 P2 Q0 H1 | P0 Q1 Q2 H1]; subst.
    + (* run the redex at the front *)
      apply SN_intro. exact HT.
    + (* a step inside `P` *)
      inversion H1 as [| P1' P2' H2 | |]; subst.
      apply (IHT (apps (beta P2' Q) Rs)); [| reflexivity].
      apply step_apps_head. apply step_subst. exact H2.
    + (* a step inside `Q`, which becomes one step per copy after the redex *)
      apply IHQ; [exact H1 |].
      apply (SN_steps (apps (beta P Q) Rs)); [| apply SN_intro; exact HT].
      apply (steps_inside (fun x => apps x Rs)).
      * intros; now apply step_apps_head.
      * apply steps_subst. intros [| n]; [| apply steps_refl].
        apply (steps_cons Q Q2); [exact H1 | apply steps_refl].
  - (* a step inside one of the `Ri` *)
    apply (IHT (apps (beta P Q) Rs')); [| reflexivity].
    apply step_apps_args. exact H.
Qed.
