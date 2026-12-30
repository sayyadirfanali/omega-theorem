From Stdlib Require Import Lia.

Inductive term : Type :=
| var : nat -> term
| app : term -> term -> term
| lam : term -> term.

Fixpoint rename (r : nat -> nat) (t : term) : term :=
  match t with
  | var n => var (r n)
  | app s t => app (rename r s) (rename r t)
  | lam s => lam (rename
    (fun n => match n with 0 => 0 | S m => S (r m) end) s) (* do not touch the own variable *)
  end.

Definition shift := rename (fun n => S n).

Fixpoint subst (f : nat -> term) (t : term) : term :=
  match t with
  | var n   => f n
  | app s t => app (subst f s) (subst f t)
  | lam s   => lam (subst
    (fun n => match n with 0 => var 0 | S m => shift (f m) end) s) (* always shift when move inside lambda *)
  end.

(* β-reduction *)
Definition beta (P Q : term) : term :=
  subst (fun n => match n with 0 => Q | S m => var m end) P.

Inductive step : term -> term -> Prop :=
(* (λx. P) Q => P[x:= Q] *)
| step_beta P Q       : step (app (lam P) Q) (beta P Q)

(* (P1 => P2) -> ((λx -> P1) => (λx -> P2)) *)
| step_lam P1 P2      : step P1 P2 -> step (lam P1) (lam P2)

(* (P1 => P2) -> (P1 Q => P2 Q) *)
| step_appl P1 P2 Q   : step P1 P2 -> step (app P1 Q) (app P2 Q)

(* (Q1 => Q2) -> (P Q1 => P Q2) *)
| step_appr P Q1 Q2   : step Q1 Q2 -> step (app P Q1) (app P Q2).

(* `<|` *)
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

(** Example 4.2 (iii) *)
Goal substring omega (lam (lam (app (app (var 0) (var 5)) (var 0)))).
Proof.
  apply ss_skip, ss_lam, ss_app; [apply ss_appl |]; constructor.
Qed.

(** Example 4.2 (ix) *)
Goal ~ substring omega (lam (app (var 0) (lam (var 0)))).
Proof.
  unfold omega.
  intro H.
  repeat match goal with
  | H : substring _ _ |- _ => cbv in H; inversion H; clear H; subst
  end.
Qed.

(** Omega Theorem (Theorem 4.13). NOT yet proved. *)
Definition infinite (M : term) : Prop :=
  exists f : nat -> term, f 0 = M /\ forall i, step (f i) (f (S i)).

Example Omega_infinite : infinite Omega.
Proof.
  exists (fun _ => Omega); split; [reflexivity |].
  intros _; exact (step_beta _ _).
Qed.

Definition omega_theorem : Prop :=
  forall M, infinite M -> substring Omega M.

(** number of free occurrences of variable `n` in `t` *)
Fixpoint count (n : nat) (t : term) : nat :=
  match t with
  | var m   => if Nat.eqb n m then 1 else 0
  | app s u => count n s + count n u
  | lam s   => count (S n) s
  end.

(* `λx. x x` is a duplicator. *)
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

(** how many lambda in `t` are duplicators *)
Fixpoint count_duplicators (t : term) : nat :=
  match t with
  | var n   => 0
  | app s u => count_duplicators s + count_duplicators u
  | lam s   => (if Nat.leb (count 0 s) 1 then 0 else 1) + count_duplicators s
  end.

(** `Λ_ω`: no duplicators anywhere (Definition 4.3) *)
Inductive no_duplicator : term -> Prop :=
| nc_var n   : no_duplicator (var n)
| nc_lam P   : no_duplicator P -> count 0 P <= 1 -> no_duplicator (lam P)
| nc_app P Q : no_duplicator P -> no_duplicator Q -> no_duplicator (app P Q).

(** `Λ_Ω`: no two duplicators side by side (Definition 4.5) *)
Inductive no_omega : term -> Prop :=
| nO_var n    : no_omega (var n)
| nO_lam P    : no_omega P -> no_omega (lam P)
| nO_appl P Q : no_omega P -> no_duplicator Q -> no_omega (app P Q)
| nO_appr P Q : no_duplicator P -> no_omega Q -> no_omega (app P Q).

Goal size omega = 4.
Proof. reflexivity. Qed.

Goal count_duplicators omega = 1.
Proof. reflexivity. Qed.

Goal count_duplicators Omega = 2.
Proof. reflexivity. Qed.

(* `λx. x` is not a duplicator *)
Example id_no_duplicator : no_duplicator (lam (var 0)).
Proof. apply nc_lam; [constructor | simpl; lia]. Qed.

(* `λx. x x` is a duplicator *)
Example omega_has_duplicator : ~ no_duplicator omega.
Proof. unfold omega; intro H; inversion H; subst; simpl in *; lia. Qed.

(* `λx. x x (λz. z z)` has two duplicators, but one is inside the other. *)
Goal no_omega (lam (app (app (var 0) (var 0)) (lam (app (var 0) (var 0))))).
Proof.
  apply nO_lam, nO_appr.
  - apply nc_app; constructor.
  - apply nO_lam, nO_appl; constructor.
Qed.

(* `Ω` has two duplicators, side by side. *)
Goal ~ no_omega Omega.
Proof.
  unfold Omega; intro H; inversion H; subst;
    now apply omega_has_duplicator.
Qed.

(** strongly normalising (every reduction path stops) *)
Inductive SN (M : term) : Prop :=
| SN_intro : (forall N, step M N -> SN N) -> SN M.

(* variable has no steps, so there is nothing to check *)
Lemma SN_var n : SN (var n).
Proof.
  apply SN_intro.
  intros N H.
  inversion H.
Qed.

(* whatever term a strongly normalising term steps to is strongly normalising *)
Lemma SN_step M N : SN M -> step M N -> SN N.
Proof.
  intros [H] Hstep.
  apply H.
  exact Hstep.
Qed.

(* Shape #1: if `P` is strongly normalising, then so is `λx. P` *)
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

(* strongly normalising term has no infinite path *)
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

(* Shape #2: `x P1 ... Pn` *)

Inductive neutral : term -> Prop :=
| ne_var n   : neutral (var n)
| ne_app M N : neutral M -> neutral (app M N).

(* term stays neutral after `step` *)
Lemma neutral_step M N : step M N -> neutral M -> neutral N.
Proof.
  intro Hstep.
  induction Hstep; intro H; inversion H; subst.
  - inversion H1.                      (* `λx. P` is not neutral *)
  - apply ne_app. apply IHHstep. assumption.
  - apply ne_app. assumption.
Qed.

(* if `M` is `x P1 ... Pn`, then `M N` stops as soon as `M` and `N` do *)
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