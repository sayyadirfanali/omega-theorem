(** Untyped lambda-terms with de Bruijn indices, and beta-reduction. *)

Inductive term : Type :=
| var : nat -> term
| app : term -> term -> term
| lam : term -> term.

Fixpoint rename (r : nat -> nat) (t : term) : term :=
  match t with
  | var n => var (r n)
  | app s t => app (rename r s) (rename r t)
  | lam s => lam (rename (fun n =>
      match n with 0 => 0 | S m => S (r m) end) s)
  end.

Definition shift := rename S.

Fixpoint subst (f : nat -> term) (t : term) : term :=
  match t with
  | var n => f n
  | app s t => app (subst f s) (subst f t)
  | lam s => lam (subst (fun n =>
      match n with 0 => var 0 | S m => shift (f m) end) s)
  end.

Definition beta (P Q : term) : term :=
  subst (fun n => match n with 0 => Q | S m => var m end) P.

Inductive step : term -> term -> Prop :=
| step_beta P Q : step (app (lam P) Q) (beta P Q)
| step_lam P P' : step P P' -> step (lam P) (lam P')
| step_appl P P' Q : step P P' -> step (app P Q) (app P' Q)
| step_appr P Q Q' : step Q Q' -> step (app P Q) (app P Q').
(** The substring relation (Definition 4.1), omega and Omega. *)


Inductive substring : term -> term -> Prop :=
| ss_var n : substring (var n) (var n)
| ss_skip P Q : substring (shift P) Q -> substring P (lam Q)
| ss_appl P Q Z : substring P Q -> substring P (app Q Z)
| ss_appr P Q Z : substring P Q -> substring P (app Z Q)
| ss_lam P Q : substring P Q -> substring (lam P) (lam Q)
| ss_app P1 P2 Q1 Q2 : substring P1 Q1 -> substring P2 Q2 ->
    substring (app P1 P2) (app Q1 Q2).

Definition omega := lam (app (var 0) (var 0)).
Definition Omega := app omega omega.

(** Example 4.2 (iii), with [Z] a free variable. *)
Example example_iii :
  substring omega (lam (lam (app (app (var 0) (var 5)) (var 0)))).
Proof.
  apply ss_skip, ss_lam, ss_app; [apply ss_appl |]; constructor.
Qed.

(** Example 4.2 (ix). *)
Example example_ix : ~ substring omega (lam (app (var 0) (lam (var 0)))).
Proof.
  unfold omega; intro H.
  repeat match goal with
  | H : substring _ _ |- _ => cbv in H; inversion H; clear H; subst
  end.
Qed.
(** The statement of the Omega theorem (Theorem 4.13). Not yet proved. *)


Definition infinite (M : term) : Prop :=
  exists f : nat -> term,
    f 0 = M /\ forall i, step (f i) (f (S i)).

Example Omega_infinite : infinite Omega.
Proof.
  exists (fun _ => Omega); split; [reflexivity |].
  intros _; exact (step_beta _ _).
Qed.

Definition omega_theorem : Prop :=
  forall M, infinite M -> substring Omega M.
