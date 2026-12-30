(** definitions needed to state the theorem, and the only ones a reader must trust *)

Inductive term : Type :=
| var : nat -> term
| app : term -> term -> term
| lam : term -> term.

Fixpoint rename (r : nat -> nat) (t : term) : term :=
  match t with
  | var n => var (r n)
  | app s t => app (rename r s) (rename r t)
  | lam s => lam (rename
    (fun n => match n with 0 => 0 | S m => S (r m) end) s) (* leave the variable of this `λ` alone *)
  end.

Definition shift := rename (fun n => S n).

Fixpoint subst (f : nat -> term) (t : term) : term :=
  match t with
  | var n   => f n
  | app s t => app (subst f s) (subst f t)
  | lam s   => lam (subst
    (fun n => match n with 0 => var 0 | S m => shift (f m) end) s) (* always `shift` when moving inside a `λ` *)
  end.

(* β-reduction *)
Definition beta (P Q : term) : term :=
  subst (fun n => match n with 0 => Q | S m => var m end) P.

Inductive step : term -> term -> Prop :=
(* `(λx. P) Q => P[x := Q]` *)
| step_beta P Q       : step (app (lam P) Q) (beta P Q)

(* `(P1 => P2) -> (λx. P1 => λx. P2)` *)
| step_lam P1 P2      : step P1 P2 -> step (lam P1) (lam P2)

(* `(P1 => P2) -> (P1 Q => P2 Q)` *)
| step_appl P1 P2 Q   : step P1 P2 -> step (app P1 Q) (app P2 Q)

(* `(Q1 => Q2) -> (P Q1 => P Q2)` *)
| step_appr P Q1 Q2   : step Q1 Q2 -> step (app P Q1) (app P Q2).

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

(* `M` has an infinite reduction path *)
Definition infinite (M : term) : Prop :=
  exists f : nat -> term, f 0 = M /\ forall i, step (f i) (f (S i)).

Example Omega_infinite : infinite Omega.
Proof.
  exists (fun _ => Omega); split; [reflexivity |].
  intros _; exact (step_beta _ _).
Qed.

(** Omega Theorem (Theorem 4.13), proved in `OmegaTheorem.v` *)
Definition omega_theorem : Prop :=
  forall M, infinite M -> substring Omega M.
