(* terms, `step` and `SN` *)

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

(* every reduction path from `M` stops *)
Inductive SN (M : term) : Prop :=
| SN_intro : (forall N, step M N -> SN N) -> SN M.
