# The Omega theorem in Rocq

This is a constructive Rocq 9 formalisation of the Omega Theorem by Morten Heine Sørensen.
It follows the proof in the paper *Perpetual Reductions in λ-Calculus*

There are many terms in Lambda Calculus which can be reduced forever.
One of the simpler ones is called `Ω`, which is defined to be `(λx. x x) (λx. x x)`.
It can be reduced forever, as it clearly reduces to itself.

`Ω` in some sense could be considered the essence of non-termination.
The Omega Theorem makes this intuition precise.
It says that if a term can be reduced forever, then `Ω` is *embedded* in it.
We define both of these precisely below.

Ensuring `Ω` is not embedded in a term doesn't just ensure termination (strong normalisation).
We also provide a numerical limit on how many steps such a term (without `Ω` embedded) can take.

## Infinite Runs

A λ-term **reduces** by replacing a variable with an argument, like this

```
(λx. y x) z  →  y z
```

In general, one **step** turns `(λx. P) Q` into `P` with every `x` replaced by `Q`.
A step can happen anywhere inside a term, so there can be many different ways to reduce the same term.

This lets us say exactly what we mean by running forever:

- A term **can run forever** if there is some way to reduce it which never ends.
- A term **terminates** if every way to reduce it ends. This is called strong normalisation.

For example, `(λx. w) Ω` can run forever.
It reduces to `w` in one step, but we can also keep reducing the `Ω` inside it.

The **size** of a term is the number of variables, applications and `λ`s in it.

In many cases, like the first one here, reduction causes the term to get smaller.
The `λ` and the application are gone, but the `z` only moved to a different place.
So the size goes from 6 to 3.

If every single step is like this one, then the term must terminate, as the size cannot go down forever.

It means that a λ-term which can indeed run forever must have something else inside.

As a motivating example, take a look at this term

```
(λx. x x) (a b c)  →  (a b c) (a b c)
```

`λx. x x` uses `x` two times.
This means it makes two copies of whatever argument is passed to it.
This can lead to the resulting term getting bigger. Here, the size goes from 10 to 11.

We call a `λ` which uses its variable two or more times a **duplicator**.

The smallest example of a duplicator is `λx. x x`, which we call `ω` (small omega).

This term can make copies of whatever it is passed, but the term above still cannot run forever.
Once the copies are made, the duplicator itself is spent.
So, the resulting term got bigger, but there is no duplicator left to make any more copies.

What if the argument is also a duplicator?
The first duplicator gets spent, but it leaves behind copies of the second one, and these can continue the work.
It is kinda like living beings reproducing. Each one dies, but there is always a next generation.

The easiest way to do this is to pass `ω` as the argument to another `ω`

```
(λx. x x) (λx. x x)  →  (λx. x x) (λx. x x)  →  ...
```

This is the `Ω` we met before.
Note that a duplicator never copies itself. It only copies its argument, which here happens to be the same term.

## What Embedding Means

`Ω` is merely one example of a term which can run forever.
In fact, it's the simplest example.
But there are many others which run forever using a similar mechanism, with an additional **effect**.

| Term | Effect |
| --- | --- |
| `(λx. x x y) (λx. x x y)` | adds one more `y` at the end each time |
| `(λx. f (x x)) (λx. f (x x))` | puts one more `f` around itself each time |
| `(λx. λv. x x) (λx. λv. x x)` | puts one more `λv` around itself each time |

None of these terms have `λx. x x` written inside as a subterm. But the same mechanism is at work.

Take the first one. If we delete the `y` in both halves, we get `Ω`.
Similarly, we can chip away the `f` or the `λv`, and also get `Ω`.

To make this precise, we have to say what we can delete.
There are only three ways, and each one replaces a part of the term with something directly inside it:

| Delete | From | To | Condition |
| --- | --- | --- | --- |
| an argument | `P Q` | `P` | |
| a function | `P Q` | `Q` | |
| a `λ` | `λx. P` | `P` | `P` does not use `x` |

A term `M` **embeds** a term `N` if we can turn `M` into `N` with these deletions, done anywhere in the term and any number of times.
We also say that `N` is embedded in `M`. So, each term in the table embeds `Ω`.

This is the same idea as *homeomorphic embedding* on trees, where one tree is embedded in another if we can get it by deleting nodes.
The only addition is the condition on `λ`, so that no variable loses the `λ` it belongs to.

Now we ask the question: Is there a term that can run forever in a completely different way, with no `Ω` in it?

The **Omega Theorem** answers **No.** In other words, every single λ-term **which can run forever** must **embed `Ω`**.

It is important to note that the converse is not true.
For example, `(λx. y x x) (λx. y x x)` does embed `Ω`, but it terminates after just one step, as `y` at the front blocks any further reduction.

So, an embedded `Ω` is necessary but not sufficient to run forever.
We cannot hope to fix this with a better check.
If a program could always tell whether a term can run forever, it would solve the halting problem.

## Duplicator Pairs

There are many ways to delete parts of a term, and we do not want to try all of them.
But we can find an embedded `Ω` by just counting.

Let's start with `ω`.
If a `λ` uses `x` two or more times, we can delete everything in its body except two uses of `x` and the application which joins them.
This leaves `λx. x x`. So

> A term embeds `ω` exactly when it has a duplicator.

Now, `Ω` is an application with an `ω` in each half.
So we look for an application that has a duplicator somewhere in its left half, and a duplicator somewhere in its right half.
We call this a **duplicator pair**. So

> A term embeds `Ω` exactly when it has a duplicator pair.

A term that has no duplicator pair is called **pair-free**.

| Term | Duplicators | Pair-free? |
| --- | --- | --- |
| `(λx. x x) (a b c)` | one, in the left half | yes |
| `λx. (x x) (λz. z z)` | two, but one is inside the other | yes |
| `(λx. x x y) (λx. x x y)` | one in each half | no |

The second term is important.
It has two duplicators, but no application has one in each half.
The two duplicators must be side by side, and not one inside the other.

This means that we do not have to think about deletion in the main proof. We only have to show this:

> **A pair-free term always terminates.**

## The Intuition behind the Proof

Think of the duplicators in a term as its fuel.

When a duplicator reduces, it gets spent.
The term can get bigger, but it has used some of its fuel.

The only way to get more fuel is to copy it.
For this, a duplicator must have another duplicator in its argument.
But that is a duplicator pair, and a pair-free term does not have one.

So a pair-free term can use its fuel, but it can never make more.
Compare this with `Ω`, where one duplicator is spent and one is copied in each step, so there are always two.

When there is no fuel left, each step makes the term smaller. Then it must terminate.

This also tells us how many steps a pair-free term can take.
A duplicator which uses its variable `c` times makes the term at most `c` times bigger, and it can do this only once.
So if we multiply these numbers for all the duplicators, and then multiply by the size of the term, we get a limit on the number of steps.

## Theorems

These are the major theorems formalised.

```coq
(* any pair-free term terminates (Proposition 4.12) *)
Theorem pair_free_SN M : pair_free M -> SN M.

(* any term which can run forever embeds `Ω` (Theorem 4.13) *)
Theorem omega_theorem M : infinite M -> substring Omega M.

(* any pair-free term terminates within `size M * uses M` steps *)
Theorem pair_free_bound M : forall k N,
  pair_free M -> run k M N -> k <= size M * uses M.

(* any term which can take more than `size M * uses M` steps embeds `Ω` *)
Theorem long_run_Omega M N k :
  run k M N -> size M * uses M < k -> substring Omega M.
```

The following definitions are used in the above theorems.

`SN M` means that `M` terminates. It quantifies over every possible step from `M`.

```coq
Inductive SN (M : term) : Prop :=
| SN_intro : (forall N, step M N -> SN N) -> SN M.
```

`infinite M` means that `M` can run forever. There is an infinite sequence of terms which starts at `M`, and each one reduces to the next.

```coq
Definition infinite (M : term) : Prop :=
  exists f : nat -> term, f 0 = M /\ forall i, step (f i) (f (S i)).
```

`substring P Q` means that `Q` embeds `P`. The first three rules are the three deletions, and the other three keep a part as it is.

```coq
Inductive substring : term -> term -> Prop :=
| ss_appl P Q Z       : substring P Q -> substring P (app Q Z)
| ss_appr P Q Z       : substring P Q -> substring P (app Z Q)
| ss_skip P Q         : substring (shift P) Q -> substring P (lam Q)
| ss_var n            : substring (var n) (var n)
| ss_lam P Q          : substring P Q -> substring (lam P) (lam Q)
| ss_app P1 P2 Q1 Q2  : substring P1 Q1 -> substring P2 Q2 ->
    substring (app P1 P2) (app Q1 Q2).
```

`run k M N` means that `M` reduces to `N` in exactly `k` steps.

```coq
Inductive run : nat -> term -> term -> Prop :=
| run_refl M       : run 0 M M
| run_cons k M N K : step M N -> run k N K -> run (S k) M K.
```

`size M` is the size of `M`, defined above.

`uses M` is a product with one number for each duplicator in `M`: how many times it uses its variable. If there are no duplicators, it is 1.

```coq
Fixpoint uses (t : term) : nat :=
  match t with
  | var n   => 1
  | app s u => uses s * uses u
  | lam s   => Nat.max 1 (count 0 s) * uses s
  end.
```

For example, `λx. x x (λz. z z z)` has two duplicators. One uses its variable 2 times and the other 3 times, so `uses` is `2 * 3 = 6`.

The theorem numbers are from the paper by van Raamsdonk, Severi, Sørensen and Xi (see [Credits](#credits)).
The last two theorems are not proved in the paper.

None of the proofs uses any axioms.

## Proofs

The proofs are explained in [PROOFS.md](PROOFS.md). In short:

- [`pair_free_SN`](PROOFS.md#pair_free_sn-pairfreev): Reducing the front either spends a duplicator or makes the term smaller. So, `(number of duplicators, size of term)` goes down lexicographically.

- [`SN_redex`](PROOFS.md#sn_redex-strongnormalisationv): It is enough to reduce at the front. If `Q` and the reduced term terminate, then every other order also terminates.

- [`pair_free_or_Omega`](PROOFS.md#pair_free_or_omega-omegatheoremv): If an application has a duplicator in each half, we can delete parts of it to get `Ω`.

- [`omega_theorem`](PROOFS.md#omega_theorem-omegatheoremv): A term which can run forever cannot be pair-free, so it embeds `Ω`.

- [`pair_free_bound`](PROOFS.md#pair_free_bound-boundv): `size * uses` goes down by at least 1 each time we reduce the front, and no other order can take more steps than this limit.

- [`long_run_Omega`](PROOFS.md#long_run_omega-boundv): A term which can take more steps than this limit also embeds `Ω`.

- [`pair_free_exponential`](PROOFS.md#pair_free_exponential-boundv): This limit is at most exponential in the size of the term.

## Differences from Morten's Paper

The paper follows a reduction strategy called `F2`.
`F2` requires knowledge, at each reduction step, of whether a part of the term terminates, which makes `F2` non-constructive as no program can decide this.

In order to stay constructive, we do not use `F2`.
Instead, we use well-founded induction on the measure `(duplicator count, term size)`.

These results in the paper are stronger than ours:

- Lemma 4.7 shows that every step keeps a term pair-free. We prove this only for the redex at the front.
- Lemma 3.18 gives the exact length of the longest reduction. We prove only the upper limit.

## Files

| File | Contents |
| --- | --- |
| [`Definitions.v`](theories/Definitions.v) | terms, `step` and `SN` |
| [`Substitution.v`](theories/Substitution.v) | standard facts about substitution |
| [`StrongNormalisation.v`](theories/StrongNormalisation.v) | `SN` for the three shapes, and `SN_redex` |
| [`Duplicators.v`](theories/Duplicators.v) | duplicators, `pair_free`, and what happens to them when a redex is reduced |
| [`PairFree.v`](theories/PairFree.v) | `pair_free_SN` |
| [`OmegaTheorem.v`](theories/OmegaTheorem.v) | `substring`, `Omega`, and `omega_theorem` |
| [`Runs.v`](theories/Runs.v) | reductions with a number of steps, and one half of Lemma 3.18 |
| [`Bound.v`](theories/Bound.v) | `uses`, `pair_free_bound`, `long_run_Omega`, and the exponential limit |

## Build

This needs Rocq 9.1.1 and rocq-stdlib 9.2.0.

Run `make` to check all the proofs at once.

`Print Assumptions` prints `Closed under the global context` for each main theorem.
This means that it uses no axioms including classical ones like LEM and DNE.

## Credits

The Omega theorem is by Morten Heine Sørensen. The proof here follows section 4 of:

> Femke van Raamsdonk, Paula Severi, Morten Heine B. Sørensen and Hongwei Xi. *Perpetual Reductions in λ-Calculus*. Information and Computation 149, 173–225 (1999).

### Authorship

Claude wrote most of the Rocq proofs and suggested the limit for the bound theorem.
The formulation, structure, and bound extensions are mine. I also verified and checked all the definitions and statements. The proofs are checked by the Rocq kernel.