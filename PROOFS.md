# Proofs

Let's see how the proofs of the major theorems work.
Words like *duplicator*, *pair-free* and *embeds* are defined in the [README](README.md).

We also need two more definitions:

- A **redex** is a part of the term of the form `(λx. P) Q`, which can be reduced.
- The **front** of a term is its leftmost symbol, ignoring the brackets.

Here are all the main proofs:

- [`pair_free_SN`](#pair_free_sn-pairfreev)
- [`SN_redex`](#sn_redex-strongnormalisationv)
- [`pair_free_or_Omega`](#pair_free_or_omega-omegatheoremv)
- [`omega_theorem`](#omega_theorem-omegatheoremv)
- [`pair_free_bound`](#pair_free_bound-boundv)
- [`long_run_Omega`](#long_run_omega-boundv)
- [`pair_free_exponential`](#pair_free_exponential-boundv)

## `pair_free_SN` (`PairFree.v`)

```coq
Theorem pair_free_SN M : pair_free M -> SN M.
```

This theorem proves that a pair-free term always terminates.

The idea is to find a measure which decreases lexicographically as we reduce the term.
That measure is `(number of duplicators, size of term)`.

We always look at the front of the λ-term, and find one of these three shapes:

1. `λx. P`: This cannot reduce as there is no argument present. So, we look at `P`, which is smaller in size and has no more duplicators than before.

2. `x P1 ... Pn`: This also cannot reduce, as a variable is not a function. So, we look at each `Pi`, which are also smaller.

3. `(λx. P) Q R1 ... Rn`: This is the tricky case, as we have to reduce it.

There are two possibilities in the third case:

1. `P` uses `x` at most once: This means `Q` is not copied. So, there are no more duplicators than before, and the size goes down.

2. `P` uses `x` multiple times: This means `λx. P` is in fact a duplicator. But since the term is assumed to be pair-free, `Q` must be duplicator-free. Reducing can then shoot the size up, as `Q` gets copied. But it also spends the duplicator `λx. P`, and the copies of `Q` don't bring any new ones. Thus the duplicator count goes down.

This is why we use the lexicographical ordering. The size is allowed to go up, as long as the duplicator count goes down.

For example, `(λx. x x) (a b c)` becomes `(a b c) (a b c)`.
The term size goes from 10 to 11, but the duplicator count goes from 1 to 0.

These numbers cannot go down forever, so the term must terminate.

One thing to notice is that a step can inadvertently change a normal `λ` into a duplicator.

For example

```
λx. λz. (λy. y y) (x z)   →   λx. λz. (x z) (x z)
```

The duplicator count goes from 1 to 2.
But this is not a concern, as both `λx` and `λz` have no argument and can never reduce.
But if we naively count both of them as duplicators, the measure won't go down.
Hence, we remove `λx` and `λz` first, and only then count the duplicators. Now, the count goes from 1 to 0.

The paper solves the same problem with a reduction strategy it calls `F2`.
We avoid it in favour of this to get a constructive proof (see [Differences from the Original Paper](README.md#differences-from-the-original-paper)).

We also need to prove the term stays pair-free after we have reduced it, so the same argument can be used again.
This is `pair_free_beta` in `Duplicators.v`. It follows from the same two possibilities:

1. If `P` uses `x` at most once, there is at most one copy of `Q`. If `Q` has a duplicator, then `λx. P` has none, so there is nothing for it to form a pair with.

2. If `P` uses `x` multiple times, `Q` has no duplicators. So, its copies cannot form a pair.

Finally, we only looked at reducing the front of the term.
The next proof shows why this is enough.

## `SN_redex` (`StrongNormalisation.v`)

```coq
Lemma SN_redex Q : SN Q ->
  forall P Rs, SN (apps (beta P Q) Rs) -> SN (apps (app (lam P) Q) Rs).
```

This theorem proves that it is enough to reduce at the front.

Say, someone chooses a different part of the term to reduce first.
We show that this also terminates (Corollary 3.2).

> If `Q` terminates, and `P[x := Q] R1 ... Rn` terminates, then `(λx. P) Q R1 ... Rn` terminates.

Any step must be in one of these: the redex at the front, `P`, `Q`, or one of the `Ri`.

- Steps in `P` and in the `Ri` can also be done after we reduce the redex. We know that this term terminates, so they cannot go on forever.

- Steps in `Q` cannot go on forever, because `Q` terminates.

- So the redex at the front must be reduced at some point, and then we have a term that terminates.

It is important to ensure that `Q` terminates separately.
For example, in `(λx. w) Ω`, the redex at the front deletes `Ω` and gives just `w`.
`w` terminates, but the original term can still run forever inside `Ω`.

## `pair_free_or_Omega` (`OmegaTheorem.v`)

```coq
Lemma pair_free_or_Omega t : pair_free t \/ substring Omega t.
```

This theorem proves that a term is either pair-free, or it embeds `Ω`.

- If a `λ` uses `x` multiple times, we delete everything in its body except two of those uses and the application which joins them. This leaves `ω`. So, each duplicator embeds `ω`.

- If an application has a duplicator in each half, then each half embeds `ω`. So, the application embeds `ω ω`, which is just `Ω`.

The proof is constructive. If the term is not pair-free, it shows how to delete parts of it to get `Ω`.

The opposite direction, that a pair-free term does not embed `Ω`, is also true (Remark 4.6).
Deleting parts of a term never adds a use, a duplicator or a pair, so we can never get `Ω` from a pair-free term.

Together, they give `pair_free_iff`: a term is pair-free exactly when it does not embed `Ω`.

The Omega Theorem does not need the opposite direction. We prove it for completeness.

## `omega_theorem` (`OmegaTheorem.v`)

```coq
Theorem omega_theorem M : infinite M -> substring Omega M.
```

This is the headline theorem. It says that any term which can run forever must embed `Ω`.

This is now simple.
We just take a term that can run forever.
If it is pair-free, it must terminate, which is a contradiction.
So it must embed `Ω`, as that is the only other option.

## `pair_free_bound` (`Bound.v`)

```coq
Theorem pair_free_bound M : forall k N,
  pair_free M -> run k M N -> k <= size M * copy M.
```

We know that a pair-free term terminates. Now we prove how many steps it can take.

Here `N` is any term we can reach from `M`, and not only the final one.
So, no matter how we reduce `M`, we can never take more steps than this.

In `pair_free_SN`, we used the measure `(number of duplicators, size of term)`.
It goes down each time we reduce the front, so the term must terminate.

But it doesn't tell us how many steps this takes.
When the duplicator count goes down by 1, the size is allowed to go up by any amount.
For example, both of these are a step down

```
(1, 10)  →  (0, 11)
(1, 10)  →  (0, 1000000)
```

But we know more than this.
If a duplicator uses its variable `c` times, the term gets less than `c` times bigger.

So, instead of counting each duplicator as 1, we count how many times it uses its variable, and multiply these numbers together.
This is `copy`.

Now we don't need two numbers any more. We can multiply them into one, `size * copy`.

For example, in `(λx. x x) (a b c)  →  (a b c) (a b c)`

- `size` goes from 10 to 11
- `copy` goes from 2 to 1, as the only duplicator is spent
- `size * copy` goes from 20 to 11

In general, say we reduce `(λx. P) Q` at the front, where `P` uses `x` exactly `c` times.
We have the same two possibilities as in `pair_free_SN`:

1. `c` is 0 or 1: This means `Q` is not copied. So, the size goes down, and `copy` doesn't go up.

2. `c` is 2 or more: This means `λx. P` is a duplicator, and `Q` must be duplicator-free. Only `Q` is copied, so the term gets less than `c` times bigger. But the duplicator is spent, and the copies of `Q` don't bring any new ones. So, `copy` gets exactly `c` times smaller.

In both cases, `size * copy` goes down by at least 1.
If it is 20 at the start, then there can be at most 20 steps at the front.

But what if someone reduces in a different order, and takes more steps?

We prove in `Runs.v` that they cannot gain anything by this (one half of Lemma 3.18):

1. `P` uses `x`: Any step they do in `Q` first can also be done later, in each copy of `Q`. So, reducing the front first never makes the reduction shorter.

2. `P` doesn't use `x`: Now `Q` gets deleted, and its steps are lost. So, the longest way is to finish `Q` first. We count these steps separately, and the limit has room for them, as `Q` is a part of the term.

## `long_run_Omega` (`Bound.v`)

```coq
Theorem long_run_Omega M N k :
  run k M N -> size M * copy M < k -> substring Omega M.
```

This is a stronger version of the Omega Theorem.

A term doesn't have to run forever for us to know that it embeds `Ω`.
It is enough if it can take more than `size * copy` steps.

The proof is simple.
If the term was pair-free, it could not take this many steps.
So it must embed `Ω`, as that is the only other option.

## `pair_free_exponential` (`Bound.v`)

```coq
Theorem pair_free_exponential M N k :
  pair_free M -> run k M N -> k ^ 7 <= size M ^ 7 * 3 ^ S (size M).
```

This theorem tells us how big the limit can get, if we only know the size of the term.

A duplicator needs space. To use its variable `c` times, it takes up about `2c + 1` of the size.
So, a term of size `n` can only have so many of them, and `copy` cannot be more than `3^((n + 1) / 7)`.

This means that a pair-free term of size `n` can take at most `n * 3^((n + 1) / 7)` steps.
For example, a term of size 20 can take at most `20 * 27 = 540` steps.

The 3 and 7 are there because using a variable 3 times gives the most for its space.
It multiplies `copy` by 3 and takes up 7.
The theorem uses 7th powers only to avoid fractions.

This only works for pair-free terms.
The paper shows that no program can compute such a limit for all terms that terminate (Proposition 3.27).
