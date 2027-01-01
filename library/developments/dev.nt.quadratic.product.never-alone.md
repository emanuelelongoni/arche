---
id: dev.nt.quadratic.product.never-alone
title: Can such an equation fail at just one place?
status: draft
commission: the reading "what-all-places-together-know" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.quadratic.product.never-alone/checks/
mathematics: dev.nt.quadratic.product.never-alone/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: nt.quadratic.symbol, capability: apply}
  - {atom: nt.quadratic.formulas, capability: apply}
---

The equation $z^2 = -x^2 - y^2$ *fails* in the real numbers: apart from zero it has no solution there. It also fails at the prime $2$, that is, it has only the solution zero in $\mathbb{Q}_2$. It fails nowhere else. The equation $z^2 = -x^2 + 3y^2$ fails at $2$ and at $3$. And $z^2 = 3x^2 + 5y^2$ fails at $3$ and at $5$.

We would like to have an equation that fails at a single place. Let it be the prime $3$. So we look for two integers $a$ and $b$ such that $z^2 = ax^2 + by^2$ has only the solution zero in $\mathbb{Q}_3$, but other solutions in the real numbers and in $\mathbb{Q}_p$ for every prime $p \ne 3$.

:::write guess line
Which $a$ and $b$ would you try? What could you change if something goes wrong?
:::

## Repair one place, break another

Recall [how to compute](/read/dev.nt.quadratic.formulas.every-second-number). The symbol $(a, b)_v$ is $-1$ if the equation fails at the place $v$, and $1$ if not. It respects products in $a$ and in $b$. Only the place $\infty$, the prime $2$ and the primes that occur in $a$ or $b$ can fail.

:::note
*The rules.* At $\infty$ the symbol is $-1$ exactly if both numbers are negative. For an odd prime $p$ and units $u$, $w$ we have $(u, w)_p = 1$, and $(p, u)_p = 1$ exactly if $u$ is a square modulo $p$. At $2$ the symbols of $-1$, $2$ and $5$ with each other are $1$, except $(-1, -1)_2 = (2, 5)_2 = -1$. And $(a, -a)_v = 1$ always.
:::

To fail at $3$ is easy. Let $a$ leave the remainder $2$ modulo $3$, and let $b = 3$. Then $(a, 3)_3 = -1$, because $2$ is not a square modulo $3$. So take $a = -1$. This gives $z^2 = -x^2 + 3y^2$, and it also fails at $2$. The reason is that $-1$ and $3$ both leave the remainder $3$ modulo $4$. So we change $a$ to $5$, which leaves the remainder $1$.

:::pause
Where does $z^2 = 5x^2 + 3y^2$ fail? And where does $z^2 = -7x^2 + 3y^2$ fail, for which $-7$ is even a square in $\mathbb{Q}_2$?
+++
The first does not fail at $2$, for $3$ is $-5$ times a square there, and $(5, -5)_2 = 1$. But now $5$ divides a coefficient, and $3$ is not a square modulo $5$. So it fails at $3$ and at $5$.

The second does not fail at $2$ nor at $\infty$. At $3$ it fails, since $-7$ leaves the remainder $2$. And $3$ is not a square modulo $7$, for the squares are $1$, $2$ and $4$. So it fails at $3$ and at $7$.
:::

It is like a [bump under a carpet][^carpet]. One presses it down at $2$, and it comes up at $5$ or at $7$. Try a few more. You may take larger numbers, or more primes.

[^carpet]: ![board]
  Each row is an equation, given by its two coefficients $a$ and $b$. A dot stands at each place where it fails.

::drills which-places

:::pause
What do you notice about the *number* of the places?
+++
In all these examples it is even. It can be $0$ or $2$, and with more primes also larger. For example $z^2 = -x^2 + 4389y^2$ with $4389 = 3 \cdot 7 \cdot 11 \cdot 19$ fails at exactly these four primes. But we have not met the number $1$. Is this always so?
:::

::live nt-quadratic/board

## The law

:::atom nt.quadratic.product | Hilbert's product formula
Let $a$ and $b$ be fractions other than $0$. Then $(a, b)_v = 1$ for all places $v$ but finitely many, and
$$\prod_v (a, b)_v = 1 .$$
So the number of places at which $z^2 = ax^2 + by^2$ fails is finite and even.
:::

What happens at $3$ seems to know nothing of what happens at $7$. The fields $\mathbb{Q}_3$ and $\mathbb{Q}_7$ are built from the same fractions, but with two sizes that know nothing of each other. And still the answer at the last place follows from the answers at all the others.

:::note
*A likeness.* The [sizes of a fraction](/read/dev.nt.places.approximation.who-pays) at all places also have the product $1$. There the proof was one line, since each prime pays for itself. Here different primes have to agree with each other, and that lies deeper.
:::

How can one prove it? We have *all* pairs of fractions before us. But both sides respect products. If the formula holds for $a, b$ and for $a', b$, then it holds for $aa', b$. The same is true for $b$. Every fraction other than $0$ is a product of $-1$, of primes and of their inverses. And $\frac1p$ is $p$ times a square, so it has the same symbols as $p$. So it is enough to prove it if $a$ and $b$ are $-1$ or primes.

:::pause
Why may we even suppose that $a$ and $b$ are different primes, or that $a = -1$? *Hint:* use $(p, -p)_v = 1$.
+++
We have $(p, p)_v = (p, -p)_v\,(p, -1)_v = (p, -1)_v$ at every place. So the pair $p, p$ can be replaced by $-1, p$.
:::

Now only a few kinds of pairs remain. For $-1, -1$ the symbol is $-1$ at $\infty$ and at $2$, and nowhere else. For $-1, 2$ there is the solution $1 = -1 + 2$. So let $p$ be an odd prime, and look at the pair $-1, p$. Only the places $p$ and $2$ can fail.

:::pause
When does $z^2 = -x^2 + py^2$ fail at $p$, and when at $2$? What does the product formula *claim*, if it holds for this pair?
+++
It fails at $p$ exactly if $-1$ is not a square modulo $p$. At $2$ the prime $p$ is a square times $1$ or $5$ if it leaves the remainder $1$ modulo $4$, and a square times $-1$ or $-5$ if it leaves the remainder $3$. So the equation fails at $2$ exactly in the second case.

The formula claims that both happen for the same primes: *$-1$ is a square modulo $p$ if and only if $p$ leaves the remainder $1$ modulo $4$.*
:::

But this is [a well-known theorem](/atom/nt.reciprocity.minus-one)! The formula for the pair $-1, p$ is nothing else but this statement. The pair $2, p$ fails at $p$ exactly if $2$ is not a square modulo $p$. At $2$ it fails exactly if $p$ is a square times $5$ or $-5$, that is, if $p$ leaves the remainder $3$ or $5$ modulo $8$. So here the formula says: [$2$ is a square modulo $p$ if and only if $p$ leaves the remainder $1$ or $7$ modulo $8$](/atom/nt.reciprocity.two).

One kind is left, two different odd primes $p$ and $q$. At $p$ the question is whether $q$ is a square modulo $p$, and at $q$ whether $p$ is a square modulo $q$. At $2$ the equation fails [exactly if both leave the remainder $3$][^attwo] modulo $4$.

[^attwo]: At $2$ an odd prime is a square times $1$, $5$, $-1$ or $-5$, and $5$ has the symbol $1$ with $5$ and with $-1$. So only the signs matter, and $(-1, -1)_2 = -1$.

:::atom nt.reciprocity.reciprocity | Quadratic reciprocity
Let $p$ and $q$ be different odd primes. If at least one of them leaves the remainder $1$ modulo $4$, then $p$ is a square modulo $q$ if and only if $q$ is a square modulo $p$. If both leave the remainder $3$, then exactly one of them is a square modulo the other.
:::

:::pause
Check that this is the product formula for the pair $p, q$.
+++
The three signs are those at $p$, at $q$ and at $2$. Their product is $1$ if the signs at $p$ and $q$ are equal and the one at $2$ is $1$, or if they are different and the one at $2$ is $-1$. The sign at $2$ is $1$ if one of the primes leaves the remainder $1$ modulo $4$. These are the two cases of the law.
:::

So the product formula is proved, if one knows the law of reciprocity and the two rules for $-1$ and $2$. The law was first proved by Gauss, and the two rules are older. All three have proofs of their own: [for $-1$](/atom/nt.reciprocity.minus-one.proof-by-eulers-criterion), [for $2$](/atom/nt.reciprocity.two.proof-an-eighth-root-of-unity), and [for the law](/atom/nt.reciprocity.reciprocity.proof-dealing-cards), where it comes from dealing cards. Conversely the formula contains all three. *One line says what was said in three, and it treats all places alike.*

## The last place for nothing

What does one gain from this? If one knows the symbol at all places except one, one knows it there too. Often one chooses the most unpleasant place, which is $2$. Or one turns it around, and learns something about squares.

:::pause
Is $3$ a square modulo the prime $101$? Look at the equation $z^2 = 3x^2 + 101y^2$.
+++
It can only fail at $2$, $3$ and $101$. At $2$ it does not fail, since $101$ leaves the remainder $1$ modulo $4$. At $3$ we have to know whether $101$ is a square modulo $3$. The remainder is $2$, so it fails. The number of failures is even. So it fails at $101$ too, and $3$ is not a square modulo $101$.
:::

We did not compute a single square modulo $101$.

::drills use

::live nt-quadratic/board show=last

## Every even set

There is no equation that fails only at $3$. Is any other set of places impossible?

:::atom nt.places.even-sets | Nothing else is forbidden
Let $S$ be a set of places. There are fractions $a, b \ne 0$ such that $z^2 = ax^2 + by^2$ fails exactly at the places in $S$, if and only if $S$ is finite and has an even number of elements.
:::

One half of this we know. For the other half one has to construct $a$ and $b$. Here is only the plan. First one chooses an $a$ that is not a square at any place of $S$. Then one looks for a $b$ with the right symbols at finitely many places. This $b$ may need one new prime $\ell$. Here a theorem of Dirichlet helps: it finds [a prime in each class of remainders that are prime to the modulus](/atom/nt.places.even-sets.proof). And why does the equation not fail at the new prime $\ell$? This is the best step of the proof. *One need not check it.* At the places other than $\ell$ the equation fails exactly on $S$, and this is an even number of places. If it failed at $\ell$ too, the number would be odd.

:::recall guess
Which numbers did you try, and what went wrong?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An equation $z^2 = ax^2 + by^2$ with fractions $a, b \ne 0$ fails at an even number of places. So it never fails at just one.
- A formula that respects products needs to be proved only for $-1$ and the primes.
- For two different odd primes the product formula is the law of quadratic reciprocity.
- Whoever knows all places except one knows the last one too. This saves work, and it can also replace a check that one could not do.
:::

:::write whole-proof proof | The law from the formula
Suppose that somebody has proved the product formula in another way. Derive from it the law of quadratic reciprocity: for two different odd primes $p$ and $q$, tell when the two answers to "is $p$ a square modulo $q$?" and "is $q$ a square modulo $p$?" are equal. You may use the rules for the symbol at each single place.
+++ hint
Take the equation $z^2 = px^2 + qy^2$. At which places can it fail?
+++
Let $a = p$ and $b = q$. At $\infty$ the symbol is $1$, because $p$ is positive. At an odd prime other than $p$ and $q$ both numbers are units, and the symbol is $1$. So by the product formula
$$(p, q)_p\,(p, q)_q\,(p, q)_2 = 1 .$$
Here $(p, q)_p$ is $1$ exactly if $q$ is a square modulo $p$, and $(p, q)_q$ is $1$ exactly if $p$ is a square modulo $q$.

At $2$ we can write $p$ as a square times $\pm1$ or $\pm5$. The sign is $+$ if $p$ leaves the remainder $1$ modulo $4$, and $-$ if it leaves the remainder $3$. The same holds for $q$. The symbols of $5$ with $5$ and with $-1$ are $1$ at $2$. So $(p, q)_2$ is the symbol of the two signs. It is $-1$ if both signs are $-$, and otherwise $1$.

So if at least one of the primes leaves the remainder $1$ modulo $4$, then $(p, q)_p = (p, q)_q$, and the two answers are equal. If both leave the remainder $3$, then $(p, q)_p = -(p, q)_q$, and the two answers are different.
:::

## Problems

The first equation below you know in another form. Try it with remainders alone, without the symbol. The second one has four unknowns, and our law speaks only of three.

::problem x.nt.places.one-place

:::write three proof | For which primes is three a square?
Let $p$ be a prime other than $2$ and $3$. Show that $3$ is a square modulo $p$ if and only if $p$ leaves the remainder $1$ or $11$ modulo $12$.
+++ hint
At which places can $z^2 = 3x^2 + py^2$ fail?
+++
The equation $z^2 = 3x^2 + py^2$ can fail only at $2$, $3$ and $p$. It fails at $p$ exactly if $3$ is not a square modulo $p$. It fails at $3$ exactly if $p$ is not a square modulo $3$, that is, if $p$ leaves the remainder $2$ modulo $3$. It fails at $2$ exactly if $3$ and $p$ both leave the remainder $3$ modulo $4$, that is, if $p$ does.

The number of failures is even. So $3$ is a square modulo $p$ if and only if the equation fails at both of $2$ and $3$, or at neither of them. If it fails at neither, $p$ leaves the remainder $1$ modulo $4$ and modulo $3$, and so $1$ modulo $12$. If it fails at both, $p$ leaves the remainder $3$ modulo $4$ and $2$ modulo $3$, and so $11$ modulo $12$. Conversely, for the remainder $1$ modulo $12$ it fails at neither, and for $11$ at both. For example $5^2 = 3 + 2 \cdot 11$ and $4^2 = 3 + 13$.
:::
