---
id: dev.grp.foundations.order-of-power.come-back
title: When do the powers of an element come back?
status: draft
commission: come-back in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows the laws of exponents: why the powers of an element are either all different or go round in
  one circle, how the length of the circle decides which powers agree, and how to find the order of every power
  without calculating it.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.laws-of-exponents, capability: apply}
---

Walk round the face of a clock [in steps of five hours][^steps]. Begin at $12$, which we call $0$. You come to $5$, $10$, $3$, $8$, and so on. After twelve steps you are back, and you have been at every hour.

Now walk in steps of eight. You come to $8$, to $4$, and to $0$. After three steps you are back, and you have seen only three hours.

[^steps]: ![steps]
  Steps of five hours and steps of eight hours, beginning at the top. The hours with a dark dot are visited.

:::pause
How many hours do you visit in steps of nine? Can you tell, without walking, for steps of any length?
+++
In steps of nine you come to $9$, $6$, $3$ and $0$, four hours. The second question needs some thought. We shall answer it for all groups at once.
:::

::live grp-foundations/dial

:::write guess short | A guess
On a dial with $n$ hours you walk in steps of $k$ hours. After how many steps are you back at the start for the first time? Write down a rule, and try it on steps of five, eight and nine on a dial with twelve hours.
:::

## A walk in a group

Let $g$ be an element of a group. Begin at $e$ and multiply by $g$ again and again:

$$e, \quad g, \quad g^2, \quad g^3, \quad \ldots$$

On the clock the operation is addition modulo $12$, and $g^k$ is the hour $k \cdot g$. What can happen? Perhaps all these powers are different. Or some two of them are equal, and the walk has come to a place where it was before.

:::pause no
Can the first place that you meet again be another one than the start?
+++
No. Suppose $g^i = g^j$ with $0 < j < i$. Multiply by $g^{-1}$. Then $g^{i-1} = g^{j-1}$, so there was an earlier meeting. Go on like this until you reach $g^{i-j} = e$. The walk was back at the start before it came to $g^i$.
:::

So a walk in a group [has no tail][^tail]. It is a circle, or it never comes back. If it is a circle, one number describes it: its length.

[^tail]: ![tail]
  Three shapes: a circle through $e$, a line without end, and a circle with a tail. The green dot is the start. The third shape does not occur in a group.

:::atom grp.foundations.order-of-element | The order of an element
Let $g$ be an element of a group. If $g^k = e$ for some $k \ge 1$, the least such $k$ is the *order* of $g$. We write $|g|$ for it. If there is no such $k$, then $g$ has *infinite order*, $|g| = \infty$.
:::

:::aloud
$g^k$ | g to the k
$|g|$ | the order of g
:::

The order of $e$ is $1$, and no other element has the order $1$. On the clock $5$ has order $12$, and $8$ has order $3$.

:::atom grp.foundations.eg-quarter-turn-and-shear | A turn and a shear
Among the invertible real $2 \times 2$ matrices, the quarter turn

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$$

has order $4$. For $A^2 = -I$, so $A^4 = I$, and none of $A$, $A^2 = -I$, $A^3 = -A$ is $I$. The matrix

$$B = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad B^m = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix},$$

has infinite order, since $B^m \neq I$ for every $m \ge 1$.
:::

## Which powers agree?

If the circle has $n$ places, it does not matter whether one goes $k$ steps or $k + n$ steps. So only [the remainder of $k$][^line] on division by $n$ counts.

[^line]: ![line]
  An element $g$ of order $4$. Above the line stands the exponent, below it the power. At the dark dots the power is $e$.

:::atom grp.foundations.distinct-powers | Equal powers
1. Let $|g| = n$ be finite. Then $g^i = g^j$ exactly when $n$ divides $i - j$. So $e, g, \ldots, g^{n-1}$ are $n$ different elements, and every power of $g$ is one of them.
2. If $|g|$ is infinite, all the powers $g^k$ with $k$ in $\mathbb{Z}$ are different.
:::

:::atom grp.foundations.distinct-powers.proof-reduce-to-one-power | Bring everything to one side
The equation $g^i = g^j$ says the same as $g^{i-j} = e$. So we only have to know which powers are $e$.

Let $|g| = n$, and divide: $k = qn + r$ with $0 \le r < n$. Then $g^k = (g^n)^q g^r = g^r$. If this is $e$, then $r = 0$, for $n$ is the least positive exponent with this property. So $g^k = e$ exactly when $n$ divides $k$.

Two different exponents from $0$ to $n - 1$ differ by less than $n$, so they give different elements. And $g^k = g^r$ says that every power is one of these.

If $|g|$ is infinite, no positive $k$ satisfies $g^k = e$. And no negative one does, since then $g^{-k} = e$ too. So only $k = 0$ is left.
:::

What this proof says about the equation $g^k = e$ is used so often that one should remember it by itself.

:::atom grp.foundations.exponent-divisibility-criterion | The exponents that give the identity
If $g$ has the finite order $n$, then $g^k = e$ exactly when $n$ divides $k$. If $g$ has infinite order, then $g^k = e$ only for $k = 0$.
:::

::drills which-powers-agree

:::atom grp.foundations.false-kth-power-trivial-means-order-k | One equation is not enough
*"If $g^k = e$ with $k \ge 1$, then $|g| = k$."*

On the clock $12 \cdot 6 = 0$, but $6$ has order $2$. The equation $g^k = e$ only says that $|g|$ divides $k$.
:::

:::pause
You know that $g^{12} = e$. Which powers of $g$ is it enough to calculate to be sure that the order is $12$?
+++
The order divides $12$. If it is not $12$, it divides $6$ or $4$. So it is enough to see that $g^6 \neq e$ and $g^4 \neq e$. In general let $g^k = e$ with $k \ge 1$. If $g^{k/p} \neq e$ for each prime $p$ that divides $k$, the order is $k$. For a proper divisor of $k$ divides one of the numbers $k/p$.
:::

::drills pin-down-the-order

## In a finite group everyone comes back

:::atom grp.foundations.finite-group-is-torsion | Finite groups
Let $|G|$ be the number of elements of $G$, also called the *order* of $G$. In a finite group $G$ every element has finite order, and $|g| \le |G|$.
:::

:::atom grp.foundations.finite-group-is-torsion.proof-two-powers-coincide | One place too few
Let $G$ have $N$ elements. The $N + 1$ powers $g^0, g^1, \ldots, g^N$ have only $N$ places. So two of them are equal, $g^i = g^j$ with $0 \le j < i \le N$. Then $g^{i-j} = e$, and $1 \le i - j \le N$. So $g$ has finite order, and $|g| \le N$.
:::

:::atom grp.foundations.torsion | Two words
An element of finite order is also called a *torsion* element. In a *torsion group* every element has finite order. In a *torsion-free* group only $e$ has finite order.
:::

So every finite group is a torsion group. What about the converse?

:::atom grp.foundations.false-torsion-group-is-finite | Short walks in a large group
*"A group in which every element has finite order is finite."*

Take all infinite sequences of zeros and ones, and add them place by place modulo $2$. Each sequence added to itself gives the zero sequence. So every element has order $1$ or $2$, and yet there are infinitely many.
:::

::drills finite-order-or-not

## Longer steps on the same circle

Back to the clock. The hour $k$ is the $k$-th multiple of the hour $1$, which has order $12$. So our question is this. If $g$ has order $n$, what is the order of $g^k$?

We look for the least $m \ge 1$ with $g^{km} = e$. That is the least $m \ge 1$ for which $n$ divides $km$. So it has become a question about integers.

:::atom grp.foundations.order-of-power | The order of a power
1. If $|g| = n$ is finite, then (with $\gcd(n, 0) = n$)
$$|g^k| = \frac{n}{\gcd(n, k)} .$$
2. If $|g|$ is infinite and $k \neq 0$, then $|g^k|$ is infinite.
:::

:::atom grp.foundations.order-of-power.proof-solve-the-divisibility | Cancel what they share
Let $d = \gcd(n, k)$, and write $n = dn'$ and $k = dk'$. Then $n'$ and $k'$ have no common divisor except $1$ and $-1$. We have

$$n \mid km \iff n' \mid k'm \iff n' \mid m .$$

First we have divided by $d$. In the second step we have used that $n'$ and $k'$ have no common divisor except $1$ and $-1$. So the least $m \ge 1$ is $n'$, and this is $n/d$.

If $|g|$ is infinite and $(g^k)^m = e$, then $km = 0$. As $k \neq 0$, we get $m = 0$. So no $m \ge 1$ gives $e$, and $g^k$ has infinite order.
:::

:::aloud
$n \mid km$ | n divides k m
$\gcd(n, k)$ | the greatest common divisor of n and k
$\iff$ | exactly when
:::

:::atom grp.foundations.eg-orders-of-residues-mod-12 | All the hours
The order of the hour $k$ is $12/\gcd(12, k)$. So in steps of $k$ hours one visits $12/\gcd(12, k)$ hours.

| hour | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| order | $1$ | $12$ | $6$ | $4$ | $3$ | $12$ | $2$ | $12$ | $3$ | $4$ | $6$ | $12$ |
:::

:::atom grp.foundations.false-order-of-power-is-n-over-k | Not just n/k
*"If $|g| = n$, then $|g^k| = n/k$."*

This holds if $k$ is a positive divisor of $n$. But for $n = 6$ and $k = 4$ the number $6/4$ is not even whole. The fourth multiple of $1$ modulo $6$ is $4$, and $4, 2, 0$ are its multiples. So the order is $3 = 6/\gcd(6, 4)$.
:::

The steps of eight and the steps of four visit [the same hours][^same], but in the opposite direction. The hours are the same because $\gcd(12, 8) = 4 = \gcd(12, 4)$.

[^same]: ![same]
  Steps of eight hours and steps of four hours. The dark dots are the hours that are visited.

::live grp-foundations/dial show=why

:::recall guess
Your rule for a dial with $n$ hours can now be compared with $n/\gcd(n, k)$. Do they agree when $k$ does not divide $n$?
:::

:::atom grp.foundations.powers-of-a-power | The same places
Let $|g| = n$ be finite, and let $\langle x \rangle$ be the set of all powers of $x$.

1. With $d = \gcd(n, k)$ we have $\langle g^k \rangle = \langle g^d \rangle$. This set has $n/d$ elements.
2. $\langle g^j \rangle = \langle g^k \rangle$ holds exactly when $\gcd(n, j) = \gcd(n, k)$, and also exactly when $|g^j| = |g^k|$.
3. All powers of $g$ are powers of $g^k$ exactly when $\gcd(n, k) = 1$.
:::

:::aloud
$\langle g^k \rangle$ | the subgroup generated by g to the k
:::

An element $x$ of finite order has exactly $|x|$ different powers. So $\langle x \rangle$ has $|x|$ elements. For the first part, $k$ is a multiple of $d$. So each power of $g^k$ is a power of $g^d$. The element $g^k$ has order $n/d$, and so has $g^d$, since $d$ divides $n$. So both sets have $n/d$ elements, and they are equal. If the greatest common divisors of $j$ and $k$ with $n$ are equal, the sets are equal by the first part. If the sets are equal, they have equally many elements, so the orders are equal, and so are the greatest common divisors. The third part is the second one with $j = 1$.

:::pause
Let $|g| = 100$. What is the order of $g^{35}$? Is $g^5$ a power of $g^{35}$?
+++
$\gcd(100, 35) = 5$, so the order is $20$. And $g^5$ is a power of $g^{35}$, for $5$ and $35$ have the same greatest common divisor with $100$. Indeed $3 \cdot 35 = 105$, so $(g^{35})^3 = g^{105} = g^5$.
:::

::drills longer-steps

## Equations among the powers

How many powers $x$ of $g$ satisfy $x^8 = e$, if $g$ has order $12$? For $x = g^j$ the equation says that $12$ divides $8j$. That is, $3$ divides $j$. So there are [four solutions][^roots], $e, g^3, g^6, g^9$. They are also the solutions of $x^4 = e$. The number $8$ has been replaced by $\gcd(12, 8)$.

[^roots]: ![roots]
  The hours $x$ with $8x = 0$. They are the corners of a square, the multiples of $3$.

:::atom grp.foundations.roots-of-identity-among-powers | How many solutions?
Let $|g| = n$ be finite, let $m$ be an integer, and let $d = \gcd(m, n)$. Exactly $d$ powers $x$ of $g$ satisfy $x^m = e$. They are the powers of $g^{n/d}$.
:::

For $x = g^j$ the equation says that $n$ divides $jm$. As before, this holds exactly when $n/d$ divides $j$. So the solutions are the powers of $g^{n/d}$. This element has order $d$, so there are $d$ of them.

::live grp-foundations/dial show=roots

:::atom grp.foundations.eg-powers-of-an-element-of-order-100 | Order one hundred
Let $|g| = 100$. The powers $x$ of $g$ with $x^{15} = e$ are $e, g^{20}, g^{40}, g^{60}, g^{80}$, since $\gcd(100, 15) = 5$. The powers of order $10$ are $g^{10}, g^{30}, g^{70}, g^{90}$. For $g^k$ has order $10$ exactly when $\gcd(100, k) = 10$.
:::

In a whole group there can be more solutions. In the group of the sequences of zeros and ones, $x^2 = e$ has infinitely many.

::drills how-many-solutions

## One number for the whole group

:::atom grp.foundations.exponent-of-group | The exponent of a group
If there is an integer $n \ge 1$ with $x^n = e$ for all $x$ in $G$, the least such $n$ is the *exponent* of $G$.
:::

:::pause
What is the exponent of $S_3$, the group of the permutations of three things? Is it the order of an element?
+++
The orders are $1$, $2$ and $3$. So $x^n = e$ for all $x$ exactly when $n$ is divisible by $2$ and by $3$. The least such $n$ is $6$. No element has order $6$.
:::

:::atom grp.foundations.exponent-and-element-orders | The least common multiple
A group has an exponent exactly when all its elements have finite order and only finitely many different orders occur. Then the exponent is the least common multiple of these orders. So every finite group has one, since no order in it is greater than $|G|$.
:::

For $x^n = e$ says that $|x|$ divides $n$. So the $n \ge 1$ with $x^n = e$ for all $x$ are the positive common multiples of all orders. If there is one, every order divides it, so only finitely many orders occur. Conversely, finitely many positive integers always have a common multiple, for instance their product.

::drills for-all-at-once

## What to take with you

- Bring an equation between powers to the form $g^k = e$. If $g$ has finite order, it is then a question about divisibility. If not, it says $k = 0$.
- If you know one exponent $k \ge 1$ with $g^k = e$, the order divides it. Test the exponents $k/p$ for the primes $p$ that divide $k$.
- If $g$ has the finite order $n$ and you want to know something about $g^k$, look at $\gcd(n, k)$.
- If there are more names than things, two names mean the same thing. This is how one shows that something comes back.

:::write whole-proof proof | A proof from memory
Let $g$ be an element of finite order $n$ in a group, and let $k$ be an integer. Prove that $g^k = e$ exactly when $n$ divides $k$. Then prove that $g^k$ has the order $n/\gcd(n, k)$.
+++ hint
Divide $k$ by $n$ with remainder. For the second part ask for which $m \ge 1$ the number $km$ is a multiple of $n$, and divide by the greatest common divisor.
+++
Write $k = qn + r$ with $0 \le r < n$. Then $g^k = (g^n)^q g^r = g^r$. As $n$ is the least positive exponent that gives $e$, this is $e$ exactly when $r = 0$, that is, when $n$ divides $k$.

Let $d = \gcd(n, k)$, $n = dn'$ and $k = dk'$. Then $\gcd(n', k') = 1$. For $m \ge 1$ we have $(g^k)^m = g^{km}$, and by the first part this is $e$ exactly when $n$ divides $km$, that is, when $n'$ divides $k'm$. As $n'$ and $k'$ are coprime, this holds exactly when $n'$ divides $m$. The least such $m$ is $n' = n/d$.
:::

## Problems

In the third problem you have to find the mistake in a proof. In the last one, try the example first. Then guess the general rule before you prove it.

::problem x.grp.foundations.order-of-power.03

::problem x.grp.foundations.order-of-power.06

::problem x.grp.foundations.order-of-element.04

::problem x.grp.foundations.order-of-power.20
