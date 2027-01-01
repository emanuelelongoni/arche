---
id: dev.nt.remainders.negative-powers.second-factor
title: Why does $p^2$ divide the numerator of $1 + \frac12 + \cdots + \frac1{p-1}$ for primes $p \ge 5$?
status: draft
commission: the reading "which-congruences-hold-better-than" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.negative-powers.second-factor/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Add the fractions up to $\frac1{p-1}$ for a prime number $p$, and look at the numerator in lowest terms.

| $p$ | sum | numerator |
|---|---|---|
| $3$ | $\frac32$ | $3$ |
| $5$ | $\frac{25}{12}$ | $5^2$ |
| $7$ | $\frac{49}{20}$ | $7^2$ |
| $11$ | $\frac{7381}{2520}$ | $61 \cdot 11^2$ |
| $13$ | $\frac{86021}{27720}$ | $509 \cdot 13^2$ |

From $p = 5$ on the numerator is divisible by $p^2$. One factor $p$ is easily explained, as we shall see at once. But where does the second one come from? And why does it fail for $3$?

:::write guess line
What could make $3$ different from $5, 7, 11, \dots$?
:::

## The first factor

[Add the first term and the last][^pairs]:

$$\begin{aligned}\frac11 + \frac1{p-1} &= \frac p{p-1}, \\[4pt] \frac12 + \frac1{p-2} &= \frac p{2(p-2)}, \\[4pt] &\;\;\vdots \\[4pt] \frac1k + \frac1{p-k} &= \frac p{k(p-k)} .\end{aligned}$$

[^pairs]: ![pairs]
  The fractions for $p = 7$. Each arc joins two terms whose sum has the numerator $7$.

If $p$ is odd, the terms go into such pairs. So a factor $p$ stands in front of the whole sum. No denominator $k(p - k)$ is divisible by $p$, so nothing cancels it. This explains one factor, and it works for $3$ too. The second one looks like luck.

But look at what remains. If we add the pairs for all $k$ from $1$ to $p - 1$, each term is counted twice. With $S$ for the whole sum we have

$$2S = p \cdot \left( \frac1{1(p-1)} + \frac1{2(p-2)} + \cdots + \frac1{(p-1)1} \right) .$$

The second factor $p$ must be hidden in the bracket. We can find it if we reduce the fractions in the bracket modulo $p$.

## Fractions modulo $p$

If $p$ does not divide the denominator, a fraction has a place among the classes modulo $p$: $\frac ab$ is the one class that gives $a$ if it is multiplied by $b$. So $\frac12$ is the class that gives $1$ if it is multiplied by $2$. Modulo $7$ this is $4$. We can add, subtract and multiply these classes as we do with fractions. But we may divide or cancel only by a class other than $0$. For fractions $u$ and $v$ without $p$ in their denominators we write $u \equiv v \pmod{p^e}$ if $p^e$ divides the numerator of $u - v$ in lowest terms. For integers this is what it always was. Sums and products of such congruences are again congruences.

:::pause
In the bracket stands $\frac1{k(p-k)}$. What is this modulo $p$? Which sum has to be $0$?
+++
$p - k \equiv -k$, so $\frac1{k(p-k)} \equiv -\frac1{k^2}$. The bracket is, up to the sign, the sum of all $\frac1{k^2}$. Now if $k$ runs through all classes except $0$, so does its inverse. So the bracket is $-(1^2 + 2^2 + \cdots + (p-1)^2)$, written in another order.
:::

And [the sum of all squares modulo $p$ is $0$](/read/dev.nt.remainders.no-permutation.seven-against-three), unless $p - 1$ divides $2$. So for $p \ge 5$ the bracket is $0$ modulo $p$, and the second factor is found. For $p = 3$ the sum of the squares is $1 + 4 = 5$, not divisible by $3$. *The prime $3$ is no bad luck. It is the one odd prime for which $p - 1$ divides $2$.*

:::recall guess
The answer is a condition on $p - 1$.
:::

::drills fractions

## Cubes in the denominators

Now we understand enough to go further. What about $1 + \frac1{2^3} + \cdots + \frac1{(p-1)^3}$? For $p = 5$ the sum is

$$\begin{gathered}1 + \frac18 + \frac1{27} + \frac1{64} = \frac{2035}{1728}, \\ 2035 = 5 \cdot 11 \cdot 37 .\end{gathered}$$

Only one factor $5$. But for $p = 3$ it is $1 + \frac18 = \frac98$, and there are two factors $3$. It is just the other way round.

Let $p$ be an odd prime and $k \ge 1$ odd. We add the terms of $j$ and $p - j$ again. By the binomial theorem

$$\begin{aligned}j^k + (p - j)^k &\equiv j^k - j^k + kp\,j^{k-1} \\ &= kp\,j^{k-1} \pmod{p^2} .\end{aligned}$$

Here the factor $p$ comes with a companion, the exponent $k$. Divide by $j^k(p-j)^k$. On the right stands then $p$ times a fraction. If that fraction changes by a multiple of $p$, the product changes only by a multiple of $p^2$. So we may replace $j^k(p-j)^k$ by $-j^{2k}$, to which it is congruent modulo $p$:

$$\frac1{j^k} + \frac1{(p-j)^k} \equiv -\frac{kp}{j^{k+1}} \pmod{p^2} .$$

So modulo $p^2$ twice the sum is $-kp$ times the sum of all $\frac1{j^{k+1}}$. A second factor $p$ can come from two sides: from $k$, or from the sum, and the sum is $0$ modulo $p$ unless $p - 1$ divides $k + 1$.

:::atom nt.remainders.negative-powers | When there is a second factor $p$
Let $p$ be an odd prime and let $k \ge 1$ be odd. Then $p$ divides the numerator of

$$1 + \frac1{2^k} + \frac1{3^k} + \cdots + \frac1{(p-1)^k}$$

in lowest terms. And $p^2$ divides it if and only if $p - 1$ does not divide $k + 1$ or $p$ divides $k$.
:::

:::pause
Explain the two examples with cubes.
+++
For $p = 5$ and $k = 3$ the number $4$ divides $k + 1 = 4$, and $5$ does not divide $3$. So there is only one factor. For $p = 3$ and $k = 3$ the number $2$ divides $4$, so the sum does not help. But $p$ divides $k$, so the exponent brings the second factor itself.
:::

::live nt-remainders/numerators

::drills factors

## One polynomial at two points

There is a second way to the same factor, and it leads further. Take the polynomial

$$\begin{aligned}f &= (X - 1)(X - 2) \cdots (X - (p-1)) \\ &= X^{p-1} + c_{p-2}X^{p-2} + \cdots + c_1X + c_0 .\end{aligned}$$

For $p = 5$ it is $X^4 - 10X^3 + 35X^2 - 50X + 24$. All coefficients in the middle are divisible by $5$. This is no accident either.

:::pause
Modulo $p$ compare $f$ with $X^{p-1} - 1$. Which roots have they?
+++
By Fermat's theorem $X^{p-1} - 1$ is $0$ at all $p - 1$ classes other than $0$. So is $f$. The highest terms cancel. So if the difference of the two were not $0$, it would have a degree of at most $p - 2$, but at least $p - 1$ roots. Modulo a prime this is impossible, so the difference is $0$. So modulo $p$ the two are the same polynomial.
:::

:::atom nt.modular.linear-factors | All nonzero classes as roots of one polynomial
Let $p$ be a prime. Modulo $p$ the polynomials $X^{p-1} - 1$ and $(X - 1)(X - 2) \cdots (X - (p-1))$ are equal. So the coefficients $c_1, \dots, c_{p-2}$ are divisible by $p$.
:::

Now let $p \ge 5$. The value of $f$ at $0$ is $c_0 = (-1)(-2) \cdots (-(p-1)) = (p-1)!$, since $p - 1$ is even. And [at $p$ it is the same][^graph], for $f(p) = (p-1)(p-2) \cdots 1$. So

$$0 = f(p) - f(0) = c_1p + c_2p^2 + c_3p^3 + \cdots + p^{p-1} .$$

[^graph]: ![graph]
  The polynomial for $p = 5$, squeezed in height. It is symmetric about the middle between $0$ and $5$, and at both places it has the height $24$.

From the third term on everything is divisible by $p^3$. As $c_2$ is divisible by $p$, the second term is too. So $p^3$ divides $c_1p$, and $p^2$ divides $c_1$. But $c_1$ is our sum, multiplied by $-(p-1)!$, which $p$ does not divide. For if one multiplies out, the terms with $X$ come from taking $X$ from one bracket and the numbers from all others, and

$$c_1 = -(p-1)! \left( 1 + \frac12 + \cdots + \frac1{p-1} \right) .$$

So $p^2$ divides the numerator of the sum. The second proof never calculates with a fraction modulo $p$. [What do the two have in common?][^common]

::proofs two-factors

[^common]: *The same fact in two dresses.* That the sum of all squares is $0$, and that $c_2$ is divisible by $p$, both say that a symmetric expression in $1, \dots, p - 1$, with all terms of one positive degree smaller than $p - 1$, is $0$ modulo $p$. For $p = 3$ the coefficient $c_2 = 1$ is the leading one, and it is not divisible by $3$.

We go one step further and look at the point $-p$. There

$$\begin{aligned}f(-p) &= (p+1)(p+2) \cdots (2p-1) \\ &= \binom{2p-1}{p-1}(p-1)! .\end{aligned}$$

And $f(-p) - f(0) = -c_1p + c_2p^2 - c_3p^3 + \cdots$ is divisible by $p^3$, since every term is. So $f(-p)$ and $(p-1)!$ agree modulo $p^3$. The factor $(p-1)!$ can be divided out.

:::atom nt.modular.wolstenholme | Wolstenholme's congruence
Let $p \ge 5$ be a prime. Then

$$\begin{gathered}\binom{2p-1}{p-1} \equiv 1 \pmod{p^3} \\ \text{and so}\quad \binom{2p}p \equiv 2 \pmod{p^3} .\end{gathered}$$
:::

Try it: $\binom{10}5 - 2 = 250 = 2 \cdot 5^3$ and $\binom{14}7 - 2 = 3430 = 10 \cdot 7^3$. Joseph Wolstenholme found it in 1862. That $\binom{2p}p$ is $2$ modulo $p$ [can be seen on rings of beads](/read/dev.grp.actions.lucas-congruence.rings-of-beads). Two more factors $p$ are a present, and we now know who makes it. [Is there sometimes a fourth?][^fourth]

[^fourth]: *Two primes.* Yes, for $p = 16843$ and for $p = 2124679$. No other prime of this kind is known, although people have searched far beyond them. Nobody knows whether there are more.

::drills polynomial

:::write whole-proof proof | Three factors, with nothing in front of you
Let $p \ge 5$ be a prime. Prove that $p^3$ divides $\binom{2p-1}{p-1} - 1$. You may use that the coefficients of $X, X^2, \dots, X^{p-2}$ in $f = (X - 1)(X - 2) \cdots (X - (p-1))$ are divisible by $p$.
+++ hint
Compare the values of $f$ at $0$, at $p$ and at $-p$.
+++
Let $f = X^{p-1} + c_{p-2}X^{p-2} + \cdots + c_1X + c_0$. As $p - 1$ is even, $f(0) = (p-1)! = f(p)$. So $c_1p + c_2p^2 + c_3p^3 + \cdots + p^{p-1} = 0$. All terms from the third on are divisible by $p^3$, and $p - 1 \ge 4$, so $X^2$ is not the highest power. Therefore $p$ divides $c_2$, and $p^3$ divides $c_2p^2$. So $p^3$ divides $c_1p$ too.

Then every term of $f(-p) - f(0) = -c_1p + c_2p^2 - c_3p^3 + \cdots + p^{p-1}$ is divisible by $p^3$. And $f(-p) = (-1)^{p-1}(p+1)(p+2) \cdots (2p-1) = \binom{2p-1}{p-1}(p-1)!$. So $p^3$ divides $\left( \binom{2p-1}{p-1} - 1 \right)(p-1)!$. As $p$ does not divide $(p-1)!$, $p^3$ divides $\binom{2p-1}{p-1} - 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a congruence holds better than it should, look for the pairing that explains the first factor, and then look at what remains.
- A fraction is a class modulo $p$, if $p$ does not divide its denominator. Modulo $p$ the sum of $\frac1k$ over all $k$ from $1$ to $p - 1$ is the sum of all these $k$ in another order.
- Behind the factors stands the same condition again: for $k \ge 1$ the sum of all $k$-th powers is $0$ modulo $p$ exactly if $p - 1$ does not divide $k$.
- Exceptions are worth a look. The prime $3$ fails for a reason, and the reason is the theorem.
- To learn something about the coefficients of a polynomial, compare its values at two points.
:::

## Problems

:::write alternating proof | Plus and minus
Let $p$ be an odd prime. Show that

$$1 - \frac12 + \frac13 - \cdots - \frac1{p-1} \equiv \frac{2^p - 2}p \pmod p .$$
+++ hint
$\binom pk = \frac pk \binom{p-1}{k-1}$. What is $\binom{p-1}{k-1}$ modulo $p$?
+++
For $1 \le k \le p - 1$ we have $\frac1p \binom pk = \frac1k \binom{p-1}{k-1}$, and

$$\begin{aligned}\binom{p-1}{k-1} &= \frac{(p-1)(p-2) \cdots (p-k+1)}{1 \cdot 2 \cdots (k-1)} \\ &\equiv (-1)^{k-1} \pmod p .\end{aligned}$$

So the term $\frac{(-1)^{k-1}}k$ is congruent to $\frac1p \binom pk$. The numbers $\binom pk$ for $1 \le k \le p - 1$ add up to $2^p - 2$. So the sum is congruent to $\frac{2^p - 2}p$.
:::

:::write even-exponents proof | Even exponents
Let $p$ be an odd prime and $k \ge 2$ even. Show that $p$ divides the numerator of $1 + \frac1{2^k} + \cdots + \frac1{(p-1)^k}$ if and only if $p - 1$ does not divide $k$. Why does the pairing not help here?
+++
Modulo $p$ the inverses of $1, \dots, p - 1$ are these classes in another order. So the sum is congruent to $1^k + 2^k + \cdots + (p-1)^k$. This is $0$ if $p - 1$ does not divide $k$, and $-1$ if it does. So the claim follows.

For even $k$ the terms of $j$ and $p - j$ are congruent modulo $p$. They do not cancel, and there is no factor $p$ in front.
:::

::problem x.nt.modular.harmonic-numerator
