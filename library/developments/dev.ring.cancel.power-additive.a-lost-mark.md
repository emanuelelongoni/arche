---
id: dev.ring.cancel.power-additive.a-lost-mark
title: When is the power of a sum the sum of the powers?
status: draft
commission: the reading "wrong-formula" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.power-additive.a-lost-mark/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Many have once written $(a + b)^3 = a^3 + b^3$ and lost a mark.

[On a clock with three hours][^clock] it is right. Try $1 + 1$: we have $2^3 = 8$, which is $2$ on this clock, and $1^3 + 1^3 = 2$. All other pairs work too, since $(a + b)^3$ differs from $a^3 + b^3$ by $3a^2b + 3ab^2$, and three times anything is $0$ there.

[^clock]: On the clock with $m$ hours one adds and multiplies the numbers $0$ to $m - 1$ and keeps the remainder on division by $m$. This ring is written $\mathbb{Z}/m$.

On a clock with six hours it is right too. For example $1 + 4 = 5$, and $5^3 = 125$ leaves $5$. And $1^3 + 4^3 = 65$ leaves $5$ as well. But three times something need not be $0$ on this clock. So why?

:::write guess line
For which clocks and which exponents $n \ge 2$ would you expect $(a + b)^n = a^n + b^n$ for all hours $a$ and $b$? One line.
:::

## Law or accident

First, a guess that is too simple: the formula holds if the exponent is the number of hours. On the clock with four hours $(1 + 1)^4 = 16$ is $0$, but $1^4 + 1^4 = 2$. So it does not.

What happens with six hours? Compute the cubes $0, 1, 8, 27, 64, 125$. They leave the remainders $0, 1, 2, 3, 4, 5$. Every hour is its own cube. So $(a + b)^3 = a + b = a^3 + b^3$, and the formula holds because taking cubes does nothing at all.

One feels that this is an accident of the clock, and that the reason for the clock with three hours was a better one. But there, too, every hour is its own cube! How can one tell a law from an accident?

:::pause
Find a [commutative ring][^ring] in which $6r = 0$ for all $r$, as on the clock with six hours, but in which the formula $(a + b)^3 = a^3 + b^3$ is false for some $a$ and $b$.
+++
Take the polynomials in a letter $X$ whose coefficients are hours of the clock with six hours. There
$$(X + 1)^3 = X^3 + 3X^2 + 3X + 1 .$$
As $3$ is not $0$ on this clock, [this polynomial is not][^poly] $X^3 + 1$. The formula fails.
:::

[^ring]: One can add, subtract and multiply, there is a $1$, and $xy = yx$. [What a ring is](/read/dev.mod.first.action.what-a-ring-does).

[^poly]: Two polynomials are equal exactly if their coefficients are equal. It is not enough that they have the same values. [Do its values determine a polynomial?](/read/dev.ring.free.values.do-values-decide)

With coefficients from the clock with three hours, $(X + 1)^3 = X^3 + 1$ is right. Here the formula holds for a reason: the numbers in the middle, $3$ and $3$, are $0$ on this clock. So let us ask for laws, that is, for formulas that hold in many rings for such a reason.

Recall that the [*characteristic*][^char] of a ring is the least $m \ge 1$ such that the sum of $m$ ones is $0$, and it is $0$ if there is none. The clock with $m$ hours has characteristic $m$, and so have the polynomials with coefficients from it. Now the question is: for which $m \ge 2$ and $n \ge 2$ does the formula hold in *all* commutative rings of characteristic $m$? Then we call it a *law*.

[^char]: In a ring of characteristic $m$ we have $mr = 0$ for every $r$. [What does the number one know about addition?](/read/dev.ring.cancel.divisible.the-half-turn)

::drills clocks

::live ring-cancel/own-formula

## The numbers in the middle

In every commutative ring

$$\begin{aligned} (a + b)^n = a^n &+ \binom n1 a^{n - 1}b + \cdots \\ &+ \binom n{n - 1}ab^{n - 1} + b^n , \end{aligned}$$

where [$\binom nk$ is the number of ways][^choose] to choose $k$ things among $n$. Here one chooses the brackets $(a + b)$ from which $b$ is taken. For the formula to be a law in characteristic $m$, it is enough that $m$ divides all the numbers in the middle, those with $0 < k < n$. It is also necessary: put $a = X$ and $b = 1$ in the polynomials over $\mathbb{Z}/m$. The coefficients of $(X + 1)^n$ are exactly these numbers. If the formula holds, those in the middle are $0$ on the clock with $m$ hours, and $m$ divides them.

:::aloud
$\binom nk$ | n choose k
:::

[^choose]: [In how many ways can one choose?](/read/dev.comb.tally.multinomial.how-many-choices) These numbers stand in the $n$-th row of Pascal's triangle.

So we have a question about whole numbers. When does $m$ divide $\binom n1, \binom n2, \dots, \binom n{n - 1}$?

:::pause
Let $p$ be a prime and $0 < k < p$. Show that $p$ divides $\binom pk$. *Hint:* $\binom pk = \dfrac{p(p - 1) \cdots (p - k + 1)}{k(k - 1) \cdots 1}$.
+++
Write this as $\binom pk \cdot k(k - 1) \cdots 1 = p(p - 1) \cdots (p - k + 1)$. The prime $p$ divides the right side. So it divides one of the factors on the left. The numbers $1, \dots, k$ are smaller than $p$, so it divides none of them. So it divides $\binom pk$.
:::

:::atom ring.characteristic.additive-power | A law in prime characteristic
Let $p$ be a prime and $R$ a commutative ring of characteristic $p$. Then $(a + b)^p = a^p + b^p$ for all $a, b \in R$.
:::

Once this holds, we may use it again:

$$\begin{aligned} (a + b)^{p^2} &= \bigl((a + b)^p\bigr)^p \\ &= (a^p + b^p)^p = a^{p^2} + b^{p^2} , \end{aligned}$$

and so on.

:::atom ring.characteristic.prime-power | Powers of the prime
Let $R$ be a commutative ring of prime characteristic $p$. Then $(a + b)^{p^k} = a^{p^k} + b^{p^k}$ for all $a, b \in R$ and all $k \ge 0$.
:::

:::aloud
$a^{p^k}$ | a to the power p to the k
:::

This says something about Pascal's triangle too. For $n = 3, 9, 27, \dots$ all numbers in the middle of the $n$-th row are divisible by $3$. [In the picture the rows $3$ and $9$ are empty except for their ends][^pascal].

[^pascal]: ![pascal]
  The rows $0$ to $9$ of Pascal's triangle. Filled are the numbers that $3$ does not divide, and empty those that it divides.

## Are there others?

Suppose that the formula is a law for the characteristic $m \ge 2$ and the exponent $n \ge 2$. So $m$ divides all the numbers in the middle of the $n$-th row. Let $q$ be a prime factor of $m$. Then $q$ divides them too, and so $(X + 1)^n = X^n + 1$ with coefficients from $\mathbb{Z}/q$.

:::pause
Let $n = 12$ and $q = 3$. Compute $(X + 1)^{12}$ with coefficients from $\mathbb{Z}/3$. *Hint:* $12 = 3 \cdot 4$, and you know $(X + 1)^3$.
+++
$(X + 1)^{12} = (X^3 + 1)^4 = X^{12} + 4X^9 + 6X^6 + 4X^3 + 1$. The coefficient at $X^3$ is $4$, and this is $1$ on the clock with three hours. So $(X + 1)^{12} \ne X^{12} + 1$.
:::

The same calculation can be made for every $n$. Take out of $n$ all factors $q$, so that $n = q^js$ and $q$ does not divide $s$. If $s > 1$, then

$$\begin{aligned} (X + 1)^n &= (X^{q^j} + 1)^s \\ &= X^n + \cdots + s\,X^{q^j} + 1 . \end{aligned}$$

The term $sX^{q^j}$ stands in the middle, and $s$ is not $0$ on the clock with $q$ hours. This is impossible. So $s = 1$, and $n = q^j$ is a power of $q$.

This holds for every prime factor $q$ of $m$. But $n$ is a power of only one prime. So $m$ has only one prime factor, and $m = q^r$. It remains to exclude $m = 4, 9, 8$ and so on.

:::pause
The numbers in the middle of the fourth row are $4, 6, 4$, and in the ninth row there is $\binom93 = 84$. Which of them exclude $m = 4$ for $n = 4$, and $m = 9$ for $n = 9$? Then find a number for every $n = q^j$ with $j \ge 1$ that $q^2$ does not divide.
+++
$6$ is not divisible by $4$, and $84$ is not divisible by $9$.

For $n = q$ take $\binom q1 = q$. For $n = q^j$ with $j \ge 2$ take the number $\binom n{n/q}$. With $k = \tfrac nq$ it is, if one takes the first factor above and below out of the fraction,
$$\begin{aligned} &\binom nk = \frac nk \cdot \binom{n - 1}{k - 1} \\ &\; = \frac nk \cdot \frac{(n - 1)(n - 2) \cdots (n - k + 1)}{1 \cdot 2 \cdots (k - 1)} . \end{aligned}$$
The first factor is $q$. In the second, pair $n - t$ with $t$ for $0 < t < k$. As $n$ is divisible by a higher power of $q$ than $t$ is, $n - t$ and $t$ contain the same power of $q$. So in the second factor all $q$'s cancel. Hence $q$ divides $\binom nk$ exactly once, and $q^2$ does not divide it.
:::

As $m = q^r$ divides all these numbers, $r = 1$ and $m = q$. The only laws are those that we have found.

:::atom ring.cancel.power-additive | When the wrong formula is a law
Let $m, n \ge 2$ be whole numbers. The formula $(a + b)^n = a^n + b^n$ holds for all elements of all commutative rings of characteristic $m$ if and only if $m$ is a prime and $n = m^k$ with $k \ge 1$. In characteristic $0$ it fails for every $n \ge 2$, already for $a = b = 1$.
:::

The last sentence is quickly seen. For $a = b = 1$ the formula would say $2^n \cdot 1 = 2 \cdot 1$, so the sum of $2^n - 2$ ones would be $0$.

:::recall guess
[Here is what happens on the clocks][^table]. Laws and accidents look alike there. Put $b = 1$, and add ones: the formula holds on a clock exactly if every hour is its own $n$-th power. Compare with your guess.
:::

[^table]: ![table]
  Below is the number of hours, from $2$ to $9$, and at the left the exponent, from $2$ to $9$. A dot says that the formula holds for all hours of this clock. The filled ones come from the law.

So in prime characteristic $p$ the map $a \mapsto a^p$ respects sums and products. In rings with finitely many elements in which one can divide, it is one of the most important maps of algebra. The last problem looks at it.

::drills laws

:::write whole-proof proof | The wrong formula, with nothing in front of you
Let $p$ be a prime and $R$ a commutative ring in which the sum of $p$ ones is $0$. Prove that $(a + b)^p = a^p + b^p$ for all $a, b \in R$. Say where you use that $p$ is a prime.
+++ hint
Multiply out. Which numbers have to be divisible by $p$?
+++
Choosing $a$ or $b$ from each of the $p$ brackets gives $(a + b)^p = \sum_{k = 0}^p \binom pk a^{p - k}b^k$. Here we have used that $R$ is commutative.

Let $0 < k < p$. Let $k!$ be the product $1 \cdot 2 \cdots k$. Then $k!\,\binom pk = p(p - 1) \cdots (p - k + 1)$ is divisible by $p$. As $p$ is a prime, it divides $\binom pk$ or one of the factors $1, 2, \dots, k$ of $k!$. These are smaller than $p$, so $p$ divides $\binom pk$. This is the place where we need a prime. For example, $4$ does not divide $\binom42 = 6$.

So $\binom pk = pl$ for some whole number $l$, and $\binom pk a^{p - k}b^k = l \cdot p \cdot a^{p - k}b^k = 0$, since the sum of $p$ equal elements is $0$ in $R$. Only the terms for $k = 0$ and $k = p$ are left, and these are $a^p$ and $b^p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- That a formula holds for all elements of one ring may be an accident of this ring. Put a different letter in the place of each element, and see whether it still holds.
- In a commutative ring of prime characteristic $p$, taking $p$-th powers respects sums. It respects products anyway.
- For a composite characteristic, and in characteristic $0$, there is no such law for any exponent $n \ge 2$.
- A question about all rings became a question about whole numbers: which numbers divide a whole row of Pascal's triangle, except for its ends?
:::

## Problems

:::write turn-the-clock proof | Turning instead of calculating
Here is another reason why a prime $p$ divides $\binom pk$ for $0 < k < p$. Paint $k$ of the $p$ hours of a clock black. Now turn the picture by one hour, again and again. How many different pictures do you get? Prove your answer, and deduce the claim. What goes wrong with four hours and $k = 2$?
+++ hint
Suppose that turning by $d$ hours, with $0 < d < p$, changes nothing. By which other numbers of hours can you turn then?
+++
We show that the pictures after $0, 1, \dots, p - 1$ turns are all different. If two of them are equal, then turning by some $d$ with $0 < d < p$ changes nothing. Then turning by any multiple of $d$ hours changes nothing. As $p$ is a prime and does not divide $d$, the two have no common factor, and [some multiple](/read/dev.nt.division.linear-equation.reached-from-two) of $d$ is $1$ on the clock with $p$ hours. So turning by one hour changes nothing. Then all hours have the same colour. But $0 < k < p$, so there are black hours and white ones.

So the $\binom pk$ pictures fall into families of exactly $p$ pictures, those that arise from each other by turning. Hence $p$ divides $\binom pk$.

With four hours the multiples of $2$ are only $0$ and $2$, and never $1$. Let two opposite hours be black. Then two turns change nothing, and this family has only two members. The other four pictures form a family of four, and together there are $6$.
:::

::problem x.ring.cancel.binomial-gcd

::problem x.ring.cancel.fermat
