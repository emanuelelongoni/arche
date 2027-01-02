---
id: dev.nt.squares.four-ways.eight-times
title: What do four squares know about divisors?
status: draft
commission: the reading "how-many-ways-four" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.four-ways.eight-times/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Count the quadruples $(a, b, c, d)$ of integers with $a^2 + b^2 + c^2 + d^2 = n$. Order and signs count. Let $r_4(n)$ be their number. For $n = 1, 2, \dots, 8$ it is

$$8,\ 24,\ 32,\ 24,\ 48,\ 96,\ 64,\ 24 .$$

All these numbers are divisible by $8$. The quotients are $1, 3, 4, 3, 6, 12, 8, 3$. Now add up the *divisors* of $n$. The sums are $1, 3, 4, 7, 6, 12, 8, 15$. Six times out of eight they agree.

:::write guess line
What is wrong with $4$ and $8$? And where could divisors come from, when one only adds squares?
:::

## Halving

We begin with a large number, $n = 2^{100}$. In how many ways is it a sum of four squares?

:::pause
Let $a^2 + b^2 + c^2 + d^2$ be divisible by $4$. How many of the four numbers can be odd? And if the sum is divisible by $8$?
+++
Odd squares are $1$ modulo $4$ and even ones $0$. So the number of odd ones is divisible by $4$: there are four or none. Odd squares are even $1$ modulo $8$. So four of them give $4$ modulo $8$. If the sum is divisible by $8$, no one is odd.
:::

So in a sum with the value $2^{100}$ all four numbers are even. Halve them. This is a sum with the value $2^{98}$, and nothing is lost. Again all are even. One can go on until the value is $4$. *So $2^{100}$ has as many ways as $4$, and these are $24$.* Factors $2$ hardly matter.

This is how one could find out what is wrong with $4$ and $8$: from $2$ on, each further factor $2$ makes the sum of the divisors larger, but the number of ways stays the same. For by halving one always comes back to $2$ or to $4$, and both have $24$ ways. (Only the first factor $2$ matters: $1$ has $8$ ways.)

## Doubling

Now from $n$ to $2n$. Because of $(a + b)^2 + (a - b)^2 = 2a^2 + 2b^2$

$$(a, b, c, d) \mapsto (a + b,\ a - b,\ c + d,\ c - d)$$

makes a quadruple for $2n$ from a quadruple for $n$.

:::pause
Which quadruples for $2n$ does one get in this way? Look at the parity of the entries.
+++
The first two entries are both even or both odd, and the last two as well. If a quadruple for $2n$ has this property, one finds $a = \frac{x + y}2$, $b = \frac{x - y}2$ and so on, in one way only.
:::

Let $n = u$ be odd and positive. The sum $2u$ is $2$ modulo $4$. So exactly two of the four entries are odd. They stand either together in one half, that is, in the places $1, 2$ or $3, 4$, or not. [There are three ways to join four places in two pairs][^pairs], and the odd ones and the even ones form such a division into pairs. For each of the three there are equally many quadruples, because one can change the places. So

$$r_4(2u) = 3\, r_4(u) .$$

[^pairs]: ![pairs]
  Four places can be joined in two pairs in three ways. The doubling uses the first one only.

For $4u$ the entries are all odd or all even. Then the two entries of each pair always have the same parity, and $r_4(4u) = r_4(2u)$. But one can count $4u$ in another way too.

:::pause
Let $N(u)$ be the number of quadruples of *positive odd* numbers with the sum of squares $4u$. How many quadruples for $4u$ are all even? How many are all odd? What does one get for $r_4(u)$?
+++
Halving the all even ones gives the $r_4(u)$ quadruples for $u$. With all signs there are $16N(u)$ all odd ones. So
$$r_4(4u) = r_4(u) + 16N(u) .$$
On the other hand $r_4(4u) = r_4(2u) = 3r_4(u)$. So $2r_4(u) = 16N(u)$, that is, $r_4(u) = 8N(u)$.
:::

So $r_4(u) = 8N(u)$, where $N(u)$ counts the quadruples of positive odd numbers for $4u$. *This explains the $8$.* And now everything depends on one question: what is $N(u)$?

## A table

For $u = 3$ one needs four positive odd squares with the sum $12$. This is $9 + 1 + 1 + 1$ in four orders. So $N(3) = 4$. The table goes on:

| $u$ | $1$ | $3$ | $5$ | $7$ | $9$ |
|---|---|---|---|---|---|
| $N(u)$ | $1$ | $4$ | $6$ | $8$ | $13$ |

:::pause
Check $N(9) = 13$. What do you see in the table?
+++
The sum is $36$. With squares $1, 9, 25$ one has $9 + 9 + 9 + 9$ in one order and $25 + 9 + 1 + 1$ in $12$ orders. This is $13 = 1 + 3 + 9$. The table shows the sums of the divisors.
:::

Is this always so? This is the heart of the whole matter, and the next two sections prove it.

:::atom nt.counting-squares.four-odd | Four odd squares
Let $u \ge 1$ be odd. The number of quadruples of positive odd integers with $a^2 + b^2 + c^2 + d^2 = 4u$ is the sum $\sigma(u)$ of the positive divisors of $u$.
:::

::drills double

## From four squares to two products

The solutions $(x, d, y, e)$ of $xd + ye = 2u$ in positive odd numbers will play the main part, each counted with a sign. Here is how they come in. We split the four squares into two and two: $a^2 + b^2 = 2m$ and $c^2 + d^2 = 2m'$. Here $m$ and $m'$ are odd, since odd squares are $1$ modulo $4$, and $m + m' = 2u$.

[For two squares we know the number of ways](/read/dev.nt.squares.ways.twenty-four-points). $2m$ has $4\sum \chi(d)$ ways, where $d$ runs through the divisors of $2m$. Here $\chi(d)$ is $1$ for $d \equiv 1$ modulo $4$, $-1$ for $d \equiv 3$ and $0$ for even $d$. In each of them $a$ and $b$ are odd, so none is $0$, and a quarter of the ways has two positive entries. So their number is $\sum_{d \mid m} \chi(d)$. We write $m = xd$ and $m' = ye$. Then

$$N(u) = \sum \chi(d)\chi(e)$$

over all $(x, d, y, e)$ of positive odd numbers with $xd + ye = 2u$. For $u = 1$ there is only $1 \cdot 1 + 1 \cdot 1 = 2$, with the sign $+$, and $N(1) = 1$.

:::pause
Do this for $u = 3$: find all solutions of $xd + ye = 6$ in positive odd numbers, and add up the signs $\chi(d)\chi(e)$.
+++
$6 = 1 + 5 = 3 + 3 = 5 + 1$. The solutions, each with $(x, d)$ and $(y, e)$:

- $1 + 5$: $(1,1)$ with $(1,5)$ or $(5,1)$. The signs are $+, +$.
- $3 + 3$: $(1,3)$ or $(3,1)$, with $(1,3)$ or $(3,1)$. The signs are $+$ for $d = e$, twice, and $-$ for $d \ne e$, twice.
- $5 + 1$: twice $+$.

The sum is $2 + 0 + 2 = 4$.
:::

The solutions with $d = e$ all have the sign $+$, since $\chi(d)^2 = 1$. How many are there? From $d(x + y) = 2u$ one sees that $d$ is a divisor of $u$, and $x$ is any of the odd numbers below $\frac{2u}d$. There are $\frac ud$ of these. *So they contribute $\sum_{d \mid u}\frac ud = \sigma(u)$.* This is already the whole answer!

So all other solutions must cancel. Can one see this?

## Partners

By symmetry it is enough to look at $d > e$. If $d$ and $e$ are odd, then $\chi(d)\chi(e) = 1$ exactly if $d - e$ is divisible by $4$. So the sign depends only on $k = \frac{d - e}2$: it is $+$ for even $k$ and $-$ for odd $k$. With this name

$$\begin{aligned}2u = xd + ye &= x(d - e) + (x + y)e\\
&= 2kx + 2le .\end{aligned}$$

Here $l = \frac{x + y}2$. So we have a new equation,

$$kx + le = u .$$

Here $k, l \ge 1$, the numbers $x, e$ are odd and positive, and $y = 2l - x$ has to be positive. So the condition is $x < 2l$. And since $u$ is odd, *exactly one of $k$ and $l$ is even*.

:::pause
The sign depends on whether $k$ is even, and if $k$ is even, $l$ is odd. How could one change the sign? Try it with the two solutions for $u = 3$: $(k, l, x, e) = (1, 2, 1, 1)$ and $(2, 1, 1, 1)$. Then with $(2, 1, 1, 5)$ for $u = 7$.
+++
Exchange $k$ with $l$, and $x$ with $e$. The equation stays the same, and the sign changes. For $u = 3$ the two solutions are partners.

$(2, 1, 1, 5)$ becomes $(1, 2, 5, 1)$. The equation holds. But the condition $x < 2l$ is $5 < 4$, and this is false. Here $y$ would be $-1$. This partner does not exist.
:::

So simple exchange does not work. We need $e < 2k$ before we exchange. If $e$ is too large, *divide it by $2k$ and keep the remainder*: $e = 2kt + e'$ with $0 < e' < 2k$. The remainder is odd, like $e$, so it is not $0$. The part taken away must go somewhere:

$$\begin{aligned}kx + le &= kx + l(2kt + e')\\ &= k(x + 2lt) + le' .\end{aligned}$$

*The other side takes it.* Now exchange. The partner of $(k, l, x, e)$ is

$$(l,\ k,\ e',\ x + 2lt) .$$

:::pause
Find the partner of $(2, 1, 1, 5)$. Then find the partner of this partner. Why does the way back lead home in general?
+++
$5 = 4 \cdot 1 + 1$, so $t = 1$ and $e' = 1$. The partner is $(1, 2, 1, 1 + 2 \cdot 1) = (1, 2, 1, 3)$. Check: $1 \cdot 1 + 2 \cdot 3 = 7$.

Back: $k = 1$, so divide $3$ by $2$: $3 = 2 \cdot 1 + 1$. The partner is $(2, 1, 1, 1 + 4 \cdot 1) = (2, 1, 1, 5)$.

In general one divides $x + 2lt$ by $2l$. Since $0 < x < 2l$, the quotient is $t$ and the remainder is $x$. So one hands back exactly what one took.
:::

::live nt-squares/partners

The condition $x < 2l$, which looked like a nuisance, is just what makes $x$ a *remainder*. So the solutions with $d > e$ come [in pairs with opposite signs][^seven], and their sum is $0$. The map that sends each solution to its partner is called a *sign-reversing involution*: done twice it leads back, and it changes the sign. In the same way for $d < e$. *What is left are the solutions with $d = e$, and their number is $\sigma(u)$, the sum of the divisors.*

[^seven]: ![seven]
  The ten solutions $(k, l, x, e)$ with $d > e$ for $u = 7$. Above those with the sign $+$, below those with $-$.

::drills partner

## The whole theorem

:::pause
Put everything together. What is $r_4(n)$ for odd $n$? What is it for $n = 2^ku$ with $k \ge 1$ and odd $u$? Find one formula with divisors for both.
+++
For odd $u$ it is $8N(u) = 8\sigma(u)$. For $2u$ and $4u$ it is $24\sigma(u)$, and for more factors $2$ halving leads back to $4u$ or $2u$: if the sum is divisible by $8$, all entries are even.

The divisors of $2^ku$ that are not multiples of $4$ are the divisors of $u$ and their doubles. Their sum is $\sigma(u) + 2\sigma(u) = 3\sigma(u)$. So in each case $r_4(n)$ is $8$ times the sum of those divisors that are not multiples of $4$.
:::

:::atom nt.modforms.four-squares | Jacobi's theorem on four squares
For $n \ge 1$ let $r_4(n)$ be the number of all $(a, b, c, d) \in \mathbb Z^4$ with $a^2 + b^2 + c^2 + d^2 = n$. Then
$$r_4(n) = 8\sum_{d \mid n,\ 4 \nmid d} d .$$
:::

:::recall guess
This was your guess:
:::

$4$ and $8$ have divisors that are multiples of $4$, and these must not be counted. Since $1$ is always a divisor, $r_4(n)$ is at least $8$ for each $n \ge 1$. And $0 = 0^2 + 0^2 + 0^2 + 0^2$. So [every integer $n \ge 0$ is a sum of four squares](/read/dev.nt.squares.four.the-bad-case), and this has been proved once more.

Jacobi found the theorem around $1829$ with [products of infinitely many factors](/atom/nt.modforms.four-squares.proof). The proof by partners is due in its idea to Peter Gustav Lejeune Dirichlet and Joseph Liouville. *Its trick is worth keeping:* if an exchange leaves the set, divide with remainder first.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a sum of four squares is divisible by $8$, all four numbers are even. So from the second factor $2$ on nothing changes.
- $r_4(u) = 8N(u)$ for positive odd $u$, by counting $4u$ in two ways.
- Two squares and two squares give a sum with signs over $xd + ye = 2u$.
- There are as many solutions with $d = e$ as the *sum* of the divisors of $u$ says. All others cancel in pairs.
- The partner is found by exchanging, after a division with remainder.
:::

*What comes next?* The number $24$ appears again as [a number of units among the quaternions](/read/dev.nt.squares.halves.one-single-point).

## Problems

:::write partners-nine proof | Two partners
Let $u = 9$. Find the partner of $(k, l, x, e) = (2, 1, 1, 7)$ and of $(4, 1, 1, 5)$. For which of the two does one need a division?
+++
$(2, 1, 1, 7)$: $7 = 4 \cdot 1 + 3$, so $t = 1$ and $e' = 3$. The partner is $(1, 2, 3, 1 + 2) = (1, 2, 3, 3)$, and $3 + 6 = 9$. Here a division was needed.

$(4, 1, 1, 5)$: $5 < 8$, so $t = 0$. The partner is $(1, 4, 5, 1)$, and $5 + 4 = 9$. For the partner the condition is $5 < 2 \cdot 4$, and it holds.
:::

:::write a-million proof | A million
In how many ways is $1\,000\,000$ a sum of four squares? Order and signs count.
+++ hint
Which divisors count?
+++
$1\,000\,000 = 2^6 \cdot 5^6$. The divisors that are not multiples of $4$ are the divisors of $5^6$ and their doubles. The sum of the divisors of $5^6$ is $\frac{5^7 - 1}4 = 19531$. So there are $8 \cdot 3 \cdot 19531 = 468\,744$ ways.

There are as many for $2 \cdot 5^6 = 31\,250$: from the first factor $2$ on, further ones change nothing.
:::

:::write prime-ways proof | Primes and four squares
(a) Show that an integer $n \ge 2$ has at least $8(n + 1)$ ways, if it is odd. (b) For which odd $n$ are there exactly $8(n + 1)$?
+++
(a) For odd $n$ no divisor is a multiple of $4$, so $r_4(n) = 8\sigma(n)$. As $n \ge 2$, the divisors $1$ and $n$ are different, so $\sigma(n) \ge n + 1$.

(b) Equality holds exactly if there are no other divisors, that is, if $n$ is an odd prime. *So counting quadruples can tell whether an odd number from $3$ on is prime.*
:::

::problem x.nt.counting-squares.twenty-four

:::write by-sixteen proof | Divisible by sixteen
For $n = 1, \dots, 8$ the number of ways is $8, 24, 32, 24, 48, 96, 64, 24$. It is always divisible by $8$. For which $n \ge 1$ is it even divisible by $16$?
+++
In the list it fails for $1, 2, 4, 8$. One could guess the powers of $2$. But $9$ has $8 \cdot 13 = 104$ ways, and this is not divisible by $16$ either. So the guess is wrong, and one has to look at the formula.

*The answer:* for all $n$ except the squares and the doubles of squares.

Write $n = 2^ku$ with odd $u$. The number of ways is $8\sigma(u)$ for $k = 0$ and $24\sigma(u)$ for $k \ge 1$. So it is divisible by $16$ exactly if $\sigma(u)$ is even. Now $\sigma(u)$ is a sum of odd numbers, one for each divisor of $u$. So it is odd exactly if $u$ has an odd number of divisors. The divisors come in pairs $d$ and $\frac ud$, and a divisor is its own partner exactly if $d^2 = u$. So $\sigma(u)$ is odd exactly if $u$ is a square. And $n = 2^ku$ with a square $u$ is a square for even $k$, and twice a square for odd $k$. Conversely, if $n$ is a square or twice a square, then each odd prime occurs in it an even number of times, and $u$ is a square.
:::
