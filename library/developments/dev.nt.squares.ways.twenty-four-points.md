---
id: dev.nt.squares.ways.twenty-four-points
title: In how many ways is a number a sum of two squares?
status: draft
commission: the reading "how-many-ways" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.ways.twenty-four-points/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Here is one number, written twice:

$$1000009 = 1000^2 + 3^2 = 972^2 + 235^2 .$$

From these two lines one can conclude that $1000009$ is not a prime number. And four divisions with remainder then give the factor $3413$.

:::write guess line
How can two ways to write a number as a *sum* know how to write it as a *product*? And how many ways do you expect for a number with many divisors: many or few?
:::

We count carefully. A *way* is a pair $(x, y)$ of integers with $x^2 + y^2 = n$, and order and signs count. So $5$ has the eight ways $(\pm1, \pm2)$, $(\pm2, \pm1)$. The number $21$ has none, and $325$ has $24$.

## A prime has at most one way

Up to order and signs, we mean. (The prime $3$ has none.) Suppose somebody has two ways for a prime, $p = a^2 + b^2 = c^2 + d^2$. [The rule for products](/read/dev.nt.squares.descent.times-one-hundred-and-thirty) can be used with both signs:

$$\begin{aligned}p^2 &= (ac + bd)^2 + (ad - bc)^2\\
&= (ac - bd)^2 + (ad + bc)^2 .\end{aligned}$$

:::pause
Multiply $ad - bc$ by $ad + bc$ and show that the product is divisible by $p$. Use $b^2 = p - a^2$ and $d^2 = p - c^2$.
+++
$a^2d^2 - b^2c^2 = a^2(p - c^2) - (p - a^2)c^2 = p(a^2 - c^2)$.
:::

So $p$ divides one of the two factors. By changing the sign of $d$ we may suppose that it divides $ad - bc$. In the first form of $p^2$ this number is then $0$ or $\pm p$.

If it is $\pm p$, then $ac + bd = 0$, and if it is $0$, then $ad = bc$. The numbers $a$ and $b$ have no common factor, since its square would divide $p$. So in the second case $a$ divides $c$, say $c = ta$, and then $d = tb$, and $t^2 = 1$. In the first case one gets in the same way $c = tb$ and $d = -ta$ with $t = \pm1$. *So the second way is the first one, up to order and signs.*

:::atom nt.squares.unique | A prime has at most one way
Let $p$ be a prime and $p = a^2 + b^2 = c^2 + d^2$ with integers. Then $(c, d)$ is one of the pairs $(\pm a, \pm b)$, $(\pm b, \pm a)$.
:::

## A factor from two ways

Turn this round. If a number has two ways that differ in more than order and signs, it is not prime. And where is a factor? The product

$$(ad - bc)(ad + bc) = n(a^2 - c^2)$$

is still divisible by $n$. But now $n$ divides neither of the two factors. For by the rule for products, $n^2 = (ac + bd)^2 + (ad - bc)^2$. So $ad - bc$ lies between $-n$ and $n$. If it were $0$ or $\pm n$, the two ways would be the same up to order and signs. (If it is $0$, the points $(a, b)$ and $(c, d)$ lie on one line through the centre, and they are equally far from it. If it is $\pm n$, then $ac + bd = 0$, and one turns one of them by a quarter turn.) The same holds for $ad + bc$: change the sign of $d$.

So a part of $n$ is in the one factor and a part in the other. *The largest common divisor of $n$ and $ad - bc$ is neither $1$ nor $n$.* It is not $n$, since $n$ does not divide $ad - bc$. And if it were $1$, then $n$ would divide $ad + bc$.

:::pause
Take $1000009 = 3^2 + 1000^2 = 235^2 + 972^2$. Calculate $ad - bc$ and find the largest common divisor with $1000009$.
+++
$3 \cdot 972 - 1000 \cdot 235 = -232084$. Then

$$\begin{aligned}1000009 &= 4 \cdot 232084 + 71673,\\
232084 &= 3 \cdot 71673 + 17065,\\
71673 &= 4 \cdot 17065 + 3413,\\
17065 &= 5 \cdot 3413 .\end{aligned}$$

So $3413$ divides $1000009$, and $1000009 = 293 \cdot 3413$.
:::

For an odd number one can also see [from even and odd alone](/atom/x.nt.squares.two-representations) that $ad - bc$ and $ad + bc$ are not $\pm n$, if one lets the odd squares stand first in both ways. Euler factored numbers like this.

::drills two

## Twenty-four

Now we count. We look at $325 = 5^2 \cdot 13$ with [the *Gaussian integers*, the numbers $x + yi$ with integers $x, y$](/read/dev.nt.whole.gaussian-table.when-i-is-admitted). There $x^2 + y^2 = (x + yi)(x - yi)$. So a way for $325$ is a number $z = x + yi$ with $z\bar z = 325$. And such numbers have a factorisation into primes, which is unique up to the factors $1, i, -1, -i$. There $5$ and $13$ fall apart:

$$5 = (2 + i)(2 - i),\quad 13 = (3 + 2i)(3 - 2i) .$$

So $325 = (2+i)^2(2-i)^2(3+2i)(3-2i)$. The number $z$ must take half of the factors, and $\bar z$ gets their mirror images.

:::pause
How many factors $2 + i$ can $z$ have? And how many factors $2 - i$ does it have then? How many choices are there at $13$?
+++
$z$ and $\bar z$ have together two factors $2 + i$ and two factors $2 - i$. If $z$ has $s$ factors $2 + i$, then $\bar z$ has $s$ factors $2 - i$. So $z$ has $2 - s$ of those. There are three choices, $s = 0, 1, 2$. At $13$ there are two.
:::

One more choice is a factor $1, i, -1$ or $-i$. This turns $z$ by no, one, two or three quarter turns. Altogether there are $4 \cdot 3 \cdot 2 = 24$ ways, and [they lie on a circle][^circle].

[^circle]: ![circle]
  The $24$ crossings of the squared paper on the circle with the radius $\sqrt{325}$. The three shades belong to the three choices at $5$.

::live nt-squares/ways

These $24$ are all different. For the four factors $2 \pm i$, $3 \pm 2i$ are primes, and no one is another one times $1, i, -1$ or $-i$. So by the unique factorisation $z$ tells how often it contains each.

*Why three choices and not $2^2 = 4$?* The two factors of $5^2$ are not two different things. If $z$ takes $2 + i$ once and $2 - i$ once, one cannot say "from which $5$". Only the numbers count.

## The formula

Now let $n$ be any positive integer. A prime $p$ that is $1$ modulo $4$ behaves like $5$. If it occurs $a$ times in $n$, there are $a + 1$ choices. A prime $q$ that is $3$ modulo $4$ stays prime among the numbers $x + yi$. In $z$ and in $\bar z$ it occurs equally often. So there is one choice if it occurs an even number of times in $n$, and none otherwise. At $2 = (1 + i)(1 - i)$ there is one choice too, since $1 - i = -i(1 + i)$ gives nothing new. So:

$$r(n) = 4 \cdot \prod_p (a_p + 1), \quad\text{or } 0 .$$

Here the product is over the primes that are $1$ modulo $4$, and $r(n) = 0$ if a prime that is $3$ modulo $4$ occurs an odd number of times.

:::pause
Now look only at the *divisors* of $n$. Let $n = 5^2 \cdot 13$. How many divisors are there? And what do you get for $n = 21$, if you count the divisors that are $1$ modulo $4$ and subtract the number of those that are $3$ modulo $4$?
+++
$5^2 \cdot 13$ has the $3 \cdot 2 = 6$ divisors $1, 5, 13, 25, 65, 325$, all of them $1$ modulo $4$. So $r = 4 \cdot 6$. For $21$ the divisors are $1, 21$ and $3, 7$. One gets $2 - 2 = 0$, and $21$ has no way.
:::

This is no accident. Give each odd number $d$ a sign: $\chi(d) = 1$ if $d \equiv 1$ and $\chi(d) = -1$ if $d \equiv 3$ modulo $4$, and let $\chi(d) = 0$ for even $d$. Then $\chi(de) = \chi(d)\chi(e)$. So the sum of the signs of all divisors falls into factors, one for each prime. Number theorists say that it is *multiplicative*:

$$\sum_{d \mid n} \chi(d) = \prod_p \bigl(1 + \chi(p) + \dots + \chi(p)^{a_p}\bigr) .$$

For $p \equiv 1$ the bracket is $a_p + 1$. For $p = 2$ it is $1$. For $q \equiv 3$ it is $1 - 1 + 1 - \cdots$, and this is $1$ if $a_q$ is even and $0$ if it is odd. *These are the same factors as before.*

:::atom nt.q-series.two-squares | The number of ways
For $n \ge 1$ let $r(n)$ be the number of pairs $(x, y)$ of integers with $x^2 + y^2 = n$. Let $d_1(n)$ and $d_3(n)$ be the numbers of positive divisors of $n$ that are $1$ and $3$ modulo $4$. Then
$$r(n) = 4\bigl(d_1(n) - d_3(n)\bigr) .$$
:::

So the difference is never negative, and this is not clear from its definition. The formula is named after Carl Gustav Jacob Jacobi. There is a quite different proof, [with products of infinitely many factors](/atom/nt.q-series.two-squares.proof). It is due to Michael Hirschhorn.

:::recall guess
This was your guess:
:::

Many divisors alone are of no use: $1155 = 3 \cdot 5 \cdot 7 \cdot 11$ has $16$ of them and no way. But $1105 = 5 \cdot 13 \cdot 17$ has only $8$ and $32$ ways. *The divisors have to be counted with their signs.*

::drills count

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A prime is a sum of two squares in at most one way, up to order and signs.
- Two ways that differ in more than order and signs give a proper factor of the number.
- For a prime $p \equiv 1$ modulo $4$, which occurs $a$ times, there are $a + 1$ choices. The factors $1, i, -1, -i$ give the $4$ in the formula.
- $r(n) = 4(d_1(n) - d_3(n))$: the divisors are counted with signs.
:::

*What comes next?* Add up the formula for all $n$ from $1$ to a large number $N$. [On one side one counts the crossings in the disc with the radius $\sqrt N$, all except the middle, and this is nearly its area $\pi N$.](/read/dev.nt.squares.circle.three-hundred-and-sixteen)

## Problems

:::write sixteen-ways proof | Sixteen ways
In how many ways is $1170$ a sum of two squares? Find all of them.
+++ hint
What must be true of both numbers, since $3$ divides $1170$?
+++
$1170 = 2 \cdot 3^2 \cdot 5 \cdot 13$. The $3$ occurs twice, and $5$ and $13$ once each. So there are $4 \cdot 2 \cdot 2 = 16$ ways.

Each way $(x, y)$ gives others by changing order and signs. Here no entry is $0$ and the two are never equal in size, because $1170$ is neither a square nor twice a square. So eight ways belong together, and there are two kinds. Both entries are divisible by $3$, so look at $130 = 11^2 + 3^2 = 9^2 + 7^2$. This gives $1170 = 33^2 + 9^2 = 27^2 + 21^2$.
:::

:::write too-many proof | Too many ways
$128\,000 = 2^{10} \cdot 5^3$ has $11 \cdot 4 = 44$ divisors. Somebody concludes that it is a sum of two squares in $4 \cdot 44 = 176$ ways. What has gone wrong, and how many ways are there?
+++ hint
Which sign does an even divisor have?
+++
The even divisors must not be counted: for them $\chi(d) = 0$. Only $1, 5, 25, 125$ are odd, and all four are $1$ modulo $4$. So there are $4 \cdot 4 = 16$ ways. The factors $2$ make the number larger, and they give no new way.
:::

:::write visible-points proof | Ways without a common factor
Let $n = p^a$ with a prime $p \equiv 1$ modulo $4$ and $a \ge 1$. Show that exactly $8$ of the ways $(x, y)$ have no common factor.
+++ hint
When is $z = \varepsilon\pi^s\bar\pi^{a-s}$ divisible by $p$?
+++
Let $p = \pi\bar\pi$. A way is $z = \varepsilon\pi^s\bar\pi^{a-s}$ with $0 \le s \le a$ and $\varepsilon \in \{1, i, -1, -i\}$. A common prime factor of $x$ and $y$ has a square that divides $p^a$, so it is $p$. If $0 < s < a$, then $\pi\bar\pi = p$ divides $z$. For $s = a$ and $s = 0$ it does not, since $z$ would then have to contain both $\pi$ and $\bar\pi$, and the factorisation is unique. So two values of $s$ remain and four of $\varepsilon$, together $8$.
:::

:::write many-ways proof | As many ways as you like
(a) Show that for each $k \ge 1$ there is a number with exactly $4k$ ways. (b) Which is the smallest number with $24$ ways?
+++ hint
For (a) one prime is enough. For (b) look at all products $\prod (a_p + 1) = 6$.
+++
(a) $5^{k-1}$ has the $k$ divisors $1, 5, \dots, 5^{k-1}$, all of them $1$ modulo $4$. So $r = 4k$.

(b) We need $\prod(a_p + 1) = 6$. So either one prime occurs five times, and $n \ge 5^5 = 3125$, or one occurs twice and another one once. Let these two be $p < q$. Then $pq^2 > p^2q \ge 5^2 \cdot 13 = 325$, since $5$ and $13$ are the two smallest primes that are $1$ modulo $4$. Factors $2$ and squares of primes that are $3$ modulo $4$ make $n$ only larger. So it is $325$.
:::

::problem x.nt.squares.two-representations

:::write one-way-only proof | One way only
Somebody has an odd number $n > 1$ and has looked for all ways to write it as a sum of two squares. Up to order and signs there is exactly one. Is $n$ a prime number? If this is not certain, what can you ask about the one way in order to decide it?
+++ hint
Look for an odd number with only one way that is not prime. What is striking about this way?
+++
It is not certain: $9 = 3^2 + 0^2$ and $117 = 9^2 + 6^2$ have only one way each. In both the two entries have a common factor. This suggests the question: *do $x$ and $y$ have a common factor?* (We count a common factor of $3$ and $0$ too: it is $3$.) We claim that $n$ is a prime exactly if they have none.

*If $n$ is a prime,* a common prime factor of $x$ and $y$ would have a square that divides $n$. So there is none.

*If $x$ and $y$ have no common factor,* then neither is $0$, because $n > 1$. And they differ in size, because $n$ is odd. So order and signs make exactly $8$ ways of the one, and $r(n) = 4\prod(a_p + 1) = 8$. So exactly one prime $p$ that is $1$ modulo $4$ divides $n$, and it does so once. All other prime factors of the odd number $n$ are $3$ modulo $4$. But such a prime would divide both $x$ and $y$. So there is none, and $n = p$.

Euler tested large numbers for primality in this way.
:::
