---
id: dev.nt.squares.four.the-bad-case
title: Why do four squares suffice?
status: draft
commission: the reading "why-four-squares-suffice" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.four.the-bad-case/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

$7 = 4 + 1 + 1 + 1$, and three squares are not enough for it. $15$, $23$, $28$ and $31$ need four squares too, as we shall see at the end. Look for a positive integer that needs five. Nobody has ever found one.

:::write guess line
Will somebody find one, one day, perhaps with a million digits? What would you have to show, so that nobody needs to look any more?
:::

For two squares [we came down from a multiple of a prime to the prime itself](/read/dev.nt.squares.descent.times-one-hundred-and-thirty). We needed two things for this: a beginning, and a rule for products. For four squares the beginning is even easier, and the rule for products is the new thing.

## A beginning for every prime

$31$ is a prime and $3$ modulo $4$. [If such a prime divides $x^2 + y^2$, it divides both $x$ and $y$](/read/dev.nt.squares.which.three-comes-twice). So it does not divide $a^2 + 1^2$, for any integer $a$. In other words, $-1$ is not a square modulo $31$. But

$$4^2 + 13^2 + 1^2 = 186 = 6 \cdot 31 .$$

So $-1$ is a *sum of two squares* modulo $31$. For which primes is there such a pair?

:::pause
How many different remainders do the squares $0^2, 1^2, 2^2, \dots, 15^2$ have modulo $31$? And how many do the numbers $-1 - b^2$ have, for $b = 0, \dots, 15$?
+++
If $a^2 \equiv c^2$, then $31$ divides $(a - c)(a + c)$. For different numbers between $0$ and $15$ this cannot be, since $a + c \le 29$. So there are $16$ different remainders. The numbers $-1 - b^2$ have $16$ different ones too, for the same reason.
:::

Together these are $32$ remainders, and there are only $31$. *So one of them occurs in both lists:* $a^2 \equiv -1 - b^2$. Here $31$ can be replaced by any odd prime $p$: there are $\frac{p+1}2$ remainders in each list, together $p + 1$. For $p = 2$ there is a pair too, since $-1 \equiv 1^2 + 0^2$. So the answer is: for every prime. [The same count solves many equations modulo $p$.](/read/dev.nt.quadratic.formulas.every-second-number)

:::atom nt.counting-squares.minus-one | Minus one is a sum of two squares modulo a prime
Let $p$ be an odd prime. There are integers $a, b$ with $|a|, |b| < \frac p2$ and an integer $m$ with $1 \le m < p$ such that $a^2 + b^2 + 1 = mp$.
:::

The multiple is small enough, since $a^2 + b^2 + 1 < \frac{p^2}4 + \frac{p^2}4 + 1 < p^2$. So $mp = a^2 + b^2 + 1^2 + 0^2$ is a sum of four squares with $m < p$.

::drills start

## A rule for four

For two squares the rule for products [comes from determinants](/atom/nt.squares.brahmagupta.proof-determinants): $a^2 + b^2$ is the determinant of $\begin{pmatrix} a & -b \\ b & a\end{pmatrix}$. We now allow complex numbers in the matrix:

$$\det\begin{pmatrix} u & -\bar v \\ v & \bar u \end{pmatrix} = u\bar u + v\bar v = |u|^2 + |v|^2 .$$

:::pause
Let $u = a_1 + a_2 i$ and $v = a_3 + a_4 i$. What is the determinant? Multiply two matrices of this kind and look at the shape of the product. What follows?
+++
The determinant is $a_1^2 + a_2^2 + a_3^2 + a_4^2$. The product of the matrices for $(u, v)$ and $(s, t)$ has the first column $us - \bar vt$ and $vs + \bar ut$, and the second column has the shape that belongs to it: $-u\bar t - \bar v\bar s$ and $-v\bar t + \bar u\bar s$. So the product is of the same kind. Determinants multiply. So *the product of two sums of four squares is a sum of four squares.*
:::

If one writes it out, there are four sums with four products each. We take $s = b_1 + b_2i$ and $t = b_3 + b_4i$, and we multiply in the other order, with the matrix for $(s, t)$ on the left. This does not change the product of the determinants. The first column is then $su - \bar tv = z_1 + z_2i$ and $tu + \bar sv = z_3 + z_4i$, with the following numbers.

:::atom nt.squares.euler-four | Products of sums of four squares
For all integers
$$\begin{aligned}&(a_1^2 + a_2^2 + a_3^2 + a_4^2)(b_1^2 + b_2^2 + b_3^2 + b_4^2)\\
&\quad = z_1^2 + z_2^2 + z_3^2 + z_4^2\end{aligned}$$
with
$$\begin{aligned}z_1 &= a_1b_1 - a_2b_2 - a_3b_3 - a_4b_4,\\ z_2 &= a_1b_2 + a_2b_1 + a_3b_4 - a_4b_3,\\ z_3 &= a_1b_3 - a_2b_4 + a_3b_1 + a_4b_2,\\ z_4 &= a_1b_4 + a_2b_3 - a_3b_2 + a_4b_1 .\end{aligned}$$
:::

Euler found this rule in $1748$, long before there were matrices. Because of it, primes are enough here too. If each prime is a sum of four squares, then so is each product of primes.

## One step

Let $p$ be an odd prime and $mp = x_1^2 + x_2^2 + x_3^2 + x_4^2$ with $1 \le m < p$. If $m = 1$, we have reached our goal and stop. So let $m > 1$. As before take the smallest remainders $u_1, \dots, u_4$ of the four numbers modulo $m$. The sum of their squares is a multiple of $m$, say $mm'$. Now use the rule with

$$\begin{aligned}(a_1, a_2, a_3, a_4) &= (x_1, x_2, x_3, x_4),\\
(b_1, b_2, b_3, b_4) &= (u_1, -u_2, -u_3, -u_4) .\end{aligned}$$

:::pause
Why is each $z_j$ divisible by $m$? Calculate modulo $m$, where $u_j$ may be replaced by $x_j$. Then do the step for $4^2 + 13^2 + 1^2 + 0^2 = 6 \cdot 31$.
+++
$z_1 \equiv x_1^2 + x_2^2 + x_3^2 + x_4^2 \equiv 0$. In $z_2 \equiv -x_1x_2 + x_2x_1 - x_3x_4 + x_4x_3 = 0$ everything cancels, and in $z_3$ and $z_4$ in the same way.

For $31$ the remainders modulo $6$ are $-2, 1, 1, 0$, with the sum of squares $6 = 6 \cdot 1$. So $m' = 1$. The $z_j$ are $6, -30, -6, -12$. Divide by $6$: $31 = 1^2 + 5^2 + 1^2 + 2^2$.
:::

So $m^2$ can be cancelled, and $m'p$ is a sum of four squares. *But is $m'$ smaller than $m$?*

::live nt-squares/four

## The bad case

We go back to the *smallest* remainders. For two squares the new multiple was at most $\frac m2$. Now there are four remainders, each at most $\frac m2$ in size. So

$$u_1^2 + u_2^2 + u_3^2 + u_4^2 \le 4 \cdot \frac{m^2}4 = m^2,$$

and we only get $m' \le m$. It could be that nothing is gained. Many would turn away here. But let us look closely at the case $m' = m$. Then all four remainders are as large as possible, $\pm\frac m2$. So each $x_j$ is $\frac m2$ times an *odd* number.

:::pause
Check this. Then think of the squares of odd numbers modulo $4$, and show that $m^2$ divides $mp$. Why can this not be, if $p$ is a prime and $1 < m < p$?
+++
Then each $u_j$ must be as large as possible, $\pm\frac m2$. So $m$ is even, and each $x_j$ is $\frac m2$ plus a multiple of $m$. This is $\frac m2$ times an *odd* number. The square of an odd number is $1$ modulo $4$, so four of them add up to a multiple of $4$. So $x_1^2 + \dots + x_4^2$ is $\frac{m^2}4$ times a multiple of $4$, that is, a multiple of $m^2$. Then $m^2$ divides $mp$ and $m$ divides $p$. A prime $p$ has no divisor $m$ with $1 < m < p$.
:::

*So the bad case does not occur, because four odd squares add up to a multiple of $4$.* The other end, $m' = 0$, is excluded as before: then $m$ would divide all $x_j$, and again $m^2$ would divide $mp$. So $1 \le m' < m$, and the steps lead down to $1$. For odd primes the theorem is proved. Besides, $2 = 1 + 1 + 0 + 0$, and $0$ and $1$ are squares themselves. With the rule for products one reaches every integer $n \ge 0$.

:::atom nt.squares.four-squares | Every integer from 0 on is a sum of four squares
For every integer $n \ge 0$ there are integers $x_1, x_2, x_3, x_4$ with
$$n = x_1^2 + x_2^2 + x_3^2 + x_4^2 .$$
:::

:::recall guess
This was your answer:
:::

Joseph-Louis Lagrange proved the theorem in $1770$. Older proofs often treat even $m$ by a step of their own. As we have seen, this is not necessary. The multiples for $773$ and for $79$ [stand side by side here][^two].

[^two]: ![two]
  Left the way down for $773$ with two squares: $130, 25, 5, 1$. Right the way for $79$ with four squares: from $6^2 + 11^2 + 1^2 + 0^2 = 2 \cdot 79$ one step leads to $1$. Each of the two columns has a logarithmic scale of its own. So compare only lengths in the same column.

::drills bad

## Can one do with less?

:::atom nt.squares.false-three | Are three squares always enough?
Every natural number is a sum of three squares of integers.
:::

This is false. The squares up to $7$ are $0, 1, 4$, and no three of them add up to $7$. The squares modulo $8$ are $0, 1, 4$ too, and three of them never give $7$ modulo $8$. So $15$, $23$ and $31$ fail as well. And if $x^2 + y^2 + z^2 = 28$, then $x$, $y$ and $z$ are all even, because the squares of odd numbers are $1$ modulo $4$ and those of even numbers $0$. So $\left(\frac x2\right)^2 + \left(\frac y2\right)^2 + \left(\frac z2\right)^2 = 7$, and this cannot be. [Which numbers need the fourth square?](/read/dev.nt.squares.three.a-line-through-a-sphere)

And why four, and not three, in the rule for products? We want a rule for $n \ge 1$ squares like the one above, for all real numbers $a_i$ and $b_k$: each $z_j$ is a sum of products $a_ib_k$ with fixed real numbers before them. [Among the integers $n \ge 1$ such rules exist only for $n = 1, 2, 4$ and $8$](/atom/geo.quaternions.composition). This is a much deeper theorem.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Modulo an odd prime $-1$ is always a sum of two squares, because two lists of $\frac{p+1}2$ *different* remainders each cannot avoid each other.
- Sums of four squares can be multiplied. The rule comes from matrices with complex entries.
- The descent works as for two squares, but the estimate allows $m' = m$.
- Look at the bad case. Four odd squares add up to a multiple of $4$. So $m$ would divide the prime $p$, although $1 < m < p$, and this cannot be.
- So every integer $n \ge 0$ is a sum of four squares: first the odd primes, then with $2 = 1 + 1$ all products, and besides $0$ and $1$.
:::

*What comes next?* [How many ways are there with four squares?](/read/dev.nt.squares.four-ways.eight-times) And [what do four squares have to do with the middles of cells?](/read/dev.nt.squares.halves.one-single-point)

## Problems

:::write forty-three proof | Forty-three
$6^2 + 7^2 + 1^2 + 0^2 = 2 \cdot 43$. Do one step of the descent, and write $43$ as a sum of four squares.
+++ hint
Which remainders do the four numbers have modulo $2$?
+++
Modulo $2$ the smallest remainders of $6, 7, 1, 0$ are $0, 1, 1, 0$, with the sum of squares $2 = 2 \cdot 1$. So the new multiple is $1$.

Use the rule with $(a_1, a_2, a_3, a_4) = (6, 7, 1, 0)$ and $(b_1, b_2, b_3, b_4) = (0, -1, -1, 0)$:
$$\begin{aligned}z_1 &= 0 + 7 + 1 - 0 = 8,\\ z_2 &= -6 + 0 + 0 - 0 = -6,\\ z_3 &= -6 - 0 + 0 + 0 = -6,\\ z_4 &= 0 - 7 + 1 + 0 = -6 .\end{aligned}$$
Divide by $2$: $43 = 4^2 + 3^2 + 3^2 + 3^2$.

(One may take $-1$ instead of $1$ as a remainder modulo $2$. Here this changes only the order and the signs.)
:::

:::write five-nonzero proof | Five squares, none of them zero
Show that every integer $n > 169$ is a sum of five squares of *positive* integers. Use $169 = 13^2 = 12^2 + 5^2 = 12^2 + 4^2 + 3^2 = 10^2 + 8^2 + 2^2 + 1^2$.
+++ hint
Write $n - 169$ as a sum of four squares. How many of them are positive?
+++
$n - 169 > 0$ is a sum of four squares by the theorem, and at least one of them is positive. Leave out the zeros. Then $n - 169$ is a sum of one, two, three or four positive squares. Add $169$ as a sum of four, three, two or one positive squares. Together there are always five.
:::

:::write even-step proof | The separate step for even multiples
Let $m$ be even and $mp = x_1^2 + x_2^2 + x_3^2 + x_4^2$. Show directly, without remainders modulo $m$, that $\frac m2p$ is a sum of four squares.
+++ hint
How many of the $x_j$ are odd? Then use $\left(\frac{x+y}2\right)^2 + \left(\frac{x-y}2\right)^2$.
+++
The sum is even, so an even number of the $x_j$ is odd. So one can order them in such a way that $x_1$ and $x_2$ are both even or both odd, and $x_3$ and $x_4$ too. Then $\frac{x_1 \pm x_2}2$ and $\frac{x_3 \pm x_4}2$ are integers, and the sum of their squares is $\frac{x_1^2 + x_2^2}2 + \frac{x_3^2 + x_4^2}2 = \frac m2p$.
:::

::problem x.nt.counting-squares.two-doubled

:::write three-y proof | The form $x^2 + 3y^2$
Let $p > 3$ be a prime for which $-3$ is a square modulo $p$. Show that $p = x^2 + 3y^2$ with integers $x, y$.
+++ hint
The estimate allows that nothing is gained. Where have you seen this?
+++
Try the descent. [The rule for products holds for this form](/read/dev.nt.squares.descent.times-one-hundred-and-thirty), and one gets a beginning: choose $x$ with $x^2 \equiv -3$ and $|x| < \frac p2$. Then $x^2 + 3 \cdot 1^2 = mp$ with $0 < mp < \frac{p^2}4 + 3 < p^2$, so $1 \le m < p$.

*One step.* Let $mp = x^2 + 3y^2$ with $1 < m < p$, and let $u, v$ be the smallest remainders of $x, y$ modulo $m$. Then $u^2 + 3v^2 = mm'$, and $mm' \le \frac{m^2}4 + 3\frac{m^2}4 = m^2$. As for four squares the estimate gives only $m' \le m$. So look at the bad case.

If $m' = m$, then $u$ and $v$ are $\pm\frac m2$. So $x = \frac m2a$ and $y = \frac m2b$ with odd $a, b$. Modulo $4$ we have $a^2 + 3b^2 \equiv 1 + 3 \equiv 0$. So $x^2 + 3y^2 = \frac{m^2}4(a^2 + 3b^2)$ is a multiple of $m^2$, and $m$ divides $p$. This cannot be. If $m' = 0$, then $m$ divides $x$ and $y$, and again $m^2$ divides $mp$. So $1 \le m' < m$.

The rule for products gives $(xu + 3yv)^2 + 3(xv - yu)^2 = m^2m'p$. Modulo $m$ the first number is $x^2 + 3y^2 \equiv 0$ and the second $xy - yx = 0$. So one can divide by $m^2$, and $m'p$ has the form. After finitely many steps the multiple is $1$.
:::

:::write four-nonzero proof | Four squares, none of them zero
Every integer $n > 169$ is a sum of *five* squares of positive integers. Is there also a bound from which on *four* squares of positive integers are always enough?
+++
To refute it one needs infinitely many numbers that fail. Single ones are easy to find: $8$, for example. But how does one get infinitely many, when large numbers usually have very many ways? One looks for numbers whose ways are all known, and they come from halving.

*The answer is no.* All numbers $2 \cdot 4^k$ with $k \ge 0$ fail. For $2$ it is clear, since four positive squares add up to at least $4$. Let $k \ge 1$, and suppose that $2 \cdot 4^k = a^2 + b^2 + c^2 + d^2$ with positive integers. The sum is divisible by $8$. Odd squares are $1$ modulo $8$ and even ones $0$ or $4$. The number of odd entries is divisible by $4$, and four odd ones give $4$ modulo $8$. So all four are even. Halve them: then $2 \cdot 4^{k-1}$ is a sum of four squares of positive integers too. Going on, one comes down to $2$, and this cannot be.
:::
