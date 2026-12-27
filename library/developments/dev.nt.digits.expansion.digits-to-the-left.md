---
id: dev.nt.digits.expansion.digits-to-the-left
title: What happens if the digits go on to the left?
status: draft
commission: the reading "digits-to-the-left" of the inquiry "approximations" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.digits.expansion.digits-to-the-left/checks/
mathematics: dev.nt.digits.expansion.digits-to-the-left/mathematics.yaml
raised: 2026-12-27
assumes: []
---

A new car shows $000000$ kilometres. Drive one kilometre backwards, and [let the counter turn back][^counter] with the wheels. It shows $999999$.

So for this counter $999999$ is the number $-1$. Add $1$, and every place becomes $0$. The carry falls off at the left end.

[^counter]: ![counter]
  One step back from zero. If there were more places, all of them would show a nine.

Now imagine a counter that has no left end. One step back from zero it shows

$$\ldots 999999 ,$$

with nines for ever. Add $1$ again. The first place becomes $0$, and the carry moves on, and it never comes to rest, because there is always another nine to the left. No place keeps anything but $0$. So

$$\ldots 999999 + 1 = 0 .$$

Real numbers may have infinitely many digits to the right of the point. Here are numbers with infinitely many digits to the left. Is this nonsense, or can one calculate with them?

:::write guess line
Try to find digits for $\frac13$ in this world: a number with digits to the left that gives $1$ if it is multiplied by $3$. Is there also one for $\frac12$? Write down what you find.
:::

## Calculate as in school

Adding and multiplying on paper begins *at the right*. The last three digits of a sum or of a product depend only on the last three digits of the two numbers, and the same holds for the last $n$ digits. So digits that stand farther to the left never disturb what we have already written. We can calculate, place by place, without ever seeing the whole number.

:::pause
Find the number $x$ with $3x = 1$. Begin with the last digit.
+++
Three times the last digit must end in $1$, so the last digit is $7$, and $3 \cdot 7 = 21$. The next digit $a$ must make $3a + 2$ end in $0$, so $a = 6$, and the carry is $2$ again. So it goes on:
$$x = \ldots 66667, \qquad 3 \cdot \ldots 66667 = \ldots 00001 = 1 .$$
A number $x$ with $2x = 1$ does not exist here. The last digit of $2x$ is even.
:::

The rule "the last $n$ digits are enough" is also the way to say exactly what these numbers *are*. The last $n$ digits form an integer from $0$ to $10^n - 1$, that is, [a remainder modulo $10^n$][^remainders]. A number with digits to the left is known as soon as we know all these remainders. We may take any base $g$ in the place of ten.

[^remainders]: [The page on remainders](/read/dev.nt.division.linear-congruence.what-remainders-keep) shows that remainders can be added and multiplied.

:::atom nt.digits.system | Numbers known by their last digits
Let $g \ge 2$ be an integer. A *$g$-adic integer* is a sequence $x = (r_0, r_1, r_2, \dots)$ of integers with

$$0 \le r_n < g^n, \qquad r_{n+1} \equiv r_n \pmod{g^n} \qquad \text{for all } n \ge 0 .$$

We call $r_n$ the remainder of $x$ modulo $g^n$. Sums and products are formed remainder by remainder, modulo each $g^n$.
:::

The second condition says that the remainders fit together: whoever knows the last $n + 1$ digits knows the last $n$. The usual laws for sums and products hold because they hold for remainders. Sums and products fit together again, because numbers that are congruent modulo $g^{n+1}$ are congruent modulo $g^n$. And every integer $c$ is among these numbers, as the system of its own remainders. Different integers give different systems, because their difference is not divisible by every $g^n$.

:::aloud
$\ldots 66667$ | six repeating to the left, and seven at the end
$r_{n+1} \equiv r_n \pmod{g^n}$ | r n plus one is congruent to r n modulo g to the n
:::

:::atom nt.digits.expansion | Digits without an end on the left
Let $g \ge 2$. Every $g$-adic integer has exactly one sequence of digits $a_0, a_1, a_2, \dots$ from $0$ to $g - 1$ with

$$r_n = a_0 + a_1 g + \cdots + a_{n-1} g^{n-1} \qquad \text{for all } n \ge 0 ,$$

and every such sequence belongs to one $g$-adic integer. We write $x = \ldots a_2 a_1 a_0$.

The number $x$ is an integer $\ge 0$ if and only if its digits are $0$ from some place on, and a negative integer if and only if they are $g - 1$ from some place on.
:::

The digits come one at a time: $r_{n+1} - r_n$ is divisible by $g^n$, and it is $a_n g^n$ with $0 \le a_n < g$.

:::pause
The base is ten. Why does a negative integer $-d$ have only nines from some place on?
+++
As soon as $10^n \ge d$, the remainder of $-d$ modulo $10^n$ is $10^n - d$. With one place more it is $10^{n+1} - d$. The difference is $9 \cdot 10^n$. So the new digit is $9$.

Conversely, if all digits of $x$ from the place $n$ on are nines, then $x = r_n - 10^n$, and this is negative.

No minus sign is needed. [Your computer writes negative numbers](/read/dev.ana.near.limits.distances-alone) in this way, in base two and with a fixed number of places.
:::

A good picture is [a tree][^tree]. At the root nothing is known about $x$. At each step to the right one chooses one more digit, and there are $g$ branches. A finite path is a remainder. A path without end is a $g$-adic integer.

[^tree]: ![tree]
  The tree for $g = 3$ up to three digits, with the branches $0, 1, 2$ from top to bottom. The two paths through dark points belong to $\ldots 012$ and $\ldots 112$. They have the last two digits in common and then part.

::drills digits

::live nt-digits/to-the-left

## A number that is its own square

Calculate $90625^2 = 8212890625$. The result ends in $90625$ again. This is not the only such number:

$$5^2 = 25, \qquad 25^2 = 625, \qquad 625^2 = 390625 .$$

Can we go on like this for ever, and get a number $e = \ldots 90625$ with $e^2 = e$ exactly?

We want $e(e - 1)$ to be divisible by $10^n = 2^n \cdot 5^n$. Two neighbours $e$ and $e - 1$ have no common divisor except $1$ and $-1$. So we may give one part to each of them. The [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep) says that exactly one remainder modulo $10^n$ satisfies

$$e_n \equiv 1 \pmod{2^n}, \qquad e_n \equiv 0 \pmod{5^n} .$$

As $e_{n+1}$ satisfies the same two conditions modulo $2^n$ and $5^n$, it has the remainder $e_n$ modulo $10^n$. So the $e_n$ fit together. They are $5, 25, 625, 0625, 90625, \dots$, and they form a $10$-adic integer $e$ with $e^2 = e$.

:::pause
We know $e(e - 1) = 0$. But $e$ ends in $5$ and $e - 1$ in $4$, so neither of them is $0$. What has gone wrong?
+++
Nothing is wrong. But among these numbers a product can be $0$ although no factor is $0$. So one may *not* conclude from $xy = 0$ that $x = 0$ or $y = 0$, and one may not cancel a factor as one is used to.
:::

There is a good reason. A remainder modulo $10^n$ is the same as [a pair of remainders][^pair], one modulo $2^n$ and one modulo $5^n$. So a $10$-adic integer is a pair of a $2$-adic and a $5$-adic integer, and one calculates with the two entries separately. The number $e$ is the pair $(1, 0)$, and $1 - e$ is the pair $(0, 1)$. Their product is $(0, 0)$.

[^pair]: ![pair]
  The last digits, sorted by their remainders modulo $2$ (rows) and modulo $5$ (columns). The dark digits $5$ and $6$ are the last digits of $e$ and of $1 - e$.

::drills ten

## A prime number as base

In base ten the digit $5$ is not $0$, and still it has no inverse. In a prime base $p$ this does not happen. Every digit except $0$ is coprime to $p$. For a prime $p$ the ring of the $p$-adic integers is written $\mathbb Z_p$.

:::atom nt.digits.units | Division among the p-adic integers
Let $p$ be a prime number, and let $x$ and $y$ be $p$-adic integers.

(a) There is a $p$-adic integer $z$ with $xz = 1$ if and only if the last digit of $x$ is not $0$. Such an $x$ is called a *unit*.

(b) If $x \ne 0$, then $x = p^v u$ with exactly one integer $v \ge 0$ and exactly one unit $u$. The number $v$ says how many zeros stand at the right end of $x$.

(c) If $xy = 0$, then $x = 0$ or $y = 0$.
:::

*Why (a).* If $xz = 1$, then the last digit of $x$ has an inverse modulo $p$, so it is not $0$. Now let the last digit be different from $0$. Then no remainder $r_n$ with $n \ge 1$ is divisible by $p$. So $r_n$ is coprime to $p^n$, and it has exactly one inverse $s_n$ modulo $p^n$. The remainder of $s_{n+1}$ modulo $p^n$ is also an inverse of $r_n$, so it *is* $s_n$. The $s_n$ fit together, and they form $z$. Here uniqueness has done the work: *if there is only one solution at each stage, and a solution at one stage also solves the stage before, then the solutions fit together.*

*Why (b).* Move $x$ to the right by its $v$ zeros. What is left is a number $u$ whose last digit is not $0$. Multiplying $u$ by $p^v$ puts the zeros back. So $x$ determines first $v$ and then $u$.

:::pause
Prove (c) from (a) and (b).
+++
Let $x \ne 0$ and $y \ne 0$, and write $x = p^v u$ and $y = p^w t$ with units $u$ and $t$. Then $xy = p^{v + w}\, ut$. The product $ut$ is a unit, because the product of the two inverses is its inverse. So $xy$ has exactly $v + w$ zeros at its right end, and then a digit that is not $0$.
:::

By (a) every fraction $\frac ab$ whose denominator is not divisible by $p$ is a $p$-adic integer. For $p = 5$ [one finds][^third] $\frac13 = \ldots 1313132$. From some place on its digits repeat, and this is true for all these fractions. We do not prove it here.

[^third]: *Check the last digits.* In base five $132$ is $25 + 3 \cdot 5 + 2 = 42$, and $3 \cdot 42 = 126 = 125 + 1$. So the last three digits of $3 \cdot \ldots 132$ are $001$.

::drills units

## What is small here?

Two positive real numbers are close if they agree before the point and in many digits after it, *beginning at the left*. (They can be close without this, as $0.999$ and $1.000$ are.) For our numbers the digits at the right come first. Two of them are close if many of the *last* digits agree. In the tree their paths part late.

Let $p$ be a prime number. For a $p$-adic integer $x \ne 0$ with exactly $v$ zeros at the right end we call

$$|x| = \frac1{p^v}$$

the *size* of $x$, and we put $|0| = 0$. The distance of $x$ and $y$ is $|x - y|$. So the numbers $p, p^2, p^3, \dots$ become smaller and smaller, and they tend to $0$. For $p = 2$ this is [the halving distance](/read/dev.ana.near.limits.distances-alone).

From (b) and (c) we get $|xy| = |x|\,|y|$. For the sum there is something better than the usual triangle inequality. If $x$ and $y$ both end in $v$ zeros or more, then so does $x + y$. So

$$|x + y| \le \max(|x|, |y|) .$$

:::atom nt.padic.ultrametric | Geometry with the strong triangle inequality
Let $x$, $y$, $a$ be $p$-adic integers and $r$ a positive number.

(a) If $|x| \ne |y|$, then $|x + y| = \max(|x|, |y|)$. So in every triangle the two longest sides are equal.

(b) Let $B$ be the ball of all $z$ with $|z - a| \le r$, and let $b$ be any point of $B$. Then $B$ is also the ball around $b$ with the same $r$. If two balls have a common point, one of them contains the other.
:::

For (a) look at the digits. If $x$ has fewer zeros at the end than $y$, then the last digit of $x$ that is not $0$ meets a $0$ of $y$, and stays. In a triangle with the corners $x, y, z$ apply this to $x - z = (x - y) + (y - z)$. For (b) look at the tree: a ball consists of all paths through one point of the tree, or of all paths, and each of them is as good a centre as any other.

:::pause
In the real numbers many small errors can add up to a large one. How is it here?
+++
A sum of numbers of size at most $\varepsilon$ has a size of at most $\varepsilon$, however many there are. Small errors never add up to a large one. Therefore a series such as $4 + 4 \cdot 5 + 4 \cdot 5^2 + \cdots$ converges for $p = 5$ simply because its terms tend to $0$: the last $n$ digits of the partial sums stop changing, and so they form a $5$-adic integer. Its sum is $\ldots 444 = -1$.
:::

::drills size

## An equation that the fractions cannot solve

No fraction has the square $2$. Let us look for a solution in base seven.

The last digit first: modulo $7$ the squares are $0, 1, 2, 4$, and $x^2 \equiv 2$ holds for $3$ and for $4$. Begin with $3$. The next digit $t$ has to satisfy

$$(3 + 7t)^2 = 9 + 42t + 49t^2 \equiv 2 \pmod{49} .$$

This says that $7 + 42t$ is divisible by $49$, or that $1 + 6t$ is divisible by $7$. Only the digit $t = 1$ does this. So we get $10$, and indeed $10^2 = 2 + 2 \cdot 49$.

:::pause
Suppose that $r^2 \equiv 2 \pmod{7^n}$ with $n \ge 1$. Show that exactly one digit $t$ satisfies $(r + 7^n t)^2 \equiv 2 \pmod{7^{n+1}}$.
+++
We have $(r + 7^n t)^2 \equiv r^2 + 2r \cdot 7^n t \pmod{7^{n+1}}$, because $7^{2n}$ is divisible by $7^{n+1}$. Write $r^2 = 2 + 7^n c$. Then $c + 2rt$ has to be divisible by $7$. As $7$ does not divide $r^2$, it does not divide $2r$. So $2r$ has an inverse modulo $7$, and there is exactly one such digit $t$.
:::

So the digits come one after the other, and [each is determined][^root] by those before. We get

$$3,\ 10,\ 108,\ 2166,\ 4567, \dots$$

as remainders, written in base ten as usual, and $x = \ldots 16213$ with the digits in base seven. This $x$ satisfies $x^2 = 2$.

[^root]: ![root]
  From the top: the digits of the two solutions, beginning with the last digit. For the last digit there are two possibilities. After that there is no choice.

The second solution has the last digit $4$. It is $-x = \ldots 50454$. There is no third one. And there is no $7$-adic integer with the square $3$, because $3$ is not even a square modulo $7$.

The same works for every polynomial $f$ with integer coefficients, if $f(r)$ is divisible by $p$ and the derivative $f'(r)$ is not. One says that $r$ is a *simple* root modulo $p$. This is [a theorem on the roots modulo $p$](/read/dev.ana.deriv.newton.what-was-dropped), and on that page the numbers $3$, $10$ and $2166$ appear in a much faster way. Without this condition it can fail: $x^2 = 3$ has a solution modulo $2$, but none modulo $4$.

::drills root

::live nt-digits/square-roots

:::recall guess
Was there any place where you could choose a digit?
:::

## Two ways to fill the holes

A place is missing among the fractions where $\sqrt2$ should be. For the usual distance the fractions $1, \frac32, \frac75, \frac{17}{12}, \dots$ [come closer and closer to it](/read/dev.nt.approx.convergents.name-for-every-number). The real numbers fill this hole and all others.

Now take the same fractions with another distance, namely by the size at the prime $7$. Then the integers $3, 10, 108, 2166, \dots$ come closer and closer *to each other*, and there is no fraction to which they tend, because its square would be $2$. Here too one can fill all holes.

:::atom nt.padic.numbers | The p-adic numbers
Let $p$ be a prime number. For a fraction $x = p^v \frac ab \ne 0$, with integers $v, a, b$, where $v$ may be negative and $p$ divides neither $a$ nor $b$, put $|x|_p = p^{-v}$, and put $|0|_p = 0$. A sequence of fractions is a Cauchy sequence for this size if for every $\varepsilon > 0$, from some place on, any two terms have a distance less than $\varepsilon$.

The field $\mathbb Q_p$ of *$p$-adic numbers* consists of the Cauchy sequences of fractions, where two sequences are regarded as equal if their difference tends to $0$. Sums and products are formed term by term, and $|x|_p$ is the limit of the sizes of the terms.
:::

A *field* is a ring in which every element except $0$ has an inverse, and $0 \ne 1$. The elements of $\mathbb Q_p$ with $|x|_p \le 1$ are [exactly the $p$-adic integers](/atom/nt.padic.inverse-limit) of this page. For each of them is given by a Cauchy sequence of integers. From some place on the last $n$ digits of these integers do not change any more, and so the sequence tells us all remainders. The other elements of $\mathbb Q_p$ are $p$-adic integers divided by a power of $p$. They have finitely many digits to the right of the point.

So there is one field of fractions, and there are many ways to be close. Each prime number gives one, and the usual distance is another.

| | real numbers | $p$-adic integers |
|---|---|---|
| digits without end | to the right | to the left |
| close, for example | if the first digits agree | if the last digits agree |
| a minus sign | is needed | is not needed |
| one number, two lists of digits | $0.999\dots = 1$ | never |
| larger and smaller | yes | [no order fits][^order] |

[^order]: *Why not.* In an ordering that respects sums and products, squares are never negative. But for example in $\mathbb Z_7$ the number $-6$ is a square, because modulo $7$ it is $1$, and the digits can be continued as for $2$. For the other primes no order fits either. We do not prove this here.

:::write whole-proof proof | A product that is not zero, from the definition alone
Let $p$ be a prime number. A $p$-adic integer is a sequence $x = (r_0, r_1, r_2, \dots)$ of integers with $0 \le r_n < p^n$ and $r_{n+1} \equiv r_n \pmod{p^n}$, and one multiplies remainder by remainder. Show directly that $xy \ne 0$ if $x \ne 0$ and $y \ne 0$. Say where you use that $p$ is a prime number.
+++ hint
Let $v$ be the largest number with $r_v = 0$. How often does $p$ divide the later remainders of $x$? Do the same for $y$, and then look at one single remainder of $xy$.
+++
Let $x = (r_n)$ and $y = (s_n)$. As $x \ne 0$, some $r_n$ is not $0$. Let $v \ge 0$ be the largest number with $r_v = 0$. It exists, because $r_0 = 0$, and because $r_n \ne 0$ implies $r_m \ne 0$ for all $m \ge n$. For $n > v$ we have $r_n \equiv r_v = 0 \pmod{p^v}$, so $p^v$ divides $r_n$. And $p^{v+1}$ does not divide $r_n$, because $r_n \equiv r_{v+1} \not\equiv 0 \pmod{p^{v+1}}$. Let $w$ be the same number for $y$.

Put $n = v + w + 1$. Then $n > v$ and $n > w$, so $r_n = p^v a$ and $s_n = p^w b$ with integers $a$ and $b$ that are not divisible by $p$. As $p$ is a prime number, it does not divide $ab$. This is the place where it is used. So $r_n s_n = p^{v + w} ab$ is not divisible by $p^{v + w + 1} = p^n$. The remainder of $xy$ modulo $p^n$ is not $0$, and so $xy \ne 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An infinite object can be given by finite pieces that fit together. One calculates with the pieces.
- If each piece is the only solution at its stage, and also solves the stage before, the pieces fit together by themselves.
- In a prime base one may cancel every factor except $0$. In base ten the numbers fall apart into two worlds.
- What is close is a decision. With another distance the fractions have other holes, and other numbers fill them.
- To solve an equation, solve it modulo $p$ first. If the solution is a simple root, it can be improved digit by digit.
:::

## Problems

:::write four proof | Which numbers are their own squares?
Show that exactly four $10$-adic integers satisfy $x^2 = x$. How many $p$-adic integers do so, if $p$ is a prime number?
+++ hint
For base ten use pairs. For a prime base write $x^2 - x$ as a product.
+++
*Prime base.* From $x(x - 1) = 0$ it follows that $x = 0$ or $x = 1$, because a product of numbers other than $0$ is not $0$. So there are two.

*Base ten.* A $10$-adic integer is a pair of a $2$-adic and a $5$-adic integer, and one multiplies entry by entry. So $x^2 = x$ holds if and only if both entries are $0$ or $1$. The four pairs are $(0, 0)$, $(1, 1)$, $(1, 0)$ and $(0, 1)$. They are the numbers $0$, $1$, $e = \ldots 90625$ and $1 - e = \ldots 09376$.
:::

::problem x.nt.digits.left-and-right
