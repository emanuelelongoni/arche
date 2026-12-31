---
id: dev.nt.remainders.every-clock.half-and-third
title: If an equation has a solution modulo every number, has it one in integers?
status: draft
commission: the reading "when-every-clock-agrees" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.every-clock.half-and-third/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the equation

$$6x^2 + 1 = 5x .$$

Modulo $4$ the number $3$ is a solution, for $55$ and $15$ leave the same remainder. Modulo $5$ it is $3$ again, modulo $6$ it is $5$, and modulo $100$ it is $63$. You may name any modulus, and there is a solution. No modulus forbids this equation.

:::write guess line
Is there one single integer $x$ with $6x^2 + 1 \equiv 5x \pmod m$ for every $m \ge 1$? Look for it.
:::

It would be tempting to say: for every $m$ there is a solution $x_m$, so all of them come from one $x$. But school algebra finds the solutions in a minute. The equation says

$$6x^2 - 5x + 1 = (2x - 1)(3x - 1) = 0 ,$$

and so $x = \frac12$ or $x = \frac13$. There is no integer. The real question begins only now: *why is every modulus content?*

## One half and one third

Modulo $25$ there is a number that behaves like $\frac12$. It is $13$, because $2 \cdot 13 = 26 \equiv 1$. On every clock with an odd number of hours one finds such a number, since [$2$ has an inverse there](/read/dev.nt.division.linear-congruence.what-remainders-keep). On a clock with $4$ hours one does not. But there $3$ behaves [like $\frac13$][^clocks], because $3 \cdot 3 = 9 \equiv 1$.

[^clocks]: ![clocks]
  On the clocks with $3$, $5$ and $7$ hours the hand points to one half. On those with $2$, $4$ and $8$ hours it points to one third.

And modulo $100$? We have $100 = 25 \cdot 4$. We look for an $x$ with $x \equiv 13 \pmod{25}$ and $x \equiv 3 \pmod 4$. The [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep) gives $63$. Then $25$ divides $2x - 1 = 125$, and $4$ divides $3x - 1 = 188$. So $100$ divides the product. *The number $63$ is one half in one respect and one third in another.*

:::pause
Do it for every modulus $m \ge 1$. What have we used about the numbers $2$ and $3$?
+++
Write $m = 2^e k$ with an odd $k$. Modulo $k$ the number $2$ has an inverse $u$, and modulo $2^e$ the number $3$ has an inverse $v$. There is an $x$ with $x \equiv u \pmod k$ and $x \equiv v \pmod{2^e}$. Then $k$ divides $2x - 1$, and $2^e$ divides $3x - 1$. So $m$ divides $(2x - 1)(3x - 1)$.

We used that each prime number spares at least one of the two denominators. The prime $2$ divides only the first, the prime $3$ only the second, and the others divide none.
:::

:::atom nt.remainders.false-every-clock | Does a root modulo every number give an integer root?
Let $f$ be a polynomial in one variable with integer coefficients. If for every $m \ge 1$ there is an integer $x$ with $f(x) \equiv 0 \pmod m$, then there is an integer $x$ with $f(x) = 0$.
:::

This is false. The solution $x$ depends on $m$, and for some $m$ it plays the part of $\frac12$, for others that of $\frac13$, and for others a mixture of both. In the next picture you can take other denominators.

::live nt-remainders/two-fractions

::drills clocks

## What no clock can see

One blind spot is found. *Remainders do not see that a number is a fraction, if its denominator has an inverse.* Is there another one?

:::pause
A friend thinks of an integer and tells you its remainder modulo $1000$. Then they tell you its remainder modulo a million. Can you ever say whether the number is negative?
+++
No. If $x$ has the right remainder, then so has $x - 1000000 \cdot k$ for every $k$. In [every class][^sign] there are positive and negative numbers.
:::

[^sign]: ![sign]
  The numbers that leave the remainder $2$ on division by $5$. There are such numbers on both sides of $0$.

So here is a second equation that no modulus forbids:

$$x^2 + y^2 + z^2 + w^2 = -1 .$$

It has no solution in integers, and not even one in real numbers. But by [a theorem of Lagrange](/atom/nt.squares.four-squares) every number $0, 1, 2, \dots$ is a sum of four squares. So $m - 1$ is one, for every $m \ge 1$, and $m - 1 \equiv -1 \pmod m$.

With fewer squares it is different. A square is $0$, $1$ or $4$ modulo $8$, and three of them never add up to $7$. So the modulus $8$ [does see][^luck] that $x^2 + y^2 + z^2 = -1$ is impossible.

[^luck]: *It does not see the sign.* It sees only that no number of the class of $7$ is a sum of three squares, and it says this about $7$ and $15$ as much as about $-1$.

::drills blind

## One modulus that sees everything

After these two examples one may lose the confidence in remainders. But there is a large kind of equations for which they are perfect.

$$6x + 10y = c$$

:::pause yes
Let $c$ be even. Is there always a solution in integers? Try $c = 2$ first.
+++
$6 \cdot 2 + 10 \cdot (-1) = 2$. If one multiplies $x = 2$ and $y = -1$ by $\frac c2$, one gets a solution for $c$.
:::

And if $c$ is odd there is none, since the left side is even. So the single modulus $2$ decides: if $6x + 10y \equiv c \pmod 2$ has a solution, then $6x + 10y = c$ has one.

Now let $a_1, \dots, a_k$ be any integers, not all of them $0$. Which numbers are values of $a_1x_1 + \cdots + a_kx_k$? With two values also their sum and their difference are values. So [the values are all multiples of one number][^values] $d \ge 1$, by [what we know about subgroups of $\mathbb{Z}$](/read/dev.grp.foundations.subgroups-of-z.least-element). Let $g$ be the greatest common divisor of the $a_i$.

[^values]: ![values]
  The values of $6x + 10y$, up to $12$. The large dots are $6$ and $10$, and their combinations fill all even numbers.

- Each $a_i$ is a value, so $d$ divides all the $a_i$. So $d \le g$.
- $g$ divides every value, in particular $d$. So $g \le d$.

Therefore $d = g$, and the values are exactly the multiples of $g$.

:::atom nt.remainders.one-modulus | One modulus decides a linear equation
Let $a_1, \dots, a_k$ be integers, not all $0$, with greatest common divisor $g$, and let $c$ be an integer. The following are equivalent.

(a) $a_1x_1 + \cdots + a_kx_k = c$ has a solution in integers.

(b) For every $m \ge 1$ it has a solution modulo $m$.

(c) It has a solution modulo $g$.
:::

From (a) to (b) and from (b) to (c) there is nothing to do. And modulo $g$ the left side disappears. So (c) says that $g$ divides $c$, and then $c$ is a value.

:::pause
Where have the two blind spots gone? The equation $6x + 10y = 7$ has the solution $x = \frac76$, $y = 0$ in fractions, and a clock with $7$ hours does not object to it.
+++
The modulus $7$ does not object, but $2$ does, and by the theorem $2$ is the one to ask. And the sign does no harm: with $x_i$ also $-x_i$ is allowed, so the values lie on both sides of $0$ in the same way.
:::

::drills linear

## Two equations at once

Each of the equations $x + y = 0$ and $x - y = 1$ has many solutions in integers. Together they have none, for their sum says $2x = 1$. The modulus $2$ sees this: modulo $2$ both left sides are the same, and the right sides are not. [So one must ask the modulus about all equations at once][^lines].

[^lines]: ![lines]
  The solutions of $x + y = 0$, dark, and of $x - y = 1$, rings. The two lines meet between the integer points.

Is there again a single modulus that is good for every right side? Take

$$x + y = 0, \qquad x + y = c .$$

Together they have a solution only for $c = 0$. But if somebody chooses a modulus $m$, we take $c = m$, and $m$ notices nothing. So for systems the theorem speaks of all moduli.

:::atom mod.pid.solve-integers | Solve modulo every number
Let $A$ be a matrix of integers with $m$ rows and $n$ columns, and let $b$ be in $\mathbb{Z}^m$. There is an $x$ in $\mathbb{Z}^n$ with $Ax = b$ if and only if for every $N \ge 1$ there is an $x$ in $\mathbb{Z}^n$ with $Ax \equiv b \pmod N$.
:::

It has [two proofs of its own](/atom/mod.pid.solve-integers). What we take from it here is the border: for finitely many equations of the first degree with integers on both sides, all moduli together know the truth. From the second degree on they may not.

::drills systems

:::recall guess
There is no single integer that solves it modulo every $m$. There are two fractions, and each prime power sees at least one of them.
:::

:::write whole-proof proof | One modulus, with nothing in front of you
Let $c$ be an integer, and let $a_1, \dots, a_k$ be integers, not all $0$, with greatest common divisor $g$. Prove: if $a_1x_1 + \cdots + a_kx_k \equiv c \pmod g$ has a solution, then $a_1x_1 + \cdots + a_kx_k = c$ has one in integers. You may use that a set of integers that contains $0$ and with two numbers their sum and their difference consists of the multiples of one number $d \ge 0$.
+++ hint
What is the left side modulo $g$?
+++ hint
Let the set be the set of all values. Compare $d$ and $g$.
+++
Modulo $g$ all $a_i$ are $0$. So $c \equiv 0$, and $c$ is a multiple of $g$.

The values of $a_1x_1 + \cdots + a_kx_k$ for integers $x_i$ contain $0$, and sums and differences of values are values. So they are the multiples of some $d \ge 0$. Each $a_i$ is a value, so $d$ divides each $a_i$. As not all $a_i$ are $0$, we have $d \ge 1$, and $d$ is a common divisor, so $d \le g$. On the other hand $d$ is a value, and $g$ divides every value. So $g$ divides $d$, and $d = g$. Therefore $c$, a multiple of $g$, is a value.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "For every $m$ there is an $x$" is not "there is an $x$ for every $m$". The solutions for different moduli may have nothing to do with each other.
- Remainders do not see signs, and they do not see denominators that have an inverse.
- To solve something modulo $m$, write $m$ as a product of powers of different primes. Solve it modulo each of these powers, not only modulo the primes, and paste the results with the Chinese remainder theorem.
- For one linear equation with integers on both sides, whose coefficients are not all $0$, one modulus is enough: the greatest common divisor of the coefficients. For a system of finitely many such equations one asks all moduli.
:::

## Problems

::problem x.nt.remainders.two-fractions

:::write three-quadratics proof | Silent for every prime
Let $f = (x^2 - 2)(x^2 - 3)(x^2 - 6)$.

(a) Show that $f$ has no root among the fractions, but a root modulo every prime number.

(b) Find a modulus for which $f$ has no root.
+++ hint
(a) For an odd prime $p$ and a class $c \ne 0$ the power $c^{(p-1)/2}$ is $1$ if $c$ is a square, and $-1$ if it is not. What is it for $6 = 2 \cdot 3$?
+++ hint
(b) By (a) it is not a prime. Try powers of $2$.
+++
(a) A root among the fractions would make one of the factors $0$. So let $\left(\frac uv\right)^2 = n$ with a reduced fraction and $n$ one of $2, 3, 6$. Then $u^2 = nv^2$, so every prime that divides $v$ divides $u$ too. There is no such prime, so $v = \pm1$ and $n = u^2$. But none of $2, 3, 6$ is the square of an integer. Now the primes. For $p = 2$ the number $0$ is a root, and for $p = 3$ too. Let $p \ge 5$, and suppose that neither $2$ nor $3$ is a square modulo $p$. Then $2^{(p-1)/2} = -1$ and $3^{(p-1)/2} = -1$, so $6^{(p-1)/2} = (-1)(-1) = 1$, and $6$ is a square. So one of the three factors has a root.

(b) Take $8$. If $x$ is odd, then $x^2 \equiv 1$ and $f(x) \equiv (-1)(-2)(-5) = -10 \equiv 6$. If $x$ is even, then $x^2$ is $0$ or $4$ modulo $8$, and $f(x)$ is $(-2)(-3)(-6) = -36 \equiv 4$ or $2 \cdot 1 \cdot (-2) = -4 \equiv 4$. So $f(x)$ is never $0$ modulo $8$.
:::

:::write determinant-modulus proof | One modulus for a square system
Let $a, b, c, d, r, s$ be integers with $D = ad - bc \ne 0$, and consider the system

$$ax + by = r, \qquad cx + dy = s .$$

(a) Show: if there is a solution modulo $|D|$, there is a solution in integers.

(b) Why does this not contradict the example with $x + y = 0$ and $x + y = c$?
+++ hint
Let $(x, y)$ solve it modulo $|D|$. The multiples of $|D|$ are the multiples of $D$. So $ax + by = r + Du$ and $cx + dy = s + Dv$ with integers $u, v$. Look for the solution of $ax' + by' = Du$, $cx' + dy' = Dv$ by Cramer's rule.
+++
(a) Let $ax + by = r + Du$ and $cx + dy = s + Dv$. Put $x' = du - bv$ and $y' = av - cu$. Then

$$\begin{aligned}ax' + by' &= (ad - bc)u + (-ab + ab)v = Du , \\ cx' + dy' &= (cd - cd)u + (ad - bc)v = Dv .\end{aligned}$$

So $x - x'$ and $y - y'$ are integers that solve the system.

(b) There the determinant is $1 \cdot 1 - 1 \cdot 1 = 0$. So (a) says nothing.
:::
