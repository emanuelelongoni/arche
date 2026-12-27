---
id: dev.nt.places.quartic.one-sign-too-many
title: Where does the principle fail?
status: draft
commission: the reading "where-principle-fail" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.places.quartic.one-sign-too-many/checks/
mathematics: dev.nt.places.quartic.one-sign-too-many/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: nt.quadratic.product, capability: apply}
  - {atom: nt.quadratic.formulas, capability: apply}
  - {atom: nt.padic.squares, capability: apply}
---

Here are two equations, and each is easy:
$$2y^2 = u^2 - 17w^2 , \qquad uw = x^2 .$$
The first one has the solution $u = 5$, $y = 2$, $w = 1$, for $8 = 25 - 17$. The second one has $u = w = x = 1$. Now we want numbers $x$, $y$, $u$, $w$, not all $0$, that solve *both at once*.

In the real numbers there are such numbers. There are some in $\mathbb{Q}_p$ for every prime $p$. So nowhere is there an obstacle. For one equation of degree two in which all terms have the degree two, [this would be enough](/read/dev.nt.quadratic.hasse-minkowski.one-new-prime): there would be a solution in fractions too.

For these two together there is none. Whatever fractions you try, only $0, 0, 0, 0$ remains.

:::write guess line
If every place says yes, where can the no come from?
:::

## A cheap trick

First a simpler warning. Look at the equation
$$(x^2 - 2)(x^2 - 17)(x^2 - 34) = 0 .$$
None of $2$, $17$ and $34$ is the square of a fraction. So there is no solution in fractions.

:::pause
Show that there is one in the real numbers and in $\mathbb{Q}_p$ for every prime $p$. *Hint:* $34 = 2 \cdot 17$.
+++
In the real numbers $2$ is a square. In $\mathbb{Q}_2$ the number $17$ is one, because it leaves the remainder $1$ modulo $8$. In $\mathbb{Q}_{17}$ the number $2$ is one, since $6^2 = 2 + 2 \cdot 17$.

For every other prime $p$ the numbers $2$ and $17$ are units. If neither is a square modulo $p$, then their product $34$ is one, since the squares have the index two among the remainders other than $0$.
:::

::drills which-root

::live nt-quadratic/quartic-place show=roots

But this is a cheap trick. The equation says *or*: it hides three equations behind one, and at each place another one of them helps. Our two equations say *and*. Let us put them together honestly.

## One equation of degree four

If $u$ and $w$ are squares, say $u = x^2$ and $w = z^2$, the second equation holds with $xz$ in place of $x$. The first one becomes
$$2y^2 = x^4 - 17z^4 .$$
So a solution of this equation gives one of the pair.

:::pause
Conversely let $x$, $y$, $u$, $w$ be fractions, not all $0$, that solve the pair. Show that then $2Y^2 = X^4 - 17$ has a solution in fractions.
+++
If $w = 0$, then $x = 0$ and $2y^2 = u^2$. As $2$ is not the square of a fraction, $y = u = 0$. This we have excluded. So $w \ne 0$. If $u = 0$, then $2y^2 = -17w^2$, and this is impossible because of the signs. So $u \ne 0$, and therefore $x \ne 0$.

Now $\frac uw = \frac{x^2}{w^2}$ is the square of $X = \frac xw$. Divide the first equation by $w^2$. With $Y = \frac yw$ we get $2Y^2 = X^4 - 17$.
:::

So over the fractions the pair and the one equation say the same thing. C.-E. Lind (1940) and H. Reichardt (1942) found it.

:::atom nt.places.quartic | Right everywhere, and yet no solution
The equation $2y^2 = x^4 - 17z^4$ has a solution other than zero in the real numbers and in $\mathbb{Q}_p$ for every prime $p$. In fractions it has only the solution zero.
:::

## Every place says yes

There are infinitely many places. But only a few questions are important: is $2$ a square there, is $-1$ one, is $17$ one?

If $2 = s^2$, then $x = 1$, $z = 0$ and $y = \frac1s$ is a solution. This settles the real numbers, the prime $17$, and all odd primes modulo which $2$ is a square. At the prime $2$ it does not work. But $17$ is a [fourth power in $\mathbb{Q}_2$][^fourth], and this gives a solution with $z = 1$ and $y = 0$.

[^fourth]: Hensel's lemma for $X^4 - 17$, beginning with $3$. The value is $3^4 - 17 = 64$, and the derivative is $4 \cdot 27 = 108$, which contains the $2$ twice. As $64 = 2^6$ and $6 > 2 \cdot 2$, there is a root.

Now let $p$ be any other odd prime, and suppose that $2$ is not a square modulo $p$.

:::pause
Suppose that $-1$ is not a square modulo $p$. Find a solution with $z = 1$. *Hint:* first find integers $u$ and $y$ with $u^2 = 17 + 2y^2$ modulo $p$, by counting. Then use that either $u$ or $-u$ is a square.
+++
There are $\frac{p+1}2$ squares modulo $p$, with $0$. So there are $\frac{p+1}2$ remainders $u^2$ and just as many remainders $17 + 2y^2$. Together these are $p + 1$, so one remainder occurs in both lists.

If $u$ is not a square modulo $p$, then $-u$ is one, because $-1$ is not. And $(-u)^2 = u^2$. So we may write $u = x^2$ modulo $p$, and $x^4 = 17 + 2y^2$ modulo $p$. As $p \ne 17$, not both $x$ and $y$ are divisible by $p$. If $p$ does not divide $x$, keep $y$ and correct $x$ with [Hensel's lemma](/read/dev.nt.padic.hensel.what-will-last), since the derivative $4x^3$ is a unit. If $p$ divides $x$, keep $x$ and correct $y$, since $4y$ is a unit.
:::

:::pause
Suppose that $-1$ is a square modulo $p$, but $2$ is not. If $17$ is not a square either, take $x = 0$. If $17 = d^2$, there are two cases for $d$. What can you do if $d$ is not a square?
+++
If $17$ is not a square modulo $p$, then $2 \cdot 17$ is one, and so is $-34$. So $-\frac{17}2 = -\frac{34}4$ is a square $y^2$ in $\mathbb{Q}_p$, and $x = 0$, $z = 1$ gives a solution.

Let $17 = d^2$. If $d = x^2$ is a square, then $17 = x^4$, and we take $y = 0$, $z = 1$. If not, then $d = 2e^2$ with a unit $e$, since $2$ is not a square either. So $17 = 4e^4$. Let $i^2 = -1$. Then $(1 + i)^2 = 2i$ and $(1 + i)^4 = -4$. For $x = (1 + i)e$ and $z = 1$ we get
$$\begin{aligned} x^4 - 17 &= -4e^4 - 4e^4 \\ &= -8e^4 = 2\,(2ie^2)^2 . \end{aligned}$$
So $y = 2ie^2$ gives a solution.
:::

These are all cases. Every place says yes.

## One sign too many

The solutions at the places have nothing to do with each other. At each place there are many. Let us see whether they have something in common nevertheless. Take a solution at the place $17$, with integers $x$ and $z$ there. Which remainders can $y$ leave?

::drills remainders-of-y

The number $17$ is not a square of a fraction. So for each $y \ne 0$ we can ask at each place for the sign $(y, 17)_v$. It is $1$ exactly if $r^2 = ys^2 + 17t^2$ has a solution other than zero there.

:::atom nt.places.quartic-symbol | The same signs for all solutions
Let $v$ be a place, and let $x, y, z$ in $\mathbb{Q}_v$ solve $2y^2 = x^4 - 17z^4$, with $y \ne 0$. Then
$$(y, 17)_v = \begin{cases} 1 & \text{for } v \ne 17, \\ -1 & \text{for } v = 17 . \end{cases}$$
:::

So the sign does not depend on the solution, but only on the place. This is remarkable, since the solutions at one place can be very different.

:::pause
Why does the box prove that there is no solution in fractions other than zero?
+++
Let $x$, $y$, $z$ be fractions that solve the equation, not all $0$. Then $y \ne 0$, since $17$ is not the fourth power of a fraction, and $x = z = 0$ is excluded. The same three numbers are a solution at *every* place. So by the box the product of all signs $(y, 17)_v$ is $-1$. But $y$ and $17$ are fractions, and for fractions [the product of all signs is $1$](/read/dev.nt.quadratic.product.never-alone).
:::

This is where the no comes from. [No single place says it][^signs]. At each place there is a solution, but at $17$ every solution carries the sign $-1$, and at all other places the sign $1$. One sign is too many. It could be a solution in fractions only if the number of the minus signs were even.

[^signs]: ![signs]
  The sign $(y, 17)_v$ of each solution with $y \ne 0$. A full square is $-1$. The primes go on to the right without end.

It remains to prove the box. We may multiply $x$ and $z$ by a number $t \ne 0$ and $y$ by $t^2$. This does not change the sign. So at a prime we may suppose that $x$ and $z$ are $p$-adic integers and that one of them is a unit.

:::pause
Prove that the sign is $1$ at $\infty$, at $2$ and at every odd prime $p \ne 17$. *Hint:* if $p$ divides $y$, what does the equation say modulo $p$?
+++
At $\infty$ and at $2$ the number $17$ is a square. So the sign is $1$.

Let $p$ be an odd prime other than $17$. Then $2y^2$ is a $p$-adic integer, and so is $y$. If $y$ is a unit, then $y$ and $17$ are both units, and the sign is $1$. If $p$ divides $y$, then $x^4 = 17z^4$ modulo $p$. If $p$ divided one of $x$ and $z$, it would divide both. So both are units, and $17$ is the square of $\frac{x^2}{z^2}$ modulo $p$. Then $17$ is a square in $\mathbb{Q}_p$, and the sign is $1$.
:::

:::pause
Prove that the sign is $-1$ at $17$. *Hint:* $2 = 6^2$ modulo $17$, and $6$ is not a square there.
+++
If $17$ divided $x$, it would divide $2y^2$, and so $y$. Then $17^2$ would divide $17z^4$, and $17$ would divide $z$. But one of $x$ and $z$ is a unit. So $x$ is a unit. Then $2y^2 = x^4$ modulo $17$, so $y$ is a unit too.

Modulo $17$ this says $(6y)^2 = (x^2)^2$, so $6y = x^2$ or $6y = -x^2$. The number $-1 = 4^2 - 17$ is a square modulo $17$. So in both cases $6y$ is a square. The squares other than $0$ are $1, 2, 4, 8, 9, 13, 15, 16$, and $6$ is not among them. So $y$ is not a square modulo $17$, and $(y, 17)_{17} = -1$.
:::

::live nt-quadratic/quartic-place show=signs

## What was different for one equation?

For $z^2 = ax^2 + by^2$ the signs decide everything: a place says no exactly if its sign is $-1$. There a minus sign is itself an obstacle. Here all places say yes, and the signs appear only when one looks at *what the solutions have in common*.

:::note
*Two likenesses.* On [a round walk](/read/dev.comb.heights.loops.which-sign-is-wrong) the numbers on the flights fit at each corner, but their sum around the tower is not $0$, so there are no heights. Here the solutions exist at the places, and the product over all places is not $1$. The argument has the same form: something that exists as a whole forces a sum or a product to be trivial. But we know no theorem that contains both. And for [solutions near each point](/read/dev.top.sheaves.exact.around-the-lamp) one theorem says for all cases what decides. Here we have one sign that explains one example.
:::

## Degree three

The best-known example has the degree three:
$$3x^3 + 4y^3 + 5z^3 = 0 .$$

:::atom nt.places.selmer | Selmer's equation
The equation $3x^3 + 4y^3 + 5z^3 = 0$ has a solution other than zero in the real numbers and in $\mathbb{Q}_p$ for every prime $p$.
:::

E. S. Selmer proved in 1951 that it has only the solution zero in fractions. [His proof][^selmer] is not given here. But that every place says yes we can see for ourselves. In the real numbers every number has a third root. And let $p$ be a prime that leaves the remainder $1$ modulo $3$.

[^selmer]: *The Diophantine equation $ax^3 + by^3 + cz^3 = 0$*, Acta Mathematica 85 (1951), 203–362.

:::pause
Among the remainders other than $0$ modulo such a prime, the third powers form a subgroup of index three. Show that at least one of $3$, $5$, $\frac53$ and $15$ is a third power modulo $p$. Then find a solution in each case. *Hint:* $3 \cdot 3 - 4 - 5 = 0$, and $3 \cdot 27 \cdot 15 + 4 \cdot 125 = 5 \cdot 343$.
+++
Note that $p \ge 7$, so $3$ and $5$ are units. Suppose that $3$ is not a third power. Then the three cosets are those of $1$, $3$ and $9$. So $5$, $\frac53$ or $\frac59$ is a third power. In the last case $15 = 27 \cdot \frac59$ is one as well.

By Hensel's lemma a unit is a third power in $\mathbb{Q}_p$ if it is one modulo $p$, because the derivative $3c^2$ is a unit. So let $c$ be a number in $\mathbb{Q}_p$.

- If $3 = c^3$, take $(c, -1, -1)$, since $9 - 4 - 5 = 0$.
- If $5 = c^3$, take $(-c, c, -1)$, since $-15 + 20 - 5 = 0$.
- If $\frac53 = c^3$, take $(c, 0, -1)$, since $5 - 5 = 0$.
- If $15 = c^3$, take $(3c, 5, -7)$, since $1215 + 500 - 1715 = 0$.
:::

For the primes that leave the remainder $2$ modulo $3$ it is easier, and also [for $3$ itself](/atom/nt.places.selmer.proof).

::drills third-powers

:::recall guess
Where did you look for the no? Would you now say that the places know everything about an equation?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For one equation $a_1x_1^2 + \dots + a_nx_n^2 = 0$ solutions other than zero at every place are enough. For two such equations at once, or for one equation of higher degree, they need not be.
- To check all places, go through finitely many cases: which of a few numbers are squares there?
- An obstacle can belong to no single place. Then look for a sign that every local solution must have, and multiply over all places.
- For fractions the product of all signs is $1$. Whoever has local solutions with another product has proved that they do not come from fractions.
:::

:::write whole-proof proof | Without the symbol
Prove once more that $2y^2 = x^4 - 17z^4$ has only the solution zero in fractions, this time only with remainders. You may use the law of quadratic reciprocity: for an odd prime $q \ne 17$, if $17$ is a square modulo $q$, then $q$ is a square modulo $17$, because $17$ leaves the remainder $1$ modulo $4$.
+++ hint
You may take integers $x$ and $z$ without a common prime factor. Look at the prime factors of $y$.
+++ hint
Show that $y$ is a square modulo $17$. What follows for $2$?
+++
Suppose that there is a solution other than zero. If $x = z = 0$, then $y = 0$. So $x$ and $z$ are not both $0$, and we may multiply $x$ and $z$ by a fraction $t \ne 0$ and $y$ by $t^2$ until $x$ and $z$ are integers without a common prime factor. Then $2y^2$ is an integer, and so is $y$. And $y \ne 0$, since $17$ is not the fourth power of a fraction.

If $17$ divided $y$, it would divide $x$. Then $17^2$ would divide $17z^4$, and $17$ would divide $z$ too. So $17$ does not divide $y$.

Let $q$ be an odd prime factor of $y$. Then $x^4 = 17z^4$ modulo $q$. If $q$ divided $z$, it would divide $x$ too. So $q$ does not divide $z$, and $17$ is a square modulo $q$. By the law of reciprocity $q$ is a square modulo $17$. Also $2 = 6^2$ and $-1 = 4^2$ are squares modulo $17$. So $y$ is a product of squares, say $y = c^2$ modulo $17$, where $17$ does not divide $c$.

Then $2c^4 = x^4$ modulo $17$, and so $2$ is a fourth power modulo $17$. But the fourth powers of $1, \dots, 16$ are only $1$, $4$, $13$ and $16$. This is a contradiction.
:::

## Problems

:::write more-tricks proof | More cheap tricks
Let $p$ and $q$ be different primes. Let $p$ leave the remainder $1$ modulo $8$, let $q$ leave the remainder $1$ modulo $4$, and let $q$ be a square modulo $p$. Show that
$$(x^2 - p)(x^2 - q)(x^2 - pq) = 0$$
has a solution in the real numbers and in $\mathbb{Q}_\ell$ for every prime $\ell$, but none in fractions. Find an example.
+++ hint
At which primes $\ell$ do you need a reason of its own?
+++
None of $p$, $q$ and $pq$ is the square of a fraction, since a prime occurs in them exactly once. So there is no solution in fractions.

In the real numbers $p$ is a square. In $\mathbb{Q}_2$ it is one too, because it leaves the remainder $1$ modulo $8$. In $\mathbb{Q}_p$ the number $q$ is a square by our assumption. By the law of reciprocity $p$ is a square modulo $q$, and so also in $\mathbb{Q}_q$. For every other prime $\ell$ both $p$ and $q$ are units. If neither is a square modulo $\ell$, their product is one.

For example $p = 17$ and $q = 13$: we have $8^2 = 13 + 3 \cdot 17$.
:::
