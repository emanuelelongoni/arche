---
id: dev.ring.quadratic.discs.fill-the-holes
title: Which rings with a square root of a negative number allow division?
status: draft
commission: the reading "which-quadratic-rings-allow-division" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.quadratic.discs.fill-the-holes/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Among the numbers $a + b\sqrt{-3}$ with whole $a$ and $b$ we have

$$2 \cdot 2 = 4 = (1 + \sqrt{-3})(1 - \sqrt{-3}) .$$

These are two different factorisations of $4$. (The [norm][^norm] $a^2 + 3b^2$ is never $2$. So none of the four factors can be split further, and only $1$ and $-1$ are units.)

[^norm]: The norm of $z$ is $z\bar z = |z|^2$, the square of the distance from $0$. It respects products. A number is a unit exactly if its norm is $1$. [What do ordinary integers know about a larger number?](/read/dev.nt.whole.norm.what-ordinary-integers-know)

Now make a drawing. The numbers $a + b\sqrt{-3}$ are the corners of a grid of rectangles with the sides $1$ and $\sqrt3$. Draw around each of them [a disc of radius $1$, without its edge][^three]. The discs cover the whole plane, with one exception in each rectangle: its middle has the distance $\frac{\sqrt{1 + 3}}2 = 1$ from the corners.

[^three]: ![three]
  The grid of the numbers $a + b\sqrt{-3}$ with the discs of radius $1$. The hollow points lie on the edges of four discs and in none.

Put a point exactly there. Let $w = \frac{1 + \sqrt{-3}}2$, and admit all numbers $a + bw$.

:::pause
What becomes of the two factorisations of $4$, if $w$ is admitted?
+++
$1 + \sqrt{-3} = 2w$ and $1 - \sqrt{-3} = 2\bar w$, and $w\bar w = \frac{1 + 3}4 = 1$. So $w$ is a unit, and the second factorisation is $2w \cdot 2\bar w$. It is the first one in disguise.
:::

So filling the holes has repaired the factorisation. Is this an accident? What have discs to do with factors?

:::write guess line
Take $\sqrt{-5}$ in place of $\sqrt{-3}$. The two factorisations $2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$ are different too. Can one repair this in the same way? Guess.
:::

## Why discs?

[Factorisation is unique if one can divide][^why] with a remainder that is smaller than the divisor. Let us measure size by the absolute value. We want to divide $b$ by $a \ne 0$. For every $q$ in our ring we have a remainder $b - qa$. It is smaller than $a$ exactly if

[^why]: With division every ideal has one generator, and then what cannot be split is prime. [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves)

$$|b - qa| < |a| , \quad \text{that is,} \quad \Bigl|\frac ba - q\Bigr| < 1 .$$

So one can divide $b$ by $a$ exactly if the quotient $\frac ba$ lies in one of the discs. And the middle of a rectangle is such a quotient, $\frac{1 + \sqrt{-n}}2$.

Let $n \ge 1$ be an integer, and take the numbers $x + y\sqrt{-n}$. The middle of a rectangle has the distance $\frac{\sqrt{1 + n}}2$ from the corners, and every other point of the rectangle is nearer to some corner. This is less than $1$ exactly for $n = 1$ and $n = 2$.

:::atom ring.quadratic.division | The rectangular grids
Let $n \ge 1$ be an integer. In the ring of the numbers $x + y\sqrt{-n}$ with whole $x$, $y$ one can always divide with a remainder of smaller norm exactly if $n = 1$ or $n = 2$.
:::

## When may the middles be added?

For $n = 3$ the middles became new numbers, and we got a ring. Does this always work?

:::pause
Try $\sqrt{-5}$. Let $w = \frac{1 + \sqrt{-5}}2$ be a middle, and calculate $w^2$. Is it a point of the grid, or a middle?
+++
$w^2 = \frac{1 - 5 + 2\sqrt{-5}}4 = -1 + \frac12\sqrt{-5}$. It is neither. It lies in the middle of an *edge*. So the grid points and the middles together are not closed under multiplication.
:::

In general $w^2 = w - \frac{n + 1}4$. This is one of the numbers $a + bw$ with whole $a$, $b$ only if $4$ divides $n + 1$.

:::atom ring.quadratic.halves | The finer grid
Let $n \ge 1$ be an integer and $w = \frac{1 + \sqrt{-n}}2$. The numbers $a + bw$ with whole $a$ and $b$ form a ring exactly if $n \equiv 3 \pmod 4$.
:::

:::recall guess
For $\sqrt{-5}$ one cannot repair it in this way. The middles do not fit. (What helps there are not new points but ideals. [What does a prime split into if there is no number to divide it?](/read/dev.nt.whole.splitting.no-number-to-divide))
:::

## Which holes remain?

So let $n \equiv 3$ modulo $4$. The new points fill the old holes. But there may be new holes. Which point is now the farthest from the grid?

Join $0$, $1$ and $w$. [Copies of this triangle][^triangle] fill the plane, some of them standing on their heads. So it is enough to look at one triangle. Which point in it is farthest from the corners?

[^triangle]: ![triangle]
  The triangle $0, 1, w$ for $n = 11$, with the middle of the circle through its corners. The three long lines from the middle are equal, and the short ones stand on the sides at right angles. They cut the triangle into six right triangles.

It is the middle of the circle through the three corners. All angles of the triangle are less than $90°$, so this middle lies inside. Draw from it the lines to the corners and the perpendiculars to the sides. They cut the triangle into six right triangles, and each of them has one corner of the large one. The radius $\rho$ is the longest side in each. *So every point of the triangle has a distance of at most $\rho$ from some corner.*

:::pause
How large is $\rho$? The corners are $0$ and $1$ on the base and $w$ at the height $h = \frac{\sqrt n}2$ over the middle of the base. Let the middle of the circle be at the height $v$.
+++
$v^2 + \frac14 = \rho^2$ and $\rho = h - v$. So $\frac14 = h^2 - 2hv$, and

$$\begin{aligned} v &= \frac{h^2 - \frac14}{2h} = \frac{n - 1}{4\sqrt n}, \\ \rho &= h - v = \frac{n + 1}{4\sqrt n} . \end{aligned}$$
:::

The middle of the circle is not nearer to any other grid point either: in its own row the nearest points are $0$ and $1$, in the next row it is $w$, and all other rows are farther away. And it is $\frac12 + vi = \frac{2n + (n - 1)\sqrt{-n}}{4n}$, a quotient of two numbers of the ring. So one can always divide exactly if $\rho < 1$, that is, $(n + 1)^2 < 16n$. For $n = 3, 7, 11$ this says $16 < 48$, $64 < 112$ and $144 < 176$. For $n = 15$ it would be $256 < 240$, and beyond that it is worse, because $(n + 1)^2 - 16n = n(n - 14) + 1$.

:::atom ring.quadratic.discs | The finer grids
Let $n \equiv 3 \pmod 4$ be a positive integer and $w = \frac{1 + \sqrt{-n}}2$. Every complex number has a distance of at most $\frac{n + 1}{4\sqrt n}$ from some number $a + bw$ with whole $a$, $b$, and there is a quotient of two such numbers for which this distance is attained.

In the ring of these numbers one can always divide with a remainder of smaller norm exactly if $n$ is $3$, $7$ or $11$.
:::

So [five of our grids][^five] have no holes.

[^five]: ![five]
  The grids of $\sqrt{-1}$ and $\sqrt{-2}$, and the finer grids of $\sqrt{-3}$, $\sqrt{-7}$ and $\sqrt{-11}$, with their discs. Last the finer grid of $\sqrt{-15}$, with a hole.

::drills holes

::live ring-quadratic/own-ring

## Perhaps one measures wrongly

For the other rings we have shown only that the absolute value is no good measure. Perhaps another one does it. A *size* can be any rule that gives to each number of the ring other than $0$ one of the values $0, 1, 2, \dots$ One can divide if for all $b$ and all $a \ne 0$ there is a $q$ such that $b - qa$ is $0$ or has a smaller size than $a$. Nothing is said about distances. How can one exclude *all* such rules?

There is [one element][^smallest] that every rule must have. Suppose that a ring with $1 \ne 0$ has such a size and is not a field. Among its numbers that are neither $0$ nor units take one of smallest size, $z$. Divide anything by $z$. The remainder is $0$ or smaller than $z$, so it is $0$ or a unit.

[^smallest]: There is a smallest size because the sizes are among $0, 1, 2, \dots$ If all positive real numbers were allowed, there might be smaller and smaller ones. The same element was used in [Must one be able to divide in order to have one generator?](/read/dev.ring.euclid.nineteen-principal.double-the-quotient)

:::pause
Suppose that the only units are $1$ and $-1$. How many classes modulo $z$ can there be? What does this say about the norm of $z$?
+++
Every number is equal modulo $z$ to $0$, $1$ or $-1$. So there are at most three classes. But [the number of classes is the norm][^count] of $z$. So $N(z) \le 3$.
:::

[^count]: This holds in each of our rings. [What is left if a Gaussian integer is set to zero?](/read/dev.ring.gauss.residues.crosses-on-a-board)

*So every size, however strange, would lead to a number with a small norm.* And there are few of these. Take the numbers $x + y\sqrt{-n}$ with $n \ge 4$. If $y \ne 0$, the norm is at least $4$. In the finer grid with $n \ge 15$ the norm of a number off the real axis is at least $\frac{15}4$. So in both cases only $0$, $1$ and $-1$ have a norm of at most $3$. They are $0$ and the units, and $z$ is neither. So there is no size.

One ring is left, that of $\sqrt{-3}$ without the middles. It escapes, because $\sqrt{-3}$ has the norm $3$ and leaves three classes, $0$, $1$ and $-1$. But we know that $4$ has two factorisations there. With division this would be impossible.

:::atom ring.quadratic.no-size | Exactly five
Among the rings of all $x + y\sqrt{-n}$ with $n \ge 1$, and of all $x + y\,\frac{1 + \sqrt{-n}}2$ with positive $n \equiv 3 \pmod 4$, exactly five have a size with the values $0, 1, 2, \dots$ with which one can always divide. They are those with $n = 1, 2$ of the first kind and $n = 3, 7, 11$ of the second.
:::

We had two arguments, one with discs and one with classes. The first says that the usual size works in five rings. The second says that in the others nothing works. That together they leave no gap is a piece of luck. For [square roots of positive numbers][^real] both would have to be thought through again.

[^real]: The numbers $x + y\sqrt2$ all lie on the real line, and as near to each other as one likes. There $x^2 - 2y^2$ is no distance.

Without division there may still be one generator for every ideal. The finer grid of $\sqrt{-19}$ [is such a ring][^nineteen].

[^nineteen]: [Must one be able to divide in order to have one generator?](/read/dev.ring.euclid.nineteen-principal.double-the-quotient)

::drills sizes

::live ring-quadratic/own-ring show=size

:::write whole-proof proof | No size at all, from memory
Let $R$ be the ring of the numbers $x + y\sqrt{-6}$ with whole $x$ and $y$. Prove that there is no size with the values $0, 1, 2, \dots$ such that one can always divide in $R$ with a remainder that is $0$ or of smaller size. You may use that modulo $z \ne 0$ there are exactly $N(z) = |z|^2$ classes.
+++ hint
What are the units of $R$? Look at an element of smallest size among those that are neither $0$ nor units.
+++
The norm of $x + y\sqrt{-6}$ is $x^2 + 6y^2$. A unit has the norm $1$, so the units are $1$ and $-1$. For example $2$ is neither $0$ nor a unit.

Suppose that there is such a size. Let $z$ have the smallest size among the elements that are neither $0$ nor units. Divide any $b$ in $R$ by $z$. The remainder is $0$, or it has a smaller size than $z$. In the second case it is a unit or $0$ by the choice of $z$. So $b$ is equal to $0$, $1$ or $-1$ modulo $z$, and there are at most three classes. Hence $N(z) \le 3$.

But $x^2 + 6y^2 \le 3$ holds only for $y = 0$ and $x = 0, 1, -1$. So $z$ is $0$ or a unit, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To divide means to find a grid point near a quotient. So look for the point that is farthest from the grid.
- New numbers may repair a ring. First test whether they form a ring together with the old ones.
- *This size does not work* is much weaker than *no size works*. For the second, find something that every size must have, for example a smallest element that is not a unit.
- Two arguments that cover all cases together may still be about different things.
:::

## Problems

::problem x.ring.quadratic.fill-the-middles
