---
id: dev.ana.sphere.one-factor.half-a-globe
title: What are the pure patterns of a ball?
status: draft
commission: the reading "what-are-the-pure-patterns-of-a-ball" of the inquiry "fourier-series" in docs/proposals/levels, for docs/commissions/trust-2026-12/14-ball-and-square.md
checks: dev.ana.sphere.one-factor.half-a-globe/checks/
mathematics: dev.ana.sphere.one-factor.half-a-globe/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Somebody has painted a globe, thick in some places and thin in others. You cut it through the centre, in any direction you like, and weigh the paint on one of the two halves. Whatever cut you choose, the weight is the same.

:::pause no
Must the paint be spread evenly?
+++
No. Put [two equal round spots at opposite places][^spots] and spread the rest evenly. A cut takes from one spot what it gives to the other. In the same way every paint does it that is equally thick at each two opposite places.
:::

[^spots]: ![spots]
  Two equal spots at opposite places. Each half gets as much of them as the other.

So some differences hide from all half globes. Now take a smaller window: a round cap that you may put down anywhere, always of the same size, smaller than a half. It can look at details that a half globe is too large for.

:::write guess line
Suppose that the average thickness under such a cap is the same in every position. Must the paint now be spread evenly? Make a guess.
:::

## Nothing stands alone

[On a circle][^circle] such questions have a clear answer. There are pure waves, and a shift multiplies each of them by a number. So a rule that treats all places alike can only multiply each wave by a number of its own. A window misses a wave exactly if this number is $0$.

[^circle]: The waves are $e^{2\pi inx}$. That they are the only continuous functions which every shift merely multiplies, up to a factor, is [shown here](/read/dev.ana.fourier.bessel.the-constant-stays).

On a ball the places are all alike too. The shifts are now the turns of the ball. So let us look for continuous functions $f$ on the sphere, not $0$ everywhere, that every turn $g$ only multiplies by a number $c(g)$.

Let $t$ be a turn by some angle about some axis. Take a half-turn $h$ about an axis perpendicular to the first one. If one does $h$, then $t$, then $h$ again, [the axis is upside down][^upside] while $t$ is at work, and the result is $t$ backwards. So the factors satisfy $c(h)\,c(t)\,c(h) = \frac1{c(t)}$. Since two half-turns are no turn at all, $c(h)^2 = 1$. So $c(t)^2 = 1$.

[^upside]: ![upside]
  Turned upside down, turned by $t$, and turned upside down again. The two half-turns cancel for the axis, but the turn now runs the other way.

:::pause
We have $c(t)^2 = 1$ for *every* turn $t$. Conclude that $c(t) = 1$. (Do half of the turn, twice.)
+++
Let $r$ be the turn about the same axis by half the angle. Then $t$ is $r$ done twice, so $c(t) = c(r)^2 = 1$.
:::

So no turn changes $f$, and then $f$ has the same value everywhere. The only pure pattern in the old sense is the constant one. On the circle the shifts could be done in any order. The turns of a ball cannot, and this is the price.

## Families

If no pattern can stand alone, let us ask for less: for a *family* of patterns that the turns do not leave. The family should be as small as possible.

Take the height $z$, painted from white at the south pole to black at the north pole. If one turns the ball, one gets the height above another plane, $ax + by + cz$. All of these together are a family. It is made from three members, $x$, $y$ and $z$.

Next take products of two coordinates. A turn makes from each of them a sum of such products. There are six: $x^2$, $y^2$, $z^2$, $xy$, $yz$, $zx$.

:::pause
Is this a new family with six members? Look at $x^2 + y^2 + z^2$.
+++
On the sphere $x^2 + y^2 + z^2 = 1$. So among the combinations of the six products there is an old friend, the constant. It is a smaller family inside this one.
:::

We would like to take the constant away and keep five. But which five? We could leave out $z^2$, but a turn brings it back from $x^2$. We need a mark that tells the five from the constant and that no turn can change. The [Laplace operator][^laplace] gives one:

$$\Delta = \frac{\partial^2}{\partial x^2} + \frac{\partial^2}{\partial y^2} + \frac{\partial^2}{\partial z^2} .$$

It sends $x^2 + y^2 + z^2$ to $6$, and $\alpha x^2 + \beta y^2 + \gamma z^2$ to $2(\alpha + \beta + \gamma)$. So keep the combinations that it sends to $0$: $xy$, $yz$, $zx$, $x^2 - y^2$ and $y^2 - z^2$. These are five.

[^laplace]: It compares the value at a point with [the averages over small balls around it](/atom/ana.pde.mean-value). A turn of space carries balls to balls. So it does not matter whether one turns first or applies $\Delta$ first.

:::atom ana.sphere.pattern | Patterns of order l
Let $l \ge 0$ be a whole number. A *pattern of order $l$* is a function on the unit sphere that is given by a polynomial $p$ in $x, y, z$ with complex coefficients, where all terms of $p$ have the degree $l$ and $\Delta p = 0$. Together with $0$ they form a space $H_l$. Every turn carries it to itself.
:::

For $l = 0, 1, 2, 3, 4$ [the number of products][^triangle] of degree $l$ is $1, 3, 6, 10, 15$. We found one pattern of order $0$, three of order $1$ and five of order $2$, each time the difference to the number two steps before. Is this always so?

[^triangle]: ![triangle]
  The ten products of degree $3$. The multiples of $x^2 + y^2 + z^2$ among their combinations take up three dimensions. Seven remain.

Multiplying by $\varrho = x^2 + y^2 + z^2$ raises the degree by two, and $\Delta$ lowers it by two. There is a way to measure polynomials in which these two are counterparts. Call two different products of coordinates perpendicular, and let the square of the length of $x^ay^bz^c$ be $a!\,b!\,c!$. Then for all $p$ of degree $l - 2$ and all $q$ of degree $l$

$$\langle\varrho p, q\rangle = \langle p, \Delta q\rangle .$$

:::write counterpart short | Why the factorials
Check this for $p = x^b$ and $q = x^{b + 2}$, in one variable, where $\varrho$ is $x^2$ and $\Delta$ is the second derivative.
+++
On the left stands $\langle x^{b + 2}, x^{b + 2}\rangle = (b + 2)!$. The second derivative of $x^{b + 2}$ is $(b + 2)(b + 1)x^b$. So on the right stands $(b + 2)(b + 1)\,b!$, the same number. If the exponents do not fit, both sides are $0$. With three variables one does this for each of them.
:::

Now $\Delta q = 0$ means that $q$ is perpendicular to every $\varrho p$. So every polynomial of degree $l$ splits, in exactly one way, into a pattern of order $l$ and a multiple $\varrho p$, where $p$ has the degree $l - 2$. This settles the count. The number of patterns that are independent of each other is

$$\frac{(l + 1)(l + 2)}2 - \frac{(l - 1)l}2 = 2l + 1 .$$

It settles more. On the sphere $\varrho = 1$. So on the sphere one may drop the factor $\varrho$, split $p$ again, and go on. *Every polynomial is, on the sphere, a sum of patterns.* And [polynomials come uniformly close to every continuous function on the sphere](/atom/top.compact.stone-weierstrass).

:::atom ana.sphere.families | One, three, five, seven
- There are exactly $2l + 1$ independent patterns of order $l$.
- Finite sums of patterns come uniformly as close as one likes to each continuous function on the sphere.
- A continuous function $f$ is $0$ if the integral of $f\,\overline p$ over the sphere is $0$ for all patterns $p$ of all orders.
:::

::drills families

## Can a family be split?

The six products looked like one family and were two. Perhaps the five fall apart again, or the seven?

Suppose that there is a smaller family $V$ in $H_l$ which the turns do not leave, and that it contains more than $0$. What can we find in it? Take a pattern $f$ of $V$ and a place where it is not $0$. Turn this place to the north pole. Then turn the ball slowly about its axis, all the way round, and take [the average of all these positions][^average]. The average is still in $V$. It is not $0$, for the value at the pole has never changed. And no turn about the axis changes it: it depends on the height only.

[^average]: ![average]
  A pattern of order $2$, seen from above the pole, and its average over all turns about the axis.

How many patterns of order $l$ are there that depend on the height only?

:::pause
Find all patterns of order $2$ that no turn about the $z$-axis changes.
+++
Such a polynomial contains only $z$ and $x^2 + y^2$. So it is $\alpha z^2 + \beta(x^2 + y^2)$, and $\Delta$ sends it to $2\alpha + 4\beta$. This is $0$ for $\beta = -\frac\alpha2$. So up to a factor there is only $z^2 - \frac12(x^2 + y^2)$. On the sphere it is $\frac12(3z^2 - 1)$.
:::

It is the same for each order. $\Delta q = 0$ connects each coefficient with the next one, and nothing is left to choose except the value at the pole.

:::atom ana.sphere.axis | One round pattern in each family
For each $l$ there is exactly one pattern $Z_l$ of order $l$ that no turn about the $z$-axis changes and that has the value $1$ at the north pole.
:::

We call $Z_l$ [the round pattern][^round] of order $l$. So every family $V$ that the turns do not leave, and that is not just $0$, contains $Z_l$. Now comes the end of the argument, and it is short. The patterns in $H_l$ that are perpendicular to all of $V$ are also a family that the turns do not leave. (Here *perpendicular* means that the integral of $p\,\overline q$ over the sphere is $0$. A turn changes no area, so it keeps right angles.) If $V$ is not all of $H_l$, this second family has more than $0$ in it, too. So it also contains $Z_l$. Then $Z_l$ would be perpendicular to itself, and this is impossible.

[^round]: ![round]
  The round patterns of the orders $1$ to $4$, seen from the side. They are positive on the dark strips and negative on the white ones.

:::atom ana.sphere.irreducible | The turns mix a whole family
- A family inside $H_l$ that no turn leaves is $\{0\}$ or $H_l$.
- Patterns of different orders are perpendicular to each other.
- On the sphere $Z_l$ is $P_l(z)$, with [Legendre's polynomial](/atom/ana.approx.legendre) $P_l$.
:::

The second line comes [for nothing][^nothing] from the first one, by counting. That $1, 3, 5, 7, \dots$ are different numbers is all it needs.

[^nothing]: Cast the perpendicular shadow of each $p$ of order $l$ on $H_m$. This map respects turns. What it sends to $0$ is a family in $H_l$, and its image is a family in $H_m$. So if it is not zero, it loses nothing and reaches everything. Then $2l + 1 = 2m + 1$.

## One number for each family

Now let $T$ be a rule that makes from each continuous function on the sphere another one. It should add, and it should treat all places and directions alike: if one turns $f$, the result $Tf$ is turned in the same way. Looking through a round window is such a rule, where $(Tf)(x)$ is the average of $f$ under the window with the centre $x$.

What does $T$ do to a pattern $p$ of order $l$? The share of $Tp$ in another family $H_m$ depends on $p$ by a map that respects turns. As before, it is $0$. So $Tp$ stays in the family. And inside the family there is some pattern, not $0$, that $T$ only multiplies by a number $\lambda$, because we allow complex numbers. All patterns that $T$ multiplies by this $\lambda$ are a family that no turn leaves. So they are all of $H_l$.

:::atom ana.sphere.one-factor | One factor for each family
Let $T$ be a linear rule that sends continuous functions on the sphere to continuous functions and respects all turns. For each $l$ there is one number $\lambda_l$ with $Tp = \lambda_lp$ for *all* patterns $p$ of order $l$. It is the value of $TZ_l$ at the north pole.
:::

So a rule without favourites is a list of numbers $\lambda_0, \lambda_1, \lambda_2, \dots$, as on the circle. But on the circle [each wave had a number for itself][^cosine]. Here nine patterns of order $4$ share one. If a rule misses one of them, it misses them all.

[^cosine]: Two waves of the same length, $e^{2\pi inx}$ and $e^{-2\pi inx}$, may get different factors on the circle. A rule can prefer one direction of running round. On the ball a direction can be turned into the opposite one.

The last sentence of the theorem makes the factor easy to find. *One function and one point are enough.* Put the window on the north pole, look at the round pattern, and take the average.

::live ana-sphere/window

::drills factors

## Thin windows

Let us begin with the thinnest window there is, a great circle. The rule $M$ takes the average of $f$ over the great circle that is everywhere a quarter of the way round from $x$. For the north pole this is the equator. There $Z_l$ has one value all along, so $\lambda_l$ is just this value.

:::pause
For which orders $l$ is the round pattern $0$ on the equator? Remember that $Z_l$ is made from the terms $z^l$, $z^{l - 2}(x^2 + y^2)$, $z^{l - 4}(x^2 + y^2)^2$, …
+++
On the equator $z = 0$. If $l$ is odd, every term contains $z$, and the value is $0$. If $l$ is even, the last term $(x^2 + y^2)^{l/2}$ has no $z$, and its value is $1$. Its coefficient is not $0$: from one coefficient to the next one multiplies by a number that is not $0$. So the value is $0$ for the odd orders, and only for these.
:::

A pattern of odd order has opposite values at opposite places, and one of even order has equal values there. So the averages over great circles miss exactly the functions with $f(-x) = -f(x)$. All the rest they see.

:::atom ana.sphere.great-circles | What great circles see
Let $f$ be continuous on the sphere. Its average over every great circle is $0$ if and only if $f(-x) = -f(x)$ for all $x$.
:::

::drills circles

## Back to the paint

Now the round window. Let its edge be at the height $c$, when it lies on the north pole. Slices of the sphere [between two heights][^slices] have an area that depends only on the difference of the heights. So one can average over the height alone, and

$$\lambda_l = \frac1{1 - c}\int_c^1P_l(t)\,dt .$$

[^slices]: ![slices]
  The three slices have the same height, and so [they have the same area](/atom/ana.sphere.slices). The upper one is narrow, but it lies flat.

For the half globe $c = 0$. The integral of $P_l$ from $0$ to $1$ is $1$ for $l = 0$. After this [it is $0$ for all even $l$ and not $0$ for all odd $l$](/atom/x.ana.sphere.half-globe). So half globes miss the even patterns, except the constant, and see the odd ones. Great circles do the opposite. The paint in the beginning was not a trick with two spots. *Every* paint that all half globes find evenly spread is equally thick at opposite places.

And the smaller window? Let us try the order $3$, with $P_3 = \frac12(5t^3 - 3t)$:

$$\int_c^1\frac{5t^3 - 3t}2\,dt = \frac{(1 - c^2)(5c^2 - 1)}8 .$$

This is $0$ for $c = \frac1{\sqrt5}$. That is a window which reaches $63.4^\circ$ down from its centre. It is smaller than a half globe, and all seven patterns of order $3$ hide from it.

:::recall guess
So the smaller window can miss something, too. It is not a question of small or large. For most sizes nothing hides, but no order from $2$ on is safe from all windows.
:::

:::write safe short | No order is safe
Let $l \ge 2$, and let $G(c)$ be the integral of $P_l$ from $c$ to $1$. Show that $G(c) = 0$ for some $c$ with $-1 < c < 1$. You may use that $P_l$ is perpendicular to every polynomial of lower degree on the interval from $-1$ to $1$.
+++ hint
What is the integral of $G$ from $-1$ to $1$? Integrate by parts, with the factor $1 + c$.
+++
As $P_l$ is perpendicular to $1$, we have $G(-1) = 0 = G(1)$. The derivative of $G$ is $-P_l$. Integrate by parts:

$$\int_{-1}^1G(c)\,dc = \int_{-1}^1(1 + c)P_l(c)\,dc = 0 ,$$

because $1 + c$ has the degree $1$, which is less than $l$. So $G$ is not positive everywhere between $-1$ and $1$, nor negative everywhere. As it is continuous, it is $0$ somewhere in between. Moreover $G(-c)$ is $G(c)$ or $-G(c)$. So there is such a window that is not larger than a half globe.
:::

Why "for most sizes"? Each $G$ is a polynomial and has finitely many zeros. All orders together give a sequence of heights $c$, and a sequence cannot fill an interval. So nearly every window sees everything, but whoever wants to be sure has to look at its size.

::drills windows

:::write circles proof | A proof from memory
Let $f$ be continuous on the sphere with $f(-x) = f(x)$ for all $x$, and let its average over each great circle be $0$. Show that $f = 0$. Say where you use that one family has only one factor.
+++ hint
Look at the integral of $f\,\overline p$ for a pattern $p$ of order $l$. What do you know if $l$ is odd, and what if $l$ is even?
+++
Let $M$ be the average over great circles. It is linear, respects turns, sends continuous functions to continuous functions, and does not make the largest size of a function greater. So it has one factor $\lambda_l$ for each family. This is the value of the round pattern on the equator, which is not $0$ for even $l$.

Let $p$ be a pattern of order $l$, and write $(f, p)$ for the integral of $f\,\overline p$. If $l$ is odd, then $p(-x) = -p(x)$. With $f(-x) = f(x)$ this gives $(f, p) = 0$, as opposite places cancel. For even $l$ we use that $(Mf, p) = \lambda_l(f, p)$. This is true for finite sums of patterns, since different orders are perpendicular and all of $H_l$ has the one factor $\lambda_l$. It carries over to $f$, because such sums come uniformly close to $f$. Now $Mf = 0$ and $\lambda_l \ne 0$, so $(f, p) = 0$.

So $f$ is perpendicular to all patterns of all orders. Hence $f = 0$.
:::

## What to take with you

- If no single thing is kept by all symmetries, look for the smallest family that is kept.
- To show that a family cannot be split, find one member that every part must contain. An average over some of the symmetries produces it.
- To know a rule that respects the symmetries, test it on the simplest member, at the simplest place.
- Before you conclude from averages that all is even, ask what the window can miss. On a flat carpet a disc misses something too, whatever its size. [A triangle that may be shifted and turned misses nothing](/atom/ana.figures.triangle).

## Problems

::problem x.ana.sphere.half-globe
