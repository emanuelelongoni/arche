---
id: dev.geo.triangle.well.where-it-was
title: Where should three towns dig one well?
status: draft
commission: the reading "one-well" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.well.where-it-was/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.parts.two-that-run-round]
---

Three towns want to dig one well and to build a straight road from each town to it. The three roads together are to be as short as possible. The towns find the best place: the roads are $1$, $2$ and $3$ kilometres long, and they make equal angles at the well.

Then the third town moves, $27$ kilometres further out along its road.

*Where should the well be now?*

:::write guess line | Write your guess
The third road is now $30$ kilometres long. Should the well follow the town? How far?
:::

::live geo-triangle/own-well

## The wrong middle

One might take the centroid. It is the middle of the three towns, and when one town moves by $27$ kilometres, it follows by $9$. Let us test it. At the beginning the sum of the distances from the centroid is about $6.13$, a little more than $1 + 2 + 3 = 6$. After the move it is about $41.2$. At the old well it is $1 + 2 + 30 = 33$.

:::pause
The centroid is the best place for something. For what?
+++
For the sum of the *squares* of the distances. In a square a far town counts more than a near one. If $g$ is the centroid, the sum of the squares at $p$ is larger than that at $g$ by $3|p - g|^2$, because [the arrows from $g$ to the towns have the sum $0$](/read/dev.geo.affine.average.ask-everybody).
:::

For the sum of the distances each town pulls equally strongly, however far away it is. This is a first hint: *only the directions of the three roads should count.*

## A bound that does not know the place

We need a proof that one place is better than all others. There are infinitely many others. So one should look for a number that is not larger than *any* sum of roads, and then for a place where the two are equal.

Let the towns be the numbers $a, b, c$, against the clock, and let $p$ be any place. A road does not become longer if one turns it. So the sum of the roads is

$$|a - p| + |b - p| + |c - p| = |a - p| + |\omega^2(b - p)| + |\omega(c - p)| ,$$

where [$\omega$ is the turn by $120^\circ$](/read/dev.geo.triangle.parts.two-that-run-round). Why should one do this?

:::pause
The sum of three lengths is at least the length of the sum of the three arrows. Add the three arrows on the right.
+++
$(a - p) + \omega^2(b - p) + \omega(c - p) = a + \omega^2 b + \omega c - (1 + \omega + \omega^2)\,p$. The bracket is $0$. *The place $p$ has dropped out.* What is left is $a + \omega^2 b + \omega c = 3Q$, three times the first of the two parts of the triangle.
:::

:::atom geo.shapes.well | No roads are shorter
Let $Q = \frac13(a + \omega^2 b + \omega c)$. For every point $p$

$$|p - a| + |p - b| + |p - c| \ge 3|Q| .$$
:::

Two lines, no search, no derivative. The bound is the same for all places. When is it reached?

:::pause
When is the length of a sum of arrows equal to the sum of the lengths? What does this say about the roads?
+++
If all arrows point in the same direction (or are $0$). So $a - p$, $\omega^2(b - p)$ and $\omega(c - p)$ must point in the same direction. If none is $0$, this says: the arrow from $p$ to $b$ has the direction of the arrow to $a$, turned by $120^\circ$, and the arrow to $c$ has this direction turned by $240^\circ$. *The three roads make equal angles.*
:::

[^straight]: ![straight]
  The three roads of the example, two of them turned, laid end to end. At the best place they form a straight line of the length $3|Q|$. (If one angle of the triangle is larger than $120^\circ$, the chain is bent even at the best place.)

So at a place where the three roads make angles of $120^\circ$, in the right order, [nothing is lost][^straight], and no place is better. This answers the riddle.

:::pause
Answer it.
+++
When the third town moves out along its road, the directions of the three roads at the old well stay the same. They still make equal angles. *The well stays where it is.* The best sum is $33$ kilometres.
:::

::drills bound

## Is there always such a place?

The proof was too easy, so let us try it where it may fail. Three towns are given. Is there a place from which one sees them under equal angles?

Suppose there is such a place $p$. The three arrows of length $1$ from $p$ to the towns make angles of $120^\circ$, so their sum is $0$. Such an arrow is $a - p$, divided by the distance $|a - p|$. So $p$ is an average of the three towns with positive weights, and it lies inside the triangle. In the triangle $a, p, b$ the angle at $p$ is $120^\circ$, so the angle at $a$ is smaller than $60^\circ$. The same holds in the triangle $a, p, c$. The two angles at $a$ add up to the angle of the triangle of the towns. *So this angle is smaller than $120^\circ$.* For the flat triangle $a = (0, \frac1{10})$, $b = (-1, 0)$, $c = (1, 0)$ it is not: its cosine is $-\frac{99}{101} < -\frac12$. There is no such place.

So the existence needs an argument, and it must use the angles of the triangle. Let $S(p) = |p - a| + |p - b| + |p - c|$.

*A best place exists.* The function $S$ is continuous, and far away it is large. So one can restrict oneself to a closed disc, and there it takes a smallest value. Let this be at $f$.

*What if $f$ is not a town?* Then $S$ has a slope at $f$. Let $u_a$, $u_b$, $u_c$ be the arrows of length $1$ from $f$ to the towns. For a small step $h$ one has $|f + h - a|^2 = |f - a|^2 - 2|f - a|\langle u_a, h\rangle + |h|^2$. So $|f + h - a| = |f - a| - \langle u_a, h\rangle$, up to an error that is small compared with $|h|$. The three distances together give the gradient $-(u_a + u_b + u_c)$ of $S$. At a smallest value it is $0$.

:::pause
Three arrows of length $1$ have the sum $0$. Which angles do they make?
+++
From $u_a + u_b = -u_c$ we get $|u_a + u_b|^2 = 1$, so $2 + 2\langle u_a, u_b\rangle = 1$ and $\langle u_a, u_b\rangle = -\frac12$. This is the angle $120^\circ$. The same holds for the other pairs.
:::

*What if $f$ is the town $a$?* There $S$ has no slope, because $|p - a|$ has a corner there. Look at what happens if one leaves the town. Let $v_b$ and $v_c$ be the arrows of length $1$ from $a$ to the two other towns, and let $v_b + v_c \ne 0$. A step of the small length $s$ in the direction of $v_b + v_c$ costs $s$ on the road to $a$. By the formula above it gains $s\,|v_b + v_c|$ on the two others, up to an error that is small compared with $s$.

:::pause
When is leaving worth it?
+++
If $|v_b + v_c| > 1$, for then the gain is larger than the cost and the error together, as soon as $s$ is small enough. This is $2 + 2\cos\angle a > 1$, so $\cos\angle a > -\frac12$. *Leaving is worth it exactly if the angle at $a$ is smaller than $120^\circ$.*
:::

(For the "exactly": if the angle is at least $120^\circ$, then $|v_b + v_c| \le 1$, and [one can show](/atom/geo.plane.fermat.proof) that $S(p) > S(a)$ for all $p \ne a$, not only for near ones.)

:::atom geo.plane.fermat | The two cases
(a) If all angles of the triangle are smaller than $120^\circ$, there is exactly one best place. It is not a town, and the three roads make angles of $120^\circ$ there.

(b) If the angle at $a$ is at least $120^\circ$, the best place is the town $a$, and only this one.
:::

The case (b) is a surprise. *The town at the large angle gets the well, and it does not matter how large the angle is.* The bound $3|Q|$ is still true. But it is reached only if the angle is exactly $120^\circ$. If the angle is larger, something is lost everywhere, and least in the town.

Pierre de Fermat posed the question of the best place in the seventeenth century, and Evangelista Torricelli answered it.

::drills cases

## How long are the roads?

In the case (a) the shortest sum is $3|Q|$. We know what the sides and the area say about $|Q|$ and $|P|$:

$$x + y + z = 9\bigl(|Q|^2 + |P|^2\bigr), \qquad 4F = 3\sqrt3\,\bigl(|Q|^2 - |P|^2\bigr),$$

where $x$, $y$, $z$ are the squares of the sides.

:::pause
Eliminate $P$. How long are the shortest roads for an equilateral triangle with the side $1$?
+++
Half the first number is $\frac92(|Q|^2 + |P|^2)$, and $2\sqrt3F = \frac92(|Q|^2 - |P|^2)$. So

$$S^2 = 9|Q|^2 = \frac{x + y + z}2 + 2\sqrt3\,F .$$

For the equilateral triangle $x = y = z = 1$ and $F = \frac{\sqrt3}4$. So $S^2 = \frac32 + \frac32 = 3$ and $S = \sqrt3 \approx 1.73$. Two sides would have the length $2$.
:::

So one can say how long the roads are without knowing where the well is. In the example the sides have the squares $7$, $19$ and $13$, and the area is $\frac{11\sqrt3}4$ (three triangles with the angle $120^\circ$ at the well). So $S^2 = \frac{39}2 + \frac{33}2 = 36$.

::drills lengths

## Find the well

Let all angles be smaller than $120^\circ$ from here on. (Otherwise the well is in a town.) We know how long the roads are. *But where is the well?* So far we have only a smallest value of a function, and nobody can dig there.

Look at the bound once more: $3Q = a + \omega^2b + \omega c$. Write it as an arrow, $3Q = a - t$ with $t = -\omega^2b - \omega c$.

:::pause
Which point is $t$? Compute $t + \omega c + \omega^2 b$.
+++
It is $0$. So $t$, $c$, $b$ are, against the clock, [the corners of an equilateral triangle](/read/dev.geo.triangle.parts.two-that-run-round). As $a, b, c$ run against the clock, too, $t$ lies on the other side of $bc$. *It is the tip of the equilateral triangle that stands outside on this side.*
:::

At the best place $f$ all three turned roads have the direction of their sum, and the first one is not turned. So the arrow from $f$ to $a$ has the direction of the arrow from $t$ to $a$, and it is not longer. That means:

:::atom geo.shapes.find-the-well | Where the well is
Let all angles of a triangle be smaller than $120^\circ$. The best place lies on the segment from each corner to the tip of the equilateral triangle that stands outside on the opposite side. These three segments are equally long, and their length is the shortest sum of the roads.
:::

:::pause
We looked only at the corner $a$. Why does the same hold for $b$ and $c$, and how does one find $f$ with a ruler and a compass?
+++
The names were given at will. The three towns may be called $b, c, a$, and the best place does not know of this. So $f$ is on all three segments, and two of them are enough to find it. Draw equilateral triangles outside on two sides and join each tip with the opposite corner.
:::

So the three lines from the tips to the opposite corners meet in one point. Put the tips and the *centres* of the same three triangles side by side: the centres form [Napoleon's equilateral triangle](/read/dev.geo.triangle.turns.gallows-are-gone), and the tips show the way to the well.

::drills find

:::write whole-proof proof | The bound, from memory
Three points $a, b, c$ and a point $f$ are given. The arrows of length $1$ from $f$ to the three points have the sum $0$. Show without looking back that $S(p) > S(f)$ for every $p \ne f$, where $S(p)$ is the sum of the distances from $p$ to the three points. (You need not use complex numbers.)
+++ hint
For an arrow $u$ of length $1$ one has $|x| \ge \langle x, u\rangle$.
+++
Let $u_a, u_b, u_c$ be the three arrows. Then $|a - p| \ge \langle a - p, u_a\rangle$, and in the same way for $b$ and $c$. So

$$S(p) \ge \langle a - p, u_a\rangle + \langle b - p, u_b\rangle + \langle c - p, u_c\rangle .$$

If one replaces $p$ by $f$, the right side changes by $\langle f - p, u_a + u_b + u_c\rangle = 0$. For $p = f$ it is $|a - f| + |b - f| + |c - f| = S(f)$. So $S(p) \ge S(f)$.

If there is equality, $a - p$ is a multiple of $u_a$, so $p$ is on the line through $f$ and $a$, and in the same way on the line through $f$ and $b$. Three arrows of length $1$ with the sum $0$ make angles of $120^\circ$, so these lines are different, and their only common point is $f$.
:::

:::recall guess
The well stays where it was. Only the direction of a road counts, not its length. This was your guess about the well:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a place is the best one, look for a bound that does not contain the place. Then find where it is reached.
- One may turn arrows before one adds them. The lengths stay, and the turns can be chosen so that the unknown cancels.
- The middle depends on what one adds. For squares it is the centroid, and it runs after a far town. For distances only the directions count.
- A bound may be true and never reached. Then the best place is found in another way, and it may be a place where there is no slope.
:::

## Problems

::problem x.geo.shapes.around

:::write four-towns proof | Four towns
(a) Four towns are the corners of a convex quadrilateral. Where should the well be, if the sum of the four roads is to be as short as possible?

(b) One town lies inside the triangle of the three others. Where should the well be?

(c) In (a) one town moves outwards along the line from the well through the town. Where is the best place now?
+++ hint
For (a) no derivative is needed. Group the roads in pairs.
+++
(a) Let $a, b, c, d$ be the corners in order. For every place $p$ we have $|p - a| + |p - c| \ge |a - c|$, with equality exactly for the points of the diagonal from $a$ to $c$. In the same way $|p - b| + |p - d| \ge |b - d|$. The two diagonals of a convex quadrilateral meet in one point, and there and only there both are equalities. So this is the only best place.

(b) Let $d$ be inside the triangle $a, b, c$, or on its boundary but no corner. *The best place is $d$.* Let $p \ne d$. We show $|p - a| + |p - b| + |p - c| + |p - d| > |d - a| + |d - b| + |d - c|$. The point $p$ and the rays from $d$ through $a, b, c$: these three rays divide the plane into three sectors, each with an angle of at most $180^\circ$, because $d$ is in the triangle. So the ray from $d$ opposite to $p$ lies in one of them, say in that between $a$ and $b$ (its edges included). Then the way from $p$ through $d$ meets the side from $a$ to $b$ in a point $e$, at $d$ or beyond it. So $d = (1 - t)p + te$ with $0 < t \le 1$. Let $L(x) = |x - a| + |x - b|$. By the triangle inequality $L(d) \le (1 - t)L(p) + tL(e)$, and $L(e) = |a - b| \le L(p)$. So $L(d) \le L(p)$. By the triangle inequality $|p - d| + |p - c| \ge |d - c|$. The sum of the two gives the claim with $\ge$.

Equality in the second one needs that $p$ is on the segment from $d$ to $c$. Equality in the first one needs $L(p) = |a - b|$, because $t > 0$. So $p$ is on the segment from $a$ to $b$, and $d$, too, because it lies between $p$ and $e$ or is $e$. As $p \ne d$, the point $c$ would be on the line $ab$, too, and there would be no triangle. So the inequality is strict.

(c) If the town moves along the diagonal away from the common point, the diagonals stay on the same lines and still meet in the same point. *So the well stays*, as for three towns.
:::
