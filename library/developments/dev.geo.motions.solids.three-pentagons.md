---
id: dev.geo.motions.solids.three-pentagons
title: Which regular solids are there, and why no others?
status: draft
commission: the reading "which-regular-solids-there-why" of the inquiry "plane-motions" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.motions.solids.three-pentagons/checks/
mathematics: dev.geo.motions.solids.three-pentagons/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Cut three equal regular pentagons out of cardboard, and tape them together around one point. They do not quite fill the space around it: [a gap of $36°$][^gap] is left. Pull the gap shut, and tape it, too. The cardboard rises from the table and becomes a cap.

[^gap]: ![gap]
  Three regular pentagons around a point. Each has the angle $108°$ there.

Now go on, with three pentagons at every corner, until the cardboard closes to a solid. How many pentagons will you need? *The gap of $36°$ already knows it.* No more gluing is necessary.

:::write guess line
How could one gap at one corner know the size of the whole? Guess in one line, and guess the number, too.
:::

## Room at a corner

We call a convex solid *regular* if all its faces are equal regular polygons and if the same number of them meet at every corner. Let each face have $p$ corners, and let $q$ faces meet at each corner. Then $p \ge 3$, and $q \ge 3$, because two faces cannot make a corner.

A regular polygon with $p$ corners has the angle $180° - \frac{360°}p$ at each of them. [At a corner of a convex solid][^room] the angles of the faces add up to less than $360°$. So a gap must be left.

[^room]: With exactly $360°$ a corner that is bent inwards nowhere would have to lie flat, and with more the corner would have to be bent inwards somewhere. Euclid states this in Book XI of the *Elements*, and uses it at the very end, for the regular solids. We use it without a proof.

:::write corners proof | Which corners leave a gap?
Find all pairs $(p, q)$ with $p, q \ge 3$ for which $q$ regular polygons with $p$ corners leave a gap around a point. For which pairs is there exactly no gap?
+++ hint
Write the condition as an inequality for $\frac1p + \frac1q$.
+++ hint
Multiply it by $2pq$. Can you write the result with the product $(p - 2)(q - 2)$?
+++
The angles must add up to less than a full turn: $q\left(180° - \frac{360°}p\right) < 360°$. Divide by $360°\, q$. This gives $\frac12 - \frac1p < \frac1q$, that is, $\frac1p + \frac1q > \frac12$. Multiply by $2pq$: $2q + 2p > pq$, and this is the same as
$$(p - 2)(q - 2) < 4 .$$
Both factors are whole numbers and at least $1$. So their product is $1$, $2$ or $3$, and
$$(p, q) = (3, 3),\ (3, 4),\ (4, 3),\ (3, 5),\ (5, 3) .$$

No gap at all is left if the product is $4$: for $(3, 6)$, $(4, 4)$ and $(6, 3)$. These are the floors that one can tile with triangles, with squares and with hexagons.
:::

*So there is room for at most five kinds of corners.* But a corner is not yet a solid. Does each of the five close? And how large does it become?

::drills corner

## All gaps together

Imagine that somebody has finished a convex solid, regular or not. Let it have $V$ corners, $E$ edges and $F$ faces. [Euler's formula][^euler] says that $V - E + F = 2$. Now add up the gaps at all corners.

[^euler]: For a cube $8 - 12 + 6 = 2$. The formula holds [for every convex solid](/atom/geo.polytopes.euler.proof).

:::write total proof | The sum of the gaps
The *gap* at a corner is $360°$ minus the sum of all the angles of faces at this corner. Show that the gaps of a convex solid add up to $720°$, whatever its faces are.
+++ hint
Add up all the angles in another order, face by face. What is the sum of the angles of a polygon with $k$ corners?
+++ hint
If one counts the sides of all faces, how often does one count each edge?
+++
The sum of all gaps is $360°\, V$ minus the sum of all angles. A face with $k$ corners has the angles $180°\,(k - 2)$ together. Add this over all faces. The numbers $k$ add up to $2E$, because each edge is a side of two faces. So all angles together are $180°\,(2E - 2F) = 360°\,(E - F)$, and the gaps are together
$$360°\, V - 360°\,(E - F) = 360°\,(V - E + F) = 720° .$$
:::

Now the pentagons. Every corner has the gap $36°$, and all gaps together are $720°$. So there are $720 : 36 = 20$ corners. Three pentagons meet at each, which makes $60$ corners of pentagons, and each pentagon has $5$. *You need twelve pentagons.*

:::pause
Four equal triangles with equal sides meet at each corner. How many triangles does one need until the solid closes?
+++
The gap at each corner is $360° - 4 \cdot 60° = 120°$. So there are $720 : 120 = 6$ corners. This makes $6 \cdot 4 = 24$ corners of triangles, and so $8$ triangles.
:::

In this way each of the five corners tells us how large its solid must be, if there is one.

| faces at a corner | gap | corners | edges | faces | name |
|---|---|---|---|---|---|
| $3$ triangles | $180°$ | $4$ | $6$ | $4$ | tetrahedron |
| $4$ triangles | $120°$ | $6$ | $12$ | $8$ | octahedron |
| $3$ squares | $90°$ | $8$ | $12$ | $6$ | cube |
| $5$ triangles | $60°$ | $12$ | $30$ | $20$ | icosahedron |
| $3$ pentagons | $36°$ | $20$ | $30$ | $12$ | dodecahedron |

The sum of the gaps does not even need a convex solid. It needs only a surface without a border that is put together from polygons.

:::atom geo.surfaces.polyhedra | What the gaps know
Let a closed surface be put together from finitely many plane triangles, so that each side belongs to exactly two of them. Let $V$, $E$ and $F$ be the numbers of corners, sides and triangles after the gluing. Then the gaps at all corners add up to
$$360°\,(V - E + F) .$$
A gap may be negative here: then the angles at the corner are more than a full turn.
:::

For [a square ring][^ring] the sum is $0°$, whatever its size is. The eight outer corners have the gap $90°$, and the eight inner ones $-90°$.

[^ring]: ![ring]
  A square picture frame made of thick bars. It has one hole, and $V - E + F = 0$ if its faces are cut into triangles.

::drills gaps

::live geo-moves/at-a-corner

## Without any angle

Blow up a cube of rubber until it is a ball. The faces are bent now, the edges are curved, and the angles no longer help: on a round ball they add up to $360°$ at every corner, and no gap is left. But one can still count: the ball is divided into $6$ countries with $4$ borders each, and $3$ of them meet at every corner. Let us call a division *even* if every country has the same number $p$ of borders and at every corner the same number $q$ of countries meet. Which numbers can an even division of a ball have?

:::write whole-proof proof | Only counting
Let $p, q \ge 3$, and let $V, E, F \ge 1$ be whole numbers with
$$pF = 2E = qV \quad\text{and}\quad V - E + F = 2 .$$
Show that $(p, q)$ is one of the five pairs from above, and that $p$ and $q$ determine $E$.
+++ hint
Express $V$ and $F$ by $E$, and put them into $V - E + F = 2$.
+++ hint
Divide by $2E$. What do you know about the right side?
+++
We have $V = \frac{2E}q$ and $F = \frac{2E}p$. So $\frac{2E}q - E + \frac{2E}p = 2$. Divide by $2E$:
$$\frac1p + \frac1q = \frac12 + \frac1E .$$
As $\frac1E > 0$, this is the inequality from the corners, and it has only the five solutions. The equation also gives $E$: the number $\frac1E$ is $\frac1p + \frac1q - \frac12$.
:::

:::atom grp.reflections.platonic | Only five possibilities
Let $p, q \ge 3$ be whole numbers.

- $\frac1p + \frac1q > \frac12$ holds exactly for $(3, 3)$, $(3, 4)$, $(4, 3)$, $(3, 5)$ and $(5, 3)$.
- If $V, E, F \ge 1$ are whole numbers with $pF = 2E = qV$ and $V - E + F = 2$, then $(p, q)$ is one of these pairs, and $E = \frac{2pq}{2p + 2q - pq}$.
:::

::proofs two-ways

What did the two ways see?

| | Angles | Counting |
|---|---|---|
| begins with | one corner | the whole surface |
| needs | flat, regular faces and a convex corner | an even division with $p, q \ge 3$, and $V - E + F = 2$ |
| the inequality says | the faces leave a gap | $\frac1E$ is more than $0$ |
| is good for | cardboard | everything that can be bent into a ball |

:::pause yes
Peel an orange with $7$ sections. Its surface is divided into $7$ strips, which all meet at the top and at the bottom. Is this division even?
+++
Yes, $p = 2$ and $q = 7$: each strip has two sides and two corners, and seven of them meet at both corners. We have $V - E + F = 2 - 7 + 7 = 2$. This works for every number of sections. Cardboard would not allow $p = 2$, since no flat polygon has two corners. On a ball there is nothing wrong with it. So the assumption $p \ge 3$ was not only there for convenience.
:::

::drills count

## The five exist

Up to now nobody has built anything. We know only that there are no more than five pairs $(p, q)$, and how many corners, edges and faces belong to each. (A pair also fixes the solid, up to its size. We do not prove this here.) Three of the solids are easy to find.

- The *cube* has the corners $(\pm1, \pm1, \pm1)$.
- Take every second corner of the cube, those with the product $1$. They are the four corners of a *tetrahedron*, and its edges are diagonals of the squares.
- The centres of the six faces of the cube are the corners of an *octahedron*.

For five triangles at a corner one needs a good idea. Take [three equal rectangles][^gold], each at a right angle to the two others, with the sides $2$ and $2\varphi$. How long must $\varphi$ be, so that every corner has the same distance from all the corners next to it?

[^gold]: ![gold]
  Three rectangles that stand at right angles to each other. The hollow dot is a corner hidden behind the two others. The thin lines join corners with the distance $2$.

:::write golden proof | Twelve corners
The corners of the three rectangles are the points $(0, \pm1, \pm\varphi)$, $(\pm1, \pm\varphi, 0)$ and $(\pm\varphi, 0, \pm1)$, with $\varphi > 1$. Choose $\varphi$ so that $(0, 1, \varphi)$ has the same distance from $(0, -1, \varphi)$ and from $(1, \varphi, 0)$. Which other corners have this distance from $(0, 1, \varphi)$?
+++ hint
The first distance is $2$. Write down the square of the second one.
+++ hint
You get $\varphi^2 = \varphi + 1$. Now go through the other nine corners.
+++
The square of the distance from $(0, 1, \varphi)$ to $(1, \varphi, 0)$ is $1 + (\varphi - 1)^2 + \varphi^2 = 2 + 2(\varphi^2 - \varphi)$. It is $4$ exactly if $\varphi^2 - \varphi = 1$, so $\varphi = \frac{1 + \sqrt5}2$. This is the *golden ratio*.

In the same way $(-1, \varphi, 0)$ and $(\pm\varphi, 0, 1)$ have the distance $2$. The other six corners are farther away: $(0, 1, -\varphi)$ and $(0, -1, -\varphi)$ by at least $2\varphi$, $(\pm1, -\varphi, 0)$ by $\varphi + 1$ in the second coordinate alone, and $(\pm\varphi, 0, -1)$ by $\varphi + 1$ in the third. And $\varphi + 1 > 2$. So exactly five corners are neighbours of $(0, 1, \varphi)$.
:::

The five neighbours stand in a ring around the corner: $(1, \varphi, 0)$, $(-1, \varphi, 0)$, $(-\varphi, 0, 1)$, $(0, -1, \varphi)$, $(\varphi, 0, 1)$ and back to the first. Each has the distance $2$ from the next. So five triangles with equal sides meet there. All twelve corners are alike, because one can exchange the coordinates in a circle and change their signs. This is the *icosahedron*, with $20$ triangles. The centres of these triangles are the $20$ corners of the *dodecahedron*. And there are its twelve pentagons, [one around each corner of the icosahedron][^five]. With the coordinates one can check the rest: all other corners lie on one side of each triangle, and the five centres around a corner form a flat, regular pentagon. We leave this out.

[^five]: ![five]
  The five regular solids. The cube and the octahedron belong together, and so do the last two: the centres of the faces of one are the corners of the other.

If one goes from a solid to the centres of its faces, $p$ and $q$ change places. This is why $(q, p)$ is on the list whenever $(p, q)$ is. The tetrahedron goes to a tetrahedron.

::drills build

::live geo-moves/in-hand

## Five solids, three groups

How many turns of space send a regular solid to itself? Choose an edge and one of its two directions. A turn is known as soon as one knows where this arrow goes, and in the five solids it can go [to each edge, in both directions][^arrow]. (Take a model in your hand and try. For the last two solids this is a longer check with the coordinates.) So there are $2E$ turns, the one by $0°$ included: $12$ for the tetrahedron, $24$ for the cube and the octahedron, $60$ for the last two.

[^arrow]: The turn leaves the middle of the solid alone and carries the two ends of the arrow along. The images of these three points and the rule that nothing is reflected fix the turn.

Every turn that sends the cube to itself also sends the centres of its faces to such centres. And the centres of the faces of the octahedron are the corners of a smaller cube, so the converse holds, too. So the cube and the octahedron have the *same* turns, and the icosahedron and the dodecahedron, too. Five solids, but only three groups.

The sizes of these groups can be found without any solid. Take a finite group of turns of space about a point, with $N$ elements. Each turn, except the one by $0°$, has an axis, and the axis has two ends on a sphere. If some turn of the group sends one end to another, equally many turns leave the two alone.

:::atom grp.reflections.rotations | Finite groups of turns
Let $G$ be a finite group of turns of space about a point, with $N \ge 2$ elements. A *pole* is an end of an axis of a turn in $G$ that is not by $0°$. Sort the poles so that two are in the same class if $G$ sends one to the other. For each class write down how many turns in $G$ leave a pole of this class alone. Then these numbers are one of the following, with $n \ge 2$.

| numbers | $N$ |
|---|---|
| $n,\ n$ | $n$ |
| $2,\ 2,\ n$ | $2n$ |
| $2,\ 3,\ 3$ | $12$ |
| $2,\ 3,\ 4$ | $24$ |
| $2,\ 3,\ 5$ | $60$ |
:::

The first two lines we know from the plane: they are [the turns of a pinwheel and of a regular polygon](/read/dev.geo.motions.centre.impossible-brooch), for $n = 2$ of a rectangle. A mirror of the polygon has become a half turn in space. The other three belong to our solids.

:::pause
Find the numbers $2, 3, 4$ on the cube. Where are the poles, and how many are there in each class?
+++
The middle of an edge belongs to $2$ turns: the one by $0°$ and a half turn. A corner belongs to $3$ and the middle of a face to $4$. So there are $\frac{24}2 = 12$ poles over the edges, $\frac{24}3 = 8$ at the corners and $\frac{24}4 = 6$ over the faces. These are $E$, $V$ and $F$. The turns themselves are sorted [by their axes](/read/dev.grp.actions.orbit-counting.colourings) elsewhere.
:::

Why does the same short list appear again? Count the pairs of a turn that is not by $0°$ and one of its two poles. There are $2(N - 1)$ of them. A class is an orbit. If $n_i$ turns leave each of its poles alone, it has $\frac N{n_i}$ poles, and each is in $n_i - 1$ pairs. Divide by $N$, and you get the sum of all $1 - \frac1{n_i}$. It is less than $2$, and each term is at least $\frac12$. So there are at most three classes. If there are three, then not all $n_i$ are $3$ or more, since each term would be at least $\frac23$. So one of them is $2$, and with $p$ and $q$ for the others

$$2 - \frac2N = \Bigl(1 - \frac12\Bigr) + \Bigl(1 - \frac1p\Bigr) + \Bigl(1 - \frac1q\Bigr) ,$$

and so $\frac1p + \frac1q = \frac12 + \frac2N$. With $N = 2E$ this is, letter for letter, the equation of the edges. *For $p, q \ge 3$ we have solved it already, with cardboard.* And if $p = 2$, every $q$ is possible, with $N = 2q$. This is the orange, and the line $2, 2, n$ of the table.

:::note
*Once more, with mirrors.* A triangle with the angles $90°$, $\frac{180°}p$ and $\frac{180°}q$ [can be drawn on a ball](/atom/geo.tilings.triangle) exactly if $\frac1p + \frac1q > \frac12$. Reflect it in the planes through its sides and the centre, again and again, and [its images cover the ball](/atom/geo.tilings.poincare) without overlap. For $p, q \ge 3$ there are [$24$, $48$ or $120$ of them](/atom/geo.tilings.spherical), two for each turn, since an even number of reflections makes a turn.
:::

::drills turns

::live geo-moves/in-hand show=turns

:::recall guess
This was your guess about the gap and the pentagons. What would you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What is missing at the corners adds up to a number that depends only on the shape as a whole: $720°$ for everything like a ball.
- $\frac1p + \frac1q > \frac12$ has five solutions with whole numbers $p, q \ge 3$. It says that there is a gap, and also that $\frac1E > 0$.
- "There is room for no more" and "these exist" are two theorems. The second needs somebody who builds.
- If one takes the centres of the faces, $p$ and $q$ change places. So five solids have only three groups of turns.
- The same equation stands behind the solids and the groups of turns. Only the numbers that are allowed differ.
:::

## Problems

::problem x.geo.polytopes.football

:::write seven-triangles proof | Seven triangles at a corner
Six triangles with equal sides lie flat, and with seven there is too much at the corner: the gap is $-60°$. On a ball this can happen at some corners, but not at all of them, since the gaps must add up to $720°$. But a closed surface may have holes, like a lifebelt or a pretzel. For a surface in one piece, with an inside and an outside and with $g$ holes, one has [$V - E + F = 2 - 2g$](/atom/comb.graphs.genus). Let such a surface be divided into triangles so that $7$ of them meet at every corner.

1. Show that it has at least two holes, and that $E = 42\,(g - 1)$.
2. How many triangles, edges and corners are there for $g = 3$? Some of these divisions are so regular that a symmetry can send each arrow to each other one. How many symmetries that do not reflect does such a division have?
3. For which $p, q \ge 3$ does a surface with exactly one hole have an even division? Compare with the three floors.
+++ hint
Seven triangles at each corner means $3F = 2E = 7V$.
+++ hint
In the third part $V - E + F = 0$. What happens to $\frac1E$ in our equation?
+++
1. From $3F = 2E = 7V$ we get $V - E + F = E\left(\frac27 - 1 + \frac23\right) = -\frac E{21}$. This is less than $0$, so $2 - 2g < 0$ and $g \ge 2$. And $E = 21\,(2g - 2) = 42\,(g - 1)$.
2. For $g = 3$ there are $E = 84$ edges, $F = 56$ triangles and $V = 24$ corners. An arrow can go to $2E = 168$ arrows, and a symmetry is known as soon as one knows where one arrow goes. So there are $168$. There really is such a surface, and [its group with $168$ elements](/atom/grp.zoo.psl2-f7) is famous.
3. As before $V = \frac{2E}q$ and $F = \frac{2E}p$, so $V - E + F = 0$ gives $\frac1p + \frac1q = \frac12$. The only solutions are $(3, 6)$, $(4, 4)$ and $(6, 3)$, the three floors. And from each floor one gets a division of a ring: cut out a large parallelogram whose opposite sides fit together when the pattern is shifted, and glue them.
:::
