---
id: dev.geo.motions.right-angle.squared-paper
title: What does the right angle prove?
status: draft
commission: the reading "what-right-angle-prove" of the inquiry "plane-motions" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.motions.right-angle.squared-paper/checks/
mathematics: dev.geo.motions.right-angle.squared-paper/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take a sheet of squared paper. Mark the crossings $(0, 0)$ and $(30, 0)$, and the crossing $(15, 26)$. This is [a triangle with three equal sides][^almost], as well as one can measure. If one square is half a centimetre wide, the sides differ by less than a tenth of a millimetre.

But they do differ. The first side is $30$ squares long, and the other two are $30.016\ldots$

:::write guess line
Is there a larger sheet on which it works exactly? All three corners must be crossings. Guess in one line.
:::

[^almost]: ![almost]
  Corners at $(0, 0)$, $(30, 0)$ and $(15, 26)$. Every fifth line of the paper is drawn.

## Squares add up

How does one know the length $30.016\ldots$ without measuring? From $(0, 0)$ to $(15, 26)$ one goes $15$ to the right and $26$ up, and between these two ways there is a right angle.

:::atom geo.plane.pythagoras | The theorem of Pythagoras
Let a triangle in the plane have a right angle. Let $a$ and $b$ be the lengths of the sides at the right angle, and $c$ the length of the third side. Then $a^2 + b^2 = c^2$.
:::

So the square of the length is $15^2 + 26^2 = 901$, and not $900$.

With [an inner product](/read/dev.geo.motions.isometry.seven-trees) the proof is one line. Go along one side by the vector $v$, and then along the other by $w$. The third side is $v + w$, and

$$|v + w|^2 = |v|^2 + 2\, v \cdot w + |w|^2 .$$

At a right angle $v \cdot w = 0$. The same line gives the converse: if the squares add up, then $v \cdot w = 0$, and the angle is right.

This is short because somebody has worked before us. That there *is* an inner product which belongs to the lengths of the plane is just what the theorem says about coordinates. Whoever begins with squares and triangles needs another proof. Here are two.

*Four triangles.* Take a square with the side $a + b$, and [put the triangle into each of its corners][^four]. A square with the side $c$ is left over. So $(a + b)^2 = 4 \cdot \frac{ab}{2} + c^2$, and this is $a^2 + b^2 = c^2$.

[^four]: ![four]
  Four equal triangles in a large square. What is left is a square: its four sides all have the length $c$, and at each of its corners the two other angles together are a right angle.

*Two small copies.* This one you can find yourself.

:::write similar proof | A triangle made of two smaller copies
Let the triangle have its right angle at $C$, and let $H$ be the foot of [the height from $C$][^height]. Show that the two parts have the same shape as the whole triangle. Then use areas: a figure enlarged by the factor $\lambda$ has $\lambda^2$ times the area. Conclude that $a^2 + b^2 = c^2$.
+++ hint
Two triangles have the same shape if they have the same angles. Which angles does the triangle $H B C$ have?
+++ hint
The longest sides of the two parts are $a$ and $b$. By which factors are they smaller than the whole?
+++
The triangle $HBC$ has a right angle at $H$, and at $B$ the same angle as the whole triangle. So it has the same shape, and its longest side is $a$. In the same way $HCA$ has the same shape, and its longest side is $b$. The longest side of the whole triangle is $c$.

Let $F$ be the area of the whole. The parts are copies with the factors $\frac ac$ and $\frac bc$. The angles at $A$ and $B$ are smaller than a right angle, so $H$ lies between $A$ and $B$, and the two parts make up the whole. So
$$F = \frac{a^2}{c^2} F + \frac{b^2}{c^2} F .$$
Divide by $F$ and multiply by $c^2$.
:::

[^height]: ![height]
  The height from the right angle cuts the triangle into two parts, $HBC$ (shaded) and $HCA$.

::proofs three-proofs

What does each proof take for granted?

| | The inner product | Four triangles | Two small copies |
|---|---|---|---|
| begins with | three laws for $v \cdot w$ | areas of squares and equal triangles | areas of figures of the same shape |
| needs of the plane | nothing more, it works in every dimension | that the angles of a triangle make two right angles | the same |
| shows besides | the converse | a square with the area $c^2$ that one can see | that any figure will do in place of the squares |

The last entry is worth a thought. Put half discs on the three sides, or three pictures of the same dog, enlarged as the sides demand. The two smaller ones together have the area of the largest, since all three areas have the same ratio to the squares.

The entry on angles is not empty either. On a globe, go from the north pole to the equator, a quarter of the way along the equator, and back to the pole. This triangle has three right angles and three equal sides. There the squares do not add up.

::drills squares

## The triangle that cannot be

Now to the squared paper. Let one corner of the triangle be $0$, and let the other two be $u = (a, b)$ and $v = (c, d)$, all four *whole* numbers. We know $|u|^2 = a^2 + b^2$, $|v|^2 = c^2 + d^2$ and $u \cdot v = ac + bd$. One more number belongs to the two vectors: $ad - bc$. Multiply out, and you find

$$(ac + bd)^2 + (ad - bc)^2 = (a^2 + b^2)(c^2 + d^2) .$$

[Half of $|ad - bc|$ is the area][^area] of the triangle. But we need only the equation.

[^area]: The foot of the height over $u$ is $tu$ with $(v - tu) \cdot u = 0$, so $t = \frac{u \cdot v}{|u|^2}$. By the theorem of Pythagoras the height $h$ satisfies $h^2 = |v|^2 - \frac{(u \cdot v)^2}{|u|^2}$. So $|u|^2h^2 = |u|^2|v|^2 - (u \cdot v)^2 = (ad - bc)^2$.

:::write whole-proof proof | No sheet is large enough
Show that no triangle with three equal sides has its three corners at crossings of squared paper.

You may use that $\sqrt 3$ is not rational.
+++ hint
Let $s$ be the length of the sides. What is $u \cdot v$? Use $2\, u \cdot v = |u|^2 + |v|^2 - |u - v|^2$.
+++ hint
Put this into the equation above. You get $(ad - bc)^2$, expressed by $s^2$. Which of these numbers are whole?
+++
Suppose that there is such a triangle, with sides of the length $s > 0$. Shift it so that one corner is $0$. The other two corners are still crossings $u = (a, b)$ and $v = (c, d)$.

From $|u| = |v| = |u - v| = s$ we get $2\, u \cdot v = s^2$. The equation says
$$(ad - bc)^2 = s^2 \cdot s^2 - \frac{s^4}{4} = \frac34 s^4 .$$
So $2\,|ad - bc| = \sqrt 3\, s^2$. But $s^2 = a^2 + b^2$ is a whole number and not $0$, and $ad - bc$ is a whole number. So $\sqrt 3$ would be rational, and it is not.
:::

:::atom geo.plane.lattice-triangle | No equilateral triangle on squared paper
There is no equilateral triangle in the plane whose three vertices have integer coordinates.
:::

So the answer is no for every sheet, however large. One can come as close as one likes, because there are fractions $\frac pq$ as close to $\sqrt 3$ as one likes. Take the corners $(0, 0)$, $(2q, 0)$ and $(q, p)$. The triangle at the beginning uses $\frac{26}{15} = 1.7333\ldots$, and $\sqrt 3 = 1.7320\ldots$

:::pause
And squares? Give a square whose corners are crossings, and whose sides do not run along the lines of the paper.
+++
Take whole numbers $a$ and $b$, both not $0$, and the points $0$, $(a, b)$, $(a - b, a + b)$ and $(-b, a)$, for example $0$, $(2, 1)$, $(1, 3)$ and $(-1, 2)$. The vectors $(a, b)$ and $(-b, a)$ have the same length, and $a \cdot (-b) + b \cdot a = 0$. *A quarter turn around a crossing sends crossings to crossings.* A sixth of a turn around a crossing sends no other crossing to a crossing. This is what we have just proved.
:::

::drills area

::live geo-moves/almost

## A corner between two nails

Two nails $A$ and $B$ stick in a board. Push the corner of a sheet of paper between them, so that one edge touches $A$ and the other touches $B$. [Now turn the sheet][^nails], always touching both nails. Where does the corner go?

[^nails]: ![nails]
  Three places of the sheet. The nails are $A$ and $B$.

::problem x.geo.motions.right-angle

So the corner of the sheet runs on one half of the circle whose diameter is $AB$. For the other half, push the sheet in from the other side.

The second part contains a square root. If $|AF| = 1$ and $|FB| = 3$, then the height $|PF|$ is $\sqrt 3$. This is the number that stood in our way on the squared paper. No fraction is equal to it, but [one circle and one right angle][^root] produce it exactly.

[^root]: ![root]
  A segment of the length $1 + 3$, the circle that has it as diameter, and the height at the point $F$ where the two pieces meet. Its length is $\sqrt 3$.

::drills circle

::live geo-moves/nails

## Four points

A rectangle has four right angles. Its corners lie on the circle that has a diagonal as diameter, since from each of the other two corners the diagonal is seen at a right angle. For four points on a circle there is an old theorem.

:::atom geo.plane.ptolemy | Ptolemy's inequality
Let $a, b, c, d$ be four different points of the plane. Then

$$|a - c|\,|b - d| \le |a - b|\,|c - d| + |b - c|\,|a - d| .$$

If the points lie on a circle in this order, then the two sides are equal.
:::

Read the points as complex numbers. Then the inequality is one line, because

$$(a - c)(b - d) = (a - b)(c - d) + (b - c)(a - d) ,$$

and the absolute value of a sum is at most the sum of the absolute values. If the points lie on a circle in this order, then the quotient of the two products on the right is a positive number, and so nothing is lost. [The proof](/atom/geo.plane.ptolemy.proof-by-an-identity) first makes the radius $1$, and then writes the four points by their angles on the circle. Each difference is then a sine times a factor of absolute value $2$, and in the quotient these factors cancel. Four positive sines are left.

:::pause
Use the theorem for a rectangle whose sides have the lengths $3$ and $4$, and then for any rectangle. What do you get?
+++
The two diagonals are equally long, and opposite sides are, too. So the square of the diagonal is $3 \cdot 3 + 4 \cdot 4 = 25$. For sides of any lengths it is the sum of their squares. This is the theorem of Pythagoras again, as the special case in which the four points on the circle form a rectangle.
:::

Not everything about four points needs a right angle or a length.

:::atom geo.plane.varignon | The midpoints of a quadrilateral
Let $a, b, c, d$ be points of the plane. The midpoints of $a, b$, of $b, c$, of $c, d$ and of $d, a$ are the corners of a parallelogram, in this order. It may be flat, with all corners on one line.
:::

The midpoint of $b, c$ minus that of $a, b$ is $\frac{c - a}{2}$, and the midpoint of $c, d$ minus that of $d, a$ is the same. This speaks of averages only. So it stays true when the sheet is stretched in one direction and most right angles become crooked.

::drills four

:::recall guess
This was your guess about the larger sheet. What do you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At a right angle the squares of lengths add up, and only there.
- A short proof may stand on work that was done before. Ask what it takes for granted.
- To show that a figure is impossible, compute one number of it in two ways.
- From a point $P$ other than $A$ and $B$ the segment $AB$ is seen at a right angle exactly if $P$ is as far from the midpoint as $A$ and $B$ are.
- Ask of each theorem whether it needs lengths, or only averages.
:::

## Problems

:::write crystals proof | No pentagon in a crystal
In a crystal the atoms repeat in a regular pattern. Take a flat one of the simplest kind, with one atom at each *place*. The places are all points $k\,p + l\,q$ with whole numbers $k$ and $l$, for two fixed vectors $p$ and $q$ of the plane that are not parallel. Squared paper is one example. A *regular polygon* with $n \ge 3$ corners has its corners $P_1, \dots, P_n$ on a circle, at equal steps of $\frac{360°}{n}$. We ask which regular polygons have all their corners at places of the crystal.

1. Let $M$ be the centre of the polygon and $\theta = \frac{360°}{n}$. Put $Q_i = P_{i-1} + P_{i+1} - P_i$, where the numbers go round. Show that $Q_i - M = (2\cos\theta - 1)(P_i - M)$.
2. Show that for $n = 5$ and for $n \ge 7$ the points $Q_i$ are the corners of a smaller regular polygon with $n$ corners, and that they are places of the crystal, too.
3. Conclude that in no such crystal there is a regular polygon of places with $5$, or with $7$ or more, corners.
4. Why does the argument say nothing for $n = 3$, $4$ and $6$? Find a crystal with regular hexagons.
5. Which regular polygons have all their corners at crossings of squared paper?
+++ hint
For the first part, let $M = 0$. The sum of the two neighbours of $P_i$ is a multiple of $P_i$. Which one?
+++ hint
For the third part: how small can the distance between two different places be? The difference of two places is a place, too.
+++
1. Measure all vectors from $M$, so that $M = 0$ in this part. The points $P_{i-1}$ and $P_{i+1}$ arise from $P_i$ by turns by $-\theta$ and $\theta$. The parts at right angles to $P_i$ cancel, and the parts along $P_i$ add up to $2\cos\theta\, P_i$. So $Q_i = (2\cos\theta - 1)P_i$.

2. For $n = 5$ and $n \ge 7$ we have $0 < \theta < 90°$ and $\theta \ne 60°$. So $0 < \cos\theta < 1$, and $2\cos\theta - 1$ lies between $-1$ and $1$ and is not $0$. So the $Q_i$ form a regular polygon with the same centre and a smaller radius. And $P_{i-1} + P_{i+1} - P_i$ is a place of the crystal, because one adds and subtracts whole multiples of $p$ and $q$.

3. If there were one such polygon, there would be a smaller one by the same factor, and a still smaller one, without end. The distances between neighbouring corners would become as small as one likes. But the distances between different places do not become as small as one likes. Let $h$ be the distance of $p$ from the line through $0$ and $q$. It is not $0$, since $p$ and $q$ are not parallel. Then $k\,p + l\,q$ has the distance $|k|\,h$ from this line. So a place other than $0$ has at least the distance $h$ from $0$ if $k \ne 0$, and at least $|q|$ if $k = 0$. And the difference of two places is a place.

4. For $n = 3$ the factor is $-2$, and for $n = 4$ it is $-1$. The new polygon is not smaller. For $n = 6$ the factor is $0$: all $Q_i$ are the centre. The places $k\,p + l\,q$ with $|p| = |q|$ and an angle of $60°$ between them contain the hexagon $p, q, q - p, -p, -q, p - q$.

5. Only squares, for example $(0,0), (1,0), (1,1), (0,1)$. For $n = 5$ and $n \ge 7$ we have the third part. For $n = 3$ we have shown it before. A regular hexagon contains a triangle with three equal sides: take every second corner.

This is a reason why people were surprised in the 1980s. A solid was found whose diffraction picture, the pattern of spots that arises when rays are sent through it, has a tenfold symmetry. If a tenth of a turn around a place kept the crystal, it would carry any other place around a regular polygon with ten corners, and there is none. The atoms of that solid are in good order, but they do not repeat in this way.
:::
