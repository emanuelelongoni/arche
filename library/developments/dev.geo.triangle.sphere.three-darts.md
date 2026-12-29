---
id: dev.geo.triangle.sphere.three-darts
title: How many shapes of triangles are there?
status: draft
commission: the reading "how-many-shapes" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.sphere.three-darts/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.parts.two-that-run-round, dev.geo.motions.right-angle.squared-paper]
---

Throw three darts at a wall. You always aim at the same point, and your hand scatters equally in all directions. The three holes are the corners of a triangle.

*How often does it have an obtuse angle?*

:::write guess line | Write your guess
Write a number, and one reason for it.
:::

In exactly three quarters of all cases, a quarter for each corner. That is a strangely round number for a question with so much chance in it. *A quarter of what?*

## First say how you throw

"A random triangle" has no meaning until one says how it is chosen. One might like to choose each corner anywhere in the plane, so that all places are equally likely. This is impossible: the plane consists of infinitely many equal squares. If each had the same chance, and this were not $0$, the chances would add up to more than $1$. If it were $0$, they would add up to $0$.

So we use the law of a good dart player. The two coordinates of a dart are independent, and each has the [normal law][^normal] with the mean $0$ and the variance $1$. We need only two facts:

- If one turns the coordinates of independent normal numbers by an orthogonal matrix, the new numbers are again independent, with the same law. ([This](/atom/prob.gaussian.maxwell) holds for any number of coordinates.)
- The distance of a dart from the aim is larger than $\sqrt t$ with the probability $e^{-t/2}$.

[^normal]: The density is $\frac1{2\pi}e^{-(x^2 + y^2)/2}$ for a dart with the coordinates $x, y$. It depends only on the distance from the aim. The second fact is the integral of this density over all points outside the circle of radius $\sqrt t$.

:::pause
When is the angle at $a$ obtuse? Compare two lengths: the median from $a$ and half the side $bc$. Think of the circle over $bc$ as a diameter.
+++
The angle at $a$ is right if $a$ is [on this circle](/read/dev.geo.motions.right-angle.squared-paper), obtuse inside and acute outside. So it is obtuse exactly if the median is shorter than half the side: $|2a - b - c| < |b - c|$. With numbers: $|2a - b - c|^2 - |b - c|^2 = 4\langle a - b, a - c\rangle$.
:::

So two arrows decide, $2a - b - c$ and $b - c$. *They are independent.* The rows

$$\tfrac1{\sqrt3}(1, 1, 1), \qquad \tfrac1{\sqrt6}(2, -1, -1), \qquad \tfrac1{\sqrt2}(0, 1, -1)$$

have the length $1$ and are perpendicular to each other. So by the first fact $U = \frac{2a - b - c}{\sqrt6}$ and $V = \frac{b - c}{\sqrt2}$ are like two independent darts. The angle is obtuse if $\sqrt6|U| < \sqrt2|V|$, that is, if $|V|^2 > 3|U|^2$.

:::pause
Compute the probability of $|V|^2 > 3|U|^2$ with the second fact. If $|U|^2 = t$ is known, what is the probability for $V$?
+++
It is $e^{-3t/2}$. The number $|U|^2$ has the density $\frac12e^{-t/2}$, because it is larger than $t$ with the probability $e^{-t/2}$. So we get

$$\int_0^\infty \tfrac12e^{-t/2}\,e^{-3t/2}\,dt = \tfrac12 \cdot \tfrac12 = \tfrac14 .$$
:::

At most one angle of a triangle is obtuse. So the three cases exclude each other, and together they have the probability $\frac34$.

:::atom geo.shapes.obtuse | Three darts
Let $a, b, c$ be three independent points of the plane, each with independent normal coordinates of mean $0$ and variance $1$. With the probability $\frac34$ they form a triangle with an obtuse angle, and with the probability $1$ a triangle without a right angle.
:::

The calculation is finished, and the question is still there. The integral gives a quarter, but it does not show anything that has been cut into four parts.

## All shapes at once

Two triangles have the same *shape* if one goes over into the other when it is moved, turned and enlarged, corner to corner. We give the corners names, and we count a mirror image as another shape. Three points on one line are allowed, too, but not three equal points.

How can one see all shapes at once? [Each triangle is $g$ plus two equilateral ones](/read/dev.geo.triangle.parts.two-that-run-round), with the numbers $Q$ and $P$.

:::pause
What happens to $g$, $Q$ and $P$ if one moves the triangle? And if one turns and enlarges it, that is, multiplies all corners by a number $\lambda \ne 0$? What is left of the triangle, if only the shape counts?
+++
A shift changes only $g$. Multiplication by $\lambda$ multiplies $Q$ and $P$ by $\lambda$. So the shape is the pair $(Q, P)$, not both $0$, up to a common factor. It is known from the quotient $\frac PQ$, or it is "infinity" if $Q = 0$.
:::

*So the shapes of triangles are the complex numbers and one more point.* A plane with one more point can be laid around a sphere. We do it in such a way that the area becomes a height. Put

$$h = \frac{|Q|^2 - |P|^2}{|Q|^2 + |P|^2}, \qquad \zeta = \frac{2Q\bar P}{|Q|^2 + |P|^2} .$$

The common factor cancels in both. And $|\zeta|^2 + h^2 = 1$, since $4|Q|^2|P|^2 + (|Q|^2 - |P|^2)^2 = (|Q|^2 + |P|^2)^2$. So $(\zeta, h)$ is a point of the unit sphere in space, with the height $h$ and the shadow $\zeta$ on the ground.

::live geo-triangle/own-sphere

:::atom geo.shapes.sphere | The sphere of shapes
Two triples of points, neither of them three equal points, have the same shape if and only if they have the same point $(\zeta, h)$. Every point of the sphere occurs. If $x, y, z$ are the squares of the sides opposite to $a, b, c$ and $F$ is the area with its sign, then

$$h = \frac{4\sqrt3\,F}{x + y + z}, \qquad \frac x{x + y + z} = \frac{1 - \operatorname{Re}\zeta}3 .$$
:::

:::pause
Find on the sphere: the equilateral triangles, the three points on one line, the mirror image of a triangle.
+++
Equilateral means $P = 0$ or $Q = 0$, so $h = 1$ or $h = -1$. *These are the poles.* On one line means $F = 0$, so $h = 0$. *This is the equator.* A mirror image keeps the sides and changes the sign of the area. So $\zeta$ stays and $h$ becomes $-h$. (For $\zeta$ one uses the formula for $x$ and the two like it for $y$ and $z$.)
:::

A triangle with $x$, $y$, $z$ in space filled [a round cone](/read/dev.geo.triangle.sides.rods-with-a-hinge). Now we know what the direction around its axis means: it is the direction of $\zeta$.

:::pause
Where are the triangles with two equal sides? Compare $y$ and $z$. They have formulas like that for $x$, only with $\zeta$ turned by a third of a turn, forwards and backwards.
+++
$y = z$ holds exactly if $\zeta$ is real, because turned forwards and backwards by a third of a turn a number has the same real part only if it is real. So these shapes form a circle through both poles, and through the point of the equator where $b = c$. For the two other pairs of sides one gets two more such circles.
:::

These three circles and the equator cut the sphere into *twelve* equal triangles. In each of them the sides have a fixed order of length and the corners a fixed sense of turning, and $6 \cdot 2 = 12$. If one forgets the names and the mirror image, one twelfth of the sphere is enough for all shapes.

::drills places

## A quarter of the sphere

When is the angle at $a$ right or obtuse? If $x \ge y + z$, by the theorem of Pythagoras and the triangles that miss it. This is $\frac x{x + y + z} \ge \frac12$, so $\frac{1 - \operatorname{Re}\zeta}3 \ge \frac12$, that is,

$$\operatorname{Re}\zeta \le -\tfrac12 .$$

:::pause
Which part of the sphere is this? How large is its area? (Archimedes knew: the part of the unit sphere between two parallel planes has the area $2\pi$ times their distance, if both planes meet the sphere.)
+++
It is a round cap, cut off by an upright plane at the distance $\frac12$ from the centre. Its thickness is $\frac12$. So its area is $2\pi \cdot \frac12 = \pi$. The whole sphere has the area $4\pi$. *The cap is a quarter of the sphere.*
:::

There are three such caps, one for each corner, a third of a turn apart. Together they cover three quarters.

:::pause
Can two of the caps overlap? What is the shape in which the caps for $a$ and $b$ meet?
+++
In both $x \ge y + z$ and $y \ge z + x$ would hold. Adding gives $z \le 0$, so $z = 0$ and $a = b$, and then $x = y$. This is one single shape: two corners are equal and the third is somewhere else. *The caps touch in one point of the equator.*
:::

[^caps]: ![caps]
  The sphere of shapes from above. Three caps, one for each corner. What is left over are the triangles with three acute angles.

[This is what has been cut into four parts.][^caps] The acute triangles fill what is left, two regions with three corners each, one around each pole. Together they have the area $\pi$, as much as one cap.

And the darts? The law of the six coordinates does not change under any orthogonal map of the six-dimensional space. For this reason the shape of three darts has no preferred place on the sphere, and each region gets the probability of its area. (We do not prove this step here. The calculation at the beginning does not need it.)

::drills caps

## Other hands, other numbers

Is $\frac34$ a property of triangles? No, of the hand. If one chooses three points of a circle with the uniform law, one gets $\frac34$ again, by a quite different calculation. Then one is inclined to believe that it is always $\frac34$. But suppose the longest side is given, and the third corner is chosen at random among all places that leave it the longest one. Then the answer is about $0.64$. *Both are "random triangles".* The two calculations are among the problems.

:::write whole-proof proof | A quarter, from memory
Three darts $a, b, c$ are given, as above. You may use the two facts on the normal law. Show without looking back that the angle at $a$ is obtuse with the probability $\frac14$.
+++ hint
Compare the median with half the side.
+++ hint
Make two independent darts out of $2a - b - c$ and $b - c$.
+++
We have $|2a - b - c|^2 - |b - c|^2 = 4\langle a - b, a - c\rangle$. So the angle is obtuse exactly if $|2a - b - c| < |b - c|$ (three points on one line have the probability $0$).

The rows $\frac1{\sqrt3}(1, 1, 1)$, $\frac1{\sqrt6}(2, -1, -1)$, $\frac1{\sqrt2}(0, 1, -1)$ form an orthogonal matrix. Apply it to the first coordinates of $a, b, c$ and to the second ones. By the first fact $U = \frac1{\sqrt6}(2a - b - c)$ and $V = \frac1{\sqrt2}(b - c)$ are independent and have the law of one dart. The condition is $6|U|^2 < 2|V|^2$, or $|V|^2 > 3|U|^2$.

By the second fact $|U|^2$ has the density $\frac12e^{-t/2}$, and $|V|^2 > 3t$ has the probability $e^{-3t/2}$. So the probability is $\int_0^\infty\frac12e^{-2t}\,dt = \frac14$.
:::

:::recall guess
It is $\frac34$, for this way of throwing. Was your reason one that speaks of the way of throwing? This was your guess about the darts:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "At random" is only a question if one says how. Another law may give another number.
- An angle over a segment is decided by one comparison of lengths, the median with half the side.
- To see all shapes at once, divide by what does not count. Two complex numbers up to a common factor form a sphere.
- If a probability is a strikingly simple fraction, look for the space in which it is an area.
:::

## Problems

::problem x.geo.shapes.circle-points

::problem x.geo.shapes.longest-side
