---
id: dev.geo.incidence.area.nine-and-four
title: How much area does a lattice polygon have?
status: draft
commission: the reading "how-much-area-lattice-polygon" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.area.nine-and-four/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Mark any five points inside a square. Now cut the square into triangles. As corners you may use the four corners of the square and the five points, and no triangle may contain one of these nine points except as a corner.

[You get twelve triangles.][^two] Try again with other cuts, or with the five points at other places. *Can you get eleven? Or thirteen?*

[^two]: ![two]
  The same nine points, and two ways to cut.

:::write guess line | Write your guess
Will there always be twelve? And if so, what could be the reason?
:::

## Add all angles, twice

The triangles may be long and thin or short and thick. Their number does not seem to care. So look for something that knows the number of the triangles and nothing about their shapes.

*The angles of a triangle have the sum $180^\circ$, whatever its shape.* So add up all angles of all triangles. If there are $t$ triangles, the sum is $180^\circ \cdot t$.

:::pause
Now sort the same angles by the points at which they lie. What is the sum at one of the five inner points? What is it at the four corners? How many triangles are there?
+++
Around an inner point the angles [fill a full turn][^fan], $360^\circ$, however many there are. At each corner of the square they fill $90^\circ$. Together this is

$$\begin{aligned}
5 \cdot 360^\circ + 4 \cdot 90^\circ &= 2160^\circ \\
&= 12 \cdot 180^\circ .
\end{aligned}$$

So there are twelve triangles, always.
:::

[^fan]: ![fan]
  Around an inner point the angles make a full turn.

The square is not important. Let $S$ be any set of $n$ points that do not all lie on one line, and cut their hull into triangles in this way. Some of the points lie at the edge of the hull, say $h$ of them. Not all of these must be corners of the hull. Some may lie in the middle of a side.

:::pause
What is the sum of the angles at an inner point, at a point in the middle of a side, and at all corners of the hull together, if there are $k$ corners? How many triangles are there?
+++
At an inner point it is $360^\circ$, and in the middle of a side $180^\circ$. A convex polygon with $k$ corners can be cut into $k - 2$ triangles from one corner, so its angles have the sum $180^\circ(k - 2)$. Together:

$$\begin{aligned}
&360^\circ(n - h) + 180^\circ(h - k) + 180^\circ(k - 2) \\
&\quad= 180^\circ(2n - h - 2) .
\end{aligned}$$

So there are $2n - h - 2$ triangles. *The number $k$ has dropped out.*
:::

:::atom geo.incidence.triangles | The number of triangles is known before one cuts
Let $S$ be a set of $n$ points of the plane that do not all lie on one line. Let $h$ be the number of points of $S$ that lie on the boundary of the convex hull $\operatorname{conv} S$. A *division* of $S$ is a finite set of triangles whose corners are points of $S$ not on one line, such that no triangle contains a point of $S$ other than its corners, the interiors of the triangles are disjoint, and the union of the triangles is $\operatorname{conv} S$.

(a) $S$ has a division.

(b) Every division of $S$ has exactly $2n - h - 2$ triangles.

(c) The sides of the triangles of a division are exactly $3n - h - 3$ different segments.
:::

For (a) begin with the triangles that arise if one corner of the hull is joined with all the others. If one of them contains a further point of $S$, join this point with the three corners. If the point lies on a side, this gives two triangles, otherwise three. Go on until no triangle contains a further point. This must end, since the new triangles contain fewer points than the old one.

:::pause
Find (c) from (b). Each triangle has three sides. Which sides are counted twice?
+++
A side inside the hull belongs to two triangles, one on each side. A side at the edge belongs to one, and there are $h$ of these, from each point at the edge to the next. If $E$ is the number of all sides, then

$$3(2n - h - 2) = 2E - h , \qquad\text{so}\qquad E = 3n - h - 3 .$$

(That two triangles which touch along a segment have a whole side in common needs that no corner lies inside a side of another triangle. It cannot, since the corners are points of $S$.)
:::

As $h \ge 3$, there are at most $3n - 6$ sides. This is the number that Euler's formula allows for [drawings without crossings](/read/dev.geo.incidence.meet.thousand-and-nine). Here you see where it comes from, at least for drawings of this kind.

::live geo-incidence/own-cuts

::drills divide

## Squared paper

Now let the points be crossings of squared paper. Take a convex polygon whose corners are crossings. We call them *lattice points*, and the polygon a lattice polygon. How large is its area?

One tends to say: each crossing owns a unit square around it, so the area is the number of the crossings in the polygon.

:::pause
Test it with a square of side $3$ that lies along the lines. How many crossings does it contain, with the edge? What went wrong?
+++
It contains $16$ crossings and has the area $9$. The little squares of the crossings at the edge stick out, by half of a little square at a side and by three quarters at a corner.
:::

So give each crossing only the part of its square that lies inside? For tilted sides this becomes messy. But we have learnt how to give each point its share: *by the angle*. A crossing inside gets a full turn, $1$. A crossing in the middle of a side gets $\frac12$. All $k$ corners together get $\frac{k-2}2$.

:::pause
Let $I$ crossings lie inside the polygon and $B$ on the boundary. What is the sum of all shares?
+++
$I + \frac{B - k}2 + \frac{k-2}2 = I + \frac B2 - 1$.
:::

For the square of side $3$ this is $4 + \frac{12}2 - 1 = 9$. For the tilted square on $(0, 0)$ and $(3, 1)$ it is $9 + \frac42 - 1 = 10$, and its area is $3^2 + 1^2 = 10$. It works. *But why should an angle know anything about an area?*

Cut the polygon into triangles with lattice points as corners and no other lattice points in them. In such an *empty* triangle the shares are the angles, $\frac{180^\circ}{360^\circ} = \frac12$ together. So the sum of the shares is half the number of the triangles. What is missing is this:

*Each empty triangle has the area $\frac12$*, even if it is very long and thin.

:::pause
Let $0, u, v$ be the corners of an empty triangle. Add a second copy, turned by a half turn, so that a parallelogram arises. Which lattice points does it contain? Show that every lattice point is $su + tv$ with *integers* $s$ and $t$, which may be negative.
+++
The half turn $z \mapsto u + v - z$ carries lattice points to lattice points. So the second triangle is empty as well, and the parallelogram contains only its four corners.

Let $z$ be a lattice point. Write $z = su + tv$ with real numbers $s$ and $t$, and subtract from each the largest integer that is not greater. The rest $z' = s'u + t'v$ with $0 \le s', t' < 1$ is a lattice point in the parallelogram. So it is a corner, and because $s', t' < 1$ it is $0$. So $s$ and $t$ were integers.
:::

Now a determinant finishes it. Both $(1, 0)$ and $(0, 1)$ are such combinations of $u$ and $v$. So the matrix with the columns $u$ and $v$ has an inverse whose entries are integers. The two determinants are integers with the product $1$. So the determinant is $\pm1$. And its absolute value is the area of the parallelogram: for $u = (a, b)$ the vector $(-b, a)$ is perpendicular to $u$ and has the same length, so the height of $v$ over the side $u$ is $\frac{|(-b, a) \cdot v|}{|u|} = \frac{|\det(u, v)|}{|u|}$. So the parallelogram has the area $1$, and the triangle has half of it.

:::atom geo.incidence.lattice-triangles | Pick's theorem
Let $P$ be a convex polygon in $\mathbb{R}^2$ that does not lie on one line and whose corners are in $\mathbb{Z}^2$. Let $I$ be the number of points of $\mathbb{Z}^2$ in the interior of $P$ and $B$ the number on its boundary.

(a) If the corners of a triangle are points of $\mathbb{Z}^2$, not on one line, and the triangle contains no other point of $\mathbb{Z}^2$, its area is $\frac12$.

(b) $P$ can be divided into triangles as in (a) with disjoint interiors, and every such division has $2I + B - 2$ triangles.

(c) The area of $P$ is $I + \frac B2 - 1$.
:::

[Georg Pick found the formula in 1899.][^pick]

[^pick]: The formula holds for polygons that are not convex, too, as long as the boundary does not touch itself. Such a polygon can be cut into triangles by diagonals that lie inside; this is quoted. And the formula adds up: if a diagonal has $r$ lattice points between its ends, the two parts have together $I - r$ lattice points inside and $B + 2(r + 1)$ on their boundaries, and $(I - r) + \frac{B + 2(r + 1)}2 - 2 = I + \frac B2 - 1$.

::drills pick

## And in space?

A solid with its corners in lattice points: does the number of the lattice points inside and on the boundary give its volume?

:::pause
Take the [tetrahedron with the corners][^reeve] $(0, 0, 0)$, $(1, 0, 0)$, $(0, 1, 0)$ and $(1, 1, h)$, where $h$ is a whole number, $h \ge 1$. What is its volume? Which lattice points does it contain?
+++
The base has the area $\frac12$ and the height is $h$, so the volume is $\frac h6$.

Seen from above, the tetrahedron lies over the unit square with the corners $(0, 0)$, $(1, 0)$, $(0, 1)$ and $(1, 1)$. So a lattice point in it must lie above one of these four. But above each corner of its shadow a tetrahedron like this one has only one point, one of its own corners. So there are only the four corners.
:::

[^reeve]: ![reeve]
  The tetrahedra for $h = 1$ and $h = 4$. Neither contains a lattice point apart from its corners.

*Four lattice points on the boundary, none inside, and the volume is as large as you like.* So no formula with these two numbers can exist.

:::atom geo.lattice-polytopes.false-pick | A formula in space
There is a function $f$ such that every lattice polytope $P \subseteq \mathbb{R}^3$ of dimension $3$ has the volume $f(I, B)$, where $I$ is the number of lattice points in the interior of $P$ and $B$ is the number of lattice points on its boundary.
:::

Which step breaks? Both do. An empty tetrahedron is a sixth of the box built from its edges, but this box can contain further lattice points, so its volume is not always $1$. And the number of the empty tetrahedra is not fixed. The unit cube can be cut into [five or into six][^cube]. *In the plane both things were true, and one hardly noticed that they were two.*

[^cube]: Six: for each order of the three coordinates take the points of the cube whose coordinates have this order, such as $x \ge y \ge z$. This one has the corners $(0, 0, 0)$, $(1, 0, 0)$, $(1, 1, 0)$, $(1, 1, 1)$, and the weights of a point there are $1 - x$, $x - y$, $y - z$ and $z$. Five: take the tetrahedron with the corners $(0, 0, 0)$, $(1, 1, 0)$, $(1, 0, 1)$ and $(0, 1, 1)$. The weights of a point there are $\frac{2 - x - y - z}2$, $\frac{x + y - z}2$, $\frac{x + z - y}2$ and $\frac{y + z - x}2$. The sum of any two of them is one of the numbers $x, y, z, 1 - x, 1 - y, 1 - z$, so in the cube at most one weight is negative. The part of the cube where the first one is at most $0$ is the tetrahedron at the corner $(1, 1, 1)$, with $x + y + z \ge 2$, and the other three weights belong to three other corners in the same way. So these four tetrahedra and the one in the middle fill the cube and do not overlap. And the sum of the four *solid* angles of a tetrahedron is not always the same. If it were always $s$, the two cuts would give $5s$ and $6s$ for the same sum, that of the solid angles at the eight corners of the cube.

:::write whole-proof proof | Pick's theorem, from memory
Let $P$ be a convex polygon with its corners in lattice points, with $I$ lattice points inside and $B$ on the boundary. You may use that $P$ can be cut into empty lattice triangles. Prove without looking back that its area is $I + \frac B2 - 1$.
+++ hint
Count the triangles by adding all their angles.
+++ hint
Two copies of an empty triangle make a parallelogram.
+++
*The number of the triangles.* Let there be $t$ of them. The sum of all their angles is $180^\circ t$. At each lattice point inside the angles have the sum $360^\circ$, at a lattice point on the boundary that is not a corner $180^\circ$, and at the $k$ corners together $180^\circ(k - 2)$. A triangle that contains a lattice point has it as a corner, so nothing is forgotten. So $180^\circ t = 360^\circ I + 180^\circ(B - k) + 180^\circ(k - 2)$, and $t = 2I + B - 2$.

*The area of one triangle.* Shift it such that its corners are $0, u, v$. The half turn $z \mapsto u + v - z$ carries lattice points to lattice points and the triangle to its other half in the parallelogram of $u$ and $v$. So this parallelogram contains no lattice points but its corners. Let $z = su + tv$ be any lattice point. After subtracting from $s$ and $t$ the largest integers that are not greater one has a lattice point $s'u + t'v$ in the parallelogram with $0 \le s', t' < 1$, so it is $0$. So $s$ and $t$ are integers. In particular $(1, 0)$ and $(0, 1)$ are combinations of $u$ and $v$ with integer coefficients. So the matrix with the columns $u, v$ has an inverse whose entries are integers, and its determinant is $\pm 1$. The area of the triangle is $\frac12$.

Together the area is $\frac12(2I + B - 2) = I + \frac B2 - 1$.
:::

:::recall guess
There are always twelve. The number follows from the sum of all angles, and this sum can be found in two ways. This was your guess about the number twelve:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a number does not depend on your choices, look for something that you can add up in two ways. Here it was the angles.
- A formula can hide two facts in one. The number of triangles is a matter of angles, and the area of each is a matter of determinants.
- In an empty triangle the two sides from a corner reach every lattice point, with an integer number of steps along each, forwards or backwards.
- In space neither the volume of an empty tetrahedron nor the number of them in a solid is fixed, and the formula fails.
:::

## Problems

:::write one-triangle proof | One triangle, and a formula
(a) Find the area of the triangle with the corners $(0, 0)$, $(5, 2)$ and $(1, 4)$ by counting lattice points. Check it with a determinant.

(b) Show that no triangle with its corners in lattice points *of the plane* has three equal sides.
+++ hint
For (b): what does the formula say about the area, and what do you know about the area of a triangle with three sides of the length $s$?
+++
(a) On the sides: from $(0, 0)$ to $(5, 2)$ there is no further point, since the greatest common divisor of $5$ and $2$ is $1$. (Let $a$ and $b$ be integers without a common divisor greater than $1$, and let $t(a, b)$ be a lattice point. Then $t$ is a fraction, and its denominator in lowest terms divides $a$ and $b$. So $t$ is an integer.) The same holds for $(1, 4)$, and for the third side with the step $(-4, 2)$ there is one, $(3, 3)$. So $B = 4$. Inside lie, sorted by columns: for $x = 1$ the heights with $\frac25 < y < 4$, which are $1, 2, 3$; for $x = 2$ those with $\frac45 < y < \frac72$, which are $1, 2, 3$; for $x = 3$ those with $\frac65 < y < 3$, which is $2$; for $x = 4$ those with $\frac85 < y < \frac52$, which is $2$. So $I = 8$, and the area is $8 + 2 - 1 = 9$. The determinant is $5 \cdot 4 - 2 \cdot 1 = 18$, and half of it is $9$.

(b) By the formula the area is a rational number. If all three sides have the length $s$, then $s^2$ is a whole number by Pythagoras, and the area is $\frac{\sqrt3}4\,s^2$. As $\sqrt3$ is irrational and $s^2 \ne 0$, this is irrational. So there is no such triangle.
:::

:::write neighbours proof | Neighbouring fractions
Write all fractions from $0$ to $1$ in lowest terms with denominators at most $N$ in order of size, for example for $N = 4$

$$\tfrac01, \ \tfrac14, \ \tfrac13, \ \tfrac12, \ \tfrac23, \ \tfrac34, \ \tfrac11 .$$

Let $\frac ab < \frac cd$ be neighbours in this list. Show that $bc - ad = 1$.
+++ hint
Draw the fraction $\frac ab$ as the lattice point $(b, a)$. What is the slope of the line from $0$ to it?
+++ hint
Which lattice points can lie in the triangle with the corners $0$, $(b, a)$ and $(d, c)$?
+++
Look at the triangle with the corners $0$, $u = (b, a)$ and $v = (d, c)$. We show that it is empty.

Let $(x, y) \ne 0$ be a lattice point in it. Then $1 \le x \le \max(b, d) \le N$, and the slope $\frac yx$ lies between $\frac ab$ and $\frac cd$. In lowest terms the denominator of $\frac yx$ is at most $N$, so this fraction is in the list. As the two are neighbours, $\frac yx$ is equal to one of them, say to $\frac ab$. Then $(x, y)$ is on the ray through $u$. As $\frac ab$ is in lowest terms, the lattice points other than $0$ on this ray are the multiples $u, 2u, \dots$, for the reason given in the problem before, and in the triangle there is only $u$. In the same way one gets only $v$ on the other ray.

So the triangle is empty, and it does not lie on one line, because the slopes are different. By the theorem its area is $\frac12$. It is also half of the determinant $bc - ad$, which is positive because $\frac ab < \frac cd$. So $bc - ad = 1$.
:::
