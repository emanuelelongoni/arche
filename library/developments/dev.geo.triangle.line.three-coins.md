---
id: dev.geo.triangle.line.three-coins
title: Why do three centres lie on one line?
status: draft
commission: the reading "three-coins" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.line.three-coins/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.grp.actions.torsor.points-without-origin, dev.geo.motions.right-angle.squared-paper]
---

Mark a point on a sheet of paper. Take a coin, lay it down so that its edge passes through the point, and draw around it. Do this three times, with the same coin, but in three different places, and so that no two of the circles only touch at the point.

The circles meet in three other points. Now lay the coin on these three.

*It fits exactly.*

::live geo-triangle/own-coins

:::write guess line | Write your guess
Why should a circle through the three new points have the same size as the coin?
:::

## Four rhombi

Let the marked point be $0$, let $R$ be the radius of the coin, and let $x$, $y$, $z$ be the three different places where its centre was. That the edge passes through $0$ says $|x| = |y| = |z| = R$.

:::pause
The circles around $x$ and $y$ meet in $0$. Where else? Think of a figure with four equal sides.
+++
In $x + y$. This point has the distance $|y| = R$ from $x$ and the distance $|x| = R$ from $y$. So $0$, $x$, $x + y$, $y$ are the corners of [a rhombus][^rhombi]. Two different circles have at most two common points, so there is no other one.
:::

[^rhombi]: ![rhombi]
  Three rhombi with one common corner. A fourth copy of the coin has its centre at $x + y + z$.

So the three new points are $x + y$, $y + z$ and $z + x$. We look for a point that has the distance $R$ from all of them.

:::pause
Find it.
+++
Take $s = x + y + z$. Then $s - (x + y) = z$ has the length $R$, and the same holds for the two others.
:::

*The riddle is a sum with three terms, of which each new point lacks one.* The Romanian mathematician Gheorghe Țițeica is said to have found it in 1908 while he played with a coin.

## What is the marked point?

Look at the triangle of the three new points $x + y$, $y + z$, $z + x$ (they are different, and three different points of a circle are never on one line). Nothing has been said about the marked point $0$ in it. It looks as if it had a special place.

:::pause
Take the arrow from the corner $x + y$ to $0$ and the opposite side, from $z + x$ to $y + z$. Compute their scalar product.
+++
The first arrow is $-(x + y)$ and the second is $y - x$. The product is $-\langle x + y, y - x\rangle = |x|^2 - |y|^2 = 0$.
:::

So the line from each corner through $0$ is perpendicular to the opposite side. ($0$ is not itself a corner, because no two of the centres are opposite to each other.) *The marked point lies on all three altitudes.*

:::atom geo.shapes.three-coins | Three equal circles through one point
Let $x, y, z$ be three different points with $|x| = |y| = |z| = R > 0$, no two of them opposite to each other. The circles of radius $R$ around them meet, besides $0$, in the points $x + y$, $y + z$, $z + x$. These lie on the circle of radius $R$ around $x + y + z$, and $0$ is the common point of the altitudes of their triangle.
:::

## Now begin with a triangle

Usually one is given the triangle and not the coins. Let $a$, $b$, $c$ be its corners. They lie on one circle, the *circumcircle*, because the perpendiculars in the middle of two sides meet in a point that is equally far from all three. Call this point the *circumcentre*, and put the origin there. So $|a| = |b| = |c| = R$.

One would like to add the three corners. But [points cannot be added](/read/dev.grp.actions.torsor.points-without-origin). The sum $a + b + c$ depends on where the origin is. A combination of points is the same point for everybody exactly if its weights add up to $1$.

:::pause
Choose any origin, and let $O$ be the circumcentre. Write the point that we call $a + b + c$, if $O$ is the origin, as a combination of $A, B, C, O$. What is the sum of the weights?
+++
The arrow from $O$ is $(A - O) + (B - O) + (C - O)$. So the point is $O + (A - O) + (B - O) + (C - O) = A + B + C - 2O$, with the weights $1 + 1 + 1 - 2 = 1$. *It is a point for everybody,* but the circumcentre takes part in it.
:::

Let $h = a + b + c$. By the same calculation as before $h - a = b + c$ is perpendicular to $b - c$, because $|b|^2 = |c|^2$. So $h$ is on the altitude from $a$, and in the same way on the others. *The three altitudes of each triangle meet in one point,* and we even have a formula for it. It is called the **orthocentre**.

A second point has been known for longer. The lines from the corners to the middles of the opposite sides, the medians, meet in the centroid $g = \frac{a + b + c}3$.

$$\begin{gathered}
\text{circumcentre } 0, \\[2pt]
\text{centroid } \frac{a + b + c}3, \\[2pt]
\text{orthocentre } a + b + c .
\end{gathered}$$

*Three points on one line, and the last two are twice as far apart as the first two.* If the triangle is not equilateral, the points are different. For $h = 0$ would give $|a + b|^2 = |c|^2 = R^2$, so $\langle a, b\rangle = -\frac{R^2}2$ and $|a - b|^2 = 3R^2$, and the same for the two other sides. Leonhard Euler published this in 1767, with long calculations with the sides. They are long because he did not choose the origin in this way.

::drills add-corners

## Half the triangle, turned over

There is a reason behind the formula. The middles of the sides form a triangle, too. It is half as large as the first one and turned by half a full turn. The map

$$\sigma(x) = \frac{3g - x}2$$

does this: it leaves $g$ in its place, multiplies all distances by $\frac12$, and turns every arrow around. As $3g - a = b + c$, it carries each corner to the middle of the opposite side.

:::pause
The map $\sigma$ carries lines to parallel lines and keeps right angles. What becomes of the altitude from $a$? What follows for the common point of the altitudes?
+++
It becomes a line through $\sigma(a)$, the middle of the side $bc$, perpendicular to this side. This is the perpendicular in the middle, and it passes through the circumcentre $0$. So $\sigma$ carries all three altitudes to lines through $0$. So the altitudes themselves pass through the one point that $\sigma$ carries to $0$, and this is $3g$.
:::

*The altitudes meet because the perpendiculars in the middles meet.* And the ratio $1 : 2$ on the line, for a triangle that is not equilateral, is the factor $\frac12$ of the map.

::proofs altitudes

There is also a test for three lines from the corners that meet the opposite sides between their ends, [the theorem of Ceva](/read/dev.geo.affine.ceva.masses-and-water). Each line cuts the opposite side into two pieces. Go around the triangle and multiply the three quotients, the first piece by the second. The lines meet if the product is $1$.

:::pause
Test it for the medians, for the bisectors, and for the altitudes of a triangle with acute angles. (The bisector from $A$ cuts the side $a$ [in the ratio $c : b$][^ratio].) Let the sides be $a, b, c$ and the angles $\alpha, \beta, \gamma$.
+++
For the medians all quotients are $1$. For the bisectors they are $\frac cb$, $\frac ac$, $\frac ba$. The altitude from $A$ cuts the side $a$ into $c\cos\beta$ and $b\cos\gamma$. So for the altitudes the product is

$$\frac{c\cos\beta}{b\cos\gamma} \cdot \frac{a\cos\gamma}{c\cos\alpha} \cdot \frac{b\cos\alpha}{a\cos\beta} = 1 .$$
:::

[^ratio]: Let it end in $D$. The triangles $ABD$ and $ACD$ have the same height over the line $BC$, so their areas are as $|BD|$ to $|DC|$. They also have the side $AD$ in common and equal angles at $A$, so their areas are as $c$ to $b$.

One test for all three. It says *that* the lines meet. The map $\sigma$ says more: *where* the point lies.

## Nine points

Where does $\sigma$ carry the circumcircle? To a circle with half the radius through the middles of the three sides. Its centre is $\sigma(0) = \frac{3g}2 = \frac h2$.

There is a second map that halves everything, this time from $h$ and without turning: $\tau(x) = \frac{h + x}2$. It carries the corners to the middles between the corners and $h$.

:::pause
Where does $\tau$ carry the circumcircle?
+++
To the circle with the centre $\tau(0) = \frac h2$ and the radius $\frac R2$. *This is the same circle.*
:::

So six points lie on one circle. Three more come for free. Let $f$ be the foot of the altitude from $a$. The middle $m$ of $bc$ and the middle $m'$ of $a$ and $h$ are on the circle, and they are opposite to each other, for $m + m' = \frac{b + c}2 + \frac{a + h}2 = h$, so that $\frac h2$ is their middle.

:::pause
Under which angle does one see the segment $mm'$ from $f$? What follows?
+++
The side $bc$ and the altitude meet in $f$ at a right angle, $m$ is on the side and $m'$ on the altitude. So the angle is right (if $f$ is not one of the two points). [A point that sees a diameter at a right angle](/read/dev.geo.motions.right-angle.squared-paper) is on the circle.
:::

:::atom geo.plane.euler-line | The line and the circle of nine points
Let the origin be the circumcentre of the triangle $a, b, c$, let $R$ be the radius of the circumcircle and $h = a + b + c$.

(a) $\frac h3$ is the centroid and $h$ is the orthocentre.

(b) The circle around $\frac h2$ with the radius $\frac R2$ contains the middles of the three sides, the middles between $h$ and the corners, and the feet of the three altitudes.
:::

[^nine]: ![nine]
  The triangle with the sides $13, 14, 15$. The circumcentre, the centroid, the centre of the small circle and the orthocentre are on one line.

*Nine* is said a little generously, since [some of the points][^nine] can be equal. In a triangle with a right angle at $A$ the orthocentre is $A$. Then the feet from $B$ and from $C$ and the middle between $A$ and the orthocentre are all $A$, and the middles between the orthocentre and $B$ or $C$ are middles of sides. So only $A$, the three middles of the sides and the foot from $A$ are left, at most five points.

::drills nine-points

## Four triangles in one

In the figure of the three coins the three new points have the orthocentre $0$. But the four points $0$, $x + y$, $y + z$, $z + x$ have a surprising property. *Each of them is the orthocentre of the three others.*

:::pause
Why? Let $A, B, C$ be a triangle without a right angle and $H$ its orthocentre. Find two altitudes of the triangle $HBC$.
+++
First, $HBC$ is a triangle. Without a right angle $H$ is not a corner. If $H$ were on the line $BC$, then the line $BH$ would be $BC$, and it is perpendicular to $AC$. So there would be a right angle at $C$.

The line $HC$ is the altitude from $C$ in the first triangle, so it is perpendicular to $AB$. So the altitude from $B$ to the side $HC$ is the line $AB$. In the same way the altitude from $C$ to the side $HB$ is the line $AC$. The two meet in $A$. So $A$ is the orthocentre of $HBC$.
:::

The three new points and the marked point have equal rights, and it is only an accident of the story which one of the four was marked. The four triangles also have circumcircles of the same size, namely that of the coin. And they [share the circle of the nine points][^four], because the same middles and the same feet occur in all four. The six middles are those of all pairs of the four points. The three feet are the common points of $AH$ and $BC$, of $BH$ and $AC$, and of $CH$ and $AB$. The two lines of each pair are perpendicular, and it does not matter which of the four points is called $H$.

[^four]: ![four]
  Four points, six lines, four triangles, one small circle.

:::write whole-proof proof | The altitudes, from memory
The corners $a$, $b$, $c$ of a triangle lie on a circle around $0$. Show without looking back that the three altitudes meet in one point, and say which one it is. Then show that the circumcentre, the centroid and this point are on one line.
+++ hint
Which arrows are perpendicular to $b - c$, if $|b| = |c|$?
+++
We have $\langle b + c, b - c\rangle = |b|^2 - |c|^2 = 0$. Let $h = a + b + c$. Then $h - a = b + c$ is perpendicular to $b - c$, so $h$ is on the altitude from $a$. By exchanging letters $h$ is on the altitudes from $b$ and $c$. Two altitudes have different directions, because two sides have, so they have only one common point, and this is $h$.

The circumcentre is $0$ and the centroid is $\frac13h$. So all three points are multiples of the arrow $h$, and they lie on a line through $0$. (If $h = 0$, they are one point.)
:::

:::recall guess
The new points have the distance $R$ from the point $x + y + z$, since $(x + y + z) - (x + y) = z$. This was your guess about the coins:
:::

These three centres are only a beginning. [What makes a point a centre of the triangle](/read/dev.geo.triangle.centres.seventy-thousand-points), and which rules can find one? And from any point one can [drop perpendiculars to the lines of the three sides](/read/dev.geo.triangle.feet.three-sticks) and ask whether their feet form a triangle or lie on one line.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Put the origin where the lengths are equal. The sum and the difference of two arrows of the same length have the scalar product $0$. So they are perpendicular, if neither is $0$.
- A sum of points has no meaning by itself. If the circumcentre is the origin, it is $A + B + C - 2O$, an average with a negative weight.
- If a map carries a figure to a known one, the known points tell where the unknown ones are. The altitudes become the perpendiculars in the middles.
- Two different maps that carry a circle to the same circle bring together points that have nothing to do with each other.
:::

## Problems

::problem x.geo.shapes.four-orthocentres

:::write mirror-images proof | The orthocentre in three mirrors
Let the corners $a, b, c$ lie on the circle of radius $R$ around $0$, and let $h = a + b + c$.

(a) Reflect $h$ in the line $bc$. Show that the image is on the circumcircle.

(b) Reflect $h$ in the *middle* of the side $bc$, that is, turn it by half a full turn about this point. Show that the image is on the circumcircle, too. Which point is it?

(c) A triangle has been rubbed out. Only its orthocentre, its circumcircle and one corner are left. Construct it.
+++ hint
For (a): the map $\tau(x) = \frac{h + x}2$ carries the circumcircle to the circle of the nine points.
+++
(a) Let $f$ be the foot of the altitude from $a$. The reflection carries $h$ to $h' = 2f - h$, because $h$ is on the altitude, which is perpendicular to $bc$. So $\tau(h') = f$. The point $f$ is on the circle of the nine points, and $\tau$ carries exactly the points of the circumcircle to this circle. So $h'$ is on the circumcircle.

(b) The half turn carries $h$ to $2 \cdot \frac{b + c}2 - h = b + c - h = -a$. This is the point of the circle opposite to $a$.

(c) Let $a$, $h$ and the circle be given. By (b) the middle of the side $bc$ is the middle $m$ of $h$ and $-a$, and by the altitude the side is perpendicular to $h - a$. If $h \ne a$, draw the perpendicular to the line $ah$ through $m$. It meets the circle in $b$ and $c$. If $h = a$, the angle at $a$ is right, and $b$, $c$ are the ends of *any* diameter that does not contain $a$. Then the triangle is not determined.
:::
