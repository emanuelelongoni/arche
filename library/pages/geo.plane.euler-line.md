---
id: geo.plane.euler-line
status: draft
reading:
  - id: dev.geo.triangle.line.three-coins
    says: Three coins through one point, and why three centres lie on one line.
  - id: dev.geo.triangle.formula.one-odd-power
    says: Why the incentre is not on this line in general.
says: |-
  *In a triangle the circumcentre $O$, the centroid $G$ and the common point $H$ of the altitudes lie on one line, and $G$ is one third of the way from $O$ to $H$.*

  *The middles of the sides, the feet of the altitudes and the middles between $H$ and the corners lie on one circle. Its centre is half-way from $O$ to $H$, and its radius is half of the circumradius.*

  (In an equilateral triangle all these centres are one point.)
needs: 'Vectors in the plane and the scalar product. That a triangle has a circle through its corners.'
techniques:
  - name: Choose the origin so that lengths are equal
    says: 'With the circumcentre as origin the three corners have the same length. Then $\langle b + c, b - c\rangle = |b|^2 - |c|^2 = 0$, and right angles come for nothing.'
  - name: Map one figure to a similar one inside it
    says: 'If a map carries the figure to a part of the same figure, each centre goes to a centre of the same kind. So one centre explains another.'
  - name: Look for a symmetric expression
    says: 'What is built from one corner and does not change if the corners are exchanged is built from all three.'
neighbours:
  same:
    items:
      - name: As a map
        says: 'The map $x \mapsto G - \frac12(x - G)$ carries the triangle to that of the middles, and $H$ to $O$ and $O$ to the centre of the nine points.'
  stronger:
    items:
      - atom: geo.shapes.fixed-weights
        name: All points with fixed weights
        says: 'Every point that is made of $O$ and the corners with weights that are the same for all triangles and do not depend on the names lies on this line.'
  weaker:
    items:
      - name: Two equal sides
        says: 'If exactly two sides are equal, the line is the axis, by symmetry. Only the ratio is left to prove.'
  elsewhere:
    items:
      - name: In space
        how: four corners on a sphere
        says: 'The altitudes of a tetrahedron need not meet. But another point takes the place of $H$. It is proved above.'
  confused:
    items:
      - name: The incentre
        says: 'It is on this line only if two sides are equal (or the triangle is equilateral). In the triangle with the sides $13, 14, 15$ it misses the line by about $0.06$.'
        atom: geo.shapes.incentre-line
      - name: One third or two thirds
        says: 'From $O$ the centroid is at one third of the way to $H$. On a median it is at two thirds of the way from the corner.'
  next:
    items:
      - atom: geo.triangles.feuerbach
        name: Four circles touch the one of the nine points
        says: 'The incircle and the three excircles touch it.'
---

## Three middles of one piece of cardboard

:::note
![three-middles]
*One triangle, three answers.* Balance, distance and right angles give three points. They lie on one line.
:::

Cut a triangle out of cardboard and ask three people for its middle.

The first one balances it on a pencil, and marks the *centroid* $G$. The second one wants the place that is equally far from all three corners, for a lamp perhaps, and marks the *circumcentre* $O$. The third one (the triangle has only acute angles) folds the cardboard so that each side comes to lie on itself and the crease passes through the opposite corner. The three creases are the altitudes, and they meet in a third point $H$.

Three good answers, and three different points. Take the corners $(0, 0)$, $(6, 0)$ and $(2, 4)$.

:::pause
Find the three points. The circumcentre has the first coordinate $3$. (Why?) The altitude through $(2, 4)$ is upright.
+++
$G = (\frac83, \frac43)$. For $O = (3, y)$: $9 + y^2 = 1 + (4 - y)^2$ gives $y = 1$, so $O = (3, 1)$, because the points with the same distance from $(0, 0)$ and $(6, 0)$ have the first coordinate $3$. The altitude through $(6, 0)$ is perpendicular to $(2, 4)$, so its points satisfy $2(x_1 - 6) + 4x_2 = 0$. For $x_1 = 2$ this gives $x_2 = 2$, and $H = (2, 2)$.
:::

From $O$ to $H$ the arrow is $(-1, 1)$. From $O$ to $G$ it is $(-\frac13, \frac13)$. *A third of it.* The three people did not know of each other, and yet their points lie on one line, and their distances have the same ratio in every triangle.

Leonhard Euler published this in 1767. That no Greek text that we have mentions it is astonishing, for medians, altitudes and the circle through three points were well known.

::drills line

## The move that it allows

If two of the points are known, so is the third: $H = 3G - 2O$. The centroid is the easy one, an average. So *one hard centre gives the other*. And if $O$ is the origin, both follow from one sum,

$$H = a + b + c .$$

For three points of a circle around $0$ this is all that one has to remember.

:::claim distance | How far the points are apart
Let $a', b', c'$ be the lengths of the sides of a triangle with the circumradius $R$. Then $|OH|^2 = 9R^2 - (a'^2 + b'^2 + c'^2)$. So the squares of the sides add up to at most $9R^2$, with equality exactly for the equilateral triangle.
+++
Let $O = 0$. Then $|a|^2 = |b|^2 = |c|^2 = R^2$. For the side between $a$ and $b$ we have $|a - b|^2 = 2R^2 - 2\langle a, b\rangle$. So the three squares of the sides add up to $6R^2 - 2\big(\langle a, b\rangle + \langle b, c\rangle + \langle c, a\rangle\big)$. And

$$\begin{aligned}
|a + b + c|^2 &= 3R^2 + 2\big(\langle a, b\rangle + \langle b, c\rangle + \langle c, a\rangle\big) \\
&= 3R^2 + 6R^2 - (a'^2 + b'^2 + c'^2) .
\end{aligned}$$

Equality means $a + b + c = 0$. Then $|a + b|^2 = |c|^2$ gives $2\langle a, b\rangle = -R^2$, so $|a - b|^2 = 3R^2$, and the same holds for the other sides.
:::

## Two proofs

**Add, and test.** Let $O$ be the origin. The point $h = a + b + c$ satisfies $h - a = b + c$, and $\langle b + c, b - c\rangle = |b|^2 - |c|^2 = 0$. So $h$ is on the altitude from $a$. The formula does not prefer a corner. So $h$ is on all three.

**Shrink, and look.** The map $\sigma$ that leaves $G$ where it is and multiplies all arrows from $G$ by $-\frac12$ carries each corner to the middle of the opposite side. It keeps directions of lines. So it carries the altitude from $a$ to the line through the middle of $bc$ that is perpendicular to $bc$. These three lines meet in $O$. So the altitudes meet in a point $H$ with $\sigma(H) = O$, and this says that $G$ divides the way from $H$ to $O$ in the ratio $2 : 1$.

| | Add | Shrink |
|---|---|---|
| Where the point comes from | one guesses the sum and tests it | from a point that one knows |
| What is used | $\lvert a\rvert = \lvert b\rvert = \lvert c\rvert$ | parallel lines and right angles |
| Why three altitudes meet | the sum is symmetric | three other lines meet |
| What it gives besides | $\lvert OH\rvert$, and the proof goes on to space | the circle of the nine points |

::proofs add-or-shrink

## Nine points

:::note
![nine-points]
*Nine points on one circle.* Three middles of sides, three feet of altitudes, three middles between $H$ and a corner.
:::

The map $\sigma$ carries the circumcircle to a circle of half the size through the middles of the sides. Its centre is $\sigma(O)$. Now shrink the plane towards $H$ by the factor $\frac12$. The circumcircle goes to a circle of the same half size, through the middles between $H$ and the corners. Its centre is the middle of $H$ and $O$. *And $\sigma(O)$ is the same point.* So it is one circle, with six of the points on it. [The feet of the altitudes](/atom/geo.plane.euler-line.proof-by-homotheties) are on it as well.

::drills nine

## In space

A tetrahedron has a sphere through its corners, with the centre $O$, and a centroid $G$. Its four altitudes need not meet. Is the theorem lost?

:::claim monge | A point for each tetrahedron
Let $a, b, c, d$ be the corners of a tetrahedron, with the circumcentre $0$. For each of the six edges take the plane through its middle that is perpendicular to the opposite edge. All six planes contain the point $m = \frac{a + b + c + d}2$. So the circumcentre $0$, the centroid $\frac{a + b + c + d}4$ and $m$ lie on one line, and the centroid is in the middle.
+++
Take the edge from $a$ to $b$. The opposite edge has the direction $c - d$. We have $m - \frac{a + b}2 = \frac{c + d}2$, and $\langle c + d, c - d\rangle = |c|^2 - |d|^2 = 0$, because all four corners have the same distance from $0$. So $m$ is in the plane. The formula for $m$ treats all corners alike, so the same holds for the other edges. The centroid is $\frac m2$.
:::

The point is named after Gaspard Monge. *In the plane the sum of the corners is on the altitudes. In space half of the sum is on six planes.* The first proof goes over word for word. The second one does, too, if one looks for the right planes.

::drills space

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write through-a-corner proof | Where the line goes through a corner
For which triangles that are not equilateral does the line through $O$ and $H$ contain a corner?
+++ hint
Take $O$ as origin, and let the corner be $a$. Then $a$ and $b + c$ lie on one line through $0$.
+++ hint
What do you know about the angle between $b + c$ and $b - c$?
+++
Let $O = 0$. The line contains $0$ and $a + b + c$, and $a \ne 0$. So it contains $a$ exactly if $b + c$ is a multiple of $a$.

If $b + c = 0$, then $bc$ is a diameter, and the angle at $a$ is right. Then $H = a$.

If $b + c \ne 0$ is a multiple of $a$, then $a$ is perpendicular to $b - c$, because $b + c$ is. So $\langle a, b\rangle = \langle a, c\rangle$, and $|a - b|^2 = 2R^2 - 2\langle a, b\rangle = |a - c|^2$. The two sides at $a$ are equal. Conversely, if they are equal, then $a$ and $b + c$ are both perpendicular to $b - c \ne 0$, so in the plane they lie on one line through $0$.

*So these are exactly the triangles with a right angle and those with two equal sides.*
:::

:::write altitude-mirror proof | Where the line is parallel to a side
For which triangles is the line through $O$ and $H$ parallel to the side $bc$ (or equal to its line)? Suppose that the triangle is not equilateral and has the corners $(-1, 0)$, $(1, 0)$, $(p, q)$ with $q > 0$, where the side $bc$ is on the first axis. Give the answer as an equation for $p$ and $q$ and say which curve it is.
+++ hint
The centroid is on the line. So its height is the height of $O$.
+++
The line through $O$ and $H$ contains $G$, and $O \ne G$, because the triangle is not equilateral. So the line is parallel to the first axis exactly if $O$ and $G$ have the same height. $G$ has the height $\frac q3$. For $O = (0, y)$ we have $1 + y^2 = p^2 + (q - y)^2$, so $y = \frac{p^2 + q^2 - 1}{2q}$. The equation is $\frac q3 = \frac{p^2 + q^2 - 1}{2q}$, that is, $3p^2 + q^2 = 3$.

So the third corner lies on the ellipse $p^2 + \frac{q^2}3 = 1$, except for the point $(0, \sqrt3)$, which gives the equilateral triangle. (The points with $q = 0$ give no triangle.)
:::
