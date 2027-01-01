---
id: dev.geo.conics.ruler.sixth-point
title: When is a sixth point on the conic through five?
status: draft
commission: the reading "when-sixth-point-on-conic" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.ruler.sixth-point/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.five.moved-nail, dev.geo.infinity.duality.off-the-paper]
---

Someone has drawn an ellipse, marked five of its points, and rubbed the ellipse out. You have the five points and a ruler without marks. No compass, no numbers, no measuring.

*Draw a sixth point of the ellipse.*

::live geo-conics/own-ruler

:::write guess line | Write your guess
[Five points fix the conic](/read/dev.geo.conics.five.moved-nail). So take a line through just one of them. If it is no tangent, a sixth point is determined on it. But how could a ruler find it? Which lines can you draw at all?
:::

## An answer without an equation

One could find the equation from the five points, and then calculate. This works. But the answer is a point that one can *draw*, and the equation is thrown away at the end. There should be a way that never leaves the drawing.

With five points one can draw ten lines, and these have new common points. If one goes on, one gets more and more points. Which of them lie on the ellipse? *We need a test for six points that speaks only of lines.*

Take six points $p_1, \dots, p_6$ in some order and go around: $p_1p_2$, $p_2p_3$, and so on, back to $p_1$. This is a hexagon, and it may cross itself. Its sides come in three pairs of opposite ones: the first and the fourth, the second and the fifth, the third and the sixth.

:::pause
On our table take $(4, 0)$, $(0, 3)$, $(0, -3)$, $(-4, 0)$, $(3.2, \, -1.8)$, $(-3.2, \, 1.8)$ in this order. Where do the three pairs of [opposite sides meet][^table]?
+++
The first side is $\frac x4 + \frac y3 = 1$. The fourth side goes from $(-4, 0)$ to $(3.2, \, -1.8)$ and is $y = -\frac14(x + 4)$. They meet in $(8, -3)$. The picture is symmetric about the centre, and the third and the sixth side meet in $(-8, 3)$. The second side is $x = 0$ and the fifth passes through $0$, so they meet in $(0, 0)$.
:::

[^table]: ![table]
  Six points of the table. The opposite sides of the hexagon meet in three points of one line.

The three points $(8, -3)$, $(0, 0)$ and $(-8, 3)$ are on one line. Here the symmetry alone forces this: the half turn about the centre exchanges the first and the last of them, and the second is the centre itself. But it happens without any symmetry, too.

:::atom geo.projective.pascal | Pascal's theorem
Let six different points $p_1, \dots, p_6$ lie on a conic over an infinite field that is not a pair of lines and is smooth in $p_1$. Then the common point of $p_1p_2$ and $p_4p_5$, that of $p_2p_3$ and $p_5p_6$, and that of $p_3p_4$ and $p_6p_1$ lie on one line.
:::

Blaise Pascal printed it in 1640, on a single sheet. He was sixteen. The lines are lines of the projective plane, so two opposite sides may also be parallel.

## Two products of three lines

How does one prove that three points are on one line, if there are six lines and a conic? *Make one curve of degree three out of three sides.* Let $\ell_{12}$ be a linear form that is zero on the line $p_1p_2$, and so on. Put

$$f = \ell_{12}\,\ell_{34}\,\ell_{56}, \qquad g = \ell_{23}\,\ell_{45}\,\ell_{61} .$$

Each of the six points lies on one line of $f$ and on one line of $g$. So $f$ and $g$ are zero at all six points.

:::pause
Where else are $f$ and $g$ both zero?
+++
Where a line of $f$ meets a line of $g$. There are nine such pairs. Six of them are neighbouring sides, and they meet in the $p_i$. The three others are the pairs of opposite sides. So the nine common points are the six points and the three points of the theorem.
:::

So *each* combination $f - \lambda g$ is zero at all nine points. Now we have a free wish again, the number $\lambda$. We spend it so that the curve of degree three breaks into the conic and a line.

:::pause
Go around the conic with a parameter: there are forms $X, Y, Z$ of degree two in $s, t$ that run through [all points of the conic](/read/dev.geo.conics.five.moved-nail). Put them into $f$ and into $g$. Which zeros do the two results have? What follows?
+++
Both are forms in $s, t$ of degree $3 \cdot 2 = 6$. Each line meets the conic in at most two points. So $f$ is zero on the conic exactly at the six points $p_i$, and the same holds for $g$. A form of degree six with six different zeros is known up to a factor. So on the conic $f = \lambda g$ with a number $\lambda \ne 0$.
:::

So $f - \lambda g$ is zero on the whole conic. Then the equation $Q$ of the conic is a factor (this is proved in [the full proof](/atom/geo.projective.pascal)), and

$$f - \lambda g = Q \cdot m$$

with a linear form $m$. It is not zero. Otherwise $f = \lambda g$, and $p_1p_2$ would be one of the lines $p_2p_3$, $p_4p_5$, $p_6p_1$ and contain a third corner. At the three common points of opposite sides the left side is zero. But they are not on the conic, since a side meets the conic only in its two corners. So $m$ is zero there. *The three points are on the line $m = 0$.*

## The other way round

For the riddle we need the converse. Six points are given, and the three common points are on one line. Is there a conic through the six?

:::atom geo.table.pascal-converse | The test for six points
Let no three of the points $p_1, \dots, p_6$ be on one line. If the three common points of the opposite sides are on one line, there is a conic through the six points.
:::

:::pause
Use $f - \lambda g$ once more. This time you do not know a conic, but a line $m$ with three zeros. How do you spend the wish?
+++
On a fourth point $r$ of the line $m$. Choose $\lambda$ such that $f - \lambda g$ is zero at $r$, too. A curve of degree three with four zeros on a line contains the line. So $f - \lambda g = m \cdot Q$ with a form $Q$ of degree two. The six points are zeros of the left side and are not on $m$. So $Q$ is zero at all six.
:::

*It is the same equation, read from the two sides:*

| | known | wish spent on | what is left over |
|---|---|---|---|
| Pascal | the conic $Q$ | a factor $Q$ | the line $m$ |
| converse | the line $m$ | a factor $m$ | the conic $Q$ |

One has to check that the six points are not on $m$, and that the three common points are different. [This follows](/atom/geo.table.pascal-converse.proof) because no three of the $p_i$ are on one line.

## With the ruler

Now the riddle. The points $p_1, \dots, p_5$ are given. Choose a line $g$ through $p_1$ that contains none of the other four points. If it is not the tangent, it meets the conic in one more point $p_6$. We look for this point.

:::pause
The side $p_6p_1$ is the line $g$. Which of the three common points can you draw at once? How do you go on? Say which lines you draw.
+++
1. $X$, the common point of $p_1p_2$ and $p_4p_5$.
2. $Z$, the common point of $p_3p_4$ and $g$.
3. The line $XZ$. It must contain the third point $Y$, and $Y$ is on $p_2p_3$. So $Y$ is the common point of $XZ$ and $p_2p_3$.
4. The side $p_5p_6$ must pass through $Y$. So draw the line $p_5Y$. It meets $g$ in $p_6$.
:::

[These are only a few lines][^ruler], and for each new $g$ one needs only the last ones again. If a common point is at infinity, one has to draw a parallel. With a bare ruler one can also take another order of the points, or, for $Y$ and $Z$, another $g$.

[^ruler]: ![ruler]
  Five points and a line $g$ through $p_1$. First $X$ and $Z$, then $Y$ on $XZ$, and then the sixth point.

*Why is this point on the conic?* By Pascal's theorem the second common point of $g$ with the conic has this property, if $g$ is not the tangent, and the construction leaves only one possibility. If $g$ is the tangent, the construction gives $p_1$ itself (this follows from the first problem below). Then take another $g$.

::drills hexagons

## Points into lines

Take a theorem of the projective plane and [exchange the words "point" and "line"](/read/dev.geo.infinity.duality.off-the-paper). "Two points have one line" becomes "two lines have one point". Take a theorem that speaks only of points, lines and which point is on which line, and that holds in the projective plane over the given field. After the exchange it is again a true theorem. What becomes of the conic?

The points of a conic become lines. *Which lines?* The tangents.

:::pause
The conic $y^2 = xz$ has the points $(s^2 : st : t^2)$, and the tangent there has the coefficients $(t^2 : -2st : s^2)$. Find an equation of degree two for the coefficients $(u : v : w)$ of all tangents.
+++
$v^2 = 4s^2t^2 = 4uw$. So the tangents are the points of the conic $v^2 = 4uw$ in the plane of lines. (One needs $1 + 1 \ne 0$.)
:::

This is so for [every real conic that is no pair of lines and has more than one point][^dual], and the way back works, too: the lines of such a conic of lines are the tangents of exactly one conic of points.

[^dual]: Write the conic as $x^TAx = 0$ with a real symmetric matrix $A$. If $A$ were singular, the real solutions would be only one point, or one or two lines. So $A$ is invertible. (This is always so for a conic with five points, no three on one line.) The tangent at $x$ has the coefficients $u = Ax$, and $u^TA^{-1}u = x^TAx = 0$. Conversely let $u \ne 0$ and $u^TA^{-1}u = 0$. Then $x = A^{-1}u$ is on the conic and has the tangent $u$. So the tangents belong to the matrix $A^{-1}$. If one does this twice, one is back at $A$.

So Pascal's theorem for the conic of the tangents is a theorem about six tangents. A hexagon with six corners on the conic becomes a hexagon with six sides on tangents. The common point of two opposite sides becomes the line through two opposite corners. That three points are on one line becomes: three lines pass through one point.

:::atom geo.conics.brianchon | Brianchon's theorem
Let the six sides of a hexagon lie on the tangents $\ell_1, \dots, \ell_6$ at six different points of a real conic that is no pair of lines. Then the three lines through opposite corners, that is, through $\ell_1 \cap \ell_2$ and $\ell_4 \cap \ell_5$, through $\ell_2 \cap \ell_3$ and $\ell_5 \cap \ell_6$, and through $\ell_3 \cap \ell_4$ and $\ell_6 \cap \ell_1$, pass through one point.
:::

[Charles Julien Brianchon][^brianchon] found it in this way in 1806, more than a hundred and sixty years after Pascal. *Nothing had to be proved again.* The converse is turned round in the same way: if the three diagonals of a hexagon pass through one point, and no three of its sides do, then there is a conic of lines that contains all six sides. By the way back there is a conic that touches them.

[^brianchon]: ![brianchon]
  A hexagon around an ellipse. Its three diagonals pass through one point.

::drills duality

:::write whole-proof proof | The test, from memory
Let $p_1, \dots, p_6$ be points of the projective plane over an infinite field, no three on one line. Let the three common points $X, Y, Z$ of the opposite sides be different and on one line $m$, and let no $p_i$ be on $m$. Show without looking back that a conic passes through the six points.
+++ hint
Which two products of three linear forms are zero at all six points, and at $X$, $Y$, $Z$?
+++ hint
Give a combination of the two products a fourth zero on $m$.
+++
Let $f = \ell_{12}\ell_{34}\ell_{56}$ and $g = \ell_{23}\ell_{45}\ell_{61}$. Both are zero at all $p_i$ and at $X$, $Y$, $Z$. Let $r$ be a fourth point of $m$. No side is the line $m$, because $m$ contains no $p_i$. So each side meets $m$ only in one point, and this is $X$, $Y$ or $Z$. So $f(r) \ne 0$ and $g(r) \ne 0$.

Put $h = f - \lambda g$ with $\lambda = \frac{f(r)}{g(r)}$. Then $h$ has degree three and four zeros on the line $m$. So the linear form of $m$, which we also call $m$, divides $h$, and $h = m\,Q$ with a form $Q$ of degree two.

$h$ is not zero as a polynomial. Otherwise $f = \lambda g$, and the line $p_1p_2$ would be one of the lines $p_2p_3$, $p_4p_5$, $p_6p_1$, and would contain a third one of the points. So $Q \ne 0$.

At $p_i$ we have $h = 0$ and $m \ne 0$, so $Q(p_i) = 0$.
:::

:::recall guess
The ruler draws hexagons: the three points in which opposite sides meet must be on one line. So five points and a line through just one of them give the sixth, if the line is no tangent. This was your guess about the ruler:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Six points are on a conic if the opposite sides of the hexagon meet on a line. So a ruler can test it and can find new points.
- If no three corners of a hexagon are on one line, the two products of alternate sides have nine common zeros, the six corners and the three common points of opposite sides. If the six corners are on a smooth conic, this conic can be made a factor of a combination. If the three other points are on one line that contains no corner, this line can.
- A theorem and its converse can be the same equation, read from two sides.
- If one exchanges points and lines, the points of a conic become the tangents of a conic. (The conic is real, no pair of lines, and has more than one point.) So a theorem on points of such a conic that speaks only of points, lines and which is on which gives one on tangents for nothing.
:::

## Problems

:::write tangent-with-ruler proof | A tangent with the ruler
Five points $p_1, \dots, p_5$ of a real conic are given, no three on one line. Let $\tau$ be the tangent at $p_1$. (It meets the conic only in $p_1$, and if one goes around the conic with a parameter, the form $\tau$ has a double zero there.)

(a) Let $X$ be the common point of $p_1p_2$ and $p_4p_5$, $Y$ that of $p_2p_3$ and $p_5p_1$, and $Z$ that of $p_3p_4$ and $\tau$. Show that $X$, $Y$, $Z$ are on one line.

(b) Construct $\tau$ with a ruler.
+++ hint
In Pascal's theorem let $p_6$ move to $p_1$. Which side becomes the tangent? Then do not take a limit, but go through the proof again.
+++
(a) Let $f = \ell_{12}\,\ell_{34}\,\ell_{51}$ and $g = \ell_{23}\,\ell_{45}\,\tau$. Put the parameters of the conic into both. One gets two forms of degree six in $s, t$. The first one has simple zeros at $p_2, p_3, p_4, p_5$ and a double zero at $p_1$, where two of the lines meet. The second one has simple zeros at $p_2, \dots, p_5$ and also a double zero at $p_1$, from the tangent. These are six zeros each. So the two forms are proportional, with a factor $\lambda \ne 0$. So $f - \lambda g$ is zero on the conic, and $f - \lambda g = Q\,m$ with a linear form $m$.

It is not zero as a polynomial, because $p_1p_2$ is none of the lines $p_2p_3$, $p_4p_5$, $\tau$. So $m \ne 0$. At $X$ the forms $\ell_{12}$ and $\ell_{45}$ are zero, at $Y$ the forms $\ell_{51}$ and $\ell_{23}$, and at $Z$ the forms $\ell_{34}$ and $\tau$. So $f - \lambda g$ is zero at all three. None of them is on the conic: $X$ would have to be one of $p_1, p_2$ and one of $p_4, p_5$, the point $Y$ one of $p_2, p_3$ and one of $p_5, p_1$, and $Z$ one of $p_3, p_4$ and also $p_1$. So $m$ is zero at $X$, $Y$ and $Z$.

(b) Draw $X$ and $Y$, then the line $XY$. (It is $X \ne Y$: a common point of $p_1p_2$ and $p_5p_1$ is $p_1$, and $p_1$ is not on $p_4p_5$.) It meets $p_3p_4$ in $Z$. The line $p_1Z$ is the tangent. (The line $XY$ is not the line $p_3p_4$. Otherwise $X$ would be a common point of $p_3p_4$ and $p_4p_5$, so $X = p_4$, but $X$ is on $p_1p_2$.)

*What if a common point is at infinity?* The lines $p_4p_5$ and $p_4p_3$ are not both parallel to $p_1p_2$. So one can exchange the names of $p_3$ and $p_5$, if necessary, and then $X$ is a point of the paper. If $Y$ is at infinity, $XY$ is the line through $X$ in the direction of the two parallels $p_2p_3$ and $p_5p_1$. If $Z$ is at infinity, $\tau$ is the line through $p_1$ in the direction of the two parallels $XY$ and $p_3p_4$. In both cases two parallels and a point are given, and the ruler finds the line [as for a common point off the paper](/read/dev.geo.infinity.duality.off-the-paper).

*One draws a tangent of a curve that nobody has drawn.*
:::

:::write three-parallels proof | Three parallels in a triangle
Through a point $P$ inside a triangle $ABC$ draw the parallels to the three sides. Each of them meets the two other sides, so one gets six points on the sides of the triangle.

(a) Show that the six points lie on one conic.

(b) Which conic is it, if the triangle has equal sides and $P$ is its centre?
+++ hint
Visit the sides $AB$, $BC$, $CA$ one after the other. Take the two points on $AB$ in the direction from $B$ to $A$, those on $BC$ from $C$ to $B$, and those on $CA$ from $A$ to $C$. Which sides of this hexagon are opposite?
+++
(a) Let the parallel to $BC$ meet $AB$ in $D$ and $AC$ in $E$, the parallel to $CA$ meet $BC$ in $F$ and $AB$ in $G$, and the parallel to $AB$ meet $CA$ in $H$ and $BC$ in $I$. As $P$ is inside, there are two different points on the open side $AB$, namely $D$ and $G$, two on $BC$, namely $F$ and $I$, and two on $CA$, namely $E$ and $H$.

Take the hexagon $D, G, F, I, H, E$. Its sides are $DG$ on $AB$, $GF$ parallel to $CA$, $FI$ on $BC$, $IH$ parallel to $AB$, $HE$ on $CA$, and $ED$ parallel to $BC$. *So opposite sides are parallel:* $DG$ and $IH$, $GF$ and $HE$, $FI$ and $ED$. Their common points are on the line at infinity.

No three of the six points are on one line. A side of the triangle contains only two of them, and any other line meets the boundary of a triangle in at most two points. So the test applies, and the six points are on a conic.

(b) The picture is carried to itself by the turns by $120^\circ$ about $P$ and by three reflections. The distance of $P$ from the two points on each side is the same, by the reflection that exchanges them, and the turns carry the sides to each other. So the six points are on a circle around $P$. There is only one conic through them, so this is it.
:::
