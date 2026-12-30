---
id: geo.projective.pascal
status: draft
reading:
  - id: dev.geo.conics.ruler.sixth-point
    says: A sixth point of an ellipse with a ruler, the converse, and the theorem on tangents.
  - id: dev.geo.conics.triangles.five-tangents
    says: What the theorem says about triangles between two ellipses.
says: |-
  *Take six different points on an ellipse, a parabola or a hyperbola and join them to a hexagon, in any order. The three pairs of opposite sides meet in three points of one line.*

  (Parallel lines meet at infinity. The theorem holds over every infinite field.)
needs: 'The projective plane, in which any two lines meet. For the second proof: a conic can be run through by forms of degree two in two parameters.'
techniques:
  - name: Send a line to infinity
    says: 'A theorem about common points and lines may be proved in a photograph. Choose it so that an important line is at infinity. Then "meet on this line" becomes "are parallel".'
  - name: Two products with the same zeros
    says: 'Sort the lines of the figure into two products of the same degree. If both have the same zeros on the curve, a combination of them is zero on the whole curve, and the curve splits off.'
  - name: Let two points fall together
    says: 'Then their line becomes the tangent. Do not take a limit. Go through the proof again and count the zero twice.'
neighbours:
  same:
    items:
      - name: Tests with parallels
        says: 'If two pairs of opposite sides are parallel, so is the third. This is the case in which the line is at infinity. For a circle it is the claim below.'
  stronger:
    items:
      - atom: geo.table.pascal-converse
        name: The converse
        says: 'If the three points are on one line and no three corners are, the six corners are on a conic.'
  weaker:
    items:
      - atom: geo.plane.pascal
        name: On a parabola
        says: 'On $y = x^2$ one can multiply everything out.'
  elsewhere:
    items:
      - atom: geo.conics.brianchon
        name: Six tangents
        how: points and lines exchanged
        says: 'The three diagonals of a hexagon around a conic pass through one point.'
      - name: Two lines
        how: the conic breaks
        says: 'If the six points lie in turn on two lines, the theorem stays true. It is then the theorem of Pappus, and a claim below.'
  confused:
    items:
      - name: Diagonals through one point
        says: 'This is said of a hexagon *around* a conic. For one with its corners on the conic it is false in general.'
      - name: Neighbouring sides
        says: 'They meet in the corners. The theorem speaks of opposite sides, the first and the fourth, and so on.'
  next:
    items:
      - atom: geo.table.two-triangles
        name: Two triangles in one conic
        says: 'Their six sides touch another conic. Pascal''s theorem is used in one order and its converse in another.'
---

## Three pairs of parallels

:::note
![parallels]
*A hexagon in a circle.* Two pairs of opposite sides were drawn parallel. The third pair is parallel without being asked.
:::

Draw a circle and choose four points $A$, $B$, $C$, $D$ on it. Draw the chords $AB$, $BC$ and $CD$. Now go on with parallels: $DE$ parallel to $AB$, and $EF$ parallel to $BC$. You have used up the freedom. *Look at the last chord, $FA$. It is parallel to $CD$.*

You can try it with other points, also so that the chords cross each other. It is always so. Why?

:::claim circle-parallels | Parallels in a circle
Let $A, B, C, D, E, F$ be different points of a circle. If $AB$ is parallel to $DE$ and $BC$ is parallel to $EF$, then $CD$ is parallel to $FA$.
+++
Give each point of the circle its angle, seen from the centre: $A$ has the angle $a$, and so on. The chord between the points with the angles $a$ and $b$ is perpendicular to the direction $\frac{a + b}2$. So two chords are parallel exactly if the sums of the angles of their ends are equal, up to a multiple of $360^\circ$.

So $a + b = d + e$ and $b + c = e + f$, up to multiples of $360^\circ$. Subtract: $a - c = d - f$. So $f + a = c + d$, and this says that $FA$ is parallel to $CD$.
:::

Now look at the drawing not from above but slanting from the side, or take a photograph of it. The circle becomes an ellipse. Parallel lines are parallel no longer. They meet on the horizon. *So in the photograph the three pairs of opposite sides meet in three points of the horizon, and the horizon is a line.* Nobody who sees only the photograph would think of parallels.

::drills hexagons

## Two proofs

**With a photograph.** Turn this round. Six points on a circle are given, and two pairs of opposite sides meet in $X$ and $Y$. If the line $XY$ does not meet the circle, there is a photograph in which this line is at infinity and the circle is a circle again. (This is a known fact on projective maps, and we use it.) There two pairs of opposite sides are parallel. So the third pair is, too. Back in the first picture the third common point is on the line $XY$.

This proof shows where the theorem comes from. But it needs a real picture, a circle, and a line that does not meet it. If the line meets the conic, one has to go on with complex numbers.

**With two products.** Let $\ell_{12}$ be a linear form that is zero on the line $p_1p_2$, and so on. Take the sides in turn into two products:

$$f = \ell_{12}\,\ell_{34}\,\ell_{56}, \qquad g = \ell_{23}\,\ell_{45}\,\ell_{61} .$$

Run through the conic with forms of degree two in $s, t$. Then $f$ and $g$ become forms of degree six, and both are zero exactly at the six points. So they are proportional on the conic, $f = \lambda g$. So the conic splits off from $f - \lambda g$, and a line $m$ is left. The common points of opposite sides are zeros of $f$ and of $g$ and are not on the conic. So they are on $m$.

This proof works over every infinite field. It does not ask where the line lies.

| | Photograph | Two products |
|---|---|---|
| What it uses | angles in a circle, and a good photograph | how many zeros a form has |
| What it shows | the line is the horizon of a picture with parallels | the line is what is left of a curve of degree three |
| Where it works | in the real plane, if the line misses the conic | over every infinite field |
| What it gives besides | the theorem for two pairs of parallels | the converse, tangents, and two lines in place of the conic |

::proofs horizon-or-cubic

::drills proofs

## If the conic breaks

Two lines together are a curve of degree two, too. The theorem excludes them, and for a reason: if four of the six points are on one line, opposite sides may fall together. But if each line gets three points, in turn, the theorem is true. It is more than a thousand years older than Pascal.

:::claim two-lines | The theorem of Pappus
Let $k$ and $k'$ be two different lines of the projective plane over a field. Let $p_1, p_3, p_5$ be different points of $k$ and $p_2, p_4, p_6$ different points of $k'$, none of them on both lines. Then the common points of $p_1p_2$ and $p_4p_5$, of $p_2p_3$ and $p_5p_6$, and of $p_3p_4$ and $p_6p_1$ lie on one line.
+++
No side is $k$ or $k'$, because each side contains a point of $k$ that is not on $k'$ and one of $k'$ that is not on $k$. So each side meets $k$ and $k'$ only in its two corners.

*Suppose first that $k$ has a fourth point $r$ that is not on $k'$.* Then $f(r) \ne 0$ and $g(r) \ne 0$ for the two products $f$ and $g$ as above, and there is $\lambda \ne 0$ such that $h = f - \lambda g$ is zero at $r$. Now $h$ has degree three and is zero at $p_1, p_3, p_5, r$ on $k$. So the linear form of $k$ divides $h$, $h = k\,q$. (We write $k$ for the form, too.) At $p_2, p_4, p_6$ the form $k$ is not zero, so $q$ is zero. So $q$, of degree two, has three zeros on $k'$, and $q = k'm$. So $f - \lambda g = k\,k'\,m$ with $m$ of degree one or zero.

*$m$ is not zero.* Otherwise $f = \lambda g$, and the line $p_1p_2$ would be one of $p_2p_3$, $p_4p_5$, $p_6p_1$. But each of these meets $k$ in $p_3$, $p_5$ or $p_1$ and $k'$ in $p_2$, $p_4$ or $p_6$, and in no case in both $p_1$ and $p_2$.

A common point of opposite sides is a zero of $f$ and of $g$. It is neither on $k$ nor on $k'$: two opposite sides meet $k$ in different points and $k'$ in different points. So $m$ is zero there.

*If $k$ has no fourth point outside $k'$,* the field has three elements, for a line has one point more than the field, and $k$ consists of $p_1, p_3, p_5$ and the common point with $k'$. (With two elements $k$ would have only two points outside $k'$.) Enlarge the field to one with nine elements. Then the first case applies. Whether three points are on one line is decided by a determinant, and this does not change if the field is enlarged.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write sixty-lines proof | One set of points, many lines
Six points on an ellipse are given.

(a) How many hexagons have these six corners? (Two hexagons are equal if they have the same six sides.)

(b) So the six points give up to so many lines. Show that for the corners of a regular hexagon in a circle at least two of the hexagons give the line at infinity.
+++ hint
(a) In how many orders can one write the points? Which orders give the same hexagon?
+++
(a) There are $6! = 720$ orders. One hexagon can be written with any of its six corners first and in two directions. So each hexagon is counted $12$ times, and there are $60$ hexagons.

(b) Number the corners $0, \dots, 5$ around the circle. The regular hexagon $0, 1, 2, 3, 4, 5$ has parallel opposite sides, so its three common points are at infinity. By the claim on parallels two chords $ij$ and $kl$ are parallel exactly if $i + j$ and $k + l$ have the same remainder modulo $6$, because the angles are multiples of $60^\circ$. Take the order $0, 1, 5, 3, 4, 2$. Its sides are $01, 15, 53, 34, 42, 20$ with the sums $1, 6, 8, 7, 6, 2$, and modulo six $1, 0, 2, 1, 0, 2$. So the first is parallel to the fourth, the second to the fifth and the third to the sixth. This is another hexagon, and it gives the line at infinity, too.
:::

:::write two-tangents-four-points proof | Four points and two tangents
Let $A, B, C, D$ be four different points of an ellipse. Show that the common point of $AB$ and $CD$, that of $BC$ and $DA$, and that of the tangents at $A$ and at $C$ are on one line.
+++ hint
Take the hexagon $A, A, B, C, C, D$. What are its six sides?
+++ hint
Let $\tau_A$ and $\tau_C$ be the tangents. Which two products of three lines do you take? How often are they zero at $A$ and at $C$?
+++
The sides of the "hexagon" $A, A, B, C, C, D$ are $\tau_A$, $AB$, $BC$, $\tau_C$, $CD$, $DA$. Take them in turn:
$$f = \tau_A \cdot \ell_{BC} \cdot \ell_{CD}, \qquad g = \ell_{AB} \cdot \tau_C \cdot \ell_{DA} .$$
Run through the ellipse with forms of degree two in $s, t$. A tangent gives a form with a double zero at its point. So $f$ becomes a form of degree six with a double zero at $A$, simple zeros at $B$ and $D$ and two zeros at $C$. For $g$ one gets the same: two zeros at $A$, a double one at $C$, simple ones at $B$ and $D$. So both are proportional, $f = \lambda g$ on the ellipse with $\lambda \ne 0$. So the equation $Q$ of the ellipse divides $f - \lambda g$, and $f - \lambda g = Q\,m$.

$m$ is not zero, because $\tau_A$ is none of the lines $AB$, $\tau_C$, $DA$. The common points of $\tau_A$ and $\tau_C$, of $AB$ and $CD$, and of $BC$ and $DA$ are zeros of $f$ and of $g$. They are not on the ellipse: two of these lines that belong together have no common point of the ellipse. So $m$ is zero at all three.

*If one exchanges the roles, the tangents at $B$ and $D$ meet on the same line, for the first two points stay the same.*
:::
