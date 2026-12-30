---
id: geo.plane.napoleon
status: draft
reading:
  - id: dev.geo.triangle.turns.gallows-are-gone
    says: A treasure, two turns, and why the theorem is true for three angles that make a full turn.
  - id: dev.geo.triangle.parts.two-that-run-round
    says: The three centres show one of the two equilateral parts of the triangle.
  - id: dev.geo.triangle.rounds.crooked-quadrilateral
    says: What takes its place for polygons with more corners.
says: |-
  *Put equilateral triangles on the three sides of any triangle, all outside. Their centres are the corners of an equilateral triangle.*

  (The same holds if all three stand inside, but then the three centres may be one point. This happens if the given triangle is equilateral.)
needs: 'Turns of the plane, or complex numbers. For the third proof: the law of cosines.'
techniques:
  - name: Multiply turns
    says: 'Two turns one after the other are a turn by the sum of the angles, or a shift. If a point comes home after a full turn altogether, nothing has moved.'
  - name: Compare coefficients
    says: 'If every step of a construction is linear in the corners, the claim is an identity between linear expressions. It is enough to look at one corner at a time.'
  - name: Compute one side and see that it is symmetric
    says: 'If a formula for one side of a triangle does not change when the letters are exchanged, all sides are equal.'
neighbours:
  same:
    items:
      - name: Tips instead of centres
        says: 'The centre of an equilateral triangle on a side is the tip of an isosceles one with the angle $120^\circ$. So the theorem speaks of three isosceles triangles.'
  stronger:
    items:
      - atom: geo.shapes.three-turns
        name: Three angles that make a full turn
        says: 'Isosceles triangles with the angles $2\alpha, 2\beta, 2\gamma$ at the tips, $\alpha + \beta + \gamma = 180^\circ$, give tips that form a triangle with the angles $\alpha, \beta, \gamma$.'
      - atom: geo.shapes.polygons
        name: More corners
        says: 'After $n - 2$ rounds with different angles a polygon with $n$ corners has become regular, or a point.'
  weaker:
    items:
      - name: Three points on one line
        says: 'The theorem holds for them, too. One can compute everything by hand.'
  elsewhere:
    items:
      - atom: geo.plane.morley
        name: Thirds of the angles
        how: again three turns
        says: 'An equilateral triangle inside every triangle, by the same kind of proof.'
  confused:
    items:
      - name: Squares on the sides
        says: 'Their centres do not form a square, for there are three, and in general no equilateral triangle either. The three centres have another property: the segment between two of them is perpendicular to the one from the third to the opposite corner, and equally long.'
  next:
    items:
      - atom: geo.plane.fermat
        name: The shortest network
        says: 'The lines from the outer tips to the opposite corners meet in one point, the best place for a well if no angle is larger than $120^\circ$.'
---

## A floor of triangles

:::note
![crooked-floor]
*Four kinds of tiles.* A crooked triangle and three equilateral ones, one for each side. The marked centres form a regular pattern.
:::

A tiler has four kinds of tiles: a crooked triangle, and for each of its three sides an equilateral triangle with this side. With them one can cover a floor without gaps, and the pattern repeats itself.

Mark the centre of each equilateral tile. *Now forget the tiles and look only at the marks.* They form a net of equilateral triangles, all equal, as regular as a honeycomb. The crooked tile has left no trace of its shape.

The part of the pattern around one crooked tile is Napoleon's theorem. Whether Napoleon found it is doubtful. It was printed in 1825, after his death, without his name.

::drills centres

## What the outside triangle knows

How large is the triangle of the centres? The answer proves the theorem once more.

:::claim size | The size of the triangle of the centres
Let a triangle have the sides $a, b, c$ and the area $F$. The square of the distance between any two of the three centres is

$$\frac{a^2 + b^2 + c^2}6 + \frac{2F}{\sqrt3}$$

if the equilateral triangles stand outside, and $\frac{a^2 + b^2 + c^2}6 - \frac{2F}{\sqrt3}$ if they stand inside.
+++
Look from the corner $A$, with the angle $\alpha$, at the centres on the sides $b$ and $c$. A centre has the distance $\frac c{\sqrt3}$ from the ends of the side $c$, and it is seen from $A$ in a direction that is turned by $30^\circ$ from this side. So the two arrows from $A$ to the centres have the lengths $\frac b{\sqrt3}$ and $\frac c{\sqrt3}$. The angle between them is $\alpha + 60^\circ$ if the triangles stand outside and $\alpha - 60^\circ$ if they stand inside (perhaps with the other sign). So the square of the distance is

$$\begin{aligned}
&\frac{b^2 + c^2}3 - \frac{2bc}3\cos(\alpha \pm 60^\circ) \\
&\quad= \frac{b^2 + c^2}3 - \frac{2bc}3\Bigl(\frac12\cos\alpha \mp \frac{\sqrt3}2\sin\alpha\Bigr) .
\end{aligned}$$

This holds also if the angle is $180^\circ$ or more, for it is the rule $|u - v|^2 = |u|^2 + |v|^2 - 2|u||v|\cos$. Now $2bc\cos\alpha = b^2 + c^2 - a^2$ and $bc\sin\alpha = 2F$. So we get

$$\frac{b^2 + c^2}3 - \frac{b^2 + c^2 - a^2}6 \pm \frac{2F}{\sqrt3} = \frac{a^2 + b^2 + c^2}6 \pm \frac{2F}{\sqrt3} .$$

This does not change if the letters are exchanged. So all three distances are equal.
:::

The formula says more than the theorem. A square of a distance is not negative. So for the triangles that stand inside

$$a^2 + b^2 + c^2 \ge 4\sqrt3\,F$$

*in every triangle.* This is the inequality of Weitzenböck. Equality holds if the three inner centres are one point. This point has from $A$ the distances $\frac b{\sqrt3}$ and $\frac c{\sqrt3}$, so $b = c$, and in the same way all sides are equal. So equality holds exactly for the equilateral triangles.

And subtract: the squares of the sides of the two triangles of centres differ by $\frac{4F}{\sqrt3}$. An equilateral triangle with the side $l$ has the area $\frac{\sqrt3}4l^2$. So the *areas* of the outer and the inner triangle differ by $\frac{\sqrt3}4 \cdot \frac{4F}{\sqrt3} = F$, exactly the area with which one began.

::drills size

## Three proofs

**With turns.** Turn by $120^\circ$ about the first centre, then about the second, then about the third. A corner of the triangle goes to the next one, then to the third, and home. Together one has turned by $360^\circ$, and one point is back. So nothing has moved. *And three turns by $120^\circ$ that cancel always have centres that form an equilateral triangle* (or one point).

**With numbers.** Write down the centres as complex numbers, for instance $r_c = \frac13\big((1 - \omega^2)a + (1 - \omega)b\big)$, and test the equation of the equilateral triangles, $r_a + \omega r_b + \omega^2r_c = 0$. In it the factors of $a$, of $b$ and of $c$ are zero.

**With the law of cosines.** This is the claim above.

| | Turns | Numbers | Law of cosines |
|---|---|---|---|
| What one must see | that a corner comes home | that everything is linear | that the result is symmetric |
| What it does not say | how large the triangle is | why it is true | why it is true |
| What it gives besides | other angles | any three points, in any order | size, area, an inequality |
| How far it goes | three turns with a full turn together | polygons with more corners | only triangles |

::proofs three-ways-to-napoleon

## Only this angle

Must it be equilateral triangles? Put on the three sides isosceles triangles with another angle at the tip.

:::claim only-angle | No other angle does it for all triangles
Let $0^\circ < \delta < 360^\circ$. For each triangle $z_0, z_1, z_2$ let $w_j$ be the point about which the turn by $\delta$ against the clock carries $z_j$ to $z_{j+1}$. The points $w_0, w_1, w_2$ are the corners of an equilateral triangle, or all equal, for *every* triangle if and only if $\delta = 120^\circ$ or $\delta = 240^\circ$.
+++
Let $q = e^{i\delta} \ne 1$. Then $w_j = \frac{z_{j+1} - qz_j}{1 - q}$. Write the triangle as the sum of its mean $g$ and two equilateral triangles that run in opposite directions: $z_j = g + Q\omega^j + P\omega^{-j}$. Then

$$w_j = g + Q\,\frac{\omega - q}{1 - q}\,\omega^j + P\,\frac{\omega^{-1} - q}{1 - q}\,\omega^{-j} .$$

The points $w_j$ form an equilateral triangle, or are all equal, exactly if one of the two parts is $0$. There are triangles for which neither $P$ nor $Q$ is $0$. For them one of the two fractions must be $0$, so $q = \omega$ or $q = \omega^{-1}$. And if one is $0$, one part is $0$ for every triangle.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write on-a-line proof | Three points on one line
On a line lie the points $A$, $B$, $C$ in this order, with $|AB| = 3$ and $|BC| = 5$. On one side of the line stand equilateral triangles on $AB$ and on $BC$, on the other side one on $AC$. Compute the side of the triangle of the three centres, once from the claim on the size and once with coordinates.
+++ hint
The area is $0$.
+++
*From the claim.* The proof holds with $F = 0$, too: from $A$ one sees both centres under $30^\circ$, on different sides of the line, so the angle is $60^\circ$. The square of the side is $\frac{9 + 25 + 64}6 = \frac{49}3$, and the side is $\frac7{\sqrt3}$.

*With coordinates.* Let $A = 0$, $B = 3$, $C = 8$ on the first axis. An equilateral triangle with the side $l$ has its centre at the height $\frac l{2\sqrt3}$. So the centres are $\left(\frac32, \frac3{2\sqrt3}\right)$, $\left(\frac{11}2, \frac5{2\sqrt3}\right)$ and $\left(4, -\frac8{2\sqrt3}\right)$. The squares of the distances are
$$16 + \frac4{12} = \frac{49}3, \qquad \frac94 + \frac{169}{12} = \frac{49}3, \qquad \frac{25}4 + \frac{121}{12} = \frac{49}3 .$$
:::

:::write back-to-the-triangle proof | Back to the triangle
Somebody has rubbed out the triangle. Only the three centres $R_1, R_2, R_3$ of the outer equilateral triangles are left, the corners of an equilateral triangle.

(a) Show that the triangle cannot be found again.

(b) Suppose that the corner $A$ is left, too, and that one knows which are the centres $R_c$ and $R_b$ on the sides $AB$ and $CA$. The corners $A, B, C$ run against the clock. Construct $B$ and $C$.
+++ hint
Which moves carry the corners to one another?
+++
(a) By the claim on the size, all triangles with the same value of $\frac{a^2 + b^2 + c^2}6 + \frac{2F}{\sqrt3}$ have equal triangles of centres. The equilateral triangle with the side $l$ gives $\frac{l^2}2 + \frac{l^2}2 = l^2$. The triangle with the sides $1$, $1$ and the angle $90^\circ$ between them gives $\frac46 + \frac1{\sqrt3}$. So with $l^2 = \frac23 + \frac1{\sqrt3}$ two triangles of different shape give triangles of centres of the same size, and one can move one of them so that the centres are the same.

(b) The turn by $120^\circ$ about the centre of an equilateral triangle carries each corner to the next. The triangle on $AB$ stands outside, so its corners $B$, $A$ and the tip run against the clock. So the turn by $120^\circ$ *with* the clock about $R_c$ carries $A$ to $B$. In the triangle on $CA$ the corners $A$, $C$ and the tip run against the clock. So the turn by $120^\circ$ *against* the clock about $R_b$ carries $A$ to $C$.
:::
