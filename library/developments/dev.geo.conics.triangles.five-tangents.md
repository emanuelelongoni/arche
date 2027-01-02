---
id: dev.geo.conics.triangles.five-tangents
title: If one triangle fits between two ellipses, do others fit?
status: draft
commission: the reading "if-one-triangle-fits" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.triangles.five-tangents/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.ruler.sixth-point]
---

Draw a circle of radius $7$ around our elliptic table, $8$ long and $6$ wide, with the same centre. Begin at the top of the circle. Draw a line that touches the table, until you meet the circle again. From there draw the other line that touches the table, and then once more. You are back at the top.

Now begin somewhere else, wherever you like. After three lines you are back again.

Take a circle of radius $6$ instead. *Now you never come back after three lines, wherever you begin.*

::live geo-conics/own-three

:::write guess line | Write your guess
Is it plausible that either all triangles close or none? What could the triangles at different places have to do with each other? Say how you would try to prove it.
:::

## Correcting does not help

The natural plan is this. One triangle fits. Turn it a little: move the first corner on the outer curve, and draw the two tangents from it. This gives the two other corners. Then look at the third side. It should touch the inner ellipse, and one tries to see that all small errors cancel.

They do cancel. But one does not see why. The three corners depend on each other through six conditions, and the calculation gives long terms with roots.

*Another plan: do not move at all.* Compare two triangles that are far from each other, the one that fits, $ABC$, and the new one, $A'B'C'$. All six corners lie on the outer ellipse. The three sides of $ABC$ and the two sides $A'B'$ and $A'C'$ touch the inner one. The question is only the sixth line, $B'C'$.

:::pause
How many tangents fix a conic? [Exchange points and lines](/read/dev.geo.conics.ruler.sixth-point) in what you know about [five points](/read/dev.geo.conics.five.moved-nail).
+++
Five. Take five different lines, no four through one point. Their coefficients are five points of the plane of lines, no four on one line. So up to a factor just one equation of degree two holds for all five. This equation may belong to a pair of lines. But if a conic is given by an invertible symmetric matrix, its tangents satisfy such an equation, too, and the conic can be found from it. So *at most* one such conic touches all five lines.
:::

*Five lines touch the inner ellipse. If the six sides touch any common conic at all, this conic must be the inner ellipse, and we are done.* So we may forget the inner ellipse and look only at two triangles on one conic.

## Two triangles on one conic

:::atom geo.table.two-triangles | The six sides touch a conic
Let $A, B, C, A', B', C'$ be six different points on a real conic that is no pair of lines. Then there is exactly one conic, no pair of lines, that touches the six sides of the triangles $ABC$ and $A'B'C'$.
:::

There is no hypothesis on the two triangles. Take any six points on a circle. *That their six sides have a common conic is a surprise in itself.*

We know a test for six points on a conic, the converse of Pascal's theorem. For six lines it reads: go around the hexagon that they form, and join opposite corners. If no three of the six lines pass through one point, and the three joining lines do, then the six lines touch a conic. The order of the lines is ours to choose.

:::pause
Take the six sides in the order $AB$, $BC$, $C'A'$, $B'C'$, $A'B'$, $CA$. The corners of this hexagon are the common points of neighbouring lines. Which three lines join opposite corners?
+++
The first corner is $AB \cap BC = B$, and the fourth is $B'C' \cap A'B' = B'$. This gives the line $BB'$.

The second is $U = BC \cap C'A'$, and the fifth is $V = A'B' \cap CA$. This gives $UV$.

The third is $C'A' \cap B'C' = C'$, and the sixth is $CA \cap AB = A$. This gives $AC'$.
:::

So we must show that $BB'$, $AC'$ and $UV$ pass through one point. In other words: if $W$ is the common point of $AC'$ and $BB'$, then [$U$, $V$ and $W$ are on one line][^uvw].

[^uvw]: ![uvw]
  Two triangles on one ellipse. The three points $U$, $V$, $W$ lie on one line. The inner curve touches all six sides.

But this is again a theorem about six points on a conic. *We know it.*

:::pause
In which order do you have to take the points $A, B, C, A', B', C'$ so that Pascal's theorem speaks of $U$, $V$ and $W$?
+++
$B, C, A, C', A', B'$. The sides are $BC$, $CA$, $AC'$, $C'A'$, $A'B'$, $B'B$. Opposite are $BC$ and $C'A'$, which meet in $U$, then $CA$ and $A'B'$, which meet in $V$, and $AC'$ and $B'B$, which meet in $W$.
:::

So Pascal's theorem for the six corners says that $U$, $V$, $W$ are on one line. And the test for the six sides needs just this. *One theorem for points and one for lines, and between them the same three points.*

Two things have to be checked. No three of the six sides pass through one point. For two of any three sides belong to the same triangle, and they meet in one of its corners. The third side already contains two other corners, and no line contains three points of the conic. And the conic of the test is no pair of lines, for otherwise three of the six sides would pass through one point.

## All triangles close

:::atom geo.table.triangles-close | If one triangle fits, all do
Let $S$ and $D$ be ellipses with $D$ inside $S$. Suppose that there is a triangle with its corners on $S$ whose three sides touch $D$. Let $A'$ be any point of $S$, and let $B'$ and $C'$ be the second points of $S$ on the two tangents of $D$ through $A'$. Then $B'C'$ touches $D$, too.
:::

This is the case of triangles in *Poncelet's closure theorem*. Jean-Victor Poncelet found it for polygons with any number of sides as a prisoner of war in Russia, and published it in 1822.

:::pause
Put the proof together. Where do you need that $A'$ is not a corner of the first triangle? And why do the two triangles have no common corner then?
+++
If $A'$ is a corner of the first triangle, both triangles are equal, and nothing is to be shown. Otherwise suppose that $B'$ is a corner, say $A$. Then the line $AA'$ touches $D$. But the two tangents through $A$ are $AB$ and $AC$, and they lead to $B$ and $C$, not to $A'$. So all six points are different.

The six sides touch a conic. Five of them touch $D$. At most two tangents of $D$ pass through one point, so no four of the five do. So the two conics are equal, and the sixth side touches $D$.
:::

*So a single drawing decides.* For the circle of radius $6$ no triangle closes: if one did, all would, also the one that begins at the top.

:::pause
Decide it for the circles of radius $6$ and $7$ by calculation, beginning at the top $(0, R)$. The tangents through this point are $y = \pm mx + R$ with $m^2 = \frac{R^2 - 9}{16}$. Use the symmetry.
+++
The two other corners are mirror images of each other, so the third side is horizontal. It touches the table exactly if its height is $3$ or $-3$. Put $y = mx + R$ into $x^2 + y^2 = R^2$: $x = -\frac{2mR}{1 + m^2}$, and the height is $h = R\,\frac{1 - m^2}{1 + m^2} = R\,\frac{25 - R^2}{7 + R^2}$.

For $R = 7$ this is $7 \cdot \frac{-24}{56} = -3$. So it closes. For $R = 6$ it is $6 \cdot \frac{-11}{43} \approx -1.53$, and this line cuts through the table.
:::

The radius $7$ is $4 + 3$, the sum of the half axes. This is so for every ellipse, as [the next page](/read/dev.geo.conics.chains.another-measure) shows.

::drills triangles

## Two circles

For two circles there is an old formula. Let the outer one have the radius $R$ and the inner one the radius $r$, and let $d$ be the distance of their centres.

:::atom geo.conics.euler-triangle | Euler's condition
Let a circle with the radius $r > 0$ lie inside a circle with the radius $R$, and let $d$ be the distance of the centres. For each point $P$ of the outer circle the two tangents from $P$ to the inner circle lead to two points $B$ and $B'$ of the outer one. The line $BB'$ touches the inner circle if and only if $d^2 = R^2 - 2Rr$.
:::

[The condition does not contain $P$][^ring]. So here the theorem can be read off from a formula. For every triangle the inscribed circle and the circle through the corners satisfy it. And if two circles satisfy it, there is a whole ring of triangles between them.

[^ring]: ![ring]
  Circles with the radii $9$ and $4$ and the distance $3$ of the centres. $81 - 72 = 9$. Three of the triangles between them.

:::pause
What does Euler's formula say about the largest coin that fits into a triangle whose corners lie on a given circle?
+++
First, no coin in the triangle is larger than the inscribed circle. Join the centre of a coin with the radius $t$ to the three corners. This gives three triangles over the sides, each with a height of at least $t$. So the area is at least $\frac{pt}2$, where $p$ is the perimeter. For the inscribed circle the area is exactly $\frac{pr}2$. So $t \le r$.

Now $d^2 \ge 0$ gives $R \ge 2r$. So a coin has at most half the radius of the circle. It has exactly half of it only if it is the inscribed circle and the centres fall together. Then the three sides are chords at the same distance from the centre of the large circle. So they are equally long.
:::

:::write whole-proof proof | All or none, from memory
Let $D$ be an ellipse inside the ellipse $S$, and let $ABC$ be a triangle with corners on $S$ and sides that touch $D$. Let $A'$ be a point of $S$ other than $A$, $B$, $C$, and let $A'B'$, $A'C'$ be chords of $S$ that touch $D$ and are not on one line. You may use two facts. The six sides of two triangles with six different corners on a conic touch one conic. And two conics with five common tangents, no four of them through one point, are equal. (All conics here are no pairs of lines.) Show without looking back that $B'C'$ touches $D$.
+++ hint
First show that the six corners are different.
+++
*Different corners.* $A'$, $B'$, $C'$ are different, since the two chords through $A'$ lie on different lines, and each meets $S$ in one more point. Suppose that $B'$ is one of the points $A, B, C$, say $A$. Then $AA'$ touches $D$. Through $A$ pass only two tangents of $D$, and these are $AB$ and $AC$. So $A'$ is on $AB$ or $AC$. But these lines meet $S$ only in $A$, $B$ and $C$. So $A'$ would be one of them, against the assumption. The same holds for $C'$ and for the other corners.

*The conic.* So the six lines $AB$, $BC$, $CA$, $A'B'$, $A'C'$, $B'C'$ touch a conic $N$. The first five touch $D$ as well. Through a point pass at most two tangents of $D$, so no four of the five lines pass through one point. So $N = D$, and $B'C'$ touches $D$.
:::

:::recall guess
One need not follow the third side. If two triangles have six different corners on a conic that is no pair of lines, their six side lines touch a second one, and five tangents fix such a conic. So the second triangle has no choice. This was your guess about the plan:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare all cases with one, do not move from one to the other. Put both into one picture and look for one object that belongs to both.
- Two conics that are no pairs of lines and have five common tangents are equal. So it is enough to find *some* conic that touches all six sides, if five of them already touch the given one.
- In Pascal's theorem the order of the points is free. Choose it so that it speaks of the points that you need.
- If one case decides all, look at the most symmetric one.
:::

## Problems

:::write sides-then-corners proof | From the sides to the corners
Two triangles $ABC$ and $A'B'C'$ are given, and their six sides are six different tangents of one ellipse. Show that the six corners lie on one conic, if no three of them are on one line.
+++ hint
What becomes of the theorem on two triangles if points and lines change places? A triangle has three corners and three sides.
+++
Exchange points and lines. The six sides are six different points in the plane of lines, and they lie on the conic of the tangents of the ellipse, which is no pair of lines. In the plane of lines the sides $AB$, $BC$, $CA$ are the *corners* of a triangle, and its sides are the points $A$, $B$, $C$, each taken as the line of all lines through it. The same holds for the second triangle.

The theorem on two triangles was proved with Pascal's theorem and the test for six points. Both hold in every projective plane over the real numbers, also in the plane of lines. So there the six sides of the two triangles touch one conic. This means: there is an invertible symmetric matrix $N$ such that $A, B, C, A', B', C'$, as lines of the plane of lines, are tangents of the conic of $N$. Such lines are exactly the solutions of $x^TN^{-1}x = 0$. So the six points $A, \dots, C'$ lie on the conic of $N^{-1}$ in the plane that we began with.

(In the theorem the six corners of the triangles have to be different. In the plane of lines these are the six sides, and they are different by assumption.)

*So two triangles have their corners on one conic exactly if their sides touch one, as long as no three lie together.*
:::

:::write euler-from-the-top proof | Euler's formula from one drawing
A circle $D$ with the radius $r > 0$ lies inside a circle $S$ with the radius $R$, and $d$ is the distance of the centres. By the theorem it is enough to look at one point of $S$. Take the point $P$ of $S$ that is nearest to the centre of $D$ (any point, if $d = 0$). Show with this point that a triangle fits between the circles if and only if $d^2 = R^2 - 2Rr$.
+++ hint
Put the centre of $S$ at $0$ and that of $D$ at $(0, d)$, so $P = (0, R)$. Let $e = R - d$. What is the sine of the angle between the axis and a tangent through $P$?
+++ hint
The third side is horizontal. At which heights does it touch $D$? The equation has a factor that is never zero.
+++
Let $e = R - d$, the distance of $P = (0, R)$ from the centre of $D$. As $D$ is inside $S$, $e > r$. A tangent through $P$ makes an angle $\varphi$ with the axis, and $\sin\varphi = \frac re$. The chord of $S$ on it has the length $2R\cos\varphi$, so its other end has the height
$$R - 2R\cos^2\varphi = -R + \frac{2Rr^2}{e^2} .$$
The two chords are mirror images, so the third side is horizontal at this height. It touches $D$ exactly if the height is $d - r$ or $d + r$.

*First case.* $d - r = -R + \frac{2Rr^2}{e^2}$ with $d = R - e$ means $(2R - e - r)e^2 = 2Rr^2$, that is, $2R(e^2 - r^2) = e^2(e + r)$. Divide by $e + r > 0$: $2R(e - r) = e^2$. Put $e = R - d$ in: $2R^2 - 2Rd - 2Rr = R^2 - 2Rd + d^2$, so $d^2 = R^2 - 2Rr$.

*Second case.* Here $r$ is replaced by $-r$: $2R(e^2 - r^2) = e^2(e - r)$, so $2R(e + r) = e^2$, because $e > r$. But $e \le R < 2R$, so $e^2 < 2Re < 2R(e + r)$. This case never happens.

So the triangle that begins at $P$ closes exactly if $d^2 = R^2 - 2Rr$. If any triangle fits, all do, also this one. So the condition holds exactly if some triangle fits.
:::
