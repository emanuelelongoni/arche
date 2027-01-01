---
id: dev.geo.triangle.feet.three-sticks
title: What does a point see in the three sides?
status: draft
commission: the reading "what-three-feet-see" of the inquiry "triangle" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.triangle.feet.three-sticks/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.triangle.arcs.ring-and-coin, dev.geo.motions.right-angle.squared-paper]
---

Draw an equilateral triangle and put a point anywhere on the paper, inside or far away. Cut three sticks, as long as the distances of your point from the three corners.

*The three sticks can always be laid together to a triangle.* Only if the point is on the circle through the corners, they cannot. Then the longest stick is exactly as long as the two others together.

:::write guess line | Write your guess
Where is this triangle? Could one draw it into the picture?
:::

Is this not simply the triangle inequality? No. For the corners $A$, $B$, $C$ and the point $P$ it says that $|PC| \le |PA| + |AC|$, with a side of the triangle where we want $|PB|$. Suppose that the sides are $7$ and that $P$ has the distances $3$ and $5$ from $A$ and $B$. The triangle inequality allows $|PC|$ up to $10$. The sticks allow $8$.

## Drop three perpendiculars

From $P$ drop the perpendiculars to the three side lines. Their feet are $D$ on $BC$, $E$ on $CA$ and $F$ on $AB$. The three feet are the corners of a new triangle. It can be flat, and if $P$ is a corner, two of the feet are the same point.

::live geo-triangle/own-feet

To compute them, let the circle through the corners be the unit circle, and let small letters be the [complex numbers](/read/dev.geo.triangle.parts.two-that-run-round) of the points. So $\bar a = \frac1a$, and so on.

:::pause
The map $z \mapsto b + c - bc\bar z$ turns, shifts and reflects. Which points does it leave where they are? What does it do with $p$?
+++
It fixes $b$, because $bc\bar b = c$, and it fixes $c$. A map that keeps distances, reverses the orientation and fixes two points is the mirror in the line through them. So the mirror image of $p$ in the line $BC$ is $b + c - bc\bar p$.
:::

The foot is the middle between a point and its mirror image. So

$$\begin{gathered}
d = \tfrac12(p + b + c - bc\bar p), \\[2pt]
e = \tfrac12(p + c + a - ca\bar p), \\[2pt]
f = \tfrac12(p + a + b - ab\bar p) .
\end{gathered}$$

:::pause
Compute $e - d$, and write it as a product. How long is it?
+++
$e - d = \frac12\bigl(a - b - c\bar p(a - b)\bigr) = \frac12(a - b)(1 - c\bar p)$. And $|1 - c\bar p| = |c||\bar c - \bar p| = |c - p|$. So $|DE| = \frac12|AB| \cdot |PC|$.
:::

*The difference of two feet is a product.* One factor belongs to the triangle, and the other one has the absolute value $|PC|$. For a circle of radius $R$ one divides by $2R$ instead of $2$.

:::atom geo.shapes.feet | The sides of the triangle of the feet
Let $A, B, C$ be the corners of a triangle with the circumradius $R$, and let $D, E, F$ be the feet of the perpendiculars from a point $P$ to $BC$, $CA$, $AB$. Then

$$\begin{gathered}
|EF| = \frac{|BC| \cdot |PA|}{2R}, \\[2pt]
|FD| = \frac{|CA| \cdot |PB|}{2R}, \\[2pt]
|DE| = \frac{|AB| \cdot |PC|}{2R} .
\end{gathered}$$
:::

If the triangle is equilateral, the three factors are the same. *So the feet have distances in the ratio of the sticks.* If they are not on one line, the triangle of the sticks is the triangle of the feet, enlarged. It was in the picture all the time.

In any triangle we have learned the following. For three points $D, E, F$ no distance is larger than the sum of the two others. So for *four* points $A, B, C, P$

$$|AB| \cdot |PC| \le |BC| \cdot |PA| + |CA| \cdot |PB| .$$

This is the [inequality of Ptolemy](/read/dev.geo.motions.right-angle.squared-paper). It is the triangle inequality, seen through three perpendiculars.

::drills feet

## When do the feet fall on one line?

There is equality here exactly if $F$ lies on the segment from $D$ to $E$, its ends included. The names can be exchanged, so there are three such inequalities. In one of them there is equality exactly if the feet are on one line. When is this?

:::pause
Let $P$ be on the circle, so $\bar p = \frac1p$. Then $e - d = \frac{(a - b)(p - c)}{2p}$. Compute the quotient of $e - d$ and its mirror image $\overline{e - d}$, if $p \ne c$.
+++
$\overline{(a - b)} = -\frac{a - b}{ab}$, $\overline{(p - c)} = -\frac{p - c}{pc}$ and $\overline{2p} = \frac2p$. So $\overline{e - d} = \frac{(a - b)(p - c)}{ab \cdot pc} \cdot \frac p2 = \frac{(a - b)(p - c)}{2abc}$, and the quotient is $\frac{abc}p$.
:::

The letters $a$, $b$, $c$ play the same role in $\frac{abc}p$. So the two other differences have the same quotient, and that means the same direction (or one of them is $0$). *If $P$ is on the circle, the feet are on one line.*

And if it is not on the circle? One might fear a long computation. But look at the area of the triangle $DEF$, with its sign, as a function of the point $P$.

:::pause
What kind of function is it in the two coordinates of $P$? Where is it $0$? What is its value at the centre of the circle?
+++
Each coordinate of a foot has the form $\lambda x + \mu y + \nu$ with fixed numbers, where $x$ and $y$ are the coordinates of $P$. So the area is a polynomial of degree at most two. It is $0$ on the whole unit circle. At the centre the feet are the midpoints of the sides, so its value there is $\frac S4$, where $S$ is the area of $ABC$ with its sign.
:::

:::pause
Show: a polynomial $q(x, y)$ of degree at most two that is $0$ on the unit circle is a multiple of $1 - x^2 - y^2$.
+++
Subtract a multiple of $1 - x^2 - y^2$ such that no $y^2$ is left. What remains is $(\alpha x + \beta)y + r(x)$ with $r$ of degree at most two, and it is still $0$ on the circle. For $-1 < x < 1$ it is $0$ for both values $\pm y$. So $(\alpha x + \beta)y = 0$ and $r(x) = 0$. This holds for infinitely many $x$, with $y \ne 0$. So $\alpha = \beta = 0$ and $r = 0$.
:::

So the area is $\frac S4(1 - |p|^2)$. We have computed it without computing it.

:::atom geo.triangles.pedal | The area of the triangle of the feet
Let $O$ be the circumcentre, $R$ the circumradius and $S$ the area of the triangle $ABC$. The triangle $DEF$ has the area
$$\frac{\bigl|R^2 - |OP|^2\bigr|}{4R^2}\,S .$$
Inside the circle it has the orientation of $ABC$, and outside the opposite one. The feet are on one line if and only if $P$ is on the circumcircle.
:::

[^four]: ![four]
  The point in the centre, inside, on the circle and outside. The triangle of the feet becomes flat on the circle and turns over.

[If the point goes out through the circle, the triangle of its feet turns over.][^four] It is flat whenever the point is on the circle. If the point walks straight outwards from the centre, this happens once. The line is called the *Simson line* of the point. So in Ptolemy's inequality one product is equal to the sum of the two others exactly for the points of the circle through $A$, $B$, $C$.

::drills flat

## A side is not shorter than its shadow

Now let $P$ be inside the triangle, with the distances $x$, $y$, $z$ from the lines $BC$, $CA$, $AB$. Let $a, b, c$ be the lengths of the opposite sides from here on.

Let the sun shine at a right angle to the side $AB$. The segment $DE$ throws a shadow on the line $AB$. It is not longer than $DE$ itself.

:::pause
Walk from $E$ to $P$ and from $P$ to $D$. How far do the two shadows go? The angles at $A$ and $B$ are $\alpha$ and $\beta$.
+++
$PD$ is perpendicular to $BC$ and has the length $x$. The arrow from $P$ to $D$ makes with the arrow from $A$ to $B$ the angle $|90^\circ - \beta|$. So its shadow has the length $x\sin\beta$. In the same way the shadow of $EP$ is $y\sin\alpha$, and both go in the direction from $A$ to $B$. Together: $x\sin\beta + y\sin\alpha$.
:::

So $|DE| \ge x\sin\beta + y\sin\alpha$. Multiply by $2R$. On the left we get $c \cdot |PC|$, and on the right [$2R\sin\beta = b$ and $2R\sin\alpha = a$](/read/dev.geo.triangle.arcs.ring-and-coin):

$$c \cdot |PC| \ge b\,x + a\,y .$$

:::pause
Divide by $c$. Write down the two inequalities like it, add all three, and collect what belongs to $x$. What do you know about $t + \frac1t$ for $t > 0$?
+++
$$\begin{aligned}
&|PA| + |PB| + |PC| \\
&\ge x\Bigl(\frac cb + \frac bc\Bigr) + y\Bigl(\frac ca + \frac ac\Bigr) + z\Bigl(\frac ba + \frac ab\Bigr) \\
&\ge 2(x + y + z),
\end{aligned}$$
since $t + \frac1t - 2 = \frac{(t - 1)^2}t \ge 0$.
:::

:::atom geo.triangles.erdos-mordell | The inequality of Erdős and Mordell
Let $P$ be a point inside a triangle or on its boundary. The sum of its distances from the corners is at least twice the sum of its distances from the side lines. Equality holds exactly for the centre of an equilateral triangle.
:::

Our proof gives the inequality for inner points. Both sides are continuous, so it holds on the boundary, too, and so do the three inequalities from which it comes. *When is there equality?*

At the corner $A$ the sum of the distances is $b + c$. The right side is $2h$ with the altitude $h$ from $A$. Both $b$ and $c$ are at least $h$, and they cannot both be equal to it. So there is no equality at a corner. At every other point at least two of $x, y, z$ are positive, say $x$ and $y$. Then equality needs $\frac cb = \frac bc$ and $\frac ca = \frac ac$, so $a = b = c$. And $DE$ must be as long as its shadow, so it is parallel to $AB$. In an equilateral triangle $D$ and $E$ are higher than $P$ by $\frac x2$ and $\frac y2$, if $AB$ lies at the bottom. So $x = y$, and in the same way $y = z$. This is the centre. There each distance from a corner is twice the distance from a side, and equality holds.

Paul Erdős posed this as a problem in 1935, and Louis Mordell proved it. A much more obvious inequality, $a \cdot |PA| \ge b\,y + c\,z$, [compares areas][^areas]. It is true, but if one divides and adds, the fractions do not come in pairs: the factor of $x$ is $\frac ab + \frac ac$, and this can be smaller than $2$. Now reflect $P$ in the bisector at $A$. The mirror image may lie outside the triangle, but it stays in the angle at $A$, and there the comparison holds, too. The distance from $A$ stays, and $y$ and $z$ change places. So the same comparison for the mirror image says $a \cdot |PA| \ge c\,y + b\,z$, and this is ours. *Here $y$ belongs to $c$ and $z$ to $b$, and this small difference makes the pairs.*

[^areas]: Let $X \ne A$ be a point of the angle at $A$, its sides included, with the distances $y$ and $z$ from $CA$ and $AB$. Twice the areas of $CAX$ and $ABX$ are $by$ and $cz$. Both triangles have the side $AX$, and $B$ and $C$ are not on the same side of the line $AX$. So the two altitudes on $AX$ together are the shadow of $BC$ on a line perpendicular to $AX$, and this is at most $a$. Hence $by + cz \le a \cdot |AX|$. For $X = A$ both sides are $0$.

::drills shadow

:::write whole-proof proof | The sticks, from memory
Let $A, B, C$ be the corners of an equilateral triangle and $P$ a point that is not on its circumcircle. Show without looking back that there is a triangle with the sides $|PA|$, $|PB|$, $|PC|$. You may use that the feet of the perpendiculars from $P$ to the side lines are on one line only if $P$ is on the circumcircle.
+++ hint
Take the unit circle as circumcircle and compute the difference of two feet.
+++
Let the circumcircle be the unit circle, with small letters for the complex numbers of the points. The mirror image of $p$ in the line $BC$ is $b + c - bc\bar p$, because $z \mapsto b + c - bc\bar z$ keeps distances, reverses the orientation and fixes $b$ and $c$. So the feet are $d = \frac12(p + b + c - bc\bar p)$ and $e = \frac12(p + c + a - ca\bar p)$.

The difference is $e - d = \frac12(a - b)(1 - c\bar p)$, and $|1 - c\bar p| = |c - p|$. So $|DE| = \frac12|AB| \cdot |PC|$. In the same way $|EF| = \frac12|BC| \cdot |PA|$ and $|FD| = \frac12|CA| \cdot |PB|$. The three sides are equal, with length $s$. So $D, E, F$ have the distances $\frac s2|PA|$, $\frac s2|PB|$, $\frac s2|PC|$.

As $P$ is not on the circumcircle, $D, E, F$ are not on one line. So they form a triangle. Enlarged by the factor $\frac2s$ it has the sides $|PA|$, $|PB|$, $|PC|$.
:::

:::recall guess
Drop the perpendiculars from the point to the three side lines. The triangle of the feet has sides in the ratio of the three sticks. If the point is on the circle through the corners, this triangle is flat. This was your guess about the sticks:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If three lengths always satisfy the triangle inequality, look for the triangle.
- A foot is the middle between a point and its mirror image, and mirrors have short formulas.
- Sometimes a polynomial of small degree is known from its zeros and one value, as here from the zeros on a whole circle. This can replace a computation.
- An inequality with a sum often hides a shadow: the direct way is not shorter than its projection.
:::

## Problems

:::write third-distance proof | The third distance
An equilateral triangle has the side $7$. A point $P$ has the distances $3$ and $5$ from the corners $A$ and $B$.

(a) Show that $|PC| \le 8$.

(b) Show that $|PC| = 8$ is possible. Which angle does one see at $P$ between $A$ and $B$ then?

(c) There is a second position of $P$ with the distances $3$ and $5$. How large is $|PC|$ there?
+++ hint
For (b): how large is the angle between the sides $3$ and $5$ of a triangle with the third side $7$?
+++ hint
For (c): the squares of the distances of $C$ from $P$ and from its mirror image in $AB$ have a simple sum.
+++
(a) By the theorem on the feet, with equal sides, $|PC| \le |PA| + |PB| = 8$.

(b) In the triangle $ABP$ we have $49 = 9 + 25 - 2 \cdot 15\cos\varphi$, so $\cos\varphi = -\frac12$ and $\varphi = 120^\circ$. Let $P$ be on the other side of $AB$ than $C$. The circle through $A$, $B$, $P$ has the radius $\frac7{2\sin120^\circ} = \frac7{\sqrt3}$, and the circle through $A$, $B$, $C$ has the radius $\frac7{2\sin60^\circ}$, which is the same. From $P$ one sees $AB$ under an angle larger than $90^\circ$, so the centre of the first circle is on the other side of $AB$ than $P$, the side of $C$. The centre of the second one is on this side, too. There is only one point on this side with the distance $\frac7{\sqrt3}$ from $A$ and $B$. So the two circles are the same, and $P$ is on the circle through the corners. Then one of the three distances is the sum of the two others, and as $|PC| \ne 2$ (since $|PC| \ge |AC| - |PA| = 4$), it is $|PC| = 8$.

(c) Let $M$ be the midpoint of $AB$. Put $A = (-\frac72, 0)$, $B = (\frac72, 0)$, $C = (0, \frac{7\sqrt3}2)$ and $P = (x, \mp y)$ with $y > 0$. From $9 = (x + \frac72)^2 + y^2$ and $25 = (x - \frac72)^2 + y^2$ we get $14x = -16$, $x = -\frac87$, and $x^2 + y^2 = 17 - \frac{49}4 = \frac{19}4$. The sum of the squares of the distances of $C$ from the two positions is $2(x^2 + y^2) + 2 \cdot \frac{147}4 = \frac{19 + 147}2 = 83$. One of the squares is $64$. So the other is $19$, and $|PC| = \sqrt{19} \approx 4.36$. This position is on the side of $C$ and not on the circle, and $3, 5, \sqrt{19}$ are the sides of a triangle.
:::

:::write simson-middle proof | What lies on the line of the feet?
Let $P$ be a point of the circumcircle, and let $H$ be the orthocentre. Show that the line through the feet of $P$ contains the midpoint of $P$ and $H$.
+++ hint
With the circumcircle as unit circle the orthocentre is $a + b + c$. Compute $m - d$.
+++ hint
All differences $w$ of two feet satisfy $w = \frac{abc}p\,\bar w$. If $w \ne 0$, this gives the direction of the line.
+++
Let $m = \frac12(p + a + b + c)$ be the midpoint. With $\bar p = \frac1p$ we have $d = \frac12\bigl(p + b + c - \frac{bc}p\bigr)$, so

$$m - d = \tfrac12\Bigl(a + \frac{bc}p\Bigr) = \frac{ap + bc}{2p} .$$

The mirror image is $\frac12\bigl(\frac1a + \frac p{bc}\bigr) = \frac{bc + ap}{2abc}$. So $m - d = \frac{abc}p\,\overline{(m - d)}$. The differences of the feet satisfy the same equation, and at most one of them is $0$, because $p$ is equal to at most one of $a, b, c$. Two numbers other than $0$ with the same quotient with their mirror images have the same or opposite directions. So $m - d$ is $0$ or has the direction of the line of the feet, and $d$ is on this line. So $m$ is on it, too.
:::
