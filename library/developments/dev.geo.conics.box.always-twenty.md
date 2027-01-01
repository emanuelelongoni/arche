---
id: dev.geo.conics.box.always-twenty
title: Why is the way always 20?
status: draft
commission: the reading "why-is-way-always-twenty" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.box.always-twenty/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.table.never-forgets]
---

Take again the elliptic table, $8$ long and $6$ wide. Kick a ball from the end $(4, 0)$ of the long axis to the end $(0, 3)$ of the short one. It runs around a rhombus, and after four bounces it is home. The way has the length $4 \cdot 5 = 20$.

Now kick it from $(3.2, \, 1.8)$ parallel to the long axis. It runs around a rectangle with the sides $6.4$ and $3.6$. Again it is home after four bounces, and again the way is $20$.

*Is this an accident?*

::live geo-conics/own-box

:::write guess line | Write your guess
From each point of the edge there is such a path with four bounces, and its length is always $20$. The two first paths are symmetric in both axes. The others are not. What could be the reason, then? Which other thing in the picture does not change?
:::

## Look at the tangents

The rhombus and the rectangle are both parallelograms, and so are all the paths in between. One could try to calculate their corners. There are equations for them, but they are not nice, and in the end one adds four square roots and is surprised that $20$ comes out.

A reflection has to do with the tangent. So draw [the tangents at the four bounces][^box].

[^box]: ![box]
  A path with four bounces and the tangents at them. They form a rectangle, and its corners lie on the circle of radius $5$.

For the rhombus the tangents are $x = \pm4$ and $y = \pm3$. They form a rectangle of $8$ by $6$. Its diagonal is $10$, and the way is $20$. For the other paths the tangents form another rectangle, which is turned. *Its corners always lie on the same circle.*

:::pause
Let two tangents of the ellipse $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ be perpendicular, and let $T$ be their common point. The line with the unit normal $(u, v)$ through $T$ is a tangent exactly if $\langle T, (u, v)\rangle^2 = a^2u^2 + b^2v^2$. What does this give for the two tangents together?
+++
The second one has the unit normal $(-v, u)$. So
$$\begin{gathered}
\langle T, (u, v)\rangle^2 = a^2u^2 + b^2v^2, \\[2pt]
\langle T, (-v, u)\rangle^2 = a^2v^2 + b^2u^2 .
\end{gathered}$$
The left sides are the squares of the two coordinates of $T$ in turned axes. Their sum is $|T|^2$. The sum of the right sides is $a^2 + b^2$.
:::

So $|T| = \sqrt{a^2 + b^2}$, and this is $5$ for our table. Read the calculation backwards: if $T$ is a point with this distance, and one tangent through it has the normal $(u, v)$, then the perpendicular line through $T$ is a tangent, too.

*This is the theorem of Pythagoras, used once for the point and once for the direction.* The circle with the radius $\sqrt{a^2 + b^2}$ is called the *director circle* of the ellipse. From each of its points one sees the ellipse under a right angle.

## Why the path closes

[The path has a number that it never forgets](/read/dev.geo.conics.table.never-forgets). If this number $k$ is positive, all its lines touch one ellipse with the same foci, a *confocal* ellipse. Which one is it for our rhombus?

:::pause
Find the ellipse with the foci $(\pm\sqrt7, 0)$ that touches the line through $(4, 0)$ and $(0, 3)$.
+++
The line is $3x + 4y = 12$, so $u = \frac35$, $v = \frac45$, $w = \frac{12}5$. Then $k = w^2 - 7u^2 = \frac{144 - 63}{25} = \frac{81}{25}$. The short half axis is $\frac95 = 1.8$, and the long one is $\sqrt{\frac{81}{25} + 7} = \frac{16}5 = 3.2$.
:::

These are $\frac{b^2}5$ and $\frac{a^2}5$. The rectangle has the sides $x = \pm3.2$ and $y = \pm1.8$, and it touches the same ellipse. Is there a connection between touching this small ellipse and the circle of radius $5$?

Let a chord of the table have the ends $P$ and $Q$, and let the tangents at $P$ and $Q$ meet in $T = (t_1, t_2)$. (If they are parallel, then $Q = -P$. Such a chord passes through the centre, so it does not touch the small ellipse, and we can leave it out.) The point $P = (x_0, y_0)$ is on the line $\frac{t_1x}{a^2} + \frac{t_2y}{b^2} = 1$, because $T$ is on the tangent $\frac{x_0x}{a^2} + \frac{y_0y}{b^2} = 1$. This is the same equation, read in two ways. The same is true for $Q$. *So the line of the chord is $\frac{t_1x}{a^2} + \frac{t_2y}{b^2} = 1$.*

:::pause
A line $ux + vy = w$ with $w \ne 0$ touches the ellipse with the half axes $\alpha$ and $\beta$ exactly if $\alpha^2u^2 + \beta^2v^2 = w^2$. When does our chord touch the ellipse with the half axes $\frac{a^2}s$ and $\frac{b^2}s$, where $s = \sqrt{a^2 + b^2}$?
+++
Here $u = \frac{t_1}{a^2}$, $v = \frac{t_2}{b^2}$ and $w = 1$. The condition is $\frac{a^4}{s^2} \cdot \frac{t_1^2}{a^4} + \frac{b^4}{s^2} \cdot \frac{t_2^2}{b^4} = 1$, and this says $t_1^2 + t_2^2 = s^2$.
:::

So everything fits together. The small ellipse has the same foci as the table, because $\frac{a^4 - b^4}{s^2} = a^2 - b^2$. A line that touches it has $k = \frac{b^4}{s^2} > 0$, and the next line of the path has the same $k$. If a line of the path touches the small ellipse, the tangents at its two ends meet on the circle, so they are perpendicular. And the next line of the path touches the small ellipse, too. So the tangents at the bounces are perpendicular, one after the other.

:::pause
Conclude that the fifth bounce is the first. What do you know about the first tangent and the third one?
+++
Both are perpendicular to the second one, so they are parallel. An ellipse has only two tangents in each direction, and they touch it at $P$ and at $-P$. So the third bounce is at $P_0$ or at $-P_0$. It cannot be at $P_0$: then the ball would go back on the line on which it came, so it would hit the second tangent at a right angle. Its line would be parallel to the first tangent and contain $P_0$, so it would be the first tangent, and this has no other point of the ellipse. So the third bounce is at $-P_0$, the fourth at $-P_1$ and the fifth at $P_0$.
:::

The path is a parallelogram with the centre of the table as its middle. But [only the rhombus and the rectangle][^both] are symmetric in both axes.

[^both]: Let a path of this kind on our table be symmetric in both axes. If one bounce is at an end of an axis, the next tangent is perpendicular to the first one, so the four bounces are the ends of the axes. Otherwise they are the points $(\pm x, \pm y)$ with $x, y > 0$, and the ball turns by a right angle in each. So the normal at $(x, y)$ has the slope $1$, and $\frac x{16} = \frac y9$. This gives $(3.2, \, 1.8)$.

:::atom geo.table.box | Four bounces in a box
Let $S$ be the ellipse with the half axes $a > b > 0$, let $s = \sqrt{a^2 + b^2}$, and let $D$ be the ellipse with the half axes $\frac{a^2}s$ and $\frac{b^2}s$ on the same axes.

(a) The two tangents of $S$ from a point $T$ outside $S$ are perpendicular if and only if $|T| = s$.

(b) A chord of $S$ is tangent to $D$ if and only if the tangents of $S$ at its ends meet in a point $T$ with $|T| = s$.

(c) If the first line of the path of a ball is tangent to $D$, the ball is home after four bounces. The path is a parallelogram with the perimeter $4s$.
:::

## Twenty

We still owe the length. The ball runs in the ellipse. But for the reflection only the tangents count. And the whole ellipse lies inside the rectangle, so the walls of the rectangle are not in the way between two bounces. *So we may forget the ellipse and let the ball run between the four walls of the rectangle.*

:::pause
A ball runs in a rectangle with the sides $2p$ and $2q$. At each wall one part of its direction changes the sign. On its closed path it touches each wall once. How far does it go in all in the direction of the first side? How far in the direction of the second? How long is the way?
+++
It goes once across and once back, so $4p$ in the one direction and $4q$ in the other, if one adds without signs. The *slope* against the sides is the same on all four pieces, up to the sign. So one can lay the pieces one after the other into one straight line. This line is the diagonal of a rectangle with the sides $4p$ and $4q$, and its length is $4\sqrt{p^2 + q^2}$.
:::

The corner $(p, q)$ of the rectangle, in turned axes, lies on the circle. So $\sqrt{p^2 + q^2} = s$, and the way is $4s$, that is $20$ on our table. *The rectangle turns and changes its sides, but its diagonal stays, and the way is twice the diagonal.*

We never asked where the corners of the path are.

::drills box

## Find the path

How does one find the path from a given point $P_0$ of the edge? One needs only [the circle and right angles][^find].

[^find]: ![find]
  Draw the tangent at $P_0$ and the perpendicular lines at its two common points with the circle. They touch the ellipse at the next and at the last bounce.

:::pause
Describe the steps, and say why they are right.
+++
Draw the tangent at $P_0$. It meets the circle in two points $T$ and $T'$, since it passes inside the circle. The perpendicular line at $T$ is a tangent by (a), and it touches the ellipse at a point $P_1$. By (b) the line $P_0P_1$ touches $D$. So it is the first line of a path as in (c). The same at $T'$ gives the last bounce $P_3$. The point $P_2$ is $-P_0$.
:::

:::write whole-proof proof | Always the same length, from memory
A closed path of a ball in the ellipse with the half axes $a > b$ has four bounces, and the tangents at them form a rectangle. Show without looking back that the path has the length $4\sqrt{a^2 + b^2}$. You may use that a line $ux + vy = w$ with $u^2 + v^2 = 1$ is a tangent exactly if $w^2 = a^2u^2 + b^2v^2$.
+++ hint
First find the distance of the corners of the rectangle from the centre.
+++ hint
Let the ball run in the rectangle and look at the two parts of its direction.
+++
Let $(u, v)$ be a unit vector perpendicular to one pair of sides. The tangents with this normal are $ux + vy = \pm p$ with $p^2 = a^2u^2 + b^2v^2$, and the tangents perpendicular to them are $-vx + uy = \pm q$ with $q^2 = a^2v^2 + b^2u^2$. So $p^2 + q^2 = a^2 + b^2$.

In axes along the sides the walls are $X = \pm p$ and $Y = \pm q$. Each wall contains one bounce. Let $(\xi, \eta)$ be the unit vector of the direction on the first piece. At a wall $X = \pm p$ the part $\xi$ changes its sign, at a wall $Y = \pm q$ the part $\eta$. So on all pieces the parts have the sizes $|\xi|$ and $|\eta|$. Let $l$ be the whole length. The closed path touches both walls $X = p$ and $X = -p$, and $X$ changes its direction only there. So $X$ goes from $p$ to $-p$ and back, and $l|\xi| = 4p$. In the same way $l|\eta| = 4q$. Square and add: $l^2 = 16(p^2 + q^2)$. So $l = 4\sqrt{a^2 + b^2}$.
:::

:::recall guess
What does not change is the rectangle's diagonal: the tangents at the four bounces always form a rectangle with its corners on the circle of radius $5$. This was your guess about the reason:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If symmetry is not enough, look at the things with which the motion is made. Here these are the tangents.
- For a bounce only the tangent at this point counts. Here the ellipse lies inside its four tangents, so they can take the place of the edge for the whole path.
- A length was found from its two parts, without a single corner of the path.
- Adding the equations for a direction and for the perpendicular one makes the direction disappear.
:::

*Four bounces always close around this one inner ellipse. Is there also one for three bounces, or for five?* [This is the question of the last page](/read/dev.geo.conics.chains.another-measure).

## Problems

:::write plate-in-corner proof | A plate in the corner
An elliptic plate with the half axes $4$ and $3$ stands on the floor and leans against a wall. (We see it from the side of its face, as a flat figure. Floor and wall form a right angle.) It is turned slowly, such that it always touches both.

(a) Show that its centre moves on a part of a circle around the corner. What is the radius?

(b) Which part of the circle is it?

(c) How long is the way of the centre, during one full turn of the plate?
+++ hint
Hold the plate still, and turn the corner around it.
+++ hint
(b) How far can the centre be from the floor, at least and at most?
+++
(a) Seen from the plate, floor and wall are two perpendicular tangents, and the corner is their common point $T$. So the distance of the centre from the corner is always $\sqrt{16 + 9} = 5$.

(b) Put the corner at $0$. The distance of the centre from the floor is the $q$ of a tangent, with $q^2 = 16v^2 + 9u^2$ for a unit vector $(u, v)$. So $q$ takes all values between $3$ and $4$, and no others. The distance from the wall is $\sqrt{25 - q^2}$. So the centre runs on the arc from $(4, 3)$ to $(3, 4)$.

(c) During a full turn the plate stands four times on an end of an axis, at the angles $0^\circ, 90^\circ, 180^\circ, 270^\circ$. Between two of these $q$ goes from $3$ to $4$ or back, and always in one direction, since $q^2 = 9 + 7v^2$. So the centre goes over the arc four times. The arc belongs to the angle between the directions $(4, 3)$ and $(3, 4)$, whose cosine is $\frac{24}{25}$. This angle is about $0.2838$. So the way has the length $4 \cdot 5 \cdot 0.2838 \approx 5.68$.

*The centre moves to and fro on a short arc, while the plate turns around once.*
:::

:::write perpendicular-parabola proof | Right angles at a parabola
(a) From which points of the plane are the two tangents to the parabola $y^2 = 4fx$ perpendicular, $f > 0$?

(b) Let two perpendicular tangents touch the parabola at $P$ and $Q$. Show that the line $PQ$ passes through the focus.
+++ hint
A line $y = mx + r$ with $m \ne 0$ is a tangent if it meets the parabola in just one point. What is $r$ then?
+++ hint
(b) How does one get the line $PQ$ from the common point of the tangents? The tangent at $(x_0, y_0)$ is $y_0y = 2f(x + x_0)$.
+++
(a) Insert $y = mx + r$ into $y^2 = 4fx$. This gives $m^2x^2 + (2mr - 4f)x + r^2 = 0$, with a double zero exactly if $(mr - 2f)^2 = m^2r^2$, that is, $mr = f$. So the tangents with a slope $m \ne 0$ are $y = mx + \frac fm$. There is one more tangent, the vertical line $x = 0$, and no tangent is horizontal. So $x = 0$ has no perpendicular partner.

The tangent with the slope $m$ meets the one with the slope $-\frac1m$ where $mx + \frac fm = -\frac xm - fm$, that is, $x\left(m + \frac1m\right) = -f\left(m + \frac1m\right)$. So $x = -f$. *The common point lies on the directrix.* Conversely let $(-f, t)$ be a point of the directrix. A tangent with the slope $m$ passes through it if $t = -mf + \frac fm$, that is $fm^2 + tm - f = 0$. The product of the two solutions is $-1$. So there are two real solutions, and the two tangents are perpendicular.

So these are exactly the points of the directrix.

(b) Let the tangents meet in $T = (-f, t)$. If $P = (x_0, y_0)$, then $T$ is on the tangent at $P$, so $y_0t = 2f(x_0 - f)$. So $P$ lies on the line $ty = 2f(x - f)$, and so does $Q$. This line contains the focus $(f, 0)$.
:::
