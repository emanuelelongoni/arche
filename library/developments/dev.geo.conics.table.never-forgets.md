---
id: dev.geo.conics.table.never-forgets
title: What does a ball on an elliptic table never cross?
status: draft
commission: the reading "what-ball-never-crosses" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.table.never-forgets/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.light.forty-folds]
---

A billiard table has the shape of an ellipse, $8$ long and $6$ wide. A ball lies at the end $(0, 3)$ of the short axis. It rolls without friction, and the edge reflects it like light.

Kick it towards the point $(3, 0)$. However long it runs, a region in the middle stays free, and the ball runs around it. Kick it towards $(2, 0)$ instead. Now the ball does not run around the middle: already [at the first bounce][^sense] it begins to turn the other way about it. On each way from edge to edge it crosses one and the same piece of the long axis.

*Where is the border between the two cases?*

[^sense]: The ball runs in the direction $(2, -3)$ and meets the edge at $(\frac{16}5, -\frac95)$. There the normal has the direction $(1, -1)$, so the ball leaves in the direction $(-3, 2)$. The centre lies to the right of the first way and to the left of the second.

::live geo-conics/own-table

:::write guess line | Write your guess
Try some directions and many bounces. Where is the border? And how can the ball "know" after a thousand bounces how it was kicked?
:::

## What one could expect

On this table there are two special points, the foci $(\pm\sqrt7, 0)$. [A ray through a focus goes to the other focus](/read/dev.geo.conics.light.forty-folds), and in the end its lines come as near to the long axis as one likes. So one could expect that every ball ends up near the long axis. After a while it would have forgotten where it came from.

This is false for the kick towards $(3, 0)$. The ball never comes nearer to the centre than some border. So there must be something that it does not forget. *We look for a number that belongs to a line and does not change if the line is reflected by the edge.*

What do we know about a reflection? Only one thing: at a point $P$ of the edge the directions to the two foci are mirror images of each other. So the number should be made from the line and the two foci.

:::pause
How does one see from the distances of a line from the two foci whether it passes through a focus? The lines through a focus stay lines through a focus. Which number made from the two distances could stay the same, therefore?
+++
Let the line pass through $F_1$, but not along the long axis, and let it meet the edge at $P$. Before the reflection the distance from $F_1$ is zero, and after it the distance from $F_2$. The other distance is not zero. Before the reflection it is twice the area of the triangle $PF_1F_2$, divided by $|P - F_1|$, and after it the same, divided by $|P - F_2|$. So the *sum* changes, unless $P$ is equally far from both foci. The *product* stays zero. (On the long axis both distances are always zero.)
:::

## The product

Let $F_1 = (c, 0)$ and $F_2 = (-c, 0)$, and let $n = (u, v)$ be a unit vector perpendicular to the line $L$. If $P$ is any point of $L$, then $\langle F_1 - P, n\rangle$ is the distance of $F_1$ from $L$, with a sign: it is positive on the one side and negative on the other. We put

$$k(L) = \langle F_1 - P, n\rangle \cdot \langle F_2 - P, n\rangle .$$

If one takes $-n$ in place of $n$, both factors change their signs, and the product stays.

[^mirror]: ![mirror]
  At $P$ the mirror exchanges the directions to the two foci. The two lines of the path are mirror images, too.

:::pause
Let the ball come to $P$ on the line $L$ and leave it on $L'$. In [the mirror at $P$][^mirror] let $\mu$ be the reflection that turns $L$ into $L'$ and the direction to $F_1$ into the direction to $F_2$. Compare $k(L')$ with $k(L)$.
+++
Write $F_1 - P = d_1f_1$ and $F_2 - P = d_2f_2$ with unit vectors $f_1, f_2$. Then $\mu$ exchanges $f_1$ and $f_2$, and $\mu(n)$ is perpendicular to $L'$. A reflection keeps inner products. So
$$\begin{aligned}
k(L') &= d_1d_2\langle f_1, \mu(n)\rangle\langle f_2, \mu(n)\rangle \\
&= d_1d_2\langle f_2, n\rangle\langle f_1, n\rangle \\
&= k(L) .
\end{aligned}$$
The distances $d_1$ and $d_2$ stay in their places, and the two other factors change places. A product does not care.
:::

:::atom geo.table.caustic | What the ball never forgets
Let $L$ be a line through a point $P$ of an ellipse with different half axes, and let $L'$ be its mirror image in the tangent at $P$. Then $k(L') = k(L)$.

So all lines of the path of a ball have the same number $k$. If $k > 0$, all of them touch one ellipse with the same foci. If $k < 0$, all of them cross the segment between the foci. If $k = 0$, each of them passes through a focus.
:::

A curve that all lines of the path touch is called a *caustic*, and conics with the same foci are called *confocal*.

Which reflection is $\mu$? Mirror at the tangent or at the normal, it makes no difference for *lines*. For the directions to the foci it is the mirror at the normal, since both foci are on the same side of the tangent.

## Which ellipse?

If $k(L) > 0$, both foci lie on the same side of $L$. Then there is an ellipse with these foci that touches $L$. But why is it the same ellipse for all lines with the same $k$?

For the line $ux + vy = w$ with $u^2 + v^2 = 1$ one can take $\langle P, n\rangle = w$, and so

$$k(L) = (cu - w)(-cu - w) = w^2 - c^2u^2 .$$

:::pause
The tangent of the ellipse $\frac{x^2}A + \frac{y^2}B = 1$ at its point $(x_0, y_0)$ is $\frac{x_0x}A + \frac{y_0y}B = 1$. When is this the line $ux + vy = w$? Use $A = B + c^2$, which means that the ellipse has the foci $(\pm c, 0)$.
+++
For $w \ne 0$ compare the coefficients: $x_0 = \frac{Au}w$ and $y_0 = \frac{Bv}w$. This point is on the ellipse exactly if $Au^2 + Bv^2 = w^2$. With $A = B + c^2$ and $u^2 + v^2 = 1$ this says $B + c^2u^2 = w^2$. So $B = w^2 - c^2u^2 = k(L)$.
:::

*So $k$ is the square of the short half axis.* The number that the ball does not forget has a shape.

:::atom geo.table.focal-product | The conic that a line touches
Let $L$ be the line $ux + vy = w$ with $u^2 + v^2 = 1$, and $k = k(L) = w^2 - c^2u^2$ with $c > 0$. Always $k \ge -c^2$.

(a) If $k > 0$, then $L$ is tangent to exactly one ellipse with the foci $(\pm c, 0)$. It has the half axes $\sqrt{k + c^2}$ and $\sqrt k$.

(b) If $-c^2 < k < 0$, then $L$ is tangent to the hyperbola $\frac{x^2}{c^2 + k} - \frac{y^2}{-k} = 1$ with the same foci, or it is one of its asymptotes.

(c) $k = 0$ holds exactly if $L$ passes through a focus, and $k = -c^2$ exactly if $L$ is the line $x = 0$.
:::

:::pause
Now calculate the kick from $(0, 3)$ towards $(3, 0)$. The table has $c^2 = 7$. How large is the free region?
+++
The line is $x + y = 3$. With a unit vector it is $u = v = \frac1{\sqrt2}$ and $w = \frac3{\sqrt2}$. So $k = \frac92 - \frac72 = 1$. All lines of the path touch the ellipse with the half axes $\sqrt8$ and $1$. It is $2\sqrt8 \approx 5.66$ long and $2$ wide.
:::

For the kick towards $(t, 0)$ the line is $3x + ty = 3t$, and one gets $k = \frac{9(t^2 - 7)}{9 + t^2}$. *So the border is at $t = \pm\sqrt7$, in the foci.* A kick between the foci keeps passing between them, for ever.

Does the ellipse with the half axes $\sqrt{k + c^2}$ and $\sqrt k$ always lie inside the table? A line that cuts through the table $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ has $w^2 < a^2u^2 + b^2v^2$. As $a^2 = b^2 + c^2$, this is $w^2 < b^2 + c^2u^2$, so $k < b^2$. The answer is yes.

::drills product

## Three kinds of paths

[^three]: ![three]
  Three balls on one table. One runs around an ellipse, one through the foci, one between the two branches of a hyperbola.

[All paths][^three] are of one of three kinds.

*Around the foci,* $0 < k < b^2$. Each line touches the inner ellipse, and the region inside stays free. [The ball always runs around it in the same sense.][^sense]

[^sense]: Take for $n$ the unit vector that points to the left of the direction of the ball. The mirror $\mu$ at the normal turns the direction of the ball into the opposite of its new direction, and it exchanges left and right. So $\mu(n)$ points to the left of the new direction. The factors $\langle f_1, n\rangle$ and $\langle f_2, n\rangle$ change places, and for $k > 0$ they have the same sign. So if both foci are on the left before the bounce, both are on the left after it.

*Through the foci,* $k = 0$. The lines go to the long axis, or the ball runs on the long axis itself.

*Between the foci,* $-c^2 \le k < 0$. Each line crosses the segment between the foci. For $-c^2 < k$ it touches the hyperbola that belongs to $k$, perhaps outside the table, or it is one of its asymptotes. If $k = -c^2$, there is no hyperbola, and the ball runs to and fro on the short axis.

:::pause
The case $k = 0$ lies between the two others. Kick two balls from $(0, 3)$, one towards $(2.64, 0)$ and one towards $(2.65, 0)$. How different are their paths? ($\sqrt7 = 2.6457\dots$)
+++
At first they are almost the same, and both come near to the long axis. But the first one has $k < 0$ and must cross between the foci each time. The second one has $k > 0$ and must run around both foci. The signs alone do not say when they part, but one can calculate it. The third lines have angles of about $3.1^\circ$ and $1.5^\circ$ with the long axis. The fifth bounces are already near $(2.74, -2.19)$ and $(3.25, 1.75)$, almost $4$ apart. *Elsewhere a small change in the kick may move the ball far away after many bounces, but the kind of the path stays. Only here at the border the kind changes, too.*
:::

## Once more with folding

The same can be seen without inner products. Let two lines $L$ and $L'$ of the path meet at the point $P$ of the edge. Fold the paper along $L$, so that $F_1$ lands on a point $G$. Open it, and fold it along $L'$. Now $F_1$ lands on $G'$.

:::pause
Show that $|F_2 - G| = |F_2 - G'|$. Look at the triangles $F_2PG$ and $F_2PG'$.
+++
Both have the side $PF_2$, and $|P - G| = |P - F_1| = |P - G'|$. What about the angles at $P$? Measure angles from the normal of the edge at $P$, to the left. Let $F_1$ have the angle $\omega$. Then $F_2$ has the angle $-\omega$. If $L$ has the angle $\varphi$, then $L'$ has $-\varphi$. So $G$ has the angle $2\varphi - \omega$ and $G'$ the angle $-2\varphi - \omega$. Seen from $F_2$ at $-\omega$ these are $2\varphi$ and $-2\varphi$. The angles are equally large. So the triangles have two equal sides and the same angle between them, and the third sides are equal.
:::

So all mirror images of $F_1$ in the lines of the path lie on *one circle around $F_2$*. [On the page before](/read/dev.geo.conics.light.forty-folds) this circle was the edge of the disc of paper, and the creases touched an ellipse. Here the lines of the path are the creases. How large is this circle? Let $e_1$ and $e_2$ be the distances of $F_1$ and $F_2$ from a line, with signs and with the unit normal $n$. Then $G = F_1 - 2e_1n$, and $\langle F_1 - F_2, n\rangle = e_1 - e_2$. So

$$|G - F_2|^2 = 4c^2 - 4e_1(e_1 - e_2) + 4e_1^2 = 4(c^2 + k) .$$

For $k > 0$ the radius is larger than $2c$, so $F_1$ lies inside the circle, as on the paper. If the radius is $2a'$, the inner ellipse is $2a'$ long. For $-c^2 < k < 0$ the point $F_1$ lies outside, and the lines belong to a hyperbola. For $k = 0$ it lies on the circle. For $k = -c^2$ the circle is only the point $F_2$.

:::write whole-proof proof | The number of the ball, from memory
A line $L$ meets an ellipse with the foci $F_1$ and $F_2$ in the point $P$, and $L'$ is its mirror image in the tangent at $P$. For a line with the unit normal $n$ through $P$ let $k = \langle F_1 - P, n\rangle\langle F_2 - P, n\rangle$. You know that the segments from $P$ to the foci make equal angles with the tangent. Show without looking back that $k(L) = k(L')$, and conclude: if one line of the path of a ball passes between the foci, all of them do.
+++ hint
Which reflection exchanges the directions to the foci? What does it do to $L$ and to $n$?
+++
Both foci lie on the same side of the tangent and make equal angles with it. So the reflection $\mu$ in the normal at $P$ exchanges the unit vectors $f_1$, $f_2$ in the directions from $P$ to $F_1$ and $F_2$. The reflections in the tangent and in the normal differ by a half turn about $P$, which carries each line through $P$ to itself. So $\mu$ carries $L$ to $L'$, and $\mu(n)$ is a unit normal of $L'$.

With $F_i - P = d_if_i$ we get
$$\begin{aligned}
k(L') &= d_1d_2\langle f_1, \mu n\rangle\langle f_2, \mu n\rangle \\
&= d_1d_2\langle\mu f_1, n\rangle\langle\mu f_2, n\rangle \\
&= d_1d_2\langle f_2, n\rangle\langle f_1, n\rangle \\
&= k(L) .
\end{aligned}$$
Here we used $\langle x, \mu y\rangle = \langle\mu x, y\rangle$, which holds because $\mu$ keeps inner products and $\mu\mu$ is the identity.

A line passes strictly between the foci exactly if they are on different sides, that is, if $k < 0$. Each line of the path is the mirror image of the one before. So if one line has a negative $k$, all have the same negative $k$.
:::

:::recall guess
The border is at the kicks towards the foci. Beyond them the ball runs around both foci, and between them it always passes between the foci. The ball "knows" it by one number, the product of the distances of the two foci from its line, with a sign. No bounce changes it. This was your guess about the border, and about how the ball can know:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To understand a process that goes on for ever, look for a number that no step changes.
- Known special cases say what is worth trying. The lines through a focus suggested a product. That it stays the same for all lines still had to be proved.
- The reflection only makes two factors change places.
- The number has a picture: for $k > 0$ it says which ellipse with the same foci the line touches, and for $-c^2 < k < 0$ to which hyperbola it belongs, as a tangent or an asymptote.
:::

## Problems

::problem x.geo.table.kick

:::write two-curves proof | One ellipse and one hyperbola through each point
Let $c > 0$, and let $X = (x_0, y_0)$ be a point with $x_0 \ne 0$ and $y_0 \ne 0$. For $B > -c^2$, $B \ne 0$ let $C_B$ be the curve $\frac{x^2}{B + c^2} + \frac{y^2}B = 1$. For $B > 0$ it is an ellipse and for $B < 0$ a hyperbola, both with the foci $(\pm c, 0)$.

(a) Show that exactly one of the ellipses and exactly one of the hyperbolas pass through $X$.

(b) Show that these two curves meet in $X$ at a right angle.

(c) Let $L$ run through all lines through $X$. Show that the greatest and the least value of $k(L)$ are the two numbers $B$ of (a).
+++ hint
(a) Multiply the equation by $B(B + c^2)$. Which signs has the resulting polynomial in $B$ at $-c^2$, at $0$ and far away?
+++ hint
(b) The tangent of $C_B$ at $X$ has the normal $\left(\frac{x_0}{B + c^2}, \frac{y_0}B\right)$. Subtract the two equations of the curves.
+++ hint
(c) For which $B$ is $k(L) = B$ possible with just one line $L$ through $X$?
+++
(a) The equation for $B$ is $p(B) = B^2 + (c^2 - x_0^2 - y_0^2)B - c^2y_0^2 = 0$. Here $p(-c^2) = c^4 - c^4 + c^2x_0^2 + c^2y_0^2 - c^2y_0^2 = c^2x_0^2 > 0$ and $p(0) = -c^2y_0^2 < 0$, and $p$ is positive for large $B$. So one of the two zeros lies strictly between $-c^2$ and $0$, and the other one is positive.

(b) Let $B$ and $B'$ be the two zeros. Subtract the equation for $B'$ from that for $B$:
$$x_0^2\left(\frac1{B + c^2} - \frac1{B' + c^2}\right) + y_0^2\left(\frac1B - \frac1{B'}\right) = 0 .$$
Both brackets contain the factor $B' - B \ne 0$. After division by it one gets
$$\frac{x_0^2}{(B + c^2)(B' + c^2)} + \frac{y_0^2}{BB'} = 0 .$$
The left side is the inner product of the two normals. So they are perpendicular, and so are the tangents.

(c) A line through $X$ with the unit normal $(u, v)$ has $w = x_0u + y_0v$. So $k(L) = (x_0u + y_0v)^2 - c^2u^2$, which is the quadratic form with the matrix
$$\begin{pmatrix} x_0^2 - c^2 & x_0y_0 \\ x_0y_0 & y_0^2 \end{pmatrix} .$$
Call the matrix $M$. For a zero $B$ of $p$ let $n_B = \left(\frac{x_0}{B + c^2}, \frac{y_0}B\right)$ be the normal from (b). The equation of the curve says $\langle X, n_B\rangle = 1$. So
$$Mn_B = X - \left(\frac{c^2x_0}{B + c^2}, 0\right) = \left(\frac{Bx_0}{B + c^2}, y_0\right) = Bn_B .$$
Let $B > 0 > B'$ be the two zeros. By (b) the normals $n_B$ and $n_{B'}$ are perpendicular. Take them, divided by their lengths, as new axes. A unit vector has the coordinates $s, t$ with $s^2 + t^2 = 1$ there, and $k = Bs^2 + B't^2$. This lies between $B'$ and $B$. It is $B$ exactly for $t = 0$ and $B'$ exactly for $s = 0$.

*So the two extreme lines are the tangents of the two curves.* And (b) follows once more: as $M$ is symmetric, $B\langle n_B, n_{B'}\rangle = \langle Mn_B, n_{B'}\rangle = \langle n_B, Mn_{B'}\rangle = B'\langle n_B, n_{B'}\rangle$, and $B \ne B'$.
:::

:::write round-table proof | A round table
(a) On a round table with the radius $R$ both foci are the centre. What does the number $k$ say there, and which region stays free?

(b) On a round table show directly, without any number, that all lines of a path have the same distance from the centre.

(c) On a table with the shape of a rectangle a ball starts in a direction that is parallel to no side, and it never runs into a corner. Which quantity does it not forget? Does a region stay free?
+++ hint
(c) What happens to the direction $(p, q)$ at a wall?
+++
(a) With $c = 0$ we get $k = w^2$, the square of the distance of the line from the centre. All lines of a path have the same distance $r = \sqrt k$ from it. So they touch the circle with the radius $r$ around the centre, and the open disc inside stays free, if $r > 0$. If $r = 0$, the ball runs to and fro on a diameter.

(b) The normal at a point of the circle passes through the centre $0$. The mirror at the normal carries the line on which the ball comes to the line on which it leaves, and it leaves $0$ in its place. So both lines have the same distance from $0$.

(c) At a wall one of the two parts of the direction $(p, q)$ changes its sign. So the ball does not forget $|p|$ and $|q|$: *there are at most four directions in all.*

Whether a region stays free depends on the path. To see this, unfold the table instead of the path: reflect the table in its side whenever the ball comes to it. Then the ball runs straight in a plane that is tiled with copies of the table. Let the sides be $A$ and $B$.

*If $\frac{|p|B}{|q|A} = \frac mn$ with whole numbers $m, n \ge 1$,* then after the time $\frac{2mA}{|p|} = \frac{2nB}{|q|}$ the ball in the plane has gone $2m$ sides $A$ along and $2n$ sides $B$ up or down. Two reflections in parallel sides make a shift by twice the side. So on the table the ball is back at its place, with its direction. The path is closed, it consists of finitely many segments, and so it leaves regions free. In the square with the side $1$, for example, the ball from $(0, \frac13)$ in the direction $(1, 1)$ is back after four bounces.

*If the quotient is irrational,* the path comes as near to each point of the table as one likes, and no region stays free. This is so for almost all directions, since the quotient is rational for only countably many slopes. (That the path comes near to each point is quoted. It rests on the fact that the multiples of an irrational number come near to every number, up to whole numbers.)

*On the ellipse the ball keeps the product of its signed distances from the foci, and in the rectangle how fast it runs along each of the two sides.*
:::
