---
id: dev.geo.conics.cone.same-at-both-ends
title: Why do distances, cones and equations give the same curves?
status: draft
commission: the reading "why-distances-cones-equations-give" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.cone.same-at-both-ends/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.spectral.symmetric.tilted-ellipse]
---

Roll a sheet of paper into a cone, so that its sides have the slope of $45^\circ$, and stand it on its tip. Drop in a ball of radius $1$. A ball of radius $9$ stays much higher up. Now cut the cone with a flat plane that passes between the two balls and touches both.

One end of the cut is more than three times as far from the tip as the other. *What shape has the cut?*

::live geo-conics/own-cut

:::write guess line | Write your guess
The cone is narrow at one end of the cut and wide at the other. Is the cut pointed at one end and blunt at the other, like an egg? Say what you expect, and why.
:::

## The egg

Many people say: an egg. The cone gets wider upwards, so the upper end of the cut should be wider, too. Albrecht Dürer drew it like this in 1525.

But the plane does not meet [the two sides of the cone][^side] at the same angle. Low down it crosses the paper steeply, and high up it runs almost along it. The first makes the cut wider than one expects, and the second makes it narrower. Does this cancel exactly, or only about?

[^side]: ![side]
  The cone from the side, with the small ball. The plane is the slanted line. The cut runs from the lower dot to the upper one, and it is $8$ long.

One could calculate. But the two balls know the answer.

## Two tangents to one ball

Take a point $X$ on the edge of the cut, and look at the small ball. Many lines from $X$ touch it, and we take two of them. One lies in the plane and touches the ball at the point $F_1$, where the ball touches the plane. The other one runs along the paper towards the tip, and touches the ball where the ball touches the cone.

:::pause
Which of the two pieces is longer, from $X$ to the ball?
+++
They are equally long. If the ball has the centre $Z$ and the radius $\rho$, a tangent from $X$ and the radius to its point of contact form a right angle. So the length of the tangent is $\sqrt{|X - Z|^2 - \rho^2}$, whatever its direction.
:::

So the distance from $X$ to $F_1$ can be read off on the paper: it is the way from $X$ straight down to the circle in which the small ball touches the cone. In the same way the distance from $X$ to $F_2$, where the large ball touches the plane, is the way from $X$ straight up to the circle of the large ball.

:::pause
What is the sum $|X - F_1| + |X - F_2|$, then? Does it depend on $X$?
+++
Down to one circle and up to the other: together this is the piece of a line of the cone [between the two circles][^space]. On each line of the cone this piece has the same length, because the cone and the balls look the same from all sides. So the sum is the same for all points $X$ of the cut.
:::

[^space]: ![space]
  The two circles of contact on the cone, at the distances $1$ and $9$ from the tip. Each line of the cone has a piece of the same length between them, and the edge of the cut divides this piece into the two distances.

*This is the secret.* If the sum is greater than the distance of the two points, the set of *all* points of the plane with this sum is an ellipse. We have shown that the cut lies on this ellipse. We still have to show that it is the whole ellipse. Then the rest is easy. The reflection that exchanges the two points keeps the sum. So it carries the ellipse to itself, and the ellipse has the same shape at both ends. Germinal Pierre Dandelin found this proof in 1822, and the two balls are called *Dandelin spheres*.

:::pause
One step was too quick. "Down to one circle and up to the other" is the whole piece only if $X$ lies *between* the two circles. Why does it?
+++
The plane touches both balls and passes between them. So the small ball lies on the side of the tip, and the large ball lies on the other side.

Now walk along the line of the cone from the tip through $X$. The walk begins on the side of the tip and crosses the plane just once, in $X$. The point of the small ball on this line is on the side of the tip or on the plane, so it comes before $X$ or is $X$. The point of the large ball comes after $X$ or is $X$.
:::

## All points with this sum

So each point of the cut has the right sum of distances. But is every point of the plane with this sum on the cone? For this one has to look at points beside the cone, too, and here a calculation is best. Let the tip be the origin. Let $n$ be the unit vector along the axis, $\alpha$ the angle between the axis and the lines of the cone, and $h = \langle X, n\rangle$ the height of $X$.

:::atom geo.conics.dandelin | The plane, the ball and the cone
Let the ball with the centre $sn$ and the radius $|s|\sin\alpha$ touch the plane $E$ in $F$, where $s \ne 0$ and $E$ does not contain the tip. Then for *every* point $X$ of $E$

$$|X - F|^2 - \Bigl(\frac h{\cos\alpha} - s\cos\alpha\Bigr)^2 = |X|^2 - \frac{h^2}{\cos^2\alpha} .$$

So $X$ lies on the cone if and only if $|X - F| = \bigl|\frac h{\cos\alpha} - s\cos\alpha\bigr|$.
:::

The right side does not contain the ball. It is zero on the cone, and only there. Here the cone has both halves, and $0 < \alpha < 90^\circ$. If $X$ is on the cone, the bracket is a length on the paper with a sign: the way along the line through $X$ from the circle of contact, which has the height $s\cos^2\alpha$, to $X$.

:::pause
Take two balls with $0 < s_1 < s_2$, and write $u_i = \frac h{\cos\alpha} - s_i\cos\alpha$ and $d_i = |X - F_i|$. Suppose $d_1 + d_2 = (s_2 - s_1)\cos\alpha$. Show that $d_1 = |u_1|$. Which quantity is the same for both balls?
+++
The right side of the formula is the same for both. So $d_1^2 - u_1^2 = d_2^2 - u_2^2$, or

$$(d_1 - d_2)(d_1 + d_2) = (u_1 - u_2)(u_1 + u_2) .$$

And $u_1 - u_2 = (s_2 - s_1)\cos\alpha = d_1 + d_2$. This is not zero, so one can divide: $d_1 - d_2 = u_1 + u_2$. Add the two equations. This gives $d_1 = u_1$. So $X$ is on the cone.
:::

:::atom geo.conics.dandelin-ellipse | A cut through all lines of the cone
Let the plane $\langle X, m\rangle = \delta$ with $|m| = 1$ and $\delta > 0$ satisfy $\langle m, n\rangle > \sin\alpha$. Then there are exactly two balls inside the upper half of the cone that touch the cone in a circle and also touch the plane. If they have the centres $s_1n$ and $s_2n$ with $s_1 < s_2$ and touch the plane in $F_1$ and $F_2$, the cut consists of all points of the plane with

$$|X - F_1| + |X - F_2| = (s_2 - s_1)\cos\alpha .$$
:::

Why are there [no other balls][^axis]?

[^axis]: At a point of contact the centre of the ball lies on the normal of the cone, so in the plane through the axis and the line of the cone. A whole circle of such points gives at least two of these planes, so the centre is on the axis, at $sn$ with $s > 0$. The radius is then $s\sin\alpha$. The ball touches the plane if $s(\langle m, n\rangle \pm \sin\alpha) = \delta$. For $\langle m, n\rangle > \sin\alpha$ each sign gives one ball, and for $\langle m, n\rangle = \sin\alpha$ only the plus sign does.

In our cone $\alpha = 45^\circ$. A ball with the radius $\rho$ has its centre at the height $\rho\sqrt2$. So the sum is $(9\sqrt2 - \sqrt2) \cdot \frac1{\sqrt2} = 8$. [The two points $F_1$ and $F_2$](/atom/geo.table.eg-cone) have the distance $2\sqrt7 \approx 5.29$. For the centres have the distance $8\sqrt2$, the balls lie on different sides of the plane, and so $|F_1F_2|^2 = (8\sqrt2)^2 - (1 + 9)^2 = 28$. They are called the *foci*.

## Write it down

A condition on distances has square roots. One gets rid of them by squaring, but there is a better way than squaring twice.

Let $2c \ge 0$ be the distance of the foci. Put them at $(c, 0)$ and $(-c, 0)$, and let $d_1$, $d_2$ be the distances of $(x, y)$ from them. Let $d_1 + d_2 = 2a$ with $a > c$.

:::pause
Calculate $d_2^2 - d_1^2$. What does it give together with $d_1 + d_2 = 2a$?
+++
$d_2^2 - d_1^2 = (x + c)^2 - (x - c)^2 = 4cx$. Divide by $d_2 + d_1 = 2a$: the *difference* is $d_2 - d_1 = \frac{2cx}a$. So $d_1 = a - \frac{cx}a$, without a root.
:::

Now square once. From $(x - c)^2 + y^2 = \left(a - \frac{cx}a\right)^2$ the terms with $2cx$ go away, and with $b^2 = a^2 - c^2$ one is left with

$$\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1 .$$

*This is an equation of degree two.* It does not change if $x$ is replaced by $-x$. So the calculation, too, says that there is no egg. For our cut $a = 4$, $c = \sqrt7$ and $b = 3$. The cut is $2a = 8$ long and $2b = 6$ wide, and $a$ and $b$ are called its *half axes*. We shall keep this ellipse, as a table of $8$ by $6$.

And [the two ends][^ends] of the cut? In the side view the plane is $\sqrt7x + 5z = 9\sqrt2$, and the sides of the cone are $x = \pm z$. So the ends have the heights $z = \frac{9\sqrt2}{5 \pm \sqrt7}$, and their distances from the tip are $\sqrt2z = 5 \mp \sqrt7$. This is about $2.35$ and $7.65$.

[^ends]: The quotient $\frac{5 + \sqrt7}{5 - \sqrt7}$ is more than $3$, because $4\sqrt7 > 10$. So one end is more than three times as far from the tip as the other, as we said at the beginning.

:::atom geo.conics.focal | Conics by distances
(a) For $a \ge b > 0$ and $c = \sqrt{a^2 - b^2}$ the ellipse $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ consists of all points whose distances from $(c, 0)$ and $(-c, 0)$ have the *sum* $2a$.

(b) For $a, b > 0$ and $c = \sqrt{a^2 + b^2}$ the hyperbola $\frac{x^2}{a^2} - \frac{y^2}{b^2} = 1$ consists of all points whose distances from $(c, 0)$ and $(-c, 0)$ have the *difference* $2a$ or $-2a$.

(c) For $f > 0$ the parabola $y^2 = 4fx$ consists of all points whose distance from $(f, 0)$ is equal to the distance from the line $x = -f$.
:::

For an ellipse or a hyperbola the quotient $\frac ca$ is called the *eccentricity*. It is less than $1$ for an ellipse, and $0$ only for a circle. For a hyperbola it is more than $1$. For our cut it is $\frac{\sqrt7}4 \approx 0.66$.

::drills cut

## A steeper plane

Keep the plane at the distance $\frac94$ from the tip, as in the drawing that you can turn, and let its tilt grow towards $45^\circ$. The upper end of the cut runs away, and the large ball grows beyond all bounds. When the plane is parallel to exactly one line of the cone, there is no large ball any more. If it is steeper still, the plane cuts the other half of the cone, too, and there is a second ball again, but in the other half.

:::atom geo.conics.dandelin-parabola | Parallel to exactly one line of the cone
If $\langle m, n\rangle = \sin\alpha$, there is exactly one ball inside the cone that touches the cone in a circle and also touches the plane. Let $F$ be its point of contact with the plane, and $\ell$ the line in which the plane meets the plane of the circle of contact. This line is called the *directrix* of the cut. The cut consists of all points of the plane with the same distance from $F$ and from $\ell$.
:::

:::pause
Here only one ball is left. The way on the paper from $X$ down to the circle is as long as $|X - F|$. Why is it also as long as the distance from $X$ to $\ell$?
+++
Both lead from the height of $X$ to the height of the circle. The line on the paper is inclined against the axis by $\alpha$. The way to $\ell$ perpendicular to $\ell$ is a steepest line of the plane, because $\ell$ is horizontal if the axis is vertical. Its direction is the part of $n$ in the plane, $n - \langle m, n\rangle m = n - \sin\alpha\,m$. This vector has the length $\cos\alpha$. So a step of length $1$ up the steepest line gains the height $\cos\alpha$, as on the paper. Two ways with the same difference of height and the same slope are equally long.
:::

For a steep plane the two balls lie in different halves of the cone. From $X$ both tangents on the paper run through the tip or towards it, and one has to take [the *difference* of the two lengths][^steep]. The cut is a [hyperbola](/atom/geo.conics.dandelin-hyperbola). We only state this.

[^steep]: ![steep]
  A steep plane cuts both halves of the cone. There is one ball in each of them.

*How does one see beforehand which curve comes out?* Shift the plane until it passes through the tip. [It then contains no line of the cone, or one, or two](/atom/geo.table.which-cones). These are the directions in which the curve runs away: none for an ellipse, one for a parabola and two for a hyperbola. In the language of the [points at infinity](/read/dev.geo.infinity.height.two-rails), these are the points of the curve on the horizon.

One single cone contains every ellipse, if one does not ask where it lies. But not every hyperbola. In our cone with its right angle the quotient $\frac ca$ is at most $\sqrt2$, so $b \le a$, and the two directions in which a hyperbola runs away never form an angle of more than $90^\circ$ around it.

## Every equation of degree two

Distances and cones lead to equations of degree two. Do they give all such equations? Take $5x^2 + 4xy + 2y^2 = 6$. The mixed term is new. But the part of degree two belongs to a symmetric matrix, and such a matrix has [perpendicular eigenvectors](/read/dev.lin.spectral.symmetric.tilted-ellipse).

:::pause
The matrix is $\begin{pmatrix} 5 & 2 \\ 2 & 2 \end{pmatrix}$. What are its eigenvalues, and which curve is this?
+++
Trace $7$ and determinant $6$, so the eigenvalues are $1$ and $6$. If the axes are turned to the eigenvectors, the equation is $u^2 + 6v^2 = 6$, or $\frac{u^2}6 + v^2 = 1$. This is an ellipse with the half axes $\sqrt6$ and $1$.
:::

So one turns until the mixed term is gone. Then one shifts until as many terms of degree one as possible are gone. What is left can be read off.

:::atom geo.table.by-motion | Every equation of degree two
Let $f$ be a real polynomial of degree two in two variables. After a motion of the plane, the set of all points with $f = 0$ is an ellipse, a hyperbola or a parabola as above, or it is one of these: the empty set, one point, one line, two lines.
:::

The last cases are the cuts through the tip of a cone, except the empty set and two parallel lines. The word *conic* is used for all curves with an equation of degree two.

::drills equations

:::write whole-proof proof | The two balls, from memory
A plane cuts a cone, and two balls in the same half of the cone each touch the cone in a circle and touch the plane, one on each side of the plane. Show without looking back that the sum of the distances to the two points of contact $F_1$ and $F_2$ is the same for all points $X$ of the cut.
+++ hint
Compare two tangents from $X$ to the same ball.
+++ hint
Why does $X$ lie between the two circles of contact?
+++
Let $T_1$ and $T_2$ be the points in which the line of the cone through $X$ touches the first and the second ball. Let the first ball be the one on the side of the tip.

The lines $XF_1$ and $XT_1$ both touch the first ball. Neither length is zero. For if the ball touched the plane in a point of the cone, the plane would touch the cone there, too, and contain the tip. With the centre $Z$ and the radius $\rho$ both lengths are $\sqrt{|X - Z|^2 - \rho^2}$. So $|X - F_1| = |X - T_1|$, and in the same way $|X - F_2| = |X - T_2|$.

The half line from the tip through $X$ crosses the plane only in $X$. The point $T_1$ belongs to the first ball and is on the side of the tip or on the plane. So it does not come after $X$. The point $T_2$ does not come before $X$. So $X$ lies between them, and
$$|X - F_1| + |X - F_2| = |X - T_1| + |X - T_2| = |T_1 - T_2| .$$
A turn about the axis of the cone carries each line of the cone to each other one and keeps both balls. So $|T_1 - T_2|$ is the same for all lines.
:::

:::recall guess
The cut is an ellipse, equally round at both ends. The two balls that touch the plane play the same part, and the reflection that exchanges the two foci carries the cut to itself. This was your guess about the shape of the cut:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two tangents from a point to a ball are equally long. So a distance in the plane can be read off on the cone.
- The two foci are the points in which the balls touch the plane. They were found and not defined.
- If the sum of two distances is known, the difference of their squares gives their difference. So roots disappear.
- The set of all points with a given sum of distances is symmetric, because the reflection that exchanges the foci keeps the sum. For this one needs the whole set, not only a part of it.
:::

## Problems

:::write cut-cylinder proof | A glass of water
A round glass with vertical sides and the inner radius $r$ is tilted by the angle $\varphi$, $0 < \varphi < 90^\circ$. The surface of the water meets only the side of the glass, not the bottom or the rim.

(a) Show with two balls that the edge of the surface is an ellipse.

(b) Find its half axes.
+++ hint
Which balls fit into the glass and touch the side all around? Put one above the surface and one below, and think of the glass as endless.
+++ hint
For (b) the sum of the distances is the distance of two circles on the side of the glass. How far apart are the centres of the balls?
+++
(a) Think of the side of the glass as endless in both directions. A ball of the radius $r$ with its centre on the axis touches the side in a circle. Slide one such ball from above until it touches the plane of the surface, at $F_1$, and another one from below, at $F_2$. Let $X$ be a point of the edge. The vertical line of the side through $X$ (vertical for the glass) touches the balls at $T_1$ and $T_2$. As with the cone, $|X - F_1| = |X - T_1|$ and $|X - F_2| = |X - T_2|$. The balls are on different sides of the plane, so $X$ lies between $T_1$ and $T_2$. The sum of the distances is $|T_1 - T_2|$, which is the distance of the two circles. It is the same for all $X$.

*Conversely*, let $M$ be the point in which the axis meets the plane of the surface. The two balls are equally large, so $M$ is the middle between their centres, and also the middle between $F_1$ and $F_2$, which are the feet of the perpendiculars from the centres to the plane. The distance of $F_1$ and $F_2$ is less than the distance of the centres, because the axis is not parallel to the plane. The distance of the centres is the distance of the two circles, so it is our sum. So the points of the plane with this sum form an ellipse with the middle $M$, and the edge lies on it. Now take any half line in the plane that begins at $M$. On it the distance from the axis grows from $0$ in proportion to the way, and it does grow, since the half line is not on the axis. So it meets the side of the glass exactly once. It also meets the ellipse exactly once, as one sees if one puts its points into the equation. The point of the edge is on the ellipse, so the two points are the same. So the edge is the whole ellipse.

(b) The surface is tilted by $\varphi$ against a plane perpendicular to the axis. The centre of each ball has the distance $r$ from the plane. As the axis has the angle $\varphi$ with the normal of the plane, a centre is $\frac r{\cos\varphi}$ away from $M$ along the axis. So the two circles have the distance $\frac{2r}{\cos\varphi}$, and $a = \frac r{\cos\varphi}$. The foci have the distance $r\tan\varphi$ from $M$. So $b^2 = a^2 - r^2\tan^2\varphi = \frac{r^2(1 - \sin^2\varphi)}{\cos^2\varphi} = r^2$, and $b = r$.

*The short half axis is the radius of the glass, however much one tilts it.*
:::

:::write shadow-of-a-ball proof | The shadow of a ball
A ball with the radius $1$ lies on a table and touches it at $F$. A small lamp stands at the height $H > 0$ above the table, outside the ball. The rays that touch the ball form a cone with its tip at the lamp.

(a) For which $H$ is the edge of the shadow on the table an ellipse, for which a parabola, and for which a branch of a hyperbola?

(b) Where is a focus of this curve?
+++ hint
Which ball touches the cone and the plane of the table?
+++ hint
Let $d$ be the distance of the lamp from the centre of the ball. Express $\sin\alpha$ and the angle between the axis and the vertical by $d$ and $H$.
+++
(b) The ball lies inside the cone, touches it all around, and touches the table at $F$. So it is one of the balls of Dandelin, and $F$ is a focus. *The ball stands on a focus of its own shadow.*

(a) Let $d > 1$ be the distance of the lamp from the centre of the ball. A ray that touches the ball forms a right triangle with the radius, so $\sin\alpha = \frac1d$. The centre has the height $1$, so the unit vector from the lamp to the centre has the part $\frac{H - 1}d$ in the direction straight down. This is $\langle m, n\rangle$. The plane has the distance $H$ from the tip.

So the cut is an ellipse if $\frac{H-1}d > \frac1d$, that is $H > 2$. It is a parabola if $H = 2$. For $0 < H < 2$ we have $\left|\frac{H-1}d\right| < \frac1d$, and the cut with the whole cone is a hyperbola. The two branches lie in different halves of the cone. For the plane meets both halves, no branch contains the tip, and each branch is in one piece. The rays from the lamp that touch the ball fill only the half that contains the ball. A ray that goes down to the table touches the ball above the table, since a tangent at $F$ would be horizontal. So it touches the ball first and then meets the table. So the edge of the shadow is the whole branch in this half, and nothing else.

*Only the height of the lamp counts, compared with the top of the ball.*
:::
