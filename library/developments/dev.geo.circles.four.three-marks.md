---
id: dev.geo.circles.four.three-marks
title: How does a number know that four points lie on a circle?
status: draft
commission: the reading "four-points" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.four.three-marks/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.keeps.chain-of-coins]
---

Do the points $0$, $4$, $3 + 3i$ and $2i$ lie on one circle? One can look for a centre, and $2 + i$ is one.

Do the points $0$, $1 + 2i$, $2 + 4i$ and $4 + 7i$ lie on one line? One can compare the slopes, and they do not.

These are two different calculations, and one must know before which of them to do. *Is there one calculation that tells, for any four different points, whether they lie on one circle or line?* If the answer is yes, a look at three of the points shows which of the two it is.

:::write guess line | Write your guess
Four points have six differences. Which expression in these differences could tell whether the points lie on a circle or a line? What should its value show?
:::

## Three points are never a problem

On a circle or a line everything is hard to see, but there is one line that a number recognises at once. It is the real line: a point $z \ne \infty$ lies on it exactly if $z$ is real. (And $\infty$ lies on it, as on every line.) So we would like to move the figure until the circle in question is the real line.

The maps that we use are the *fractional linear maps*, which are also called *Möbius transformations*,

$$z \mapsto \frac{pz + q}{rz + s} \qquad\text{with } ps - qr \ne 0 .$$

They are maps of the plane with $\infty$. For $r = 0$ we have $s \ne 0$, and $\infty$ stays in its place. For $r \ne 0$ the point $-\frac sr$ goes to $\infty$, and $\infty$ goes to $\frac pr$. Solving $w = \frac{pz + q}{rz + s}$ for $z$ gives $z = \frac{sw - q}{-rw + p}$, so the inverse is a map of the same kind. And one after the other gives again such a map: put the one into the other, and the numbers $p, q, r, s$ are multiplied like matrices, so the new determinant is the product of the old ones and not $0$.

They are made of shifts, of multiplications by a number that is not $0$, and of $z \mapsto \frac1z$.

:::pause
Why does each of these three carry circles and lines to circles and lines?
+++
For shifts and for multiplications, which turn and stretch, it is clear. And $\frac1z$ is the inversion $\frac1{\bar z}$ followed by the mirror in the real line. [Inversions carry circles and lines to circles and lines.](/read/dev.geo.circles.keeps.chain-of-coins)

If $r \ne 0$, then $\frac{pz + q}{rz + s} = \frac pr - \frac{ps - qr}{r}\cdot\frac1{rz + s}$, and if $r = 0$, the map is $\frac psz + \frac qs$ with $p \ne 0$. So three kinds are enough.
:::

:::pause
Let $z_1, z_2, z_3$ be three different points. Find a fractional linear map that sends $z_1$ to $\infty$, $z_2$ to $0$ and $z_3$ to $1$.
+++
For $\infty$ and $0$ one takes $\frac{z - z_2}{z - z_1}$. The value at $z_3$ is $\frac{z_3 - z_2}{z_3 - z_1}$. Divide by it:

$$h(z) = \frac{(z - z_2)(z_3 - z_1)}{(z - z_1)(z_3 - z_2)} .$$

If one of the points is $\infty$, the two factors with it are left out.
:::

There is no other such map. If $g$ were one, then $g \circ h^{-1}$ would be a fractional linear map that leaves $\infty$, $0$ and $1$ in their places. Leaving $\infty$ means $z \mapsto pz + q$, leaving $0$ means $q = 0$, and leaving $1$ means $p = 1$. *A fractional linear map is known from three points.* And the three targets may be any three different points: if $h_A$ sends $a_1, a_2, a_3$ to $\infty, 0, 1$, and $h_B$ does this with $b_1, b_2, b_3$, then $h_B^{-1} \circ h_A$ is the only fractional linear map that sends $a_1$ to $b_1$, $a_2$ to $b_2$ and $a_3$ to $b_3$.

## The fourth point tells

Where does the fourth point $z_4$ go? Its image $h(z_4)$ is one number made of all four points. It is called their *cross ratio*:

$$\operatorname{cr}(z_1, z_2, z_3, z_4) = \frac{(z_4 - z_2)(z_3 - z_1)}{(z_4 - z_1)(z_3 - z_2)} .$$

:::atom geo.projective.mobius-circles | Real means: on one circle
Fractional linear maps carry circles and lines to circles and lines, and they do not change the cross ratio. Four different points lie on one circle or line exactly if their cross ratio is real.
:::

:::pause
You have all that is needed for a proof. The map $h$ sends three of the points to $\infty$, $0$, $1$. Which circles or lines go through these three?
+++
Only a line goes through $\infty$, and only one line goes through $0$ and $1$, the real line. The four points lie on a circle or line exactly if their images do. So they do exactly if $h(z_4)$ lies on the real line.
:::

This also explains why the cross ratio does not change. If $g$ is fractional linear, then $h \circ g^{-1}$ sends $g(z_1), g(z_2), g(z_3)$ to $\infty, 0, 1$. So it is the map that belongs to the new points, and it sends $g(z_4)$ to $h(z_4)$.

Try it. For $0, 4, 3 + 3i, 2i$

$$\frac{(2i - 4)(3 + 3i)}{2i\,(-1 + 3i)} = \frac{-18 - 6i}{-6 - 2i} = 3 .$$

This is real, and we have not looked for a centre. For the other four points one gets $\frac{2(47 - i)}{65}$. This is not real, so they lie neither on a line *nor on a circle*. Here the slopes say the same: from $0$ to $1 + 2i$ and to $2 + 4i$ the slope is $2$ both times, and to $4 + 7i$ it is $\frac74$. So three of the points are on one line, no circle contains them, and the fourth is not on this line. But if no three points are on one line, the slopes do not tell at once whether there is a circle, and the cross ratio does.

:::pause
We have fixed an order of the four points. What if somebody takes them in another order?
+++
The number can change, but not whether it is real. The theorem says so itself, since "they lie on one circle or line" does not speak of an order.

One can also say which numbers occur. Move the points to $\infty, 0, 1, \lambda$. If one exchanges the first two or the last two, the formula gives $\frac1\lambda$, and if one exchanges the two in the middle, it gives $1 - \lambda$. Every order comes from such exchanges of neighbours. So the other orders give only what one gets from $\lambda$ by repeating $1 - \lambda$ and $\frac1\lambda$. (Some orders give the same number. If one exchanges the first two and also the last two, it is $\lambda$ again.)
:::

[What does the number measure?][^angles] Let the four points lie in the plane. The angle of the number $\frac{z_4 - z_2}{z_4 - z_1}$ is the angle by which one turns, at $z_4$, from the direction to $z_1$ to the direction to $z_2$. It has a sign: counterclockwise is positive. The angle of $\frac{z_3 - z_1}{z_3 - z_2}$ is minus the same angle at $z_3$. So the cross ratio is real exactly if both angles, with their signs, agree up to a multiple of $180^\circ$. *This is the old theorem on angles in a circle.* But the number does not ask on which side of the chord a point lies. It needs no cases.

[^angles]: ![angles]
  Two points of a circle see the same chord. Without signs, the angles are equal if both points are on one side of the chord, and if not, they add up to a half turn.

::drills real

## Three marks on a triangle

What is the number good for? Take the triangle with the corners $(0, 0)$, $(6, 0)$, $(0, 6)$, and mark one point on each side: $(2, 0)$, $(3, 3)$ and $(0, 2)$. Draw the circle through each corner and the two marks next to it. The three circles go through one point, $(2, 2)$. Now move the marks.

::live geo-circles/own-marks

As long as no mark lies on a corner, they always have a common point. If a mark goes beyond a corner, the point may leave the triangle, and still it is there. A proof with angles without signs must then be changed, because angles that were added are now subtracted. The cross ratio does not notice, and neither do angles with signs, if one counts them only up to $180^\circ$.

In the figure there are more points than one thinks. The three corners, the three marks and the common point are seven, if the common point is none of the others. [The eighth is $\infty$, which lies on all three side lines.][^cube]

[^cube]: ![cube]
  Eight points and six circles. Each side of the cube stands for a circle or line with four points on it.

:::atom geo.inversion.miquel | The cube of circles
Let $z_1, z_2, z_3, z_4, w_1, w_2, w_3, w_4$ be eight different points of the plane with $\infty$. Suppose that each of the five sets

$$\begin{gathered}
\{z_1, z_2, w_1, w_2\},\quad \{z_2, z_3, w_2, w_3\},\\[2pt]
\{z_3, z_4, w_3, w_4\},\quad \{z_4, z_1, w_4, w_1\},\quad \{z_1, z_2, z_3, z_4\}
\end{gathered}$$

lies on a circle or line. Then $w_1, w_2, w_3, w_4$ do, too.
:::

Think of a cube with the points $z_j$ below and $w_j$ above. If five sides are round, the sixth is round as well.

:::pause
We want to combine the five real numbers so that a sixth one comes out. Each point $z_j$ occurs together with $w_j$ in two of the sides. Which differences should cancel?
+++
The differences $z_j - w_j$, the upright edges of the cube. They occur in no other side than the four at the walls. What must remain are the edges of the floor and of the lid.
:::

For four points write $[a, b; c, d] = \dfrac{(a - c)(b - d)}{(a - d)(b - c)}$. This is a cross ratio of the four points in some order, so it is real exactly if they lie on a circle or line. Then

$$\begin{gathered}
\frac{[z_1, w_2; z_2, w_1]\;[z_3, w_4; z_4, w_3]}{[z_2, w_3; z_3, w_2]\;[z_4, w_1; z_1, w_4]} \\[4pt]
= [z_1, z_3; z_2, z_4]\;[w_1, w_3; w_2, w_4] .
\end{gathered}$$

One only has to write it out. In the numerator of the left side stand the two products $(z_1 - z_2)(w_2 - w_1)$ and $(z_3 - z_4)(w_4 - w_3)$ and all four differences $z_j - w_j$, and in the denominator again all four, with four changes of sign. *They cancel, and the edges of the floor and the lid are left.*

The four walls give real numbers different from $0$. So does the floor. So the number of the lid is real, and this is the theorem. (If one of the points is $\infty$, first move all eight into the plane by a fractional linear map.)

:::pause
How does the triangle fit into the cube? Which six circles are the sides, if $z_1 = \infty$?
+++
Let $a, b, c$ be the corners, $d, e, f$ the marks on $bc$, $ca$, $ab$, and $m$ the second common point of the circles at $a$ and $b$. Suppose that there is one, and that the eight points are different. Next to $\infty$ in the cube are the corners $a$, $b$ and $c$. So $z_1 = \infty$, $z_2 = a$, $z_3 = f$, $z_4 = b$, $w_1 = c$, $w_2 = e$, $w_3 = m$, $w_4 = d$.

The three sides of the cube at $\infty$ are the side lines of the triangle. Two more are the circles through $a, e, f, m$ and $b, f, d, m$. The sixth contains $c, e, m, d$, and this was to be shown: *the third circle goes through $m$, too.*
:::

The theorem speaks of eight different points. Let no mark be a corner. Then $m$ cannot be a corner, since no circle contains three points of a side line. But $m$ can be the mark $d$ or $e$. Then it lies on the third circle anyway, which goes through $d$ and $e$.

The circles at $a$ and $b$ can also touch in $f$, and there is no second common point. This happens for the marks $(3, 0)$, $(5, 1)$ and $(0, 1)$, where the circles at $(0, 0)$ and $(6, 0)$ touch in $(3, 0)$. *Then the third circle goes through $f$.*

:::pause
Why? Stretch the circle at $a$ from the point $f$ until it is the circle at $b$ (with a negative factor, if they touch from outside). This is possible: the mirror at the line of the two centres carries both circles to themselves, so it keeps their only common point $f$. So $f$ lies on this line, and the stretching from $f$ that carries the one centre to the other carries the one radius to the other, too. Where do $a$ and $e$ go?
+++
The point $a$ goes to the second point of the line $ab$ on the new circle, and this is $b$. Let $e$ go to $e'$. Then $e'$ lies on the line $fe$ and on the circle at $b$, and $be'$ is parallel to $ae$. It is not $d$, because $ae$ and $bd$ meet in $c$ and are not parallel.

Now take angles between lines, with signs and up to $180^\circ$. The angle from $ce$ to $cd$ is the one from $be'$ to $bd$. On the circle through $b, f, e', d$ it is equal to the one from $fe'$ to $fd$, and this is the one from $fe$ to $fd$. So $c$ and $f$ see $e$ and $d$ under the same angle, and $c, f, e, d$ lie on a circle or line. As $c, d, e$ do not lie on a line, it is the third circle.
:::

::drills cube

:::write whole-proof proof | One calculation for circles and lines
Show without looking back: for three different points $z_1, z_2, z_3$ there is exactly one fractional linear map that sends them, in this order, to $\infty, 0, 1$. Then show that four different points lie on one circle or line exactly if their cross ratio is real. You may use that inverses and compositions of fractional linear maps are fractional linear, and that these maps carry circles and lines to circles and lines.
+++ hint
For "exactly one" look at the maps that leave $\infty, 0, 1$ in their places.
+++
The map $h(z) = \frac{(z - z_2)(z_3 - z_1)}{(z - z_1)(z_3 - z_2)}$ does it for points of the plane. If a point is $\infty$, leave out its two factors. The determinant is not $0$, because the points are different.

If $g$ does the same, then $f = g \circ h^{-1}$ is fractional linear and leaves $\infty$, $0$, $1$ fixed. From $f(\infty) = \infty$ we get $f(z) = pz + q$, from $f(0) = 0$ we get $q = 0$, and from $f(1) = 1$ we get $p = 1$. So $g = h$.

The cross ratio is $h(z_4)$. It is not $\infty$, because $z_4 \ne z_1$. The map $h$ and its inverse carry circles and lines to circles and lines. So the four points lie on one of them exactly if $\infty, 0, 1, h(z_4)$ do. The only circle or line through $\infty, 0, 1$ is the real line. So this is the case exactly if $h(z_4)$ is real.
:::

:::recall guess
The expression is a quotient of products of two differences each, the cross ratio, in which every point occurs once above and once below. For four different points it is real exactly if they lie on one circle or line. Which of the two it is, three of the points tell. This was your guess:
:::

On a line the cross ratio is an old friend. It is [what a photograph keeps](/read/dev.geo.infinity.cross-ratio.the-car). Here the same expression works with complex numbers, and it keeps something of the whole plane. Next we use the freedom to move three points anywhere for a [ring of beads that always closes](/read/dev.geo.circles.beads.four-in-a-ring).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To recognise a figure, move it to a place where a number recognises it. All circles and lines can be moved to the real line.
- Three different points, in a given order, can be sent to any three different points by exactly one fractional linear map. So the fourth point carries all the information, and this is the cross ratio.
- If a point is sent to infinity, exactly those circles and lines that go through it become lines. What is said about common points can be carried there and back.
- A real number does not ask for cases. If a proof with angles splits into many positions, try numbers, or angles with signs.
:::

## Problems

:::write moving-point proof | A point on a line through zero
For which real numbers $t \ne 0$ does the point $t(1 + i)$ lie on the circle through $1$, $i$ and $-1$? Answer first with the cross ratio and then by looking.
+++ hint
Take $z_1 = 1$, $z_2 = -1$, $z_3 = i$.
+++
With $z_4 = t(1 + i)$ the cross ratio is $\frac{(z_4 + 1)(i - 1)}{(z_4 - 1)(i + 1)}$. Since $\frac{i - 1}{i + 1} = i$, it is real exactly if $\frac{z_4 + 1}{z_4 - 1}$ is purely imaginary. Multiply above and below by $\bar z_4 - 1$: the real part of $(z_4 + 1)(\bar z_4 - 1)$ is $|z_4|^2 - 1$. So the condition is $|z_4| = 1$, that is $2t^2 = 1$ and $t = \pm\frac1{\sqrt2}$.

By looking: the circle through $1, i, -1$ is the unit circle.
:::

:::write mirror-point proof | Mirror images from three points
Let $z_1, z_2, z_3$ be three different points of a circle $K$, and let $z$ be a point that is not on $K$. Show that there is exactly one point $z'$ with $\operatorname{cr}(z_1, z_2, z_3, z') = \overline{\operatorname{cr}(z_1, z_2, z_3, z)}$, and that it is the image of $z$ under the inversion in $K$.
+++ hint
What does the inversion in $K$ do to a cross ratio? It leaves $z_1, z_2, z_3$ in their places.
+++
As $h$ is a bijection of the plane with $\infty$, there is exactly one $z'$ with $h(z') = \overline{h(z)}$.

An inversion has the form $I(z) = g(\bar z)$ with a fractional linear map $g$. The formula shows that the mirror $z \mapsto \bar z$ turns a cross ratio into its conjugate, and $g$ does not change it. So $\operatorname{cr}(I(z_1), I(z_2), I(z_3), I(z)) = \overline{\operatorname{cr}(z_1, z_2, z_3, z)}$. The first three points stay. So $I(z)$ is the point $z'$. (If a value is $\infty$, its conjugate is again $\infty$.) *So the cross ratio knows not only the circle, but also what a mirror image in it is.*
:::

:::write four-lines proof | Four lines and one point
Four lines are given, no two of them parallel and no three through one point. Any three of them form a triangle, and each triangle has a circle through its corners. Show that the four circles have a common point.
+++ hint
Three of the lines form a triangle, and the fourth one makes a mark on each side.
+++
Let $abc$ be the triangle of the first three lines, and let the fourth line meet $bc$, $ca$, $ab$ in $d$, $e$, $f$. These are six different points. The four triangles are $abc$, $aef$, $bfd$ and $cde$.

The circles through $a, e, f$ and through $b, f, d$ have the point $f$ in common. They do not touch there: else, as we have seen above, a stretching from $f$ would carry the first circle to the second, and it would carry $a$ to $b$ and $e$ to $d$, because these are the second points on the lines through $f$. Then $ae$ and $bd$ would be parallel, but they meet in $c$. So there is a second common point $m$.

The point $m$ is not one of the six. If, for example, $m = a$, then the second circle would contain the points $f$, $b$ and $a$ of one line. If $m = e$, it would contain $f$, $d$, $e$ of one line. In the same way for $b$ and $d$. And if $m = c$, then the first circle would contain $a$, $e$, $c$ of one line.

By the theorem of the three marks $c, d, e, m$ lie on a circle or a line. As $c, d, e$ are not on a line, it is the circle of the triangle $cde$.

Now take $aef$ as the first triangle, with the marks $b$ on $af$, $c$ on $ae$ and $d$ on $ef$. The circles at $f$ and at $e$ are those through $f, b, d$ and through $e, c, d$. They have $d$ in common, and also $m$, which is another point. By the theorem $m$ lies on the circle at $a$, through $a, b, c$. *This common point is named after Auguste Miquel, too.*
:::
