---
id: dev.geo.circles.globe.home-in-four
title: What does a flat map show when the globe turns?
status: draft
commission: the reading "the-globe" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.globe.home-in-four/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.maps.everything-moved, dev.geo.circles.keeps.chain-of-coins]
---

Take a number, say $3$, and compute $\dfrac{1 + z}{1 - z}$. Do it again with the result, and again:

$$3 \ \to\ -2 \ \to\ -\tfrac13 \ \to\ \tfrac12 \ \to\ 3 .$$

After four steps you are home. Try your own number. It is home after four steps, too. (If you meet $1$, go on with $\infty$, and from $\infty$ go to $-1$.)

*Four times the same step and home again, like a thing that is turned by a right angle. Which thing?*

:::write guess line | Write your guess
Compute the way of $0$. Then look for a number that does not move at all. What could be turning here?
:::

::live geo-circles/own-globe

## A globe over the plane

Put a ball of radius $1$ so that the plane cuts it in the equator. The north pole is $N = (0, 0, 1)$. From $N$ draw the line through a point $P \ne N$ of the sphere. It meets the plane in one point $z$. *This is the shadow of $P$, if a lamp stands in the north pole.* The map from $P$ to $z$ is called *stereographic projection*.

:::pause
Let $P = (x, y, t) \ne N$ and $z$ be its shadow, written as a complex number. Find $z$. Where are the shadows of the southern half, of the equator and of points close to $N$?
+++
On the way from $N$ to $P$ the height goes from $1$ to $t$, so it has become smaller by $1 - t$. The plane is reached when it has become smaller by $1$. So one has to go $\frac1{1 - t}$ times as far, and $z = \frac{x + iy}{1 - t}$.

The southern half goes to the inside of the unit circle, the equator to itself. Close to $N$ the shadow is very far away. *So we say that the shadow of $N$ is $\infty$.*
:::

Going back, $|z|^2 = \frac{1 - t^2}{(1 - t)^2} = \frac{1 + t}{1 - t}$ gives $t$, and then $x$ and $y$:

$$P = \frac1{1 + |z|^2}\bigl(2\operatorname{Re}z,\ 2\operatorname{Im}z,\ |z|^2 - 1\bigr) .$$

So every point of the plane with $\infty$ belongs to exactly one point of the sphere. The point $\infty$, which we added to the plane by hand, is a point like all others.

:::pause
The two poles are opposite to each other, with the shadows $0$ and $\infty$. Which shadow has the point opposite to $P$, if $P$ is no pole and has the shadow $z$?
+++
Put $-\frac1{\bar z}$ into the formula. Its absolute value is $\frac1{|z|}$, and $\frac1{1 + 1/|z|^2} = \frac{|z|^2}{1 + |z|^2}$. With $-\frac1{\bar z} = -\frac z{|z|^2}$ one gets $\frac1{1 + |z|^2}\bigl(-2\operatorname{Re}z, -2\operatorname{Im}z, 1 - |z|^2\bigr) = -P$. *So the opposite point has the shadow $-\frac1{\bar z}$.*
:::

::drills shadow

## Circles have round shadows

A plane $\alpha x + \beta y + \gamma t = \delta$ cuts the sphere in a circle, if it comes close enough. What is the shadow of this circle?

:::pause
Put the formula for $P$ into the equation of the plane and multiply by $1 + |z|^2$. What do you recognise?
+++
$2\alpha\operatorname{Re}z + 2\beta\operatorname{Im}z + \gamma(|z|^2 - 1) = \delta(1 + |z|^2)$. This is
$$(\gamma - \delta)|z|^2 - 2\operatorname{Re}(\bar wz) - (\gamma + \delta) = 0$$

with $w = -(\alpha + i\beta)$.
*It is [the equation of circles and lines](/read/dev.geo.circles.vectors.circle-and-line)* with $k = \gamma - \delta$ and $m = -(\gamma + \delta)$. And $|w|^2 - km = \alpha^2 + \beta^2 + \gamma^2 - \delta^2$ is positive exactly if the plane cuts the sphere in more than one point.
:::

[So circles on the sphere have circles and lines as shadows][^globe], and every circle or line is a shadow. A line comes from a circle through $N$. There $k = 0$, so $\gamma = \delta$, and $N$ lies on the plane.

[^globe]: ![globe]
  The globe, cut by the plane in the equator. A circle on it and its shadow, and the four stations of $3$ on one great circle.

:::atom geo.inversion.stereographic | The shadow from the north pole
The map $\varphi(x, y, t) = \frac{x + iy}{1 - t}$ with $\varphi(N) = \infty$ is a bijection from the sphere to the plane with $\infty$. Circles on the sphere go to circles and lines, and every circle or line comes from a circle on the sphere. For $z, w \ne \infty$ the straight distance between the points with the shadows $z$ and $w$ is
$$\frac{2|z - w|}{\sqrt{(1 + |z|^2)(1 + |w|^2)}} ,$$
and that between $N$ and the point with the shadow $z$ is $\frac2{\sqrt{1 + |z|^2}}$.
:::

The map also keeps angles. We shall not need this and do not prove it here.

::drills circles

## The globe turns

Now turn the sphere about an axis through its centre. Each point goes to a new place (if the angle is no multiple of $360^\circ$, only the two ends of the axis stay), and its shadow goes to the shadow of the new place. So a turn gives a map of the plane with $\infty$. *It carries circles and lines to circles and lines.* [So it is fractional linear](/read/dev.geo.circles.maps.everything-moved), perhaps after the mirror $z \mapsto \bar z$.

:::pause
The easiest axis goes through $N$ and the south pole. What does the turn by $\theta$ do with the shadows? What do the shadows do if the axis goes through $i$ and $-i$ (which lie on the equator) and the angle is a right one? Follow $0$.
+++
The first turn turns the plane: $z \mapsto \kappa z$ with $\kappa = \cos\theta + i\sin\theta$.

For the second one, $0$ is the shadow of the south pole. A quarter turn about the axis through $\pm i$ carries the south pole to the equator, to $1$ or $-1$, then to $N$, to the opposite point of the equator, and home. *If it goes to $1$ first, the shadows are $0 \to 1 \to \infty \to -1 \to 0$.* So this turn gives a map with the same values at $0$, $1$ and $\infty$ as $\frac{1 + z}{1 - z}$. It is this map, or it is this map after the mirror $z \mapsto \bar z$. The turn leaves $i$ in its place, and so does $\frac{1 + z}{1 - z}$. After the mirror $i$ would go to $-i$. *So the turn is $\frac{1 + z}{1 - z}$.* The quarter turn in the other direction undoes it.
:::

So this is the thing that turns. The number that does not move is $i$, and also $-i$: from $\frac{1 + z}{1 - z} = z$ follows $z^2 = -1$.

The matrix of $\frac{1 + z}{1 - z}$ has the rows $(1, 1)$ and $(-1, 1)$. We look at all maps with a matrix of this kind,

$$f(z) = \frac{az + b}{-\bar bz + \bar a} \qquad\text{with } |a|^2 + |b|^2 = 1 ,$$

and we claim that they are the turns.

## The formula for the distance does not notice

:::pause
Compute $f(z) - f(w)$ and $1 + |f(z)|^2$ for such a map, if none of the four points is $\infty$. What happens to the distance $\frac{2|z - w|}{\sqrt{(1 + |z|^2)(1 + |w|^2)}}$?
+++
Put $q(z) = -\bar bz + \bar a$. As the determinant is $a\bar a + b\bar b = 1$,
$$f(z) - f(w) = \frac{z - w}{q(z)q(w)} .$$
And $|az + b|^2 + |{-\bar bz} + \bar a|^2 = (|a|^2 + |b|^2)(|z|^2 + 1)$, because the mixed terms $2\operatorname{Re}(az\bar b)$ and $-2\operatorname{Re}(\bar bza)$ cancel. So $1 + |f(z)|^2 = \frac{1 + |z|^2}{|q(z)|^2}$. *In the quotient all factors $|q(z)|$ and $|q(w)|$ cancel, and the distance is the same.*
:::

(So far this holds if neither the two points nor their images are $N$. But the map on the sphere is continuous everywhere, and the other pairs are limits of such pairs. So it holds for all.) So $f$ becomes a map of the sphere that keeps all distances. [Such a map comes from a linear map of the space](/atom/geo.circles.turns.proof) that keeps lengths. This is a turn or a turn with a mirror. Which one is it?

:::pause
Suppose that $f = g \circ g$, where $g$ is a map of the same kind. Why is $f$ then a turn? And how can one find such a $g$? Try the matrix $M + E$, where $M$ is the matrix of $f$ and $E$ the unit matrix.
+++
The linear map of $g$ has the determinant $1$ or $-1$. That of $f$ is its square, so it is $1$, and $f$ is a turn.

Every matrix of size $2$ satisfies $M^2 - (\operatorname{tr}M)M + (\det M)E = 0$. Here $\det M = 1$, so $(M + E)^2 = M^2 + 2M + E = (\operatorname{tr}M + 2)M$. If $a = -1$, then $b = 0$, and $f$ is the identity, which is its own square. In all other cases $\operatorname{tr}M + 2 = 2\operatorname{Re}a + 2 > 0$. *So $(M + E)^2$ is a multiple of $M$ by a number other than $0$, and it gives the same map.* And $M + E$ has the entries $a + 1$, $b$, $-\bar b$, $\bar a + 1$. So it is of the same kind, up to a real factor.
:::

::drills turns

## Every turn is of this kind

Let a turn by $\theta$ be given, about the axis through the points with the shadows $p$ and $-\frac1{\bar p}$.

:::pause
Find a map of our kind that carries $0$ to $p$. Use it to make the given turn out of a turn about the north pole.
+++
Take $a = 1$ and $b = p$, divided by $\sqrt{1 + |p|^2}$. Then $T(z) = \frac{z + p}{-\bar pz + 1}$, and $T(0) = p$, $T(\infty) = -\frac1{\bar p}$. (For $p = \infty$ take $a = 0$ and $b = 1$. Then $T(z) = -\frac1z$ exchanges $0$ and $\infty$.) *Now go back with $T$, turn about the vertical axis by $\theta$ or $-\theta$, and go forward with $T$.* As $T$ is a turn, this is a turn by $\theta$ about the given axis.

The matrix of the turn about the vertical axis has $a = \cos\frac\theta2 + i\sin\frac\theta2$ and $b = 0$. Products of matrices of our kind are of our kind.
:::

:::atom geo.circles.turns | The turns of the sphere
A fractional linear map other than the identity is the shadow of a turn of the sphere if and only if it can be written as $\frac{az + b}{-\bar bz + \bar a}$ with $|a|^2 + |b|^2 = 1$. It is also the same to say that it fixes two points $p$ and $-\frac1{\bar p}$, and in coordinates in which these are $0$ and $\infty$ it is the multiplication by a number with the absolute value $1$.
:::

If a multiplication by $\kappa \ne 0$ has $|\kappa| \ne 1$, then the poles stay, and it pushes all other points from one pole towards the other. This is no turn.

:::pause
The map $\frac{2z + 1}{1 - z}$ is home after six steps. Try it with $0$. Why are then all points home? Is it a turn of our sphere?
+++
$0 \to 1 \to \infty \to -2 \to -1 \to -\frac12 \to 0$. So the map done six times leaves these six points in their places. A fractional linear map that leaves three points in their places is the identity. So all points are home, and not earlier, since $0$ is not.

The fixed points satisfy $2z + 1 = z - z^2$, so $z^2 + z + 1 = 0$. They are $\frac{-1 \pm i\sqrt3}2$, two conjugate numbers with the absolute value $1$. The point opposite to $z$ would be $-\frac1{\bar z} = -z$. But $z$ is not the negative of the other one. *So it is not a turn of this sphere, although it comes home after six steps.*
:::

[What it is, we shall see when we ask which maps come home.](/read/dev.geo.circles.home.five-steps)

:::write whole-proof proof | Why the distances stay
Let $f(z) = \frac{az + b}{-\bar bz + \bar a}$ with $|a|^2 + |b|^2 = 1$. Prove without looking back that $f$ keeps the number $\frac{|z - w|}{\sqrt{(1 + |z|^2)(1 + |w|^2)}}$ for all $z, w \ne \infty$ that do not go to $\infty$. Then show that $f$ is the square of a map of the same kind.
+++ hint
Collect the factors $q(z) = -\bar bz + \bar a$.
+++
The numerator of $f(z) - f(w)$ over the common denominator $q(z)q(w)$ is $(az + b)(-\bar bw + \bar a) - (aw + b)(-\bar bz + \bar a) = (|a|^2 + |b|^2)(z - w) = z - w$. Further $|q(z)|^2(1 + |f(z)|^2) = |{-\bar bz} + \bar a|^2 + |az + b|^2 = |b|^2|z|^2 + |a|^2 + |a|^2|z|^2 + |b|^2 = 1 + |z|^2$, because the mixed terms cancel. So $\frac{|f(z) - f(w)|}{\sqrt{(1 + |f(z)|^2)(1 + |f(w)|^2)}}$ is the old number.

Let $M$ be the matrix of $f$. If $a = -1$, then $f$ is the identity and its own square. Otherwise $M + E$ has the entries $a + 1, b, -\bar b, \bar a + 1$ and is not $0$. Divided by the root of $|a + 1|^2 + |b|^2$ it is of the same kind. From $M^2 = (\operatorname{tr}M)M - E$ follows $(M + E)^2 = (\operatorname{tr}M + 2)M$ with $\operatorname{tr}M + 2 = 2(1 + \operatorname{Re}a) > 0$. So the map of $M + E$, done twice, is $f$.
:::

:::recall guess
$0 \to 1 \to \infty \to -1 \to 0$, and $i$ and $-i$ do not move. A globe is turning about the axis through $i$ and $-i$, by a right angle in each step, and we see its shadow. This was your guess:
:::

The two matrices $M$ and $-M$ give the same turn. Turn the globe about a fixed axis by an angle that grows from $0$ to $360^\circ$, and follow the matrix without a jump, beginning with $E$. For the vertical axis $a = \cos\frac\theta2 + i\sin\frac\theta2$, and in the end $a = -1$. For every axis the matrix goes from $E$ to $-E$ and not back to itself. This is [the beginning of the story of spin](/atom/geo.circles.turns).

You have met such a sphere before: [every shape of a triangle is a number](/read/dev.geo.triangle.sphere.three-darts), and with the right place for the lamp the shapes become a globe with the equilateral triangles at its poles.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a calculation repeats after a few steps, ask what could be turning. For a turn of the globe other than the identity the two fixed points are the shadows of the ends of the axis.
- The plane with $\infty$ is a sphere, and $\infty$ is a point like all others.
- To recognise a turn, first find a formula for the distance and see that it does not change. Then it is a turn, or a turn with a mirror.
- To know that there is no mirror in it, write it as the square of a map that also keeps the distances.
:::

## Problems

:::write third-turn proof | A third of a turn
Find the two fractional linear maps that belong to the turns by $120^\circ$ about the axis through $1$ and $-1$. Where do they carry $0$?
+++ hint
One can choose the matrix so that $\operatorname{Re}a = \cos\frac\theta2$. (With $-M$ one gets the other sign.) What must $a$ and $b$ be so that $1$ stays in its place?
+++
$1$ and $-1$ are the solutions of $f(z) = z$, that is of $-\bar bz^2 + (\bar a - a)z - b = 0$. So the sum of the solutions $0$ gives $a = \bar a$, and the product $-1$ gives $\frac b{\bar b} = -1$. So $a$ is real and $b$ is imaginary. With $a = \cos60^\circ = \frac12$ and $|b| = \frac{\sqrt3}2$ we have $b = \pm\frac{\sqrt3}2i$, and
$$f(z) = \frac{z \pm i\sqrt3}{1 \pm i\sqrt3\,z} .$$
They carry $0$ to $\pm i\sqrt3$. *Check: the sum of $0$, $i\sqrt3$ and $-i\sqrt3$ as points of the sphere must lie on the axis.* The points are $(0, 0, -1)$, $\bigl(0, \frac{\sqrt3}2, \frac12\bigr)$ and $\bigl(0, -\frac{\sqrt3}2, \frac12\bigr)$ with the sum $0$. The choice $a = -\frac12$ gives nothing new, since $M$ and $-M$ belong to the same map.
:::

:::write great proof | Great circles
A *great circle* is cut out of the sphere by a plane through its centre.

(a) Show that a circle in the plane with the centre $c$ and the radius $r$ is the shadow of a great circle exactly if $r^2 = 1 + |c|^2$.

(b) Show that the shadows of two different great circles always meet in two points $z$ and $-\frac1{\bar z}$.
+++ hint
(a) What does $\delta = 0$ mean for $k$ and $m$?
+++
(a) The plane goes through the centre exactly if $\delta = 0$, that is $m = -k$ in the equation $k|z|^2 - 2\operatorname{Re}(\bar wz) + m = 0$. For a circle $\frac mk = |c|^2 - r^2$. So the condition is $|c|^2 - r^2 = -1$.

(b) Two planes through the centre have a line through the centre in common. It meets the sphere in two opposite points, and their shadows are $z$ and $-\frac1{\bar z}$ (or $0$ and $\infty$).
:::

:::write second-pole proof | The lamp in the south pole
Let $\psi(x, y, t) = \frac{x + iy}{1 + t}$ be the shadow if the lamp stands in the south pole $S = (0, 0, -1)$, with $\psi(S) = \infty$.

(a) Show that $\psi(P)$ is the image of $\varphi(P)$ under the inversion in the unit circle.

(b) Conclude that this inversion belongs to the mirror of the sphere in the plane of the equator. Which map of the sphere belongs to $z \mapsto \frac1z$?
+++ hint
Compute $\varphi(P)\,\overline{\psi(P)}$.
+++
(a) If $P$ is no pole, $\varphi(P)\overline{\psi(P)} = \frac{x^2 + y^2}{1 - t^2} = 1$. So $\psi(P) = \frac1{\overline{\varphi(P)}}$, and this is the inversion. For $N$ we have $\varphi = \infty$ and $\psi = 0$, and for $S$ it is the other way round. The inversion exchanges $0$ and $\infty$, too.

(b) The mirror $(x, y, t) \mapsto (x, y, -t)$ carries $P$ to a point $P'$ with $\varphi(P') = \psi(P)$, also if $P$ is a pole. So its shadow is the inversion. $\frac1z$ is this followed by $z \mapsto \bar z$, which is the mirror $(x, y, t) \mapsto (x, -y, t)$. Together $(x, y, t) \mapsto (x, -y, -t)$. *This is the half-turn about the axis through $1$ and $-1$*, and these are the fixed points of $\frac1z$.
:::
