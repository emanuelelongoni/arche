---
id: dev.geo.circles.vectors.circle-and-line
title: Why is a circle a vector?
status: draft
commission: the reading "circle-as-vector" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.vectors.circle-and-line/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.keeps.chain-of-coins, dev.geo.circles.number.six-beads-twice]
---

A circle of radius $5$ and a line at the distance $3$ from its centre cross. The cosine of the angle between them is $\frac35$.

For two circles we have [a formula with the two radii and the distance of the centres](/read/dev.geo.circles.number.six-beads-twice). But a line has no radius and no centre. *Still an inversion can turn the line into a circle, and then the formula works.* So there should be one formula that knows both.

:::write guess line | Write your guess
What do a circle and a line have in common on paper, if one writes down their equations? How could one calculate one number from two equations?
:::

## Four numbers

Circles and lines have [one kind of equation](/read/dev.geo.circles.keeps.chain-of-coins):

$$k|z|^2 - 2\operatorname{Re}(\bar wz) + m = 0$$

with real $k, m$ and $|w|^2 - km > 0$.

So a circle is known from $k$, $w$ and $m$. As $w$ has two coordinates, these are four real numbers. *We regard them as a vector $(k, w, m)$ in a space of dimension $4$.*

But the equation may be multiplied by any number except $0$, and it still describes the same figure. We would like to choose one of all these vectors.

:::pause
What happens to $|w|^2 - km$ if one multiplies the equation by $t$? How can one use this to choose $t$? How many choices are left?
+++
It gets the factor $t^2$. As it is positive, one can choose $t$ so that $|w|^2 - km = 1$. Two choices are left, $t$ and $-t$.
:::

From now on we demand $|w|^2 - km = 1$. Then for $k \ne 0$

$$k|z|^2 - 2\operatorname{Re}(\bar wz) + m = k\Bigl(\Bigl|z - \frac wk\Bigr|^2 - \frac1{k^2}\Bigr) .$$

So the figure is the circle with the centre $\frac wk$ and the radius $\frac1{|k|}$. The number $k$ is *one over the radius*, with a sign. One calls it the *curvature*. For $k = 0$ we have a line, and it is not curved. This is the vector of a circle with the centre $a$ and the radius $s$, and that of the line $\operatorname{Re}(\bar uz) = h$ with $|u| = 1$:

$$\Bigl(\frac1s,\ \frac as,\ \frac{|a|^2 - s^2}s\Bigr) \qquad\text{and}\qquad (0,\ u,\ 2h) .$$

:::pause
The vectors $v$ and $-v$ give the same circle. What else can the sign tell? Look at where the left side of the equation is negative.
+++
For $k > 0$ it is negative inside of the circle, and for $-v$ it is negative outside. For a line it is negative on one of its two sides. So the sign can say *on which side of the figure we stand*. We call this side the inside that belongs to $v$. A point $z$ of the plane belongs to it if $k|z|^2 - 2\operatorname{Re}(\bar wz) + m < 0$. For the point $\infty$ the sign of $k$ decides: it is on the inside for $k < 0$, on the outside for $k > 0$, and on the figure for $k = 0$.
:::

::drills vectors

## A product

We have measured our vectors by the number $|w|^2 - km$. It is made of products of two entries each, like the square of a length, although it can also be negative. Such an expression always has a product that belongs to it. One gets it by looking at a sum.

:::pause
Let $q(v) = |w|^2 - km$. Compute $\frac12\bigl(q(v + v') - q(v) - q(v')\bigr)$.
+++
$|w + w'|^2 - |w|^2 - |w'|^2 = 2\operatorname{Re}(w\bar w')$ and $(k + k')(m + m') - km - k'm' = km' + k'm$. So one gets $\operatorname{Re}(w\bar w') - \frac12(km' + k'm)$.
:::

$$\langle v, v'\rangle = \operatorname{Re}(w\bar w') - \tfrac12(km' + k'm) .$$

This is something like the inner product of vectors: it is linear in both places, and $\langle v, v\rangle = q(v)$. But it is not the usual one. The vector $(1, 0, 1)$ has $\langle v, v\rangle = -1$. With $k = x - y$ and $m = -x - y$ one has $-km = x^2 - y^2$. *So there are three squares with a plus and one with a minus.*

Put in two circles with the centres $a, a'$ and the radii $s, s'$:

$$\begin{aligned}
\langle v, v'\rangle &= \frac{2\operatorname{Re}(a\bar a') - (|a'|^2 - s'^2) - (|a|^2 - s^2)}{2ss'} \\[2pt]
&= \frac{s^2 + s'^2 - |a - a'|^2}{2ss'} .
\end{aligned}$$

*This is our number $g$.* We found it by trying, and now it is the product of two vectors. And now a line may take part.

:::pause
Compute the product of the circle around $0$ with the radius $s$ and the line $\operatorname{Re}(\bar uz) = h$. Check the example of the beginning.
+++
The vectors are $\bigl(\frac1s, 0, -s\bigr)$ and $(0, u, 2h)$. The product is $0 - \frac12 \cdot \frac1s \cdot 2h = -\frac hs$. For $s = 5$ and $h = 3$ it is $-\frac35$. With the other sign of one of the vectors it is $\frac35$. *A circle and a line at the distance $h$ have the number $\frac hs$, up to its sign.*
:::

::live geo-circles/own-vectors

:::atom geo.inversion.touching | One product for circles and lines
Let $v$ and $v'$ be vectors of circles or lines with $\langle v, v\rangle = \langle v', v'\rangle = 1$. An inversion, applied to both figures, carries them to figures whose vectors have the same product, if the signs are carried along with the sides. For two circles with $k, k' > 0$ the product is $\dfrac{s^2 + s'^2 - \delta^2}{2ss'}$.
:::

## An inversion is a mirror

Why does an inversion keep the product? In the last reading this was a calculation in which two factors came out. Now one sees it without a calculation.

The inversion in the unit circle [exchanges the first and the last coefficient](/read/dev.geo.circles.keeps.chain-of-coins): it carries the figure of $(k, w, m)$ to that of $(m, w, k)$. The inside goes along: for $\zeta \ne 0$ the left side of the equation is only multiplied by $|\zeta|^2 > 0$, and for the points $0$ and $\infty$, which are exchanged, the signs of $m$ and $k$ decide, which are exchanged, too.

:::pause
Does this exchange change the product? And which vectors does it leave in their places, which ones does it turn round?
+++
The formula $\operatorname{Re}(w\bar w') - \frac12(km' + k'm)$ stays the same if one exchanges $k$ with $m$ and $k'$ with $m'$. So the product is kept.

All vectors with $k = m$ stay. They form a space of dimension $3$. If $(m, w, k) = -(k, w, m)$, then $w = 0$ and $m = -k$. So exactly the multiples of $(1, 0, -1)$ are turned round. The two among them with $|w|^2 - km = 1$ are $\pm(1, 0, -1)$, and these are the two vectors of the unit circle itself. *So the exchange is a reflection: it turns the vector $n = (1, 0, -1)$ of the mirror circle round and leaves all vectors perpendicular to $n$ where they are.*
:::

Perpendicular means here $\langle v, n\rangle = 0$. For two circles this is $g = 0$, a right angle. So the picture is the same as for mirrors in the plane.

For another circle of inversion one shifts and stretches first. A shift by $b$ carries the figure of $(k, w, m)$ to that of $\bigl(k,\ w + kb,\ m + 2\operatorname{Re}(\bar wb) + k|b|^2\bigr)$, and a stretching by $t > 0$ carries it to that of $\bigl(\frac kt,\ w,\ tm\bigr)$. *Both keep the product* (one of the problems asks you to check the shift). If $T$ is the shift and the stretching that carry the circle of inversion to the unit circle, then the inversion is $T$, the exchange, and the way back. So it is a linear map that keeps the product, and it turns the vector $n$ of its own circle round and leaves all vectors perpendicular to $n$ in their places. This is the reflection

$$v \mapsto v - 2\langle v, n\rangle\,n .$$

[The mirror in a line gives the same formula][^line-mirror], with the vector $n$ of the line.

[^line-mirror]: No shift and no stretching carries a line to the unit circle, so one calculates. Let $n = (0, u, 2h)$ with $|u| = 1$, and $d = \langle v, n\rangle = \operatorname{Re}(\bar uw) - kh$. The mirror image of $z$ is $z - 2(\operatorname{Re}(\bar uz) - h)u$. Put this into the equation of $(k, w, m)$. The result is the equation of $(k,\ w - 2du,\ m - 4hd)$, and this is $v - 2dn$.

::drills mirror

## This number is all they have

An inversion keeps $|\langle v, v'\rangle|$. Is this the only thing that it keeps? Or do two circles know something more about each other?

:::atom geo.circles.pairs | One number decides
Let $K_1 \ne K_2$ and $L_1 \ne L_2$ be circles or lines. There is a product of inversions that carries $K_1$ to $L_1$ and $K_2$ to $L_2$ if and only if both pairs have the same number $|\langle v, v'\rangle|$.
:::

One direction we know. For the other one [bring each pair into its simplest form][^three] and compare.

[^three]: ![three]
  Three pairs and their simplest forms: two lines that cross, two parallel lines, two circles with one centre.

- If the two have a common point, send it to infinity. Then both are lines. They cross if there is a second common point, and they are parallel if not.
- If they have no common point, not even $\infty$, a product of inversions gives them one centre. If they are two circles, one inside the other, and the centres are different, [one inversion does it](/read/dev.geo.circles.beads.four-in-a-ring). If each lies outside the other, first invert in one of the two. This circle stays, and the other one goes to its inside. If one of them is a line, first invert in the circle. It stays, and the line becomes a circle inside of it.

:::pause
Take two circles with one centre and the quotient $\rho > 1$ of the radii. The number is $\frac12\bigl(\rho + \frac1\rho\bigr)$. Does it determine $\rho$? Suppose that two such pairs have the same number, but in one of them the first circle is the larger one and in the other the second. Which inversion helps?
+++
For $\rho > 1$ the expression grows with $\rho$, so it determines $\rho$. The inversion in the circle with the same centre and the radius $\sqrt{RR'}$ exchanges the circles with the radii $R$ and $R'$. After this both pairs stand in the same order, and a stretching and a shift carry one to the other. Both are products of inversions: a stretching comes from two circles with one centre, a shift from two parallel lines.
:::

:::pause
Now the two cases of lines. Which number have two lines that cross at the angle $\theta$? Which one have two parallel lines? Why can one be carried to the other if the numbers agree?
+++
For lines $k = k' = 0$, so the product is $\operatorname{Re}(u\bar u') = \pm\cos\theta$. Two lines that cross can be carried to two others with the same angle by a shift, a turn and perhaps a mirror. Turns are products of two mirrors. Two parallel lines have the number $1$, and any two of them can be carried to any two others by a stretching, a turn and a shift. *The distance of parallel lines does not count.*
:::

So for two different circles or lines there is one number, the absolute value of the product, and it says everything that products of inversions keep, if one does not choose sides. It is below $1$ for crossing, $1$ for touching, and above $1$ for figures that are apart.

::drills pairs

:::write whole-proof proof | From an equation to a product
Explain without looking back: how does a circle or line become a vector, what is the product, and why does the inversion in the unit circle keep it? Then compute the product of a circle with the radius $s$ and a line at the distance $h$ from its centre.
+++ hint
Begin with $q(v) = |w|^2 - km$, and look at $q$ of a sum.
+++
A circle or line has an equation $k|z|^2 - 2\operatorname{Re}(\bar wz) + m = 0$ with $|w|^2 - km > 0$. The vector $(k, w, m)$ is determined up to a factor, and if one demands $|w|^2 - km = 1$, up to its sign. The product that belongs to $q(v) = |w|^2 - km$ is $\frac12\bigl(q(v + v') - q(v) - q(v')\bigr)$, that is, $\langle v, v'\rangle = \operatorname{Re}(w\bar w') - \frac12(km' + k'm)$.

If one puts $z = \zeta/|\zeta|^2$ and multiplies by $|\zeta|^2$, the equation becomes $m|\zeta|^2 - 2\operatorname{Re}(\bar w\zeta) + k = 0$. So the image has the vector $(m, w, k)$. Exchanging $k$ with $m$ and $k'$ with $m'$ does not change the product.

A shift keeps the product. So put the centre of the circle at $0$. It has the vector $\bigl(\frac1s, 0, -s\bigr)$. The line is $\operatorname{Re}(\bar uz) = h$ with $|u| = 1$ and has the vector $(0, u, 2h)$. The product is $-\frac12 \cdot \frac1s \cdot 2h = -\frac hs$, and the other choice of a sign gives $\frac hs$.
:::

:::recall guess
Both have an equation with the same four coefficients, and in the equation of a line the first one is $0$. From two equations one gets a number by a product, $\operatorname{Re}(w\bar w') - \frac12(km' + k'm)$. This was your guess:
:::

The space with three plus signs and one minus sign is also the space of events in the theory of relativity, with space and time. There the vectors $v \ne 0$ with $\langle v, v\rangle = 0$ give the directions of light. Here they give the points, if one does not distinguish a vector from its multiples by numbers other than $0$. For $k \ne 0$ one can divide by $k$ and gets $(1, z, |z|^2)$, the point $z$ as a circle with the radius $0$. For $k = 0$ also $w = 0$, and one gets $(0, 0, 1)$, the point $\infty$.

Vectors can do something that circles cannot: one can add them. [This will show us why certain radii are always one over a whole number](/read/dev.geo.circles.radii.never-a-quarter).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a formula has an exception, look for better coordinates. In the coefficients of the equation a line is no exception.
- An expression $q$ made of products of two entries each gives a product of vectors: look at $q(v + v') - q(v) - q(v')$. It need not be positive for this.
- In these coordinates an inversion is a reflection. For the unit circle, what was a calculation with two factors is now an exchange of two entries.
- To show that a number is *all* that is kept, bring every pair to a simplest form and see that the number determines it. For two different circles or lines the number is $|\langle v, v'\rangle|$.
:::

## Problems

:::write perpendicular-to-three proof | One circle for three
(a) Three circles of radius $1$ have the centres $0$, $4$ and $4i$. Find a circle that crosses all three at a right angle.

(b) Let $v_1, v_2, v_3$ be vectors of three circles or lines. Why is there always a vector $d \ne 0$ with $\langle d, v_i\rangle = 0$ for $i = 1, 2, 3$? Why need there not be a circle?
+++ hint
(a) Two circles cross at a right angle if $\delta^2 = s^2 + s'^2$. (b) How many equations for how many unknowns?
+++
(a) Let $a$ be the centre and $s$ the radius. We need $|a - c|^2 = s^2 + 1$ for $c = 0, 4, 4i$. So $a$ has the same distance $\delta$ from all three centres. From $|a|^2 = |a - 4|^2$ we get $\operatorname{Re}a = 2$, and from $|a|^2 = |a - 4i|^2$ we get $\operatorname{Im}a = 2$. So $a = 2 + 2i$ with $\delta^2 = 8$, and $s^2 = \delta^2 - 1 = 7$. The radius is $\sqrt7$.

(b) These are three linear equations for the four entries of $d$. So there is a solution other than $0$. It belongs to a circle or a line only if $\langle d, d\rangle > 0$. In our space there are also vectors with $\langle d, d\rangle \le 0$. For example take three circles of radius $\frac32$ with the centres $0$, $1$ and $i$. As in (a) the centre would have to be $\frac{1 + i}2$ with $\delta^2 = \frac12$, and then $s^2 = \frac12 - \frac94 < 0$. No line does it either: a line that crosses a circle at a right angle goes through its centre, and $0$, $1$, $i$ do not lie on one line. *There is a vector, but no circle and no line.*
:::

:::write shift proof | A shift keeps the product
Show that a shift by $b$ carries the figure of $(k, w, m)$ to that of $(k,\ w + kb,\ m + 2\operatorname{Re}(\bar wb) + k|b|^2)$, and that it keeps $\langle v, v\rangle$. Why does it then also keep the product of two different vectors?
+++ hint
A point $\zeta$ lies on the shifted figure if $\zeta - b$ lies on the old one.
+++
Put $z = \zeta - b$ in the equation. We have $|\zeta - b|^2 = |\zeta|^2 - 2\operatorname{Re}(\bar b\zeta) + |b|^2$ and $\operatorname{Re}(\bar w(\zeta - b)) = \operatorname{Re}(\bar w\zeta) - \operatorname{Re}(\bar wb)$. Together $k|\zeta|^2 - 2\operatorname{Re}\bigl(\overline{(w + kb)}\zeta\bigr) + m + 2\operatorname{Re}(\bar wb) + k|b|^2 = 0$.

The new value of $q(v) = |w|^2 - km$ is $|w + kb|^2 - k\bigl(m + 2\operatorname{Re}(\bar wb) + k|b|^2\bigr) = |w|^2 + 2k\operatorname{Re}(\bar wb) + k^2|b|^2 - km - 2k\operatorname{Re}(\bar wb) - k^2|b|^2 = |w|^2 - km$.

The map $v \mapsto v'$ is linear and keeps $q(v) = \langle v, v\rangle$ for all vectors. The product is $\frac12\bigl(q(v + v') - q(v) - q(v')\bigr)$, so it is kept as well.
:::

:::write pencil proof | All circles through two points
(a) Find the vectors of all circles and lines through $1$ and $-1$.

(b) Find the vectors of all circles and lines that are perpendicular to all of these.

(c) Which circles are the ones in (b)? Which two points are mirror images in all of them?
+++ hint
(a) Put $z = 1$ and $z = -1$ in the equation.
+++
(a) $k - 2\operatorname{Re}w + m = 0$ and $k + 2\operatorname{Re}w + m = 0$ give $\operatorname{Re}w = 0$ and $m = -k$. With $w = iy$ the condition $|w|^2 - km = 1$ is $y^2 + k^2 = 1$. So the vectors are $(\cos t, i\sin t, -\cos t)$. They lie in a plane, and for $\cos t = 0$ one has the real line.

(b) $\langle(k, w, m), (\cos t, i\sin t, -\cos t)\rangle = \sin t\operatorname{Im}w - \frac12(m - k)\cos t$. This is $0$ for all $t$ exactly if $\operatorname{Im}w = 0$ and $m = k$. So the vectors are $(k, w, k)$ with real $w$ and $w^2 - k^2 = 1$.

(c) For $k \ne 0$ it is the circle with the centre $\frac wk$ on the real line and the radius $\frac1{|k|}$, and for $k = 0$ it is the imaginary line. For $k \ne 0$ the centre $a$ satisfies $a^2 - s^2 = \frac{w^2 - 1}{k^2} = 1$, so $(1 - a)(-1 - a) = a^2 - 1 = s^2$, and $1$ and $-1$ are mirror images in the circle. In the imaginary line they are mirror images in the usual sense. So they are in all of these figures.

There is no other such pair. Look only at the two circles with the centres $a = \pm\sqrt2$ and the radius $1$. A pair $z, z'$ for both does not contain $\infty$, since the mirror image of $\infty$ is the centre, and the centres are different. So $(z' - a)(\bar z - a) = 1$ for both $a$. The difference of the two equations gives $z' + \bar z = 0$. Then $z'\bar z + 2 = 1$ becomes $\bar z^2 = 1$, so $z = \pm1$ and $z' = -z$. *These are the circles that get one centre if one of the two points goes to infinity.*
:::
