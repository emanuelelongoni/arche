---
id: dev.ana.optimisation.convex.road-and-land
title: When is a lowest point nearby the lowest of all?
status: draft
commission: the reading "when-local-minimum-global" of the inquiry "second-order" in docs/proposals/levels, lane c1 of docs/proposals/coverage/README.md
checks: dev.ana.optimisation.convex.road-and-land/checks/
mathematics: dev.ana.optimisation.convex.road-and-land/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You walk along a road without an end. At one place, and only there, the road is level, and at this place it has a hollow. Then you know without walking any farther that there is no lower place on the whole road.

Now leave the road for a wide country. It, too, is level at one place only, and at this place there is a hollow. All around, the ground rises.

:::write guess line
Is this the lowest place of the country? What would you say to somebody who doubts it?
:::

## On the road

Let us first be sure about the road. Let $f$ be a differentiable function on the line, with $f'(a) = 0$ and $f'(x) \ne 0$ for all other $x$. In a hollow at $a$ the road rises on both sides.

:::pause
Suppose that there is a lower place $b$, to the right of $a$. Close to $a$ the road goes up. What must happen somewhere between $a$ and $b$?
+++
On its way from $a$ to $b$ the road first goes up and in the end is lower than at the beginning. So its highest point between $a$ and $b$ is not at one of the ends. At this highest point [the slope is $0$][^inside]. But this is a second level place, and there is none.
:::

[^inside]: If $f$ has its largest value on an interval at an inner point and has a slope there, the slope is $0$. [What does the sign of a slope say?](/read/dev.ana.deriv.sign.under-your-feet)

Between two depths of a road there is a summit. This is the thought. In a country, somebody might say, there is a *pass* between two depths, and a pass is level, too. So it should work in the same way.

## In the country

Look at the country with the height

$$f(x, y) = x^2 + y^2(1 - x)^3 .$$

:::pause
Find all level places. Is there a hollow at $(0, 0)$? Then calculate $f(5, 1)$.
+++
$f_y = 2y(1 - x)^3$ and $f_x = 2x - 3y^2(1 - x)^2$. The first is $0$ if $y = 0$ or $x = 1$. For $x = 1$ we have $f_x = 2$, which is not $0$. For $y = 0$ we have $f_x = 2x$, so $x = 0$. The only level place is $(0, 0)$.

The second derivatives there are $f_{xx} = 2$, $f_{xy} = 0$ and $f_{yy} = 2$. So the form is $2s^2 + 2t^2$, [positive in every direction][^test], and there is a hollow.

And $f(5, 1) = 25 - 64 = -39$. This place is far lower.
:::

[^test]: [What does the second derivative decide?](/read/dev.ana.linearise.critical.every-direction-up)

So the answer is no. One level place, a hollow, and still there are lower places. One may even go down without end: along $x = 2$ the height is $4 - y^2$.

:::atom ana.optimisation.false-only-critical | The only level place
Let $f$ be a continuously differentiable function on the plane with exactly one level place, and let $f$ have a strict local minimum there. Then this is the least value of $f$ on the plane.
:::

This sentence sounds right, and it is false. Where is the pass that somebody has promised us? Water rises in the hollow. It must run over at some height. We would expect it to run over at a pass.

:::pause
How high can the water stand in the hollow before it runs off to places like $(5, 1)$? To get there one must cross the line $x = 1$. How high is the ground there? And for a given $x$ between $0$ and $1$, how high must one climb if one may go as far away in the direction of $y$ as one likes?
+++
On the line $x = 1$ the height is $1$ everywhere. So every way out rises at least to $1$.

Is $1$ enough? Directly to the left of the line the ground is lower than $1$. So one can go far out beside the line and stay below $1$, if one keeps closer and closer to it. Then one crosses. At $x = 1 + d$ the height is $(1 + d)^2 - y^2d^3$. For a large $y$ this is less than $1$ already for a small $d$, and before that it is only a little above $1$. So the [way out][^way] becomes lower and lower, the farther away one crosses.
:::

[^way]: ![way]
  The strong lines have the height $1$: the straight line $x = 1$, and on both sides of it curves that come closer and closer to it. Between the straight line and the curves on its right the ground is higher than $1$.

But nobody gets by with $1$ exactly. On the line $x = 1$ we have $f_x = 2$, so directly to the right of each of its points the ground is higher than $1$. There is a wall of ground on the right of the line. It becomes thinner and lower, and it never ends. The best crossing would lie at infinity. *The pass exists, but it is infinitely far away.* On the road this cannot happen, for between two places of a road there is only a bounded piece.

::live ana-optimisation/way-out

::drills country

## A shape without surprises

If one level place is not enough, what is? We need something that speaks about the whole country, and not only about small steps. On the way to a lower place $b$ the ground should not first go up and then down again. So let us demand it for all pairs of points: between two places the ground is never above [the straight line between them][^chord].

[^chord]: ![chord]
  Between two points of the graph the function stays below the straight line, or on it.

A real function $f$ on a [convex set][^convexset] is called *convex* if for all points $x$ and $y$ of the set

$$f((1 - t)x + ty) \le (1 - t)f(x) + tf(y)$$

for $0 \le t \le 1$.

[^convexset]: A set that contains with any two points the whole segment between them. [What lies between two points, and between many?](/read/dev.geo.between.hull.the-dog-is-home)

No derivative appears here. So a convex function may have edges, like $|x|$.

:::write lowest proof | Nearby is everywhere
Let $f$ be a convex function on a convex set $C$ in $\mathbb R^n$, and let $a$ be a point of $C$ with $f(a) \le f(x)$ for all $x$ in $C$ that are close enough to $a$. Show that $f(a) \le f(b)$ for every $b$ in $C$. Show also that the points at which $f$ is least form a convex set.
+++ hint
Go from $a$ only a very small part of the way to $b$.
+++
Suppose $f(b) < f(a)$. For $0 < t \le 1$ we have $f((1 - t)a + tb) \le (1 - t)f(a) + tf(b) < f(a)$. For small $t$ the point $(1 - t)a + tb$ is as close to $a$ as we like. So near $a$ there are lower places, which contradicts the assumption.

If $f$ has its least value $m$ at $x$ and at $y$, then $f((1 - t)x + ty) \le (1 - t)m + tm = m$. It cannot be less than $m$, so it is $m$.
:::

A lower place anywhere in the country can be felt at once: the ground goes down in its direction, from the first step. This is why one can walk down to the lowest place of a convex landscape without a map.

One warning. We have not shown that there *is* a lowest place. The function $e^x$ is convex and has none. If there is one, there may be many: a flat valley floor is allowed.

## How to recognise it

For a function of one variable that is twice differentiable, convex means that the slope never falls, that is, $f'' \ge 0$. For several variables we need nothing new. The definition speaks only about two points and the segment between them. So look at $f$ along straight lines:

$$\varphi(t) = f(x + th) .$$

:::pause
Why is $f$ convex exactly if all these functions $\varphi$ are convex, for all $x$ in the set and all directions $h$? What is $\varphi''(t)$?
+++
Take two points of the set. They lie on one line, and the inequality for $f$ between them is the inequality for $\varphi$ between two values of $t$. So one is true for all pairs exactly if the other is.

By the chain rule $\varphi'(t) = Df(x + th)h$ and $\varphi''(t) = D^2f(x + th)(h, h)$.
:::

:::atom ana.optimisation.convex-second | Convex, by the second derivative
Let $f$ be a real function on an open convex set $U$ in $\mathbb R^n$, let $f$ be differentiable, and let $Df$ be differentiable at every point of $U$. Then $f$ is convex if and only if

$$D^2f(x)(h, h) \ge 0$$

for all $x$ in $U$ and all $h$.
:::

Compare this with the test at a level place. There the form had to be positive at *one* point, and we learned something about the neighbourhood. Here it may be $0$, but we ask at *every* point, and we learn something about the whole.

:::pause
The function $xy$ is a straight line in $x$ for each fixed $y$, and a straight line in $y$ for each fixed $x$. So it is convex in $x$ and convex in $y$. Is it convex?
+++
No. Its form is $2st$, which is negative for $(1, -1)$. Along the line $(t, -t)$ the function is $-t^2$. To look along the axes is not enough. One must look in all directions.
:::

And our country? Its form at $(0, 0)$ is positive. But $f_{yy} = 2(1 - x)^3$ is negative for $x > 1$. There the country is bent the other way.

::drills recognise

## Three villages and a well

Often one need not calculate a second derivative at all. Convex functions can be built from other ones.

- If $f$ and $g$ are convex, so are $f + g$ and $cf$ for $c \ge 0$. One adds two inequalities.
- If $f$ and $g$ are convex, so is the larger of the two at each point.
- A convex function of $Ax + b$, with a matrix $A$, is a convex function of $x$, for straight lines go to straight lines or to points.
- The distance $|x - p|$ from a fixed point is convex.

:::pause
Prove the last one.
+++
With $z = (1 - t)x + ty$ we have $z - p = (1 - t)(x - p) + t(y - p)$. By the triangle inequality $|z - p| \le (1 - t)|x - p| + t|y - p|$.
:::

Now three villages $p$, $q$ and $r$, not on one line, want to dig one well together. From the well a straight pipe goes to each village. The three pipes together should be as short as possible. So we look for the least value of

$$L(x) = |x - p| + |x - q| + |x - r| .$$

It is a sum of three convex functions, so it is convex. Without a single calculation we know that no false solution can deceive us: a place that cannot be improved nearby cannot be improved at all.

Let us find it. The function $|x - p|$ has at $x \ne p$ the derivative $h \mapsto \langle u, h\rangle$, where $u = \frac{x - p}{|x - p|}$ is the vector of length $1$ that points from $p$ to $x$. If the well is not in a village, $L$ has a derivative there, and the place is level exactly if the three vectors of length $1$ add up to $0$. For a convex function a level place $a$ is a lowest one. If there were a lower place $b$, then along the segment from $a$ to $b$ the function would lie below a falling straight line, and its slope at $a$ in this direction would be negative.

:::pause
Three vectors of length $1$ in the plane have the sum $0$. Which angles are between them?
+++
From $u + v = -w$ we get $|u + v|^2 = 1$, so $2 + 2\langle u, v\rangle = 1$, and $\langle u, v\rangle = -\frac12$. This is the cosine of $120$ degrees. The same holds for the other pairs.
:::

So the well is where [the three pipes meet at angles of $120$ degrees][^well]. One can feel it with three strings that are tied together at one knot and pulled with equal forces. If the knot is at rest, it is at the well. We need a convex function to be sure that there is no better place far away from the knot.

[^well]: ![well]
  Three equal pulls in balance. No other place has shorter pipes.

There is not always such a point. If the angle of the triangle at $p$ is $120$ degrees or more, the village $p$ is itself the best place. There $L$ has no derivative, but convexity does not need one.

:::write village proof | A well in the village
Let $v$ and $w$ be the vectors of length $1$ that point from $p$ to $q$ and from $p$ to $r$. Let the angle between them be at least $120$ degrees, that is, $\langle v, w\rangle \le -\frac12$. Show that $L(p) \le L(x)$ for all $x$.
+++ hint
For each vector $y$ we have $|y| \ge \langle y, e\rangle$ if $|e| \le 1$. How long is $v + w$?
+++
We have $|v + w|^2 = 2 + 2\langle v, w\rangle \le 1$. Let $h = x - p$. Then
$$\begin{aligned}|x - q| = |q - p - h| &\ge \langle q - p - h, v\rangle \\ &= |q - p| - \langle h, v\rangle ,\end{aligned}$$
and in the same way $|x - r| \ge |r - p| - \langle h, w\rangle$. And $|x - p| = |h| \ge \langle h, v + w\rangle$, since $|v + w| \le 1$. We add the three lines. The products with $h$ cancel, and
$$L(x) \ge |q - p| + |r - p| = L(p) .$$
:::

If all angles are less than $120$ degrees, there is a point inside from which one sees each side under this angle. We only mention this.

:::note
*Where this is used.* The [sum of the squares of the errors][^errors] of a line through measured points is a convex function of the coefficients. So the equations for the best line have no false solutions. With conditions that are convex as well, [prices](/read/dev.ana.contract.lagrange.price-of-a-fence) prove that a point is the best one.
:::

[^errors]: [Which solution is best when none exists?](/read/dev.lin.nearest.best.three-points)

::drills build

::live ana-optimisation/three-villages

## From memory

:::recall guess
On a road, the only level place is the lowest one if there is a hollow. In a country this need not be so. For a convex function, a lowest place nearby is the lowest of all.
:::

:::note
*One segment is enough.* In the proof for the road and in the proof for convex functions one goes from $a$ straight to a lower place $b$. What does one find on the way in the first proof? What in the second? Why does the first proof fail in a country?
:::

:::write whole-proof proof | The second derivative and the shape
Let $f$ be a real function on an open convex set $U$ of $\mathbb R^n$ such that $Df$ exists and is differentiable at every point. Suppose that $D^2f(x)(h, h) \ge 0$ for all $x$ in $U$ and all $h$. Show that $f$ is convex. You may use that a function of one variable whose second derivative is never negative is convex.
+++ hint
Take two points, and walk from the one to the other.
+++
Let $x$ and $y$ be points of $U$, and let $h = y - x$. The points $x + th$ with $0 \le t \le 1$ lie in $U$, and since $U$ is open, this is so for some $t$ a little beyond both ends as well. Let $\varphi(t) = f(x + th)$ on this open interval. By the chain rule $\varphi''(t) = D^2f(x + th)(h, h) \ge 0$. So $\varphi$ is convex, and
$$\varphi(t) \le (1 - t)\varphi(0) + t\varphi(1) \quad\text{for } 0 \le t \le 1 .$$
This is the inequality for $f$, since $\varphi(t) = f((1 - t)x + ty)$, $\varphi(0) = f(x)$ and $\varphi(1) = f(y)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a line, two depths have a summit between them. In the plane, the pass between two depths may be infinitely far away.
- In a convex landscape no lower place can hide far away. The proof goes one small step towards a supposed better place.
- A function is convex if its second derivative is nowhere negative in any direction. Looking along the axes is not enough.
- Sums and largest values of convex functions are convex, and so are distances. No derivative is needed.
- Convexity does not say that there is a lowest place.
:::

## Problems

:::write strict proof | When there is only one
Call $f$ *strictly convex* if for $x \ne y$ and $0 < t < 1$ we even have $f((1 - t)x + ty) < (1 - t)f(x) + tf(y)$.

1. Show that a strictly convex function has its least value at one point at most.
2. Is $|x - p|$ strictly convex on the plane? And $|x - p|^2$?
3. Four villages lie at the corners of a square. Where should the well be, if the sum of the four distances is to be as small as possible? Show that there is only one such place.
+++ hint
For the third part pair the villages.
+++
1. If $f$ had its least value $m$ at two points, it would be less than $m$ in the middle.
2. The distance is not: on a ray from $p$ it grows like a straight line. Its square is: with $u = x - p$ and $v = y - p$ the difference of the two sides is $(1 - t)|u|^2 + t|v|^2 - |(1 - t)u + tv|^2 = t(1 - t)|u - v|^2$, and this is positive for $u \ne v$.
3. Let $p$ and $r$ be opposite corners. Then $|x - p| + |x - r| \ge |p - r|$, with equality exactly if $x$ is on the diagonal between them. The same holds for the other pair. So the sum is at least the length of both diagonals together, with equality exactly if $x$ is on both, that is, in the middle.
:::

:::write jensen proof | Many points at once
Let $f$ be a convex function on a convex set $C$, let $x_1, \dots, x_k$ be points of $C$, and let $t_1, \dots, t_k \ge 0$ be weights with the sum $1$. Show that $f(t_1x_1 + \dots + t_kx_k) \le t_1f(x_1) + \dots + t_kf(x_k)$. Apply it to $-\ln$ on the positive numbers, and deduce that $\sqrt[3]{abc} \le \frac{a + b + c}3$ for positive numbers.
+++ hint
Go from $k - 1$ points to $k$. If $t_k < 1$, what are the weights of the first $k - 1$ points among themselves?
+++
For $k = 1$ there is nothing to show. Let the claim be true for $k - 1$ points. If $t_k = 1$, all other weights are $0$, and both sides are $f(x_k)$. Otherwise let $s = 1 - t_k > 0$ and $z = \frac{t_1}sx_1 + \dots + \frac{t_{k-1}}sx_{k-1}$. These weights have the sum $1$, so $z$ is in $C$, and $f(z) \le \frac{t_1}sf(x_1) + \dots + \frac{t_{k-1}}sf(x_{k-1})$. The point in question is $sz + t_kx_k$. So $f(sz + t_kx_k) \le sf(z) + t_kf(x_k)$, and this gives the claim.

The function $-\ln$ has the second derivative $\frac1{x^2} > 0$, so it is convex. With the weights $\frac13$ we get $-\ln\frac{a + b + c}3 \le -\frac13(\ln a + \ln b + \ln c) = -\ln\sqrt[3]{abc}$. As $\ln$ goes strictly up, this is the inequality.
:::

The pits, passes and peaks of a landscape do not appear at will. The next page [counts them](/read/dev.top.morse.heights.seven-summits).
