---
id: dev.ana.pieces.mesh.paper-lantern
title: How does the error fall when the pieces shrink?
status: draft
commission: the reading "how-error-falls-with-mesh" of the inquiry "finite-pieces" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.pieces.mesh.paper-lantern/checks/
mathematics: dev.ana.pieces.mesh.paper-lantern/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Take a tin can with the radius $1$ and the height $1$, without its lids. Its surface is $2\pi \approx 6.28$. We cover it with flat triangles whose corners lie on the can. Cut the can into $m$ rings of the same height, mark $n$ evenly spaced points on each circle, always turned by half a step against the circle below, and join neighbours. This gives $2mn$ equal triangles, [like a folded paper lantern][^lantern].

[^lantern]: ![lantern]
  A piece of the lantern, unrolled. H. A. Schwarz found it around 1880. At that time a textbook defined the area of a curved surface by such triangles.

Now let the triangles become smaller and smaller. What happens to the sum of their areas?

| $n$ | $m = n$ | $m = n^2$ | $m = n^3$ |
|---|---|---|---|
| $10$ | $6.88$ | $30.9$ | $303$ |
| $20$ | $6.44$ | $31.4$ | $616$ |
| $40$ | $6.32$ | $31.6$ | $1240$ |

In every column the corners lie on the can, and the triangles come as close to it as one likes. But only in the first one do we find its surface. In the second one the area goes to about $31.6$, five times as much as it should be, and in the third one to infinity.

:::write guess line
Every triangle of the last column is tiny, and its three corners lie on a perfectly smooth surface. What can be wrong with it?
:::

## Three points in a valley

A smaller example shows what happens. Let the surface be a valley, $z = x^2$. At the point $0$ it is level. Choose three points of the plane near to $0$,

$$(-h, 0), \qquad (h, 0), \qquad (0, d) ,$$

with $0 < d < h$, and lay a plane through the three points of the valley above them.

:::pause
How high are the three points of the valley? In which direction does the plane rise, and how steeply?
+++
Their heights are $h^2$, $h^2$ and $0$. Along the line from $(-h, 0)$ to $(h, 0)$ the plane is level, at the height $h^2$. From there it falls to $0$ on the way $d$. So its slope in the direction of $y$ is $-\frac{h^2}d$, and in the direction of $x$ it is $0$.
:::

The two outer points stand high on the two sides of the valley, and [the third one lies at the bottom][^valley], close to the line between them. If $d$ is as large as $h$, the slope of the plane is $h$ and goes to $0$, as it should. If $d = h^2$, the slope is $1$, however small the triangle is. If $d = h^3$, the slope goes to infinity.

[^valley]: ![valley]
  The triangle seen from above. In the valley two corners lie on the slopes at the same height. The third one lies on the bottom, at a distance of only $d$ from their connection.

:::atom ana.pieces.false-small | Do small triangles give the right slopes?
No. On the smooth surface $z = x^2$ there are triangles around the point $0$, as small as one likes, whose planes have the slope $1$ or any greater slope, although the surface is level at $0$.
:::

The lantern does the same. In each of its triangles the third corner stands above the middle of the base, and it lies a little further out, since the base cuts through the can. If the rings are very low, the triangles stand up like the folds of the paper. The *heights* are right. The *slopes* are wrong, and area depends on slopes. That small distances say nothing about slopes is an old experience: [the stairs along a diagonal](/read/dev.ana.exchange.derivative.stairs-and-diagonal) come as close to it as one likes, and are always too long.

## Follow the sides

So which triangles are good? Let $u$ be a smooth function on the plane, $T$ a triangle, and $\ell$ the function of the form $\alpha + \beta x + \gamma y$ that agrees with $u$ at the three corners. We want to compare the slopes of $u$ and $\ell$. Look at the error $e = u - \ell$ along one side only.

:::pause
At both ends of the side $e$ is $0$. What does this say about the slope of $e$ in the direction of the side?
+++
By Rolle's theorem this slope is $0$ at some point $z$ of the side.
:::

From this point one can go to any other point of the triangle, by a way of at most the length $h$ of the longest side. If the second derivatives of $u$ in all directions are at most $M$, the slope of $e$ in *this* direction [changes on the way by at most $Mh$][^level]. So everywhere in the triangle the error of the slope, measured along this side, is at most $Mh$.

[^level]: The function $\ell$ has no second derivatives at all. So $e$ has the same ones as $u$.

The same holds for each of the three sides, however thin the triangle is. Along its sides a triangle is always good. The question is what two sides say about the directions between them. If they are perpendicular, they say everything. [If they have nearly the same direction][^two], or nearly opposite ones, they say almost nothing about the direction across.

[^two]: ![two]
  Two directions, and what they control. On the left every arrow is a small sum of the two. On the right the arrow across needs huge multiples of both.

:::atom ana.pieces.triangle | Heights and slopes on a triangle
Let the longest side of the triangle be $h$, let $\gamma$ be one of its angles, and let the second derivatives of $u$ in $T$ be at most $M$. Then in the whole triangle the heights of $u$ and $\ell$ differ by at most $\frac M4h^2$, and

$$|\nabla u - \nabla\ell| \le \frac{2Mh}{\sin\gamma} .$$
:::

One may choose the angle. So a triangle is dangerous only if *all* its angles have a small sine, and then one of them is close to $180$ degrees and the two others are close to $0$. A thin triangle with a right angle is harmless. It is a flat one like ours in the valley that is not.

Lay your own triangle on a surface. The thin lines join points of the same height.

::live ana-pieces/own-triangle

::drills slope

## A whole region

Now we can answer the question for calculated solutions. A membrane is fixed at the border of a region and carries a load $f$. Its height satisfies $-\Delta u = f$. We cut the region into triangles. Let $V$ be the space of the functions that are $0$ at the border and flat on each triangle. The calculated solution $u_V$ is the one that [answers all questions of $V$ rightly](/read/dev.ana.pieces.best.rope-with-one-corner):

$$\int\nabla u_V \cdot \nabla v = \int fv \quad\text{for all }v \in V .$$

For the unit square, cut into $m \times m$ squares and each of these by a diagonal, one tent at each inner point gives a basis. The [equation of a point $P$](/atom/ana.pieces.eg-squares) contains only its four neighbours. For $f = 1$ and $h = \frac1m$ it is

$$4U_P - (\text{sum of the four neighbours}) = h^2 .$$

:::pause
Take $m = 2$. How many unknown heights are there, and what do they come to?
+++
There is only one inner point, and all its neighbours lie on the border. So $4U = \frac14$ and $U = \frac1{16} = 0.0625$. The true height in the middle is $0.0737$.
:::

How large is the error for a fine cut? We do not have to look at the calculated solution at all. The form $\int\nabla v \cdot \nabla w$ is symmetric. So $u_V$ is the nearest element of $V$, measured by the slopes. It is enough to know *one* good element of $V$, and the calculated one is at least as good. We know one: the function that has the true heights at all corners. On each triangle it is the $\ell$ from above, and its slopes are wrong by at most a constant times $h$, if no triangle is nearly flat.

:::atom ana.pieces.mesh | The error halves with the triangles
Let a region with straight sides be cut into triangles that meet only in whole sides or in corners. Let $h$ be the longest side of all, and let each triangle have an angle whose sine is at least $\sigma > 0$. If the true solution $u$ is continuous up to the border, with the value $0$ there, and has square integrable second derivatives, then

$$\|\nabla(u - u_V)\| \le 13\,\frac h\sigma\,\|D^2u\| ,$$

where $\|w\|$ is the root of the integral of $|w|^2$ over the region.
:::

Here the second derivatives need not be bounded, and that is important. Already for the even load on a square they are not continuous at the corners of the square, where $-\Delta u = 1$ should hold. For $u_{xx}$ is $0$ along the two level sides and $u_{yy}$ along the two upright ones, so both would have to be $0$ at a corner. [Are they at least square integrable?][^quoted] For regions without a corner that points inwards, yes. Here are the errors of the slopes for the square, cut into $m \times m$ small squares with all diagonals in the same direction. For comparison, $\int|\nabla u|^2 \approx 0.0351$.

| $m$ | $2$ | $4$ | $8$ | $16$ | $32$ |
|---|---|---|---|---|---|
| error | $0.140$ | $0.080$ | $0.041$ | $0.021$ | $0.0105$ |

[^quoted]: This is a theorem of its own, which we take from the literature: P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, 1985. If a corner of the region points inwards, the second derivatives may fail to be square integrable, and then one needs smaller triangles there.

Twice as many pieces on each side, half the error, for four times as many unknowns. It is slow, but it works for uneven loads and for every region with straight sides whose corners all point outwards. With smaller triangles there it can also cope with corners that point inwards. For smooth functions on a circle [waves](/read/dev.ana.grid.waves.backward-wheel) are far better, and here they are of little use.

::drills mesh

:::recall guess
What did you suspect about the tiny triangles?
:::

:::write whole-proof proof | A triangle with a right angle
Let $T$ have a right angle at the corner $p$, with the two sides along the unit vectors $a$ and $b$. Let $h$ be the longest side, and let $u$ be twice continuously differentiable near $T$, with $|D^2u(x)(v, w)| \le M|v||w|$ for all $x \in T$ and all vectors $v, w$. Prove that $|\nabla u - \nabla\ell| \le \sqrt2\,Mh$ in $T$, however thin the triangle is.
+++ hint
Look at $e = u - \ell$ along each of the two sides, and use that $a$ and $b$ are perpendicular.
+++
Along the side in the direction $a$ the function $e$ is $0$ at both ends. By Rolle's theorem there is a point $z$ on it with $\partial_ae(z) = 0$.

Let $x \in T$. The segment from $z$ to $x$ lies in $T$ and has at most the length $h$. As $\ell$ has no second derivatives, the derivative of $\partial_ae$ in a direction of length $1$ is at most $M$ in absolute value. So $|\partial_ae(x)| \le Mh$. In the same way $|\partial_be(x)| \le Mh$.

As $a$ and $b$ are perpendicular unit vectors, $|\nabla e(x)|^2 = (\partial_ae(x))^2 + (\partial_be(x))^2 \le 2M^2h^2$.

The angles were used only here. For a right angle nothing depends on the lengths of the two sides.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- That two surfaces are close to each other says nothing about their slopes, and one can still have a far greater area than the other.
- Small triangles are not enough. The plane through three points can have a wrong slope if the triangle is nearly flat, with an angle close to $180$ degrees. Without such triangles the estimate holds. Thin ones with a right angle do no harm.
- A function that is $0$ at both ends of a side has the slope $0$ somewhere between. This small remark carries the whole estimate.
- To estimate a calculated solution one needs only one good function in its space. The calculated one is at least as good.
:::

## Problems

:::write lantern-area proof | The area of the lantern
In the lantern the corners of a triangle are two neighbouring points of one circle and a point of the next circle, above the middle between them. Show that all triangles together have the area
$$2n\sin\frac\pi n\,\sqrt{1 + m^2(1 - \cos\tfrac\pi n)^2} .$$
Find the limit for $m = n$ and for $m = n^2$.
+++ hint
What is the distance from the middle of the base to the axis of the can?
+++
The two neighbouring points stand at the angle $\frac{2\pi}n$ apart on a circle with the radius $1$. So the base has the length $2\sin\frac\pi n$, and its middle has the distance $\cos\frac\pi n$ from the axis. The third corner lies above this direction, with the distance $1$ from the axis and $\frac1m$ higher. So the height of the triangle is $\sqrt{\frac1{m^2} + (1 - \cos\frac\pi n)^2}$. The area of one triangle is $\sin\frac\pi n$ times this. There are $2mn$ of them, and $m\sqrt{\frac1{m^2} + \dots}$ gives the root in the formula.

For $n \to \infty$ we have $2n\sin\frac\pi n \to 2\pi$ and $n^2(1 - \cos\frac\pi n) \to \frac{\pi^2}2$. For $m = n$ the term $m(1 - \cos\frac\pi n)$ goes to $0$, so the limit is $2\pi$. For $m = n^2$ it goes to $\frac{\pi^2}2$, and the limit is $2\pi\sqrt{1 + \frac{\pi^4}4} \approx 31.6$.
:::
