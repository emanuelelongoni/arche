---
id: dev.ana.flux.region.wheel-that-knows
title: What does a walk round a field know about its inside?
status: draft
commission: the reading "what-loop-surrounds" of the inquiry "flux" in docs/proposals/levels
checks: dev.ana.flux.region.wheel-that-knows/checks/
mathematics: dev.ana.flux.region.wheel-that-knows/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

There is an old instrument with two arms, a pin and a small wheel. You put it on a map. You lead the pin once round the shore of a lake, and then you look at the wheel. It shows the area of the lake.

The pin has never been inside the lake. It has only seen the shore.

:::write guess line
How can the wheel know how much water there is in the middle?
:::

::live ana-flux/planimeter

## Round a small rectangle

We know the [work of a field along a way](/read/dev.ana.flux.work.wind-owes-nothing). For a field $F = (P, Q)$ in the plane and a way $\gamma(t) = (x(t), y(t))$ one also writes

$$\int_\gamma P\,dx + Q\,dy = \int_a^b\bigl(P(\gamma(t))\,x'(t) + Q(\gamma(t))\,y'(t)\bigr)\,dt .$$

On a closed way it is $0$ if the field is the slope of a hill. If not, how much is it? Let us begin with the simplest closed way, the border of a rectangle, counterclockwise.

:::pause
Let $R$ be the rectangle $a \le x \le b$, $c \le y \le d$, and let $P$ and $Q$ have continuous partial derivatives near $R$. The two vertical sides give $\int_c^d(Q(b, y) - Q(a, y))\,dy$. Write this as an integral over $R$. What do the horizontal sides give?
+++
By the fundamental theorem $Q(b, y) - Q(a, y) = \int_a^b\frac{\partial Q}{\partial x}(x, y)\,dx$. So the vertical sides give $\int_R\frac{\partial Q}{\partial x}$.

The lower side is walked to the right and the upper one to the left. They give $\int_a^b(P(x, c) - P(x, d))\,dx = -\int_R\frac{\partial P}{\partial y}$.
:::

Together this is

$$\int_{\partial R}P\,dx + Q\,dy = \int_R\left(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\right)dx\,dy .$$

The function $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ is called the **curl** of the field. It is the difference that must be $0$ if the field has a hill. Now we see what it means if it is not $0$: it is the work round a small rectangle at this place, divided by the area. If one puts a small paddle wheel there, it tells how strongly the field turns it.

::drills small

## Neighbours cancel

Now put many rectangles side by side, and go round each of them counterclockwise. What is the sum of all these works?

::live ana-flux/cells

[An inner side][^cancel] belongs to two rectangles. For the one it is walked upwards, for the other one downwards. So its two works cancel. What remains is the outer border.

[^cancel]: ![cancel]
  The side in the middle is walked in both directions. Only the outer border is left.

This is the whole secret. *The sum of all small circulations inside is the work round the border.* It holds for every region that consists of rectangles, and it needs no calculation.

:::pause
Does it also hold if the region has a hole? In which direction must one then walk round the hole?
+++
Yes. The sides at the hole are not cancelled, because there is no neighbour. For a rectangle beside the hole this side is walked such that the rectangle lies on the left. So one walks round the hole clockwise. In both cases the region is on the left.
:::

## Curved shores

A lake is not made of rectangles. But we can use the calculation for the rectangle again.

:::pause
Let $D$ lie [between two graphs][^graphs]: $a \le x \le b$ and $g(x) \le y \le h(x)$. Show that the part with $P$ is right: $\int_{\partial D}P\,dx = -\int_D\frac{\partial P}{\partial y}\,dx\,dy$.
+++
On the vertical sides $x$ is constant, so they give nothing. The lower graph is walked to the right and the upper one to the left. So
$$\begin{aligned}\int_{\partial D}P\,dx &= \int_a^b\bigl(P(x, g(x)) - P(x, h(x))\bigr)\,dx \\[2pt] &= -\int_a^b\int_{g(x)}^{h(x)}\frac{\partial P}{\partial y}\,dy\,dx .\end{aligned}$$
:::

[^graphs]: ![graphs]
  The lower border is walked to the right, the upper one to the left.

In the same way one gets the part with $Q$ for a region between two graphs over the $y$ axis. A disc and a triangle are of both kinds. And most lakes can be cut into finitely many pieces that are of both kinds; along the cuts neighbours cancel.

It holds for every shore that does not cross itself, however it winds. The proof uses another idea. For each point $\zeta$ inside there is a small whirl around $\zeta$, and [its work on the whole shore is the same](/read/dev.ana.flux.work.wind-owes-nothing), wherever $\zeta$ lies inside. A field is a sum of such whirls, one for each place, each as strong as the curl there, plus the slope of a hill. The hill gives nothing.

:::atom ana.flux.region | The border knows the sum
Let $\gamma$ be a closed way in the plane that consists of finitely many smooth pieces and does not cross itself. Let $D$ be its inside, and let $D$ lie on the left of the way. If $P$ and $Q$ are smooth on an open set that contains $D$ and the way, then
$$\int_\gamma P\,dx + Q\,dy = \int_D\left(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\right)dx\,dy .$$
:::

This is the theorem of Green. On a line the same sentence is the fundamental theorem: the sum of the slope inside is the difference of the values at the two ends.

## An area from its border

Which field has the curl $1$ everywhere? For instance $(0, x)$, or $(-y, 0)$, or the mean of both, $\frac12(-y, x)$. So

$$\text{area of }D = \int_\gamma x\,dy = -\int_\gamma y\,dx = \frac12\int_\gamma(x\,dy - y\,dx) .$$

:::pause
Calculate the area inside the ellipse $\gamma(t) = (a\cos t, b\sin t)$. Then explain what $\frac12(x\,dy - y\,dx)$ is for a small step, seen from the origin.
+++
The third formula gives $\frac12\int_0^{2\pi}(a\cos t \cdot b\cos t + b\sin t \cdot a\sin t)\,dt = \pi ab$.

For a step from $(x, y)$ to $(x + dx, y + dy)$ it is the area of the thin triangle with these two corners and the origin. It counts with the sign $+$ if one turns counterclockwise. So somebody who walks round the shore sweeps the lake with a line to the origin. What lies outside is swept as often forwards as backwards.
:::

A surveyor who writes down the corners $(x_i, y_i)$ of a field gets its area as $\frac12\sum(x_iy_{i+1} - x_{i+1}y_i)$. So they need not enter the field.

::drills area

## How the wheel knows

Now the instrument. One arm of the length $a$ turns around a fixed pole. At its end, the elbow $E$, hangs a second arm of the length $b$ with the pin. On this arm sits the wheel, with its axis along the arm. If the arm is moved along itself, the wheel only slides. If it is moved sideways, the wheel rolls. So it adds up [the sideways way][^rod] of the arm.

[^rod]: ![rod]
  A small motion of the arm: a shift, which sweeps a parallelogram, and a turn, which sweeps a sector.

Think of the area that the second arm sweeps, with the sign $+$ if it moves to its left. In a small motion the elbow moves by $dE$, and the arm turns by the angle $d\varphi$. If the wheel sits at the elbow, it rolls by $dr$, the sideways part of $dE$. The swept area is

$$b\,dr + \frac{b^2}2\,d\varphi .$$

:::pause
Lead the pin once round the lake, with the pole outside. What is the sum of all $d\varphi$? Which area has the arm swept altogether? (Which area does the elbow go round?)
+++
At the end the arm lies as at the beginning. If the pole is outside of the lake, it has not made a full turn. So the sum of the $d\varphi$ is $0$, and the swept area is $b$ times the roll of the wheel.

On the other hand the swept area is that inside the way of the pin minus that inside the way of the elbow. The elbow goes back and forth on an arc of a circle and goes round nothing. So the area of the lake is $b$ times the roll.
:::

The exact calculation is short, and it uses Green’s theorem for $\frac12(-y, x)$. If the wheel sits at another point of the arm, its roll contains a multiple of $d\varphi$ more, and this too adds up to $0$.

:::atom ana.flux.eg-planimeter | The polar planimeter
Let the pin be led once round a region $D$, with $D$ on its left. Let the pole lie outside of $D$, let the whole border be within reach, and let the two arms never lie in one line. Then the area of $D$ is the length of the second arm times the roll of the wheel.
:::

Why must the pole lie outside? If the pole is in the middle of the lake, both arms make a full turn, and the sum of the $d\varphi$ is $2\pi$. Then a fixed area must be added, the same for all lakes. The makers of such instruments engraved it on the arm.

(There is a poor cousin made of a bent wire. One end is a pin, the other end a [small blade][^hatchet] that can only cut forwards. One starts near the middle of the region, goes to the border, round it and back. The area is about the length of the wire times the way by which the blade has moved sideways. This is not exact, but it is good if the wire is long compared with the region.)

[^hatchet]: The hatchet planimeter of Holger Prytz. How good it is, and why, is explained by R. Foote, [Geometry of the Prytz planimeter](https://arxiv.org/abs/math/9808070).

## In all of the inside

There is a condition that one forgets easily. The field must be smooth *in all of the inside*, not only on the border.

:::pause
Take the whirl $F = \frac1{x^2 + y^2}(-y, x)$ and the unit circle. The curl is $0$ wherever $F$ is defined, and the work is $2\pi$. Which hypothesis fails? What does the theorem give for the ring between two circles round the origin?
+++
At the origin the field is not defined, and it cannot be defined there smoothly. This is one single point, but it lies inside.

The ring does not contain the origin. Its border is the outer circle, counterclockwise, and the inner circle, clockwise. So the two works on the circles, both counterclockwise, have the difference $0$. Hence the work is $2\pi$ for each radius. All of it comes from the middle.
:::

::drills holes

:::recall guess
This was your guess about the wheel.
:::

:::write whole-proof proof | A shore with one slope, with nothing in front of you
Let $D$ be the triangle with the corners $(0, 0)$, $(b, 0)$ and $(b, h)$, where $b, h > 0$. Let $P$ and $Q$ have continuous partial derivatives near $D$. Show that the work of $(P, Q)$ round $D$, counterclockwise, is the integral of $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ over $D$. How does one get the same for every polygon that is cut into such triangles, in any position of the axes?
+++ hint
Treat $P$ and $Q$ separately. Describe $D$ once by $x$ and once by $y$. For the last question: the work and the curl do not change if one turns the axes.
+++
$D$ is described by $0 \le x \le b$, $0 \le y \le \frac hbx$, and also by $0 \le y \le h$, $\frac bhy \le x \le b$.

On the vertical side $dx = 0$. The lower side is walked to the right and the slanted one to the left, so
$$\begin{aligned}\int_{\partial D}P\,dx &= \int_0^b\left(P(x, 0) - P\left(x, \tfrac hbx\right)\right)dx \\[2pt] &= -\int_0^b\int_0^{hx/b}\frac{\partial P}{\partial y}\,dy\,dx = -\int_D\frac{\partial P}{\partial y} .\end{aligned}$$
On the lower side $dy = 0$. The vertical side is walked upwards and the slanted one downwards, so
$$\begin{aligned}\int_{\partial D}Q\,dy &= \int_0^h\left(Q(b, y) - Q\left(\tfrac bhy, y\right)\right)dy \\[2pt] &= \int_0^h\int_{by/h}^b\frac{\partial Q}{\partial x}\,dx\,dy = \int_D\frac{\partial Q}{\partial x} .\end{aligned}$$
Add both.

A right-angled triangle in another position becomes $D$ if one turns, shifts and perhaps reflects the axes. The work is a sum of products $\langle F, h\rangle$ and does not change if one turns or shifts them. Neither does the curl. Near a point $z_0$ the field is $F(z_0) + A(z - z_0)$ with the matrix $A$ of the partial derivatives, up to an error that is small compared with $|z - z_0|$. In axes with the directions $e$ and $e'$, where $e'$ is $e$ turned to the left by a right angle, the curl is $\langle Ae, e'\rangle - \langle Ae', e\rangle$. For $e = (\cos s, \sin s)$ and $e' = (-\sin s, \cos s)$ this is $A_{21} - A_{12}$, whatever $s$ is. A reflection changes the sign of both. Every triangle is cut by a height into two right-angled ones, and a polygon is cut into triangles. Along each cut the two works cancel.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Round a small rectangle the work is the curl times the area, up to a smaller error.
- Neighbours cancel. So the sum of the curl inside is the work round the border, with the inside on the left.
- A field with the curl $1$ measures the area. The formula $\frac12\int(x\,dy - y\,dx)$ sweeps the region with a line to the origin.
- The field must be smooth in all of the inside. One bad point inside can carry the whole work.
- With holes, one walks round the hole the other way.
:::

## Problems

:::write lattice proof | Corners on a grid
(a) A polygon that does not cross itself has corners with whole coordinates. Show that twice its area is a whole number.

(b) Show that there is no triangle with three equal sides whose corners have whole coordinates.
+++ hint
For (b) calculate the area in a second way.
+++
(a) On the straight way from $(x, y)$ to $(u, v)$ the work of $\frac12(-y, x)$ is $\frac12(xv - uy)$: for $\gamma(t) = (x + t(u - x), y + t(v - y))$ the integrand is $\frac12(x(v - y) - y(u - x))$, and the terms with $t$ cancel. By Green’s theorem the area is, up to the sign, the sum of these numbers over all sides. Each of them is half of a whole number.

(b) Let $s$ be the length of the sides. Then $s^2$ is a whole number, as a sum of two squares of whole numbers, and it is not $0$. The area is $\frac{\sqrt3}4s^2$. By (a) twice this number is whole, so $\sqrt3 = \frac{2A \cdot 2}{s^2}$ would be a fraction. But $\sqrt3$ is irrational.
:::

:::write test-squares proof | Small squares find the hill
Let $F$ be a smooth field on the plane whose work round every square with sides parallel to the axes is $0$. Show that $F$ has a hill. Is this still true for a field on the plane without the origin, if only squares are allowed whose inside belongs to the region too?
+++ hint
What is the curl at a point, if it is not $0$ there?
+++
Suppose that the curl is positive at a point. It is continuous, so it is positive on a small square around this point. Then its integral over the square is positive, and by the calculation for rectangles so is the work round the square. This contradicts the assumption. In the same way it cannot be negative. So the curl is $0$ on the plane, and [then $F$ has a hill](/atom/ana.forms.poincare).

On the plane without the origin it is false. The whirl $\frac1{x^2 + y^2}(-y, x)$ has the curl $0$. So its work round each square that does not contain the origin in its inside or on its border is $0$. But its work on the unit circle is $2\pi$, so it has no hill.
:::

:::write any-shore proof | The same work on every shore
Let $\gamma$ be a closed way as in Green’s theorem, with its inside $D$ on the left, and let the origin lie in $D$. Show that the work of the whirl $V = \frac1{x^2 + y^2}(-y, x)$ along $\gamma$ is $2\pi$. What is it if the origin lies outside of $D$ and not on $\gamma$? You may cut out a small disc around the origin and use Green’s theorem for the region that is left. Can you do it without this, with a smooth field on the whole plane?
+++ hint
For the last question change $V$ inside a small disc around the origin only.
+++
Let the disc with the radius $r$ around the origin lie in $D$. The region $D$ without this disc does not contain the origin. Its border consists of $\gamma$ and of the small circle, walked clockwise. The curl of $V$ is $0$ there. So the work on $\gamma$ minus the work on the small circle, counterclockwise, is $0$. The latter is $2\pi$.

If the origin is outside of $D$, then $V$ is smooth near $D$ and $\gamma$, and its curl is $0$. So the work is $0$.

Without cutting: let $k$ be a smooth function on $[0, \infty)$ with $k(s) = \frac1s$ for $s \ge r^2$ and $k = 0$ near $0$, and let $W = k(x^2 + y^2)\,(-y, x)$. This is a smooth field on the whole plane, and it is equal to $V$ outside of the small disc, so on $\gamma$. By Green’s theorem the work of $V$ on $\gamma$ is the integral of the curl of $W$ over $D$. The curl is $0$ outside of the small disc. So this is the integral over the disc, and by Green’s theorem for the disc it is the work of $W = V$ on the small circle, which is $2\pi$.
:::
