---
id: dev.ana.flux.work.wind-owes-nothing
title: When does the work depend on the way?
status: draft
commission: the reading "when-does-way-matter" of the inquiry "flux" in docs/proposals/levels
checks: dev.ana.flux.work.wind-owes-nothing/checks/
mathematics: dev.ana.flux.work.wind-owes-nothing/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Cycle once round a lake and come back to your door. The road has gone up exactly as much as it has gone down. It cannot be otherwise, since your door is as high as before.

The wind owes you no such balance. With bad luck you have it in your face all the way round. And whoever cycles the other way round has it at their back all the time.

:::write guess line
Slope and wind are both arrows at each place, and both of them push you. What is the difference?
:::

::live ana-flux/ways

## Work along a way

A **field** gives an arrow $F(x)$ to each point $x$ of a region in the plane or in space. Think of a force. If you go a small step $h$, the force helps you with $\langle F(x), h\rangle$: its part along the step, times the length of the step. What pushes to the side does not count.

Let the way be $\gamma(t)$, for $a \le t \le b$. In a short time $dt$ the step is about $\gamma'(t)\,dt$. So we add up

$$\int_\gamma F = \int_a^b\langle F(\gamma(t)), \gamma'(t)\rangle\,dt .$$

This is the **work** of the field [along the way][^step]. All ways here are continuous, and they consist of finitely many pieces with a continuous derivative.

[^step]: ![step]
  At each place only the part of the arrow along the step counts.

:::pause
Does the work depend on how fast one walks? And what happens if one walks the same way backwards?
+++
Let $\gamma(s(\tau))$ be the same way with another timetable, where $s$ grows from $a$ to $b$. The derivative is $\gamma'(s(\tau))\,s'(\tau)$, and the substitution $t = s(\tau)$ gives the same integral. So the timetable does not matter.

Backwards the derivative has the opposite sign, and so has the work.
:::

:::pause
Let $F(x, y) = (-y, x)$. Go from $(1, 0)$ to $(0, 1)$, first on the straight line and then on the quarter of the unit circle. Calculate both works.
+++
On the line $\gamma(t) = (1 - t, t)$ we have $F = (-t, 1 - t)$ and $\gamma' = (-1, 1)$. The product is $t + 1 - t = 1$, so the work is $1$.

On the circle $\gamma(t) = (\cos t, \sin t)$ the field is $F = (-\sin t, \cos t) = \gamma'(t)$. The product is $1$, for $0 \le t \le \frac\pi2$. So the work is $\frac\pi2$.
:::

So the way can matter. This field is a wind that turns around the origin.

::drills along

## A hill gives back what it takes

Now let the arrows be the slope of a hill. Let $f(x)$ be the height at the point $x$, and let $F = \operatorname{grad}f$ be the vector of the partial derivatives of $f$. It points in the direction of the steepest ascent.

:::pause
Calculate the work of $\operatorname{grad}f$ along any way from $p$ to $q$. (What is the derivative of $f(\gamma(t))$?)
+++
By the chain rule $\frac d{dt}f(\gamma(t)) = \langle\operatorname{grad}f(\gamma(t)), \gamma'(t)\rangle$. [The slope adds up to the change](/read/dev.ana.integral.fundamental-one.broken-milometer), on each piece of the way. So the work is $f(q) - f(p)$.
:::

It is the difference of the heights, and nothing else. On a closed way it is $0$. This is the balance on the road round the lake.

(The arrows of the slope point uphill. The force that pulls a bicycle points downhill, so its hill is minus this one. In physics the height with this sign is called the potential energy.)

## Build the hill by walking

Is the hill the only reason for such a balance? Suppose that somebody gives us a field on a region $U$, and we know only this: *on every closed way in $U$ the work is $0$*. Where should a hill come from?

First, the work between two points $p$ and $q$ does not depend on the way. For go from $p$ to $q$ on the one way and back on the other. This is [a closed way][^back], so the two works are equal.

[^back]: ![back]
  There on the one way, back on the other: together it is a closed way.

Now we can measure a height. Choose a point $p$ and give it the height $0$. To find the height at $x$, walk from $p$ to $x$ and add up the work:

$$f(x) = \int_\gamma F .$$

Whatever way one takes, the number is the same. So $f$ is a function.

:::pause
Show that $\operatorname{grad}f = F$, if $F$ is continuous. Walk to $x$ first, and then a little step $h$ along the first axis. Where do you use that $U$ is open?
+++
Let $e = (1, 0, \dots, 0)$. Since $U$ is open, the segment from $x$ to $x + he$ lies in $U$ for small $h$. So we may walk to $x + he$ over $x$, and
$$\frac{f(x + he) - f(x)}h = \frac1h\int_0^hF_1(x + se)\,ds .$$
This is an average of the continuous function $F_1$ over a short segment. For $h \to 0$ it tends to $F_1(x)$. The other axes are alike. So the partial derivatives of $f$ are the components of $F$. In particular they are continuous.
:::

:::atom ana.flux.work | Ways and hills
Let $U \subseteq \mathbb R^n$ be open and not empty, and let any two points of $U$ be joined by a way in $U$. For a continuous field $F$ on $U$ the following are equivalent.

(1) There is a function $f$ on $U$ with continuous partial derivatives and $F = \operatorname{grad}f$.

(2) The work of $F$ on every closed way in $U$ is $0$.

(3) The work of $F$ depends only on the first and the last point of the way.

If they hold, the work from $p$ to $q$ is $f(q) - f(p)$, and $f$ is determined up to a constant.
:::

In practice one finds the hill in steps. Take $F(x, y) = (2xy, x^2 + 2y)$. The first component must be $\frac{\partial f}{\partial x}$, so $f = x^2y + g(y)$ with some function $g$ of $y$ alone. Then $\frac{\partial f}{\partial y} = x^2 + g'(y)$ must be $x^2 + 2y$, so $g(y) = y^2$. The hill is $x^2y + y^2$.

::drills hill

## Is it enough to look at each place?

Nobody can test all closed ways. Is there a condition that one can check at each point?

If $F = \operatorname{grad}f$ and $f$ has continuous second derivatives, these can be exchanged. So in the plane, with $F = (P, Q)$,

$$\frac{\partial Q}{\partial x} = \frac{\partial^2f}{\partial x\,\partial y} = \frac{\partial P}{\partial y} .$$

This is easy to check. For $(-y, x)$ it fails, since $1 \ne -1$. So this wind has no hill, not even on a small piece of the plane.

:::pause
Conversely let $\frac{\partial Q}{\partial x} = \frac{\partial P}{\partial y}$ on the whole plane, for smooth $P$ and $Q$. Walk to each point $(x, y)$ straight from the origin. Which formula for $f$ does this give? Check that $\frac{\partial f}{\partial x} = P$.
+++
On the way $t \mapsto (tx, ty)$ we get $f(x, y) = \int_0^1\bigl(x\,P(tx, ty) + y\,Q(tx, ty)\bigr)\,dt$. Differentiate under the integral, and replace $\frac{\partial Q}{\partial x}$ by $\frac{\partial P}{\partial y}$. At the point $(tx, ty)$
$$\begin{aligned}\frac{\partial f}{\partial x} &= \int_0^1\left(P + tx\frac{\partial P}{\partial x} + ty\frac{\partial P}{\partial y}\right)dt \\[2pt] &= \int_0^1\frac d{dt}\bigl(t\,P(tx, ty)\bigr)\,dt = P(x, y) .\end{aligned}$$
:::

This needs only that the straight way from the origin to each point lies in the region. It works in every dimension.

:::atom ana.forms.poincare | No holes, no surprise
Let $U \subseteq \mathbb R^n$ be open, and let $U$ contain with each point $x$ the whole segment from $0$ to $x$. Let $F$ be a smooth field on $U$ with $\frac{\partial F_i}{\partial x_j} = \frac{\partial F_j}{\partial x_i}$ for all $i$ and $j$. Then $F$ is the gradient of a function on $U$.
:::

## Round a hole

And if the region has a hole? Look at a whirl in the plane without the origin:

$$F(x, y) = \frac1{x^2 + y^2}(-y, x) .$$

It passes the test at each point. (Check it: both derivatives are $\frac{y^2 - x^2}{(x^2 + y^2)^2}$.) So round each point there is a small disc on which $F$ has a hill. But on the unit circle the field is $\gamma'(t)$, and the work is

$$\int_0^{2\pi}1\,dt = 2\pi .$$

:::atom ana.forms.false-exact | A false conclusion
Let $F$ be a smooth field on an open set $U$ with $\frac{\partial F_i}{\partial x_j} = \frac{\partial F_j}{\partial x_i}$ everywhere. *Then $F$ is the gradient of a function on $U$.* This is false.
:::

What are the small hills? Near each point $F$ is the gradient of the *angle* that the point has, seen from the origin. If one glues these small hills together all the way round, one gets [a spiral staircase][^spiral]. At each place it is a proper piece of a slope. But after one turn one is $2\pi$ higher, and not where one began.

[^spiral]: ![spiral]
  Each piece of the ramp is a slope. After one turn it does not close.

:::pause
Go back to the picture at the beginning and choose the whirl. Pull the way slowly from one side of the hole to the other. When does the work change? How much?
+++
As long as the way does not pass over the hole, nothing changes: the ways enclose no hole between them. At the moment when it passes over the hole, the work jumps by $2\pi$, the work of one full turn.
:::

So here the work does not see the way itself, but it counts how the way goes round the hole. In the plane without the origin this is the only thing that can go wrong. [Every smooth field that passes the test](/atom/ana.forms.winding) is a multiple of the whirl plus the slope of a hill. One number, the work on one circle round the hole, decides.

::drills hole

:::recall guess
This was your guess about slope and wind.
:::

:::write whole-proof proof | From balance to height, with nothing in front of you
Let $U$ be an open set in $\mathbb R^n$ in which any two points are joined by a way. Let $F$ be a continuous field on $U$ whose work on each closed way in $U$ is $0$. Show that $F$ is the gradient of a function, and that this function is determined up to a constant.
+++ hint
Fix a point. How would you measure the height at another one?
+++
Let $\alpha$ and $\beta$ be ways in $U$ from $p$ to $x$. Go along $\alpha$, and back along $\beta$. This is a closed way, so $\int_\alpha F - \int_\beta F = 0$. So the work from $p$ to $x$ depends only on the two points. Fix $p$ and call it $f(x)$.

Let $x \in U$, and let $e$ be one of the unit vectors of the axes, the $i$th. For small $h \ne 0$ the segment from $x$ to $x + he$ lies in $U$. A way from $p$ over $x$ to $x + he$ gives $f(x + he) - f(x) = \int_0^hF_i(x + se)\,ds$. Let $\varepsilon > 0$. For small $|h|$ all values $F_i(x + se)$ on the segment differ from $F_i(x)$ by at most $\varepsilon$, and so does their average $\frac{f(x + he) - f(x)}h$. So $\frac{\partial f}{\partial x_i}(x) = F_i(x)$.

If $g$ is another function with $\operatorname{grad}g = F$, then for each way from $p$ to $x$ the chain rule gives $g(x) - g(p) = \int_\gamma F = f(x)$. So $g = f + g(p)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The work of a field along a way is $\int\langle F(\gamma), \gamma'\rangle\,dt$. It does not depend on the timetable, and it changes its sign if one walks back.
- A continuous field has a hill exactly if its work on every closed way is $0$. One builds the hill by walking.
- If there is a smooth hill, then $\frac{\partial F_i}{\partial x_j} = \frac{\partial F_j}{\partial x_i}$. This tests each place only for itself.
- On a region that sees each of its points straight from one centre the test is enough. Round a hole it is not.
:::

## Problems

:::write central proof | Arrows towards a centre
Let $h$ be a continuous function on $(0, \infty)$, and let $F(x) = h(|x|)\,x$ on $\mathbb R^n$ without the origin, for $n \ge 2$. Show that $F$ has a hill, and find it for $F(x) = -\frac x{|x|^3}$ in space. Why does this not contradict the whirl round the hole?
+++ hint
The height can depend only on the distance. What is $\operatorname{grad}|x|$?
+++
We have $\frac{\partial|x|}{\partial x_i} = \frac{x_i}{|x|}$. Let $H$ be a function on $(0, \infty)$ with $H'(r) = r\,h(r)$, for instance $H(r) = \int_1^rs\,h(s)\,ds$. Then $\frac\partial{\partial x_i}H(|x|) = |x|\,h(|x|)\,\frac{x_i}{|x|} = h(|x|)\,x_i$. So $H(|x|)$ is a hill.

For $h(r) = -\frac1{r^3}$ we need $H'(r) = -\frac1{r^2}$, so $H(r) = \frac1r$. The hill is $\frac1{|x|}$.

There is no contradiction. In the plane a hole makes it possible that a field passes the test without having a hill. It does not force it. The work of $F$ on a circle round the origin is $0$, because the arrows are at a right angle to it.
:::

:::write scaling proof | A hill without an integral
Let $F$ be the gradient of a function $f$ with continuous second derivatives on $\mathbb R^n$ without the origin. Suppose that $F(tx) = t^kF(x)$ for all $t > 0$, with a number $k \ne -1$. Show that $\frac1{k + 1}\langle F(x), x\rangle$ is a hill for $F$. Which hill does it give for $-\frac x{|x|^3}$? And why must $k = -1$ be excluded?
+++ hint
Differentiate $F(tx) = t^kF(x)$ for $t$ at $t = 1$.
+++
At $t = 1$ we get $\sum_jx_j\frac{\partial F_i}{\partial x_j} = k\,F_i$ for each $i$. Let $g(x) = \langle F(x), x\rangle = \sum_jF_jx_j$. Then
$$\frac{\partial g}{\partial x_i} = F_i + \sum_jx_j\frac{\partial F_j}{\partial x_i} = F_i + \sum_jx_j\frac{\partial F_i}{\partial x_j} = (1 + k)F_i .$$
In the middle we used that $F$ has a hill with continuous second derivatives. So $\frac g{k + 1}$ is a hill.

For $F = -\frac x{|x|^3}$ we have $k = -2$ and $g = -\frac1{|x|}$. This gives the hill $\frac1{|x|}$.

For $k = -1$ the calculation gives only that $g$ is constant on each piece of the region. An example is $F = \frac x{|x|^2}$ with $g = 1$ and the hill $\ln|x|$.
:::

:::write ring proof | One circle is enough
Let $F$ be a smooth field on the plane without the origin with $\frac{\partial Q}{\partial x} = \frac{\partial P}{\partial y}$. Suppose that its work on one circle around the origin is $0$. Show that $F$ has a hill. Then find all numbers $c$ for which
$$F(x, y) = \left(\frac{x - cy}{x^2 + y^2},\ \frac{cx + y}{x^2 + y^2}\right)$$
has one. You may use that $F = k\,V + \operatorname{grad}f$ with a number $k$, a smooth function $f$, and the whirl $V = \frac1{x^2 + y^2}(-y, x)$.
+++ hint
Calculate the work of both sides on the circle.
+++
On the circle with the radius $r$, run through once, the work of $V$ is $2\pi$, for each $r$: there $V = \frac1{r^2}\gamma'$ and $|\gamma'|^2 = r^2$. The work of $\operatorname{grad}f$ is $0$. So the work of $F$ is $2\pi k$. If it is $0$, then $k = 0$ and $F = \operatorname{grad}f$.

The given field is $cV + \frac{(x, y)}{x^2 + y^2}$, and the second member is the gradient of $\frac12\ln(x^2 + y^2)$. So the work on a circle is $2\pi c$, and a hill exists only for $c = 0$.
:::
