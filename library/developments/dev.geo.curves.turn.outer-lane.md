---
id: dev.geo.curves.turn.outer-lane
title: How much longer is the outer lane?
status: draft
commission: the reading "what-must-every-closed-curve" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.turn.outer-lane/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.curves.wheel.three-drivers, dev.top.loops.degree-homotopy.four-bearings]
---

The lanes of a running track are $1.22$ metres apart. Somebody who runs one round in the next lane outside, and keeps in its line all the time, runs $7.67$ metres more.

Now take a road with two lanes whose lines are also $1.22$ metres apart. The inner line goes once around a whole country and never crosses itself, over thousands of kilometres and with thousands of bends to both sides. *How much longer is one round in the outer lane?*

:::write guess line | Write your guess
How many metres? What does the answer depend on: on the length of the road, on the number of bends, on their sharpness?
:::

::live geo-curves/own-lanes

## What one bend does

We take one line as the road $\gamma(s)$, for example the inner one, parametrised by arc length, with the direction $T = e^{i\theta}$ and [the curvature $\kappa = \theta'$](/read/dev.geo.curves.wheel.three-drivers). The vector $N = iT$ points to the left. So the lane at the distance $d$ on the left is
$$\gamma_d = \gamma + dN ,$$
and for $d < 0$ it lies on the right.

:::pause
Compute the velocity of the lane.
+++
$N' = iT' = i \cdot i\kappa T = -\kappa T$. So $\gamma_d' = (1 - d\kappa)\,T$.
:::

*So the velocity of the lane is the direction $T$ of the road times the number $1 - d\kappa$.* As long as this number is positive, the lane leads in the same direction as the road, and only its speed is different: in a bend to the left the left lane is slower, in a bend to the right it is faster.

There is one limit. If $d\kappa = 1$, the lane stands still at this place. If $d\kappa > 1$, the number is negative, and the lane leads backwards, with the speed $|1 - d\kappa|$. The last case happens on the left if the road bends to the left with a radius of less than $d$. We say then that *the bend is too sharp for the lane*. A lane outside of a bend has no such trouble with it, however sharp the bend is.

::drills bend

## Adding up all bends

Let the road have the length $L$ and let it be closed: at the end the place and the direction are as at the beginning. Suppose that no bend is too sharp for the lane. Then its speed is $1 - d\kappa \ge 0$, and its length is

$$\int_0^L(1 - d\kappa)\,ds = L - d\,\bigl(\theta(L) - \theta(0)\bigr) .$$

:::pause
Which values can $\theta(L) - \theta(0)$ have? What does this say about the thousands of bends?
+++
The direction is the same at the end as at the beginning. So its angle has changed by a multiple of a full turn, $\theta(L) - \theta(0) = 2\pi m$ with a whole number $m$. *What a bend to the left gives is taken back by a bend to the right, and in the end only $m$ is left.*
:::

:::atom geo.roads.lanes | The length of a lane
On a closed road whose direction makes $m$ full turns to the left, the lane at the distance $d$ on the left has the length $L - 2\pi md$, as long as no bend is too sharp for it. For the difference to the road, its length, its shape and its bends do not matter.
:::

The number $m$ is called the *rotation index* of the closed road, or its *turning number*.

On a running track let $\gamma$ be the line of the inner runner. If it is run through to the left, the turns are $m = 1$, and the outer lane is on the right, $d = -1.22$. So it is longer by $2\pi \cdot 1.22 \approx 7.67$. (On a real track the curvature jumps where a straight piece meets a bend. This does no harm, because one can add up the pieces, and the angle is continuous all the same.)

:::pause
A track has the shape of a figure eight. Which of its two lanes is longer?
+++
Take the eight $(\sin t, \sin2t)$, as large as you like. Its velocity $(\cos t, 2\cos2t)$ is never $0$, and it is the same at $t$ and at $2\pi - t$. So in the second half of the round the direction goes back through all that it has done in the first half. The turns cancel, and $m = 0$. *Both lanes are equally long,* if no bend is too sharp for them.
:::

So the answer for the road around the country depends on one whole number. If $m = 1$, the outer lane is longer by the same $7.67$ metres as on the track. But is it $1$?

::drills index

## Why exactly one turn?

It looks obvious that the direction makes one full turn if one goes once around a country. But the figure eight has $m = 0$, and there are [closed roads with $m = 2$][^snail].

[^snail]: ![snail]
  The closed road $\gamma(t) = (1 + 2\cos t)\,e^{it} = 1 + e^{it} + e^{2it}$ with a small loop inside. Its velocity is $ie^{it}(1 + 2e^{it})$. The factor $e^{it}$ goes once around $0$, and so does $1 + 2e^{it}$, on the circle of radius $2$ around $1$. The angles add up, so the direction makes two full turns.

Both of these roads cross themselves. The road around the country does not. So a proof must use somewhere that the road has *no crossings*. But one direction $T(s)$ belongs to one place, and a crossing is something that two places have in common.

This was solved by Heinz Hopf in 1935 with a simple idea: *look at two places at a time.*

:::pause
Let $s < t$ be two places on the road, not both the start. In which direction does one see the second from the first? What does one need for this direction to exist?
+++
The direction is $\psi(s, t) = \frac{\gamma(t) - \gamma(s)}{|\gamma(t) - \gamma(s)|}$. It exists exactly if $\gamma(t) \ne \gamma(s)$. *And this is what "no crossings" says.*
:::

All pairs $0 \le s \le t \le L$ form a triangle. On its long side, where $s = t$, we put $\psi(s, s) = T(s)$, because the direction from a place to a very near later one is almost the direction of the road. In the corner $(0, L)$ start and end are the same place. There we put $\psi(0, L) = -T(0)$. [With these values $\psi$ is continuous on the whole triangle.][^corner]

[^corner]: *Near the long side* divide $\gamma(t) - \gamma(s)$ by $t - s$. This is the mean of $T$ between $s$ and $t$, and it tends to $T(s_0)$ if both places tend to $s_0$. *Near the corner* $s$ is a little after the start and $t$ a little before the end. The way from $\gamma(t)$ over the start to $\gamma(s)$ has the length $s + L - t$. If one divides $\gamma(t) - \gamma(s)$ by this length, one gets minus the mean of $T$ on this way, and it tends to $-T(0)$. The limits have the length $1$, so they are also the limits of the directions.

:::figure triangle
Each point of the triangle is a pair of places on the road. Inside and on the two short sides, except at the corners, it carries the direction of a chord. On the long side there are the directions of the road itself, and in the corner $(0, L)$ there is $-T(0)$: these are the limits. Instead of the long side one can go along the two others.
:::

[On a triangle one can choose the angle of a continuous direction continuously](/read/dev.top.loops.degree-homotopy.four-bearings), as on a square. So from the corner $(0, 0)$ to the corner $(L, L)$ this angle changes by the same amount, whichever way one takes. Along the long side the change is $\theta(L) - \theta(0) = 2\pi m$. We go along the other two sides and count there.

For this the start has to be chosen well. Begin at a lowest point of the road, and drive so that the first direction is $T(0) = 1$, to the right. (At a lowest point the direction is level. If it leads to the left, drive the road the other way round. This only changes the sign of $m$.)

:::pause
On the first side $s = 0$, and $t$ runs from $0$ to $L$. One stands at the lowest point and looks at the moving point $\gamma(t)$. In which direction does one look at the beginning, at the end, and in between? By how much does the angle change?
+++
At the beginning to the right, at the end to the left. In between one never looks below the horizon, because one stands at a lowest point. So the angle goes from $0$ to $\pi$ and stays between these two all the time. *It changes by exactly half a turn.*
:::

On the second side $t = L$, and $s$ runs from $0$ to $L$. Now one looks from the moving point back to the lowest point. So one never looks above the horizon, and the look goes from the left to the right. The angle changes by another half turn, from $\pi$ to $2\pi$. Together this is one full turn. So $m = 1$.

:::atom geo.curves.rotation-index | Hopf's theorem on the turning tangent
The direction of a closed road in the plane without crossings, driven once, makes exactly one full turn, to the left or to the right.
:::

So the road around the country has the same answer as the track, $7.67$ metres, if its inner line bends nowhere to the outside with a radius of less than $1.22$ metres.

::drills hopf

:::write whole-proof proof | One full turn
Let $\gamma$ be a closed road of length $L$ without crossings, parametrised by arc length. Let $\gamma(0)$ be a lowest point and $T(0) = 1$. Prove without looking back that the angle of the direction grows by $2\pi$ from $0$ to $L$. You may use that $\psi$ is continuous on the triangle $0 \le s \le t \le L$ with the right values on the long side and at $(0, L)$, and that it has a continuous angle there.
+++ hint
Where does "lowest" enter? Where does "without crossings" enter?
+++
As there are no crossings, $\gamma(t) \ne \gamma(s)$ for $s < t$, except for $(0, L)$. So $\psi(s, t)$, the direction from $\gamma(s)$ to $\gamma(t)$, is defined, with $\psi(s, s) = T(s)$ and $\psi(0, L) = -T(0) = -1$. Let $\Theta$ be a continuous angle of $\psi$ on the triangle with $\Theta(0, 0) = 0$.

For $s = 0$ the vector $\gamma(t) - \gamma(0)$ never points below the horizon. So $\sin\Theta(0, t) \ge 0$ for all $t$. So $\Theta(0, t)$ cannot leave the interval $[0, \pi]$, because just outside of it the sine is negative. As $\psi(0, L) = -1$, we have $\Theta(0, L) = \pi$.

For $t = L$ the vector $\gamma(L) - \gamma(s) = \gamma(0) - \gamma(s)$ never points above the horizon. So $\Theta(s, L)$ stays in $[\pi, 2\pi]$. As $\psi(L, L) = T(L) = 1$, it ends at $\pi$ or $2\pi$ or between, at an angle of the direction $1$, and this is $2\pi$.

On the long side $\Theta(s, s)$ is a continuous angle of $T(s)$. It grows from $\Theta(0, 0) = 0$ to $\Theta(L, L) = 2\pi$.
:::

:::recall guess
The outer lane is $7.67$ metres longer, as on the running track, because the inner line goes around the country without crossing itself. The length does not matter, and neither does the number of bends. Their sharpness matters only if a bend to the outside is so sharp that the lane would have to lead backwards. This was your guess:
:::

## If crossings are allowed

Then every whole number $m$ can occur. A circle that is driven $m \ge 1$ times to the left has the index $m$, to the right it has $-m$, and the figure eight has $0$. Now pull and push a closed road like a wire of rubber, through itself if you like, but without a kink: at every moment it has a direction everywhere, and this changes continuously.

:::pause
Can a figure eight become a circle in this way?
+++
No. The number $m$ is whole, and it changes continuously with the road. So it does not change at all. The eight has $0$, and a circle has $1$ or $-1$.
:::

*The surprise is that nothing else stands in the way.* If two closed roads have the same index, one can be changed into the other one without a kink.

The proof uses the angle of the direction. Bring both roads to the length $1$, the start $0$ and the first direction $1$. Their directions have the angles $\theta_0(s)$ and $\theta_1(s)$, and both grow by $2\pi m$. Now mix the angles: for $0 \le u \le 1$ let $\theta_u = (1 - u)\theta_0 + u\theta_1$. The road with the angle $\theta_u$ need not close. Its end differs from its start by
$$c_u = \int_0^1e^{i\theta_u(s)}\,ds .$$

:::pause
Repair the road: subtract a little from the velocity at each moment, so that it closes. Why is the new velocity never $0$, if $m \ne 0$?
+++
Take the velocity $e^{i\theta_u(s)} - c_u$. Now the integral is $0$, and the road is closed. The number $c_u$ is a mean of points of the unit circle. They are not all the same, because the angle grows by $2\pi m \ne 0$. *So the mean lies inside the circle, $|c_u| < 1$,* and it is different from every $e^{i\theta_u(s)}$.
:::

At $u = 0$ and $u = 1$ the roads are closed already, so $c_u = 0$ there, and one gets the two given roads. For $m = 0$ one has to make sure that $\theta_u$ is not constant. [A good choice of the start does it.](/atom/top.intersections.whitney-graustein.proof)

:::atom top.intersections.whitney-graustein | One number says it all
Two closed roads in the plane, with crossings allowed, can be changed into each other without a kink exactly if they have the same rotation index. (Whitney and Graustein)
:::

::drills wire

In space the direction of the road alone no longer says where left and right are. For a lane one has to choose a direction across the road at each place. [What a closed way in space still has to do](/read/dev.geo.curves.knots.two-full-turns) is a question of its own.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If only a sum counts, the parts may do what they like. Look for what the sum is, and not for what the parts are.
- A quantity that is whole and changes continuously does not change.
- If a proof has to use a condition on pairs, such as "no crossings", let the proof look at pairs.
- If a mixture of two solutions is no solution, see how far it is off, and spread the correction evenly.
:::

## Problems

:::write both proof | A road and its two sides
A closed road of the length $L$ in the plane is a strip of width $2d$, with the line $\gamma$ in its middle. No bend is too sharp for either side.

(a) Show that both borders together have the length $2L$, whatever the rotation index is.

(b) Show that the strip, counted with overlaps, has the area $2dL$. (Between the lanes at the distances $x$ and $x + dx$ it is about $dx$ wide.)
+++ hint
Give the length of the lane at the distance $x$, for $-d \le x \le d$.
+++
(a) The two borders have the lengths $L - 2\pi md$ and $L + 2\pi md$. The sum is $2L$.

(b) The lane at the distance $x$ has the length $L - 2\pi mx$. The area is $\int_{-d}^d(L - 2\pi mx)\,dx = 2dL$, because the integral of $x$ is $0$. (More exactly: the point $\gamma(s) + xN(s)$ moves with $s$ by $(1 - x\kappa)T$ and with $x$ by $N$. These are perpendicular, so the factor for the area is $1 - x\kappa \ge 0$.) A part of the plane that is covered twice counts twice. *If a curved path of constant width does not overlap itself, a gardener needs as many stones for it as for a straight one of the same middle length.*
:::

:::write always-left proof | Always to the left
A closed road has $\kappa > 0$ everywhere, so it always bends to the left.

(a) Show that $m \ge 1$, and that $m$ is the number of times that the road leads exactly to the east in one round.

(b) Conclude: if it leads to the east more than once, it crosses itself.
+++ hint
The angle $\theta$ is now strictly increasing.
+++
(a) As $\theta' = \kappa > 0$, the angle grows strictly from $\theta(0)$ to $\theta(0) + 2\pi m$, so $m \ge 1$. The road leads to the east exactly when $\theta(s)$ is a multiple of $2\pi$. In the interval from $\theta(0)$ to $\theta(0) + 2\pi m$, with one of its ends left out, there are exactly $m$ multiples of $2\pi$, and each one is taken once.

(b) If the road leads to the east more than once in a round, $m \ge 2$. By Hopf's theorem a road without crossings has $m = \pm1$.
:::

:::write too-sharp proof | A bend that is too sharp
A closed road without crossings is driven to the left, so $m = 1$. At one place it bends to the right with a radius of less than $d$. Show that the lane at the distance $d$ on the right is then longer than $L + 2\pi d$.
+++ hint
The length is the integral of $|1 + d\kappa|$.
+++
The lane has the velocity $(1 + d\kappa)T$, so its length is $\int_0^L|1 + d\kappa|\,ds$. Always $|x| \ge x$, and $\int(1 + d\kappa)\,ds = L + 2\pi d$. Where the bend is too sharp, $\kappa < -\frac1d$, so $1 + d\kappa < 0$ and $|1 + d\kappa| > 1 + d\kappa$. As $\kappa$ is continuous, this holds on a whole piece of the road. *So the integral is strictly larger.* The lane leads backwards there. The integral without the bars subtracts this piece, and the length adds it.
:::
