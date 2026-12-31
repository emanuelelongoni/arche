---
id: dev.geo.curves.rollers.not-round
title: Must a roller be round?
status: draft
commission: the reading "which-curves-roll-swing-keep" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.rollers.not-round/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.curves.oval.up-once-down-once]
---

A heavy board lies on three rollers and is pushed along. If the rollers are round, it moves without rising or falling. *Must they be round?*

:::write guess line | Write your guess
Is there another shape on which the board runs level? What must be true of such a shape?
:::

::live geo-curves/own-roller

## Only the width counts

The board lies on top of the roller, and the floor touches it from below. Both are level. So the board runs level exactly if the distance between two parallel lines that touch the roller from both sides is the same, however the roller is turned. This distance is called the *width* of the shape in the direction perpendicular to the lines. By a *shape* we mean here a convex region with interior points that contains its border and is bounded, so without holes.

A shape with the same width in all directions is said to have *constant width*. The circle is one. Here is another one. Take a triangle with three straight sides of length $1$. Around each corner draw the arc of radius $1$ between the two other corners. The three arcs bound the *Reuleaux triangle* of width $1$.

:::pause
Show that it has the width $1$ in every direction.
+++
Take two parallel lines that touch the shape from both sides. One of them always goes through a corner. (Each arc turns the direction by $60^\circ$, and at each corner it jumps by $60^\circ$. Going around, arcs and corners alternate, so half a turn away from an arc there is always a corner.) If the other one touches the opposite arc, it is perpendicular to the radius from this corner, so their distance is $1$. If not, it goes through another corner, where two arcs meet. Then the two lines are perpendicular to the side between these corners, and the distance is $1$ again.
:::

:::figure square
The same shape in four positions in a square. It touches all four sides all the time.
:::

So the answer is no. A coin can have such a shape and still run through a machine that measures its width: the British coin of fifty pence, with seven arcs, does it.

But do not make wheels of it. A wheel has an axle, and the axle has to stay at the same height. The middle of the Reuleaux triangle rolls at heights between $1 - \frac1{\sqrt3} \approx 0.42$ and $\frac1{\sqrt3} \approx 0.58$.

:::pause
Why just between these heights? (The middle has the distance $R = \frac1{\sqrt3}$ from each corner.)
+++
Of two parallel touching lines one goes through a corner. The perpendicular from the middle to this line makes an angle $t$ of at most $30^\circ$ with the way to the corner. So the distance to this line is $R\cos t$, and it takes all values from $\frac12$ to $R$. The other line is on the other side at the distance $1 - R\cos t$, from $1 - R$ to $\frac12$. *Together these are all heights from $1 - R$ to $R$.*
:::

::drills width

## Smooth rollers from odd waves

The Reuleaux triangle has corners. Can a smooth shape do it? And how many such shapes are there?

We build [an oval from its radii](/read/dev.geo.curves.oval.up-once-down-once): $\gamma'(\theta) = \varrho(\theta)\,T(\theta)$ with $T(\theta) = e^{i\theta}$ and a continuous $\varrho > 0$ with the period $2\pi$, so that the road closes after a full turn. Let $N(\theta) = iT(\theta)$. The oval lies on the left of its tangent at $\gamma(\theta)$. The other tangent with the same direction touches at $\gamma(\theta + \pi)$.

Let $D(\theta) = \gamma(\theta + \pi) - \gamma(\theta)$ be the way across. Its part along $N$ is the width $w(\theta) = \langle D, N\rangle$.

:::pause
Differentiate $D$ and then $w$. (Remember $N' = -T$ and $T(\theta + \pi) = -T(\theta)$.)
+++
$D' = -\bigl(\varrho(\theta + \pi) + \varrho(\theta)\bigr)T$. This is perpendicular to $N$. So $w' = \langle D', N\rangle + \langle D, N'\rangle = -\langle D, T\rangle$. *The other part of the way across, along $T$, is the slope of the width, up to its sign.*
:::

So one vector $D$ holds both, the width and its slope. If the width is constant, the slope is $0$, and $D$ has no part along $T$. *Then the way across is perpendicular to both tangents:* $D = wN$.

:::pause
Differentiate once more. Which condition on the radii says that the width is constant?
+++
$w'' = -\langle D', T\rangle - \langle D, N\rangle = \varrho(\theta) + \varrho(\theta + \pi) - w$. So
$$w'' + w = \varrho(\theta) + \varrho(\theta + \pi) .$$
If $w$ is constant, *the radii at opposite places always have the sum $w$.* The converse is true, too. If this sum is a constant $w_0$, then $g = w - w_0$ satisfies $g'' = -g$, so $g$ is a combination of $\cos\theta$ and $\sin\theta$. These change their sign after half a turn, but the width does not change after half a turn. So $g = 0$.
:::

So we need functions $\varrho$ in which opposite values have a constant sum. Take $\varrho = 2 + \cos3\theta$. After half a turn the wave $\cos3\theta$ has changed its sign, so the sum is $4$. *Odd waves cancel, and even ones do not.* The first wave $\cos\theta$ is odd, too, but it is forbidden, because then the road does not close.

So there are as many smooth rollers as one likes: take the constant $2$ and add small odd waves $\cos3\theta, \sin3\theta, \cos5\theta, \dots$ until just before $\varrho$ becomes $0$ somewhere.

:::atom geo.roads.own-lane | Three ways to say it
For an oval with the radius $\varrho$ and a number $w_0$ the following say the same.

The width is $w_0$ in every direction. Opposite radii have the sum $w_0$. Opposite points are $\gamma(\theta + \pi) = \gamma(\theta) + w_0N(\theta)$.
:::

::drills waves

## A roller is its own lane

Read the last condition once more: $\gamma + w_0N$ is the [lane at the distance $w_0$ on the left](/read/dev.geo.curves.turn.outer-lane). So the lane at the distance of the full width is the road itself, only half a turn later. The lane runs around in the same sense as the road, but always half a turn ahead. *So at the same moment its velocity has the opposite direction.*

:::pause
The velocity of the lane is $(1 - w_0\kappa)$ times that of the road, and $\int(1 - w_0\kappa)\,ds = L - 2\pi w_0$. Use this to find the length $L$ of the road.
+++
The lane has the length $L$, and its velocity is always opposite to that of the road at the same $\theta$. (Indeed $1 - w_0\kappa < 0$, because $\varrho(\theta) = w_0 - \varrho(\theta + \pi) < w_0$.) So the integral, which counts lengths with their sign, is $-L$. From $L - 2\pi w_0 = -L$ one gets $L = \pi w_0$.
:::

*So all smooth rollers with the same width have the same length, $\pi$ times the width.* This is true for the circle, and we have seen that the shape does not matter.

The Reuleaux triangle is not smooth, but it has three arcs, each a sixth of a circle of radius $1$, so its length is $3 \cdot \frac\pi3 = \pi$. This is no accident.

:::atom geo.curves.barbier | Barbier's theorem
A bounded convex region with interior points contains its border, and this border is a closed curve of finitely many pieces with continuous derivatives. Then the border has the length $\int_0^\pi w(\theta)\,d\theta$. If the region has constant width $w$, this is $\pi w$.
:::

We have proved this for smooth rollers. With corners one needs another idea: the length is counted with the lines that meet the shape, and [the proof](/atom/geo.curves.barbier.proof) does this for borders of finitely many smooth pieces. [From polygons one gets it for every shape.][^every]

[^every]: The length of the border is the least upper bound of the lengths of the polygons with corners on it, in order. For a convex polygon we have the theorem. *Not more:* such a polygon lies in the shape, so its width is nowhere larger, and its length is at most $\int_0^\pi w\,d\theta$. *Not less:* let $\varepsilon > 0$. Choose finitely many points of the border, not all on one line, so that each point of the border has one of them within $\varepsilon$. In each direction the convex polygon spanned by them loses at most $\varepsilon$ on each side. So its length is at least $\int_0^\pi w\,d\theta - 2\pi\varepsilon$.

:::pause
Does a roller of width $1$ always have the area $\frac\pi4 \approx 0.785$ of the circle?
+++
No. All these shapes have the same length $\pi$, and [among all shapes of the same length the circle has the largest area](/read/dev.ana.fourier.isoperimetric.always-improve). So every other smooth one has less. The linked proof is about smooth borders, so for the Reuleaux triangle we count. It consists of the triangle with the area $\frac{\sqrt3}4$ and of three caps, each a sixth of a disc without such a triangle: $\frac{\sqrt3}4 + 3\bigl(\frac\pi6 - \frac{\sqrt3}4\bigr) = \frac{\pi - \sqrt3}2 \approx 0.705$. *This is less, too.*
:::

So if a pipe has the same width in *all* directions, one knows how long the band is that fits tightly around it. One does not know that the pipe is round. (A calliper measures only finitely many directions, and then one does not even know the band exactly. A regular polygon with $2m$ corners has the same width in $m$ directions, from corner to corner, but it is shorter than the circle through its corners.)

::drills length

## Six vertices

Let an oval be no circle, and let its radius have a continuous derivative. Then [it has at least four vertices](/read/dev.geo.curves.oval.up-once-down-once), places where the radius goes from rising to falling or back. A roller that is not round has more.

:::pause
Let $\varrho$ belong to a roller and let it have a continuous derivative. Which waves does $\varrho'$ lack, besides the constant and the first one?
+++
$\varrho(\theta + \pi) = w_0 - \varrho(\theta)$, so $\varrho'(\theta + \pi) = -\varrho'(\theta)$. All even waves are missing, among them $\cos2\theta$ and $\sin2\theta$.
:::

So $\varrho'$ lacks the constant and the first two waves. Let the roller be no circle, so that $\varrho'$ is not $0$ everywhere. We count how often $\varrho'$ changes between $+$ and $-$ in one round, and leave out the places where it is $0$. If this happens infinitely often, there is nothing to show. Otherwise the number is even, and it is at least four. If it were only four, one would choose a zero of $\varrho'$ at each change, $a, b, c, d$ in order, and take the weight
$$\sin\tfrac{\theta - a}2\sin\tfrac{\theta - b}2\sin\tfrac{\theta - c}2\sin\tfrac{\theta - d}2 .$$
It is a combination of the waves up to the second one, and it changes its sign exactly at $a, b, c, d$. So its product with $\varrho'$ never takes both signs, and it is not $0$ everywhere. The integral would be $0$ and not $0$. *So a roller that is not round has at least six vertices.*

:::atom geo.roads.six-vertices | Six vertices on a roller
Take an oval of constant width that is no circle, and let its radius have a continuous derivative. Then the radius rises at least three times and falls at least three times in one round.
:::

The roller $2 + \cos3\theta$ has exactly six.

::drills six

:::write whole-proof proof | The length of a roller
Let an oval have the continuous radius $\varrho(\theta) > 0$ with the period $2\pi$ and the points $\gamma(\theta)$, closed after a full turn, with $\gamma' = \varrho T$, and let its width be $w_0$ in every direction. Prove without looking back that $\gamma(\theta + \pi) = \gamma(\theta) + w_0N(\theta)$, and that its length is $\pi w_0$.
+++ hint
Differentiate $w = \langle D, N\rangle$ with $D(\theta) = \gamma(\theta + \pi) - \gamma(\theta)$.
+++
We have $D' = \varrho(\theta + \pi)T(\theta + \pi) - \varrho(\theta)T(\theta) = -\bigl(\varrho(\theta + \pi) + \varrho(\theta)\bigr)T$. So $\langle D', N\rangle = 0$, and with $N' = -T$ we get $w' = -\langle D, T\rangle$. As $w$ is constant, $\langle D, T\rangle = 0$. So $D = \langle D, N\rangle N = w_0N$.

Differentiate this equation: $-\bigl(\varrho(\theta + \pi) + \varrho(\theta)\bigr)T = -w_0T$. So opposite radii have the sum $w_0$. The length is
$$\int_0^{2\pi}\!\!\varrho\,d\theta = \int_0^\pi\!\!\bigl(\varrho(\theta) + \varrho(\theta + \pi)\bigr)\,d\theta = \pi w_0 .$$
:::

:::recall guess
A roller need not be round. It must only have the same width in all directions, and this leaves room for any number of odd waves, from the third one on, as long as the radius stays positive. But some of the circle stays: the length is $\pi$ times the width. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask what a use really needs. The board needs a constant width, and the axle a point with the same distance from all touching lines. These are different conditions.
- If only sums of opposite values matter, everything that changes its sign from one side to the other is free.
- A vector may hold a quantity and its derivative. Look at both parts together.
- That a round shape passes a test need not mean that only round shapes pass it. The width is such a test, and the distance of all touching lines from one point is not. Ask which others pass.
:::

## Problems

:::write even-odd proof | Which waves make a roller?
Let $n \ge 1$ be a whole number and $\varrho = 2 + \cos n\theta$.

(a) For which $n$ does the road close after a full turn? (b) For which of these $n$ has it constant width? How long is it then? (c) How many vertices has it?
+++ hint
Compute $\varrho(\theta) + \varrho(\theta + \pi)$.
+++
(a) For $n \ge 2$ the integrals of $(2 + \cos n\theta)\cos\theta$ and $(2 + \cos n\theta)\sin\theta$ over a period are $0$. For $n = 1$ the first one is $\pi$. So it closes exactly for $n \ge 2$.

(b) $\varrho(\theta) + \varrho(\theta + \pi) = 4 + (1 + (-1)^n)\cos n\theta$. This is constant exactly for odd $n$. So the width is constant for $n = 3, 5, 7, \dots$ It is $4$, and the length is $4\pi$.

(c) $\varrho' = -n\sin n\theta$ changes its sign $2n$ times in a period. So there are $2n$ vertices.
:::

:::write rounded proof | Round off the corners
A Reuleaux triangle of width $1$ is given, with its interior, and a number $r > 0$. Let $K$ be the set of all points whose distance from it is at most $r$.

(a) Show that $K$ has constant width.

(b) Describe the border of $K$: which arcs with which radii does it have?

(c) Check Barbier's theorem for $K$ by adding up the arcs.
+++ hint
What happens to the two parallel tangents if all points within the distance $r$ are added?
+++
(a) In every direction each of the two touching lines moves outwards by $r$. So the width is $1 + 2r$.

(b) Outside of each arc of radius $1$ there is an arc of radius $1 + r$ around the same corner, with the angle $60^\circ$. At a corner the direction of the old border jumps. There the new border is an arc of radius $r$ around the corner. The direction makes one full turn in all, and the three large arcs have $180^\circ$ of it. *So the three small arcs share the other $180^\circ$, and each has $60^\circ$.*

(c) $3 \cdot \frac\pi3(1 + r) + 3 \cdot \frac\pi3r = \pi(1 + 2r)$. The border now has a tangent everywhere, but its curvature still jumps at the six places where two arcs meet. Everywhere else opposite radii are $1 + r$ and $r$, and their sum is the width.
:::

:::write diameter proof | No two points are farther apart
A shape has the width $w$ in every direction.

(a) Show that no two of its points have a distance larger than $w$.

(b) A Reuleaux triangle of width $1$ lies in a round hole and can be turned in it to all sides. How large must the hole be at least? Is a hole of diameter $1$ enough?
+++ hint
In (a) look at the width in the direction from one point to the other. In (b) think of the triangle with the same corners.
+++
(a) Let two points have the distance $a$. If they are the same point, $a = 0 \le w$. Otherwise take the direction from one to the other. Both points lie between the two touching lines perpendicular to it. So the width in this direction is at least $a$, and $a \le w$.

(b) The hole contains the three corners. Suppose that they lie in a circle of radius $R$ with the centre $z$. Two of the three directions from $z$ to the corners include an angle of at most $120^\circ$, so these corners have a distance of at most $\sqrt3R$. (If $z$ is a corner, $R \ge 1$ anyway.) So $1 \le \sqrt3R$, and the diameter is at least $\frac2{\sqrt3} \approx 1.155$. This is enough. Take the point of the shape that is farthest from the middle, at the distance $d$. The line through it perpendicular to the way from the middle touches the shape, because all points beyond it are farther away. So $d$ is the distance of the middle from a touching line, and we have seen that this is at most $\frac1{\sqrt3}$. So it can even turn in this hole. *A hole of diameter $1$ is too small, although the shape is nowhere wider than $1$.*
:::
