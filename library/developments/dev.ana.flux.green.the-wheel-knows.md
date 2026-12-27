---
id: dev.ana.flux.green.the-wheel-knows
title: What does a walk round a field know about its inside?
status: draft
commission: the reading "what-loop-surrounds" of the inquiry "flux" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.flux.green.the-wheel-knows/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

There is an instrument with two arms and a small wheel. One end is fixed to the table beside a map. At the other end there is a pin. You lead the pin once round a lake on the map, slowly along the shore, until you are back where you began. Then you read off the wheel how large the lake is.

The pin has never been on the water. It does not know whether there is a bay behind the next headland. How does the wheel know the area?

:::write guess line
What do you think the wheel does while the pin runs along the shore? Does it always turn in the same direction?
:::

## A field that measures area

Forget the instrument for a moment and take a pencil. Is there any sum along the border of a region that gives its area?

For a region between a curve and the $x$-axis one knows such a sum: height times step to the side. Let us take the other direction, $x$ times the step upwards. This is [the work of a field](/read/dev.ana.flux.work.round-the-lake), namely of the arrows

$$F(x, y) = (0,\ x) ,$$

which all point upwards on the right side and downwards on the left, the more strongly the further out. Walk [round a rectangle][^rectangle] from $a$ to $b$ and from $c$ to $d$, with the inside on your left. On the way east and on the way west the arrows are across, and there is no work. On the right side you go up, and the work is $b\,(d - c)$. On the left side you go down, and it is $-a\,(d - c)$.

[^rectangle]: ![rectangle]
  The arrows $(0, x)$ and a walk round a rectangle. Only the two upright sides count.

Together this is $(b - a)(d - c)$, the area.

:::pause
Would the field $(-y, 0)$ do as well? And $\left(-\frac y2, \frac x2\right)$? And $(-y, x)$?
+++
The first gives the area too, from the two level sides: on the lower one, going east, $-c\,(b - a)$, on the upper one, going west, $d\,(b - a)$. The second is half of the sum of $(-y, 0)$ and $(0, x)$, so it also gives the area. The third gives twice the area.
:::

What do these fields have in common? Each time it is the difference between opposite sides that counts. For a field $F = (P, Q)$ the work on the right side minus the left one is $\int_c^d \big(Q(b, y) - Q(a, y)\big)\,dy$, and the difference is what $Q$ gains on the way from the left to the right, $\int_a^b \frac{\partial Q}{\partial x}\,dx$. The two level sides give the same with $P$, and with the opposite sign. So

$$\text{work round the rectangle} = \int_c^d\!\!\int_a^b \left(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\right) dx\,dy .$$

What stands in the bracket is the [curl][^curl]. For $(0, x)$, for $(-y, 0)$ and for $\left(-\frac y2, \frac x2\right)$ it is $1$ everywhere, and that is why they measure area.

[^curl]: The curl told us whether a field can be the slope of a hill near a place. Now we see what it measures if it is not $0$: the work round a small rectangle, divided by its area, tends to it when the rectangle shrinks to the place.

## Neighbours cancel

A lake is no rectangle. But put two rectangles side by side, so that they have a side in common, and [walk round each of them][^neighbours]. The common side is walked twice, once up and once down. The two parts cancel. What is left is a walk round the outer border of both together.

[^neighbours]: ![neighbours]
  Two walks. On the side between them they go in opposite directions, so there everything cancels, whatever the field is.

This holds for any number of squares. Cover the map with squared paper, and colour some squares. If you walk round each coloured square and add up all the work, every side between two coloured squares falls out. Only the sides at the border stay. On the other side of the equation the areas simply add up.

::live ana-flux/own-squares

:::pause
Colour all the squares round a hole. What does the sum of all the walks consist of now? In which direction is the inner border walked?
+++
The outer border is walked with the coloured region on the left, so counterclockwise. The inner one is walked with the coloured region on the left as well, and seen from the hole this is clockwise. The sum is still the integral of the curl over the coloured squares, without the hole.
:::

For a shore that is not made of steps, one would like to take finer and finer paper. For the area this works well. [For the work it is not so easy][^stairs], since a staircase along a slanting shore does not get shorter when the steps get smaller. But there is a proof that needs no squares at all.

[^stairs]: Between the staircase and the shore lies a thin strip, and in it the work of the difference goes to $0$, because the field hardly changes there. For a shore of finitely many smooth pieces this can be made exact with some patience. The proof [behind the name of the theorem](/atom/ana.flux.green) goes another way. It writes each function as a sum of the functions $\frac1{z - \zeta}$, whose integral round a closed path counts turns.

:::atom ana.flux.green | What a walk round a region counts
Let $D$ be a bounded open region whose border is one closed path $\gamma$ of finitely many smooth pieces, which does not cross itself and is run through once with the inside on the left. Let $F = (P, Q)$ have continuous first derivatives on an open set that contains $D$ and its border. Then
$$\int_\gamma F = \int_D \left(\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}\right) dx\,dy .$$
In particular the work of $\left(-\frac y2, \frac x2\right)$ along the border is the area of $D$.
:::

The field must be in order on *all* of the inside. For the arrows $\left(\frac{-y}{x^2 + y^2}, \frac x{x^2 + y^2}\right)$ the curl is $0$ wherever they are defined, and yet their work round the unit circle is $2\pi$. The theorem says nothing about it, because the inside contains the origin, where the field is not defined. If it is asked for a sum over the inside, one must be able to go everywhere inside.

::drills squares

## A rod that sweeps

Now back to the instrument. An arm of the length $a$ turns about a fixed point, the pole. At its end, the elbow, a rod of the length $b$ is hinged, and at the other end of the rod is the pin. On the rod sits [the wheel][^planimeter]. Its axis is the rod itself. So it rolls when the rod moves sideways, and when the rod moves along itself, the wheel only slides and does not turn.

[^planimeter]: ![planimeter]
  Pole, elbow, pin and wheel. The wheel counts how far its place on the rod moves across the rod.

While the pin runs along the shore, the rod sweeps over the paper. A rod that is moved sideways by $w$ sweeps the area $b\,w$. If it is moved back, the area is counted negatively. If it turns by a small angle $d\theta$ about the elbow, it sweeps the thin sector $\frac{b^2}2\,d\theta$.

What does the rod sweep in all, when the pin has run once round the lake and everything is back in its place? The other end of the rod, the elbow, only runs to and fro on a piece of its circle. Every bit of paper between the elbow's arc and the lake is swept as often in one direction as in the other. The lake remains, swept once.

And what does the wheel tell? Let its travel be $W$. If it sits at the elbow, $W$ is the sum of all sideways movements. If it sits further along the rod, it also turns when the rod turns, but [the rod comes back to its first direction][^turning]. All the turning together is $0$, so it adds nothing, neither for the wheel nor for the swept area. What remains is

$$\text{area of the lake} = b\,W .$$

[^turning]: This is where the pole must lie outside the lake. If it lies inside, arm and rod make one full turn each, and the turning does not add up to $0$.

:::atom ana.flux.planimeter | How a wheel measures a lake
Let the pin run once along the border of $D$ with the inside on its left. The border consists of finitely many smooth pieces and does not cross itself. Let the pole lie outside of $D$, and suppose that arm and rod are never in one line, so that the elbow stays on the same side all the time. Then the area of $D$ is the length of the rod times the travel of the wheel.
:::

:::pause
Show it by calculation. Let $J$ be the elbow, $e$ the direction of the rod, $n$ the direction across it, a quarter of a turn to the left, and $\theta$ the angle of $e$. The pin is $p = J + b\,e$. Calculate $\frac12\det(p, p')$, the rate at which the border collects area.
+++
We have $p' = J' + b\,\theta'n$. Since $\det(e, v) = \langle n, v\rangle$ and $\det(v, n) = \langle v, e\rangle$,
$$\tfrac12\det(p, p') = \tfrac12\det(J, J') + \tfrac b2\langle J', n\rangle + \tfrac b2\langle J, e\rangle\,\theta' + \tfrac{b^2}2\theta' .$$
The slope of $\langle J, n\rangle$ is $\langle J', n\rangle - \langle J, e\rangle\,\theta'$. So the two terms in the middle are $b\,\langle J', n\rangle$ minus half of $b$ times this slope. Over a closed way slopes add up to $0$. The first term is $\frac{a^2}2$ times the rate of the angle of the arm, and the last one $\frac{b^2}2$ times that of the rod. Both angles come back to their beginning. What is left is $b\int\langle J', n\rangle\,dt$, and $\langle J', n\rangle$ is how fast the elbow moves across the rod.
:::

::live ana-flux/own-planimeter

:::pause
What if the pole lies in the lake? Then arm and rod make one full turn. For which circle does the wheel not turn at all?
+++
One gets $b\,W + \pi\,(a^2 + b^2 - 2bc)$, where $c$ is the distance of the wheel from the elbow, measured along the rod towards the pin. If the wheel is nearer to the elbow than the pole is, $c < a$, the pin can run on the circle round the pole with the radius $\sqrt{a^2 + b^2 - 2bc}$. There the second term is the whole area, so $W = 0$. When the pin is on this circle, the line from the pole to the wheel is at a right angle to the rod. So the wheel moves along its own axis and only slides. If $c \ge a$, there is no such circle.
:::

:::recall guess
This was your guess about the wheel.
:::

It may turn forwards on one stretch of the shore and back on another. Only what is left at the end counts, and that is the lake.

:::note
*Try it without an instrument.* Draw a lake on squared paper. Choose about thirty points on its shore, read off their coordinates, and add up $\frac12(x_iy_{i+1} - x_{i+1}y_i)$ round the shore, with the lake on your left. This is the exact area of the polygon through the points, if it does not cross itself. Then count the squares, and compare.
:::

::drills wheel

:::write whole-proof proof | The rectangle, with nothing in front of you
Let $F = (P, Q)$ have continuous first derivatives on an open set that contains the rectangle $a \le x \le b$, $c \le y \le d$. Show that the work of $F$ round the rectangle, with the inside on the left, is the integral of $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ over it. Then explain why the same follows for two rectangles that have a whole side in common.
+++ hint
The two upright sides together, and the two level sides together.
+++
On the right side the walk goes up, on the left side down. So together they give
$$\int_c^d \big(Q(b, y) - Q(a, y)\big)\,dy = \int_c^d\!\!\int_a^b \frac{\partial Q}{\partial x}\,dx\,dy .$$
On the lower side the walk goes east, on the upper side west. They give
$$\int_a^b \big(P(x, c) - P(x, d)\big)\,dx = -\int_a^b\!\!\int_c^d \frac{\partial P}{\partial y}\,dy\,dx .$$
The functions are continuous, so the order of the integrations does not matter, and the sum is the claim.

For two rectangles with a common side add the two equations. The common side is run through once in each direction, so its work cancels. The walk that is left runs round the union, and the integrals add up to the one over the union.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The curl is what a small loop feels, for each unit of its area.
- Neighbours cancel. So a sum over the inside is a sum over the edge.
- A field with the curl $1$ measures area from the border alone.
- The field must be in order everywhere inside, and not only on the way.
- A rod sweeps area: its length times the sideways movement, plus something for the turning. If the turning adds up to $0$, a wheel can count it.
:::

## Problems

:::write ellipse short | An ellipse
Find the area of the ellipse $(a\cos t,\ b\sin t)$ with $a, b > 0$ from its border. Then find the work of $F = (3y,\ 5x)$ round it, with the inside on the left, without any further integral.
+++ hint
Calculate $\frac12(x\,y' - y\,x')$.
+++
$\frac12\big(a\cos t\cdot b\cos t + b\sin t\cdot a\sin t\big) = \frac{ab}2$, and from $0$ to $2\pi$ this gives $\pi ab$. The curl of $(3y, 5x)$ is $5 - 3 = 2$ everywhere, so the work is $2\pi ab$.
:::

:::write eight short | A walk that crosses itself
Somebody walks a figure of eight. The left loop has the area $5$ and is run through with its inside on the left, the right loop has the area $3$ and is run through with its inside on the right. What is the work of $(0, x)$? What does this say about a careless planimeter?
+++ hint
Take the two loops one by one.
+++
At the crossing cut the walk into two closed walks. The first gives $5$, the second, with the inside on the right, $-3$. Together $2$. So for somebody who leads the pin across its own way, each region counts as often as the walk goes round it, with a minus sign if it is on the right. Here this makes a difference of areas. A region that is run round twice in the same direction counts twice.
:::

::problem x.ana.forms.polygon
