---
id: dev.ana.flux.work.round-the-lake
title: When does the work depend on the way?
status: draft
commission: the reading "when-does-way-matter" of the inquiry "flux" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.flux.work.round-the-lake/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Cycle round a lake and come back to your own door. However hilly the road was, it has gone up exactly as much as it has gone down. You are as high as you were.

The wind owes you no such balance. With bad luck you have it in your face all the way round, while those who cycle the other way have it at their backs. What is the difference between the slope and the wind?

:::write guess line
Suppose that the wind blows everywhere with the same strength from the west. Can you then have it against you all the way round the lake?
:::

## Adding up along a way

Both the slope and the wind are arrows, one at each place. Let $F(x)$ be the arrow at the place $x$ of the plane. What it does for somebody who takes a small step $h$ depends on the direction: all of it counts if the step goes along the arrow, nothing if it goes across, and it counts negatively if the step goes against it. So one takes the product $\langle F(x), h\rangle$, the length of the step times the part of the arrow in its direction.

Walk along [a path][^path] $\gamma(t)$ for $a \le t \le b$. In the short time $dt$ the step is $\gamma'(t)\,dt$. Add up all the steps:

$$\int_\gamma F = \int_a^b \langle F(\gamma(t)), \gamma'(t)\rangle\,dt .$$

This is called the *work* of the field $F$ along $\gamma$. If you go the same way backwards, all the steps change their sign, and so does the work. If you go it faster or more slowly, the work is the same, for what the step gains in length it loses in time.

[^path]: ![steps]
  The arrows of a field, and a way through them. Where the way runs along the arrows, the work grows, where it runs across, it does not.
  A path is continuous here, and consists of finitely many pieces with continuous $\gamma'$. So it may have corners.

:::pause
The wind blows everywhere with the same arrow $w$. How large is its work round the lake?
+++
$\int_a^b \langle w, \gamma'(t)\rangle\,dt = \langle w, \gamma(b) - \gamma(a)\rangle$, and for a way that comes back to its beginning this is $0$. An even wind is as fair as the slope: what it takes from you on one shore it gives back on the other. To blow against you all the way round, it has to turn with you.
:::

## Along a hill

Let $f(x)$ be the height of the ground. The arrow of the slope points uphill, where it is steepest, and is as long as it is steep there: $F = \operatorname{grad} f$. By the chain rule the height along the way changes at the rate

$$\frac d{dt}\,f(\gamma(t)) = \langle \operatorname{grad} f(\gamma(t)), \gamma'(t)\rangle .$$

This is exactly what is added up in the work. So the work is [the sum of all changes of the height][^sign], $f(\gamma(b)) - f(\gamma(a))$. It depends on where you begin and where you end, and on nothing in between. That is why the road owes you a balance.

[^sign]: Here the arrows point uphill. The force of gravity points downhill, so a force with the energy $V$ is $F = -\operatorname{grad}V$, and its work is $V(\gamma(a)) - V(\gamma(b))$: what the energy of the place loses.

And what if somebody gives you a field of arrows and says nothing about a hill? How could one find out whether there is one?

Go and see. Choose a place $p$, call its height $0$, and walk. The height of a place $x$ is the work that you have collected when you arrive there. This works if it does not matter which way you take. And then the hill that you find [really has the arrows as its slope][^edge]: from $x$ go on by a short step $s$ to the east, and the work grows by nearly $s$ times the eastern part of $F(x)$.

[^edge]: This is the [theorem on areas and slopes](/read/dev.ana.integral.fundamental-one.broken-milometer), once in each direction. $F$ must be continuous, so that the arrow hardly changes along a short step.

:::atom ana.flux.work | When the way does not matter
Let $U$ be an open region of the plane or of space in which any two points can be joined by a path. For a continuous field $F$ on $U$ the following say the same:
- $F$ is the slope of a function $f$ on $U$ with continuous partial derivatives;
- the work of $F$ along every closed path in $U$ is $0$;
- the work of $F$ along a path in $U$ depends only on its two ends.

If this is so, the work from $p$ to $q$ is $f(q) - f(p)$, and $f$ is determined up to a constant.
:::

:::pause
Why do the closed paths and the pairs of paths say the same?
+++
Take two ways from $p$ to $q$. Go along the one and come back along the other. This is a closed path, and its work is the difference of the two. Conversely, cut a closed path at one of its places. It consists of a way there and a way back, and the way back, reversed, is a second way there. So all closed paths have the work $0$ exactly if two ways with the same ends always have the same work.
:::

::live ana-flux/own-loop

::drills hill

## Look closely

To try all closed paths is hopeless. Is there something that one can test at each place?

If $F = (P, Q)$ is the slope of $f$, then $P = \frac{\partial f}{\partial x}$ and $Q = \frac{\partial f}{\partial y}$. If these can be differentiated once more, with continuous derivatives, then [the order does not matter][^order], and

$$\frac{\partial Q}{\partial x} = \frac{\partial P}{\partial y} .$$

[^order]: Walk round a small rectangle, east, north, west, south. The rise of $Q$ from the left side to the right one must be made up by the rise of $P$ from the lower side to the upper one.

The number $\frac{\partial Q}{\partial x} - \frac{\partial P}{\partial y}$ is called the *curl* of the field. Think of a small wheel with paddles, floating at that place. If the curl is not $0$, then there is no hill, not even a small one near this place.

:::pause
The wind turns round the origin like a merry-go-round, $F(x, y) = (-y, x)$. What is its curl? How large is its work round a circle with the radius $R$ about the origin?
+++
The curl is $1 - (-1) = 2$. On the circle $(R\cos t, R\sin t)$ the arrow is $(-R\sin t, R\cos t)$, which is also the velocity of the walk. So the work is $\int_0^{2\pi} R^2\,dt = 2\pi R^2$. This is the wind that you have at your back all the way round. Turn round, and you have it in your face.
:::

And the other way? Suppose that the curl is $0$ at every place. Is there a hill? On the whole plane, yes. One can write it down. Walk to each place along the straight line from the origin:

$$f(x) = \int_0^1 \langle F(tx), x\rangle\,dt .$$

If the curl is $0$, this function [has the slope $F$](/atom/ana.forms.poincare). The formula asks only that the straight line from the origin to $x$ lies in the region. So it works on a disc, and on every region with a point from which one can see all the others.

## Round a hole

:::pause no
The curl of a field with continuous derivatives is $0$ at every place at which there is water, all round a lake with an island. The field is defined on the water only. Must it be the slope of a hill?
+++
On the water there is no point from which one can see all the others. So the formula fails. That alone decides nothing, for there might be a hill all the same. But here the conclusion can fail too, as we shall see.
:::

Let the island be the origin alone, and let the arrows run round it again, but shorter and shorter towards the outside, in the ratio of one over the distance:

$$F(x, y) = \left(\frac{-y}{x^2 + y^2},\ \frac x{x^2 + y^2}\right) .$$

:::pause
Calculate the curl, and the work round the circle with the radius $R$.
+++
$\frac{\partial Q}{\partial x} = \frac{y^2 - x^2}{(x^2 + y^2)^2}$ and $\frac{\partial P}{\partial y} = \frac{y^2 - x^2}{(x^2 + y^2)^2}$. So the curl is $0$ everywhere outside of the origin. On the circle the arrow has the length $\frac1R$ and points forward, so the work is $\frac1R\cdot2\pi R = 2\pi$. It does not depend on $R$, and it is not $0$.
:::

Each small piece is in order, and the whole is not. How can that be? Look for the hill all the same. In every region that one can see from one point there is one, and it is well known: *the angle*. The arrows are the slope of the angle at which one sees a place from the origin. Go once round the island, and the angle has grown by $2\pi$. You are back at the same place, and the hill has [one storey more][^garage].

[^garage]: ![garage]
  The angle as a height. It is the ramp of a car park. Every small piece of it is an honest slope, and still one comes back one storey higher.

:::atom ana.forms.false-exact | Is a curl of zero enough?
Let $F$ be a smooth field on an open region of the plane, and let its curl be $0$ everywhere. Then $F$ is the slope of a function on the region.
:::

This is wrong, and the ramp shows it. The work of this field round a closed path tells how often the path runs round the origin, $2\pi$ for each turn against the clock and $-2\pi$ for each turn with it. It does not depend on anything else. So the way does matter here, but only as far as it goes round the hole.

::live ana-flux/own-loop show=hole

::drills hole

:::recall guess
This was your guess about the wind from the west.
:::

:::write whole-proof proof | No balance, no hill, with nothing in front of you
Let $F(x, y) = (-y, x)$. Show in two ways that $F$ is not the slope of any function with continuous partial derivatives on the plane: by a closed path, and by looking at one place closely.
+++ hint
For the first way one circle is enough. For the second suppose that there is a function $f$, and differentiate twice.
+++
If $F$ were the slope of $f$, the work round every closed path would be the change of $f$ from the beginning to the end, which is $0$. But round the circle $(\cos t, \sin t)$ it is $\int_0^{2\pi} (\sin^2t + \cos^2t)\,dt = 2\pi$.

If $\frac{\partial f}{\partial x} = -y$ and $\frac{\partial f}{\partial y} = x$, then both have continuous partial derivatives, so $f$ has continuous second ones, and the two mixed ones agree. But $\frac\partial{\partial y}(-y) = -1$ and $\frac\partial{\partial x}(x) = 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Work adds up arrows along a way. Only the part in the direction of the step counts.
- The way does not matter exactly if the arrows are the slope of a hill. To find the hill, choose a point and walk.
- The curl tests each small place. If it is not $0$, there is no hill.
- If it is $0$ everywhere, there is a hill on every region that can be seen from one of its points. Round a hole a whole storey may be missing.
:::

## Problems

:::write find short | Is there a hill?
Decide for each field on the plane whether it is the slope of a function, and find the function if there is one: $(2xy,\ x^2 + 1)$, $(y^2,\ x^2)$, $(\cos x,\ e^y)$.
+++ hint
First look at the curl.
+++
The curl of the first is $2x - 2x = 0$, and walking gives $x^2y + y$. The curl of the second is $2x - 2y$, which is $0$ on one line only, so there is no function. The curl of the third is $0$, and the function is $\sin x + e^y$. In each case one may add a constant.
:::

:::write central proof | A pull towards one point
Let $F(x) = h(|x|)\,\frac x{|x|}$ for $x \ne 0$ in the plane, with a continuous function $h$ of the distance, defined for all positive numbers. The plane without a point has a hole. Is there a hill all the same?
+++ hint
How does the distance $|x|$ change along a path?
+++
Yes. Let $H$ be a function with $H' = h$ for positive numbers. The slope of $|x|$ is $\frac x{|x|}$, so by the chain rule the slope of $H(|x|)$ is $h(|x|)\frac x{|x|} = F(x)$. So the work depends only on the distances at the beginning and at the end. A hole makes it possible that a storey is missing. It does not force it.
:::

:::write perpetual short | Free of charge
Somebody proposes an engine: a wheel that is driven round and round by a force that depends only on the place, and that is the slope of an energy. What do you say? What changes if the engine stands beside a whirlpool?
+++
On each round the work is the change of the energy between the beginning and the end, so $0$. If anything at all is lost by friction, the wheel comes to rest. The push of the water in a whirlpool is not a slope on a region that surrounds its middle, and it can do work on every round. But then the work is taken from the water, and something must keep the whirlpool going.
:::
