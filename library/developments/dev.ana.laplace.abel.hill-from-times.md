---
id: dev.ana.laplace.abel.hill-from-times
title: What do the times of the way down know about a hill?
status: draft
commission: the reading "what-times-know-of-hill" of the inquiry "to-algebra" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.laplace.abel.hill-from-times/checks/
mathematics: dev.ana.laplace.abel.hill-from-times/mathematics.yaml
assumes: []
---

Behind a curtain there is a hill, with a smooth track that leads down to its foot. You may let a bead go on the track at any height you like, and you measure how long it takes to come down. You do not see the track.

You try ten centimetres, then half a metre, then a whole metre. The clock always shows the same time.

:::write guess line
What does the track look like? Is it the only one with these times?
:::

## The time is a sum over heights

Let the bead start at rest at the height $h$, without friction. At the height $y$ it has lost the height $h - y$, and so it has [the speed][^energy] $\sqrt{2g(h - y)}$, whatever the track looks like.

[^energy]: The energy of motion is what the energy of height has lost: $\frac12v^2 = g(h - y)$, where $g$ is about $9.8$ metres per second squared. The bead slides, it does not roll.

Let $s(y)$ be the length of the track from the foot up to the height $y$. The piece between the heights $y$ and $y + dy$ has the length $s'(y)\,dy$. The time for it is the length divided by the speed. So

$$T(h) = \frac1{\sqrt{2g}}\int_0^h\frac{s'(y)}{\sqrt{h - y}}\,dy .$$

:::aloud
$s'(y)\,dy$ | s prime of y, d y
$\sqrt{h - y}$ | the root of h minus y
:::

[The steeper the track, the smaller $s'$][^slope]. We know $T$ for all $h$, and we look for $s$.

[^slope]: If the track has the angle $\alpha$ with the horizontal, then $s' = \frac1{\sin\alpha}$. So $s' \ge 1$ always, and $s' = 1$ for a vertical fall.

:::pause
Try a straight slope, with $s'(y) = c$ at every height. How does the time depend on $h$?
+++
$\int_0^h\frac{dy}{\sqrt{h - y}} = 2\sqrt h$. So $T(h) = \frac{2c\sqrt h}{\sqrt{2g}}$. From four times the height it takes twice as long.
:::

So a straight slope is wrong. The track has to be steeper higher up, so that a bead from above can make up for its longer way. How much steeper?

## What undoes the sum?

Take away the constant. We have two functions with

$$T(h) = \int_0^h\frac{\varphi(y)}{\sqrt{h - y}}\,dy ,$$

:::aloud
$\varphi(y)$ | phi of y
:::

we know $T$, and we want $\varphi$. Each value of $T$ is [a sum over all heights below][^weights], with weights that depend only on the distance $h - y$. This is a sum of the kind that we met in [a church with an echo](/read/dev.ana.laplace.impulse.balloon-in-a-church). The height stands in the place of the time, and the "answer to a push" is $\frac1{\sqrt t}$. There a room was a multiplication. So we look for a second room that, together with the first, does something simple.

[^weights]: ![weights]
  The weights $\frac1{\sqrt{h - y}}$ for one $h$. The heights just below $h$ count most, for there the bead is slow.

The boldest idea is to take *the same* room again.

:::pause
Two rooms one after the other have together the answer $\int_0^t\frac1{\sqrt{t - s}}\cdot\frac1{\sqrt s}\,ds$. Calculate it. Put $s = t\sin^2\theta$.
+++
$\sqrt{s(t - s)} = t\sin\theta\cos\theta$ and $ds = 2t\sin\theta\cos\theta\,d\theta$. So the integral is $\int_0^{\pi/2}2\,d\theta = \pi$. It does not depend on $t$.
:::

A room whose answer to a push is the constant $\pi$ simply adds up everything that has come, and multiplies it by $\pi$. So our sum, taken twice, is an ordinary integral. [Taken once, it is *half an integral*.][^half]

[^half]: Up to the factor $\sqrt\pi$. One can integrate $a$ times for every $a > 0$, and the numbers of times add up. This is the first problem below.

An integral can be undone. So we have what we need. Take the sum with these weights of $T$ itself:

$$\begin{aligned} &\int_0^y\frac{T(h)}{\sqrt{y - h}}\,dh \\ &\quad= \int_0^y\int_0^h\frac{\varphi(v)}{\sqrt{y - h}\sqrt{h - v}}\,dv\,dh \\ &\quad= \int_0^y\varphi(v)\int_v^y\frac{dh}{\sqrt{(y - h)(h - v)}}\,dv \\ &\quad= \pi\int_0^y\varphi(v)\,dv . \end{aligned}$$

In the third line we have added up [the same triangle][^triangle] of pairs $v < h < y$ in the other order. The inner integral is our $\pi$, with $t = y - v$.

[^triangle]: ![triangle]
  All pairs $v < h$ below $y$. First by lines of equal $h$, then by lines of equal $v$ (dotted). This is allowed since everything is absolutely integrable. [May one integrate in either order?](/atom/ana.measure.fubini)

:::atom ana.laplace.abel | Undo half an integral
Let $\varphi$ be continuous on $(0, H]$ with $\int_0^H|\varphi|$ finite, and let $T(h) = \int_0^h\frac{\varphi(y)}{\sqrt{h - y}}\,dy$. Then for $0 < y \le H$

$$\int_0^y\varphi(v)\,dv = \frac1\pi\int_0^y\frac{T(h)}{\sqrt{y - h}}\,dh .$$
:::

So $T$ determines $\varphi$. The Norwegian Niels Henrik Abel [published this][^abel] in 1823, when he was about twenty years old, and he asked the question as we did, with a body that falls along a curve.

[^abel]: In the *Magazin for Naturvidenskaberne*, in Norwegian, and in German in the first volume of the *Journal für die reine und angewandte Mathematik*, 1826, pages 153 to 157.

::drills undo

## The hill with equal times

For the hill $\varphi = s'$, and the sum is $\sqrt{2g}\,T(h)$. So the theorem gives the length of the track at once, from the times:

$$s(y) = \frac{\sqrt{2g}}\pi\int_0^y\frac{T(h)}{\sqrt{y - h}}\,dh .$$

:::pause
Now let $T(h) = \tau$ be the same for all heights. What is $s(y)$?
+++
$s(y) = \frac{\sqrt{2g}\,\tau}\pi\cdot2\sqrt y$. The length is proportional to the *root* of the height.
:::

So the height is proportional to the square of the length, $s^2 = 8ry$ with $r = \frac{g\tau^2}{\pi^2}$. The pull along the track is $g$ times the slope $\frac{dy}{ds} = \frac s{4r}$. It is proportional to the distance from the foot. This is the law of a spring, and a spring too swings with the same period, whether far or near.

Which curve is this? Let it lie in a vertical plane and go upwards all the time. Then $x'^2 + 1 = s'^2$, where $x$ is the horizontal way as a function of the height. With $s' = \sqrt{\frac{2r}y}$ we get $x' = \sqrt{\frac{2r}y - 1}$. Put $y = r(1 - \cos\varphi)$:

:::pause
Calculate $\frac{dx}{d\varphi}$ and then $x$. You need $\frac{1 + \cos\varphi}{1 - \cos\varphi} = \left(\frac{1 + \cos\varphi}{\sin\varphi}\right)^2$.
+++
$\frac{2r}y - 1 = \frac{1 + \cos\varphi}{1 - \cos\varphi}$, so $x' = \frac{1 + \cos\varphi}{\sin\varphi}$ for $0 < \varphi \le \pi$, with the value $0$ at $\pi$. As $\frac{dy}{d\varphi} = r\sin\varphi$, we get $\frac{dx}{d\varphi} = r(1 + \cos\varphi)$, and $x = r(\varphi + \sin\varphi)$.
:::

This is [a *cycloid*][^cycloid], the curve that a point on the rim of a wheel draws while the wheel rolls. Here the wheel has the radius $r$ and rolls below a ceiling. Christiaan Huygens had found long before Abel that on this curve all times are equal. He began with the curve. Abel began with the times.

[^cycloid]: ![cycloid]
  Half an arch of the cycloid. The three beads are let go at the same moment and arrive at the same moment. The dots show where they are after half of the time.

:::pause
How high can such a hill be, in a vertical plane?
+++
We needed $s' \ge 1$, and $s' = \sqrt{\frac{2r}y}$. So $y \le 2r$. At the height $2r$ the track is vertical. With the time $\tau$ this is $\frac{2g\tau^2}{\pi^2}$. For one second it is about $2$ metres.
:::

::drills hill

## What the times do not tell

The theorem says that the times determine the *length* up to each height. Is this the hill?

:::pause
Find another track with the same times, one that is not in a plane.
+++
Bend the plane of the track, as one rolls up a sheet of paper, with the vertical lines kept vertical. Heights and lengths do not change, so the times do not change either. The track can wind like the stairs in a tower.
:::

So the times know [how steep the track is][^steep] at each height, and nothing about the direction in which it goes. This is all that the bead feels.

[^steep]: We have assumed that the height falls all the way. If the track goes down and up again in between, the bead from a lower place may never come to the foot, and the sum over heights has to be written differently.

And not every list of times belongs to a hill. The theorem finds a $\varphi$ for every smooth $T$, but a real track needs $s' \ge 1$.

:::write proportional line
Is there a track on which the time is proportional to the height, so that from half the height it takes half the time, for all heights up to one metre?
:::

No bead comes down faster than one that falls freely, and this takes [the time][^free] $\sqrt{\frac{2h}g}$. A time $ch$ is smaller than this if $h$ is small enough.

[^free]: $s' \ge 1$ in the integral gives $T(h) \ge \frac{2\sqrt h}{\sqrt{2g}} = \sqrt{\frac{2h}g}$. The formula for $T = ch$ gives $s(y) = \frac{\sqrt{2g}}\pi\cdot\frac43c\,y^{3/2}$, and near the foot this would be shorter than the height.

:::recall proportional
No. Near the foot the bead would have to be faster than a free fall.
:::

:::recall guess
It is a cycloid, if it lies in a vertical plane and never turns back. If it may wind, there are many tracks, and all have the same length up to each height.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The time of the way down is a sum over the heights below, with the weights $\frac1{\sqrt{h - y}}$.
- The same sum taken twice is $\pi$ times an ordinary integral. So it is half an integral, and it can be undone.
- The times determine how long the track is up to each height, and so how steep it is. They do not tell in which direction it goes.
- Equal times mean that the height is proportional to the square of the length. In a vertical plane this is a cycloid.
:::

:::write proof proof | From memory
Let $\varphi$ be continuous on $[0, H]$ and $T(h) = \int_0^h\frac{\varphi(y)}{\sqrt{h - y}}\,dy$. Suppose that $T(h) = 0$ for all $h \in (0, H]$. Show that $\varphi = 0$.
+++ hint
Take the sum with the same weights once more.
+++
For $0 < y \le H$ we have $0 = \int_0^y\frac{T(h)}{\sqrt{y - h}}\,dh = \int_0^y\varphi(v)\int_v^y\frac{dh}{\sqrt{(y - h)(h - v)}}\,dv$. The order of the integrals may be exchanged, since with $|\varphi|$ everything is finite. The inner integral is $\pi$: put $h = v + (y - v)\sin^2\theta$. So $\int_0^y\varphi = 0$ for all $y$. Differentiate, and $\varphi(y) = 0$.
:::

## Problems

::problem x.ana.laplace.half

:::write valley short | A valley with two sides
A bead swings in a valley without friction. The left side and the right side both go up all the way from the lowest point. For each height $h$ you measure the time $W(h)$ of one full swing, from the height $h$ on the left to the height $h$ on the right and back. What do these times tell about the two sides? In a valley that is the same on both sides all full swings take the same time. Is there another valley in a vertical plane with the same times?
+++ hint
Write $s_1$ and $s_2$ for the two lengths up to the height $y$. The bead passes each side twice in a full swing.
+++
$W(h) = \frac2{\sqrt{2g}}\int_0^h\frac{s_1'(y) + s_2'(y)}{\sqrt{h - y}}\,dy$. By the theorem $W$ determines the sum $s_1(y) + s_2(y)$ for every height, and only this. In the equal valley $s_1 + s_2 = 2\sqrt{8ry}$. Take $s_1 = \sqrt{8r_1y}$ and $s_2 = \sqrt{8r_2y}$ with $\sqrt{r_1} + \sqrt{r_2} = 2\sqrt r$. For $r_1 \ne r_2$ these are two halves of different cycloids. Together they form a crooked valley, and up to the height of the lower one, $2\min(r_1, r_2)$, every full swing takes the same time as in the equal valley.
:::
