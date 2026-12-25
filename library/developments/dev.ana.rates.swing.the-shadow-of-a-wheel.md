---
id: dev.ana.rates.swing.the-shadow-of-a-wheel
title: Why does nearly everything swing in the same way?
status: draft
commission: the reading "why-nearly-everything-swings" of the inquiry "first-equations" in docs/proposals/levels, written on issue 1636
checks: dev.ana.rates.swing.the-shadow-of-a-wheel/checks/
mathematics: dev.ana.rates.swing.the-shadow-of-a-wheel/mathematics.yaml
assumes: []
---

Push down the corner of a parked car and let go. Tap a boat, a branch, a ruler that sticks out over the edge of the table. Each goes to and fro. Push twice as hard, and it swings about twice as far, but it does not take longer about it. What do a car, a boat and a branch have in common?

There is a second riddle. The [time of a small swing of keys on a thread](/read/dev.phys.observers.one-constant.keys-on-a-string) is a constant times $\sqrt{l/g}$, and the experiment gives about $6.28$ for the constant. That looks like $2\pi$. But $2\pi$ belongs to a circle, and the keys only go to and fro.

:::write guess line
Where could the circle be? Guess. A picture is enough.
:::

## The shadow of a wheel

Take a spring with a weight on it. Let $x$ be the distance of the weight from its place of rest, positive on one side and negative on the other. The spring pulls it back, and the pull is in proportion to $x$: twice as far out, twice the pull. So the velocity changes at the rate

$$x'' = -\omega^2x$$

with some number $\omega > 0$. I write the constant as a square because it is positive, and because it will pay off at once.

Now let a point run round on a circle of the radius $R$, with steady speed, so that its angle grows by $\omega$ in each unit of time. Let light fall from above, and [look only at its shadow on the floor][^wheel]. The shadow is at

$$x(t) = R\cos(\omega t),$$

and it goes to and fro. What is its acceleration?

[^wheel]: ![wheel]
  Twelve pictures of a point on a wheel, at equal intervals of time, and its shadow. In the middle the shadow is fast, at the ends it lingers.

:::pause
Differentiate twice. What do you notice?
+++
$x' = -\omega R\sin(\omega t)$ and $x'' = -\omega^2R\cos(\omega t) = -\omega^2x$. The shadow moves exactly as the weight on the spring does.
:::

There is the circle. The weight on the spring does not go round, but it moves like the shadow of something that does. And one turn of a wheel takes the time

$$T = \frac{2\pi}\omega,$$

whether the wheel is small or large. This is why the time of a swing does not depend on how wide it is. A swing twice as wide has twice the way to go. But at each corresponding place the pull is twice as strong, and so the speed is twice as large.

## Is every such motion a shadow?

We have found *some* motions with $x'' = -\omega^2x$. Perhaps there are others. A motion begins with a place $p$ and a velocity $v$, and both can be chosen. Is there a wheel for each choice?

The point on the wheel can start at any angle $\varphi$, and the wheel can have any radius. At the time $0$ the shadow of the point $R\,(\cos\varphi, \sin\varphi)$ has the place $R\cos\varphi$. If the wheel turns clockwise, [the shadow has the velocity $\omega R\sin\varphi$][^arrow]. So we need the point with the coordinates $\left(p, \frac v\omega\right)$, and there is always exactly one.

[^arrow]: ![arrow]
  Place and velocity at the beginning make an arrow. Its length is the width of the swing.

:::pause
Let $\omega = 2$. The weight starts at $p = 3$ with the velocity $v = 8$. How far out will it swing?
+++
The arrow is $(3, 4)$, and its length is $5$. So it swings out to $5$ and to $-5$.
:::

So there is a shadow for every beginning. Could another motion begin in the same way and go on differently? Here is a way to see that it can't. It is worth remembering, because it needs no formula for the solution.

Let $u$ be the difference of two motions with the same beginning. Then $u'' = -\omega^2u$ as well, and $u$ begins with the place $0$ and the velocity $0$. Look at the number $E = (u')^2 + \omega^2u^2$. Its slope is $2u'\,(u'' + \omega^2u) = 0$. So $E$ never changes, and at the beginning it is $0$. But a sum of two squares is $0$ only if both are. So $u = 0$ for ever.

:::atom ana.rates.swing | The motion that is pulled back in proportion
Let $\omega > 0$. For each place $p$ and each velocity $v$ there is exactly one motion with $x'' = -\omega^2x$, $x(0) = p$ and $x'(0) = v$. It is $x(t) = R\cos(\omega t - \varphi)$, where $R$ and $\varphi$ are the length and the angle of the arrow $\left(p, \frac v\omega\right)$. If the arrow is not $0$, the smallest period is $\frac{2\pi}\omega$, whatever $R$ is.
:::

::drills arrow

## Keys on a rubber band

Now an experiment. Hang your keys on a long rubber band, or on a chain of small ones. They pull it down by a length $d$ and rest there. Pull them a little further, and let go. They bob up and down. How long does one bob take?

At rest the band pulls up as strongly as the weight pulls down. If the pull of the band is in proportion to its stretch, then at the stretch $d$ it changes the velocity at the rate $g$, and at a stretch longer by $x$ at the rate $g\,\frac{d + x}d$. The weight takes away $g$. What is left is $-\frac gd\,x$.

:::pause
So what is the time of one bob? You know this formula. From where?
+++
$\omega^2 = \frac gd$, so $T = 2\pi\sqrt{\frac dg}$. It is the time of small swings on a *thread of the length $d$*. The keys bob exactly as quickly as they would swing on a thread that is as long as the stretch.
:::

You need neither a clock nor the number $g$ to test this. Hang a second weight beside the first, on a thread [as long as the stretch][^band]. Let both go at the same moment, and see how long they stay together.

[^band]: ![band]
  The stretch $d$ is the length by which the keys have pulled the band down. The thread on the right is just as long, measured to the middle of the weight.

:::note
*What to expect.* A stretch of $25$ centimetres gives one second for each bob. Keep the swing on the thread small, less than about fifteen degrees to each side. Rubber does not pull quite in proportion to its stretch, and it has some weight itself. So don't be surprised if the two part after some time. A steel spring does better. These are calculations. We have not done the experiment.
:::

If the two do not keep together, the reason can be found. Hang something light on the keys, a tenth of their weight. If the pull is in proportion, the band gets longer by one tenth of $d$. If it gets longer by more than that, the band is softer near this place than we thought, and then it bobs more slowly than the thread swings. What counts is not the whole stretch, but how the pull changes *near the place of rest*.

This last remark is the key to the first riddle.

## Why nearly everything

A car is not a spring, a branch is not a spring, and keys on a thread are not either. Let us describe them all in the same way. Let one number $x$ tell how far the thing is from its place of rest, and let

$$x'' = -V'(x) .$$

Here [$V$ is a landscape][^valley], and the thing is pushed downhill, the more strongly the steeper it is there. It can rest where $V' = 0$, and we suppose that $x = 0$ is a lowest point.

[^valley]: ![valley]
  A landscape, in green, and the parabola that fits it best at the lowest point, in red. Near the bottom one can hardly tell them apart.

What does $V'$ look like near $0$? At $0$ it is $0$. And near $0$ [every slope is nearly a straight line](/read/dev.ana.deriv.taylor.wandering-centre): $V'(x)$ is about $V''(0)\,x$. So the push is about $-V''(0)\,x$, in proportion to the distance. That is a spring, with $\omega^2 = V''(0)$.

So the car, the boat and the branch have nothing in common but this: each rests at a lowest point, and near a lowest point a landscape is nearly a parabola. The parabola doesn't come from the thing. It comes from looking closely.

:::atom ana.rates.small-swings | Why nearly everything swings
Let $V$ have a continuous second derivative near $0$, with $V'(0) = 0$ and $V''(0) = \omega^2 > 0$. For every $\varepsilon$ between $0$ and $\omega$ there is a $\delta > 0$ such that every motion with $x'' = -V'(x)$ that is let go at a distance less than $\delta$ from $0$, but not at $0$, is periodic, and its period lies between $\frac{2\pi}{\omega + \varepsilon}$ and $\frac{2\pi}{\omega - \varepsilon}$.
:::

It is not obvious that a small error in the push gives a small error in the time, for a swing goes on for long. [The proof](/atom/ana.rates.small-swings) puts the motion between two springs. One is a little stiffer than the landscape near $0$ is anywhere, the other a little softer. The motion then comes through the middle later than the shadow for the stiff spring, and earlier than the one for the soft spring. Not only the first time, but each time.

:::pause
For keys on a thread of the length $l$ the angle $\theta$ to the vertical follows $\theta'' = -\frac gl\sin\theta$. What is $V$, and what is the time of small swings?
+++
$V(\theta) = -\frac gl\cos\theta$, with $V''(0) = \frac gl$. So the time is nearly $2\pi\sqrt{\frac lg}$, and this is the constant that units alone could not give. It holds for small swings. A swing of $90$ degrees to each side takes about $18$ percent longer.
:::

## Is it really every lowest point?

:::pause no
Does everything that rests at a lowest point have small swings that all take about the same time? Think of the conditions in the theorem before you answer.
+++
We needed $V''(0) > 0$, and that $V$ has a second derivative at all. For $V(x) = x^4$ the point $0$ is the lowest, but $V''(0) = 0$. There is no spring at the bottom. For $V(x) = |x|$ the landscape has a corner.
:::

What do such things do? Let $x'' = -4x^3$, from the landscape $x^4$. If $x(t)$ is a motion, then so is $y(t) = \lambda\,x(\lambda t)$, for both sides of the equation are multiplied by $\lambda^3$. So a swing half as wide takes *twice as long*. The smaller the swings get, the slower they are, and there is no limit.

The landscape with a corner you know well. A ball that jumps on a hard floor falls into a corner, and there it is thrown back. If it loses nothing, a jump from the height $h$ takes the time $2\sqrt{2h/g}$, so a jump a quarter as high takes *half* the time. You can hear this with any ball: the lower it jumps, the faster the clicks.

Here is a test, then, that you can do with your ears or your eyes. *Do wide and narrow swings keep time with each other?* If so, and if the landscape is smooth, there is a parabola at the bottom.

::live returns

::drills valley

:::recall guess
This was your guess about the place of the circle.
:::

:::write whole-proof proof | Only one motion, with nothing in front of you
Let $\omega > 0$. Prove that two motions on the whole line of time with $x'' = -\omega^2x$ agree for all times if they have the same place and the same velocity at the time $0$. Then prove that every motion with this law satisfies $x\!\left(t + \frac\pi\omega\right) = -x(t)$ for all $t$.
+++ hint
Which number stays the same for the difference?
+++ hint
For the second part you may use the first, or the formula for all motions.
+++
Let $u$ be the difference. Then $u'' = -\omega^2u$ and $u(0) = u'(0) = 0$. The function $E = (u')^2 + \omega^2u^2$ has the slope $2u'u'' + 2\omega^2uu' = 2u'(u'' + \omega^2u) = 0$, so it is constant. It is $0$ at the time $0$, so it is always $0$, and since both squares are at least $0$ and $\omega \ne 0$, we get $u = 0$.

Let $x$ be a motion with $x(0) = p$ and $x'(0) = v$. The function $p\cos\omega t + \frac v\omega\sin\omega t$ satisfies the law and has the same beginning. So it is $x$. If $t$ grows by $\frac\pi\omega$, then $\omega t$ grows by $\pi$, and cosine and sine change their signs.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | One number tells where the thing is. The push depends on this number alone, and nothing is lost by friction. |
| **Follows** | With a pull in proportion to the distance the motion is the shadow of a steady rotation, with the period $\frac{2\pi}\omega$. Near a lowest point with $V'' > 0$ small swings are periodic, with a period near $\frac{2\pi}{\sqrt{V''(0)}}$. |
| **To be measured** | Whether your keys keep time with the thread. |
| **Ends where** | the second derivative is $0$ or missing, where the swings are wide, or where friction is so strong that nothing swings at all, as for a door with a closer. A thing with many parts, like a wine glass, has many swings at once. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something goes to and fro, look for the wheel whose shadow it is. Then width and beginning are one arrow.
- Near a lowest point nearly every landscape is a parabola. So nearly everything is a spring, if you look closely enough.
- To show that two motions agree, find a sum of squares that does not change.
- Whether wide and narrow swings take the same time tells you what the bottom looks like.
- A weight on a spring bobs like a thread as long as the stretch.
:::

## Problems

:::write car short | How quickly does a car bob?
Four people who weigh $300$ kilograms together get into a car, and it sinks by $4$ centimetres. With the people the body of the car has a mass of $1500$ kilograms. The springs pull in proportion to their stretch. How long does one bob take, if the shock absorbers are worn out? Use $g = 9.8$ metres per second in each second. How deep would the car sink if one could take it off its springs and set it down again with the people inside?
+++ hint
The second question answers the first.
+++
The weight of $300$ kilograms gives $4$ centimetres, so that of $1500$ kilograms gives $20$ centimetres. This is the whole stretch $d$, and the car bobs like a thread of $20$ centimetres: $T = 2\pi\sqrt{0.2/9.8}$, about $0.9$ seconds.

Good shock absorbers see to it that it does not swing on.
:::

:::write bottle short | A bottle that stands in the water
A tall bottle with some sand in it floats upright in a pool. It is a cylinder and goes down to the depth $d$. You push it down a little and let go. Leave aside that the water has to move too. How long does one bob take? Then think: will the true time be longer or shorter?
+++ hint
By the law of Archimedes the water pushes up with the weight of the water that has been displaced.
+++
At rest the displaced water weighs as much as the bottle. If the bottle is deeper by $x$, the push is $\frac{d + x}d$ times that weight. So $x'' = -\frac gd\,x$, as for the rubber band, and $T = 2\pi\sqrt{d/g}$. The bottle bobs like a thread that is as long as the part under water.

Some water has to be moved to and fro as well. The same push then has to move more mass, so the true time should be longer.
:::

::problem x.ana.rates.taps

::problem x.phys.force.tunnel
