---
id: dev.ana.spread.space.thunder
title: Why does a clap end?
status: draft
commission: the reading "why-clap-ends" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.space.thunder/checks/
mathematics: dev.ana.spread.space.thunder/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Clap your hands once, on an open field. A friend who stands 340 metres away hears nothing for about a second. Then comes one short clap, and then nothing again.

We are so used to this that it does not look like a question. But throw a stone into a pond. Behind the first ring there come others, and the water does not become smooth [as soon as the first ring has passed][^pond].

[^pond]: The pond only raises the question. Waves on water follow another law, in which long waves are faster than short ones, and the many rings come mainly from this. The page is about waves that all have the same speed.

Imagine beings who live in a plane, and a sound that can spread in this plane only.

:::write guess line
One of them claps once. What does a friend at some distance hear?
:::

## A push on a line

Let $u(x, t)$ say how much the pressure at the place $x$ differs from its usual value, at the time $t$. For sounds that are not too loud, physics gives [the equation][^sound]

$$u_{tt} = c^2\,\Delta u .$$

:::aloud
$\Delta u$ | the Laplacian of u
:::

[^sound]: Here $\Delta u$ is the sum of the second derivatives in all directions of space, $u_{xx} + u_{yy} + u_{zz}$. We take the equation from physics. In air of 15 degrees $c$ is about 340 metres in a second.

On a line this is the equation of a string. Our clap is a *push*: at the time $0$ the pressure is as usual, $u = 0$, but in a small region it is just growing, at the rate $u_t = g$. From [the endless string](/read/dev.ana.spread.string.finger-in-the-middle) we know what happens on a line:

$$u(x, t) = \frac1{2c}\int_{x - ct}^{x + ct}g(s)\,ds .$$

:::pause
Let $c = 1$, and let $g = 1$ on $[-1, 1]$ and $0$ elsewhere. What does a friend at the point $3$ notice, from the beginning to the end?
+++
Up to $t = 2$ the interval $[3 - t, 3 + t]$ does not reach the region of the push, and $u = 0$. Between $t = 2$ and $t = 4$ it covers more and more of it, and $u$ grows from $0$ to $1$. After that it covers all of it, and $u = 1$ for ever.
:::

So on a line the push never ends. The pressure rises when the news arrives, and it stays up, at every place, until the end of time.

## What a listener can know

Now to space. Everything depends on $x$ in three directions, and this looks hard. But the listener does not care for directions. They stand at one point. So let us collect only what matters for this point.

Fix the place of the listener. For $r > 0$ let $m(r, t)$ be [the average of $u$ over the sphere][^mean] of radius $r$ around them, at the time $t$. For $r \to 0$ it tends to the pressure at the listener's own place.

[^mean]: ![spheres]
  The listener is the dot. The spheres around them reach the shaded source only for radii between two bounds.

How does the average change with $r$? What flows out through a sphere is what is produced inside, and for the slopes of $u$ [this is Gauss's theorem][^gauss]:

$$4\pi r^2\,m_r = \int_{\text{ball}}\Delta u .$$

[^gauss]: The average of the slope of $u$ in the direction outwards, over the sphere, is $m_r$. So $4\pi r^2\,m_r$ is the integral of this slope over the sphere, and Gauss's theorem turns it into the integral of $\Delta u$ over the ball. There is also [a proof without the general theorem](/atom/ana.spread.space).

Sum the ball up in thin shells, use the equation $\Delta u = \frac1{c^2}u_{tt}$ on each of them, and take the slope in $r$:

$$(r^2m_r)_r = \frac{r^2}{c^2}\,m_{tt} .$$

So the averages satisfy an equation of their own. It is almost that of a string, but there are the factors $r^2$, and they are in the way. A sphere of twice the radius is four times as large.

:::pause
Calculate $(r^2m_r)_r$, and compare it with $(r\,m)_{rr}$.
+++
$(r^2m_r)_r = r^2m_{rr} + 2r\,m_r$. And $(rm)_{rr} = (m + rm_r)_r = 2m_r + rm_{rr}$. So the first is $r$ times the second.
:::

This is a stroke of luck. Put it in and divide by $r$:

$$(r\,m)_{tt} = c^2\,(r\,m)_{rr} .$$

*The radius times the average moves like a string.* It is a string on the half line $r \ge 0$, and its end at $r = 0$ is held, because $r\,m$ is $0$ there.

## The listener sits at the wall

What does the listener hear? They hear $m$ at $r = 0$. And this is the *slope* of the string $w = r\,m$ at the wall, because $w_r = m + r\,m_r$.

We know what a string does at a wall. At the time $0$ the string $w$ is at rest in the shape $0$, and it gets the speed $r\,\bar g(r)$, where $\bar g(r)$ is the average of $g$ over the sphere of radius $r$. Continue this speed beyond the wall as [an odd function][^odd]. Then

$$w(r, t) = \frac1{2c}\int_{r - ct}^{r + ct}s\,\bar g(s)\,ds .$$

[^odd]: This is easy here. Put $\bar g(-s) = \bar g(s)$, and $s\,\bar g(s)$ is odd.

:::pause
Find the slope of $w$ in $r$, at $r = 0$.
+++
The upper end gives $(r + ct)\,\bar g(r + ct)$, the lower end takes away $(r - ct)\,\bar g(r - ct)$. At $r = 0$ this is $ct\,\bar g(ct) + ct\,\bar g(ct)$. Divide by $2c$, and the slope is $t\,\bar g(ct)$.
:::

The integral has gone. On the line the listener feels everything within the distance $ct$. In space only the *surface* counts:

:::atom ana.spread.space | A sound in space
(Poisson, Kirchhoff) Let $g$ have continuous second derivatives. The only solution of $u_{tt} = c^2\Delta u$ in space with $u = 0$ and $u_t = g$ at the time $0$ is

$$u(x, t) = t \cdot \bar g,$$

where $\bar g$ is the average of $g$ over the sphere with the centre $x$ and the radius $ct$. If $g = 0$ outside of a ball of radius $\varrho$ around $0$, then $u(x, t) = 0$ as soon as $ct > |x| + \varrho$.
:::

What a listener hears now left its place exactly the time $t$ ago, and so it comes from places at the distance $ct$, from [no others][^both]. When the sphere has passed over the source, there is silence. The clap ends because every bit of it is at one distance, and is heard at one moment.

[^jump]: The theorem wants a smooth $g$. For a $g$ that jumps, the formula still makes sense, and we use it as a limit of smooth pushes.

[^both]: We have shown that a solution must look like this. That the formula is a solution for every such $g$ can be checked by differentiating under the average, [as is done here](/atom/ana.spread.space). If there is a pressure $f$ at the start as well, one more term appears, the derivative in $t$ of $t\bar f$. It too looks only at the sphere and its nearest neighbourhood.

:::pause
Let $c = 1$ and $g = 1$ in the ball of radius $1$ around $0$. ([Such a push jumps][^jump] at its edge.) The listener is at the distance $3$. What do they hear? A cap of height $h$ on a sphere of radius $R$ has the area $2\pi Rh$. For $2 \le t \le 4$ the part of the sphere in the ball is a cap of height $t - \frac{t^2 + 8}6$.
+++
The cap has the area $2\pi t\,h$, and the sphere has $4\pi t^2$. So the average is $\frac h{2t}$, and

$$\begin{aligned} u = t \cdot \frac h{2t} = \frac h2 &= \frac{6t - t^2 - 8}{12} \\ &= \frac{1 - (t - 3)^2}{12} . \end{aligned}$$

Before $t = 2$ and after $t = 4$ there is nothing. The loudest moment is $t = 3$, with $\frac1{12}$.
:::

::drills sphere

## What the beings in the plane hear

Now we can help the beings in the plane without any new equation. Think of their plane as a slice of our space, and suppose that in space nothing depends on the height. Then $u_{zz} = 0$, and what one sees in the slice is exactly a sound in the plane.

But what is a clap in the plane, if we look at it in space? It must be the same at every height. So it is not a clap at one point. It is a clap [along a whole straight line][^line], upwards and downwards without end.

[^line]: ![line]
  The plane from the side. The friend stands on it at some distance, and the clap takes place along the whole vertical line at once.

:::pause
You are the friend. All points of the line clap at the same moment. What do you hear?
+++
First the point of the line that is nearest to you, the one in the plane. Then the points a little above and below it, which are a little further away. Then points that are further still. For every later moment there are two points of the line at exactly the right distance. So it never ends.
:::

:::recall guess
In the plane a clap has a sharp beginning and no end. It becomes weaker and weaker, but it is never over.
:::

In the plane a clap begins sharply and never ends. You have heard something like it. A flash of lightning is a long path, some kilometres from one end to the other. It is over in a moment, but its parts are at different distances, and [the thunder rolls][^thunder].

[^thunder]: Echoes from hills and clouds help. But even over flat land a long flash is heard for several seconds.

How loud is it after a long time? The sphere of radius $ct$ stands over a disc in the plane. Let us look at it from above.

:::pause
A small piece of the disc, at the distance $\varrho$ from the listener, has the area $A$. Which area does the sphere have above it? How steep is the sphere there?
+++
The radius to this point of the sphere has the length $ct$, and its vertical part is $\sqrt{c^2t^2 - \varrho^2}$. The sphere is perpendicular to its radius. So the area above the piece is larger than $A$ by the factor $\frac{ct}{\sqrt{c^2t^2 - \varrho^2}}$, and there is as much below.
:::

Put this into $t\,\bar g$, with the area $4\pi c^2t^2$ of the sphere. In the plane we get

$$u(x, t) = \frac1{2\pi c}\int_{|y| < ct}\frac{g(x + y)}{\sqrt{c^2t^2 - |y|^2}}\,dy .$$

The integral is over the whole disc and not only over its rim. If $g \ge 0$ and it is not $0$ everywhere, then once the disc has covered the source, $u$ is positive for all time.

:::pause
Let $c = 1$ and $g = 1$ on the disc of radius $1$. The friend is at the distance $3$. Show that for $t > 4$ the number $u$ lies between $\frac1{2\sqrt{t^2 - 4}}$ and $\frac1{2\sqrt{t^2 - 16}}$.
+++
The points of the source have distances between $2$ and $4$ from the friend. So the root lies between $\sqrt{t^2 - 16}$ and $\sqrt{t^2 - 4}$. The area of the source is $\pi$, and $\frac\pi{2\pi} = \frac12$.
:::

So after a long time it is about $\frac1{2t}$. [Line, plane and space][^three] behave in three different ways. On the line the push stays at its full height. In the plane it fades away like $\frac1t$. In space it is over.

[^three]: ![curves]
  What a friend at the distance $3$ hears of a push of radius $1$, on a line, in a plane and in space. The three curves have different scales.

::drills plane

::live ana-spread/flash-path

## Why three?

It is worth seeing where the number three came in. In a space with $n$ dimensions a sphere grows like $r^{n - 1}$, and the averages satisfy

$$m_{rr} + \frac{n - 1}r\,m_r = \frac1{c^2}\,m_{tt} .$$

For $n = 1$ this is a string at once. For $n = 3$ the factor is $2$, and it is just what the product rule gives for $r\,m$. For $n = 2$ the factor is $1$, and [no such trick][^odd-n] works.

[^odd-n]: We take this on trust: in $5, 7, 9, \dots$ dimensions a longer trick of the same kind works, and there too it becomes silent after a push. In spaces with an even number of dimensions it never becomes silent for good, for anyone who hears anything at all.

And on the line, where the equation is simplest, a push does not end. So the silence after a clap is not a matter of course. We speak in syllables, and one note of a melody is over when the next one begins. This would be harder in a space where no sound has an end. [Three is the first number of dimensions][^first] in which they do.

[^first]: On a line an initial pressure alone does pass by, in two halves. But a push stays, and a sound in general has both.

::drills dimensions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Fix a listener and look at averages over the spheres around them. In three dimensions the radius times the average is a string that is held at the listener.
- What the listener hears is the slope of this string at its end. So they hear at the time $t$ only what comes from the distance $ct$.
- A sound in the plane is a sound in space that comes from a whole line. Its points have all distances from the nearest one on, so it never ends.
- On a line a push stays for ever, in a plane it fades like $\frac1t$, and in space it is over.
:::

:::write proof proof | From memory
Let $m(r, t)$ have continuous second derivatives for $r > 0$, and let $(r^2m_r)_r = \frac{r^2}{c^2}m_{tt}$. Show that $w = r\,m$ satisfies $w_{tt} = c^2w_{rr}$. Now let $\bar g$ be even and continuous, and let $w(r, t) = \frac1{2c}\int_{r - ct}^{r + ct}s\,\bar g(s)\,ds$. Show that $w(0, t) = 0$, and find $w_r(0, t)$.
+++ hint
Calculate both $(r^2m_r)_r$ and $(rm)_{rr}$ with the product rule. For the second part, what is the integral of an odd function from $-ct$ to $ct$?
+++
$(r^2m_r)_r = r^2m_{rr} + 2rm_r = r\,(rm_{rr} + 2m_r) = r\,(rm)_{rr}$. So $r\,w_{rr} = \frac{r^2}{c^2}m_{tt} = \frac r{c^2}w_{tt}$, and dividing by $r$ gives the claim. The function $s\,\bar g(s)$ is odd, so its integral from $-ct$ to $ct$ is $0$. The slope in $r$ is $\frac1{2c}\left((r + ct)\,\bar g(r + ct) - (r - ct)\,\bar g(r - ct)\right)$. At $r = 0$ it is $\frac1{2c}\left(ct\,\bar g(ct) + ct\,\bar g(-ct)\right) = t\,\bar g(ct)$.
:::

## Problems

:::write lightning short | How long does the thunder last?
A flash of lightning goes straight up from the ground to a height of $3$ kilometres. You stand on the ground, $1$ kilometre from its foot. The sound travels $\frac13$ of a kilometre in a second. When do you hear the first thunder, and for how long does it last? Then let the flash be horizontal instead, $3$ kilometres long, straight above you at a height of $1$ kilometre, with its middle over your head. Is this thunder longer or shorter?
+++ hint
Which points of the flash are nearest to you, and which are furthest away?
+++
The first sound comes from the foot, after $3$ seconds. The last one comes from the top, at the distance $\sqrt{1 + 9} = \sqrt{10}$ kilometres, after $3\sqrt{10} \approx 9.5$ seconds. So the thunder lasts about $6.5$ seconds. For the horizontal flash the nearest point is at the distance $1$ and the ends are at $\sqrt{1 + \frac94} = \frac{\sqrt{13}}2 \approx 1.80$. So it begins after $3$ seconds too, and it lasts only about $2.4$ seconds. The same flash is heard as a long or a short thunder, and it depends on where you stand.
:::

:::write total short | Silent everywhere, and yet more and more
Let $c = 1$ and $g = 1$ in the ball of radius $1$ around $0$. For $r > 1$ and $|t - r| \le 1$ one has $u = \frac{1 - (t - r)^2}{4r}$ at the distance $r$ from $0$. Let $t > 2$. Calculate the integral of $u(\cdot, t)$ over all of space. It grows with $t$. How does this fit with the silence that comes to every place?
+++ hint
Integrate over thin shells with the radius $r$ and the area $4\pi r^2$, and put $s = r - t$.
+++
The integral is $\int_{t - 1}^{t + 1}4\pi r^2\cdot\frac{1 - (t - r)^2}{4r}\,dr = \pi\int_{-1}^1(t + s)(1 - s^2)\,ds = \frac{4\pi}3\,t$. This is $t$ times the integral of $g$. At each place the sound is over after a short time, and it becomes weaker like $\frac1r$ on its way. But it fills a shell of thickness $2$ whose area grows like $t^2$. On the line the same rule holds, the integral is $t\int g$, and there the shell has no room to grow. So the pressure must stay behind it.
:::
