---
id: dev.ana.spread.string.finger-in-the-middle
title: How does a string sound?
status: draft
commission: the reading "how-string-sound" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.string.finger-in-the-middle/checks/
mathematics: dev.ana.spread.string.finger-in-the-middle/mathematics.yaml
assumes: []
---

Pluck a guitar string exactly in the middle, and then touch it there lightly with a finger. It falls silent.

Now pluck it near one end, and touch it in the middle in the same way. It goes on singing, [an octave higher][^try].

[^try]: Try it, if there is a guitar in the house. The middle of the string is above the twelfth fret. Do not press the string down, only touch it, and take the finger away again. We describe what our equation predicts, and we have not tried it ourselves.

Both times the finger lies in the same place. So the difference must be in the string.

:::write guess line
What does the finger learn about the place where the string was plucked a moment before? Suppose now that the string is plucked at a third of its length. Where would you touch it to make it silent?
:::

## Two shapes that run

Let the string lie along the $x$-axis, and let $u(x, t)$ say how far it stands out at the place $x$ and the time $t$. We look at small shapes, and at a string with the same pull $p$ and the same mass per length $m$ everywhere. A short piece is pulled from both sides, and the two pulls do not quite cancel if the string is bent. The rest is $p\,u_{xx}$ [per length][^force]. Mass times acceleration is force, and so $m\,u_{tt} = p\,u_{xx}$. With $c^2 = \frac pm$ this is

$$u_{tt} = c^2\,u_{xx} .$$

:::aloud
$u(x, t)$ | u of x and t
$u_{xx}$ | u x x
$u_{tt} = c^2\,u_{xx}$ | u t t is c squared times u x x
:::

[^force]: The sideways force at $x$ is the pull times the slope, $p\,u_x$. Between $x$ and $x + h$ it changes by about $h\,p\,u_{xx}$. The same balance, for a string at rest, is in [What does a push at one place do everywhere?](/read/dev.ana.ends.green.two-places) Here $u_x$ and $u_t$ are the partial derivatives.

Where the string bends downwards it is pulled down, and the more so the more it bends.

What motions does this allow? Take any shape $F$ and let it run to the right with the speed $c$, without changing it: $u = F(x - ct)$. Then $u_{tt} = c^2F''(x - ct)$ and $u_{xx} = F''(x - ct)$. So this is a motion of the string, whatever $F$ is. A shape that runs to the left is one too, and so is the sum of both.

:::pause
Hold an endless string in the shape $f$, and let it go from rest at the time $0$. Find two running shapes whose sum starts like this.
+++
Try $u = A(x + ct) + B(x - ct)$. At the time $0$ we need $A + B = f$, and the speed is $c\,(A' - B') = 0$. So take $A = B = \frac f2$:

$$u(x, t) = \frac{f(x + ct) + f(x - ct)}2 .$$
:::

So [each half runs off to its own side][^split]. Is this the only motion with this start? Perhaps the string could do something else as well. Look at the two quantities $u_t + cu_x$ and $u_t - cu_x$.

[^split]: ![split]
  The start, and the string a little later and later still. Two copies of half the height run away from each other.

:::pause
Let $r = u_t + cu_x$. Show that $r_t = c\,r_x$. What does this say about $r$ along the line on which $x + ct$ has a fixed value?
+++
$r_t = u_{tt} + cu_{xt}$, and $c\,r_x = cu_{tx} + c^2u_{xx}$. They are equal by the equation. Go along the line $x = x_0 - ct$. Then $r$ changes at the rate $r_t - c\,r_x = 0$. So $r$ is constant there: it runs to the left without change.
:::

In the same way $u_t - cu_x$ runs to the right. Both quantities are known at the time $0$, so they are known at every time, and with them $u_t$. This leaves no freedom at all.

:::atom ana.pde.wave | The endless string
(d'Alembert) Let $f$ have a continuous second derivative and $g$ a continuous first one. Exactly one $u$ satisfies $u_{tt} = c^2u_{xx}$ for $t \ge 0$, $u(x, 0) = f(x)$ and $u_t(x, 0) = g(x)$. It is

$$\begin{aligned} u(x, t) = {}&\frac{f(x + ct) + f(x - ct)}2 \\ &+ \frac1{2c}\int_{x - ct}^{x + ct}g(s)\,ds . \end{aligned}$$
:::

If the string starts from rest, $g = 0$, and we have the two halves. The other term is what a stroke does, and it matters when one asks [why a clap ends](/read/dev.ana.spread.space.thunder).

::drills halves

## A wall turns a shape round

Our string has two ends that do not move, at $x = 0$ and at $x = 1$. What does a running shape do when it comes to a wall?

There is a trick that makes the wall superfluous. Forget the wall at $0$, let the string go on beyond it, and give it there [the same shape, turned by half a turn][^odd] around the point of the wall: $F(-x) = -F(x)$. Then the point $0$ has no reason to go up rather than down, and it stays where it is. In the formula: $u(0, t) = \frac{F(ct) + F(-ct)}2 = 0$. Do the same at the other wall, and go on. The string becomes endless, and $F$ repeats itself after the length $2$.

[^odd]: ![mirror]
  The real string lies between the two dots. Beyond the walls it is continued, turned by half a turn around each wall.

What the real string sees as a shape that comes back from the wall is the shape that comes in from beyond the wall. And this one stands upside down.

Now pluck the string at a third of its length. It is pulled out there by $1$, so that it consists of two straight pieces, and it is [let go from rest][^corner].

[^corner]: A shape with a corner has no second derivative at the corner, so it does not satisfy the equation there. But it is a uniform limit of smooth shapes, and the formula carries over to the limit. We take this as the motion of the plucked string.

:::write quarter line
Before you read on: draw the string after a quarter of its period. Is it a smaller triangle?
:::

The slopes of $f$ are $3$ on the left and $-\frac32$ on the right of the corner. In $\frac{F(x + ct) + F(x - ct)}2$ the corner splits in two, and the halves run apart.

:::pause
Between the two corners, what is the slope of the string, and with what speed does the string move there?
+++
There $x + ct$ is on the right of the place of the pluck, and $x - ct$ on the left. So the slope is $\frac12\left(-\frac32 + 3\right) = \frac34$. The speed is $\frac c2\left(F'(x + ct) - F'(x - ct)\right) = \frac c2\left(-\frac32 - 3\right) = -\frac94c$.
:::

So between the corners the string is straight, and it falls as a whole with a constant speed. Outside of them it has not moved at all, because nothing has arrived there yet. [The triangle does not shrink][^moments]. Two corners eat it from the inside.

[^moments]: ![moments]
  A string that is plucked at a third, at seven moments of the first half of its period. The dots are the corners.

And what does one single point do? The middle of the string stands still at the height $\frac34$ until the corner arrives, at $ct = \frac16$. Then it falls with the speed $\frac94c$. At $ct = \frac56$ the other corner arrives, back from the left wall, and the middle stops at the height $-\frac34$. There it [stands still again][^path]. Each point of a plucked string only ever does two things: it stands still, or it moves with this one speed, up or down.

[^path]: ![path]
  The height of the middle over time, for two periods. Here $c = 1$, so a period lasts $2$.

After $ct = 1$ the string is a triangle again. The peak is at two thirds, upside down.

:::atom ana.spread.string | A string between two walls
Let $f$ be a shape on $[0, L]$ that is $0$ at both ends, let the string start from rest, and let $F$ be the continuation of $f$ described above. Then the string moves by $u(x, t) = \frac{F(x + ct) + F(x - ct)}2$, and

$$u\left(x, t + \tfrac Lc\right) = -u(L - x, t) .$$

After $\frac Lc$ the shape stands mirrored and upside down, and after $\frac{2L}c$ the motion begins again.
:::

:::pause
Prove the formula for $L = 1$ and $c = 1$. You know that $F(-s) = -F(s)$ and $F(s + 2) = F(s)$.
+++
$F(x + t + 1) = F(x + t - 1) = -F(1 - x - t)$, and $F(x - t - 1) = -F(1 - x + t)$. Add, and divide by $2$: this is $-u(1 - x, t)$.
:::

So the string forgets nothing. Its corners do not become round with time, and after one period every start is there again. ([A real string][^real] is different.)

[^real]: A real string loses its motion to the air, to the wood and to its own stiffness, and the fast tones go first. So its corners do become round. Our equation knows nothing of this. It is good for the first periods.

::drills mirror

## The same motion as a mixture of tones

A string can also swing in place. The shape $\sin n\pi x$ satisfies $-u'' = n^2\pi^2u$ and is $0$ at both ends. So

$$\cos(n\pi ct)\,\sin(n\pi x)$$

:::aloud
$\sin(n\pi x)$ | the sine of n pi x
:::

satisfies our equation. This is the [$n$-th tone][^tones]. It has $n - 1$ still points between the ends, and its frequency is $n$ times that of the first. The second tone is an octave above the first.

[^tones]: They are the tones of [Which tones does an uneven string have?](/read/dev.ana.ends.tones.half-turns), here for the even string. A still point is a point that does not move in this tone.

Is the plucked string a mixture of such tones? The triangle with its peak at $a$ is an old friend. It is the shape of a string that is pushed at one place $a$, [multiplied by a number][^green]. And we know what this shape is made of.

[^green]: The push at $a$ gives a triangle of height $a(1 - a)$, and we want the height $1$. [Is every shape a mixture of tones?](/read/dev.ana.ends.basis.turned-round) shows that the push has the shape $\sum\frac{2\sin(n\pi a)\sin(n\pi x)}{n^2\pi^2}$. You can also find the shares by integrating by parts. That is the first problem below.

$$\begin{gathered} f(x) = \sum_{n \ge 1}b_n\sin(n\pi x), \\ b_n = \frac{2}{a(1 - a)\,\pi^2}\cdot\frac{\sin(n\pi a)}{n^2} . \end{gathered}$$

Let each tone swing by itself, and add:

$$u(x, t) = \sum_{n \ge 1}b_n\cos(n\pi ct)\,\sin(n\pi x) .$$

:::pause
Why is this the same motion as that of the two running shapes?
+++
$2\cos(n\pi ct)\sin(n\pi x) = \sin(n\pi(x + ct)) + \sin(n\pi(x - ct))$. So each tone is itself a sum of two running shapes. Add over all $n$. The series $\sum b_n\sin(n\pi s)$ is $F(s)$, because it is $f$ on $[0, 1]$ and has the same mirror images. It converges since $\sum\frac1{n^2}$ does.
:::

Two pictures that could not look more different, corners that run and waves that stand, and it is one motion.

## What the finger knows

The number $b_n$ contains the place of the pluck, in $\sin(n\pi a)$. And this is $0$ exactly if the $n$-th tone has a still point at $a$. If one pulls the string at a point that does not move in some tone, one cannot start this tone.

Now touch the string at $b$. A light finger takes away every tone that moves at $b$. It leaves [the tones that are still there][^finger].

[^finger]: This is a simple model of a finger: tones with $\sin(n\pi b) \ne 0$ are damped, the others go on undisturbed. How fast they are damped, we do not ask.

:::pause
Solve the riddle. Which tones has a string that is plucked in the middle, and which of them survive the finger in the middle? What if it is plucked near the end?
+++
In the middle $\sin\frac{n\pi}2$ is $0$ for even $n$. So the string has only odd tones. All of them move in the middle, and the finger takes them all. There is silence. If one plucks near an end, there are even tones too. They are still in the middle, and they survive: the tones $2, 4, 6, \dots$, as far as they were started. This is the sound of a string of half the length, an octave higher.
:::

More is true. Pluck at any place $a$, and touch at the same place. The tones that would survive are those with $\sin(n\pi a) = 0$. But exactly these were never started. So *touching where one plucked always brings silence*, and this is what the finger learns.

:::recall guess
A string that is plucked at a third falls silent at a third. And it falls silent at two thirds too, because $\sin\frac{n\pi}3$ and $\sin\frac{2n\pi}3$ are $0$ for the same $n$.
:::

For the string that was plucked at a third, both $\frac13$ and $\frac23$ are places of silence. The tones $3, 6, 9, \dots$ are missing there, and only they would survive.

::drills finger

## Nothing else can happen

We found a motion of the string between its walls. Is it the only one? The energy says so. It is

$$E(t) = \frac12\int_0^L\left(u_t^2 + c^2u_x^2\right)dx,$$

one part for the motion and one for the bending. Let $v$ be the difference of two motions with the same start. It satisfies the same equation, it is $0$ at both ends, and at the time $0$ it has the shape $0$ and the speed $0$.

:::pause
Calculate $E'$ for $v$. Use the equation, and look for the slope of a product.
+++
$E' = \int_0^L(v_tv_{tt} + c^2v_xv_{xt})\,dx = c^2\int_0^L(v_tv_{xx} + v_xv_{xt})\,dx = c^2\int_0^L(v_tv_x)_x\,dx$. This is $c^2v_tv_x$ at $L$ minus the same at $0$. The ends do not move, so $v_t = 0$ there, and $E' = 0$.
:::

So the energy of $v$ stays at its first value, which is $0$. Then $v_t = 0$ everywhere, and $v$ remains $0$. $\blacksquare$

## A drum does not come home

Is it a law of nature that a thing which swings comes back to its start? The string comes back because its frequencies are $1, 2, 3, \dots$ times one of them. When the first tone has done one swing, the $n$-th has done exactly $n$.

Take a square drum. Its tones are $\sin(m\pi x)\sin(n\pi y)$, with one number for each direction, and the frequency is $\sqrt{m^2 + n^2}$, [up to a factor][^drum].

[^drum]: The equation of the drum is $u_{tt} = c^2(u_{xx} + u_{yy})$, and the drum is held along its border. That there are [no other tones](/atom/ana.pde.eigenvalues) than mixtures of these with the same frequency can be proved.

:::pause
Let a drum go from rest in the shape $\sin(\pi x)\sin(\pi y) + \sin(\pi x)\sin(2\pi y)$. Does it ever stand in this shape again?
+++
The two tones have the frequencies $\sqrt2$ and $\sqrt5$. At a later time $t$ the shape is the first one times $\cos(\sqrt2\,\tau)$ plus the second one times $\cos(\sqrt5\,\tau)$, where $\tau$ is a multiple of $t$. Both must be $1$. So $\sqrt2\,\tau = 2\pi j$ and $\sqrt5\,\tau = 2\pi k$ with positive integers $j, k$. Then $\frac52 = \frac{k^2}{j^2}$. But $\sqrt{10}$ is not a fraction. It never does.
:::

It comes [as near as you like][^near], but never home. In this sense a string is a rare thing.

[^near]: This is a theorem on two hands that go round two circles with different speeds. That a motion must come back near its start holds much more generally.

::drills home

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A shape that starts from rest splits into two halves, and they run in opposite directions without change.
- A wall sends a shape back upside down. So after half a period the string stands mirrored and upside down, and after a whole period as in the beginning.
- The same motion is a mixture of tones that swing in place. A tone is missing exactly if it has a still point where the string was plucked.
- The energy stays the same, and so the start decides everything. The string comes home because its frequencies are multiples of one.
:::

:::write proof proof | From memory
Let $u$ have continuous second derivatives for $0 \le x \le 1$ and $t \ge 0$. Let $u_{tt} = u_{xx}$ and $u(0, t) = u(1, t) = 0$ for all $t$. Let $u(x, 0) = 0$ and $u_t(x, 0) = 0$ for all $x$. Show that $u = 0$.
+++ hint
Take the energy $\frac12\int_0^1(u_t^2 + u_x^2)\,dx$, and find its slope in $t$.
+++
Let $E(t)$ be this energy. Its slope is $\int_0^1(u_tu_{tt} + u_xu_{xt})\,dx = \int_0^1(u_tu_{xx} + u_xu_{xt})\,dx = \int_0^1(u_tu_x)_x\,dx = [u_tu_x]_0^1$. At the ends $u = 0$ for all $t$, so $u_t = 0$ there, and $E' = 0$. At the time $0$ we have $u_t = 0$ and $u = 0$, so also $u_x = 0$, and $E(0) = 0$. So $E = 0$ always. The integrand is continuous and not negative, so $u_t = 0$ everywhere. So $u(x, t) = u(x, 0) = 0$.
:::

## Problems

::problem x.ana.spread.pluck

:::write tour short | Only two speeds
A string on $[0, 1]$ with $c = 1$ is plucked at $a$ to the height $1$ and let go from rest. Show that at each moment each of its points, except at the corners, either stands still or moves with the speed $\frac1{2a(1 - a)}$. For which part of the time does the point $x$ stand still?
+++ hint
The speed is half the difference of two slopes of $F$. Which slopes does $F$ have, and on which intervals?
+++
The slopes of $F$ are $\frac1a$ on $(-a, a)$ and $-\frac1{1 - a}$ on $(a, 2 - a)$, and this repeats after $2$. The speed is $\frac12\left(F'(x + t) - F'(x - t)\right)$. So it is $0$ or $\pm\frac12\left(\frac1a + \frac1{1 - a}\right) = \pm\frac1{2a(1 - a)}$. In one period the point goes from $f(x)$ down to $-f(1 - x)$ and back up. The way is $2\left(f(x) + f(1 - x)\right)$, so it moves for the time $4a(1 - a)\left(f(x) + f(1 - x)\right)$ out of $2$. The rest of the time it stands still. For $a = \frac13$ and the middle this is $\frac89\cdot\frac32 = \frac43$, two thirds of the time. For $a \le \frac12$ and $a \le x \le 1 - a$ we have $f(x) + f(1 - x) = \frac1{1 - a}$, so all these points stand still for the part $1 - 2a$ of the time.
:::
