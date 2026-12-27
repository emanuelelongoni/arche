---
id: dev.ana.ends.green.two-places
title: What does a push at one place do everywhere?
status: draft
commission: the reading "what-one-push-does" of the inquiry "two-ends" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.ends.green.two-places/checks/
mathematics: dev.ana.ends.green.two-places/mathematics.yaml
assumes: []
---

A rope hangs in a stairwell from the ceiling to the floor. Its lower end is tied down, with a pull of a seventh of the rope's own weight.

Push the rope sideways at one seventh of its height, and measure how far it gives way at three sevenths. Then [change the places][^places]. Push just as hard at three sevenths, and measure at one seventh.

[^places]: ![places]
  Push low and measure high, then push high and measure low. The bends are drawn much too large.

The two shapes look quite different. The first time you push where the pull in the rope is small, the second time where it is twice as large.

:::write guess line
Which of the two measured numbers is larger? Or are they equal?
:::

## What the pull must do

Let the rope have length $1$ and weight $1$, and let $x$ be the height above the floor. At the height $x$ the rope carries what hangs below it, and it feels the pull at the floor. So the pull there is

$$p(x) = \tfrac17 + x .$$

Now let it stand a little sideways, by $u(x)$ at the height $x$. We look at [small shapes][^small] only. Then the rope above $x$ pulls the part below it sideways with the force $p(x)\,u'(x)$, the pull times the slope.

[^small]: The sideways part of a pull $p$ along a line of slope $m$ is $\frac{pm}{\sqrt{1 + m^2}}$. For small $m$ this is $pm$, up to an error of third order in $m$. We take $pm$, and all that follows is about this equation.

Take a short piece, from $x$ to $x + h$. From above it is pulled with $p(x + h)\,u'(x + h)$, and from below with $-p(x)\,u'(x)$. If nothing else pushes, the two must add up to $0$. So $pu'$ is the same at every height. If a force is spread along the rope, with $f(x)$ per length, then $pu'$ has to fall by exactly this much:

$$-(pu')' = f .$$

:::aloud
$u'$ | u prime
$-(pu')' = f$ | minus the slope of p times u prime is f
$p(x)\,u'(x)$ | p of x times u prime of x
:::

And if a push of size $1$ acts at one height $s$ only, then $pu'$ is constant below $s$ and constant above $s$, and at $s$ it [falls by $1$][^kink].

[^kink]: So the rope has a kink at $s$. Its slope falls there by $\frac1{p(s)}$: the larger the pull, the flatter the kink.

:::pause
Begin with an even string, $p(x) = 1$, held at $x = 0$ and at $x = 1$. Push it at $s$ with the force $1$. What shape does it have, and how far does it give way at $s$?
+++
Its slope is constant on both sides, so the shape is a triangle. If its height is $h$, the slope is $\frac hs$ before $s$ and $-\frac h{1 - s}$ after it. It has to fall by $1$. So $\frac hs + \frac h{1 - s} = 1$, and $h = s(1 - s)$.
:::

So the even string gives way at $x$ by $x(1 - s)$ if $x \le s$, and by $s(1 - x)$ if $x \ge s$. Exchange $x$ and $s$, and one formula becomes the other. For an even string the two places may change their parts. But is this more than the symmetry of a triangle?

## Fit from below, fit from above

Back to the rope. Where nothing pushes, $\left(\frac17 + x\right)u'$ is constant. So $u'$ is a multiple of $\frac7{1 + 7x}$, and

$$u = \alpha + \beta\ln(1 + 7x) .$$

:::aloud
$\ln8$ | the natural logarithm of eight
$\alpha, \beta$ | alpha, beta
:::

Below the push the rope must be $0$ at the floor, and above it must be $0$ at the ceiling. This leaves [one shape for each end][^shapes], up to a factor:

$$\begin{gathered} u_1 = \ln(1 + 7x), \\ u_2 = \ln8 - \ln(1 + 7x) . \end{gathered}$$

[^shapes]: ![shapes]
  The shape that fits the floor, and the shape that fits the ceiling. A push at $s$ glues a piece of one to a piece of the other.

Now glue. Below $s$ the shape is a multiple of $u_1$, above $s$ it is a multiple of $u_2$, and at $s$ they must meet, for the rope does not break. The simplest way to do that is to give each the value of the other as a factor:

$$\begin{gathered} k\,u_2(s)\,u_1(x)\ \text{ for }x \le s, \\ k\,u_1(s)\,u_2(x)\ \text{ for }x \ge s . \end{gathered}$$

:::pause
One number $k$ is still free, and one condition is left: at $s$ the quantity $pu'$ falls by $1$. Find $k$. How does it depend on $s$?
+++
We have $p\,u_1' = \frac{1 + 7x}7 \cdot \frac7{1 + 7x} = 1$ and $p\,u_2' = -1$. So $pu'$ is $k\,u_2(s)$ below $s$ and $-k\,u_1(s)$ above it, and it falls by $k\,(u_1(s) + u_2(s)) = k\ln8$. So $k = \frac1{\ln8}$, *for every* $s$.
:::

Now the two measurements are easy. We have $u_1 = \ln2$ at $\frac17$ and $u_2 = \ln8 - \ln4 = \ln2$ at $\frac37$. Push low and measure high: $k\,u_1\!\left(\frac17\right)u_2\!\left(\frac37\right)$. Push high and measure low: $k\,u_2\!\left(\frac37\right)u_1\!\left(\frac17\right)$. It is the same product, and so the two numbers are equal. Both are $\frac{\ln2 \cdot \ln2}{\ln8} = \frac{\ln2}3$, about $0.231$. If one pushes with a hundredth of the rope's weight, it moves by $0.231$ hundredths of its length, both times. ([Would one see it?][^try])

:::recall guess
They are equal, although one push meets a pull twice as large as the other.
:::

[^try]: We have not tried it. A long washing line and a coat on a hanger should do, if the line is pulled much more strongly than the coat pulls. Measure how much lower the line hangs at one place when the coat hangs at the other. Then exchange the two places.

::drills glue

## What two solutions exchange

The shape is glued from $u_1$ and $u_2$, and exchanging $x$ and $s$ would do no harm even if the pull were a wild function. All that matters is that $k$ did not depend on $s$. Was this luck?

Let us take a more general equation at once. Tie the rope to the wall with many weak springs. If it stands out by $u$, they push it back with the force $qu$ per length, where $q$ may change with $x$. We write

$$Lu = -(pu')' + qu,$$

and the equation is $Lu = f$. Here $p$ is any [positive function][^p] on an interval $[a, b]$ and $q$ any continuous one, positive or not. The factor $k$ is $1$ divided by $p\,(u_1'u_2 - u_1u_2')$, taken at $s$. Its size is the thing to watch.

[^p]: With a continuous derivative. If $q < 0$, the springs push outwards. That sounds odd, but we shall soon meet a rope that does this.

:::pause
Let $Lu = 0$ and $Lv = 0$. What is the slope of $p\,(uv' - u'v)$? Write it as $u \cdot (pv') - v \cdot (pu')$.
+++
By the product rule it is $u'pv' + u\,(pv')' - v'pu' - v\,(pu')'$. The first and the third term cancel. As $(pv')' = qv$ and $(pu')' = qu$, there remains $uqv - vqu = 0$. So it is constant.
:::

Two solutions of the same equation may rise, fall and swing as they like. But [the area they span][^area], times the pull, never changes. For any two functions the calculation gives a little more, and we shall need it.

[^area]: The number $uv' - u'v$ is the determinant of the vectors $(u, u')$ and $(v, v')$, the area with sign between them. It is $0$ exactly if one is a multiple of the other. [Why has an area a sign?](/read/dev.lin.det.sign.two-squares)

:::atom ana.ends.identity | What two solutions exchange
(Lagrange) Let $W = p\,(uv' - u'v)$, for functions $u$ and $v$ with continuous second derivatives. Then

$$\int_a^b(v\,Lu - u\,Lv)\,dx = W(b) - W(a) .$$

If $Lu = 0$ and $Lv = 0$, then $W$ is constant. It is $0$ exactly if $u$ and $v$ are dependent.
:::

For the last sentence, let $W = 0$. Then at $a$ the vectors $(u, u')$ and $(v, v')$ are dependent. So some combination of $u$ and $v$ has value $0$ and slope $0$ at $a$. But [value and slope at one point fix a solution][^start], and here it is the solution $0$.

[^start]: For an equation of this kind there is exactly one solution on all of $[a, b]$ with a given value and a given slope at one point ([the theorem](/atom/ana.ends.one-end)). The idea is in [When does a law of change fix the future?](/read/dev.ana.contract.picard.one-future)

::drills exchange

## All loads from one push

What conditions may we put at the ends? *Held* means $u = 0$, as so far. If an end slides on a rail across the rope, without friction, nothing can pull it sideways there, and the condition is $u' = 0$. Such an end is called *free*. In general a condition at an end is an equation $\alpha u + \beta u' = 0$ with real $\alpha, \beta$ that are not both $0$. It leaves the solutions of $Lu = 0$ [one shape][^one], up to a factor.

[^one]: The condition says that $(u, u')$ lies on a certain line through $0$ at this end. Choose a vector on the line, and it fixes a solution. So for two functions with the same condition $W = 0$ at this end.

Now let $u_1$ fit the end $a$ and $u_2$ the end $b$. *Suppose that they are not dependent.* This means that no shape but $0$ fits both ends without a load. Then $c = p\,(u_1'u_2 - u_1u_2')$ is a number that is not $0$, and the push at $s$ is answered by $G(x, s)$, which is $\frac1c\,u_1(x)\,u_2(s)$ for $x \le s$ and $\frac1c\,u_1(s)\,u_2(x)$ for $s \le x$.

And a load $f$? It is made of many small pushes, of size $f(s)\,ds$ at each place $s$. The equation is linear, so the answers should add up.

:::atom ana.ends.green | One push answers every load
(Green) If only $u = 0$ satisfies $Lu = 0$ and both conditions, then for every continuous $f$ there is exactly one $u$ with $Lu = f$ and both conditions, namely

$$u(x) = \int_a^bG(x, s)\,f(s)\,ds .$$

And $G(x, s) = G(s, x)$.
:::

*Proof.* "Should add up" is a good idea and no proof, but now we know what to check. Cut the integral at $x$:

$$c\,u = u_2\int_a^xu_1f\,ds + u_1\int_x^bu_2f\,ds .$$

Take the slope. The ends that move [give $u_2u_1f$ and $-u_1u_2f$][^moving], and these cancel. So

$$c\,pu' = pu_2'\int_a^xu_1f\,ds + pu_1'\int_x^bu_2f\,ds .$$

Take the slope again. Now the moving ends give $p\,(u_2'u_1 - u_1'u_2)f = -cf$. In the rest, $(pu_i')' = qu_i$ puts $q$ in front of the first formula. Together $c\,(pu')' = c\,qu - cf$, that is, $Lu = f$. At $a$ the first integral is $0$, so $u$ and $u'$ are the same multiple of $u_1$ and $u_1'$ there, and the condition holds. It is the same at $b$. Finally, the difference of two solutions satisfies $Lu = 0$ and both conditions, so it is $0$. $\blacksquare$

[^moving]: The slope of $\int_a^xg\,ds$ is $g(x)$, for continuous $g$. [Why are area and slope inverse to each other?](/read/dev.ana.integral.fundamental-one.broken-milometer)

:::pause
Try it. An even string with held ends carries the load $f = 1$ everywhere. How far does it give way at $x$?
+++
$\int_0^xs(1 - x)\,ds + \int_x^1x(1 - s)\,ds = \frac{x^2(1 - x)}2 + \frac{x(1 - x)^2}2 = \frac{x(1 - x)}2$. Indeed $-u'' = 1$, and $u$ is $0$ at both ends.
:::

One function of two places knows the answer to every load, and the push at $s$ is seen at $x$ as the push at $x$ is seen at $s$, however uneven the rope and the springs are.

::drills load

## When a shape can stand by itself

There is an *if* in the theorem. Is it needed? An equation of second order leaves two constants free, and we have two conditions. So one might think this:

:::atom ana.ends.false-always | Not true
*Let $q$ be continuous on $[0, 1]$. For every continuous $f$ there is exactly one $u$ with $-u'' + qu = f$ and $u(0) = u(1) = 0$.*
:::

Hold an even string at both ends and [turn it like a skipping rope][^skip]. If it stands out by $u$, it feels an outward push $\omega^2u$ per length, where $\omega$ measures how fast it is turned. That is the rope with $q = -\omega^2$. For $\omega = \pi$ the shape $\sin\pi x$ satisfies $-u'' - \pi^2u = 0$, and so does each multiple of it. The rope stands out by itself, with no load at all, as far as you like.

[^skip]: Seen by someone who turns with it, and with a pull and a mass per length that are both $1$. Gravity is left out. A real rope does not go as far as it likes, since for large bends our equation is no longer right.

:::pause
Now give this rope the load $1$: look for $u$ with $-u'' - \pi^2u = 1$ and $u(0) = u(1) = 0$. Multiply the equation by $\sin\pi x$ and integrate from $0$ to $1$. What do you get?
+++
Lagrange's formula with $v = \sin\pi x$ says $\int_0^1v\,Lu\,dx = \int_0^1u\,Lv\,dx$, because $u$ and $v$ are $0$ at both ends. On the right $Lv = 0$. On the left $Lu = 1$. So $\int_0^1\sin\pi x\,dx = 0$. But this integral is $\frac2\pi$. There is no such $u$.
:::

One can see it fail. Start at $0$ with $u = 0$ and with any slope $m$ you like. The solution is $u = \frac{\cos\pi x - 1}{\pi^2} + \frac m\pi\sin\pi x$. At $x = 1$ [they all arrive at the same place][^shots], and it is the wrong one.

[^shots]: ![shots]
  Five starts with different slopes, with the load $1$. All of them arrive at $-\frac2{\pi^2}$, below the point where the rope should be held.

The slope $m$ was the only thing one could still choose, and at the other end it has no effect. So what does decide?

:::atom ana.ends.alternative | A load must do no work
Let $y \ne 0$ satisfy $Ly = 0$ and both conditions, and let $f$ be continuous. There is a $u$ with $Lu = f$ and both conditions if and only if

$$\int_a^bf\,y\,dx = 0 .$$

Then the solutions are $u + ty$, for all numbers $t$ and one solution $u$.
:::

[The integral][^work] is the work of the load when the rope moves into the shape $y$. That this must be $0$ we have just seen: $\int y\,Lu = \int u\,Ly = 0$. Why is it enough? Start as well as you can, and see how you arrive.

[^work]: For a matrix it is the same. If $A$ is real and symmetric, $Au = f$ has a solution exactly if $f$ is perpendicular to every $y$ with $Ay = 0$. [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

*Proof.* Let $u$ be the solution of $Lu = f$ that starts at $a$ with value $0$ and slope $0$. It satisfies every condition at $a$. By Lagrange's formula, with $v = y$,

$$0 = \int_a^bf\,y\,dx = p(b)\,\bigl(uy' - u'y\bigr)(b) .$$

So at $b$ the vector $(u, u')$ is a multiple of $(y, y')$, for this one is not $0$. As $y$ satisfies the condition at $b$, so does $u$. Two solutions differ by a function that satisfies $Lu = 0$ and both conditions. It has the one shape that fits $a$, and that is $y$. $\blacksquare$

So a problem with two ends has one solution, or none, or infinitely many. It depends on whether something can stand by itself.

::drills alone

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find the answer to a push at one place, take the shape that fits the left end and the shape that fits the right end, and glue them at the push. The size of the kink gives the factor.
- The factor is the same for every place, because two solutions exchange a constant. So pushing here and measuring there gives the same as the other way round.
- One push answers all loads: multiply by the load and integrate.
- Two conditions for two constants need not give one solution. If a shape can stand by itself, a load has an answer only if it does no work on this shape.
:::

:::write proof proof | From memory
Let $Lu = -(pu')' + qu$ on $[a, b]$. Let $u_1$ and $u_2$ be independent solutions of $Lu = 0$, let $u_1(a) = 0$ and $u_2(b) = 0$, and let $c = p\,(u_1'u_2 - u_1u_2')$. Show that $c$ is constant. Then show that $u = \frac1c\left(u_2\int_a^xu_1f\,ds + u_1\int_x^bu_2f\,ds\right)$ satisfies $Lu = f$ and $u(a) = u(b) = 0$. You may use that $c \ne 0$.
+++ hint
Write $c$ as $u_2 \cdot (pu_1') - u_1 \cdot (pu_2')$. For $u$ take the slope once, multiply by $p$, and take the slope again.
+++
The slope of $c$ is $u_2'pu_1' + u_2qu_1 - u_1'pu_2' - u_1qu_2 = 0$. Next, $c\,u' = u_2'\int_a^xu_1f + u_1'\int_x^bu_2f$, since $u_2u_1f - u_1u_2f = 0$. So $c\,(pu')' = qu_2\int_a^xu_1f + qu_1\int_x^bu_2f + p\,(u_2'u_1 - u_1'u_2)f = c\,qu - cf$, and $Lu = f$. At $a$ the first integral is $0$ and $u_1(a) = 0$. At $b$ the second integral is $0$ and $u_2(b) = 0$.
:::

## Problems

::problem x.ana.ends.against-the-push

::problem x.ana.ends.walk
