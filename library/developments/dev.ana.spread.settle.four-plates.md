---
id: dev.ana.spread.settle.four-plates
title: What does the boundary know about the inside?
status: draft
commission: the reading "what-boundary-know-about-inside" of the inquiry "heat-wave" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.spread.settle.four-plates/checks/
mathematics: dev.ana.spread.settle.four-plates/mathematics.yaml
assumes: []
---

A square plate of metal. One side is kept at $100$ degrees, the other three sides at $0$ degrees. The two faces are insulated, so heat can enter and leave through the sides only. After a while the temperatures do not change any more.

:::write guess line
What is the temperature in the middle of the plate?
:::

The answer is a simple number, and you can find it without solving an equation. But the argument has a gap, and most of this page is about closing it.

## Heat at rest

In the plate the temperature $u$ depends on two coordinates and on time. As for [the rod](/read/dev.ana.spread.recover.two-rods), a small piece becomes warmer if more heat flows in than out. This time heat comes from two directions, and

$$u_t = u_{xx} + u_{yy} .$$

The right side is written $\Delta u$. If the temperatures do not change any more, then $\Delta u = 0$. A function with continuous second derivatives and $\Delta u = 0$ is called *harmonic*. For instance $x$, $xy$ and $x^2 - y^2$ are harmonic, and so is [every sum of them][^sum].

:::aloud
$\Delta u = 0$ | the Laplacian of u is zero, or: delta u is zero
$u_{xx} + u_{yy}$ | u x x plus u y y
:::

[^sum]: If $\Delta u = 0$ and $\Delta v = 0$, then $\Delta(u + v) = 0$. The equation is linear, and this will do most of the work.

Now take [four copies of the plate][^plates], turned by a quarter each time, and add their temperatures.

[^plates]: ![plates]
  The thick side is the hot one. In the sum of the four, each side is at $100$ degrees.

:::pause
Which temperatures does the sum have on the border? Which in the inside? And what follows for the middle of one plate?
+++
On each side one of the copies has $100$ and the others $0$. So the sum is $100$ on the whole border. If the border is at $100$ degrees everywhere, the inside is at $100$ too. The middle of the plate stays in the middle when the plate is turned, so each copy has the same temperature there. Four equal numbers with the sum $100$: it is $25$ degrees.
:::

So the middle is at $25$ degrees. [Where the other temperatures lie][^levels] is a harder question. But look at the sentence "if the border is at $100$ degrees everywhere, the inside is at $100$ too". The constant $100$ is harmonic and fits this border. Is it the only one that does? Why should the border decide what happens inside?

[^levels]: ![levels]
  The lines on which the temperature is $10$, $25$, $50$ and $75$ degrees. The hot side is above. The line for $25$ goes through the middle.

## Each point is an average

Take a point $x$ in the plate and a circle of radius $r$ around it that lies in the plate with all its inside. Let $m(r)$ be the average of $u$ on the circle. We know from [the clap](/read/dev.ana.spread.space.thunder) how to find its slope: what flows out through the circle is what is produced inside.

$$2\pi r\,m'(r) = \int_{\text{disc}}\Delta u .$$

:::pause
Now $\Delta u = 0$. What is $m(r)$?
+++
$m' = 0$, so $m$ does not depend on $r$. If $r$ tends to $0$, the average tends to $u(x)$. So $m(r) = u(x)$ for every $r$.
:::

:::atom ana.pde.mean-value | Harmonic functions and averages
Let $u$ be harmonic in an open set. For each ball that lies in the set with its border, the value in the centre is the average over the ball, and also the average over its border.

And if a continuous function has at each point the average over each such ball around it, it is harmonic.
:::

This holds in [every dimension][^line]. It has no parameter and no exception: each value in the inside is an average of values around it, and this is what rest means. If a point were warmer than the average around it, heat would flow away from it.

[^line]: On a line harmonic functions satisfy $u'' = 0$. So they are the straight lines, and the value in the middle of an interval is the average of the values at its ends.

::drills averages

## The border decides

:::pause
Let $u$ be harmonic in a plate and continuous up to the border. Can it be warmest at a point inside? Suppose that $M$ is the highest temperature, and that it is taken at $x$ in the inside.
+++
$M = u(x)$ is an average over a disc around $x$ of numbers that are at most $M$. So [all of them are $M$][^all]. The same holds at each point of the disc, and so on. The value $M$ spreads until it reaches the border.
:::

[^all]: If one value were smaller than $M$, then by continuity all values in a small region would be, and the average would be less than $M$.

So the highest temperature is always found on the border, and the lowest one too.

:::atom ana.pde.maximum | The border has the extremes
Let $U$ be open, bounded and not empty, and let $u$ be continuous on $U$ and its border, and harmonic in $U$. Then $u$ takes its largest value on the border.

Let $u(x, t)$ be continuous, with continuous derivatives $u_t$ and $u_{x_ix_j}$ inside, and let $u_t = \Delta u$ in $U$ for $0 < t \le T$. Then $u$ takes its largest value at the start or on the border.
:::

[The second part][^second] is for later. The first part closes our gap. Let $u$ and $v$ be harmonic with the same values on the border. Then $u - v$ is harmonic and $0$ on the border. So it is at most $0$ inside, and by the same argument for $v - u$ it is at least $0$. So $u = v$: *the border decides everything*. In particular, a plate with $100$ degrees on the whole border has $100$ degrees everywhere, and the middle of [our plate][^corner] is at $25$.

[^second]: At a warmest point inside, the temperature bends downwards in all directions, so $\Delta u \le 0$. And it has not been warmer before, so $u_t \ge 0$. That is nearly a contradiction to $u_t = \Delta u$. A small change of $u$ makes it a real one.

[^corner]: At two corners of the plate the temperature on the border jumps, so $u$ cannot be continuous there. The first problem below shows how one deals with it.

:::recall guess
In the middle it is $25$ degrees.
:::

::drills border

## How the start is lost

The plate did not begin at rest. Perhaps one half of it had been in a fire. Heat [on an endless rod][^rod] forgets nearly everything except the total amount. What does a plate remember, if its border is kept at fixed temperatures?

[^rod]: There the amount of heat cannot change. Here it can, for heat leaves through the border.

Let $h$ be the state of rest for this border, and let $v = u - h$. Then $v_t = \Delta v$, and $v = 0$ on the border at all times. We want to see it go to $0$. The trick is to put something above it that falls with a speed we know.

:::pause
Let the plate lie in a disc of radius $R$ around $0$. For which number $k$ does $w = e^{-kt}\cos\frac xR$ satisfy $w_t = \Delta w$? How small can $\cos\frac xR$ be in the plate?
+++
$\Delta w = -\frac1{R^2}w$ and $w_t = -kw$, so $k = \frac1{R^2}$. In the plate $\left|\frac xR\right| \le 1$, so the cosine is at least $\cos1$, about $0.54$.
:::

Let $A$ be the largest size of $v$ at the start. Then $\frac A{\cos1}w$ is at least $A$ at the start, and it is positive on the border. So $v - \frac A{\cos1}w$ is at most $0$ at the start and on the border. By the maximum principle for heat it is at most $0$ always. The same holds for $-v$.

:::atom ana.spread.settle | Heat settles
Let the plate $U$ lie in a ball of radius $R$. Let $u_t = \Delta u$ in $U$, and let $u$ be equal to a harmonic function $h$ on the border at all times. Then

$$\begin{aligned} &|u(x, t) - h(x)| \\ &\quad\le \frac{e^{-t/R^2}}{\cos1}\,\max|u(\cdot, 0) - h| . \end{aligned}$$
:::

So the start is forgotten, and [exponentially fast][^fast]. On the endless rod the total amount of heat was left. Here nothing is left. The temperatures tend to what the border says, whatever happened before.

[^fast]: The true speed is higher. A square of side $a$ forgets like $e^{-2\pi^2t/a^2}$. For an iron plate with sides of $10$ centimetres this means a factor of $e$ in about $22$ seconds, while the factor $e^{-t/R^2}$ in our bound takes about $217$ seconds for it.

::drills settle

## When the border is too far away

The set $U$ was bounded. Is this needed? Take the strip of all points $(x, y)$ with $0 < y < \pi$, and keep its border at $0$.

:::pause
Show that $e^x\sin y$ is harmonic and $0$ on the border of the strip.
+++
$u_{xx} = e^x\sin y$ and $u_{yy} = -e^x\sin y$, so $\Delta u = 0$. And $\sin0 = \sin\pi = 0$.
:::

So here two states of rest have the same border values, $0$ and $e^x\sin y$. Heat comes from infinity, and the border knows nothing about it.

What if there is no border at all, and the plate is the whole plane? There are many harmonic functions there, like $x$ and $xy$. But all of them, except the constants, become [as cold as one likes][^cold] somewhere.

:::atom ana.pde.liouville | Liouville's theorem
A harmonic function on the whole plane, or on the whole space, that is bounded from below is constant.
:::

[^cold]: And as warm as one likes, for one can apply the theorem to $-u$.

*Proof.* Add a constant, so that $u \ge 0$. Take two points $x$ and $y$ at the distance $d$. The value $u(x)$ is the average over the disc of radius $R$ around $x$, and $u(y)$ is the average over the disc of radius $R + d$ around $y$. [The first disc lies in the second][^discs].

[^discs]: ![discs]
  Two points and their discs, with the radii $R$ and $R + d$. The larger $R$ is, the less the discs differ.

:::pause
Compare the integrals over the two discs. What do you get for $u(x)$ and $u(y)$? Then let $R$ grow.
+++
As $u \ge 0$, the integral over the smaller disc is at most that over the larger one: $\pi R^2\,u(x) \le \pi(R + d)^2\,u(y)$. So $u(x) \le \left(1 + \frac dR\right)^2u(y)$. For $R \to \infty$ we get $u(x) \le u(y)$.
:::

Exchange $x$ and $y$, and we have $u(x) = u(y)$. In space the square becomes a third power, and nothing else changes. $\blacksquare$

## A needle that nobody notices

If we prescribe temperatures on the border, there is at most one state of rest. Is there always one? For a disc and for a square there is. It seems a matter of course: keep the border at these temperatures, and wait.

:::atom ana.pde.false-dirichlet | Not true
*Let $U$ be an open and bounded set in the plane, and $g$ a continuous function on its border. Then there is a continuous function on $U$ and its border that is harmonic in $U$ and equal to $g$ on the border.*
:::

Take a disc of radius $1$ and stick a needle into its centre. The needle is a single point, and it belongs to the border now. Keep the circle at $0$ degrees and the tip of the needle at $1$ degree. Suppose that $u$ is the state of rest.

The function $\ln\frac1{|x|}$ is [harmonic outside of $0$][^log]. On the circle it is $0$, and near the needle it becomes as large as one likes.

:::aloud
$\ln\frac1{\lvert x\rvert}$ | the logarithm of one over the absolute value of x
$\varepsilon$ | epsilon
:::

[^log]: With $r = |x|$ a function of $r$ alone has $\Delta u = u'' + \frac1ru'$. For $u = -\ln r$ this is $\frac1{r^2} - \frac1{r^2} = 0$.

:::pause
Let $\varepsilon > 0$. Compare $u$ with [$\varepsilon\ln\frac1{|x|}$][^tents]. Which is larger on the circle, and which near the needle? What does this say about $u(x)$ at a fixed point $x$?
+++
On the circle both are $0$. By the maximum principle $u \le 1$, and close enough to the needle $\varepsilon\ln\frac1{|x|} \ge 1$. So $u - \varepsilon\ln\frac1{|x|}$ is at most $0$ on a tiny circle around the needle and on the large circle, and so between them too: $u(x) \le \varepsilon\ln\frac1{|x|}$. This holds for every $\varepsilon > 0$. So $u(x) \le 0$.
:::

[^tents]: ![tents]
  A cut through the disc. The tents $\varepsilon\ln\frac1{|x|}$ for three values of $\varepsilon$. All of them are higher than $1$ at the needle, and away from it they are as low as one likes.

So $u \le 0$ everywhere outside of the needle, and it cannot come near the value $1$ at its tip. There is no such $u$. The needle may be as hot as it likes, and in the state of rest [the plate does not notice it][^size].

[^size]: The point is too small. How small a set must be for this can be measured with its *capacity*. One can also think of a path of pure chance in the disc, a *Brownian motion*: the chance that it ever hits a given other point is $0$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a state of rest each value is the average over every ball around the point.
- So the extremes are on the border, and two states with the same border values are the same. With this, symmetry alone gives the temperature in the middle of a plate.
- If the border is kept at fixed temperatures, the start is forgotten exponentially fast. One sees it by putting a known solution above the difference.
- In an unbounded region the border does not decide alone. On the whole plane a harmonic function that is bounded from below is constant.
- A single point of the border may not count at all.
:::

:::write proof proof | From memory
Let $u \ge 0$ be a continuous function on the plane that has at each point the average over each disc around this point. Show that $u$ is constant.
+++ hint
Compare a disc around $x$ with a slightly larger disc around $y$ that contains it.
+++
Let $d$ be the distance of $x$ and $y$, and $R > 0$. The disc with the centre $x$ and the radius $R$ lies in the disc with the centre $y$ and the radius $R + d$, because $|z - y| \le |z - x| + d$. As $u \ge 0$, the integral of $u$ over the first is at most the integral over the second. So $\pi R^2u(x) \le \pi(R + d)^2u(y)$, and $u(x) \le \left(\frac{R + d}R\right)^2u(y)$. For $R \to \infty$ this gives $u(x) \le u(y)$. With $x$ and $y$ exchanged we get $u(y) \le u(x)$. So $u(x) = u(y)$ for any two points.
:::

## Problems

::problem x.ana.pde.square

:::write grid short | A plate made of points
Draw a finite piece of squared paper. Call some of its points *border points* and the others *inner points*, so that each inner point has all its four neighbours in the piece. For given numbers at the border points we look for numbers at the inner points such that each is the average of its four neighbours. Show that there is exactly one solution, whatever the numbers at the border are. Where did the needle go?
+++ hint
As many equations as unknowns. What does linear algebra say if the system with $0$ on the border has only the solution $0$?
+++
First let the border values be $0$, and let $M$ be the largest value of a solution. If an inner point has the value $M$, all its neighbours have it, and their neighbours too. Go to the right until you meet a border point, which must happen since the piece is finite. So $M = 0$ or the largest value is on the border anyway, and $M \le 0$. In the same way the smallest value is at least $0$. So only $0$ is a solution. For $n$ inner points we have $n$ linear equations with $n$ unknowns, and a square system with only one solution for the right side $0$ has exactly one for every right side. So here existence follows from uniqueness. A needle, a single inner point that is made a border point, is noticed by its neighbours on paper. But if the squares become smaller and smaller, its influence at a fixed place tends to $0$, though only slowly, as the logarithm suggests.
:::
