---
id: dev.top.orbits.predict.fifty-five-steps
title: Can one predict a motion whose rule one knows exactly?
status: draft
commission: the reading "predict" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.predict.fifty-five-steps/checks/
mathematics: dev.top.orbits.predict.fifty-five-steps/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Double $0.1$ again and again, and drop the whole part each time, so that $1.6$ becomes $0.6$. By hand one finds
$$0.1,\ 0.2,\ 0.4,\ 0.8,\ 0.6,\ 0.2,\ \dots$$
and so on for ever. An ordinary computer shows nearly the same for a long time. But after fifty steps it shows $0.40625$ in place of $0.4$, then $0.8125$, $0.625$, $0.25$, $0.5$, and after $55$ steps $0$. There it stays.

:::write guess line
In which step did the computer make its mistake?
:::

## Where the zero comes from

A computer writes numbers in base two, usually with $53$ digits. The fraction $\frac1{10}$ has endlessly many binary digits. So in place of $\frac1{10}$ the computer stores [the nearest number that it can write][^nearest]. This is
$$y = \frac{3602879701896397}{2^{55}}.$$

[^nearest]: This is the usual way of rounding. Between $\frac1{16}$ and $\frac18$ the numbers with $53$ binary digits are the multiples of $\frac1{2^{56}}$. As $\frac{2^{56}}{10} = 7205759403792793.6$, the nearest one is $\frac{7205759403792794}{2^{56}}$, and this is $y$.

:::pause exact
In base two, doubling only moves the point, and dropping the whole part only takes away digits. So the computer carries out all steps without any error. What is the orbit of $y$?
+++
The numerator of $y$ is odd. So after $n$ steps, for $n$ from $0$ to $55$, the denominator is $2^{55-n}$ in lowest terms. After $55$ steps the number is whole, and without its whole part it is $0$. The number $y$ has [a tail of the length $55$](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six) and ends at a resting point.
:::

(As whole parts are dropped, $1$ counts as $0$, and the numbers from $0$ to $1$ form a circle. The points that follow one another are the *orbit* of the first.) The computer has shown a true orbit, only not the one we asked for. How far apart were the two at the beginning? We have $2^{55} = 36028797018963968$, and ten times the numerator of $y$ is $36028797018963970$. So
$$y - \frac1{10} = \frac{2}{10 \cdot 2^{55}} = \frac1{5 \cdot 2^{55}},$$
which is less than $10^{-17}$. Each of the first $55$ steps doubles this difference, and then it has become $\frac15$. The true orbit is then at $\frac45$, and the computer is at $1$, which is $0$ on the circle.

## How a small difference grows

Let $d(x, y)$ be the distance of two points on the circle: the distance of $x - y$ to the nearest whole number. It is never greater than $\frac12$. As long as it is at most $\frac14$, a step doubles it.

:::pause separate
Show that any two different points are at some time at least $\frac14$ apart, however close they were at the beginning.
+++
Suppose that they were always less than $\frac14$ apart. Then each step would double the distance, and after $n$ steps it would be $2^n$ times the first one. But this grows beyond all bounds, as the first distance is not $0$.
:::

::live top-orbits/twins

So no measurement helps for ever. If one knows the start only up to an error, however small, then there is another possible start, and a time at which the two possible answers are far apart. This has a name.

:::pause define
Try to say it for a map $T$ of a metric space $X$: *$T$ depends sensitively on the start*. In which order do the point $x$, the small error $\varepsilon$, the size $c$ and the time $n$ have to be chosen?
+++
There is a number $c > 0$, one for the whole space, with this property: for every $x$ and every $\varepsilon > 0$ there are a point $y$ with $d(x, y) < \varepsilon$ and a time $n$ with
$$d\bigl(T^n(x), T^n(y)\bigr) \ge c.$$
The time may depend on the point and on the error. The size $c$ must be the same for all.
:::

So $T$ depends sensitively on the start if there is one number $c > 0$ such that close to every point $x$, however close, there is a point whose orbit is at some time at least $c$ away from the orbit of $x$. The usual name for this is *sensitive dependence on initial conditions*. Many know it as the *butterfly effect*.

It is worth noticing how little one gains by measuring better. Let the start be known up to an error $\varepsilon$, and let an error $\delta$ be allowed at the end, with $0 < \varepsilon \le \delta < \frac12$. Under doubling [the forecast is safe][^safe] as long as $2^n\varepsilon \le \delta$. If the start is known ten times as exactly, one can go on for three or four steps more, since $\log_210 \approx 3.3$. So for long forecasts with the same $\delta$, twice as many steps need about twice as many digits.

[^safe]: The largest possible error after $n$ steps is the smaller one of $2^n\varepsilon$ and $\frac12$. An error at the start of $\varepsilon$, or of $\frac1{2^{n+1}}$ if this is smaller, leads to it. So the last safe step is the largest $n$ with $n \le \log_2\frac\delta\varepsilon$, and it moves by three or four if $\varepsilon$ is divided by $10$.

:::pause weather
Doubling is known exactly, but the possible starts fill an interval that is longer than $\frac1{2^{100}}$. Why is every place possible after a hundred steps? Name a statement about the future that is safe all the same, and one that holds only for *most* of the possible starts.
+++
A hundred doublings stretch the interval to a length greater than $1$, so it covers the whole circle. Safe are the statements that hold for all possible starts: for instance, where the point is after five steps, up to $32$ times the error.

By [the theorem on dense orbits](/read/dev.top.orbits.one-orbit-everywhere.every-word-in-one-number) and its proof, most of the starts visit every interval of positive length at some time. But the fractions $\frac k{2^m}$ among them do not. Here *most* means all but a meagre set. This says nothing about a probability, and the theorem does not say when a visit takes place.
:::

::drills growth

## Must the map stretch?

Doubling stretches all small distances, so the result is no wonder. Now comes a theorem in which no distance appears among the assumptions. Suppose of a continuous map $T$ on an infinite metric space only the following. (A metric space is a set with a distance. Whoever likes may think of the circle.)

There are two assumptions:

- one can get from every [region][^region] to every other region, and
- each region contains a point that lies on a cycle.

[^region]: A *region* is here an open set that is not empty. One can get from $U$ to $V$ if some $T^n$ sends some point of $U$ into $V$. More on this under [dense orbits](/read/dev.top.orbits.one-orbit-everywhere.every-word-in-one-number).

*Then $T$ depends sensitively on the start.* The assumptions speak of motions that are perfectly regular, the cycles. Yet they lead to a motion that cannot be predicted.

Take any point $x$. We look for a point near $x$ whose orbit goes away from that of $x$. [Three orbits play a part][^three].

[^three]: ![three]
  Near $x$ there is a point $p$ on a cycle, and a point $y$ that goes far away. At the right moment $p$ is home and $y$ is not.

*First*, there is a cycle far from $x$. More exactly: there is a number $c > 0$, the same for every $x$, such that for each $x$ some cycle keeps at least the distance $4c$ from it.

:::pause two-cycles
Why are there two cycles without a common point? And why is one of them far from $x$?
+++
Two cycles with a common point are the same cycle, since the point determines the rest. If there were only one, the points that lie on a cycle would be just its finitely many points. In an infinite metric space the complement of a finite set is a region, and it would contain no point that lies on a cycle.

Let $8c$ be the smallest distance between a point of the one and a point of the other cycle. If $x$ had a point of each at a distance less than $4c$, these two points would be less than $8c$ apart. So one of the two cycles keeps at least the distance $4c$ from $x$. And $c$ was chosen without looking at $x$.
:::

*Second*, there is a point $p$ on a cycle very near to $x$. Let $n$ be the number of steps after which it is back. So at the times $n, 2n, 3n, \dots$ it is again near $x$.

*Third*, there is a point $y$, just as near to $x$, that at some time comes close to the far cycle and stays close to it, at a distance less than $c$, for $n$ steps one after another. It need not hit the cycle.

:::pause companion
Why can one ask $y$ to stay for $n$ steps, although one can only prescribe the region to which it gets?
+++
Let $q$ be a point of the far cycle. All points that are close enough to $q$ stay at a distance less than $c$ from the orbit of $q$ for $n$ steps, because $T, T^2, \dots, T^n$ are continuous. These points form a region. One can get to this region from the region around $x$.
:::

Among the $n$ steps for which $y$ stays with the far cycle there is one at a multiple of $n$. At this moment $p$ is home. Now $p$ is near $x$, and $y$ is near a point that is at least $4c$ from $x$.

:::pause finish
Let both $p$ and $y$ be less than $c$ from $x$ at the start. Show that at this moment one of the orbits of $p$ and $y$ is more than $c$ away from the orbit of $x$.
+++
The place of $y$ is less than $c$ from a point of the far cycle, and this point is at least $4c$ from $x$. The place of $p$ is $p$ itself, less than $c$ from $x$. So the two places are more than $4c - c - c = 2c$ apart. The orbit of $x$, wherever it is, cannot be within $c$ of both.
:::

As $p$ and $y$ may be chosen as near to $x$ as one likes, and $c$ is always the same, this is what we wanted.

:::atom top.orbits.dense-cycles | Cycles everywhere, and ways from everywhere to everywhere
Let $X$ be a metric space with infinitely many points and $T : X \to X$ continuous. If one can get from every nonempty open set to every other, and if every nonempty open set contains a point of a cycle, then $T$ depends sensitively on the start.
:::

[This was found in 1992][^banks]. Before, one had called a map *chaotic* if it had all three properties, the two assumptions and the conclusion.

[^banks]: J. Banks, J. Brooks, G. Cairns, G. Davis and P. Stacey, *On Devaney's definition of chaos*, American Mathematical Monthly 99 (1992), 332–334.

## Are the cycles needed?

Take a step around the circle by an irrational part of it, $x \mapsto x + \sqrt2$. Its multiples [come near every point](/atom/nt.approx.kronecker), so every orbit is dense, and one can get from everywhere to everywhere.

:::pause turning
Can one predict this motion?
+++
As well as one can wish. The distance of two points never changes. A measurement with an error of $\frac1{1000}$ gives each later place with the same error, provided that the step is known exactly. There are no cycles here, and so the theorem does not apply.
:::

So an orbit can come as near to every place as one likes, and the motion can still be predicted.

::drills which

:::recall guess
This was your guess about the computer's mistake. Compare:
:::

Back to the computer: in which step did it make its mistake? In none. The only error was made before the first step, when $\frac1{10}$ was stored. It was smaller than $10^{-17}$, and fifty-five doublings made it visible.

:::write whole-proof proof | Doubling cannot be predicted, with nothing in front of you
Prove that $D(x) = 2x$ on the circle depends sensitively on the start. Then show that for every point $x$ and every $\varepsilon > 0$ there is even a point $y$ with $d(x, y) < \varepsilon$ whose orbit ends at $0$.
+++ hint
For the second part look at the fractions whose denominator is a power of $2$.
+++
Take $c = \frac14$. Let $x$ be a point and $\varepsilon > 0$. Take any $y \ne x$ with $d(x, y) < \varepsilon$. If the distance of the two orbits were always less than $\frac14$, each step would double it, since $2a$ is the distance of $2x$ and $2y$ if $a = d(x, y) \le \frac14$. So it would be $2^n d(x, y)$ after $n$ steps, for all $n$, which is impossible for a number less than $\frac14$. So at some time the distance is at least $c$.

For the second part choose $m$ with $2^{-m} < \varepsilon$. Some fraction $y = \frac k{2^m}$ has a distance of less than $\varepsilon$ from $x$. And $D^m(y) = k$, which is $0$ on the circle.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One can know a rule exactly and still not know the future, because one does not know the start exactly.
- *Sensitive* means: one size $c$ for all points and all errors, however small.
- When the error is doubled in each step and the same error is allowed at the end, ten times the precision gives only three or four more safe steps.
- Look for three orbits: the point, a neighbour that comes home, and a neighbour that is far away at this moment.
- A dense orbit alone does not make a motion unpredictable.
:::

## Problems

::problem x.top.orbits.no-cycle-without-stretching

:::write shadowing proof | Is a wrong orbit worth anything?
Someone doubles on the circle and makes a small error in every step. So they get points $x_0, x_1, \dots, x_N$ for which $x_{n+1}$ is not $2x_n$ but only has a distance of at most $\varepsilon$ from it. Show that there is a true orbit $y_0, y_1, \dots, y_N$, with $y_{n+1} = 2y_n$, that stays at a distance of at most $\varepsilon$ from these points *the whole time*.
+++ hint
Begin at the end, with $y_N = x_N$, and go backwards. What does halving do to a distance?
+++
Let $y_N = x_N$. Suppose that $y_{n+1}$ has been found, with $d(y_{n+1}, x_{n+1}) \le \varepsilon$. Then
$$\begin{aligned} & d(y_{n+1}, 2x_n) \\ & \le d(y_{n+1}, x_{n+1}) + d(x_{n+1}, 2x_n) \\ & \le 2\varepsilon. \end{aligned}$$
So $y_{n+1} = 2x_n + r$ on the circle for a number $r$ with $|r| \le 2\varepsilon$. Let $y_n = x_n + \frac r2$. Then $2y_n = y_{n+1}$ and $d(y_n, x_n) \le \varepsilon$. In this way one comes back to $y_0$.

So the wrong orbit is close to a true one, though in general not to the one that begins at $x_0$. Forwards the errors can grow. Backwards one may choose, of the two halves of a point, one that is nearest, and either of them if both are equally near. The distance from $y_{n+1}$ to $2x_n$ can be as large as $2\varepsilon$. But it is halved, and so the distance from $y_n$ to $x_n$ is at most $\varepsilon$ again. This is why pictures made by a computer can be trusted in some respects, even where a single prediction cannot.
:::
