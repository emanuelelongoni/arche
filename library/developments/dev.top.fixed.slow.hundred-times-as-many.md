---
id: dev.top.fixed.slow.hundred-times-as-many
title: How slowly does an orbit arrive when the derivative is one?
status: draft
commission: the reading "how-slow" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.slow.hundred-times-as-many/checks/
mathematics: dev.top.fixed.slow.hundred-times-as-many/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Stay in radians, take a number between $0$ and $\pi$, and press the sine key, again and again. For $0 < x < \pi$ we have $0 < \sin x < x$. So the numbers fall, and they stay positive. Their limit must be a number that the sine does not change, and this is only $0$. But how slowly they fall! From $0.5$ the display still shows $0.098$ after three hundred presses. The cosine key has found seven digits of its resting point after about forty.

Begin with $0.5$, with $1.5$ or with $3$, and be patient:

| presses | from $0.5$ | from $1.5$ | from $3$ |
|---|---|---|---|
| $1000$ | $0.0544$ | $0.0546$ | $0.0511$ |
| $100\,000$ | $0.005477$ | $0.005477$ | $0.005473$ |

Two things are odd. A hundred times as many presses make the number only about ten times smaller. And the three starts, so different at first, have almost disappeared.

:::write guess line
Where did the start go? And how large, do you think, is the number after ten million presses from one of these three starts?
:::

## No steady price

[Near a resting point](/read/dev.top.fixed.multiplier.cosine-key) each step multiplies the error by nearly the slope there. The sine has the slope $\cos 0 = 1$ at $0$. So nothing is gained in this first approximation. What is gained comes from the next term:
$$\sin x = x - \frac{x^3}6 + \cdots$$
At $x = 0.1$ a press takes away about $\frac1{6000}$, and at $x = 0.01$ only $\frac1{6\,000\,000}$. *The nearer the point is, the more it hesitates.*

Let us look at the simplest hesitating step, $f(x) = x - x^2$, and start at $x_0 = \frac12$:
$$\tfrac12,\ \ \tfrac14,\ \ \tfrac3{16},\ \ \tfrac{39}{256},\ \ \dots$$

:::pause reciprocal
These fractions do not look friendly. Compute instead the numbers $u_n = \frac1{x_n}$, to one decimal. What do you notice?
+++
$2,\ 4,\ 5.3,\ 6.6,\ 7.7,\ 8.9,\ 10.0,\ 11.1,\ \dots$ They grow, and after the first steps each one adds a little more than $1$. That is a movement one can follow: after $n$ steps $u_n$ should be about $n$, and so $x_n$ about $\frac1n$.
:::

In the ruler $u = \frac1x$ the point no longer hesitates. Its pace becomes steady. Is this an accident?
$$\frac1{x - x^2} = \frac1{x(1 - x)} = \frac1x + \frac1{1 - x} .$$
So the step adds $\frac1{1 - x}$ to $u$, and this tends to $1$ as $x \to 0$.

::live top-fixed/slow

## The right ruler

How does one find the ruler for the sine, or for any other step that takes away about $c\,x^{q+1}$?

Imagine for a moment that time ran without steps. Then the law would be $x' = -c\,x^{q+1}$: the speed is what one step takes away. Which function of $x$ grows evenly under this law?

:::pause ruler
Compute the derivative of $u = x^{-q}$ with respect to time.
+++
By the chain rule $u' = -q\,x^{-q-1}x' = -q\,x^{-q-1}\cdot(-c\,x^{q+1}) = qc$. It is constant. So $u = x^{-q}$ is the ruler, and it grows by $qc$ in each unit of time.
:::

For the sine $q = 2$ and $c = \frac16$. So we expect that $u = \frac1{x^2}$ grows by about $2 \cdot \frac16 = \frac13$ in each press, as soon as $x$ is small. After $n$ presses it would be about $\frac n3$, and $x_n$ about $\sqrt{\frac3n}$. For $n = 100\,000$ this is $0.005477$. From $0.5$ and from $1.5$ the display showed just this, and from $3$ nearly this.

It remains to show that steps do not spoil what is true without steps.

:::write evenly proof | In the long run each step adds nearly the same
Let $x_n > 0$ with $x_n \to 0$, and suppose that $\frac{x_n - x_{n+1}}{x_n^{q+1}} \to c$ for some $q, c > 0$. Let $u_n = x_n^{-q}$. Show that $u_{n+1} - u_n \to qc$.
+++ hint
Write $x_{n+1} = x_n(1 - t_n)$. What is $t_n$, and what is the limit of $t_nu_n$?
+++
Let $t_n = \frac{x_n - x_{n+1}}{x_n}$. Then $x_{n+1} = x_n(1 - t_n)$ and $t_nu_n = \frac{x_n - x_{n+1}}{x_n^{q+1}} \to c$. As $u_n \to \infty$, we have $t_n \to 0$, and $t_n > 0$ from some $n$ on. So
$$\begin{aligned} u_{n+1} - u_n &= u_n\bigl((1 - t_n)^{-q} - 1\bigr) \\ &= u_nt_n\cdot\frac{(1 - t_n)^{-q} - 1}{t_n} . \end{aligned}$$
The first factor $u_nt_n$ tends to $c$. The last quotient tends to the slope of $(1 - t)^{-q}$ at $t = 0$, and this is $q$.
:::

So what one step adds to $u_n$ *tends* to $qc$. The first steps may add much more or much less. Then $\frac{u_n}n$, the mean of the increases up to the term $\frac{u_0}n$, which tends to $0$, tends to $qc$ too. This is a [theorem of Stolz and Cesàro](/atom/ana.series.stolz): if the increases of a sequence tend to a number, so does the sequence divided by $n$.

And now one sees where the start has gone. $u_n$ is $u_0$ and the sum of the first $n$ increases. The increases, too, can depend on the start, above all the first ones. But they tend to the same number $qc$ for every start whose orbit tends to $0$ from the right, and so does their mean. *And $u_0$ disappears when one divides by $n$.*

:::atom top.fixed.slow | How slowly it arrives
Let $c, q > 0$ and let $f$ be a function on $(0, r]$ with positive values and
$$\frac{x - f(x)}{x^{q+1}} \to c \qquad (x \to 0) .$$
Then $f(x) < x$ for all small $x$. If moreover $f$ is continuous near $0$, every orbit that starts near enough to $0$ tends to $0$.

For every orbit $x_0, x_1, \dots$ in $(0, r]$ that tends to $0$,
$$n^{1/q}\,x_n \to \frac1{(qc)^{1/q}} .$$
The limit does not depend on $x_0$.
:::

The theorem speaks about one side of the point. On the other side the same step may do something else: $x - x^2$ carries negative numbers away.

::drills speed

## What it costs

For the sine $x_n \approx \sqrt{\frac3n}$. To make the error ten times smaller, one needs [in the long run about a hundred times as many steps][^price]. At the cosine key one more digit costs about six more presses as soon as one is near the resting point, however many digits one has already. At the sine key one more digit makes the number of all presses about a hundred times as large in the long run. So the new digit alone costs about $99$ times as much as all before it together.

[^price]: Let $N$ be the first number with $x_N < \eta$, for a small $\eta > 0$. Then $x_N < \eta \le x_{N - 1}$, so $N x_N^2 < N\eta^2 \le N x_{N - 1}^2$. By the theorem both ends tend to $3$ as $\eta \to 0$. So $N$ is about $\frac3{\eta^2}$, and this becomes a hundred times as large if $\eta$ becomes ten times smaller.

:::recall guess
This was your guess about the start and about ten million presses. Compare:
:::

After ten million presses the number is about $\sqrt{\frac3{10^7}} \approx 0.000548$ for each of our three starts, once more about ten times smaller than after a hundred thousand. The start is still there, in $u_0$ and in the first increases. But next to $\frac n3$ this counts less and less.

"The start is forgotten" is true in this sense: the limit of $\sqrt n\,x_n$ is the same for all starts between $0$ and $\pi$. It does not say that all starts need the same number of presses to get below a given bound, or that ten million presses are enough for every start to show the limit.

:::pause shortcut
Can you find a start for which the display is below $\frac1{1000}$ after a single press, and not $0$?
+++
A number a little smaller than $\pi$, for example $3.1415$. If $x_0 = \pi - h$ with $0 < h < \frac1{1000}$, then $x_1 = \sin h$ lies between $0$ and $h$. Here it is about $0.0000927$. The first press has brought the number near to $0$, and from there on it falls very slowly. After ten million presses it is still about $0.0000914$, and the limit of $\sqrt n\,x_n$ does not show yet.
:::

::drills cost

## Why it matters where the derivative is one

An algorithm that repeats a step is judged by the slope at its goal. Let an orbit tend to the goal without ever hitting it. With the slope $\frac12$ it gains a digit in three or four steps, as soon as it is near. With the slope $1$ it can seem to have arrived long before it has: the display hardly changes, and yet the goal is far away. After $1000$ presses of the sine key from one of our three starts the next press changes the number by less than $0.00003$, and the error is still about $0.05$. *That the steps are short does not mean that one is near.*

And there is a riddle in it. Halving is fast and the sine is slow. But one can ask whether they are the same motion, seen with different rulers: [What can one still see of a motion if the points may be renamed?](/read/dev.top.fixed.one-step-decides.half-and-sine)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With the slope one the first term that is lost near the goal decides the speed. If this term is $cx^{q+1}$ with $c, q > 0$, every positive orbit that tends to $0$ falls like $(qcn)^{-1/q}$.
- Do not watch $x$. Watch $u = x^{-q}$. What a step adds to it tends to $qc$.
- One finds the ruler by imagining the law without steps.
- The start changes $u_0$ and can change the increases of $u$. But for every positive orbit that tends to $0$ the increases tend to the same number, and so does their mean.
:::

## Problems

:::write third proof | A sum of small steps
Let $x_0 = 1$ and $x_{n+1} = x_n - \frac{x_n^2}{1 + x_n}$. Find a formula for $x_n$. Compare it with what the theorem says.
+++ hint
Bring the right side to one fraction, and look at $\frac1{x_{n+1}}$.
+++
$x - \frac{x^2}{1 + x} = \frac x{1 + x}$, so $\frac1{x_{n+1}} = \frac1{x_n} + 1$. Here the ruler $\frac1x$ grows by exactly $1$. So $\frac1{x_n} = n + 1$ and $x_n = \frac1{n + 1}$. In the theorem $q = 1$ and $c = 1$, because $\frac1{x^2}\cdot\frac{x^2}{1 + x} \to 1$, and it says $n\,x_n \to 1$.
:::

:::write series proof | The sum of all displays
Let $x_n$ be the numbers of the sine key from the start $1$. Do the sums $x_0 + x_1 + \dots + x_n$ stay bounded? What about the sums of the cubes $x_n^3$? Can you say what the sum of $x_n - \sin x_n$ is?
+++ hint
Compare with $\sum n^{-1/2}$ and $\sum n^{-3/2}$. For the last question write down the first few terms.
+++
As $\sqrt n\,x_n \to \sqrt3$, we have $x_n \ge \frac1{\sqrt n}$ from some $n$ on. The sums of $\frac1{\sqrt n}$ grow beyond every bound, so the sums of the $x_n$ do so too. And $x_n^3 \le \frac8{n^{3/2}}$ from some $n$ on, because $\sqrt3 < 2$. So [the sum of the cubes is finite](/read/dev.ana.series.blocks.over-the-edge).

$x_n - \sin x_n = x_n - x_{n+1}$. So the sum of the first $N$ terms is $x_0 - x_N$, and this tends to $x_0 = 1$. All that is ever lost adds up to what was there.
:::

:::write two-sided proof | The ruler for the power three halves
Let $f(x) = x - x^{3/2}$ for $0 \le x \le \frac14$, and start at $x_0 = \frac14$. Which ruler grows nearly evenly in the long run, and how large is $x_n$ after a million steps, about?
+++ hint
Here $q + 1 = \frac32$.
+++
$q = \frac12$ and $c = 1$, so the ruler is $u = x^{-1/2} = \frac1{\sqrt x}$. The orbit tends to $0$, because $0 < f(x) < x$ for $0 < x \le \frac14$ and $f$ is continuous. So what a step adds to $u$ tends to $\frac12$. By the theorem $n^2x_n \to \bigl(\frac12\bigr)^{-2} = 4$. So after a million steps we expect about $4 \cdot 10^{-12}$.

A limit alone does not say whether a million steps are enough. Here one can see it. With $s = \sqrt{1 - \frac1u}$ one step adds $\frac1{s(1 + s)}$ to $u$. This is more than $\frac12$ and less than $\frac1{2s^2} = \frac12 + \frac1{2(u - 1)}$. From $u_0 = 2$ we get $u_n \ge 2 + \frac n2$. So the step number $n + 1$ adds at most $\frac12 + \frac1{n + 2}$, and the terms $\frac1{n + 2}$ add up to less than $14$ in a million steps. So $u$ lies between $500\,002$ and $500\,016$ then, and $x = \frac1{u^2}$ is indeed about $4 \cdot 10^{-12}$.

This is much faster than the sine, and still no steady price for a digit: in the long run ten times as many steps give two digits more.
:::

::problem x.top.fixed.sine-key
