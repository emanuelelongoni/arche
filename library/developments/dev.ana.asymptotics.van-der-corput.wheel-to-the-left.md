---
id: dev.ana.asymptotics.van-der-corput.wheel-to-the-left
title: How far can one get if one turns more and more?
status: draft
commission: the reading "curvature-alone" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.van-der-corput.wheel-to-the-left/checks/
mathematics: dev.ana.asymptotics.van-der-corput.wheel-to-the-left/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

You drive at a steady ten metres per second, and you turn the wheel to the left, a little further all the time, and never back. In each second your rate of turning grows by at least one degree per second, in each half second by at least half as much, and so on: in every span of $h$ seconds, however short, it grows by at least $h$ degrees per second.

:::write guess line
You have a full tank and a whole day. How far from your start can you get?
:::

Nobody has said how exactly you turn. You may turn the wheel evenly or not, slowly or fast, as long as the rate of turning grows by at least so much in every span of time. At the beginning you may even be in a bend to the right.

And yet there is a number that holds for every such drive, however long it lasts. You will never be more than $606$ metres from your start.

## The drive as an integral

Measure lengths so that your speed is $1$. If $\varphi(t)$ is the direction in which you drive at the time $t$, your way from the time $a$ to the time $b$ is
$$\int_a^be^{i\varphi(t)}\,dt ,$$
as a complex number. Its size is the distance [as the crow flies][^walk]. We assume that $\varphi$ is twice continuously differentiable. The rate of turning is $\varphi'$, and the promise is that in every span of time $h > 0$ this rate grows by at least $\mu h$, with some number $\mu > 0$. This says the same as $\varphi'' \ge \mu$.

[^walk]: We met such a walk before, with a rate of turning that grew evenly, and there the end could be calculated. [What is left when almost everything cancels?](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres)

:::pause two-ways
There are two reasons why a piece of the drive brings you not far. Which ones? Think of a piece on which you turn fast, and of one on which you hardly turn.
+++
If you turn fast, the bend is tight at each moment, and one may hope that the steps nearly cancel in each turn. (This needs a proof, and a condition.) If you hardly turn, you may go straight on, but by the promise this cannot last long. So a piece without much turning is *short*.
:::

This is the plan. We have to say how far fast turning can bring you, and then where to cut.

## If you turn fast

Let the rate of turning be at least $\mu$ now, $\varphi' \ge \mu$ on the whole interval. If it were constant, $\varphi' = \mu$, you would drive round a circle of the radius $\frac1\mu$, and never be further than $\frac2\mu$ from your start. So one expects something like this in general.

:::pause trust
Do you believe this: *whoever turns at least at the rate $1$ all the time stays within a fixed distance of the start*? Try to break it. You may turn faster and slower as you like, but never slower than $1$.
+++
Look at the compass. Suppose that you turn as slowly as allowed when you head east, three times as fast when you head west, and that in between the time for a small turn changes evenly with the cosine of the direction. Then in each full turn you spend more time on the directions with an eastern part than on those with a western part. (The two rates for exactly east and exactly west alone do not decide this. Let a small turn $dx$ in the direction $x$ take the time $\frac{2 + \cos 3x}3\,dx$. Then the rates are again $1$ for east and $3$ for west. But the directions with an eastern part get only the time $\int_{-\pi/2}^{\pi/2}\frac{2 + \cos 3x}3\,dx = \frac{2\pi}3 - \frac29$, less than half of the whole $\frac{4\pi}3$.)
:::

:::write drift proof | The driver who escapes
Suppose that in the direction $x$ the rate of turning is $\frac3{2 + \cos x}$, a number between $1$ and $3$. So a small turn $dx$ in this direction takes the time $\frac{2 + \cos x}3\,dx$. How far do you get in one full turn, in which direction, and how long does it take?
+++ hint
Compute $\int_0^{2\pi}e^{ix}\,\frac{2 + \cos x}3\,dx$ and the same integral without $e^{ix}$.
+++
The way is $\frac23\int_0^{2\pi}e^{ix}\,dx + \frac13\int_0^{2\pi}(\cos x + i\sin x)\cos x\,dx = 0 + \frac\pi3$. So each full turn brings you $\frac\pi3 \approx 1.05$ to the east, and nothing to the north. It takes the time $\int_0^{2\pi}\frac{2 + \cos x}3\,dx = \frac{4\pi}3$. After $n$ turns you are $\frac{\pi n}3$ away, and there is no bound. On the average over each full turn you move to the east with a quarter of your speed.
:::

:::atom ana.asymptotics.false-turning | Not true
There is a constant $C$ such that every infinitely often differentiable $\varphi$ with $\varphi' \ge 1$ on $[a, b]$ satisfies $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le C$.
:::

::live ana-large/steer

[The trick was to change][^drift] the rate up and down in time with the compass. So let us forbid that. Suppose that the rate only grows, or only falls: let $\varphi'$ be *monotone*.

[^drift]: ![drift]
  Four turns of the driver who escapes. Between the two places where the road goes straight up or straight down, high in the loop, the driver heads west. The bend is tightest at the top.

:::write fast proof | Turning fast, and in one sense
Let $\varphi$ be twice continuously differentiable, $\varphi' \ge \mu > 0$ and monotone on $[a, b]$. Show that $\bigl|\int_a^be^{i\varphi}\,dt\bigr| \le \frac3\mu$. Where do you use "monotone"?
+++ hint
Integrate by parts: $e^{i\varphi} = \frac1{i\varphi'}\bigl(e^{i\varphi}\bigr)'$. What is $\int\bigl|\bigl(\frac1{\varphi'}\bigr)'\bigr|\,dt$ if $\frac1{\varphi'}$ is monotone?
+++
We get
$$\int_a^be^{i\varphi}\,dt = \Bigl[\frac{e^{i\varphi}}{i\varphi'}\Bigr]_a^b - \int_a^be^{i\varphi}\Bigl(\frac1{i\varphi'}\Bigr)'\,dt .$$
Each of the two ends gives at most $\frac1\mu$. In the last integral the size is at most $\int_a^b\bigl|\bigl(\frac1{\varphi'}\bigr)'\bigr|\,dt$. As $\varphi'$ is monotone, so is $\frac1{\varphi'}$. So its derivative does not change its sign, and the integral is $\bigl|\frac1{\varphi'(b)} - \frac1{\varphi'(a)}\bigr| \le \frac1\mu$. Together $\frac3\mu$.

Without "monotone" the last integral adds up every rise and every fall of $\frac1{\varphi'}$. For the driver who escapes this grows with every turn.
:::

::drills fast

## Where to cut

Back to the first promise, $\varphi'' \ge \mu$. Now the rate $\varphi'$ rises all the time, so it is monotone. But it may be near $0$ for a while.

:::write cut proof | The best cut
Let $\varphi$ be twice continuously differentiable with $\varphi'' \ge \mu > 0$ on $[a, b]$, and let $\delta > 0$. Show that the times with $|\varphi'(t)| < \delta$ form an interval of a length at most $\frac{2\delta}\mu$. Bound the way on this interval by its length, and the ways before and after it by the last result. Which $\delta$ is best?
+++ hint
How much does $\varphi'$ grow at least in a time $\ell$? The sum to make small is $\frac{2\delta}\mu + \frac6\delta$.
+++
As $\varphi'$ rises strictly, the times with $-\delta < \varphi'(t) < \delta$ form an interval. (It may be empty.) In a time $\ell$ the rate grows by at least $\mu\ell$, so $\mu\ell \le 2\delta$. On this piece the way is at most as long as the time, $\frac{2\delta}\mu$.

The other times form two intervals, one with $\varphi' \le -\delta$ and one with $\varphi' \ge \delta$. Each of them may be empty. The result for fast turning gives at most $\frac3\delta$ for each. (For a negative $\varphi'$ take the mirror image, with $-\varphi$ in place of $\varphi$.) So the whole is at most $\frac{2\delta}\mu + \frac6\delta$. The two parts have the constant product $\frac{12}\mu$, and so [their sum is smallest when they are equal](/atom/ana.ineq.amgm-two): $\delta^2 = 3\mu$. Then it is $\frac{4\sqrt3}{\sqrt\mu} < \frac8{\sqrt\mu}$.
:::

:::atom ana.asymptotics.van-der-corput | Van der Corput's bounds
Let $\varphi : [a, b] \to \mathbb R$ be twice continuously differentiable and $\mu > 0$.

If $|\varphi'| \ge \mu$ on $[a, b]$ and $\varphi'$ is monotone, then $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le \frac3\mu$.

If $|\varphi''| \ge \mu$ on $[a, b]$, then $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le \frac8{\sqrt\mu}$.

If $|\varphi''| \ge \mu$ and $g : [a, b] \to \mathbb C$ is continuously differentiable, then $\bigl|\int_a^bg\,e^{i\varphi}\,dt\bigr| \le \frac8{\sqrt\mu}\Bigl(|g(b)| + \int_a^b|g'|\,dt\Bigr)$.
:::

The same mirror image gives the case $\varphi'' \le -\mu$. As $\varphi'$ and $\varphi''$ are continuous, one that is never smaller than $\mu$ in size cannot change its sign.

The remarkable thing is what does *not* stand on the right side of the first two bounds: the length of the interval.

:::recall guess
This was your guess about the drive of a whole day. Compare:
:::

One degree per second in each second is $\mu = \frac\pi{180}$. So $\frac8{\sqrt\mu} \approx 60.6$ seconds of driving, that is $606$ metres. Nobody claims that you can really get so far. If the rate grows evenly from $0$, by exactly one degree per second in each second, your distance tends to $10\sqrt{90} \approx 95$ metres, ten times that of the earlier walk.

Before, with [a phase that we knew near one point](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres), the size $\frac1{\sqrt\lambda}$ came from a formula. Here the same power comes from a promise about $\varphi''$ alone. Such bounds are worth much where one phase has to be compared with many others, or where nobody can compute the stationary points.

::drills bend

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Fast turning alone gives no bound for the distance. It does if the rate of turning is also monotone, because then the total change of $\frac1{\varphi'}$ is only the difference of its values at the ends. Without this one can escape: let a small turn $dx$ in the direction $x$ take the time $\frac{2 + \cos x}3\,dx$.
- With $|\varphi'| \ge \mu$ and $\varphi'$ monotone the bound is $\frac3\mu$: two ends and one total change.
- With $|\varphi''| \ge \mu$ the slow part is short. Cut there, use the length inside and the first bound outside, and balance.
- These two bounds do not depend on how long the drive lasts. With a factor $g$ one needs its size at the end and its total change as well.
:::

## Problems

:::write weight proof | With changing speed
Prove the third bound from the second one. Let $E(t) = \int_a^te^{i\varphi}$.
+++ hint
Integrate $g\,E'$ by parts. The second bound holds for every end $t$.
+++
We have $E' = e^{i\varphi}$ and $E(a) = 0$. So $\int_a^bg\,e^{i\varphi}\,dt = g(b)E(b) - \int_a^bg'E\,dt$. By the second bound, used on $[a, t]$, we have $|E(t)| \le \frac8{\sqrt\mu}$ for every $t$. So the size is at most $\frac8{\sqrt\mu}\bigl(|g(b)| + \int_a^b|g'|\,dt\bigr)$. It is essential that the bound for $E(t)$ is the same for all $t$.
:::

:::write third proof | One derivative more
Let $\varphi$ be three times continuously differentiable with $\varphi^{(3)} \ge \mu > 0$ on $[a, b]$. Show that $\bigl|\int_a^be^{i\varphi}\,dt\bigr| \le \frac{16}{\mu^{1/3}}$.
+++ hint
Where is $|\varphi''| < \delta$? How long can this last? Outside use the second bound. Try $\delta = (4\mu)^{2/3}$.
+++
As $\varphi''$ rises at least at the rate $\mu$, the times with $|\varphi''| < \delta$ form an interval of a length at most $\frac{2\delta}\mu$. On each of the at most two other pieces $|\varphi''| \ge \delta$, and the way is at most $\frac8{\sqrt\delta}$. Together $\frac{2\delta}\mu + \frac{16}{\sqrt\delta}$. With $\delta = (4\mu)^{2/3}$ this is
$$\Bigl(2 \cdot 4^{2/3} + 16 \cdot 4^{-1/3}\Bigr)\mu^{-1/3} < (5.04 + 10.08)\,\mu^{-1/3} < 16\,\mu^{-1/3} .$$
So for the first, the second and the third derivative the powers are $\frac1\mu$, $\frac1{\mu^{1/2}}$ and $\frac1{\mu^{1/3}}$.
:::

:::write sharp proof | The power is right
Show that the power $\frac1{\sqrt\mu}$ in the second bound cannot be improved: for every $\mu > 0$ there is a phase with $\varphi'' = \mu$ and an interval for which the integral is at least $\frac1{2\sqrt\mu}$ in size.
+++ hint
Take $\varphi(t) = \frac\mu2t^2$ and an interval on which $\varphi \le 1$.
+++
Let $\varphi(t) = \frac\mu2t^2$ on $\bigl[0, \frac1{\sqrt\mu}\bigr]$. There $0 \le \varphi \le \frac12$, so $\cos\varphi \ge \cos\frac12 > 0.87$. The real part of the integral is at least $\frac{0.87}{\sqrt\mu}$. In words: during the time $\frac1{\sqrt\mu}$ one has hardly begun to turn. The constant $8$, on the other hand, is not the best one, and we have not tried to find it.
:::
