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

You drive at a steady ten metres per second, and you turn the wheel to the left, a little further in every second, and never back. In each second your rate of turning grows by at least one degree per second.

:::write guess line
You have a full tank and a whole day. How far from your start can you get?
:::

Nobody has said how exactly you turn. You may turn the wheel evenly or not, slowly or fast, as long as the rate of turning grows by at least so much in every second. At the beginning you may even be in a bend to the right.

And yet there is a number that holds for every such drive, however long it lasts. You will never be more than $606$ metres from your start.

## The drive as an integral

Measure lengths so that your speed is $1$. If $\varphi(t)$ is the direction in which you drive at the time $t$, your way from the time $a$ to the time $b$ is
$$\int_a^be^{i\varphi(t)}\,dt ,$$
as a complex number. Its size is the distance [as the crow flies][^walk]. The rate of turning is $\varphi'$, and the promise is that this rate grows at least by some number $\mu > 0$ in each unit of time: $\varphi'' \ge \mu$.

[^walk]: We met such a walk before, with a rate of turning that grew evenly, and there the end could be calculated. [What is left when almost everything cancels?](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres)

:::pause two-ways
There are two reasons why a piece of the drive brings you not far. Which ones? Think of a piece on which you turn fast, and of one on which you hardly turn.
+++
If you turn fast, you go round in small circles. If you hardly turn, you may go straight on, but by the promise this cannot last long. So a piece without much turning is *short*.
:::

This is the plan. We have to say how far fast turning can bring you, and then where to cut.

## If you turn fast

Let the rate of turning be at least $\mu$ now, $\varphi' \ge \mu$ on the whole interval. If it were constant, $\varphi' = \mu$, you would drive round a circle of the radius $\frac1\mu$, and never be further than $\frac2\mu$ from your start. So one expects something like this in general.

:::pause trust
Do you believe this: *whoever turns at least at the rate $1$ all the time stays within a fixed distance of the start*? Try to break it. You may turn faster and slower as you like, but never slower than $1$.
+++
Look at the compass. Suppose that each time you head east you turn as slowly as allowed, and each time you head west you turn three times as fast. Then you spend more time going east than going west.
:::

:::write drift proof | The driver who escapes
Suppose that in the direction $x$ the rate of turning is $\frac3{2 + \cos x}$, a number between $1$ and $3$. So a small turn $dx$ in this direction takes the time $\frac{2 + \cos x}3\,dx$. How far do you get in one full turn, in which direction, and how long does it take?
+++ hint
Compute $\int_0^{2\pi}e^{ix}\,\frac{2 + \cos x}3\,dx$ and the same integral without $e^{ix}$.
+++
The way is $\frac23\int_0^{2\pi}e^{ix}\,dx + \frac13\int_0^{2\pi}(\cos x + i\sin x)\cos x\,dx = 0 + \frac\pi3$. So each full turn brings you $\frac\pi3 \approx 1.05$ to the east, and nothing to the north. It takes the time $\int_0^{2\pi}\frac{2 + \cos x}3\,dx = \frac{4\pi}3$. After $n$ turns you are $\frac{\pi n}3$ away, and there is no bound. You move away with a quarter of your speed.
:::

:::atom ana.asymptotics.false-turning | Not true
There is a constant $C$ such that every infinitely often differentiable $\varphi$ with $\varphi' \ge 1$ on $[a, b]$ satisfies $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le C$.
:::

::live ana-large/steer

[The trick was to change][^drift] the rate up and down in time with the compass. So let us forbid that. Suppose that the rate only grows, or only falls: let $\varphi'$ be *monotone*.

[^drift]: ![drift]
  Four turns of the driver who escapes. In the upper half of each loop, heading west, the bend is tight.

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
Let $\varphi'' \ge \mu > 0$ on $[a, b]$, and let $\delta > 0$. Show that the times with $|\varphi'(t)| < \delta$ form an interval of a length at most $\frac{2\delta}\mu$. Bound the way on this interval by its length, and the ways before and after it by the last result. Which $\delta$ is best?
+++ hint
How much does $\varphi'$ grow at least in a time $\ell$? The sum to make small is $\frac{2\delta}\mu + \frac6\delta$.
+++
As $\varphi'$ rises strictly, the times with $-\delta < \varphi'(t) < \delta$ form an interval. (It may be empty.) In a time $\ell$ the rate grows by at least $\mu\ell$, so $\mu\ell \le 2\delta$. On this piece the way is at most as long as the time, $\frac{2\delta}\mu$.

Before it $\varphi' \le -\delta$ and after it $\varphi' \ge \delta$. There the result for fast turning gives at most $\frac3\delta$ each. (For a negative $\varphi'$ take the mirror image.) So the whole is at most $\frac{2\delta}\mu + \frac6\delta$. The two parts have the constant product $\frac{12}\mu$, and so [their sum is smallest when they are equal](/atom/ana.ineq.amgm-two): $\delta^2 = 3\mu$. Then it is $\frac{4\sqrt3}{\sqrt\mu} < \frac8{\sqrt\mu}$.
:::

:::atom ana.asymptotics.van-der-corput | Van der Corput's bounds
Let $\varphi : [a, b] \to \mathbb R$ be twice continuously differentiable and $\mu > 0$.

If $|\varphi'| \ge \mu$ on $[a, b]$ and $\varphi'$ is monotone, then $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le \frac3\mu$.

If $|\varphi''| \ge \mu$ on $[a, b]$, then $\bigl|\int_a^be^{i\varphi(t)}\,dt\bigr| \le \frac8{\sqrt\mu}$.

If $|\varphi''| \ge \mu$ and $g : [a, b] \to \mathbb C$ is continuously differentiable, then $\bigl|\int_a^bg\,e^{i\varphi}\,dt\bigr| \le \frac8{\sqrt\mu}\Bigl(|g(b)| + \int_a^b|g'|\,dt\Bigr)$.
:::

The remarkable thing is what does *not* stand on the right side: the length of the interval.

:::recall guess
This was your guess about the drive of a whole day. Compare:
:::

One degree per second in each second is $\mu = \frac\pi{180}$. So $\frac8{\sqrt\mu} \approx 60.6$ seconds of driving, that is $606$ metres. Nobody claims that you can really get so far. If the rate grows evenly from $0$, you get no further than $128$ metres.

Before, with [a phase that we knew near one point](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres), the size $\frac1{\sqrt\lambda}$ came from a formula. Here the same power comes from a promise about $\varphi''$ alone. Such bounds are worth much where one phase has to be compared with many others, or where nobody can compute the stationary points.

::drills bend

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Fast turning keeps one near only if the rate of turning is monotone. Who turns slowly eastwards and quickly westwards escapes.
- With $|\varphi'| \ge \mu$ and $\varphi'$ monotone the bound is $\frac3\mu$: two ends and one total change.
- With $|\varphi''| \ge \mu$ the slow part is short. Cut there, use the length inside and the first bound outside, and balance.
- The bounds do not depend on how long the drive lasts.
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
Each further derivative costs a root: the powers are $\frac1\mu$, $\frac1{\mu^{1/2}}$, $\frac1{\mu^{1/3}}$.
:::

:::write sharp proof | The power is right
Show that the power $\frac1{\sqrt\mu}$ in the second bound cannot be improved: for every $\mu > 0$ there is a phase with $\varphi'' = \mu$ and an interval for which the integral is at least $\frac1{2\sqrt\mu}$ in size.
+++ hint
Take $\varphi(t) = \frac\mu2t^2$ and an interval on which $\varphi \le 1$.
+++
Let $\varphi(t) = \frac\mu2t^2$ on $\bigl[0, \frac1{\sqrt\mu}\bigr]$. There $0 \le \varphi \le \frac12$, so $\cos\varphi \ge \cos\frac12 > 0.87$. The real part of the integral is at least $\frac{0.87}{\sqrt\mu}$. In words: during the time $\frac1{\sqrt\mu}$ one has hardly begun to turn. The constant $8$, on the other hand, is not the best one, and we have not tried to find it.
:::
