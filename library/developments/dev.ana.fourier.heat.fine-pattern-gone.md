---
id: dev.ana.fourier.heat.fine-pattern-gone
title: What happens if each wave fades at its own rate?
status: draft
commission: the reading "what-can-built-from-waves" of the inquiry "fourier-series" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.heat.fine-pattern-gone/checks/
mathematics: dev.ana.fourier.heat.fine-pattern-gone/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A thin metal ring has been warmed. The temperature along it has the form of a wave with one crest. On top of it lies a fine pattern with ten crests, just as high. Now the ring is left alone, and no heat gets in or out. The hottest places cool down, and the coldest grow warmer.

After some time the large wave has sunk to one half. How much is left of the fine pattern? One half, too? A tenth?

It is $\frac1{2^{100}}$. No thermometer could find it.

:::write guess line
Why does the fine pattern fade so much faster? And why such a strange number as $2^{100}$? Look at the distance that the heat must travel, and at how steep the pattern is.
:::

## One wave at a time

We need a law. Compare a place on the ring with its two neighbours, at a very small distance on both sides. How much warmer these are on average, one sees from [how strongly the curve of the temperature is bent][^bent]. This bend decides how fast the place grows warmer or colder. So let $u(x, t)$ be the temperature at the place $x$ and the time $t$. In suitable units the law is the *heat equation*

$$\frac{\partial u}{\partial t} = \frac{\partial^2u}{\partial x^2} .$$

[^bent]: The mean of $u(x + h)$ and $u(x - h)$, minus $u(x)$, is about $\frac{h^2}2u''(x)$. At a crest $u''$ is negative or $0$, so there the temperature is not rising.

The ring has the length $1$, so $u(x + 1, t) = u(x, t)$.

:::pause
Try a single wave with a changing height: $u(x, t) = h(t)e^{2\pi inx}$. What must $h$ satisfy?
+++
The left side is $h'(t)e^{2\pi inx}$. Differentiating twice in $x$ multiplies by $(2\pi in)^2 = -4\pi^2n^2$. So $h' = -4\pi^2n^2h$, and

$$h(t) = h(0)e^{-4\pi^2n^2t} .$$
:::

A wave keeps its form and only fades. The reason is that [differentiating just multiplies it](/read/dev.ana.fourier.smooth.same-waves-moved). And the rate contains $n^2$.

:::recall guess
Let $q = e^{-4\pi^2t}$ be the factor of the wave with one crest. The wave with $n$ crests has the factor $q^{n^2}$. If $q = \frac12$ and $n = 10$, this is $\frac1{2^{100}}$. The fine pattern is ten times as steep at the same height, and its bends are a hundred times as strong. In other words: heat has only a tenth of the way to go, and there ten times as much flows.
:::

The equation adds up: if $u$ and $v$ satisfy it, so does $u + v$. So if a function $f$ is a sum of waves, let [each wave fade by itself][^profiles], and add up again:

$$u(x, t) = \sum_n\hat f(n)e^{-4\pi^2n^2t}e^{2\pi inx} . \tag{1}$$

[^profiles]: ![profiles]
  A temperature at three times, and beside it the sizes of the shares for $n = 1, \dots, 10$. The average stays, and the fast waves go first. Shares of a size below $0.002$ are not drawn.

This is a general plan. [An equation $u' = Au$](/read/dev.ana.operators.exponential.carousel) with a map $A$ is easy on the eigenvectors of $A$. There it is an equation for numbers. Here $A$ is the second derivative, and the waves are eigenvectors.

::live ana-fourier/fading

::drills fading

## Smooth at once

Let $f$ be any continuous function with period $1$. It may have no derivative at any point. Is (1) a solution, for $t > 0$?

:::pause
How large are the terms, if $t > 0$? How many derivatives has $u(\cdot, t)$?
+++
The shares are bounded: $|\hat f(n)| \le \max|f|$. And $e^{-4\pi^2n^2t}$ falls faster than every power of $n$. So the shares of $u(\cdot, t)$ fall faster than every power, and $u(\cdot, t)$ has derivatives of all orders in $x$. In the same way one may differentiate in $t$, term by term. Each term satisfies the equation, so $u$ does.
:::

So the ring is smooth *at once*. However rough the temperature was, after a billionth of a second it has derivatives of all orders.

This has a price. Suppose we know the temperature now, and want to know what it was before. Then we must *divide* the shares by these tiny factors. If we knew the present exactly, this would give the past. But let the height of the tenth wave be wrong by only $10^{-12}$ degrees. If the first wave has sunk to a half, this error is multiplied by $2^{100}$, and the result is wrong by more than $10^{18}$ degrees. The faster the wave, the worse it is: [an error as small as one likes can make the computed past as wrong as one likes][^past], if it lies in a wave that is fast enough.

::live ana-fourier/fading show=back

[^past]: And most functions have no past at all. If $u(\cdot, t)$ has a corner somewhere at a time $t > 0$, it is not the state of a ring that was left alone before.

## Back to the beginning

One thing is still to be shown, and it looks harmless. At $t = 0$ all factors $e^{-4\pi^2n^2t}$ are $1$. So for $t \to 0$ the sum (1) should tend to $\sum\hat f(n)e_n(x) = f(x)$.

:::pause
Find two mistakes.
+++
First, the series $\sum\hat f(n)e_n(x)$ need not converge, for a function $f$ that is only continuous. We know only that the *averages* of its partial sums tend to $f$. Secondly, even if it does, one may not simply take the limit in each term. The bound that made everything converge was $e^{-4\pi^2n^2t}$, and this bound is lost when $t$ tends to $0$.
:::

The waves do not help here. We need another idea, and it comes from physics. The hottest place of a ring that is left alone cannot become still hotter. For at a crest the curve is never bent upwards.

:::write maximum proof | The highest temperature never rises
Let $w$ be real and continuous for all $x$ and all $t \ge 0$, with period $1$ in $x$, and let it satisfy the heat equation for $t > 0$. Let $M$ be the largest value of $w(x, 0)$. We want to show that $w(x, t) \le M$ for all $x$ and $t$.

1. Here is a first try. Let $w$ have its largest value up to the time $T$ at the point $(x_0, s)$ with $s > 0$. What do you know there about $\frac{\partial w}{\partial t}$ and $\frac{\partial^2w}{\partial x^2}$? Why is this not yet a contradiction?
2. Take $w - \varepsilon t$ instead, with a small $\varepsilon > 0$. Show that its largest value for $0 \le t \le T$ is taken at $t = 0$.
3. Conclude.
+++ hint
If the largest value is taken at a time $s > 0$, then shortly before it the values at $x_0$ were not larger.
+++
1. The largest value exists, because $w$ is continuous and periodic in $x$. At $(x_0, s)$ we have $\frac{\partial w}{\partial t} \ge 0$, since the values at $x_0$ just before were not larger. And $\frac{\partial^2w}{\partial x^2} \le 0$, since $x_0$ is a crest. The two are equal, so both are $0$. This is possible.
2. Let $v = w - \varepsilon t$. Then $\frac{\partial v}{\partial t} - \frac{\partial^2v}{\partial x^2} = -\varepsilon$. If the largest value of $v$ were taken at some $s > 0$, then the first derivative would be at least $0$ there and the second at most $0$, for the same reasons as before, and the left side would be at least $0$. But $-\varepsilon < 0$. So it is taken at $t = 0$.
3. At $t = 0$ we have $v = w \le M$. So $w(x, t) \le M + \varepsilon t \le M + \varepsilon T$ for every $\varepsilon > 0$. Let $\varepsilon \to 0$.
:::

With $-w$ in place of $w$ one sees that the lowest temperature never falls. So $|w|$ never grows beyond its largest value at the beginning.

Now the way back to $t = 0$ is open. Let $f$ be real, and let $g$ be a real [finite sum of waves that is uniformly close to $f$](/read/dev.ana.fourier.unique.invisible-to-powers), say $|f - g| \le \varepsilon$. For a finite sum there is no problem with limits: its solution $u_g$ is continuous down to $t = 0$. And the solutions stay close, too, $|u - u_g| \le \varepsilon$ [for all times][^close]. So $u$ is a uniform limit of functions that are continuous down to $t = 0$. Hence it is continuous there itself.

[^close]: For two real finite sums this is the principle just shown. For $f$ itself take real finite sums $g_N$ that tend to $f$ uniformly, such as the averages of the partial sums. Every share of $g_N - f$ is at most $\max|g_N - f|$ in size. So for a fixed $t > 0$ the solutions for $g_N$ and for $f$ differ by at most $\max|g_N - f| \cdot \sum_ne^{-4\pi^2n^2t}$, and this tends to $0$. So the bound passes to the limit.

This is a pattern that occurs again and again. *Prove a bound that is good for all functions at once. Prove the claim for easy functions. Then approximate.*

:::atom ana.fourier.heat | Heat on a ring
Let $f$ be real and continuous with period $1$. For $t > 0$ let $u(x, t) = \sum_n\hat f(n)e^{-4\pi^2n^2t}e^{2\pi inx}$, and let $u(x, 0) = f(x)$.

(a) For $t > 0$ the function $u$ has continuous partial derivatives of all orders, and $\frac{\partial u}{\partial t} = \frac{\partial^2u}{\partial x^2}$.

(b) The function $u$ is continuous for all $x$ and all $t \ge 0$, and $\max|u(\cdot, t)| \le \max|f|$ for all $t$.

(c) Let $v$ be a real continuous function for all $x$ and all $t \ge 0$ that has period $1$ in $x$, satisfies the equation in (a) for $t > 0$ and has $v(x, 0) = f(x)$. Then $v = u$.
:::

:::pause
Why is there only one solution?
+++
The difference $v - u$ satisfies the heat equation and is $0$ at $t = 0$. So its largest value is at most $0$, and its least value at least $0$.
:::

::drills principle

## From the edge into a disc

Let us change the rate. Give the wave $e_n$ the factor $r^{|n|}$ with $0 \le r < 1$. What does this describe?

Think of $x$ as the angle and of $r$ as the distance from the centre. The point is $z = re^{2\pi ix}$. For $n \ge 0$ we have $r^ne^{2\pi inx} = z^n$, and for $n < 0$ it is $\bar z^{|n|}$. So if a function $f$ is given on the unit circle, then

$$u(z) = \sum_{n \ge 0}\hat f(n)z^n + \sum_{n \ge 1}\hat f(-n)\bar z^n$$

spreads its values into the disc. The first part is [holomorphic](/read/dev.ana.complex.cauchy-formula.four-points). The second is the mirror image of such a function. In each of the two, the second derivatives in the direction of the real and of the imaginary axis add up to $0$. For the temperature of a round plate this means that nothing changes any more: *the edge is held at the temperatures $f$, and the inside has come to rest.*

:::pause
What is the temperature in the centre?
+++
At $z = 0$ only $\hat f(0)$ is left. It is the average of the temperatures at the edge.
:::

And at the other points? Put in the definition of the shares, as we did for the partial sums. Again the result is an average with a weight,

$$\begin{aligned}u(re^{2\pi ix}) &= \int_0^1P_r(x - t)f(t)\,dt,\\P_r(t) &= \sum_nr^{|n|}e_n(t) .\end{aligned}$$

:::write weight proof | The weight of a point
1. Show that $P_r(t) = \dfrac{1 - r^2}{|1 - re^{2\pi it}|^2}$.
2. Show that this is a true average: the weight is positive and has the total $1$.
3. What happens to the weight if $r$ tends to $1$? What does this say about $u$ near the edge, if $f$ is continuous?
+++ hint
Let $q = re^{2\pi it}$. There are two geometric series, one in $q$ and one in $\bar q$.
+++
1. With $q = re^{2\pi it}$ the sum is $\frac1{1 - q} + \frac{\bar q}{1 - \bar q}$. Over the common denominator the numerator is $1 - \bar q + \bar q - q\bar q = 1 - |q|^2 = 1 - r^2$.
2. The numerator and the denominator are positive for $r < 1$. In the integral of $\sum r^{|n|}e_n$ over a round only the term with $n = 0$ is left, and this is $1$.
3. [The weight crowds at $t = 0$][^poisson]: for $t$ away from the whole numbers the denominator does not tend to $0$, and the numerator does. So, if $f$ is continuous, $u(re^{2\pi ix})$ tends to $f(x)$, as for the averages of the partial sums, for $r \to 1$, uniformly in $x$.
:::

[^poisson]: ![poisson]
  The weight $P_r$ for $r = 0.3$, $r = 0.6$ and $r = 0.8$ (red). The nearer a point is to the edge, the more it looks only at the piece of the edge beside it.

:::atom ana.fourier.disc | Harmonic functions in the disc
Let $f$ be continuous with period $1$, seen as a function on the unit circle. For $0 \le r < 1$ let $u(re^{2\pi ix}) = \sum_nr^{|n|}\hat f(n)e^{2\pi inx}$, and let $u(e^{2\pi ix}) = f(x)$.

(a) For $0 \le r < 1$ we have

$$u(re^{2\pi ix}) = \int_0^1\frac{1 - r^2}{|1 - re^{2\pi i(x - t)}|^2}f(t)\,dt .$$

(b) Inside the disc $u$ is *harmonic*: it has continuous partial derivatives of all orders, and $\frac{\partial^2u}{\partial a^2} + \frac{\partial^2u}{\partial b^2} = 0$ at the point $a + ib$.

(c) The function $u$ is continuous on the closed disc.
:::

So for the edge there was no trouble like that at $t = 0$, because the weight can be seen to be positive. The ring has such a weight, too. But its formula does not show that it is positive, and so we needed the principle of the highest temperature.

::drills plate

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear equation that treats all places alike treats each wave by itself. So solve it for one wave, and add up.
- Under the heat equation the wave with $n$ crests fades like $e^{-4\pi^2n^2t}$. So a ring is smooth at once, and a very small error in a fast wave can make the computed past very wrong.
- The limit $t \to 0$ needs another tool: the highest temperature never rises.
- Prove a bound for all functions, the claim for easy ones, and then approximate.
- From the values on a circle one gets a harmonic function inside, as an average with a positive weight.
:::

## Problems

:::write hottest proof | Where is it hottest in the end?
Let $f$ be real and continuous with period $1$, and $\hat f(1) \ne 0$. Let $u$ be the temperature on the ring that begins with $f$. For large $t$ the ring is nearly at the average temperature everywhere. Still there is a hottest place. Where is it, after a very long time?
+++ hint
Take away the average and multiply by $e^{4\pi^2t}$, so that the slowest wave keeps its height.
+++
Let $\hat f(1) = \rho e^{i\varphi}$ with $\rho > 0$. The waves with $n = 1$ and $n = -1$ together are $2\rho e^{-4\pi^2t}\cos(2\pi x + \varphi)$. So

$$\begin{aligned}&e^{4\pi^2t}\bigl(u(x, t) - \hat f(0)\bigr)\\&\qquad = 2\rho\cos(2\pi x + \varphi) + \text{rest} .\end{aligned}$$

The rest has only waves with $|n| \ge 2$, and it is at most $2\max|f|\sum_{n \ge 2}e^{-4\pi^2(n^2 - 1)t}$. This tends to $0$, uniformly in $x$. The left side has its largest value at the same places as $u(\cdot, t)$. There the cosine must come closer and closer to $1$. So the hottest places tend to the point with $2\pi x + \varphi = 0$, that is $x = -\frac\varphi{2\pi}$, up to full rounds. Only the slowest wave decides.
:::

:::write walk proof | A walk that forgets its start
$N \ge 3$ places stand in a ring, with the numbers $0, 1, \dots, N - 1$. A walker starts at $0$. At each step they stay, go one place to the left or go one place to the right, each with the probability $\frac13$. Let $p_t(j)$ be the probability of being at $j$ after $t$ steps.

1. How does $p_{t + 1}$ come from $p_t$? What does a step do to the wave $w_k(j) = e^{2\pi ikj/N}$?
2. Write $p_0$ as a sum of the waves $w_0, \dots, w_{N - 1}$, and find a formula for $p_t$.
3. Show that $p_t(j) \to \frac1N$ for all $j$.
4. Now the walker never stays, and goes left or right with the probability $\frac12$ each. For which $N$ do the probabilities still tend to $\frac1N$?
+++ hint
For part 2 add up all the waves at the place $j$. For part 4 let $N$ be even, and look at the wave $w_{N/2}$.
+++
1. $p_{t + 1}(j) = \frac13\bigl(p_t(j) + p_t(j - 1) + p_t(j + 1)\bigr)$. The step multiplies $w_k$ by $\lambda_k = \frac13(1 + e^{-2\pi ik/N} + e^{2\pi ik/N}) = \frac13\bigl(1 + 2\cos\frac{2\pi k}N\bigr)$.
2. The sum $\sum_kw_k(j)$ is $N$ for $j = 0$ and $0$ for the other $j$, as a sum of the powers of $e^{2\pi ij/N}$. So $p_0 = \frac1N\sum_kw_k$, and

  $$p_t = \frac1N\sum_{k = 0}^{N - 1}\lambda_k^tw_k .$$
3. $\lambda_0 = 1$. For the other $k$ the cosine is less than $1$ and at least $-1$, so $-\frac13 \le \lambda_k < 1$. Their powers tend to $0$, and $\frac1Nw_0 = \frac1N$ is left. Each wave is forgotten at its own rate, and for $N \ge 5$ the slowest is $k = 1$, together with $k = N - 1$. For $N = 3$ the factors $\lambda_1$ and $\lambda_2$ are $0$, and a single step is enough.
4. Now $\lambda_k = \cos\frac{2\pi k}N$. If $N$ is odd, $|\lambda_k| < 1$ for all $k \ne 0$, and the limit is again $\frac1N$. If $N$ is even, then $\lambda_{N/2} = -1$. This wave is $1$ at the even and $-1$ at the odd places. It never fades: after an even number of steps the walker is at an even place.
:::
