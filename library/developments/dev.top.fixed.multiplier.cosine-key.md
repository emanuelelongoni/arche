---
id: dev.top.fixed.multiplier.cosine-key
title: Which number tells whether a resting point pulls its neighbours in or pushes them away?
status: draft
commission: the reading "one-number" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.multiplier.cosine-key/checks/
mathematics: dev.top.fixed.multiplier.cosine-key/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Set a calculator to radians, type any number and press the cosine key again and again. After some forty presses the first seven digits stand still:
$$0.7390851\dots$$
This number stays put. Its cosine is the number itself.

Now press *cosine* and then *times two*, again and again. Here too there is a number that stays put, near $1.0299$. Start very close to it, with $1.03$, and watch:
$$1.0300,\ 1.0296,\ 1.0303,\ 1.0292,\ 1.0310,\ 1.0279,\ \dots$$
Eleven rounds later the display shows $1.6673$, and then $-0.1927$. The resting place is there, but you will never find it in this way.

:::write guess line
Both calculators have a number that stays put. What is the difference between the two? Which measurement at the resting point would tell you beforehand?
:::

## Look at the error only

Write $f$ for the step and $p$ for the point that stays put, so $f(p) = p$. One calls $p$ a *fixed point* of $f$. How far a number $x$ is from $p$ is the *error* $x - p$. After one step it is $f(x) - p$. By which factor was it multiplied?

:::pause factor
Write down this factor for $x \ne p$. What happens to it as $x$ comes near $p$?
+++
As $p = f(p)$, it is
$$\frac{f(x) - p}{x - p} = \frac{f(x) - f(p)}{x - p} .$$
This is the quotient whose limit is the slope of $f$ at $p$. So near $p$ each step multiplies the error by almost the same number, $f'(p)$.
:::

So near $p$ the error is multiplied by almost $f'(p)$, the slope at $p$. That is the whole secret. For the cosine the slope at $p$ is $-\sin p \approx -0.674$. The errors shrink by about a third at each press, and they change sign, so the display jumps from one side of $p$ to the other. For the doubled cosine the slope at $1.0299$ is $-2\sin(1.0299) \approx -1.714$. Each step makes a small error almost twice as large.

The number $\lambda = f'(p)$ is called the [multiplier][^picture] of the fixed point.

[^picture]: ![cobwebs]
  Go from the curve across to the diagonal: this makes the result the next input. From there go up or down to the curve again. This is one step. One calls such a picture a *cobweb diagram*. Left the cosine, right the doubled cosine, both started near the point where the curve meets the diagonal.

::live top-fixed/cobweb

## What the number promises

Near $p$ the factor is almost $f'(p)$, but not exactly. Can the small differences add up over a thousand steps?

:::write inward proof | It really comes in
Let $f(p) = p$ and $|f'(p)| < s < 1$. Show that there is $r > 0$ such that $|f^n(x) - p| \le s^n\,|x - p|$ for all $x$ with $|x - p| < r$ and all $n$. Here $f^n$ means $n$ steps, not a power. The numbers $x, f(x), f^2(x), \dots$ are the *orbit* of $x$.
+++ hint
First find $r$ for one step. Why may you use the same $r$ for the next step?
+++
The quotient $\frac{f(x) - p}{x - p}$ tends to $f'(p)$ as $x \to p$. As $|f'(p)| < s$, there is $r > 0$ such that the quotient has at most the size $s$ for $0 < |x - p| < r$. So $|f(x) - p| \le s\,|x - p|$ for all these $x$, and also for $x = p$. As $s < 1$, the point $f(x)$ is again closer than $r$ to $p$. So the same estimate can be used for the next step, and so on. After $n$ steps we have the factor $s^n$.
:::

The differences cannot add up. Within $r$ each step makes the error at most $s$ times as large, so the next point is again within $r$, and the same bound holds again.

If $|f'(p)| > 1$, take $s$ between $1$ and $|f'(p)|$. Then near $p$ each step makes the error at least $s$ times as large. This goes on as long as the point is near. So it cannot stay near.

For such behaviour there are words, and [they are worth keeping apart](/read/dev.top.fixed.line-attracts.two-runners).

- The point $p$ is *stable* if for each distance that you prescribe, however small, everything that starts near enough to $p$ stays within this distance for ever.
- It is *attracting* if everything that starts near enough tends to $p$.
- It is *asymptotically stable* if it is both.
- It is *repelling* if there is a distance $r > 0$ such that every other point nearer than $r$ has to be at least $r$ away at some time.

:::atom top.fixed.multiplier | The multiplier decides
Let $f : \mathbb R \to \mathbb R$ have the fixed point $p$ and be differentiable at $p$, and let $\lambda = f'(p)$.

If $|\lambda| < 1$, then $p$ is asymptotically stable. For each $s$ with $|\lambda| < s < 1$ all $x$ near $p$ satisfy $|f^n(x) - p| \le s^n|x - p|$ for every $n$.

If $|\lambda| > 1$, then $p$ is repelling, and it is not stable.

If $|\lambda| < 1$ and an orbit tends to $p$ without ever hitting it, the quotient of two successive errors tends to $\lambda$.
:::

Nothing is asked of $f$ elsewhere, not even that it is continuous. And "repelling" does not mean "gone for ever". The orbit has to leave the neighbourhood once. It may come back later, and it may even land exactly on $p$.

:::recall guess
This was your guess about the difference between the two calculators. Compare:
:::

The number to measure is the slope at the resting point. What counts is whether its size is below or above $1$. For the cosine it is $0.674$, for the doubled cosine $1.714$. That there is a resting point says nothing about whether you will ever get there.

::drills decide

## What does one more digit cost?

If each step multiplies the error by about $\lambda$, then $k$ steps multiply it by about $|\lambda|^k$. One more correct decimal digit means an error ten times smaller.

:::pause digits
About how many presses of the cosine key does one more digit cost? And why did the display need about forty presses for seven digits?
+++
We need $0.674^k = \frac1{10}$, so $k = \frac{\ln 10}{-\ln 0.674} \approx 5.8$. Seven digits cost about $41$ presses. *It is always the same number of steps for each digit*, however many digits you have already. This is called *linear convergence*.
:::

The nearer the multiplier is to $0$, the cheaper the digits. If it *is* $0$, even this price falls: then the number of correct digits grows faster and faster. [Newton's method](/read/dev.ana.deriv.newton.what-was-dropped) is built so that the root which it looks for has the multiplier $0$, if the slope of the function at this root is not $0$. One then calls the fixed point *superattracting*.

## A cycle has one number too

Take the step $f(x) = 3.2\,x(1 - x)$. From $0.3$ the orbit soon jumps, as far as the display can show, between two places, $0.5130$ and $0.7995$: a [cycle](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six) with two points. Why does it attract?

Look at every second step. Each of the two places is a fixed point of $f \circ f$, so each has a multiplier for two steps.

:::pause chain
Compute the slope of $f \circ f$ at $x_0 = 0.5130$ and at $x_1 = 0.7995$, with $f'(x) = 3.2\,(1 - 2x)$. Compare.
+++
By the chain rule the slope of $f \circ f$ at $x_0$ is $f'(f(x_0))\,f'(x_0) = f'(x_1)\,f'(x_0)$. At $x_1$ it is $f'(x_0)\,f'(x_1)$. These are the same two factors! They are $-0.083$ and $-1.917$, and the product is $0.16$.
:::

At one of the two places the step nearly doubles an error, and at the other it almost wipes it out. Only the round as a whole counts.

:::atom top.fixed.cycle-multiplier | The multiplier of a cycle
Let $x_0, \dots, x_{m-1}$ be a cycle of $f$ with $m$ points, and let $f$ be differentiable at each of them. The product
$$\lambda = f'(x_0)\,f'(x_1)\cdots f'(x_{m-1})$$
is, by the chain rule, the derivative of $f^m$ at *every* point of the cycle. If $|\lambda| < 1$, each orbit that starts near $x_i$ comes to run beside the orbit of $x_i$: the distance of the two tends to $0$. If $|\lambda| > 1$, each point of the cycle is repelling for $f^m$.
:::

::drills cycles

## And if it is exactly one?

If the multiplier is $1$ or $-1$, the theorem is silent. Is this a gap in the proof, or can the number really not know?

:::pause three
Take $x - x^3$, $x + x^3$ and $x + x^2$. All three keep $0$ in its place and have the slope $1$ there. Start at $0.1$ and at $-0.1$. What happens?
+++
With $x - x^3 = x(1 - x^2)$ each step brings the point nearer to $0$, from both sides. With $x + x^3 = x(1 + x^2)$ each step pushes it away, on both sides. And $x + x^2$ always moves to the right: from $-0.1$ towards $0$, from $0.1$ away from it.
:::

*Three functions, one slope, three fates.* So this is no gap in the proof. The slope $1$ agrees with all three, and one calls such a fixed point *neutral*. If the linear part changes nothing, the small rest is all there is. The orbits of $x - x^3$ do come in. But they no longer do so at the steady price of a digit: [How slowly does an orbit arrive when the derivative is one?](/read/dev.top.fixed.slow.hundred-times-as-many)

::drills one

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Watch the error. Near a fixed point each step multiplies it by nearly the slope there.
- Smaller than one in size: what is near comes in, and each digit costs the same number of steps. Larger than one: what is near must leave.
- A cycle has one multiplier, the product of the slopes along it.
- At exactly one the slope does not know, and one has to look at the next term.
:::

## Problems

:::write whole proof | With nothing in front of you
Let $f : \mathbb R \to \mathbb R$ be differentiable at $p$ with $f(p) = p$ and $|f'(p)| > 1$. Prove that there is $r > 0$ such that every $x \ne p$ with $|x - p| < r$ satisfies $|f^n(x) - p| \ge r$ for some $n$.
+++ hint
Suppose that the whole orbit stays closer than $r$. What does each step do with the error?
+++
Choose $s$ with $1 < s < |f'(p)|$. As the quotient $\frac{f(x) - p}{x - p}$ tends to $f'(p)$, there is $r > 0$ such that its size is at least $s$ for $0 < |x - p| < r$. So $|f(x) - p| \ge s\,|x - p|$ for these $x$.

Let $0 < |x - p| < r$ and suppose that $|f^n(x) - p| < r$ for all $n$. Then $|f^n(x) - p| \ge s^n\,|x - p|$ for all $n$ by induction. Here no point of the orbit is $p$ itself, since the error only grows. But $s^n\,|x - p|$ grows beyond every bound. This is a contradiction.
:::

:::write doubling proof | Until when does the pair attract?
Let $f(x) = ax(1 - x)$ with $3 < a \le 4$. Then $f$ has exactly one cycle with two points $u$ and $v$, and they satisfy $u + v = \frac{a + 1}a$ and $uv = \frac{a + 1}{a^2}$. Check these two equations, compute the multiplier of the cycle, and find out for which $a$ its size is less than $1$.
+++ hint
Subtract $f(u) = v$ and $f(v) = u$ from each other and divide by $u - v$. Then add them.
+++
From $v = au - au^2$ and $u = av - av^2$ we get by subtracting $v - u = a(u - v)\bigl(1 - (u + v)\bigr)$. As $u \ne v$, this gives $-1 = a\bigl(1 - (u + v)\bigr)$, so $u + v = \frac{a + 1}a$. Adding gives $u + v = a(u + v) - a(u^2 + v^2)$. With $\sigma = u + v$ we have $u^2 + v^2 = \sigma^2 - 2uv$, so $2a\,uv = a\sigma^2 - (a - 1)\sigma = \sigma\bigl((a + 1) - (a - 1)\bigr) = 2\sigma$. So $uv = \frac\sigma a = \frac{a + 1}{a^2}$. For $a > 3$ the quadratic equation with these two numbers has two different real solutions, because $\sigma^2 - 4uv = \frac{(a + 1)(a - 3)}{a^2} > 0$, and they form the cycle.

The multiplier is
$$\begin{aligned} a(1 - 2u)\cdot a(1 - 2v) &= a^2\bigl(1 - 2(u + v) + 4uv\bigr) \\ &= a^2 - 2a(a + 1) + 4(a + 1) \\ &= 4 + 2a - a^2 = 5 - (a - 1)^2 . \end{aligned}$$
At $a = 3$ it is $1$, and it falls as $a$ grows. It is $-1$ for $(a - 1)^2 = 6$. So the pair attracts for $3 < a < 1 + \sqrt6 \approx 3.449$. For $a = 3.2$ we find again $5 - 4.84 = 0.16$.
:::

:::write minus proof | Exactly minus one
Let $f(x) = -x + x^2$. Then $f(0) = 0$ and $f'(0) = -1$. Look at two steps together. Does $0$ attract what is near?
+++ hint
$f(f(x)) = x - x^2 + (x^2 - x)^2$. Collect the powers of $x$.
+++
$f(f(x)) = (x - x^2) + (x^2 - x)^2 = x - x^2 + x^2 - 2x^3 + x^4 = x - 2x^3 + x^4 = x\bigl(1 - x^2(2 - x)\bigr)$. For $0 < |x| < \frac12$ the bracket lies between $0$ and $1$, since $0 < x^2(2 - x) < \frac58$. So every second point keeps its side and comes nearer to $0$. These points are monotone and bounded, and their limit is fixed by $f \circ f$. The only such point with $|x| \le \frac12$ is $0$. So the points at the even times tend to $0$, and those at the odd times tend to $f(0) = 0$. The point $0$ attracts. It is interesting that the terms of the second order have cancelled.
:::

::problem x.top.fixed.cosine-key
