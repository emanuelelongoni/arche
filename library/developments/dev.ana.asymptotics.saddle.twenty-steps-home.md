---
id: dev.ana.asymptotics.saddle.twenty-steps-home
title: Which way leads through the pass?
status: draft
commission: the reading "through-the-pass" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.saddle.twenty-steps-home/checks/
mathematics: dev.ana.asymptotics.saddle.twenty-steps-home/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Twenty times you may take one step to the left, one step to the right, or stay where you are. There are $3^{20}$ ways to do this. In how many of them do you end where you began?

In $377\,379\,369$. And there is a formula for every number $n$ of steps:
$$q_n \approx \frac{\sqrt3}{2\sqrt{\pi n}}\,3^n .$$
For $n = 20$ it gives about $380\,948\,000$, one per cent too much.

:::write guess line
Where could a circle, and with it $\pi$, come into the counting of steps?
:::

## A count becomes a circle

Write $z$ for a step to the right, $\frac1z$ for a step to the left and $1$ for staying. Then the product
$$\Bigl(\frac1z + 1 + z\Bigr)^n$$
contains one term for each way, and the ways that end at the start give $z^0 = 1$. So $q_n$ is the coefficient of $z^0$. [A coefficient is an average over a circle][^coefficient] with the centre $0$: for every radius $r > 0$
$$q_n = \frac1{2\pi}\int_{-\pi}^\pi\Bigl(\frac1z + 1 + z\Bigr)^n d\theta \qquad\text{with } z = re^{i\theta} ,$$
because the average of $z^k$ over the circle is $0$ for every whole number $k \ne 0$.

[^coefficient]: [What does a circle know about its inside?](/read/dev.ana.complex.cauchy-formula.four-points)

A large power stands under the integral. So we would like to say with [Laplace](/read/dev.ana.asymptotics.laplace.copy-of-a-copy) that the highest place wins. But the integrand is complex now. It has a size and a direction, and the parts can cancel.

:::pause radius
The formula is true for every radius $r$. Where on the circle is the integrand largest in size, and how large is it? Compare $r = 1$ and $r = 2$ for $n = 20$ with $q_{20} \approx 0.108 \cdot 3^{20}$.
+++
$\bigl|\frac1z + 1 + z\bigr| \le \frac1r + 1 + r$, and at $\theta = 0$ this is reached. For $r = 1$ it is $3$, so the integrand goes up to $3^{20}$. For $r = 2$ it is $3.5$, and $3.5^{20}$ is $22$ times as large as $3^{20}$. But the average is the same number! So for $r = 2$ nearly everything must cancel.
:::

A formula that is true can be useless. For $r = 2$ one subtracts huge numbers to get a small one. For $r = 1$ little cancels, and the top at $\theta = 0$ gives the answer.

::live ana-large/pass

:::recall guess
This was your guess about where the circle comes from. Compare:
:::

We draw a circle around the origin, because the average over a circle picks out a single coefficient. (The $\pi$ of the formula is in the end the one of the bell curve, but that one is a circle's as well.)

## There are no tops, only passes

What is special about $r = 1$? Think of $\bigl|\frac1z + 1 + z\bigr|$ as the height of a landscape over the plane. Walk along the positive real axis: the height is $\frac1r + 1 + r$. It is smallest at $r = 1$. Now walk along the circle: there the height is largest at the same point.

So the point $z = 1$ is the highest on one way and the lowest on another. It is [a pass][^pass].

[^pass]: ![pass]
  Lines of equal height of the landscape near the point $1$. Up to the left and to the right, down above and below. The circle goes over the pass from below to above.

:::pause notop
Could we have found a real summit, higher than everything around it, and led the path over it?
+++
No. [The absolute value of a holomorphic function has no summits][^max], unless the function is constant. Wherever one stands, some direction leads up. But where the derivative is $0$ and the value is not, two directions at right angles behave in opposite ways, if the second derivative is not $0$. These are the passes. One also calls them *saddles*.
:::

[^max]: [Where can such a function be largest?](/read/dev.ana.complex.open-mapping.pins-on-a-table)

This is the plan of the *saddle point method*.

1. Write what you want as an integral of $g\,e^{\lambda f}$ along a path in the complex plane, with holomorphic $f$ and $g$.
2. Find the saddles, the points with $f' = 0$.
3. Move the path, without changing its ends, so that it goes over a saddle and is lower everywhere else. [The integral does not notice](/read/dev.ana.complex.goursat.round-trip).
4. Near the saddle there is no cancelling. Calculate as for a real highest point.

:::write local proof | Over the pass
Let $f'(z_0) = 0$ and $f''(z_0) \ne 0$. Let the path go through $z_0$ with the velocity $w$ at the time $0$. Put $A = -f''(z_0)w^2$, and assume that $A$ has a positive real part. What is $f(\gamma(t)) - f(z_0)$ near $t = 0$? What does the enlargement $t = \frac u{\sqrt\lambda}$ show, and what does the pass contribute?
+++ hint
$\gamma(t) - z_0$ is about $wt$. And $\int e^{-Au^2/2}\,du = \sqrt{\frac{2\pi}A}$ holds for complex $A$ with a positive real part too.
+++
By Taylor's formula $f(\gamma(t)) - f(z_0) = \frac12f''(z_0)w^2t^2 + o(t^2) = -\frac A2t^2 + o(t^2)$. As $\operatorname{Re}A > 0$, there is $\delta > 0$ such that the real part is at most $-\frac{\operatorname{Re}A}4t^2$ for $|t| \le \delta$. So with $t = \frac u{\sqrt\lambda}$ the function $e^{\lambda(f(\gamma(t)) - f(z_0))}$ tends to $e^{-Au^2/2}$, and its size is at most $e^{-\operatorname{Re}(A)u^2/4}$. By dominated convergence the pass contributes
$$\frac1{\sqrt\lambda}\,e^{\lambda f(z_0)}\,g(z_0)\,w\int_{-\infty}^\infty e^{-Au^2/2}\,du = g(z_0)\,e^{\lambda f(z_0)}\,w\sqrt{\frac{2\pi}{\lambda A}} ,$$
up to a factor that tends to $1$, if $g(z_0) \ne 0$.
:::

:::atom ana.asymptotics.saddle | The saddle point method
Let $f, g$ be holomorphic on an open set $U$, and $\gamma : [-1, 1] \to U$ a piecewise continuously differentiable path with $z_0 = \gamma(0)$. Suppose that $f'(z_0) = 0$ and $f''(z_0) \ne 0$, that $\operatorname{Re}f(\gamma(t)) < \operatorname{Re}f(z_0)$ for all $t \ne 0$, and that $\gamma$ is continuously differentiable near $0$ and $w = \gamma'(0)$ satisfies $\operatorname{Re}\bigl(f''(z_0)w^2\bigr) < 0$. Then for $\lambda \to \infty$
$$\sqrt\lambda\,e^{-\lambda f(z_0)}\int_\gamma g\,e^{\lambda f}\,dz \to g(z_0)\,w\,\sqrt{\frac{2\pi}{-f''(z_0)w^2}} ,$$
where the root with positive real part is meant.
:::

The square of the right side is $-\frac{2\pi g(z_0)^2}{f''(z_0)}$, whatever $w$ is. So one need not take the steepest way down. Any path that goes down on both sides will do.

::drills saddle

## The way home, counted

:::write home proof | Twenty steps, or n
Use the circle $r = 1$ to show that $q_n \sim \frac{\sqrt3}{2\sqrt{\pi n}}\,3^n$.
+++ hint
On this circle $\frac1z + 1 + z = 1 + 2\cos\theta$, a real number. Where is its size at most $2$?
+++
$q_n = \frac1{2\pi}\int_{-\pi}^\pi(1 + 2\cos\theta)^n\,d\theta$. For $|\theta| \ge \frac\pi3$ we have $-1 \le 1 + 2\cos\theta \le 2$, so this part is at most $2^n$ in size, and divided by $\frac{3^n}{\sqrt n}$ it tends to $0$.

On $\bigl[-\frac\pi3, \frac\pi3\bigr]$ we have a real integral with $\varphi(\theta) = \ln(1 + 2\cos\theta)$. Its highest point is $0$, with $\varphi(0) = \ln3$ and $\varphi''(0) = -\frac23$. Laplace's method gives $3^n\sqrt{\frac{2\pi \cdot 3}{2n}} = 3^n\sqrt{\frac{3\pi}n}$. Divided by $2\pi$ this is $\frac{\sqrt3}{2\sqrt{\pi n}}\,3^n$.
:::

Here the symmetry between left and right led us to the right circle at once. If the steps have different weights, the pass lies elsewhere. Suppose that there is one way to step to the left, $c_1$ ways to stay and $c_2$ ways to step to the right, and so on. Then one asks for the coefficient of $z^n$ in $\varphi(z)^n$ with $\varphi(z) = 1 + c_1z + c_2z^2 + \cdots$

:::atom ana.asymptotics.large-powers | Coefficients of large powers
Let $\varphi(z) = \sum_{k = 0}^dc_kz^k$ with $c_k \ge 0$, $c_0 > 0$, and $c_k > 0$ for some $k \ge 2$. Let $1$ be the greatest common divisor of the $k$ with $c_k > 0$. There is exactly one $r > 0$ with $r\varphi'(r) = \varphi(r)$. With $\sigma^2 = \frac{r^2\varphi''(r)}{\varphi(r)}$ the coefficient $q_n$ of $z^n$ in $\varphi(z)^n$ satisfies
$$q_n \sim \frac1{\sqrt{2\pi\sigma^2n}}\Bigl(\frac{\varphi(r)}r\Bigr)^n .$$
:::

The equation $r\varphi'(r) = \varphi(r)$ says that $\frac{\varphi(r)}r$ has the slope $0$. It finds the lowest point of the pass road along the real axis.

::drills power

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A path may be moved without changing the integral. Choose the one on which nothing has to cancel.
- The absolute value of a holomorphic function has no summits, only passes. Lead the path over the lowest pass that it cannot avoid.
- At the pass one sees a bell once more, perhaps with a complex width.
- A coefficient is an integral over a circle. Its best radius is where the largest value on the circle is smallest.
:::

## Problems

:::write factorial proof | One over a factorial
The number $\frac1{n!}$ is the coefficient of $z^n$ in $e^z$. Write it as an integral over the circle with the radius $r$. Which radius is best? Find Stirling's formula once more. (You may use that $1 - \cos\theta \ge \frac{2\theta^2}{\pi^2}$ for $|\theta| \le \pi$.)
+++ hint
$\frac1{n!} = \frac1{2\pi}\int_{-\pi}^\pi\frac{e^z}{z^n}\,d\theta$. For which $r$ is $\frac{e^r}{r^n}$ smallest?
+++
The largest size on the circle is $\frac{e^r}{r^n}$, and it is smallest for $r = n$. With $z = ne^{i\theta}$
$$\frac1{n!} = \frac{e^n}{n^n}\cdot\frac1{2\pi}\int_{-\pi}^\pi e^{n(e^{i\theta} - 1 - i\theta)}\,d\theta .$$
The exponent is $n\bigl(-\frac{\theta^2}2 + O(\theta^3)\bigr)$, and its real part is $-n(1 - \cos\theta) \le -\frac{2n\theta^2}{\pi^2}$. With $\theta = \frac u{\sqrt n}$ the integrand tends to $e^{-u^2/2}$ and is at most $e^{-2u^2/\pi^2}$. So the integral, multiplied by $\sqrt n$, tends to $\sqrt{2\pi}$, and $\frac1{n!} \sim \frac{e^n}{n^n\sqrt{2\pi n}}$.
:::

:::write uneven proof | One way left, four ways right
There is one way to step to the left, one to stay, and four ways to step to the right. How many ways of $n$ steps end at the start, about?
+++ hint
$\varphi(z) = 1 + z + 4z^2$. Solve $r\varphi'(r) = \varphi(r)$.
+++
$r + 8r^2 = 1 + r + 4r^2$ gives $r = \frac12$. Then $\varphi(r) = \frac52$ and $\frac{\varphi(r)}r = 5$. And $\sigma^2 = \frac14 \cdot 8 \cdot \frac25 = \frac45$. So the number is about $\frac{5^n}{\sqrt{1.6\,\pi n}}$. There are $6^n$ ways in all, and so the share of the ways home falls like $\bigl(\frac56\bigr)^n$. On the circle with $r = 1$ one would only learn that it is at most $1$.
:::

:::write bound proof | A bound for nothing
Let $\varphi$ be a polynomial with coefficients $c_k \ge 0$. Show *without any integral* that the coefficient of $z^m$ in $\varphi(z)^n$ is at most $\frac{\varphi(r)^n}{r^m}$ for every $r > 0$. How much does this lose, for $q_n$ and the best $r$?
+++ hint
$\varphi(r)^n$ is a sum of terms that are not negative.
+++
If $a_j \ge 0$ are the coefficients of $\varphi^n$, then $\varphi(r)^n = \sum_ja_jr^j \ge a_mr^m$. For $q_n$ the best $r$ gives $\bigl(\frac{\varphi(r)}r\bigr)^n$. The true value is smaller by the factor $\sqrt{2\pi\sigma^2n}$ only. So the simple bound finds the right base of the power, and the saddle point method adds the root.
:::

What if the path has to go over two passes of the same height? Then two contributions meet, and they can cancel or strengthen each other. This can be seen in the sky: [What stands between light and dark?](/read/dev.ana.asymptotics.airy.inside-the-rainbow)
