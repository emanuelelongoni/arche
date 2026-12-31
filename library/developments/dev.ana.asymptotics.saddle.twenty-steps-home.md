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

In $377\,379\,369$. For $n$ steps let $q_n$ be the number of ways that end where they began. There is a formula for large $n$:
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
$\bigl|\frac1z + 1 + z\bigr| \le \frac1r + 1 + r$, and at $\theta = 0$ this is reached. For $r = 1$ it is $3$, so the integrand goes up to $3^{20}$. For $r = 2$ it is $3.5$, and $3.5^{20}$ is about $22$ times as large as $3^{20}$. But the average is the same number! A high top alone does not prove that much cancels, as it could be narrow. So [compare the average with the average of the size][^cancel]. For $r = 2$ the average of the size is about $24.6$ times $q_{20}$. Only four per cent are left, and all the rest cancels.
:::

[^cancel]: Let $\bigl(\frac1z + 1 + z\bigr)^{10} = \sum_ka_kz^k$. The size of the twentieth power is the square of the size of this sum. Its average over the circle with the radius $r$ is $\sum_ka_k^2r^{2k}$, as the mixed terms have the average $0$. For $r = 1$ this is $q_{20}$ itself, since $a_{-k} = a_k$. For $r = 2$ it is about $24.605\,q_{20}$.

A formula that is true can be useless. For $r = 2$ one subtracts huge numbers to get a small one. For $r = 1$ nothing cancels at all, as the twentieth power of a real number is not negative, and the top at $\theta = 0$ gives the answer.

::live ana-large/pass

:::recall guess
This was your guess about where the circle comes from. Compare:
:::

Nobody walks in a circle here. *We* draw it, because the average over a circle picks out a single coefficient. The average brings the factor $\frac1{2\pi}$ with it, and we shall see a bell bring $\sqrt\pi$. Together they leave the $\frac1{\sqrt\pi}$ of the formula.

## There are no tops, only passes

What is special about $r = 1$? Think of $\bigl|\frac1z + 1 + z\bigr|$ as the height of a landscape over the plane. Walk along the positive real axis: the height is $\frac1r + 1 + r$. It is smallest at $r = 1$. Now walk along the circle: there the height is largest at the same point.

So the point $z = 1$ is the highest on one way and the lowest on another. It is [a pass][^pass]. (At $0$ itself, where our function is not defined, the height goes to infinity. The circle has to go round this peak.)

[^pass]: ![pass]
  Lines of equal height of the landscape near the point $1$. Up to the left and to the right, down above and below. The circle goes over the pass from below to above.

:::pause notop
Could we have found a real summit, higher than everything around it, and led the path over it?
+++
No. If a function is holomorphic and not constant on a connected open set, [its absolute value has no summits there][^max]. As near as one likes to each point there are higher ones. But where the derivative is $0$ and the value is not, two directions at right angles behave in opposite ways, if the second derivative is not $0$. These are the passes. One also calls them *saddles*.
:::

[^max]: [Where can such a function be largest?](/read/dev.ana.complex.open-mapping.pins-on-a-table)

This is the plan of the *saddle point method*.

1. Write what you want as an integral of $g\,e^{\lambda f}$ along a path in the complex plane, with holomorphic $f$ and $g$. The size of $e^{\lambda f}$ is $e^{\lambda\operatorname{Re}f}$, so the height is $\operatorname{Re}f$, the real part.
2. Find the saddles, the points with $f' = 0$ and $f'' \ne 0$.
3. Move the path so that it goes over a saddle and is lower everywhere else. A path with ends keeps its ends, and a closed one stays closed. As long as one crosses no hole, no point where the function is not holomorphic, [the integral does not notice][^move]. This is Cauchy's theorem.
4. If $g$ is not $0$ at the saddle and the path goes straight down on both sides, almost nothing cancels near the saddle. Calculate as for a real highest point.

[^move]: For a disc this is proved in [What does a function leave behind on a round trip?](/read/dev.ana.complex.goursat.round-trip) From there one gets the rest in small steps. Move the path continuously inside the open set where the function is holomorphic. The whole movement is a map from a square into this set. Cut the square into cells so small that each one lands in a disc inside the set. Join the images of neighbouring corners by segments. In each disc there is a primitive, so the integral round each cell is $0$, and a piece of the old or new path may be replaced by its segment. Add up all cells. The inner segments cancel. The two sides of the square belong to the ends of the path. They give $0$ if the ends stay fixed, and they cancel each other if the path stays closed.

For our steps, near $z = 1$, we have $f(z) = \ln\bigl(\frac1z + 1 + z\bigr)$ and $\lambda = n$, and from $d\theta = \frac{dz}{iz}$ we get $g(z) = \frac1{2\pi iz}$. One speaks of the *saddle point method*, or of the method of *steepest descent*.

:::write local proof | Over the pass
Let $f'(z_0) = 0$ and $f''(z_0) \ne 0$. Let $\gamma : [-1, 1] \to U$ be a piecewise continuously differentiable path in the open set where $f$ and $g$ are holomorphic. Let $\gamma$ be continuously differentiable near $0$, with $\gamma(0) = z_0$ and $\gamma'(0) = w$. So it comes to the pass from one side and leaves it on the other. Put $A = -f''(z_0)w^2$, and assume that $A$ has a positive real part. What is $f(\gamma(t)) - f(z_0)$ near $t = 0$? What does the enlargement $t = \frac u{\sqrt\lambda}$ show, and what does the pass contribute?
+++ hint
$\gamma(t) - z_0$ is about $wt$. And $\int e^{-Au^2/2}\,du = \sqrt{\frac{2\pi}A}$ holds for complex $A$ with a positive real part too.
+++
By Taylor's formula $f(\gamma(t)) - f(z_0) = \frac12f''(z_0)w^2t^2 + o(t^2) = -\frac A2t^2 + o(t^2)$. As $\operatorname{Re}A > 0$, there is $\delta > 0$ such that the real part is at most $-\frac{\operatorname{Re}A}4t^2$ for $|t| \le \delta$. The factor $g(\gamma(t))\,\gamma'(t)$ tends to $g(z_0)w$. And with $t = \frac u{\sqrt\lambda}$ the function $e^{\lambda(f(\gamma(t)) - f(z_0))}$ tends to $e^{-Au^2/2}$, and its size is at most $e^{-\operatorname{Re}(A)u^2/4}$. By dominated convergence the pass contributes
$$\frac1{\sqrt\lambda}\,e^{\lambda f(z_0)}\,g(z_0)\,w\int_{-\infty}^\infty e^{-Au^2/2}\,du = g(z_0)\,e^{\lambda f(z_0)}\,w\sqrt{\frac{2\pi}{\lambda A}} ,$$
up to a factor that tends to $1$, if $g(z_0) \ne 0$. For the rest of the path one needs one more condition: $\operatorname{Re}f(\gamma(t)) < \operatorname{Re}f(z_0)$ for all $t \ne 0$. Then on the closed part with $|t| \ge \delta$ the difference has a smallest value $\eta > 0$, and this part, multiplied by $\sqrt\lambda\,e^{-\lambda f(z_0)}$, has at most the size $C\sqrt\lambda\,e^{-\lambda\eta}$ with $C = \int_\gamma|g|\,|dz|$. This tends to $0$, as in Laplace's method.
:::

:::atom ana.asymptotics.saddle | The saddle point method
Let $f, g$ be holomorphic on an open set $U$, and $\gamma : [-1, 1] \to U$ a piecewise continuously differentiable path with $z_0 = \gamma(0)$. Suppose that $f'(z_0) = 0$ and $f''(z_0) \ne 0$, that $\operatorname{Re}f(\gamma(t)) < \operatorname{Re}f(z_0)$ for all $t \ne 0$, and that $\gamma$ is continuously differentiable near $0$ and $w = \gamma'(0)$ satisfies $\operatorname{Re}\bigl(f''(z_0)w^2\bigr) < 0$. Then for $\lambda \to \infty$
$$\sqrt\lambda\,e^{-\lambda f(z_0)}\int_\gamma g\,e^{\lambda f}\,dz \to g(z_0)\,w\,\sqrt{\frac{2\pi}{-f''(z_0)w^2}} ,$$
where the root with positive real part is meant.
:::

The square of the right side is $-\frac{2\pi g(z_0)^2}{f''(z_0)}$, whatever $w$ is. So another $w$ can change at most the sign. If $g(z_0) \ne 0$, the sign says from which side one comes over the pass. If $g(z_0) = 0$, the limit is $0$. One need not take the steepest way down. Any direction with $\operatorname{Re}\bigl(f''(z_0)w^2\bigr) < 0$ will do. If it is not the steepest, a part cancels near the saddle, and the complex root takes care of it. How much is left? Let $A = -f''(z_0)w^2$, and compare the size of the integral with the integral of the size. If $g(z_0) \ne 0$, the quotient tends to $\sqrt{\frac{2\pi}{|A|}}$ divided by $\sqrt{\frac{2\pi}{\operatorname{Re}A}}$, and this is $\sqrt{\frac{\operatorname{Re}A}{|A|}}$. It is $1$ for the steepest way, and near $0$ if one hardly goes down at all. If $g(z_0) = 0$, the theorem says nothing about this quotient.

::drills saddle

## The way home, counted

:::write home proof | Twenty steps, or n
Use the circle $r = 1$ to show that $q_n \sim \frac{\sqrt3}{2\sqrt{\pi n}}\,3^n$.
+++ hint
On this circle $\frac1z + 1 + z = 1 + 2\cos\theta$, a real number. Where is its size at most $2$?
+++
$q_n = \frac1{2\pi}\int_{-\pi}^\pi(1 + 2\cos\theta)^n\,d\theta$. For $|\theta| \ge \frac\pi3$ we have $-1 \le 1 + 2\cos\theta \le 2$, so this part is at most $2^n$ in size, and divided by $\frac{3^n}{\sqrt n}$ it tends to $0$.

On $\bigl[-\frac\pi3, \frac\pi3\bigr]$ we have a real integral with the exponent $h(\theta) = \ln(1 + 2\cos\theta)$. Its highest point is $0$, with $h(0) = \ln3$ and $h''(0) = -\frac23$. Laplace's method gives $3^n\sqrt{\frac{2\pi \cdot 3}{2n}} = 3^n\sqrt{\frac{3\pi}n}$. Divided by $2\pi$ this is $\frac{\sqrt3}{2\sqrt{\pi n}}\,3^n$.

The theorem gives the same for the piece of the circle near $1$: there $z_0 = 1$, $w = i$, $f''(1) = \frac23$ and $g(1) = \frac1{2\pi i}$, so $g(1)\,w\sqrt{\frac{2\pi}{-f''(1)w^2}} = \frac1{2\pi}\sqrt{3\pi}$. On this circle the integrand is real, the logarithm was needed only on the middle piece, where $1 + 2\cos\theta > 0$, and Laplace's method was enough. The theorem also works when the values near the pass are complex, as [in the shadow of a rainbow](/read/dev.ana.asymptotics.airy.inside-the-rainbow).
:::

Here the symmetry between left and right led us to the right circle at once. If the steps have different weights, the pass can lie elsewhere. Suppose that there are $c_0$ ways to step to the left, $c_1$ ways to stay, $c_2$ ways to step to the right, $c_3$ ways to go two steps to the right, and so on. One step is now $\frac{c_0}z + c_1 + c_2z + c_3z^2 + \cdots$. Multiply each of the $n$ factors by $z$, so that no $\frac1z$ is left. Then the coefficient of $z^0$ becomes the one of $z^n$ in $\varphi(z)^n$, with $\varphi(z) = c_0 + c_1z + c_2z^2 + \cdots$

:::atom ana.asymptotics.large-powers | Coefficients of large powers
Let $\varphi(z) = \sum_{k = 0}^dc_kz^k$ with $c_k \ge 0$, $c_0 > 0$, and $c_k > 0$ for some $k \ge 2$. Let $1$ be the greatest common divisor of the $k$ with $c_k > 0$. There is exactly one $r > 0$ with $r\varphi'(r) = \varphi(r)$. With $\sigma^2 = \frac{r^2\varphi''(r)}{\varphi(r)}$ the coefficient $q_n$ of $z^n$ in $\varphi(z)^n$ satisfies
$$q_n \sim \frac1{\sqrt{2\pi\sigma^2n}}\Bigl(\frac{\varphi(r)}r\Bigr)^n .$$
:::

The equation $r\varphi'(r) = \varphi(r)$ says that $\frac{\varphi(r)}r$ has the slope $0$. It finds the lowest point of the road along the positive real axis, and this is the pass. It is $1$ exactly if $\sum_k(k - 1)c_k = 0$, that is if the steps to the left and to the right balance. The proof follows the calculation above with $r$ in place of $1$, but the integrand can now be complex on the circle. What one needs is that $\frac{\varphi(re^{i\theta})\,e^{-i\theta}}{\varphi(r)} = 1 - \frac{\sigma^2\theta^2}2 + O(\theta^3)$ near $\theta = 0$. The condition on the divisor is needed: for $1 + z^2$ there is no way home at all if $n$ is odd. For the rest we refer to the proof of the theorem.

::drills power

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A path may be moved without changing the integral, as long as it keeps its ends, or stays closed, and crosses no hole. Try to move it so that less has to cancel. A path on which the least cancels need not exist.
- The absolute value of a holomorphic function that is not constant on a connected open set has no summits. So lead the path over a point $z_0$ with $f'(z_0) = 0$ and $f''(z_0) \ne 0$, in a direction $w$ with $\operatorname{Re}\bigl(f''(z_0)w^2\bigr) < 0$, and lower everywhere else.
- Under these conditions the enlarged exponential factor tends to a bell $e^{-Au^2/2}$, perhaps with a complex $A$. If $g(z_0) = 0$, the leading part is $0$.
- A coefficient is an integral over a circle. Look for the radius where the largest value on the circle is smallest, if there is one. For the coefficient of $z^n$ in $\varphi(z)^n$ this is the solution of $r\varphi'(r) = \varphi(r)$.
:::

## Problems

:::write factorial proof | One over a factorial
Let $n \ge 1$. The number $\frac1{n!}$ is the coefficient of $z^n$ in $e^z$. Write it as an integral over the circle with the radius $r$. Which radius is best? Find Stirling's formula once more. (You may use that $1 - \cos\theta \ge \frac{2\theta^2}{\pi^2}$ for $|\theta| \le \pi$.)
+++ hint
$\frac1{n!} = \frac1{2\pi}\int_{-\pi}^\pi\frac{e^z}{z^n}\,d\theta$. For which $r$ is $\frac{e^r}{r^n}$ smallest?
+++
The largest size on the circle is $\frac{e^r}{r^n}$, and it is smallest for $r = n$. With $z = ne^{i\theta}$
$$\frac1{n!} = \frac{e^n}{n^n}\cdot\frac1{2\pi}\int_{-\pi}^\pi e^{n(e^{i\theta} - 1 - i\theta)}\,d\theta .$$
The exponent is $n\bigl(-\frac{\theta^2}2 + O(\theta^3)\bigr)$, and its real part is $-n(1 - \cos\theta) \le -\frac{2n\theta^2}{\pi^2}$. Put $\theta = \frac u{\sqrt n}$, and let the integrand be $0$ for $|u| > \pi\sqrt n$. Then for each $u$ it tends to $e^{-u^2/2}$, and its size is at most $e^{-2u^2/\pi^2}$. So the integral, multiplied by $\sqrt n$, tends to $\sqrt{2\pi}$, and $\frac1{n!} \sim \frac{e^n}{n^n\sqrt{2\pi n}}$.
:::

:::write uneven proof | One way left, four ways right
There is one way to step to the left, one to stay, and four ways to step to the right. How many ways of $n$ steps end at the start, about?
+++ hint
$\varphi(z) = 1 + z + 4z^2$. Solve $r\varphi'(r) = \varphi(r)$.
+++
$r + 8r^2 = 1 + r + 4r^2$ gives $r = \frac12$. Then $\varphi(r) = \frac52$ and $\frac{\varphi(r)}r = 5$. And $\sigma^2 = \frac14 \cdot 8 \cdot \frac25 = \frac45$. So the number is about $\frac{5^n}{\sqrt{1.6\,\pi n}}$. There are $6^n$ ways in all, and so the share of the ways home is about $\bigl(\frac56\bigr)^n\frac1{\sqrt{1.6\,\pi n}}$. Its $n$th root tends to $\frac56$. From the largest value on the circle $r = 1$ one would only learn that it is at most $1$.
:::

:::write bound proof | A bound for nothing
Let $\varphi$ be a polynomial with coefficients $c_k \ge 0$. Show *without any integral* that the coefficient of $z^m$ in $\varphi(z)^n$ is at most $\frac{\varphi(r)^n}{r^m}$ for every $r > 0$. How much does this lose for $m = n$ and the best $r$, if $\varphi$ satisfies the conditions of the last theorem and $n$ is large?
+++ hint
$\varphi(r)^n$ is a sum of terms that are not negative.
+++
If $a_j \ge 0$ are the coefficients of $\varphi^n$, then $\varphi(r)^n = \sum_ja_jr^j \ge a_mr^m$. Under the conditions of the theorem the best $r$ for $m = n$ gives $\bigl(\frac{\varphi(r)}r\bigr)^n$. This bound divided by the true value $q_n$ is about $\sqrt{2\pi\sigma^2n}$ for large $n$. (Without the condition on the divisor it can lose everything: for $1 + z^2$ and odd $n$ the true value is $0$.) So the simple bound finds the right base of the power, and the saddle point method adds the root.
:::

What if the path has to go over two passes of the same height? Then two contributions meet, and they can cancel or strengthen each other. This can be seen in the rainbow: [What stands between light and dark?](/read/dev.ana.asymptotics.airy.inside-the-rainbow)
