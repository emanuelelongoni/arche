---
id: dev.ana.ends.chain.lost-nail
title: What do solutions do near a point where the equation breaks down?
status: draft
commission: the reading "what-near-singular-point" of the inquiry "two-ends" in docs/proposals/levels
checks: dev.ana.ends.chain.lost-nail/checks/
mathematics: dev.ana.ends.chain.lost-nail/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Hold a thin chain, a necklace for instance, at its upper end and let it hang. Move your hand a little to and fro. In one rhythm the whole chain swings, much like a pendulum. In a rhythm more than twice as fast there is a still point in the lower part, and the free end whips about.

Take a small weight on a thread beside it. How long must the thread be, so that the weight swings just as fast as the chain?

For the first tone the thread has $0.692$ of the length of the chain. For the second tone it has $0.131$, for the third $0.053$. Put the threads of *all* tones one after the other, and together they are exactly as long as the chain.

A string that is held at both ends has its tones because both ends ask for something. But the lower end of the chain is held by nobody.

:::write guess line
What decides the tones at the lower end?
:::

## A pull that dies away

Let the chain have the length $\ell$, and let $\ell x$ be the height above the lower end, so $0 \le x \le 1$. At each place the chain pulls with the weight of what hangs below, so the pull is proportional to $x$. If it swings a little, as $u(x)\cos\omega t$, the [equation of a rope](/read/dev.ana.ends.tones.half-turns) becomes

$$-(xu')' = \lambda u , \qquad \lambda = \frac{\ell\omega^2}g , \qquad u(1) = 0 .$$

A weight on a thread of the length $L$ swings with $\omega^2 = \frac gL$. So a tone $\lambda$ of the chain belongs to the thread with $\frac\ell\lambda$, that is, to $\frac1\lambda$ of the length of the chain.

Until now the pull $p$ was positive everywhere. Here $p(x) = x$, and at the lower end it is $0$. Written out, the equation is $xu'' + u' + \lambda u = 0$. If one wants to know $u''$ from $u$ and $u'$, one has to divide by $x$. At $x = 0$ the equation breaks down.

## One series

:::pause
Try a power series, $u = a_0 + a_1x + a_2x^2 + \cdots$ What does the equation say about the coefficients? How many of them can you choose?
+++
The coefficient of $x^n$ in $(xu')'$ is $(n + 1)^2a_{n + 1}$. So $(n + 1)^2a_{n + 1} = -\lambda a_n$. One can choose $a_0$, and it determines all others:
$$a_n = a_0\,\frac{(-\lambda)^n}{(n!)^2} .$$
:::

So with

$$B(z) = \sum_{n \ge 0}\frac{(-z)^n}{(n!)^2} = 1 - z + \frac{z^2}4 - \frac{z^3}{36} + \cdots$$

the function $B(\lambda x)$ is a solution. The series converges for every number $z$. Daniel Bernoulli found it for the hanging chain, in a paper written in 1732 or 1733 and printed in 1738. Later it was named after Bessel.

::drills powers

## Where is the other one?

Something is missing. An equation of the second order should have two free constants, and [the solutions should form a plane](/atom/ana.ends.one-end). The power series gives only one constant. Where are the other solutions?

:::pause
Two solutions $u, y$ of the same equation exchange a constant, $x\,(yu' - y'u) = k$. Take $y = B(\lambda x)$, and find $\left(\frac uy\right)'$ near $0$. What does $u$ do for $x \to 0$?
+++
$$\left(\frac uy\right)' = \frac{yu' - y'u}{y^2} = \frac k{x\,y^2} .$$
Near $0$ we have $y \approx 1$. So $\left(\frac uy\right)'$ is nearly $\frac kx$, and $\frac uy$ is nearly $k\ln x$, up to a bounded function. If $k = 0$, $u$ is a multiple of $y$. If $k \ne 0$, $|u(x)|$ grows without a bound for $x \to 0$.
:::

There it is: the other solution contains a *logarithm*, and no power series can show it.

This is the answer to the question about the lower end. There are two free constants, but all solutions except the multiples of $B(\lambda x)$ fly off to infinity at the lower end. A chain does not do this. *That $u$ stays bounded is the second condition.*

## The nail that loses its hold

One can also see how the condition gets lost. Put some extra pull $\varepsilon$ on the rope, by a small weight at the lower end, and nail this end at the place $1$ to the side. The upper end stays at $0$. The rope is at rest, so $\left((x + \varepsilon)u'\right)' = 0$, and

$$u(x) = 1 - \frac{\ln(1 + x/\varepsilon)}{\ln(1 + 1/\varepsilon)} .$$

:::pause
How far does the rope follow the nail at the height $x = 0.01$, if $\varepsilon = 10^{-6}$? What happens at any fixed height $x > 0$ for $\varepsilon \to 0$?
+++
$\ln(1 + 10^4) \approx 9.21$ and $\ln(1 + 10^6) \approx 13.82$. So $u \approx 1 - 0.667 = 0.333$. One hundredth above the nail only a third of the shift is left.

For fixed $x$ both logarithms grow like $\ln\frac1\varepsilon$, and their quotient tends to $1$. So $u(x) \to 0$.
:::

[The smaller the pull][^nail], the less the rope cares about the nail. In the limit one may put the nail where one wants, and nothing follows. So at such an end one cannot prescribe a place at all.

[^nail]: ![nail]
  The lower end is on the left and is moved by $1$. The curves belong to $\varepsilon = 10^{-1}, 10^{-3}, 10^{-6}, 10^{-12}$.

## The tones of the chain

Now the tones are easy. The shape has to be a multiple of $B(\lambda x)$, and the hand holds the upper end: $B(\lambda) = 0$. The zeros of $B$ are

$$\mu_1 = 1.4458 , \quad \mu_2 = 7.6178 , \quad \mu_3 = 18.7218 , \quad \ldots$$

and the threads are $\frac1{1.4458} = 0.692$, $\frac1{7.6178} = 0.131$, $\frac1{18.7218} = 0.053$. The rhythms are as $\sqrt{\mu_1} : \sqrt{\mu_2} : \sqrt{\mu_3} = 1 : 2.295 : 3.598$.

::live ana-ends/chain

:::pause
All shapes are [one function][^shape], stretched: $u_n(x) = B(\mu_nx)$. Where are the still points of the third tone?
+++
$B(\mu_3x) = 0$ for $\mu_3x = \mu_1$, $\mu_2$ or $\mu_3$. So $x = \frac{\mu_1}{\mu_3} = 0.077$ and $x = \frac{\mu_2}{\mu_3} = 0.407$, and the hand at $x = 1$. In general the $n$-th tone has the $n - 1$ still points $\frac{\mu_k}{\mu_n}$ with $k < n$.
:::

[^shape]: ![shape]
  The function $B$ up to its fourth zero. Cut it at a zero and turn it upright: this is a tone of the chain.

So the still points are counted $0, 1, 2, \ldots$ as before. And as before the shapes form a basis, by [the same argument](/read/dev.ana.ends.basis.tones-nobody-heard): the inverse of the equation is an integral operator, compact and its own adjoint.

:::pause
Let us find it. For a load $h$ solve $-(xu')' = h$ with $u(1) = 0$ and $u$ bounded. If the load is one push at $s$, what is the shape? What is the sum of all $\frac1{\mu_n}$?
+++
Without a load $u = \alpha + \beta\ln x$. Below the push $u$ is bounded, so it is constant there. Above the push it is $0$ at $x = 1$, so it is $\beta\ln x$. At $s$ the quantity $xu'$ falls by $1$, from $0$ to $\beta = -1$. So
$$G(x, s) = -\ln\max(x, s) .$$
The [sum of the reciprocals](/atom/ana.ends.trace) should be the integral along the diagonal,
$$\sum_n\frac1{\mu_n} = \int_0^1-\ln x\,dx = 1 .$$
:::

This is why the threads together are as long as the chain. (The theorem on the sum was proved for a pull that is positive everywhere, and $G(x, x)$ has no bound here. So the chain needs [a proof of its own](/atom/ana.ends.chain.proof). It is true.)

:::atom ana.ends.chain | The hanging chain
The solutions of $-(xu')' = \lambda u$ on $(0, 1]$ that are bounded near $0$ are the multiples of $B(\lambda x)$, and for every other solution $|u(x)| \to \infty$ for $x \to 0$. There is a bounded solution $u \ne 0$ with $u(1) = 0$ exactly if $B(\lambda) = 0$. The zeros of $B$ form a sequence $0 < \mu_1 < \mu_2 < \cdots$ with $\mu_n \to \infty$. The function $B(\mu_nx)$ has exactly $n - 1$ zeros in $(0, 1)$. Suitable multiples of these functions form an orthonormal basis, and $\sum_n\frac1{\mu_n} = 1$.
:::

You can test the first number with a necklace and a thread. We have not done it. The chain should be thin, the swing small, and the hand almost still.

::drills chain

## Mild breakdowns

The chain is an example of a large family. Multiply its equation by $x$: $x^2u'' + xu' + \lambda xu = 0$. In general let

$$x^2u'' + x\,b(x)\,u' + c(x)\,u = 0$$

with two power series $b$ and $c$. The factors $x^2$ and $x$ stand at the right places: each term has the same dimension if one measures $x$ in another unit. So near $0$ one expects a *power* of $x$, and not necessarily a whole one.

:::pause
Insert $u = x^r(1 + a_1x + a_2x^2 + \cdots)$, and look only at the lowest power of $x$. Which $r$ are possible? What do you get for the chain?
+++
The lowest power is $x^r$, with the coefficient $r(r - 1) + b(0)\,r + c(0)$. This must be $0$, a quadratic equation for $r$. For the chain $b = 1$ and $c(0) = 0$, so $r^2 = 0$. The only power is $x^0$, twice. This is why there is one series only.
:::

:::atom ana.ends.power-series | A power times a power series
Let $b$ and $c$ be power series that converge for $|x| < R$, and let $r_1, r_2$ be the roots of $r(r - 1) + b(0)r + c(0) = 0$, with $\operatorname{Re}r_1 \ge \operatorname{Re}r_2$. On $(0, R)$ there is a solution $u_1 = x^{r_1}(1 + a_1x + a_2x^2 + \cdots)$. If $r_1 - r_2$ is not an integer, there is a second one of the same form with $r_2$. If it is an integer, there is a second one of the form $u_2 = K\,u_1\ln x + x^{r_2}(d_0 + d_1x + \cdots)$, and $K \ne 0$ if $r_1 = r_2$. All these series converge for $|x| < R$.
:::

Why do they converge? In the recursion for $a_n$ one divides by a number that grows like $n^2$, while $b$ and $c$ add up at most $n$ earlier coefficients with factors up to about $n$. Take any $\varrho < R$. The coefficients of $b$ and $c$ are at most $M\varrho^{-n}$ with some $M$, and one finds $|a_n| \le Cn^B\varrho^{-n}$, with numbers $B$ and $C$ that depend on $\varrho$. So the series converges for $|x| < \varrho$, and this for each $\varrho < R$.

The logarithm *can* be missing. The equation $x^2u'' + 2xu' + x^2u = 0$ has $r = 0$ and $r = -1$, and the two solutions $\frac{\sin x}x$ and $\frac{\cos x}x$.

## A violent breakdown

What if the equation breaks down more strongly? Take

$$x^2u'' + (3x - 1)\,u' + u = 0 .$$

Here the factor of $u'$ would need an $x$, and has only a $-1$.

:::pause
Insert $u = \sum a_nx^n$ with $a_0 = 1$. Find the coefficients. Where does the series converge?
+++
The coefficient of $x^n$ is $n(n - 1)a_n + 3na_n - (n + 1)a_{n + 1} + a_n = (n + 1)^2a_n - (n + 1)a_{n + 1}$. So $a_{n + 1} = (n + 1)a_n$ and $a_n = n!$. The series
$$1 + x + 2x^2 + 6x^3 + 24x^4 + \cdots$$
satisfies the equation in each coefficient. But for no $x \ne 0$ do its terms tend to $0$. It converges *nowhere*, except at $0$.
:::

So a recursion that never stops is not yet a solution. The convergence has to be proved each time, and it is the size of the divisor that proves it: $n^2$ above, only $n$ here. Euler studied this series, and he was not willing to throw it away. For small $x$ its first terms come very close to a solution.

::drills breakdown

:::recall guess
This was your guess about the lower end.
:::

:::write whole-proof proof | The chain, with nothing in front of you
Let $\lambda > 0$. Show that the solutions of $-(xu')' = \lambda u$ on $(0, 1]$ that are bounded near $0$ are exactly the multiples of $B(\lambda x)$, with $B(z) = \sum\frac{(-z)^n}{(n!)^2}$. Conclude for which $\lambda > 0$ there is a bounded solution $u \ne 0$ with $u(1) = 0$. Show that for the $n$-th such $\lambda$ it has exactly $n - 1$ zeros in $(0, 1)$. (You may use that the positive zeros of $B$ form a sequence $\mu_1 < \mu_2 < \cdots$)
+++ hint
For another solution $u$ look at $x\,(yu' - y'u)$ with $y = B(\lambda x)$, and then at $\frac uy$.
+++
The series converges for all $z$ and may be differentiated term by term. For $y = \sum a_nx^n$ with $a_n = \frac{(-\lambda)^n}{(n!)^2}$ the coefficient of $x^n$ in $(xy')'$ is $(n + 1)^2a_{n + 1} = -\lambda a_n$. So $y$ is a solution. It is continuous at $0$, so it is bounded.

Let $u$ be any solution. Then $\left(x(yu' - y'u)\right)' = y(xu')' - u(xy')' = -\lambda yu + \lambda uy = 0$. So $x(yu' - y'u) = k$ is constant. As $y(0) = 1$, there is $\delta > 0$ with $\frac12 \le y \le 2$ on $(0, \delta]$. There $\left(\frac uy\right)' = \frac k{xy^2}$. If $k = 0$, $\frac uy$ is constant near $0$, and as a solution is determined by its value and its slope at one point of $(0, 1]$, $u$ is a multiple of $y$ everywhere. If $k \ne 0$, then for $0 < x < \delta$
$$\left|\frac{u(\delta)}{y(\delta)} - \frac{u(x)}{y(x)}\right| = |k|\int_x^\delta\frac{dt}{t\,y(t)^2} \ge \frac{|k|}4\ln\frac\delta x \to \infty .$$
As $y$ is bounded from below by $\frac12$ there, $u$ is not bounded.

So a bounded solution $u \ne 0$ is $\alpha B(\lambda x)$ with $\alpha \ne 0$, and $u(1) = 0$ means $B(\lambda) = 0$. So $\lambda$ is one of the $\mu_n$. For $\lambda = \mu_n$ and $0 < x < 1$ we have $u(x) = 0$ exactly if $\mu_nx$ is a positive zero of $B$ less than $\mu_n$. These are $\mu_1, \ldots, \mu_{n - 1}$. So there are $n - 1$ zeros, $\frac{\mu_1}{\mu_n}, \ldots, \frac{\mu_{n - 1}}{\mu_n}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Where the pull dies away like the height, as at the lower end of a chain, one cannot hold the end. The condition is lost, and that the solution stays bounded takes its place.
- One solution comes from a recursion. The other one comes from the constant $x(yu' - y'u)$, and it has a logarithm.
- All tones of the chain are one function $B$, cut at its zeros. The threads of all tones are together as long as the chain.
- At a mild breakdown, $x^2u'' + xb(x)u' + c(x)u = 0$, a solution is a power times a power series, and a quadratic equation gives the power.
- At a violent breakdown the recursion may give a series that converges nowhere.
:::

## Problems

:::write harmonic proof | The other solution of the chain
Find a solution of $(xu')' + u = 0$ on $(0, \infty)$ of the form $u = B(x)\ln x + \sum_{n \ge 1}d_nx^n$. Express $d_n$ with the numbers $H_n = 1 + \frac12 + \cdots + \frac1n$.
+++ hint
Insert $B\ln x$ first. The terms with the logarithm cancel. What remains?
+++
We have $x(B\ln x)' = xB'\ln x + B$, and its derivative is $(xB')'\ln x + 2B'$. As $(xB')' = -B$, the function $B\ln x$ leaves $2B'$. So for $y = \sum_{n \ge 1}d_nx^n$ we need $(xy')' + y = -2B'$. The coefficient of $x^n$ in $B'$ is $(n + 1)\frac{(-1)^{n + 1}}{((n + 1)!)^2}$. So with $d_0 = 0$
$$(n + 1)^2d_{n + 1} + d_n = -2(n + 1)\frac{(-1)^{n + 1}}{((n + 1)!)^2} .$$
Write $d_n = \frac{(-1)^n}{(n!)^2}e_n$ and multiply by $(-1)^{n + 1}(n!)^2$. This gives $e_{n + 1} - e_n = -\frac2{n + 1}$ with $e_0 = 0$. So $e_n = -2H_n$ and
$$d_n = \frac{2(-1)^{n + 1}H_n}{(n!)^2} .$$
As $H_n \le n$, the series converges for all $x$ and may be differentiated term by term. So $u$ is a solution.
:::

:::write no-hold proof | No load, no place
(a) Let $\alpha$ be any number other than $0$. Show that no solution of $(xu')' = 0$ on $(0, 1]$ satisfies $u(1) = 0$ and $u(x) \to \alpha$ for $x \to 0$.

(b) Let $h$ be continuous on $[0, 1]$. Show that there is exactly one $u$ on $(0, 1]$ with $-(xu')' = h$ and $u(1) = 0$ that stays bounded. What is its value at $0$, that is, its limit?
+++ hint
In (b) integrate the equation once, from $0$. Which constant is allowed?
+++
(a) $xu'$ is a constant $k$, so $u = k\ln x$ because of $u(1) = 0$. For $k = 0$ the limit is $0$. For $k \ne 0$ there is no limit. So $\alpha \ne 0$ is not possible.

(b) Let $H(x) = \int_0^xh$. The equation says that $xu' + H$ is a constant $k$. So
$$u(x) = -\int_x^1u' = \int_x^1\frac{H(t) - k}t\,dt .$$
We have $|H(t)| \le Ct$, with $C = \max|h|$, so $\frac{H(t)}t$ is bounded, and $\int_x^1\frac{H(t)}t\,dt$ converges for $x \to 0$. The other part is $k\ln x$. So $u$ is bounded exactly if $k = 0$. This gives exactly one solution, $u(x) = \int_x^1\frac{H(t)}t\,dt$. Its limit at $0$ is
$$\int_0^1\frac1t\int_0^th(s)\,ds\,dt = \int_0^1h(s)\int_s^1\frac{dt}t\,ds = -\int_0^1h(s)\ln s\,ds .$$
The end takes the place that the load tells it.
:::

:::write irrational proof | A number that is no fraction
Show that $B(-1) = \sum_{n \ge 0}\frac1{(n!)^2} = 2.2795\ldots$ is irrational.
+++ hint
Suppose that it is $\frac aq$, and multiply by $(q!)^2$. What is left over from the terms with $n > q$?
+++
Suppose that $B(-1) = \frac aq$ with integers $a, q \ge 1$. Then $(q!)^2B(-1)$ is an integer. For $n \le q$ the numbers $\frac{(q!)^2}{(n!)^2}$ are integers too. So the rest
$$\varrho = \sum_{n > q}\frac{(q!)^2}{(n!)^2}$$
is an integer. But $\varrho > 0$, and for $n = q + k$ we have $\frac{q!}{n!} \le \frac1{(q + 1)^k}$. So
$$\varrho \le \sum_{k \ge 1}\frac1{(q + 1)^{2k}} = \frac1{(q + 1)^2 - 1} \le \frac13 .$$
There is no integer between $0$ and $\frac13$, a contradiction.
:::
