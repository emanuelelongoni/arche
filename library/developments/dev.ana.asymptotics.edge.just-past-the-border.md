---
id: dev.ana.asymptotics.edge.just-past-the-border
title: What if the highest point stands at the edge?
status: draft
commission: the reading "top-at-the-edge" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.edge.just-past-the-border/checks/
mathematics: dev.ana.asymptotics.edge.just-past-the-border/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take a quantity that follows the bell curve: the chance for a value between $a$ and $b$ is proportional to the area under $e^{-t^2/2}$ between $a$ and $b$. Large values are rare. But suppose that somebody tells you that the value *is* greater than $5$. How much greater than $5$ will it be, on average?

:::write guess line
Give a number, and a reason. And if the border is $10$ instead of $5$?
:::

[To three places][^means] the answers are $0.187$ for the border $5$, and $0.098$ for the border $10$. Whoever is beyond the border has, on average, hardly crossed it. Both numbers are a little less than one over the border. Why?

[^means]: Let $x$ be the border and $I_j = \int_0^\infty h^je^{-xh - h^2/2}\,dh$. The average excess is $r_1$, where $r_j = \frac{I_j}{I_{j - 1}}$. Integration by parts gives $jI_{j - 1} = xI_j + I_{j + 1}$, that is, $r_j = \frac j{x + r_{j + 1}}$. Begin with $0 < r_6 < \frac6x$ and go back to $r_1$. For $x = 5$ one finds $0.1865 < r_1 < 0.1866$, and for $x = 10$ in the same way $0.0980 < r_1 < 0.0982$.

## Only one side

We need the area to the right of a large number $x$,
$$Q(x) = \int_x^\infty e^{-t^2/2}\,dt .$$
The highest point of the integrand is at the edge, $t = x$. [Inside an interval][^inside] a highest point has the slope $0$, if there is a slope at all. If the second derivative $\varphi''$ is below $0$ there, the neighbourhood that counts has a width of the size $\frac1{\sqrt\lambda}$. But here the exponent $-\frac{t^2}2$ has the slope $-x$ at the edge. It falls at once, and steeply.

[^inside]: There one enlarges by the root of the large number and sees a bell. [Which place wins?](/read/dev.ana.asymptotics.laplace.copy-of-a-copy)

:::pause scale
How far must one go to the right of $x$ until the integrand has fallen to about $\frac1e$ of its value? Which substitution brings the picture to rest?
+++
With $t = x + h$ the exponent is $-\frac{x^2}2 - xh - \frac{h^2}2$. For $h = \frac1x$ the middle term is $-1$, and the last one is only $-\frac1{2x^2}$. So put $t = x + \frac sx$:
$$Q(x) = \frac{e^{-x^2/2}}x\int_0^\infty e^{-s}\,e^{-s^2/(2x^2)}\,ds .$$
:::

[Under the glass there is no bell][^glass], but $e^{-s}$. The second factor lies between $0$ and $1$ and tends to $1$ for every $s$. So the integral tends to $\int_0^\infty e^{-s}\,ds = 1$, and
$$Q(x) \sim \frac{e^{-x^2/2}}x .$$

[^glass]: ![edges]
  Three highest points under the glass: in the middle, at an edge with a slope, at an edge without one. In the first and the last case $\varphi'' < 0$. A bell, an exponential function, half a bell.

::live ana-large/edge

:::write excess proof | How far beyond the border?
Among the values greater than $x$ the average is $\frac{\int_x^\infty te^{-t^2/2}\,dt}{Q(x)}$. Compute the numerator, and show that the average minus $x$, multiplied by $x$, tends to $1$. You may use that $Q(x) = e^{-x^2/2}\bigl(\frac1x - \frac1{x^3} + r\bigr)$ with $0 \le r \le \frac3{x^5}$. We shall find this soon.
+++ hint
The numerator has an antiderivative. Then compute $\frac1{\frac1x - \frac1{x^3} + r} - x$.
+++
The function $te^{-t^2/2}$ has the antiderivative $-e^{-t^2/2}$. So the numerator is $e^{-x^2/2}$, and the average is $\frac1{\frac1x - \frac1{x^3} + r} = \frac x{1 - \frac1{x^2} + xr}$. Minus $x$ this is
$$x\cdot\frac{\frac1{x^2} - xr}{1 - \frac1{x^2} + xr} .$$
Multiplied by $x$ it is $\frac{1 - x^3r}{1 - \frac1{x^2} + xr}$. As $x^3r \le \frac3{x^2}$ and $xr \le \frac3{x^4}$, this tends to $1$.
:::

:::recall guess
This was your guess for the borders $5$ and $10$. Compare:
:::

The excess is about $\frac1x$, that is $0.2$ and $0.1$. The true numbers are a little smaller.

## Slope or no slope

What the edge does depends first on the slope there.

:::atom ana.asymptotics.edge | The highest point at the edge
Let $\varphi, g : [a, b] \to \mathbb R$ be continuous, with $\varphi(t) < \varphi(a)$ for all $t > a$.

If $\varphi$ is continuously differentiable near $a$ and $\varphi'(a) < 0$, then for $\lambda \to \infty$
$$\lambda\,e^{-\lambda\varphi(a)}\int_a^b g\,e^{\lambda\varphi}\,dt \to \frac{g(a)}{|\varphi'(a)|} .$$
If $\varphi$ is twice continuously differentiable near $a$, with $\varphi'(a) = 0$ and $\varphi''(a) < 0$, then
$$\sqrt\lambda\,e^{-\lambda\varphi(a)}\int_a^b g\,e^{\lambda\varphi}\,dt \to \frac{g(a)}2\sqrt{\frac{2\pi}{|\varphi''(a)|}} .$$
:::

One might have guessed "half of the middle" for every edge. This is right where the exponent begins level and $\varphi''(a) < 0$. With a slope the result is much smaller. Divide by the height $e^{\lambda\varphi(a)}$, and let $g(a) \ne 0$. Then the size is $\frac1\lambda$ and not $\frac1{\sqrt\lambda}$. (If $g(a) = 0$, the theorem says only that the limits are $0$.)

:::write slope proof | The edge with a slope
Prove the first part. Let $\kappa = |\varphi'(a)|$.
+++ hint
Far from $a$ everything is as before. Near $a$ put $t = a + \frac u\lambda$ and use the mean value theorem.
+++
As in the middle, the part with $t \ge a + \delta$ has at most the size $(b - a)\max|g|\,e^{\lambda(\varphi(a) - \eta)}$ with some $\eta > 0$. Multiplied by $\lambda e^{-\lambda\varphi(a)}$ it tends to $0$.

Choose $\delta$ such that $\varphi' \le -\frac\kappa2$ on $[a, a + \delta]$. With $t = a + \frac u\lambda$ the other part, multiplied by $\lambda e^{-\lambda\varphi(a)}$, is
$$\int_0^{\delta\lambda}g\Bigl(a + \frac u\lambda\Bigr)\,e^{\varphi'(\xi)u}\,du$$
with $\xi$ between $a$ and $a + \frac u\lambda$, by the mean value theorem. For fixed $u$ the integrand tends to $g(a)\,e^{-\kappa u}$, and its size is at most $\max|g|\cdot e^{-\kappa u/2}$. So by dominated convergence the integral tends to $g(a)\int_0^\infty e^{-\kappa u}\,du = \frac{g(a)}\kappa$.
:::

::drills slope

## All the other terms

For the tail of the bell curve we want more than the first term. After the substitution $t = x + h$ it is
$$Q(x) = e^{-x^2/2}\int_0^\infty e^{-h^2/2}\,e^{-xh}\,dh .$$
So $e^{x^2/2}Q(x)$ is an integral of the form $\int_0^\infty f(t)\,e^{-\lambda t}\,dt$, with $f(t) = e^{-t^2/2}$ and $\lambda = x$. Such an integral is called the *Laplace transform* of $f$. Only small $t$ count, and for small $t$ we know $f$ well:
$$f(t) = 1 - \frac{t^2}2 + \frac{t^4}8 - \cdots$$

:::pause terms
The integral of $t^k e^{-\lambda t}$ from $0$ to $\infty$ is $\frac{k!}{\lambda^{k + 1}}$. Integrate the series of $f$ term by term. What do you get for $Q(x)$?
+++
$$\begin{aligned}
Q(x) &\approx e^{-x^2/2}\Bigl(\frac1x - \frac12\cdot\frac2{x^3} + \frac18\cdot\frac{24}{x^5} - \cdots\Bigr) \\
&= e^{-x^2/2}\Bigl(\frac1x - \frac1{x^3} + \frac3{x^5} - \cdots\Bigr) .
\end{aligned}$$
:::

This is what we wanted. But may one do this? Usually the expansion of $f$ is good only near $0$, and we have integrated its terms to infinity. The answer is a theorem, and its proof is a small surprise. We need a word first.

One writes $F(\lambda) \sim \sum_{k \ge 0}c_k\lambda^{-\alpha_k}$, with exponents $\alpha_0 < \alpha_1 < \cdots$, if for every $N$ the difference between $F(\lambda)$ and the first $N$ terms is in size at most a constant times $\lambda^{-\alpha_N}$, for all large $\lambda$. So the error is never larger in size than the first power left out, up to a constant factor. This is called an [asymptotic expansion][^expansion]. Nobody says that the series converges.

[^expansion]: The word has a page of its own: [asymptotic expansions](/atom/ana.asymptotics.expansion).

:::atom ana.asymptotics.watson | Watson's lemma
Let $f : (0, \infty) \to \mathbb C$ be measurable, integrable on $(0, 1)$, and at most $Ke^{\beta t}$ in size for $t \ge 1$. Let $-1 < \alpha_0 < \alpha_1 < \cdots$, and suppose that for every $N$
$$f(t) = \sum_{k < N}c_kt^{\alpha_k} + O(t^{\alpha_N}) \qquad (t \to 0) .$$
Then for $\lambda \to \infty$
$$\int_0^\infty f(t)\,e^{-\lambda t}\,dt \sim \sum_{k \ge 0}c_k\,\frac{\Gamma(\alpha_k + 1)}{\lambda^{\alpha_k + 1}} .$$
:::

Here $O(t^{\alpha_N})$ stands for something that is at most a constant times $t^{\alpha_N}$ in size, for small $t$. And $\Gamma(s) = \int_0^\infty t^{s - 1}e^{-t}\,dt$, so $\Gamma(k + 1) = k!$ for whole numbers $k$. The exponents need not be whole numbers.

:::write watson proof | Why one may integrate to infinity
Fix $N$, and let $r(t)$ be $f(t)$ minus the first $N$ terms. So there are $\delta \le 1$ and $M$ with $|r(t)| \le Mt^{\alpha_N}$ for $0 < t \le \delta$. Bound $\int_0^\delta|r|e^{-\lambda t}\,dt$ and $\int_\delta^\infty|r|e^{-\lambda t}\,dt$. Why do they prove the theorem?
+++ hint
For the first integral you may make the interval larger. For the second, compare with $e^{-\lambda\delta}$, a number that is smaller than every power of $\lambda$.
+++
*Near $0$.* The integral is at most $\int_0^\infty Mt^{\alpha_N}e^{-\lambda t}\,dt = M\,\Gamma(\alpha_N + 1)\,\lambda^{-\alpha_N - 1}$. This is the size we want.

*Far away.* For $t \ge 1$ both $f$ and the powers are at most a constant times an exponential function, so $|r(t)| \le K_1e^{\beta_1t}$ with some $\beta_1 > 0$. So for $\lambda > \beta_1$ the second integral is at most
$$e^{-\lambda\delta}\int_\delta^1|r|\,dt + \frac{K_1e^{\beta_1 - \lambda}}{\lambda - \beta_1} ,$$
that is, at most a constant times $e^{-\lambda\delta}$ for large $\lambda$. This is smaller than every power of $\frac1\lambda$.

*Together.* The first $N$ terms, integrated from $0$ to $\infty$, give exactly the first $N$ terms of the claim. The rest $r$ gives at most a constant times $\lambda^{-\alpha_N - 1}$. This is what the sign $\sim$ means.
:::

The surprise is this: beyond $\delta$ the sum of the terms $c_kt^{\alpha_k}$ need not be near to $f$ at all. But if it is wrong, it is wrong in a place where little counts. For each fixed number of terms the mistake beyond $\delta$ is exponentially small in the integral, and one gains integrals that one can calculate.

::drills watson

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At an edge with a slope the width is $\frac1\lambda$, and one sees $e^{-\kappa u}$ under the glass. At a level edge with $\varphi'' < 0$ one sees half a bell.
- For the bell curve $e^{-t^2/2}$ the values beyond a high border $x$ lie, on average, just past it: the average excess is about $\frac1x$. Single values can lie much farther out.
- For $\int_0^\infty f(t)e^{-\lambda t}\,dt$ the behaviour of $f$ at $0$ gives all terms: $t^\alpha$ becomes $\frac{\Gamma(\alpha + 1)}{\lambda^{\alpha + 1}}$.
- One may integrate wrong terms where the mistake is exponentially small.
:::

## Problems

:::write middle proof | The middle, from the edge
Let $g$ be infinitely often differentiable and bounded. Put $t = s^2$ to show
$$\int_{-\infty}^\infty g(s)\,e^{-\lambda s^2}\,ds = \int_0^\infty\frac{g(\sqrt t) + g(-\sqrt t)}{2\sqrt t}\,e^{-\lambda t}\,dt ,$$
and find the first two terms of the expansion. You need $\Gamma(\frac12) = \sqrt\pi$ and $\Gamma(\frac32) = \frac{\sqrt\pi}2$.
+++ hint
Which powers of $\sqrt t$ are left in $g(\sqrt t) + g(-\sqrt t)$?
+++
Cut the integral at $0$, and put $s = \sqrt t$ in the right half and $s = -\sqrt t$ in the left half. In both $|ds| = \frac{dt}{2\sqrt t}$. By Taylor's formula $g(s) + g(-s) = 2g(0) + g''(0)s^2 + O(s^4)$, since the odd powers cancel, and so on with higher even powers. So
$$\frac{g(\sqrt t) + g(-\sqrt t)}{2\sqrt t} = g(0)\,t^{-1/2} + \frac{g''(0)}2\,t^{1/2} + O(t^{3/2}) .$$
Watson's lemma, with the exponents $-\frac12, \frac12, \frac32, \dots$, gives
$$\sqrt{\frac\pi\lambda}\,\Bigl(g(0) + \frac{g''(0)}{4\lambda} + \cdots\Bigr) .$$
So the corrections go in steps of $\frac1\lambda$. The first one contains only $g''(0)$ and not the slope of $g$, because the weight $e^{-\lambda s^2}$ is the same on both sides and the odd part of $g$ gives $0$. If the exponent is not symmetric, the slope of $g$ can appear. Take $-s^2 + s^3$ on $[-\frac12, \frac12]$, and let $J$ be what the term $g'(0)s$ of $g$ gives there. Put $s = \frac u{\sqrt\lambda}$ and subtract the odd function $ue^{-u^2}$, whose integral is $0$:
$$\lambda^{3/2}J = g'(0)\int_{|u| \le \sqrt\lambda/2}u\,e^{-u^2}\,\sqrt\lambda\,\bigl(e^{u^3/\sqrt\lambda} - 1\bigr)\,du .$$
Here $\frac{|u|^3}{\sqrt\lambda} \le \frac{u^2}2$. So by the mean value theorem the function under the integral has at most the size $u^4e^{-u^2/2}$, and for fixed $u$ it tends to $u^4e^{-u^2}$. By dominated convergence $\lambda^{3/2}J$ tends to $g'(0)\int_{-\infty}^\infty u^4e^{-u^2}\,du = \frac{3\sqrt\pi}4\,g'(0)$. So the slope can count as much as the first correction, which is of the order $\lambda^{-3/2}$ too.
:::

:::write layers proof | Where the light stays
In a block of glass light is swallowed: at the depth $t$ the brightness is $e^{-\lambda t}$. A dye is spread in the glass, with the density $g(t)$, a function with derivatives of every order on $[0, 1]$. The colour that one sees is $\int_0^1g(t)e^{-\lambda t}\,dt$. Find its first two terms for large $\lambda$. What does one learn about the dye by using several strongly absorbed colours?
+++ hint
Continue $g$ by $0$ beyond $1$. Does Watson's lemma mind?
+++
Beyond $1$ Watson's lemma asks only that the function is measurable and has a bound, so we may put $g(t) = 0$ there. With $g(t) = g(0) + g'(0)t + O(t^2)$ the colour is
$$\frac{g(0)}\lambda + \frac{g'(0)}{\lambda^2} + O\Bigl(\frac1{\lambda^3}\Bigr) .$$
Call the colour $C(\lambda)$. Then $g(0)$ is the limit of $\lambda\,C(\lambda)$ for $\lambda \to \infty$, the density at the surface. And $g'(0)$ is the limit of $\lambda\bigl(\lambda\,C(\lambda) - g(0)\bigr)$, which says how the density begins to change below it. Several strongly absorbed colours give approximations of these limits, not the exact numbers. What lies deeper than a fixed depth gives only a contribution that is exponentially small.
:::

::problem x.ana.asymptotics.normal-tail

The expansion of $e^{x^2/2}\,Q(x)$ is $\frac1x - \frac1{x^3} + \frac{3}{x^5} - \frac{15}{x^7} + \cdots$. From the term with $\frac1{x^{2k + 1}}$ to the next one the size changes by the factor $\frac{2k + 1}{x^2}$, which grows beyond all bounds with $k$. So the series converges for no $x > 0$ at all. Is it worth anything then? [Can a series that converges nowhere calculate a number?](/read/dev.ana.asymptotics.watson.stop-in-time)
