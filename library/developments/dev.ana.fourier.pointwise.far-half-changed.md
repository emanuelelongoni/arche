---
id: dev.ana.fourier.pointwise.far-half-changed
title: What does the partial sum see?
status: draft
commission: the reading "what-partial-sum-see" of the inquiry "fourier-converge" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.pointwise.far-half-changed/checks/
mathematics: dev.ana.fourier.pointwise.far-half-changed/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

The function $\cos2\pi x$ is made of two waves, $e_1$ and $e_{-1}$, each with the share $\frac12$. Now [cut off the lower half][^cut]: where the cosine is negative, put $0$. Call the new function $f$.

[^cut]: ![cut]
  Above, the function $f$ (with two corners) and its partial sum $S_1f$ (red). Below, $S_4f$. Where $f$ is not $0$, it is still the cosine (dashed: how the cosine goes on).

Near $x = 0$ nothing has happened. But a [share][^share] is an integral over the whole circle. Now all even frequencies have a share, and infinitely many waves are needed. Add them up at $x = 0$. The partial sums $S_1f(0)$, $S_2f(0)$, $S_4f(0)$ and $S_6f(0)$ are

$$0.818, \quad 1.031, \quad 0.988, \quad 1.006 .$$

They come back to $1$, the value of the cosine.

[^share]: The share of $e_n(x) = e^{2\pi inx}$ in $f$ is $\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx$, and $S_Nf = \sum_{|n| \le N}\hat f(n)e_n$. All functions here have the period $1$. [How much of each wave is in a function?](/read/dev.ana.fourier.bessel.the-constant-stays)

This is no luck. Take any continuous function and change it on the far half of the circle, as wildly as you like, only keep it continuous. Every single share may change. And yet at $0$ the difference between the old sums and the new ones tends to $0$.

:::write guess line
How can the sum at $0$ know which values are near and which are far, if each share treats all points of the circle alike? Write down a guess.
:::

## Divide by a wave

Look at the difference of the old function and the new one. Call it $f$ again. It is $0$ near the point $0$, and we want to show that $S_Nf(0) \to 0$. Since $e_n(0) = 1$, the partial sum at $0$ is simply the sum of the shares from $-N$ to $N$.

There is one fact about shares that we know for every continuous function: [they tend to $0$](/read/dev.ana.fourier.bessel.the-constant-stays). But a sum of more and more small numbers need not be small. If only the sum had two terms!

A sum collapses if its terms are differences of neighbours, $b_{n - 1} - b_n$: only the two ends are left. Multiplying by the wave $e_1$ moves the shares by one place. So let us try to write $f$ as a difference,

$$f = e_1g - g, \qquad\text{that is,}\quad g = \frac f{e_1 - 1} .$$

:::pause
Suppose that $g$ is continuous. Express $\hat f(n)$ by the shares of $g$. What is $S_Nf(0)$? What follows?
+++
The share of $e_n$ in $e_1g$ is $\int g\,e_1e_{-n} = \hat g(n - 1)$. So $\hat f(n) = \hat g(n - 1) - \hat g(n)$, and in the sum almost everything cancels:

$$\begin{aligned}S_Nf(0) &= \sum_{n = -N}^N\bigl(\hat g(n - 1) - \hat g(n)\bigr)\\&= \hat g(-N - 1) - \hat g(N) .\end{aligned}$$

Two shares are left, and they tend to $0$.
:::

And is $g$ continuous? The denominator $e_1 - 1$ is $0$ only at the integers $0, \pm1, \pm2, \dots$ There the quotient has no meaning, and we put $g = 0$. As $f$ is $0$ in a whole neighbourhood of these points, so is $g$. So $g$ is continuous everywhere.

What we did at $0$ can be done at each point $x$. One only has to [shift the function][^shift].

[^shift]: The function $f(x + \cdot)$ has the shares $e_n(x)\hat f(n)$. So its partial sum at $0$ is $S_Nf(x)$.

:::atom ana.waves.localisation | Only the neighbourhood counts
Let $f$ and $g$ be continuous with period $1$, and let $f(y) = g(y)$ for all $y$ with $|y - x| < \delta$, where $\delta > 0$. Then $S_Nf(x) - S_Ng(x) \to 0$ for $N \to \infty$.

So if one of the two sequences converges, the other one does, too, and to the same limit.
:::

:::recall guess
In the sum all shares work together. The part of $f$ that is far from $0$ may be divided by $e_1 - 1$, which is not small there. This turns the whole sum into two shares with high frequencies. So what is far away is seen only through a fast wave, and it averages out.
:::

But this is about the end. For each single $N$ the far values do count. In our example the sums at $0$ are never exactly $1$.

::live ana-fourier/far

::drills local

## A slope is enough

The division works for more functions. Let $f$ be continuous on the whole circle, with $f(0) = 0$, and let it have a slope at $0$. Nothing is said about slopes anywhere else.

:::pause
What does $\dfrac{f(t)}{e_1(t) - 1}$ do for $t \to 0$?
+++
Divide both by $t$. Then the numerator tends to $f'(0)$, and the denominator to the slope of $e_1$ at $0$, which is $2\pi i$. So the quotient tends to $\frac{f'(0)}{2\pi i}$. With this value at the integers $g$ is continuous everywhere, since $f$ is. The rest of the argument stays as it was, and $S_Nf(0) \to 0 = f(0)$.
:::

If $f(0)$ is not $0$, subtract the constant $f(0)$. It is its own partial sum. So the sums come back at every point with a slope.

:::atom ana.fourier.pointwise | Where there is a slope, the series comes back
Let $f$ be continuous with period $1$, and let $f$ be differentiable at the point $x$. Then $S_Nf(x) \to f(x)$.
:::

[Before](/read/dev.ana.fourier.smooth.same-waves-moved) we needed a continuous derivative on the whole circle. Now one slope at one point is enough. (What we lose is uniformity. How large $N$ must be depends on the point.)

With this one can find the values of series. One chooses a function and a point. Our function $f$, the cosine without its lower half, has the partial sums

$$\begin{aligned}\frac1\pi &+ \frac12\cos2\pi x\\&+ \frac2\pi\sum_{k \ge 1}\frac{(-1)^{k + 1}}{4k^2 - 1}\cos4\pi kx ,\end{aligned}$$

each cut off at some place.

:::write value short | A series from one point
What does the point $x = 0$ say about $\frac13 - \frac1{15} + \frac1{35} - \frac1{63} + \cdots$?
+++ hint
Near $0$ the function is $\cos2\pi x$. The denominators are $4k^2 - 1$.
+++
At $0$ there is a slope, so the series has the sum $f(0) = 1$. Call the sum in question $s$. Then $1 = \frac1\pi + \frac12 + \frac2\pi s$, so $s = \frac\pi4 - \frac12 \approx 0.285$.
:::

At $x = \frac14$ the function has a corner. There is no slope. Do the sums come back there?

## Fast waves average out

Everything so far rests on one fact, that shares tend to $0$. We know it from the sum of the squares of their sizes. There is a second proof, which shows what happens.

The wave $e_n$ changes its sign if one moves by half a wavelength, $h = \frac1{2n}$. A continuous function hardly changes on this short way. So the integral over one half of the wave [almost cancels][^half] the one over the next.

[^half]: ![half]
  A slowly changing function times a fast wave. Each hill is followed by a valley of almost the same area.

:::pause
Let $n \ne 0$. Substitute $x + h$ for $x$ in the integral for $\hat f(n)$, and compare with the original. Find a bound for $|\hat f(n)|$.
+++
As $e_{-n}(x + h) = -e_{-n}(x)$, we get $\hat f(n) = -\int_0^1f(x + h)e_{-n}(x)\,dx$. (Over one period it does not matter where one begins.) Take the average of the two formulas:

$$\hat f(n) = \int_0^1\frac{f(x) - f(x + h)}2\,e_{-n}(x)\,dx .$$

So $|\hat f(n)|$ is at most half of the greatest change of $f$ on a way of the length $\frac1{2|n|}$.
:::

::proofs two-proofs

This says more than the first proof. It gives a speed: if $f$ changes little on short ways, the shares are small early. And it needs neither a circle nor whole frequencies.

:::atom ana.fourier.riemann-lebesgue | Fast waves average out
Let $a < b$, and let $f \colon [a, b] \to \mathbb C$ be continuous. Then

$$\int_a^bf(x)e^{2\pi itx}\,dx \to 0$$

for real $t$ with $|t| \to \infty$.
:::

[The proof](/atom/ana.fourier.riemann-lebesgue.proof-by-a-shift) is the same shift. At the two ends something is left over, on a way of the length $h$, and this tends to $0$, too.

::drills fast

## Is continuity enough?

One could now hope for more. Let $f$ be continuous and $f(0) = 0$. Then near $0$ the values are small, and far from $0$ nothing counts in the end. So $S_Nf(0)$ should tend to $0$, without any slope.

Look at the weight. [We know][^weight] that $S_Nf(0)$ is an average of the values $f(t)$ with the weight $D_N(t)$.

[^weight]: $S_Nf(x) = \int_{-1/2}^{1/2}f(x - t)D_N(t)\,dt$ with $D_N = e_{-N} + \dots + e_N$. For $N \ge 1$ the weight has negative parts. [Can a function hide from all waves?](/read/dev.ana.fourier.unique.invisible-to-powers)

:::pause
Collapse the sum: what is $(e_1 - 1)D_N$? Find a formula for $D_N(t)$ with two sines.
+++
$(e_1 - 1)D_N = e_{N + 1} - e_{-N}$. Multiply both sides by $e^{-i\pi t}$. This makes them symmetric: $2i\sin(\pi t)\,D_N(t) = 2i\sin((2N + 1)\pi t)$. So for $t$ that is not an integer

$$D_N(t) = \frac{\sin((2N + 1)\pi t)}{\sin\pi t} .$$
:::

Let $|f(t)| \le \varepsilon$ for $|t| \le \delta$. Then the absolute value of this part of the integral is at most $\varepsilon$ times the integral of $|D_N|$ there. Over the whole round [the integral of $|D_N|$ grows beyond all bounds with $N$](/read/dev.ana.fourier.unique.invisible-to-powers). For $\delta \le |t| \le \frac12$ the formula gives $|D_N(t)| \le \frac1{\sin\pi\delta}$, for every $N$. So it is the part with $|t| \le \delta$ that grows beyond all bounds, and we get no bound that holds for all $N$. It helps to compare the values *with $t$*. Write the product in another way,

$$f(t)D_N(t) = \frac{f(t)}{\sin\pi t} \cdot \sin((2N + 1)\pi t) .$$

The first factor does [not depend on $N$][^envelope]. The second is a fast wave. If the first factor has an integral, also of its absolute value, then the fast wave averages it out.

[^envelope]: ![envelope]
  The product $f(t)D_{12}(t)$ for $f(t) = \sqrt{|t|}$ (red). It swings between $\pm\frac{f(t)}{\sin\pi t}$ (light). This border is not bounded near $0$, but the area under it is finite.

As $D_N(t) = D_N(-t)$, only $f(t) + f(-t)$ counts. The result is the condition of Dini.

:::atom ana.fourier-pointwise.dini | It is enough to come back fast enough
Let $f$ be continuous with period $1$, let $x$ be a real number, and let the [integral][^dini]

$$\int_0^{1/2}\frac{|f(x + t) + f(x - t) - 2f(x)|}t\,dt$$

be finite. Then $S_Nf(x) \to f(x)$. This holds in particular if there are numbers $C$, $\alpha > 0$ and $\delta > 0$ with $|f(x + t) - f(x)| \le C|t|^\alpha$ for $|t| \le \delta$.
:::

[^dini]: It may be improper at $0$. The theorem holds for all integrable functions, and with any number $s$ in the place of $f(x)$. Then the sums tend to $s$.

:::write dini proof | Cut out the middle
Prove this for $x = 0$ and $f(0) = 0$. You may use that $\sin\pi t \ge 2t$ for $0 \le t \le \frac12$.
+++ hint
Let $\varphi(t) = f(t) + f(-t)$. Split the integral at a small $\eta$. On which part is $\frac{\varphi(t)}{\sin\pi t}$ continuous?
+++
We have

$$S_Nf(0) = \int_0^{1/2}\frac{\varphi(t)}{\sin\pi t}\sin((2N + 1)\pi t)\,dt .$$

Let $\varepsilon > 0$. The absolute value of the part from $0$ to $\eta$ is at most $\int_0^\eta\frac{|\varphi(t)|}{2t}\,dt$, whatever $N$ is. As the integral in the condition is finite, this is less than $\varepsilon$ for a small $\eta$. Fix this $\eta$. On $[\eta, \frac12]$ the quotient is continuous, and it does not depend on $N$. So the second part tends to $0$, because fast waves average out. For large $N$ the absolute value of the whole is less than $2\varepsilon$.
:::

So the sums come back at a corner: there $|f(x + t) - f(x)| \le C|t|$. They come back for $\sqrt{|t|}$, which rises vertically. For our example this answers the question at $x = \frac14$.

:::pause
At $x = \frac14$ the function $f$ is $0$, and there $\cos4\pi kx = (-1)^k$. Which series do we get?
+++
$0 = \frac1\pi - \frac2\pi\sum\frac1{4k^2 - 1}$. So $\frac13 + \frac1{15} + \frac1{35} + \cdots = \frac12$. One can check it: $\frac1{4k^2 - 1} = \frac12\bigl(\frac1{2k - 1} - \frac1{2k + 1}\bigr)$, so this sum collapses, too.
:::

And if $f$ is only continuous? Let $f(0) = 0$ and $f(t) = \dfrac1{\ln(1/|t|)}$ for the other $t$ near $0$. Then the integral in the condition [is not finite][^log]. This does not mean that the sums do not converge. The condition is sufficient, not necessary. But our proof stops there, and it has a reason to stop: [What can go wrong?](/read/dev.ana.fourier.divergence.half-of-a-small-sum)

[^log]: The function $-\ln\ln\frac1t$ has the slope $\frac1{t\ln(1/t)}$, and it is not bounded for $t \to 0$.

::drills dini

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Dividing by $e_1 - 1$ turns the partial sum into a sum of differences. It collapses to two shares at the ends, and each of them tends to $0$.
- In the limit a partial sum at $x$ depends only on the function near $x$.
- The series of a continuous function comes back at a point with a slope. A corner is no obstacle either.
- A fast wave times a fixed integrable function averages out. Look for the factor that does not depend on $N$.
- That $f(t)$ is small near $0$ says too little, since the integral of $|D_N|$ grows beyond all bounds. It is enough that $\frac{|f(t) + f(-t)|}t$ has a finite integral.
:::

At a corner the function still has one value to come back to. What do the sums do where it has two? [What happens at a jump?](/read/dev.ana.fourier.gibbs.getting-worse)

## Problems

:::write cotangent proof | All poles of the cotangent
Let $a$ be a real number that is not an integer. Let $f(x) = \cos2\pi ax$ for $|x| \le \frac12$, continued with period $1$.

1. Find the shares of $f$.
2. Show that

$$\pi\cot\pi a = \frac1a + \sum_{n = 1}^\infty\frac{2a}{a^2 - n^2} .$$

3. What does one get for $1 + \frac14 + \frac19 + \frac1{16} + \cdots$, if $a$ tends to $0$?
+++ hint
$2\cos\alpha\cos\beta = \cos(\alpha + \beta) + \cos(\alpha - \beta)$. Use the point $x = \frac12$. For the third part you may use $\cot u = \frac1u - \frac u3 + \cdots$ for small $u$.
+++
1. The function is even, so $\hat f(n) = \int_{-1/2}^{1/2}\cos(2\pi ax)\cos(2\pi nx)\,dx$. This is

   $$\begin{aligned}&\frac{\sin\pi(a + n)}{2\pi(a + n)} + \frac{\sin\pi(a - n)}{2\pi(a - n)}\\&\qquad= \frac{(-1)^n\sin\pi a}{2\pi} \cdot \frac{2a}{a^2 - n^2} .\end{aligned}$$

2. As $f(-\frac12) = f(\frac12)$, the function is continuous. At $\frac12$ it has at most a corner, so the sums come back to $\cos\pi a$. Since $e_n(\frac12) = (-1)^n$, all signs disappear:

   $$\cos\pi a = \frac{\sin\pi a}\pi\Bigl(\frac1a + \sum_{n \ge 1}\frac{2a}{a^2 - n^2}\Bigr) .$$

   Divide by $\frac{\sin\pi a}\pi$, which is not $0$.

3. We have $\frac{\pi\cot\pi a - 1/a}{2a} = -\sum\frac1{n^2 - a^2}$. The left side tends to $-\frac{\pi^2}6$. For $|a| \le \frac12$ the terms on the right are at most $\frac4{3n^2}$, so one may go to the limit in each term. The sum is $\frac{\pi^2}6$.
:::

:::write gauss proof | A sum with a hidden direction
Let $N \ge 1$ be a whole number and $G = \sum_{j = 0}^{N - 1}e^{2\pi ij^2/N}$. These are $N$ steps of length $1$, and their directions seem to be without order. For an odd prime $N$ algebra finds [the square of this sum][^legendre], $N$ or $-N$. The square alone does not say which of its two roots $G$ is. Waves do. Take the function

$$f(x) = \sum_{j = 0}^{N - 1}e^{2\pi i(j + x)^2/N} \qquad (0 \le x \le 1)$$

and continue it with period $1$.

1. Show that $f(0) = f(1)$, and that the sum of the shares of $f$ (from $-M$ to $M$, for $M \to \infty$) is $G$.
2. Show that $\hat f(n) = N\,i^{-Nn^2}\displaystyle\int_{-n/2}^{1 - n/2}e^{2\pi iNv^2}\,dv$.
3. Let $C = \int_{-\infty}^\infty e^{2\pi iw^2}\,dw$. (You may use that this integral converges at both ends.) Show that $G = \sqrt N\,(1 + i^{-N})\,C$.
4. Find $C$ without computing an integral, and then $G$.
+++ hint
For the second part put the pieces together to one integral from $0$ to $N$, and complete the square. For the third part look at even and odd $n$ separately. For the last part: what is $G$ for $N = 1$?
+++
1. $f(1) - f(0)$ is the last term of $f(1)$ minus the first of $f(0)$, so $e^{2\pi iN} - 1 = 0$. The continued function is continuous, and at $0$ it has at most a corner. So $S_Mf(0) \to f(0) = G$.
2. As $e_{-n}(x) = e_{-n}(j + x)$, the pieces fit together to $\hat f(n) = \int_0^Ne^{2\pi i(y^2/N - ny)}\,dy$. Put $y = Nu$. Then $\frac{y^2}N - ny = N\bigl(u - \frac n2\bigr)^2 - \frac{Nn^2}4$, and $e^{-2\pi iNn^2/4} = i^{-Nn^2}$. Finally put $v = u - \frac n2$.
3. For even $n = 2m$ the factor $i^{-Nn^2}$ is $1$, and the integrals go from $-m$ to $1 - m$. For odd $n = 2m + 1$ the square $n^2$ leaves the remainder $1$ when divided by $4$, so the factor is $i^{-N}$, and the integrals go from $-m - \frac12$ to $-m + \frac12$. In both cases the intervals fill the line. So

   $$G = N(1 + i^{-N})\int_{-\infty}^\infty e^{2\pi iNv^2}\,dv ,$$

   and with $w = \sqrt N\,v$ the integral is $\frac C{\sqrt N}$.

4. For $N = 1$ we have $G = 1$, so $1 = (1 - i)C$, and $C = \frac{1 + i}2$. Hence

   $$G = \sqrt N \cdot \frac{(1 + i)(1 + i^{-N})}2 .$$

   This is $(1 + i)\sqrt N$, $\sqrt N$, $0$ or $i\sqrt N$, if $N$ leaves the remainder $0$, $1$, $2$ or $3$ when divided by $4$. The integral $C$ was found from a sum with one term.
:::

[^legendre]: [The theorem on the square](/atom/nt.reciprocity.gauss-sum-square) is about the sum of all $\bigl(\frac tN\bigr)\zeta^t$ with $\zeta = e^{2\pi i/N}$. It is the same number: among the squares $j^2$ the remainder $t$ occurs $1 + \bigl(\frac tN\bigr)$ times, and the sum of all $\zeta^t$ is $0$.
