---
id: dev.ana.fourier.gibbs.getting-worse
title: What happens at a jump?
status: draft
commission: the reading "what-happens-at-a-jump" of the inquiry "fourier-converge" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.gibbs.getting-worse/checks/
mathematics: dev.ana.fourier.gibbs.getting-worse/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Let us build a saw from waves. One tooth of it is

$$w(x) = \tfrac12 - x \qquad\text{for } 0 < x < 1 ,$$

and $w$ has the period $1$. So it falls slowly from $\frac12$ to $-\frac12$, and then it jumps up. At the jump let $w(0) = 0$. The first $N$ [waves][^shares] give the sum

$$S_Nw(x) = \sum_{k = 1}^N\frac{\sin2\pi kx}{\pi k} .$$

[^shares]: Integration by parts gives the share $\hat w(n) = \frac1{2\pi in}$ for $n \ne 0$, and $\hat w(0) = 0$. The waves with $n = k$ and $n = -k$ together make $\frac{\sin2\pi kx}{\pi k}$.

The saw never goes above $\frac12$. With $5$ waves the [highest value][^saw] of the sum is $0.504$. That is a little too much. We take more waves, to be more exact. With $10$ waves it is $0.543$. With $50$ waves it is $0.580$. It is getting worse!

[^saw]: ![saw]
  The saw (light) to the right of a jump, and its sums with $5$, $10$ and $50$ waves.

:::write guess line
Does the sum tend to the saw or not? What do you expect for the highest value with a million waves?
:::

## At every single point

Take one point $x$ and keep it. [We know](/read/dev.ana.fourier.pointwise.far-half-changed) that the partial sums of a continuous function come back to $f(x)$ if $f$ comes to this value fast enough from both sides. How much of the proof needs a function without a jump?

The partial sum at $x$ is

$$\begin{aligned}S_Nf(x) = \int_0^{1/2}&\bigl(f(x + t) + f(x - t)\bigr)\\&\cdot D_N(t)\,dt ,\end{aligned}$$

where $D_N$ is [the weight][^weight] $\frac{\sin((2N + 1)\pi t)}{\sin\pi t}$. So only the *sum* of the two values at the distance $t$ counts. If the function tends to $p$ from the right and to $m$ from the left, this sum tends to $p + m$.

[^weight]: It is the sum of all $e^{2\pi int}$ with $|n| \le N$. Its integral from $0$ to $\frac12$ is $\frac12$.

:::pause
What will the partial sums at the jump tend to? Which value of the function at the jump itself is needed for this?
+++
To the mean $\frac{p + m}2$, if $f$ comes to $p$ and $m$ fast enough. The proof is the old one, with $2s = p + m$ in the place of $2f(x)$. The value $f(x)$ is not needed. An integral does not notice one point, so no share knows it.
:::

:::atom ana.fourier-pointwise.dini | At a jump the sums tend to the middle
Let $f$ have the period $1$, and let it be [continuous but for finitely many points][^points] in each period. Let $f$ have the limits $f(x+)$ and $f(x-)$ at $x$ from the right and from the left, and let there be numbers $C$, $\alpha > 0$ and $\delta > 0$ with $|f(x \pm t) - f(x\pm)| \le Ct^\alpha$ for $0 < t \le \delta$. Then

$$S_Nf(x) \to \frac{f(x+) + f(x-)}2 .$$
:::

:::aloud
$f(x+)$ | f of x plus
:::

[^points]: And bounded, so that the shares are ordinary integrals. The theorem holds for all integrable functions.

For the saw this means that $S_Nw(x) \to w(x)$ for *every* $x$. At $0$ the middle is $0$, and we have chosen $w(0) = 0$. There is no exception.

:::pause
"At every point the sums tend to the saw. The saw stays below $\frac12$. So the highest value of the sums tends to $\frac12$ or to less." What is wrong with this?
+++
The word *point*. For each $N$ the highest value is taken at another point $x_N$. For a fixed $x$ we know that $S_Nw(x)$ comes close to $w(x)$, if $N$ is large enough. How large depends on $x$. If the point moves, while $N$ grows, we know nothing. [One may not take two limits at once without asking.](/read/dev.ana.exchange.limits.syrup-and-water)
:::

So where is this point $x_N$?

::drills middle

## A picture that stands still

The fastest wave in $S_Nw$ has the length $\frac1N$. So near the jump the first hill is about half as wide. Let us go there.

:::pause
Calculate $S_Nw$ at the point $x = \frac1{2N}$. Compare with the area under $\dfrac{\sin u}u$ from $0$ to $\pi$.
+++
$$\begin{aligned}S_Nw\Bigl(\frac1{2N}\Bigr) &= \sum_{k = 1}^N\frac{\sin\frac{\pi k}N}{\pi k}\\&= \frac1\pi\sum_{k = 1}^N\frac{\sin u_k}{u_k} \cdot \frac\pi N ,\end{aligned}$$

where $u_k = \frac{\pi k}N$. These are [the areas of $N$ rectangles][^arch] of the width $\frac\pi N$. For large $N$ they fill the area under the curve.
:::

[^arch]: ![arch]
  The first arch of $\frac{\sin u}u$ and the ten rectangles for $N = 10$. (At $u = 0$ the curve begins with the height $1$.)

So at $\frac1{2N}$ the sums tend to a number, and this number is not $\frac12$. It is

$$G = \frac1\pi\int_0^\pi\frac{\sin u}u\,du \approx 0.5895$$

:::write arch short | More than one half
Show that $G > 0.58$. You may use that $\sin u \ge u - \frac{u^3}6 + \frac{u^5}{120} - \frac{u^7}{5040}$ for $u \ge 0$.
+++
Divide by $u$, integrate from $0$ to $\pi$ and divide by $\pi$:

$$G \ge 1 - \frac{\pi^2}{18} + \frac{\pi^4}{600} - \frac{\pi^6}{35280} .$$

This is about $1 - 0.548 + 0.162 - 0.027 = 0.587$.
:::

The same calculation works at $x = \frac s{2N}$ for each fixed $s > 0$. There the sums tend to $\frac1\pi\int_0^{\pi s}\frac{\sin u}u\,du$. So if one looks at the jump through a microscope that magnifies $2N$ times, [the picture hardly changes][^zoom] any more. The sum does not get rid of the excess. It pushes it together, into a narrower and narrower strip beside the jump.

[^zoom]: ![zoom]
  The three sums of the first picture, each drawn against $s = 2Nx$. The first tops nearly agree. Farther to the right the sums with few waves fall away.

:::recall guess
Both. At every fixed point the sum tends to the saw. But the highest value tends to $G \approx 0.5895$, and with a million waves it is still about that. It is taken nearer and nearer to the jump: for every fixed $x > 0$ the first hill lies at last between $0$ and $x$.
:::

::live ana-fourier/jump

## Why not higher?

At $s = 1$ the curve $\frac1\pi\int_0^{\pi s}\frac{\sin u}u\,du$ has its first top. Then $\sin u$ becomes negative, and the area shrinks. After $s = 2$ it grows again, but the second hill of $\frac{\sin u}u$ is smaller than the first valley, because $u$ is larger there. So the curve never comes back to its first height. It swings with smaller and smaller steps.

For the sums themselves the weight $D_N$ plays this part. We have

$$S_Nw(x) = \int_0^xD_N(t)\,dt - x$$

for $0 \le x \le \frac12$, since both sides are $0$ at $0$ and have the same slope $D_N(x) - 1 = 2\sum\cos2\pi kx$.

:::pause
Where does $D_N$ change its sign? Why is $\int_0^xD_N$ largest at the end of the first arch?
+++
The numerator $\sin((2N + 1)\pi t)$ changes its sign at the multiples of $\frac1{2N + 1}$. The denominator $\sin\pi t$ grows up to $t = \frac12$. So the areas between two neighbouring zeros have changing signs, and each is at most as large as the one before. After the first positive piece one takes away, then gives back at most as much, and so on. One never gets above the first piece.
:::

:::atom ana.fourier-pointwise.gibbs | The excess stays
Let $w$ be the saw, and $G = \frac1\pi\int_0^\pi\frac{\sin u}u\,du$. Then $S_Nw(x) \to w(x)$ for every $x$, and

$$\max_xS_Nw(x) \to G > 0.58 .$$

For all large $N$ every point $x$ with $0 \le x < 1$ where $S_Nw$ is largest lies between $0$ and $\frac1{2N + 1}$.
:::

::drills excess

## Every jump

Is this a property of the saw? Let $f$ have the period $1$ and only one jump in each period, at $c$, by the height $J = f(c+) - f(c-)$. Between the jumps let $f$ have a continuous slope, also at the two ends.

:::write jump proof | Take the jump away
Show that beside the jump the sums $S_Nf$ exceed the limit $f(c+)$ by about $(G - \frac12)J \approx 0.09\,J$, if $J > 0$ and $N$ is large.
+++ hint
The saw jumps up by $1$. How can one make $f$ continuous? For which functions do the sums tend to the function [uniformly](/read/dev.ana.fourier.smooth.same-waves-moved)?
+++
The function $h(x) = f(x) - J\,w(x - c)$ has no jump, if it gets the right value at $c$. So it is continuous, and between the points $c$, $c + 1$, … it has a continuous slope, perhaps with a corner at $c$. Integration by parts from $c$ to $c + 1$ gives $\hat{h'}(n) = 2\pi in\,\hat h(n)$, as for a function without a corner. The squares of the sizes of the shares of $h'$ have a finite sum, and so have the numbers $\frac1{n^2}$. As $|\hat h(n)| = \frac{|\hat{h'}(n)|}{2\pi|n|} \le |\hat{h'}(n)|^2 + \frac1{n^2}$, the sum of all $|\hat h(n)|$ is finite. So $S_Nh \to h$ uniformly.

Uniformly means that the point may move. At $x_N = c + \frac1{2N}$ we have $S_Nh(x_N) - h(x_N) \to 0$, and $h(x_N) \to h(c) = f(c+) - \frac J2$. And $S_Nw(x_N - c) \to G$. Together

$$\begin{aligned}S_Nf(x_N) &= S_Nh(x_N) + J\,S_Nw(x_N - c)\\&\to f(c+) + \bigl(G - \tfrac12\bigr)J .\end{aligned}$$
:::

On the other side of the jump the sums fall too low by the same amount. So a jump of the height $1$ is drawn as a jump of the height $2G \approx 1.179$. One can see this at sharp edges, wherever only the slow waves of a signal are kept.

Can one avoid it? Yes, but not with better shares. The shares are right. It is the weight.

:::pause
Take the averages $\sigma_Nw$ of the partial sums $S_0w, \dots, S_{N - 1}w$. Can they rise above $\frac12$?
+++
No. $\sigma_Nw(x)$ is an average of the values of $w$ [with a weight that is never negative](/read/dev.ana.fourier.unique.invisible-to-powers) and has the total $1$. So it lies between $-\frac12$ and $\frac12$. The price is that the jump becomes less steep.
:::

::live ana-fourier/jump show=averages

::drills every

## Only up, or only down

The alternating pieces of $D_N$ do even more. Let us collect what we know about this weight. The integral of $|D_N|$ grows beyond all bounds with $N$. But the integral of $D_N$ itself, over any interval in $[0, \frac12]$, is between $-1$ and $1$: it is the difference of two numbers $\int_0^xD_N$, and these lie between $0$ and $1$.

This is enough for functions that only rise. Think of [a function that rises in steps][^steps] from $0$ to $\varepsilon$ on $[0, \delta]$. It is a sum of functions that are $0$ up to some point and then constant, up to $\delta$. Each step of the height $\eta$ contributes $\eta$ times the integral of $D_N$ over an interval, so at most $\eta$. All steps together contribute at most $\varepsilon$, however many there are. How *fast* the function comes to its value at $0$ does not matter.

[^steps]: Every function that only rises can be reached by such step functions uniformly: cut the *values* into small pieces, not the interval. For each single $N$ one can take the steps so small that the difference does not matter.

So we may use differences of functions that only rise. These are exactly the real functions that rise and fall by a limited amount altogether.

:::atom ana.fourier-pointwise.jordan | The test of Jordan
A function $v \colon [a, b] \to \mathbb C$ has *bounded variation* if there is a number $V$ with $\sum_{i = 1}^m|v(x_i) - v(x_{i - 1})| \le V$ for all $a \le x_0 \le x_1 \le \dots \le x_m \le b$.

Let $f$ have the period $1$, and let it be [continuous but for finitely many points][^points2] in each period. Let $f$ have bounded variation on an interval $[x - r, x + r]$ with $r > 0$. Then $f$ has limits at $x$ from both sides, and $S_Nf(x)$ tends to their mean.
:::

[^points2]: And bounded, as before. The theorem holds for all integrable functions.

[The proof](/atom/ana.fourier-pointwise.jordan.proof) uses the steps.

:::pause
Let $f(0) = g(0) = 0$, and for the other $t$ near $0$ let $f(t) = \dfrac1{\ln(1/|t|)}$ and $g(t) = \sqrt{|t|}\sin\dfrac1t$. For which of them does Jordan's test work? For which does the test of Dini work, that $\dfrac{|f(t) + f(-t) - 2f(0)|}t$ has a finite integral?
+++
$f$ only falls to the left of $0$ and only rises to the right. So Jordan's test works. Dini's does not, for $\int\frac{dt}{t\ln(1/t)}$ is not finite. The function $g$ swings infinitely often, and the heights $\sqrt t$ at $t = \frac1{\pi(k + 1/2)}$ behave like $\frac1{\sqrt k}$, whose sum is infinite. So its variation is not bounded. But $g$ is odd, so $g(t) + g(-t) = 0$, and Dini's test works. (It works also for $\sqrt{|t|}\bigl|\sin\frac1t\bigr|$, since $|t|^{-1/2}$ has a finite integral.) No test contains the other.
:::

::drills variation

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "At every point" does not say anything about points that move with $N$.
- If a picture seems to change without end, choose the scale that grows with it. Perhaps it stands still.
- Let a function have one jump in each period, and a continuous slope up to both sides of it. At the jump its partial sums tend to the middle. Beside it they go too far by about nine hundredths of the jump.
- To understand all jumps, understand one and subtract it.
- The weight $D_N$ has bounded integrals, but $|D_N|$ has not. Functions that only rise feel the first, wild functions feel the second.
:::

The jump costs nine hundredths, because $D_N$ has negative parts. For continuous functions there is no jump. Is there still a price? [What can go wrong?](/read/dev.ana.fourier.divergence.half-of-a-small-sum)

## Problems

:::write edge proof | How sharp is a sharp edge?
Let $q$ have the period $1$, with $q = 1$ for $0 < x < \frac12$ and $q = -1$ for $\frac12 < x < 1$. This may be a bright and a dark strip in a picture.

1. Show that $S_{2n - 1}q(x) = \displaystyle\frac4\pi\sum_{k = 1}^n\frac{\sin(2\pi(2k - 1)x)}{2k - 1}$.
2. What does the value at $x = \frac1{4n}$ tend to? Give a number.
3. Show that the mean square error $\int_0^1|q - S_{2n - 1}q|^2$ is less than $\frac1{4n}$, so it tends to $0$. (You may use Parseval's identity. It holds also for such functions.)
4. Two people judge the picture that is made of the waves up to a high frequency. One says: "The error tends to $0$." The other says: "The brightness beside the edge is wrong by $18$ percent, for ever." Who is right?
+++ hint
For the first part write $q$ with two saws. For the second part look for rectangles of the width $\frac\pi n$, with heights taken in the middle.
+++
1. The function $2w(x) - 2w(x + \frac12)$ is $2\bigl(\frac12 - x\bigr) - 2\bigl(\frac12 - x - \frac12\bigr) = 1$ for $0 < x < \frac12$, and $-1$ for the other half. So it agrees with $q$, except perhaps at the jumps, and has the same shares. In the sum for $w(x + \frac12)$ the term $\sin2\pi k(x + \frac12)$ is $(-1)^k\sin2\pi kx$. So the even $k$ cancel, and the odd ones get the factor $4$.
2. With $u_k = \frac{\pi(2k - 1)}{2n}$ the value is

   $$\frac4\pi\sum_{k = 1}^n\frac{\sin u_k}{2k - 1} = \frac2\pi\sum_{k = 1}^n\frac{\sin u_k}{u_k} \cdot \frac\pi n .$$

   The $u_k$ are the midpoints of $n$ intervals of the width $\frac\pi n$. So the limit is $2G \approx 1.179$.

3. The shares of $q$ are $\frac2{\pi in}$ for odd $n$, and $0$ for even $n$. Left out are the odd $n$ with $|n| > 2n_0 - 1$, where $n_0$ is the number of terms. So the mean square error is

   $$2\sum_{k > n_0}\frac4{\pi^2(2k - 1)^2} .$$

   Now $(2k - 1)^2 > (2k - 1)^2 - 1 = 4k(k - 1)$, so each $\frac1{(2k - 1)^2}$ is less than $\frac14\bigl(\frac1{k - 1} - \frac1k\bigr)$. The sum of these for $k > n_0$ is $\frac1{4n_0}$. So the error is less than $\frac8{\pi^2} \cdot \frac1{4n_0} < \frac1{4n_0}$.

4. Both. The brightness beside the edge is about $1.18$ in the place of $1$, but only in a strip whose width is about $\frac1n$. In the mean a high and very narrow error costs little. Which of the two counts depends on what one wants to do with the picture. An eye that follows edges is not a mean.
:::

:::write equal proof | A sum equal to the sum of its squares
Show the strange identity

$$\sum_{n = 1}^\infty\frac{\sin n}n = \sum_{n = 1}^\infty\Bigl(\frac{\sin n}n\Bigr)^2 .$$

Find the common value. For which $a > 0$ does $\displaystyle\sum_{n = 1}^\infty\frac{\sin an}{an} = \sum_{n = 1}^\infty\Bigl(\frac{\sin an}{an}\Bigr)^2$ hold?
+++ hint
Take the function $b$ with period $1$ that is $1$ for $|x| < \delta$ and $0$ for $\delta < |x| \le \frac12$. What are $b(0)$ and $\int b^2$? You may use Parseval's identity for $b$.
+++
Let $0 < \delta < \frac12$. The shares of $b$ are $\hat b(0) = 2\delta$ and $\hat b(n) = \int_{-\delta}^\delta e^{-2\pi inx}\,dx = \frac{\sin2\pi n\delta}{\pi n}$. With $a = 2\pi\delta$ this is $\hat b(n) = \frac a\pi \cdot \frac{\sin an}{an}$, and $\hat b(0) = \frac a\pi$.

Near $0$ the function $b$ is constant, so its sums tend to $1$ there: $1 = \frac a\pi\bigl(1 + 2\sum\frac{\sin an}{an}\bigr)$. Parseval's identity says that the integral of $b^2$ is $\frac{a^2}{\pi^2}\bigl(1 + 2\sum(\frac{\sin an}{an})^2\bigr)$. But $b^2 = b$, so this integral is $2\delta = \frac a\pi$. Hence both brackets are $\frac\pi a$, and both sums are

$$\frac12\Bigl(\frac\pi a - 1\Bigr) .$$

For $a = 1$ this is $\frac{\pi - 1}2 \approx 1.07$. The identity holds for all $a$ with $0 < a < \pi$. For $a = \pi$ both sums are $0$, so it holds there, too.

Now let $a > \pi$. The numbers $\sin an$ do not change if one subtracts a multiple of $2\pi$ from $a$. So write $a = 2\pi m + r$ with $0 \le r < 2\pi$.

- For $r = 0$ and for $r = \pi$ all terms are $0$, and the identity holds.
- For $0 < r < \pi$ the left side is $\frac{\pi - r}{2a}$ and the right side is $\frac{r(\pi - r)}{2a^2}$. They are different, because $r < a$.
- For $\pi < r < 2\pi$ put $r' = 2\pi - r$. Then $\sin an = -\sin r'n$, so the left side is $-\frac{\pi - r'}{2a} < 0$. The right side is not negative.

So the identity holds for $0 < a \le \pi$ and for all multiples of $\pi$, and for no other $a > 0$.
:::
