---
id: dev.ana.grid.waves.backward-wheel
title: What if one calculates with waves instead of points?
status: draft
commission: the reading "waves-instead-of-points" of the inquiry "grid" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.grid.waves.backward-wheel/checks/
mathematics: dev.ana.grid.waves.backward-wheel/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

In old films the wheels of a coach sometimes turn backwards. The camera takes $24$ pictures a second. Suppose that one spoke is painted red, and that the wheel makes $23$ turns a second. From one picture to the next it makes $\frac{23}{24}$ of a turn. On the screen this cannot be told from $\frac1{24}$ of a turn in the other direction, and [that is what we see][^wheel].

[^wheel]: ![wheel]
  Three pictures in a row. The red spoke seems to go slowly backwards.

A grid is a camera too. It looks at a function at a few places and knows nothing of what happens in between. So a fast wave can look like a slow one. That sounds like a nuisance. But suppose that this were the *only* thing that can go wrong.

:::write guess line
A smooth function with the period $2\pi$ is given by its values at $17$ evenly spaced points, exactly. We want its slope at these points. How many correct digits can one hope for: one, three, or seven?
:::

## Two waves with the same values

Take $N$ evenly spaced points on the circle, $x_l = \frac{2\pi l}N$ for $l = 0, \dots, N - 1$, and the pure waves $e^{\mathrm ijx}$ with whole numbers $j$. If one makes $j$ greater by $N$, the value at $x_l$ is multiplied by $e^{\mathrm iNx_l} = e^{2\pi\mathrm il} = 1$. So at the points of the grid nothing changes at all.

Let $N = 2n + 1$ be odd. Then each wave has the same values as exactly one of the slow waves with $-n \le j \le n$. The grid cannot do better than [to take it for this one][^taken].

[^taken]: ![taken]
  Nine points. The wave $\sin 7x$ goes through the same values as $-\sin 2x$.

:::pause
There are $N = 9$ points. For which slow waves are $e^{7\mathrm ix}$ and $e^{9\mathrm ix}$ taken?
+++
$7 - 9 = -2$, so the first one is taken for $e^{-2\mathrm ix}$: it runs backwards, like the wheel. And $9 - 9 = 0$. The second one has the value $1$ at every point and is taken for a constant.
:::

Now let $f$ be a function with period $2\pi$ that is a sum of waves, $f(x) = \sum_j c_je^{\mathrm ijx}$, with $\sum_j|c_j| < \infty$. We know the $N$ values $f(x_l)$ and nothing else. From them we want to find the slow waves again. This is easy, since the slow waves are [perpendicular to each other][^perp] on the grid. To get the share of the wave $j$, multiply the values by the opposite wave and take the mean:

$$\gamma_j = \frac1N\sum_{l=0}^{N-1}f(x_l)\,e^{-\mathrm ijx_l} .$$

[^perp]: The mean of $e^{\mathrm i(i - j)x_l}$ over all points is $1$ if $N$ divides $i - j$, and $0$ otherwise. In the second case it is a sum of roots of unity that are spread evenly round the circle.

What do we get? All waves that the grid takes for the wave $j$, added up. The sum of the slow waves with these numbers,

$$F(x) = \sum_{|j| \le n}\gamma_je^{\mathrm ijx} ,$$

goes through all the given values.

:::atom ana.grid.aliasing | Two waves with the same values
Let $f$ be continuous with $\sum_j|c_j| < \infty$, and let $N = 2n + 1$. Then

$$\gamma_j = \sum_{m \in \mathbb Z}c_{j + mN} ,$$

and for all $x$

$$|f(x) - F(x)| \le 2\sum_{|j| > n}|c_j| .$$

If $\sum_j|j||c_j| < \infty$, then also $|f'(x) - F'(x)| \le 2\sum_{|j| > n}|j||c_j|$.
:::

The factor $2$ tells the whole story. A fast wave does harm twice. It is missing in $F$, and it appears there once more as a slow wave that is not in $f$. Nothing else is wrong. For a function without fast waves $F$ is $f$ itself, exactly, between the points too.

::drills taken

Now choose your own wave, and let the grid look at it.

::live ana-grid/own-camera

## A derivative is a multiplication

Why should one want waves? Because the slope of a wave is the same wave, multiplied by a number: the derivative of $e^{\mathrm ijx}$ is $\mathrm ij\,e^{\mathrm ijx}$. To find the slope of $f$ at the grid points, one can go to the numbers $\gamma_j$, multiply each by $\mathrm ij$, and go back.

Compare this with the difference of the two neighbours, divided by the distance $2h$. The function is $e^{\sin x}$, and the table shows the largest error of the slope.

| points | with neighbours | with waves |
|---|---|---|
| $9$ | $0.28$ | $0.005$ |
| $17$ | $0.09$ | $0.0000002$ |
| $33$ | $0.024$ | $5 \cdot 10^{-15}$ |

With $17$ points there are six correct digits after the decimal point. With $33$ points the error is only [the rounding of the machine][^digits].

[^digits]: The numbers in the machine have about $16$ digits. The last entry depends on the machine, and more points would not make it smaller.

:::pause
Equations become as easy as slopes. Which function with period $2\pi$ solves $-u'' + u = f$, if $f = e^{\mathrm ijx}$?
+++
Two derivatives multiply the wave by $(\mathrm ij)^2 = -j^2$. So $-u'' + u$ multiplies it by $j^2 + 1$, and the solution is $u = \frac1{1 + j^2}e^{\mathrm ijx}$.
:::

So one solves the equation by dividing each $\gamma_j$ by $1 + j^2$. No system of equations is left, for in the coordinates of the waves the map is diagonal.

:::atom ana.grid.solve-by-waves | An equation solved wave by wave
With $f$, $c_j$, $\gamma_j$ and $N = 2n + 1$ as above, $-u'' + u = f$ has exactly one solution with period $2\pi$ and a continuous second derivative. The function

$$U(x) = \sum_{|j| \le n}\frac{\gamma_j}{1 + j^2}\,e^{\mathrm ijx}$$

differs from it by at most $2\sum_{|j| > n}|c_j|$.
:::

The same helps with heat on a ring. [There](/read/dev.ana.grid.heat.forty-steps-saved) the step in time had to be tiny. In the time $k$ the law $u_t = u_{xx}$ multiplies the wave $j$ by $e^{-j^2k}$. One can do just this, for any $k$, and make no error from the step at all.

The way from the values to the waves and back looks expensive: $N$ sums with $N$ terms each. If $N$ is a power of $2$, the [fast Fourier transform](/atom/ana.finfourier.fast) shares the work so well that it takes only about $N\log N$ operations. There are versions for other $N$ too, also for our odd ones. That is one reason why waves are used so much.

::drills divide

## How much lies in the fast waves?

Everything now depends on how fast the numbers $c_j$ fall. For $e^{\sin x}$ they fall extremely fast. Why?

The answer comes from a direction that one does not see on the real line. The number $c_j$ is an integral,

$$c_j = \frac1{2\pi}\int_0^{2\pi}f(x)\,e^{-\mathrm ijx}\,dx .$$

Suppose that $f$ can be continued into the plane of complex numbers, as a holomorphic function with period $2\pi$ in a strip $|\operatorname{Im}z| < a$. Then the path of the integral [may be moved][^path] down by some $b < a$, and the integral stays the same.

[^path]: ![path]
  Round the rectangle the integral is $0$, by Cauchy's theorem. The two upright sides cancel, because of the period.

:::pause
Let $j > 0$. How large is $|e^{-\mathrm ijz}|$ on the line $z = x - \mathrm ib$?
+++
$-\mathrm ij(x - \mathrm ib) = -\mathrm ijx - jb$. So the absolute value is $e^{-jb}$. On the lower path the wave itself is tiny.
:::

If $|f| \le M$ in the strip, then $|c_j| \le Me^{-jb}$ for every $b < a$, and so $|c_j| \le Me^{-ja}$. For $j < 0$ one moves the path up. The bound for the error becomes a geometric series.

:::atom ana.grid.fast-fall | Smooth in the complex direction, exact on few points
Let $f$ be holomorphic with period $2\pi$ and $|f| \le M$ in the strip $|\operatorname{Im}z| < a$. Then $|c_j| \le Me^{-a|j|}$, and with $N = 2n + 1$ points for all real $x$

$$|f(x) - F(x)| \le \frac{4M}{e^a - 1}\,e^{-an} .$$
:::

Each pair of further points multiplies the bound by $e^{-a}$. So a certain number of points gives one more digit, and as many again give the next. With neighbours it is different: there each new digit costs several times as many points as we had.

And if $f$ has a corner? Then it cannot be continued, not even a little. The function that is $|x - \pi|$ for $0 \le x \le 2\pi$ has $c_j = \frac2{\pi j^2}$ for odd $j$. The largest errors of $F$ are now

| points | $9$ | $17$ | $33$ | $65$ |
|---|---|---|---|---|
| error | $0.26$ | $0.13$ | $0.063$ | $0.032$ |

Twice as many points, half the error. Straight lines from point to point do about as well, and they are much simpler.

::live ana-grid/own-shape

So waves pay if the function is smooth and lives on a circle, or repeats itself. If it has corners, or if it lives on a region with a border of its own, it is better to put it together [from simple pieces](/read/dev.ana.pieces.best.rope-with-one-corner).

::drills pay

:::recall guess
How many digits had you hoped for?
:::

:::write whole-proof proof | Harm done twice
Let $f(x) = \sum_jc_je^{\mathrm ijx}$ with $\sum_j|c_j| < \infty$, let $N = 2n + 1$, and take $\gamma_j = \sum_mc_{j + mN}$ as proved. Show that $|f(x) - F(x)| \le 2\sum_{|j| > n}|c_j|$ for all $x$, where $F(x) = \sum_{|j| \le n}\gamma_je^{\mathrm ijx}$. Show also that nothing better than the factor $2$ is true for all $f$.
+++ hint
How often does each $c_i$ with $|i| > n$ occur in $f - F$? For the last question take a single fast wave and look between the points.
+++
In $F$ the term with $m = 0$ gives $c_je^{\mathrm ijx}$, the slow part of $f$. So
$$\begin{aligned} f(x) - F(x) = {}&\sum_{|i| > n}c_ie^{\mathrm iix} \\ &- \sum_{|j| \le n}\sum_{m \ne 0}c_{j + mN}e^{\mathrm ijx} . \end{aligned}$$
Each $i$ with $|i| > n$ can be written in exactly one way as $i = j + mN$ with $|j| \le n$, and then $m \ne 0$. So each $c_i$ with $|i| > n$ occurs once in each sum, both times multiplied by a number with the absolute value $1$. This gives the bound.

Let $f(x) = e^{\mathrm iNx}$. Then $c_N = 1$, and all other coefficients are $0$. The grid takes $f$ for the constant $1$, so $F = 1$. At $x = \frac\pi N$ we have $f(x) = -1$ and $|f(x) - F(x)| = 2$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a grid with $N$ points two waves look alike if their numbers differ by a multiple of $N$. This confusion is the only error that a calculation with waves makes.
- In the coordinates of the waves a derivative is a multiplication, and many equations become divisions.
- What matters is how much of the function lies in fast waves. If it can be continued into the complex plane, this falls like a geometric sequence. A corner spoils it.
- To see why an integral is small, one can sometimes move its path to a place where the integrand is small.
:::

## Problems

:::write four-spokes proof | A wheel with four spokes
A wheel has four equal spokes, and nothing is painted. The camera takes $24$ pictures a second. At which speeds, in turns a second, does the wheel seem to stand still? What does one see at $5$ turns a second?
+++ hint
By which turns does the wheel come to look the same?
+++
The wheel looks the same after each quarter of a turn. At $v$ turns a second it makes $\frac v{24}$ of a turn from picture to picture. It seems to stand still exactly if this is a multiple of $\frac14$, so if $v$ is a multiple of $6$.

At $5$ turns a second it makes $\frac5{24}$ of a turn from picture to picture. This is $\frac14 - \frac1{24}$. So each picture looks as if the wheel had gone back by $\frac1{24}$ of a turn. If the eye chooses the shortest way, one sees one turn a second backwards.
:::

:::write how-many proof | Six digits
Let $f(x) = \dfrac1{5 - 4\cos x}$. Show that $c_j = \frac13 \cdot 2^{-|j|}$. How many points are enough, by the bound above, for an error of at most $10^{-6}$?
+++ hint
Add up $\sum_j2^{-|j|}e^{\mathrm ijx}$ as two geometric series.
+++
Let $w = \frac12e^{\mathrm ix}$. Then
$$\begin{aligned} \sum_{j \in \mathbb Z}2^{-|j|}e^{\mathrm ijx} &= \frac1{1 - w} + \frac1{1 - \bar w} - 1 \\ &= \frac{1 - |w|^2}{|1 - w|^2} . \end{aligned}$$
Here $|w|^2 = \frac14$ and $|1 - w|^2 = \frac54 - \cos x$. So the sum is $\frac3{5 - 4\cos x}$. The series converges uniformly, so its numbers are the coefficients, and $c_j = \frac13 \cdot 2^{-|j|}$.

The bound is $2\sum_{|j| > n}|c_j| = \frac43\sum_{j > n}2^{-j} = \frac43 \cdot 2^{-n}$. It is at most $10^{-6}$ if $2^n \ge \frac43 \cdot 10^6$. As $2^{20} < 1.05 \cdot 10^6$ and $2^{21} > 2 \cdot 10^6$, we need $n = 21$. So $43$ points are enough.
:::
