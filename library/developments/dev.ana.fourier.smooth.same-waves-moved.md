---
id: dev.ana.fourier.smooth.same-waves-moved
title: What do the shares know about smoothness?
status: draft
commission: the reading "what-smoothness-coefficients" of the inquiry "fourier-series" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.smooth.same-waves-moved/checks/
mathematics: dev.ana.fourier.smooth.same-waves-moved/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Add up the waves $\sin2\pi x$, $\sin4\pi x$, $\sin6\pi x, \dots$ with the weights $1, \frac12, \frac13, \dots$ Stop where you like. The sum stays [below $1.86$][^arch], at every $x$ and however far you have gone.

Now move each wave by a quarter of its own length. The sines become cosines. We add up

$$\cos2\pi x + \tfrac12\cos4\pi x + \tfrac13\cos6\pi x + \cdots$$

At $x = 0$ this is $1 + \frac12 + \frac13 + \cdots$, and it grows beyond all bounds.

[^arch]: ![moved]
  The two sums with twenty waves: the sines (above) and the cosines (below, red). The exact bound for the sines is the area under the first arch of $\frac{\sin t}t$, which is $1.8519\dots$ We only quote it here.

Both times we took the same waves in the same amounts. So the amounts alone do not say how large a sum is. What do they say?

:::write guess line
The size of the share of $e_n$ in a function $f$ is $|\hat f(n)|$. What could one read off, if one only knows how fast these sizes fall as $n$ grows?
:::

## A derivative becomes a factor

We know that [the shares determine a continuous function](/read/dev.ana.fourier.unique.invisible-to-powers). So whatever is true about the function must show in them. Begin with the slope. The wave $e_n(x) = e^{2\pi inx}$ has the slope $2\pi in\,e_n(x)$. A fast wave is steep.

:::pause
Let $f$ have period $1$ and a continuous derivative. Find the shares of $f'$ from those of $f$. [Integrate by parts.][^parts]
+++
$$\begin{aligned}\hat{f'}(n) &= \int_0^1f'(x)e_{-n}(x)\,dx\\&= \Bigl[f(x)e_{-n}(x)\Bigr]_0^1\\&\quad + 2\pi in\int_0^1f(x)e_{-n}(x)\,dx .\end{aligned}$$

The bracket is $f(1) - f(0) = 0$, because the function closes up. So $\hat{f'}(n) = 2\pi in\,\hat f(n)$.
:::

[^parts]: The rule for products, read backwards: $\int f'g = [fg] - \int fg'$. The slope of $e_{-n}$ is $-2\pi in\,e_{-n}$.

Differentiating has become multiplying. This is one of the great simplifications of mathematics, and most uses of waves rest on it.

And it answers the first half of our question. The shares of $f'$ tend to $0$, like [those of every continuous function](/read/dev.ana.fourier.bessel.the-constant-stays). So $n\hat f(n)$ tends to $0$ for $|n| \to \infty$. If there are $k$ continuous derivatives, we may repeat this $k$ times.

:::atom ana.fourier.smooth | Smooth functions have small coefficients
Let $f$ be continuous and periodic.

(a) If $\sum_n|\hat f(n)| < \infty$, then $S_Nf \to f$ uniformly.

(b) If $f$ has $k \ge 1$ continuous derivatives, then $\hat f(n)$ is multiplied by $(2\pi in)^k$ to give the coefficient of $f^{(k)}$, and $n^k\hat f(n) \to 0$ for $|n| \to \infty$.

(c) If $f$ has a continuous derivative, then $\sum_n|\hat f(n)| < \infty$, so $S_Nf \to f$ uniformly.
:::

## Jumps and corners

What if the function does not close up, or has a corner? Then integration by parts leaves something at the bad points. Take the function that is $x$ for $0 \le x < 1$ and then begins again. It jumps down by $1$ at each whole number. It is not continuous, but its shares are integrals all the same.

:::write three proof | Three functions
Compute the shares with $n \ne 0$ of the functions with period $1$ that are given for $0 \le x < 1$ by

1. $f(x) = x$,
2. $f(x) = x(1 - x)$,
3. $f(x) = |x - \frac12|$.
+++ hint
Integrate by parts until the integral that remains is $0$. In the third case, treat the two halves separately.
+++
1. $\hat f(n) = \Bigl[\frac{x\,e_{-n}(x)}{-2\pi in}\Bigr]_0^1 + \frac1{2\pi in}\int_0^1e_{-n}(x)\,dx = -\frac1{2\pi in}$. The bracket is what the jump leaves, and the last integral is $0$.
2. Now $f(0) = f(1) = 0$, so the first bracket is $0$, and $\hat f(n) = \frac1{2\pi in}\int_0^1(1 - 2x)e_{-n}(x)\,dx$. By the first part, and as constants have no share of $e_n$, the integral is $\frac2{2\pi in}$. So $\hat f(n) = \frac2{(2\pi in)^2} = -\frac1{2\pi^2n^2}$.
3. The slope is $-1$ on the first half and $1$ on the second. The brackets cancel, for $f$ is continuous on the circle. So

  $$\hat f(n) = \frac1{2\pi in}\Bigl(-\int_0^{1/2}e_{-n} + \int_{1/2}^1e_{-n}\Bigr) .$$

  The first integral is $\frac{1 - (-1)^n}{2\pi in}$, and the second is minus the first. So $\hat f(n) = -\frac{2(1 - (-1)^n)}{(2\pi in)^2}$. This is $\frac1{\pi^2n^2}$ for odd $n$ and $0$ for the other even $n$.
:::

There is a pattern. Let a round be cut into finitely many pieces, and let $f$ be [smooth on each piece][^pieces]. If $f$ has a *jump*, the numbers $n\hat f(n)$ stay bounded, but they do not tend to $0$. So the shares have the size $\frac1n$, although some of them can be $0$. A *corner* is a jump of the slope. If $f$ is continuous and has a corner, the same is true of $n^2\hat f(n)$. If $f$ and its slope are continuous and the second derivative jumps, it is true of $n^3\hat f(n)$, and so on. [The rougher the function, the more it needs of the fast waves.][^falls]

::live ana-fourier/speed

[^pieces]: Between the two ends of the piece $f$ agrees with a function that has two continuous derivatives on the piece with its ends. For each later step of the pattern one more derivative is needed. Without such a condition infinitely many small and fast waves could hide the jump.

[^falls]: ![falls]
  The sizes $|\hat f(n)|$ for odd $n$ from $1$ to $31$. Both scales grow by factors, so that a power of $n$ is a straight line. Rings: a jump. Light dots: a corner. Dark dots: the function $e^{\cos2\pi x}$, which has derivatives of all orders and leaves the picture after $n = 5$.

::drills factor

## The way back

Now the other direction. We know the shares, and they fall fast. Must the function be smooth?

If the sum of all $|\hat f(n)|$ is finite, then the waves with their shares add up uniformly, because [the term with $e_n$ is never larger than $|\hat f(n)|$](/read/dev.ana.exchange.limits.syrup-and-water). The sum is a continuous function $g$. One may compute its shares term by term, and they are those of $f$. Let $f$ be continuous, too. Then $g = f$, for the shares determine a continuous function. This is part (a) above.

:::pause
Use this for the parabola $f(x) = x(1 - x)$. Its average is $\hat f(0) = \frac16$. What does one get at $x = 0$?
+++
The shares $-\frac1{2\pi^2n^2}$ have a finite sum, so $f(x) = \frac16 - \sum_{n \ne 0}\frac1{2\pi^2n^2}e_n(x)$ for all $x$. At $x = 0$ the left side is $0$. The terms with $n$ and $-n$ are equal there, so

$$\frac16 = \frac1{\pi^2}\Bigl(1 + \frac14 + \frac19 + \cdots\Bigr) .$$

So the sum of all $\frac1{n^2}$ is $\frac{\pi^2}6$.
:::

And the slope? One would like to [differentiate each wave by itself](/read/dev.ana.exchange.derivative.stairs-and-diagonal). This multiplies the share by $2\pi in$. It is allowed if the new series converges uniformly. For this it is enough that the sum of all $|n||\hat f(n)|$ is finite.

:::atom ana.waves.smooth-converse | Coefficients that fall fast make a function smooth
Let $f$ be continuous with period $1$.

(a) Let $k \ge 0$ be a whole number with $\sum_n|n|^k|\hat f(n)| < \infty$. Then $f$ has $k$ continuous derivatives, and one finds them by differentiating the series $\sum\hat f(n)e_n$ term by term.

(b) The function $f$ has derivatives of all orders if and only if $n^k\hat f(n) \to 0$ for $|n| \to \infty$, for every $k \ge 0$.
:::

:::pause
Why does (b) follow from (a) and what we had before?
+++
If $f$ has derivatives of all orders, then $n^k\hat f(n) \to 0$ for every $k$: that is the first half. Conversely let this hold for every $k$. To show that $f$ has $k$ derivatives, use it for $k + 2$. Then $|n|^{k + 2}|\hat f(n)|$ is bounded by some $C$, so $|n|^k|\hat f(n)| \le \frac C{n^2}$ for $n \ne 0$. The sum of these numbers is finite, and (a) applies.
:::

:::recall guess
Roughly, the speed of the fall says how often one can differentiate. And if the shares of a continuous function fall faster than every power, the function has derivatives of all orders, and only then.
:::

::drills back

## A gap

For derivatives of all orders the answer is exact. And for a single one? We have shown:

- If $f$ has a continuous derivative, then $n\hat f(n) \to 0$ for $|n| \to \infty$.
- If $\sum|n||\hat f(n)|$ is finite, then $f$ has a continuous derivative.

These are not the same condition. Perhaps we were only too careful, and the first one is enough?

:::atom ana.waves.false-smooth | Does a faster fall than 1/n give a continuous slope?
Let $f$ be continuous with period $1$, and let $n\hat f(n) \to 0$ for $|n| \to \infty$. Then $f$ has a continuous derivative.
:::

:::pause no
Look for a function with infinitely many waves, but with large gaps between them: only at the frequencies $2, 4, 8, 16, \dots$ Let the wave at $2^j$ have the weight $\frac{2^{-j}}{\sqrt j}$. Then look at the *squares* of the sizes of the shares of $f'$.
+++
Let $f(x) = \sum_{j \ge 1}\frac{2^{-j}}{\sqrt j}\cos(2\pi2^jx)$. The weights have a finite sum, so $f$ is continuous. At $n = \pm2^j$ we have $|n\hat f(n)| = \frac1{2\sqrt j}$, and this tends to $0$.

Suppose that $f$ has a continuous derivative. Its shares are $2\pi in\hat f(n)$, and the sum of the squares of their sizes would be finite, as for every continuous function. But at $n = \pm2^j$ the square $|2\pi in\hat f(n)|^2$ is $\frac{\pi^2}j$, and [the sum of all $\frac1j$ is infinite](/read/dev.ana.series.blocks.over-the-edge). So there is no continuous derivative.
:::

So there is a gap between the two conditions, and functions live in it. If one only compares with powers of $n$, it has the width of one whole power: a fall like $\frac1{n^{k + 1.01}}$ is enough for $k$ derivatives, and from $k$ derivatives one gets hardly more than a fall like $\frac1{n^k}$.

The gap can be made smaller, if one does not look at each share alone, but at the sum of the squares of their sizes. Part (c) of the first theorem is an example. If $f$ has a continuous derivative, the sum of the $|\hat f(n)|$ is finite, although $n\hat f(n) \to 0$ alone [would not give this][^log].

[^log]: Let $f(x) = \sum_{n \ge 2}\frac{\sin2\pi nx}{n\ln n}$. The sums of $\frac{\sin2\pi nx}n$ are bounded, for all $x$ and all lengths together, and $\frac1{\ln n}$ falls to $0$. So the series converges uniformly, by summation by parts, and $f$ is continuous. For $|n| \ge 2$ we have $|n\hat f(n)| = \frac1{2\ln|n|}$, and this tends to $0$. But the sum of all $\frac1{n\ln n}$ is infinite.

:::write squares proof | Squares help
Let $f$ have a continuous derivative. Show that $\sum|\hat f(n)|$ is finite.
+++ hint
For $n \ne 0$ we have $|\hat f(n)| = \frac1{2\pi|n|}|\hat{f'}(n)|$. For numbers $a, b \ge 0$ we have $ab \le \frac12(a^2 + b^2)$.
+++
For $n \ne 0$ we have

$$\begin{aligned}|\hat f(n)| &= \frac1{2\pi}\cdot\frac1{|n|}\cdot|\hat{f'}(n)|\\&\le \frac1{4\pi}\Bigl(\frac1{n^2} + |\hat{f'}(n)|^2\Bigr) .\end{aligned}$$

The sum of the $\frac1{n^2}$ is finite. And so is the sum of the $|\hat{f'}(n)|^2$, for it is at most the mean square of $f'$.
:::

This has a consequence that we did not have before. For a function with a continuous derivative, the partial sums *themselves* tend to the function, and even uniformly. No averages are needed.

One can go further. It is enough that $f$ does not vary too wildly, without any derivative.

:::atom ana.fourier-pointwise.absolutely | Bernstein's condition for absolute convergence
Let $f$ have period $1$, and let $L$ and $\alpha > \frac12$ be numbers with

$$|f(x) - f(y)| \le L|x - y|^\alpha \quad\text{for all } x, y .$$

Then $\sum_n|\hat f(n)| < \infty$, and $S_Nf \to f$ uniformly.
:::

The [proof](/atom/ana.fourier-pointwise.absolutely.proof) has a fine idea. Compare $f$ with its own shift. If one shifts by $h$, the share at $n$ is multiplied by $e_n(h)$. If $h$ is about $\frac1{|n|}$, up to a suitable factor, this changes the share by about its own size. So a bound for $f(x + h) - f(x)$ is a bound for the shares with frequencies near $\frac1h$. One does this for the frequencies from $1$ to $2$, from $2$ to $4$, from $4$ to $8$, and so on. (The exponent $\frac12$ itself [does not guarantee that $\sum|\hat f(n)|$ is finite](/atom/ana.fourier-pointwise.false-half).)

::drills gap

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A derivative multiplies the share at $n$ by $2\pi in$.
- If a function is smooth in pieces, a jump leaves shares like $\frac1n$. If it is continuous, a corner leaves shares like $\frac1{n^2}$.
- A continuous function has derivatives of all orders exactly if its shares fall faster than every power.
- For finitely many derivatives there is a gap between what is necessary and what is enough. The sum of the squares of the sizes makes it smaller.
- If $f$ has a continuous derivative, its partial sums tend to it uniformly.
- The sizes of the shares do not say how large the function is. For this one needs their directions, too.
:::

Now that a derivative is a factor, an inequality between a function and its slope is an inequality between whole numbers. With this one can prove something very old: [Why does a circle enclose the largest area?](/read/dev.ana.fourier.isoperimetric.always-improve)

## Problems

:::write sliding proof | The sliding average
Let $0 < h < 1$. For a continuous function $f$ with period $1$ let

$$g(x) = \frac1h\int_x^{x + h}f(s)\,ds .$$

Weather reports use such averages, to hide the noise.

1. Find the shares of $g$ from those of $f$.
2. How much smoother than $f$ is $g$?
3. For which $h$ can one find $f$ again, if one knows $g$ exactly?
+++ hint
What is $g'$? For which $n$ does the average of $e_n$ over a piece of length $h$ vanish?
+++
1. $g'(x) = \frac{f(x + h) - f(x)}h$ has the shares $\frac{e_n(h) - 1}h\hat f(n)$. So for $n \ne 0$

  $$\hat g(n) = \frac{e_n(h) - 1}{2\pi inh}\,\hat f(n) .$$

  And $\hat g(0) = \hat f(0)$, since both functions have the same average.

2. If $f$ has $k$ continuous derivatives, $g$ has at least $k + 1$, by the formula for $g'$. In the shares one sees the new factor $\frac1n$. It can be more: for $h = \frac12$ and $f(x) = |\sin2\pi x|$ the average $g$ is constant.
3. If $h$ is irrational. Then $nh$ is never a whole number for $n \ne 0$, so $e_n(h) \ne 1$, and one can divide. So all shares of $f$ are known, and they determine $f$. If $h = \frac pq$ is a fraction, then the wave $e_q$ becomes $0$. So $f$ and $f + e_q$ have the same sliding average.
:::

:::write flat proof | Too fast to be flat
Let $f$ be continuous with period $1$, and let $|\hat f(n)| \le Cq^{|n|}$ for all $n$, with numbers $C$ and $0 < q < 1$. Suppose that $f = 0$ on some interval of a positive length, perhaps a very short one.

1. Show that $F(z) = \sum_n\hat f(n)z^n$, with all whole numbers $n$, defines a holomorphic function for $q < |z| < \frac1q$. What has it to do with $f$?
2. Conclude that $f = 0$.
3. Is this also true for all functions with derivatives of all orders?
+++ hint
Take the terms with $n \ge 0$ and those with $n < 0$ apart. Then use that [values at points that crowd inside decide everything](/read/dev.ana.complex.identity.halving-each-time).
+++
1. The terms with $n \ge 0$ are a power series in $z$, and it converges for $|z| < \frac1q$. The others are a power series in $\frac1z$, and it converges for $|\frac1z| < \frac1q$, that is, for $|z| > q$. So both are holomorphic on the ring $q < |z| < \frac1q$. For $z = e^{2\pi ix}$ we have $z^n = e_n(x)$. The shares have a finite sum, so $F(e^{2\pi ix}) = f(x)$.
2. The unit circle lies inside the ring. On an arc of it $F$ is $0$. The points of the arc crowd at a point of the ring, and the ring is connected. So $F = 0$ on the ring, and $f = 0$.
3. No. The function that is $2^{-1/x} \cdot 2^{-1/(1/2 - x)}$ for $0 < x < \frac12$ and $0$ for $\frac12 \le x \le 1$ has derivatives of all orders. Its shares fall faster than every power, but they are not bounded by any $Cq^{|n|}$, for it is $0$ on half of the round and not everywhere.
:::
