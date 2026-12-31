---
id: dev.ana.fourier.bessel.the-constant-stays
title: How much of each wave is in a function?
status: draft
commission: the reading "how-much-of-each-wave" of the inquiry "fourier-series" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.bessel.the-constant-stays/checks/
mathematics: dev.ana.fourier.bessel.the-constant-stays/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Which constant is closest to $x^4$ between $-1$ and $1$? Let us measure the distance in the mean square: take the difference, square it, and take the average over the interval. The smaller this average is, the closer is the constant. Then the best constant is the average of $x^4$, which is $\frac15$.

Now we allow more. We may use a constant and a multiple of $x^2$. The best choice is [$\frac67x^2 - \frac3{35}$][^stays]. The constant has changed, and even its sign.

Try something else instead of $x^2$. We may use a constant and a multiple of $\cos\pi x$. The best choice has the constant $\frac15$. It has not moved.

[^stays]: ![stays]
  The curve $x^4$ (thin) with its two best approximations: with $x^2$ (red), and with $\cos\pi x$ (flat at the ends). The dotted line has the height $\frac15$.

:::write guess line
What has $\cos\pi x$ that $x^2$ lacks? Make a guess. It has to do with the constant function $1$.
:::

## Perpendicular

To measure a distance by squares is to do geometry. The average of a product is a [product of vectors](/read/dev.lin.nearest.length.at-most-three), here for continuous real functions $f$ and $g$ on an interval:

$$\langle f, g\rangle = \text{average of } f \cdot g .$$

Two functions are *perpendicular* if this is $0$. And the nearest point of a subspace of finite dimension is a [shadow](/read/dev.lin.nearest.shadow.stick-and-table): what is left over is perpendicular to the subspace.

:::pause
Is $x^2$ perpendicular to the constant $1$? Is $\cos\pi x$?
+++
The average of $x^2$ between $-1$ and $1$ is $\frac13$, so $x^2$ is not. The average of $\cos\pi x$ is $0$, since it runs through one full wave. So $\cos\pi x$ is.
:::

:::recall guess
The cosine is perpendicular to the constant. If one adds a multiple of $\cos\pi x$, the average does not change. So the constant that was right before is still right. The function $x^2$ has an average of its own. As soon as one uses it, the constant has to make up for it.
:::

One can [repair $x^2$](/read/dev.lin.nearest.steps.parabola-and-lines) and take $x^2 - \frac13$. This has the average $0$. But then $x^4$ must be repaired twice before it can join, $x^6$ three times, and so on. It would be nice to have a long list of functions that are perpendicular from the start.

## The waves

Think of a circle. A point on it is given by a number $x$, and after a full round, from $x$ to $x + 1$, we are at the same point. So a function on the circle is a function $f$ on the line with $f(x + 1) = f(x)$. The temperature on a ring is an example, or the height of a hand of a clock.

The simplest such functions are [turns][^turn]: $e_n(x) = e^{2\pi inx}$. While $x$ goes once from $0$ to $1$, the number $e_n(x)$ runs $n$ times around the unit circle. For negative $n$ it runs clockwise, and $e_0 = 1$ stands still.

[^turn]: The number $e^{it}$ lies on the unit circle at the angle $t$. [What if one puts a map into the exponential series?](/read/dev.ana.operators.exponential.carousel)

:::pause
What is the average of $e_k$ over a full round, for $k \ne 0$? What is $e_n(x)\overline{e_m(x)}$?
+++
The average is $0$: at $x + \frac1{2|k|}$ the value has made half a turn, so it is the opposite one, $-e_k(x)$. So a shift changes the sign of the average, but it cannot change the average over a full round. (Or integrate: $\frac1{2\pi ik}e_k$ has the slope $e_k$ and the same value at both ends.)

And $e_n\overline{e_m} = e_{n - m}$. So the average of $e_n\overline{e_m}$ is $0$ for $n \ne m$, and $1$ for $n = m$.
:::

As the values are complex, the product is $\langle f, g\rangle = \int_0^1f(x)\overline{g(x)}\,dx$. The integral over a full round is an average, because the round has length $1$. So *all* the waves are perpendicular to each other, and each has the length $1$. The shadow of $f$ in the direction of $e_n$ is $\langle f, e_n\rangle e_n$. The number in front of $e_n$ has a name.

:::atom ana.fourier.coefficients | Fourier coefficients of a periodic function
Let $f$ be continuous with complex values, and let $f(x + 1) = f(x)$ for all $x$. For a whole number $n$ the *Fourier coefficient* is

$$\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx .$$

The *partial sums* of $f$ are $S_Nf = \sum_{n = -N}^N\hat f(n)e_n$. The *mean square* of $f$ is $\|f\|^2 = \int_0^1|f(x)|^2\,dx$.
:::

We shall also call $\hat f(n)$ the *share* of the wave $e_n$ in $f$. The share $\hat f(0)$ is the average of $f$.

:::aloud
$\hat f(n)$ | f hat of n
:::

:::pause
Let $f(x) = \cos2\pi x$. Which shares are not $0$? And what are the shares of $\sin2\pi x$?
+++
$\cos2\pi x = \frac12e_1 + \frac12e_{-1}$. So the shares at $1$ and $-1$ are $\frac12$, and all others are $0$. And $\sin2\pi x = \frac1{2i}e_1 - \frac1{2i}e_{-1}$, so the shares are $-\frac i2$ at $1$ and $\frac i2$ at $-1$.
:::

If $f$ has real values, then $\hat f(-n) = \overline{\hat f(n)}$, for $\overline{e_n} = e_{-n}$. So for $n > 0$ the two waves $e_n$ and $e_{-n}$ come together, while the constant stands alone. If $\hat f(n) = re^{i\varphi}$ with $r > 0$, the two add up to a [single cosine][^pair], $2r\cos(2\pi nx + \varphi)$. The size of the share says how much there is of this frequency. Its direction says where the crests are.

[^pair]: A complex number plus its conjugate is twice its real part. Here the number is $re^{i\varphi}e^{2\pi inx}$, which has the real part $r\cos(2\pi nx + \varphi)$.

::drills shares

## The best approximation

Now the constant that stays is no surprise.

:::atom ana.fourier.bessel | The best approximation by waves
Let $f$ be continuous and periodic.

(a) $\langle e_n, e_m\rangle$ is $1$ for $n = m$ and $0$ otherwise.

(b) For all complex numbers $c_{-N}, \dots, c_N$

$$\begin{aligned}&\Bigl\|f - \sum_{n = -N}^Nc_ne_n\Bigr\|^2 = \|f\|^2\\&\quad - \sum_{n = -N}^N|\hat f(n)|^2 + \sum_{n = -N}^N|c_n - \hat f(n)|^2 .\end{aligned}$$

So among all these sums $S_Nf$ has the least distance from $f$.

(c) $\sum_{n}|\hat f(n)|^2 \le \|f\|^2$, where $n$ runs through all whole numbers. In particular $\hat f(n) \to 0$ for $|n| \to \infty$.
:::

:::write best proof | Why (b) and (c) hold
1. Show with Pythagoras: if $g$ is perpendicular to $e_{-N}, \dots, e_N$, then $\|g + \sum b_ne_n\|^2 = \|g\|^2 + \sum|b_n|^2$.
2. Show that $g = f - S_Nf$ is perpendicular to these waves. Conclude (b).
3. Conclude (c).
+++ hint
For the second part write $f - \sum c_ne_n = (f - S_Nf) + \sum(\hat f(n) - c_n)e_n$.
+++
1. The function $g$ is perpendicular to the sum, and the waves are perpendicular to each other and have the length $1$. So the squares of the lengths add up.
2. For $|m| \le N$ we have $\langle f - S_Nf, e_m\rangle = \hat f(m) - \hat f(m) = 0$. Now split as in the hint. By part 1

$$\begin{aligned}&\Bigl\|f - \sum c_ne_n\Bigr\|^2\\&\qquad = \|f - S_Nf\|^2 + \sum|c_n - \hat f(n)|^2 .\end{aligned}$$

  Take all $c_n = 0$. This gives $\|f - S_Nf\|^2 = \|f\|^2 - \sum|\hat f(n)|^2$. Put this in, and (b) is there.

3. A square of a length is not negative. So $\sum_{|n| \le N}|\hat f(n)|^2 \le \|f\|^2$ for every $N$. Such sums can only grow with $N$, and they stay below $\|f\|^2$. So they converge, and then the terms tend to $0$.
:::

Look at what (b) says. The best number in front of $e_n$ is $\hat f(n)$, and in this number there is no $N$. If we allow more waves tomorrow, [the shares of today stay as they are][^shadows]. We only add new ones.

::live ana-fourier/best

[^shadows]: ![shadows]
  A function (with corners) and its best approximations with $N = 1$, $N = 2$ and $N = 5$ (red, from top to bottom). Below, the sizes $|\hat f(n)|$ of the shares for $n = 0, 1, \dots, 8$. The last ones are small, but none of the nine is $0$.

:::note
*Best in the mean, and not at each point.* Take $f(x) = \cos4\pi x + \cos6\pi x$. At $x = \frac12$ its value is $1 - 1 = 0$. The partial sum $S_1f = 0$ is exactly right there, and $S_2f = \cos4\pi x$ is wrong by $1$. The mean square of the error has fallen from $1$ to $\frac12$ all the same.
:::

::drills best

## Why these waves?

Many families of functions are perpendicular. After the repair the powers of $x$ are, too. What is special about the waves?

A circle has no first point. Where we put $x = 0$ is our choice. If somebody chooses another point, the function $f(x)$ becomes $f(x + a)$. What happens to a wave?

$$e_n(x + a) = e^{2\pi ina}e_n(x) .$$

It is only multiplied by a number. So a shift multiplies the share $\hat f(n)$ by $e_n(a)$, and [its size does not change][^size]. How much there is of each wave does not depend on where one begins to count.

::live ana-fourier/start

[^size]: The number $e_n(a)$ has the absolute value $1$. So only the direction of the share changes, and with it the places of the crests.

A cosine alone does not behave like this. If one shifts $\cos2\pi x$ by a quarter of a round, it becomes $-\sin2\pi x$, and this is no multiple of $\cos2\pi x$. That is why we use complex numbers here.

In the language of maps, $e_n$ is an [eigenvector](/read/dev.lin.invariant.field.quarter-turn) of every shift. Are there others?

:::pause
Try it for a single shift first. Which functions does the shift by $a = \frac12$ only multiply by a number? Find some that are no waves.
+++
Two such shifts are a full round, so $f = c^2f$. If $f$ is not the zero function, then $c^2 = 1$. For $c = 1$ we get *every* function with $f(x + \frac12) = f(x)$. For example $e_2 + 5e_4$, or any pattern on half a round that is then repeated. For $c = -1$ we get all functions with $f(x + \frac12) = -f(x)$, such as $e_1 + e_3$.
:::

One shift leaves many functions. All shifts together leave no choice.

:::atom ana.waves.shift | What every shift only multiplies
Let $f$ be continuous with complex values and $f(x + 1) = f(x)$ for all $x$, and not the zero function. The following are equivalent.

(a) For every real $a$ there is a number $c(a)$ with $f(x + a) = c(a)f(x)$ for all $x$.

(b) There are a whole number $n$ and a number $C \ne 0$ with $f = Ce_n$.
:::

Nothing here speaks of angles, of cosines or of the number $e$. The waves come out by themselves.

:::write only proof | Only the waves
Let (a) hold.

1. Show that $f(0) \ne 0$, and that $c$ is continuous with $c(a + b) = c(a)c(b)$ and $c(0) = c(1) = 1$.
2. Take $\delta > 0$ so small that $A = \int_0^\delta c(s)\,ds$ is not $0$. Show that $c(x)A = \int_x^{x + \delta}c(s)\,ds$.
3. Show that $c$ has a slope everywhere, and that $c' = \lambda c$ with a number $\lambda$.
4. Conclude.
+++ hint
In part 3 differentiate both sides of part 2. The right side has the slope $c(x + \delta) - c(x)$. For part 4 look at $c(x)e^{-\lambda x}$.
+++
1. Put $x = 0$: then $f(a) = c(a)f(0)$ for all $a$. If $f(0)$ were $0$, the function $f$ would be $0$. So $c = \frac f{f(0)}$. This is continuous, $c(0) = 1$ and $c(1) = \frac{f(1)}{f(0)} = 1$. A shift by $a + b$ is a shift by $a$ after a shift by $b$, so $c(a + b) = c(a)c(b)$.
2. Near $0$ the values of $c$ are near $1$, so there is such a $\delta$. And $c(x)A = \int_0^\delta c(x)c(s)\,ds = \int_0^\delta c(x + s)\,ds = \int_x^{x + \delta}c(s)\,ds$.
3. The right side has the slope $c(x + \delta) - c(x) = c(x)(c(\delta) - 1)$. So $c' = \lambda c$ with $\lambda = \frac{c(\delta) - 1}A$.
4. The slope of $c(x)e^{-\lambda x}$ is $(\lambda c(x) - \lambda c(x))e^{-\lambda x} = 0$. So this function is constant, and its value at $0$ is $1$. Hence $c(x) = e^{\lambda x}$. From $c(1) = 1$ we get $e^\lambda = 1$, and this holds only for $\lambda = 2\pi in$ with a whole number $n$. So $f = f(0)c = f(0)e_n$.
:::

The second step is worth keeping. We knew only that $c$ is continuous. The average of a continuous function over the short piece from $x$ to $x + \delta$ has a slope as a function of $x$, and by the rule $c(a + b) = c(a)c(b)$ the function *is* such an average, up to a factor.

::drills shifts

## Enough of them?

There are infinitely many waves. All of them are perpendicular to each other. With every new wave the approximation gets better, or at least not worse. So surely the distance from $f$ to $S_Nf$ tends to $0$?

In a space of finite dimension this would be fine. There, as many perpendicular directions as the dimension has are always enough. Here the dimension is infinite, and we have infinitely many directions.

:::atom ana.waves.false-enough | Are infinitely many perpendicular directions enough?
Let $u_1, u_2, u_3, \dots$ be continuous functions with period $1$, each of length $1$ and all perpendicular to each other. Then for every continuous $f$ with period $1$ and every $\varepsilon > 0$ there is a finite sum $u = c_1u_1 + \dots + c_mu_m$ with $\|f - u\| < \varepsilon$.
:::

:::pause no
Leave out a single wave, say $e_1$. How close can the other waves come to $e_1$?
+++
Not close at all. A sum $u$ of the others is perpendicular to $e_1$, so $\|e_1 - u\|^2 = 1 + \|u\|^2 \ge 1$. The best approximation is $0$. There are still infinitely many perpendicular directions, and one is missing.
:::

Now go back and read again what we proved about the best approximation. Leave out $e_1$ everywhere. Every step remains correct, word for word. So nothing that we have done so far can show that the waves suffice. Perhaps a wave is missing in *our* list, one that we have not thought of.

The inequality in (c) says the same. The squares of the sizes of the shares have a sum of *at most* $\|f\|^2$. If something is missing, it is exactly what no wave sees.

::drills enough

Is there a function that hides from all waves? This is the next question. An average will answer it: [Can a function hide from all waves?](/read/dev.ana.fourier.unique.invisible-to-powers)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The average of a product is a product of vectors. With it one can speak of shadows of functions.
- The waves are perpendicular. So the share of each wave can be found by itself, and it stays when others join.
- The size of a share does not depend on where one begins to count. The waves and their multiples are the only continuous functions on the circle that every shift just multiplies.
- If $g$ is continuous, its average over the piece from $x$ to $x + \delta$ has a slope as a function of $x$, even if $g$ has none.
- Infinitely many perpendicular directions need not be enough.
:::

## Problems

:::write whole proof | Whole coefficients
Let $p = \sum_{n = -N}^Nc_ne_n$ with *whole* numbers $c_n$, and let $|p(x)| \le 1$ for all $x$. What can $p$ be?
+++ hint
How large is the mean square of $p$?
+++
Only $0$, $e_n$ and $-e_n$ with $|n| \le N$.

The mean square of $p$ is $\sum|c_n|^2$, since the waves are perpendicular and have the length $1$. On the other hand it is at most $1$. A sum of squares of whole numbers that is at most $1$ has at most one term that is not $0$, and this one is $1$. So at most one $c_n$ is not $0$, and it is $1$ or $-1$. All these functions satisfy the condition.
:::

:::write polygons proof | Averages over polygons
For a whole number $N \ge 1$ and a function $f$ on the circle let

$$(A_Nf)(x) = \frac1N\sum_{j = 0}^{N - 1}f\Bigl(x + \frac jN\Bigr) .$$

This is the average of $f$ over the corners of a regular polygon.

1. What is $A_Ne_n$?
2. Let $f$ be continuous. How do the shares of $A_Nf$ come from those of $f$?
3. First average with $N$, then with $M$. Which shares of a continuous $f$ are left? Guess from this what $A_MA_N$ is, and prove it for every function $f$ on the circle, continuous or not.
+++ hint
For the third part ask how often each point occurs among the points $x + \frac jM + \frac kN$ of the circle.
+++
1. $A_Ne_n$ is $e_n$ times the average of the numbers $e^{2\pi inj/N}$. If $N$ divides $n$, all of them are $1$, and $A_Ne_n = e_n$. If not, put $w = e^{2\pi in/N} \ne 1$. Then $(1 + w + \dots + w^{N - 1})(w - 1) = w^N - 1 = 0$, so the average is $0$, and $A_Ne_n = 0$.
2. The share of $e_n$ in $x \mapsto f(x + a)$ is $e_n(a)\hat f(n)$. So the share of $e_n$ in $A_Nf$ is $\hat f(n)$ if $N$ divides $n$, and $0$ otherwise. The polygon sees only the waves whose frequency is a multiple of $N$.
3. The frequencies that are multiples of both $M$ and $N$ are left. These are the multiples of the least common multiple $L$. So we guess $A_MA_N = A_L$.

  Proof. Let $g$ be the greatest common divisor, so $MN = gL$. We have $\frac jM + \frac kN = \frac{jN + kM}{MN}$. The numbers $jN + kM$ are multiples of $g$, so all these fractions are multiples of $\frac1L$. The map that sends $(j, k)$, taken modulo $M$ and $N$, to this point of the circle respects addition. Every multiple of $g$ has the form $jN + kM$, so the map reaches all $L$ multiples of $\frac1L$ on the circle, and it reaches each of them equally often, namely $\frac{MN}L = g$ times. So the average over all pairs is the average over the polygon with $L$ corners.
:::
