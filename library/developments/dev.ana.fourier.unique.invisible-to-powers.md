---
id: dev.ana.fourier.unique.invisible-to-powers
title: Can a function hide from all waves?
status: draft
commission: the reading "why-coefficients-determine-function" of the inquiry "fourier-series" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.unique.invisible-to-powers/checks/
mathematics: dev.ana.fourier.unique.invisible-to-powers/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Somebody hides a continuous function $f$ on the half line $x \ge 0$. You may ask for the integral of $f(x)$, of $xf(x)$, of $x^2f(x)$, and so on, always from $0$ to infinity. For every power you get the answer $0$. Is $f = 0$?

One would think so. These are infinitely many measurements, and each of them is a new one. But take

$$f(x) = e^{-s}\sin s \qquad\text{with } s = \sqrt[4]x .$$

This function is not $0$. And all those integrals are.

:::atom ana.waves.false-moments | Do all powers together see every function?
Let $f \colon [0, \infty) \to \mathbb R$ be continuous, let the integral of $x^n|f(x)|$ from $0$ to infinity be finite for every whole number $n \ge 0$, and let $\int_0^\infty x^nf(x)\,dx = 0$ for every $n \ge 0$. Then $f = 0$.
:::

:::pause no
Substitute $x = s^4$, and use that $e^{-s}\sin s$ is the imaginary part of $e^{-ws}$ with $w = 1 - i$. You may use $\int_0^\infty s^me^{-ws}\,ds = \frac{m!}{w^{m + 1}}$, which holds as the real part of $w$ is positive.
+++
With $dx = 4s^3\,ds$ the integral is the imaginary part of

$$4\int_0^\infty s^{4n + 3}e^{-ws}\,ds = \frac{4(4n + 3)!}{w^{4n + 4}} .$$

Now $(1 - i)^2 = -2i$ and $(1 - i)^4 = -4$. So $w^{4n + 4} = (-4)^{n + 1}$ is a *real* number. The imaginary part is $0$, for every $n$.
:::

So infinitely many measurements can all miss a function. For the powers it happens on the half line. [On a closed and bounded interval of a positive length it cannot happen.][^bounded] What about the waves on a circle?

[^bounded]: Let $f$ be real and continuous there, and let all these integrals be $0$. There are [polynomials $p$ that are uniformly as close to $f$ as one likes](/atom/ana.integral.weierstrass). As $\int fp = 0$, we have $\int f^2 = \int f(f - p)$, and this is as small as one likes. So it is $0$, and $f = 0$.

:::write guess line
Let $f$ be continuous with $f(x + 1) = f(x)$, and let all shares $\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx$ be $0$. Must $f$ be $0$? What would a proof have to do?
:::

## A proof that is none

Here is a short answer. The function is the sum of its waves, $f(x) = \sum\hat f(n)e^{2\pi inx}$. If all shares are $0$, the sum is $0$. So $f = 0$.

:::pause
Which step has never been shown?
+++
The first one. For the partial sums $S_Nf$ we know that they are the [best approximations](/read/dev.ana.fourier.bessel.the-constant-stays) of $f$ in the mean. We do not know that they come close to $f$. If a function hid from all waves, all its partial sums would be $0$, and it would not be their sum.
:::

So we need a rule that gives $f$ back, and that uses the shares only.

## A sum is an average

Put the definition of the shares into the partial sum. To avoid two different $x$, call the variable of integration $s$.

$$\begin{aligned}S_Nf(x) &= \sum_{n = -N}^N\int_0^1f(s)e_n(-s)\,ds\;e_n(x)\\&= \int_0^1f(s)\sum_{n = -N}^Ne_n(x - s)\,ds .\end{aligned}$$

Now write $s = x - t$. Then $t$ says how far we look away from $x$.

$$\begin{aligned}S_Nf(x) &= \int_{-1/2}^{1/2}f(x - t)D_N(t)\,dt,\\D_N &= \sum_{n = -N}^Ne_n .\end{aligned}$$

So the partial sum at $x$ is a kind of average of the values of $f$, with the *weight* $D_N(t)$ on the value at the distance $t$. The weights add up to $1$: the integral of $D_N$ is $1$, because only $e_0$ contributes.

:::pause
Draw $D_1(t) = 1 + 2\cos2\pi t$. What is strange for a weight?
+++
At $t = \frac12$ it is $-1$. Some values of $f$ count *negatively*. So a function that is nowhere negative can have a partial sum with negative values.
:::

This makes the partial sums hard to handle. They look at the values near $x$, but also far away, [now with one sign and now with the other][^weights]. Let us make the weight better.

[^weights]: ![weights]
  Above, the weight $D_8$ of the partial sum $S_8f$. Below, the weight $F_9$ of the average of $S_0f, S_1f, \dots, S_8f$. Both have the integral $1$ and the height $17$ and $9$ at $t = 0$.

There is an old remedy for sums that swing to and fro: [take the averages of the partial sums](/read/dev.ana.series.abel.fading-weights). Let

$$\sigma_Nf = \frac1N(S_0f + S_1f + \dots + S_{N - 1}f) .$$

The wave $e_n$ occurs in $S_k$ if $k \ge |n|$. So for $|n| < N$ it is in $N - |n|$ of these $N$ sums, and otherwise in none. It gets the factor $1 - \frac{|n|}N$. The new weight is

$$F_N = \sum_{|n| < N}\Bigl(1 - \frac{|n|}N\Bigr)e_n .$$

:::write square proof | The weight is a square
Show that

$$F_N(t) = \frac1N\,\bigl|1 + e_1(t) + \dots + e_{N - 1}(t)\bigr|^2 .$$
+++ hint
$|z|^2 = z\bar z$. Multiply out. How often does $e_n$ occur?
+++
The product of the sum with its conjugate is the sum of all $e_k\overline{e_l} = e_{k - l}$ with $k$ and $l$ from $0$ to $N - 1$. For $|n| < N$ the difference $k - l$ is equal to $n$ for exactly $N - |n|$ pairs, and for the other $n$ for none. So the right side is $\frac1N\sum_{|n| < N}(N - |n|)e_n = F_N$.
:::

A square is never negative! So $\sigma_Nf(x)$ is a true average of the values of $f$. It lies between the smallest and the largest value, if $f$ is real. And as $N$ grows, the weight crowds at $t = 0$. Indeed the sum in the square is a geometric one. For every real $t$ that is none of the numbers $0, \pm1, \pm2, \dots$

$$\begin{aligned}\bigl|1 + e_1(t) + \dots + e_{N - 1}(t)\bigr| &= \Bigl|\frac{e_N(t) - 1}{e_1(t) - 1}\Bigr|\\&\le \frac2{2|\sin\pi t|} .\end{aligned}$$

So if $\delta \le |t| \le \frac12$, then $F_N(t) \le \frac1{N\sin^2\pi\delta}$. Outside every small interval around $0$ the weight dies out.

:::atom ana.fourier.fejer | Fejér's theorem
Let $f$ be continuous and periodic. Then $\sigma_Nf \to f$ uniformly on the whole line. In particular every continuous periodic function is a uniform limit of finite sums $\sum c_ne_n$.
:::

:::write fejer proof | Why the averages come back
Let $|f| \le M$ and $\varepsilon > 0$. Show that $|\sigma_Nf(x) - f(x)| \le 2\varepsilon$ for all $x$, if $N$ is large.
+++ hint
$f(x) = \int f(x)F_N(t)\,dt$, because the weights add up to $1$. Split the integral into $|t| \le \delta$ and the rest. [For every $\varepsilon$ one $\delta$ is good for all $x$.](/atom/ana.cont.uniform)
+++
Choose $\delta \le \frac12$ with $|f(x - t) - f(x)| \le \varepsilon$ for all $x$ and all $|t| \le \delta$. (By the period it is enough to look at $x$ in $[0, 1]$. So take a $\delta$ that is good on the interval $[-1, 2]$ for the real and for the imaginary part of $f$, each with $\frac\varepsilon2$.) As $F_N \ge 0$,

$$\begin{aligned}&|\sigma_Nf(x) - f(x)|\\&\qquad \le \int_{-1/2}^{1/2}|f(x - t) - f(x)|F_N(t)\,dt .\end{aligned}$$

Over $|t| \le \delta$ this is at most $\varepsilon$, for the weights there add up to at most $1$. Over the rest the difference is at most $2M$ and the weight at most $\frac1{N\sin^2\pi\delta}$. Together we get at most $\varepsilon + \frac{2M}{N\sin^2\pi\delta}$. For large $N$ the second part is at most $\varepsilon$, and $N$ does not depend on $x$.
:::

Where did we use that the weight is not negative? In the first line. There we moved the absolute value inside, and $|F_N| = F_N$ still has the integral $1$. For $D_N$ with $N \ge 1$ the integral of the *absolute value* is larger than $1$, and it grows beyond all bounds with $N$.

::live ana-fourier/averages

::drills averages

## Nobody hides

:::atom ana.fourier.unique | The coefficients determine the function
Let $f$ and $g$ be continuous and periodic, and let $\hat f(n) = \hat g(n)$ for all whole numbers $n$, also the negative ones. Then $f = g$.
:::

:::pause
Prove it in two lines.
+++
The averages $\sigma_Nf$ and $\sigma_Ng$ are made from the shares only. So they are equal. The first tend to $f$, the second to $g$.
:::

:::recall guess
Yes, $f$ must be $0$. A proof needs a way back from the shares to the function. The averages of the partial sums are such a way. That the partial sums themselves come back was not shown, and we do not need it.
:::

There is another proof, and it uses no formula for the way back. It is a [detector][^peaks]. Suppose that $h$ is continuous and not $0$, with all shares $0$. The share of $\bar h$ at $n$ is the conjugate of the share of $h$ at $-n$. So the real and the imaginary part of $h$ have only shares $0$, too, and one of them is not $0$. Take this one: let $h$ be real. Then $h$ is perpendicular to *every* finite sum of waves. A shift only multiplies each share by a number. So after a shift and perhaps a change of the sign $h(0) > 0$. So $h$ is positive on some interval $|x| \le \delta$. Now build a finite sum of waves that is huge near $0$ and small elsewhere. For this take

$$p(x) = 1 + \cos2\pi x - \cos2\pi\delta .$$

[^peaks]: ![peaks]
  The functions $p$, $p^4$ and $p^8$ for $\delta = \frac18$. Between the two marks they are at least $1$. Outside, they stay between $-1$ and $1$.

:::pause
Let $\delta \le \frac14$. Where is $p \ge 1$? How large is $|p|$ elsewhere? Why is $p^k$ a finite sum of waves? And how does the proof end?
+++
For $|x| \le \delta$ we have $\cos2\pi x \ge \cos2\pi\delta$, so $p \ge 1$. For the other $x$ with $|x| \le \frac12$ we have $p < 1$, and $p \ge -\cos2\pi\delta \ge -1$. A product of two waves is a wave, so all powers of $p$ are finite sums of waves.

Now look at $\int hp^k$. Outside the interval it stays bounded for all $k$. On the interval nothing is negative. And as $p(0) > 1$ and $h(0) > 0$, there are numbers $q > 1$, $c > 0$ and $\eta > 0$ with $p \ge q$ and $h \ge c$ for $|x| \le \eta$. So this part of the integral is at least $2\eta c\,q^k$, and it grows beyond all bounds. For large $k$ the sum is positive. But it should be $0$.
:::

Both proofs show that the waves can point at a single place. The first does it with the weight $F_N$, the second with $p^k$.

::proofs two-proofs

::drills unique

## Everything is there

We had an inequality: the squares of the sizes of the shares have a sum of at most $\|f\|^2$. What was missing was what no wave sees. Now we know that there is nothing.

:::atom ana.fourier.parseval | Parseval's identity
Let $f$ and $g$ be continuous and periodic. Then $\|f - S_Nf\| \to 0$ for $N \to \infty$, and

$$\begin{aligned}\int_0^1|f(x)|^2\,dx &= \sum_n|\hat f(n)|^2,\\\int_0^1f(x)\overline{g(x)}\,dx &= \sum_n\hat f(n)\overline{\hat g(n)} ,\end{aligned}$$

where $n$ runs through all whole numbers, also the negative ones.
:::

:::pause
Fejér's theorem is about the averages $\sigma_Nf$. Why does it follow that $\|f - S_Nf\| \to 0$?
+++
$\sigma_Nf$ is one of the sums with frequencies up to $N$, and $S_Nf$ is the best of them in the mean. So $\|f - S_Nf\| \le \|f - \sigma_Nf\|$. The right side is at most the greatest value of $|f - \sigma_Nf|$, and this tends to $0$. The first identity follows, because $\|f - S_Nf\|^2 = \|f\|^2 - \sum_{|n| \le N}|\hat f(n)|^2$.

For the second one, $\sum_{|n| \le N}\hat f(n)\overline{\hat g(n)}$ is the integral of $S_Nf\,\bar g$. By the inequality of Cauchy and Schwarz it differs from the integral of $f\bar g$ by at most $\|f - S_Nf\| \cdot \|g\|$, and this tends to $0$. The sum of the sizes $|\hat f(n)||\hat g(n)|$ is finite, too, since $ab \le \frac12(a^2 + b^2)$.
:::

So a function and the list of its shares are two pictures of the same thing, with the same lengths and the same angles. For lists of numbers this is the theorem of Pythagoras, with infinitely many sides.

One can also use it to add up series. Take a [roof][^roof]: $f(x) = |x|$ for $|x| \le \frac12$, continued with period $1$. Its shares are $\hat f(0) = \frac14$ and $\hat f(n) = -\frac1{\pi^2n^2}$ for odd $n$, and $0$ for the other even $n$.

[^roof]: ![roof]
  The function (with corners) and the partial sum $S_1f(x) = \frac14 - \frac2{\pi^2}\cos2\pi x$ (red).

:::write odds proof | Fourth powers
Prove the formula for the shares. Then find $1 + \frac1{3^4} + \frac1{5^4} + \cdots$
+++ hint
As $f(-x) = f(x)$, the share is $2\int_0^{1/2}x\cos(2\pi nx)\,dx$. Integrate by parts.
+++
For $n \ne 0$ integration by parts gives

$$\begin{aligned}\hat f(n) &= -\frac2{2\pi n}\int_0^{1/2}\sin(2\pi nx)\,dx\\&= \frac{\cos\pi n - 1}{2\pi^2n^2} .\end{aligned}$$

(The term $x\sin(2\pi nx)$ is $0$ at both ends.) This is $-\frac1{\pi^2n^2}$ for odd $n$ and $0$ for even $n$. And $\hat f(0) = 2\int_0^{1/2}x\,dx = \frac14$.

The mean square is $2\int_0^{1/2}x^2\,dx = \frac1{12}$. So $\frac1{12} = \frac1{16} + 2\sum\frac1{\pi^4n^4}$, where $n$ runs through the odd numbers $1, 3, 5, \dots$ Hence the sum is $\frac{\pi^4}2 \cdot \frac1{48} = \frac{\pi^4}{96}$.
:::

::drills parseval

## Without slow waves

The detector can do more. Let $f$ be real and continuous with period $1$, and let it contain no slow waves: $\hat f(n) = 0$ for all $|n| \le N$. It need not be $0$ now. But if it is not $0$, it cannot be quiet either.

For $N = 0$ this is clear. The average is $0$, so $f$ is positive somewhere and negative somewhere. On a circle there are at least two changes of the sign.

:::pause
Let $f$ be not $0$, but $\hat f(n) = 0$ for $n = 0, 1, -1$. Suppose that $f$ changes its sign only twice in a round. Find a contradiction. (Look for a sum $q(x) = a + b\cos(2\pi x + \varphi)$ for which $fq$ is nowhere negative, but not $0$ everywhere.)
+++
Then $f$ is nowhere negative on one arc and nowhere positive on the other. Take a cosine wave with its crest in the middle of the first arc, and move it up or down until it is $0$ at the two ends of the arc. This is a sum $q$ of the waves $e_{-1}$, $e_0$ and $e_1$, and $fq$ is nowhere negative. But $f$ is perpendicular to $q$, so the integral of $fq$ is $0$. Hence $fq = 0$ everywhere. In a round $q$ is $0$ only at two points. So $f$ is $0$ at all others, and as it is continuous, $f = 0$. This is the contradiction.
:::

:::atom ana.waves.sign-changes | Without slow waves a function changes its sign often
Let $N \ge 0$ be a whole number. Let $f$ be real and continuous with period $1$, not the zero function, with $\hat f(n) = 0$ for all $|n| \le N$. Then there are points $x_1 < x_2 < \dots < x_{2N + 2} < x_1 + 1$ at which $f$ is not $0$ and has alternating signs.

The function $\cos(2\pi(N + 1)x)$ shows that $2N + 2$ cannot be replaced by a larger even number.
:::

The [proof](/atom/ana.waves.sign-changes.proof) goes in the same way. If there are too few changes of sign, one builds a sum of slow waves that changes its sign at the same places.

::drills signs

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "All measurements are $0$, so the function is $0$" needs a proof. For the powers on the half line it is false.
- For $N \ge 1$ the partial sum $S_Nf$ is an average with a weight that has negative parts. The averages of the partial sums have the weight $\frac1N|1 + e_1 + \dots + e_{N - 1}|^2$, which is never negative and crowds at $0$.
- A positive weight with the total $1$ that crowds at a point gives back every continuous function.
- So the shares determine a continuous function, and the squares of their sizes add up to the whole mean square.
- To show that a function without shares is $0$, build a detector: a finite sum of waves whose product with the function would have a positive integral, if the function were not $0$. But the shares say that this integral is $0$. For the changes of sign the product is even nowhere negative.
:::

The shares know everything about a continuous function. So they must also know how smooth it is. How does one see it? [What do the shares know about smoothness?](/read/dev.ana.fourier.smooth.same-waves-moved)

## Problems

:::write irrational proof | A single shift
Let $a$ be a real number, and let $f$ be continuous with period $1$, not $0$, with $f(x + a) = cf(x)$ for all $x$ and some number $c$.

1. Let $a$ be irrational. Show that $f$ is a multiple of one wave.
2. Which functions are possible for $a = \frac13$?
+++ hint
Compare the shares on both sides.
+++
The share of $e_n$ on the left is $e_n(a)\hat f(n)$. So $(e_n(a) - c)\hat f(n) = 0$ for all $n$. As $f \ne 0$, there is some $m$ with $\hat f(m) \ne 0$, since the shares determine $f$. Then $c = e_m(a)$.

1. If also $\hat f(n) \ne 0$, then $e_n(a) = e_m(a)$, so $e^{2\pi i(n - m)a} = 1$, and $(n - m)a$ is a whole number. For an irrational $a$ this means $n = m$. So $f$ and $\hat f(m)e_m$ have the same shares, and they are equal.
2. Now $(n - m)\frac13$ must be a whole number. So $c$ is one of the three numbers $1, e^{2\pi i/3}, e^{4\pi i/3}$, and $f$ contains only waves whose frequencies leave the same remainder when divided by $3$. Conversely each continuous $f$ of this kind has the property: both sides have the same shares.
:::

:::write egg proof | Four places on an egg
Let $\rho$ be a positive continuous function with period $1$. A point moves in the plane by the rule

$$z(x) = \int_0^x\rho(t)e^{2\pi it}\,dt .$$

So its direction turns evenly, once around while $x$ goes from $0$ to $1$, and its speed is $\rho(x)$. Where $\rho$ is large, the path is bent only a little.

1. When is the path closed, that is, $z(1) = z(0)$?
2. Let it be closed, and let $\rho$ not be constant. Show that there are four points $x_1 < x_2 < x_3 < x_4 < x_1 + 1$ at which $\rho$ is in turn larger and smaller than its average.
3. Conclude that along an egg the bending has at least two places where it is greatest among the points nearby, and two where it is least.
+++ hint
Which shares of $\rho$ are $0$?
+++
1. $z(1) = \int_0^1\rho(t)e_1(t)\,dt = \hat\rho(-1)$. So the path is closed exactly if $\hat\rho(-1) = 0$. As $\rho$ is real, this is the same as $\hat\rho(1) = 0$.
2. Let $f = \rho - \hat\rho(0)$. This is real, continuous and not $0$, and its shares at $0$, $1$ and $-1$ are $0$. By the theorem with $N = 1$ there are four points with alternating signs. Changing the numbering, we may begin with a positive one.
3. The direction at the time $x$ is the angle $2\pi x$, and the length of the way grows with the speed $\rho(x)$. So for a unit of length the direction turns by $\frac{2\pi}{\rho(x)}$, and the radius of the circle that fits best is $\frac{\rho(x)}{2\pi}$. Between $x_2$ and $x_4$ the function $\rho$ has a largest value. It is larger than the average, because of $x_3$, so it is not taken at the ends. In the same way there is a place between $x_4$ and $x_2 + 1$, and there are two places where $\rho$ is least among the points nearby. Where $\rho$ is greatest among the points nearby, the bending is least, and the other way round.
:::
