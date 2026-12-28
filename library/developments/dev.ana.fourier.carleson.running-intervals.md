---
id: dev.ana.fourier.carleson.running-intervals
title: Does the series converge at almost every point?
status: draft
commission: the reading "does-it-converge-almost-everywhere" of the inquiry "fourier-converge" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.carleson.running-intervals/checks/
mathematics: dev.ana.fourier.carleson.running-intervals/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

The Fourier series of a continuous function [can run away at a point](/read/dev.ana.fourier.divergence.half-of-a-small-sum). And if it can do so at one point, why not at many? Can it run away at so many points that they fill a set of positive length?

[About 1915][^lusin] Nikolai Lusin conjectured that it cannot. For fifty years nobody could prove it, and nobody found a counterexample. In 1966 Lennart Carleson gave the proof. It is one of the hard theorems of analysis, and the proof is long. But one can see in a few steps what exactly had to be proved, and why one single bound decides the question.

[^lusin]: In his dissertation, according to the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Luzin_problem). His conjecture was about all functions with an integrable square.

:::write guess line
Let $f_1, f_2, \dots$ be functions with values between $0$ and $1$ on an interval of length $1$. Let the areas under their graphs tend to $0$. Must there be a point $x$ at which $f_k(x)$ tends to $0$?
:::

## Almost every

What does it mean that something fails only at few points? One measure is the length. A set of real numbers has *length zero* if, for every $\varepsilon > 0$, it can be covered by intervals $I_1, I_2, \dots$ whose lengths have a sum of at most $\varepsilon$. A property holds at *almost every* point if the points where it fails form a set of length zero.

:::pause
Why do the fractions between $0$ and $1$ have the length zero, although there is one in every interval?
+++
One can put them in a row $q_1, q_2, q_3, \dots$. Cover $q_k$ by an interval of the length $\frac\varepsilon{2^k}$. The sum of all these lengths is $\varepsilon$.
:::

So "almost every" does not mean "all but finitely many". The exceptions may be infinitely many, and they may lie close to every point. But they cannot fill an interval.

The words fit well to waves. The share $\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx$ does not change if $f$ is changed on a set of length zero. So for functions that are only [integrable][^integrable] one cannot hope to get back the value at a given point. Almost every point is the most that one can ask for.

[^integrable]: On this page a function with the period $1$ is integrable if it is so [in the sense of Lebesgue](/read/dev.ana.measure.monotone.sorted-coins). This includes the continuous functions, and also those that are continuous but for finitely many jumps.

## The averages come back

Begin with the averages $\sigma_Nf$ of the partial sums. For continuous functions [they come back everywhere](/read/dev.ana.fourier.unique.invisible-to-powers). The reason was that $\sigma_Nf(x)$ is an average of values of $f$ near $x$, with a weight $F_N$ of total $1$ that is nowhere negative.

If $f$ is only integrable, the values near $x$ need not be close to $f(x)$. But at almost every point most of them are. More exactly, for almost every $x$

$$\frac1{2r}\int_{-r}^r|f(x + t) - f(x)|\,dt \to 0 \ \ (r \to 0) .$$

Such an $x$ is called a *Lebesgue point* of $f$. This is [Lebesgue's theorem on small averages](/atom/ana.lebesgue.differentiation), and we use it here without proof.

:::pause
Let $f(x) = 0$ for $x < 0$ and $f(x) = 1$ for $x \ge 0$, near $0$. Is $0$ a Lebesgue point? Is every point where $f$ is continuous one?
+++
At $0$ the average of $|f(t) - f(0)|$ is $\frac12$ for every small $r$, so $0$ is none. And this does not change if one gives $f(0)$ another value $c$: the average is then $\frac{|c| + |1 - c|}2 \ge \frac12$. Where $f$ is continuous, $|f(x + t) - f(x)|$ is small for all small $t$, and so is its average.
:::

:::atom ana.fourier-pointwise.fejer-lebesgue | The averages at almost every point
Let $f$ have the period $1$ and be integrable. Then $\sigma_Nf(x) \to f(x)$ for $N \to \infty$ at every Lebesgue point $x$ of $f$. So this holds for almost every $x$. In particular, if $\hat f(n) = 0$ for all $n$, then $f(x) = 0$ for almost every $x$.
:::

:::write rings proof | Rings that double
Prove that $\sigma_Nf(x) \to f(x)$ at a Lebesgue point $x$.
+++ hint
The weight is $F_N(t) = \frac1N\bigl|1 + e^{2\pi it} + \dots + e^{2\pi i(N - 1)t}\bigr|^2$. The sum has $N$ terms of the size $1$, so $F_N(t)$ is at most $N$, and $F_N(0) = N$. For $0 < t \le \frac12$ we have $F_N(t) = \frac1N\Bigl(\dfrac{\sin N\pi t}{\sin\pi t}\Bigr)^2$, and $\sin\pi t \ge 2t$, so it is also at most $\frac1{4Nt^2}$. Use the first bound for $t \le \frac1N$, and the second one between $\frac{2^k}N$ and $\frac{2^{k + 1}}N$.
+++
Let $\varphi(t) = |f(x + t) - f(x)| + |f(x - t) - f(x)|$. As $F_N$ is even and has the total $1$,

$$|\sigma_Nf(x) - f(x)| \le \int_0^{1/2}\varphi(t)F_N(t)\,dt .$$

Let $\varepsilon > 0$. As $x$ is a Lebesgue point, there is a $\delta \le \frac12$ with $\int_0^r\varphi \le \varepsilon r$ for all $r \le \delta$. Let $N > \frac1\delta$.

1. From $0$ to $\frac1N$ the integral is at most $N \cdot \frac\varepsilon N = \varepsilon$.
2. In the ring from $\frac{2^k}N$ to $\frac{2^{k + 1}}N$, as far as $t \le \delta$, the weight is at most $\frac N{4 \cdot 4^k}$. So the integral is at most

   $$\frac N{4 \cdot 4^k} \cdot \varepsilon\frac{2^{k + 1}}N = \frac\varepsilon{2 \cdot 2^k} .$$

   For all rings together this gives at most $\varepsilon$.

3. From $\delta$ to $\frac12$ it is at most $\frac1{4N\delta^2}\int_0^{1/2}\varphi$, and this tends to $0$ for $N \to \infty$.

So for large $N$ the difference is at most $3\varepsilon$.
:::

For the partial sums themselves this proof breaks down at once. Their weight $D_N$ has both signs, and the integral of $|D_N|$ grows without end.

::drills almost

## Good in the mean

For functions with an integrable square there is another kind of convergence that costs nothing. Let $\|f\|^2 = \int_0^1|f(x)|^2\,dx$. Then

$$\|S_Nf - f\| \to 0 \quad(N \to \infty) ,$$

because $S_Nf$ [is the best sum of its kind](/read/dev.ana.fourier.bessel.the-constant-stays), and [some finite sums of waves come as close as one likes][^dense].

[^dense]: That $S_Nf$ is the best sum follows from Pythagoras, for every function with an integrable square, since all the products that one needs are integrable. For a continuous $f$ the averages $\sigma_Nf$ do. For all functions with an integrable square see [here](/atom/ana.measure.continuous-dense).

It is tempting to stop here. If the whole error tends to $0$, it should tend to $0$ at almost every point.

:::pause
Before you read on: go back to your guess. Try to build functions with smaller and smaller areas that disturb every point again and again.
+++
Let an interval [run round the circle][^running]. The $k$th interval has the length $\frac1k$ and begins where the one before has ended. Let $f_k$ be $1$ on it and $0$ elsewhere. The area $\frac1k$ tends to $0$. But the sum $1 + \frac12 + \frac13 + \cdots$ [passes every bound](/read/dev.ana.series.blocks.over-the-edge). So the intervals go round again and again, and every point is hit infinitely often. It is also missed infinitely often. So $f_k(x)$ converges at *no* point $x$.
:::

[^running]: ![running]
  The first sixteen intervals, one below the other. Each begins where the one before has ended. What leaves on the right comes in again on the left.

:::recall guess
No. The functions can become small as a whole and still disturb every point again and again. A small set can be everywhere, one place after the other.
:::

::live ana-fourier/runner

So the partial sums could behave like this: a smaller and smaller error that runs round and never comes to rest at any point. To exclude it one has to look at all $N$ at the same time.

## The largest partial sum

For a point $x$ let

$$S^*f(x) = \sup_{N \ge 0}|S_Nf(x)| .$$

This is [the worst that ever happens at $x$][^largest]. It may be infinite. For the running intervals the corresponding function is $1$ everywhere, although each single $f_k$ is small as a whole. This is the difference that one has to control.

[^largest]: ![largest]
  Thin line: a function $f$ that is $1$ on an interval of the length $\frac14$ and $0$ elsewhere. Red line: the largest of the numbers $|S_Nf(x)|$ for $N \le 200$.

How does one say that $S^*f$ is not too large? We measure the length of a set always within one round, from $0$ to $1$. For a function $g \ge 0$ with the period $1$ and an integrable square, and for every $t > 0$, there is a simple rule: the points where $g(x) > t$ have at most the length $\frac{\|g\|^2}{t^2}$.

:::pause
Why?
+++
On this set $g^2$ is larger than $t^2$. So the integral of $g^2$ is at least $t^2$ times the length of the set.
:::

One asks for a rule of this form for $S^*f$, with the size of $f$ itself on the right side, and with one constant for all functions.

:::atom ana.fourier-mean.maximal | One bound is enough
Suppose there is a number $C$ such that for every $f$ with the period $1$ and an integrable square, and for every $t > 0$, the points of one round with $S^*f(x) > t$ have at most the length

$$\Bigl(\frac{C\|f\|}t\Bigr)^2 .$$

Then $S_Nf(x) \to f(x)$ at almost every $x$, for every such $f$.
:::

[It is even enough][^polynomials] to know this bound for finite sums of waves.

[^polynomials]: The bound then carries over to all $f$. See [the proof](/atom/ana.fourier-mean.maximal.proof), which holds for other exponents than $2$, too.

:::write bound proof | From the bound to the points
Prove this theorem.
+++ hint
Let $\Omega f(x)$ be the upper limit of $|S_Nf(x) - f(x)|$ for $N \to \infty$. It measures how badly the convergence fails at $x$. What is $\Omega u$ for a finite sum $u$ of waves? What is $\Omega(f - u)$?
+++
If $u$ is a finite sum of waves, then $S_Nu = u$ for all large $N$. So $\Omega f = \Omega(f - u)$: the failure does not notice $u$. And

$$\Omega(f - u) \le S^*(f - u) + |f - u| .$$

Let $t > 0$. Where $\Omega f(x) > t$, one of the two terms on the right is larger than $\frac t2$. By the bound and by the simple rule these points have at most the length

$$\Bigl(\frac{2C\|f - u\|}t\Bigr)^2 + \Bigl(\frac{2\|f - u\|}t\Bigr)^2 .$$

The left side, the set where $\Omega f > t$, does not depend on $u$. But $u$ can be chosen with $\|f - u\|$ as small as one likes. So this set has the length zero. Take $t = 1, \frac12, \frac13, \dots$. These are only countably many sets, and together they still have the length zero. Outside of them $\Omega f(x) = 0$.
:::

This is a pattern with three parts. There is an *easy case*, the finite sums, where nothing is to be shown. There is an *approximation*: every function is close to an easy one. And there is a *bound* that says that a small difference does only little harm, for all $N$ at once. The first two parts are cheap here. The third one is the theorem.

:::atom ana.fourier-mean.carleson | Carleson's theorem
Let $f$ have the period $1$ and an integrable square. Then $S_Nf(x) \to f(x)$ for almost every $x$. In particular this holds for every continuous $f$ with the period $1$.
:::

This is quoted here [without proof][^carleson]. All known proofs are long, and nearly all the work goes into a bound for $S^*f$. Richard Hunt showed in 1968 that it is enough if $|f|^p$ is integrable for some $p > 1$.

[^carleson]: L. Carleson, *On convergence and growth of partial sums of Fourier series*, Acta Mathematica 116 (1966), 135–157. A proof has been [written out for a computer](https://arxiv.org/abs/2609.31334) and checked by it.

::drills bound

## Why is it so hard?

For a single $N$ a bound is easy. Let $f$ be a finite sum of waves, and let $P$ be the operation that keeps the frequencies $n \ge 0$ and drops the others. As before let $e_n(x) = e^{2\pi inx}$.

:::pause
Write $S_Nf$ with the help of $P$ and of products with waves.
+++
Multiplying by $e_N$ moves all frequencies up by $N$. So $e_{-N}P(e_Nf)$ keeps the frequencies from $-N$ on. In the same way $e_{N + 1}P(e_{-N - 1}f)$ keeps those from $N + 1$ on. Hence

$$S_Nf = e_{-N}P(e_Nf) - e_{N + 1}P(e_{-N - 1}f) .$$
:::

Multiplying by a wave does not change the size at any point. So every cut, for every $N$, is the difference of two copies of one and the same operation $P$, each of them turned by waves. Whatever bound holds for $P$ in the mean holds with twice the constant for every $S_N$. For squares there is nothing to prove, since $P$ only leaves out shares. [For the other exponents][^riesz] $p$ with $1 < p < \infty$ the bound for $P$ is a theorem of Marcel Riesz. Finite sums of waves come as close as one likes to every $f$ for which $|f|^p$ is integrable. So $P$, the formula for $S_N$ and the bound carry over to all these $f$, and the partial sums converge in the mean of the power $p$.

[^riesz]: [The conjugate function](/atom/ana.hardy.conjugate). The operation $P$ is the conjugate function in another form.

But in $S^*f(x)$ the worst $N$ may be another one at every point $x$. So the turn $e_N$ is another one at every point, too, and it no longer drops out. One has to control all choices $N(x)$ together, however wild they are. This is the hard part.

:::pause
For $p = 1$ even the mean does not work. The weights $F_M$ satisfy $\int_0^1|F_M| = 1$. What does $S_NF_M$ tend to for $M \to \infty$? Why is this bad?
+++
The shares of $F_M$ are $1 - \frac{|n|}M$ for $|n| < M$. For fixed $N$ and $M \to \infty$ those with $|n| \le N$ tend to $1$. So $S_NF_M$ tends to $D_N = \sum_{|n| \le N}e_n$, uniformly. But the integral of $|D_N|$ is [at least $\frac4{\pi^2}\bigl(1 + \dots + \frac1N\bigr)$](/read/dev.ana.fourier.divergence.half-of-a-small-sum). So $S_N$ can make a function of the total size $1$ as large in the mean as one likes, if $N$ is large.
:::

And indeed the theorem is false for functions that are only integrable. Andrei Kolmogorov found one whose Fourier series diverges at almost every point (1923), and one for which it diverges at every point (1926). We quote this, too. The averages $\sigma_N$ come back almost everywhere even for these functions.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Almost every" is a statement about length. The exceptions may be infinitely many and lie everywhere.
- Small in the mean does not say that it is small at a single point in the end. Think of the interval that runs round.
- To prove convergence at almost every point: an easy case, an approximation, and a bound for the *largest* member of the sequence.
- If something fails, ask what the failure does not notice. Take this away first.
- Say clearly what is proved and what is quoted.
:::

If two integrable functions agree near a point, the difference of their partial sums tends to $0$ there. A jump leaves a trace that never goes away, and a small function can have a large partial sum. And yet for every function with an integrable square everything ends well at almost every point.

## Problems

:::write subsequence proof | Hurry up
Let $f$ have the period $1$ and an integrable square.

1. Let $g_1, g_2, \dots$ be functions with the period $1$, with integrable squares and $\sum_k\|g_k\|^2 < \infty$. Show that $g_k(x) \to 0$ for almost every $x$.
2. Conclude, without Carleson's theorem, that there are $N_1 < N_2 < \cdots$ with $S_{N_k}f(x) \to f(x)$ for almost every $x$.
3. Find such numbers $k_1 < k_2 < \cdots$ for the running intervals $f_k$ of this page.
4. Does the second part prove that $S_Nf(x) \to f(x)$ for almost every $x$?
+++ hint
For the first part fix $t > 0$. How long is the set of all $x$ with $|g_k(x)| > t$ for at least one $k \ge m$?
+++
1. Let $t > 0$. By the simple rule, the points with $|g_k(x)| > t$ have at most the length $\frac{\|g_k\|^2}{t^2}$. So the points at which this happens for at least one $k \ge m$ have at most the length $\frac1{t^2}\sum_{k \ge m}\|g_k\|^2$. This tends to $0$ for $m \to \infty$. So the points at which it happens for infinitely many $k$ have the length zero. Take $t = 1, \frac12, \frac13, \dots$ and put these sets together. Outside of them $g_k(x) \to 0$.
2. As $\|S_Nf - f\| \to 0$, we can choose $N_1 < N_2 < \cdots$ with $\|S_{N_k}f - f\|^2 \le 2^{-k}$. Use the first part for $g_k = S_{N_k}f - f$.
3. Here $\|f_k\|^2 = \frac1k$. With $k_j = 2^j$ the sum is finite. So $f_{2^j}(x) \to 0$ for almost every $x$.
4. No. For the running intervals the numbers $f_{2^j}(x)$ behave well, and the whole sequence does not. The numbers $N_k$ depend on $f$, and nothing is said about the $N$ between them.
:::

:::write coins proof | Signs by coins
The series $1 + \frac12 + \frac13 + \cdots$ diverges, and $1 - \frac12 + \frac13 - \cdots$ converges. What if a coin decides about each sign?

Let $a_1, a_2, \dots$ be real numbers with $\sum a_k^2 < \infty$. Let $r_1, r_2, \dots$ be independent, each of them $1$ or $-1$ with the chance $\frac12$. Let $s_n = r_1a_1 + \dots + r_na_n$.

1. Show that the mean value of $s_n^2$ is $a_1^2 + \dots + a_n^2$.
2. Let $t > 0$. Show that the chance that at least one of $|s_1|, \dots, |s_m|$ is larger than $t$ is at most $\frac1{t^2}(a_1^2 + \dots + a_m^2)$.
3. Conclude that the series $\sum r_ka_k$ converges with the chance $1$.
4. Where are the three parts of the pattern of this page?
+++ hint
For the second part sort the cases by the *first* $n$ with $|s_n| > t$. In each of these cases compare $s_m^2$ with $s_n^2$. What is the mean of the product $s_n(s_m - s_n)$ over such a case?
+++
1. Expand the square. The products $r_jr_k$ with $j \ne k$ have the mean $0$, and $r_k^2 = 1$.
2. Let $A_n$ be the event that $n$ is the first number with $|s_n| > t$. These events exclude each other. We write $s_m^2 \ge s_n^2 + 2s_n(s_m - s_n)$. Whether $A_n$ happens, and how large $s_n$ is, depends only on the first $n$ coins. The difference $s_m - s_n$ depends only on the later ones and has the mean $0$. So over the event $A_n$ the product has the mean $0$, and the part of the mean of $s_m^2$ that comes from $A_n$ is at least the part of $s_n^2$. This is at least $t^2$ times the chance of $A_n$. Add over all $n \le m$: the mean of $s_m^2$ is at least $t^2$ times the chance that some $A_n$ happens.
3. Use the second part for the coins after the $n$th one, and let $m \to \infty$. The chance that $|s_k - s_n| > t$ for some $k > n$ is at most $\frac1{t^2}\sum_{k > n}a_k^2$. This tends to $0$ for $n \to \infty$. If $s_1, s_2, \dots$ does not converge, there is a $t$ of the form $\frac1j$ such that for every $n$ there is a $k > n$ with $|s_k - s_n| > t$. For each such $t$ this has the chance $0$. So the sequence converges with the chance $1$. In particular $\pm1 \pm \frac12 \pm \frac13 \pm \cdots$ converges with the chance $1$.
4. The easy case are the finite sums, the series that end. The approximation is that $\sum_{k > n}a_k^2$ is small for large $n$. The bound is the second part: it controls the *largest* of the sums, and not only the last one, by the size of the whole. Here it has a proof of a few lines, because the coins are independent. The waves $e_1, e_2, \dots$ are perpendicular but not independent, and so the bound for them is much harder.
:::
