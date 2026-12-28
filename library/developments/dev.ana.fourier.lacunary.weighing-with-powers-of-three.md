---
id: dev.ana.fourier.lacunary.weighing-with-powers-of-three
title: What if most frequencies are missing?
status: draft
commission: the reading "what-if-most-frequencies-missing" of the inquiry "fourier-converge" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.lacunary.weighing-with-powers-of-three/checks/
mathematics: dev.ana.fourier.lacunary.weighing-with-powers-of-three/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

You have a balance with two pans and three weights, of $1$, $3$ and $9$ grams. A weight may lie in the pan with the goods, or in the other pan, or stay in the box. To weigh $5$ grams, put $9$ on one side, and $3$ and $1$ to the goods: $5 = 9 - 3 - 1$.

With these three weights one can weigh every whole number from $1$ to $13$, and each in only one way.

What has this to do with waves? Take the frequencies $1, 3, 9, 27, \dots$ and give the waves $e_1, e_3, e_9, e_{27}, \dots$ the shares

$$1, \quad \frac12, \quad \frac13, \quad \frac14, \quad \dots$$

and all other waves the share $0$. (Here $e_n(x) = e^{2\pi inx}$.) The squares of these numbers have a finite sum, [as they must for a continuous function](/read/dev.ana.fourier.bessel.the-constant-stays). The balance shows that nevertheless there is no continuous function with these shares.

:::write guess line
[The partial sums of a continuous function can be unbounded at a point.](/read/dev.ana.fourier.divergence.half-of-a-small-sum) Our example was made of blocks of neighbouring frequencies. If the frequencies have large gaps, do you expect more freedom or less?
:::

## Multiply instead of adding

Look at the product

$$\begin{aligned}R(x) = {}&(1 + \cos2\pi x)\\&\cdot(1 + \cos6\pi x)\\&\cdot(1 + \cos18\pi x) .\end{aligned}$$

Each factor is $1 + \frac12e_\lambda + \frac12e_{-\lambda}$, with $\lambda = 1$, $3$ or $9$.

:::pause
Multiply out. Which frequencies occur? What is the share of $e_5$? And that of $e_0$?
+++
From each factor one takes $1$, or $\frac12e_\lambda$, or $\frac12e_{-\lambda}$. The frequencies add up. So one gets the $27$ sums $\pm1 \pm 3 \pm 9$, where each weight may also be left out. These are the numbers that one can weigh, from $-13$ to $13$, and each occurs exactly once. The share of $e_5$ belongs to $9 - 3 - 1$. It uses all three weights, so it is $\frac18$. For $e_0$ one uses no weight, and the share is $1$.
:::

So [the shares of $R$][^bars] can simply be read off. The share of $e_n$ is $\frac12$ to the power of the number of weights that one needs for $n$. In particular the shares of $e_1$, $e_3$ and $e_9$ are $\frac12$.

[^bars]: ![bars]
  Above, the function $R$ on one round. Below, its shares for the frequencies from $-13$ to $13$. The largest is $1$, for the frequency $0$.

And $R$ has another property that one does not see in the shares: it is never negative, because each factor is not. Its integral is the share of $e_0$, which is $1$. So $R$ is a [weight for an average](/read/dev.ana.fourier.unique.invisible-to-powers).

Now turn the waves. Let $u_1, \dots, u_m$ be complex numbers with $|u_k| \le 1$, and take the factors $1 + \operatorname{Re}(u_ke_{\lambda_k})$. They are still not negative.

:::atom ana.fourier-pointwise.riesz-products | Riesz products
Let $1 \le \lambda_1 < \lambda_2 < \dots < \lambda_m$ be whole numbers with $\lambda_{k + 1} \ge 3\lambda_k$ for all $k < m$, and let $u_1, \dots, u_m$ be complex numbers with $|u_k| \le 1$. Let

$$R(x) = \prod_{k = 1}^m\bigl(1 + \operatorname{Re}(u_ke^{2\pi i\lambda_kx})\bigr) .$$

Then $R(x) \ge 0$ for all $x$, the integral of $R$ over one period is $1$, and $\hat R(\lambda_k) = \dfrac{u_k}2$ for all $k$.
:::

:::write unique proof | Only one way to weigh
Show that for such $\lambda_k$ different choices of the signs $\varepsilon_k$ from $-1, 0, 1$ give different sums $\varepsilon_1\lambda_1 + \dots + \varepsilon_m\lambda_m$. Conclude the formula for $\hat R(\lambda_k)$.
+++ hint
How large are all weights together that are smaller than $\lambda_k$?
+++
We have $\lambda_{k - 1} \le \frac{\lambda_k}3$, $\lambda_{k - 2} \le \frac{\lambda_k}9$, and so on. So all smaller weights together are less than $\lambda_k(\frac13 + \frac19 + \cdots) = \frac{\lambda_k}2$. Let two different choices give the same sum, and let $k$ be the largest place where they differ. At this place the sums differ by at least $\lambda_k$. The smaller weights can change each of the two sums by less than $\frac{\lambda_k}2$ in size, so together by less than $\lambda_k$. This is a contradiction.

So the only way to get the frequency $\lambda_k$ is to take $\frac{u_k}2e_{\lambda_k}$ from the $k$th factor and $1$ from all others.
:::

::live ana-fourier/balance

::drills weigh

## A detector for all at once

Let $f$ be a finite sum of waves with the frequencies $\lambda_k$ only, $f = \sum c_ke_{\lambda_k}$, and let $|f| \le M$ everywhere. We want to know how large the $c_k$ can be, all together.

Each single $|c_k|$ is at most $M$. To feel all of them at once, take a Riesz product whose directions $u_k$ are those of the $c_k$.

:::pause
Let $|u_k| = 1$ and $c_k\overline{u_k} = |c_k|$. What is $\displaystyle\int_0^1f(x)R(x)\,dx$? How large can it be at most? ($R$ is real, so it is the same as with $\overline R$.)
+++
Only equal frequencies count: $\int_0^1f\overline R = \sum c_k\overline{\hat R(\lambda_k)} = \frac12\sum c_k\overline{u_k} = \frac12\sum|c_k|$. On the other hand it is an average of the values of $f$ with the positive weight $R$ of total $1$. So it is at most $M$. Together

$$\sum|c_k| \le 2M .$$
:::

The sum of *all* sizes is bounded by twice the largest value. For general sums of waves nothing like this holds. We needed that one positive weight can point in all the directions $u_k$ at once, whatever they are. This is possible because the frequencies do not disturb each other.

The same holds for infinitely many frequencies.

:::atom ana.fourier-pointwise.lacunary | Large gaps leave no room
For every real number $q > 1$ there is a number $C$ with the following property. Let $\lambda_1, \lambda_2, \dots$ be positive whole numbers with $\lambda_{k + 1} \ge q\lambda_k$ for all $k$. Let $f$ be continuous with the period $1$, with $\hat f(n) = 0$ for every whole number $n$ that is not one of the $\lambda_k$. Then

$$\sum_{k \ge 1}|\hat f(\lambda_k)| \le C\max_x|f(x)| .$$

So the Fourier series of $f$ converges to $f$ uniformly.
:::

:::write sidon proof | From finite to infinite
Prove this for $q \ge 3$, with $C = 2$.
+++ hint
A continuous $f$ is not a finite sum. [Which finite sums are close to it, and not larger?](/read/dev.ana.fourier.unique.invisible-to-powers)
+++
Let $|f| \le M$. The average $\sigma_Nf$ of the partial sums is a finite sum of waves. It uses only the frequencies $\lambda_k < N$, with the coefficients $\bigl(1 - \frac{\lambda_k}N\bigr)\hat f(\lambda_k)$. And $|\sigma_Nf| \le M$, because it is an average of values of $f$ with a positive weight. So for every $m$ and every $N > \lambda_m$

$$\sum_{k \le m}\Bigl(1 - \frac{\lambda_k}N\Bigr)|\hat f(\lambda_k)| \le 2M .$$

Let $N$ tend to infinity. Then $\sum_{k \le m}|\hat f(\lambda_k)| \le 2M$, for every $m$. So the whole sum is at most $2M$.
:::

For a smaller $q$, such as $2$ or $\frac{11}{10}$, divide the frequencies into classes: take only every $r$th one. If $r$ is large, the gaps in each class are as large as one likes. One must take care that the products for one class do not feel the other classes. [This can be done](/atom/ana.fourier-pointwise.lacunary.proof), and $C$ is then $2r$.

:::recall guess
Less. The shares $1, \frac12, \frac13, \dots$ have an infinite sum. So no continuous function has them at the frequencies $1, 3, 9, \dots$ and no others. With large gaps nothing can go wrong with the convergence, but one also has fewer functions. What cannot be hidden cannot exist.
:::

::drills detect

## Not smooth

So the series of such a function converges very well. Does this mean that the function is smooth? It is tempting: few waves, large gaps, a finite sum.

:::pause
Take $f = \sum_{k \ge 0}2^{-k}e_{2^k}$. Is $f$ continuous? Can it have [a continuous derivative](/read/dev.ana.fourier.smooth.same-waves-moved)?
+++
It is continuous, because $\sum2^{-k}$ is finite. If it had a continuous derivative, then $n\hat f(n)$ would tend to $0$. But for $n = 2^k$ this is $2^k \cdot 2^{-k} = 1$. So it has none.
:::

The waves [do not become quiet][^rough]. Each new wave is half as high as the one before, but twice as fast, so it is equally steep. Whether a function is smooth depends on how fast the shares fall compared with the frequencies. Gaps do not help.

[^rough]: ![rough]
  The real part of $f$, the sum of all $2^{-k}\cos(2\pi2^kx)$, drawn with ten waves.

## If the averages converge

There is a second way to see what gaps do. It needs no function, only numbers.

Let $a_0 + a_1 + a_2 + \cdots$ be a series in which only the terms $a_{n_1}, a_{n_2}, \dots$ are not $0$, with $n_{j + 1} \ge qn_j$ and $q > 1$. The partial sums $s_n$ change only at the places $n_j$. In between they repeat themselves, and for a long time. So a partial sum that is far from the average would drag the average with it.

:::pause
Let the averages $\frac1N(s_0 + \dots + s_{N - 1})$ tend to $s$. From $n_j$ to $n_{j + 1} - 1$ all partial sums are equal to $s_{n_j}$. Let $n_j > 0$. Compare the averages for $N = n_j$ and for $N = n_{j + 1}$, and show that $s_{n_j} \to s$.
+++
Let the sum of the first $N$ partial sums be $N(s + \varepsilon_N)$ with $\varepsilon_N \to 0$. Between $n_j$ and $n_{j + 1}$ there are $n_{j + 1} - n_j$ equal terms. So

$$\begin{aligned}&(n_{j + 1} - n_j)(s_{n_j} - s)\\&\quad= n_{j + 1}\varepsilon_{n_{j + 1}} - n_j\varepsilon_{n_j} .\end{aligned}$$

As $n_{j + 1} - n_j \ge (1 - \frac1q)n_{j + 1}$, we get $|s_{n_j} - s| \le \frac q{q - 1}\bigl(|\varepsilon_{n_{j + 1}}| + |\varepsilon_{n_j}|\bigr)$, and this tends to $0$.
:::

:::atom ana.tauberian.gaps | Long repetitions
Let $0 \le n_1 < n_2 < \cdots$ be whole numbers and $q > 1$ with $n_{j + 1} \ge qn_j$ for all $j$. Let $a_n = 0$ for all $n$ that are not among the $n_j$. If the averages of the partial sums of $\sum a_n$ tend to $s$, then the series converges to $s$.
:::

For waves this says: let the frequencies of $f$ have large gaps. If the averages $\sigma_Nf(x)$ converge at a single point, the partial sums $S_Nf(x)$ converge there, too, and to the same limit. Usually averages converge [much more easily](/read/dev.ana.tauberian.methods.doubling-for-ever) than sums.

::drills gaps

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A product of simple positive factors can have shares that one reads off at once, if no two ways of choosing give the same frequency.
- To bound many numbers at once, build one positive weight that points in all their directions.
- With large gaps between the frequencies, the sum of the sizes of all shares is bounded by a multiple of the largest value.
- Gaps say nothing about smoothness.
- If something repeats itself for a long time, its average knows it.
:::

Blocks of neighbours can do harm at a point, and gaps do no harm at all. What about a usual function, with all its frequencies, at a usual point? [Does the series converge at almost every point?](/read/dev.ana.fourier.carleson.running-intervals)

## Problems

:::write signs proof | The same shares, close together
Let $P_0 = Q_0 = 1$, and for $k \ge 0$ let

$$\begin{aligned}P_{k + 1} &= P_k + e_{2^k}Q_k,\\Q_{k + 1} &= P_k - e_{2^k}Q_k .\end{aligned}$$

1. Show that $P_k$ is a sum $\sum\pm e_n$ over $n = 0, 1, \dots, 2^k - 1$, with certain signs.
2. Show that $|P_k|^2 + |Q_k|^2 = 2^{k + 1}$ at every point.
3. Let $m = 2^k$. Compare the largest value of $|P_k|$ with the sum of the sizes of its shares. What is the largest value of $\bigl|\sum_{j < m}\pm e_{3^j}\bigr|$ at least, for any signs?
+++ hint
For the second part use $|a + b|^2 + |a - b|^2 = 2|a|^2 + 2|b|^2$.
+++
1. This holds for $k = 0$, and also for $Q_0$. If $P_k$ and $Q_k$ are such sums, then $e_{2^k}Q_k$ uses the frequencies from $2^k$ to $2^{k + 1} - 1$, each once. So $P_{k + 1}$ and $Q_{k + 1}$ are such sums, too.
2. For $k = 0$ both sides are $2$. As $|e_{2^k}| = 1$, we get $|P_{k + 1}|^2 + |Q_{k + 1}|^2 = 2|P_k|^2 + 2|Q_k|^2$.
3. So $|P_k| \le \sqrt{2m}$ everywhere, although $m$ waves of the size $1$ are added. The sum of the sizes of the shares is $m$. For $m = 1024$ the largest value is at most $46$. With the frequencies $3^j$ and any signs the theorem gives $m \le 2\max|f|$, so the largest value is at least $\frac m2 = 512$. For neighbouring frequencies one can choose the signs so that the sum is never larger than $\sqrt{2m}$. For the powers of three every choice reaches at least $\frac m2$ somewhere.
:::

:::write boxes proof | How many weights?
Let $A$ be a set of $m$ positive whole numbers. Call $A$ a *good set of weights* if all $3^m$ sums $\sum_{a \in A}\varepsilon_aa$ with $\varepsilon_a$ from $-1, 0, 1$ are different.

1. Show that $\sum_{a \in A}|c_a| \le 2\max|f|$ for every $f = \sum_{a \in A}c_ae_a$, if $A$ is a good set.
2. Let $A$ be a good set, and let all its numbers be at most $n$. Show that $3^m \le 2mn + 1$.
3. Is $\{3, 5, 6, 7\}$ a good set? Find a good set with three numbers in which some number is less than twice the one before.
+++ hint
In the first part the proof for large gaps used only one property of the $\lambda_k$. In the second part ask between which bounds all the sums lie.
+++
1. Take $R = \prod_{a \in A}(1 + \operatorname{Re}(u_ae_a))$ with the directions $u_a$ of the $c_a$. It is not negative. As the sums are different, the frequency $0$ occurs only for the choice $\varepsilon = 0$, so the integral is $1$. And the frequency $a$ occurs only once, with the coefficient $\frac{u_a}2$. The rest is as before.
2. The sums are whole numbers between $-mn$ and $mn$. There are $2mn + 1$ such numbers, and the $3^m$ sums are different. For $m \ge 1$ this gives $m \le \log_3n + \log_3(2m + 1)$. So a good set in the numbers up to $n$ has at most $\log_3n$ elements and a few more: as $m$ is at most a multiple of $\ln n$ for $n \ge 2$, the second term is at most of the size of $\ln\ln n$ for large $n$. Good sets are thin, even if they do not have large gaps everywhere.
3. No. There are $3^4 = 81$ choices, but the sums lie between $-21$ and $21$, so there are at most $43$ different ones. A good set is $\{1, 6, 9\}$. If two choices give the same sum, their difference is $a + 6b + 9c = 0$ with $a$, $b$, $c$ between $-2$ and $2$. So $3$ divides $a$, and $a = 0$. Then $2b + 3c = 0$, so $3$ divides $b$, and $b = c = 0$. The two choices are the same. And $9 < 2 \cdot 6$.
:::
