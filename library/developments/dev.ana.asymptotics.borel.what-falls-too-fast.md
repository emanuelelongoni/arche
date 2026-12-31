---
id: dev.ana.asymptotics.borel.what-falls-too-fast
title: What does an expansion know about its function?
status: draft
commission: the reading "what-it-forgets" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.borel.what-falls-too-fast/checks/
mathematics: dev.ana.asymptotics.borel.what-falls-too-fast/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Here are two functions:
$$F(\lambda) = \frac1{\lambda + 1} \qquad\text{and}\qquad G(\lambda) = \frac1{\lambda + 1} + e^{-\lambda} .$$
They are different at every place. At $\lambda = 5$ the second is larger by four per cent.

Now expand both for large $\lambda$ in powers of $\frac1\lambda$. The first gives $\frac1\lambda - \frac1{\lambda^2} + \frac1{\lambda^3} - \cdots$. The second gives the same, *with every one of its infinitely many coefficients*.

:::write guess line
How can infinitely many numbers fail to tell two functions apart? What is it that they do not see?
:::

## The coefficients can be found

Recall what [an expansion][^before] promises. $F(\lambda) \sim \sum_{k \ge 0}c_k\lambda^{-k}$ means: for every $N$ the difference between $F(\lambda)$ and the terms with $k < N$ is at most a constant times $\lambda^{-N}$, for all large $\lambda$.

[^before]: There the first terms of a divergent series calculate an integral very well. [Can a series that converges nowhere calculate a number?](/read/dev.ana.asymptotics.watson.stop-in-time)

:::write unique proof | One after the other
Show that a function can have only one such expansion: compute $c_0$, then $c_1$, and so on, as limits.
+++ hint
What does the promise say for $N = 1$? What happens if you subtract $c_0$ and multiply by $\lambda$?
+++
For $N = 1$ it says $|F(\lambda) - c_0| \le \frac C\lambda$, so $c_0 = \lim F(\lambda)$. If $c_0, \dots, c_{k - 1}$ are known, use $N = k + 1$:
$$\Bigl|\lambda^k\Bigl(F(\lambda) - \sum_{j < k}c_j\lambda^{-j}\Bigr) - c_k\Bigr| \le \frac C\lambda .$$
So $c_k$ is the limit of $\lambda^k\bigl(F(\lambda) - \sum_{j < k}c_j\lambda^{-j}\bigr)$. Each coefficient is determined by $F$ and the ones before it.
:::

The function knows its coefficients. The way back is the problem.

:::pause blind
Compute the coefficients of $e^{-\lambda}$ in this way.
+++
$\lambda^ke^{-\lambda} \to 0$ for every $k$. So $c_0 = 0$, then $c_1 = 0$, and all the others. The expansion of $e^{-\lambda}$ is $0 + 0 + 0 + \cdots$
:::

:::recall guess
This was your thought about what the coefficients do not see. Compare:
:::

An expansion in powers measures with the powers of $\frac1\lambda$. What is smaller than each of them counts as nothing. Such a function is called *flat* at infinity. The coefficients of $F$ are those of $F + (\text{flat})$, and conversely two functions with the same coefficients differ by a flat one.

You may know the same thing at another place. With $x = \frac1\lambda$ the function $e^{-\lambda}$ becomes $e^{-1/x}$ for $x > 0$. Give it the value $0$ for $x \le 0$. Then [all its derivatives at $0$ are $0$][^smooth]. [A Taylor series does not see it either](/read/dev.ana.deriv.taylor.wandering-centre): there the example is $e^{-1/x^2}$.

[^smooth]: For $x > 0$ each derivative is a polynomial in $\frac1x$ times $e^{-1/x}$, as one sees by differentiating again and again. Also after division by $x$ this tends to $0$ for $x \to 0$. So if a derivative has the value $0$ at $0$, the next one exists there and is $0$ too.

::drills flat

## What one may do with expansions

Let $F(\lambda) \sim \sum c_k\lambda^{-k}$ and $G(\lambda) \sim \sum d_k\lambda^{-k}$. The sum $F + G$ has the coefficients $c_k + d_k$. And the product?

:::pause product
Which coefficient has $\frac1{\lambda^2}$ in $F \cdot G$? Why may one multiply as if the series were polynomials?
+++
$c_0d_2 + c_1d_1 + c_2d_0$. For a given $N$ write $F = P + O(\lambda^{-N})$ and $G = Q + O(\lambda^{-N})$ with polynomials $P, Q$ in $\frac1\lambda$. Then $FG = PQ + O(\lambda^{-N})$, because $P$, $Q$ and the errors are bounded for large $\lambda$. So only finitely many terms are ever multiplied.
:::

Integration is harmless too. If $F$ is continuous and $c_0 = c_1 = 0$, then
$$\int_\lambda^\infty F(s)\,ds \sim \sum_{k \ge 2}\frac{c_k}{k - 1}\,\lambda^{1 - k} ,$$
because for $N \ge 2$ an error of at most $Cs^{-N}$ integrates to at most $\frac C{N - 1}\lambda^{1 - N}$. (Without $c_0 = c_1 = 0$ this can fail: for $F(s) = \frac1s$ the integral is infinite.)

And differentiation?

:::write tremble proof | A small function that trembles
Let $F(\lambda) = e^{-\lambda}\sin(e^\lambda)$. What is its expansion? What does $F'$ do for large $\lambda$?
+++ hint
$|\sin| \le 1$. For $F'$ look at the places where $e^\lambda$ is a multiple of $2\pi$.
+++
As $|F(\lambda)| \le e^{-\lambda}$, all coefficients are $0$. If one might differentiate term by term, $F'$ would tend to $0$. But
$$F'(\lambda) = \cos(e^\lambda) - e^{-\lambda}\sin(e^\lambda) .$$
At $\lambda = \ln(2\pi m)$ this is $1$, for every whole number $m \ge 1$. The function is tiny, but it trembles faster and faster.
:::

:::atom ana.asymptotics.false-derivative | Not true
If $F$ is infinitely often differentiable and $F(\lambda) \sim \sum c_k\lambda^{-k}$, then $F'(\lambda) \sim \sum(-k)c_k\lambda^{-k - 1}$.
:::

It *is* true if one knows from elsewhere that $F'$ has an expansion in powers of $\frac1\lambda$ at all. Let $F'(s) = d_0 + \frac{d_1}s + O(s^{-2})$ be continuous. Integrate from $\lambda$ to $2\lambda$: $F(2\lambda) - F(\lambda) = d_0\lambda + d_1\ln2 + O(\lambda^{-1})$. The left side tends to $c_0 - c_0 = 0$. So $d_0 = 0$, and then $d_1 = 0$. Now one may integrate the expansion of $F'$ from $\lambda$ to $\infty$ and compare it with $c_0 - F(\lambda)$. But without such knowledge a function can be smaller than every power, and its derivative need not even tend to $0$.

::drills rules

## Can every list occur?

We have $\sum(-1)^kk!\,\lambda^{-k-1}$ as an expansion, although its coefficients grow fast. How fast may they grow? Is there a function with
$$F(\lambda) \sim 1 + \frac{10}\lambda + \frac{10^{10}}{\lambda^2} + \frac{10^{100}}{\lambda^3} + \cdots ?$$

Adding all terms is hopeless if the series diverges. But nobody asks us to add them all.

:::pause late
At a given $\lambda$, which terms of $\sum c_k\lambda^{-k}$ would you rather leave out for the moment? What could you do with them later?
+++
Those that are still large at this $\lambda$, except the constant $c_0$. For each fixed $k \ge 1$ the term $c_k\lambda^{-k}$ becomes small in the end, however large $c_k$ is. So *let it begin only when it has become small*. And let the places where the terms begin tend to infinity. Then at every place only finitely many terms are at work, and in the long run each one is.
:::

This is the whole idea, and it is Émile Borel's. If one switches the terms on suddenly, the function can jump. With soft switches it stays smooth.

:::write switches proof | Let each term begin late
Let $\chi$ be an infinitely often differentiable function with $\chi(s) = 0$ for $s \le 1$, $\chi(s) = 1$ for $s \ge 2$, and values between $0$ and $1$. Put
$$F(\lambda) = \sum_{k \ge 0}c_k\lambda^{-k}\,\chi\Bigl(\frac\lambda{\rho_k}\Bigr) \qquad\text{with } \rho_k = k + 1 + 2^k|c_k| .$$
1. Why is this sum finite at every place, and infinitely often differentiable?
2. Show that for $k \ge 1$ the $k$th term has at most the size $2^{-k}\lambda^{-(k - 1)}$, for all $\lambda > 0$.
3. Conclude that $F(\lambda) \sim \sum c_k\lambda^{-k}$.
+++ hint
For 2: where the term is not $0$, we have $\lambda > \rho_k$. Exchange one factor $\frac1\lambda$ for $\frac1{\rho_k}$. For 3: which terms are fully switched on when $\lambda$ is large?
+++
1. The $k$th term is $0$ up to $\rho_k$, and $\rho_k > k$. So on an interval $(0, m)$ only terms with $k < m$ are not $0$. There $F$ is a finite sum of functions that are infinitely often differentiable.
2. The term is $0$ for $\lambda \le \rho_k$. For $\lambda > \rho_k \ge 2^k|c_k|$ it has at most the size $|c_k|\lambda^{-k} \le \frac{|c_k|}{\rho_k}\lambda^{-(k - 1)} \le 2^{-k}\lambda^{-(k - 1)}$.
3. Fix $N$. If $\lambda \ge 2\rho_k$ for all $k \le N$, the terms up to $N$ are switched on fully. So $F(\lambda)$ minus the terms with $k < N$ is $c_N\lambda^{-N}$ plus the later terms. By 2 these are together at most $\sum_{k > N}2^{-k}\lambda^{-(k - 1)} \le \lambda^{-N}$, since $k - 1 \ge N$ and $\lambda \ge 1$. So the difference is at most $(|c_N| + 1)\lambda^{-N}$.
:::

:::atom ana.asymptotics.borel | Every list of coefficients occurs
For every sequence $c_0, c_1, c_2, \dots$ of complex numbers there is an infinitely often differentiable function $F : (0, \infty) \to \mathbb C$ with
$$F(\lambda) \sim \sum_{k \ge 0}c_k\lambda^{-k} \qquad (\lambda \to \infty) .$$
:::

::live ana-large/late

A function $\chi$ like this can be made from $e^{-1/s}$, once more the function that no power sees. What was a nuisance before is now a tool: *because* the powers are blind to so much, there is room to repair every series.

So each list belongs to a function, and in fact to very many. A list of coefficients is less than a function. [For holomorphic functions near a point](/read/dev.ana.complex.identity.halving-each-time) it is not so. There the coefficients at one point decide everything nearby, and they cannot grow as they like.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A function determines its coefficients, one after the other, as limits.
- The coefficients determine the function only up to something flat, that is, smaller than every power.
- Add, multiply: yes. Integrate to infinity: yes, if $F$ is continuous and $c_0 = c_1 = 0$. Differentiate: only if the derivative is known to have an expansion.
- Every list of coefficients occurs. Let the term $k \ge 1$ begin, softly, only where it has at most the size $2^{-k}\lambda^{-(k - 1)}$, and let the places where the terms begin tend to infinity.
:::

## Problems

:::write logpower proof | Slower than exponential
Show that $e^{-\sqrt\lambda}$ and $\lambda^{-\ln\lambda}$ are flat as well. Which of the three functions $e^{-\lambda}$, $e^{-\sqrt\lambda}$, $\lambda^{-\ln\lambda}$ is the largest for large $\lambda$?
+++ hint
Write everything as $e$ to some power, with $s = \ln\lambda$.
+++
$\lambda^ke^{-\sqrt\lambda} = e^{k\ln\lambda - \sqrt\lambda}$, and $\sqrt\lambda$ grows faster than $k\ln\lambda$. So this tends to $0$ for every $k$. And $\lambda^k\lambda^{-\ln\lambda} = e^{(k - \ln\lambda)\ln\lambda}$, where the exponent tends to $-\infty$. With $s = \ln\lambda$ the three exponents are $-e^s$, $-e^{s/2}$ and $-s^2$. So $\lambda^{-\ln\lambda}$ is the largest in the end. There are flat functions of very different sizes, and an expansion sees none of them.
:::

:::write many proof | One equation, one expansion, many solutions
Look at $y' + y = \frac1\lambda$ for $\lambda > 0$. Suppose that a solution and its derivative have expansions in powers of $\frac1\lambda$. Find all coefficients. Then show that *every* solution has this same expansion.
+++ hint
The solutions are $y(\lambda) = e^{-\lambda}\bigl(C + \int_1^\lambda\frac{e^s}s\,ds\bigr)$. Integrate by parts again and again.
+++
Let $y \sim \sum_{k \ge 0}a_k\lambda^{-k}$. As $y'$ has an expansion too, it is $y' \sim -\sum_{k \ge 1}ka_k\lambda^{-k - 1}$. (These are expansions and not equations between numbers: the series will turn out to diverge.) The sum of the two must be the expansion of $\frac1\lambda$. Comparing the coefficients of $\lambda^0$, $\lambda^{-1}$ and $\lambda^{-k - 1}$ gives $a_0 = 0$, $a_1 = 1$ and $a_{k + 1} = ka_k$ for $k \ge 1$. So $a_k = (k - 1)!$ for $k \ge 1$.

For the second part integrate by parts $N$ times:
$$\int_1^\lambda\frac{e^s}s\,ds = \Bigl[e^s\sum_{k = 1}^N\frac{(k - 1)!}{s^k}\Bigr]_1^\lambda + N!\int_1^\lambda\frac{e^s}{s^{N + 1}}\,ds .$$
Multiply by $e^{-\lambda}$. The upper end gives the sum of the first terms. The lower end and $C$ give a constant times $e^{-\lambda}$, which is flat. In the last integral cut at $\frac\lambda2$, for $\lambda \ge 2$. The first piece is at most $\int_0^{\lambda/2}e^s\,ds \le e^{\lambda/2}$, and the second at most $\bigl(\frac2\lambda\bigr)^{N + 1}e^\lambda$. After multiplying by $e^{-\lambda}$ all this is at most a constant times $\lambda^{-N - 1}$. So the expansion holds for every $C$. Two solutions differ by a multiple of $e^{-\lambda}$, and the expansion cannot say which one is meant.
:::

:::write needle proof | The integral is small, the function is not
Give a continuous function $F \ge 0$ on $(0, \infty)$ with $\int_1^\infty F(s)\,ds$ finite that does not tend to $0$ for $\lambda \to \infty$. Which rule for expansions does this throw light on?
+++ hint
Needles of the height $1$, narrower and narrower.
+++
At each whole number $m \ge 2$ put a triangle of the height $1$ and the width $2^{-m}$, and let $F = 0$ elsewhere. The total area is finite, and $F(m) = 1$ for all these $m$. So $P(\lambda) = \int_\lambda^\infty F$ is small, and it is even flat: beyond $\lambda$ the needles have an area of at most $4 \cdot 2^{-\lambda}$. But $P' = -F$ does not tend to $0$. This is the failure of differentiation once more, without any change of sign.
:::
