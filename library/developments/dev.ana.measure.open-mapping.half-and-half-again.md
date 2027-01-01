---
id: dev.ana.measure.open-mapping.half-and-half-again
title: Does every solvable equation have a small solution?
status: draft
commission: the reading "what-completeness-force-on-family" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.measure.open-mapping.half-and-half-again/checks/
mathematics: dev.ana.measure.open-mapping.half-and-half-again/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

You have a machine that can only divide by $4$. You want to divide $1$ by $3$, that is, you want to solve $3x = 1$.

Ask the machine for a quarter of $1$. It is not the answer: $3 \cdot \frac14 = \frac34$, and $\frac14$ is missing. But now ask the machine about what is missing. A quarter of $\frac14$ is $\frac1{16}$. With this the sum gives $3\bigl(\frac14 + \frac1{16}\bigr) = \frac{15}{16}$, and only $\frac1{16}$ is missing. Go on:

$$\frac14 + \frac1{16} + \frac1{64} + \frac1{256} + \cdots = \frac13 .$$

A machine that gives a wrong answer every time has divided by $3$ exactly, because one could ask it again.

:::write guess line
How wrong may the answers of such a machine be? Suppose that it multiplies by some fixed number $c$ in place of $\frac14$. For which $c$ does the procedure end up at $\frac13$?
:::

::live ana-banach/again

:::recall guess
Each question multiplies what is missing by $1 - 3c$, so after $k$ questions $(1 - 3c)^k$ is missing. This tends to $0$ if and only if $|1 - 3c| < 1$, that is, $0 < c < \frac23$. For $c = 0$ always $1$ is missing, for $c = \frac23$ in turn $1$ and $-1$, and for $c < 0$ or $c > \frac23$ more and more in size. It does not matter whether the answers are too small or too large, as long as each time a fixed share of the task gets done.
:::

## Rough answers are enough

Let $X$ and $Y$ be normed spaces and $T : X \to Y$ linear and bounded. We want to solve $Tx = y$. Suppose that somebody can do it *up to an error of one half*, and at a bounded price: for each $y$ they find an $x$ with

$$\|x\| \le c\,\|y\| \qquad\text{and}\qquad \|y - Tx\| \le \tfrac12\|y\| ,$$

with one number $c$ for all $y$.

:::write halving proof | Ask again
Let $X$ be complete. Show that every $y$ has an exact solution $Tx = y$ with $\|x\| \le 2c\,\|y\|$.
+++ hint
Find $x_1$ for $y$, then $x_2$ for the error $y - Tx_1$, and so on. How long is $x_k$?
+++
After $k$ questions the error is at most $2^{-k}\|y\|$. So the next answer has $\|x_{k + 1}\| \le c\,2^{-k}\|y\|$. The sum of these lengths is at most $c\,\|y\|\,(1 + \frac12 + \frac14 + \cdots) = 2c\,\|y\|$. As $X$ is complete, $x = x_1 + x_2 + \cdots$ converges, with $\|x\| \le 2c\,\|y\|$. And
$$\|y - T(x_1 + \dots + x_k)\| \le 2^{-k}\|y\| \to 0 .$$
Since $T$ is continuous, $Tx = y$.
:::

*Completeness of $X$ was needed at one place*, to have the endless sum. In place of one half any fixed factor less than $1$ would do.

::drills rough

## Solvable, at a price

Now a surprising question. Suppose we know only that every $y$ *has* a solution: $T$ is surjective. Nobody says anything about the size of the solutions. For one $y$ of length $1$ perhaps no solution is shorter than $5$, for another one none is shorter than $5000$. Is there a bound for all? (We call the infimum of the lengths of all solutions the *price* of $y$. There [need not be a shortest one][^infimum].)

[^infimum]: On $\ell^1$ let $T(x) = \sum\frac n{n + 1}x_n$. Every solution of $T(x) = 1$ is longer than $1$, but $\frac{n + 1}n\,e_n$ is a solution with the length $1 + \frac1n$. So the price of $1$ is $1$, and no solution has this length. This is [an example that we have met before](/read/dev.ana.duality.reflexive.never-quite-one).

Let us sort the right sides by what *nearly* right solutions cost. Let $F_n$ be the set of all $y$ in $Y$ that are *limits* of points $Tx$ with $\|x\| \le n$. Each $y$ has some solution $x$, and so it lies in $F_n$ for $n \ge \|x\|$. The countably many closed sets $F_1, F_2, F_3, \dots$ fill the whole space $Y$.

:::pause baire
Let $Y$ be complete. What does [Baire's theorem](/read/dev.top.most.baire.keep-some-room) say?
+++
One of the $F_n$ contains a ball, let us say all $y$ with $\|y - y_0\| \le r$ for some $r > 0$. So around the point $y_0$ *all* right sides are solvable with lengths of at most $n$, up to errors as small as one likes.
:::

This ball lies somewhere. But $T$ is linear, and so [the ball can be moved to $0$][^move]: every $z$ of length at most $r$ is the difference $(y_0 + z) - y_0$ of two points of the ball, and so it is solvable at the price $2n$, up to errors as small as one likes. Stretch it, and every $y$ is solvable at the price $\frac{2n}r\|y\|$, up to an error of $\frac12\|y\|$.

[^move]: ![moved]
  A ball of right sides, somewhere in $Y$, that all have solutions of a length of at most $n$, up to errors as small as one likes. The differences of its points fill a ball around $0$.

This is the machine with rough answers. *The rest is halving.* Only this last step, in a complete $X$, gives exact solutions and a bound for the price itself.

:::atom ana.measure.open-mapping | The open mapping theorem
Let $X$ and $Y$ be complete normed spaces and $T : X \to Y$ linear, continuous and surjective. Then there is $C$ such that every $y \in Y$ is $Tx$ for some $x$ with $\|x\| \le C\|y\|$. So $T$ maps open sets to open sets. If $T$ is bijective, the inverse map is continuous.
:::

It is worth reading this once more. *If the equation $Tx = y$ can be solved for every $y$, then there is one $C$ such that every $y$ has a solution with $\|x\| \le C\|y\|$.* For a bijective $T$: if there is always exactly one solution, small changes of $y$ change it only a little.

:::pause where
The completeness of $X$ and that of $Y$ were used at different places. Where?
+++
That of $Y$ in Baire's theorem, to find the ball. That of $X$ in the halving, to have the sum.
:::

::drills price

## Two ways to measure the same things

Take the continuous functions on $[0, 1]$. They can be measured by $\max|h|$ or by the area $\int_0^1|h|$. The area is at most the maximum. So the map that does nothing, from the space with $\max|h|$ to the space with the area, is linear, bounded and bijective. Is its inverse bounded too?

:::atom ana.measure.false-open-mapping | One might think
Let $X$ and $Y$ be normed spaces and $T : X \to Y$ linear, continuous and bijective. Then $T^{-1}$ is continuous.
:::

:::pause powers
Test this with the functions $h_n(t) = t^n$.
+++
Their areas are $\frac1{n + 1}$, and their maximum is always $1$. So no $C$ satisfies $\max|h| \le C\int|h|$, and the claim is false. The theorem is not contradicted. It tells us something: *the continuous functions with the area as length are not complete.*
:::

:::atom ana.measure.two-norms | Two complete norms
(a) Let the vector space $V$ be complete for each of two norms, and let $\|x\|' \le C\|x\|$ for all $x$. Then there is $C'$ with $\|x\| \le C'\|x\|'$ for all $x$.

(b) Let $\|\cdot\|'$ be a norm for which the continuous functions on $[0, 1]$ are complete, and suppose that $\|h_n - h\|' \to 0$ always implies $h_n(t) \to h(t)$ for every $t$. Then $\|\cdot\|'$ and $\max|h|$ bound each other up to constant factors.
:::

Part (a) is the theorem for the map that does nothing. Part (b) goes further: whoever invents a new length for the continuous functions, complete and strong enough to see single points, [has not found anything new][^closed]. The maximum is the only one, up to constant factors.

[^closed]: Take the sum $\max|h| + \|h\|'$ as a third length. For it the space is complete too: a Cauchy sequence converges in both lengths, and the two limits agree at every $t$. Now apply (a) twice, to the sum and to each of its two parts. A second way uses the theorem on [maps whose graph is closed](/read/dev.ana.measure.closed-graph.infinite-table).

## What cannot always be solved

The theorem can be read backwards. *Let a bounded linear map between complete spaces be given. If there is no bound for the prices of the right sides of length $1$ that can be solved, then some right side has no solution at all.* One need not find it.

Here is a famous case. Every integrable function $f$ with period $1$ has Fourier coefficients

$$\hat f(n) = \int_0^1f(x)\,e^{-2\pi inx}\,dx , \qquad n = 0, \pm1, \pm2, \dots$$

They tend to $0$ for $|n| \to \infty$. Is, conversely, every sequence $c_n$ that tends to $0$ the sequence of coefficients of some integrable function?

:::write coefficients proof | Too dear
Let $T$ map $f$ to the sequence of its coefficients, from the integrable functions with period $1$ and with $\int_0^1|f|$ as length to the null sequences of complex numbers $c_n$, $n = 0, \pm1, \pm2, \dots$, with $\max|c_n|$ as length. (Functions that differ only on a set of length $0$ count as the same. They have the same coefficients.) Both spaces are complete, and $T$ is linear and bounded, since $|\hat f(n)| \le \int_0^1|f|$. Suppose that $T$ is surjective.

1. Let $c$ be the sequence with $c_n = 1$ for $|n| \le N$ and $0$ for all others. What does the theorem say about it?
2. Let $P(x) = \sum a_ne^{2\pi inx}$ be a finite sum. Compute $\int_0^1f(x)P(-x)\,dx$ for the $f$ from the first part. What does it have to do with the partial sums of $P$?
3. You may use that there are finite sums $P$ with $|P| \le 1$ whose partial sums $\sum_{|n| \le N}a_n$ at the place $0$ are as large as one likes, for suitable $N$. Finish the proof.
+++ hint
In the second part each wave in $P$ picks out one coefficient of $f$.
+++
1. The length of $c$ is $1$ for every $N$. So there is an $f$ with these coefficients and with $\int_0^1|f| \le C$, where $C$ does not depend on $N$.

2. The integral is $\sum a_n\hat f(n) = \sum_{|n| \le N}a_n$: the partial sum of $P$ at $0$.

3. So for all $N$ and all $P$ with $|P| \le 1$ we get $\Bigl|\sum_{|n| \le N}a_n\Bigr| \le \int|f| \cdot \max|P| \le C$. This contradicts what we may use. So $T$ is not surjective.
:::

:::atom ana.measure.missing-coefficients | Not every null sequence belongs to a function
For a measurable $f : \mathbb R \to \mathbb C$ with period $1$ and $\int_0^1|f| < \infty$ let $\hat f(n) = \int_0^1f(x)e^{-2\pi inx}\,dx$. Then $\hat f(n) \to 0$ for $|n| \to \infty$. But there are complex numbers $c_n$ with $c_n \to 0$ for $|n| \to \infty$ such that no such $f$ has $\hat f(n) = c_n$ for all $n$.
:::

That partial sums can be so large is the reason why [some Fourier series diverge](/read/dev.ana.fourier.divergence.half-of-a-small-sum). The proof names no sequence that is missing. It shows that if all were there, they would be too cheap.

::drills unsolvable

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If one can solve up to an error of one half at a bounded price, one can solve exactly at twice the price. One asks again about the error. This needs a complete space of solutions.
- If a continuous linear map between complete spaces reaches everything, there is one $C$ such that the price of every $y$ is at most $C\|y\|$. Baire's theorem finds one ball that can be solved up to small errors, with a common bound for the prices, linearity moves it to $0$, and halving makes the solutions exact.
- Two complete norms of which one bounds the other are equivalent.
- Let a continuous linear map between complete spaces be given. If there is no bound for the prices of the right sides of length $1$ that can be solved, then some other right side cannot be solved.
:::

## Problems

:::write nearby proof | Solvable stays solvable
Let $X$ and $Y$ be complete and $T : X \to Y$ bounded, linear and surjective, with the constant $C$ of the theorem. Let $S : X \to Y$ be bounded and linear with $C\,\|S - T\| < 1$. Show that $S$ is surjective.
+++ hint
Use $T$ as the machine with rough answers for $S$.
+++
Let $y$ be given, and take $x$ with $Tx = y$ and $\|x\| \le C\|y\|$. As an answer to $Sx = y$ it has the error
$$\|y - Sx\| = \|(T - S)x\| \le \|S - T\|\,C\,\|y\| = q\,\|y\| , \quad q < 1 .$$
So $S$ can be solved up to the factor $q$ at a bounded price. Asking again gives exact solutions, with $\|x\| \le \frac C{1 - q}\|y\|$. *A map that reaches everything goes on doing so if one changes it a little.*
:::

:::write parts proof | Two parts that cannot come too close
Let $X$ be complete, and let $U$ and $W$ be closed subspaces such that each $x \in X$ is $u + w$ with $u \in U$ and $w \in W$ in exactly one way. Show that there is a $C$ with $\|u\| \le C\,\|u + w\|$ for all $u \in U$ and $w \in W$. What does this say about the angle between $U$ and $W$?
+++ hint
Which map from the pairs $(u, w)$ to $X$ is bijective?
+++
The pairs $(u, w)$ with the length $\|u\| + \|w\|$ form a complete space, since $U$ and $W$ are closed in a complete space. The map $(u, w) \mapsto u + w$ is linear, bounded and bijective. So its inverse is bounded: $\|u\| + \|w\| \le C\|u + w\|$.

If vectors $u$ and $-w$ of length $1$ could come as close to each other as one likes, $\|u + w\|$ would be small and $\|u\| = 1$. So the two subspaces keep a positive angle. In infinite dimension this is not obvious, and for two closed subspaces that together do not give the whole space [it can fail][^graph].
:::

[^graph]: Take the pairs $(x, y)$ of sequences in $\ell^2$. Let $U$ be the set of the pairs $(x, 0)$ and $W$ the set of the pairs $(x, y)$ with $y_n = \frac{x_n}n$ for all $n$. Both are closed, and they have only $0$ in common. The pair $(0, y)$ with $y_n = \frac1n$ is no sum $u + w$, since for it $w$ would need $x_n = 1$ for all $n$. The vectors $(e_n, 0)$ of $U$ and $(e_n, \frac1ne_n)$ of $W$ have the distance $\frac1n$, and their lengths tend to $1$.

:::write meagre proof | All or almost nothing
Let $X$ and $Y$ be complete and $T : X \to Y$ bounded and linear, but not surjective. Show that the image $T(X)$ is a countable union of sets whose closures contain no ball.
+++ hint
What happens in the proof of the theorem if one closure contains a ball?
+++
$T(X)$ is the union of the sets $T(\|x\| \le n)$ for $n = 1, 2, 3, \dots$ If the closure $F_n$ of one of them contained a ball, then the ball could be moved to $0$ and stretched, and one could solve up to one half at a bounded price. The halving, which needs only that $X$ is complete, would show that $T$ is surjective.

So the image is either everything or, in the sense of Baire, almost nothing. For the Fourier coefficients: [most](/atom/top.most.baire) null sequences belong to no integrable function.
:::
