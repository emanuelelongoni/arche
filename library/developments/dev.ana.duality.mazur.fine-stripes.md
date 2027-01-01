---
id: dev.ana.duality.mazur.fine-stripes
title: What do ever finer stripes tend to?
status: draft
commission: the reading "what-no-longer-compact" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.mazur.fine-stripes/checks/
mathematics: dev.ana.duality.mazur.fine-stripes/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A wall is painted with vertical stripes, black and white, all of the same width. The next day the painter comes back and halves the width of the stripes. The day after, again. From the other side of the street the wall soon looks grey.

But go up to it. Every point of the wall is black or white, today as on the first day. No point is grey, and none is on its way to grey.

:::write guess line
In which sense does the painter come nearer to a grey wall? And in which sense not at all? Write down one thing that changes from day to day, and one that does not.
:::

::live ana-banach/stripes

## An instrument for the wall

Let the wall be the interval from $0$ to $1$, and let $f_n(t)$ be $1$ where it is white on the $n$th day and $0$ where it is black. [The stripes have the width $2^{-n}$][^stripes]. A grey wall is the constant function $\frac12$.

[^stripes]: ![stripes]
  The wall on the first four days, and what an instrument with a fixed window sees.

How far is $f_n$ from grey? At every point the difference is $\frac12$. So with the maximum as distance it is $\frac12$, with the area between the graphs it is $\frac12$, and with the root of the integral of the square it is $\frac12$. On every day. Also the painter does not settle: [the walls of two different days][^apart] differ on one half of the wall.

[^apart]: So no choice of days gives a sequence that comes closer to itself. In infinitely many dimensions [a bounded sequence need not have a convergent part](/read/dev.top.compact.three-forms.one-more-axis).

Now stand on the other side of the street. An eye, a camera or a light meter takes in the light of a whole piece of the wall, with some weights $g(t)$, and reports

$$\int_0^1 g(t)\,f_n(t)\,dt .$$

:::pause meter
Let $g$ be $1$ on an interval from $a$ to $b$ and $0$ elsewhere. How far is the report from that for a grey wall, $\frac12(b - a)$?
+++
In every pair of a black and a white stripe exactly half is white. Only at the two ends pairs can be cut. Each of the two ends changes the result by at most half a stripe, so the error is at most one stripe, $2^{-n}$. It goes to $0$.
:::

For every other [square integrable][^l2] weight $g$ the report also tends to that for grey, but [perhaps more slowly][^all]. *Every single instrument reports values that tend to the grey value.* But for every day there is an instrument that is fine enough to tell the wall from a grey one: take $g = f_n - \frac12$.

[^all]: Every stripe of an early day carries equally much black and white on each later day. So two walls differ on one half of the wall, and the functions $f_n - \frac12$, multiplied by $2$, have the length $1$ and are perpendicular to each other. For such functions $h_n$ [Bessel's inequality](/atom/ana.hilbert.orthonormal) says that $\sum\bigl(\int gh_n\bigr)^2 \le \|g\|^2$. So $\int gh_n \to 0$. But no speed is right for all $g$. Let numbers $a_n > 0$ tend to $0$, as slowly as you like. Choose days $n_1 < n_2 < \dots$ with $a_{n_j} < 4^{-j}$, and take the one weight $g = 1 + \sum_j2^{-j}h_{n_j}$, which lies between $0$ and $2$. On the day $n_j$ its report differs from that for grey by $\frac12\int gh_{n_j} = 2^{-j - 1}$, and this is more than $2^{j - 1}a_{n_j}$.

[^l2]: From here on all functions, weights and numbers are real. Lengths are $\|f\| = \bigl(\int_0^1f^2\bigr)^{1/2}$, and the space is the real $L^2$ of the interval, [a space without gaps](/read/dev.lin.spectral.infinite.one-entry-for-each-number). Its bounded measurements are exactly the integrals against functions $g$ of the same space.

:::recall guess
This was your guess. The two halves of the answer have names.
:::

A sequence $x_n$ in a normed space *converges weakly* to $x$ if $f(x_n) \to f(x)$ for every bounded linear $f$. It *converges in norm*, or strongly, if $\|x_n - x\| \to 0$. From the second follows the first, since $|f(x_n) - f(x)| \le \|f\|\,\|x_n - x\|$. The stripes show that the converse fails.

::drills weak

## What gets lost

:::pause squares
On every day $f_n \cdot f_n = f_n$. What is the weak limit of the squares, and what is the square of the weak limit?
+++
The squares tend weakly to $\frac12$, and $\bigl(\frac12\bigr)^2 = \frac14$. So one may add weak limits, but one must not multiply them.
:::

So the length can get lost: $\|f_n\|^2 = \int f_n^2 = \frac12$, and the limit has only $\frac14$. The missing $\frac14$ is in the contrast between black and white. No instrument sees it in the end, but it is there. Can the limit also be *longer* than the numbers $\|x_n\|$ allow?

:::write longer proof | Not longer than the lengths allow
Let $x_n$ converge weakly to $x$ in a real normed space. Show that $\|x\|$ is at most every limit of a subsequence of the numbers $\|x_n\|$.
+++ hint
[Some honest measurement shows the full length of $x$.](/read/dev.ana.operators.dual-norm.stick-in-the-dark) What does it say about $x_n$?
+++
Choose a linear $f$ with $\|f\| \le 1$ and $f(x) = \|x\|$. (For $x = 0$ take $f = 0$.) Then $\|x_n\| \ge f(x_n)$, and the right side tends to $f(x) = \|x\|$. So if $\|x_{n_k}\|$ tends to $s$, then $s \ge \|x\|$.

The limit can be longer than every single $x_n$: think of the numbers $1 - \frac1n$ and their limit $1$. But it is not longer than the lengths tend to be.
:::

And could the lengths of the $x_n$ grow without bound, while every measurement converges? Each measurement alone gives a bounded sequence of numbers, with its own bound. One needs one bound for all measurements $f$ with $\|f\| \le 1$. This is [a job for Baire's theorem](/read/dev.top.most.one-bound.hair-wide-targets), and the space on which it works is the space of the measurements, which is always complete.

:::atom ana.duality.weak-bounded | Weak limits are bounded and not longer
Let $X$ be a real normed space and $f(x_n) \to f(x)$ for all $f \in X^*$. There is no other $x'$ with this property, the numbers $\|x_n\|$ are bounded, and $\|x\| \le \liminf\|x_n\|$.
:::

Here [$\liminf$][^liminf] is the smallest limit of a subsequence. This inequality is worth more than it seems. Suppose that one looks for a shortest vector in some set, that the lengths of the candidates $x_n$ tend to the infimum of the lengths in this set, and that the $x_n$ converge weakly. Then the limit is not longer than this infimum. *If it belongs to the set*, it is a shortest vector. (It need not belong to it: the vectors $\bigl(1 + \frac1n\bigr)e_n$ of $\ell^2$ converge weakly to $0$.) [We shall use it.](/read/dev.ana.duality.reflexive.never-quite-one)

[^liminf]: More exactly, $\liminf\|x_n\| = \lim_{N \to \infty}\inf_{n \ge N}\|x_n\|$.

## Three ways to disappear

:::pause ways
All three sequences have the length $1$ in $L^2$ or in $\ell^2$, and all converge weakly to $0$. Say for each where the vector goes.

- $\sqrt2\,\sin(2\pi nt)$ on the interval from $0$ to $1$,
- the function that is $\sqrt n$ on the interval from $0$ to $\frac1n$ and $0$ elsewhere,
- the sequence $e_n$ with $1$ at the place $n$ and $0$ elsewhere.
+++
The first *oscillates*: for a fixed instrument the positive and the negative parts [nearly cancel][^sine] when $n$ is large. The second *concentrates*: it becomes higher and narrower, and [its area][^area] $\frac1{\sqrt n}$ goes to $0$. The third *runs away*: for every measurement $\sum b_kx_k$ with $\sum b_k^2 < \infty$ the weights $b_n$ far out are small.
:::

[^sine]: Let $s_n(t) = \sqrt2\,\sin(2\pi nt)$. From $2\sin x\sin y = \cos(x - y) - \cos(x + y)$ we get $\int s_ns_m = 0$ for $n \ne m$ and $\int s_n^2 = 1$. So Bessel's inequality gives $\int gs_n \to 0$ as for the stripes.

[^area]: Let $p_n$ be the function that is $\sqrt n$ up to $\frac1n$ and then $0$. If $|g| \le c$, then $\bigl|\int gp_n\bigr| \le \frac c{\sqrt n}$. For other $g$ in $L^2$ use the inequality of Cauchy and Schwarz: $\bigl(\int gp_n\bigr)^2 \le \int_0^{1/n}g^2 \to 0$.

If a sequence converges weakly and not in norm, it is a good question to ask whether one of the three has happened.

::drills lost

## Averages bring it back

Now hang the walls of several days on top of each other like transparent pictures, and take the average. Where many patterns meet, the average is mostly near $\frac12$, because the stripes of different days have nothing to do with each other.

:::pause average
The functions $r_k = f_k - \frac12$ have the length $\frac12$, and any two of them are perpendicular, as [we have seen][^all]: $\int r_jr_k = 0$ for $j \ne k$. How far is the average of $f_1, \dots, f_N$ from grey?
+++
$$\Bigl\|\frac{f_1 + \dots + f_N}N - \frac12\Bigr\|^2 = \frac1{N^2}\sum_{k = 1}^N\|r_k\|^2 = \frac1{4N} .$$
So the distance is $\frac1{2\sqrt N}$, and it tends to $0$: in norm, not only weakly.
:::

This was not luck.

:::atom ana.duality.mazur | Mazur's theorem
Let $X$ be a real normed space.

(a) A convex set $C \subseteq X$ that is closed in the norm is closed in the weak topology. In particular it contains the weak limit of every sequence of its points that converges weakly.

(b) If $x_n$ converges weakly to $x$, there are averages $y_k$ of finitely many of the $x_n$, with weights that are not negative and have the sum $1$, such that $\|y_k - x\| \to 0$.
:::

:::write mazur proof | A wall in front of the limit
Let $C$ be convex and closed in the norm, let $x_n \in C$, and let $x_n$ converge weakly to $x$.

1. Suppose that $x$ is not in $C$. Use [a wall between $\{x\}$ and $C$](/read/dev.ana.duality.separation.last-entry) to find a contradiction.
2. Deduce (b). To which set $C$ do you apply the first part?
+++ hint
In the second part take the smallest closed convex set that contains all $x_n$.
+++
1. The set $\{x\}$ is compact, so there are a bounded linear $f$ and $c < c'$ with $f(x) \le c$ and $f \ge c'$ on $C$. Then $f(x_n) \ge c'$ for all $n$, and $f(x_n)$ cannot tend to $f(x) \le c$.

2. The averages of finitely many of the $x_n$ form a convex set. Its closure $C$ in the norm is convex and closed. By the first part $x \in C$. So $x$ is a limit in the norm of such averages.
:::

The proof is short because the wall is itself a measurement. If all measurements of the $x_n$ converge to those of $x$, no wall can keep all $x_n$ away from $x$ with a gap.

::drills averages

## Is there always a limit?

Take any bounded sequence. In norm it may have no convergent part at all. And weakly?

:::atom ana.hilbert.weak | In a Hilbert space, yes
Let $(x_n)$ be a bounded sequence in a Hilbert space $H$. There are a subsequence $(x_{n_k})$ and $x \in H$ with $\langle x_{n_k}, y\rangle \to \langle x, y\rangle$ for all $y \in H$.
:::

So the closed balls of a Hilbert space around $0$ have [compactness back](/read/dev.ana.duality.alaoglu.one-question-at-a-time), in a weaker sense: every sequence in such a ball has a part that converges weakly, and the limit lies in the ball, because it is not longer than the liminf. But do not expect this in every space. In $\ell^1$, the sequences with a finite sum $\sum|x_n|$, something strange happens.

:::atom ana.duality.schur | Schur's theorem
Let $x_1, x_2, \dots$ and $x$ be elements of $\ell^1$ with $\varphi(x_k) \to \varphi(x)$ for all $\varphi \in (\ell^1)^*$. Then $\|x_k - x\|_1 \to 0$.
:::

[Nothing can hide][^hide] in $\ell^1$: neither by running away, as $e_n$ does in $\ell^2$, nor by oscillating. The reason is that the instruments are much better here. A measurement of $\ell^1$ is [any bounded sequence of weights](/read/dev.ana.duality.banach-limit.never-settles), and it may put the full weight $\pm1$ at every place at the same time. So one instrument can lie in wait for infinitely many vectors at once.

[^hide]: Then $e_n$ in $\ell^1$ has no weakly convergent subsequence at all, since $\|e_n - e_m\|_1 = 2$. So in the closed unit ball of $\ell^1$ not every sequence has a part that converges weakly.

:::write hump proof | An instrument that lies in wait
Suppose that the real sequences $x_k$ in $\ell^1$ have $\|x_k\| = 1$ and that each *entry* tends to $0$ for $k \to \infty$. Find a subsequence and a sequence $y$ of numbers $\pm1$ such that $\sum_ny_nx_{k_j}(n) \ge \frac12$ for all $j$. Here $x(n)$ is the $n$th entry of $x$. How does Schur's theorem follow?
+++ hint
Choose $x_{k_1}$, and cut it off after a place $N_1$ such that at most $\frac18$ of the sum of the $|x_{k_1}(n)|$ is left. Then take $k_2$ so large that $x_{k_2}$ has at most $\frac18$ of its sum up to this place, the place itself included. Go on.
+++
Choose places $0 = N_0 < N_1 < \cdots$ and indices $k_1 < k_2 < \cdots$ such that $x_{k_j}$ has at most $\frac18$ of its sum before or at $N_{j - 1}$, and at most $\frac18$ after $N_j$. This is possible: for a given $N_{j - 1}$ the first $N_{j - 1}$ entries of $x_k$ tend to $0$, so a late $k_j$ will do, and then $N_j$ is chosen far enough.

So the *block* from $N_{j - 1} + 1$ to $N_j$ holds at least $\frac34$ of $x_{k_j}$. On this block let $y_n = 1$ if $x_{k_j}(n) \ge 0$, and $y_n = -1$ if $x_{k_j}(n) < 0$. The blocks do not overlap, so this defines one sequence $y$ for all $j$. The block gives at least $\frac34$ to $\sum y_nx_{k_j}(n)$, and the rest at least $-\frac14$.

If Schur's theorem were false, one could subtract the limit, pass to a subsequence with $\|x_k\| \ge \varepsilon$, and divide by the lengths. The new vectors would converge weakly to $0$ and have the length $1$. Their entries tend to $0$, because each entry is a measurement. The measurement $y$ shows at least $\frac12$ infinitely often, and this contradicts weak convergence.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $x_n$ converges weakly to $x$ if $f(x_n) \to f(x)$ for every bounded linear $f$. The vectors themselves may keep their distance from $x$.
- The length of the weak limit is at most $\liminf\|x_n\|$, and it can be less. Products are not respected.
- Three ways in which a sequence can disappear weakly are oscillating, concentrating and running away.
- If $x_n$ converges weakly to $x$, then suitable averages of finitely many $x_n$ converge to $x$ in the norm. One has to choose the weights.
:::

## Problems

:::write radon proof | When nothing is lost
Let $x_n$ converge weakly to $x$ in a real Hilbert space, and let $\|x_n\| \to \|x\|$. Show that $\|x_n - x\| \to 0$.
+++ hint
Expand the square of the distance.
+++
$$\|x_n - x\|^2 = \|x_n\|^2 - 2\langle x_n, x\rangle + \|x\|^2 .$$
The first term tends to $\|x\|^2$ by assumption, and $\langle x_n, x\rangle \to \langle x, x\rangle$ by weak convergence. So the sum tends to $\|x\|^2 - 2\|x\|^2 + \|x\|^2 = 0$. If the length does not get lost, nothing has been hidden.
:::

:::write contrast proof | Where the length went
Let $x_n$ converge weakly to $x$ in a real Hilbert space, and put $r_n = x_n - x$. Show that $\|x_n\|^2 - \|r_n\|^2 \to \|x\|^2$. What does it say for the stripes?
+++ hint
$x_n = x + r_n$, and $r_n$ converges weakly to $0$.
+++
$\|x_n\|^2 = \|x\|^2 + 2\langle x, r_n\rangle + \|r_n\|^2$, and the middle term tends to $0$. So for large $n$ the square of the length is nearly $\|x\|^2 + \|r_n\|^2$. The first part belongs to the limit. The second is the square of the length of the rest $r_n$, and every fixed instrument reports values of $r_n$ that tend to $0$. The numbers $\|r_n\|^2$ need not have a limit. For the stripes, $\frac12 = \frac14 + \frac14$: the grey, and the contrast.
:::

:::write entries proof | Entry by entry
Let $(x_k)$ be a sequence in $\ell^2$. Show that it converges weakly to $0$ if and only if the lengths $\|x_k\|$ are bounded and every entry tends to $0$. Give an example that shows that the bound cannot be left out.
+++ hint
For one direction split $\sum b_nx_k(n)$ into the first $N$ entries and the rest.
+++
If $x_k$ converges weakly to $0$, the lengths are bounded by the theorem above, and each entry is a measurement.

Conversely let $\|x_k\| \le c$, let all entries tend to $0$, and let $b$ be in $\ell^2$. Choose $N$ with $\bigl(\sum_{n > N}b_n^2\bigr)^{1/2} \le \varepsilon$. The rest of the sum after $N$ is at most $c\varepsilon$ in size by the inequality of Cauchy and Schwarz, for every $k$. The first $N$ summands tend to $0$ for $k \to \infty$. So $\bigl|\sum b_nx_k(n)\bigr| \le 2c\varepsilon + \varepsilon$ for all large $k$.

Without the bound: $x_k = k\,e_k$ has entries that tend to $0$. With $b_n = \frac1n$ the measurement of $x_k$ is $1$ for every $k$.
:::

[How does one find a limit](/read/dev.ana.duality.alaoglu.one-question-at-a-time) if nobody tells us what it should be?
