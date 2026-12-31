---
id: dev.ana.measure.egorov.stay-dry
title: How close is almost everywhere to everywhere?
status: draft
commission: the reading "how-close-almost-everywhere-everywhere" of the inquiry "limit-integral" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.measure.egorov.stay-dry/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take the function $f$ on the line that is $1$ at every fraction and $0$ at every other number. No function looks worse. Close to every point it has the value $1$ and the value $0$, so it is continuous nowhere.

Now it begins to rain on the fractions. Put [an umbrella][^umbrellas] over each of them, an open interval around it. Give the first one a length of half a millionth, the second one half of that, and so on. All umbrellas together have a length of at most one millionth. Throw away everything under the umbrellas, and look only at the points that are left.

[^umbrellas]: ![umbrellas]
  An umbrella over each fraction, each half as wide as the one before (not to scale). What is left of the line is a closed set without a single fraction.

:::pause
What does the function do on the points that are left?
+++
It is $0$ at all of them. Nothing jumps any more. On this set it is as continuous as a function can be, and the set misses at most one millionth of the line.
:::

A property that failed everywhere holds after we have given away almost nothing. Is this a joke about a strange function, or is there something behind it?

:::write guess line
Take *any* function that one can build step by step, however wild. May one always give away a set of tiny length, so that it is continuous on what is left? What do you believe?
:::

## The slow points

Begin with something calmer. For $0 \le x \le 1$ look at [the powers][^powers] $x, x^2, x^3, \dots$ If $x < 1$, they tend to $0$, and at $x = 1$ they stay at $1$. So the functions $x^n$ have a limit at every point.

[^powers]: ![powers]
  The powers $x, x^2, x^4, x^8, x^{16}$. Left of the red line all of them get small together. The trouble sits in a narrow strip.

But they do not arrive together. The point $x = \frac12$ is below $\frac1{100}$ after $7$ steps, the point $\frac9{10}$ only after $44$, and there are points that need a million steps. One says that the functions do not tend to the limit [*uniformly*][^uniform]. No number of steps is enough for all points at once.

[^uniform]: Functions $f_n$ tend to $f$ uniformly on a set, if for every $\varepsilon > 0$ there is a number $N$, the same for all points $x$ of the set, with $|f_n(x) - f(x)| \le \varepsilon$ for all $n \ge N$. [Does it matter which limit is taken first?](/read/dev.ana.exchange.limits.syrup-and-water)

:::pause
Give away a strip of length $\varepsilon$ at the right end, with $0 < \varepsilon < 1$. Is the convergence uniform on the rest? And would it be enough to give away a set of length $0$?
+++
On $0 \le x \le 1 - \varepsilon$ all powers $x^n$ are at most $(1 - \varepsilon)^n$, and this tends to $0$. So it is uniform there. A set of length $0$ is not enough. If one gives away such a set, there remain points $x < 1$ as close to $1$ as one likes, and among them there are always points with $x^n > \frac12$, for each $n$.
:::

Here one sees where the slow points are. In general one does not see it. Let $f_1, f_2, \dots$ be [measurable functions][^measurable] with real values on a space $X$ of finite size, and let them tend to a function $f$ at every point. Some points may be slow. How many?

[^measurable]: A function $f$ is *measurable* if for each number $t$ the set of the points with $f(x) > t$ is measurable. On the line think of the length, and of sets that one makes from intervals step by step. [What if one cuts the values and not the domain?](/read/dev.ana.measure.monotone.sorted-coins)

Fix one accuracy first, say $\frac1{10}$. Let $S_N$ be the set of the points that are *not yet good at the time* $N$: at some time $n \ge N$ the error $|f_n(x) - f(x)|$ is still larger than $\frac1{10}$.

:::pause
What happens to the sets $S_1, S_2, S_3, \dots$? What do all of them have in common? What does this say about their sizes?
+++
They shrink. A point in all of them would have errors larger than $\frac1{10}$ again and again, for ever. But at every point the errors tend to $0$. So the sets have nothing in common. [As $X$ has finite size][^finite], the sizes of the $S_N$ tend to $0$.
:::

[^finite]: If sets shrink and the first one has finite size, the size of what they have in common is the limit of the sizes. [Limits of sets](/atom/ana.measure.continuity)

::live ana-measure/slow

So for one accuracy almost all points are good from some time on, and only a small set is late. But we need *all* accuracies, and so infinitely many late sets. This is the place for the umbrellas once more. We have a budget $\varepsilon$. For the accuracy $1$ give away $\frac\varepsilon2$, for the accuracy $\frac12$ give away $\frac\varepsilon4$, for $\frac13$ give $\frac\varepsilon8$, and so on.

:::atom ana.measure.egorov | Nearly uniform
(Egorov) Let $X$ have finite size, and let the measurable functions $f_1, f_2, \dots$ tend at almost every point to a measurable function $f$, all with real or complex values. For every $\varepsilon > 0$ there is a measurable set $B$ of size less than $\varepsilon$ such that the functions tend to $f$ uniformly outside $B$.
:::

*Proof.* For $k = 1, 2, 3, \dots$ choose a time $N_k$ such that the set of the points that are not yet good at the time $N_k$, for the accuracy $\frac1k$, has a size less than $\frac\varepsilon{2^k}$. Let $B$ be the union of these sets. Its size is less than $\varepsilon$. For a point outside $B$ the error is at most $\frac1k$ from the time $N_k$ on, and $N_k$ is the same for all these points. If the functions tend to $f$ only [at almost every point][^almost], the sets of late points have in common only a set of size $0$, and nothing changes. $\blacksquare$

[^almost]: At *almost every* point means: except on a set of size $0$.

:::pause
Must the space have finite size? Try the block of height $1$ over $[n, n + 1]$, for $n = 1, 2, 3, \dots$, on the whole line.
+++
At every point the block has passed at some time, so the functions tend to $0$ everywhere. But if they do so uniformly outside $B$, then from some step on the whole block stands over $B$. So $B$ has at least the length $1$. On the line there is always room for a point that is later than all others.
:::

::drills slow

## Continuous on a set

Now back to wild functions. Let $g$ be a function on the interval $[0, 1]$ that has only finitely many values, each on a Borel set. For example $g$ may be $1$ on [the dust][^dust] and $0$ at the other points. How does one make it continuous by giving away a little?

[^dust]: From a stick of length $1$ one cuts the middle $\frac14$, then the middle $\frac1{16}$ of each rest, then $\frac1{64}$ of each of the four, and so on. What remains is closed, has the length $\frac12$ and contains no interval of positive length.

:::pause
Between the grains of the dust there are gaps, and some of them come as close to a grain as one likes. What must be given away, so that near each remaining grain only grains remain?
+++
Give away most of the gaps. Keep the dust and only finitely many gaps, each a little shortened at both ends. All other gaps go, and together they are as short as one likes. Now the dust and the rest are two closed sets without a common point, and they have [a positive distance][^gap] from each other. On what is left $g$ is $1$ near each grain and $0$ near each other point.
:::

[^gap]: ![gap]
  Dark the dust, light the pieces of gaps that one keeps. Between the two there is always some space.

Every function with finitely many values can be treated like this. Inside each Borel set on which it is constant there is [a closed set that misses very little][^tight]. These finitely many closed sets have no common points. So around a point of one of them there is a small interval that meets none of the others, and the function is continuous on their union.

[^tight]: Each Borel set of the line lies tightly between a closed set and an open set. [How few sets decide a measure?](/read/dev.ana.measure.generator.four-boxes)

And a function with infinitely many values? It is [the limit][^simple] of functions $g_1, g_2, \dots$ with finitely many values each. Now all pieces come together.

[^simple]: For $g \ge 0$ round all values down to multiples of $\frac1{2^n}$, and to $n$ where they are larger than $n$. If $g$ has both signs, do it with the positive and with the negative part.

:::pause
Each $g_n$ is continuous on a closed set that misses at most $\frac\varepsilon{2^n}$. And $g_n$ tends to $g$ at every point. How does one get a closed set on which $g$ is continuous?
+++
Keep the points that lie in all these closed sets. This is a closed set, it misses at most $\varepsilon$, and all $g_n$ are continuous on it. By the theorem of Egorov the functions tend to $g$ uniformly, if one gives away a little more. Inside what is left take a closed set that again misses little more. There $g$ is a uniform limit of continuous functions, and so [it is continuous][^keep].
:::

[^keep]: A uniform limit of continuous functions is continuous: let $g_n$ be close to $g$ everywhere on the set, and then use that $g_n$ changes little near a point.

:::atom ana.measure.lusin | Nearly continuous
(Lusin) Let $g$ be a real function on the line for which the points with $g(x) > t$ form a Borel set, for every number $t$. For every $\varepsilon > 0$ there is a closed set $F$ whose complement has a length less than $\varepsilon$, such that $g$, looked at only on $F$, is continuous.
:::

We have proved it on $[0, 1]$. [For the whole line][^line] one does it on each interval between two whole numbers, with a budget for each. There is [another proof][^other] that goes straight to the goal.

[^line]: Give the $k$-th interval, in some order, the budget $\frac\varepsilon{2^{k+1}}$. In its interior choose the closed piece, so that pieces of neighbours do not touch. In each bounded part of the line there are only finitely many pieces. So their union is closed, and the function is continuous on it.

[^other]: It treats the countably many intervals with fractions as ends one by one, and makes the set of the points with values in each of them open in $F$. [The proof](/atom/ana.measure.lusin.proof)

:::recall guess
Yes. Every function that one can build step by step is continuous on a closed set that misses as little as one likes. It is a statement about the function on this set, and not at the points of this set.
:::

Read the last sentence once more. The function of the opening, looked at only on the dry points, is continuous. But it is not continuous *at* the dry points, if one lets the fractions back in. Next to each dry point there are fractions, and there the value is $1$. To be continuous on a set means: compare with neighbours in the set only.

::drills continuous

## Late for ever?

The trick with the budget $\frac\varepsilon2, \frac\varepsilon4, \frac\varepsilon8, \dots$ has done all the work on this page. Let us look at it alone. Let $A_1, A_2, A_3, \dots$ be measurable sets whose sizes have a *finite sum*. Which points lie in infinitely many of them?

:::pause
A point that lies in infinitely many of the sets lies, for each $N$, in one of $A_N, A_{N+1}, \dots$ How large can the set of all these points be?
+++
At most as large as $\mu(A_N) + \mu(A_{N+1}) + \cdots$, for each $N$. This is the rest of a series with a finite sum, and it tends to $0$. So the set has the size $0$.
:::

There is [a second way to see it][^count]: ask each point in how many of the sets it lies.

[^count]: Let $n(x)$ be the number of the sets that contain $x$. Its integral is the sum of the sizes, for one may add up functions that are not negative and then integrate. If the integral is finite, $n(x)$ is finite at almost every point.

:::atom ana.measure.borel-cantelli | Only finitely often
(Borel and Cantelli) Let $A_1, A_2, \dots$ be measurable sets.

- If $\mu(A_1) + \mu(A_2) + \cdots < \infty$, almost every point lies in only finitely many of them.
- Let the sizes be chances, let the $A_n$ be independent, and let the sum of the chances be infinite. Then almost every point lies in infinitely many of them.
:::

The second part speaks about chances. Independent means: the chance that any finite choice of the events all happen is the product of their chances. If one waits for infinitely many independent events and the sum of the chances is infinite, [the chance that none of the later ones happens][^product] is $0$.

[^product]: The chance that none of $A_n, \dots, A_m$ happens is the product of the numbers $1 - P(A_k)$. As $1 - p \le e^{-p}$, it is at most $e$ to the power of minus the sum of the $P(A_k)$, and this tends to $0$ when $m$ grows.

Without independence this is false. The intervals $\left[0, \frac1n\right]$ have lengths with an infinite sum. But each point $x > 0$ lies only in those with $n \le \frac1x$.

:::pause
Toss a fair coin for ever, each toss independent of all others. For $n \ge 2$ let $A_n$ be the event that just after the $n$-th toss come at least $2\log_2 n$ heads in a row. How often does this happen?
+++
The chance of $A_n$ is at most $\frac1{n^2}$, since it asks for at least $2\log_2 n$ heads. The sum is finite. So with probability $1$ it happens only finitely often. From some toss on there is never again a row of heads that is so long for its place.
:::

::drills often

## How close do fractions come?

At the end a question about numbers that sounds as if it had nothing to do with length. Every irrational number $x$ has [infinitely many fractions][^dirichlet] $\frac pq$ that are closer to it than $\frac1{q^2}$. Can one do better? Can one have infinitely many that are closer than $\frac1{q^3}$, or $\frac1{q^{2.01}}$?

[^dirichlet]: [How close can a fraction come?](/atom/nt.approx.dirichlet) The proof puts $q + 1$ numbers into $q$ drawers.

There are numbers for which this is possible. But put an umbrella of length $\frac2{q^3}$ over each fraction with the denominator $q$. In $[0, 1]$ there are at most $q + 1$ such fractions. So together these umbrellas have at most the length $\frac{2(q + 1)}{q^3} \le \frac4{q^2}$. And the sum of $\frac4{q^2}$ over all $q$ is finite!

So almost every number is under only finitely many umbrellas. Among the numbers that one gets by chance, nearly none can be reached so well. For the exponent $2$ the same calculation gives lengths of about $\frac2q$, and their sum is infinite. There the argument says nothing, and there the answer is indeed different.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Almost everywhere is as good as everywhere, if one may give away a set of small size. This set can in general not have the size $0$.
- For one accuracy the late points form shrinking sets. On a space of finite size their sizes tend to $0$. For all accuracies share the budget: $\frac\varepsilon2, \frac\varepsilon4, \frac\varepsilon8, \dots$
- A function that is built step by step on the line is continuous on a closed set that misses little. That is less than being continuous at the points of the set.
- If the sizes of a sequence of sets have a finite sum, almost every point lies in only finitely many of them.
:::

:::write proof proof | From memory
Let $X$ have finite size, and let measurable real functions $f_1, f_2, \dots$ tend to the measurable real function $f$ at every point. Let $\varepsilon > 0$. Find a set $B$ of size less than $\varepsilon$ outside which they tend to $f$ uniformly.
+++ hint
For the accuracy $\frac1k$ and the time $N$ look at the points that have a larger error at some time $n \ge N$.
+++
Let $S_{k,N}$ be the set of the points $x$ with $|f_n(x) - f(x)| > \frac1k$ for some $n \ge N$. For fixed $k$ these sets shrink when $N$ grows, and no point lies in all of them, because the errors at $x$ tend to $0$. As $X$ has finite size, their sizes tend to $0$. Choose $N_k$ such that $S_{k,N_k}$ has a size less than $\frac\varepsilon{2^k}$. Let $B$ be the union of these sets for $k = 1, 2, \dots$ Its size is less than $\varepsilon$. If $x$ is not in $B$, then for each $k$ we have $|f_n(x) - f(x)| \le \frac1k$ for all $n \ge N_k$, and $N_k$ does not depend on $x$.
:::

## Problems

:::write fractions proof | Few very good fractions
Let $\varepsilon > 0$ be fixed. Show that almost every number $x$ has only finitely many fractions $\frac pq$, with $q \ge 1$, that are closer to it than $\frac1{q^{2+\varepsilon}}$. Then find a single set of length $0$ that is good for all $\varepsilon > 0$ at once.
+++ hint
Begin with $x$ in $[0, 1]$, and collect for each $q$ the points that are close to some fraction with the denominator $q$.
+++
For $q \ge 1$ let $A_q$ be the set of all $x$ in $[0, 1]$ with $\left|x - \frac pq\right| < q^{-2-\varepsilon}$ for some whole number $p$. Then $-1 < p < q + 1$, so there are at most $q + 1 \le 2q$ such $p$, and $A_q$ has at most the length $2q \cdot 2q^{-2-\varepsilon} = 4q^{-1-\varepsilon}$. These numbers have a finite sum. So almost every $x$ lies in only finitely many $A_q$, and for each $q$ only finitely many $p$ are possible. If $x$ is moved by a whole number, so are its fractions, so the claim holds on the whole line. For all $\varepsilon$ at once take the exceptional sets for $\varepsilon = 1, \frac12, \frac13, \dots$ Their union has the length $0$, and each $\varepsilon > 0$ is larger than one of these numbers. A fraction that is good for the larger exponent is good for the smaller one. ([The problem on its own](/atom/x.ana.integrate.few-good-fractions).)
:::

:::write tame proof | Every sequence can be tamed
Let $f_1, f_2, \dots$ be any real measurable functions on $[0, 1]$, as large and wild as you like. Show that there are numbers $c_n > 0$ such that $c_nf_n(x)$ tends to $0$ at almost every point $x$.
+++ hint
For each $n$ there is a height that $|f_n|$ exceeds only on a very small set.
+++
For fixed $n$ the sets of the points with $|f_n(x)| > K$ shrink when $K = 1, 2, 3, \dots$ grows, and they have nothing in common. So there is $K_n \ge 1$ for which this set has a length less than $\frac1{2^n}$. These lengths have a finite sum. So almost every $x$ lies in only finitely many of these sets, and $|f_n(x)| \le K_n$ from some $n$ on. Take $c_n = \frac1{nK_n}$. Then $|c_nf_n(x)| \le \frac1n$ from some $n$ on.
:::
