---
id: dev.top.most.one-bound.hair-wide-targets
title: If each point has its own bound, is there a common one?
status: draft
commission: the reading "when-one-bound-serves-somewhere" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.most.one-bound.hair-wide-targets/checks/
mathematics: dev.top.most.one-bound.hair-wide-targets/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Put [a target at each of the places][^targets] $\sqrt2, \sqrt3, \sqrt5, \sqrt7, \sqrt{11}, \dots$, one for every prime number. Then walk from $0$ with a fixed stride $x$: to $x$, to $2x$, to $3x$, and so on. No stride hits two of these places exactly. For from $nx = \sqrt p$ and $mx = \sqrt q$ it would follow that $\sqrt{\frac pq} = \frac nm$ is a fraction, and for two different primes it is not.

[^targets]: ![targets]
  The places $\sqrt p$ for the first primes, and a walk with the stride $1.1$.

Now give each target a width, so that you only have to step into it. The target is an open interval around its place: its two ends do not count. Make the first a hand wide, the second a hair, the third a thousandth of a hair, as narrow as you like and narrower each time.

:::write guess line
Is there a stride that hits infinitely many of the targets? And is there one between $1$ and $1.01$? Guess.
:::

Each target alone is easy to hit, for one can choose the stride to suit it. But a stride that is made for one target will hardly suit the next. The question is what a single stride can do for all of them.

## A small change, far away

Do not walk with one stride. Send out a crowd, with all the strides from $1$ to $1.01$. After $n$ steps they are spread over the places from $n$ to $1.01n$. At first these are short pieces with [wide gaps between them][^tiles]. But they grow. After $100$ steps the crowd covers the places from $100$ to $101$, after $101$ steps those from $101$ to $102.01$, and from there on each piece begins before the last one has ended. *The strides from $1$ to $1.01$, all together, reach every place from $100$ on.*

[^tiles]: ![tiles]
  The same for the strides from $1$ to $1\tfrac14$. The pieces from $n$ to $\tfrac54n$ leave no gap from $4$ on.

It is the same for all strides between $a$ and $b$, where $0 < a < b$. The pieces from $na$ to $nb$ overlap as soon as $nb > (n + 1)a$, that is, for $n > \frac a{b - a}$.

::live top-most/strides

So a target that lies far away can be hit by a small change of the stride, no matter how narrow it is. And when it is hit, the stride may still be changed a little without losing the hit, because the target has a width and its ends do not belong to it. There is room. This is [the move that Baire's theorem needs][^recall].

[^recall]: In a complete metric space countably many open dense sets have a point in common in every ball. One finds it with balls inside balls, [each of which meets one more demand](/read/dev.top.most.baire.keep-some-room). The points that miss some of the sets form a *meagre* set, and *most* points means all others.

Say it with sets. Let $U$ be the union of all targets, and let $G_N$ be the set of all strides $x > 0$ that hit $U$ at some step after the first $N$. Then $G_N$ is open: a little more or less does not spoil the hit. And $G_N$ is dense: between any $a$ and $b$ there is a stride that hits a target far enough away. So by [Baire's theorem][^line] most strides lie in all the $G_N$, and there is one of them between any $a$ and $b$. Such a stride hits at some step after the first, at some step after the first hundred, after the first million. It hits infinitely often. And these are infinitely many different targets, for the walker goes on beyond every place, and finitely many of the targets do not.

[^line]: The strides $x > 0$ alone are not a complete space, for $1, \frac12, \frac13, \dots$ converges to $0$. So add to each $G_N$ all negative numbers. This gives an open dense set of the whole line, and the line is complete. The strides that miss some $G_N$ form a meagre set.

For infinitely many *hits* we have used only two things: the targets are open, and together they go on without end. For infinitely many *different* targets we have used one thing more, that no single target goes on without end.

:::atom top.most.strides | Some stride hits infinitely often
Let $U$ be an open set of positive numbers that is not bounded. For most strides $x > 0$ there are infinitely many $n$ for which $nx$ lies in $U$. There is such a stride in every interval $(a, b)$ with $0 \le a < b$.
:::

::drills hits

## Fading along every stride

Now turn the question round. Let $f$ be a function of the positive numbers. Suppose that it fades along every stride: for each $x > 0$ the values $f(x), f(2x), f(3x), \dots$ go to $0$. Does $f(t)$ go to $0$ when $t$ grows?

It looks clear. Let $\varepsilon > 0$. For the stride $x$ there is a number $N$ such that $|f(nx)| \le \varepsilon$ for all $n \ge N$. Take the largest of these numbers $N$, and after that everything is small.

:::pause no
Is this a proof?
+++
There are infinitely many strides, and infinitely many numbers $N$ need not have a largest one. Let $f$ be $1$ at the places $\sqrt2, \sqrt3, \sqrt5, \dots$ and $0$ everywhere else. Each stride hits at most one of these places, so $f$ fades along each stride. But $f$ itself does not fade.
:::

Take an $\varepsilon$ smaller than $1$. Then in the example the numbers $N$ have no bound, not even for the strides from $1$ to $1.01$. The stride $x = \frac1n\sqrt p$ hits at the $n$th step, where $f$ is $1$, so its $N$ is larger than $n$. And for every prime $p$ from $10\,000$ on, some $n$ gives a stride $\frac1n\sqrt p$ between $1$ and $1.01$.

The function of the example is not continuous: at each place $\sqrt p$ it has the value $1$, and its limit there is $0$. Let us now ask for a *continuous* $f$ that fades along every stride. Fix $\varepsilon > 0$, and sort the strides from $1$ to $2$ by their numbers: let $F_N$ be the set of all $x$ in $[1, 2]$ with $|f(nx)| \le \varepsilon$ for all $n \ge N$.

- Each $x$ lies in some $F_N$. That is what we have supposed.
- Each $F_N$ is closed. For one single $n$ the condition $|f(nx)| \le \varepsilon$ describes a closed set, because $f$ is continuous. And $F_N$ is [the intersection of these sets][^all] for all $n \ge N$.

[^all]: An intersection of closed sets is closed, however many there are. This is why the condition says *for all* $n \ge N$. For a union, *for some* $n$, one could not conclude it.

So countably many closed sets fill the interval $[1, 2]$, which is complete. By Baire's theorem one of them, $F_N$, contains a whole interval from $c$ to $d$ with $c < d$. On this interval *one* number $N$ serves for all strides.

:::pause
Now finish the proof. You know that $|f(nx)| \le \varepsilon$ for all $x$ between $c$ and $d$ and all $n \ge N$. Why is $|f(t)| \le \varepsilon$ for all large $t$?
+++
The strides between $c$ and $d$, all together, reach every place that is far enough away, and if it is far enough, after more than $N$ steps. So each large $t$ is $nx$ with such an $x$ and with $n \ge N$. Hence $|f(t)| \le \varepsilon$.
:::

:::atom top.most.strides | Croft’s theorem
Let $f$ be a continuous function of the positive real numbers. If $f(nx) \to 0$ for each $x > 0$ when $n$ runs through $1, 2, 3, \dots$, then $f(t) \to 0$ for $t \to \infty$.
:::

Baire's theorem did not give one number for all strides from $1$ to $2$. It gave one for a short interval of them, and we have no idea where it lies. It was enough, because the multiples of a short interval cover everything that is far away. Only now, when we know that $f(t)$ goes to $0$, do we see that one number serves for all strides from $1$ to $2$: if $|f(t)| \le \varepsilon$ for all $t > A$, take any whole number $N > A$.

## One bound, somewhere

The proof had a shape that can be used again.

1. *To each point belongs a number.* It may depend on the point as wildly as it likes.
2. *Collect the points for which the number $m$ is good enough.* This gives countably many sets, and they fill the space.
3. *The sets are closed.* Here we use that the functions are continuous: then each condition $|f(x)| \le m$ describes a closed set.
4. So, if the space is complete and not empty, one of the sets contains a ball, and *on this ball one number is good enough*.

The simplest theorem of this shape speaks about bounds.

:::atom top.most.one-bound | One bound on some ball
Let $X$ be a complete metric space, and let $T$ be a set of continuous functions $X \to \mathbb R$. Suppose that at each single point $x$ the values $f(x)$ of all $f$ in $T$ are bounded. Then every ball of $X$ contains a ball on which one bound serves for all $f$ in $T$ and all points.
:::

For let $F_m$ be the set of all $x$ with $|f(x)| \le m$ for all $f$ in $T$. As an intersection of closed sets it is closed, and the sets $F_1, F_2, F_3, \dots$ fill $X$. So one of them contains a ball that lies in the given one. (Its radius can be made smaller. But it may have the same points, as in a space with one point only.)

Compare this with [what compactness does](/atom/top.compact.sequential). There each point has a bound that is also good *near* the point, and one concludes that one bound serves *everywhere*. Here each point has a bound for itself alone, and one concludes only that one bound serves *somewhere*. Can one do better if the space is both, complete and compact, like $[0, 1]$?

:::note
![tents]
*Higher and narrower.* The first four of the tents. Each point to the right of $0$ is soon passed by all of them, and at $0$ they are all $0$.
:::

:::atom top.most.false-one-bound | One bound everywhere?
Let $X$ be complete and compact, and let $T$ be a set of continuous functions $X \to \mathbb R$ whose values at each single point are bounded. Then one bound serves for all functions of $T$ and all points of $X$.
:::

Put up [tents over $[0, 1]$](/atom/top.most.false-one-bound.witness), the $n$th with its top at $\frac1n$, with the height $n$ and with its feet at $0$ and $\frac2n$. (Of the first tent only the left half stands over $[0, 1]$.) At $0$ all tents are $0$. At a point $x > 0$ only the finitely many tents with $\frac2n > x$ are not $0$. So at each point the values are bounded. But the tops grow without end. To the right of any point that is not $0$ one bound serves, and near $0$ none does.

::drills bounds

## What is one ball good for?

One ball somewhere, nobody knows where: that sounds like little. In Croft's theorem it was everything, because the multiples of an interval cover all that is far away. There are other settings in which a ball grows by itself.

Let $V$ be [a space of vectors with a length](/read/dev.ana.near.unit-ball.no-dents), and let $W$ be a linear subspace that contains a ball, with the centre $w$ and the radius $r$. Take any vector $v$. If it is short enough, shorter than $r$, then $w + v$ is in the ball. So it is in $W$, and so is the difference $v = (w + v) - w$. And if $v$ is long, some small multiple of it is short, lies in $W$, and with it $v$. So [$W$ is all of $V$][^grow]. *A subspace that is not everything contains no ball.*

[^grow]: ![grow]
  The ball around $w$ is moved to $0$ and then stretched. A subspace allows both.

The same with bounds. Let $V$ be complete, and let $T$ be a set of linear continuous functions $V \to \mathbb R$ whose values at each single vector are bounded. By the theorem there is an open ball, with centre $w$ and radius $r$, on which one number $c$ bounds them all. For a vector $v$ shorter than $r$ this gives

$$|f(v)| = |f(w + v) - f(w)| \le 2c \qquad \text{for all } f \text{ in } T .$$

The bound has moved to the ball around $0$. By stretching, $|f(v)| \le \frac{4c}r$ for all $v$ of length at most $1$. So for *linear* functions a bound at each single point gives one bound on the whole unit ball. This is [the principle of uniform boundedness](/atom/ana.fourier.uniform-boundedness), one of the main tools for spaces of infinitely many dimensions.

::drills balls

:::recall guess
This was your guess about the targets. Compare:
:::

There is such a stride, between $1$ and $1.01$ too, and it is no lucky exception. Most strides hit infinitely many targets. For one stride chosen by hand it may still be hard to say whether it is one of them.

:::write whole-proof proof | Croft’s theorem, with nothing in front of you
Let $f$ be continuous for all positive real numbers, and suppose that $f(nx) \to 0$ for each $x > 0$. Prove that $f(t) \to 0$ for $t \to \infty$. Mark the place where it is used that $f$ is continuous.
+++ hint
Fix $\varepsilon$. For which strides is the number $N$ good enough? Give this set a name.
+++ hint
One of the sets contains an interval from $c$ to $d$. From which $n$ on do the intervals from $nc$ to $nd$ overlap?
+++
Let $\varepsilon > 0$. For $N \ge 1$ let $F_N$ be the set of all $x \in [1, 2]$ with $|f(nx)| \le \varepsilon$ for all $n \ge N$. **As $f$ is continuous**, the set of all $x \in [1, 2]$ with $|f(nx)| \le \varepsilon$ is closed for each $n$, and so is the intersection $F_N$. Every $x \in [1, 2]$ lies in some $F_N$. The interval $[1, 2]$ is a complete space, so by Baire's theorem some $F_N$ contains an interval $(c, d)$ with $c < d$.

Let $M \ge N$ be a whole number larger than $\frac c{d - c}$. For $n \ge M$ we have $nd > (n + 1)c$. So the intervals $(nc, nd)$ with $n \ge M$ overlap, each with the next, and they cover all $t > Mc$. Each such $t$ is $nx$ with $x \in F_N$ and $n \ge M \ge N$. Hence $|f(t)| \le \varepsilon$ for all $t > Mc$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If each point has a number, collect the points for which the number $m$ is good enough. Then ask whether these sets are closed.
- *For all* keeps sets closed, *for some* does not. So write the condition with *for all*.
- Continuous functions on a complete space that is not empty: from a bound at each point one gets one bound on some ball. There need not be one everywhere.
- Then ask what makes a ball grow: the multiples of an interval, the moves of a linear space. The same idea shows: if $T$ is a continuous linear map between two complete spaces of vectors with a length, and $Tx = y$ can be solved for every $y$, then [it can be solved at a bounded price](/read/dev.ana.measure.open-mapping.half-and-half-again), with an $x$ that is at most $C$ times as long as $y$, with one $C$ for all $y$.
:::

## Problems

:::write other-way proof | The second theorem from the first
Derive Croft's theorem from the theorem about strides that hit infinitely often, without using Baire's theorem again.
+++ hint
Suppose that $f(t)$ does not go to $0$. Which set $U$ would you like to hit?
+++
Suppose that $f(t)$ does not go to $0$. Then there is $\varepsilon > 0$ such that $|f(t)| > \varepsilon$ for arbitrarily large $t$. The set $U$ of all $t > 0$ with $|f(t)| > \varepsilon$ is open, because $f$ is continuous, and it is not bounded. So some stride $x$ has $nx \in U$ for infinitely many $n$. Then $f(nx)$ does not go to $0$, against the assumption.
:::

:::write doubling proof | A walker who doubles
Now the walker does not take equal strides, but doubles: from $x$ to $2x$, $4x$, $8x$, and so on. Is there a continuous function $f$ of the positive numbers with $f(2^nx) \to 0$ for each $x > 0$ that does not go to $0$? Which line of the proof breaks?
+++ hint
Where are the strides from $1$ to $1.01$ after $n$ doublings? Do the pieces ever overlap?
+++ hint
Put a tent of height $1$ over a piece of $[2^n, 2^{n+1}]$ that corresponds to a very short piece of $[1, 2]$. The short pieces should leave every single point behind.
+++
There is one. Over the interval from $2^n$ to $2^{n+1}$, for $n \ge 2$, put a tent of height $1$ with its feet at $2^n$ and $2^n\bigl(1 + \frac1n\bigr)$, and let $f$ be $0$ elsewhere. It is continuous and does not go to $0$. Each $x > 0$ is $2^ky$ with an integer $k$ and $1 \le y < 2$, so $2^nx = 2^{n+k}y$. For $y = 1$ the value there is $0$. For $y > 1$ it is $0$ as soon as $n + k \ge 2$ and $\frac1{n + k} \le y - 1$, for then the point lies at the right foot of its tent or beyond it.

Baire's theorem still gives an interval of $x$ with one common $N$. But after $n$ doublings this interval covers the places from $2^nc$ to $2^nd$. If $d < 2c$, these pieces never overlap, and there are always gaps between them. What breaks is that the multiples cover everything far away.
:::

::problem x.top.most.dimension
