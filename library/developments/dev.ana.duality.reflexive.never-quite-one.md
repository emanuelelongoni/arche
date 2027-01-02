---
id: dev.ana.duality.reflexive.never-quite-one
title: When does a best one exist?
status: draft
commission: the reading "when-does-best-exist" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.reflexive.never-quite-one/checks/
mathematics: dev.ana.duality.reflexive.never-quite-one/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

You may choose a continuous function $h$ on the interval from $0$ to $1$. Its values must lie between $-1$ and $1$. You receive the area under $h$ over the left half, and you pay the area under $h$ over the right half:

$$f(h) = \int_0^{1/2}h(t)\,dt - \int_{1/2}^1h(t)\,dt .$$

It is clear what to do: be high on the left and low on the right. Let $h$ be $1$ at first, fall steeply around the middle, and be $-1$ at the end.

:::write guess line
What is the most that you can earn, and which function earns it?
:::

## Nearly is not enough

:::pause steep
Let $0 < s \le \frac12$. Let $h$ be $1$ up to $\frac12 - s$, then [fall in a straight line][^steep] to $-1$ at $\frac12 + s$, and stay there. How much does it earn? Can any continuous function earn exactly $1$?
+++
One loses two small triangles with the area $\frac s2$ each. So the earning is $1 - s$, and it comes as near to $1$ as one likes.

To earn $1$, both halves must bring $\frac12$. The left half brings $\frac12$ only if $h = 1$ on all of it, because $h \le 1$ and $h$ is continuous. In the same way $h = -1$ on the whole right half. At $\frac12$ this is a contradiction. *There is no best function.*
:::

[^steep]: ![steep]
  Three functions that fall more and more steeply. The two shaded triangles are what the first one loses.

:::recall guess
This was your guess. If you named the function that is $1$ on the left and jumps to $-1$ in the middle, you have seen the way out as well: it is a best one, only it does not belong to the space.
:::

This is no curiosity. Whoever looks for a shortest curve, a cheapest plan or a state of least energy, first of all looks for something *that need not exist*. In the nineteenth century even great mathematicians took the existence for granted, and it was wrong.

The usual way to prove that a best one exists has four steps. It is called the *direct method*.

1. Take candidates $x_1, x_2, \dots$ whose values tend to the best possible value.
2. Show that a part of them converges, in some sense, to an $x$.
3. Show that $x$ is still allowed.
4. Show that $x$ is at least as good as the candidates promise.

:::pause which
Which of the steps fails for the functions with the steep fall?
+++
In the space of the continuous functions, with the largest $|h(t)|$ as length, it is the second. For any $t < \frac12$ their values tend to $1$, for any $t > \frac12$ to $-1$. No continuous function could be the limit, not even [in the weak sense][^point].

But it depends on the sense in which one asks for a limit. Take the space $L^1$ of the integrable functions, with the area between $|h|$ and the axis as length. There two functions that differ only on a set of the length $0$ count as the same. In this space they do converge, to the function that jumps from $1$ to $-1$: the distance is the area of the two triangles, $s$. Then the third step fails, because no continuous function differs from the jump only on a set of the length $0$. It would have to be $1$ on the whole left half and $-1$ on the whole right half, and at $\frac12$ both at once.
:::

[^point]: The value at a point is a measurement of the continuous functions. A weak limit $h$ would satisfy $h(t) = 1$ for $t < \frac12$ and $h(t) = -1$ for $t > \frac12$.

If one asks only for weak convergence, steps three and four are often easy. A [closed convex set contains the weak limits](/read/dev.ana.duality.mazur.fine-stripes) of its points. If $f$ is a bounded linear function, as in our problem, then $f(x_n) \to f(x)$. And if one looks for a shortest vector, one has $\|x\| \le \liminf\|x_n\|$ for a weak limit $x$. So everything hangs on the second step. *In which spaces has every bounded sequence a part that converges weakly?*

::drills steps

## Measuring the measurements

We know one kind of ball that is compact in a weak sense: [the balls of dual spaces][^dual]. The unit ball of $X^{**}$ is compact, if one asks only at the elements $f$ of $X^*$. And $X$ sits in $X^{**}$: every vector $x$ gives the number $f(x)$ to each $f$. If there is nothing else in $X^{**}$, the ball of $X$ itself is compact.

[^dual]: [How does one get compactness back?](/read/dev.ana.duality.alaoglu.one-question-at-a-time) There the ball of $X^*$ was compact if one asks at the vectors of $X$. Here this is used for $X^*$ in place of $X$.

A Banach space $X$ is *reflexive* if every bounded linear function $\psi$ on $X^*$ has the form $\psi(f) = f(x)$ with some $x \in X$. In short: the measurements have no other measurements than the vectors.

:::atom ana.duality.reflexive | Reflexive spaces
Let $X$ be a real Banach space with the closed unit ball $B$, and $J : X \to X^{**}$ the map with $J(x)(f) = f(x)$.

(a) (Goldstine) $J(B)$ is dense in the unit ball of $X^{**}$ for the weak-star topology.

(b) $X$ is reflexive if and only if $B$ is compact in the weak topology.

(c) $\ell^p$ is reflexive for $1 < p < \infty$. The spaces $c_0$ and $\ell^1$ are not reflexive.
:::

:::write chain proof | Go up twice
Use the [measurements of the spaces of sequences](/read/dev.ana.duality.banach-limit.never-settles) to show that $\ell^p$ is reflexive for $1 < p < \infty$, and that $c_0$ is not. (In short: $(\ell^p)^* = \ell^q$ with $\frac1p + \frac1q = 1$, by $f(x) = \sum x_ny_n$; $(c_0)^* = \ell^1$; $(\ell^1)^* = \ell^\infty$.)
+++ hint
For which $p$ is the measurement of $\ell^q$ again given by a sequence, and in which space does this sequence lie?
+++
A measurement $f$ of $\ell^p$ belongs to a $y$ in $\ell^q$. So a bounded linear $\psi$ on $(\ell^p)^*$ is a bounded linear function of $y$. As $1 < q < \infty$, it is again given by a sequence $x$, which lies in $\ell^p$: $\psi(f) = \sum x_ny_n = f(x)$. This is what reflexive means.

For $c_0$ the measurements belong to the $y$ in $\ell^1$, and the measurements of $\ell^1$ to *all* bounded sequences. For example $\psi(f) = \sum y_n$, with the sequence $(1, 1, 1, \dots)$. If $\psi$ came from an $x$ in $c_0$, then $x_n = \psi(f)$ for $y = e_n$, so $x_n = 1$ for all $n$. This $x$ is not in $c_0$.
:::

Goldstine's theorem says that the vectors of the ball are everywhere among the elements of the larger ball, so close that no finite number of questions can tell the difference, if the answers are read only up to a given error. The sequence of ones, for example, is no null sequence. But finitely many $f$ from $\ell^1$ cannot tell it from $(1, \dots, 1, 0, 0, \dots)$ up to a given error, if there are enough ones.

And the question from above? By a theorem of Eberlein and Šmulian, which we only quote, the reflexive spaces are exactly the Banach spaces in which every bounded sequence has a part that converges weakly. We shall do without it and use the compactness of the ball.

Every real Hilbert space is reflexive: by [Riesz's theorem](/atom/ana.measure.riesz) its measurements are the inner products with its vectors, and one uses this twice. The spaces $L^p$ for $1 < p < \infty$ are reflexive too. This rests on the fact, which we only quote, that their measurements are the integrals against the functions of $L^q$ with $\frac1p + \frac1q = 1$, and again one goes up twice. The continuous functions on $[0, 1]$ are not. The reason is the example from the beginning, as the next section shows.

::drills reflexive

## The best one exists

:::write nested proof | Better and better
Let $X$ be reflexive, $C \subseteq X$ closed, convex and not empty, and $x \in X$. Let $d$ be the infimum of the distances $\|x - y\|$ for $y \in C$, and let $C_n$ be the set of the $y \in C$ with $\|x - y\| \le d + \frac1n$.

1. Which properties have the sets $C_n$?
2. Why have they a common point, and what does it do?
+++ hint
A set that is closed and convex is also closed in the weak sense.
+++
1. They are not empty, by the choice of $d$. They are convex, closed and bounded, and each contains the next.

2. By Mazur's theorem they are closed in the weak topology. They lie in some ball $rB$, and this is compact in the weak topology, because $X$ is reflexive. If their common part were empty, finitely many of them would already have nothing in common. But the common part of finitely many is the last one of them. So there is a point $c$ in all $C_n$. It lies in $C$, and $\|x - c\| \le d + \frac1n$ for all $n$, that is, $\|x - c\| \le d$.
:::

No sequence was chosen. *One looks at the sets of all almost best points and lets them shrink.*

:::atom ana.duality.nearest | Best points in reflexive spaces
Let $X$ be a reflexive real Banach space.

(a) Let $C \subseteq X$ be closed, convex and not empty, and let $x \in X$. There is $c \in C$ with $\|x - c\| \le \|x - y\|$ for all $y \in C$.

(b) For every $f \in X^*$ there is $x \in X$ with $\|x\| \le 1$ and $f(x) = \|f\|$.

(c) Both can fail in a Banach space that is not reflexive. Let $f(x) = \sum_{n \ge 1}2^{-n}x_n$ on $c_0$. Then $f$ has no largest value on the unit ball, and the closed convex set $\{x \in c_0 : f(x) = 1\}$ has no point of least norm.
:::

Part (b) is proved in the same way, with the sets of the $y$ in the ball with $f(y) \ge \|f\| - \frac1n$. So the opening of this page shows that the continuous functions on $[0, 1]$ are *not* a reflexive space.

:::pause shortest
Look at (c). Every $x$ in $c_0$ with $f(x) = 1$ is longer than $1$. Find such $x$ whose lengths tend to $1$.
+++
Let $x$ have $N$ equal entries $s$ and then zeros. Then $f(x) = s(1 - 2^{-N})$, so $s = \frac1{1 - 2^{-N}}$, and this is the length of $x$. For growing $N$ it tends to $1$. None of them is shortest, and the "limit" $(1, 1, 1, \dots)$ is missing in $c_0$.
:::

In a Hilbert space [the nearest point was found](/read/dev.lin.spectral.infinite.one-entry-for-each-number) with the parallelogram, without any compactness, and there it is the only one. In a reflexive space there can be several: in the plane with $\max(|a|, |b|)$ as length, all points $(1, b)$ with $|b| \le 1$ are nearest to $0$ on the line $a = 1$.

How special are reflexive spaces? A deep theorem of James says: if *every* bounded linear $f$ on a Banach space has a largest value on the unit ball, then the space is reflexive. We only quote it.

::drills best

## Change the space

And what can you do with a task like the one at the beginning, if the space is not reflexive? One can ask a larger space.

Let $L^\infty$ be the space of the measurable functions on $[0, 1]$ that are bounded outside a set of length $0$. Two functions that differ only on a set of length $0$ count as the same, and the length of $h$ is the smallest $C$ with $|h| \le C$ outside such a set. We quote that $L^\infty$ is the dual space of the space $L^1$ of the integrable functions: the function $h$ measures $g$ by $\int g\,h$, and the lengths fit. So by the theorem of Banach and Alaoglu its closed unit ball is compact in the weak-star topology. Our $f$ is $f(h) = \int g\,h$ with $g = 1$ on the left and $-1$ on the right. This $g$ lies in $L^1$, so $f$ is continuous for this topology. Hence a best function exists: $h = g$, with its jump.

This is the pattern of much of modern analysis. *First enlarge the space until a best element exists for a cheap reason. Then study this element, and perhaps find that it was a good function all along.*

For a bounded linear $f$ on the closed unit ball of $X$ such a larger space always exists: take $X^{**}$, and in place of $f$ the function $\psi \mapsto \psi(f)$. It continues $f$, and it is continuous for the weak-star topology, so it has a largest value on the ball of $X^{**}$. This value is $\|f\|$, no more than one could come near to before. (Another continuation of $f$ [need not have a largest value][^other].) But the elements of $X^{**}$ may be hard to describe. One would like to take a smaller dual space, or $X$ itself, but [there are spaces that are none](/read/dev.ana.duality.krein-milman.ball-without-corners).

[^other]: Take $X = \ell^1$ and $f(x) = \sum\frac n{n + 1}x_n$, as in the first problem below. The elements $\psi$ of $X^{**}$ measure bounded sequences, among them the $e_n$. Put $F(\psi) = \sum\frac n{n + 1}\psi(e_n)$. If one lets $\psi$ measure $N$ suitable signs followed by zeros, one sees that $\sum_{n \le N}|\psi(e_n)| \le \|\psi\|$. So the series converges, and $|F(\psi)| < 1$ if $\|\psi\| \le 1$. For a vector $x$ in place of $\psi$ one has $\psi(e_n) = x_n$, so $F$ continues $f$. And $F$ comes as near to $1$ as one likes, already at the vectors $e_n$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A continuous linear function on a ball need not have a largest value, and a closed convex set need not have a shortest vector.
- To prove that a best one exists: take almost best ones, find a weak limit, show that it is allowed and as good as promised.
- A space is reflexive if its measurements have no other measurements than its vectors. This is so exactly if its ball is weakly compact.
- $\ell^p$ with $1 < p < \infty$ and Hilbert spaces are reflexive. $c_0$, $\ell^1$ and the continuous functions are not.
:::

## Problems

:::write ell-one proof | A set without a shortest vector
On $\ell^1$ let $f(x) = \sum_{n \ge 1}\frac{n}{n + 1}\,x_n$. Show that $\|f\| = 1$, that $f(x) = 1$ for no $x$ with $\|x\| \le 1$, and that the closed convex set $f = 1$ has no shortest vector. Which vectors come close?
+++ hint
Try the vectors $s\,e_n$.
+++
$|f(x)| \le \sum\frac n{n + 1}|x_n| \le \|x\|$, and for $x \ne 0$ the last step is strict, since every factor is less than $1$. So $|f(x)| < 1$ for $\|x\| \le 1$. And $f(e_n) = \frac n{n + 1} \to 1$, so $\|f\| = 1$.

If $f(x) = 1$, then $\|x\| > 1$. The vectors $\frac{n + 1}ne_n$ have $f = 1$ and the lengths $1 + \frac1n$. So the infimum of the lengths is $1$, and it is not reached. The best candidates run away.
:::

:::write convex proof | The lowest point of a convex landscape
Let $X$ be a reflexive real Banach space, and let $\varphi : X \to \mathbb R$ be continuous and convex, with $\varphi(x) \to \infty$ for $\|x\| \to \infty$. Show that $\varphi$ has a smallest value.
+++ hint
Which sets take the place of the $C_n$?
+++
Let $s$ be the infimum of $\varphi$, perhaps $-\infty$, and let $s_1 > s_2 > \cdots$ be numbers that tend to $s$. The sets $C_n = \{x : \varphi(x) \le s_n\}$ are not empty. They are closed since $\varphi$ is continuous, convex since $\varphi$ is convex, and bounded since $\varphi$ is large far away. As before, they have a common point $c$. Then $\varphi(c) \le s_n$ for all $n$, so $\varphi(c) \le s$. In particular $s$ is not $-\infty$, and $\varphi(c) = s$.
:::

:::write closed proof | Closed subspaces inherit it
Let $X$ be reflexive and $Y$ a closed subspace. Show that $Y$ is reflexive. Conclude that no reflexive space contains a closed subspace that is isomorphic to $c_0$ with the same norm.
+++ hint
Use the description by the unit ball. How are the measurements of $Y$ and of $X$ related?
+++
The unit ball of $Y$ is the set of the vectors of $B$ that lie in $Y$. $Y$ is closed and convex, so by Mazur's theorem it is weakly closed, and a closed part of a compact set is compact. So the unit ball of $Y$ is compact for the measurements of $X$. By the theorem of Hahn and Banach the measurements of $Y$ are exactly the restrictions of measurements of $X$. So it is compact for the measurements of $Y$, and $Y$ is reflexive. As $c_0$ is not reflexive, it cannot be such a $Y$.
:::
