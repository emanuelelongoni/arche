---
id: dev.ana.measure.closed-graph.infinite-table
title: When does continuity come for nothing?
status: draft
commission: the reading "continuity-for-nothing" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.measure.closed-graph.infinite-table/checks/
mathematics: dev.ana.measure.closed-graph.infinite-table/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

An endless table of numbers $a_{ij}$ turns an endless list $x$ into another one:

$$y_i = a_{i1}x_1 + a_{i2}x_2 + a_{i3}x_3 + \cdots , \qquad i = 1, 2, 3, \dots$$

Suppose that this works for every list $x$ with a finite sum of squares: all the series converge, and the list $y$ again has a finite sum of squares. That is all we know. Nobody has promised a bound for the entries, and nobody has said how long $y$ can become.

:::write guess line
Could it be that lists $x$ of length $1$ are turned into lists of length $10$, others into lists of length $100$, others into lists of length $1000$, without end? Guess, and give a reason, or say what keeps you from giving one.
:::

An example is the table with $a_{ij} = \frac1{i + j}$. All its entries are positive, each row has an infinite sum, and [it is far from clear][^hilbert] what it does to a list. Which part of the work does one save, if one need not find a bound?

[^hilbert]: ![table]
  The table $\frac1{i + j}$, the stronger the shade the larger. Hilbert showed that there is a bound, and Schur that no list becomes more than $\pi$ times as long.

## Three sentences on a sequence

Let $T : X \to Y$ be linear. To prove that it is continuous, one takes $x_n \to x$ and has to show $Tx_n \to Tx$. That contains two things: that the $Tx_n$ converge at all, and that they converge to the right place. Let us write three sentences.

- (A) $x_n \to x$.
- (B) $Tx_n \to y$ for some $y$.
- (C) $y = Tx$.

*Continuous* means: from (A) follow (B) and (C). The next theorem makes a present of (B).

:::atom ana.measure.closed-graph | The closed graph theorem
Let $X$ and $Y$ be complete normed spaces and $T : X \to Y$ linear. Suppose that whenever $x_n \to x$ in $X$ and $Tx_n \to y$ in $Y$, then $y = Tx$. Then $T$ is continuous.
:::

So from (A) *and* (B) one has to conclude (C). The hardest question, whether the images converge at all, need not be asked.

:::pause name
Where does the name come from? The *graph* of $T$ is the set of all pairs $(x, Tx)$. What does the assumption say about it?
+++
A pair $(x, y)$ is a limit of pairs $(x_n, Tx_n)$ of the graph exactly if (A) and (B) hold. The assumption says that such a limit belongs to the graph again. So the graph is closed in the space of all pairs, with $\|x\| + \|y\|$ as length.
:::

:::write graph proof | The graph as a space
Prove the theorem from [what we know about bijective maps](/read/dev.ana.measure.open-mapping.half-and-half-again): a bounded linear bijection between complete spaces has a bounded inverse.
+++ hint
The graph is itself a space. Which very simple map goes from the graph to $X$?
+++
The pairs $(x, y)$ form a complete space, since $X$ and $Y$ are complete. The graph is a subspace of it, because $T$ is linear, and it is closed by assumption. So the graph is complete.

The map $(x, Tx) \mapsto x$ from the graph to $X$ is linear and bijective, and it is bounded, because $\|x\| \le \|x\| + \|Tx\|$. So its inverse $x \mapsto (x, Tx)$ is bounded: there is $C$ with $\|x\| + \|Tx\| \le C\|x\|$. In particular $\|Tx\| \le C\|x\|$.
:::

The trick is to look at the bad map $T$ from the side: the way *back* from the pairs to $X$ is harmless.

::drills three

## The table

Now to the endless table. Both spaces are $\ell^2$, and $\ell^2$ is complete. So let $x^{(n)} \to x$ and $Tx^{(n)} \to y$. We have to show $y = Tx$.

Compare the two lists place by place. At the place $i$ stands on the one side the $i$th entry of $y$, and this is the limit of the $i$th entries of $Tx^{(n)}$. *So everything follows if each single row is a continuous function of $x$.*

:::pause row
The $i$th row gives the number $a_{i1}x_1 + a_{i2}x_2 + \cdots$, a limit of the finite sums $a_{i1}x_1 + \dots + a_{ik}x_k$. For fixed $k$ this finite sum is a *continuous linear function* of $x$, by the inequality of Cauchy and Schwarz. What does the principle of [one bound for all](/read/dev.top.most.one-bound.hair-wide-targets) say, if the sums converge for every $x$?
+++
For each single $x$ the finite sums are bounded, because they converge. So the norms of these linear functions have a common bound $c$, by the [principle of uniform boundedness](/atom/ana.fourier.uniform-boundedness). This means that for each $x$ all the finite sums are at most $c\,\|x\|$ in size. In the limit the whole row is so too. So the row is a continuous linear function of $x$.
:::

That is the whole proof. No entry was estimated.

:::atom ana.measure.everywhere-defined | Defined everywhere means bounded
(a) (Hellinger and Toeplitz) Let $H$ be a Hilbert space and $T : H \to H$ linear with $\langle Tx, y\rangle = \langle x, Ty\rangle$ for all $x, y \in H$. Then $T$ is bounded.

(b) Let $a_{ij}$ be numbers, and suppose that for every $x \in \ell^2$ each of the series $y_i = \sum_ja_{ij}x_j$ converges and that $\sum_i|y_i|^2 < \infty$. Then there is $C$ with $\sum_i|y_i|^2 \le C^2\sum_j|x_j|^2$ for all $x \in \ell^2$.
:::

:::recall guess
This was your guess. The answer is that it cannot happen. But the theorem does not tell the bound. For $\frac1{i + j}$ one still has to work to find $\pi$, and also to see that the table is defined everywhere.
:::

:::write symmetric proof | Symmetric maps
Prove (a). Take $x_n \to x$ and $Tx_n \to y$, and compare $\langle y, z\rangle$ with $\langle Tx, z\rangle$ for an arbitrary $z$.
+++ hint
Bring $T$ to the other side, where nothing depends on $n$.
+++
$$\langle y, z\rangle = \lim\langle Tx_n, z\rangle = \lim\langle x_n, Tz\rangle = \langle x, Tz\rangle = \langle Tx, z\rangle .$$
This holds for all $z$, so $y - Tx$ is perpendicular to everything, also to itself. So $y = Tx$.
:::

::drills table

## Why quantum mechanics is not defined everywhere

Read (a) backwards: *a symmetric operator that is not bounded cannot be defined on the whole space.*

Position and momentum in quantum mechanics are such operators. They act on complex functions $f(t)$ in $L^2(\mathbb R)$. Position multiplies by $t$, and momentum takes $f$ to $-if'$ (in suitable units). Let us begin with the functions that have a continuous derivative and are $0$ far out. On them both are symmetric: position because $t$ is real, and momentum [by integration by parts][^parts]. And neither is bounded. Position makes a function very long that lives far out, and momentum one that oscillates fast. So neither can be continued to a symmetric operator on the whole space.

[^parts]: $\int(-if')\bar g = \int f\,\overline{(-ig')}$, since $f\bar g$ is $0$ far out. For the bounds take a function $\phi$ of this kind that has the length $1$ and is $0$ outside of $[0, 1]$. The function $\phi(t - n)$ has the length $1$ too, and multiplied by $t$ at least the length $n$. The function $e^{int}\phi(t)$ has the length $1$, and momentum takes it to $e^{int}(n\phi - i\phi')$, which has at least the length $n - \|\phi'\|$.

:::pause position
Find a function $f$ in $L^2(\mathbb R)$ for which $t\,f(t)$ is not in $L^2(\mathbb R)$.
+++
For example $f(t) = \frac1{1 + |t|}$. The integral of $f^2$ is finite, and $t\,f(t)$ tends to $1$ for $t \to \infty$. The theorem has told us in advance that such an $f$ must exist: otherwise position would be a symmetric operator on the whole space.
:::

So for these operators one has to say on which vectors they are defined, and the choice matters. This is no carelessness of the physicists that could be repaired. There is no way to repair it.

## Where are the maps that are not continuous?

There [are linear maps that are not continuous](/read/dev.ana.operators.bounded.hairs-breadth). Where do they hide?

:::pause derivative
Let $X$ be the space of the functions on $[0, 1]$ with a continuous derivative, with $\max|h|$ as length. Let $Y$ be the space of all continuous functions on $[0, 1]$, also with the maximum as length, and let $T : X \to Y$ be $T h = h'$. Show that the assumption of the closed graph theorem holds, and that $T$ is not continuous. What is wrong?
+++
Let $h_n \to h$ uniformly and $h_n' \to g$ uniformly. Then $h_n(t) = h_n(0) + \int_0^th_n'$, and in the limit $h(t) = h(0) + \int_0^tg$. So $g = h'$, and the assumption holds. But $h_n(t) = \frac1n\sin n^2t$ tends to $0$, and the derivatives $n\cos n^2t$ do not.

So one of the two spaces is not complete. $Y$ is complete, since a uniform limit of continuous functions is continuous. So it must be $X$: a uniform limit of functions with a continuous derivative need not have a derivative.
:::

This is typical. A discontinuous linear map that one can write down is, in all examples of daily use, defined on a space that is not complete. On complete spaces of infinite dimension such maps exist too. But the reading above makes them with a basis of the whole vector space, and that there is such a basis is proved with the axiom of choice. *No formula comes out of this.* So if you write down a formula that makes sense for every vector of a complete space, and it is linear, expect it to be continuous. The theorem will usually prove it in two lines.

::drills formula

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a *linear* map between complete spaces is continuous, take $x_n \to x$ and assume that $Tx_n \to y$. One only has to show $y = Tx$.
- The proof looks at the graph as a space of its own, and goes back from there to $X$.
- A symmetric operator, or an endless table, that is defined on a whole Hilbert space is bounded.
- A symmetric operator that is not bounded is defined only on a part of the space.
:::

## Problems

:::write multiply proof | Which factors are allowed?
Let $g$ be a measurable function on $[0, 1]$ such that $gf$ is in $L^2$ for every $f$ in $L^2$. Show that $g$ is bounded, up to a set of length $0$. You may use that every sequence that converges in $L^2$ has a subsequence that converges at almost every point.
+++ hint
First show that $f \mapsto gf$ is bounded. Then try functions $f$ that are $1$ where $|g|$ is large and $0$ elsewhere.
+++
Let $f_n \to f$ and $gf_n \to h$ in $L^2$. For a subsequence both hold at almost every point. There $g f_n \to gf$, so $h = gf$. By the closed graph theorem there is $C$ with $\|gf\| \le C\|f\|$ for all $f$.

Let $A$ be the set where $|g| > C + \varepsilon$, and $f = 1$ on $A$ and $0$ elsewhere. If $A$ has the length $a$, then $(C + \varepsilon)^2a \le \|gf\|^2 \le C^2a$. So $a = 0$. This holds for every $\varepsilon > 0$, hence $|g| \le C$ almost everywhere.
:::

:::write projection proof | Projections
Let $X$ be complete and $P : X \to X$ linear with $P(Px) = Px$ for all $x$. Suppose that the image $U$ of $P$ and the kernel $W$ of $P$ are closed. Show that $P$ is continuous.
+++ hint
Let $x_n \to x$ and $Px_n \to y$. In which of the two subspaces lies $y$, and in which $x - y$?
+++
The $Px_n$ lie in $U$, so $y \in U$. The $x_n - Px_n$ lie in $W$, because $P(x_n - Px_n) = 0$, and they tend to $x - y$. So $x - y \in W$. Hence $Px = Py + P(x - y) = y + 0$, since $P$ does not change the vectors of its image. So $y = Px$, and $P$ is continuous.

Without closed subspaces this fails. Let $f$ be a linear function on $X$ whose values are numbers and which is not continuous. [Its kernel is not closed.](/read/dev.ana.operators.bounded.hairs-breadth) Choose $u$ with $f(u) = 1$ and put $Px = f(x)u$. Then $P(Px) = Px$, the image is the line through $u$, which is closed, and $P$ is not continuous.
:::

:::write moment proof | A weight that no sequence refuses
Let $y_1, y_2, \dots$ be real or complex numbers such that $\sum x_ny_n$ converges for every sequence $x$ in $\ell^2$, with entries of the same kind. Show that $\sum|y_n|^2 < \infty$. Do not try to build a bad $x$.
+++ hint
This is a table with one row.
+++
Take the table with the first row $y_1, y_2, \dots$ and zeros below. It turns $x$ into $\bigl(\sum x_ny_n, 0, 0, \dots\bigr)$. By (b) there is $C$ with $\bigl|\sum x_ny_n\bigr| \le C\|x\|$. Put $x_n = \overline{y_n}$ for $n \le N$ and $0$ for larger $n$. (For real numbers the bar changes nothing.) Then $S_N = \sum_{n \le N}|y_n|^2$ satisfies $S_N \le C\sqrt{S_N}$, so $S_N \le C^2$ for every $N$.
:::
