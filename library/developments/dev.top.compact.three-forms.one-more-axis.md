---
id: dev.top.compact.three-forms.one-more-axis
title: What does compactness mean for a distance?
status: draft
commission: the reading "what-compactness-mean-for-distance" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.compact.three-forms.one-more-axis/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

How many balls of radius $1$ fit into a ball of radius $2.5$, if they may touch and not overlap? In our space fewer than sixteen. For the volume of a ball grows with the cube of its radius, and $2.5^3 = 15.625$.

Now take the space of all sequences $x = (x_1, x_2, x_3, \dots)$ of real numbers with a finite sum of squares, and measure lengths as Pythagoras would, $|x| = \sqrt{x_1^2 + x_2^2 + \dots}$. It has [one axis for each of the numbers $1, 2, 3, \dots$][^ell] Put one centre on every axis: the sequences with $\sqrt2$ at one place and $0$ everywhere else. Any two of these centres have the distance $\sqrt{2 + 2} = 2$, so the balls of radius $1$ around them do not overlap. And each ball reaches no farther from the middle than $\sqrt2 + 1 < 2.5$.

So [infinitely many balls of radius $1$][^room] fit into one ball of radius $2.5$.

[^ell]: This space is called $\ell^2$. The sum of two such sequences belongs to it again, since $(a + b)^2 \le 2a^2 + 2b^2$. For these lengths $|x + y| \le |x| + |y|$: for the first $N$ coordinates this is known from $\mathbb R^N$, and then one lets $N$ grow. That it is complete is a known fact, which we quote.

[^room]: ![axes]
  Three of the axes, and three of the centres. Each new axis has room for one more ball.

:::write guess line | What is the difference?
Let the large ball be closed, that is, take all points at a distance of at most $2.5$ from the middle. It is bounded, and it contains its boundary. In our space such a ball is compact, and here it is not. What is missing? Guess in one line.
:::

## Closed and bounded

At school one learns that on the line the closed bounded sets are the good ones: every sequence in such a set has a subsequence that converges to a point of the set. Try this with the centres of the opening. Each single coordinate of the $n$-th centre is $0$ as soon as $n$ is large. So the only possible limit is the point $0$. But all centres have the distance $\sqrt2$ from $0$. Any two of them keep their distance $2$, and so no subsequence even comes close to itself.

The set of the centres is closed all the same. If a sequence of centres converges, with repetitions or not, then late members are closer to each other than $2$. So from some place on they are all the same centre, and this is the limit.

:::atom top.compact.false-bounded-closed | Not true in general
"In a complete metric space every closed and bounded subset is compact." The centres form a closed and bounded set in the space of sequences, and it is not compact.
:::

What *bounded* says is too weak. It says that one finite bound holds for all distances between points of the set. If the set is not empty, this means that it lies in one large ball. It does not say how much room there is inside for points that stay apart.

:::pause
Let $\varepsilon > 0$, and suppose that a set $X$ is a union of finitely many open balls of radius $\varepsilon$, say of $k$ balls. How many points can one choose in $X$ such that any two of them have a distance of at least $2 \varepsilon$?
+++
At most $k$. Two points in the same open ball of radius $\varepsilon$ have a distance less than $2 \varepsilon$. So there is at most one of the points in each ball.
:::

## Finitely many balls of every size

So let us demand this. A metric space is *totally bounded* if for every $\varepsilon > 0$ it is a union of finitely many balls of radius $\varepsilon$. The centres of these balls are called a [*net*][^net]: every point of the space is closer than $\varepsilon$ to one of finitely many points.

[^net]: ![net]
  A coarse net and a finer one. The number of points grows, but it is finite each time.

This is one half. The other half is that nothing is missing. A space is *complete* if every [Cauchy sequence](/read/dev.ana.near.nested.nowhere-to-meet) converges in it. The fractions between $0$ and $1$ are totally bounded and not complete, and the line is complete and not totally bounded. Neither of the two is compact. Together the two conditions are enough:

:::atom top.compact.three-forms | Three ways to say compact
For a metric space $X$ the following are equivalent.

(a) $X$ is compact: every covering by open sets has a finite part that covers.

(b) Every sequence in $X$ has a subsequence that converges in $X$.

(c) $X$ is complete and totally bounded.
:::

We go round once.

*From (a) to (b).* Let a sequence be given. In a compact space [there is a point at which the sequence crowds][^crowd]: every ball around it contains $x_n$ for infinitely many $n$. Choose from the ball of radius $1$ one member of the sequence, then a later one from the ball of radius $\frac12$, a later one from the ball of radius $\frac13$, and so on.

[^crowd]: Otherwise each point has a ball around it that contains $x_n$ for only finitely many $n$. The sets with this property form an ideal, so the whole space would have it. [Is there one margin for all points?](/read/dev.top.finite.induction.one-margin-for-all)

*From (b) to (c).* Let $(x_n)$ be a Cauchy sequence. Some subsequence has a limit, and then the whole sequence tends to it. So $X$ is complete. If $X$ were not totally bounded, there would be an $\varepsilon$ such that finitely many balls of radius $\varepsilon$ never cover $X$. Then one could choose points one after another, each outside the balls of radius $\varepsilon$ around the earlier ones. They keep apart by at least $\varepsilon$, as our centres did, and no subsequence converges.

*From (c) to (a).* This is the step that asks for an idea. Let a family of open sets cover $X$. Call a set *bad* if finitely many sets of the family never cover it. Suppose that $X$ is bad. The space is a union of finitely many balls of radius $1$. If all were good, $X$ would be good. So one of them is bad, say $B_0$. Now cover $X$ by finitely many balls of radius $\frac12$, and keep those that meet $B_0$. They cover $B_0$, so one of them is bad, say $B_1$. Go on with the radius $\frac14$, and so on. We get [bad balls $B_0, B_1, B_2, \dots$][^bad] of radius $1, \frac12, \frac14, \dots$, each of which meets the one before.

[^bad]: ![shrink]
  Each bad ball meets the one before and has half of its radius. The centres have nowhere to go but to a point.

Where do they go? The centres of $B_n$ and $B_{n+1}$ are closer than $2^{-n} + 2^{-n-1}$. The sum of all these numbers is finite, so the centres form a Cauchy sequence. *Since $X$ is complete, they have a limit $x$.* And now everything falls down. The point $x$ lies in some set $U$ of the family. Since $U$ is open, it contains a ball around $x$, and this contains all $B_n$ with large $n$. So a *single* set of the family covers $B_n$, and $B_n$ was not bad.

:::pause
Where did we use that the space is totally bounded, and where that it is complete? Which of the two would you miss for the fractions between $0$ and $1$?
+++
Finitely many balls of each radius are needed in order that one of them is bad. Completeness gives the point to which the bad balls shrink. For the fractions this point can be missing. Let $a = \frac1{\sqrt2}$, and let $U_j$ consist of all fractions in the interval that are farther than $\frac1j$ from $a$. The sets $U_1, U_2, U_3, \dots$ are open and cover the fractions, since $a$ is not a fraction. Finitely many of them always leave out all fractions very near to $a$. So a ball is bad for this covering as soon as it contains fractions as near to $a$ as one likes. For each $n$ take a fraction closer than $2^{-n-1}$ to $a$ as the centre of a ball of radius $2^{-n}$. These balls are bad, each meets the one before, and their centres tend to $a$, which is not in the space.
:::

**In $\mathbb R^n$.** For $n = 0$ the space has one point only, and all its subsets are compact, closed and bounded. Let $n \ge 1$. A bounded set in $\mathbb R^n$ lies in a cube, and a cube is a union of finitely many cubes with edges as short as one likes. Let the edges be shorter than $\frac{\varepsilon}{\sqrt n}$, so that two points of the same small cube are closer than $\varepsilon$. Choose one point of the set in each small cube that contains one. The balls of radius $\varepsilon$ around these points cover the set. So bounded sets are totally bounded there. Conversely, a union of finitely many balls of radius $1$ is bounded. A subset of $\mathbb R^n$ is complete [exactly if it is closed](/read/dev.ana.near.nested.nowhere-to-meet). So the rule from school holds in every finite dimension: *a subset of $\mathbb R^n$ is compact if and only if it is closed and bounded.*

::drills compact-or-not

## How thin must the late directions be?

In $\ell^2$ the axes are the trouble. So let us make a box that is thinner and thinner in the later directions. Let $a_1, a_2, a_3, \dots \ge 0$ be the edges, and let $Q$ consist of all points $x$ of $\ell^2$ with $0 \le x_n \le a_n$ for all $n$.

:::write box line | How thin?
Is $Q$ compact as soon as the edges $a_n$ tend to $0$? Guess, and think of the edges $1, \frac1{\sqrt2}, \frac1{\sqrt3}, \frac1{\sqrt4}, \dots$
:::

To cover $Q$ by finitely many balls of radius $\varepsilon$, one would like to look at the first $N$ coordinates only. These form a box in $\mathbb R^N$, and there finitely many points are enough. The others we would like to neglect. What do we neglect if we replace all coordinates after the $N$-th by $0$? The point moves by $\sqrt{x_{N+1}^2 + x_{N+2}^2 + \dots}$. This is at most $\sqrt{a_{N+1}^2 + a_{N+2}^2 + \dots}$, and if the sum is finite, one point of $Q$ moves so far. If the sum is infinite, there are points of $Q$ that move as far as one likes. So it is not enough that each late edge is short. *They have to be short all together.*

::live top-compact/edges

If the sum $a_1^2 + a_2^2 + \dots$ is finite, one can choose $N$ such that $a_{N+1}^2 + a_{N+2}^2 + \dots$ is less than $\frac{\varepsilon^2}4$. Then no point of $Q$ moves by $\frac\varepsilon2$ or more. Take a finite net for the radius $\frac\varepsilon2$ in the box of the first $N$ coordinates, and continue its points by zeros. They form a net for the radius $\varepsilon$ in $Q$. So $Q$ is totally bounded. It is closed in $\ell^2$, hence complete, and so it is compact. If the sum is infinite, $Q$ contains the points $(a_1, \dots, a_N, 0, 0, \dots)$, and their lengths grow beyond all bounds. Then $Q$ is not even bounded.

:::atom top.finite.box | Boxes with infinitely many edges
The box of all $x \in \ell^2$ with $0 \le x_n \le a_n$ for all $n$ is compact if and only if the sum of all $a_n^2$ is finite.
:::

So the box with the edges $1, \frac12, \frac13, \dots$ is compact. It has infinitely many directions, and still it is small. The box with the edges $\frac1{\sqrt n}$ is not.

:::recall box
That the edges tend to $0$ is not enough. The sum of their squares must be finite. In the box with the edges $\frac1{\sqrt n}$ there is room for infinitely many points that stay apart.
:::

## A net that covers its own errors

Now to spaces of vectors in general, with any [length](/read/dev.ana.near.unit-ball.no-dents) $\|v\|$. If the dimension is finite, the unit ball is compact. Can it be compact although the dimension is infinite? Perhaps for some very clever length?

Suppose that the closed unit ball $B$ is compact. Then finitely many balls of radius $\frac12$ cover it. Let $w_1, \dots, w_k$ be their centres, and let $W$ be the space of all combinations of them. It has finite dimension. Every $b \in B$ is a centre plus an error that is not longer than $\frac12$:
$$b = w + \tfrac12 b', \qquad w \in W,\ b' \in B.$$

Now comes a turn that one should see once. The error $\frac12 b'$ is half of a vector of $B$. *So the same net covers it, if one makes the net half as large.* We have $b' = w' + \frac12 b''$, and so
$$b = w + \tfrac12 w' + \tfrac14 b'' .$$
The first two terms lie in $W$. Go on. After $n$ steps $b$ differs from a vector of $W$ by not more than $2^{-n}$. So $b$ is a limit of vectors of $W$. But $W$ has finite dimension, so it is complete, and therefore closed. Hence $b \in W$. So $B$ lies in $W$, and then every vector does, since each is a multiple of one in $B$. The space has finite dimension.

:::atom top.compact.riesz-ball | The unit ball knows the dimension
Let $V$ be a real vector space with a length.

(a) If $V$ has finite dimension, its closed unit ball is compact.

(b) Every subspace of finite dimension is closed in $V$.

(c) If the closed unit ball is compact, $V$ has finite dimension.
:::

For (a) recall that in finite dimension [all lengths have the same limits](/read/dev.ana.near.unit-ball.no-dents), and the same bounded sets. So one may think of $\mathbb R^n$ with the usual length.

:::pause
Three centres are given for the unit ball of the plane, and balls of radius $\frac12$ around them are said to cover it. What does the argument say about this? And can it be true?
+++
Nothing against it: three vectors may span the plane. But it cannot be true. Three discs of radius $\frac12$ have together at most $\frac34$ of the area of the unit disc. In dimension $n$ one needs at least $2^n$ such balls. For in coordinates the closed unit ball contains a small ball of the usual kind and lies in a large one, since all lengths have the same limits. So its volume $V$ is positive and finite. A ball of radius $\frac12$ has at most the volume $2^{-n} V$. If $k$ of them cover the unit ball, then $V \le k \, 2^{-n} V$, and so $k \ge 2^n$. This makes it plausible that no finite number is enough in infinite dimension.
:::

:::recall guess
No limit point is missing, for the ball is complete. What is missing is a finite net: for small radii finitely many balls are not enough. In a space of finite dimension they always are.
:::

::drills nets

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a space with a distance, compact means: every sequence has a convergent subsequence. It also means: nothing is missing, and for every radius finitely many balls are enough.
- To be bounded says little. In a space of vectors with a length and of infinite dimension, there are infinitely many points of the unit ball at distances of at least $\frac12$ from each other.
- In $\mathbb R^n$ the compact sets are those that are closed and bounded.
- To prove that a set is totally bounded, replace each point by a near one that depends on finitely many choices. What is neglected must be small all together.
- The unit ball is compact only in finite dimension. A net for the radius $\frac12$ covers its own errors.
:::

## Problems

:::write memory proof | From memory
Prove that a complete and totally bounded metric space is compact. Then say what each of the two assumptions is for.
+++ hint
Suppose that a covering by open sets has no finite part that covers. On which small balls is this still true?
+++
Let a family of open sets cover $X$, and suppose that no finite part covers $X$. Call a set bad if no finite part covers it. $X$ is a union of finitely many balls of radius $1$, so one of them is bad: $B_0$. If $B_n$ is a bad ball of radius $2^{-n}$, choose finitely many balls of radius $2^{-n-1}$ that cover $X$, and keep those that meet $B_n$. They cover $B_n$, so one of them is bad: $B_{n+1}$. Here total boundedness is used. The centres have distances less than $2^{-n} + 2^{-n-1}$, so they form a Cauchy sequence, and it has a limit $x$. Here completeness is used. Some $U$ of the family contains a ball around $x$, and so it contains $B_n$ for a large $n$. Then $B_n$ is not bad.
:::

:::write isometry proof | A copy of the space inside itself
Let $X$ be a compact metric space, and let $f : X \to X$ [keep all distances](/read/dev.top.mapping.isometry-group.forty-four-turns), $d(f(x), f(y)) = d(x, y)$. Show that every point of $X$ is a value of $f$. Then find a space that is not compact and for which this is false.
+++ hint
Suppose that $y$ is missed. Follow $y, f(y), f(f(y)), \dots$
+++ hint
How far is $y$ from the set of all values? Why is this distance not $0$?
+++
The set $f(X)$ is the image of a compact space under a continuous map, so it is compact, and therefore closed in $X$. Suppose that $y$ is not in $f(X)$. Then there is $\delta > 0$ such that all points of $f(X)$ have a distance of at least $\delta$ from $y$. Let $y_0 = y$ and $y_{n+1} = f(y_n)$. For $m < n$ we may take away $f$ from both sides $m$ times: $d(y_m, y_n) = d(y_0, y_{n-m}) \ge \delta$, since $y_{n-m}$ is a value of $f$. So the points $y_n$ keep apart, and no subsequence converges. This is impossible in a compact space.

For the numbers $x \ge 0$ the map $f(x) = x + 1$ keeps all distances and misses $0$.
:::

:::write eigenvector proof | A largest value gives an eigenvector
Let $A$ be a real symmetric $n \times n$ matrix, $n \ge 1$. Lengths in this problem are the usual ones, $|x| = \sqrt{x \cdot x}$. For vectors $x$ of length $1$ let $q(x) = x \cdot Ax$.

(a) Why does $q$ have a largest value on the vectors of length $1$?

(b) Let $q(v) = \lambda$ be this largest value. Show that $x \cdot Ax \le \lambda \, x \cdot x$ for all $x$. Put $x = v + t w$ with any vector $w$ and any real $t$, and conclude that $Av = \lambda v$.

(c) Where does the proof stop in the space $\ell^2$ for the map $Ax = (\frac12 x_1, \frac23 x_2, \frac34 x_3, \dots)$?
+++ hint
In (b) collect the terms with $t$ and those with $t^2$. When is $t \, p + t^2 r \le 0$ for all real $t$?
+++
(a) The vectors of length $1$ form a closed and bounded set in $\mathbb R^n$. So it is compact, and it is not empty. The function $q$ is continuous.

(b) If $x \ne 0$, then $\frac{x}{|x|}$ has length $1$, so $x \cdot Ax \le \lambda \, |x|^2$. For $x = 0$ both sides are $0$. For $x = v + tw$ we get
$$v \cdot Av + 2t \, w \cdot Av + t^2 \, w \cdot Aw \le \lambda + 2t \lambda \, w \cdot v + t^2 \lambda \, w \cdot w,$$
where $v \cdot Aw = w \cdot Av$ was used, since $A$ is symmetric. As $v \cdot Av = \lambda$, there remains $2t \, w \cdot (Av - \lambda v) + t^2 r \le 0$ with some number $r$ that does not depend on $t$. If the factor of $2t$ were not $0$, the left side would be positive for a small $t$ of the right sign. So $w \cdot (Av - \lambda v) = 0$ for all $w$, and $Av = \lambda v$.

(c) Here $q(x) = \sum \frac{n}{n+1} x_n^2$. The values come as near to $1$ as one likes, on the axes, and $q(x) < 1$ for every $x$ of length $1$. So there is no largest value. The unit vectors on the axes run away in ever new directions.
:::

:::write doubling proof | Compact or not?
For which exponents $s > 0$ is the box with the edges $1, 2^{-s}, 3^{-s}, 4^{-s}, \dots$ compact? Show for these $s$ that, for each $\varepsilon > 0$, the box has a net for the radius $\varepsilon$ whose points have only finitely many coordinates that are not $0$, and that all these points can be chosen with rational coordinates.
+++ hint
When is the sum of all $n^{-2s}$ finite?
+++
Take the numbers $n$ with $2^k \le n < 2^{k+1}$ together. There are $2^k$ of them, and each $n^{-2s}$ lies between $2^{-2s(k+1)}$ and $2^{-2sk}$. So their sum lies between $2^{-2s} q^k$ and $q^k$ with $q = 2^{1 - 2s}$. The sum of all $q^k$ is finite exactly for $q < 1$, that is, for $2s > 1$. So the box is compact exactly for $s > \frac12$.

Let $s > \frac12$. Choose $N$ such that the sum of all $n^{-2s}$ with $n > N$ is less than $\frac{\varepsilon^2}4$. Choose a positive whole number $m$ with $\frac{\sqrt N}{m} < \frac\varepsilon2$. For $n \le N$ take on the interval $[0, n^{-s}]$ all points $\frac jm$ with whole $j \ge 0$ that belong to it. For every $x_n$ in the interval let $p_n$ be the greatest of these points with $p_n \le x_n$. Then $x_n - p_n < \frac1m$. All combinations of these, continued by zeros, are finitely many points of the box. For $x$ in the box let $p$ be the combination of these $p_n$. Then $|x - p|^2 < \frac N{m^2} + \frac{\varepsilon^2}4 < \frac{\varepsilon^2}2$. So $|x - p| < \varepsilon$.
:::
