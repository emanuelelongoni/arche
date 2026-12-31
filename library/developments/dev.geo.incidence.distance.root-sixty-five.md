---
id: dev.geo.incidence.distance.root-sixty-five
title: How often can the same distance occur?
status: draft
commission: the reading "same-distance" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.distance.root-sixty-five/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: [dev.geo.incidence.meet.thousand-and-nine]
---

Mark the $400$ crossings of a piece of squared paper, $20$ by $20$. Neighbours have the distance $1$, and there are $760$ pairs of neighbours. Is this the distance that occurs most often?

Far from it. The distance $5$ occurs $1688$ times. And [the winner][^winner] is $\sqrt{65}$, with $1744$ pairs.

[^winner]: All distances have to be compared, and a computer does it quickly. For $0 \le a, b < 20$, not both $0$, there are $(20 - a)(20 - b)$ pairs with $a$ steps to the right and $b$ steps up, and just as many with $b$ steps down. Add these numbers for each value of $a^2 + b^2$. (If $a$ or $b$ is $0$, take the product only once.) The greatest sum is $1744$ for $65$, and the next one is $1688$ for $25$.

:::write guess line | Write your guess
Why $65$? What does this number have that $50$ or $100$ has not?
:::

::live geo-incidence/own-arrows

## Arrows and room

Draw an arrow from one crossing to another at the distance $\sqrt{65}$. It goes $a$ steps to the right and $b$ steps up, where $a^2 + b^2 = 65$. So we ask in how many ways $65$ is a sum of two squares:

$$\begin{aligned}
65 &= 1 + 64 \\
&= 16 + 49 .
\end{aligned}$$

With all signs, and with the two squares exchanged, this gives [$16$ arrows][^arrows]. The number $50 = 1 + 49 = 25 + 25$ has $12$ of them, and $100 = 0 + 100 = 36 + 64$ has $12$ as well.

[^arrows]: ![arrows]
  The sixteen arrows of the length $\sqrt{65}$.

:::pause
How often does the arrow $(1, 8)$ fit into the square of $20$ by $20$ crossings? And $(4, 7)$? Find the number $1744$.
+++
The arrow $(1, 8)$ can begin in $19$ columns and $12$ rows, so it fits $19 \cdot 12 = 228$ times. The arrow $(4, 7)$ fits $16 \cdot 13 = 208$ times. There are eight arrows of each kind. An arrow and its opposite give the same pairs. So we take four of each kind:

$$4 \cdot 228 + 4 \cdot 208 = 1744 .$$
:::

*Two things compete: the number of arrows of one length, and the room that they need.* The number $85$ has $16$ arrows, too, but they are longer, and it has only $1520$ pairs. Of two lengths the one with more arrows wins, if only the square is large enough. With $60$ by $60$ crossings the winner is the square root of $325 = 5 \cdot 5 \cdot 13$, which has $24$ arrows and $28\,200$ pairs.

Now make $\sqrt{65}$ the unit of length. Then the grid is a set of points in which the distance *one* is very frequent. How frequent can it be at all, if $n$ points may lie anywhere?

It seems a good idea to put the points as close together as the unit allows, like [the middles of the cells of a honeycomb][^comb]. Then each point has six partners, if it is not near the edge.

[^comb]: ![comb]
  At most six partners for each point. In the grid of the beginning a point far from the edge has sixteen.

That is less than half of the sixteen that a point far from the edge of the grid has. *If no two points may be closer than $1$, a point cannot have more than six partners: seen from it, two partners are at least $60^\circ$ apart. But nobody has forbidden points that are closer.*

::drills arrows

## Two circles meet at most twice

A bound for all sets of $n$ points: let $u$ be the number of pairs at the distance $1$. The partners of $p$ lie on the circle with the radius $1$ around $p$. So we ask how often $n$ points and $n$ circles meet.

:::pause
For lines you counted pairs of points on a common line. Which rule do you have for circles of the same size, and what do you expect to come out?
+++
Two points $q$ and $r$ lie together on at most *two* circles with the radius $1$. For a centre $p$ has the distance $1$ from both, so it is a common point of the two circles around $q$ and $r$. With $2$ in place of $1$ the count is the same, and it gives about $n^{3/2}$.
:::

Let $d_p$ be the number of the partners of $p$, so $\sum d_p = 2u$. Counting centres and pairs of partners, one gets $\sum d_p(d_p - 1) \le 2n^2$, and as before the square of the mean is at most the mean of the squares.

:::atom comb.incidence.unit-distances | The simple count
Let $u$ be the number of pairs $\lbrace p, q \rbrace$ of points at the distance $1$ in a set of $n \ge 1$ points of $\mathbb{R}^2$. Then
$$u \le \frac{n^{3/2}}{\sqrt2} + \frac n2 .$$
:::

For lines a drawing gave more. Let us try to draw the circles.

## What is left of the lines

Draw the $n$ circles with the radius $1$ around the points. Cut each circle at the given points on it, and take the arcs as edges. Many partners mean many arcs. And there are few crossings, since circles do not cross often.

:::pause
Here is what the proof for lines used. What is left of each for circles of the same size?

1. A line with $k \ge 1$ points gives $k - 1$ edges.
2. Two points are joined at most once.
3. Two lines cross at most once.
4. Edges with a common end do not cross.
+++
1. A circle with $k \ge 3$ points gives $k$ arcs. (With one or two points there is trouble: an arc from a point to itself, or two arcs between the same two points.)
2. Two points lie on up to two of the circles. So they may be joined [by two arcs][^arcs].
3. Two circles cross up to twice.
4. Two arcs of different circles that begin at the same point can meet again.
:::

[^arcs]: ![arcs]
  Two circles, and two arcs between the same points $q$ and $r$.

None of the four survives as it was, but nothing is destroyed. *Repair one after the other.*

**The first.** Use only circles with at least three points on them. The others have at most $2n$ of the $2u$ meetings. So we have at least $2u - 2n$ arcs.

**The second.** At most two arcs join the same two points. Keep one of them. There are still at least $u - n$ edges.

**The third.** There are fewer than $\frac{n^2}2$ pairs of circles, so there are fewer than $n^2$ crossings.

**The fourth.** Here we must look at the crossing lemma again. Where did it use that edges with a common end do not cross?

:::pause
Go through the proof with the coins. Which crossings may one count, and what must one know about a drawing without *these* crossings?
+++
Count only pairs of edges that have *no* common end and meet. Each such pair has four different ends, so it survives with the probability $p^4$. This is what the proof needs.

But then the weak bound must be true for drawings in which edges with a common end may still cross: if no two edges *without* a common end meet, there are at most $3n$ edges.
:::

This is true, too. If one can draw a graph such that only edges with a common end cross, one can also draw it without any crossings. This follows from a theorem of Hanani and Tutte. Together with Euler's formula it gives the bound, and we quote it here.

:::atom geo.incidence.crossing | What the coins really need
Let $G$ be a finite graph without loops and multiple edges, with $n \ge 1$ vertices and $e$ edges. Let $X$ be a set of unordered pairs of edges of $G$, such that the two edges of a pair have no common end. Suppose: for every set $U$ of vertices and every set $F$ of edges of $G$ with both ends in $U$, if no pair of $X$ has both edges in $F$, then $|F| \le 3|U|$.

(a) Then $|X| \ge e - 3n$.

(b) If $e \ge 4n$, then $|X| \ge \dfrac{e^3}{64n^2}$.
:::

*In this form nothing is drawn at all.* A weak bound for all parts gives a strong bound for the whole, and all that counts is that a pair has four ends.

:::pause
Put it together. You have $e \ge u - n$ edges and fewer than $n^2$ pairs in $X$. Which bound for $u$ comes out?
+++
If $e < 4n$, then $u \le e + n < 5n$. Otherwise $\frac{e^3}{64n^2} < n^2$, so $e^3 < 64\,n^4$ and $e < 4\,n^{4/3}$. So $u \le e + n < 4\,n^{4/3} + n$.
:::

:::atom geo.incidence.unit-distances | The better bound
Let $u$ be the number of pairs $\lbrace p, q \rbrace$ at the distance $1$ in a set of $n \ge 1$ points of $\mathbb{R}^2$. Then
$$u \le 4n^{4/3} + 5n .$$
:::

Joel Spencer, Endre Szemerédi and William Trotter found the exponent $\frac43$ in 1984. The proof with arcs is Székely's. For fewer than about $40\,000$ points the simple count is still the better bound. The new one is about growth.

::drills repair

## How good is the grid?

Now from the other side. Which sets have many pairs at the distance $1$? In a large grid a point far from the edge has as many partners as there are arrows. So we need a number with many arrows.

:::pause
The number $5 = 2^2 + 1^2$ has $8$ arrows, and $25$ has $12$. How many has $125$? Can a number have a thousand arrows?
+++
$125 = 10^2 + 5^2 = 11^2 + 2^2$, which gives $16$. In general $5^j$ has $4(j + 1)$ arrows, so $5^{249}$ has a thousand.

One sees it with complex numbers. An arrow $(a, b)$ is the number $a + bi$, and $a^2 + b^2 = (a + bi)(a - bi)$. If one multiplies $j$ factors, each of them $2 + i$ or $2 - i$, one gets a number $a + bi$ with $a^2 + b^2 = 5^j$. Only the number of factors of each kind counts, so there are $j + 1$ products. Each may still be multiplied by $1$, $i$, $-1$ or $-i$.
:::

That these are different, and that there are no others, follows from the unique factorization of the numbers $a + bi$ with whole $a$ and $b$: $2 + i$ and $2 - i$ are primes there, and one is not the other times $1$, $i$, $-1$ or $-i$. How many arrows there are for any number is said by [Jacobi's theorem on sums of two squares](/atom/nt.q-series.two-squares). Now take a grid that is large enough for the arrows of the length $\sqrt{5^j}$, and make this length the unit.

:::atom geo.incidence.grid-distances | More than any multiple of the number of points
Let $j \ge 0$ be an integer and $m = 5^j$, and let $k \ge 4\sqrt m$ be an integer. The $n = k^2$ points $\frac1{\sqrt m}(x, y)$ with $x, y \in \lbrace 1, \dots, k \rbrace$ have at least $(j + 1)\,n$ pairs at the distance $1$.

So for every number $C$ there is a finite set of points in the plane with more than $C$ times as many pairs at the distance $1$ as points.
:::

*So no bound of the form $u \le Cn$ is true.* But the grid beats $n$ only by a little. If one takes $k$ as small as possible, the factor $j + 1$ grows like a logarithm of $n$. [With better numbers][^better] than $5^j$ it grows a bit faster, but more slowly than every power $n^\varepsilon$.

[^better]: For $m = 65^j$ there are $4(j + 1)^2$ arrows, by Jacobi's theorem. If $k \ge 4\sqrt m$, each of them fits at least $\left(\frac{3k}4\right)^2$ times. This makes at least $\frac98(j + 1)^2n$ pairs, and with the smallest $k$ this is about $n(\log n)^2$, up to a constant factor. On the other hand, let $m$ be the square of any distance that occurs in a grid of $n = k^2$ points. Then $m \le 2(k - 1)^2 < 2n$. A number $m$ has at most four times as many arrows as divisors, and each arrow fits at most $n$ times. The number of divisors of $m$ grows more slowly than every power of $m$, and this is quoted. So the number of pairs, divided by $n$, grows more slowly than every power of $n$.

## A conjecture of eighty years

Erdős described the grid in 1946 and conjectured that nothing is much better: for each $\varepsilon > 0$ a large set of $n$ points should have fewer than $n^{1 + \varepsilon}$ such pairs. For eighty years nobody could prove or refute it.

*It is false.* In May 2026 [a construction was published][^openai] with more than $n^{1+\varepsilon}$ pairs, for a fixed $\varepsilon > 0$ and arbitrarily large $n$. A computer model of the company OpenAI had found it, and nine mathematicians explained and checked it. The points come from number fields whose degree grows, as the grid comes from the numbers $a + bi$. Will Sawin showed that [one can take $\varepsilon = 0.014$][^sawin].

[^openai]: N. Alon, T. Bloom, W. T. Gowers and others, [*Remarks on the disproof of the unit distance conjecture*](https://arxiv.org/abs/2605.20695) (2026).

[^sawin]: W. Sawin, [*An explicit lower bound for the unit distance problem*](https://arxiv.org/abs/2605.20579) (2026).

So the truth is somewhere between the exponents $1.014$ and $\frac43$. The upper one is from 1984. [A manuscript of September 2026](https://github.com/openai/math/blob/main/lean/docs/167.md) claims a slightly smaller exponent, with a proof checked in Lean; in December 2026 we knew of no other confirmation. All of this is only quoted here.

:::write whole-proof proof | Circles in place of lines
You may use this: a graph with $v \ge 1$ vertices, without loops and double edges, that is drawn in the plane such that no two edges without a common end meet, has at most $3v$ edges. From it follows, as you know, that such a graph with $n \ge 1$ vertices and $e \ge 4n$ edges, drawn in the plane in any way, has at least $\frac{e^3}{64n^2}$ pairs of edges without a common end that meet.

Prove without looking back that $n \ge 1$ points of the plane have at most $4n^{4/3} + 5n$ pairs at the distance $1$.
+++ hint
Draw the circle with the radius $1$ around each point. Which circles do you leave out?
+++ hint
How many arcs can join the same two points?
+++
Let $u$ be the number of the pairs, $C_p$ the circle with the radius $1$ around $p$, and $d_p$ the number of the given points on it. Then $\sum d_p = 2u$. The circles with $d_p \le 2$ have together at most $2n$ of these. The given points cut each circle with $d_p \ge 3$ into $d_p$ arcs, each between two different points. So there are at least $2u - 2n$ arcs.

Two points $q, r$ lie on $C_p$ only if $p$ is on $C_q$ and on $C_r$. These circles have at most two common points. And on one circle with at least three points no two arcs have the same two ends. So at most two arcs join $q$ and $r$. Keep one for each pair that is joined. This is a graph with $e \ge u - n$ edges.

Let two edges without a common end meet in $x$. They belong to different circles, for arcs of one circle meet only in ends. The point $x$ is not one of the given points, because an arc contains them only as its ends. So $x$ is a common point of two circles, and with the two circles it determines the two arcs. Two circles have at most two common points. So there are at most $2 \cdot \frac{n(n-1)}2 < n^2$ such pairs.

If $e < 4n$, then $u \le e + n < 5n$. Otherwise $\frac{e^3}{64n^2} < n^2$, so $e < 4n^{4/3}$ and $u < 4n^{4/3} + n$.
:::

:::recall guess
$65$ is a sum of two squares in two ways, $1 + 64$ and $16 + 49$. So a grid has sixteen arrows of this length, more than for any smaller number. This was your guess about the number $65$:
:::

The drawing with circles is treated as one treats [a drawing with lines](/read/dev.geo.incidence.meet.thousand-and-nine), where the same count of crossings gives the bound for points and lines.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a grid count the arrows of one length, and the room for them. Of two lengths the one with more arrows wins, if the grid is large enough.
- If a proof is to work for other objects, make a list of what it used, and see what is left of each item. Then repair one after the other.
- A lemma may need less than its first form says. The coins need four different ends for each pair, and nothing about the drawing.
- A conjecture that has stood for eighty years can be false.
:::

## Problems

::problem x.geo.incidence.distinct-distances

:::write cube-shadow proof | The shadow of a cube
Let $v_1, \dots, v_k$ be vectors of the length $1$ in the plane. Take all sums of some of them, each used at most once. (The empty sum is $0$.)

(a) Show that one can choose the vectors such that these $2^k$ sums are all different.

(b) Then let $n = 2^k$. Show that at least $\frac12\,n \log_2 n$ pairs of these points have the distance $1$.

(c) So there are sets with more than $Cn$ such pairs for each $C$. Compare this proof with the one by the grid.
+++ hint
For (a) choose one vector after the other. Which vectors are forbidden for $v_{j+1}$?
+++
(a) Let $v_1, \dots, v_j$ be chosen such that the $2^j$ sums are different, and let $S$ be the set of these sums. With $v_{j+1} = v$ we get the points of $S$ and of $S + v$. The points in each of the two sets are different. A point is in both only if $s + v = s'$ with $s, s' \in S$, that is, if $v = s' - s$. These are finitely many vectors, and there are infinitely many vectors of the length $1$. So one can choose $v$ among the others. The beginning is $j = 0$ with the one sum $0$.

(b) For each $i$ and each sum $s$ that does not use $v_i$ the points $s$ and $s + v_i$ have the distance $1$. There are $k$ choices for $i$ and $2^{k-1}$ for $s$. The set of vectors used in $s$ and in $s + v_i$ differs only in $i$, so different choices give different pairs. This makes $k\,2^{k-1} = \frac12\,n \log_2 n$ pairs.

(c) $\frac12 \log_2 n$ is larger than $C$ if $n$ is large enough. *Nothing about numbers is used here, only that there is much room for directions.* It is the picture of a cube of dimension $k$, flattened to the plane, with all its edges of the length $1$. The grid needs numbers with many sums of two squares. For large $n$ the grid is better than the edges that we have counted here. Let $s$ be the integer part of $\sqrt n$, and take the largest $j$ with $16 \cdot 65^j \le s^2$. A grid of $s$ by $s$ points has at least $\frac98(j + 1)^2s^2$ pairs at the distance $\sqrt{65^j}$. Make this distance the unit, and add $n - s^2$ other points. Here $j$ grows like $\log n$ and $s^2$ is nearly $n$. So this is at least a fixed multiple of $n(\log n)^2$, and in the end more than $\frac12\,n\log_2 n$.
:::

:::write four-dimensions proof | It is different in four dimensions
Show that for each even $n$ there are $n$ points in $\mathbb{R}^4$ with at least $\frac{n^2}4$ pairs at the distance $1$. Which rule of the simple count fails there?
+++ hint
Look for two circles such that *every* point of the first has the distance $1$ from *every* point of the second.
+++
Take the circle of all $(x, y, 0, 0)$ with $x^2 + y^2 = \frac12$ and the circle of all $(0, 0, z, w)$ with $z^2 + w^2 = \frac12$. The square of the distance of a point of the first from a point of the second is $x^2 + y^2 + z^2 + w^2 = 1$. Put $\frac n2$ points on each circle. This gives $\frac n2 \cdot \frac n2 = \frac{n^2}4$ pairs.

The rule was that two points have at most two common partners. Here two points of the first circle have all points of the second as common partners. *In the plane two different circles have at most two common points. In $\mathbb{R}^4$ the points at the distance $1$ from a given one form a sphere of dimension three, and two of these can have a whole sphere of dimension two in common.*
:::
