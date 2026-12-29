---
id: geo.convex.helly
status: draft
reading:
  - id: dev.geo.helly.few.crumbs-and-coin
    says: From a coin and a thousand crumbs to the theorem, with Radon's two groups on the way.
  - id: dev.geo.helly.walls.nearly-one-point
    says: What to show to somebody who does not believe that there is no common point.
  - id: dev.geo.helly.middle.endless-vote
    says: What the theorem does for a vote that never ends.
says: |-
  (a) Let $C_1, \dots, C_k$ be convex sets in $\mathbb{R}^n$ with $k \ge n + 1$. *If any $n + 1$ of them have a common point, then all of them have a common point.*

  (b) The same holds for a family of infinitely many convex sets, if they are all compact.
needs: 'What a *convex* set is: with two points it contains the segment between them. The *hull* of some points is the set of their averages with weights that are not negative. Part (b) uses that closed subsets of a compact set have a common point if any finite number of them have one.'
techniques:
  - name: Turn the question round
    says: 'You look for one thing that suits many. For each of the many, take the set of all things that suit it. If these sets are convex and lie in a space of dimension $n$, test $n + 1$ at a time.'
  - name: Leave one out
    says: 'For each set take a point that lies in all the others. Then look for a point that can be written without each of the troublemakers in turn.'
  - name: Stand at the best place
    says: 'If a solution may not exist, look for the place where the greatest error is smallest. It always exists for compact sets. If the error is not zero there, the sets that are to blame pull from all sides, and few of them are enough for this.'
neighbours:
  same:
    items:
      - name: If all together have no common point, few already have none
        says: 'Finitely many convex sets in $\mathbb{R}^n$ without a common point contain $n + 1$ or fewer without a common point.'
  stronger:
    items:
      - atom: geo.discrete.helly-variants
        name: With colours, and with some exceptions
        says: 'The sets may come in $n + 1$ colours, and one needs to know something only about choices with one set of each colour. And if not all but many of the choices of $n + 1$ sets have a common point, then many of the sets have one.'
      - atom: geo.helly.many-walls
        name: With a proof for the case that there is none
        says: 'If compact convex sets have no common point, there are at most $n + 1$ affine functions, each not negative on its set, whose sum is $-1$.'
  weaker:
    items:
      - name: Intervals
        says: 'On a line two at a time are enough: if any two of finitely many intervals meet, all have a common point. The largest left end is not to the right of the smallest right end.'
      - atom: geo.helly.coin
        name: One shape, shifted about
        says: 'If a compact convex shape can be shifted over any $n + 1$ or fewer points of a set, it can be shifted over the whole set.'
  elsewhere:
    items:
      - name: Subtrees of a tree
        how: only alike
        says: 'If any two of finitely many connected parts of a tree have a common point, then all have one. As on a line, two at a time are enough.'
      - atom: geo.convex.radon
        name: Radon's theorem
        how: a different statement with the same count
        says: 'Here points are divided, and there sets are tested. That $n + 2$ points satisfy a relation is behind both.'
  confused:
    items:
      - atom: geo.helly.false-pairs
        name: Any $n$ at a time
        says: 'The sides of a triangle meet two by two, and all three do not.'
      - atom: geo.convex.false-helly-infinite
        name: Infinitely many closed sets
        says: 'Any finite number of the half-lines $[k, \infty)$ have a common point, and all of them have none. In part (b) the sets must be compact.'
      - name: The union of the sets is convex
        says: 'Nothing is said about this, and it is rarely so.'
  next:
    items:
      - atom: geo.helly.middle
        name: Every cloud has a middle
        says: 'The hulls of all large groups of points have a common point.'
      - atom: geo.helly.jung
        name: How large a ball a cloud needs
        says: 'It is enough to look at $n + 1$ points.'
---

## Who is to blame?

:::note
![blame]
*Six conditions, no solution.* The arrows show the good sides of three of them. The small triangle is on the bad side of all three, and no place is on the good side of all three.
:::

Somebody plans a garden with two unknown sizes, $x$ and $y$. There are a thousand conditions: the bed must be long enough, the path not too wide, the costs below a bound, and so on. Each is a linear inequality, such as $2x + 3y \le 40$ or $y > 5$. In the end it turns out that no pair $(x, y)$ satisfies them all.

*Whom do you ask to give way?* One might fear that all thousand conditions are involved in some complicated way. But this is never so:

:::claim blame | At most three are to blame
Let finitely many linear inequalities in $n$ unknowns be given, some with $\le$ and some with $<$. If they have no common solution, then some $n + 1$ of them, or fewer, already have none.
+++
The solutions of one linear inequality are a closed or an open half-space, the whole space or the empty set. All of these are convex. If there are at most $n + 1$ inequalities, there is nothing to show. Otherwise, if any $n + 1$ of them had a common solution, all would have one by Helly's theorem.
:::

So with two unknowns there are always three conditions, or two, or one, that contradict each other without the help of the rest. Here are three:

$$x \ge 4, \qquad y \ge 5, \qquad x + y \le 8 .$$

Any two of them can be satisfied. All three cannot, for the first two give $x + y \ge 9$. *The other $997$ conditions may be left alone. As long as these three stand, no change in the others helps.*

:::pause
In the example three people have to talk to each other. With ten unknowns it may be eleven. Can one always expect as many as $n + 1$?
+++
Not always, but it happens. Take $x_1 \ge 0, \dots, x_n \ge 0$ and $x_1 + \dots + x_n \le -1$. These $n + 1$ conditions have no common solution. If one of them is left out, there is one. Without $x_1 \ge 0$ take $(-1, 0, \dots, 0)$, and without the last one take $0$.
:::

::drills test

## Two proofs

**Leave one out.** Let $n + 2$ sets be given, any $n + 1$ of which have a common point. For each $i$ choose a point $x_i$ in all sets except perhaps $C_i$. These are $n + 2$ points of $\mathbb{R}^n$. By Radon's theorem they can be divided into two groups whose hulls have a common point $z$. For each set $C_i$ one of the groups does not contain $x_i$. So all its members lie in $C_i$, and $z$ does, too. Then $z$ is a common point of all $n + 2$ sets. From here one goes on to $n + 3$ sets, and so on.

**Stand at the best place.** Let the sets be compact and not empty. For each place $x$ look at the set that is farthest from it, and choose $x$ such that this greatest distance $\delta$ is as small as possible. If $\delta = 0$, then $x$ is a common point.

If $\delta > 0$, let $C_1, \dots, C_m$ be the sets at the distance $\delta$, and $p_i$ the point of $C_i$ nearest to $x$. Then $x$ is an average of the $p_i$, for otherwise there would be a direction in which one comes nearer to all of them. [At most $n + 1$ of them](/atom/geo.convex.caratheodory) are enough for this: $x = \sum t_ip_i$. By assumption these sets have a common point $y$. But each set $C_i$ lies [behind the wall](/atom/geo.convex.nearest-point) through $p_i$ perpendicular to $p_i - x$. So $(y - x) \cdot (p_i - x) \ge \delta^2$ for each of them. The average of the left sides is $(y - x) \cdot (x - x) = 0$, and it would have to be at least $\delta^2$.

:::pause
The second proof is for compact sets. How can one use it for finitely many convex sets that are not closed or not bounded, for example open half-planes?
+++
For any $n + 1$ of the sets choose one common point. These are finitely many points. Replace each $C_i$ by the hull of those chosen points that lie in it. The new sets are compact and convex, they lie in the old ones, and any $n + 1$ of them still have a common point. A common point of the new sets is one of the old ones.
:::

| | Leave one out | Stand at the best place |
|---|---|---|
| What is used | one relation between $n + 2$ points | distances, and that a greatest distance has a smallest value |
| Where it works | over every ordered field, for example with rational numbers | over the real numbers |
| What it gives in addition | a common point, step by step | if there is none, a few sets that pull from all sides |
| Where it goes on | [groups around one point](/atom/geo.discrete.tverberg) | [proofs that there is no solution](/atom/geo.helly.many-walls), optimisation |

::proofs helly

::drills proofs

## Why convex, and why $n + 1$

*Without convexity everything can happen.* Take four points, and as the four sets the triples of them. Any three of these sets have a point in common, and all four have none. They are finite sets, as simple as possible, but not convex. The same can be done with any number of sets.

:::claim any-number | Without convexity no number is enough
For each $m \ge 1$ there are $m + 1$ finite sets of real numbers, any $m$ of which have a common point, while all $m + 1$ have none.
+++
Let $C_i$ be the set of all numbers $0, 1, \dots, m$ except $i$, for $i = 0, \dots, m$. All these sets together have no common point, because each number is missing in one of them. The $m$ sets other than $C_i$ all contain $i$.
:::

*The number $n + 1$ belongs to the space in which one looks.* If all the sets lie in one plane of a space of dimension ten, three at a time are enough. And sometimes the sets have a special form and need even less: for [boxes with parallel sides](/read/dev.geo.helly.few.crumbs-and-coin) two at a time are enough in every dimension.

:::pause
Finitely many convex sets lie in space, and each of them contains, with every point $p$, the whole vertical line through $p$. How many must you test at a time?
+++
Three. Such a set is known from its shadow on the ground, which is a convex set in the plane. Sets of this kind have a common point exactly if their shadows have one.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.geo.convex.transversal

:::write shifted proof | A common translate
Let $K$ be a convex set in $\mathbb{R}^n$, and let $C_1, \dots, C_k$ be convex sets in $\mathbb{R}^n$ with $k \ge n + 1$. Suppose that for any $n + 1$ of the sets $C_i$ there is a shifted copy $x + K$ of $K$ that *meets* each of them. Show that some shifted copy of $K$ meets all of them.

What does one get if $K$ is a single point?
+++ hint
Which $x$ are good for $C_1$ alone?
+++
Let $D_i$ be the set of all $x$ for which $x + K$ meets $C_i$. Then $x \in D_i$ exactly if $x + k = c$ for some $k \in K$ and $c \in C_i$. So $D_i$ is the set of all differences $c - k$.

It is convex. For if $x = c - k$ and $x' = c' - k'$, then $(1 - t)x + tx' = \bigl((1 - t)c + tc'\bigr) - \bigl((1 - t)k + tk'\bigr)$, and the two brackets lie in $C_i$ and in $K$.

By assumption any $n + 1$ of the sets $D_i$ have a common point. So by Helly's theorem all of them have one, and this $x$ is what we want. If $K$ is a point, this is Helly's theorem itself.
:::

:::write long-intersection proof | A common segment
Let $C_1, \dots, C_k$ be convex sets in the plane with $k \ge 3$. Suppose that the common part of any three of them contains a horizontal segment of the length $1$. Show that the common part of all of them contains such a segment.
+++ hint
Describe a horizontal segment of the length $1$ by one point.
+++
Describe the segment by its left end $p$. It lies in the convex set $C_i$ exactly if $p$ and $p + (1, 0)$ do. So the good left ends for $C_i$ form the set $D_i = C_i \cap \bigl(C_i - (1, 0)\bigr)$. It is convex, because it is the common part of two convex sets.

By assumption any three of the $D_i$ have a common point. By Helly's theorem all of them have one, and it is the left end of a segment that lies in all $C_i$. *The direction was fixed. If the segments may have any direction, one point does not describe them, and three at a time are not enough: take the four half-planes whose common part is a very small square.*
:::
