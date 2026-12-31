---
id: dev.geo.helly.few.crumbs-and-coin
title: What do few points decide?
status: draft
commission: the reading "what-few-points-decide" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.few.crumbs-and-coin/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A thousand crumbs lie on a table, and you have a coin. You find that any two of the crumbs can be covered with it. This says little about three. So you try all groups of three, and it turns out that each of them can be covered.

*Then the coin covers all thousand at once.* With a million crumbs it would be the same.

:::write guess line | Write your guess
Now the crumbs float in space, and in place of the coin you have a ball of glass. How many of them must you test at a time, to be sure of all?
:::

## Ask for the place of the coin

A coin with the radius $1$ covers the crumb $s$ exactly if its centre is at most $1$ away from $s$. So the centre must lie in the disc with the radius $1$ around $s$. To cover many crumbs at once, it has to lie in all of their discs. *The question for one coin that suits many crumbs is a question for a common point of many discs.*

Any two crumbs can be covered: any two discs have a common point. Why is this not enough?

:::pause
Put three crumbs at the corners of a triangle whose sides all have the length $1.8$. Can the coin cover any two of them? Can it cover all three?
+++
For two of them put the centre in the middle of a side. Both ends are $0.9$ away.

The centre $G$ of the triangle has the distance $\frac{1.8}{\sqrt3} \approx 1.04$ from each corner, and the square of this is $1.08$. Now let $X$ be any place. The three vectors from $G$ to the corners have the sum $0$. So if one multiplies out the squares, the average of the squares of the three distances from $X$ is $|X - G|^2 + 1.08$. So from every place the square of at least one distance is at least $1.08$. This distance is greater than $1$, and the coin is just too small.
:::

Discs are [convex](/read/dev.geo.between.hull.the-dog-is-home): with two points they contain the whole segment between them. With convex sets one sees best why two at a time are not enough. Take the [three sides of a triangle][^sides]. Any two of them have a corner in common, but no point lies on all three.

[^sides]: ![sides]
  Three sets, any two of which meet. The point where two of them meet is far from the third.

:::atom geo.helly.false-pairs | Too few at a time
Let $n \ge 1$, and let $C_1, \dots, C_k$ be convex sets in $\mathbb{R}^n$ with $k \ge n$. If any $n$ of them have a common point, then all of them have a common point.
:::

## Four sets

Now let any *three* of four convex sets in the plane have a common point. So there is a point $x_1$ that lies in all of them except perhaps in the first, a point $x_2$ that lies in all except perhaps the second, and so on. We want one point that lies in all four.

One tends to take the middle of the four points. Each set contains three of them, and the middle seems to be a fair compromise.

:::pause
Let the four points be $x_1 = (0, 0)$, $x_2 = (4, 0)$, $x_3 = (0, 4)$ and $x_4 = (1, 1)$. Let $C_i$ be the hull of the three points other than $x_i$, that is, the set of all their averages with weights that are not negative. Does the middle of the four points lie in all four sets?
+++
The middle is $\left(\frac54, \frac54\right)$. The set $C_2$ is the hull of $(0, 0)$, $(0, 4)$ and $(1, 1)$. None of its points has a first coordinate greater than $1$. So [the middle is not in $C_2$][^compromise].
:::

[^compromise]: ![compromise]
  The set $C_2$, and the middle of the four points beside it. The point $(1, 1)$ lies in all four sets.

What went wrong? The middle uses $x_2$, and $C_2$ knows nothing of $x_2$. From now on the weights of an average are never negative. Then a point is sure to lie in $C_2$ if one can write it as an average *without* $x_2$. So we look for one point that can be written without $x_1$, and also without $x_2$, without $x_3$ and without $x_4$, each time in another way if need be.

Here is such a point: $(1, 1)$. It is $x_4$, and this is a way to write it without the other three. And it is

$$(1, 1) = \tfrac12\,(0, 0) + \tfrac14\,(4, 0) + \tfrac14\,(0, 4) ,$$

which does without $x_4$. *Two groups of points with no common member, and one point in the hulls of both.* Whichever of the four points is forbidden, one of the groups does not contain it.

## A relation, and two ways to slide

Do four points of the plane always have two such groups? Take the corners of a square, $a, b, c, d$ in this order round it, and its middle $p$ with four equal weights. There is a relation between the corners:

$$a - b + c - d = 0 .$$

So nothing happens to $p$ if one adds $\lambda$ to the weights of $a$ and $c$ and takes $\lambda$ from those of $b$ and $d$:

$$p = \left(\tfrac14 + \lambda\right)a + \left(\tfrac14 - \lambda\right)b + \left(\tfrac14 + \lambda\right)c + \left(\tfrac14 - \lambda\right)d .$$

:::pause
How far can you slide in each direction before a weight becomes negative? What is left at the two ends?
+++
Up to $\lambda = \frac14$. Then $b$ and $d$ drop out, and $p = \frac12a + \frac12c$ is the middle of a diagonal. In the other direction, at $\lambda = -\frac14$, the points $a$ and $c$ drop out, and $p$ is the middle of [the other diagonal][^square].
:::

[^square]: ![square]
  The same point at the two ends of the slide. The size of a corner shows its weight.

For this one needs a relation $\sum c_ix_i = 0$ whose coefficients have the sum $0$, so that the sum of the weights stays $1$. When is there one? For $m$ points of $\mathbb{R}^n$ the conditions are $n + 1$ linear equations for $m$ numbers $c_i$. [If $m > n + 1$, there is a solution other than zero](/read/dev.lin.dimension.equal.two-for-one). So *four* points of the plane are enough, or five points of space.

:::atom geo.helly.two-ways | Slide along a relation in both directions
Let $m \ge n + 2$, let $x_1, \dots, x_m \in \mathbb{R}^n$, where points may be repeated, and let $p = \sum_i t_ix_i$ with all $t_i > 0$ and $\sum_i t_i = 1$. Then there are two different indices $i$ and $j$ such that $p$ is an average, with weights that are not negative, of the points $x_k$ with $k \ne i$, and also of the points $x_k$ with $k \ne j$.

So $p$ is such an average of at most $n + 1$ of the points.
:::

:::pause
Prove it. Which weight is the first to become $0$? And why do the two directions remove different indices?
+++
Take a relation as above. The weights $t_i - \lambda c_i$ have the sum $1$ and give the same $p$ for every $\lambda$. The numbers $c_i$ have the sum $0$ and are not all $0$. So some are positive and some are negative.

Let $\lambda$ grow from $0$. The weights with $c_i > 0$ go down, and the others do not. The first to reach $0$ is one with the smallest quotient $\frac{t_i}{c_i}$. Stop there. No weight is negative, and $x_i$ is no longer needed. If $\lambda$ goes the other way, the first weight to vanish has $c_j < 0$. So $i \ne j$.

Leave out all points with the weight $0$. If there are still more than $n + 1$ points, all their weights are positive, and one can slide again with these points only.
:::

*So in the plane every average of a thousand points is already an average of at most three of them*, and in $\mathbb{R}^n$ of at most $n + 1$. This is Carathéodory's theorem. Two are not always enough. The middle of a triangle lies on none of its sides.

:::atom geo.convex.false-n-points | Too few again
Let $n \ge 1$ and $S \subseteq \mathbb{R}^n$. Every point of the hull of $S$ is an average of at most $n$ points of $S$, with weights that are not negative.
:::

The same relation gives the two groups. Put the points with $c_i > 0$ on one side and the others on the other:

$$\sum_{c_i > 0} c_i\,x_i = \sum_{c_j \le 0} (-c_j)\,x_j .$$

The coefficients have the same sum $s$ on both sides, and $s > 0$. Divide by $s$. Now one and the same point is an average of the points on the left, and also of those on the right.

:::atom geo.convex.radon | Radon's theorem
Let $x_1, \dots, x_{n+2}$ be points of $\mathbb{R}^n$. The set of indices can be divided into two disjoint sets $I$ and $J$ such that the hulls of $\lbrace x_i : i \in I \rbrace$ and $\lbrace x_j : j \in J \rbrace$ have a point in common.
:::

::live geo-helly/own-four

::drills slide

## From four to a thousand

Four convex sets of the plane, any three of which have a common point: choose $x_1, \dots, x_4$ as above. Radon's theorem gives two groups and a point $z$ in both hulls. Take any of the sets, say $C_2$. One of the two groups does not use the index $2$. All its members lie in $C_2$. (Points with different indices may be the same point. Only the indices count.) So $z$ lies in $C_2$, because $C_2$ is convex. *This works for each of the four, and so $z$ is a common point.*

:::pause
And five sets, any *three* of which have a common point?
+++
First take any four of them. By what we have just seen they have a common point. So any four of the five sets have one. Now choose $x_1, \dots, x_5$, where $x_i$ lies in all sets except perhaps $C_i$. Four of these five points are enough to find two groups and a point $z$ as before, and every one of the five sets contains one of the groups. So all five have a common point. Then go on to six, and so on.
:::

:::atom geo.convex.helly | Helly's theorem
(a) Let $C_1, \dots, C_k$ be convex sets in $\mathbb{R}^n$ with $k \ge n + 1$. If any $n + 1$ of them have a common point, then all of them have a common point.

(b) Let $\mathcal{F}$ be a family of at least $n + 1$ compact convex sets in $\mathbb{R}^n$, possibly infinite. If any $n + 1$ of its members have a common point, then all members have a common point.
:::

Eduard Helly found it in 1913. Then the war came, and years as a prisoner in Siberia. He published it only ten years later. [Johann Radon had printed a proof in the meantime][^helly], the one that you have just read.

[^helly]: J. Radon, [*Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*](https://doi.org/10.1007/BF01464231), Mathematische Annalen 83 (1921). Helly's own paper followed in 1923.

For infinitely many sets one goes on step by step and never arrives. That is a real danger.

:::pause
On the line take the sets $[1, \infty)$, $[2, \infty)$, $[3, \infty)$ and so on. Which finite groups of them have a common point? What about all of them?
+++
Finitely many of them always have a common point, the largest of their left ends. But no number is greater than all whole numbers. So all of them together have none.
:::

:::atom geo.convex.false-helly-infinite | Infinitely many, without a bound
Let $\mathcal{F}$ be an infinite family of closed convex sets in $\mathbb{R}^n$. If any $n + 1$ members have a common point, then all members have a common point.
:::

If the sets are compact, that is, closed and bounded, the common point cannot run away. Any $n + 1$ or fewer of them have a common point, because one can add further members up to $n + 1$. So any finite number of them have one by part (a). And for compact sets this is enough. Fix one member $C$ and suppose that no point lies in all members. Then each point of $C$ is outside of some member. So the complements of the members, which are open, cover $C$. As $C$ is compact, finitely many of them cover $C$. But then $C$ and these finitely many members have no common point, and that is a contradiction.

::drills helly

## Back to the crumbs

:::atom geo.helly.coin | A shape that covers any few points covers all
Let $K \subseteq \mathbb{R}^n$ be compact, convex and not empty, and let $S \subseteq \mathbb{R}^n$, possibly infinite. If every subset of $S$ with at most $n + 1$ points lies in a set $x + K$ with $x \in \mathbb{R}^n$, then all of $S$ lies in one set $x + K$.
:::

The proof is what you did with the coin. For each point $s$ let $C_s$ be the set of the places $x$ with $s \in x + K$. It consists of all $s - k$ with $k \in K$, so it is compact and convex, a copy of $K$ reflected in a point. (In the plane this is a half turn.) Now ask for a common point. Take at most $n + 1$ of these sets. Some $x + K$ contains the corresponding points $s$, and this $x$ lies in each of the chosen $C_s$. If there are at most $n + 1$ of the sets, this is all. Otherwise Helly's theorem (b) gives a common point $x$ of all of them, and $S \subseteq x + K$. The shape may be a coin, a stamp or a triangle. But it may only be shifted, and not be turned.

[In how many dimensions the crumbs lie][^places] is not what counts. What counts is *in how many dimensions one looks for the place*. For a coin on the table the place has two coordinates, so one tests three at a time.

[^places]: This is worth remembering for other shapes. A line $y = mx + c$ has two numbers, too. So three at a time will do for some questions about lines, as you will see in the first problem below.

:::write whole-proof proof | Helly's theorem, from memory
Let $C_1, \dots, C_k$ be convex sets in $\mathbb{R}^n$ with $k \ge n + 1$, and let any $n + 1$ of them have a common point. Prove without looking back that all of them have a common point.
+++ hint
Begin with $n + 2$ sets, and take a point in all of them but one, for each of them.
+++ hint
$n + 2$ points of $\mathbb{R}^n$ satisfy a linear relation whose coefficients have the sum $0$.
+++
*A step from $m - 1$ to $m$.* Let $m \ge n + 2$, and let any $m - 1$ of the convex sets $D_1, \dots, D_m$ have a common point. We show that all $m$ have one. For each $i$ choose $x_i$ in all $D_j$ with $j \ne i$. The map $c \mapsto (\sum c_i, \sum c_ix_i)$ from $\mathbb{R}^{m}$ to $\mathbb{R}^{n+1}$ is linear, and $m > n + 1$. So there are numbers $c_i$, not all $0$, with $\sum c_i = 0$ and $\sum c_ix_i = 0$. Let $I$ be the set of the indices with $c_i > 0$, let $J$ be the set of the others, and $s = \sum_{i \in I} c_i > 0$. Then

$$z = \sum_{i \in I} \frac{c_i}{s}\,x_i = \sum_{j \in J} \frac{-c_j}{s}\,x_j$$

is an average of the $x_i$ with $i \in I$ and also of the $x_j$ with $j \in J$. Take any $D_l$. If $l \notin I$, all $x_i$ with $i \in I$ lie in $D_l$. If $l \in I$, then $l \notin J$, and all $x_j$ with $j \in J$ lie in $D_l$. As $D_l$ is convex, $z \in D_l$ in both cases.

*The theorem.* Any $n + 1$ of the sets $C_i$ have a common point. By the step any $n + 2$ of them have one, then any $n + 3$, and in the end all $k$.
:::

:::recall guess
For the ball one tests four crumbs at a time, one more than the dimension. [Three are not enough][^three]. This was your guess for the ball of glass:
:::

[^three]: Let the ball have the radius $1$. Take the four points $\left(\pm\frac35, \pm\frac35, \pm\frac35\right)$ with an even number of minus signs. If $v$ is one of them, the other three have the distance $\sqrt{\frac{24}{25}} < 1$ from $-\frac13v$. So any three can be covered. But the average of the squares of the four distances from a place $X$ is $|X|^2 + \frac{27}{25} > 1$, so all four cannot. For a thousand crumbs put the others at most $\frac12$ away from the origin. They lie in all four balls that cover three of the points.

What if finitely many convex sets have no common point, or any number of compact convex sets? Then $n + 1$ of them, or fewer, already have none. If these are compact and not empty, [one can write the proof down in a few inequalities](/read/dev.geo.helly.walls.nearly-one-point). And one may turn the question round: [can a cloud of points be divided into groups](/read/dev.geo.helly.groups.seven-crumbs) such that some point is in the hull of each?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A question for one thing that suits many can be turned round. For each of the many, look at the set of all things that suit it. Then ask for a common point.
- Among more than $n + 1$ points of $\mathbb{R}^n$ there is a relation whose coefficients have the sum zero and are not all zero. If all weights are positive, slide along it until the first weight becomes zero.
- A fair compromise is not always a solution. Look for a point that can be written without each of the troublemakers, as an average whose weights are not negative.
- For finitely many convex sets in $\mathbb{R}^n$ it is enough to test all groups of at most $n + 1$. The same holds for infinitely many, if they are compact.
:::

## Problems

::problem x.geo.convex.transversal

:::write boxes proof | Boxes are easier
Finitely many rectangles, none of them empty, lie in the plane, all with their sides parallel to the two axes.

(a) Show: if any *two* of them have a common point, all have a common point.

(b) Does this remain true if the rectangles may be turned?
+++ hint
A rectangle of this kind is given by two intervals. What does Helly's theorem say on a line?
+++
(a) The rectangle number $i$ consists of the points $(x, y)$ with $x \in A_i$ and $y \in B_i$, where $A_i$ and $B_i$ are intervals. If two rectangles have a common point, then so do their intervals on the first axis, and those on the second. On a line $n + 1 = 2$. So by Helly's theorem there is a number $x$ in all $A_i$ and a number $y$ in all $B_i$. The point $(x, y)$ lies in all rectangles. (If there is only one rectangle, there is nothing to show.)

(b) No. Lay three thin rectangles along the sides of the triangle with the corners $(0, 0)$, $(8, 0)$ and $(0, 8)$. The first is $-1 \le x \le 9$, $-1 \le y \le 1$, the second $-1 \le x \le 1$, $-1 \le y \le 9$, and the third $7 \le x + y \le 9$, $-9 \le x - y \le 9$. Any two of them have a corner of the triangle in common. But in the first two together $x + y \le 2$, and in the third $x + y \ge 7$. *For boxes with parallel sides one test for two dimensions falls apart into two tests for one dimension.* This works in any number of dimensions: two at a time are always enough.
:::

:::write covering proof | Covering the plane with halves
Finitely many closed half-planes cover the whole plane. Show that some three of them, or fewer, already do.

What is the statement in $\mathbb{R}^n$? Show for $n = 2$ that two are not always enough.
+++ hint
What does it mean for the *complements* of the half-planes that every point is covered?
+++
The complement of a closed half-plane is an open half-plane, and this is a convex set. The half-planes cover the plane exactly if their complements have no common point.

If there are at most three half-planes, there is nothing to show. Otherwise suppose that no three of them cover the plane. Then any three of the complements have a common point. By Helly's theorem all complements have a common point, and this point is not covered. That is a contradiction.

In $\mathbb{R}^n$ the same proof gives: if finitely many closed half-spaces cover the whole space, some $n + 1$ of them, or fewer, already do.

For three half-planes of which no two are enough take $x \le 0$, $y \le 0$ and $x + y \ge 0$. A point with $x > 0$ and $y > 0$ has $x + y > 0$, so all points are covered. Without the first the point $(1, -2)$ is still covered by $y \le 0$, but $(-2, 1)$ is not covered by the second and the third. Without the second $(1, -2)$ is not covered, and without the third $(1, 1)$ is not. *A covering of everything is a statement about all points, and yet a small part of it is a complete proof.*
:::
