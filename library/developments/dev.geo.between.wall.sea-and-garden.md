---
id: dev.geo.between.wall.sea-and-garden
title: When does a wall fit between two sets?
status: draft
commission: the reading "when-does-wall-fit" of the inquiry "positive-weights" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.between.wall.sea-and-garden/checks/
mathematics: dev.geo.between.wall.sea-and-garden/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

The coast is straight and has no end. South of it is the sea, and the coast itself is already wet. In coordinates the sea is the half-plane $y \le 0$. North of the coast lies [a garden][^coast] that also has no end. It consists of the points with $x > 0$ and $y \ge \frac1x$.

[^coast]: ![coast]
  The sea and the garden. Both go on without end, and so does the coast.

The sea never reaches the garden. Build a straight fence between them, without a bend and without an end, that touches neither the garden nor the water.

:::write guess line
Which line do you take? If you think that there is none, say what goes wrong.
:::

## There is no room

A line that is not parallel to the coast runs into the sea. So the fence must be a line $y = c$, and $c > 0$, since otherwise it stands in the water. But then [look far to the east][^east]. At $x = \frac2c$ the garden begins at the height $\frac c2$, and this is below the fence. So part of the garden is on the wrong side.

[^east]: ![east]
  A fence $y = c$ with a small $c$, and the point $(\frac1c, c)$ where it enters the garden.

There is no such fence. And yet the two sets have no common point, and both are [convex](/read/dev.geo.between.hull.the-dog-is-home). For the garden this says that $\frac{1}{(1-t)a + tb} \le \frac{1-t}{a} + \frac tb$ for $a, b > 0$ and $0 \le t \le 1$. Multiplied out, it says $t(1-t)(a-b)^2 \ge 0$.

We must allow a little more. A line that touches one of the sets, or both, may still keep them apart. The coast itself does it: the sea lies on one side of it, together with the coast, and the garden on the other.

*A wall* between two sets $A$ and $B$ is a hyperplane $\{f = 0\}$ such that $f \le 0$ on $A$ and $f \ge 0$ on $B$. Here $f$ is an affine function that is not constant. Both sets may touch the wall. For sets that are not convex there is often no wall, even if one is a single point: think of a point in the middle of a circle. But if both sets are convex and have no common point, is there always a wall?

## Paint every point

We begin with something that needs less. Let us paint *every* point of the space red or blue. All points of $A$ shall be red and all points of $B$ blue, and both colours shall be convex. A wall gives such a painting, or almost: one still has to paint the wall itself.

Such a painting always exists, in every dimension, and not only over the real numbers: it is enough that the numbers form an [ordered field][^ordered], as the rational numbers do.

[^ordered]: A field with a total order such that $a < b$ always gives $a + c < b + c$, and such that products of positive numbers are positive. Without an order there is no "between".

:::atom geo.between.partition | Two convex sets divide the whole space
Let $A$ and $B$ be convex sets without a common point in an affine space $X$ over an ordered field. Then there is a convex set $C$ that contains $A$ and has no common point with $B$, such that the rest $X \setminus C$ is convex, too.
:::

How does one find $C$? If $A$ is empty, take $C = \varnothing$. Otherwise begin with $A$, and make it larger as long as possible, always convex and never touching $B$. If the space is countable, take one point after the other, and add it with everything that this makes necessary, unless that would touch $B$. In general one uses [Zorn's lemma][^zorn]. In the end there is a red set $C$ that cannot be made larger.

[^zorn]: There is at least one such set, namely $A$. The lemma says here: if every non-empty chain of such sets, in which of any two one contains the other, has a union that is again such a set, then there is one that lies in no larger one. The union contains $A$ and does not meet $B$, and it is convex, for two points of it lie already in one of the sets.

If one adds a single point to a convex set, what else becomes necessary?

:::atom geo.between.join | The hull of two convex sets
Let $A$ and $B$ be convex sets that are not empty, in an affine space over an ordered field. The convex hull of $A \cup B$ is the union of all segments $[P, Q]$ with $P \in A$ and $Q \in B$. In particular, the hull of a convex set $C \neq \varnothing$ and a point $P$ consists of the segments from $P$ to the points of $C$.
:::

For in an average of points of $A$ and of $B$, with weights that are not negative, one can first put together the points of $A$, then those of $B$, and in the end the two results.

So if a point $P$ is not in our red set $C$, which cannot be made larger, we know why: there is a red point $D$ such that the segment $[P, D]$ meets $B$. This is all we need.

:::write whole-proof proof | The rest is convex, too
Let $C$ be a convex set that is not empty and does not meet the convex set $B$. Suppose that for each point $P$ outside $C$ there is a point $D$ in $C$ such that $[P, D]$ meets $B$. Prove that $X \setminus C$ is convex.
+++ hint
Suppose that $P$ and $Q$ are outside, but that a point $R$ between them is in $C$. Then there are $D$ and $E$ in $C$, and points $F$ and $G$ of $B$ on $[P, D]$ and $[Q, E]$. Draw this.
+++ hint
The segment $[F, G]$ [enters the triangle][^triangle] $R D E$. The segment lies in $B$, and the triangle in $C$. Find a common point with weights: mix $F$ and $G$ so that $P$ and $Q$ come together in the same ratio as in $R$.
+++
Suppose that $P$ and $Q$ are not in $C$, but $R = (1 - r)P + rQ$ is, with $0 \le r \le 1$. Let $F = (1 - s)P + sD$ and $G = (1 - t)Q + tE$ be in $B$, with $D, E \in C$. Then $s \neq 1$ and $t \neq 1$, because $D$ and $E$ are not in $B$.

Take the weights $a = (1 - r)(1 - t)$ for $F$ and $b = r(1 - s)$ for $G$. They are not negative, and not both are $0$. Put $N = a + b$. In the average $Z = \frac aN F + \frac bN G$ the points $P$ and $Q$ have the weights

$$\frac{(1 - s)(1 - t)}{N} (1 - r) \qquad \text{and} \qquad \frac{(1 - s)(1 - t)}{N}\, r .$$

So together they are a multiple of $R$, and

$$Z = \frac{(1 - s)(1 - t)}{N} R + \frac{as}{N} D + \frac{bt}{N} E .$$

These weights are not negative, and their sum is $1$. So $Z$ is in $C$. But as a point of $[F, G]$ it is also in $B$. This cannot be.
:::

[^triangle]: ![triangle]
  $P$ and $Q$ are outside $C$. The hollow points are in $C$, and so is the shaded triangle. $F$ and $G$ are in $B$. The point $Z$ would be in both sets.

## A border that is not there

Now we have two convex colours that fill the space. Is the border between them a wall?

Look at a line, first with the rational numbers only. Paint a rational number red if it is negative or if its square is less than $2$. Paint all others blue. No red number lies between two blue ones, and no blue one between two red ones. *And there is no border.* Between the colours there is a hole, at the place where $\sqrt 2$ would be. Whatever rational number you propose as a wall, [a red number is above it or a blue one below](/atom/geo.between.false-rational-wall).

Dedekind called such a painting a *cut*. The real numbers are made so that each cut has a border. If the real line is painted in two convex colours, if both occur, and if red is on the left, then the least upper bound of the red numbers is the wall.

::drills paint

From now on we use the real numbers. In $\mathbb R^n$, too, the border between two convex colours is a wall, if both colours occur. But there is more to do, for one must find a direction first. We do this for any two convex sets, painted or not.

## All differences at once

Let $A$ and $B$ be convex subsets of $\mathbb R^n$ that are not empty and have no common point. A wall in $\mathbb R^n$ has an equation $u \cdot x = c$ with a vector $u \neq 0$. If we find a $u$ with

$$u \cdot a \le u \cdot b \qquad \text{for all } a \in A,\ b \in B ,$$

then we also find $c$: take the least upper bound of all $u \cdot a$. So we look for $u$, and the condition says something about the differences $b - a$ only. Let

$$M = \{\, b - a : a \in A,\ b \in B \,\} .$$

This is a convex set: an average of differences is the difference of the averages. And $0 \notin M$, because $A$ and $B$ have no common point. *Two sets and a wall have become one set and one point.* We need a $u \neq 0$ with $u \cdot m \ge 0$ for all $m \in M$.

:::pause
What is $M$ for the sea and the garden? Which vectors $u \neq 0$ are possible?
+++
$M$ consists of all vectors $(x, y)$ with $y > 0$. Indeed a point of the garden is always higher than a point of the sea. And each vector with $y > 0$ occurs: take a point of the garden so far in the east that it is lower than $y$, and a suitable point of the sea.

So $u$ must be a positive multiple of $(0, 1)$. The wall must be a horizontal line. And $0$ is not in $M$, but as near to $M$ as you like. So between the sea and the garden there is no strip, however narrow. A single line might still fit between two such sets. Here the only one is the coast, and it belongs to the sea.
:::

If $M$ were closed, we could take the point $p$ of $M$ that [is nearest to $0$][^nearest]. It exists, because one needs to look only at the part of $M$ in a large ball around $0$, and this part is closed and bounded. Then $u = p$ does it. For let $m \in M$. The points $p + t(m - p)$ with $0 < t \le 1$ are in $M$, and so they are not nearer to $0$ than $p$:

$$|p|^2 \le |p + t(m - p)|^2 = |p|^2 + 2t\; p \cdot (m - p) + t^2 |m - p|^2 .$$

Divide by $t$, and let $t$ become small. We get $p \cdot (m - p) \ge 0$, and so $p \cdot m \ge |p|^2 > 0$.

[^nearest]: ![nearest]
  The point $p$ of a closed convex set without $0$ that is nearest to $0$, and the line through $p$ at right angles to $p$. No point of the set is on the near side of this line.

But $M$ need not be closed, as the sea and the garden show. So we do it for a few differences at a time. Take finitely many points $m_1, \dots, m_k$ of $M$. The lists of weights that are not negative and have the sum $1$ form a closed and bounded set. So among the averages of the $m_i$ there is one that is nearest to $0$. The hull lies in $M$, so this point is not $0$, and it gives a $u$ of length $1$ with $u \cdot m_i \ge 0$ for these $k$ points.

Now one needs *one* vector $u$ for all $m \in M$. Here we use [a theorem about the sphere][^compact]: if closed subsets of the unit sphere of $\mathbb R^n$ are given, and any finitely many of them have a common point, then all of them have a common point. For each $m$ take the set of the $u$ of length $1$ with $u \cdot m \ge 0$. Finitely many have a common point, as we have just seen. So there is a $u$ for all.

[^compact]: This is one way to say that the sphere is *compact*. In $\mathbb R^n$ the compact sets are the closed and bounded ones. When you see a step from "any finitely many" to "all", look for a compact set.

:::atom geo.between.separation | A wall between two convex sets
Let $A$ and $B$ be convex subsets of $\mathbb R^n$ that are not empty and have no common point.

There is a wall between them: an affine function $f$, not constant, with $f \le 0$ on $A$ and $f \ge 0$ on $B$. If $A$ is closed and $B$ is closed and bounded, one can choose $f$ so that $f < 0$ on $A$ and $f > 0$ on $B$.
:::

In the second case $M$ is closed. For let $b_k - a_k$ converge to $z$. As $B$ is closed and bounded, some of the $b_k$ converge to a point $b$ of $B$. The $a_k$ with the same numbers converge to $b - z$, and this is in $A$. So the first idea works at once: $u \cdot b - u \cdot a \ge |p|^2$ for all $a$ and $b$, and the wall can stand in the middle of this gap.

::drills nearest

::live geo-between/fence

## Take one thing away

The proof used several things. Does it need them? We begin with the finite dimension.

:::pause no
Take the real vector space of all polynomials in one variable. Let $A$ contain only the polynomial $0$, and let $B$ be the set of all polynomials with a positive leading coefficient. Both sets are convex. Is there a wall between them?
+++
No. Suppose that $f(p) = l(p) + c$ with a linear $l$, and $f(0) = c \le 0$, and $f \ge 0$ on $B$. Take any polynomial $p$, and $n$ larger than its degree. Then $x^n + s\,p$ is in $B$ for *every* real number $s$. So $l(x^n) + s\, l(p) + c \ge 0$ for all $s$, and this is only possible if $l(p) = 0$. So $l = 0$, and $f$ is constant. With the signs exchanged it is the same.

One can still paint the space in two convex colours. But the border is no wall.
:::

That the sets are convex and have no common point was used, too. Without the first, think again of the point in the middle of a circle in the plane. Without the second, think of two lines in the plane that cross. Here are the other things. For each of them there is an example where the theorem fails without it, or at least the step.

| What was used | Where | Without it |
|---|---|---|
| real numbers | the least upper bound $c$, the compact sphere | [the cut at $\sqrt 2$](/atom/geo.between.false-rational-wall) |
| finite dimension | the compact sphere | [the polynomials](/atom/geo.between.false-every-dimension) |
| closed sets, one of them bounded | $M$ is closed, so there is room | [the sea and the garden](/atom/geo.between.false-gap) |
| finitely many points $m_i$ | a point of the hull is nearest to $0$ | [a line and a point](/atom/geo.between.false-closed-hull) |

In the last line it is only the step. The hull of a closed set need not be closed, and then it may have no point that is nearest to $0$.

::drills assumptions

:::recall guess
This was your guess about the fence. What would you build now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To separate two sets, separate the set of their differences from $0$.
- A set that cannot be made larger is useful: for each thing that you cannot add, there is a reason.
- The nearest point gives a right angle, and the right angle gives a wall.
- A compact set helps from "any finitely many" to "all".
- To understand a theorem, take away one assumption at a time, and look for the example.
:::

## Problems

::problem x.geo.between.half-spaces

:::write machine proof | A machine that knows only one line
A simple machine shall learn to tell two kinds of things apart, say healthy and sick plants. It measures $n$ numbers of each plant, so each plant is a point of $\mathbb R^n$. Some points are marked red and some blue, finitely many of each kind and at least one. The machine may only use a hyperplane: it says "red" on one open side and "blue" on the other. It *succeeds* if it is right for all marked points.

1. Show that it can succeed exactly when the hull of the red points and the hull of the blue points have no common point.
2. In the plane let $(0,0)$ and $(1,1)$ be red, and $(1,0)$ and $(0,1)$ blue. Can it succeed?
3. Take $n + 1$ points of $\mathbb R^n$ that do not all lie in one hyperplane. Show that it can succeed for every way to mark them with both colours.
4. Show that for any $n + 2$ different points of $\mathbb R^n$ there is a way to mark them for which it cannot succeed.
+++ hint
In the first part, the hull of finitely many points is closed and bounded.
+++ hint
In the third part, use the weights, now also negative ones, of a point with respect to the $n + 1$ points. In the fourth, there is a relation between $n + 2$ points: numbers $c_i$ with the sum $0$, not all $0$, with $\sum c_i P_i = 0$. Look at the signs.
+++
1. Suppose that $f < 0$ at the red points and $f > 0$ at the blue ones. The open sides are convex, so $f < 0$ on the red hull and $f > 0$ on the blue hull. They have no common point. Conversely, let the hulls have no common point. They are closed and bounded, and so there is an $f$ with $f < 0$ on the one and $f > 0$ on the other.

2. No. The point $(\frac12, \frac12)$ is in both hulls.

3. Every point is an average of the $P_i$ with exactly one list of weights $\lambda_i$ with the sum $1$, some of them perhaps negative, and each $\lambda_i$ is an affine function. Let $f$ be the sum of the $\lambda_i$ of the blue points minus the sum of those of the red points. It is $1$ at each blue point and $-1$ at each red one.

4. If $P_0, \dots, P_{n+1}$ are $n + 2$ points of $\mathbb R^n$, the $n + 1$ vectors $P_i - P_0$ with $i \ge 1$ are dependent. This gives numbers $c_i$, not all $0$, with $\sum c_i = 0$ and $\sum c_i P_i = 0$. Mark the points with $c_i > 0$ red and all others blue. Both colours occur, because the sum is $0$. Let $s$ be the sum of the positive $c_i$. Then
$$\sum_{c_i > 0} \frac{c_i}{s} P_i = \sum_{c_i < 0} \frac{-c_i}{s} P_i$$
is a common point of the two hulls. By the first part the machine cannot succeed.

So $n + 1$ is the largest number of points for which there is a list of so many points where the machine can succeed for every marking with both colours. For among more points one can mark $n + 2$ as in the fourth part. This number is one measure of how rich a kind of machine is, and one can define it for other machines, too.
:::
