---
id: dev.geo.between.wall.sea-and-garden
title: When does a wall fit between two sets?
status: draft
commission: the reading "when-does-wall-fit" of the inquiry "positive-weights" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.between.wall.sea-and-garden/checks/
mathematics: dev.geo.between.wall.sea-and-garden/mathematics.yaml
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
  A fence at a small height, and the point where it enters the garden.

There is no such fence. And yet the two sets have no common point, and [both are convex](/read/dev.geo.between.hull.the-dog-is-home).

We must allow a little more. A line that touches one of the sets, or both, may still keep them apart. The coast itself does it: the sea lies on one side of it, together with the coast, and the garden on the other.

*A wall* between two sets $A$ and $B$ is a hyperplane $\{f = 0\}$ such that $f \le 0$ on $A$ and $f \ge 0$ on $B$. Here $f$ is an affine function that is not constant. Both sets may touch the wall. For sets that are not convex there is often no wall, even if one is a single point: think of a point in the middle of a circle. But if both sets are convex and have no common point, is there always a wall?

## Paint every point

We begin with something that needs less. Let us paint *every* point of the space red or blue. All points of $A$ shall be red and all points of $B$ blue, and both colours shall be convex. A wall gives such a painting, or almost: one still has to paint the wall itself.

Such a painting exists always, over every ordered field and in every dimension.

:::atom geo.between.partition | Two convex sets divide the whole space
Let $A$ and $B$ be convex sets without a common point in an affine space $X$ over an ordered field. Then there is a convex set $C$ that contains $A$ and has no common point with $B$, such that the rest $X \setminus C$ is convex, too.
:::

How does one find $C$? If $A$ is empty, take $C = \varnothing$. Otherwise begin with $A$, and make it larger as long as possible, always convex and never touching $B$. If the space is countable, take one point after the other, and add it with everything that this makes necessary, unless that would touch $B$. In general one uses [Zorn's lemma][^zorn]. In the end there is a red set $C$ that cannot be made larger.

[^zorn]: It says here: if every chain of such sets, in which of any two one contains the other, has a union that is again such a set, then there is one that lies in no larger one. The union of a chain of convex sets is convex, for two points of it lie already in one of the sets.

If one adds a single point to a convex set, what else becomes necessary?

:::atom geo.between.join | The hull of two convex sets
Let $A$ and $B$ be convex sets that are not empty, in an affine space over an ordered field. The convex hull of $A \cup B$ is the union of all segments $[P, Q]$ with $P \in A$ and $Q \in B$. In particular, the hull of a convex set $C \neq \varnothing$ and a point $P$ consists of the segments from $P$ to the points of $C$.
:::

For in an average of points of $A$ and of $B$ one can first put together the points of $A$, then those of $B$, and in the end the two results.

So if a point $P$ is not in the largest red set $C$, we know why: there is a red point $D$ such that the segment $[P, D]$ meets $B$. This is all we need.

:::write whole-proof proof | The rest is convex, too
Let $C$ be a convex set that is not empty and does not meet the convex set $B$. Suppose that for each point $P$ outside $C$ there is a point $D$ in $C$ such that $[P, D]$ meets $B$. Prove that $X \setminus C$ is convex.
+++ hint
Suppose that $P$ and $Q$ are outside, but that a point $R$ [between them][^triangle] is in $C$. Then there are $D$ and $E$ in $C$, and points $F$ and $G$ of $B$ on $[P, D]$ and $[Q, E]$. Draw this.
+++ hint
The segment $[F, G]$ enters the triangle $R D E$. The segment lies in $B$, and the triangle in $C$. Find a common point with weights: mix $F$ and $G$ so that $P$ and $Q$ come together in the same ratio as in $R$.
+++
Let $R = (1 - r)P + rQ$ be in $C$, with $0 \le r \le 1$. Let $F = (1 - s)P + sD$ and $G = (1 - t)Q + tE$ be in $B$, with $D, E \in C$. Then $s \neq 1$ and $t \neq 1$, because $D$ and $E$ are not in $B$.

Take the weights $a = (1 - r)(1 - t)$ for $F$ and $b = r(1 - s)$ for $G$. They are not negative, and not both are $0$. Put $N = a + b$. In the average $Z = \frac aN F + \frac bN G$ the points $P$ and $Q$ have the weights

$$\frac{(1 - s)(1 - t)}{N} (1 - r) \qquad \text{and} \qquad \frac{(1 - s)(1 - t)}{N}\, r .$$

So together they are a multiple of $R$, and

$$Z = \frac{(1 - s)(1 - t)}{N} R + \frac{as}{N} D + \frac{bt}{N} E .$$

These weights are not negative, and their sum is $1$. So $Z$ is in $C$. But as a point of $[F, G]$ it is also in $B$. This cannot be.
:::

[^triangle]: ![triangle]
  Points of $C$ are drawn hollow, points of $B$ green. The segment from $F$ to $G$ enters the triangle.

## A border that is not there

Now we have two convex colours that fill the space. Is the border between them a wall?

Look at a line, first with the rational numbers only. Paint a rational number red if it is negative or if its square is less than $2$. Paint all others blue. No red number lies between two blue ones, and no blue one between two red ones. *And there is no border.* Between the colours there is a hole, at the place where $\sqrt 2$ would be. Whatever rational number you propose as a wall, [a red number is above it or a blue one below](/atom/geo.between.false-rational-wall).

Dedekind called such a painting a *cut*. The real numbers are made so that each cut has a border. If the real line is painted in two convex colours, and red is on the left, then the least upper bound of the red numbers is the wall.

::drills paint

From now on we use the real numbers. In $\mathbb R^n$ there is more to do, for one must find a direction first.

## All differences at once

A wall in $\mathbb R^n$ has an equation $u \cdot x = c$ with a vector $u \neq 0$. If we find a $u$ with

$$u \cdot a \le u \cdot b \qquad \text{for all } a \in A,\ b \in B ,$$

then we also find $c$: take the least upper bound of all $u \cdot a$. So we look for $u$, and the condition says something about the differences $b - a$ only. Let

$$M = \{\, b - a : a \in A,\ b \in B \,\} .$$

This is a convex set, and $0 \notin M$, because $A$ and $B$ have no common point. *Two sets and a wall have become one set and one point.* We need a $u$ with $u \cdot m \ge 0$ for all $m \in M$.

:::pause
What is $M$ for the sea and the garden? Which vectors $u$ are possible?
+++
$M$ consists of all vectors $(x, y)$ with $y > 0$. Indeed a point of the garden is always higher than a point of the sea. And each vector with $y > 0$ occurs: take a point of the garden so far in the east that it is lower than $y$, and a suitable point of the sea.

So $u$ must be a positive multiple of $(0, 1)$. There is only one direction for the wall. And $0$ is not in $M$, but as near to $M$ as you like. This is why there is no room.
:::

If $M$ were closed, we could take the point $p$ of $M$ that [is nearest to $0$][^nearest]. Then $u = p$ does it. For let $m \in M$. The points $p + t(m - p)$ with $0 < t \le 1$ are in $M$, and so they are not nearer to $0$ than $p$:

$$|p|^2 \le |p + t(m - p)|^2 = |p|^2 + 2t\; p \cdot (m - p) + t^2 |m - p|^2 .$$

Divide by $t$, and let $t$ become small. We get $p \cdot (m - p) \ge 0$, and so $p \cdot m \ge |p|^2 > 0$.

[^nearest]: ![nearest]
  The point $p$ of a closed convex set that is nearest to $0$, and the line through $p$ at right angles to $p$. No point of the set is on the near side of this line.

But $M$ need not be closed, as the sea and the garden show. So we do it for a few differences at a time. For finitely many points $m_1, \dots, m_k$ of $M$ the hull is closed. It lies in $M$, so $0$ is not in it, and the nearest point gives a $u$ of length $1$ with $u \cdot m_i \ge 0$ for these $k$ points.

Now one needs *one* vector $u$ for all $m \in M$. Here we use [a theorem about the sphere][^compact]: if closed subsets of the unit sphere of $\mathbb R^n$ are given, and any finitely many of them have a common point, then all of them have a common point. For each $m$ take the set of the $u$ of length $1$ with $u \cdot m \ge 0$. Finitely many have a common point, as we have just seen. So there is a $u$ for all.

[^compact]: This is one way to say that the sphere is compact. A step from "any finitely many" to "all" nearly always hides a compact set.

:::atom geo.between.separation | A wall between two convex sets
Let $A$ and $B$ be convex subsets of $\mathbb R^n$ that are not empty and have no common point.

There is a wall between them: an affine function $f$, not constant, with $f \le 0$ on $A$ and $f \ge 0$ on $B$. If $A$ is closed and $B$ is closed and bounded, one can choose $f$ so that $f < 0$ on $A$ and $f > 0$ on $B$.
:::

In the second case $M$ is closed, and the first idea works at once. There is even some room on both sides.

::drills nearest

## Take one thing away

The proof used several things. Each is needed, and for each there is an example that fails without it.

| What was used | Where | Without it |
|---|---|---|
| real numbers | the least upper bound $c$, the compact sphere | [the cut at $\sqrt 2$](/atom/geo.between.false-rational-wall) |
| finite dimension | the compact sphere | [the polynomials](/atom/geo.between.false-every-dimension) |
| one set is bounded | $M$ is closed, so there is room | [the sea and the garden](/atom/geo.between.false-gap) |
| finitely many points $m_i$ | their hull is closed | [a line and a point](/atom/geo.between.false-closed-hull) |

:::pause no
Take the real vector space of all polynomials in one variable. Let $A$ contain only the polynomial $0$, and let $B$ be the set of all polynomials with a positive leading coefficient. Both sets are convex. Is there a wall between them?
+++
No. Suppose that $f(p) = l(p) + c$ with a linear $l$, and $f(0) = c \le 0$, and $f \ge 0$ on $B$. Take any polynomial $p$, and $n$ larger than its degree. Then $x^n + s\,p$ is in $B$ for *every* real number $s$. So $l(x^n) + s\, l(p) + c \ge 0$ for all $s$, and this is only possible if $l(p) = 0$. So $l = 0$, and $f$ is constant. With the signs exchanged it is the same.

One can still paint the space in two convex colours. But the border is no wall.
:::

The last line of the table is about hulls. Let $S$ consist of the line $y = 0$ and the point $(0, 1)$. The hull contains all points with $0 \le y < 1$, but at the height $1$ only the one point. So the hull of a closed set need not be closed. For finitely many points this cannot happen.

::drills assumptions

:::recall guess
This was your guess about the fence. What would you build now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare two sets, look at the set of their differences and at one point.
- A largest set of a kind has a useful property: for each thing that you cannot add, there is a reason.
- The nearest point gives a right angle, and the right angle gives a wall.
- From "any finitely many" to "all" one needs something compact.
- To understand a theorem, take away one assumption at a time, and look for the example.
:::

## Problems

::problem x.geo.between.half-spaces

:::write machine proof | A machine that knows only one line
A simple machine shall learn to tell two kinds of things apart, say healthy and sick plants. It measures $n$ numbers of each plant, so each plant is a point of $\mathbb R^n$. Some points are marked red and some blue, finitely many of each kind and at least one. The machine may only use a hyperplane: it says "red" on one open side and "blue" on the other. It *succeeds* if it is right for all marked points.

1. Show that it can succeed exactly when the hull of the red points and the hull of the blue points have no common point.
2. In the plane let $(0,0)$ and $(1,1)$ be red, and $(1,0)$ and $(0,1)$ blue. Can it succeed?
3. Let $n + 1$ points of $\mathbb R^n$ lie in no smaller flat. Show that it can succeed for every way to mark them with both colours.
4. Show that for any $n + 2$ different points of $\mathbb R^n$ there is a way to mark them for which it cannot succeed.
+++ hint
In the first part, the hull of finitely many points is closed and bounded.
+++ hint
In the third part, use the weights of a point with respect to the $n + 1$ points. In the fourth, there is a relation between $n + 2$ points: numbers $c_i$ with the sum $0$, not all $0$, with $\sum c_i P_i = 0$. Look at the signs.
+++
1. Suppose that $f < 0$ at the red points and $f > 0$ at the blue ones. The open sides are convex, so $f < 0$ on the red hull and $f > 0$ on the blue hull. They have no common point. Conversely, let the hulls have no common point. They are closed and bounded, and so there is an $f$ with $f < 0$ on the one and $f > 0$ on the other.

2. No. The point $(\frac12, \frac12)$ is in both hulls.

3. Every point is an average of the $P_i$ with exactly one list of weights $\lambda_i$, and each $\lambda_i$ is an affine function. Let $f$ be the sum of the $\lambda_i$ of the blue points minus the sum of those of the red points. It is $1$ at each blue point and $-1$ at each red one.

4. If $P_0, \dots, P_{n+1}$ are $n + 2$ points of $\mathbb R^n$, the $n + 1$ vectors $P_i - P_0$ with $i \ge 1$ are dependent. This gives numbers $c_i$, not all $0$, with $\sum c_i = 0$ and $\sum c_i P_i = 0$. Mark the points with $c_i > 0$ red and all others blue. Both colours occur, because the sum is $0$. Let $s$ be the sum of the positive $c_i$. Then
$$\sum_{c_i > 0} \frac{c_i}{s} P_i = \sum_{c_i < 0} \frac{-c_i}{s} P_i$$
is a common point of the two hulls. By the first part the machine cannot succeed.

So $n + 1$ is the largest number of points for which one such machine can learn every marking of some list of so many points. This number says how much a kind of machine can learn at all, and one can define it for other machines, too.
:::
