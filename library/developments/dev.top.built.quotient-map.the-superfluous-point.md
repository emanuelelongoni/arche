---
id: dev.top.built.quotient-map.the-superfluous-point
title: How are points glued?
status: draft
commission: the reading "how-points-are-glued" of the inquiry "gluing-spaces" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.built.quotient-map.the-superfluous-point/checks/
mathematics: dev.top.built.quotient-map.the-superfluous-point/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a thread as long as the interval $[0, 1]$, and [glue its two ends][^bend]. You get a circle.

[^bend]: ![bend]
  The interval $[0, 1]$, bent until its ends $0$ and $1$ fall on each other.

Now a careful person objects. The point $1$ falls on the point $0$, so it is superfluous. Why not leave it out from the beginning? Then no two points have to be glued, and each point of the circle comes from exactly one number $t$ with $0 \le t < 1$.

But if nothing is glued, then nothing happens. The interval $[0, 1)$ stays an interval, and it [is not a circle][^notcircle]. The superfluous point has carried all the information.

[^notcircle]: In the interval whoever walks from $0$ to $\frac 34$ has to pass through $\frac 12$. On a circle no single point blocks the way between two others. [When are two spaces the same?](/read/dev.top.nearness.homeomorphism-tests.the-same-space)

What does "glue" mean, so that this comes out right?

## What time is it?

A clock whose hand goes round once a day shows the time of day. Behind it is time itself, which we think of as a line, measured in days. Two moments $t$ and $t'$ have the same time of day if $t - t'$ is a whole number. The clock has glued them.

Suppose that somebody measures the temperature and claims that it depends only on the time of day. What kind of function is this? We can describe it in two ways. It is a function on the face of the clock. Or it is a function $f$ on the line of time that takes the same value at glued moments, so that $f(t + 1) = f(t)$ for all $t$.

When shall we call the function on the clock *continuous*? There can be only one answer: when $f$ is continuous. We know what that means, for $f$ lives on the line.

This wish will tell us which sets of the clock are open. Let us write it down for any space.

## The open sets of a glued space

Let $X$ be a space, and let $\sim$ be [an equivalence relation][^relation] on it. It says which points are to be glued. The points of the glued space $X / {\sim}$ are the classes. Let $q$ be the map that sends each point to its class.

[^relation]: Each point is equivalent to itself; if $x \sim y$, then $y \sim x$; and if $x \sim y$ and $y \sim z$, then $x \sim z$. The *class* of $x$ consists of all points equivalent to $x$. Different classes have no common point.

First, $q$ should be continuous. We write $q^{-1}(V)$ for the set of all points that lie in a class of $V$, and call them the points *behind* $V$. So if a set $V$ of classes is open, then $q^{-1}(V)$ has to be open in $X$. Do we want more? No. If we refused to call such a $V$ open, some [map to another space][^switch] would be discontinuous that ought to be continuous.

[^switch]: Take the space with the points $0$ and $1$ in which only $\lbrace 0 \rbrace$ is not open. Send the classes in $V$ to $1$ and the others to $0$. A map to this space is continuous if and only if the points that go to $1$ form an open set.

:::atom top.built.quotient | The topology of a glued space
A set $V$ of classes is *open* in $X / {\sim}$ if the points of $X$ that lie in these classes form an open set. With these open sets $X / {\sim}$ is called a *quotient space* of $X$.
:::

It is a topology, because $q^{-1}$ carries unions to unions and intersections to intersections.

Look at the two ends of $[0, 1]$, glued to one point $p$. What does [an open set around $p$][^collar] look like? The points behind it form an open set of $[0, 1]$ that contains $0$ *and* $1$. So it contains all numbers near $0$ and all numbers near $1$. That is how the point $p$ gets neighbours on both sides. And this is the information that the superfluous point has carried: the other end is near.

[^collar]: ![collar]
  An open set around the glued point. In the interval it consists of two pieces, one at each end. On the circle they are one arc.

:::pause
Glue the ends of $[0, 1]$, and let $V$ be the set of the classes of all $t$ with $0 \le t < \frac 14$. Is $V$ open?
+++
No. The points of $[0, 1]$ that lie in these classes are all $t$ with $0 \le t < \frac 14$, and also $1$. This set contains $1$ and no number just below $1$. So it is not open in $[0, 1]$.
:::

::drills glued-sets

## Maps out of a glued space

Has our wish come true?

:::atom top.built.quotient-map | Maps out of a quotient
Let $q : X \to X / {\sim}$ send each point to its class. Let $f : X \to Z$ be a continuous map that takes the same value at equivalent points. Then there is exactly one map $g : X / {\sim} \to Z$ with $g(q(x)) = f(x)$ for all $x$, and $g$ is continuous. Every continuous map on $X / {\sim}$ comes from such an $f$.
:::

There is no choice for $g$. The class of $x$ has to go to $f(x)$, and this is allowed, because all points of the class have the same value. Now let $W$ be an open set of $Z$. The points of $X$ behind $g^{-1}(W)$ are the points that $f$ sends into $W$, and they form an open set. So $g^{-1}(W)$ is open, by the definition of the quotient. And if $g$ is any continuous map on the quotient, then $x \mapsto g(q(x))$ is continuous and takes the same value at equivalent points.

::live top-built/own-function

If you have divided a group by a normal subgroup, or a ring by an ideal, you know this theorem. A homomorphism out of the quotient is a homomorphism on the old group or ring that sends [the normal subgroup to $1$, or the ideal to $0$][^groups]. Only one word has been exchanged.

[^groups]: For groups and rings one has to see that the classes can be multiplied. For spaces that is not needed: every equivalence relation gives a quotient. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

:::note
*In and out.* For a part $A$ of a space it was easy to say what a map *into* $A$ is, and for a product too. For a quotient it is easy to say what a map *out of* it is. Maps into a quotient are harder. To give a walk on the clock is not the same as to give a map to $[0, 1]$: when the walk passes midnight, the number jumps from $1$ to $0$. And if a map out of a glued space also changes with time, is it continuous in place and time together? [May one glue first and move afterwards?](/read/dev.top.mapping.glue-and-move.one-nail)
:::

::drills maps-out

## Is it really the circle?

We have made a space from $[0, 1]$, and there is the circle in the plane. Are they homeomorphic? There is a natural map. Let

$$f(t) = (\cos 2 \pi t, \sin 2 \pi t) \qquad (0 \le t \le 1).$$

It is continuous, it reaches every point of the circle, and $f(t) = f(t')$ for $t \ne t'$ if and only if one of them is $0$ and the other is $1$. So it takes the same value exactly at glued points. By the theorem there is a continuous map $g$ from the glued interval to the circle, and it is a bijection.

Is its inverse continuous? We have been warned. The map $f$ on $[0, 1)$ is a continuous bijection to the circle too, and [its inverse tears the circle][^wind].

[^wind]: The points of the circle that belong to $\frac 12, \frac 23, \frac 34, \dots$ converge to the point that belongs to $0$. But the numbers do not converge to $0$. A continuous bijection need not be a homeomorphism.

What do we need? If $V$ is a set on the circle, and the numbers $t$ behind it form an open set of $[0, 1]$, then $V$ has to be open.

:::atom top.built.recognise | How to recognise a glued space
Let $f : X \to Z$ be continuous and surjective. Glue two points of $X$ if $f$ takes the same value at them. The glued space is homeomorphic to $Z$ by the map $g$ that belongs to $f$, if and only if the following holds: whenever $f^{-1}(V)$ is open in $X$, the set $V$ is open in $Z$. Then $f$ is called a *quotient map*.

This is always so if $X$ is [compact][^compact] and any two different points of $Z$ have open sets around them, one each, without a common point.
:::

[^compact]: A space is *compact* if, whenever open sets cover it, finitely many of them cover it already. The interval $[0, 1]$ is compact, and so are the square and every closed and bounded subset of the plane. That is a theorem which we only quote here.

The first part only says again what we need. The map $g$ is a continuous bijection, and the set of classes that $g$ sends into $V$ is open exactly if $f^{-1}(V)$ is open. So the condition says that $g$ carries open sets to open sets. The second part is the gift. It rests on three facts about compact spaces, which we take on trust on this page. Closed sets of a compact space are compact. Continuous images of compact spaces are compact. And in a space like $Z$, where different points can be kept apart by open sets, compact sets are closed. So $f$ carries each closed set $C$ of $X$ to a closed set of $Z$. Now let $f^{-1}(V)$ be open. Its complement $C$ is closed, so $f(C)$ is closed. The set $C$ consists of all points that $f$ sends outside $V$. Since $f$ is surjective, $f(C)$ is the whole complement of $V$. So $V$ is open.

For the circle everything is there: $[0, 1]$ is compact, and two points of the plane can be kept apart by two discs. The glued interval is the circle.

:::pause
Why can the careful person from the beginning not use this argument for $[0, 1)$?
+++
The interval $[0, 1)$ is not compact. The sets $\lbrack 0, 1 - \frac 1n)$ for $n = 2, 3, 4, \dots$ are open in it and cover it, but finitely many of them do not reach far enough.
:::

And the clock? There we use the same formula for all real $t$. It takes the same value at $t$ and $t'$ if and only if $t - t'$ is a whole number. But $X$ is now the whole line, and it is not compact. Still, if $V$ is a set on the circle such that the moments behind it form an open set of the line, then the moments from $0$ to $1$ among them, both ends included, form an open set of $[0, 1]$. So $V$ is open, by what we have just shown. The clock is the circle too.

Above each point of the circle there lies in the line [a whole ladder of moments][^spiral], $t$, $t \pm 1$, $t \pm 2, \dots$ No one of them is the first. There is only the step from one to the next.

[^spiral]: ![spiral]
  The line, wound above the circle. The points above one point of the circle form [a torsor for the integers](/read/dev.grp.actions.torsor.points-without-origin): exactly one whole number of turns, negative if one goes down, leads from any one of them to any other. The dotted line joins some of them.

::drills recognise

## A square with arrows

Take a square of paper, all $(x, y)$ with $0 \le x \le 1$ and $0 \le y \le 1$. Glue the left side to the right side, each point $(0, y)$ to $(1, y)$. You get [a tube][^square]. Now glue the lower side to the upper side, each $(x, 0)$ to $(x, 1)$. The two ends of the tube come together, and you get the surface of a ring, a *torus*. We have named pairs of points. Whatever else has to be glued because of them is glued too, so that we have an equivalence relation.

[^square]: ![square]
  Sides with the same number of arrows are glued, arrow on arrow. Below, the tube and the ring.

What does our recipe say? We need a map from the square that takes the same value exactly at glued points. Let $e(t) = (\cos 2 \pi t, \sin 2 \pi t)$, and take

$$f(x, y) = \bigl(e(x), e(y)\bigr) .$$

It is continuous, and it reaches every point of the product of two circles. In each coordinate it takes the same value at $0$ and $1$ and at no other two numbers, so it takes the same value exactly at glued points. The square is compact, and two different points of the product can be kept apart, since they differ in at least one coordinate. So the glued square is homeomorphic to the product of two circles. A point of the torus is a pair of clock times. That is why the hour hand and the minute hand of a watch, if one could turn them freely, move on a torus.

:::pause
Which points of the square lie in the class of the corner $(0, 0)$?
+++
All four corners: $(0, 0)$ is glued to $(1, 0)$ and to $(0, 1)$, and both of these are glued to $(1, 1)$. Here one sees why the gluing has to be an equivalence relation. We named only pairs of opposite points, and the rest follows.
:::

If one glues only the left and the right side, but turns one of them over, so that $(0, y)$ falls on $(1, 1 - y)$, then one gets the *Möbius band*. Its surprising edge is the subject of a problem below.

::drills square

## Side by side

Sometimes one wants to glue points of different spaces, for example the ends of two strings. Then one first puts the spaces side by side.

:::atom top.built.sum | The disjoint union
Let $(X_j)$ be a family of spaces. Their *disjoint union* consists of all pairs $(j, x)$ with $x$ in $X_j$. A set is open in it if its part in each $X_j$ is open in $X_j$.
:::

The label $j$ keeps the pieces apart, even if they have common points or are copies of the same space. A map out of the disjoint union is continuous if and only if it is continuous on each piece. The reason is the same as for quotients: a set is open if and only if all the sets behind it, one in each piece, are open.

So two strings, glued at one end each, are a quotient of a disjoint union. A continuous map out of the result is a continuous map on each string, with the same value at the two glued ends. That is the theorem on [closed pieces that agree where they overlap][^pieces], seen from the other side.

[^pieces]: If finitely many closed sets cover a space, then a map that is continuous on each of them is continuous. [What does a part of a space inherit?](/read/dev.top.built.patching.cut-and-join)

:::write whole-proof proof | Out of a quotient
Let $\sim$ be an equivalence relation on a space $X$, and $q : X \to X / {\sim}$ the map to the classes. Show: a map $g$ from $X / {\sim}$ to a space $Z$ is continuous if and only if $x \mapsto g(q(x))$ is continuous. Then show that the quotient topology is the only topology on the set $X / {\sim}$ for which this holds for all spaces $Z$ and all maps $g$.
+++ hint
Which points of $X$ lie behind $g^{-1}(W)$?
+++ hint
For the second part compare two such topologies by the map that moves nothing.
+++
Let $W$ be an open set of $Z$. A point $x$ is sent into $W$ by $x \mapsto g(q(x))$ if and only if $q(x)$ lies in $g^{-1}(W)$. So the points of $X$ that are sent into $W$ are the points behind $g^{-1}(W)$. By the definition of the quotient topology, $g^{-1}(W)$ is open if and only if they form an open set. This holds for every $W$, and the claim follows.

Let $Q_1$ and $Q_2$ be the set $X / {\sim}$ with two topologies that both have the property. The map $Q_1 \to Q_1$ that moves nothing is continuous. By the property of $Q_1$ the map $q : X \to Q_1$ is continuous, and in the same way $q : X \to Q_2$. Now consider the map $Q_1 \to Q_2$ that moves nothing. If one applies $q$ first, one gets $q : X \to Q_2$, which is continuous. By the property of $Q_1$ the map itself is continuous. So every open set of $Q_2$ is open in $Q_1$. Exchange the two to get the other half.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A set of classes is open if the points behind it form an open set.
- A continuous map out of a glued space is a continuous map on the old space that takes the same value at glued points.
- To recognise a glued space, look for a continuous map that takes the same value exactly at glued points and reaches everything. If the old space is compact and the target keeps its points apart, there is nothing left to check.
- A point that seems superfluous may be the one that says what is near.
:::

## Problems

:::write two-origins proof | A line with two zeros
Take two copies of the real line, and glue each number $x \ne 0$ of the first copy to the same number of the second. The two zeros are not glued. Show that in the glued space the sequence $1, \frac 12, \frac 13, \dots$ converges to both zeros, and that every open set around the one zero meets every open set around the other. Show that each point has an open set around it that is homeomorphic to the line.
+++ hint
What does an open set around one of the zeros look like in each of the two copies?
+++
Let $V$ be an open set that contains the zero of the first copy. The numbers of the first copy that lie behind $V$ form an open set of the line that contains $0$. So they contain all $\frac 1n$ from some $n$ on. Hence $V$ contains the classes of these $\frac 1n$. So the sequence converges to the first zero, and in the same way to the second. If $V$ and $V'$ are open sets around the two zeros, both contain the class of $\frac 1n$ for large $n$.

Let $V_1$ be the set of the classes of all points of the first copy. The points behind it are the whole first copy and all $x \ne 0$ of the second. This is open, so $V_1$ is open. The map from the first copy to $V_1$ that sends each point to its class is a continuous bijection. It carries open sets to open sets: if $U$ is open in the first copy, the points behind its image are $U$ and, in the second copy, $U$ without $0$, and both are open. So it is a homeomorphism. The second copy gives a set $V_2$ in the same way, and each point lies in $V_1$ or in $V_2$.
:::

:::write collapse proof | Shrinking a piece to a point
In the interval $[0, 1]$ glue all points of $[\frac 13, \frac 23]$ to one point, and nothing else. Show that you get an interval again. Now glue instead all points of the *open* interval $(\frac 13, \frac 23)$ to one point, and nothing else. Do you get an interval?
+++ hint
Find a function on $[0, 1]$ that stands still exactly between $\frac 13$ and $\frac 23$.
+++ hint
In the second case, look at open sets around the class of $\frac 13$.
+++
Let $f(t) = t$ for $t \le \frac 13$, $f(t) = \frac 13$ for $\frac 13 \le t \le \frac 23$, and $f(t) = t - \frac 13$ for $t \ge \frac 23$. The formulas agree where the closed pieces meet, so $f$ is continuous. It maps $[0, 1]$ onto $[0, \frac 23]$, and it takes the same value exactly at glued points. Since $[0, 1]$ is compact and points of the line can be kept apart, the glued space is homeomorphic to $[0, \frac 23]$, and so to $[0, 1]$.

In the second case let $m$ be the class of the open interval. The set $\lbrace m \rbrace$ is open, since the points behind it form an open interval. Let $V$ be an open set that contains the class of $\frac 13$. The points behind it contain numbers a little greater than $\frac 13$. So $V$ contains $m$. Hence the class of $\frac 13$ and $m$ cannot be kept apart by open sets. In an interval any two points can be kept apart. So the space is not homeomorphic to an interval.
:::

:::write moebius proof | The edge of the Möbius band
In the square of all $(x, y)$ with $0 \le x, y \le 1$ glue each point $(0, y)$ to $(1, 1 - y)$, and nothing else. The *edge* of the band consists of the classes of the points with $y = 0$ or $y = 1$. Show that this edge is homeomorphic to one circle. What is the edge if one glues $(0, y)$ to $(1, y)$ instead?
+++ hint
Begin at $(0, 0)$ and follow the lower side. Where do you arrive, and where do you go on?
+++ hint
Give a map from the lower and the upper side to the circle that uses half of the circle for each.
+++
The lower side goes from $(0, 0)$ to $(1, 0)$, and $(1, 0)$ is glued to $(0, 1)$. The upper side goes from there to $(1, 1)$, which is glued to $(0, 0)$. So one follows both sides one after the other and comes back.

Let $e(t) = (\cos 2 \pi t, \sin 2 \pi t)$, and let $E$ be the union of the lower and the upper side of the square. Define $f$ on $E$ by $f(x, 0) = e(\frac x2)$ and $f(x, 1) = e(\frac{1 + x}2)$. It is continuous on each of the two sides, and these are closed in $E$ and do not meet, so it is continuous. It reaches the whole circle. The lower side covers the numbers from $0$ to $\frac 12$ and the upper side those from $\frac 12$ to $1$. So two different points have the same value only if both values are $e(\frac 12)$, for $(1, 0)$ and $(0, 1)$, or both are $e(0) = e(1)$, for $(0, 0)$ and $(1, 1)$. These are the glued pairs.

We compare the topology that it has as a part of the band with the one that it has as $E$ with points glued. A set of classes is closed if and only if the points behind it form a closed set, as one sees from the complements. The set $E$ is closed in the square and contains with a point all points that are glued to it. So the edge is closed in the band, and a subset of the edge is closed in the edge if and only if it is closed in the band. A subset of the edge is closed in the band if and only if the points behind it, which lie in $E$, form a closed set of the square, and this holds if and only if they form a closed set of $E$. So the two topologies agree. Since $E$ is compact, the edge is homeomorphic to the circle.

If $(0, y)$ is glued to $(1, y)$, then the lower side closes to a circle by itself, and so does the upper one. The edge consists of two circles without a common point.
:::
