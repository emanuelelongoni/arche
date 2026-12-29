---
id: dev.top.connected.countable-holes.more-routes-than-holes
title: How many holes does it take to stop a walker?
status: draft
commission: the reading "why-line-not-plane" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.countable-holes.more-routes-than-holes/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Take out of the plane every point whose two coordinates are both fractions. No disc is left whole, however small. Can one still walk from $(\sqrt 2, 0)$ to $(0, \sqrt 2)$ without meeting [one of the holes][^dust]?

[^dust]: ![dust]
  Holes whose coordinates have small denominators, and the straight way between the two points. In truth there are holes in every disc.

Yes, straight ahead. On the way $x + y = \sqrt 2$. The sum of two fractions is a fraction, and $\sqrt 2$ is none. So no hole lies on this segment.

That was luck. What about any other two points that are left? And what if somebody else chooses the holes, not by such a neat rule, but only to annoy us?

:::write guess line | How many holes?
On the line one hole stops a walker. How many are needed in the plane? Guess, and give your reason in one line.
:::

## Whoever can walk sees one colour

A *path* in a space $X$ from $p$ to $q$ is a continuous map $\gamma : [0, 1] \to X$ with $\gamma(0) = p$ and $\gamma(1) = q$. Two paths, one after the other, are again a path, and so is a path [run backwards][^join].

[^join]: From $p$ to $q$ and on to $r$: run each path at double speed. The two pieces agree at the time $\frac12$, so the result is continuous. [What does a part inherit?](/read/dev.top.built.patching.cut-and-join)

:::atom top.trace.paths | Path connected spaces
A space with at least one point is *path connected* if for any two of its points there is a path from one to the other.
:::

Suppose that such a space has been painted with two colours, so that each point has a neighbourhood in its own colour. Give each moment $t$ of a path the colour of the place $\gamma(t)$. Then each moment has a neighbourhood in its own colour, and [the interval $[0, 1]$ is in one piece][^piece]. So the colour never changes on the way. The two ends of a path have the same colour.

[^piece]: A space is *connected*, or *in one piece*, if it has a point and cannot be painted in two colours, both used, so that each point has a neighbourhood in its own colour. The connected parts of the line are the intervals. [Can a space be painted so that nobody lives at a border?](/read/dev.top.connected.intervals.nobody-at-a-border)

:::atom top.trace.forward | A space that can be walked across is in one piece
Every path connected space is connected.
:::

This is how one usually sees that a space is connected. The plane is connected, since any two points are joined by a segment. So is every disc and every triangle. A circle is, because one can walk along it.

::drills walks

## More routes than holes

Let $D$ be the set of holes, and let $p$ and $q$ be two points outside $D$. If $D$ lies thinly, one might hope to walk along and go around each hole when it comes. But $D$ may be [*dense*][^dense], which means that each disc contains a hole. Then there is no next hole, and around none of them is there any room.

[^dense]: The points with fractional coordinates are dense in the plane, for in every interval there is a fraction. But they are *countable*: one can write them in a list, first, second, third and so on, which reaches each of them.

:::pause yes
Every disc contains a hole. Can there still be a path that meets no hole?
+++
A path contains no disc if it consists of two segments, and so nothing is contradicted. At the opening we saw such a path. Being near to holes is not the same as meeting one.
:::

So let us not look for a path around the holes. Let us [offer many paths at once][^fan]. Take the line that crosses the segment from $p$ to $q$ in its middle at a right angle. For each point $m$ of this line there is a route: straight from $p$ to $m$, and then straight from $m$ to $q$.

[^fan]: ![fan]
  Some of the routes. They share the two ends and nothing else.

Now comes the thought on which everything rests. *Two different routes have only $p$ and $q$ in common.* For if a point of a route is neither $p$ nor $q$, it determines the route. If it lies in the half of $p$, draw the line from $p$ through this point, and it hits the middle line at $m$. If it lies in the half of $q$, use the line from $q$.

A hole is neither $p$ nor $q$. So **each hole spoils at most one route.**

::live top-connected/fan

And there are many routes, one for each real number, if we measure along the middle line. If the holes are countable, then the spoilt routes are countable too. But the real numbers [are not][^uncountable]. So some route is free. Nearly all of them are.

[^uncountable]: No list of real numbers contains all of them, not even all of a given interval with more than one point. [In how many ways can one say that the line has no gaps?](/read/dev.ana.line.equivalent-forms.six-promises)

:::atom top.connected.countable-holes | Countably many holes do not stop a walker
Let $D$ be a countable set of points in the plane, and let $p$ and $q$ be two points outside $D$. Then there is a point $m$ such that neither the segment from $p$ to $m$ nor the one from $m$ to $q$ meets $D$. So the plane without $D$ is path connected.

The same holds in $\mathbb R^n$ for every $n \ge 2$.
:::

For [$n > 2$][^more] nothing has to be added. Choose a plane that contains $p$ and $q$, and walk in it.

[^more]: The holes that lie in this plane are countable too. There is a plane through $p$ and $q$ if there is a direction other than the one from $p$ to $q$, that is, if $n \ge 2$.

:::pause
On the line one hole is enough to stop a walker. Which sentence of the proof is false there?
+++
That there are many routes. On the line there is no direction besides the one from $p$ to $q$. Every way from $p$ to $q$ passes through all numbers between them, so all routes share more than their ends.
:::

:::recall guess
No finite number is enough, and no list of holes either. On the line one hole blocks all routes at once. In the plane it blocks at most one of ours.
:::

We did not find the free route. We only know that the holes cannot spoil them all. Remember this kind of proof. It asks for no knowledge of the enemy, except that he is countable.

::drills routes

## Every height, uncountably often

Look at a landscape. Over each point $x$ of the plane there is a height $f(x)$, and $f$ is continuous. Somewhere the height is $100$ and somewhere it is $300$. Then somewhere it is $200$, because the plane is in one piece. At how many places?

Suppose that the height $200$ were taken at countably many points only. Declare these points to be holes. Then there is a path from the low place to the high one that meets no hole. But on the way [every height between $100$ and $300$ occurs][^ivt], and so does $200$, at a point that is no hole. This is a contradiction.

[^ivt]: ![contour]
  Every route from the low place to the high one crosses the height $c$. There are uncountably many routes with only their ends in common.

:::atom top.connected.countable-holes | Continuous functions of several variables
Let $n \ge 2$, let $f : \mathbb R^n \to \mathbb R$ be continuous, and let $c$ lie strictly between two values of $f$. Then $f$ takes the value $c$ at uncountably many points.
:::

In particular no continuous real function on the plane takes each of its values only once. We knew this [with three points and one walk][^known]. Now we see how far such a function is from being one-to-one. And we see once more that the plane is not homeomorphic to the line.

[^known]: [When are two spaces the same?](/read/dev.top.nearness.homeomorphism-tests.the-same-space) The plane *can* be mapped one-to-one onto the line, if the map need not be continuous.

:::pause no
The function $x^2 + y^2$ takes the value $0$ only once. Does this contradict the theorem?
+++
No, because $0$ is the least value and does not lie strictly between two values. A value that a continuous function on the plane takes at only countably many points is its greatest or its least one.
:::

::drills heights

## Walls

What if the holes are not countable? Then it depends on where they are, and no longer on how many. [A circle around $p$][^walls] stops the walker. The distance from $p$ is a continuous function on the path. If $q$ lies outside the circle, this distance has to take the value of the radius. A segment that lies beside $p$ stops nobody, though it has as many points as the circle.

[^walls]: ![walls]
  Both obstacles are uncountable. One of them lies around $p$.

So counting tells us that countable sets are harmless, and about the others it is silent.

:::note
*And with a loop?* The plane stays in one piece without one point, and so does space. Counting pieces does not tell them apart. A rope around the hole does: [in space it can be pulled off](/atom/top.loops.plane-and-space), in the plane it cannot.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a space is in one piece, walk. To show that it is not, paint.
- When obstacles are in the way, do not go around them one by one. Offer more routes than there are obstacles, so that each obstacle spoils at most one.
- For this one has to know only that the routes meet nowhere but at the ends.
- Dense and numerous are different things. Countably many points can be in every disc.
- A continuous function on the plane takes every value strictly between two of its values uncountably often.
:::

## Problems

:::write memory proof | From memory
Let $D$ be a countable part of the plane and let $p \ne q$ be points outside $D$. Prove that there is a path from $p$ to $q$ outside $D$. Do not look back.
+++ hint
Give a route for each real number.
+++ hint
How many routes can contain one given hole?
+++
Let $\ell$ be the line through the midpoint of $p$ and $q$ at a right angle to the segment from $p$ to $q$. For $m \in \ell$ let $R_m$ be the segment from $p$ to $m$ followed by the one from $m$ to $q$. Let $z$ be a point of $R_m$ different from $p$ and $q$. If $z$ is not beyond $\ell$, seen from $p$, then $m$ is the point at which the line through $p$ and $z$ meets $\ell$. If $z$ is beyond $\ell$, then $m$ is the point at which the line through $q$ and $z$ meets $\ell$. So $z$ determines $m$.

Hence each hole lies on at most one $R_m$. The $m$ for which $R_m$ contains a hole form a countable set. The line $\ell$ is not countable. So there is $m \in \ell$ such that $R_m$ contains no hole.
:::

:::write arcs proof | A route without a corner
Our route has a corner at $m$. Show that one can also walk from $p$ to $q$ along the arc of a circle, or straight, and meet none of the countably many holes. Find a third family of routes that would do.
+++ hint
How many circles go through $p$, $q$ and a third point?
+++
Each circle through $p$ and $q$ is cut by them into two arcs, one on each side of the line through $p$ and $q$. Take the arcs on one side. A point $z$ on this side lies on exactly one of them, since three points that are not on a line lie on exactly one circle. So different arcs have only $p$ and $q$ in common. The centres of the circles are the points of the line $\ell$ in the middle, so there are uncountably many arcs. Each hole spoils at most one.

Any family will do that consists of uncountably many paths from $p$ to $q$ of which any two meet only at the ends. With $p = (0, 0)$ and $q = (1, 0)$ one may take the graphs of $t \cdot x(1 - x)$ for all real $t$.
:::

:::write figures proof | Six figures
A point $x$ of a space $X$ is *harmless* if $X$ without $x$ is connected.

(a) Show that a homeomorphism carries harmless points to harmless points, and the others to others.

(b) Count the harmless points of the intervals $(0, 1)$, $[0, 1)$ and $[0, 1]$, of the letter Y, of the letter X and of a circle. Here Y consists of three segments and X of four, which have one end in common and no other common points. All ends belong to the figures. Conclude that no two of the six figures are homeomorphic.
+++ hint
For Y and X look at three kinds of points: free ends, inner points of a segment, and the place where all segments meet.
+++
(a) If $h : X \to Y$ is a homeomorphism, then it gives a homeomorphism from $X$ without $x$ to $Y$ without $h(x)$. One of the two is connected if and only if the other is.

(b) An interval stays connected if one takes away an end, and falls apart if one takes away an inner point. So the three intervals have $0$, $1$ and $2$ harmless points.

In Y and X let $x$ be the place where all segments meet. Without it the segments are disjoint, not empty, and each is open in the rest, because the others are closed. So the figure falls apart. If $x$ is an inner point of a segment, the part of the segment beyond $x$ and all the rest are two disjoint nonempty open parts. If $x$ is a free end, one can still walk between any two points of the rest, through the place where the segments meet. So exactly the free ends are harmless, $3$ and $4$ of them.

A circle without a point is the image of an interval, so it is connected. All its points are harmless, and there are infinitely many.

The numbers are $0, 1, 2, 3, 4$ and infinitely many. By (a) no two of the figures are homeomorphic.
:::

:::write zeros proof | A zero that is alone
Let $f$ be a polynomial in two variables with real coefficients that has only countably many real zeros.

(a) Show that $f \ge 0$ everywhere or $f \le 0$ everywhere.

(b) Let $f(x_0, y_0) = 0$. Show that both partial derivatives of $f$ are $0$ at this point.

(c) The polynomial $x^3 - 2$ has one real zero. Has $x^3 - 2 y^3$ finitely many real zeros, countably many, or uncountably many? Decide without solving an equation.
+++ hint
If $f$ had a positive and a negative value, how often would it take the value $0$?
+++
(a) A polynomial is continuous. If it had a positive and a negative value, $0$ would lie strictly between two values, and there would be uncountably many zeros.

(b) By (a) the value $0$ is the least or the greatest value of $f$. Let it be the least. The function $x \mapsto f(x, y_0)$ of one variable has its least value at $x_0$, so its derivative there is $0$. The same holds for $y$. If $0$ is the greatest value, look at $-f$.

(c) It has the value $1$ at $(1, 0)$ and $-1$ at $(-1, 0)$. So by (a) it has uncountably many real zeros. One variable more has changed everything.
:::
