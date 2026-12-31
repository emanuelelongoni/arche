---
id: dev.geo.helly.corners.rubber-band
title: Which points of a convex set do the walls find?
status: draft
commission: the reading "when-can-wall-put-between" of the inquiry "helly" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.helly.corners.rubber-band/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Lay two equal coins side by side on the table, some way apart, and [stretch a rubber band around them][^band]. Look at the shape inside the band.

[^band]: ![band]
  Two coins and a rubber band. The four dark points are where the straight pieces begin.

Which points of this shape must you keep, so that averages of them give all the others? Nothing from the inside, for every inner point lies between two others. Nothing from the straight pieces either, except their ends. But the two outer half circles are needed with all their points.

:::write guess line | Write your guess
Take one of the four points where a straight piece begins. Is there a line that touches the shape *only* in this point?
:::

## Corners

A point of a convex set can be dispensed with if it is in the middle between two other points of the set. The others are the ones that count.

A point $e$ of a convex set $C$ is called *extreme*, or a *corner* of $C$, if it is not the middle of two different points of $C$.

:::pause
Find the corners of a square with its inside, of a closed disc, of a closed half-plane, and of a disc without its edge.
+++
The square has its four corners. *A disc has infinitely many corners*: all points of the circle. For if $x$ and $y$ are different and at most $1$ away from the centre, their middle is nearer than $1$.

A closed half-plane has none. Every point at its edge lies between two others at the edge. A disc without its edge has none either, since around every point there is still some room.
:::

The last two examples have no corners for different reasons. One of the sets is not bounded, and the other is not closed. *If a convex set is bounded and closed, its corners tell everything.*

:::atom geo.convex.extreme | Compact convex sets are the hulls of their corners
A point $e$ of a convex set $C$ is *extreme* if $e = \frac12(x + y)$ with $x, y \in C$ implies $x = y = e$. Every compact convex set in $\mathbb{R}^n$ is the convex hull of its extreme points.
:::

Hermann Minkowski found this for the space around us. The theorem of Krein and Milman carries it over to normed spaces of any dimension: a compact convex set is the smallest *closed* convex set that contains its corners. If the dimension is infinite, one may have to add [limits of averages][^box].

[^box]: Take the sequences with $0 \le x_j \le 2^{-j}$ for $j = 1, 2, 3, \dots$, in the space of the sequences whose squares have a finite sum. They form a compact convex set, a box with infinitely many sides that become short quickly. At a corner each $x_j$ is $0$ or $2^{-j}$, for otherwise one could move this entry both ways. In an average of finitely many corners each number $2^jx_j$ is a sum of some of the weights. There are finitely many weights, so $2^jx_j$ takes only finitely many values. But for the point with $x_j = \frac{2^{-j}}{j + 1}$ it takes the values $\frac12, \frac13, \frac14, \dots$ So this point of the box is no average of corners, only a limit of averages.

How does one find a corner? With a wall. Push a straight wall towards the set until it touches. If it touches in a single point, this is a corner. But it can also touch in more, as a level wall does at the rubber band.

## Walls that touch

First, how does one get a wall that touches at a given place? [From a point outside we know it](/read/dev.geo.between.wall.sea-and-garden). If $C$ is closed, convex and not empty and $x$ is not in it, there is a nearest point $p$ of $C$, and the wall through $p$ perpendicular to $x - p$ has all of $C$ behind it.

:::atom geo.convex.nearest-point | The nearest point of a convex set
Let $C \subseteq \mathbb{R}^n$ be closed, convex and not empty, and let $x \in \mathbb{R}^n$. There is exactly one $p \in C$ with $|x - p| \le |x - y|$ for all $y \in C$. A point $p \in C$ has this property if and only if

$$(x - p) \cdot (y - p) \le 0 \qquad\text{for all } y \in C .$$
:::

If there were a point $y$ of $C$ on the near side of the wall, one could go from $p$ a small step towards $y$ and come closer to $x$.

:::pause
Now let $x$ be in $C$, but at its edge: there are points outside of $C$ as near to $x$ as one likes. How do you get a wall through $x$ itself that has all of $C$ on one side?
+++
Take points $x_1, x_2, \dots$ outside of $C$ that tend to $x$. For each there is a direction $u_k$ of length $1$ with $u_k \cdot y < u_k \cdot x_k$ for all $y \in C$. All directions of length $1$ together form a sphere, and this is compact. So some of the $u_k$, infinitely many, tend to a $u$ of length $1$. Along these we get in the limit $u \cdot y \le u \cdot x$ for all $y \in C$.
:::

:::atom geo.convex.separation | A wall beside a convex set, and one that touches it
Let $C \subseteq \mathbb{R}^n$ be convex and not empty.

(a) If $C$ is closed and $x \notin C$, there are $u \in \mathbb{R}^n$ with $u \ne 0$ and a number $c$ with $u \cdot y < c < u \cdot x$ for all $y \in C$.

(b) If $C$ is closed and $x \in C$ is not an interior point of $C$, there is $u \ne 0$ with $u \cdot y \le u \cdot x$ for all $y \in C$. The hyperplane of the points $z$ with $u \cdot z = u \cdot x$ is called a *supporting hyperplane* at $x$.
:::

::live geo-helly/own-wall

## A wall inside the wall

Back to the rubber band. Let the coins have the radius $1$ and the centres $(-1, 0)$ and $(1, 0)$. The point $(1, 1)$ is a corner. Now look for its wall.

:::pause
Which lines through $(1, 1)$ have the whole shape on one side? What else do they touch?
+++
Such a line must have the coin around $(1, 0)$ on one side. So it is the tangent of this coin at $(1, 1)$, the line of height $1$. *There is no other.* And it contains the whole straight piece from $(-1, 1)$ to $(1, 1)$.
:::

So this corner has no wall of its own.

:::atom geo.helly.false-corner-alone | Too much to ask
Let $C \subseteq \mathbb{R}^n$ be compact and convex, and let $e$ be an extreme point of $C$. Then there is $u \in \mathbb{R}^n$ with $u \cdot y < u \cdot e$ for all $y \in C$ with $y \ne e$.
:::

But the wall has not failed. It has led us from the shape to a segment, and within this segment the point $(1, 1)$ is an end. There a second wall finds it. *A wall, and then a wall inside the wall.*

:::pause
Let a wall touch the convex set $C$, and let $F$ be the part of $C$ in the wall. Why is every corner of $F$ also a corner of $C$?
+++
Let $u \cdot y \le c$ on $C$, with $F$ the part where $u \cdot y = c$. Let $e$ be a corner of $F$, and suppose that $e = \frac12(x + y)$ with $x, y \in C$. Then $c = \frac12(u \cdot x + u \cdot y)$, and both terms are at most $c$. So both are equal to $c$, and $x$ and $y$ lie in $F$. As $e$ is a corner of $F$, we get $x = y = e$.

*An average, with positive weights, of numbers that are at most $c$ is $c$ only if all of them are.*
:::

Now the theorem can be proved, by going down with the dimension. A cube [shows the way][^cube]: a wall touches it in a face, a wall inside the face touches an edge, and a wall inside the edge touches a corner.

[^cube]: ![cube]
  A cube, one of its faces, an edge of the face, and an end of the edge.

:::write whole-proof proof | Corners are enough
Prove that every compact convex set $C$ in $\mathbb{R}^n$ is the hull of its corners. Use induction on the dimension $d$ of the smallest flat that contains $C$. You may use that at each point of the edge there is a wall that touches, and that the corners of the part in the wall are corners of $C$.
+++ hint
Treat the points at the edge first. For a point inside, draw any line through it.
+++ hint
Take the smallest flat that contains $C$ as the space in which you work. Why is this needed?
+++
If $C$ is empty, or $d = 0$ and $C$ is a single point, there is nothing to show. Let $d \ge 1$, and let the statement be true for smaller dimensions. Work in the smallest flat that contains $C$, a space of dimension $d$.

*A point $x$ at the edge.* There is $u \ne 0$ with $u \cdot y \le u \cdot x$ for all $y \in C$. The set $F$ of the points of $C$ with $u \cdot y = u \cdot x$ is compact and convex, it contains $x$, and it lies in a flat of dimension $d - 1$. By induction $x$ is an average of corners of $F$, and these are corners of $C$.

*A point $x$ inside.* Take any line through $x$ in the flat. It meets $C$ in a compact convex set, a segment from $y$ to $z$, and $x$ lies between $y$ and $z$. On the line there are points outside of $C$ next to $y$ and next to $z$. So $y$ and $z$ lie at the edge. By the first part both are averages of corners, and so $x$ is, too.

*Why the smallest flat?* A disc that lies in space has no inner points there. Then every point is at the edge, and the wall may be the plane of the disc itself. It touches in the whole disc, and nothing is gained.
:::

[An average of many corners is one of at most $n + 1$ of them](/read/dev.geo.helly.few.crumbs-and-coin). So in the plane every point of a compact convex set is an average of three corners, or fewer.

::drills corners

## What one can do with corners

A function $f$ on a convex set is *convex* if on every segment it stays below its chord: $f(tx + (1 - t)y) \le t f(x) + (1 - t) f(y)$ for $0 \le t \le 1$. The distance from a given place is such a function, and so is every affine function.

:::pause
Let $f$ be convex and continuous on a compact convex set $C$ that is not empty. Show that some corner has the greatest value of $f$.
+++
Let $x$ be a point with the greatest value $m$. Write $x = \sum t_ie_i$ with corners $e_i$ and $t_i > 0$. Then [$f(x) \le \sum t_if(e_i)$][^many], and so $m = f(x) \le \sum t_if(e_i) \le m$, since no value is greater than $m$. So all the $f(e_i)$ are equal to $m$.
:::

[^many]: For two terms this is the definition. For more, write $x = t_1e_1 + (1 - t_1)w$, where $w$ is the average of the other $e_i$ with the weights $\frac{t_i}{1 - t_1}$. Then $f(x) \le t_1f(e_1) + (1 - t_1)f(w)$, and $w$ has one term less.

:::atom geo.helly.max-at-corner | A convex function is largest at a corner
Let $C \subseteq \mathbb{R}^n$ be compact, convex and not empty, and let $f \colon C \to \mathbb{R}$ be continuous and convex. Then $f$ takes its greatest value on $C$ at an extreme point of $C$.
:::

A set with infinitely many points, and perhaps only four corners to be tested: this is what makes it possible to calculate the best plan for a factory or a railway, where the conditions are inequalities and the aim is an affine function.

One must be careful with limits. In space the corners need not form a closed set. Take a circle that lies flat, and [a vertical needle through one of its points][^needle], sticking out equally far above and below. In the hull of both this point is the middle of the needle. So it is no corner, but all other points of the circle are, as near to it as one likes.

[^needle]: ![needle]
  A circle and a needle. The hollow point is not a corner of the hull, and its neighbours on the circle are.

:::atom geo.helly.false-corners-closed | A limit of corners
The extreme points of a compact convex set in $\mathbb{R}^n$ form a closed set.
:::

## The farthest point

Some corners do have a wall of their own. Let the dimension $n$ be at least $1$, so that there are walls. Choose any place $z$, and look for a point $e$ of $C$ that is farthest from $z$. If $e = z$, then $C$ has no other point, and every wall through $e$ will do. Let $e \ne z$. Then all of $C$ lies in a ball around $z$ with $e$ at its edge. The tangent wall of the ball at $e$ touches the ball only there. So it touches $C$ only there as well.

:::atom geo.helly.farthest | A farthest point is a corner
Let $C \subseteq \mathbb{R}^n$ be convex, let $z \in \mathbb{R}^n$, and let $e \in C$ be a point with $|y - z| \le |e - z|$ for all $y \in C$. Put $u = e - z$. Then $u \cdot y < u \cdot e$ for all $y \in C$ with $y \ne e$, and $e$ is an extreme point of $C$.

If $C$ is compact and not empty, there is such an $e$ for every $z$.
:::

:::pause
Is the point $(1, 1)$ of the rubber band farthest from some place, perhaps from one that is very far away, straight below?
+++
From no place at all. Otherwise it would have a wall of its own, and we have seen that it has none.

One can also see it directly. The point of a coin that is farthest from $z$ lies on the line through $z$ and the centre of the coin. (If $z$ is the centre, all points of the circle are equally far.) So if $(1, 1)$ is farthest on its own coin, $z$ lies on the vertical line through $(1, 0)$. But from there $(-1, 1)$ is farther away.

From $z = (0, -h)$ with $h > 0$ there are two farthest points,

$$\left(\pm\left(1 + \tfrac1{\sqrt{1 + h^2}}\right),\ \tfrac h{\sqrt{1 + h^2}}\right) .$$

The larger $h$ is, the closer they come to $(1, 1)$ and $(-1, 1)$. They never arrive.
:::

::drills walls

:::recall guess
At these four points there is no such line. Each is a corner of the set, and yet every line that touches the shape there touches it along the whole straight piece. This was your guess about the four points:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A corner is a point that is not in the middle of two others. A compact convex set in $\mathbb{R}^n$ is known from its corners.
- If an average with positive weights has the greatest possible value, all its terms have it. This one remark shows that corners in a wall are corners, and that a continuous convex function on a compact convex set in $\mathbb{R}^n$, not empty, takes its greatest value at some corner.
- A wall that touches may touch in more than a corner. Work in the smallest flat that contains the set. Then the part in the wall is flatter, and there one goes on.
- To find a point with special properties, look for a farthest one.
:::

## Problems

:::write largest-triangle proof | The largest triangle
Let $P$ be a convex polygon with its inside. Among all triangles with corners in $P$ there is one with the greatest area. Show that one can choose it such that its corners are corners of $P$.
+++ hint
Hold two of the corners of the triangle fixed. What kind of function is the area of the position of the third?
+++
Let $A$, $B$, $C$ be points of $P$ whose triangle has the greatest area. Such points exist, because the area depends continuously on them and $P$ is compact.

Hold $A$ and $B$ fixed. The area for a third corner $X$ is $\frac12|\det(B - A,\ X - A)|$. The determinant is an affine function of $X$, and the absolute value of an affine function is convex: $|t\alpha + (1 - t)\beta| \le t|\alpha| + (1 - t)|\beta|$. So the area takes its greatest value over $X \in P$ at a corner $C'$ of $P$. Replace $C$ by $C'$. The area has not become smaller, so it is still the greatest one.

In the same way replace $B$, and then $A$. *One moves one point at a time, and each time a function of this one point is convex. The area as a function of all three points together need not be convex, and nobody asked for it.* For example, let $0 \le t \le 1$, and let the corners be $(0, 0)$, $(t, 0)$ and $(0, 1 - t)$, all in one square. The area is $\frac{t(1 - t)}2$. For $t = \frac14$ and $t = \frac34$ it is $\frac3{32}$, but halfway, for $t = \frac12$, it is $\frac18$.
:::

:::write farthest-points proof | The farthest points are nearly enough
Let $C \subseteq \mathbb{R}^n$ be compact, convex and not empty. Let $D$ be the smallest closed convex set that contains all points of $C$ that are farthest from some place $z \in \mathbb{R}^n$. Show that $D = C$.

What does this say about the four points of the rubber band, which are farthest from no place?
+++ hint
If $x$ is in $C$ and not in $D$, there is a wall between $x$ and $D$. Now go very far away, on the side of $D$, and look at $C$ from there.
+++
$C$ is closed, convex and contains the farthest points, so $D \subseteq C$. And $D$ is not empty. Suppose that $x \in C$ is not in $D$. Then there are $u \ne 0$ and a number $c$ with $u \cdot y < c < u \cdot x$ for all $y \in D$.

For $N > 0$ let $z = -Nu$, and let $e$ be a point of $C$ that is farthest from $z$. Then $e \in D$, so $u \cdot e < c$. From $|e + Nu|^2 \ge |x + Nu|^2$ we get

$$2N\,(u \cdot x - u \cdot e) \le |e|^2 - |x|^2 .$$

The left side is greater than $2N(u \cdot x - c)$, and this grows beyond all bounds with $N$. The right side is at most the greatest value of $|y|^2$ on $C$. For large $N$ this is a contradiction.

The four points are limits of points of the half circles that are farthest from some place. *Seen from far away, a ball looks like a wall.* This is why the farthest points find everything up to limits.
:::
