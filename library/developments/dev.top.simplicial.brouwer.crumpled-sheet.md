---
id: dev.top.simplicial.brouwer.crumpled-sheet
title: Must some point stay where it is?
status: draft
commission: the reading "what-follows-from-bare-fact" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.simplicial.brouwer.crumpled-sheet/checks/
mathematics: dev.top.simplicial.brouwer.crumpled-sheet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take two sheets of paper of the same size, and lay one exactly on the other. Now lift the upper one, [crumple it][^paper] without tearing it, and drop it on the lower one, so that no part of it sticks out. Then some point of the crumpled sheet lies exactly above the place where it was at the beginning.

[^paper]: ![paper]
  A crumpled sheet on a flat one. The point $x$ of the upper sheet lies above the point $f(x)$ of the lower one.

You may crumple as you like. You may fold the sheet, turn it over and drop it at any place. There is always such a point.

On a tyre this is false. Give the tyre a little turn, and every point has moved.

:::write guess line
What does a sheet of paper have that a tyre does not have? How would you begin to look for the point?
:::

## Wait until it stops

For a point $x$ of the upper sheet, let $f(x)$ be the point of the lower sheet below it. As the sheet is not torn, $f$ is continuous. We look for a point with $f(x) = x$, a *fixed point*.

Here is an idea. Start anywhere, and repeat: $x$, $f(x)$, $f(f(x))$ and so on. If this comes to rest somewhere, it is at a fixed point.

:::pause no
Does it always come to rest? Try it with a quarter turn of a round disc.
+++
Each point except the centre goes around in a circle of four and never comes to rest. There is a fixed point, the centre. But one finds it only if one starts there.
:::

If $f$ brings any two points closer by a fixed factor, repeating works, and [it is a fine theorem][^contract]. A crumpled sheet lies closer together than a flat one, so for paper it would nearly be enough. But let the sheet be of rubber, and it may be stretched too. Then we need another idea. *It will not find the point. It will show that the opposite is impossible.*

[^contract]: [When does repeating a step lead to a solution?](/read/dev.ana.contract.banach.repeating-a-step) There the point is also the only one.

## Label the points by what does not grow

Let us take a triangle for the sheet. Each point of a triangle is a mixture of the three corners. So it has three coordinates
$$\begin{gathered} x = (x_0, x_1, x_2), \quad x_i \ge 0, \\ x_0 + x_1 + x_2 = 1. \end{gathered}$$
The corner number $0$ is $(1, 0, 0)$. On the side opposite to this corner $x_0 = 0$.

Suppose that $x$ is moved to $f(x)$. Both have coordinates with the sum $1$. So they [cannot all grow][^one].

[^one]: In dimension one the triangle is a segment, and $x_0 + x_1 = 1$. Then the result is the theorem that a continuous function skips no value, for $f(x) - x$. [Why is no value skipped?](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran)

:::pause
Show that there is even a number $i$ with $x_i > 0$ and $f(x)_i \le x_i$.
+++
Suppose that $f(x)_i > x_i$ for each $i$ with $x_i > 0$. Add these coordinates up. The sum of the $x_i$ is $1$, since the others are $0$. So the sum of the $f(x)_i$ would be larger than $1$. But the coordinates of $f(x)$ are not negative and have the sum $1$.
:::

Choose such an $i$ for each point $x$ and call it the *label* of $x$. The label says: *you have not moved closer to the corner $i$*, as measured by this coordinate.

Corner number $0$ has the label $0$, since only its coordinate $x_0$ is positive. On the side between the corners $0$ and $1$ only the labels $0$ and $1$ occur. So a label at $x$ is always a corner of the smallest face that contains $x$.

What would a point look like that has all three labels? None of its coordinates would grow. But the sum stays $1$, so none could get smaller either. It would be a fixed point. A point has one label only. *But perhaps there are three points, very close together, with the three labels.*

## One room with all labels

Cut the triangle into small triangles, and label each corner of this net. The inside is [quite arbitrary][^labels]. Only the rule for the sides holds.

[^labels]: ![labels]
  A cut triangle with labels. Each side carries only the labels of its two ends.

:::atom top.simplicial.sperner | Somewhere all labels meet
Let a simplex with the corners $0, 1, \dots, n$ be cut from its centres, as often as you like. Let each corner of the net have a label from $0, \dots, n$ that is a corner of the smallest face containing it. Then the number of small simplices with all $n + 1$ labels is odd. So there is at least one.
:::

It was found by Emanuel Sperner in 1928. The labels look like a game with no rules. How can one be sure?

*Read the label as an order:* go to the corner with this number. Then each corner of the net goes to a corner of the large triangle. A small triangle with three different labels is spread over the whole triangle, and each other one is flattened to a side or to a corner.

Now follow the large triangle $s$ through two maps. First cut it. This is a chain map $S$. Then push each corner to its label. This is a chain map $\lambda$. What is $\lambda S(s)$?

:::pause
What does $\lambda S$ do to a corner of the large triangle, to a side, and then to the triangle itself?
+++
A corner has its own number as label, so it stays. All corners of the net on a side have labels of this side. So the side goes to a multiple of itself. The same holds for the triangle.

[A chain map with this property is the identity][^only]. For if $\lambda S(s) = k s$ and the claim is known for the sides, then
$$k \, \partial s = \partial \lambda S(s) = \lambda S(\partial s) = \partial s,$$
and $\partial s \ne 0$. So $k = 1$.
:::

[^only]: There it was used to show that cutting and pushing back changes nothing. [Does a finer net catch more holes?](/read/dev.top.cohomology.subdivision.finer-net)

So $\lambda S(s) = s$. In $S(s)$ each small triangle occurs once, with a sign. Those with fewer than three labels contribute $0$. Each one with all labels contributes $s$ or $-s$. *Hence, counted with signs, there is exactly one.* So the number of them is odd, and it is not $0$.

Look at what was used: $\partial s \ne 0$. The shell of a simplex is not zero, and in the shell itself nothing has it as its border. The net may be as wild as you like, but it has to cover the inside, because it covers the border.

:::note
*Another way.* One can also walk through the net like through a house. Each side with the labels $0$ and $1$ is a door. One comes in from outside, and at the end one stands in a room that has only one door. This is [the proof by counting doors](/atom/top.simplicial.sperner.proof-by-counting-doors). It shows how to find the room, and the proof above shows why there must be one.
:::

::proofs two-proofs

::drills labels

::live top-simplicial/labels

## In the limit nothing moves

For each fineness there is a small triangle with all three labels. Call its corners $x$, $y$, $z$, with the labels $0$, $1$, $2$. So
$$f(x)_0 \le x_0, \quad f(y)_1 \le y_1, \quad f(z)_2 \le z_2.$$

Now cut finer and finer. Each cut makes the small triangles [smaller by a fixed factor][^factor], so in the end $x$, $y$ and $z$ are as close to each other as we like. They may jump about from one net to the next. But a bounded sequence in the plane has a subsequence that converges. So for some of the nets $x$ converges to a point $p$, and then $y$ and $z$ converge to the same point.

[^factor]: If all edges have at most the length $d$, then after a cut from the centres they have at most the length $\frac 23 d$. In dimension $n$ the factor is $\frac{n}{n + 1}$.

As $f$ is continuous, the three inequalities hold in the limit:
$$f(p)_0 \le p_0, \quad f(p)_1 \le p_1, \quad f(p)_2 \le p_2.$$
On both sides the sum is $1$. So all three are equalities, and $f(p) = p$.

*Thus the triangle has a fixed point.* With $n + 1$ labels in place of three the same proof works for the simplex of dimension $n$.

:::pause
Where was it used that $f$ is continuous? Where was it used that the triangle contains its border?
+++
Continuity gave the inequalities in the limit. The labels exist without it, and also the small triangles with all labels.

The limit $p$ of points of the triangle must lie in the triangle. Without the border it could lie outside. For example, on the segment $0 < x < 1$ without its ends the map $x \mapsto x^2$ has no fixed point.
:::

And the sheet of paper? Put it into a large triangle, on the table. For a point $x$ of the triangle first go to the nearest point of the sheet, and then apply $f$. This is a [continuous map][^nearest] of the triangle to itself, so it has a fixed point. This point lies in the sheet, since all values of $f$ do. So its nearest point is itself, and it is a fixed point of $f$.

[^nearest]: In a convex set, closed and not empty, there is one nearest point to each point, and it depends continuously on the point. In a ring this fails at the centre of the hole.

:::atom top.simplicial.brouwer | Brouwer's fixed point theorem
Let $C$ be a non-empty, compact and convex subset of $\mathbb{R}^n$, and let $f : C \to C$ be continuous. Then there is an $x$ in $C$ with $f(x) = x$.
:::

::drills limit

## Nobody can pull a drum onto its rim

Take the skin of a drum. Can one pull it, without tearing it, onto the rim, so that the rim stays where it is? One has the feeling that it must tear.

:::atom top.simplicial.no-retraction | No map from the ball to its border keeps the border
Let $B$ be the closed unit ball in $\mathbb{R}^n$, $n \ge 1$, and $S$ its border. There is no continuous map $r : B \to S$ with $r(x) = x$ for all $x$ in $S$.
:::

:::pause
Prove it with the fixed point theorem. Suppose there is such an $r$. How do you make a map of the ball without a fixed point?
+++
Let $f(x) = -r(x)$, so first go to the border and then to the opposite point. This is a continuous map from $B$ to $B$. If $f(x) = x$, then $x = -r(x)$ lies on the border. So $r(x) = x$, and $x = -x$. Then $x = 0$, but $0$ does not lie on the border.
:::

This is the form in which the shell of a simplex and its hole can be seen best. In the ball the border is filled. A map that keeps it would carry the filling into the border itself, and there is none there.

## And on the tyre?

[Turn the tyre a little][^turn]. No point stays. So a proof for the tyre cannot exist. But where does our proof stop?

[^turn]: ![turn]
  Each point is moved along the tyre by the same amount.

It stops at the labels. We had coordinates with the sum $1$ on the whole space, and each point had to have one that does not grow. A tyre has no such coordinates. Inside each small triangle there are some, but the turn takes the point into another triangle.

One could think that the hole is to blame. A [flat ring][^ring] has a hole, and one can turn it. But a hole does not always help. A figure like the letter Y has no hole, and each continuous map of it to itself has a fixed point. For a sphere without its inside, the map to the opposite point has none, although a sphere has no hole for a round trip. What counts is what the map does with the holes. This leads to a number that one can calculate from the homology.

[^ring]: The points of the plane whose distance from $0$ is between $1$ and $2$.

:::recall guess
In a sheet one can describe a point by coordinates that have the sum $1$. So not all of them can grow. A fixed point is a place where none of them grows.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a point where nothing moves, look for points close together for which different things do not grow, and let them come together.
- Labels at corners are a map. Ask how often it covers the whole simplex, counted with signs.
- What a map does on the border decides how often it covers the inside.
- The theorem says that there is a point. It does not say how to find it, and repeating the map need not lead there.
:::

:::write whole-proof proof | From labels to a fixed point
Let $\Delta$ be the triangle of the points $(x_0, x_1, x_2)$ with $x_i \ge 0$ and the sum $1$, and let $f : \Delta \to \Delta$ be continuous. Prove that $f$ has a fixed point. You may use that in each labelled cut of the triangle there is a small triangle with all labels, if each label is a corner of the smallest face that contains the point.
+++ hint
Give $x$ a label $i$ with $x_i > 0$ and $f(x)_i \le x_i$.
+++
*Labels.* For $x$ in $\Delta$ there is an $i$ with $x_i > 0$ and $f(x)_i \le x_i$. Otherwise the sum of $f(x)_i$ over all $i$ with $x_i > 0$ would be larger than the sum of these $x_i$, which is $1$. But it is at most $1$. Choose such an $i$ as the label. As $x_i > 0$, the point does not lie on the side opposite to $i$, nor is it a corner other than $i$. So $i$ is a corner of the smallest face that contains $x$.

*Limit.* Cut the triangle $r$ times. There is a small triangle whose corners $x^r, y^r, z^r$ have the labels $0, 1, 2$. The largest distance of two corners of a small triangle tends to $0$ as $r$ grows. The triangle $\Delta$ is closed and bounded. So for a subsequence of the $r$ the points $x^r$ converge to a point $p$ of $\Delta$, and then $y^r$ and $z^r$ converge to $p$ too.

*Conclusion.* From $f(x^r)_0 \le x^r_0$ and the continuity of $f$ we get $f(p)_0 \le p_0$. In the same way $f(p)_1 \le p_1$ and $f(p)_2 \le p_2$. The coordinates of $f(p)$ and of $p$ both have the sum $1$. So no inequality is strict, and $f(p) = p$.
:::

## Problems

:::write equation proof | An equation solved by its border
Let $B$ be the closed unit ball in $\mathbb{R}^n$, $n \ge 1$, and let $g : B \to \mathbb{R}^n$ be continuous with $g(x) = x$ for all $x$ with $\lvert x \rvert = 1$. Show that the equation $g(x) = y$ has a solution for each $y$ with $\lvert y \rvert < 1$.
+++ hint
First let $y = 0$. If $g(x)$ is never $0$, one may divide by $\lvert g(x) \rvert$.
+++ hint
For another $y$, go from $y$ in the direction of $g(x)$ until you meet the border.
+++
*The case $y = 0$.* If $g(x) \ne 0$ for all $x$, then $r(x) = g(x) / \lvert g(x) \rvert$ is a continuous map from $B$ to its border $S$. For $\lvert x \rvert = 1$ we have $r(x) = x$. There is no such map.

*The general case.* Suppose that $g(x) \ne y$ for all $x$. The ray from $y$ through $g(x)$ meets $S$ in exactly one point, since $y$ lies inside the ball. Let $r(x)$ be this point. It is $y + t \, (g(x) - y)$, where $t > 0$ is the positive solution of $\lvert y + t \, (g(x) - y) \rvert^2 = 1$. This quadratic equation has the leading coefficient $\lvert g(x) - y \rvert^2 > 0$ and the constant term $\lvert y \rvert^2 - 1 < 0$. So it has exactly one positive solution, and by the formula for the solutions it depends continuously on $x$. If $\lvert x \rvert = 1$, then $g(x) = x$ lies on $S$ and on the ray, so $r(x) = x$. Again there is no such map.
:::

:::write positive proof | A mixture that keeps its proportions
Let $A$ be a real matrix with $n$ rows and $n$ columns, $n \ge 1$, in which all entries are positive. Think of $n$ kinds of animals, and of $A$ as the change of their numbers from one year to the next. Show that there is a vector $x$ with non-negative entries, not all zero, and a number $c > 0$ with $A x = c x$. Then show that all entries of $x$ are positive.
+++ hint
Look only at the proportions: divide $A x$ by the sum of its entries.
+++
Let $\Delta$ be the set of the vectors with non-negative entries with the sum $1$. It is non-empty, convex, closed and bounded. For $x$ in $\Delta$ all entries of $A x$ are positive, since all entries of $A$ are positive and some entry of $x$ is. Let $s(x) > 0$ be the sum of the entries of $A x$. Then $f(x) = A x / s(x)$ is a continuous map from $\Delta$ to $\Delta$. By the fixed point theorem there is an $x$ in $\Delta$ with $A x = s(x) \, x$. Let $c = s(x)$.

All entries of $c x = A x$ are positive, and $c > 0$. So all entries of $x$ are positive.
:::
