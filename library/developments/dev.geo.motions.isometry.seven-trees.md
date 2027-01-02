---
id: dev.geo.motions.isometry.seven-trees
title: Which maps keep distances?
status: draft
commission: the reading "which-maps-keep-distances" of the inquiry "plane-motions" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.motions.isometry.seven-trees/checks/
mathematics: dev.geo.motions.isometry.seven-trees/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Seven trees stand in a flat meadow. Anna and Ben measured all the distances between them, $21$ numbers, and each has a copy of the list. The trees have numbers, but nobody wrote down where north is, or anything else. At home each of them draws [a plan][^plan] from the list, on transparent paper and in the same scale.

[^plan]: ![plan]
  Anna's plan. The distance between any two trees is as in the list.

Now they want to lay one plan on the other, so that each tree lies on the tree with the same number.

:::write guess line
Does this always work? And may one have to turn a sheet over? Guess in one line.
:::

## What the list knows

A distance is the length of a vector. In an affine space alone one can say that a vector is twice another one, but not that two vectors in different directions have the same length. For this one needs something more. We take *an inner product*.

:::atom geo.motions.space | Euclidean spaces
An *inner product* on a real vector space $V$ assigns to any two vectors a real number $v \cdot w$, with three laws: $v \cdot w = w \cdot v$, the number $v \cdot w$ is linear in $v$, and $v \cdot v > 0$ for $v \neq 0$. The *length* of $v$ is $|v| = \sqrt{v \cdot v}$.

A *Euclidean space* is a real affine space with an inner product on its vectors. The *distance* of two points is $|PQ| = |Q - P|$. Two vectors are *perpendicular* if $v \cdot w = 0$.
:::

The meadow is a Euclidean plane. But nothing below depends on this until we say so.

Multiply out $(v - w) \cdot (v - w)$, and solve for the term in the middle:

$$2\, v \cdot w = |v|^2 + |w|^2 - |v - w|^2 .$$

On the right there are only lengths. *So whoever knows the lengths of $v$, $w$ and $v - w$ knows $v \cdot w$, too.* In a triangle of trees the list knows [the angles][^angle], although nobody measured any.

[^angle]: The angle $\varphi$ between two vectors that are not $0$ is given by $v \cdot w = |v||w| \cos\varphi$.

::drills lengths

## No detours

Before the trees we take the whole meadow. Suppose that a map $f$ sends every point to a point, and that it keeps every distance: $|f(P) f(Q)| = |PQ|$ for all $P$ and $Q$. Nothing is said about lines. Must $f$ send a line to a line?

Think of somebody who walks from $P$ to $Q$ by way of $S$. The way is $|PS| + |SQ|$ long. If $S$ lies between $P$ and $Q$, it is no detour. [Otherwise it is one][^detour]: this is what we show first.

[^detour]: And a way is never shorter than $|PQ|$. For $v, w \neq 0$ multiply out $\bigl||w|v - |v|w\bigr|^2 \ge 0$. This gives $v \cdot w \le |v||w|$, and so $|v + w| \le |v| + |w|$.

Let $d = |PQ|$. If a way by $S$ is no detour, then $|PS| = t\,d$ and $|SQ| = (1 - t)\,d$ for some $t$ with $0 \le t \le 1$. Put $v = S - P$ and $w = Q - S$. The vector $(1 - t)v - tw$ goes from the point $(1 - t)P + tQ$ to $S$. Is it $0$? We compute its length. From $|v + w| = d$ we get $v \cdot w = t(1 - t)d^2$, and

$$\begin{aligned}
|(1 - t)v - tw|^2 &= (1-t)^2|v|^2 - 2t(1-t)\, v \cdot w + t^2|w|^2 \\
&= t^2(1-t)^2 d^2\,(1 - 2 + 1) = 0 .
\end{aligned}$$

Only the vector $0$ has the length $0$. So $S = (1 - t)P + tQ$. *Two distances are enough to find a point, if it lies between.*

Now $f$ has no choice. For $0 \le t \le 1$ the point $R = (1 - t)P + tQ$ has the distances $t\,d$ and $(1 - t)\,d$ from $P$ and $Q$. Its image has the same distances from $f(P)$ and $f(Q)$, and these two have the distance $d$. So $f(R) = (1 - t)f(P) + tf(Q)$. For points outside of the segment, exchange the roles: if $Q$ lies between $P$ and $R$, then $f(Q)$ is the average of $f(P)$ and $f(R)$, and one can solve for $f(R)$. So $f$ respects all averages of two points, and [such a map is affine](/atom/geo.affine.map-averages).

:::atom geo.motions.isometry | Maps that keep distances are affine
Let $X$ and $Y$ be Euclidean spaces, and let $f : X \to Y$ be a map with $|f(P) f(Q)| = |PQ|$ for all points $P$ and $Q$ of $X$. Then $f$ is affine, and its linear part $L$ keeps the inner product: $L(v) \cdot L(w) = v \cdot w$ for all vectors $v$ and $w$ of $X$.

Such a map is called an *isometry*. It never sends two points to one. If $X = Y$ has finite dimension, it is bijective.
:::

That $L$ keeps the inner product follows from the formula for $2\, v \cdot w$, since $L$ keeps lengths. If $f(P) = f(Q)$, then $|PQ| = 0$, and so $P = Q$. And a linear map of a space of finite dimension to itself that sends no two vectors to one is bijective. So a line goes to a line, although we never asked for it.

## The length of an error

There is another proof. It does not speak of points between others at all. We want to know whether a map is linear, and so we measure *how wrong* it is.

:::write error-proof proof | The error is zero
Choose a point $O$ and put $g(v) = f(O + v) - f(O)$. The map $f$ keeps all distances. Show that $g(v) \cdot g(w) = v \cdot w$ for all $v$ and $w$. Then show that the error
$$x = g(v + w) - g(v) - g(w)$$
is $0$.
+++ hint
$|g(v)|$ and $|g(v) - g(w)|$ are distances of two points in the image.
+++ hint
To see that $x = 0$ compute $x \cdot x$. Multiply out, and replace each $g(a) \cdot g(b)$ by $a \cdot b$. What would the same sum be without $g$?
+++
The vector $g(v)$ goes from $f(O)$ to $f(O + v)$, so $|g(v)| = |v|$. The vector $g(v) - g(w)$ goes from $f(O + w)$ to $f(O + v)$, so $|g(v) - g(w)| = |v - w|$. Hence

$$\begin{aligned}
2\, g(v) \cdot g(w) &= |g(v)|^2 + |g(w)|^2 - |g(v) - g(w)|^2 \\
&= |v|^2 + |w|^2 - |v - w|^2 = 2\, v \cdot w .
\end{aligned}$$

If one multiplies out $x \cdot x$, one gets a sum of inner products of $g(v + w)$, $g(v)$ and $g(w)$. Each is equal to the inner product of $v + w$, $v$ and $w$ in the same places. So the sum is the same as for the vector $(v + w) - v - w = 0$, and $x \cdot x = 0$. By the third law $x = 0$.
:::

In the same way $g(\lambda v) - \lambda g(v)$ has the length $0$. So $g$ is linear, and $f$ is affine.

::proofs two-proofs

What did the two proofs see?

| | No detours | The length of an error |
|---|---|---|
| keeps first | the points between two others | the inner product |
| gets from it | averages, so $f$ is affine | $g$ is linear, so $f$ is affine |
| uses the inner product | for one question: when is a way no detour? | in every line |
| is good for | other lengths, too, if every other point is a detour | a few lines, without points between |

The first proof tells us where to look if we want the theorem to fail. We measure in another way.

:::pause no
A king in chess goes one square in any direction, also diagonally. So from $(0, 0)$ to $(a, b)$ it needs as many moves as the larger of $|a|$ and $|b|$. Measure in $\mathbb R^2$ like the king: $\|(a, b)\| = \max(|a|, |b|)$. The map $f(t) = (t, |t|)$ sends the line $\mathbb R$ to a road [with a corner][^king]. Does the corner cost the king anything, compared with a straight way?
+++
No. For any $s$ and $t$ we have $\bigl||s| - |t|\bigr| \le |s - t|$. So the distance of $f(s)$ and $f(t)$ for the king is $|s - t|$. The map $f$ keeps all distances, and it is not affine.

From $(-1, 1)$ to $(1, 1)$ the king can go by way of $(0, 0)$, of $(0, 1)$ or of $(0, 2)$. All of them have the distance $1$ from both ends. *Halfway* is not one point here. This is where both proofs break: the first has no unique point between, and the second has no inner product.
:::

[^king]: ![king]
  The road $t \mapsto (t, |t|)$ on the king's board. From each of the three points in the middle the king needs one move to $(-1, 1)$ and one to $(1, 1)$.

::drills keep

::live geo-moves/king

## One mirror for each tree

Now back to the seven trees. There a map is given only at seven points, and we have to find the rest. We lay Ben's plan on Anna's. First we push it so that tree $1$ is on tree $1$. Then we turn it until tree $2$ is right, and so on. But how do we know that the later trees do not spoil the earlier ones?

There is a neat way with one tool only. If two different points $A$ and $B$ are given, *fold the paper* so that $A$ falls on $B$. The crease is the set of all points that are as far from $A$ as from $B$. To see this, take the midpoint $M$ as origin, so that $A = M - \frac12 n$ and $B = M + \frac12 n$, and multiply out.

:::atom geo.motions.bisector | The mirror between two points
Let $A \neq B$ be points of a Euclidean space, $M$ their midpoint and $n = B - A$. For every point $P$

$$|PA|^2 - |PB|^2 = 2\, n \cdot (P - M) .$$

So the points with $|PA| = |PB|$ form a hyperplane $H$ through $M$, at right angles to $n$. The map

$$s(P) = P - 2\, \frac{n \cdot (P - M)}{n \cdot n}\, n$$

is an isometry. It exchanges $A$ and $B$, and it leaves alone exactly the points of $H$. It is called the *reflection* in $H$.
:::

That $s$ keeps distances is one more line. Its linear part is $v \mapsto v - 2\frac{n \cdot v}{n \cdot n}\, n$, and the square of the length of the image is $|v|^2 - 4\frac{(n \cdot v)^2}{n \cdot n} + 4\frac{(n \cdot v)^2}{n \cdot n}$.

::drills mirror

:::write whole-proof proof | One after the other
Let $P_1, \dots, P_m$ and $Q_1, \dots, Q_m$ be points of a Euclidean space $X$ with $|P_i P_j| = |Q_i Q_j|$ for all $i$ and $j$. Show that there is an isometry $X \to X$ that sends each $P_i$ to $Q_i$. Show also that at most $m$ reflections, one after the other, are enough.
+++ hint
Suppose that the first $k - 1$ points are already in place, by an isometry $g$. If $g(P_k) \neq Q_k$, which mirror do you take next?
+++ hint
Take the mirror between $g(P_k)$ and $Q_k$. Now show that each $Q_i$ with $i < k$ [is on this mirror][^mirrors].
+++
We begin with the identity, and we put one point after the other in its place. Suppose that $g$ is an isometry with $g(P_i) = Q_i$ for all $i < k$. If $g(P_k) = Q_k$, there is nothing to do. Otherwise let $s$ be the reflection that exchanges $g(P_k)$ and $Q_k$. For $i < k$ we have
$$|Q_i\, g(P_k)| = |g(P_i)\, g(P_k)| = |P_i P_k| = |Q_i Q_k| .$$
So $Q_i$ is as far from $g(P_k)$ as from $Q_k$, and it is on the mirror. Hence $s(g(P_i)) = s(Q_i) = Q_i$, and $s(g(P_k)) = Q_k$. Now $k$ points are in place, by the isometry $s \circ g$. After $m$ steps with at most one mirror each all points are.
:::

[^mirrors]: ![mirrors]
  Three mirrors lay the triangle on the left upon the one on the right. The dashed triangles are the places after one and after two mirrors. The first puts $P_1$ in place. The second mirror goes through $Q_1$, the third through $Q_1$ and $Q_2$.

*The list protects what is already done.* The mirror for a new tree goes through every tree that is in place, and it does so because the distances are right.

:::atom geo.motions.congruence | Equal distances mean congruent figures
Let $P_1, \dots, P_m$ and $Q_1, \dots, Q_m$ with $m \ge 1$ be points of a Euclidean space $X$, with $|P_i P_j| = |Q_i Q_j|$ for all $i$ and $j$. Then there is an isometry $X \to X$ with $P_i \mapsto Q_i$ for all $i$. It can be made of at most $m$ reflections.

If $X$ has the finite dimension $n$ and the $P_i$ do not all lie in one hyperplane, there is only one such isometry. And every isometry $X \to X$ is made of at most $n + 1$ reflections. The map that moves nothing counts as made of $0$ reflections.
:::

The second part comes from what we know about affine maps: an affine map is known [as soon as one knows it at a frame](/read/dev.geo.affine.determined.three-points), that is, at $n + 1$ points that do not all lie in one hyperplane. In the plane these are three points that are not on a line. For the last sentence put the points of a frame in place, with at most $n + 1$ mirrors. Then everything is in place.

:::pause
Seven trees are in place after at most seven mirrors. Why are three always enough in the plane?
+++
Suppose first that three of the trees are not on a line. Put these three in place, with at most three mirrors. The seven trees can be laid on their goals by *some* isometry. It agrees with ours at the three trees, so it is ours. All other trees are in place without any work.

If all trees are on one line, two mirrors are enough. Put two different trees in place. Each other tree is an average of these two. The isometry that lays all trees on their goals keeps averages, and so does ours.
:::

So Ben's plan can be laid on Anna's. And *may* one have to turn a sheet over? Yes. Suppose that the trees $1$, $2$ and $3$ are not on a line, and that Ben drew the mirror image of Anna's plan. The list cannot tell him that it is one. If the corners $1, 2, 3$ go round clockwise on her plan, they go the other way round on his. As long as he pushes and turns his sheet on the table, this does not change.

::drills count

::live geo-moves/own-mirrors

## A list with a hole

It rained on Ben's list. Of four trees $A, B, C, D$ he can read only the four sides $|AB|$, $|BC|$, $|CD|$, $|DA|$, and each is $5$. Now he can draw a square. He can also draw [a square that was pushed over][^pushed], with the corners $(0, 0)$, $(5, 0)$, $(8, 4)$ and $(3, 4)$. All its sides are $5$ long. But the diagonals differ. *The theorem wants all distances, and four sides are not all.* For a triangle the sides are all.

[^pushed]: ![pushed]
  Two quadrilaterals with the same four sides.

:::pause
Ben knows that the trees $1$, $2$ and $3$ are not on a line. Why are $15$ of the $21$ numbers enough for him, if he may choose which?
+++
With three numbers he draws the triangle $1, 2, 3$. For each other tree he reads its distances from these three. They fix its place. For if two different places had the same three distances, the trees $1$, $2$ and $3$ would all lie on the mirror between the two places. So they would be on one line.

This makes $3 + 4 \cdot 3 = 15$. We do not say that no smaller number is enough. The distances between the other trees could help, too.
:::

::drills holes

:::recall guess
This was your guess about the two plans. What would you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Lengths contain the inner product, and so also the angles.
- To show that two vectors are equal, compute the length of their difference.
- In a Euclidean space distances know what lies between. A map between Euclidean spaces that keeps them keeps averages. For the king this fails.
- The mirror between a point and its goal goes through all points that are equally far from both. So one can put one point after another in its place.
- A picture with a missing distance may bend.
:::

## Problems

::problem x.geo.motions.mirror-path

::problem x.geo.motions.two-mirrors

:::write crossroads proof | Three villages and a crossroads
From a crossroads $K$ three straight roads lead to three villages $A$, $B$ and $C$. Each road is $1$ mile long. A driver measures distances along the roads. So $K$ has the distance $1$ from each village, and any two villages have the distance $2$.

1. Check that no way is shorter than the distance: for any three of the four places $P, Q, R$ we have $|PR| \le |PQ| + |QR|$.
2. Show that nevertheless no Euclidean space, of whatever dimension, has four points with these six distances.
3. Let $P_0, \dots, P_k$ be points of a Euclidean space, and write $d_{ij} = |P_i P_j|$. Put $g_{ij} = \frac12\bigl(d_{0i}^2 + d_{0j}^2 - d_{ij}^2\bigr)$. Show that $\sum_{i,j \ge 1} t_i t_j\, g_{ij} \ge 0$ for all real numbers $t_1, \dots, t_k$. So a computer can sometimes see from a list alone that no trees belong to it.
4. Take $P_0 = K$, and find numbers $t_1, t_2, t_3$ with which this test fails for the crossroads.
5. Four trees have the distance $1$, each from each other. Show that they are not in a plane. Is there room for them in space?
+++ hint
In the second part, $K$ lies halfway between $A$ and $B$. And between $A$ and $C$?
+++ hint
In the third part, write $v_i = P_i - P_0$. What is $g_{ij}$?
+++ hint
In the fifth part, show that the three vectors from one tree to the others are independent.
+++
1. If two of the three places are equal, it is clear. Otherwise the three distances are $1, 1, 2$ or $2, 2, 2$, and $2 \le 1 + 1$.

2. In a Euclidean space only the midpoint of $A$ and $B$ has the distance $1$ from both, because $|AB| = 2$. So $K$ would be the midpoint of $A$ and $B$, and also the midpoint of $A$ and $C$. Then $B = C$. But their distance is $2$.

3. With $v_i = P_i - P_0$ we have $d_{0i} = |v_i|$ and $d_{ij} = |v_i - v_j|$. So $g_{ij} = v_i \cdot v_j$, and
   $$\sum_{i,j} t_i t_j\, g_{ij} = \Bigl|\sum_i t_i v_i\Bigr|^2 \ge 0 .$$

4. Here $g_{ii} = 1$, and $g_{ij} = \frac12(1 + 1 - 4) = -1$ for $i \neq j$. With $t_1 = t_2 = t_3 = 1$ the sum is $3 - 6 = -3$.

5. Take one of the trees as $P_0$. Here $g_{ii} = 1$ and $g_{ij} = \frac12$ for $i \neq j$, so
   $$\Bigl|\sum_i t_i v_i\Bigr|^2 = t_1^2 + t_2^2 + t_3^2 + t_1t_2 + t_1t_3 + t_2t_3 .$$
   This is half of $(t_1 + t_2)^2 + (t_1 + t_3)^2 + (t_2 + t_3)^2$. It is $0$ only if all three sums are $0$, and then all $t_i$ are $0$. So the three vectors are independent, and there is no room for them in a plane. In space there is: take the points $(1,0,0)$, $(0,1,0)$, $(0,0,1)$ and $(1,1,1)$, whose distances are all $\sqrt 2$, and divide all coordinates by $\sqrt 2$.

A road map is a *graph*: places, and roads that join some of them. If one can get from every place to every other, the length of the shortest way is a distance, too, and it obeys the law of part 1. But we have seen that such distances need not come from any inner product. The test of part 3 can find this out by calculation.
:::
