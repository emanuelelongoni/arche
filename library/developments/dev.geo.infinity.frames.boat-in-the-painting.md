---
id: dev.geo.infinity.frames.boat-in-the-painting
title: How much of a projective map must one know to know all of it?
status: draft
commission: the reading "how-much-must-one-know" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.infinity.frames.boat-in-the-painting/checks/
mathematics: dev.geo.infinity.frames.boat-in-the-painting/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A large painting hangs in a narrow corridor. Nobody can stand far enough away to see it from the front, and so [the photograph][^photo] was taken from the side. In the photograph the corners of the frame are at

$$A' = (0, 0), \quad B' = (40, 10), \quad C' = (40, 40), \quad D' = (0, 60),$$

in millimetres. There is a small boat at $(20, 20)$.

[^photo]: ![photo]
  The photograph, with the frame and the boat. The left edge was nearer to the camera. The two diagonals are dashed.

You want to tell a friend where to find the boat in the real painting. The frame is a rectangle. In the photograph the boat is halfway between the left and the right edge.

:::write guess line
Is it also halfway in the painting? And what would you have to measure at the wall to say where the boat is: the width of the frame, the height, both, something more, or nothing at all? Guess in one line.
:::

## Three corners say too little

If the lens does not bend lines, [the photograph is a projective map](/read/dev.geo.infinity.cross-ratio.the-car). It comes from a linear map $T$ of a space with three dimensions. Write the height first, as always. Then the corners in the photograph are the points of the vectors

$$\begin{aligned} a' &= (1, 0, 0), & b' &= (1, 40, 10), \\ d' &= (1, 0, 60), & c' &= (1, 40, 40) . \end{aligned}$$

For the corners $A, B, C, D$ of the painting we take vectors $a, b, c, d$ of the height $1$, too. The frame is a rectangle, so $c = b + d - a$.

For an [affine map](/read/dev.geo.affine.determined.three-points) three points were enough. Now suppose that we know where $A$, $B$ and $D$ go. The vector $a$ must go to a multiple of $a'$, but nobody tells us to *which* one. So

$$T(a) = \alpha\, a', \qquad T(b) = \beta\, b', \qquad T(d) = \delta\, d',$$

and every choice of three numbers different from $0$ fits. A common factor does not matter, for $T$ and $\lambda T$ are the same map of points. So two numbers are still free. Three corners say too little.

## The fourth corner ties them together

Now use $C$. We need that $T(c) = -\alpha a' + \beta b' + \delta d'$ is a multiple of $c'$. The vectors $a', b', d'$ are a basis, because $A', B', D'$ are not on one line. So there is only one way to write $c'$ with them:

$$2 c' = -a' + 2 b' + d' .$$

:::pause
What are $\alpha$, $\beta$ and $\delta$?
+++
The numbers $-\alpha, \beta, \delta$ must be a multiple of $-1, 2, 1$. So $\alpha, \beta, \delta$ are $1$, $2$ and $1$, or the same three numbers times a common factor. And this factor does not matter.

So $T(a) = a'$, $T(b) = 2b'$, $T(d) = d'$, and the map is known completely.
:::

*The first three corners give three vectors, each up to its own factor. The fourth corner leaves only one factor for all of them.* This is the whole idea.

And the boat? Take a point of the painting that is at the fraction $u$ of the way from the left edge to the right one, and at the fraction $v$ of the way up. It has the vector $a + u(b - a) + v(d - a)$. It goes to

$$(1 - u - v)\, a' + 2u\, b' + v\, d' = (1 + u,\ 80u,\ 20u + 60v) .$$

Divide by the first coordinate. In the photograph this point is at

$$\Bigl( \frac{80u}{1 + u},\ \frac{20u + 60v}{1 + u} \Bigr) .$$

:::pause
Where is the boat in the painting?
+++
From $80u = 20(1 + u)$ we get $u = \frac13$, and then $20u + 60v = 20(1 + u)$ gives $v = \frac13$. The boat lies [one third of the way][^front] from the left, and one third of the way up.
:::

[^front]: ![front]
  The painting from the front. The two diagonals cross in the middle, and in the photograph they cross to the right of halfway. The right half is farther away, and so it looks narrower.

So you can tell your friend where to look without having measured anything at the wall. If you want it in centimetres, you need the width *and* the height of the frame. The photograph gives you neither, and not even their ratio. Whatever rectangle you take for the painting, there is a projective map that sends its corners to $A', B', C', D'$. Is there also a place for a camera? This is the last problem below.

::drills weights

::live geo-infinity/own-frame

## How many points in general?

Nothing here was special about rectangles, or about planes.

:::atom grp.linear.projective-frames | Points that fix a projective map
Let $W$ and $W'$ be vector spaces over a field, both of the dimension $n + 1$ with $n \ge 1$, so that their projective spaces have the dimension $n$. A *frame* of $\mathbb P(W)$ is a list of $n + 2$ points such that any $n + 1$ of them are given by linearly independent vectors.

For every frame of $\mathbb P(W)$ and every frame of $\mathbb P(W')$ there is exactly one projective map that sends the first to the second, in the given order.
:::

On a line a frame consists of three different points. This is why [a cross ratio](/read/dev.geo.infinity.cross-ratio.the-car) needs three points before it can speak about a fourth. In a plane a frame consists of four points of which no three are on one line.

:::pause no
Is there an affine map of the real plane that sends the corners $(0,0), (1,0), (0,1), (1,1)$ of a square to $(0,0), (1,0), (0,1), (2,2)$, in this order?
+++
No. In the square $(1, 1) = (1, 0) + (0, 1) - (0, 0)$, and an affine map keeps this equation. So the first three images force the fourth corner to go to $(1, 1)$. To expect more freedom is [a common mistake](/atom/geo.infinity.false-four-points). But there is exactly one *projective* map that does it, namely

$$(x, y) \mapsto \Bigl( \frac{2x}{3 - x - y},\ \frac{2y}{3 - x - y} \Bigr) .$$
:::

:::write whole-proof proof | Why a frame is enough
Prove the statement on frames above for every $n \ge 1$. Do not forget to show that there is only one map.
+++ hint
Take vectors $w_0, \dots, w_n$ for the first $n + 1$ points, and a vector $w$ for the last one. Write $w$ in this basis. Can one of the coefficients be $0$?
+++ hint
Replace $w_0, \dots, w_n$ by multiples, so that $w = w_0 + \dots + w_n$. How much freedom is left now?
+++
*Good vectors.* The vectors $w_0, \dots, w_n$ are a basis of $W$. Write $w = \alpha_0 w_0 + \dots + \alpha_n w_n$. If $\alpha_i = 0$, then $w$ and the $w_j$ with $j \neq i$ are $n + 1$ dependent vectors, and this is not allowed in a frame. So no $\alpha_i$ is $0$. Replace each $w_i$ by $\alpha_i w_i$. Now $w = w_0 + \dots + w_n$.

*There is a map.* Do the same in $W'$, with the vectors $w'_i$ and $w' = w'_0 + \dots + w'_n$. The linear map $T$ with $T(w_i) = w'_i$ for all $i$ is a bijection, and it sends $w$ to $w'$.

*There is only one.* Let $S$ be a linear bijection that also sends the first frame to the second. Then $S(w_i) = \lambda_i w'_i$ and $S(w) = \mu w'$ with numbers different from $0$. But $S(w) = \lambda_0 w'_0 + \dots + \lambda_n w'_n$. Compare the coefficients: $\lambda_i = \mu$ for all $i$. So $S = \mu T$, and this is the same map of points.
:::

## An old friend

Between two points of a plane there is [exactly one shift](/read/dev.grp.actions.torsor.points-without-origin). The same sentence has now come back twice, each time with more freedom and with longer lists.

| Which maps? | Which lists? | Points on a line | Points in a plane | Points in dimension $n$ |
|---|---|---|---|---|
| shifts | one point | $1$ | $1$ | $1$ |
| bijective affine maps | points that lie in no smaller flat | $2$ | $3$ | $n + 1$ |
| projective maps | frames | $3$ | $4$ | $n + 2$ |

In each line of the table, for any two lists there is *exactly one* map that sends the first to the second. The lists are a torsor under the group of maps. If you choose one list as the first, each map has a name: the list to which it sends this one.

:::pause
This also counts maps. [Thirteen card players](/read/dev.geo.infinity.height.two-rails) and their thirteen tables were the projective plane over the field with $3$ elements, with four people at each table. How many projective maps does this plane have?
+++
As many as there are frames. The first point can be chosen in $13$ ways and the second in $12$. The third must not be on the line of the first two, so $13 - 4 = 9$ points are left. The fourth must not be on any of the three lines through two of them. These three lines have $3 + 3 \cdot 2 = 9$ points together, so $4$ are left. There are

$$13 \cdot 12 \cdot 9 \cdot 4 = 5616$$

projective maps.
:::

::drills count

## What if nobody says that it is a projective map?

Until now we trusted the camera. Every point, its picture and the lens lie on one line, and so the map is projective. Now take a machine about which we know much less. It sends every point of the plane, and every point at infinity, to some place, no two points to the same place, and it leaves no place empty. And it sends every line to a line. Nothing else is promised.

We have met [such a machine](/read/dev.geo.affine.lines.where-did-it-go) in the affine plane. There it had to be an affine map, if the numbers are the real numbers. We can use this now.

:::pause
Points at infinity may go to ordinary points. How can one make an affine plane out of this?
+++
Nobody can see from the lines alone [which line is at infinity](/read/dev.geo.infinity.height.two-rails). So take any line $\ell$, and call it the line at infinity. Its image $\ell'$ is a line, too. Call this the line at infinity of the second plane. What is left are two affine planes and a bijection between them that sends lines to lines.
:::

Over the real numbers this map is affine. It extends to a projective map. And the machine must agree with it on $\ell$, too: each point of $\ell$ is the common point of $\ell$ and another line, and we know where the other line goes. The same proof works in every dimension from $2$ on.

:::atom geo.infinity.lines | Straight lines are enough
Let $W$ and $W'$ be vector spaces over the same field $K$, with $\dim W \ge 3$. Let $f \colon \mathbb P(W) \to \mathbb P(W')$ be a bijection such that the image of every line is a line. If $K$ has no automorphism except the identity, then $f$ is a projective map. This is so for $K = \mathbb R$.
:::

If the field has other automorphisms, as the complex numbers do, then $f$ is still a projective map after a suitable automorphism has been applied to all coordinates. [The full theorem](/atom/geo.infinity.lines) says this for all fields.

So we need not know how a lens works. If it is a bijection of the whole plane with its points at infinity, and if it keeps straight lines straight, then four points and their images tell everything about it, as long as no three of the four are on one line.

:::pause no
The condition $\dim W \ge 3$ means that there is at least a plane. Is the statement also true for the bijections of a projective *line* over the real numbers?
+++
No. There is only one line, and every bijection sends it to itself. So the condition says nothing. Exchange two points and leave all others in their places. This is a bijection with more than three fixed points, and it is not the identity. A projective map of a projective line with three different fixed points is the identity.
:::

::drills lines

:::recall guess
This was your guess about the boat. What would you measure now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point gives a vector only up to a factor. One more point ties all the factors together.
- To see how many maps there are, find lists such that exactly one map sends any one of them to any other. Then count the lists.
- To use a theorem about affine planes in a projective one, choose a line and call it infinity.
- When a theorem has a condition on the dimension, look at the case that it leaves out.
:::

## Problems

In the first problem $P^2(\mathbb F_4)$ is the projective plane of the space $\mathbb F_4^3$, and $PGL_3(\mathbb F_4)$ is the group of its projective maps. The point of a vector $v$ is written $\langle v \rangle$. The standard frame consists of the points of $e_1, e_2, e_3$ and $e_1 + e_2 + e_3$, and a Fano plane is a projective plane with seven points.

::problem x.grp.linear.projective-space.15

:::write camera proof | Is there a place for the camera?
A painting in a plane $E$ and a photograph in a plane $E'$ are given. We know a projective map $f$ from $E$ to $E'$, both with their points at infinity and with real coordinates measured in centimetres. The map $f$ is not affine. Can one put the two planes into space, without stretching them, so that $f$ is the central projection from one point?

1. Let $\ell$ be the line of $E$ that $f$ sends to infinity, and $\ell'$ the line of $E'$ to which $f$ sends the points at infinity. Take coordinates at right angles $(s, t)$ in $E$ such that $\ell$ is the line $t = 0$, and $(s', t')$ in $E'$ such that $\ell'$ is the line $t' = 0$. Show that one can choose the two zero points and the directions of the axes so that
   $$s' = \frac{p\,s}{t}, \qquad t' = \frac{q}{t}$$
   with numbers $p, q > 0$.

2. Put the lens at the zero of $\mathbb R^3$. Let $e$ be a vector of length $1$, and let $m$ and $m'$ be vectors of length $1$ at right angles to $e$, neither of them a multiple of the other. Put the point $(s, t)$ of $E$ to $s\,e + t\,m + \frac qp\, m'$. Where can $E'$ be?

3. How many places are there for the camera, if one knows nothing but $f$?
+++ hint
In the first part, begin with fractions with the common denominator $t$. Which points go to the line $t' = 0$?
+++ hint
In the second part, multiply the vector of $(s, t)$ by $\frac pt$.
+++
1. The formulas are fractions with one common denominator, which is $0$ exactly on $\ell$. So we can take $t$ for it. A point at infinity has the height $0$, so the constant terms do not matter for its image. It must go to $t' = 0$, so the numerator of $t'$ is only a constant $q$. The numerator of $s'$ is $p\,s + k\,t + l$. The number $k$ is only added to $s'$, and it goes away if we move the zero point on $\ell'$. The map is invertible, so $p$ and $q$ are not $0$. Move the zero point on $\ell$ to $s = -\frac lp$, and $l$ goes away, too. If $p$ or $q$ is negative, turn round the axis of $s'$ or of $t'$.

2. [Multiply by $\frac pt$][^lens]:
   $$\begin{aligned} \frac pt \Bigl( s\,e + t\,m + \frac qp\, m' \Bigr) &= \frac{ps}{t}\, e + \frac qt\, m' + p\, m \\ &= s'\, e + t'\, m' + p\, m . \end{aligned}$$
   So put the point $(s', t')$ of $E'$ to $s'\,e + t'\,m' + p\,m$. The vectors $e, m$ and also $e, m'$ have length $1$ and are at right angles, so nothing is stretched. Neither plane contains zero, because $m$ and $m'$ are not multiples of each other. The point and its image lie on one line through zero. This is a central projection. There is one other place, namely $-(s'\,e + t'\,m' + p\,m)$. Choose the direction of the $t$ axis so that the painting lies where $t > 0$. Then in this other place the film is behind the lens, as in a real camera. Any other factor would stretch the plane.

3. Infinitely many. The angle between the painting and the photograph was free. For each angle strictly between $0$ and $180$ degrees there is a place for the lens, and all of them give the same picture. So the photograph alone does not show where the camera stood. And every rectangle has a map $f$ to our four corners $A', B', C', D'$. It is not affine, for they are not the corners of a parallelogram. So the photograph does not show the shape of the frame. Somebody who also knows how the lens stands in front of the film may know more.
:::

[^lens]: ![lens]
  Seen in the direction of $e$: the lens, the planes $E$ and $E'$, a dark point of $E$ and its green image. The thin lines from the lens and the two planes make a parallelogram. Its side along $E$ has the length $p$, its side along $E'$ the length $\frac qp$, and its angle is free.
