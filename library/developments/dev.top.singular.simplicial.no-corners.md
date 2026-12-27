---
id: dev.top.singular.simplicial.no-corners
title: Do the holes belong to the space or to its triangles?
status: draft
commission: the reading "why-count-ignores-triangles" of the inquiry "homology" in docs/proposals/levels, lane c6 of issue 1645
checks: dev.top.singular.simplicial.no-corners/checks/
mathematics: dev.top.singular.simplicial.no-corners/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A real tyre has no corners. You draw a net of triangles on it, with seven corners. Somebody else draws a net with a thousand corners, and all the lines are crooked. Both of you count the holes, by round trips that are not the border of anything in the net. Why should the results agree?

Lay the two nets on top of each other, and cut along all the lines. The common net is finer than yours and finer than the other one. A finer net [catches the same holes][^finer]. So both results are the same as for the common net.

[^finer]: If one cuts each triangle from its centre, the homology does not change. [Does a finer net catch more holes?](/read/dev.top.cohomology.subdivision.finer-net) For the common net one would need a more general statement.

:::write guess line
Do you believe this proof? What could go wrong with the common net?
:::

## Two lines that meet too often

Nobody has said that the lines are straight. [Two of them may meet infinitely often][^sin], as the graph of $x \sin \frac 1x$ meets the axis near $0$. Then they cut the surface into infinitely many pieces, and that is not a net.

[^sin]: ![sin]
  A road of one net and a road of the other. Between them there are infinitely many pieces.

One may try to move the lines a little. On surfaces this can be repaired. For a long time one hoped that any two nets on one space have a common refinement, perhaps after some moving. In 1961 John Milnor found [two nets of higher dimension][^milnor] on the same space for which it is impossible.

[^milnor]: *Two complexes which are homeomorphic but combinatorially distinct*, Annals of Mathematics 74 (1961). No matter how one cuts the two complexes into smaller simplices, the results do not have the same plan.

So let us not repair the nets. *The question was which net to take. The answer will be: none.*

## Allow everything

Let $X$ be a topological space. A net on $X$ would be a choice of triangles. We do not choose. We take *all* triangles, of any shape. They may be crooked, they may cross themselves, and they may even be squeezed to a line or to a point.

To say this exactly, take one standard triangle, and more generally the standard simplex
$$\Delta^n = \lbrace (t_0, \dots, t_n) : t_i \ge 0, \ \textstyle\sum t_i = 1 \rbrace.$$
A triangle in $X$ is not a set but a map: a parcel of rubber with numbered corners, [laid into $X$][^sing].

[^sing]: ![sing]
  A continuous map of the standard triangle to a space. Its three sides are singular edges.

:::atom top.singular.homology | Singular homology
A *singular simplex* of dimension $n$ in $X$ is a continuous map $\sigma : \Delta^n \to X$. The chains $C_n(X)$ are the finite sums of singular simplices with whole numbers in front. The border of $\sigma$ is
$$\partial \sigma = \sum_{i = 0}^n (-1)^i \, \sigma_i,$$
where $\sigma_i$ is $\sigma$ on the face opposite to the corner $i$, with the other corners in their order. Again $\partial \partial = 0$, and the quotient of cycles by borders is the *singular homology* $H_n(X)$.
:::

The signs are the [old ones][^old], and so is the proof that $\partial \partial = 0$.

[^old]: Leave out two corners in two orders. The signs are opposite. [Why has a boundary no boundary?](/read/dev.top.simplicial.boundary.no-rim)

What have we won? No net was chosen. If $f : X \to Y$ is continuous, then $f \sigma$ is a singular simplex in $Y$, and this is compatible with $\partial$. So $f$ gives homomorphisms $f_* : H_n(X) \to H_n(Y)$. They respect composition, and the identity gives the identity.

:::pause
Let $f : X \to Y$ be a homeomorphism. Show that $f_*$ is an isomorphism.
+++
Let $g$ be the inverse map, which is continuous too. Then $g_* f_* = (g f)_* = \mathrm{id}_* = \mathrm{id}$, and in the same way $f_* g_* = \mathrm{id}$.
:::

*So these groups belong to the space.* There was nothing to prove. But the price seems to be terrible. On a tyre there are uncountably many triangles. How can one ever compute the group?

## One point

Begin with the smallest space. If $X$ is a point, there is exactly one singular simplex $c_n$ in each dimension. For large $n$ it is a strange thing, a simplex of dimension $n$ squeezed into a point. Do we get holes in all dimensions?

:::pause
Calculate $\partial c_n$, and then $H_n$ of a point for all $n$.
+++
All $n + 1$ faces are $c_{n - 1}$, with alternating signs. So for $n \ge 1$ the sum is $0$ if $n$ is odd, and $c_{n-1}$ if $n$ is even.

Let $n \ge 1$. If $n$ is odd, all chains of dimension $n$ are cycles, and $c_n = \partial c_{n + 1}$ is a border. If $n$ is even, $\partial (k c_n) = k c_{n-1}$ is $0$ only for $k = 0$. So $H_n = 0$ in both cases. And $H_0 \cong \mathbb{Z}$, since $\partial c_1 = 0$.
:::

The degenerate simplices cancel each other. A point has no holes, as it should be.

The next step is to use this for other spaces, by *shrinking* them.

## Move a triangle and look at its way

A *homotopy* from $f$ to $g$, both continuous maps from $X$ to $Y$, is a continuous map
$$\begin{gathered} F : X \times [0, 1] \to Y, \\ F(x, 0) = f(x), \quad F(x, 1) = g(x). \end{gathered}$$
It is a film that begins with $f$ and ends with $g$. We claim that $f$ and $g$ do the same to the classes of cycles.

Let us see it for an edge $\sigma$, so for a road in $X$. In the course of the film it moves from $f \sigma$ to $g \sigma$, and it sweeps over a [square][^square]. Let $v_0, v_1$ be the lower corners of the square, for the time $0$, and $w_0, w_1$ the upper ones. Cut the square into two triangles.

[^square]: ![square]
  The square of an edge during the film. Its diagonal is cancelled.

:::pause
Calculate the border of $p = [v_0, w_0, w_1] - [v_0, v_1, w_1]$.
+++
The first triangle has the border $[w_0, w_1] - [v_0, w_1] + [v_0, w_0]$. The second has the border $[v_1, w_1] - [v_0, w_1] + [v_0, v_1]$. In the difference the diagonal $[v_0, w_1]$ cancels:
$$\begin{aligned} \partial p = {} & [w_0, w_1] - [v_0, v_1] \\ & - \bigl( [v_1, w_1] - [v_0, w_0] \bigr). \end{aligned}$$
This is top minus bottom minus the two sides.
:::

Now add this up over a round trip. The sides of the squares are the ways of the corners. At each corner one road arrives and another leaves, so the sides cancel. *What remains is top minus bottom.* So the round trip at the end of the film minus the one at the beginning is a border. It is the border of the surface that the trip has swept over.

In higher dimensions a triangle sweeps over a [prism][^prism], and in general a simplex with the corners $v_0, \dots, v_n$ sweeps over a body with the lower corners $v_i$ and the upper corners $w_i$. Cut it into the $n + 1$ simplices
$$[v_0, \dots, v_i, w_i, \dots, w_n],$$
the one with the number $i$ with the sign $(-1)^i$. In each of them one goes along below, climbs up at the corner $i$, and goes on above.

[^prism]: ![prism]
  The prism over a triangle is cut into three tetrahedra. One climbs at the corner 0, at the corner 1 or at the corner 2.

:::pause
In the border of this sum, look at the faces in which $v_i$ or $w_i$ is left out of the simplex number $i$. Which of them cancel, and which two remain?
+++
In the simplex number $i$ the corner $v_i$ has the place $i$. Leaving it out gives $[v_0, \dots, v_{i-1}, w_i, \dots, w_n]$ with the sign $(-1)^i (-1)^i = 1$. The corner $w_i$ has the place $i + 1$. Leaving it out gives $[v_0, \dots, v_i, w_{i + 1}, \dots, w_n]$ with the sign $-1$.

This second face is also the first face for $i + 1$, where it has the sign $1$. So they cancel. The first face for $i = 0$ remains, $[w_0, \dots, w_n]$, and the second for $i = n$, with a minus sign, $[v_0, \dots, v_n]$. Again top minus bottom.
:::

The other faces lie in the walls of the prism, and there they form [the prisms over the faces][^walls] of the simplex. So if $P \sigma$ is the chain in $Y$ that $\sigma$ sweeps over during the film, we have
$$\partial P + P \partial = g_\# - f_\#,$$
where $f_\#$ sends $\sigma$ to $f \sigma$. For a cycle $z$ the walls cancel, and $g_\# z - f_\# z = \partial P z$.

[^walls]: Leaving out another corner, $v_j$ with $j < i$ or $w_j$ with $j > i$, gives a part of the prism over the face without the corner $j$. Its sign is opposite to the one in $(-1)^j$ times this prism.

:::atom top.singular.homotopy | A deformation changes no class
If there is a homotopy from $f$ to $g$, then $f_* = g_*$ on $H_n$ for all $n$.
:::

This is the tool that we needed. Two spaces are [*homotopy equivalent*](/atom/top.homotopy.equivalence) if there are continuous maps $f : X \to Y$ and $g : Y \to X$ such that $g f$ and $f g$ can be deformed to the identity. Then $g_* f_* = \mathrm{id}$ and $f_* g_* = \mathrm{id}$, so *homotopy equivalent spaces have isomorphic homology*. A ball can be deformed into its centre. So a ball has the homology of a point.

::drills prism

## Back to the triangles

Now let $X$ be a space made of finitely many simplices, with the plan $K$. Each simplex of $K$, with its corners in a fixed order, is also a singular simplex of $X$. So the small complex sits in the huge one.

:::atom top.singular.simplicial | The huge complex gives the same groups
Let $K$ be a finite simplicial complex and $X$ the space made of its simplices. Then the inclusion of the chains of $K$ into the singular chains of $X$ gives isomorphisms
$$H_n(K) \cong H_n(X) \quad \text{for all } n.$$
So if the spaces of two finite simplicial complexes are homeomorphic, or only homotopy equivalent, then the complexes have isomorphic homology.
:::

This we do not prove here. The proof builds $K$ by adding one simplex after the other. In each step it compares two [long exact sequences][^mv]. One thing is new. A singular triangle may be large and lie in no single one of the parts into which one has divided the space. But one can cut it from its centre, again and again, until all pieces are small. This changes no class. *So the cutting, which did not help us with the nets, helps us here.*

[^mv]: For the simplicial case, see [Can one count the holes of a whole from two halves?](/read/dev.top.simplicial.mayer-vietoris.two-tubes)

So you and the other person get the same result, although your nets may have no common refinement. Both of you have calculated the same group, and it belongs to the tyre.

:::recall guess
The lines may meet infinitely often, and then there is no common net. The two nets need not be compared with each other. Each is compared with the collection of all triangles.
:::

## The harvest

Is the space of dimension three really different from the plane? They have equally many points, and there are continuous maps from the plane [onto the space][^peano]. So why should there be no homeomorphism?

[^peano]: There is a continuous map [from a segment onto a square](/atom/top.compact.peano-curve), and there is one onto a cube too. But it takes some points more than once.

Take a point out, and look at [what is left][^sphere]. In $\mathbb{R}^n$ without the origin one can move every point along its ray to the sphere $S^{n-1}$ of radius $1$:
$$F(x, s) = (1 - s) \, x + s \, \frac{x}{\lvert x \rvert}.$$
So $\mathbb{R}^n$ without a point is homotopy equivalent to the sphere $S^{n-1}$. And this sphere is homeomorphic to the shell of a simplex of dimension $n$: put the simplex around the centre, and press its shell outwards.

[^sphere]: ![sphere]
  The plane without a point can be moved to a circle.

:::pause
You know the homology of the shell of a simplex of dimension $n$. For $n \ge 2$ it is $\mathbb{Z}$ in the dimensions $0$ and $n - 1$ and $0$ otherwise. Show that $\mathbb{R}^m$ and $\mathbb{R}^n$ are not homeomorphic for $2 \le m < n$.
+++
Let $f : \mathbb{R}^m \to \mathbb{R}^n$ be a homeomorphism. Then it is also one between $\mathbb{R}^m$ without $0$ and $\mathbb{R}^n$ without $f(0)$. So $S^{m-1}$ and $S^{n-1}$ have isomorphic homology. But $H_{n-1}(S^{n-1}) \cong \mathbb{Z}$, and $H_{n-1}(S^{m-1}) = 0$, since $n - 1$ is neither $0$ nor $m - 1$.
:::

For the small cases look separately. $\mathbb{R}^0$ is a point, and the others are not. $\mathbb{R}^1$ without a point has two pieces, and $\mathbb{R}^n$ without a point has one piece if $n \ge 2$. *So the number $n$ belongs to the space* $\mathbb{R}^n$. *Nobody can change it by bending.*

The calculation used a triangulated sphere. But what it says is about all homeomorphisms, however wild.

::drills harvest

::live top-singular/own-loop

## What it does not see

Take a tyre, and next to it [a sphere with two circles][^bouquet], all three attached at one point. The sphere gives $H_2 \cong \mathbb{Z}$ and the two circles give $H_1 \cong \mathbb{Z}^2$. So all homology groups are the same as for the tyre.

[^bouquet]: ![bouquet]
  A tyre, and a sphere with two circles attached at a point.

But the spaces are not homeomorphic. If one takes the common point out of the second one, it falls into several pieces. The tyre does not. They are not even homotopy equivalent. On the tyre the two ways around belong together: they cross, and between them they span the whole surface. The two circles do not know of each other. To see this in algebra, one needs a way to multiply classes.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a definition depends on a choice, one can compare the choices, or one can allow all of them at once.
- What is made of maps into a space without any choice is the same for homeomorphic spaces.
- If something moves, look at the surface that it sweeps over. Its border is the end minus the beginning minus the way of the border.
- To compute, deform the space until it is small, and then choose a good net.
- To show that two spaces are different, take a point out, and compare what is left.
:::

:::write whole-proof proof | The film of an edge, and the number of dimensions
1. Let $F$ be a homotopy from $f$ to $g$, and let $z$ be a cycle of singular edges in $X$. Show that $g_\# z - f_\# z$ is a border in $Y$.
2. Deduce that homotopy equivalent spaces have isomorphic groups $H_1$.
+++ hint
Cut the square $\Delta^1 \times [0, 1]$ into two triangles.
+++
*The first part.* Let the square $\Delta^1 \times [0, 1]$ have the lower corners $v_0, v_1$ and the upper corners $w_0, w_1$, and let $p = [v_0, w_0, w_1] - [v_0, v_1, w_1]$. Then $\partial p = [w_0, w_1] - [v_0, v_1] - [v_1, w_1] + [v_0, w_0]$. For a singular edge $\sigma$ let $P \sigma$ be the image of $p$ under the map $(t, s) \mapsto F(\sigma(t), s)$. For a point $x$ let $Px$ be the path $s \mapsto F(x, s)$. If $\sigma$ goes from $x$ to $y$, we get
$$\partial P \sigma = g \sigma - f \sigma - (Py - Px).$$
Extend $P$ to sums. Then $\partial P z = g_\# z - f_\# z - P(\partial z)$, and $\partial z = 0$.

*The second part.* Let $f : X \to Y$ and $g : Y \to X$ be continuous, with homotopies from $g f$ and from $f g$ to the identity. By the first part $(g f)_*$ and the identity agree on $H_1(X)$, so $g_* f_* = \mathrm{id}$. In the same way $f_* g_* = \mathrm{id}$ on $H_1(Y)$. So $f_*$ is an isomorphism.
:::

## Problems

:::write two-bodies proof | Two bodies that must not collide
Two points $x$ and $y$ move in $\mathbb{R}^n$, $n \ge 2$, and they must never be at the same place. So the possible positions are the pairs $(x, y)$ with $x \ne y$. Call this space $M$.

1. Show that $M$ is homotopy equivalent to the sphere $S^{n-1}$.
2. What is $H_1(M)$ for $n = 2$ and for $n = 3$?
3. In the plane, let the two points turn around each other once. Is this closed path in $M$ a border?
+++ hint
Look at the direction from $x$ to $y$.
+++
*The first question.* Let $f : M \to S^{n-1}$ be $f(x, y) = (y - x) / \lvert y - x \rvert$, and let $g : S^{n-1} \to M$ be $g(u) = (0, u)$. Then $f g = \mathrm{id}$. For $g f$ use
$$\begin{aligned} F(x, y, s) &= (x', y'), \\ x' &= (1 - s) x, \\ y' &= (1 - s) y + s \tfrac{y - x}{\lvert y - x \rvert}. \end{aligned}$$
The second point minus the first is $\bigl( 1 - s + \frac{s}{\lvert y - x \rvert} \bigr) (y - x)$, and the factor is positive. So the two points are always different. For $s = 0$ we have the identity, and for $s = 1$ we have $g f$.

*The second question.* For $n = 2$ it is $H_1(S^1) \cong \mathbb{Z}$. For $n = 3$ it is $H_1(S^2) = 0$.

*The third question.* No. The map $f$ sends this path to a path that goes once around the circle. Divide it into three arcs. Up to borders it is then the round trip along the shell of a triangle, and its class generates $H_1(S^1) \cong \mathbb{Z}$. So it is not a border, and neither is the path in $M$.
:::

:::write matrices proof | The invertible matrices of size two
Let $G$ be the space of the real $2 \times 2$ matrices with a determinant other than $0$, as an open subset of $\mathbb{R}^4$. Let $O$ be the subset of the matrices whose columns $u, v$ have the length $1$ and are perpendicular to each other.

1. Show that $O$ consists of two circles.
2. Show that $G$ can be deformed to $O$, by a homotopy from the identity of $G$ to a map with values in $O$, during which each matrix of $O$ stays where it is.
3. Compute all homology groups of $G$.
+++ hint
Make the columns perpendicular and give them the length $1$. Do it slowly.
+++
1. For $u$ one may choose any point of the unit circle. Then $v$ is one of the two unit vectors perpendicular to $u$, the one a quarter turn to the left of $u$ or the one to the right. So $O$ consists of two copies of the circle, one with determinant $1$ and one with determinant $-1$.
2. Let the columns be $a, b$. Go in two steps. First, replace $b$ by $b - s \frac{a \cdot b}{a \cdot a} a$ for $0 \le s \le 1$. The determinant does not change, and at the end the columns are perpendicular. Second, let the columns $a, b$ be perpendicular, and replace them by $(1 - s) a + s \frac{a}{\lvert a \rvert}$ and $(1 - s) b + s \frac{b}{\lvert b \rvert}$. They are multiplied by positive factors, so the determinant stays different from $0$. At the end the matrix lies in $O$. If the matrix is in $O$ at the beginning, nothing changes in both steps.
3. So the inclusion of $O$ into $G$ is a homotopy equivalence. Hence $H_0(G) \cong \mathbb{Z}^2$, $H_1(G) \cong \mathbb{Z}^2$, and all other groups are $0$.
:::
