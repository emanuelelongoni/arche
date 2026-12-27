---
id: dev.geo.quotient-surfaces.net.three-arms
title: Where do the three arms come from?
status: draft
commission: Brief 3 of the atlas page "The same short list", the reading "why-three-arms" of the inquiry "solid-net" in docs/proposals/levels
checks: dev.geo.quotient-surfaces.net.three-arms/checks/
mathematics: dev.geo.quotient-surfaces.net.three-arms/mathematics.yaml
purpose: >-
  A solid comes back to itself two, three and four times (or two, three and five times, and so on) in a full turn about its axes, and the net that John McKay found from
  its matrices has three arms with just these numbers of knots. The reason is a surface: glue together the points of the complex plane that the matrices exchange, and repair
  the one bad point that arises.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.actions.orbit-counting, capability: read}
  - {atom: grp.cosets.conjugate-subgroup, capability: read}
---

Hold a cube by the middles of two opposite faces and turn it once around. It comes back to itself [four times][^axes]. Held by two opposite corners it comes back three times, and held by the middles of two opposite edges, twice. So the numbers of the cube are $2$, $3$ and $4$.

[^axes]: ![three-axes]
  A cube has three kinds of axes.

Now look at [a net of seven knots][^net]. Three arms meet in one knot, and if that knot is counted with every arm, they have $2$, $3$ and $4$ knots. John McKay met this net around 1980. He wrote the rotations of the cube as matrices, listed the smallest linear actions of these matrices, and joined two of them by a thread by a rule that knows nothing of axes, corners or edges. For the tetrahedron the arms are $2, 3, 3$, for the icosahedron $2, 3, 5$, and these are again the numbers of the solids.

[^net]: ![net]
  Three arms, and one knot that belongs to all of them.

Each case can be checked. But why should the arms of the net know how often the solid comes back?

:::write guess line
Where could one find a place at which the axes of a cube become *chains*? Guess what the links of such a chain might be.
:::

The net can be seen. It lies hidden in a single point of a surface, and one has only to look at this point closely enough.

## Two opposite points become one

Take a sheet of paper with a point $0$, and let every point $v$ be glued to the opposite point $-v$. Half of the sheet is enough, if one glues [the two halves of its edge][^cone] together. The result is a cone. Away from the tip it is as smooth as the paper was, but at the tip something is wrong: a walk once around it was only half a turn in the plane.

[^cone]: ![cone]
  A half plane, rolled up so that $v$ meets $-v$.

The same can be said with coordinates. The points $v = (x, y)$ and $-v$ have the same values of $x^2$, $y^2$ and $xy$, and these three values determine the pair. If we call them $A$, $B$ and $C$, then

$$AB = C^2 .$$

We now let $x$ and $y$ be complex numbers. Then every solution $(A, B, C)$ of this equation comes from exactly one pair $\pm v$. So the plane $\mathbb C^2$, glued in this way, is the surface $AB = C^2$. Its real points form the double cone, and it is smooth everywhere except at $0$.

How can the tip be repaired? On the way into $0$ all three functions tend to $0$, and so they forget where we came from. But the quotient $\frac yx = \frac CA$ remembers it. It names the *direction* of $v$, that is, the line $\ell$ through $0$ on which $v$ lies, and $-v$ has the same direction. So let us keep with each pair $\pm v$ its direction $\ell$ as well. For $v \ne 0$ this adds nothing, since $v$ determines $\ell$. For $v = 0$ every direction is allowed. In this way the tip is replaced by [all directions at once][^tube].

[^tube]: ![tube]
  The real points of the repaired surface form a tube. In place of the tip stands the circle of the real directions.

Is the new surface smooth there? Near the direction $y = 0$ put

$$w = x^2, \qquad t = \frac yx .$$

These two numbers determine the pair $\pm v$ and its direction, and they can be any two complex numbers. So here the surface is a piece of $\mathbb C^2$, without any bend. Near the direction $x = 0$ the numbers $y^2 = wt^2$ and $\frac1t$ do the same. The tip is gone.

The directions $\frac yx$ are the complex numbers together with $\infty$, and these form a sphere. Since *one* complex number tells where one is on it, we call it a [line][^line]. So one line, given by $w = 0$, has taken the place of the tip.

[^line]: *Line and sphere.* The set of all directions in $\mathbb C^2$ is the projective line $\mathbb P^1$. Of a surface with two complex coordinates one can draw only the real points. There a line looks like a curve.

::drills on-the-orbits

## Turns about one axis

Next let the glued points be more than two. Take $n \ge 2$ and $\eta = e^{2\pi i/n}$, and glue $(s, t)$ to $(\eta s, \eta^{-1}t)$, and so also to $(\eta^2s, \eta^{-2}t)$ and so on. For $n = 2$ this is the cone. In general the values

$$A = s^n, \qquad B = t^n, \qquad C = st$$

determine the glued points, and $AB = C^n$. Again $0$ is the only bad point.

To repair it we would like to keep the direction $\frac ts$. But for $n \ge 3$ this is not possible, for glued points have different directions: $\frac ts$ is multiplied by $\eta^{-2}$. Which quotients can be kept? The generator multiplies $s^k$ by $\eta^k$, and it multiplies $t^{n-k}$ by $\eta^{-(n-k)} = \eta^k$ as well. So each of the quotients

$$\lambda_k = \frac{s^k}{t^{\,n-k}} \qquad (1 \le k \le n-1)$$

has the same value at all glued points. And each of them is undecided at $0$: walk into $0$ along [the curve $s^k = ct^{\,n-k}$][^ways], and $\lambda_k$ is $c$ all the way. So we need a whole line of values for every $k$, that is, $n - 1$ lines.

[^ways]: ![ways]
  For $n = 3$ there are two kinds of ways into the corner. On each curve one quotient keeps its value $c$.

How do these lines lie to one another? Suppose that on the way into $0$ the quotient $\lambda_k$ tends to a number other than $0$. The next quotient is

$$\lambda_{k+1} = \lambda_k\cdot st ,$$

so it tends to $0$, and so do all the later ones. In the same way $\lambda_{k-1} = \frac{\lambda_k}{st}$ and all the earlier ones tend to $\infty$. So as long as one quotient moves, all the others stand still. The line of $\lambda_k$ ends, so to speak, at $\lambda_k = 0$. There $\lambda_{k-1}$ is still $\infty$, and from this point on it is the one that moves. So the lines form [a chain][^chain].

[^chain]: ![chain]
  The case $n = 4$. The two dashed curves come from the axes $s = 0$ and $t = 0$.

Near the crossing of two lines, $\lambda_k$ and $\frac1{\lambda_{k-1}}$ are two good coordinates. They can be any two complex numbers, and their product is $st$. (For $k = 1$ take $t^n$ in place of $\frac1{\lambda_0}$, and for $k = n$ take $s^n$ in place of $\lambda_n$.) So here too the surface is smooth.

:::atom geo.quotient-surfaces.chain | A corner becomes a chain
Let $n \ge 2$ and $\eta = e^{2\pi i/n}$, and glue together the points of $\mathbb C^2$ that the powers of $(s, t) \mapsto (\eta s, \eta^{-1}t)$ exchange. The surface that arises can be repaired at $0$ by $n - 1$ lines $E_1, \dots, E_{n-1}$.

- $E_k$ and $E_{k+1}$ cross in one point, and no other two of the lines meet.
- The curve $s = 0$ crosses $E_1$ and no other of the lines. The curve $t = 0$ crosses $E_{n-1}$ and no other.

[*Repaired*][^repaired] means that every point has two independent complex coordinates near it, and that outside $0$ nothing was changed.
:::

[^repaired]: A third condition says that no point is missing: the part of the repaired surface that lies over a closed and bounded set is compact. The usual word for all this is *resolution*, and its exact definition is on [a page of its own](/atom/geo.quotient-surfaces.orbit-surface).

The fact that $s$ and $t$ are multiplied by *inverse* numbers was used at every step. With $(s, t) \mapsto (\eta s, \eta t)$ and $n = 3$ the quotient $\frac s{t^2}$ would not even have one value on the glued points.

::drills chains

## The cube as a group of matrices

So a turn about one axis makes a corner, and the corner hides a chain. The cube has many axes. Where do all of them act on $\mathbb C^2$?

Every rotation of space can be written as a complex matrix with two rows and two columns that preserves lengths and has the determinant $1$. There are [exactly two ways][^two], $M$ and $-M$. So the $24$ rotations of the cube give a group $G$ of $48$ matrices, and this group acts on $\mathbb C^2$. In doing so it moves the directions $\ell$, which form a sphere. And *it turns this sphere of directions exactly as the rotations turn the ball in which the cube sits.* [One can match][^match] the directions with the points of the ball so that a matrix and its rotation do the same.

[^two]: *Half the angle.* The matrix that belongs to a turn by the angle $\theta$ has the eigenvalues $e^{i\theta/2}$ and $e^{-i\theta/2}$, or both with the other sign. After a full turn it is $-e$, and only after two full turns $e$, where $e$ is the matrix that changes nothing. See [[grp.linear.su2-covers-so3]].

[^match]: Let $u$ be a point of the ball's surface. Turn by a small angle $\theta$ about $u$, to the left if one looks at $u$ from outside. Of the two matrices for this turn take the one near $e$, and give to $u$ the direction that it multiplies by $e^{i\theta/2}$. Conjugating by $M$ shows that $M$ carries the direction of $u$ to the direction of the turned point.

So on the sphere of directions there are $12$ points for the middles of the edges, $8$ for the corners and $6$ for the middles of the faces. We call them the *poles*. Every other direction is moved by all rotations except the one that does nothing.

Now glue together all points of $\mathbb C^2$ that $G$ exchanges. What do we get?

Let $F_1$, $F_2$ and $F_3$ be the homogeneous polynomials in $x$ and $y$ that are zero exactly in the directions of the edges, the corners and the faces, each of them simply. Their degrees are $12$, $8$ and $6$. The matrices exchange the directions of one kind, so they change each $F_i$ only by a factor. The powers

$$F_1^2, \qquad F_2^3, \qquad F_3^4$$

all have the degree $24$, and it turns out that all three are changed by the same factor. So if a combination $\alpha F_1^2 + \beta F_2^3$ is zero in one direction, it is zero in all directions into which the group carries this one. Choose $\alpha$ and $\beta$, not both $0$, so that this happens for the middle of a face. The zeros of the combination come in whole orbits, and there are $24$ of them, counted with multiplicity. An orbit without poles has $24$ directions and would leave no room for the six. So all the zeros lie at the middles of the faces, each four times, and the combination is a multiple of $F_3^4$. If one chooses the factors well,

$$F_1^2 + F_2^3 + F_3^4 = 0 .$$

This is Felix Klein's way to the invariants. Under the matrices of the cube $F_2$ does not change at all, while $F_1$ and $F_3$ change their signs, always both together. So $F_2$, $F_3^2$ and $F_1F_3$ are functions on the orbits.

:::atom geo.quotient-surfaces.equation | One equation, one bad point
Let $G$ be a finite group of complex $2 \times 2$ matrices that preserve lengths and have the determinant $1$, with more than one element. There are three polynomials $A, B, C$ that do not change under $G$, such that every other one is a polynomial in these three. They satisfy one equation, and the points of $\mathbb C^2$, glued together by $G$, are exactly its solutions in $\mathbb C^3$. The surface is smooth everywhere except at $0$.

| | matrices | equation |
|---|---|---|
| turns about one axis | $m$ | $AB = C^m$ |
| flat polygon with $n$ corners | $4n$ | $A^2 + B^2C + C^{n+1} = 0$ |
| tetrahedron | $24$ | $A^2 + B^3 + C^4 = 0$ |
| cube | $48$ | $A^2 + B^3 + BC^3 = 0$ |
| icosahedron | $120$ | $A^2 + B^3 + C^5 = 0$ |

For $n = 2$ the second row belongs to the half turns about three perpendicular axes. In the row of the cube $A = F_1F_3$, $B = F_3^2$ and $C = F_2$, up to constant factors.
:::

:::pause
How does the equation of the cube follow from $F_1^2 + F_2^3 + F_3^4 = 0$?
+++
Multiply by $F_3^2$. This gives $(F_1F_3)^2 + F_2^3F_3^2 + F_3^6 = 0$, that is, $A^2 + C^3B + B^3 = 0$.
:::

So each solid has its surface, and each surface has one bad point. What is hidden in it cannot be read off from the equation at a glance. But we know a way to look into such a point.

## First the directions, then the cube

Do with $0$ what we did for the cone. Divide by $\pm e$ only, and keep the direction. This gives a smooth surface, and in it one line, the sphere of all directions. The $24$ rotations act on it.

Which points do they leave where they are? Suppose that $M$ leaves the pair $\pm v$ with $v \ne 0$ alone. Then $Mv = v$ or $Mv = -v$. So one eigenvalue of $M$ is $1$ or $-1$, and since the determinant is $1$, the other is the same. So $M = \pm e$. This means that *outside the sphere no rotation leaves a point alone*, except the one that does nothing. On the sphere it is only the poles that some rotation leaves alone. When the rotations now glue points together, no corner arises anywhere else.

Look at one pole, and let $n$ be its number. Choose $x$ along its direction and $y$ perpendicular to it. The turn by $\frac{2\pi}n$ multiplies $x$ by $e^{\pi i/n}$ and $y$ by $e^{-\pi i/n}$. So on the coordinates $w = x^2$ and $t = \frac yx$ it acts by

$$w \mapsto \eta w, \qquad t \mapsto \eta^{-1}t, \qquad \eta = e^{2\pi i/n} .$$

*We have met this corner before.* It is the one of a turn about one axis, with $w$ in the place of $s$. And we know what is hidden in it: a chain of $n - 1$ lines.

:::recall guess
The corners that the axes leave behind are the places, and the links are lines, one for each quotient of powers.
:::

It remains to see how the chains hang together. The rotations carry all $12$ middles of edges to one another, so after the gluing there is one point for all of them, and one for the corners, and one for the faces. [The sphere of directions, folded together][^folded], is a sphere again, with three marked points on it. This sphere is given by $w = 0$, and at each marked point $w$ is $s$. The curve $s = 0$ crosses only the *first* line of the chain. So each chain hangs on the sphere by its end.

[^folded]: ![three-corners]
  The $24$ rotations fold the sphere to a bag with three corners. $F_1^2 : F_2^3$ takes every value on it exactly once, so it is a line like the others.

There are three chains, with one, two and three lines, and all of them hang on one line in the middle. If the middle is counted with each of them, the numbers are $2$, $3$ and $4$.

:::atom geo.quotient-surfaces.three-chains | Three chains on one line
Let $G$ be a finite group of complex $2 \times 2$ matrices that preserve lengths and have the determinant $1$, and let $-e$ belong to $G$. Let $n_1, n_2, \dots$ be the numbers of the kinds of poles. The surface of the glued points can be repaired at $0$ by a line $E_0$ and, for each kind of poles, a chain of $n_j - 1$ lines. The first line of each chain crosses $E_0$, and there are no other common points.
:::

Nothing in this was special to the cube. Where the numbers are $2$, $3$ and $5$, the chains have one, two and four lines.

::live geo-quotient-surfaces/net show=lines

For the pyramid only turns about one axis are left. There are two poles, one kind each, and the two chains lie at the two ends of the sphere. So the net has no fork at all, and with $n$ rotations it has $2(n-1) + 1 = 2n - 1$ knots. A net with three arms needs three kinds of poles, and [there are never more than three][^never].

[^never]: Count the pairs of a rotation that does something and a pole that it leaves alone. With $N$ rotations this gives $\sum\bigl(1 - \frac1{n_j}\bigr) = 2 - \frac2N$. Each term on the left is at least $\frac12$, so there are at most three. See [[geo.quotient-surfaces.poles]].

::drills arms

## A turn for every line

Why do the numbers come out right only if the middle is counted with each arm? Let $g$ be the matrix that multiplies the direction of a pole with the number $n$ by $e^{\pi i/n}$. It has the powers

$$g,\ g^2,\ \dots,\ g^{n-1},\ g^n = -e .$$

There are $n$ of them, and the last is the same for all poles. Write them on the arm, from the end to the middle. Then $n - 1$ of them stand on the lines of the chain, and $-e$ stands in the middle. Now conjugate: the matrix $hgh^{-1}$ is the $g$ of the pole into which $h$ carries the first one. So a line does not belong to one matrix, but to all matrices of its kind.

:::atom geo.quotient-surfaces.lines-and-classes | One line for each kind of matrix
Let $G$ and the repaired surface be as before. For each pole $p$ with the number $n$ let $g_p$ be the matrix in $G$ that multiplies the direction $p$ by $e^{\pi i/n}$ and the perpendicular direction by $e^{-\pi i/n}$. Assign to the $m$-th line of the chain of $p$, counted from the free end, the conjugacy class of $g_p^m$, and to the middle line the class of $-e$. Then each conjugacy class of $G$ other than that of $e$ belongs to exactly one line.
:::

This is so because every matrix of $G$ other than $e$ and $-e$ has two perpendicular directions that it keeps, with the eigenvalues $\zeta$ and $\zeta^{-1}$. Exactly one of the two eigenvalues lies in the upper half plane. It chooses the pole, and its angle chooses the power.

::drills kinds

## What a function does on the lines

The net has its shape from the poles. McKay's net has *weights* besides, and they too can be found on the surface.

Take a homogeneous polynomial $F$ of degree $d$ that does not change under $G$ and is not constant. It is a function on the glued surface, and it is zero at $0$. So on the repaired surface it is zero on every line. But it can vanish to a higher or a lower *order*. In the middle this is easy to see: there $F = x^d F(1, t) = w^{d/2}F(1, t)$, so the order is $\frac d2$. Along a chain one puts in the coordinates of the crossings and finds [a simple rule][^steps]:

*Let $F$ have a zero of multiplicity $e$ at the pole. Then along the arm the orders rise in $n$ equal steps from $e$ to $\frac d2$.*

[^steps]: ![steps]
  The orders of $F_2$ for the cube. Hollow stands for the edges, light for the corners, dark for the faces.

The starting value $e$ itself does not stand on a line. The $m$-th line has the order $e + \frac{m(d - 2e)}{2n}$ for $m = 1, \dots, n$, and $m = n$ is the middle. For the cube take $F_2$, which has the degree $8$ and simple zeros at the corners. In the middle the order is $4$. The arm of the edges rises from $0$ by two steps, so it has $2, 4$. The arm of the corners rises from $1$ by three, so it has $2, 3, 4$. The arm of the faces rises from $0$ by four and has $1, 2, 3, 4$.

With equal steps, twice a number is the sum of its two neighbours. At the free end of an arm one neighbour is missing, and it would have been $e$. And there the curve $F = 0$ comes in: for $F_2$ it crosses just this line, and once. In the middle three arms meet. Each neighbour lies one step below $\frac d2$. Suppose that $F$ is zero only at poles. An orbit of poles with the number $n_j$ has $\frac N{n_j}$ of them, where $N$ is the number of rotations. So $d = \sum e_j\frac N{n_j}$, and the three neighbours together make

$$\frac{3d}2 - \sum_j\frac{d - 2e_j}{2n_j} = \frac{3d}2 - \frac d2\sum_j\frac1{n_j} + \frac dN .$$

For a solid $\frac1{n_1} + \frac1{n_2} + \frac1{n_3} = 1 + \frac2N$. So this is $d$, exactly twice the order in the middle. The equation that counts the poles is the balance at the middle knot.

:::atom geo.quotient-surfaces.balance | Twice each order
Let $F \ne 0$ be a polynomial that does not change under $G$. For every line of the repaired surface, twice the order of $F$ along it is the sum of the orders along the lines that cross it, plus the number of points in which the curve $F = 0$ meets it, counted with multiplicity.
:::

Try it with an $F$ of your own, made from the three forms. For the cube $F_2$ and $F_3^2$ are allowed, but not $F_3$ alone.

::live geo-quotient-surfaces/net show=orders

::drills orders

## McKay's net

For $F_2$ and the cube the balance fails at one knot only, the end of the arm of the corners. The order there is $2$, and the curve $F_2 = 0$ meets this line once. So give the curve a knot of its own, with the weight $1$, and tie it to this end. Now twice the weight of every knot is the sum of its neighbours, also for the new one, since $2 \cdot 1 = 2$. Along the two long arms the weights are $1, 2, 3, 4, 3, 2, 1$, and on the short one there is a $2$.

The squares add up to $48$, the number of matrices.

On the other side stand the [linear actions][^actions] of $G$. For each of the smallest ones draw a knot, and give it its dimension as its weight. Join two of them if one occurs in the other after it was multiplied by the action on $\mathbb C^2$. This is McKay's rule. Counting dimensions shows that his net is balanced too. The squares of its weights add up to $48$ as well, and it has as many knots as $G$ has conjugacy classes. That is one for each line and one more.

[^actions]: *Recall.* A linear action of $G$ on a complex space of finite dimension falls into smallest ones, which cannot be split further. Up to a change of basis there are as many of them as conjugacy classes, and the squares of their dimensions add up to the number of elements of $G$. McKay's rule is proved on [the page of his graph](/atom/grp.root-systems.mckay).

And there is little choice among balanced nets. They are the rings (the smallest has two knots, joined by two threads), the cross, the long forks, and three nets with the arms $3, 3, 3$ and $2, 4, 4$ and $2, 3, 6$. No two of them agree in the number of knots and also in the sum of the squares. So the two nets are the same, with all their weights. The knot of the curve has the weight $1$ and takes the place of the action in which nothing moves. Without it, one net has the arms $2, 3, 4$, and so has the other.

:::atom geo.quotient-surfaces.mckay-net | The two nets
Let $G \ne \lbrace e \rbrace$ be finite, and let all its matrices preserve lengths and have the determinant $1$. There is a polynomial $F$ that does not change under $G$ with the following property. Take the net of the lines, with the orders of $F$ as weights, and add a knot of weight $1$ for the curve $F = 0$, joined to the lines where the curve meets them. This is McKay's net of $G$ with the dimensions as weights, and the added knot can be matched with the trivial action.

For the tetrahedron $F$ is the form of degree $6$ that is zero at the middles of the edges, for the cube the form of degree $8$ for the corners, and for the icosahedron the form of degree $12$ for the corners.
:::

:::figure three-chains
Over the one bad point of the cube lie seven lines. At each line stand the power of $g$ that belongs to it and the order of $F_2$. The dashed curve is $F_2 = 0$, with the weight $1$. Together these are the weights of McKay's net.
:::

So the three numbers were on the arms from the beginning. An axis about which the cube comes back $n$ times leaves a corner of the simplest kind, the corner contains a chain of $n - 1$ lines, and all chains hang on the sphere on which the axes have their poles.

## What to take with you

- If all functions forget something at a point, look for a quotient that still remembers it, and give the point all the values of this quotient.
- Repair the large thing first. Dividing by $\pm e$ and keeping the direction took one complicated corner apart into three simple ones.
- Ask what a group leaves alone. Here it was nothing except the poles, so nothing else could go wrong.
- If one end of a rule does not fit, something is missing there. The curve $F = 0$ was the missing knot.

:::write whole-proof proof | The three arms from memory
Let $G$ be the group of the $48$ matrices that belong to the rotations of the cube. Explain why the points of $\mathbb C^2$, glued together by $G$, form a surface whose bad point can be repaired by seven lines, and how these lines cross. You may use what is known of the corner $(s, t) \mapsto (\eta s, \eta^{-1}t)$.
+++ hint
Which points are left alone after one has divided by $\pm e$ and kept the directions?
+++ hint
How does the turn by $\frac{2\pi}n$ act on $w = x^2$ and $t = \frac yx$?
+++
First divide $\mathbb C^2$ by $\pm e$ and keep with each pair $\pm v$ its direction. This surface is smooth, with the coordinates $w = x^2$ and $t = \frac yx$, or the like with $x$ and $y$ exchanged. Over $0$ it has the sphere of all directions, $w = 0$.

The $24$ rotations act on it. If a matrix $M$ leaves a pair $\pm v$ with $v \ne 0$ alone, it has the eigenvalue $1$ or $-1$, and since its determinant is $1$, it is $\pm e$. So a rotation other than the identity leaves only points of the sphere alone, and these are the poles: $12$ with the number $2$, $8$ with the number $3$ and $6$ with the number $4$. Everywhere else the glued surface is smooth.

At a pole with the number $n$ choose $x$ along its direction and $y$ perpendicular to it. The turn by $\frac{2\pi}n$ sends $w$ to $\eta w$ and $t$ to $\eta^{-1}t$ with $\eta = e^{2\pi i/n}$. So the corner there is repaired by a chain of $n - 1$ lines, and the curve $w = 0$ crosses only the line at one end of it.

The rotations carry all poles with the same number to one another. So after the gluing there are three corners, for $n = 2, 3, 4$. They lie on the folded sphere, which is one more line. The chains have $1$, $2$ and $3$ lines, and each hangs with one end on this line. Together there are $1 + 1 + 2 + 3 = 7$ lines.
:::

## Problems

::problem x.geo.quotient-surfaces.tetrahedron
