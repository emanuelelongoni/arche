---
id: geo.convex.extreme
status: draft
reading:
  - id: dev.geo.helly.corners.rubber-band
    says: Corners found by walls, and by walls inside walls. With the proof, step by step.
says: |-
  A point $e$ of a convex set $C$ is *extreme*, or a *corner* of $C$, if it is not the middle of two different points of $C$.

  *Every compact convex set in $\mathbb{R}^n$ is the hull of its extreme points.*

  So each of its points is an average of extreme points, and $n + 1$ of them are always enough.
needs: 'What a *convex* and a *compact* set in $\mathbb{R}^n$ are, and that through each point at the edge of a closed convex set there is a wall that has the whole set on one side.'
techniques:
  - name: Go down into the wall
    says: 'If a wall touches a convex set, the part in the wall is flatter, and its corners are corners of the whole. So one can use induction on the dimension.'
  - name: An average of greatest values
    says: 'If an average has the greatest possible value, all its terms with a positive weight have it.'
  - name: Look at the corners first
    says: 'To prove something about all points of a compact convex set, prove it for the corners, and then show that it is kept by averages.'
neighbours:
  same:
    items:
      - name: No smaller store is enough
        says: 'A subset $S$ of a compact convex set $C$ has the hull $C$ exactly if it contains all extreme points of $C$.'
  stronger:
    items:
      - atom: ana.duality.krein-milman
        name: Spaces of infinite dimension
        says: 'There one needs limits as well: a compact convex set is the smallest *closed* convex set that contains its extreme points.'
  weaker:
    items:
      - atom: geo.polytopes.two-descriptions
        name: Sets given by finitely many inequalities
        says: 'If finitely many linear inequalities describe a bounded set, it has only finitely many corners, and it is their hull.'
  elsewhere:
    items:
      - atom: geo.convex.birkhoff
        name: Tables with equal sums
        how: a case of this
        says: 'The square tables of numbers $\ge 0$, in which every row and every column has the sum $1$, form a compact convex set. Its corners are the permutations.'
      - name: Prime numbers
        how: only alike
        says: 'What cannot be divided further makes up everything else. But a number is a product of primes in only one way, and a point inside a square is an average of its corners in many ways.'
  confused:
    items:
      - atom: geo.helly.false-corner-alone
        name: A point that some wall touches alone
        says: 'Such a point is a corner, but not every corner is such a point. For the hull of two equal discs there are four exceptions.'
      - name: A point at the edge
        says: 'Every corner lies at the edge, if the set has inner points. But the points of a side of a square lie at the edge, too, and only its ends are corners.'
      - atom: geo.helly.false-corners-closed
        name: The corners form a closed set
        says: 'In the plane this is so. In space a limit of corners need not be a corner.'
  next:
    items:
      - atom: geo.helly.max-at-corner
        name: The greatest value
        says: 'A continuous convex function on a compact convex set has its greatest value at a corner.'
      - atom: geo.helly.compact-hull
        name: Hulls of compact sets
        says: 'The hull of a compact set $S$ is compact, and its corners lie in $S$.'
---

## Which paints must the shop keep?

:::note
![paints]
*A map of colours.* Every mixture of two paints lies on the segment between them. The dark points are the paints that cannot be mixed from others.
:::

A shop wants to offer many shades of colour. A shade is a point: it has so much red, so much green and so much blue. If one mixes paints, the result is an average of their points, with weights that say how much one takes of each.

All shades that the shop wants to offer form a set $C$. It is convex, since what can be mixed shall be offered as well, and it is closed and bounded. *How few paints must stand on the shelf, so that everything else can be mixed?*

Some paints cannot be saved: those that are not a mixture of others in $C$. These are the corners of $C$. The theorem says that nothing else is needed.

:::claim shelf | Exactly the corners
Let $C$ be a compact convex set in $\mathbb{R}^n$, and let $S$ be a subset of $C$. Every point of $C$ is an average, with weights that are not negative, of points of $S$ if and only if $S$ contains all extreme points of $C$.
+++
If $S$ contains all extreme points, this is the theorem.

Conversely let the hull of $S$ be $C$, and let $e$ be extreme. Then $e = \sum t_is_i$ with $s_i \in S$ and $t_i > 0$. If there is only one term, $e = s_1$ is in $S$. Otherwise $e = t_1s_1 + (1 - t_1)q$ with $0 < t_1 < 1$, where $q$ is an average of the other $s_i$ and lies in $C$. If $s_1 \ne q$, then $e$ would lie strictly between two points of $C$, and it would be the middle of two different points of the segment. So $s_1 = q = e$, and again $e \in S$.
:::

*So there is one best shelf, and it is smaller than every other one.* For a set with finitely many corners this is a short list. If $C$ is round somewhere, the list is infinite, and the shop has to be content with nearly all shades.

And for a single shade [at most four paints](/atom/geo.convex.caratheodory) have to be mixed, for it is a point of $\mathbb{R}^3$.

| Compact convex set | Its corners |
|---|---|
| a segment | its two ends |
| a cube of dimension $n$ | the $2^n$ points whose coordinates are all smallest or largest |
| a ball | all points of its surface |
| a cylinder with top and bottom | the points of the two circles |
| all $(t_1, \dots, t_n)$ with $t_i \ge 0$ and $\sum t_i = 1$ | the $n$ unit vectors |

::drills corners

## Why it is true

The proof goes down with the dimension. Let $x$ be a point of $C$. We may assume that $C$ has inner points, for otherwise it lies in a flat of smaller dimension, and we work there. (A single point is its own corner.)

*At the edge.* A wall through $x$ has all of $C$ on one side. The part $F$ of $C$ in this wall contains $x$, and it is a compact convex set of a smaller dimension. So $x$ is an average of corners of $F$. And a corner $e$ of $F$ is a corner of $C$: if $e$ is the middle of two points of $C$, neither of them can be on the far side of the wall, so both lie in the wall, that is, in $F$.

*Inside.* Draw a line through $x$. It leaves $C$ in two points, and $x$ is between them. Both lie at the edge, so they are averages of corners. Then $x$ is one, too.

:::pause
The proof for a point inside begins with *any* line. Use this to show that one can choose the first corner freely: if $e$ is a corner of $C$ and $x$ is a point of $C$ other than $e$, then $x$ is an average of $e$ and of a point $y$ at the edge of $C$. How many corners do you then need in the plane?
+++
Go from $e$ through $x$ until you leave $C$, at the point $y$. Then $x$ is between $e$ and $y$ (or $x = y$). In the plane the wall at $y$ cuts out of $C$ a segment or a point. So $y$ is an average of at most two corners, and $x$ is one of at most three, one of which is $e$.

In $\mathbb{R}^n$ the same way leads to $n + 1$ corners.
:::

:::claim one-dimension-less | One more for each dimension
Let $C$ be a compact convex set in $\mathbb{R}^n$, let $x \in C$, and let $e$ be an extreme point of $C$. Then $x$ is an average of $e$ and at most $n$ other extreme points of $C$, with weights that are not negative.
+++
Use induction on the dimension $d$ of the smallest flat that contains $C$, and show it with $d$ in place of $n$. For $d = 0$ we have $x = e$. Let $d \ge 1$ and $x \ne e$. The half-line from $e$ through $x$ leaves $C$ at a point $y$, and $x = (1 - t)e + ty$ with $0 < t \le 1$. In the smallest flat the point $y$ lies at the edge of $C$. So there is a wall through $y$ which does not contain $C$, and the part $F$ of $C$ in it lies in a flat of dimension at most $d - 1$. Choose any extreme point $e'$ of $F$. By induction $y$ is an average of $e'$ and at most $d - 1$ other extreme points of $F$. These at most $d$ points are extreme in $C$. So $x$ is an average of $e$ and at most $d$ other extreme points.
:::

## What each word is needed for

*Closed.* A disc without its edge has no corner at all. *Bounded.* A closed half-plane has none either, and a quarter of the plane, $x \ge 0$ and $y \ge 0$, has one, the point $0$. One corner alone does not make a quarter of a plane. *Finite dimension.* In spaces of infinite dimension there are compact convex sets with points that are no finite averages of corners, and there are closed and bounded convex sets without any corner.

:::claim no-corners | A closed bounded convex set without corners
Let $V$ be the space of all sequences $x = (x_1, x_2, \dots)$ of real numbers that tend to $0$, with the norm $\sup |x_i|$, and let $C$ be its closed unit ball, the set of all $x$ with $|x_i| \le 1$ for all $i$. Then $C$ is convex and has no extreme point.
+++
If $|x_i| \le 1$ and $|y_i| \le 1$, then the same holds for every average. So $C$ is convex.

Let $x \in C$. As the $x_i$ tend to $0$, there is an index $k$ with $|x_k| \le \frac12$. Let $y$ and $z$ be equal to $x$, except that $y_k = x_k + \frac12$ and $z_k = x_k - \frac12$. Both are in $C$, they are different, and $x$ is their middle.
:::

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write simplex-corners proof | When is there only one way?
Let $C$ be a compact convex set in $\mathbb{R}^n$. Suppose that every point of $C$ is an average of extreme points in *only one* way, that is, with weights that are determined. Show that $C$ has at most $n + 1$ extreme points.
+++ hint
Among $n + 2$ points of $\mathbb{R}^n$ there is a relation whose coefficients have the sum $0$.
+++
Suppose that there are $n + 2$ different extreme points $e_1, \dots, e_{n+2}$. By [Radon's theorem](/atom/geo.convex.radon) they can be divided into two groups without common members whose hulls have a point $z$ in common. So $z$ is an average of the first group, and also of the second. In the first way only points of the first group have positive weights, and there is at least one such weight. In the second way this point has the weight $0$. So the two ways are different, a contradiction.

*Such a set is a point, a segment, a triangle, a tetrahedron and so on. In a triangle the weights of a point can be read off, and in a square they cannot.*
:::

:::write ball-of-sums proof | The corners of an octahedron, in any dimension
Let $C$ be the set of all $x \in \mathbb{R}^n$ with $|x_1| + \dots + |x_n| \le 1$, where $n \ge 1$.

(a) Find all its extreme points.

(b) Let $L$ be a linear form, $L(x) = a_1x_1 + \dots + a_nx_n$. What is its greatest value on $C$? Use (a).
+++ hint
If two coordinates of $x$ are not $0$, one can take a little from one and give it to the other.
+++
(a) They are the $2n$ points $\pm e_i$.

Every point $x \in C$ is an average of these: take $e_i$ or $-e_i$, by the sign of $x_i$, with the weight $|x_i|$. What is missing of the sum $1$ is shared equally by $e_1$ and $-e_1$, which adds $0$. So $C$ is the hull of the points $\pm e_i$. By the claim on the shelf all extreme points are among them. As $C$ is carried to itself if coordinates are exchanged or change their sign, either all of the $\pm e_i$ are extreme or none. There is at least one extreme point, since $C$ is compact, convex and not empty. So all of them are.

(b) $L$ is continuous and affine, so its greatest value is taken at an extreme point. There the values are $\pm a_i$. So the greatest value is the largest of the numbers $|a_i|$.
:::
