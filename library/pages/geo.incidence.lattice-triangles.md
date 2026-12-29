---
id: geo.incidence.lattice-triangles
status: draft
reading:
  - id: dev.geo.incidence.area.nine-and-four
    says: The two facts behind the formula, found one after the other, and why there is no formula in space.
says: |-
  Let the corners of a convex polygon be lattice points, that is, points with whole coordinates. Let $I$ lattice points lie inside and $B$ on the boundary. *Then its area is*
  $$I + \frac B2 - 1 .$$
  Every division into triangles with lattice points as corners and no others in them has $2I + B - 2$ triangles, and each of them has the area $\frac12$.
needs: 'That the angles of a triangle have the sum $180^\circ$, and that the determinant of two vectors is the area of their parallelogram, up to the sign.'
techniques:
  - name: Give each point a share
    says: 'Give each lattice point the angle that the polygon fills there, as a part of a full turn. If two polygons are joined along a side, the shares add up.'
  - name: Double the triangle
    says: 'A triangle and its copy under a half turn are a parallelogram, and copies of this fill the plane.'
  - name: Look at remainders modulo two
    says: 'Among five lattice points there are two whose coordinates are both even or odd in the same way. Their middle is a lattice point.'
neighbours:
  same:
    items:
      - atom: geo.lattice-polytopes.pick
        name: Counting in enlarged copies
        says: 'The polygon enlarged $t$ times contains $At^2 + \frac B2t + 1$ lattice points, where $A$ is the area.'
  stronger:
    items:
      - name: Polygons that are not convex, and holes
        says: 'The formula remains true for every polygon whose boundary does not touch itself. For each hole one adds $1$. These are claims below.'
  weaker:
    items:
      - atom: geo.plane.pick
        name: One triangle
        says: 'The formula for a triangle. By cutting and adding it gives all other cases.'
  elsewhere:
    items:
      - atom: geo.incidence.triangles
        name: Any points in place of lattice points
        how: only the count of the triangles is left
        says: '$n$ points with $h$ of them at the edge have $2n - h - 2$ triangles in every division. Nothing is said about areas.'
      - name: Neighbouring fractions
        how: an application
        says: 'If $\frac ab < \frac cd$ are neighbours among the fractions with denominators up to $N$, then $bc - ad = 1$.'
  confused:
    items:
      - name: Counting unit squares
        says: 'The number $I + B$ of all lattice points is not the area, not even nearly for thin polygons.'
      - atom: geo.lattice-polytopes.false-pick
        name: A formula in space
        says: 'Two solids with the same numbers $I$ and $B$ can have different volumes.'
  next:
    items:
      - atom: geo.lattice-polytopes.ehrhart
        name: Ehrhart's polynomial
        says: 'In every dimension the number of the lattice points in enlarged copies is a polynomial, and its first coefficient is the volume.'
---

## Counting trees

:::note
![field]
*A field with 33 trees inside.* The four corner posts are the only lattice points on the fence.
:::

An orchard is planted in rows, one tree at each crossing of a square grid. A part of it is fenced off. The fence runs straight from one tree to the next, over the four corners

$$(0, 0), \quad (7, 1), \quad (8, 5), \quad (3, 7).$$

How large is the part, in squares of the grid? You could measure it. But you may also take a walk and count the trees. Inside there are $33$. On the fence there are only the four at the corners. So the area is

$$33 + \tfrac42 - 1 = 34 .$$

*Check it with determinants.* Going round, the four determinants are $0 \cdot 1 - 7 \cdot 0 = 0$, $7 \cdot 5 - 8 \cdot 1 = 27$, $8 \cdot 7 - 3 \cdot 5 = 41$ and $3 \cdot 0 - 0 \cdot 7 = 0$. Half of their sum is $34$.

Usually one uses the formula the other way round. An area is easy to compute, and the number of trees on the fence, too. *Then nobody has to walk through the orchard to know how many trees are inside.*

:::claim on-the-fence | Trees on the fence
Let $p \ne q$ be lattice points and $q - p = (a, b)$. The segment from $p$ to $q$ contains exactly $\gcd(a, b) + 1$ lattice points, both ends included. So a polygon with lattice points as corners has $B = \sum \gcd(a_i, b_i)$, where the $(a_i, b_i)$ are the steps along its sides.
+++
Let $g = \gcd(a, b)$. The points of the segment are $p + s(a, b)$ with $0 \le s \le 1$. Such a point is a lattice point exactly if $sa$ and $sb$ are whole. If they are, then $sg$ is whole, too, because $g = xa + yb$ for some whole $x$ and $y$. Conversely, if $sg$ is whole, so are $sa$ and $sb$. So $s$ is one of the $g + 1$ numbers $0, \frac1g, \dots, \frac gg$. For the polygon count each side without its last point.
:::

:::pause
How many trees stand inside the triangle with the corners $(0, 0)$, $(100, 0)$ and $(0, 60)$?
+++
The area is $3000$. On the fence there are $100 + 60 + \gcd(100, 60) = 180$. So $I = 3000 - 90 + 1 = 2911$.
:::

::drills count

## Three ways to see it

**By angles and small triangles.** Cut the polygon into triangles with lattice points as corners and no others in them. The sum of all their angles is $180^\circ$ times their number. Sorted by points it is a full turn at each inner point, half a turn at each point on a side that is no corner, and $180^\circ(k - 2)$ at all $k$ corners. So there are $2I + B - 2$ triangles. And each has the area $\frac12$: two copies of an empty triangle form a parallelogram that contains no lattice point but its corners. So its sides reach all lattice points with whole steps, and its determinant is $\pm 1$.

**By one large tile.** Take a lattice triangle with the corners $0, u, v$ and double it to a parallelogram. The copies of the parallelogram fill the plane. [Without two of its sides it contains exactly $|\det(u, v)|$ lattice points](/atom/geo.plane.pick), as many as its area. Count these points in the two halves and on the sides, and the formula for the triangle comes out. For a polygon cut it into triangles, with any lattice points inside them.

**By enlarging.** Enlarge the polygon $t$ times. The number of the lattice points in it [is a polynomial](/atom/geo.lattice-polytopes.ehrhart) $\alpha t^2 + \beta t + 1$, and $\alpha$ is the area. For $t = 1$ its value is $I + B$. And at $t = -1$ its value is $I$, by a strange rule: *a negative enlargement counts the inner points only.* Add the two equations.

| | Angles | One tile | Enlarging |
|---|---|---|---|
| Counts | triangles | points in a tile | points in large copies |
| Main step | empty triangles have the area $\frac12$ | index of a subgroup is a determinant | the count is a polynomial |
| Works at once for | convex polygons | triangles | convex polygons |
| In space | fails | gives a formula for boxes | works, with more numbers |

::proofs pick

::drills proof

## Fields that are not convex, and ponds

:::claim any-polygon | Every simple polygon
The formula $I + \frac B2 - 1$ gives the area of every polygon with lattice points as corners whose boundary does not touch or cross itself.

(It is used without a proof that such a polygon with more than three corners has two corners whose segment lies inside it, except for its ends.)
+++
Write $f(P) = I + \frac B2 - 1$. Let a segment from corner to corner cut $P$ into $P_1$ and $P_2$, and let it contain $c \ge 2$ lattice points with its ends. Then $c - 2$ of them are inside $P$, and they are on the boundary of both parts. The two ends are on the boundary of $P$ and of both parts. So
$$I = I_1 + I_2 + c - 2, \qquad B = B_1 + B_2 - 2(c - 2) - 2 .$$
This gives $f(P) = I_1 + I_2 + c - 2 + \frac{B_1 + B_2}2 - (c - 2) - 1 - 1 = f(P_1) + f(P_2)$.

Areas add up in the same way. For triangles the formula holds. Any other such polygon can be cut into two with fewer corners. So the formula follows by induction on the number of corners.
:::

Now let there be a pond in the field, with lattice points as corners of its shore. The trees on the shore count as trees on the boundary.

:::claim ponds | A field with ponds
Let $P$ be a polygon as above, and let $h$ such polygons lie inside it, no two with a common point and none touching the boundary of $P$. Remove their interiors. Let $I$ lattice points lie inside the region that is left, and $B$ on all its boundaries together. Then its area is $I + \frac B2 - 1 + h$.
+++
Let $P$ have the numbers $I_0, B_0$ and the holes $I_j, B_j$ for $1 \le j \le h$. Then $I = I_0 - \sum(I_j + B_j)$ and $B = B_0 + \sum B_j$. The area is
$$\begin{aligned}
&\Bigl(I_0 + \tfrac{B_0}2 - 1\Bigr) - \sum_{j=1}^h\Bigl(I_j + \tfrac{B_j}2 - 1\Bigr) \\
&\quad= I + \sum B_j + \tfrac{B_0}2 - \sum\tfrac{B_j}2 - 1 + h \\
&\quad= I + \tfrac B2 - 1 + h .
\end{aligned}$$
:::

*So the $-1$ in the formula is not an accident.* Without a pond it is $-1$, with one pond it is $0$, with two it is $+1$. It counts the holes.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write five-corners proof | Five corners
A convex polygon has exactly five corners, and all of them are lattice points. (In a corner the boundary really turns.) Show that its area is at least $\frac52$, and find one with this area.
+++ hint
Among five lattice points there are two whose middle is a lattice point. Why?
+++ hint
Take a pentagon with the smallest area. Can the middle lie on a side?
+++
The areas are among the numbers $\frac12, 1, \frac32, \dots$, by the formula. So there is a pentagon $P$ of this kind with the smallest area.

Sort the corners by whether their two coordinates are even or odd. There are four kinds and five corners. So two corners are of the same kind, and their middle $M$ is a lattice point.

Suppose that these two are neighbours, $A$ and $B$. Replace $A$ by $M$. The new pentagon has the corners $M, B, C, D, E$. It is convex with exactly five corners, and it is $P$ without the triangle $AME$. So it has a smaller area, against the choice of $P$.

So $M$ is the middle of a diagonal, and this is inside $P$. So $I \ge 1$ and $B \ge 5$, and the area is at least $1 + \frac52 - 1 = \frac52$. All other pentagons have at least this area.

The pentagon with the corners $(0, 0)$, $(1, 0)$, $(2, 1)$, $(1, 2)$, $(0, 1)$ has it: the only lattice point inside is $(1, 1)$, and only the corners are on the boundary.
:::

:::write enlarged proof | Enlarged copies
Let $P$ be a convex lattice polygon with the area $A$ and $B$ lattice points on its boundary. Show with the formula alone that the polygon $tP$, enlarged by a whole number $t \ge 1$, contains exactly $At^2 + \frac B2\,t + 1$ lattice points. How many are inside?
+++ hint
How many lattice points lie on the boundary of $tP$?
+++
The corners of $tP$ are lattice points. A side with the step $(a, b)$ becomes one with the step $(ta, tb)$, and $\gcd(ta, tb) = t\gcd(a, b)$. So by the claim on the fence $tP$ has $tB$ lattice points on its boundary. Its area is $t^2A$. Let $I_t$ be the number of the lattice points inside. Then $t^2A = I_t + \frac{tB}2 - 1$, so

$$I_t = At^2 - \tfrac B2\,t + 1, \qquad I_t + tB = At^2 + \tfrac B2\,t + 1 .$$

*The first number is the second one with $-t$ in place of $t$.* This is the strange rule of the third way, and here one can see that it is true.
:::
