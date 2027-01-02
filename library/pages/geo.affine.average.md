---
id: geo.affine.average
status: draft
reading:
  - id: dev.grp.actions.torsor.points-without-origin
    says: What one can do with points when none of them is zero, and which sums of points make sense.
  - id: dev.geo.affine.determined.three-points
    says: How the maps that respect averages are built, and why three points that are not on one line are enough to know one of the plane.
  - id: dev.geo.affine.ceva.masses-and-water
    says: Weights in the corners of a triangle, and when three lines meet.
  - id: dev.geo.between.hull.the-dog-is-home
    says: What changes when negative weights are forbidden.
says: |-
  Let $P_1, \dots, P_n$ be points, $n \ge 1$, and let $\lambda_1, \dots, \lambda_n$ be numbers with $\lambda_1 + \dots + \lambda_n = 1$. Their *average* with
  these *weights* is the point
  $$\lambda_1 P_1 + \dots + \lambda_n P_n .$$
  To find it, choose any point $O$ and take $O + \lambda_1 (P_1 - O) + \dots + \lambda_n (P_n - O)$. **Every $O$ gives the same point.**

  Weights may be $0$ or negative. They may come from any field $K$, if the points form an affine space over $K$.
needs: 'Points, as in the plane, and the *shifts* between them: $Q - P$ is the shift that carries $P$ to $Q$, and $P + v$ is the point to which $v$ carries $P$. Shifts are vectors. They can be added and multiplied by numbers.
  With coordinates one calculates with each coordinate separately. A set of points with such shifts is called an *affine space*. An *affine map* carries points to points and respects all averages. In coordinates it is $x \mapsto Ax + b$.
  A *field* is a set of numbers in which one can add, subtract, multiply and divide, except by $0$. One proof also uses independent vectors and the dimension.'
techniques:
  - name: Put the origin where it helps
    says: 'An average does not depend on $O$. So take for $O$ one of the points, and its term disappears.'
  - atom: geo.affine.grouping
    name: Average step by step
    says: 'Replace some of the points by their own average, and let it carry their whole weight. This weight must not be $0$. To show that lines meet in one point, group the
      same points in different ways.'
  - atom: tech.average-over-the-group
    name: Average over all changes
    says: 'If finitely many affine maps form a group, the average of all images of a point is a point that none of them moves: each map only changes the order of the images, and it respects averages. One needs to be able to divide by their number.'
neighbours:
  same:
    items:
      - name: The only point $S$ with $\lambda_1 (P_1 - S) + \dots + \lambda_n (P_n - S) = 0$
        says: 'The pulls towards the points cancel there. To see it, take $O = S$. This is the best way to check a guess: no origin is needed.'
      - name: The combination of vectors one floor up
        says: 'Write the point $(x, y)$ of the plane as the vector $(x, y, 1)$. A combination of such vectors with the numbers $\lambda_i$ has the last entry $\lambda_1 + \dots + \lambda_n$. It is a point again exactly when this is $1$.'
  weaker:
    items:
      - atom: geo.convex.hull
        name: A mixture, with no weight below $0$
        says: 'Over the real numbers. From two points one gets the segment between them, and not the whole line.'
      - name: The midpoint, $\tfrac12 P + \tfrac12 Q$
        says: 'All weights equal. This needs a field in which one can divide by the number of points: with $1 + 1 = 0$ there are no midpoints.'
  elsewhere:
    items:
      - atom: lin.coords.settings
        name: A combination of vectors
        how: carried over by choosing an origin
        says: 'With an origin, points are vectors, and an average is a combination. If the numbers add up to $0$, the combination is a shift, and again no origin is needed. All others need it.'
      - atom: geo.affine.ratio
        name: The ratio on a line
        how: this for two points, written with one number
        says: 'Let $A \ne B$. For $C = (1 - t) A + t B$ the shift from $A$ to $C$ is $t$ times the shift from $A$ to $B$. With real numbers, one weight is negative as soon as $C$ lies beyond one of the two ends.'
  confused:
    items:
      - name: The middle one of three numbers, the median
        says: 'Of $1, 2, 9$ the median is $2$ and the average with equal weights is $4$. The median is also the same on every scale, but no fixed weights give it for all triples of numbers.'
      - name: The average of averages
        says: 'To get the average of all, let each group enter with its whole weight. Two people with the average $3$ and eight with $8$ have together the average $7$, not $5\tfrac12$.'
      - name: The average speed
        says: 'Half the *way* at $60$ and half the way at $120$ kilometres per hour is an average of $80$, not $90$. The weights are the shares of the time.'
  next:
    items:
      - atom: geo.affine.map-averages
        name: Affine maps
        says: They are the maps that respect all averages.
      - atom: geo.affine.flat-averages
        name: Flats
        says: Points, lines, planes and so on are the non-empty sets that contain every average of their points.
      - atom: geo.affine.coordinates
        name: Barycentric coordinates
        says: In a plane with three points that are not on a line, each point is an average of them with exactly one list of weights.
---

## How old are they together?

:::note
![birthyears]
*One line, two ways to write numbers on it.* Above the year of birth, below the age in 2030. The dark dots are the two sisters, the light one is their average. The open dot is a third sister, born as long after the second as the second after the first.
:::

Two sisters were born in $1990$ and in $2000$. In the course of $2030$ they reach the ages of $40$ and $30$. One can describe each of them by her year, or by her age. The two numbers say the same: the age is $2030$ minus the year.

Together they are $70$ years old. Who is that? Somebody of $70$ was born in $1960$. But the two years of birth give together $3990$, and nobody has been born then. The sum does not describe a third person. It does not even age like a person: a year later it is not $71$ but $72$.

Now take the average. It is $35$, and by the years it is $1995$. This fits, since $2030 - 35 = 1995$. And a year later it is $36$. Or let a third sister be born as long after the second as the second after the first. By the years this is $2 \cdot 2000 - 1990 = 2010$, and by the ages $2 \cdot 30 - 40 = 20$. It fits again.

What do $\tfrac12 x + \tfrac12 y$ and $2y - x$ have in common that $x + y$ does not?

:::claim every-scale | The weights must add up to one
Let $\lambda_1, \dots, \lambda_n$ be real numbers. The value of $\lambda_1 x_1 + \dots + \lambda_n x_n$ names the same thing on every scale $x \mapsto ax + b$ with $a \ne 0$, for all $x_1, \dots, x_n$, if and only if $\lambda_1 + \dots + \lambda_n = 1$.
+++
Let $m = \lambda_1 x_1 + \dots + \lambda_n x_n$. On the other scale the same rule gives

$$\begin{aligned} & \lambda_1 (a x_1 + b) + \dots + \lambda_n (a x_n + b) \\ &\quad = a\,m + (\lambda_1 + \dots + \lambda_n)\, b , \end{aligned}$$

and it should give $a\,m + b$. The two agree for $b = 1$ only if the sum of the weights is $1$, and then they agree for all $a$ and $b$.
:::

This also says how the sum ages. If each number grows by $1$, the result grows by $\lambda_1 + \dots + \lambda_n$, and this should be $1$.

The years are points of a line. In a plane or a space nothing changes: another choice of the origin and of the axes is another scale. So the same sentence holds wherever one has points and shifts, and more than one point.

| The points | An average | What it is |
| --- | --- | --- |
| moments | $\tfrac12 P + \tfrac12 Q$ | the moment halfway between them |
| the corners of a triangle | $\tfrac13 A + \tfrac13 B + \tfrac13 C$ | the point where the three medians meet |
| the same | $A + B - C$ | the fourth corner of a parallelogram |
| solutions of one linear equation $Ax = b$ | any | again a solution |
| functions $F$ with $F' = f$, for a given $f$ | any | again one of them |
| polynomials $p$ with $p(0) = 1$ | any | again one of them |

In the last three lines the points lie in a vector space. The sum of two of them need not be one of them. An average always is.

::drills sense

## How one uses it

:::note
![stepwise]
*Two steps.* $B$ and $C$ are put together in the midpoint $M$. It carries the weight $\tfrac23$, and $A$ has $\tfrac13$. So $S$ lies two thirds of the way from $A$ to $M$.
:::

*Calculate where you like.* An average may be found with any origin and in any coordinates, and [an affine map](/atom/geo.affine.map) carries it to the average of the images. So choose the most convenient picture.

*Go step by step.* This is the move that proves things:

$$\begin{aligned} & \tfrac13 A + \tfrac13 B + \tfrac13 C \\ &\quad = \tfrac13 A + \tfrac23 \left( \tfrac12 B + \tfrac12 C \right) . \end{aligned}$$

The right side is a point of the line from $A$ to the midpoint of $BC$. The left side does not know which corner was treated differently. So the point lies on all three medians, and divides each of them in the same way. That the medians of a triangle meet in one point is proved, with no calculation.

*Do not calculate at all.* Think of $\lambda_i (P_i - S)$ as the pull of $P_i$ on $S$. The point $S$ is the average exactly when the pulls cancel, that is, when $\sum \lambda_i (P_i - S) = 0$. To see it, take $O = S$ in the definition.

:::pause
May one also put $B$ and $C$ together in $A + B - C$, where they have the weights $1$ and $-1$?
+++
No. Their weights add up to $0$, so they have no average. $B - C$ is a shift and not a point. Indeed $A + B - C$ is $A$, moved by this shift.
:::

::drills use

## Why this is the right definition

:::write find-it line
A machine takes in three points and gives back one point. It must not know any origin, any lengths or any angles. What could it do with the three points? Guess in one line.
:::

One can ask for much less than a formula. Suppose only that there is *some* rule that makes one point out of $n$ points, and that it does not depend on the picture: if all points are moved by an affine map, the result moves along. Then the rule is an average, with weights that are fixed once and for all, if only the space has enough room for $n$ points.

:::claim no-other-rule | There is no other rule
Let $X$ be an affine space over a field $K$, of dimension at least $n - 1$, with $n \ge 1$. Let $F$ be a rule that gives a point $F(P_1, \dots, P_n)$ of $X$ for any $n$ points of $X$, such that $F(f(P_1), \dots, f(P_n)) = f(F(P_1, \dots, P_n))$ for every affine map $f$ from $X$ to itself. Then there are $\lambda_1, \dots, \lambda_n$ in $K$ with the sum $1$ such that always $F(P_1, \dots, P_n) = \lambda_1 P_1 + \dots + \lambda_n P_n$.
+++
Choose $n$ points $E_1, \dots, E_n$ for which the shifts $E_2 - E_1, \dots, E_n - E_1$ are independent. There is room for them. Let $Q = F(E_1, \dots, E_n)$.

*$Q$ is an average of the $E_i$.* Otherwise the shift $Q - E_1$ is independent of the shifts $E_i - E_1$. So there is an affine map that leaves all $E_i$ where they are and carries $Q$ to $E_1$. But it must carry $Q = F(E_1, \dots, E_n)$ to $F(E_1, \dots, E_n) = Q$, and $Q \ne E_1$.

So $Q = \lambda_1 E_1 + \dots + \lambda_n E_n$ with the sum $1$. Now let $P_1, \dots, P_n$ be any points. There is an affine map $f$ with $f(E_i) = P_i$ for all $i$, because a linear map may be chosen freely on independent shifts: let it carry $E_i - E_1$ to $P_i - P_1$, and let $f$ carry $E_1$ to $P_1$. So $F(P_1, \dots, P_n) = f(Q) = \lambda_1 P_1 + \dots + \lambda_n P_n$.
:::

The room is needed. On a line the middle one of three numbers is found without any origin, and it stays the middle one on every scale. But it is no average with fixed weights. In a plane this rule has no meaning.

There is a second reason, and it uses lengths.

:::claim least-squares | The best single point
Let $S$ be the average of points $P_1, \dots, P_n$ of the plane or of $\mathbb{R}^d$, with the weights $\lambda_i$. Then for every point $Q$
$$\begin{aligned} & \sum \lambda_i\, |P_i - Q|^2 \\ &\quad = \sum \lambda_i\, |P_i - S|^2 + |Q - S|^2 . \end{aligned}$$
So the sum on the left is smallest for $Q = S$, and for no other point.
+++
$P_i - Q = (P_i - S) + (S - Q)$. Square, multiply by $\lambda_i$ and add. The mixed terms give $2\,(S - Q) \cdot \sum \lambda_i (P_i - S)$, and this is $0$, because the pulls cancel in $S$. The last terms give $|S - Q|^2$, because the weights add up to $1$.
:::

This holds with negative weights as well. Now change the words of the definition, one at a time.

| If the weights … | one gets |
| --- | --- |
| add up to $0$ | a shift: “how much later was she born?”, $y - x$ |
| add up to something else | a point that depends on the origin, as with $x + y$, if there is more than one point |
| are real and must not be negative | the mixtures: a segment in place of a line, a full triangle in place of the plane |
| are all equal | the usual mean. In the field with two elements it exists only for an odd number of points |

::drills rules

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write tetrahedron proof | Seven lines through one point
Take four points $A, B, C, D$ in space that do not lie in one plane. Join each of them to the point where the medians of the opposite triangle meet. Then join the midpoints of opposite edges: of $AB$ and $CD$, of $AC$ and $BD$, of $AD$ and $BC$. Show that all seven lines go through one point. In which ratio does it divide the seven segments?
+++ hint
Which average treats the four points alike?
+++ hint
Group the four weights $\tfrac14$ in two ways: one and three, or two and two.
+++
Let $S = \tfrac14 A + \tfrac14 B + \tfrac14 C + \tfrac14 D$. Put $B, C, D$ together first. Their average is $M = \tfrac13 B + \tfrac13 C + \tfrac13 D$, the point where the medians of this triangle meet, and it carries the weight $\tfrac34$. So $S = \tfrac14 A + \tfrac34 M$. It lies on the segment from $A$ to $M$, three quarters of the way from $A$. The same holds for the other three corners.

Now put $A$ and $B$ together, and $C$ and $D$: $S = \tfrac12\left(\tfrac12 A + \tfrac12 B\right) + \tfrac12\left(\tfrac12 C + \tfrac12 D\right)$. So $S$ is the midpoint of the segment between the two midpoints. The same holds for the other two pairs.
:::

:::write stays proof | A point that does not move
An affine map $f$ of the plane satisfies $f(f(P)) = P$ for all points $P$. Show that $f(S) = S$ for some point $S$. What do you need if $f(f(f(P))) = P$ for all $P$? And if the coordinates come from the field with two elements, in which $1 + 1 = 0$: is there still always a point that stays?
+++ hint
Take any $P$. What does $f$ do to the two points $P$ and $f(P)$?
+++
Let $S = \tfrac12 P + \tfrac12 f(P)$. An affine map respects averages, so $f(S) = \tfrac12 f(P) + \tfrac12 f(f(P)) = \tfrac12 f(P) + \tfrac12 P = S$.

In the second case take $S = \tfrac13 P + \tfrac13 f(P) + \tfrac13 f(f(P))$. The map $f$ carries the three points around in a circle. So one has to be able to divide by $3$.

With two elements the first argument breaks down, since one cannot divide by $2$. And the statement is false there: $f(x, y) = (x + 1, y)$ satisfies $f(f(P)) = P$, and moves every point.
:::

::problem x.geo.affine.midpoints
