---
id: geo.curves.rotation-index
status: draft
reading:
  - id: dev.geo.curves.turn.outer-lane
    says: Why the outer lane of a road around a whole country is only a few metres longer.
  - id: dev.geo.curves.oval.up-once-down-once
    says: What one full turn means for the bends of an oval.
says: |-
  *The direction of a closed curve in the plane without crossings, run through once, makes exactly one full turn.*

  (The curve has a continuous direction everywhere, also where it closes. Whether the turn goes to the left or to the right depends on how the curve is run through.)
needs: 'A direction as a point of the unit circle, and a continuous angle along a path.'
techniques:
  - name: Put a function of two points in place of a derivative
    says: 'A derivative looks at one place. The direction from one place to another also sees whether two places coincide. On the diagonal it becomes the derivative.'
  - name: Change the way and keep the ends
    says: 'A continuous angle on a triangle changes by the same amount along one side as along the two others. Choose the way on which one can see the change.'
  - name: Begin at an extreme point
    says: 'From a lowest point everything lies on one side. So the direction to a moving point cannot go around.'
neighbours:
  same:
    items:
      - atom: geo.roads.lanes
        name: The difference of two lanes
        says: 'The outer lane at the distance $d$ is longer by $2\pi d$, if no bend is too sharp for it. This is the same number of turns, measured with lengths.'
  stronger:
    items:
      - atom: top.intersections.self-intersection
        name: Whitney's formula
        says: 'With crossings the number of turns is $\pm1$ plus a sum of signs, one for each crossing.'
  weaker:
    items:
      - atom: geo.roads.closing
        name: Curves that bend to one side
        says: 'If the curvature is positive everywhere and the direction makes one full turn, one sees from the radii that there are no crossings. This is the opposite direction, for a special kind of curves.'
  elsewhere:
    items:
      - atom: geo.curves.fenchel
        name: Closed curves in space
        how: what is left of the theorem without signs
        says: 'The sizes of all turns together are at least one full turn.'
  confused:
    items:
      - atom: top.intersections.whitney-graustein
        name: One turn, so no crossings?
        says: 'No. A curve can have the number $1$ and many crossings. Every number belongs to many curves, and these can be changed into each other without a kink.'
  next:
    items:
      - atom: geo.curves.convex
        name: Convex curves
        says: 'A closed curve without crossings that never bends to one of the two sides lies on one side of each of its tangents.'
      - atom: geo.curves.four-vertex
        name: Four vertices
        says: 'One full turn is not enough for a curve to close. Unless the curve is a circle, the bends must also grow and fall at least twice.'
---

## The theorem for a walk with corners

:::note
![ear-of-a-polygon]
*A polygon in pieces.* One cuts along diagonals inside until only triangles are left.
:::

Walk once around a building without crossing your own way, and keep the building on your left. At each corner you turn by an angle, to the left counted positive and to the right negative. *Together it is always $360^\circ$*, for an ordinary house and for a castle with a hundred corners.

:::claim polygon | The outer angles of a polygon
Let a polygon without crossings have $n$ corners, and let it be walked around with its inside on the left. Then the outer angles, with their signs, add up to $2\pi$.
+++
Let $\beta$ be the angle inside the polygon at a corner, with $0 < \beta < 2\pi$. The outer angle is $\pi - \beta$, and it is negative if the corner points inwards. So we have to show that the angles inside add up to $(n - 2)\pi$.

For $n = 3$ this is known. For $n > 3$ there is a diagonal inside the polygon. For take a corner $b$ farthest to the left, with the neighbours $a$ and $c$. (If there are several, take the lowest of them.) If the segment from $a$ to $c$ is no inner diagonal, there are corners in the triangle $abc$, other than $a$, $b$, $c$. Among them take one that is farthest from the line $ac$, on the side of $b$. Between it and $b$ no side can pass, since one of its ends would be in the triangle and still farther away. So the segment from $b$ to it is an inner diagonal.

The diagonal cuts the polygon into two with $k$ and $n + 2 - k$ corners, both fewer than $n$. The angles inside add up. By induction the sum is $(k - 2)\pi + (n - k)\pi = (n - 2)\pi$.
:::

::drills corners

## Two proofs

**With pairs of places.** Hopf puts the direction from $\gamma(s)$ to $\gamma(t)$ in place of the tangent. It is continuous on the triangle $s \le t$, because there are no crossings. Its long side gives the tangent, and the two short ones a look from a lowest point, first forwards and then back. Each look turns by half a turn.

**With polygons.** Choose many places on the curve and join them by segments. If they are close enough to each other, this polygon has no crossings, and between two neighbouring places the tangent turns by less than a right angle. So the turns of the tangent and the outer angles have the same sum, and one uses the theorem for polygons.

| | With pairs of places | With polygons |
|---|---|---|
| Where "no crossings" enters | the direction between two places exists | the polygon can be cut into triangles |
| What needs care | the corner of the triangle where start and end meet | that the polygon has no crossings if it is fine enough |
| What is finite in it | nothing | an induction on the number of corners |
| What one gets besides | how a crossing disturbs the count | the sum of the angles of every polygon |

## The strip around a curve

A city has a wall without crossings, of the length $L$, around an area $A$. A path is laid outside all along the wall, everywhere of the width $d$. How large is the area with the path?

:::claim strip | Steiner's formula
Let $\gamma$ be a closed curve of length $L$ without crossings, with two continuous derivatives, that encloses the area $A$ on its left. Let the lane at the distance $d > 0$ on the right have no crossings either, let it enclose the curve, and let no bend be too sharp for it. Then it encloses the area
$$A + Ld + \pi d^2 .$$
+++
Let $\gamma$ be parametrised by arc length. The area is $\frac12\int\det(\gamma, \gamma')\,ds$. The lane is $\gamma - dN$ with the velocity $(1 + d\kappa)T$. As $\det(N, T) = -1$, its area is
$$\frac12\int_0^L(1 + d\kappa)\,\bigl(\det(\gamma, T) + d\bigr)\,ds .$$
Multiply out. The first term gives $A$, the second one $\frac12Ld$. The last one is $\frac12d^2\int\kappa = \frac12d^2 \cdot 2\pi$, by the theorem. For the third one use $\kappa T = -N'$ and integrate by parts: $\int\det(\gamma, \kappa T) = -\int\det(\gamma, N') = \int\det(T, N) = L$. So it is $\frac12dL$.
:::

*The shape of the wall does not matter.* The term $\pi d^2$ is the area of a circle: the bends of the wall, put together, make one full turn. For a polygon that bends to one side one sees it at once: a rectangle at each side, and at the corners pieces of a disc that fit together.

::drills strip

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write tram proof | Bends of ninety degrees
A tram runs on a closed line without crossings. It is made of straight pieces and of bends, and each bend is a quarter of a circle.

(a) Show that the numbers of left bends and of right bends differ by exactly $4$.

(b) Now a bridge is allowed, so the line may cross itself. Which differences are possible?
+++ hint
How far does the direction turn in one bend?
+++
(a) Each left bend turns the direction by $\frac\pi2$ and each right bend by $-\frac\pi2$. The direction is continuous. So the total turn is $\frac\pi2(l - r)$. By the theorem it is $\pm2\pi$, so $l - r = \pm4$.

(b) The direction at the end is that at the beginning, so the total turn is $2\pi m$ with a whole number $m$, and $l - r = 4m$. All values of $m$ occur. For $m \ne 0$ drive $|m|$ times around a square with rounded corners, a little displaced each time. For $m = 0$ take a figure eight. *So with bridges the difference is any multiple of $4$.*
:::

:::write star proof | The tips of a star
On a circle there are $n$ points at equal distances. Join each one with the one that is $k$ places farther to the left, where $1 \le k < \frac n2$ and $n$ and $k$ have no common divisor except $1$. This gives a closed way with $n$ corners.

(a) How often does its direction turn around? (b) Show that the angles at the $n$ tips add up to $(n - 2k)\pi$. What is this for the star with five tips?
+++ hint
All outer angles are equal. How large is the angle between two neighbouring sides, seen from the centre of the circle?
+++
(a) The way is carried to itself by the turn about the centre by $\frac{2\pi k}n$, and this carries each side to the next one. So the direction turns by $\frac{2\pi k}n$ at each corner, to the left and by less than $\pi$. After $n$ corners it has turned by $2\pi k$, so $k$ times around.

(b) The angle at a tip is $\pi$ minus the outer angle. The sum is $n\pi - 2\pi k$. For $n = 5$ and $k = 2$ it is $\pi$. *The five tips of the star have together $180^\circ$, as a triangle.*
:::

:::write left-right proof | How much one must steer
A closed road without crossings is driven once, with its inside on the left. Let $P$ be the sum of all turns to the left, $\int\max(\kappa, 0)\,ds$, and $Q$ the sum of all turns to the right, without its sign.

(a) Show that $P = Q + 2\pi$.

(b) Show that $\int|\kappa|\,ds \ge 2\pi$, and that equality holds exactly if the road never bends to the right.

(c) The road bends to the right somewhere. Can $\int|\kappa|\,ds$ be as close to $2\pi$ as one likes? And as large as one likes?
+++ hint
In (c) make a small dent into a circle, or many.
+++
(a) $\int\kappa\,ds = P - Q$, and by the theorem this is $2\pi$.

(b) $\int|\kappa|\,ds = P + Q = 2\pi + 2Q \ge 2\pi$. Equality means $Q = 0$. As $\kappa$ is continuous, this means $\kappa \ge 0$ everywhere.

(c) Both. A very flat dent has a turn $Q$ as small as one likes. And a wave with many deep dents makes $Q$ as large as one likes. *Only the difference is fixed.*
:::
