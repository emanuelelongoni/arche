---
id: geo.curves.fenchel
status: draft
reading:
  - id: dev.geo.curves.knots.two-full-turns
    says: Count summits instead of angles, and see why a knot needs twice as much.
says: |-
  *Whoever comes home through space with the same direction as at the start has turned by at least one full turn in all.*

  (All turns count with their size, whatever their direction in space. The size of the bend at the place $s$ is $|\gamma''(s)|$.)
needs: 'Curves with length as parameter, and the inner product. For the first proof: the shortest way between two points of a sphere is an arc of a great circle.'
techniques:
  - name: Look at the curve of the directions
    says: 'The directions $\gamma''(s)$ form a curve on the unit sphere. Its length is the total bending, and that $\gamma$ closes is a condition on where this curve can lie.'
  - name: Turn a half and close it up
    says: 'If a curve on the sphere meets the edge of a half sphere, turn a part of it by $180^\circ$. One gets a way between two opposite points, and this is long.'
  - name: Integrate the length by parts
    says: 'Write the length as $\int\langle T, T\rangle$. By parts the place takes the part of one $T$, and the bending that of the other one.'
neighbours:
  same:
    items:
      - atom: geo.roads.summits
        name: For polygons
        says: 'The sum of the outer angles is $2\pi$ times the mean number of summits. So it is at least $2\pi$.'
  stronger:
    items:
      - atom: geo.roads.knot
        name: Knotted polygons
        says: 'A knotted polygon needs at least $4\pi$.'
  weaker:
    items:
      - atom: geo.curves.rotation-index
        name: In the plane
        says: 'There even the sum with signs is $\pm2\pi$, if the curve has no crossings.'
  elsewhere:
    items:
      - atom: geo.curves.crofton
        name: Counting instead of measuring
        how: a length is a mean of numbers
        says: 'The length of a curve in the plane is found by counting its common points with all lines.'
  confused:
    items:
      - atom: geo.roads.false-costly
        name: Much bending, so a knot?
        says: 'No. A curve in the plane can bend as much as one likes.'
  next:
    items:
      - atom: geo.curves.frenet
        name: The second record
        says: 'In space a curve also leaves its plane, and one more number tells how fast.'
---

## The directions on a sphere

:::note
![directions-on-a-sphere]
*The directions of a closed way in space.* They form a closed curve on the sphere. It cannot keep to one half.
:::

An aeroplane takes off, flies a closed way through the air and comes back to the start in the same direction. At each moment write down only its direction, as a point of the unit sphere. When the plane is back, this point has run through a closed curve $T(s) = \gamma'(s)$.

:::pause
What is the length of this curve? And can it lie completely in the northern half of the sphere, without its edge?
+++
The length is $\int|T'(s)|\,ds = \int|\gamma''(s)|\,ds$, the total bending. If all directions pointed upwards, the plane would climb all the time and could not be back at its height. *So the curve of the directions lies in no open half sphere,* however one places it.
:::

So the theorem is one about curves on the sphere: *a closed curve that is shorter than a great circle lies in an open half sphere.* Put both together, and the total bending is at least $2\pi$.

::drills sphere

## Two proofs

**With a half sphere.** Let a closed curve on the sphere have a length less than $2\pi$. Take two points $P$ and $Q$ that halve it, and let $m$ be the middle between them on the sphere. If the curve met the edge of the half sphere around $m$ in a point $E$, turn one part of the arc by $180^\circ$ about the axis through $m$. This exchanges $P$ and $Q$ and carries $E$ to the opposite point $-E$. So one gets a way from $E$ to $-E$ that is only as long as half of the curve, less than $\pi$. There is no such way.

**With summits.** Fix a direction $e$ and look at the heights along the curve. There is a highest and a lowest place, and at both of them $T$ is perpendicular to $e$. So every great circle meets the curve of the directions at least twice. A curve on the sphere that is met by almost every great circle at least twice has at least the length $2\pi$, because the length is $\pi$ times the mean number of common points. For polygons this is the count of the summits and valleys.

| | With a half sphere | With summits |
|---|---|---|
| What one uses of the sphere | the shortest ways | areas |
| Where "closed" enters | the mean of the directions is $0$ | there is a highest and a lowest place |
| What the proof gives besides | when a curve lies in a half sphere | an exact formula for the total bending |
| For knots | nothing | each knot needs two summits, so $4\pi$ |

## A long rope in a small ball

Everybody knows it from a drawer: a long cable in a small space must bend a lot. How much?

:::claim ball | Long and in a small space
A closed curve of length $L$, with two continuous derivatives and the same direction at the start and at the end, lies in a ball of radius $r$. Then its total bending is at least $\frac Lr$.
+++
Let the centre of the ball be $0$ and $T = \gamma'$. As $\langle T, T\rangle = 1$, integrate by parts:
$$L = \int_0^L\langle\gamma', T\rangle\,ds = -\int_0^L\langle\gamma, T'\rangle\,ds .$$
There are no terms at the ends, because $\gamma$ and $T$ are the same there. And $-\langle\gamma, T'\rangle \le |\gamma||T'| \le r|T'|$. So $L \le r\int|T'|\,ds$.
:::

For a circle of radius $r$ equality holds, also if it is run through many times. The theorem of Fenchel is better for short curves, and this one for long ones. *Neither contains the other.*

::drills ball

## Which curves need only one turn?

A closed curve in a plane without crossings that never bends to the right has exactly the total bending $2\pi$, by the [theorem on the turning tangent](/atom/geo.curves.rotation-index). Fenchel also proved the converse: *there are no others.* So a closed curve that leaves its plane, be it ever so little, needs more. This page does not prove it.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-return proof | Not even almost
A curve in space of length $L$ has the direction $T(s)$, and its total bending is less than $\pi$. Show that it is not closed, even if start and end may have different directions.
+++ hint
Halve the curve of the directions, and look at the direction in the middle.
+++
Let $m$ be the direction at the place that halves the total bending. Every other direction $T(s)$ is reached from $m$ by a way on the sphere with less than $\frac\pi2$ of length. So the angle between $m$ and $T(s)$ is less than $\frac\pi2$, and $\langle T(s), m\rangle > 0$ for all $s$. So $\langle\gamma(L) - \gamma(0), m\rangle = \int_0^L\langle T, m\rangle\,ds > 0$, and the end is not the start.

*So a closed way with a corner at the start still needs at least half a turn on the way.* A thin drop comes as close to this as one likes.
:::

:::write halves proof | Two equal halves of a ball
A closed curve on the unit sphere without crossings divides it into two parts of the same area. Show that it has at least the length $2\pi$.
+++ hint
Suppose it is shorter. Where does it lie then?
+++
Suppose it is shorter than $2\pi$. By the first proof it lies in an open half sphere. The closed other half, with a little more around it, contains no point of the curve and is connected. So it lies in one of the two parts. This part has more area than a half sphere, a contradiction to equal areas. *So the seam of a tennis ball, which divides it into two equal parts, is at least as long as the equator.*
:::

:::write sphere-triangle proof | Three directions
Let $a, b, c$ be three unit vectors in space, and let $\alpha, \beta, \gamma$ be the angles between them in pairs.

(a) Show that $\alpha + \beta + \gamma \le 2\pi$.

(b) When does equality hold?
+++ hint
Look at a triangle in space whose sides have these directions, if there is one. If not, use the angles with $-c$.
+++
(a) Let $\alpha$ be the angle between $b$ and $c$, $\beta$ that between $c$ and $a$, and $\gamma$ that between $a$ and $b$. The angle between $a$ and $-c$ is $\pi - \beta$, and that between $-c$ and $b$ is $\pi - \alpha$. On the sphere the way from $a$ over $-c$ to $b$ is not shorter than the shortest one from $a$ to $b$. So $\gamma \le (\pi - \beta) + (\pi - \alpha)$.

(b) Equality holds exactly if $-c$ lies on a shortest way from $a$ to $b$. Then the three vectors lie in a plane, and no open half plane contains them all. *This is the case of a flat triangle:* its three directions have the outer angles as angles between them, and these add up to $2\pi$.
:::
