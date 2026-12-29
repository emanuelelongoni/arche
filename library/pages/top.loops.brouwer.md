---
id: top.loops.brouwer
status: draft
reading:
- id: dev.top.turns.zero-inside.dog-at-the-tree
  says: From a dog on a leash to roots, to a drum that cannot be pulled to its rim, and to this theorem.
says: |-
  Let $D$ be the closed unit disc in the plane. Every continuous map $f$ from $D$ to $D$ has a **fixed point**: there is a point $x$ in $D$ with $f(x) = x$.

  The same holds for every space that is homeomorphic to $D$, for example a square or a triangle with its inside. It also holds for closed balls of every dimension, but this needs other tools.
needs: '[A disc cannot be mapped to its rim](/atom/top.loops.no-retraction) such that the rim stays fixed. This follows from
  the [number of turns](/atom/top.loops.degree). The proofs with colours need no turns. They need a counting argument on a
  [triangle](/atom/top.loops.three-colours) or on a [board](/atom/top.second-proofs.hex), and a passage to a limit, or that
  a continuous map on a square is [uniformly continuous](/atom/top.compact.heine-cantor).'
techniques:
- atom: top.loops.brouwer.proof-by-retraction
  name: Draw a ray
  says: If $f(x) \ne x$ everywhere, the ray from $f(x)$ through $x$ defines a map to the rim that leaves the rim fixed.
- atom: top.loops.brouwer.proof-by-coloured-triangles
  name: Colour by the direction of the motion
  says: Name for each point a direction in which it does not move forwards. Find three colours close together, and pass to
    the limit.
- name: Turn an equation into a fixed point
  says: To solve $g(x) = 0$, look for a map with $f(x) = x$ exactly if $g(x) = 0$, for example $f(x) = x - g(x)$. Then check
    that $f$ sends some disc into itself.
neighbours:
  same:
    items:
    - atom: top.loops.no-retraction
      name: No map to the rim
      says: Each of the two theorems follows from the other in a few lines.
    - atom: top.second-proofs.hex
      name: Hex cannot end in a draw
      says: On every coloured board one of the players has a path. From this one gets the theorem for the square.
  weaker:
    items:
    - name: One dimension
      says: A continuous map of $[0, 1]$ to itself has a fixed point, for $f(x) - x$ is $\ge 0$ at $0$ and $\le 0$ at $1$.
  elsewhere:
    items:
    - atom: ana.contract.banach
      name: Contracting maps
      how: more is assumed, and much more follows
      says: If $f$ makes all distances smaller by a fixed factor, there is exactly one fixed point, and repeated application
        finds it. The space need only be complete and nonempty.
    - atom: top.loops.perron
      name: Matrices with positive entries
      how: a use in linear algebra
      says: Such a matrix has an eigenvector with positive entries. Normalise the vectors, and take a fixed point.
    - name: Games
      how: a use in economics
      says: Nash used fixed points in every dimension to show that each finite game has a point of balance in mixed strategies.
  confused:
    items:
    - name: A method to find the point
      says: The theorem gives no way to find it. Applying $f$ again and again may go around for ever, as for a rotation by
        a third of a turn from a point that is not the centre.
    - name: Homeomorphisms of the circle or of the sphere
      says: A rotation of the circle has no fixed point, and $x \mapsto -x$ has none on the sphere. The disc has no hole and
        a rim.
  next:
    items:
    - atom: top.loops.borsuk-ulam
      name: Two equally warm places
      says: The next theorem of this kind, for the surface of a ball.
    - atom: top.loops.degree
      name: Many fixed points
      says: A map of the circle of degree $n$ has at least $|n - 1|$ fixed points.
---

## A first use

Lay a map of a city on the ground somewhere in this city. *Then some point of the map lies exactly on the place that it shows.* For the city send each place to the place under its picture. This is a continuous map of the city to itself. If the city has the form of a disc, the theorem applies. For a flat map one does not need it: the map makes all distances smaller, and there is exactly one such point. But now crumple the paper, without tearing it. The point is still there, and no simple calculation finds it.

:::pause
Stir a cup of coffee gently, and wait until it rests. Look only at the surface, and suppose that every particle of the surface is again on the surface, and that neighbours are still neighbours. What does the theorem say, and what does it not say?
+++
Some particle is again where it was in the beginning. It does not say that this particle has not moved, or that it is the one in the middle, or how to find it.
:::

## Every hypothesis is needed

| Without | a map with no fixed point |
| --- | --- |
| continuity | send everything to a point $a$, and $a$ itself to a point $b \ne a$ |
| the rim | on the open disc, move each point half of the way towards $1$ |
| a bounded set | move the plane by one unit |
| no hole | turn a ring by a quarter turn |
| values in the disc | move the disc so far that it does not meet itself |

::drills must-there-be-one

## How it can be proved

- *By a ray.* If no point is fixed, the ray from $f(x)$ through $x$ leads to a point $r(x)$ of the rim. This $r$ would be continuous, with $r(x) = x$ on the rim. But the rim makes one turn, and a map that extends to the disc makes none.
- *By colours.* Describe the points of a triangle by three numbers with the sum $1$. If a point moves, one of the numbers becomes smaller. Colour the point by it. In each fine division there is a small triangle with all three colours. In the limit it shrinks to a point where no number becomes larger. As the sum stays $1$, none becomes smaller either, and the point stays.
- *By a game.* In a square give each point the colour red if it moves far to the left or right, and blue if it moves far up or down. A chain of one colour from side to side would have to turn back in the middle.

The first proof is the shortest, and the others show how to find a point that *almost* stays: calculate the colours on a fine grid.

:::pause
Why does a point that moves by less than $\frac1{1000}$ not have to be near a fixed point?
+++
The map may move the points of some region very little without fixing any of them, while its fixed point is far away. If $f$ moves every point outside a small disc around its only fixed point by at least $\delta$, then a point that moves less than $\delta$ is near. But one must know $\delta$.
:::

::drills use-a-fixed-point

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write pushed-outwards proof | An equation with a condition on the rim
Let $g$ be a continuous map from the closed disc $D$ to the plane with $x \cdot g(x) \ge 0$ for every point $x$ of the rim. Here $x \cdot y$ is the scalar product. Show that $g(x) = 0$ for some $x$ in $D$.
+++ hint
Suppose that $g$ is never $0$. Then $f(x) = - \frac{g(x)}{|g(x)|}$ maps the disc to its rim.
+++
Suppose that $g(x) \ne 0$ for all $x$. Then $f(x) = - \frac{g(x)}{|g(x)|}$ is a continuous map from $D$ to $D$. By the theorem there is $x$ with $f(x) = x$. Since $|f(x)| = 1$, this $x$ is on the rim. Then $g(x) = -|g(x)| \, x$, so $x \cdot g(x) = -|g(x)| < 0$. This contradicts the condition.
:::

:::write not-moved-far proof | A map that moves little covers the middle
Let $f$ be a continuous map from the closed unit disc $D$ to the plane, and let $|f(x) - x| \le r$ for all $x$ on the rim, with $0 \le r < 1$. Show that $f(D)$ contains every point $q$ with $|q| < 1 - r$. Show that nothing needs to be known about the inside.
+++ hint
How often does $f(x) - q$ turn around $0$ when $x$ goes around the rim? Compare it with $x$.
+++
Let $|q| < 1 - r$. For $x$ on the rim and $0 \le t \le 1$ let $h_t(x) = x + t (f(x) - q - x)$. We have $|f(x) - q - x| \le r + |q| < 1 = |x|$, so $h_t(x) \ne 0$. So the direction of $f(x) - q$ on the rim can be deformed into the direction of $x$, which makes one turn. If $f(x) \ne q$ for all $x$ in $D$, the direction of $f(x) - q$ would be a continuous map from the whole disc to the circle, and it would make no turns on the rim. This is a contradiction. The argument used the values of $f$ only on the rim, apart from continuity.
:::

:::write positive-eigenvector proof | A matrix with positive entries
Let $A$ be a matrix with three rows and three columns whose entries are all positive. Show that $A$ has an eigenvector with positive entries, with a positive eigenvalue.
+++ hint
Look at all vectors with entries $\ge 0$ whose sum is $1$. What figure do they form?
+++
Let $T$ be the set of all $x = (x_1, x_2, x_3)$ with $x_i \ge 0$ and $x_1 + x_2 + x_3 = 1$. It is a triangle with its inside, so it is homeomorphic to the disc. For $x \in T$ all entries of $Ax$ are positive, because some $x_i$ is positive. Let $s(x) > 0$ be their sum. Then $f(x) = \frac{Ax}{s(x)}$ is a continuous map from $T$ to $T$. By the theorem there is $x \in T$ with $f(x) = x$, that is $Ax = s(x) x$. So $x$ is an eigenvector with the eigenvalue $s(x) > 0$. Its entries are those of $\frac{Ax}{s(x)}$, so they are positive.
:::
