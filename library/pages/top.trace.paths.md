---
id: top.trace.paths
status: draft
reading:
- id: dev.top.connected.countable-holes.more-routes-than-holes
  says: How one finds a path when obstacles lie everywhere, and why a space that can be crossed by paths is in one piece.
- id: dev.top.connected.building.no-first-step
  says: A space in one piece in which one cannot walk from one part to the other, and how to prove that there is no path.
- id: dev.top.connected.components.people-who-never-meet
  says: The pieces of a space, made with paths and made with colours, and when they are the same.
says: |-
  A *path* from $x$ to $y$ in a space $X$ is a continuous map $\gamma : [0, 1] \to X$ with $\gamma(0) = x$ and $\gamma(1) = y$.

  The space $X$ is **path connected** if for any two points $x$ and $y$ of $X$ there is a path from $x$ to $y$.
needs: What a [continuous map](/atom/top.limits.continuity) between spaces is. In $\mathbb R^n$ a path is given by $n$ continuous
  functions of the time $t$, one for each coordinate.
techniques:
- name: Walk straight, where it is allowed
  says: In a convex set, such as a disc or a half plane, the segment $t \mapsto (1 - t) x + t y$ is a path. For matrices and
    polynomials think of the entries or coefficients as coordinates.
- name: Go through one meeting place
  says: It is enough to find a path from every point to one fixed point. To get from $x$ to $y$, go from $x$ to this point,
    and then the path from $y$ backwards.
- atom: top.connected.countable-holes
  name: Offer more routes than there are obstacles
  says: If uncountably many paths meet only at their ends, countably many obstacles cannot spoil them all.
- name: Watch a number that cannot change
  says: To show that there is *no* path from $x$ to $y$, find a continuous function whose values cannot get from its value
    at $x$ to its value at $y$, for example one that is nowhere $0$ and has different signs at $x$ and $y$.
neighbours:
  stronger:
    items:
    - atom: top.connected.in-one-piece
      name: Connected
      more: top.trace.forward
      says: 'Every path connected space with at least one point is connected. The converse fails: a curve that swings faster
        and faster together with the wall that it approaches is in one piece, and [no path leads from the wall to the curve](/atom/top.trace.obstruction).'
  same:
    items:
    - atom: top.connected.components
      name: Connected, for open sets of $\mathbb R^n$
      says: For a nonempty open part of $\mathbb R^n$ the two properties are the same. More generally this holds if every
        point has a path connected neighbourhood.
  elsewhere:
    items:
    - atom: comb.graphs.graph
      name: A connected graph
      how: the same, if one draws the graph as a space
      says: From each vertex one can go to each other one along edges. If one draws the graph as a space of points and segments,
        a path in the space gives a way along the edges, and the other way round.
    - name: Homotopic maps
      how: a path whose points are maps
      says: A homotopy from $f$ to $g$ is a continuous change of one map into the other. For maps from a compact Hausdorff
        space it is a path in the space of all these maps.
  confused:
    items:
    - name: Many small steps
      says: Among the fractions one can go from $0$ to $1$ in steps as short as one likes. But no path leads from $0$ to $1$
        there, because on the way it would have to take every value between, and $\frac{1}{\sqrt 2}$ is missing.
    - name: A path without repetition
      says: A path may stand still, turn round and cross itself. If a path from $x$ to $y$ exists in a Hausdorff space and
        $x \ne y$, there is also one that is one-to-one, but this is a theorem and no part of the definition.
  next:
    items:
    - name: Loops
      says: In a path connected space one can compare the loops at two different points, by walking from one to the other
        and back.
---

## Can the sofa be turned round?

A sofa stands in a narrow corridor and faces the window. It should face the door. The corridor is longer than the sofa, and still it may be that nobody can do it. Then one says "you cannot get from here to there".

What does this sentence mean? The sofa *could* stand the other way round. One might take it apart and build it up again. What is impossible is a *movement*. To say it exactly, one needs three things.

First, a space. Its points are not places in the room, but positions of the sofa: where its centre is, and in which direction it faces, so two numbers and an angle. Only those positions belong to the space in which the sofa does not cut into a wall. Second, two points $x$ and $y$ of this space, the position now and the one that we want. Third, a way. At each moment $t$ from $0$ to $1$ the sofa has a position $\gamma(t)$, and it must not jump. So $\gamma$ is a continuous map from $[0, 1]$ to the space of positions, with $\gamma(0) = x$ and $\gamma(1) = y$.

The sofa can be turned round if there is such a map. In a wide room the space of positions is path connected. In a corridor it falls apart, though it has positions of both kinds.

So whoever asks "can one get there?" has to say in which space. The room is path connected, but this is no help for the sofa.

## The same thing in several places

| The points | A path | Path connected? |
| --- | --- | --- |
| the points of a disc | a walk | yes, straight ahead |
| the points of the plane without one line | a walk that does not touch the line | no |
| the positions of a sofa in a corridor | a movement | it depends on the corridor |
| the real $n \times n$ matrices, for $n \ge 1$ | a gradual change of all entries | yes, straight ahead |
| those with a determinant that is not $0$ | the same, and at no time is the determinant $0$ | no |
| the polynomials $x^2 + bx + c$ with two different complex roots, $b$ and $c$ real | a gradual change of $b$ and $c$ during which the roots stay different | no: two real roots, or none |
| the same with complex $b$ and $c$ | the same | yes |

In the last line one can move the two roots, as two people in a plane who must not meet. In the line before, $b^2 - 4c$ is a real number that is nowhere $0$.

::drills find-paths

## The move it allows

*Carry something along the path.* Let $\gamma$ be a path from $x$ to $y$ in $X$, and let $f$ be a continuous real function on $X$. Then $f(\gamma(t))$ is a continuous function of the time $t$. So whatever we know about functions of one variable can be used, however complicated the space is.

Here is an example. Let $f$ be continuous and nowhere $0$ on a path connected space. Then $f$ has the same sign everywhere. For if $f(x) < 0 < f(y)$, go from $x$ to $y$ along a path. On the way [the value $0$ is taken](/atom/ana.cont.intermediate).

Often this is used in the other direction. Two real matrices $A$ and $B$ are given with $\det A = 1$ and $\det B = -1$. Can one change $A$ gradually into $B$ so that at every time the matrix has an inverse? No. The determinant would have to change from $1$ to $-1$ without being $0$.

:::pause
The matrix $\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ has the determinant $1$. Straight on from it to $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ one meets the matrix $0$. Is there another way, on which every matrix has an inverse?
+++
Yes. Turn the plane. The rotation through the angle $\varphi$ has determinant $1$, and $\varphi$ goes from $180$ degrees down to $0$.
:::

::drills use-paths

## Why this is the right definition

The definition says "a continuous map from $[0, 1]$", and each word has its reason.

- *From an interval.* The time has no gaps. With the fractions from $0$ to $1$ as time one could jump at $\frac{1}{\sqrt 2}$, for this number is missing among them.
- *Continuous.* Without this word any two points are joined, by standing at $x$ and then being at $y$.
- *With both ends.* A walk that only comes nearer and nearer to $y$ does not count. If one allowed it, one could get to the wall along the curve $y = \sin \frac1x$, or rather, one would come near to all its points and arrive at none.

And the definition fits together with itself. One can stand still, go back, and go on. So "there is a path from $x$ to $y$" is an equivalence relation, and every space is divided into its *path components*. The space is path connected if there is at most one.

:::note
*The empty space.* By the definition above it is path connected, since there are no two points that would need a path. Whoever wants "in one piece" to mean exactly one piece asks for at least one point.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write star proof | Seen from one point
A part $S$ of the plane contains a point $p$ such that for every point $x$ of $S$ the segment from $p$ to $x$ lies in $S$. Show that $S$ is path connected. Give an example that is not convex. Is every path connected part of the plane of this kind?
+++ hint
Where can everybody meet?
+++
Let $x$ and $y$ be in $S$. Go straight from $x$ to $p$ and then straight from $p$ to $y$. Both segments lie in $S$.

The union of the two axes is an example, with $p = (0, 0)$. It is not convex, for it contains $(1, 0)$ and $(0, 1)$ but not the point halfway.

A circle is path connected and not of this kind, since the segment between two different points of it leaves it.
:::

:::write quadratics proof | Two roots that must not meet
Let $P$ consist of all pairs $(b, c)$ of complex numbers such that $x^2 + bx + c$ has two different roots. Show that $P$ is path connected. Then let $b$ and $c$ be real, and show that the space of these pairs has exactly two path components.
+++ hint
Move the roots, not the coefficients.
+++ hint
In the real case look at $b^2 - 4c$.
+++
If the roots are $r$ and $s$, then $b = -(r + s)$ and $c = rs$. These depend continuously on $r$ and $s$. Let two polynomials be given, with the roots $r \ne s$ and $r' \ne s'$. Choose two different numbers $u$ and $v$ that are different from all four. Move the first root from $r$ to $u$ while the second waits at $s$. One can walk around $s$, and it is not in the way at the ends. Then move the second from $s$ to $v$ while the first waits at $u$. In the same way one gets from $r', s'$ to $u, v$. So any two points of $P$ are joined by a path.

For real $b$ and $c$ the two roots are different exactly if $b^2 - 4c \ne 0$. This is continuous and takes both signs. So there are at least two path components. The points with $b^2 - 4c > 0$ are those below the parabola $c = \frac{b^2}4$. Let two of them be given, and choose $c_0 < 0$ below both. Go from each straight down to the height $c_0$, and there sideways. The line $c = c_0$ lies below the parabola. So they form one path component. The points with $b^2 - 4c < 0$ lie above the parabola. Let two of them be given, and choose $c_0$ greater than both values of $c$ and both values of $\frac{b^2}4$. Go from each straight up to the height $c_0$, and there sideways. So they form one too.
:::
