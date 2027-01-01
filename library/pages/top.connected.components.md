---
id: top.connected.components
status: draft
reading: dev.top.connected.components.people-who-never-meet
says: |-
  Every point $x$ of a space $X$ lies in a largest connected part of $X$, the *component* of $x$. Two components are equal or disjoint, and each is closed.

  The points that can be reached from $x$ by a path in $X$ form the *path component* of $x$. It lies in the component of $x$.

  If every point of $X$ has a path connected neighbourhood, then the two are the same for every $x$, all components are open, and $X$ is nothing but its components side by side. This holds for every open part of $\mathbb R^n$. In particular every open part of the line is a union of countably many disjoint open intervals.
needs: What it means that a space is [connected](/atom/top.connected.in-one-piece), or in one piece, and what a [path](/atom/top.trace.paths)
  is.
techniques:
- name: Reachable and not reachable
  says: Fix a point, and call a point good if it can be reached. Show that near a good point all points are good, and near
    a bad point all are bad. Then the good points are a whole component. Any other property that spreads in this way, together
    with its absence, holds on the whole component of a point if it holds at this point.
- atom: top.connected.places
  name: Divide by signs, and walk inside
  says: To find the components, divide the space into open parts by the signs of functions that are nowhere $0$. Then show
    that one can walk inside each part. If one can, these parts are the components.
- name: One fraction for each piece
  says: Disjoint nonempty open parts of $\mathbb R^n$ are at most countably many, because each contains a point with rational
    coordinates.
neighbours:
  elsewhere:
    items:
    - atom: grp.actions.orbit
      name: The orbits of a group
      how: 'only alike: both are the classes of an equivalence relation'
      says: Two points belong together if some element of the group carries one to the other. Here a path does. In both cases
        one can stay, go back and go on, and this makes the classes.
    - atom: comb.graphs.graph
      name: The components of a graph
      how: a case of this, if one draws the graph as a space
      says: The classes of vertices that are joined by edges. If one draws the graph as a space, they are the pieces of this
        space.
  confused:
    items:
    - atom: top.connected.false-sum
      name: Pieces that may be painted at will
      says: This holds only if the components are open. For the numbers $0, 1, \frac12, \frac13, \dots$ the components are
        the single points, and [a function that is constant on each of them need not be continuous](/atom/top.connected.false-sum).
    - name: Parts that are open and closed
      says: A component lies in every open and closed set that contains one of its points. But it need not be the intersection
        of these sets, and it need not be open.
  next:
    items:
    - atom: top.connected.places
      name: People who never meet
      says: The space of arrangements of $n$ people on a line has $n!$ components, on a circle $(n - 1)!$, and in the plane
        one.
    - atom: top.connected.group
      name: The piece of the neutral element
      says: In a topological group the component of the neutral element is a closed normal subgroup.
---

## A first use

An open set $U$ of real numbers may look wild. Take all numbers in whose decimal expansion some digit $7$ occurs, without the ends of the stretches. Or put around the first fraction of some list an interval of length $\frac12$, around the second one of length $\frac14$, and so on. Can one say in one sentence what such a set looks like?

Its components are connected parts of the line, so they are [intervals](/atom/top.connected.intervals). They are open, for around each point of $U$ there is an interval inside $U$, and it lies in the component of this point. They have no common points. And each contains a fraction, which no other one contains. So:

*Every open set of real numbers is a union of countably many disjoint open intervals.*

In the plane there is no such sentence. Every open set is still a union of countably many disjoint open connected parts. But of such parts [there are too many kinds][^kinds].

[^kinds]: A disc, a disc without a point, without two points, and so on. No two of these are homeomorphic, and this is only the beginning.

## The two proofs

*The largest connected part.* The connected parts that contain $x$ all share the point $x$. So [their union is connected](/atom/top.connected.building), and it is the largest. If two of these largest parts share a point, their union is connected too, and so each is equal to this union. A connected part stays connected if one adds the points that it touches. So the largest one contains them already, and it is closed.

*Open, if one can walk near each point.* Fix $x$. Call a point good if a path leads to it from $x$. If $W$ is a path connected neighbourhood of $y$, then all points of $W$ are good or all are bad, for inside $W$ one can walk from any point to $y$ and back. So the good points form an open set, and so do the bad ones. The component of $x$ is connected and contains a good point, so it contains no bad one.

:::pause
Where does the second proof fail for the numbers $0, 1, \frac12, \frac13, \dots$?
+++
At the point $0$. Its neighbourhoods contain the numbers $\frac1n$ for all large $n$, and no path leads from $0$ to any of them. So $0$ has no path connected neighbourhood. If $x = 1$, then $0$ is bad, and so is all that is near. If $x = 0$, then $0$ is good, and there are bad points as near as one likes.
:::

::drills pieces

## What the assumption is for

| The space | Its components | Open? |
| --- | --- | --- |
| an open part of $\mathbb R^n$ | open, and one can walk in each | yes |
| finitely many disjoint closed discs | the discs | yes |
| the fractions | the single points | no, not one of them |
| the numbers $0, 1, \frac12, \frac13, \dots$ | the single points | all except $\lbrace 0 \rbrace$ |
| the curve $y = \sin \frac1x$ for $x > 0$ with the points $(0, y)$, $-1 \le y \le 1$ | the whole | yes, but it has two path components |

If there are only finitely many components, they are open without any assumption. Each is closed, and the complement of one is a union of finitely many closed sets. But this says nothing about paths, as the last line shows.

:::note
*A weaker assumption.* That the components are open needs only that every point has a *connected* neighbourhood. The neighbourhood has a common point with the component of its point, so it lies in it. To walk one needs paths.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write homeo proof | Count, and compare
Let $h$ be a homeomorphism from $X$ to $Y$. Show that $h$ carries the components of $X$ to the components of $Y$. Use this to show that the curve of all $(x, y)$ with $y^2 = x^2 (x + 1)$ is not homeomorphic to the line, though both are in one piece.
+++ hint
Draw the curve. It crosses itself at $(0, 0)$. Take this point away.
+++
The image of a component $C$ is connected, so it lies in a component $D$ of $Y$. The inverse map carries $D$ into a connected part of $X$ that contains $C$, so into $C$. Hence $h(C) = D$. So the numbers of components are equal.

The curve consists of all points $(t^2 - 1, t(t^2 - 1))$ with real $t$, so it is connected. The point $(0, 0)$ belongs to $t = 1$ and to $t = -1$, and no other point occurs twice, since $t = \frac yx$ if $x \ne 0$. Without $(0, 0)$ there remain three parts, for $t < -1$, for $-1 < t < 1$ and for $t > 1$. Each is connected. On the curve without $(0, 0)$ the function $t = \frac yx$ is continuous, and so the three parts are open in it. So there are three components. The line without a point has two. If the two spaces were homeomorphic, the line without the image of $(0, 0)$ would have three.
:::

:::write zero-derivative proof | Zero derivative
Let $U$ be an open part of the line, and let $f$ be a differentiable function on $U$ whose derivative is $0$ everywhere. How many values can $f$ have? When is it certainly constant?
+++ hint
What does the mean value theorem say on one interval?
+++
On each component of $U$, which is an open interval, $f$ is constant by the mean value theorem. The components are open, so one may choose the constants freely. Hence $f$ can have as many values as there are components, or fewer, and so at most countably many. It is certainly constant if $U$ is an interval or empty. If $U$ is not empty and not an interval, there are at least two components, and $f$ may take two values.
:::
