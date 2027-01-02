---
id: dev.top.coverings.universal.map-of-walks
title: Can one unfold a space until no loop is left?
status: draft
commission: the reading "is-there-a-largest" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.universal.map-of-walks/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

In a computer game whoever leaves the screen on the right comes back on the left, and whoever leaves it at the top comes back at the bottom. You want to draw a map of this world on which you never return to an old place, *unless your way there can be pulled together*. So the same place of the game appears many times [on the map][^screens].

[^screens]: ![screens]
  Many screens side by side. The marked places are all the same place of the game. Two walks lead from the first one to others.

:::write guess line | A rule for the map
Which places of the map are the same, and which are different? Give a rule that uses only walks in the game. Then try your rule in a world of two ring roads that touch at one place.
:::

## Counting is not enough

A first rule, for walks that begin and end inside the screen, meet its border only finitely often, cross it each time and never pass a corner: count how often one has left the screen on the right, less the number of times on the left. In the same way count top and bottom. A place of the map is a place of the game together with these two numbers. For the game this is right. The map is the plane, laid out with screens, and the two numbers say in which screen one is. (For any other walk follow it in the plane and look in which screen it ends. There a screen consists of the points $(x, y)$ with $i \le x < i + 1$ and $j \le y < j + 1$, for integers $i$ and $j$, so each point belongs to exactly one.) It is [the covering of the torus by the plane](/read/dev.top.sheets.rotations.belt).

Now two ring roads that touch at the place $x$. Let $a$ be one round on the first road, and $b$ one on the second.

:::pause
Count rounds on each road, with signs. Which two walks does this rule confuse, although neither can be deformed into the other?
+++
For example $ab$ and $ba$. Both have the counts $(1, 1)$. But [they are not homotopic](/read/dev.top.turns.two-nails.picture-on-two-nails), not even in the plane without two points, one inside each ring.
:::

So these two counts do not tell the places of the map apart. *Let the place remember the walk itself*, up to deformation with fixed ends.

## A place together with a way to it

Fix a place $x_0$. We define: **a point of the map is a class $[\gamma]$ of walks that begin at $x_0$**. Two walks count as one if they have the same end and can be deformed into each other with fixed ends. The place of the game that belongs to $[\gamma]$ is the end of $\gamma$.

Which points of the map are neighbours? Those whose walks differ only by a small step at the end. Let $U$ be a small open set around the end of $\gamma$ in which any two points are joined by a path. The neighbourhood of $[\gamma]$ over $U$ consists of all classes $[\gamma \cdot \eta]$ with a walk $\eta$ in $U$. We want it to be [a copy of $U$][^copy].

[^copy]: ![copy]
  A small neighbourhood of a place, and above it its copies, one for each way of getting there.

:::pause
For this it must not matter which small walk $\eta$ in $U$ one takes to a given place of $U$. What does one have to require of $U$?
+++
Every place of $U$ can be reached, since the points of $U$ are joined by paths in $U$. Two walks $\eta$ and $\eta'$ in $U$ with the same end give the same class exactly if the loop "out along $\eta$ and back along $\eta'$" can be pulled to a point. So this holds for all places of $U$ exactly if *every loop in $U$ can be pulled to a point*. It is enough that this can be done in the whole space. In a locally path connected space whose points all have such a neighbourhood, there are arbitrarily small open sets $U$ of this kind around each point. The neighbourhoods over them say which sets of the map are open, and each of them is then a copy of its $U$.
:::

:::atom top.coverings.universal | The unfolded space
Let $X$ be path connected, locally path connected and not empty. Let every point have a neighbourhood $U$ such that every loop in $U$ [can be pulled to a point in $X$][^whole]. Then there is a covering of $X$ by a nonempty simply connected space $\tilde X$. It is called the *universal covering*.

Conversely, if a path connected and locally path connected space has a covering by a nonempty simply connected space, every point has such a neighbourhood.
:::

[^whole]: ![tent]
  In $X$, not in $U$. Put a tent over a space, that is, join all its points with one new point. Every loop can then be pulled over the top of the tent, even if it cannot be pulled together near the ground.

::live top-coverings/ring-roads

## Why no loop is left

The rule was made for this. Let somebody walk in the game along $\gamma$, from $x_0$. Where are they on the map, if they begin there at the class of standing still? At each moment at the point that belongs to the walk so far. *The place on the map is the class of the walk so far.* So the lift of $\gamma$ ends at $[\gamma]$.

:::pause
Let the way on the map be closed. Why can it be pulled to a point?
+++
It begins at the class of standing still, and it ends at $[\gamma]$. If it is closed, $[\gamma]$ is the class of standing still. So $\gamma$ can be pulled to a point in the game. This deformation can be lifted to the map, and it pulls the way on the map to a point.
:::

This is the whole proof that $\tilde X$ is simply connected. Its points are joined by paths, for the way along $\gamma$ leads to $[\gamma]$.

For the two ring roads the map looks as follows. *At each crossing four roads go off*: forwards and backwards along $a$, and forwards and backwards along $b$. Take ways that consist of finitely many whole rounds. If one never turns back at once, one never comes to an old crossing. So such a way without turns back never closes, unless it is empty. And every closed way of this kind can be shortened, turn by turn, to standing still. The map is a tree, and [why this is so](/read/dev.top.coverings.graph-free.spider-on-a-cube) is another story.

::drills map-of-walks

## Does every space have such a map?

:::atom top.sheets.false-universal | Is it true?
"Every path connected and locally path connected space that is not empty has a covering by a nonempty simply connected space."
:::

Take in the plane [all rings][^rings] with the centres $(\frac1n, 0)$ and the radii $\frac1n$, for $n = 1, 2, 3, \dots$ They all touch at $0$, and they shrink towards it. Every neighbourhood of $0$ contains whole rings.

[^rings]: ![rings]
  Rings that shrink to a point. Each disc around the common point contains all rings from some number on.

:::pause
Why can one round on the $n$-th ring not be pulled to a point, although there are infinitely many other rings that one may use?
+++
*Press all other rings to the point $0$.* This is a continuous map of the whole space to the $n$-th ring, and it leaves this ring as it is. It would carry a deformation in the space to one on the ring. But on a ring one round cannot be pulled to a point.
:::

So $0$ has no good neighbourhood, and there is no simply connected covering. Here the space above must not be empty. Why is the good neighbourhood necessary? Suppose that there is such a covering. Paths can be lifted from a point above, so there is a point over $0$ too. Take a neighbourhood $U$ of $0$ that is evenly covered, and the sheet over $U$ that contains this point. A loop in $U$ has a closed lift in this sheet. Above it can be pulled to a point. The image of this deformation pulls the loop in $U$ to a point.

:::pause
The rule with the classes of walks still makes sense for this space. Where does the construction break?
+++
At the neighbourhoods. Walks that end near each other should be neighbours if they differ by a small walk. Near $0$ a small walk may go around a small ring. This is a small step on the ground and *an essential change of the class*. Take any neighbourhood $U$ of $0$. It contains a whole ring $C_n$, if $n$ is large. Standing still at $0$ and one round on $C_n$ are different classes over the same place, and both lie in the neighbourhood over $U$ of the class of standing still. So for no $U$ is this neighbourhood a copy of $U$.
:::

:::recall guess
This was your rule. Compare it: a place of the map is a place of the game, together with a way to it, up to deformation.
:::

::drills small-loops

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The points of the unfolded space are the walks from a fixed place, up to deformation with fixed ends.
- Begin above at the class of standing still. While one walks below, the place above is the class of the walk so far. So this way above is closed only if the walk below can be pulled to a point.
- For a torus this gives a plane of screens. For two rings that touch it gives a map on which four roads go off at each crossing.
- For a nonempty path connected and locally path connected space it works exactly if every place has a neighbourhood whose loops can be pulled to a point in the whole space.
- Rings that shrink to a point do not allow such a map.
:::

## Problems

:::write cone proof | A tent over shrinking rings
Let $H$ be the union of the rings with the centres $(\frac1m, 0)$ and the radii $\frac1m$, $m \ge 1$. Let $Z$ be the space that one gets from $H \times [0, 1]$ by gluing all points $(x, 1)$ to one point, the tip.

(a) Show that $Z$ is simply connected. Conclude that every point of $Z$ has a neighbourhood whose loops can be pulled to a point in $Z$.

(b) Show that the point $(0, 0)$ of $Z$, on the ground where all rings touch, has a neighbourhood $N$ such that no neighbourhood of this point inside $N$ is simply connected.

(c) How many coverings with a nonempty path connected space above has $Z$, up to isomorphism?
+++ hint
For (a), let everything move up to the tip.
+++ hint
For (b), take the lower half of the tent for $N$ and look straight down.
+++
(a) Let $h_t(x, u) = (x, u + t (1 - u))$. For $t = 0$ this is the identity, and for $t = 1$ every point is at the tip. The tip does not move. This is continuous on $H \times [0, 1] \times [0, 1]$, and it respects the gluing. *It passes to $Z \times [0, 1]$.* First, $H$ is compact: in a covering of $H$ by open sets the one that contains $0$ contains all rings except finitely many, and these are compact. Second, $Z$ is a Hausdorff space: the map $(x, u) \mapsto ((1 - u) x, u)$ gives a continuous injective map from $Z$ to $\mathbb R^3$. So the map from the compact space $H \times [0, 1] \times [0, 1]$ onto the Hausdorff space $Z \times [0, 1]$ sends closed sets to closed sets, and a set there is closed if its inverse image is. So the tip is a deformation retract of $Z$, and $Z$ is [simply connected](/read/dev.top.turns.moebius-rim.which-strip). For every point one can take $Z$ itself as the neighbourhood.

(b) Let $N$ consist of all points $(x, u)$ with $u < \frac12$. It is open. Let $M$ be a neighbourhood of $(0, 0)$ inside $N$. It contains all $(x, 0)$ with $|x| < r$ for some $r > 0$, so a whole ring $C_m \times \{0\}$ with $\frac2m < r$. Let $\alpha$ run once around this ring. The map $(x, u) \mapsto x$ from $N$ to $H$ is continuous. If $\alpha$ could be pulled to a point in $M$, its image could be pulled to a point in $H$. But one round on the $m$-th ring cannot, as we have seen.

(c) *One*, the identity of $Z$. The number of sheets is the index of a subgroup of the group of loops of $Z$. This group has only one element, so there is one sheet. A covering with one sheet is a homeomorphism.
:::

:::write two-rules proof | When is counting enough?
Let $T$ be the torus, the plane modulo shifts by pairs of whole numbers, and $x_0$ the image of $(0, 0)$.

(a) Show that two walks in $T$ from $x_0$ with the same end are homotopic with fixed ends exactly if their lifts from $(0, 0)$ to the plane have the same end. So the classes of walks correspond to the points of the plane.

(b) On two rings that touch at $x_0$ give infinitely many walks from $x_0$ to $x_0$ with the counts $(0, 0)$ such that no two of them are homotopic. You may use that the group of loops there is free on $a$ and $b$, that is, that different reduced words in $a$, $b$ and their inverses belong to different classes.
+++ hint
For (a), any two paths in the plane with the same ends are homotopic.
+++
(a) If the walks are homotopic with fixed ends, the deformation can be lifted, and both lifts from $(0, 0)$ end at the same point. Conversely let the lifts have the same end. In the plane they are homotopic with fixed ends, by averages. The image of this homotopy in $T$ is a homotopy between the walks. Every point of the plane is the end of a path from $(0, 0)$, so all points occur.

(b) Take $w_n = a^n \, b \, a^{-n} \, b^{-1}$ for $n = 1, 2, 3, \dots$ On each road the rounds add up to $0$. These words are reduced, since no letter stands next to its inverse, and they are different because their lengths $2n + 2$ are different. So their classes are different.
:::

:::write memory proof | From memory
Let $p$ from $\tilde X$ to $X$ be a covering with a simply connected space $\tilde X$, and $p(e) = x_0$. Show that $[\gamma] \mapsto$ (end of the lift of $\gamma$ from $e$) is a bijection from the classes of paths in $X$ that begin at $x_0$ to the points of $\tilde X$. So the points of a simply connected covering are walks, whether one defines them so or not.
+++ hint
For surjectivity use that $\tilde X$ is path connected, and for injectivity that its loops can be pulled to a point.
+++
The end of the lift depends only on the class, because homotopies with fixed ends can be lifted.

*Surjective.* Let $u \in \tilde X$. There is a path $\alpha$ from $e$ to $u$. It is the lift from $e$ of $\gamma = p \circ \alpha$. So the class of $\gamma$ goes to $u$.

*Injective.* Let the lifts $\alpha$ and $\beta$ of $\gamma$ and $\delta$ from $e$ have the same end. The loop $\alpha \cdot \overline\beta$ can be pulled to $e$ in $\tilde X$. So $\alpha$ is homotopic to $\alpha \cdot (\overline\beta \cdot \beta)$, which is $(\alpha \cdot \overline\beta) \cdot \beta$ up to homotopy, and this is homotopic to $\beta$. Following this homotopy by $p$ gives a homotopy with fixed ends from $\gamma$ to $\delta$.
:::
