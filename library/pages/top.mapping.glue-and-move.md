---
id: top.mapping.glue-and-move
status: draft
reading:
- id: dev.top.mapping.glue-and-move.one-nail
  says: 'Infinitely many loops on one nail: the proof by histories, and what goes wrong if only fractions are moments.'
- id: dev.top.built.quotient-map.the-superfluous-point
  says: What a glued space is, and why maps pass to it.
says: |-
  Let $q : X \to S$ be a quotient map, and let $T$ be a Hausdorff space in which each point has a compact neighbourhood.

  (a) Let $F$ be a function on $S \times T$ with values in any space. If $(x, t) \mapsto F(q(x), t)$ is continuous on $X \times T$, then $F$ is continuous on $S \times T$.

  (b) The map $(x, t) \mapsto (q(x), t)$ from $X \times T$ to $S \times T$ is a quotient map.

  So for $T = [0, 1]$: **a deformation of $X$ that keeps glued points together is a deformation of the glued space.** The theorem goes back to J. H. C. Whitehead. For arbitrary spaces $T$ both statements can fail.
needs: '[Quotient maps](/atom/top.built.quotient) and [maps out of a quotient](/atom/top.built.quotient-map). For the proof,
  [the compact-open topology](/atom/top.mapping.wishes) or the tube lemma.'
techniques:
- name: Deform before you glue
  says: To deform a glued space, write a deformation on the old space, and check only that glued points stay together at each
    moment.
- atom: top.mapping.wishes
  name: Read a film by its histories
  says: A map of two variables is a family of maps in two ways. Choose the way in which the gluing becomes a statement about
    equal values.
- atom: top.family.tube
  name: Collect the points that are good for a whole compact set
  says: The points $s$ with $\lbrace s \rbrace \times K \subseteq V$ form an open set, if $K$ is compact and $V$ is open behind
    the gluing. This is the proof with open sets.
neighbours:
  same:
    items:
    - atom: top.mapping.exponential-homeomorphism
      name: Freezing one variable or the other
      says: If a map of two variables is the same as a continuous family, for each target, the theorem follows in three lines.
  weaker:
    items:
    - atom: top.built.quotient-map
      name: Maps out of a quotient
      says: This is the case in which $T$ is one point. It gives continuity on the glued space at each single moment.
  confused:
    items:
    - atom: top.mapping.false-glue-and-move
      name: May one always glue first?
      says: Not if $T$ is the space of the fractions. The condition on $T$ cannot simply be dropped, and nothing is asked
        of $X$ or $S$.
    - name: A product of two quotient maps
      says: If neither map is the identity, one glues twice. It is enough that in each step the space that stands still is
        a locally compact Hausdorff space. In general a product of two quotient maps need not be one.
  next:
    items:
    - atom: top.homotopy.equivalence
      name: Maps that may be deformed into each other
      says: A deformation, called a homotopy, is a film with a time from $[0, 1]$. On a glued space one gets it from the old
        space.
    - atom: top.built.eg-torus
      name: The torus
      says: The product of two circles is the square with its sides glued.
---

## A first use

Put a tip on a space. Take any space $X$, form the product $X \times [0, 1]$, and glue all points $(x, 0)$ to one point, the *tip*. The glued space is called the *cone* over $X$. Over a circle one gets a disc, with the tip as its centre. Over two points one gets an interval, bent in the middle.

*Each cone can be shrunk to its tip*, whatever the space $X$ is. Let the point $(x, s)$ be at $(x, (1 - t)s)$ at the moment $t$. This is continuous in $x$, $s$ and $t$ together. All points $(x, 0)$ stay where they are, so glued points stay together. By the theorem we have a film on the cone. At the moment $0$ nothing has moved, and at the moment $1$ all points are at the tip.

One need not know what the open sets around the tip look like. For the cone over the whole numbers this would be some work, since each of the infinitely many edges may have its own width there.

:::pause
Why is it not enough to say that at each moment one has a continuous map of the cone into itself?
+++
A deformation has to be continuous in the point and the moment together. Continuity at each moment is the easy theorem about maps out of a quotient. It does not say that near moments give near maps.
:::

## What counts as time

| $T$ | may one glue first? | why |
| --- | --- | --- |
| $[0, 1]$, or the line | yes | each point has a compact interval around it |
| the whole numbers, or any space in which all sets are open | yes | a single point is a compact neighbourhood |
| a circle, or a compact Hausdorff space | yes | the whole space is a compact neighbourhood |
| an open set in $\mathbb R^n$ | yes | small closed balls |
| the fractions | not always | no interval of fractions is compact |

If the gluing map $q$ sends open sets to open sets, every $T$ is allowed. The winding of the line around a circle is of this kind.

::drills glue-page-which

## Why it is true

There are two proofs. The first one gives each point $x$ its *history* $t \mapsto F(q(x), t)$. Glued points have the same history. The history depends continuously on $x$, so also on the point of $S$, and from the histories one gets $F$ back. For this last step one needs the condition on $T$.

The second proof works with open sets. Let $V$ be a set in $S \times T$ for which the set $O$ of the points behind it is open, and let $(s, t)$ be in $V$. Say $s = q(x)$. The moments $t'$ with $(x, t') \in O$ form an open set around $t$. In a Hausdorff space in which each point has a compact neighbourhood, [there are compact neighbourhoods inside each open set around it](/atom/top.family.shrink). So there is a compact neighbourhood $K$ of $t$ with $\lbrace x \rbrace \times K \subseteq O$. Now collect *all* the points of $S$ for which this $K$ is good:

$$U = \bigl\lbrace s' \in S : \lbrace s' \rbrace \times K \subseteq V \bigr\rbrace.$$

The points behind $U$ are those $x'$ with $\lbrace x' \rbrace \times K \subseteq O$. They form an open set by the tube lemma, as $K$ is compact. So $U$ is open in $S$. It contains $s$, and $U \times K \subseteq V$. Hence $V$ contains a neighbourhood of $(s, t)$. This is (b), and (a) follows. For an open set $W$ of values the points behind $F^{-1}(W)$ form an open set, so $F^{-1}(W)$ is open.

:::pause
At which place would the second proof fail if one took an open set around $x$ first, and then its image in $S$?
+++
The image of an open set of $X$ need not be open in $S$. One would have to add all points that are glued to its points, and then an open set around them, and so on. The set $U$ avoids this, since it is described in $S$ from the beginning.
:::

::drills glue-page-proof

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write cone-map proof | A deformation goes up to the cones
Let $h : X \times [0, 1] \to Y$ be a continuous map, a deformation of $h_0$ into $h_1$. For each $t$ let $C h_t$ be the map from the cone over $X$ to the cone over $Y$ that sends the point of $(x, s)$ to the point of $(h_t(x), s)$. Show that the maps $C h_t$ form a deformation too.
+++ hint
Write one map on $X \times [0, 1] \times [0, 1]$.
+++
Let $q$ be the gluing map of the cone over $X$, and $q'$ the one of the cone over $Y$. The map
$$(x, s, t) \mapsto q'(h(x, t), s)$$
is continuous on $X \times [0, 1] \times [0, 1]$. For $s = 0$ its value is the tip, for all $x$ and $t$. So at each $t$ it takes the same value at glued points, and it is $C h_t(q(x, s))$. By the theorem, with the time $t$ in $[0, 1]$, the map $(c, t) \mapsto C h_t(c)$ is continuous on the product of the cone over $X$ and $[0, 1]$.
:::

:::write rotating proof | Turning a sphere
Glue the whole rim of the closed disc to one point. Let the disc turn about its centre, by the angle $t$ at the moment $t$. Show that this gives a continuous motion of the glued space, for all real $t$ together. Which two points stand still all the time?
+++ hint
What does a turn do to the rim?
+++
The point $z$ of the disc, written as a complex number, is at $e^{it}z$ at the moment $t$. Let $q$ be the gluing map. Then $(z, t) \mapsto q(e^{it}z)$ is continuous on the product of the disc and the line. A turn sends the rim to itself, so for two points of the rim the values are the same at each moment. The line is a locally compact Hausdorff space. By the theorem the motion of the glued space is continuous in point and moment together. The centre and the point that comes from the rim stand still. The glued space is a sphere, and this is its rotation about an axis.
:::
