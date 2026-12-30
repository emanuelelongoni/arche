---
id: top.coverings.classification
status: draft
reading:
- id: dev.top.coverings.classification.twelve-ways
  says: From three ways to roll up squared paper to the theorem, and why the space above alone does not name a covering.
- id: dev.top.coverings.universal.map-of-walks
  says: The largest covering, from which all others are made.
says: |-
  Let $X$ be path connected and locally path connected, and let every point have a neighbourhood $U$ such that every loop in $U$ can be pulled to a point in $X$. Let $x$ be a point of $X$.

  (a) For every subgroup $H$ of $\pi_1(X, x)$ there are a covering $p$ of $X$ by a path connected space $E$ and a point $e$ over $x$ such that $H$ consists exactly of the classes of loops whose lift from $e$ is closed.

  (b) Two coverings of $X$ by path connected spaces are isomorphic exactly if their subgroups, for any points over $x$, are **conjugate** in $\pi_1(X, x)$.

  An isomorphism is here a homeomorphism of the spaces above that carries each point to a point over the same place.
needs: '[Loops permute the points over $x$](/atom/top.coverings.fibre-action), the [criterion for lifting maps](/atom/top.coverings.criterion),
  and the [universal covering](/atom/top.coverings.universal).'
techniques:
- name: Count walks as one if they differ by a loop in $H$
  says: This makes the covering for $H$. For the trivial subgroup one gets the universal covering, and for the whole group
    $X$ itself.
- atom: top.coverings.criterion
  name: Lift each covering along the other
  says: If the subgroups are equal, the criterion gives maps in both directions. Each composition is a lift that agrees with
    the identity at one point.
- atom: top.coverings.graph-free
  name: Draw a knot for each coset
  says: For a net of wires and a subgroup of finite index one can draw the covering, by following the generators.
neighbours:
  same:
    items:
    - atom: grp.actions.coset-actions-isomorphic-iff-conjugate
      name: Sets with one orbit
      says: A set on which a group acts with one orbit is a set of cosets, and conjugate subgroups give isomorphic sets.
  stronger:
    items:
    - atom: top.coverings.equivalence
      name: Several pieces, and all maps
      says: Coverings and the maps between them correspond to sets with an action of the loops and the maps between those.
  weaker:
    items:
    - atom: top.coverings.fibre-action
      name: The number of sheets
      says: It is the index of the subgroup.
  elsewhere:
    items:
    - atom: fld.galois.correspondence
      name: Fields between two fields
      how: a theorem of the same form
      says: For a finite Galois extension they correspond to the subgroups of its group.
  confused:
    items:
    - atom: top.sheets.torus-coverings
      name: The group of the space above
      says: It is isomorphic to $H$, but it does not determine the covering. A torus covers a torus in three ways with two
        sheets.
    - name: Isomorphic subgroups
      says: They need not be conjugate, not even if they have the same index.
  next:
    items:
    - atom: top.coverings.deck
      name: The symmetries
      says: They form the normaliser of $H$ modulo $H$.
    - atom: grp.free.nielsen-schreier
      name: Subgroups of free groups
      says: They are the groups of nets that lie over a net.
---

## A first use

How many coverings with two sheets in one piece has a pair of touching rings? The group of loops is free on $a$ and $b$. A subgroup of index two is the kernel of a homomorphism onto a group with two elements, and such a homomorphism is given by the values at $a$ and $b$, not both trivial. *So there are three.* One can draw them: two knots, and for each of the two letters either two wires between the knots or a ring at each knot. At least one letter has to join the knots.

:::pause
How many has the surface of a ball? How many the circle?
+++
The group of the ball's surface has one element, so there is no subgroup of index two, and there is none. The group $\mathbb Z$ has exactly one subgroup of index two. So the circle has exactly one, $z \mapsto z^2$.
:::

## The dictionary

| Covering in one piece, with a point $e$ over $x$ | subgroup $H$ |
| --- | --- |
| the identity of $X$ | the whole group |
| the universal covering | the subgroup with one element |
| the number of sheets | the index of $H$ |
| another point over $x$ | a conjugate subgroup |
| all points over $x$ look alike | $H$ is normal |
| $E$ lies over $E'$, with $e$ over $e'$ | $H \subseteq H'$ |
| the loops of $E$ at $e$ | $H$ as a group |

*Large spaces belong to small subgroups.*

::drills count-subgroups

## Why conjugate subgroups give the same covering

Let a loop $g$ lead from $e$ to $e'$. A loop $h$ is closed at $e'$ exactly if one can go from $e$ to $e'$, run through $h$, and go back, and this way is closed at $e$. So $H_{e'} = g^{-1} H_e \, g$. *The points over $x$ show all conjugates of one subgroup.* If someone names the same covering from another point, a conjugate subgroup appears.

:::pause
Why is the condition on small loops needed only for (a) and not for (b)?
+++
In (b) the coverings are given, and one only lifts maps. For this the space must be locally path connected. In (a) one has to construct a covering, also for the subgroup with one element. If it exists, small loops [can be pulled to a point](/atom/top.coverings.universal).
:::

::drills which-lies-over-which

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write common-covering proof | Two coverings below one
Let $X$ satisfy the hypotheses, and let $E$ and $E'$ be path connected coverings with $m$ and $n$ sheets, both finite.

(a) Show that there is a path connected covering of $X$ with at most $mn$ sheets that lies over $E$ and over $E'$.

(b) Show that its number of sheets can be chosen as a common multiple of $m$ and $n$. When is it certainly $mn$?
+++ hint
Take the intersection of two subgroups.
+++
Choose points $e$ and $e'$ over $x$, and let $H$ and $H'$ be the subgroups, with the indices $m$ and $n$. Let $K = H \cap H'$, and let $q$ from $M$ to $X$ be the covering for $K$, with the point $k$.

(a) As $K \subseteq H$, the criterion gives a lift of $q$ to $E$ with $k \mapsto e$, and in the same way one to $E'$. So $M$ lies over both. (These maps are coverings themselves.) The number of sheets is the index of $K$. Two loops $g$ and $g'$ with $Kg \ne Kg'$ differ by $g' g^{-1} \notin K$. So $Hg \ne Hg'$ or $H'g \ne H'g'$. So $Kg \mapsto (Hg, H'g)$ is injective, and there are at most $mn$ cosets of $K$.

(b) The index of $K$ is the index of $H$ times the index of $K$ in $H$. So it is a multiple of $m$, and in the same way of $n$. *If $m$ and $n$ have no common divisor greater than $1$*, it is a multiple of $mn$, and it is at most $mn$. So it is $mn$.
:::

:::write lies-over proof | When does one covering lie over another?
Let $E$ and $E'$ be path connected coverings of $X$ with the subgroups $H$ and $H'$ for points $e$ and $e'$ over $x$. Show that there is a continuous map from $E$ to $E'$ that respects the maps to $X$ exactly if $H$ lies in a conjugate of $H'$.
+++ hint
Where may the point $e$ go?
+++
Let $\varphi$ be such a map, and let $e'' = \varphi(e)$, a point over $x$. If a loop has a closed lift from $e$, the image of this lift under $\varphi$ is a closed lift from $e''$. So $H \subseteq H_{e''}$, and $H_{e''}$ is a conjugate of $H'$, because $E'$ is path connected.

Conversely let $H \subseteq g^{-1} H' g$ for some $g$. This is the subgroup of the point $e'' = e' \cdot g$. The space $E$ is path connected, and it is locally path connected because $X$ is. The classes of the loops at $e$ are sent by $p$ to $H$, and $H \subseteq H_{e''}$. So by the criterion $p$ has a lift to $E'$ with $e \mapsto e''$.
:::
