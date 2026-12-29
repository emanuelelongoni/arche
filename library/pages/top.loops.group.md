---
id: top.loops.group
status: draft
reading:
- id: dev.top.loops.group.forget-the-timetable
  says: Why the laws of a group fail for walks and hold for classes, and what a map does to the group.
- id: dev.top.turns.moebius-rim.which-strip
  says: Spaces with the same group, and what the place of one loop in it can still tell.
says: |-
  A **loop** at the point $b$ of a space $X$ is a continuous map $\alpha$ from $[0, 1]$ to $X$ with $\alpha(0) = \alpha(1) = b$. Two loops at $b$ are *homotopic* if one can be deformed into the other while both ends stay at $b$: there is a continuous map $H$ from the square $[0, 1] \times [0, 1]$ to $X$ with
  $$\begin{aligned} H(s, 0) &= \alpha(s), \quad H(s, 1) = \beta(s), \\ H(0, t) &= H(1, t) = b. \end{aligned}$$
  The classes of homotopic loops at $b$ form the **fundamental group** $\pi_1(X, b)$. The product of $[\alpha]$ and $[\beta]$ is the class of the loop that runs first through $\alpha$ and then through $\beta$, each at double speed.

  A space is *simply connected* if any two points are joined by a path and this group has only one element.
needs: '[Continuous maps](/atom/top.limits.continuity), also from a square, and that the [three laws](/atom/top.loops.group-laws)
  hold for classes.'
techniques:
- atom: top.loops.group-laws
  name: Average the timetables
  says: Two walks on the same route are homotopic. The averages are taken in $[0, 1]$, so no straight lines are needed in
    the space.
- name: Average in the space
  says: In a convex set $(1 - t) \alpha(s) + t \beta(s)$ is a homotopy. So all loops there can be pulled to a point.
- name: Send it somewhere simpler
  says: A continuous map $f$ gives a homomorphism $f_*$. If $f_*[\alpha]$ is not neutral, then $[\alpha]$ is not neutral either.
- atom: top.turns.homotopy-invariance
  name: Shrink the space first
  says: A deformation retract has the same group. The plane without a point becomes a circle.
neighbours:
  weaker:
    items:
    - atom: top.loops.base-point
      name: Loops with a moving base point
      says: If the beginning may move, together with the end, one gets only the conjugacy classes of the group.
    - atom: top.trace.paths
      name: Being joined by a path
      says: 'The same question for points instead of loops: which can be moved to each other?'
  stronger:
    items:
    - atom: cat.maps.groupoid
      name: All paths at once
      says: The classes of all paths between all points can be multiplied whenever the first ends where the second begins.
        No base point is preferred.
  elsewhere:
    items:
    - atom: top.turns.circle-integers
      name: Counting turns
      how: the first example
      says: On the circle the class of a loop is a whole number.
    - atom: top.turns.two-nails
      name: Permutations of roots
      how: loops that act
      says: If a coefficient of an equation runs through a loop, the roots change places. This gives a homomorphism from a
        group of loops to permutations.
  confused:
    items:
    - name: Loops themselves
      says: The product of loops is not associative, and standing still is not neutral. Only the classes form a group.
    - name: Homology
      says: There one may add loops in any order, and turns around several holes are counted. The fundamental group remembers
        the order.
  next:
    items:
    - atom: top.loops.base-point
      name: Changing the base point
      says: Along a path from $a$ to $b$ the two groups are isomorphic, and different paths may give different isomorphisms.
    - atom: top.loops.sphere
      name: Spheres
      says: From dimension two on every loop can be pulled to a point.
    - atom: top.loops.topological-group
      name: Groups with a continuous product
      says: There the fundamental group is commutative.
---

## A first use

A dog on a long leash runs around some trees in a park and comes back to its owner. Can the owner wind up the leash without walking around? If the dog has gone around the oak and back the same way, yes. If it has gone once around the oak, no. *What matters is not the route but its class*, where all routes that can be deformed into each other, with both ends in the owner's hand, count as one.

If the dog goes on a second trip, its class is multiplied with that of the first one. And a trip can be undone: walk it backwards.

:::pause
Is the loop $\alpha$ followed by its own way back the same as standing still? Is it homotopic to it?
+++
In general it is not the same: if $\alpha$ leaves its beginning at all, so does this walk. But it is homotopic to standing still. At the height $t$ of the homotopy go only a part of the way, up to the time $1 - t$, and turn back.
:::

## Examples

| Space | its group | why |
| --- | --- | --- |
| a convex set, the plane, a ball | one element | average the loops |
| the circle, a ring, the plane without a point, a Möbius band | $\mathbb Z$ | count the turns |
| the torus | $\mathbb Z \times \mathbb Z$ | a loop is a pair of loops |
| the surface of a ball | one element | replace the loop by finitely many arcs |
| the plane without two points | not commutative | the order of two loops matters |

::drills which-group

## Why it is a group

The two ways to put brackets, $(\alpha \cdot \beta) \cdot \gamma$ and $\alpha \cdot (\beta \cdot \gamma)$, follow the same route at different times. *A change of the timetable is a homotopy.* For the same reason standing still at the beginning or at the end does not matter. And if one replaces $\alpha$ and $\beta$ by homotopic loops, one can run through both homotopies one after the other. So the product of two classes is well defined.

## What a map does

A continuous map $f$ from $X$ to $Y$ sends loops at $b$ to loops at $f(b)$, homotopies to homotopies, and products to products. So it gives a homomorphism $f_*$ from $\pi_1(X, b)$ to $\pi_1(Y, f(b))$, and $(g \circ f)_* = g_* \circ f_*$. A homeomorphism gives an isomorphism.

*This turns questions about spaces into questions about groups.* The disc has a group with one element, and the circle has $\mathbb Z$. If one could map the disc to its rim and leave the rim fixed, then the identity of $\mathbb Z$ would pass through a group with one element. This is impossible.

:::pause
If $f$ is injective, must $f_*$ be injective?
+++
No. The inclusion of the circle in the disc is injective, and $f_*$ sends all of $\mathbb Z$ to the neutral element. There is more room in the disc for deformations.
:::

::drills through-a-map

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-factors proof | A product of spaces
Let $X$ and $Y$ be spaces with points $a$ and $b$. Show that $\pi_1(X \times Y, (a, b))$ is isomorphic to $\pi_1(X, a) \times \pi_1(Y, b)$. Which group belongs to the plane without $0$, times a circle?
+++ hint
A map to a product is continuous exactly if both coordinates are.
+++
Let $p$ and $q$ be the projections to $X$ and to $Y$. Then $(p_*, q_*)$ is a homomorphism to the product of the groups. *It is surjective*: for loops $\alpha$ at $a$ and $\beta$ at $b$, the loop $s \mapsto (\alpha(s), \beta(s))$ is continuous and is sent to $([\alpha], [\beta])$. *It is injective*: let $\gamma = (\alpha, \beta)$ be a loop such that $\alpha$ and $\beta$ are homotopic to constant loops by $H$ and $K$. Then $(H, K)$ is a continuous map from the square to $X \times Y$, and it is a homotopy with fixed ends from $\gamma$ to the constant loop. So the class of $\gamma$ is neutral.

The plane without $0$ has the group $\mathbb Z$, and so has the circle. So one gets $\mathbb Z \times \mathbb Z$.
:::

:::write rim-of-a-disc proof | When is a loop neutral?
Let $f$ be a continuous map from the circle to a space $X$, and let $b = f(1)$. Show that these are equivalent.

(a) The loop $s \mapsto f(e(s))$ is homotopic, with fixed ends, to the constant loop at $b$.

(b) There is a continuous map $F$ from the closed disc to $X$ that agrees with $f$ on the rim.
+++ hint
From (a) to (b): the homotopy is a map of a square. Three of its sides are sent to one point. From (b) to (a): use averages in the disc.
+++
*From (b) to (a).* The disc is convex. So $\varepsilon(s) = e(s)$ and the constant loop at $1$ are homotopic in the disc with fixed ends, by $(1 - t) e(s) + t$. Follow this by $F$. One gets a homotopy from $s \mapsto F(e(s)) = f(e(s))$ to the constant loop at $F(1) = b$, with fixed ends.

*From (a) to (b).* Let $H$ be the homotopy. The map $g(s, t) = (1 - t) e(s) + t$ from the square to the disc is continuous and surjective: each point $z \ne 1$ of the disc lies on exactly one segment from $1$ to a point $e(s)$ with $0 < s < 1$, and there at exactly one place $t < 1$. So two different points of the square with the same image are both sent to $1$. The points with the image $1$ are those with $s = 0$, $s = 1$ or $t = 1$, and there $H$ is $b$. So there is exactly one map $F$ from the disc to $X$ with $F \circ g = H$. *It is continuous*: for a closed set $C$ in $X$ we have $F^{-1}(C) = g(H^{-1}(C))$, since $g$ is surjective. $H^{-1}(C)$ is closed in the square, so it is compact, and its image under $g$ is compact and hence closed. For $t = 0$ we get $F(e(s)) = H(s, 0) = f(e(s))$.
:::

:::write only-commutative proof | When the base point does not matter
For a path $\gamma$ from $a$ to $b$ let $T_\gamma$ be the isomorphism $[\alpha] \mapsto [\overline\gamma \cdot \alpha \cdot \gamma]$ from $\pi_1(X, a)$ to $\pi_1(X, b)$. Let any two points of $X$ be joined by a path. Show that $T_\gamma$ is the same for all paths $\gamma$ from $a$ to $b$ exactly if $\pi_1(X, a)$ is commutative.
+++ hint
First let $a = b$.
+++
Let $\gamma$ and $\delta$ be paths from $a$ to $b$, and let $h = [\delta \cdot \overline\gamma]$ in $\pi_1(X, a)$. Then $T_\delta[\alpha] = [\overline\delta \cdot \alpha \cdot \delta] = [\overline\gamma \cdot \gamma \cdot \overline\delta \cdot \alpha \cdot \delta \cdot \overline\gamma \cdot \gamma] = T_\gamma(h^{-1} [\alpha] h)$. If the group is commutative, $h^{-1} [\alpha] h = [\alpha]$, so both isomorphisms agree.

Conversely let all $T_\gamma$ agree, and let $[\alpha]$ and $h = [\eta]$ be elements of $\pi_1(X, a)$. Choose a path $\gamma$ from $a$ to $b$, and let $\delta = \eta \cdot \gamma$. Then $[\delta \cdot \overline\gamma] = h$. By the calculation $T_\gamma(h^{-1} [\alpha] h) = T_\delta[\alpha] = T_\gamma[\alpha]$. Since $T_\gamma$ is injective, $h^{-1} [\alpha] h = [\alpha]$. So any two elements commute.
:::
