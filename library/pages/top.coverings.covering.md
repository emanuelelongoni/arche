---
id: top.coverings.covering
status: draft
reading:
- id: dev.top.coverings.homotopy-lifting.ant-and-shadow
  says: Why one has to look from below, and why paths can be lifted.
- id: dev.top.sheets.rotations.belt
  says: 'Where coverings come from: a group moves a space and moves each small piece off itself.'
says: |-
  Let $p$ be a continuous map from $E$ to $X$. An open set $U$ in $X$ is **evenly covered** if $p^{-1}(U)$ is a union of disjoint open sets, the *sheets* over $U$, and $p$ maps each sheet homeomorphically onto $U$. The map $p$ is a **covering** if every point of $X$ lies in an evenly covered open set.

  The set $p^{-1}(x)$ is the *fibre* over $x$. A *lift* of a continuous map $f$ from $Y$ to $X$ is a continuous map $\tilde f$ from $Y$ to $E$ with $p \circ \tilde f = f$.
needs: '[Continuous maps](/atom/top.limits.continuity) and homeomorphisms.'
techniques:
- atom: top.coverings.unique-lift
  name: Paint the places where two lifts agree
  says: Near each place two lifts agree everywhere or nowhere. So on a connected space they agree everywhere or nowhere.
- atom: top.coverings.homotopy-lifting
  name: Cut into small pieces and lift piece by piece
  says: On a compact interval or square finitely many pieces are enough, each inside an evenly covered set.
- atom: top.sheets.finite-fibres
  name: Count the points over each place
  says: If the number changes, it is no covering over a connected space. If it is finite and constant, and $p$ is a homeomorphism
    near each point of a Hausdorff space onto an open set, it is a covering.
- atom: top.coverings.free-quotient
  name: Divide by a group
  says: If each point has a neighbourhood that all elements except $1$ move off itself, the map to the space of orbits is
    a covering.
neighbours:
  weaker:
    items:
    - atom: top.coverings.false-local-homeomorphism
      name: Local homeomorphism
      says: Near each point *above* the map looks like a homeomorphism onto an open set. This does not suffice for lifting
        paths.
  stronger:
    items:
    - atom: top.coverings.deck
      name: Normal covering
      says: The space above is in one piece, and its symmetries lead from each point over $x$ to each other one.
    - atom: top.coverings.universal
      name: Universal covering
      says: The space above is simply connected.
  same:
    items:
    - atom: top.coverings.equivalence
      name: A set with an action of the loops
      says: For spaces that can be unfolded it is enough to know the points over one place and how loops permute them.
  elsewhere:
    items:
    - atom: top.sheets.six-fields
      name: Field extensions
      how: the same six rows in both lists
      says: Finite coverings behave like finite extensions, and symmetries like automorphisms.
    - atom: top.sheets.roots-and-logarithms
      name: Many-valued functions
      how: where the idea began
      says: The square root and the logarithm have one value on each sheet.
  confused:
    items:
    - name: A cover by open sets
      says: There some open sets together contain the space. Here one space lies over another one.
    - name: Every surjective map with fibres of equal size
      says: The fibres of the projection of a square to its side are all alike, but near a point the map is not a homeomorphism.
  next:
    items:
    - atom: top.coverings.fibre-action
      name: Loops permute the fibre
      says: The first link to groups.
    - atom: top.coverings.criterion
      name: When a map can be lifted
      says: The criterion.
    - atom: top.coverings.classification
      name: All coverings of a space
      says: They correspond to subgroups.
---

## A first use

A clock shows the hour, but not the day. If you watch it without a pause, you can still count the days. *The time is a point on a line, and the clock shows a point on a circle.* The line lies over the circle, and each small stretch of the circle has a separate copy in each day.

This is the typical use. Something can be read only up to an ambiguity, here a whole number of rounds. If it changes without jumps, one can follow it, and one choice at the beginning decides everything.

:::pause
Which set is evenly covered here? Is the whole circle evenly covered?
+++
Every arc that is not the whole circle. Over it lie separate copies, one for each round. The whole circle is not evenly covered: a sheet over it would be an open part of the line that is homeomorphic to the circle, so compact and not empty. The line has no such part.
:::

## Examples

| Map | sheets | a covering? |
| --- | --- | --- |
| $t \mapsto \cos 2 \pi t + i \sin 2 \pi t$, line to circle | infinitely many | yes |
| $z \mapsto z^n$, circle to circle, $n \ge 1$ | $n$ | yes |
| $z \mapsto z^2$, plane to plane | | no, over $0$ there is one point, elsewhere two |
| $z \mapsto z^2$, plane without $0$ to itself | $2$ | yes |
| the sphere to the space of its pairs of opposite points | $2$ | yes |
| the stretch $0 < t < 2$ of the line to the circle | | no, over $1$ there is one point, elsewhere two |

::drills is-it-a-covering

## Why one looks from below

The stretch $0 < t < 2$ looks near each of its points exactly like the whole line. The difference shows at the point $1$ of the circle. Over a small arc around it lie one whole copy and two halves. *A path that crosses the point $1$ cannot be followed on the halves.*

For an evenly covered set this cannot happen. Whoever is in a sheet can follow every path in $U$ to its end.

## What follows at once

- $p$ is open, and near each point it is a homeomorphism onto an open set.
- If $X$ is connected, all fibres have equally many points.
- Two lifts of the same map from a connected space that agree at one point are equal.
- Every path has exactly one lift from each point over its beginning.

:::pause
Is a covering always surjective?
+++
No. Over an evenly covered set there may be *no* sheet. For a connected $X$ the number of sheets is constant, so then $E$ is empty or $p$ is surjective. Some authors exclude the empty case.
:::

::drills use-the-sheets

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write over-an-interval proof | Nothing can happen over an interval
Let $p$ be a covering of $[0, 1]$ by $E$, and let $F$ be the fibre over $0$. Show that $E$ consists of disjoint open copies of $[0, 1]$, one for each point of $F$, and that $p$ maps each copy homeomorphically onto $[0, 1]$.
+++ hint
Lift the identity of $[0, 1]$, regarded as a path.
+++
For $e \in F$ let $s_e$ be the lift of the path $t \mapsto t$ that begins at $e$. So $p(s_e(t)) = t$. Let $V_e$ be the image of $s_e$. Then $p$ restricted to $V_e$ and $s_e$ are continuous and inverse to each other.

*Each point lies in some $V_e$.* Let $u \in E$ and $p(u) = t$. The path that goes from $t$ back to $0$ has a lift from $u$. It ends at some $e \in F$. Run backwards it is a lift of the path from $0$ to $t$ that begins at $e$. So it agrees with $s_e$, and $u = s_e(t)$.

*They are disjoint.* If $s_e(t) = s_{e'}(t')$, then $t = t'$, by applying $p$. Two lifts of the same path that agree at one time are equal, so $e = e'$.

*They are open.* Let $u = s_e(t)$. Take an evenly covered open set $U$ that contains $t$, and the sheet $V$ over $U$ that contains $u$. Let $J \subseteq U$ be an interval that is open in $[0, 1]$ and contains $t$. On $J$ both $s_e$ and the inverse of $p$ on $V$ are lifts of the inclusion, and they agree at $t$. As $J$ is connected, they are equal. So $V \cap p^{-1}(J)$ is an open set that contains $u$, and it lies in $V_e$.
:::

:::write one-after-another proof | One covering after another
Let $r$ be a covering of $E$ by $F$, and $p$ a covering of $X$ by $E$, and let all fibres of $p$ be finite. Show that $p \circ r$ is a covering of $X$ by $F$. Where do you use that the fibres are finite?
+++ hint
Over $x$ lie finitely many points of $E$. Each has a neighbourhood that is evenly covered by $r$.
+++
Let $x \in X$, let $U$ be open and evenly covered by $p$ with $x \in U$, and let $V_1, \dots, V_n$ be its sheets, with the points $e_i \in V_i$ over $x$. For each $i$ there is an open set $W_i$ with $e_i \in W_i \subseteq V_i$ that is evenly covered by $r$. Let $U' = U \cap p(W_1) \cap \dots \cap p(W_n)$. *This is open, because there are finitely many sets*, and it contains $x$.

Over $U'$ the sheets of $p$ are $V_i' = V_i \cap p^{-1}(U')$. As $p$ is injective on $V_i$ and $U' \subseteq p(W_i)$, we have $V_i' \subseteq W_i$. An open part of an evenly covered set is evenly covered. So over $V_i'$ lie disjoint open sets that $r$ maps homeomorphically onto $V_i'$. The map $p$ sends $V_i'$ homeomorphically onto $U'$. All these sets, for all $i$, are disjoint and open, their union is $(p \circ r)^{-1}(U')$, and $p \circ r$ maps each homeomorphically onto $U'$. (If $n = 0$, there is nothing over $U$.)
:::
