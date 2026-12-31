---
id: dev.top.sheets.rotations.belt
title: Where do coverings come from?
status: draft
commission: the reading "where-coverings-come-from" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.sheets.rotations.belt/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Hold one end of a belt and let a friend turn the buckle once around, by $360^\circ$, about the length of the belt. From now on both of you keep the directions of your hands. Move [the belt][^belt] over, under and around the hands as you like. *The twist does not go away.*

[^belt]: ![belt]
  A belt with one full twist. At each place along it one can read how it is turned there.

Begin again and turn the buckle twice, by $720^\circ$. With a little patience the belt becomes straight.

:::write guess line | Less than one?
How can a double twist be less than a single one? Try it with a belt, and note what you think.
:::

## Motions make coverings

The space above and the space below are often connected by a group. Let a group $G$ move the points of a space $E$: each $g$ in $G$ is a homeomorphism of $E$, and products of elements are motions one after the other. Regard two points as one if some $g$ moves the one to the other. This gives [the space of orbits](/read/dev.top.built.orbit-space.when-orbits-stay-apart) $E/G$. *Is the map from $E$ to $E/G$ a covering?*

For the shifts of the line by whole numbers it is: the orbits form a circle, and the line lies over it like an endless wire. For $z \mapsto -z$ on the plane it is not. Every open set around $0$ contains two different points $z$ and $-z$ of one orbit, so the map is not injective on any sheet that contains $0$.

:::atom top.sheets.false-no-fixed-points | Is it true?
"Let a group act on a space by homeomorphisms such that no element except $1$ has a fixed point. Then the map to the space of orbits is a covering."
:::

:::pause
Turn a circle by an irrational part of a full turn, again and again, forwards and backwards. No turn except the trivial one has a fixed point. Why is the map to the space of orbits not a covering?
+++
The points of each orbit [come near every place](/atom/nt.approx.kronecker) of the circle. So every nonempty open arc, however short, contains two different points of one orbit. On such an arc the map to the space of orbits is not injective. But a sheet would be a nonempty open set on which it is injective, and it would contain an arc. (The space of orbits is strange: the inverse image of a nonempty open set of orbits is open, so *every* orbit meets it. So the only nonempty open set is the whole space.)
:::

What was missing? On the circle there is, for each single turn $g \ne 1$, a neighbourhood of $e$ that $g$ moves off itself: take disjoint open sets $U$ around $e$ and $W$ around $ge$, and then the points of $U$ that $g$ sends into $W$. But for infinitely many motions these neighbourhoods may shrink. *We need one neighbourhood that is good for all motions at once.*

:::atom top.coverings.free-quotient | The spaces of orbits
Let a group $G$ act on a space $E$ by homeomorphisms. Let every point have an open neighbourhood $V$ such that $gV$ and $V$ are disjoint [for all $g \ne 1$][^finite].

(a) The map from $E$ to $E/G$ is a covering.

(b) Let $E$ be simply connected and $e$ a point of $E$. Then the group of loops of $E/G$ at the orbit of $e$ is isomorphic to $G$. To the class of a loop belongs the $g$ such that its lift from $e$ ends at $ge$.
:::

[^finite]: If $G$ is finite, $E$ is a Hausdorff space, and no $g \ne 1$ has a fixed point, there is always such a $V$. Separate the finitely many points $ge$ by disjoint open sets, and pull these back to $e$.

Part (a) is short. Over the image of $V$ lie the sets $gV$, one for each $g$, and they are disjoint. The map to $E/G$ sends open sets to open sets, for over the image of an open set $W$ lie all the $gW$, and their union is open. On each $gV$ it is injective, for an orbit meets $gV$ at most once. So it maps each $gV$ homeomorphically onto the image of $V$. Part (b) is the reward.

:::pause
Let the lift of $\gamma$ from $e$ end at $ge$, and that of $\delta$ from $e$ at $he$. Where does the lift of $\gamma \cdot \delta$ from $e$ end?
+++
First it goes to $ge$. From there we need the lift of $\delta$ that begins at $ge$. *Carry the lift that we know along by $g$.* It begins at $ge$ and ends at $g(he)$. So the end is $(gh) e$, and products of loops become products in the group.
:::

If the lift of $\gamma$ ends at $e$, it is a loop in $E$. There it can be pulled to a point, and the image of this deformation pulls $\gamma$ to a point. And every $g$ occurs, for one can walk from $e$ to $ge$.

## Three spaces in a few lines

- *The torus.* Shift the plane by pairs of whole numbers. A disc of radius $\frac13$ is moved off itself. The plane is simply connected. So the group of the torus is $\mathbb Z \times \mathbb Z$.
- *Lines through a point.* On the surface of a ball take each point together with [its opposite][^lines]. These pairs are the lines through the centre. They form the projective plane. A small piece of the surface is moved off itself, and [the surface is simply connected](/read/dev.top.loops.sphere.touch-everything). So the group has two elements. *There is a loop that cannot be pulled to a point, but if one runs through it twice, it can.*
- *A circle, with the same motion.* On the circle take each point together with its opposite. Again one gets a covering with two sheets. But the circle is not simply connected, so the statement about the group does not apply. The space of orbits is again a circle, and its group is $\mathbb Z$.

[^lines]: ![lines]
  A path from a point to its opposite. Below, in the space of lines, it is a loop: a line has turned until it is the same line again.

::drills moved-off

## The belt

A belt with fixed ends is a *path of rotations*. At each place along the belt take three directions at right angles: along the belt, across it, and the one that stands on both. Read how they are turned compared with the beginning. At the beginning this is no rotation at all. In our experiment the buckle has made a whole number of full turns, so at the other end the three directions are again those of the beginning. So the belt gives a loop in the space $\mathrm{SO}(3)$ of all rotations around axes through $0$. If one moves the belt and keeps the directions at the ends, the loop is deformed. *So we ask for the loops in the space of rotations.*

What lies over this space? [Quaternions of length $1$ describe rotations](/atom/geo.quaternions.rotation). The quaternion
$$q = \cos \tfrac\theta2 + \sin \tfrac\theta2 \, n$$
gives the rotation by $\theta$ around the axis with the direction $n$. Here $n$ is a vector of length $1$, read as a quaternion with the real part $0$. Every rotation comes from exactly two quaternions, $q$ and $-q$. The quaternions of length $1$ form a sphere $S^3$ of dimension three, and on it every loop can be pulled to a point. The group with the elements $1$ and $-1$ acts on it, and each small piece is moved off itself. The space of its orbits [is the space of rotations][^homeo].

[^homeo]: The map from the pairs $\{q, -q\}$ to the rotations is bijective and continuous. The pairs form a compact space, and the rotations, as matrices, a Hausdorff space. So [it is a homeomorphism](/read/dev.top.finite.new-point.over-the-top).

:::pause
Turn slowly around the axis $n$, from $\theta = 0$ to $\theta = 360^\circ$. Where does the path of quaternions above it end if it begins at $1$? And for $720^\circ$?
+++
At $\cos 180^\circ + \sin 180^\circ \, n = -1$. *After one full turn the path above has only got from $1$ to $-1$.* It is not closed, so the loop below cannot be pulled to a point. After two full turns the path has come to $1$. It is closed, and on the sphere $S^3$ it can be pulled to a point.
:::

:::atom top.sheets.rotations | Turning twice can be undone
(a) The map from the quaternions of length $1$ to the rotations is a covering with two sheets. The group of loops in the space of rotations has exactly two elements.

(b) Turn $k$ times around a fixed axis, for a whole number $k$. This loop can be pulled to a point exactly if $k$ is even.
:::

::live top-coverings/belt

The theorem proves the word *never*: a belt with one full twist cannot be made straight while the directions at its ends are kept. For two twists it gives a deformation of the directions, place by place along the belt. The picture shows only these directions. It does not tell how the middle of a real belt moves through space. *That a real belt can be made straight, one sees by trying.*

:::recall guess
This was your guess. The double twist is not smaller. But it is a closed path one floor higher up, and the single twist is only half of one.
:::

:::atom geo.quaternions.false-choice | Is it true?
"One can choose for every rotation one of its two quaternions so that the choice never jumps."
:::

:::pause
Refute it with what you know about loops.
+++
Follow such a choice along one full turn. It would be a lift of this loop, and it would be closed, for the last rotation is the first one. But each lift of the full turn leads from a quaternion to its opposite.
:::

::drills belt-and-lines

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If every point has a neighbourhood that all motions except the identity move off itself, the space lies evenly over the space of its orbits.
- That no motion except the identity has a fixed point is not always enough for this, if there are infinitely many motions.
- Let every point have such a neighbourhood, as in the first line, let the space above be simply connected, and let $e$ be a point of it. Then the group of loops below at the orbit of $e$ is isomorphic to the group of motions.
- The rotations of space have two sheets of quaternions above them. A full turn leads from the one sheet to the other.
- So a full turn cannot be deformed to rest with fixed ends, and two full turns can.
:::

## Problems

:::write which-cover proof | Which of these maps are coverings?
Each of these maps is continuous and surjective, and near each point it is a homeomorphism onto an open set. Which are coverings, and with how many sheets?

(a) $z \mapsto e^z$, from the plane to the plane without $0$.

(b) $z \mapsto e^z$, from the plane without $0$ to the plane without $0$.

(c) $z \mapsto \cos z$, from the plane without the multiples of $\pi$ to the plane without $1$ and $-1$.
+++ hint
Look for a group whose orbits are the fibres.
+++ hint
In (b) count the points over a number near $1$ that are near $0$.
+++
(a) *It is a covering with infinitely many sheets.* We have $e^z = e^{z'}$ exactly if $z' = z + 2 \pi i k$ with a whole number $k$. So the fibres are the orbits of the group of these shifts, and a disc of radius $1$ is moved off itself. By the theorem the plane covers the space of orbits. The exponential map sends open sets to open sets, so the bijection from the space of orbits to the plane without $0$ is a homeomorphism.

(b) *It is not a covering*, although every fibre is infinite. Suppose that the open set $U$ around $1$ is evenly covered. Let $D$ be the open disc with centre $0$ and radius $1$. The full exponential map of (a) sends $D$ to an open set around $1$. So $U$ contains a small open disc $A$ around $1$ that lies in this set, and $A$ is evenly covered by the map of (b) too. Let $a \ne 1$ be in $A$, and $z \in D$ with $e^z = a$. The sheet $V$ over $A$ that contains $z$ is homeomorphic to $A$, so it is connected. The part of the plane over $A$ lies in the discs $D + 2 \pi i k$, which are open and disjoint. So $V$ lies in $D$. But the only point of $D$ over $1$ is $0$, and it has been taken out. So $V$ is not mapped onto $A$.

(c) *It is a covering with infinitely many sheets.* From $\cos z - \cos w = -2 \sin \frac{z + w}2 \sin \frac{z - w}2$ we see that $\cos z = \cos w$ exactly if $w = \pm z + 2 \pi k$. These motions form a group. A motion $z \mapsto -z + 2 \pi k$ fixes only $\pi k$, which has been taken out. The points of an orbit lie apart from each other: only finitely many lie in a given disc. So for each $z$ there is $r > 0$ such that all other points of its orbit have a distance of at least $2r$ from $z$. The motions keep distances, so the part of the disc of radius $r$ around $z$ that belongs to our set is moved off itself. The cosine sends open sets to open sets here, so we conclude as in (a).
:::

:::write circle-maps proof | Maps to a circle
(a) Let $Y$ be simply connected and locally path connected, for example the surface of a ball. Show that every continuous map from $Y$ to a circle, or to a torus, can be deformed into a constant map.

(b) Show that every continuous map from the projective plane to a circle can be deformed into a constant map. The projective plane is path connected and locally path connected.
+++ hint
Lift the map to the line or to the plane. There one can average.
+++ hint
For (b), which homomorphisms are there from a group with two elements to $\mathbb Z$?
+++
(a) Let $p$ be the covering of the circle by the line, or of the torus by the plane. Since $Y$ is simply connected, $f$ has a lift $\tilde f$ [by the criterion](/read/dev.top.coverings.criterion.two-impossible-roots). (If $Y$ is empty, there is nothing to show.) The maps $y \mapsto p((1 - t) \tilde f(y))$ with $0 \le t \le 1$ lead from $f$ to a constant map.

(b) The group of loops of the projective plane has two elements. If $g$ is one of them, $g^2 = 1$. A homomorphism to $\mathbb Z$ sends $g$ to a number $m$ with $2m = 0$, so to $0$. So the image of every loop has a closed lift to the line, and the criterion gives a lift. Now average as in (a).
:::

:::write memory proof | From memory
Let a group $G$ act on a simply connected space $E$ by homeomorphisms, and let every point have an open neighbourhood $V$ such that $gV$ and $V$ are disjoint for all $g \ne 1$. You may use that the map $q$ from $E$ to $E/G$ is a covering. Prove that the group of loops of $E/G$ at $q(e)$ is isomorphic to $G$.
+++ hint
Send a loop to the $g$ such that its lift from $e$ ends at $ge$.
+++
Let $\gamma$ be a loop at $q(e)$. Its lift from $e$ ends in the orbit of $e$, so at $ge$ for some $g \in G$. There is only one such $g$, because no element except $1$ fixes a point. The end depends only on the class of $\gamma$. So we get a map $\varphi$ from the group of loops to $G$.

*It is a homomorphism.* Let $\tilde\gamma$ and $\tilde\delta$ be the lifts from $e$, with the ends $ge$ and $he$. The path $s \mapsto g \, \tilde\delta(s)$ is a lift of $\delta$ that begins at $ge$, and it ends at $ghe$. So the lift of $\gamma \cdot \delta$ from $e$ ends at $ghe$.

*It is surjective.* For $g \in G$ there is a path in $E$ from $e$ to $ge$. Its image is a loop, and $\varphi$ sends it to $g$.

*It is injective.* If $\varphi$ sends the class of $\gamma$ to $1$, the lift of $\gamma$ from $e$ is a loop. In $E$ it can be pulled to $e$. Following this deformation by $q$ one pulls $\gamma$ to $q(e)$.
:::
