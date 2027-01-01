---
id: dev.top.connected.group.small-steps
title: What does a group gain from being in one piece?
status: draft
commission: the reading "what-group-in-one-piece" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.group.small-steps/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

The rotations that carry a cube to itself form a group of [$24$ elements][^count]. In it there is a [normal subgroup][^normal] with four elements: the half turns about the three axes [through the centres of opposite faces][^cube], and the rotation that does nothing.

[^count]: The top face can go to each of the six faces, and then the cube can still be turned into four positions.

[^normal]: A subgroup $N$ of $G$ is *normal* if $g n g^{-1}$ is in $N$ for all $n$ in $N$ and all $g$ in $G$. We read products from right to left: $g n g^{-1}$ means first $g^{-1}$, then $n$, then $g$. [How few checks are enough?](/read/dev.grp.cosets.normality-on-generators.few-checks)

[^cube]: ![cube]
  Every rotation of the cube permutes these three axes. The four rotations are exactly those that carry each of the axes to itself. For such a rotation keeps the direction of each axis or reverses it. The number of reversed axes is even, since the determinant is $1$. If it is $0$, nothing moves, and if it is $2$, we have the half turn about the third axis. So the four form a subgroup. It is normal, for if $n$ carries each axis to itself, then $g n g^{-1}$ does so too.

Now take *all* rotations of space around one point. Is there a finite normal subgroup here too, with more than one element?

One could look for a suitable solid, and then for another, and one would never be sure. There are many solids. But the question can be decided without any solid. The main reason will be a property that says nothing about rotations: this group is in one piece. Besides this we shall need two facts. In a finite set of rotations each one stands apart from the others. And no rotation of space commutes with all the others, except the one that does nothing.

:::write guess line | A finite normal subgroup?
Is there one with more than one element among all rotations around a point? Guess, and say in one line what your guess rests on.
:::

## With a picture

Let us first use what we know about rotations. Every rotation $n$ of space around a point, except the one that does nothing, [turns about one line][^euler], its axis. What is $g n g^{-1}$ for another rotation $g$? First undo $g$, then turn about the axis of $n$, and then do $g$ again. So a point $gx$ goes to $g(nx)$. The points that stay where they are, are the points $gx$ with $nx = x$. So $g n g^{-1}$ is a rotation about the line to which $g$ carries the axis.

[^euler]: This is a theorem of Euler. A real $3 \times 3$ matrix with orthonormal columns and determinant $1$ leaves some line in place, point by point. [What does an orthogonal map look like?](/read/dev.lin.spectral.orthogonal.two-turns)

[^bases]: Take a unit vector on each of the two lines. Complete each of them to three unit vectors at right angles, both times in the order of a right-handed system. The linear map that carries the first three to the second three is a rotation. So a rotation can carry any unit vector to any other.

::live top-connected/conjugate

A rotation $g$ can carry the axis [to any other line through the centre][^bases], and there are infinitely many. Rotations about different lines are different, if they do something. So if $n$ is in a normal subgroup and does something, the subgroup is infinite. Hence a finite normal subgroup contains only the rotation that does nothing.

:::recall guess
There is none. A rotation that does something has infinitely many conjugates, at least one for each axis, and a normal subgroup contains all of them. In the plane it is different, as you will see. There all rotations around a point commute.
:::

The question is answered. But the proof has used lines and axes. What could we do in a group for which we have no picture?

Look once more at what happens. While $g$ changes gradually, $g n g^{-1}$ changes gradually. If it becomes another rotation, it has to *move* there. But in a finite set of rotations nothing can move gradually. Each of them has some distance from all the others, so whatever leaves its place would have to jump.

## Without a picture

For this thought we need to know what "a little" means in a group.

:::atom top.groups.definition | Topological groups
A *topological group* is a group with a topology such that the product $xy$ depends continuously on the pair $(x, y)$, and the inverse $x^{-1}$ continuously on $x$.
:::

The rotations of space around a point are such a group. Write each of them as [a matrix][^nine] with nine entries, and call two rotations near if their entries are near. The entries of a product are sums of products of entries, and the entries of the inverse are the same nine numbers in another order. So both depend continuously on the factors.

[^nine]: The columns are the images of the three unit vectors. The nine numbers form a point of $\mathbb R^9$, and the group is a part of this space. The inverse of a rotation is its transpose.

This group is in one piece, because [one can walk in it](/read/dev.top.connected.countable-holes.more-routes-than-holes). Take a rotation about some axis through some angle, keep the axis, and let the angle go down to $0$. This is a path to the rotation that does nothing.

Now let $G$ be any topological group in one piece, and let $N$ be a normal subgroup whose points stand apart. This means that [each element of $N$ has a neighbourhood that contains no other element of $N$][^discrete]. For the rotations this holds for every finite subgroup.

[^discrete]: One says that $N$ is *discrete*. With the topology of a part every subset of $N$ is then open.

Fix $n$ in $N$, and let $g$ run through $G$. The element $g n g^{-1}$ depends continuously on $g$, and it stays in $N$. The image of a connected space under a continuous map is [connected][^image]. But in $N$ only single points are connected: [its pieces](/read/dev.top.connected.components.people-who-never-meet) are its points. So $g n g^{-1}$ is always the same element. For $g = 1$ it is $n$. Hence $g n g^{-1} = n$ for all $g$, that is, $gn = ng$.

[^image]: [Can a space be painted so that nobody lives at a border?](/read/dev.top.connected.intervals.nobody-at-a-border) A space is connected if it has a point and is not the union of two disjoint nonempty open parts.

:::atom top.connected.group | What moves among separate points stands still
Let $G$ be a connected topological group, and let $N$ be a normal subgroup whose points stand apart. Then every element of $N$ commutes with every element of $G$.
:::

So a finite normal subgroup of the rotations can only contain rotations that commute with all others. Which are these? Let $n$ commute with every rotation $g$, and let $u$ be a unit vector on the axis of $n$, or any unit vector if $n$ does nothing. Then $nu = u$. So
$$n(gu) = g(nu) = gu .$$
So $gu$ stays in place too. But $gu$ can be any unit vector, as we have seen. So $n$ moves nothing.

:::pause
The rotations of the *plane* around a point are in one piece too. For each positive integer $k$ the rotations through multiples of $\frac{360}k$ degrees form a finite normal subgroup with $k$ elements. Why is this no contradiction?
+++
The theorem does not say that $N$ is small. It says that its elements commute with all others. Rotations of the plane around one point all commute with each other. In space we needed a second step. There every rotation leaves some direction in place, and if it commutes with all others, it leaves every direction in place. In the plane a rotation that does something leaves no direction in place, so the second step cannot begin.
:::

::drills standing-still

## Small steps lead everywhere

What else does a group gain from being in one piece? In a topological group all points look alike. If $V$ is a neighbourhood of $1$, then multiplication by $g$ carries it [to a neighbourhood $gV$ of $g$][^same]. Now suppose that the elements with some property form a subgroup, and that all elements of $V$ have the property. Then with $g$ all elements of $gV$ have it too. So it spreads from each point to the points near it.

[^same]: The map $x \mapsto gx$ is continuous, and it can be undone by $x \mapsto g^{-1} x$. So it is a homeomorphism from the group to itself.

*In one piece, an open subgroup is everything.* Let $H$ be a subgroup of $G$ that is an open set. [Its cosets $gH$][^cosets] are open too, for they are images of $H$ under homeomorphisms. All cosets other than $H$ together form an open set. So $H$ and the rest are two disjoint open sets. If $G$ is in one piece, then the rest is empty.

[^cosets]: ![cosets]
  An open subgroup and its cosets divide the group into open parts. In a group in one piece there can be only one part.

*Small steps generate.* Let $V$ be a neighbourhood of $1$, as small as one likes, and let $H$ consist of all products of finitely many elements of $V$ and their inverses. This is a subgroup. With $h$ it contains $hV$, a neighbourhood of $h$. So it is open, and therefore it is everything.

:::atom top.connected.group | Small steps
Let $G$ be a connected topological group. An open subgroup of $G$ is all of $G$. If $V$ is a neighbourhood of $1$, then every element of $G$ is a product of finitely many elements of $V$ and inverses of elements of $V$.
:::

A rotation through $170$ degrees is a product of $170$ rotations through one degree. This is no surprise. But the theorem speaks of every connected group, and of every neighbourhood.

:::pause no
Turn it round. In a topological group, let every neighbourhood of $1$ generate the whole group. Is the group in one piece?
+++
No. Take the fractions with addition. A neighbourhood of $0$ contains all fractions between $- \frac1k$ and $\frac1k$ for some positive integer $k$. Every fraction $q$ is a sum of such small ones. For take a positive integer $m > k|q|$. Then $\frac qm$ lies between $-\frac1k$ and $\frac1k$, and $m$ copies of it have the sum $q$. But the fractions fall apart at $\sqrt 2$.
:::

Now we can prove the theorem on normal subgroups [a second time][^second]. Let $N$ be normal with its points apart, and $n$ in $N$. The elements $g$ with $g n g^{-1} = n$ form a subgroup $H$. The element $n$ has a neighbourhood that contains no other element of $N$. For $g$ near $1$ the element $g n g^{-1}$ lies in this neighbourhood, and in $N$. So it is $n$. Hence $H$ contains a neighbourhood of $1$, and with it one of each of its elements. So $H$ is open, and it is everything.

[^second]: The first proof looks at the image of the whole group at once. The second looks only near $1$, and lets the group do the rest.

::proofs standing

::drills small-steps

## What each word is for

*In one piece.* Take the plane, and all rotations around a point together with [all reflections][^o2] in the lines through it. The rotations through $0$, $120$ and $240$ degrees form a finite normal subgroup. Let $s$ be the reflection in the line at the angle $a$, and $r$ the rotation through the angle $b$. In the plane $s$ sends the direction $t$ to $2a - t$, and it is its own inverse. So $s r s^{-1}$ sends $t$ to $2a - (2a - t + b) = t - b$. It is the rotation through $-b$. If $r$ is the rotation through $120$ degrees, then $s r s^{-1}$ is the one through $240$ degrees. So $r$ does not commute with $s$. This group is in two pieces, the rotations and the reflections. The rotations form a circle, which is connected, and multiplication by $s$ carries it onto the reflections. The determinant is continuous, and it is $1$ on the one circle and $-1$ on the other. While $g$ moves among the rotations, $g r g^{-1}$ stands still at $r$. If $g$ is a reflection, it stands still at the other place.

[^o2]: ![o2]
  Two circles, the rotations and the reflections. The three marked rotations form a normal subgroup. Conjugation by any reflection exchanges the last two.

*With points apart.* In the rotations of space take $N$ to be everything. This is a normal subgroup, and not all of its elements commute. Its points do not stand apart.

Is "finite" enough in place of "with points apart"? If the topology can keep points apart, yes. But take the six permutations of three things, and call only the empty set and the whole group open. Every map into this group is continuous, so it is a topological group. It is connected, since it cannot be divided into two nonempty open sets. The three permutations that do nothing or pass the things round in a ring form a normal subgroup with three elements, and two of them do not commute with everything. In this topology they do not stand apart.

*Normal.* If $N$ is not normal, then for some $n$ in $N$ and some $g$ the element $g n g^{-1}$ leaves $N$, and nothing holds it there. The half turn about a fixed line, together with the rotation that does nothing, is a finite subgroup of the rotations of space. It is not normal: if $g$ carries the line to another one, then $g n g^{-1}$ is the half turn about that other line.

:::note
*The piece of the neutral element.* If a group is in several pieces, [the piece that contains $1$ is a closed normal subgroup](/atom/top.connected.group). For the rotations and reflections of the plane it consists of the rotations.
:::

::drills each-word

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something depends continuously on a point of a connected space and has its values among separate points, it does not move at all.
- In a connected group a normal subgroup whose points stand apart commutes with everything.
- In a connected group look near the neutral element. Whatever defines a subgroup and holds near $1$ holds everywhere.
- To show that a subgroup of a connected group is everything, show that it is open.
- A picture found the answer. A proof without the picture showed how far it reaches.
:::

## Problems

:::write memory proof | From memory
Let $G$ be a connected topological group and $N$ a normal subgroup such that each element of $N$ has a neighbourhood in $G$ that contains no other element of $N$. Show that $gn = ng$ for all $g$ in $G$ and $n$ in $N$. Do not look back.
+++ hint
Fix $n$ and look at $g \mapsto g n g^{-1}$.
+++
Fix $n \in N$. The map $c : G \to N$ with $c(g) = g n g^{-1}$ has its values in $N$, because $N$ is normal. It is continuous, because products and inverses are. For each $m \in N$ the points $g$ with $c(g) = m$ form an open set, because $m$ has a neighbourhood without other elements of $N$. So the set of all $g$ with $c(g) = n$ is open, and so is the set of all $g$ with $c(g) \ne n$, a union of such sets. The first contains $1$. Since $G$ is connected, the second is empty. So $g n g^{-1} = n$ for all $g$, that is, $gn = ng$.
:::

:::write small-commute proof | If small elements commute
Let $G$ be a connected topological group and $V$ a neighbourhood of $1$.

(a) Suppose that $xy = yx$ for all $x$ and $y$ in $V$. Show that $G$ is commutative.

(b) Let $f$ and $g$ be homomorphisms from $G$ to some group, with $f(x) = g(x)$ for all $x$ in $V$. Show that $f = g$.

(c) Show with the rotations and reflections of the plane that both can fail if the group is not connected.

(d) Let $f$ be a continuous homomorphism from $G$ to a group in which every subset is open. Show that $f$ sends everything to the neutral element.
+++ hint
Every element of $G$ is a product of elements of $V$ and their inverses.
+++
(a) If $x$ commutes with $y$, it commutes with $y^{-1}$. So all elements of $V$ and their inverses commute with each other, and hence all their products. These are all elements of $G$.

(b) The elements $x$ with $f(x) = g(x)$ form a subgroup that contains $V$. So it is $G$.

(c) The rotations form a neighbourhood of $1$, since they are the part where the determinant is greater than $0$. Any two of them commute. But a reflection $s$ and the rotation $r$ through $90$ degrees do not. For $s r s^{-1} = r^{-1}$, as we saw under "What each word is for", and this is not $r$. For (b) take the determinant, and the homomorphism that is $1$ everywhere. They agree on the rotations and differ on the reflections.

(d) The image of $G$ is a connected part of a space in which every subset is open. So it is a single point. It contains the neutral element.
:::

:::write covering proof | A map with a small kernel
Let $G$ and $H$ be topological groups, let $G$ be connected, and let $f : G \to H$ be a continuous homomorphism that is one-to-one on some neighbourhood of $1$. Show that the kernel of $f$ lies in the centre of $G$, that is, that each of its elements commutes with all of $G$. Check this for the map $t \mapsto (\cos t, \sin t)$ from the real numbers with addition to the circle.
+++ hint
Why do the points of the kernel stand apart?
+++
Let $V$ be a neighbourhood of $1$ on which $f$ is one-to-one, and $K$ the kernel. In $V$ there is only one element with the value $f(1)$, namely $1$. So $V$ contains no other element of $K$. If $k \in K$, then $kV$ is a neighbourhood of $k$. An element $kv$ of it lies in $K$ only if $v$ lies in $K$, so only if $v = 1$. So the points of $K$ stand apart. A kernel is a normal subgroup. By the theorem its elements commute with all of $G$.

In the example the map is one-to-one on the interval from $-1$ to $1$, and the kernel consists of the multiples of $2 \pi$. The real numbers are commutative, so everything commutes anyway.
:::

:::write closed proof | Open subgroups are closed
Show that every open subgroup of a topological group is closed. Give an example of a closed subgroup that is not open. Show that a *closed* subgroup with only finitely many cosets is open.
+++ hint
What is the complement of a subgroup?
+++
The complement of $H$ is the union of the cosets $gH$ different from $H$. If $H$ is open, all cosets are open, so the complement is open, and $H$ is closed.

The integers form a subgroup of the real numbers with addition. It is closed, for the other numbers form a union of open intervals from $m$ to $m + 1$. It is not open, for no open interval around $0$ consists of integers only.

If $H$ is closed, all its cosets are closed. If they are finitely many, the union of all cosets other than $H$ is closed, so $H$ is open. In a connected group there is therefore no closed subgroup with finitely many cosets except the group itself.
:::
