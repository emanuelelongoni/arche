---
id: lesson.grp.actions.orbit-stabiliser
title: Orbits, stabilisers and the orbit–stabiliser theorem
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: Every statement here is about an action; the two axioms are used in each proof.
  - id: grp.foundations.subgroup
    reason: The proof that a stabiliser is a subgroup checks the three conditions of the subgroup test.
  - id: grp.cosets.coset
    reason: Proof A uses that two left cosets with a common element are equal. The solution of Exercise 11 uses the criterion that gH = hH exactly when h^{-1} g lies in H. Proof B uses only the definition of a left coset. The solution of Exercise 8 uses that distinct left cosets are disjoint and of equal size.
  - id: grp.cosets.index
    reason: The theorem is stated with the index of the stabiliser.
  - id: grp.cosets.index-multiplicative
    reason: The solution of Exercise 9 uses [G:H] = [G:N][N:H], for H ≤ N = N_G(H) ≤ G, to show that the number [G:N] of conjugates of H divides [G:H].
  - id: grp.cosets.centraliser
    reason: The example of conjugation in S_4 and the solution of Exercise 16 identify the stabiliser of an element under conjugation with its centraliser C_G(x).
  - id: grp.cosets.lagrange
    reason: Proof A turns the index of the stabiliser into a quotient of orders when the group is finite. Proof B does not use it.
  - id: grp.cosets.normal-subgroup
    reason: The proposition on stabilisers along an orbit is stated with conjugate subgroups and normal subgroups, and its proof uses that a normal subgroup equals each of its conjugates.
  - id: grp.cosets.normaliser
    reason: The false statement that points in one orbit have the same stabiliser says when a conjugate of a subgroup equals it, in terms of normalising. The solution of Exercise 9 uses the normaliser of a subgroup.
  - id: grp.products.direct-product
    reason: The connection to the product formula, in the front matter and in Connections, and the remark after Exercise 8 let the direct product H × K act on G by (h, k)·g = h g k^{-1}; no proof or solution on the default route uses it.
techniques: [tech.let-the-group-act, tech.fibres-are-cosets, tech.count-two-ways, tech.orbit-sizes-divide-the-order]
connections:
  - from: grp.cosets.lagrange
    rel: specialises
    to: grp.actions.orbit-stabiliser
    reason: Applying the counting form of the theorem (Proof B, which does not use Lagrange's theorem) to a finite group acting on the left cosets of a subgroup H gives |G| = [G:H]|H|.
  - from: grp.actions.orbit-stabiliser
    rel: same-idea-as
    to: grp.homs.first-isomorphism
    reason: Both show that the fibres of a map out of G are the cosets of one subgroup (a stabiliser, a kernel), and so obtain a bijection from a set of cosets onto the image.
  - from: grp.actions.class-equation
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The class equation is the partition of G into orbits under conjugation, with each orbit's size written as the index of a centraliser.
  - from: grp.actions.orbit-counting
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The count of pairs (g, x) with g·x = x is summed over x using |G_x| = |G| / |G·x|.
  - from: grp.cosets.product-formula
    rel: specialises
    to: grp.actions.orbit-stabiliser
    reason: 'For finite subgroups H and K of G, let the group H × K act on G by (h, k)·g = h g k^{-1}. The orbit of e is HK and its stabiliser is the set of pairs (h, h) with h in H ∩ K, so statement 2 of the theorem reads |H||K| = |HK| |H ∩ K|. Exercise 8 reaches the same formula by another action.'
checks:
  scripts: [checks/orbit_stabiliser.py]
  attack: {date: 2026-12-04, objections: 27, open: 0, note: "two attackers, each given only this file; first: 2 errors, 1 gap, 5 unclear, 10 nits; second, on the changed units: no errors, no gaps, 2 unclear, 7 nits; all answered"}
---

# Orbits, stabilisers and the orbit–stabiliser theorem

Throughout, $G$ is a group with identity $e$, and $G$ acts on a set $X$ on the left: $e \cdot x = x$ and $(gh) \cdot x = g \cdot (h \cdot x)$ for all $g, h \in G$ and $x \in X$ ([[grp.actions.action]]).

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-square-vertices-and-two-subsets check=attacked,script -->
**Two actions, counted the same way.**

*Case 1: the symmetries of a square, acting on its corners.* Label the corners of a square $1, 2, 3, 4$ anticlockwise. The square has eight symmetries. Write each as a permutation of the corners: $r = (1\,2\,3\,4)$ is the quarter turn anticlockwise and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$. The eight symmetries are

$$e,\quad r = (1\,2\,3\,4),\quad r^2 = (1\,3)(2\,4),\quad r^3 = (1\,4\,3\,2),\quad s = (2\,4),\quad rs = (1\,2)(3\,4),\quad r^2 s = (1\,3),\quad r^3 s = (1\,4)(2\,3).$$

Sort them by where they send corner $1$:

| Corner $1$ is sent to | by exactly these symmetries |
|---|---|
| $1$ | $e,\ s$ |
| $2$ | $r,\ rs$ |
| $3$ | $r^2,\ r^2 s$ |
| $4$ | $r^3,\ r^3 s$ |

*Case 2: the permutations of four objects, acting on pairs.* The group $S_4$ has $24$ elements. It permutes the six two-element subsets of the set with elements $1, 2, 3, 4$: a permutation $\sigma$ sends the subset with elements $a, b$ to the subset with elements $\sigma(a), \sigma(b)$. Fix the subset $P$ with elements $1$ and $2$, and let $Q$ be any of the six subsets. A permutation sends $P$ to $Q$ exactly when it sends $1$ and $2$ to the two elements of $Q$, in either order ($2$ ways), and then sends $3$ and $4$ to the two remaining elements, in either order ($2$ ways). So exactly $4$ permutations send $P$ to $Q$, whichever $Q$ is. For $Q = P$ the four are $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$.

**Prompt.** In each case there is a group, a chosen point, the set of places the point can be sent, and the set of group elements that leave the point where it is. Write down the sizes of those sets in each case. What relation holds in both? In Case 1, look at the rows of the table: how is each row obtained from the first row?

<details>
<summary>What the two cases share</summary>

In Case 1 the point can go to $4$ places and $2$ symmetries leave it fixed: $4 \times 2 = 8$. In Case 2 the point can go to $6$ places and $4$ permutations leave it fixed: $6 \times 4 = 24$. In both, the number of places times the number of elements fixing the point is the order of the group.

The reason is visible in the table. The first row, $e$ and $s$, is the set of symmetries fixing corner $1$; call it $H$. The second row is $rH$: multiply each element of $H$ on the left by $r$. The third is $r^2 H$ and the fourth is $r^3 H$. The rows are the left cosets of $H$, one for each place corner $1$ can go, and all cosets of $H$ have the same size as $H$. The same happens in Case 2: the four permutations sending $P$ to $Q$ are $\tau H$ for any one permutation $\tau$ sending $P$ to $Q$, where $H$ is the set of four permutations fixing $P$.

</details>

## Statements

<!-- unit: kind=definition id=grp.actions.orbit check=attacked -->
**Definition (orbit).** The *orbit* of a point $x \in X$ is the set of points that elements of $G$ send $x$ to:

$$G \cdot x = \lbrace g \cdot x : g \in G \rbrace .$$

The action is *transitive* if $X$ is not empty and is a single orbit, that is, $G \cdot x = X$ for some (equivalently, every) $x \in X$.

<!-- unit: kind=theorem id=grp.actions.orbits-partition check=attacked -->
**Proposition (orbits partition the set).** Define a relation on $X$ by $x \sim y$ when $y = g \cdot x$ for some $g \in G$. This is an equivalence relation, and its classes are the orbits. So every point of $X$ lies in exactly one orbit, and two orbits are either equal or disjoint.

<!-- unit: kind=definition id=grp.actions.stabiliser check=attacked -->
**Definition and proposition (stabiliser).** The *stabiliser* of a point $x \in X$ is the set of elements of $G$ that leave $x$ where it is:

$$G_x = \lbrace g \in G : g \cdot x = x \rbrace .$$

It is a subgroup of $G$. A point $x$ with $G_x = G$ is a *fixed point* of the action.

<!-- unit: kind=theorem id=grp.actions.transporter-is-coset check=attacked -->
**Lemma (the elements carrying $x$ to $y$ form a coset).** Let $x \in X$ and $h \in G$, and put $y = h \cdot x$. Then

$$\lbrace g \in G : g \cdot x = y \rbrace = h G_x .$$

So the set of elements carrying $x$ to a given point of its orbit is a left coset of the stabiliser $G_x$.

<!-- unit: kind=theorem id=grp.actions.orbit-stabiliser check=attacked -->
**Theorem (orbit–stabiliser).** Let $x \in X$. The rule $g G_x \mapsto g \cdot x$ is a well-defined bijection from the set of left cosets of $G_x$ in $G$ to the orbit $G \cdot x$. Consequently:

1. $|G \cdot x| = [G : G_x]$. This holds for every group, finite or not, as an equality of cardinals.
2. If $G$ is finite, then $|G| = |G \cdot x| \cdot |G_x|$. In particular the size of every orbit divides the order of $G$.

Nothing is assumed about $X$: it may be infinite, and the action need not be transitive.

<!-- unit: kind=theorem id=grp.actions.stabilisers-conjugate check=attacked -->
**Proposition (stabilisers along an orbit are conjugate).** For $x \in X$ and $g \in G$,

$$G_{g \cdot x} = g\, G_x\, g^{-1} .$$

So the stabilisers of two points in the same orbit are conjugate subgroups. In particular they have the same order, and if one of them is normal in $G$ they are equal.

## Proofs

<!-- unit: kind=proof id=grp.actions.orbits-partition.proof-check-equivalence of=grp.actions.orbits-partition check=attacked -->
**Proof that the orbits partition $X$.**

*Idea.* Each of the three properties of an equivalence relation comes from one feature of a group: the identity, inverses, products.

*Reflexive.* For $x \in X$ we have $x = e \cdot x$ by the first axiom of an action, so $x \sim x$.

*Symmetric.* Suppose $x \sim y$, say $y = g \cdot x$. Then $g^{-1} \cdot y = g^{-1} \cdot (g \cdot x) = (g^{-1} g) \cdot x = e \cdot x = x$, using the second axiom and then the first. So $y \sim x$.

*Transitive.* Suppose $x \sim y$ and $y \sim z$, say $y = g \cdot x$ and $z = h \cdot y$. Then $z = h \cdot (g \cdot x) = (hg) \cdot x$ by the second axiom, so $x \sim z$.

The class of $x$ is the set of all $y$ with $x \sim y$, which is $\lbrace g \cdot x : g \in G \rbrace = G \cdot x$. The classes of an equivalence relation partition the set it is defined on, so the orbits partition $X$. $\blacksquare$

*Uses.* [[grp.actions.action]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.stabiliser.proof-subgroup-test of=grp.actions.stabiliser check=attacked -->
**Proof that $G_x$ is a subgroup.**

*Idea.* Check the three conditions of the subgroup test; each follows from an axiom of an action.

*Identity.* $e \cdot x = x$, so $e \in G_x$.

*Products.* If $g, h \in G_x$ then $(gh) \cdot x = g \cdot (h \cdot x) = g \cdot x = x$, so $gh \in G_x$.

*Inverses.* If $g \in G_x$ then $g^{-1} \cdot x = g^{-1} \cdot (g \cdot x) = (g^{-1} g) \cdot x = e \cdot x = x$, where the first step replaces $x$ by $g \cdot x$, which equals $x$. So $g^{-1} \in G_x$.

By the subgroup test ([[grp.foundations.subgroup]]), $G_x$ is a subgroup of $G$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.foundations.subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.transporter-is-coset.proof-translate-back of=grp.actions.transporter-is-coset check=attacked -->
**Proof of the lemma.**

*Idea.* An element $g$ carries $x$ to $h \cdot x$ exactly when $h^{-1} g$ carries $x$ to itself.

Let $g \in G$. Acting by $h^{-1}$ on both sides of the equation $g \cdot x = h \cdot x$ gives $(h^{-1} g) \cdot x = (h^{-1} h) \cdot x = x$; acting by $h$ on both sides of $(h^{-1} g) \cdot x = x$ gives back $g \cdot x = h \cdot x$. So

$$g \cdot x = h \cdot x \iff (h^{-1} g) \cdot x = x \iff h^{-1} g \in G_x \iff g \in h G_x .$$

The last step holds because $h^{-1} g = k$ with $k \in G_x$ is the same as $g = hk$ with $k \in G_x$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.stabiliser]].
*Packaging.* Direct; a chain of equivalences.

<!-- unit: kind=proof id=grp.actions.orbit-stabiliser.proof-coset-bijection of=grp.actions.orbit-stabiliser check=attacked -->
**Proof A of the orbit–stabiliser theorem: a bijection from cosets to points.**

*Idea.* Two elements of $G$ send $x$ to the same point exactly when they lie in the same left coset of $G_x$. So "which coset" and "which point" carry the same information.

Write $H = G_x$, a subgroup by [[grp.actions.stabiliser]]. For $g, h \in G$, the lemma [[grp.actions.transporter-is-coset]] gives $g \cdot x = h \cdot x$ if and only if $g \in hH$, and $g \in hH$ if and only if $gH = hH$, because two left cosets are equal as soon as they share an element ([[grp.cosets.coset]]) and, conversely, if $gH = hH$ then $g = ge \in gH = hH$. So

$$gH = hH \iff g \cdot x = h \cdot x . \qquad (\ast)$$

Define $\varphi$ from the set of left cosets of $H$ to $G \cdot x$ by $\varphi(gH) = g \cdot x$.

*$\varphi$ is well defined.* A coset can be written as $gH$ in many ways. If $gH = hH$ then $g \cdot x = h \cdot x$ by the forward direction of $(\ast)$, so the value does not depend on the element chosen to name the coset.

*$\varphi$ is injective.* If $\varphi(gH) = \varphi(hH)$, that is $g \cdot x = h \cdot x$, then $gH = hH$ by the backward direction of $(\ast)$.

*$\varphi$ is surjective.* Every point of the orbit is $g \cdot x$ for some $g \in G$, by the definition of the orbit, and $g \cdot x = \varphi(gH)$.

So $\varphi$ is a bijection. The index $[G : H]$ is by definition the number of left cosets of $H$ ([[grp.cosets.index]]), which gives statement 1. If $G$ is finite, Lagrange's theorem ([[grp.cosets.lagrange]]) gives $|G| = [G : H] \cdot |H|$, and replacing $[G:H]$ by $|G \cdot x|$ gives statement 2. $\blacksquare$

*Uses.* [[grp.actions.transporter-is-coset]], [[grp.cosets.coset]], [[grp.cosets.index]], and for statement 2 [[grp.cosets.lagrange]].
*Packaging.* Direct: an explicit bijection.

<!-- unit: kind=proof id=grp.actions.orbit-stabiliser.proof-count-fibres of=grp.actions.orbit-stabiliser check=attacked -->
**Proof B of statement 2: count $G$ by where its elements send $x$.**

*Idea.* Sort the elements of a finite group $G$ into piles according to the point they send $x$ to, as in the table of Case 1. There is one pile for each point of the orbit, and every pile has $|G_x|$ elements.

Let $G$ be finite. For each point $y$ of the orbit $G \cdot x$ let $T_y = \lbrace g \in G : g \cdot x = y \rbrace$. Every $g \in G$ lies in exactly one of these sets, namely $T_{g \cdot x}$. So $G$ is the disjoint union of the sets $T_y$ as $y$ runs over the orbit, and

$$|G| = \sum_{y \in G \cdot x} |T_y| .$$

Fix $y$ in the orbit and choose $h \in G$ with $h \cdot x = y$. By the lemma [[grp.actions.transporter-is-coset]], $T_y = h G_x$. The map $k \mapsto hk$ from $G_x$ to $h G_x$ is surjective by the definition of $h G_x$ and injective because $hk = hk'$ implies $k = k'$ on multiplying by $h^{-1}$. So $|T_y| = |G_x|$ for every $y$ in the orbit. The sum therefore has $|G \cdot x|$ terms, each equal to $|G_x|$:

$$|G| = |G \cdot x| \cdot |G_x| . \qquad \blacksquare$$

*Uses.* [[grp.actions.transporter-is-coset]] and nothing else; in particular not [[grp.cosets.lagrange]].
*Packaging.* Direct: a count of one set, sorted into equal piles.

**Comparing the two proofs.** They rest on the same fact, the lemma, so by the standard of this library they are one idea in two forms, not two ideas. They differ in what they deliver and in what they need.

- Proof A gives a bijection, so it works for infinite groups and infinite orbits, and it gives more than a count: the bijection respects the action ($\varphi(k \cdot gH) = k \cdot \varphi(gH)$ where $G$ acts on cosets by $k \cdot gH = kgH$), which is the starting point of [[grp.actions.transitive-is-coset-action]]. For the formula with orders it needs Lagrange's theorem.
- Proof B needs $G$ to be finite and gives only the count, but it is self-contained. Applied to a finite group $G$ acting on the left cosets of a subgroup $H$ by $k \cdot gH = kgH$, where the orbit of the coset $H$ is the set of all cosets and its stabiliser is $H$, it gives $|G| = [G : H] \cdot |H|$. That is Lagrange's theorem, so Proof B proves Lagrange's theorem again instead of using it.

No proof of this theorem by a different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.actions.stabilisers-conjugate.proof-move-the-condition of=grp.actions.stabilisers-conjugate check=attacked -->
**Proof that $G_{g \cdot x} = g G_x g^{-1}$.**

*Idea.* An element $h$ fixes $g \cdot x$ exactly when $g^{-1} h g$ (apply $g$, then $h$, then undo $g$) fixes $x$.

Let $h \in G$. Then

$$h \in G_{g \cdot x} \iff h \cdot (g \cdot x) = g \cdot x \iff (g^{-1} h g) \cdot x = x \iff g^{-1} h g \in G_x \iff h \in g G_x g^{-1} .$$

The second equivalence is obtained by acting by $g^{-1}$ on both sides in one direction and by $g$ in the other, together with both axioms of an action. The last holds because $g^{-1} h g = k$ with $k \in G_x$ is the same as $h = g k g^{-1}$ with $k \in G_x$.

For the consequences: the map $k \mapsto g k g^{-1}$ is a bijection from $G_x$ to $g G_x g^{-1}$ with inverse $m \mapsto g^{-1} m g$, so the two stabilisers have the same order. If $G_x$ is normal in $G$ then $g G_x g^{-1} = G_x$ for every $g$, so all the stabilisers along the orbit equal $G_x$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.stabiliser]], and for the last consequence [[grp.cosets.normal-subgroup]].
*Packaging.* Direct; a chain of equivalences.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-cube-rotations check=attacked,script -->
**Example (the rotations of a cube).** Let $G$ be the set of rotations of space that carry a cube to itself, the identity included. How many are there?

*$G$ is a group, and its elements fix the centre.* Three facts of geometry are taken as known: a rotation of space other than the identity fixes exactly the points of its axis; the composite of two rotations about axes through one point is the identity or a rotation about an axis through that point; and a rotation carries the centroid of a finite set of points to the centroid of their images. A rotation in $G$ permutes the eight vertices of the cube, so it fixes their centroid, the centre $O$ of the cube; likewise, if it carries a face to itself, it fixes the centroid of the four corners of that face, which is the centre of the face. So every element of $G$ other than the identity is a rotation about an axis through $O$. By the second fact, the composite of two elements of $G$ is a rotation or the identity, and it carries the cube to itself. The inverse of an element of $G$ is the rotation about the same axis through the opposite angle, and it also carries the cube to itself. So $G$ is a group under composition. Let $G$ act on the set of the six faces.

Place the cube with its vertices at the eight points $(\pm 1, \pm 1, \pm 1)$ of space, written $(a, b, c)$, so that $O$ is the origin and the top face lies in the plane $c = 1$, with centre $C = (0, 0, 1)$.

*The orbit of a face.* The quarter turn about the vertical axis, the line $OC$, is the map $(a, b, c) \mapsto (-b, a, c)$. The quarter turn about the horizontal axis through the centres of the faces in the planes $a = 1$ and $a = -1$ is the map $(a, b, c) \mapsto (a, -c, b)$. Each permutes the eight vertices, so each carries the cube to itself. The second carries the top face to the side face in the plane $b = -1$, and applying it twice carries the top face to the bottom face, in the plane $c = -1$. Applying the first once, twice and three times carries the face in the plane $b = -1$ to the faces in the planes $a = 1$, $b = 1$ and $a = -1$. So the orbit of the top face is all six faces.

*The stabiliser of a face.* A rotation in $G$ fixes the centre $O$ of the cube. If it also carries the top face to itself, it fixes the centre $C$ of that face. Both were shown above. A rotation of space other than the identity fixes exactly the points of its axis, so a rotation fixing the two points $O$ and $C$ is the identity or a rotation about the line $OC$. Such a rotation carries the top face, a square in a plane perpendicular to $OC$ with centre $C$, to itself, so its angle is a multiple of a quarter turn. These four rotations are the powers of the quarter turn $(a, b, c) \mapsto (-b, a, c)$, which carries the cube to itself, so all four lie in $G$. So the stabiliser of the top face has exactly $4$ elements.

By [[grp.actions.orbit-stabiliser]], $|G| = 6 \times 4 = 24$.

The same group acts on the $8$ vertices and on the $12$ edges. Now that $|G| = 24$ is known, the theorem gives the size of an orbit from the size of a stabiliser, and that shows each of these two actions is transitive. The coordinates are those placed above.

*Vertices.* Let $v$ be the vertex $(1, 1, 1)$. A rotation in $G$ fixing $v$ fixes $O$ and $v$, so it is the identity or a rotation about the line $Ov$, a long diagonal of the cube. It carries edges of the cube to edges, so it permutes the three edges that meet at $v$. These are spaced a third of a turn apart round the line $Ov$: their other ends $(-1, 1, 1)$, $(1, -1, 1)$ and $(1, 1, -1)$ lie in the plane $a + b + c = 1$, which is perpendicular to $Ov$, and they are the corners of an equilateral triangle with sides of length $2\sqrt{2}$ whose centre $(1/3, 1/3, 1/3)$ lies on $Ov$. So its angle is a multiple of a third of a turn. A third of a turn about $Ov$ in one direction is the map $(a, b, c) \mapsto (c, a, b)$, which permutes the eight vertices and so carries the cube to itself; applying it twice gives the third of a turn in the other direction. So the stabiliser of $v$ has $3$ elements, and by [[grp.actions.orbit-stabiliser]] the orbit of $v$ has $24 / 3 = 8$ elements: all the vertices.

*Edges.* Let $E$ be the edge joining $(1, 1, 1)$ to $(1, 1, -1)$, and let $M = (1, 1, 0)$ be its midpoint. A rotation in $G$ carrying $E$ to itself permutes the two ends of $E$, so it fixes $M$ as well as $O$, and it is the identity or a rotation about the line $OM$. The edge $E$ is a segment through $M$ perpendicular to $OM$, and a rotation about $OM$ carries such a segment to itself only when its angle is a multiple of a half turn. The half turn about $OM$ is the map $(a, b, c) \mapsto (b, a, -c)$, which permutes the eight vertices and so carries the cube to itself. So the stabiliser of $E$ has $2$ elements, and the orbit of $E$ has $24 / 2 = 12$ elements: all the edges.

Both actions are transitive, then, and by [[grp.actions.stabilisers-conjugate]] every vertex has a stabiliser of $3$ elements and every edge a stabiliser of $2$ elements.

<!-- unit: kind=example id=grp.actions.eg-grid-under-quarter-turns check=attacked,script -->
**Example (an action with orbits of different sizes).** Let $C_4 = \langle r \rangle$ act on the nine cells of a $3 \times 3$ grid, $r$ acting as a quarter turn about the centre. There are three orbits: the centre cell alone, the four corner cells, and the four cells in the middle of the sides. The stabiliser of the centre cell is all of $C_4$ ($1 \times 4 = 4$) and the stabiliser of any other cell is trivial ($4 \times 1 = 4$). The orbit sizes $1, 4, 4$ add up to $9$, the number of cells, and each divides $4$, the order of the group.

<!-- unit: kind=example id=grp.actions.eg-conjugation-in-s4 check=attacked,script -->
**Example (conjugation: orbits are conjugacy classes).** A group acts on itself by $g \cdot x = g x g^{-1}$. The orbit of $x$ is its conjugacy class and the stabiliser of $x$ is its centraliser $C_G(x)$, the set of elements commuting with $x$ ([[grp.cosets.centraliser]]). So the size of a conjugacy class is the index of a centraliser. In $S_4$ the class of the transposition $(1\,2)$ consists of the six transpositions, so the centraliser of $(1\,2)$ has $24 / 6 = 4$ elements; they are $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$. This is developed in [[grp.actions.class-equation]].

<!-- unit: kind=example id=grp.actions.eg-translations-of-the-line check=attacked -->
**Example (an infinite group).** Let the group $\mathbb{Z}$ under addition act on the real line by $n \cdot x = x + n$. The orbit of $x$ is $\lbrace x + n : n \in \mathbb{Z} \rbrace$, which is infinite, and the stabiliser of $x$ is $\lbrace 0 \rbrace$. Statement 1 of the theorem says the orbit is in bijection with the cosets of $\lbrace 0 \rbrace$, that is with $\mathbb{Z}$ itself; the bijection is $n \mapsto x + n$. Statement 2 does not apply.

<!-- unit: kind=false-statement id=grp.actions.false-all-orbits-same-size check=attacked -->
**False: "all orbits of an action of a finite group have the same size."**

*Why it is tempting.* Stabilisers along one orbit all have the same order, and every orbit size divides $|G|$, so the orbits look as though they should match.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$ act on a set with three elements $1, 2, 3$, with $t$ swapping $1$ and $2$ and fixing $3$. The orbits are the set with elements $1, 2$ and the set with the single element $3$.

*Where the argument fails.* [[grp.actions.stabilisers-conjugate]] compares $G_x$ with $G_y$ only when $y = g \cdot x$. Points in different orbits have unrelated stabilisers: here $G_1$ is trivial and $G_3 = C_2$.

<!-- unit: kind=false-statement id=grp.actions.false-orbit-size-divides-set check=attacked -->
**False: "the size of every orbit divides the size of $X$."**

*Why it is tempting.* It is the statement of the theorem with the wrong set: orbit sizes divide $|G|$, not $|X|$.

*Witness.* The same action: an orbit of size $2$ in a set of size $3$.

*Where the argument fails.* The orbits partition $X$, so their sizes add up to $|X|$. Nothing makes them equal, so nothing makes them divide the total.

<!-- unit: kind=false-statement id=grp.actions.false-same-orbit-same-stabiliser check=attacked,script -->
**False: "points in the same orbit have the same stabiliser."**

*Why it is tempting.* They have stabilisers of the same order, and in many first examples (any abelian group) the stabilisers are equal.

*Witness.* $S_3$ acting on a set with elements $1, 2, 3$. The stabiliser of $1$ is $\lbrace e, (2\,3) \rbrace$ and the stabiliser of $2$ is $\lbrace e, (1\,3) \rbrace$. No smaller group will do: a group of order less than $6$ is abelian, and then conjugate subgroups are equal.

*Where the argument fails.* The stabilisers are conjugate, $G_{g \cdot x} = g G_x g^{-1}$, and a conjugate of a subgroup equals it only when $g$ normalises the subgroup.

<!-- unit: kind=false-statement id=grp.actions.false-equal-stabilisers-same-orbit check=attacked -->
**False: "if two points have the same stabiliser, they lie in the same orbit."**

*Why it is tempting.* It is the converse of a true-sounding statement, and for a transitive action there is nothing to check.

*Witness.* Let any group act on a set with two elements by $g \cdot x = x$ for all $g$ and $x$. Both points have stabiliser $G$ and each is an orbit on its own. The grid example gives a less degenerate witness: a corner cell and a side cell both have trivial stabiliser and lie in different orbits.

*Where the argument fails.* The stabiliser of $x$ determines the orbit of $x$ only up to a bijection that respects the action, by Proof A. It does not say where in $X$ the orbit sits.

<!-- unit: kind=false-statement id=grp.actions.false-monoid-orbit-stabiliser check=attacked,script -->
**False: "the orbit–stabiliser count holds when a monoid acts" (the hypothesis that $G$ has inverses, dropped).**

*Why it is tempting.* The definitions of action, orbit and stabiliser make sense for a monoid, and the statement mentions no inverses.

*Witness.* Let $X$ have three elements $p, q, r$, and let $M$ consist of three maps from $X$ to $X$: the identity map, the constant map $c_q$ with value $q$, and the constant map $c_r$ with value $r$. A composite of two of these is again one of them, so $M$ is a monoid under composition, with three elements, acting on $X$. The orbit of $q$ is the set with elements $q$ and $r$, of size $2$. The elements of $M$ fixing $q$ are the identity and $c_q$, so the stabiliser has size $2$. But $2 \times 2 = 4 \ne 3$, and $2$ does not even divide $3$.

*Where the argument fails.* At both places where Proof B uses an inverse. Write $\mathrm{id}$ for the identity map and $M_q = \lbrace \mathrm{id}, c_q \rbrace$ for the stabiliser of $q$. The lemma [[grp.actions.transporter-is-coset]] acts by $h^{-1}$, and its conclusion fails here for $h = c_q$: the identity carries $q$ to $c_q \cdot q = q$ but does not lie in $c_q M_q = \lbrace c_q \circ \mathrm{id},\ c_q \circ c_q \rbrace = \lbrace c_q \rbrace$. Proof B then cancels $h$ from $hk = hk'$, and that fails here for $h = c_r$: $c_r \circ \mathrm{id} = c_r \circ c_q = c_r$, so the translate $c_r M_q = \lbrace c_r \rbrace$ has one element although $M_q$ has two. Proof B is free to choose $h$ for each pile, though, and with $h = \mathrm{id}$ for the pile over $q$ and $h = c_r$ (the only choice) for the pile over $r$ the lemma's conclusion does hold: the elements carrying $q$ to $q$ are $\mathrm{id}\, M_q = M_q$, and the element carrying $q$ to $r$ is the one element of $c_r M_q$. With these choices the cancellation alone breaks the count. The piles are unequal: two elements carry $q$ to $q$ and one carries $q$ to $r$.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** $S_4$ acts on the set of ordered pairs $(i, j)$ with $i, j$ distinct elements of the set with elements $1, 2, 3, 4$, by $\sigma \cdot (i, j) = (\sigma(i), \sigma(j))$. Find the orbit of $(1, 2)$, the stabiliser of $(1, 2)$, and the sizes of both.

<details>
<summary>Solution</summary>

**Answer.** The orbit is the set of all $12$ ordered pairs. The stabiliser is $\lbrace e, (3\,4) \rbrace$, of order $2$.

*Orbit.* Given a pair $(i, j)$ with $i \ne j$, let $k, l$ be the other two elements. The permutation sending $1 \mapsto i$, $2 \mapsto j$, $3 \mapsto k$, $4 \mapsto l$ carries $(1, 2)$ to $(i, j)$. So every one of the $4 \times 3 = 12$ pairs is in the orbit.

*Stabiliser.* $\sigma \cdot (1, 2) = (1, 2)$ means $\sigma(1) = 1$ and $\sigma(2) = 2$. Then $\sigma$ permutes $3$ and $4$ among themselves, so $\sigma$ is $e$ or $(3\,4)$.

*Check.* $12 \times 2 = 24 = |S_4|$, as [[grp.actions.orbit-stabiliser]] requires.

**Techniques.** None from the registry. The action is given in the statement, and the orbit and the stabiliser are read off from their definitions.

**Where else.** The same count with ordered $k$-tuples of distinct elements gives $|S_n| = n(n-1)\cdots(n-k+1) \cdot |S_{n-k}|$, and with ordered bases in place of tuples it gives the order of a general linear group ([[grp.linear.order-of-gl]]). An action that is transitive on the ordered $k$-tuples of distinct points is called $k$-transitive, so this exercise shows that $S_4$ is $2$-transitive on four points; multiply transitive actions belong to the cluster on permutation groups.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** The group $D_6$ of the twelve symmetries of a regular hexagon acts on each of the following sets. In each case find the size of the orbit of one element and list the symmetries in its stabiliser.

(a) The six vertices.
(b) The three long diagonals, each joining two opposite vertices.
(c) The two equilateral triangles whose corners are alternate vertices of the hexagon.

<details>
<summary>Solution</summary>

**Answer.** (a) Orbit of size $6$; stabiliser of order $2$. (b) Orbit of size $3$; stabiliser of order $4$. (c) Orbit of size $2$; stabiliser of order $6$.

Place the vertices at angles $0^\circ, 60^\circ, \dots, 300^\circ$ on a circle. The symmetries are the six rotations by multiples of $60^\circ$, the three reflections in lines through two opposite vertices, and the three reflections in lines through the midpoints of two opposite sides.

(a) Rotations carry the vertex at $0^\circ$ to every vertex, so the orbit has size $6$ and the stabiliser has order $12/6 = 2$. It consists of the identity and the reflection in the line through the vertices at $0^\circ$ and $180^\circ$.

(b) Rotation by $60^\circ$ carries each long diagonal to the next, so the orbit has size $3$ and the stabiliser has order $12/3 = 4$. For the diagonal joining the vertices at $0^\circ$ and $180^\circ$ it consists of the identity, the half turn, the reflection in the line containing that diagonal, and the reflection in the perpendicular line through the centre (which passes through the midpoints of two opposite sides). Each of these four carries the diagonal to itself, and there are exactly four, so that is the whole stabiliser.

(c) Rotation by $60^\circ$ swaps the two triangles, so the orbit has size $2$ and the stabiliser has order $12/2 = 6$. For the triangle with corners at $0^\circ, 120^\circ, 240^\circ$ it consists of the rotations by $0^\circ, 120^\circ, 240^\circ$ and the three reflections in lines through opposite vertices, each of which passes through one corner of the triangle and swaps the other two.

In each part, the stabiliser was found by computing its order from the theorem first and then exhibiting that many symmetries that fix the object.

**Techniques.** None from the registry. The actions are given in the statement, and the order of each stabiliser is taken from [[grp.actions.orbit-stabiliser]] before its elements are found.

**Where else.** The stabilisers in (b) and (c) are subgroups of index $3$ and $2$; the action on their cosets is the same as the action on the diagonals and on the triangles, by [[grp.actions.transitive-is-coset-action]]. The data sheet of the dihedral groups is [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.03 form=compute marking=rule level=2 check=attacked -->
**Exercise 3.** A regular dodecahedron has $12$ faces, each a regular pentagon, and $20$ vertices; three faces meet at each vertex. Take as known that for any two faces some rotation of space carries the solid to itself and the first face to the second, and that a rotation by a fifth of a turn about the axis through the centre of the solid and the centre of any face carries the solid to itself.

(a) How many rotations of space, the identity included, carry the dodecahedron to itself?
(b) Without assuming anything further about the solid, find the size of the orbit of a vertex under these rotations.

<details>
<summary>Solution</summary>

**Answer.** (a) $60$. (b) $20$: the rotations act transitively on the vertices.

(a) Let $G$ be the set of rotations of space carrying the solid to itself, the identity included. A rotation carries the centroid of a finite set of points to the centroid of their images. A rotation in $G$ permutes the $20$ vertices, so it fixes their centroid, the centre $O$ of the solid; likewise, if it carries a face to itself, it fixes the centroid of the five corners of that face, which is the centre of the face. The composite of two rotations about axes through $O$ is the identity or a rotation about an axis through $O$ (a fact of geometry, taken as known), so the composite of two elements of $G$ is in $G$. The inverse of an element of $G$ is the rotation about the same axis through the opposite angle, and it carries the solid to itself. So $G$ is a group. Let it act on the $12$ faces. The orbit of a face is all $12$ faces, by what we were told. A rotation in $G$ carrying a face $F$ to itself fixes $O$ and the centre $C$ of $F$, so it is the identity or a rotation about the line $OC$, because a rotation other than the identity fixes only the points of its axis. It carries the regular pentagon $F$, which lies in a plane perpendicular to $OC$ (a fact of geometry, taken as known) with centre $C$, to itself, so its angle is a multiple of a fifth of a turn. All five such rotations lie in $G$, by what we were told. So $|G_F| = 5$ and $|G| = 12 \times 5 = 60$.

(b) Let $v$ be a vertex. A rotation in $G$ fixing $v$ fixes $O$ and $v$, so it is the identity or a rotation about the line $Ov$. It permutes the three faces that meet at $v$. If it carries one of those three faces to itself then it fixes the centre of that face. That centre is not on the line $Ov$: the line meets the plane of the face only at $v$, because $O$ is not in that plane, and the centre of the face is not $v$. A rotation about the line $Ov$ that fixes a point off that line is the identity. Hence two different elements $g, h$ of $G_v$ carry a given one of the three faces to different faces: if they carried it to the same face, $h^{-1} g$ would carry it to itself, so $h^{-1} g$ would be the identity. So $|G_v| \le 3$. By [[grp.actions.orbit-stabiliser]], $|G \cdot v| = 60 / |G_v| \ge 20$. There are only $20$ vertices. So the orbit of $v$ is the set of all $20$ vertices and $|G_v| = 3$.

The count in (b) proved transitivity on vertices without constructing a single rotation: the orbit was too large to be anything but everything.

**Techniques.** [[tech.let-the-group-act]].

**Where else.** The same squeeze (an orbit whose size is forced from below by a bound on the stabiliser) appears in [[grp.sylow.simple-of-order-60]], where this group is identified with $A_5$, and in [[grp.linear.finite-subgroups-of-so3]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) Whenever a group of order $15$ acts on a set with $7$ elements, some point is fixed by every element of the group.
(b) Whenever a group of order $15$ acts on a set with $8$ elements, some point is fixed by every element of the group.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) The orbits partition the set ([[grp.actions.orbits-partition]]) and the size of each divides $15$ ([[grp.actions.orbit-stabiliser]]), so each orbit has size $1$, $3$, $5$ or $15$, and the sizes add up to $7$. An orbit of size $15$ is impossible in a set of $7$ elements. If no orbit had size $1$ we would have $7 = 3a + 5b$ with $a, b \ge 0$ whole numbers; $b = 0$ gives $3a = 7$ and $b = 1$ gives $3a = 2$, and $b \ge 2$ is too large. Neither has a solution. So some orbit has size $1$, and its point is fixed by every element.

(b) $8 = 3 + 5$, so the argument of (a) leaves room for an action with no fixed point, and there is one. Let $g = (1\,2\,3)(4\,5\,6\,7\,8)$ in $S_8$. Its order is the least common multiple of $3$ and $5$, which is $15$, so the subgroup it generates is a group of order $15$. It acts on the set with elements $1, \dots, 8$ with orbits of sizes $3$ and $5$ and no fixed point.

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[grp.actions.fixed-point-congruence]] is the same argument when the group has prime power order; [[grp.actions.cauchy]] and [[grp.sylow.counting]] are proved with it.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Let a finite group $G$ act on a set $X$, let $H$ be a subgroup of $G$ acting on $X$ by the same rule, and let $x \in X$. Then the size of the orbit $H \cdot x$ divides the size of the orbit $G \cdot x$.

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* Let $G = S_3$ act on the set with elements $1, 2, 3$, and let $H = \lbrace e, (1\,2) \rbrace$. Then $G \cdot 1$ has size $3$ and $H \cdot 1$ is the set with elements $1, 2$, of size $2$, which does not divide $3$.

*What is true.* $H \cdot x \subseteq G \cdot x$, the size of $H \cdot x$ divides $|H|$, and the size of $G \cdot x$ divides $|G|$. The orbit $G \cdot x$ is a union of orbits of $H$, and those need not have equal sizes.

**Techniques.** None from the registry. The statement is settled by a witness, found by computing one orbit of $G$ and one orbit of $H$.

**Where else.** Restricting an action to a subgroup and seeing how an orbit breaks up is the method of [[grp.sylow.conjugacy]] and of [[grp.permutations.class-splitting-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a group $G$ of the smallest possible order that has an action on some set with exactly three orbits, of sizes $1$, $2$ and $3$. Say why no smaller group will do.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $6$. One example: the subgroup of $S_6$ generated by $g = (1\,2)(3\,4\,5)$, acting on the set with elements $1, \dots, 6$.

*No smaller group.* Orbit sizes divide $|G|$ by [[grp.actions.orbit-stabiliser]], so $2$ and $3$ both divide $|G|$, hence $6$ divides $|G|$.

*An example of order $6$.* The permutation $g = (1\,2)(3\,4\,5)$ has order $6$, the least common multiple of $2$ and $3$, so it generates a cyclic group of order $6$. Its orbits on the set with elements $1, \dots, 6$ are the sets with elements $1, 2$, with elements $3, 4, 5$, and with the single element $6$.

The other group of order $6$ works too: let $S_3$ act on the disjoint union of the set with elements $1, 2, 3$ (the usual action), the two cosets of $A_3$ (by left multiplication), and one further point fixed by everything.

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** Building an action with prescribed orbit sizes by taking a disjoint union of actions on cosets is the content of [[grp.actions.transitive-is-coset-action]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.07 form=prove marking=judged level=3 check=attacked -->
**Exercise 7.** Let a finite group $G$ act transitively on a set $X$ with at least two elements. Prove that some element of $G$ fixes no point of $X$.

<details>
<summary>Solution</summary>

Let $n = |X|$; the set $X$ is finite because it is a single orbit of a finite group, and $n \ge 2$. Count the set

$$P = \lbrace (g, x) \in G \times X : g \cdot x = x \rbrace$$

in two ways.

*By $x$.* For each $x$ there are $|G_x|$ elements $g$ with $(g, x) \in P$. The action is transitive, so $G \cdot x = X$, and [[grp.actions.orbit-stabiliser]] gives $|G_x| = |G| / n$ for every $x$. So $|P| = n \cdot |G| / n = |G|$.

*By $g$.* For each $g$ let $f(g)$ be the number of points of $X$ fixed by $g$. Then $|P| = \sum_{g \in G} f(g)$.

So $\sum_{g \in G} f(g) = |G|$. Suppose every element of $G$ fixed at least one point. The identity fixes all $n \ge 2$ points, and each of the other $|G| - 1$ elements fixes at least one, so the sum would be at least $n + (|G| - 1) \ge |G| + 1$. That contradicts the sum being $|G|$. So some element fixes no point. $\blacksquare$

*Packaging.* Contradiction, resting on a count of one set in two ways.

**Techniques.** [[tech.count-two-ways]].

**Where else.** The same count of pairs $(g, x)$, without the assumption of transitivity, is the proof of [[grp.actions.orbit-counting]]. Exercise 9 is this statement for the action of $G$ on the left cosets of $H$ by left multiplication, proved another way: an element $g$ fixes the coset $aH$ exactly when $g \in aHa^{-1}$, and there are at least two cosets because $H \ne G$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $H$ and $K$ be finite subgroups of a group $G$.

(a) Show that the number of distinct sets of the form $hK$ with $h \in H$ is $[H : H \cap K]$.
(b) Find the number of elements of the set $HK = \lbrace hk : h \in H,\ k \in K \rbrace$ in terms of $|H|$, $|K|$ and $|H \cap K|$.

<details>
<summary>Solution</summary>

(a) Let $H$ act on the set of left cosets of $K$ in $G$ by $h \cdot gK = hgK$. This is an action: $e \cdot gK = gK$ and $(h h') \cdot gK = h h' g K = h \cdot (h' \cdot gK)$. The orbit of the coset $K$ is the set of cosets $hK$ with $h \in H$. An element $h \in H$ fixes the coset $K$ when $hK = K$, that is when $h \in K$. So the stabiliser of $K$ in $H$ is $H \cap K$, and by [[grp.actions.orbit-stabiliser]] the orbit has $[H : H \cap K]$ elements.

(b) $HK$ is the union of the cosets $hK$ with $h \in H$. Distinct left cosets of $K$ are disjoint and each has $|K|$ elements ([[grp.cosets.coset]]). By (a) there are $[H : H \cap K]$ of them, and $[H : H \cap K] = |H| / |H \cap K|$ by [[grp.cosets.lagrange]]. So

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} . \qquad \blacksquare$$

Note that $HK$ need not be a subgroup; the count holds regardless.

**Techniques.** [[tech.let-the-group-act]].

**Where else.** This is a second proof of [[grp.cosets.product-formula]]. Restricting an action of the whole group to a subgroup and counting the subgroup's orbits is how [[grp.sylow.conjugacy]] is proved: in one standard proof the whole group acts on the left cosets of a Sylow subgroup, as here, and in another on its conjugates. Letting the group $H \times K$ act on $G$ by $(h, k) \cdot g = h g k^{-1}$ gives the formula in one step: the orbit of $e$ is $HK$ and its stabiliser is $\lbrace (h, h) : h \in H \cap K \rbrace$, so [[grp.actions.orbit-stabiliser]] reads $|H| \cdot |K| = |HK| \cdot |H \cap K|$. The other orbits of that action are the double cosets $HgK$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $H$ be a subgroup of a finite group $G$ with $H \ne G$. Prove that some element of $G$ lies in no conjugate $g H g^{-1}$ of $H$.

<details>
<summary>Solution</summary>

Let $G$ act on the set of its subgroups by $g \cdot K = g K g^{-1}$. This is an action: $e K e^{-1} = K$ and $(g g') K (g g')^{-1} = g (g' K g'^{-1}) g^{-1}$. The orbit of $H$ is the set of conjugates of $H$, and the stabiliser of $H$ is its normaliser $N = N_G(H) = \lbrace g \in G : g H g^{-1} = H \rbrace$ ([[grp.cosets.normaliser]]). By [[grp.actions.orbit-stabiliser]] the number of conjugates of $H$ is $[G : N]$.

Since $H \le N$, the index $[G : N]$ divides $[G : H]$, because $[G : H] = [G : N] \cdot [N : H]$ ([[grp.cosets.index-multiplicative]]). So $H$ has at most $[G : H]$ conjugates. Each conjugate has $|H|$ elements, and all of them contain $e$. So the union of the conjugates has at most

$$1 + [G : H] \cdot (|H| - 1) = 1 + |G| - [G : H]$$

elements. Because $H \ne G$ we have $[G : H] \ge 2$, so this is at most $|G| - 1$. Some element of $G$ is therefore missed. $\blacksquare$

**Techniques.** [[tech.let-the-group-act]].

**Where else.** Counting conjugates as the index of a normaliser is the first step of [[grp.sylow.counting]]. For infinite groups the statement fails: every invertible complex matrix is conjugate to an upper triangular one, so for $n \ge 2$ the group $GL_n(\mathbb{C})$ is the union of the conjugates of a proper subgroup, the invertible upper triangular matrices.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.10 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 10.** The following argument claims to show that two points in the same orbit have the same stabiliser. Exactly one step is wrong. Which, and why?

> Let $y = g \cdot x$ and let $h \in G_x$.
> (1) $h \cdot y = h \cdot (g \cdot x)$, since $y = g \cdot x$.
> (2) $h \cdot (g \cdot x) = (hg) \cdot x$, by the second axiom of an action.
> (3) $(hg) \cdot x = (gh) \cdot x$.
> (4) $(gh) \cdot x = g \cdot (h \cdot x)$, by the second axiom of an action.
> (5) $g \cdot (h \cdot x) = g \cdot x = y$, since $h \in G_x$.
> So $h \cdot y = y$, that is $h \in G_y$. Hence $G_x \subseteq G_y$, and by symmetry $G_y \subseteq G_x$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

Step (3) replaces $hg$ by $gh$, which is justified only when $h$ and $g$ commute. Every other step is an axiom or a hypothesis. The claim itself is false: in $S_3$ acting on the set with elements $1, 2, 3$, the points $1$ and $2$ lie in one orbit and have stabilisers $\lbrace e, (2\,3) \rbrace$ and $\lbrace e, (1\,3) \rbrace$.

The argument is correct when $G$ is abelian, and then it proves a true statement (Exercise 15). In general the correct conclusion is $G_y = g G_x g^{-1}$, by [[grp.actions.stabilisers-conjugate]].

**Techniques.** None from the registry. Each step is tested against the axioms of an action and the hypotheses.

**Where else.** The same slip, commuting two elements without warrant, is the flaw to look for in any argument that concludes two conjugate objects are equal; compare [[grp.cosets.normal-subgroup]], where $gH = Hg$ is a condition and not a law.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $H = G_x$. The lines below, put in the right order, prove that the rule $gH \mapsto g \cdot x$ is well defined and injective on the set of left cosets of $H$. One line does not belong to the proof. Give the order and name the line that does not belong.

- **A.** That equation, $h^{-1} \cdot (g \cdot x) = x$, holds if and only if $g \cdot x = h \cdot x$: act by $h$ on both sides in one direction and by $h^{-1}$ in the other.
- **B.** So $gH = hH$ if and only if $g \cdot x = h \cdot x$.
- **C.** Let $g, h \in G$. Then $gH = hH$ if and only if $h^{-1} g \in H$.
- **D.** Since $H$ is normal in $G$, $gH = Hg$.
- **E.** Read from left to right, the equivalence just stated says the rule is well defined: equal cosets give equal points. Read from right to left, it says the rule is injective: equal points come from equal cosets.
- **F.** That condition, $h^{-1} g \in H$, holds if and only if $(h^{-1} g) \cdot x = x$, by the definition of the stabiliser.
- **G.** That equation, $(h^{-1} g) \cdot x = x$, holds if and only if $h^{-1} \cdot (g \cdot x) = x$, by the second axiom of an action.

<details>
<summary>Solution</summary>

**Answer.** C, F, G, A, B, E. Line D does not belong.

C comes first: it introduces $g$ and $h$, and it is the criterion for two left cosets to be equal ([[grp.cosets.coset]]). Each of F, G and A starts from the condition that the line before it reaches, so they can follow only in that order: F starts from $h^{-1} g \in H$, where C ends; G starts from $(h^{-1} g) \cdot x = x$, where F ends; A starts from $h^{-1} \cdot (g \cdot x) = x$, where G ends. B joins the chain from $gH = hH$ to $g \cdot x = h \cdot x$, and E reads the two conclusions off B. Line D is not needed, and it is not true in general: a stabiliser need not be normal (the stabiliser of $1$ in $S_3$ acting on three points is not).

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** The same chain, with a kernel in place of a stabiliser, shows that the map induced on a quotient group is well defined and injective in [[grp.homs.first-isomorphism]]. There the image is a group and the kernel is normal, so the bijection is an isomorphism of groups. Here the orbit is only a set, and the stabiliser need not be normal, so the theorem gives a bijection of sets that respects the action.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.12 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 12.** Supply the missing expression, and the reason for the two equalities next to it, in this proof that a stabiliser is closed under inverses.

> Let $g \in G_x$. Then $g^{-1} \cdot x = g^{-1} \cdot (g \cdot x) = \ \underline{\qquad}\ = e \cdot x = x$. So $g^{-1} \in G_x$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $(g^{-1} g) \cdot x$.

The equality before it, $g^{-1} \cdot (g \cdot x) = (g^{-1} g) \cdot x$, is the second axiom of an action read from right to left. The equality after it holds because $g^{-1} g = e$ in the group. The first equality of the line, $g^{-1} \cdot x = g^{-1} \cdot (g \cdot x)$, uses the hypothesis $g \cdot x = x$.

**Techniques.** None from the registry. The step is the second axiom of an action, applied to $g^{-1}$ and $g$.

**Where else.** Acting by $g^{-1}$ to undo $g$ is also the symmetric step of [[grp.actions.orbits-partition.proof-check-equivalence]] and the first step of [[grp.actions.transporter-is-coset.proof-translate-back]]. Acting by an inverse is what is unavailable for monoid actions; see [[grp.actions.false-monoid-orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** How many permutations in $S_5$ commute with $(1\,2)(3\,4)$? List generators for the subgroup they form.

<details>
<summary>Solution</summary>

**Answer.** $8$. The subgroup is generated by $(1\,2)$, $(3\,4)$ and $(1\,3)(2\,4)$.

Let $S_5$ act on itself by conjugation, $\sigma \cdot \tau = \sigma \tau \sigma^{-1}$. The stabiliser of $\tau = (1\,2)(3\,4)$ is the set of permutations commuting with $\tau$, and the orbit of $\tau$ is its conjugacy class. Two permutations are conjugate in $S_5$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so the orbit is the set of products of two disjoint transpositions. To count them: choose the point that is fixed ($5$ ways), then split the other four points into two pairs ($3$ ways). That gives $15$. By [[grp.actions.orbit-stabiliser]] the stabiliser has $120 / 15 = 8$ elements.

Each of $(1\,2)$, $(3\,4)$ and $(1\,3)(2\,4)$ commutes with $\tau$: the first two are disjoint from, or equal to, a cycle of $\tau$, and conjugating $\tau$ by $(1\,3)(2\,4)$ gives $(3\,4)(1\,2) = \tau$. The first two generate a subgroup of order $4$, and $(1\,3)(2\,4)$ is not in it, so the three together generate a subgroup of the stabiliser of order greater than $4$ and dividing $8$, which is the whole stabiliser.

**Techniques.** [[tech.let-the-group-act]].

**Where else.** Computing the order of a centraliser as the group order divided by a class size is used throughout [[grp.actions.class-equation]]. The subgroup found here is a copy of [[grp.zoo.d4]], and it is a Sylow $2$-subgroup of $S_5$ ([[grp.sylow.sylow-of-sn]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.14 form=explore marking=judged level=3 check=attacked -->
**Exercise 14.** Let $p$ be a prime and let $GL_2(\mathbb{F}_p)$ be the group of invertible $2 \times 2$ matrices over the field with $p$ elements, acting on column vectors by multiplication.

(a) Find the orbit of the vector $e_1$ with entries $1, 0$.
(b) Find the stabiliser of $e_1$ and its order.
(c) Find the order of $GL_2(\mathbb{F}_p)$.
(d) Guess a formula for the order of $GL_3(\mathbb{F}_p)$, then for $GL_n(\mathbb{F}_p)$, and prove it.

<details>
<summary>Solution</summary>

(a) An invertible matrix sends $e_1$ to its first column, which is not zero. Conversely, given a vector $v \ne 0$, choose $w$ so that $v, w$ is a basis of $\mathbb{F}_p^2$; the matrix with columns $v, w$ is invertible and sends $e_1$ to $v$. So the orbit of $e_1$ is the set of all non-zero vectors, of size $p^2 - 1$.

(b) A matrix fixes $e_1$ when its first column is $e_1$. Such a matrix has first row $1, b$ and second row $0, d$, and it is invertible exactly when $d \ne 0$. There are $p$ choices of $b$ and $p - 1$ of $d$, so the stabiliser has order $p(p-1)$.

(c) By [[grp.actions.orbit-stabiliser]], $|GL_2(\mathbb{F}_p)| = (p^2 - 1) \cdot p(p - 1) = (p^2 - 1)(p^2 - p)$.

(d) *Conjecture.* For $n = 3$: $|GL_3(\mathbb{F}_p)| = (p^3 - 1)(p^3 - p)(p^3 - p^2)$. In general: $|GL_n(\mathbb{F}_p)| = (p^n - 1)(p^n - p)(p^n - p^2) \cdots (p^n - p^{n-1})$. The proof below covers both.

*Proof, by induction on $n$.* For $n = 1$ the group is the set of non-zero scalars, of order $p - 1$. Let $n \ge 2$. As in (a), the orbit of $e_1$ under $GL_n(\mathbb{F}_p)$ is the set of non-zero vectors, of size $p^n - 1$: any non-zero vector extends to a basis. As in (b), a matrix fixes $e_1$ when its first column is $e_1$; write it in blocks, with first row $1, b$ where $b$ is a row of length $n - 1$, and below that $0, A$ where $A$ is an $(n-1) \times (n-1)$ matrix. Its determinant is $\det A$, so it is invertible exactly when $A \in GL_{n-1}(\mathbb{F}_p)$. So the stabiliser has order $p^{n-1} \cdot |GL_{n-1}(\mathbb{F}_p)|$, and

$$|GL_n(\mathbb{F}_p)| = (p^n - 1) \cdot p^{n-1} \cdot \prod_{i=0}^{n-2} (p^{n-1} - p^i) = (p^n - 1) \prod_{i=0}^{n-2} (p^n - p^{i+1}) = \prod_{j=0}^{n-1} (p^n - p^j) . \qquad \blacksquare$$

*What else a reader might find.* The same formula comes from counting ordered bases directly: the first column can be any of $p^n - 1$ non-zero vectors, the second any vector outside the line spanned by the first, and so on. The two derivations agree because choosing a matrix column by column is the same as walking down a chain of stabilisers. The power of $p$ dividing the order is $p^{n(n-1)/2}$, which is the order of the group of upper triangular matrices with ones on the diagonal.

**Techniques.** [[tech.let-the-group-act]].

**Where else.** The formula is [[grp.linear.order-of-gl]]. Finding the order of a group by walking down a chain of stabilisers also gives $|S_n| = n!$ and the order of the rotation group of each Platonic solid; the remark on the power of $p$ is [[grp.sylow.sylow-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.15 form=prove marking=judged level=2 check=attacked -->
**Exercise 15.** Let an abelian group $G$ act on a set $X$.

(a) Show that two points in the same orbit have the same stabiliser.
(b) Suppose also that the action is transitive and that the identity is the only element of $G$ that fixes every point of $X$. Show that only the identity fixes any point of $X$, and that if $G$ is finite then $|X| = |G|$.

<details>
<summary>Solution</summary>

(a) Let $y = g \cdot x$. By [[grp.actions.stabilisers-conjugate]], $G_y = g G_x g^{-1}$. Since $G$ is abelian, $g k g^{-1} = k$ for every $k$, so $g G_x g^{-1} = G_x$.

(b) Fix $x \in X$. The action is transitive, so every point of $X$ is in the orbit of $x$, and by (a) every point has stabiliser $G_x$. So each element of $G_x$ fixes every point of $X$, and by hypothesis $G_x = \lbrace e \rbrace$. Hence the stabiliser of every point is trivial: only the identity fixes any point. If $G$ is finite, [[grp.actions.orbit-stabiliser]] gives $|X| = |G \cdot x| = |G| / |G_x| = |G|$. $\blacksquare$

**Techniques.** None from the registry. The action is given in the statement, and the solution applies [[grp.actions.stabilisers-conjugate]] and [[grp.actions.orbit-stabiliser]] to it.

**Where else.** An action that is transitive with trivial stabilisers is called regular; the action of any group on itself by left multiplication is regular, which is [[grp.permutations.cayley]]. Part (b) says that a transitive abelian permutation group is regular.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-stabiliser.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** (a) Show that a finite group with exactly two conjugacy classes has order $2$.
(b) Find all finite groups with exactly three conjugacy classes.

<details>
<summary>Solution</summary>

Let $G$ be a finite group of order $n$ acting on itself by conjugation. The orbits are the conjugacy classes. The class of $e$ is $\lbrace e \rbrace$. For $x \ne e$, the stabiliser of $x$ is its centraliser $C_G(x)$, which contains $e$ and $x$, so has order at least $2$; by [[grp.actions.orbit-stabiliser]] the class of $x$ has size $n / |C_G(x)|$.

(a) With two classes, the second class consists of all $n - 1$ non-identity elements, so $n - 1$ divides $n$. Then $n - 1$ divides $n - (n - 1) = 1$, so $n = 2$.

(b) With three classes, let the two classes other than $\lbrace e \rbrace$ have sizes $n/a$ and $n/b$, where $a \ge b \ge 2$ are the orders of the centralisers of their elements; $a$ and $b$ divide $n$, so $n \ge a$. The classes partition $G$, so $n = 1 + n/a + n/b$, that is

$$1 = \frac{1}{n} + \frac{1}{a} + \frac{1}{b}, \qquad n \ge a \ge b \ge 2 .$$

If $b \ge 4$ the right side is at most $3/4$. If $b = 3$ then $1/n + 1/a = 2/3$ with $n \ge a \ge 3$, and since each term is at most $1/3$ this forces $a = n = 3$. If $b = 2$ then $1/n + 1/a = 1/2$: $a = 2$ gives $1/n = 0$, impossible; $a = 3$ gives $n = 6$; $a = 4$ gives $n = 4$; and $a \ge 5$ gives $1/n \ge 3/10$, so $n \le 3 < a$, impossible. So $n$ is $3$, $4$ or $6$.

In an abelian group every class has one element, so the number of classes is the order. A group of order $3$ is cyclic, hence abelian with $3$ classes: $C_3$ qualifies. A group of order $4$ is abelian ([[grp.pgroups.order-p-squared]]) with $4$ classes: none qualifies. A group of order $6$ is $C_6$ or $S_3$ ([[grp.classification.order-up-to-7]]); $C_6$ has $6$ classes, and $S_3$ has three: the identity, the three transpositions and the two $3$-cycles.

So the finite groups with exactly three conjugacy classes are $C_3$ and $S_3$. $\blacksquare$

**Techniques.** [[tech.let-the-group-act]], [[tech.orbit-sizes-divide-the-order]].

**Where else.** Writing $1$ as a sum of reciprocals of divisors and bounding the terms is how [[grp.linear.finite-subgroups-of-so3]] is proved, and the same equation for $k$ classes shows that there are only finitely many finite groups with a given number of conjugacy classes. For infinite groups (a) fails: there are infinite groups in which all non-identity elements are conjugate.

</details>

## Techniques in this lesson

**[[tech.let-the-group-act]]: choose a set for the group to act on, and read off an orbit and a stabiliser.** The theorem turns a question about a group into a question about one orbit and one stabiliser, so the work is in choosing the set. Used here on the faces, vertices and edges of a solid (the cube example, Exercise 3), on cosets of another subgroup (Exercise 8), on subgroups by conjugation (Exercise 9), on the group itself by conjugation (Exercises 13 and 16) and on vectors (Exercise 14, where the statement gives the action for $2 \times 2$ matrices and part (d) carries it to $n \times n$ matrices). It is not counted for Exercises 1, 2, 5, 7 and 15, where the statement gives the action and nothing has to be chosen. Where else: on the cosets of a subgroup to produce a homomorphism to a symmetric group ([[grp.actions.n-factorial]]); on the left cosets of a Sylow subgroup, or on its conjugates, with the action restricted to another subgroup whose orbits are counted ([[grp.sylow.conjugacy]], whichever of the two standard proofs is used); on tuples of group elements to find an element of prime order ([[grp.actions.cauchy]]).

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** If a map out of $G$ is compatible with multiplication, the set of elements with a given image is a coset of the set of elements with trivial effect. Used here as the lemma [[grp.actions.transporter-is-coset]], in both proofs of the theorem, and in Exercise 11 (the chain of equivalences behind Proof A, put in order). Where else: the fibres of a homomorphism are the cosets of its kernel ([[grp.homs.first-isomorphism]]); the solutions of a linear equation form a translate of the solutions of the homogeneous equation.

**[[tech.count-two-ways]]: count one finite set in two ways.** Used here in Proof B (the elements of $G$, counted at once and again sorted by where they send $x$), in Exercise 7 (the pairs $(g, x)$ with $g \cdot x = x$, counted by $x$ and by $g$). Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]]; Wielandt's proof of [[grp.sylow.existence]].

**[[tech.orbit-sizes-divide-the-order]]: the set is a sum of divisors of $|G|$.** Since the orbits partition $X$ and each has size dividing $|G|$, the number $|X|$ is a sum of divisors of $|G|$, and arithmetic can then force an orbit of a particular size. Used here in Exercises 4 and 16 (a sum of divisors, then arithmetic) and in Exercise 6 (only the fact that each orbit size divides $|G|$). Where else: [[grp.actions.fixed-point-congruence]]; [[grp.actions.class-equation]] and through it [[grp.pgroups.centre-nontrivial]]; [[grp.sylow.counting]].

Exercises 1, 2, 5, 10, 12 and 15 use none of these four techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the theorem uses.** Only the axioms of an action and the basic facts about cosets. Proof A needs Lagrange's theorem ([[grp.cosets.lagrange]]) for the finite formula; Proof B does not. Lagrange's theorem is statement 2 for the action of $G$ on the left cosets of a subgroup $H$. In the other direction, statement 2 is Lagrange's theorem for the subgroup $G_x$ combined with statement 1. So either may be proved first, and a route through the library may take them in either order. The proposition on stabilisers along an orbit also uses the notions of conjugate and normal subgroups ([[grp.cosets.normal-subgroup]]).
- **What it has as special cases.** Lagrange's theorem, as just described, and the product formula ([[grp.cosets.product-formula]]): for finite subgroups $H$ and $K$ of $G$, the group $H \times K$ acts on $G$ by $(h, k) \cdot g = h g k^{-1}$, the orbit of $e$ is $HK$ and its stabiliser is $\lbrace (h, h) : h \in H \cap K \rbrace$, so statement 2 reads $|H| \cdot |K| = |HK| \cdot |H \cap K|$. Exercise 8 reaches the same formula by another action.
- **What uses it.** Almost everything that counts in finite group theory: the class equation ([[grp.actions.class-equation]]), the count of orbits ([[grp.actions.orbit-counting]]), the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), Cauchy's theorem ([[grp.actions.cauchy]]) and the Sylow theorems ([[grp.sylow.existence]], [[grp.sylow.counting]]).
- **What it is the same idea as.** The first isomorphism theorem ([[grp.homs.first-isomorphism]]): there the fibres of a homomorphism are the cosets of the kernel; here the fibres of $g \mapsto g \cdot x$ are the cosets of the stabiliser. The difference is that the orbit is only a set and a stabiliser need not be normal, so the theorem gives a bijection of sets that respects the action, where the first isomorphism theorem gives an isomorphism of groups.
- **What it is easily confused with.** Orbit sizes divide $|G|$, not $|X|$. Stabilisers along an orbit are conjugate, not equal. Points with equal stabilisers need not share an orbit. Each of these is a false statement above with a witness.
- **What generalises it.** The bijection of Proof A respects the action, which leads to the classification of transitive actions ([[grp.actions.transitive-is-coset-action]]). No connection was looked for outside group theory.

## Check record

**Attack.** On 4 December 2026 one attacker, given only this file, re-derived every proof and every solution and recomputed every concrete claim. It raised 18 objections: 2 errors, 1 gap, 5 unclear, 10 nits. It found every statement, every proof and every stated answer correct; both errors were in commentary. All 18 objections were accepted. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[grp.actions.false-monoid-orbit-stabiliser]], error. "Where the argument fails" said the elements carrying $q$ to $r$ are not a translate of the stabiliser, but they are: $c_r M_q = \lbrace c_r \rbrace$. The paragraph now names the two steps of Proof B that fail and the element at which each fails. The "Where else" of Exercise 12 was reworded to match, and the script asserts the new claims.
2. [[x.grp.actions.orbit-stabiliser.07]], error. "Where else" called Exercise 9 the case of Exercise 7 for the action on the conjugates of $H$. That action gives a statement about the normaliser, and nothing when $H$ is normal. Corrected to the action on the left cosets of $H$, with the reason; the script asserts one instance.
3. [[grp.actions.eg-cube-rotations]], gap. The last paragraph multiplied $8 \times 3$ and $12 \times 2$ without showing that the orbits have $8$ and $12$ elements or that the stabilisers have $3$ and $2$. It now finds each stabiliser by an argument and deduces the orbit sizes from $|G| = 24$; the script asserts the two maps given in coordinates.
4. [[x.grp.actions.orbit-stabiliser.11]], unclear. Lines C, F, G and A were four independent equivalences, so every order of them gave a valid proof and the rule-marked answer was not unique. Now C introduces $g$ and $h$, and each of F, G and A starts from the condition that the line before it reaches. The answer C, F, G, A, B, E is unchanged, and D is still the line that does not belong.
5. [[x.grp.actions.orbit-stabiliser.11]], unclear. "Where else" gave the wrong reason why the theorem yields no isomorphism of groups: the orbit is only a set, whether or not the stabiliser is normal. Reworded, and the matching sentence in Connections with it.
6. Connections section, unclear. "Each is the other in a special case" holds in one direction only. Replaced by the two exact statements: Lagrange's theorem is statement 2 for the action on cosets, and statement 2 is Lagrange's theorem for $G_x$ combined with statement 1.
7. Front matter, the connection from [[grp.cosets.product-formula]], unclear. Its reason cited Exercise 8, which uses the theorem and does not show a special case of it. `specialises` is kept, with a new reason: the action of $H \times K$ on $G$ by $(h, k) \cdot g = h g k^{-1}$. That action is now also named in the "Where else" of Exercise 8 and in Connections, and the script asserts three instances of it.
8. [[grp.actions.stabilisers-conjugate.proof-move-the-condition]], unclear. The Idea sentence was an unfinished edit. Replaced by a complete sentence.
9. [[grp.actions.orbit-stabiliser.proof-coset-bijection]], nit. The step from $gH = hH$ to $g \in hH$ had no warrant. Added: $g = ge \in gH = hH$.
10. Front matter, the `assumes` entry for [[grp.cosets.coset]], nit. It said Proof B uses the size of a coset, which Proof B proves where it needs it. The reason now says what each of Proof A, Proof B and Exercise 8 uses.
11. [[grp.actions.eg-cube-rotations]] and [[x.grp.actions.orbit-stabiliser.03]], nit. Three facts of geometry were used without being stated: that the rotations form a group, that each fixes the centre of the solid and the centre of a face it carries to itself, and, in Exercise 3(b), that the centre of a face is off the line $Ov$. Each is now stated, with its reason or as a fact taken as known.
12. [[x.grp.actions.orbit-stabiliser.03]], nit. In the statement, "the centre of a face" could be read as one particular face. Now "the centre of any face".
13. [[x.grp.actions.orbit-stabiliser.09]], nit. The remark on $GL_n(\mathbb{C})$ in "Where else" needs $n \ge 2$. Inserted, and the proper subgroup is named.
14. [[x.grp.actions.orbit-stabiliser.14]], nit. Part (d) asks for a formula for $GL_3(\mathbb{F}_p)$ and the solution did not write one. Added.
15. [[x.grp.actions.orbit-stabiliser.01]], nit. "Where else" pointed to [[grp.permutations.primitive-group]] for actions on tuples, but that unit is about blocks. The blueprint has no unit for multiply transitive actions, so that link is now made in words without an id, and the pointer by id is to [[grp.linear.order-of-gl]], where the same count is made with ordered bases.
16. Front matter, `assumes`, nit. Conjugate subgroups, normal subgroups and normalising were used with no assumed unit supplying them. Added [[grp.cosets.normal-subgroup]] and [[grp.cosets.normaliser]], each with its reason.
17. The `**Techniques.**` lines of the exercises and the section "Techniques in this lesson", nit. The tags and the lists disagreed, and some tags named a move that the solution does not make. Every tag was tested against the one-line move recorded for the technique. Removed: [[tech.count-two-ways]] from Exercises 3 and 9; [[tech.orbit-sizes-divide-the-order]] from Exercise 2; [[tech.let-the-group-act]] from Exercises 1, 2, 5, 7, 10, 12 and 15, where the statement gives the action. Exercises 1, 2, 5, 10, 12 and 15 now say that they use no registered technique, and what they use in its place. The lists in the section now equal the tags.
18. Unit markers, front matter and this record, nit. Every unit was marked `attacked` or `script`, and the front matter recorded no objections, before any attack had run. The front matter and this record now describe the attack, and the six units that were marked `script` alone are marked `attacked,script`.

**Changed after the attack.** The text of sixteen units changed: [[grp.actions.orbit-stabiliser.proof-coset-bijection]], [[grp.actions.stabilisers-conjugate.proof-move-the-condition]], [[grp.actions.eg-cube-rotations]], [[grp.actions.false-monoid-orbit-stabiliser]] and Exercises 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14 and 15; so did the front matter and the sections "Techniques in this lesson" and "Connections".

**Second attack.** On 4 December 2026 a different attacker, given only this file, re-derived the sixteen changed units and the changed front matter and sections, and confirmed that each of the 18 fixes above is in the text. It found no errors and no gaps. It raised 9 objections: 2 unclear, 7 nits. All 9 were accepted. None is open and no unit is disputed.

1. [[x.grp.actions.orbit-stabiliser.03]], unclear. Part (a) did not say whether the identity counts, so $59$ was a defensible answer to a rule-marked question. Part (a) now asks for the rotations "the identity included".
2. [[grp.actions.eg-cube-rotations]], unclear. That the three edges at $v$ are spaced a third of a turn apart round $Ov$ was asserted without a reason. Added: their other ends lie in the plane $a + b + c = 1$, perpendicular to $Ov$, and form an equilateral triangle of side $2\sqrt{2}$ centred on $Ov$. The script asserts this.
3. [[grp.actions.eg-cube-rotations]], nit. The example said two facts of geometry were taken as known but used a third, about centroids, and it asserted without a map that the quarter turns about a face axis carry the cube to itself. It now says three facts are taken as known and lists them; the coordinates are placed before the orbit of a face is found; the quarter turns $(a, b, c) \mapsto (-b, a, c)$ and $(a, b, c) \mapsto (a, -c, b)$ are given and used for the orbit, and the stabiliser of the top face is named as the powers of the first. The script asserts both maps, the faces they carry the top face to, and the stabiliser.
4. [[grp.actions.stabilisers-conjugate.proof-move-the-condition]], nit. Acting by $g^{-1}$ uses the first axiom of an action as well as the second, and *Uses* omitted [[grp.cosets.normal-subgroup]], which the front matter says this proof uses. Now "both axioms", and the unit is added to *Uses* for the last consequence.
5. [[grp.actions.false-monoid-orbit-stabiliser]], nit. Every claim was true, but Proof B chooses $h$, and with $h = \mathrm{id}$ over $q$ and $h = c_r$ over $r$ the lemma's conclusion holds for both piles. Added a sentence saying so, and that with these choices the cancellation alone breaks the count. The script asserts both piles.
6. [[x.grp.actions.orbit-stabiliser.03]], nit. In solution (a), closure under inverses did not follow from the fact about composites, and that the plane of a face is perpendicular to $OC$ was used without being stated. The inverse is now named as the rotation about the same axis through the opposite angle, and the fact about the plane is marked as taken as known.
7. Front matter, the `assumes` entry for [[grp.cosets.coset]], nit. It called what Proof A uses "the criterion for two left cosets to be equal", which is what Exercise 11 uses. The reason now says that Proof A uses that two left cosets with a common element are equal, and that Exercise 11 uses the criterion $gH = hH$ exactly when $h^{-1} g \in H$.
8. [[x.grp.actions.orbit-stabiliser.08]] and the section "Techniques in this lesson", nit. The proof of [[grp.sylow.conjugacy]] was described as an action on cosets in one place and on the Sylow subgroups in the other, and these are different proofs. Which proof that unit will give is not yet fixed, so both places now say what is true of either standard proof: an action of the whole group, on the left cosets of a Sylow subgroup or on its conjugates, is restricted to another subgroup and that subgroup's orbits are counted.
9. [[x.grp.actions.orbit-stabiliser.14]], nit. The tag [[tech.count-two-ways]] rested on the remark after the solution, not on the solution. The tag is removed, and Exercise 14 is removed from the list for that technique in "Techniques in this lesson".

The attacker also could not judge three things from this file alone; each was settled here. The direct product $H \times K$, centralisers and the multiplicativity of the index are used without being listed in `assumes`: [[grp.products.direct-product]], [[grp.cosets.centraliser]] and [[grp.cosets.index-multiplicative]] are now listed, each with its reason. And Exercise 14 carried the mark `script` although its claims are formulas in $p$ and $n$ of which the script checks instances only; by section 8 of the format that does not earn the mark, so the marker is now `attacked`, and the paragraph below lists Exercise 14 with the other instance-only checks.

The text of six units changed in this second round: [[grp.actions.eg-cube-rotations]], [[grp.actions.stabilisers-conjugate.proof-move-the-condition]], [[grp.actions.false-monoid-orbit-stabiliser]], and Exercises 3, 8 and 14 (in Exercise 14 only the techniques line and the marker); so did the front matter, the section "Techniques in this lesson" and this record. These small changes have not been examined a third time.

**Script.** `checks/orbit_stabiliser.py` asserts the concrete claims of the pair (the eight permutations, their products, the table and its rows as cosets); of the examples of the cube (in two models, one of them the coordinates used in the text, with the quarter turns, the face images, the stabilisers and the triangle of edge ends that the text gives), the grid and conjugation in $S_4$; of the witnesses to the false statements about $S_3$ and about the monoid, including the two piles; and the answers to Exercises 1, 2, 4, 5, 6 and 13. It also asserts instances only, which do not earn the mark `script`: the remark on cosets in Exercise 7 for $S_4$ and a subgroup of order $8$, the two actions of Exercise 8 for three pairs of subgroups of $S_4$, the formulas of Exercise 14 for $p = 2, 3, 5$ when $n = 2$ and for $p = 2, 3$ when $n = 3$, and the arithmetic and class counts of Exercise 16.
