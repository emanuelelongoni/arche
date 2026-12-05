---
id: lesson.grp.zoo.alternating-group-a4
title: The alternating group A_4
cluster: grp.zoo
state: draft
assumes:
  - id: grp.permutations.alternating-group
    reason: The data sheet takes A_4 to be the even permutations of four points, the kernel of the sign homomorphism, of index 2 in S_4.
  - id: grp.permutations.sign
    reason: The data sheet sorts the cycle types of S_4 into even and odd using the sign of a k-cycle, and Proof B of the tetrahedron theorem compares the determinant with the sign.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Proof A of the theorem on classes uses that the eight 3-cycles form one class of S_4, so that a 3-cycle has a centraliser of order 3 in S_4; Proof B uses that a conjugate of a double transposition is a double transposition.
  - id: grp.permutations.class-splitting-in-an
    reason: The connection recorded for the theorem on classes matches the splitting of the 3-cycles against the general criterion.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The lattice theorem contains this fact; the lesson gives two proofs of it, one by squares and one by class sizes.
  - id: grp.cosets.coset
    reason: The lemma that a subgroup of index 2 contains every square uses that the two left cosets of such a subgroup are it and its complement; Proof B of the theorem on classes writes A_4 as the union of three cosets of V.
  - id: grp.cosets.lagrange
    reason: Every proof of the lattice theorem limits the orders of subgroups to divisors of 12, and the generation statements use that a subgroup whose order is divisible by 2 and by 3 has order 6 or 12.
  - id: grp.cosets.index-two-normal
    reason: Proof B of the lattice theorem uses that a subgroup of order 6 would have index 2 and so be normal.
  - id: grp.cosets.normal-subgroup
    reason: Proof A of the theorem on normal subgroups uses that a normal subgroup is a union of conjugacy classes.
  - id: grp.cosets.product-formula
    reason: The proof of the theorem on the derived subgroup computes the order of V times a subgroup of order 3 as 4 times 3 over 1.
  - id: grp.actions.orbit-stabiliser
    reason: Proof A of the tetrahedron theorem computes the order of the rotation group from the orbit and the stabiliser of a vertex.
  - id: grp.actions.stabilisers-conjugate
    reason: The second proof of the theorem on normal subgroups and Proof B of the automorphism theorem use that conjugating the stabiliser of the point i by g gives the stabiliser of g(i).
  - id: grp.actions.class-equation
    reason: Both proofs of the theorem on classes use that the size of a class is the index of a centraliser; Proof A gets from it the centraliser of a 3-cycle in S_4 and of a in A_4, and Proof B the centralisers of x and a in A_4.
  - id: grp.solvable.derived-subgroup
    reason: The theorem on the derived subgroup uses that the derived subgroup is the smallest normal subgroup with abelian quotient.
  - id: grp.products.internal-semidirect-product
    reason: The theorem on the derived subgroup recognises A_4 as V extended by a subgroup of order 3, using the internal criterion.
  - id: grp.free.presentation
    reason: The theorem on generators states a presentation of A_4.
  - id: grp.free.von-dyck
    reason: The proof of the presentation uses that a map on generators satisfying the relations extends to a homomorphism.
  - id: grp.homs.automorphism-group
    reason: The automorphism theorem is about Aut(A_4).
  - id: grp.homs.inner-automorphisms
    reason: The automorphism theorem identifies Inn(A_4) with A_4 / Z(A_4), which is A_4 since the centre is trivial.
  - id: grp.permutations.generators-of-sn
    reason: Proof B of the tetrahedron theorem uses that the transpositions generate S_4.
  - id: grp.zoo.v4
    reason: The data sheet uses that the identity and the three double transpositions form a Klein four-group, abelian, with the product of any two distinct involutions equal to the third.
  - id: grp.homs.first-isomorphism
    reason: The example on PSL_2(F_3) identifies the quotient of SL_2(F_3) by the kernel of its action on the four lines with the image of that action.
  - id: grp.sylow.counting
    reason: The solutions of Exercises 10 and 15 use that the number of Sylow 3-subgroups of a group of order 12 divides 4 and is congruent to 1 modulo 3.
  - id: grp.sylow.conjugacy
    reason: The solution of Exercise 15 uses that the Sylow 3-subgroups are conjugate, so that the group acts transitively on them.
  - id: grp.actions.transitive-is-coset-action
    reason: The solution of Exercise 14 uses that a transitive action is equivalent to the action on the left cosets of a point stabiliser.
  - id: grp.actions.equivariant-map
    reason: The solution of Exercise 14 uses that the actions on the cosets of two subgroups are equivalent exactly when the subgroups are conjugate.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The solution of Exercise 16 uses that the 3-cycles generate A_n for n at least 3.
  - id: grp.permutations.a5-simple
    reason: The small cases of Exercise 16 use that A_5 is simple, so that a subgroup of index 2, being normal, cannot exist.
  - id: grp.classification.order-12
    reason: The example on groups of order 12 takes the list of the five groups of order 12 as complete, so that its claims that A_4 is the only one with eight elements of order 3, with no element of order 6 and with more than one subgroup of order 3 hold among all groups of order 12. No proof of this lesson uses it; Exercise 15 proves the last claim without it.
techniques: [tech.build-normal-subgroups-from-classes, tech.count-elements-by-order, tech.identify-by-a-faithful-action-and-order, tech.compute-order-by-orbit-and-stabiliser, tech.conjugate-by-relabelling, tech.act-by-conjugation-on-elements, tech.act-by-conjugation-on-subgroups, tech.pin-down-a-map-by-generator-images, tech.define-on-generators-and-check-relations, tech.check-on-generators, tech.recognise-a-product-from-inside, tech.abelianise, tech.list-the-possible-kernels, tech.narrow-the-sylow-count, tech.count-elements-until-no-room, tech.act-on-cosets, tech.compare-sizes-to-force-equality, tech.reach-a-known-generating-set]
connections:
  - from: grp.zoo.false-subgroup-of-every-divisor-order
    rel: contrasts-with
    to: grp.abelian.converse-of-lagrange
    reason: A finite abelian group has a subgroup of every order dividing its order; A_4, of order 12, has none of order 6, and it is the smallest group with such a gap.
  - from: grp.zoo.a4-elements-and-classes
    rel: specialises
    to: grp.permutations.class-splitting-in-an
    reason: The 3-cycles of S_4 have cycle type 3 + 1, whose parts are distinct and odd, so their class splits in A_4 into two of size 4; the double transpositions, of type 2 + 2, do not split.
  - from: grp.zoo.a4-tetrahedron
    rel: specialises
    to: grp.linear.finite-subgroups-of-so3
    reason: The rotation group of a regular tetrahedron is the tetrahedral group in the list of finite subgroups of SO(3), and the theorem identifies it with A_4.
  - from: grp.zoo.eg-a4-as-psl2-f3
    rel: specialises
    to: grp.linear.exceptional-isomorphisms
    reason: PSL_2(F_3) isomorphic to A_4 is one of the coincidences between small linear and alternating groups, obtained from the action on the four lines of F_3^2.
  - from: grp.zoo.a4-automorphisms
    rel: uses
    to: grp.homs.inner-automorphisms
    reason: Inn(A_4) is A_4 / Z(A_4), which is A_4 because the centre is trivial; this gives the twelve inner automorphisms inside the twenty-four.
  - from: grp.zoo.a4-derived-subgroup-and-quotient
    rel: illuminates
    to: grp.solvable.solvable-group
    reason: The chain 1 < V < A_4 has abelian factors V and C_3, so A_4 is solvable, while its only proper non-trivial normal subgroup V is not a direct factor.
  - from: grp.zoo.a4-subgroup-lattice.proof-index-two-contains-all-squares
    rel: same-idea-as
    to: grp.zoo.a4-unique-subgroup-of-order-12-in-s4.proof-squares-of-four-cycles
    reason: Both proofs push a subgroup of index 2 to contain every square and then count the squares.
checks:
  scripts: [checks/a4.py]
  attack: {date: 2026-12-05, objections: 20, open: 0, note: "two rounds: round 1 read the whole lesson (2 error, 3 gap, 4 unclear, 5 nit); round 2 the units changed in round 1 (1 gap, 5 nit); all fixed"}
---

# The alternating group $A_4$

Throughout, permutations act on the set with elements $1, 2, 3, 4$ and compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. The identity is $e$. Fixed names used in every unit below:

- $a = (1\,2)(3\,4)$, $b = (1\,3)(2\,4)$, $c = (1\,4)(2\,3)$, the three double transpositions, and $V = \lbrace e, a, b, c \rbrace$;
- $x = (1\,2\,3)$, a 3-cycle;
- $P_i$, for $i = 1, 2, 3, 4$, the set of even permutations fixing the point $i$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-cycle-types-and-tetrahedron-axes check=attacked,script -->
**Twelve permutations and twelve rotations.**

*Case 1: the even permutations of four points.* A permutation of four points has one of five cycle types: the identity, a transposition, a double transposition, a 3-cycle, a 4-cycle. A $k$-cycle is a product of $k - 1$ transpositions, so transpositions and 4-cycles are odd, and the identity, double transpositions and 3-cycles are even. Sorting the even ones:

| Cycle type | Elements | How many |
|---|---|---|
| identity | $e$ | 1 |
| double transposition | $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ | 3 |
| 3-cycle | $(1\,2\,3)$, $(1\,3\,2)$, $(1\,2\,4)$, $(1\,4\,2)$, $(1\,3\,4)$, $(1\,4\,3)$, $(2\,3\,4)$, $(2\,4\,3)$ | 8 |

There are three double transpositions because there are three ways to split four points into two pairs, and eight 3-cycles because a 3-cycle is determined by choosing the point it leaves alone ($4$ ways) and one of two cyclic orders of the other three.

*Case 2: the rotations of a regular tetrahedron.* Put the vertices at $v_1 = (1, 1, 1)$, $v_2 = (1, -1, -1)$, $v_3 = (-1, 1, -1)$, $v_4 = (-1, -1, 1)$. Every two of them are at distance $\sqrt 8$, so they are the corners of a regular tetrahedron with centre at the origin $O$. Here are twelve rotations about axes through $O$ that carry the four vertices to themselves.

| Axis | Rotations | How many | Effect on the vertices |
|---|---|---|---|
| none | the identity | 1 | fixes all four |
| a coordinate axis, which joins the midpoints of two opposite edges | the half turn about it | 3 | swaps the ends of each of those two edges |
| the line through $O$ and a vertex | a third of a turn about it, either way | 8 | fixes that vertex, cycles the other three |

For example, the half turn about the $x$-axis is $(x, y, z) \mapsto (x, -y, -z)$; it swaps $v_1$ with $v_2$ and $v_3$ with $v_4$. The map $(x, y, z) \mapsto (z, x, y)$ is a third of a turn about the line through $O$ and $v_1$; it fixes $v_1$ and sends $v_2 \mapsto v_3 \mapsto v_4 \mapsto v_2$.

**Prompt.** Record each rotation of Case 2 by the permutation it makes of the indices $1, 2, 3, 4$ of the vertices. Which permutations appear? How do the rows of the two tables match?

<details>
<summary>What the two cases share</summary>

The half turn about the $x$-axis gives $(1\,2)(3\,4)$; the half turns about the $y$- and $z$-axes give $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. A third of a turn about the axis through $v_i$ fixes $i$ and moves the other three indices round a cycle, so it gives a 3-cycle fixing $i$, and the two turns about the same axis give a 3-cycle and its inverse. So the twelve rotations give exactly the twelve even permutations, row by row: $1 + 3 + 8$ in both. Composing rotations composes the permutations they make, so the two tables describe one group twice. The theorem [[grp.zoo.a4-tetrahedron]] proves that these twelve are all the rotations of the tetrahedron, and so that no rotation of the tetrahedron gives an odd permutation.

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.a4 check=attacked,script -->
**Definition and data sheet ($A_4$).** The *alternating group* $A_4$ is the set of even permutations of four points, under composition. It is the kernel of the sign homomorphism $S_4 \to \lbrace 1, -1 \rbrace$, so it is a normal subgroup of $S_4$ of index 2 and order 12 ([[grp.permutations.alternating-group]]). Its elements are listed in Case 1 above. The facts below are proved in the units that follow.

| Property | Value |
|---|---|
| order | 12 |
| elements by order | one of order 1, three of order 2, eight of order 3 |
| exponent | 6, with no element of order 6 |
| conjugacy classes | sizes 1, 3, 4, 4; class equation $12 = 1 + 3 + 4 + 4$ |
| centre | trivial |
| subgroups | ten: $1$, three of order 2, four of order 3, $V$, $A_4$ |
| normal subgroups | $1$, $V$, $A_4$ |
| derived subgroup and abelianisation | $V$, and $A_4 / V \cong C_3$ |
| structure | $V$ extended by $C_3$: a semidirect product $V \rtimes C_3$ |
| automorphism group | $S_4$, with $\mathrm{Inn}(A_4) \cong A_4$ of index 2 |
| models | even permutations of 4 points; rotations of a regular tetrahedron; $\mathrm{PSL}_2(\mathbb F_3)$ |

The subgroup $V$ is a Klein four-group ([[grp.zoo.v4]]): it is abelian and the product of any two distinct elements among $a, b, c$ is the third. For each point $i$, the set $P_i$ is the stabiliser of $i$ in $A_4$, a subgroup; it consists of $e$ and the two 3-cycles that fix $i$, so it has order 3. For example $P_4 = \lbrace e, x, x^2 \rbrace$ with $x = (1\,2\,3)$.

<!-- unit: kind=theorem id=grp.zoo.a4-elements-and-classes check=attacked,script -->
**Theorem (elements, classes and centre of $A_4$).**

1. $A_4$ consists of $e$, the three double transpositions $a, b, c$, of order 2, and the eight 3-cycles, of order 3.
2. Its conjugacy classes are $\lbrace e \rbrace$, $\lbrace a, b, c \rbrace$, and two classes of four 3-cycles each:

$$K = \lbrace (1\,2\,3),\ (1\,4\,2),\ (1\,3\,4),\ (2\,4\,3) \rbrace, \qquad K' = \lbrace (1\,3\,2),\ (1\,2\,4),\ (1\,4\,3),\ (2\,3\,4) \rbrace .$$

   $K'$ is the set of inverses of the elements of $K$. Each of $K$ and $K'$ holds exactly one 3-cycle fixing each point.
3. $C_{A_4}(a) = V$ and $C_{A_4}(x) = P_4 = \langle x \rangle$; the class equation is $12 = 1 + 3 + 4 + 4$.
4. The centre $Z(A_4)$ is trivial.

<!-- unit: kind=theorem id=grp.zoo.index-two-subgroup-contains-squares check=attacked -->
**Lemma (a subgroup of index 2 contains every square).** Let $H$ be a subgroup of index 2 in a group $G$. Then $g^2 \in H$ for every $g \in G$.

<!-- unit: kind=theorem id=grp.zoo.a4-subgroup-lattice check=attacked,script -->
**Theorem (the subgroups of $A_4$).** $A_4$ has exactly ten subgroups:

- the trivial subgroup;
- three of order 2: $\langle a \rangle$, $\langle b \rangle$, $\langle c \rangle$;
- four of order 3: $P_1 = \langle (2\,3\,4) \rangle$, $P_2 = \langle (1\,3\,4) \rangle$, $P_3 = \langle (1\,2\,4) \rangle$, $P_4 = \langle (1\,2\,3) \rangle$;
- one of order 4: $V$;
- $A_4$ itself.

There is no subgroup of order 6, although 6 divides 12. The containments are these: each subgroup of order 2 lies in $V$ and in $A_4$ and in nothing else of larger order; each $P_i$ and $V$ lie only in $A_4$. So the maximal subgroups are $V$ and the four $P_i$. The diagram, with larger subgroups higher and a line for each containment with nothing between:

```
                    A4
        +-------+---+---+-------+
        |       |   |   |       |
        V      P1  P2  P3      P4
      / | \     |   |   |       |
   <a> <b> <c>  |   |   |       |
      \ | /     |   |   |       |
        1 ------+---+---+-------+
```

Read the bottom line as: the trivial subgroup lies directly below each of $\langle a \rangle, \langle b \rangle, \langle c \rangle, P_1, P_2, P_3, P_4$.

<!-- unit: kind=theorem id=grp.zoo.a4-normal-subgroups check=attacked,script -->
**Theorem (the normal subgroups of $A_4$).** The normal subgroups of $A_4$ are exactly $1$, $V$ and $A_4$.

<!-- unit: kind=theorem id=grp.zoo.a4-derived-subgroup-and-quotient check=attacked,script -->
**Theorem (derived subgroup, quotient and the extension).**

1. The derived subgroup of $A_4$ is $V$. The quotient $A_4 / V$ is cyclic of order 3, so the abelianisation of $A_4$ is $C_3$.
2. $A_4$ is the internal semidirect product of the normal subgroup $V$ by the subgroup $P_4 = \langle x \rangle$: $V \cap P_4 = 1$ and $V P_4 = A_4$. Conjugation by $x$ permutes $a, b, c$ cyclically: $x a x^{-1} = c$, $x c x^{-1} = b$, $x b x^{-1} = a$.

<!-- unit: kind=theorem id=grp.zoo.a4-unique-subgroup-of-order-12-in-s4 check=attacked,script -->
**Theorem ($A_4$ is the only subgroup of index 2 in $S_4$).** If $H \le S_4$ and $|H| = 12$, then $H = A_4$.

<!-- unit: kind=theorem id=grp.zoo.a4-tetrahedron check=attacked,script -->
**Theorem (the rotations of a regular tetrahedron).** Let $v_1, v_2, v_3, v_4$ be the vertices of Case 2, and let $T$ be the set of linear maps $g$ of $\mathbb R^3$ that preserve lengths (orthogonal maps), have determinant $1$, and permute the set $\lbrace v_1, v_2, v_3, v_4 \rbrace$. Then $T$ is a group under composition. Define $\rho(g)$ to be the permutation of the indices with $g(v_i) = v_{\rho(g)(i)}$. Then $\rho$ is an injective homomorphism from $T$ to $S_4$, and its image is $A_4$. So $T \cong A_4$, and $T$ consists of the twelve rotations listed in Case 2.

<!-- unit: kind=theorem id=grp.zoo.a4-generators-and-presentation check=attacked,script -->
**Theorem (generators and a presentation).**

1. A subgroup of $A_4$ that contains a 3-cycle and a double transposition is $A_4$. Two 3-cycles generate $A_4$ unless one is the other or its inverse. The eight 3-cycles together generate $A_4$. No set of elements of $V$ generates $A_4$.
2. Let $x = (1\,2\,3)$ and $y = (1\,2)(3\,4)$. Then $xy = (1\,3\,4)$, and $x^3 = y^2 = (xy)^3 = e$. Let $G$ be the group with presentation $\langle X, Y \mid X^3,\ Y^2,\ (XY)^3 \rangle$ ([[grp.free.presentation]]). The rule $X \mapsto x$, $Y \mapsto y$ extends to an isomorphism from $G$ onto $A_4$.

<!-- unit: kind=theorem id=grp.zoo.a4-automorphisms check=attacked,script -->
**Theorem (the automorphisms of $A_4$).** For $g \in S_4$ let $\gamma_g$ be the map $h \mapsto g h g^{-1}$ on $A_4$; it is an automorphism of $A_4$ because $A_4$ is normal in $S_4$. Then:

1. $g \mapsto \gamma_g$ is an isomorphism from $S_4$ onto $\mathrm{Aut}(A_4)$. In particular $\mathrm{Aut}(A_4)$ has order 24.
2. The inner automorphisms are the $\gamma_g$ with $g$ even; $\mathrm{Inn}(A_4) \cong A_4$ has index 2 in $\mathrm{Aut}(A_4)$, so $\mathrm{Out}(A_4) \cong C_2$.
3. An automorphism $\gamma_g$ with $g$ odd exchanges the two classes $K$ and $K'$ of 3-cycles. For example $\gamma_{(1\,2)}$ sends $(1\,2\,3)$ to $(1\,3\,2)$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.a4-elements-and-classes.proof-centraliser-of-a-three-cycle of=grp.zoo.a4-elements-and-classes check=attacked,script -->
**Proof A of the theorem on classes: centralisers from $S_4$.**

*Idea.* In $S_4$ all eight 3-cycles are conjugate, so a 3-cycle has only three elements commuting with it; that makes its class in $A_4$ have $12 / 3 = 4$ elements, too few to hold all eight.

*Part 1.* The cycle types of even permutations of four points are found in Case 1: the identity, double transpositions (three of them) and 3-cycles (eight). A double transposition squares to $e$ and is not $e$, so it has order 2; a 3-cycle has order 3. That is $1 + 3 + 8 = 12$ elements.

*The class of a 3-cycle.* Let $t$ be a 3-cycle. In $S_4$ the conjugates of $t$ are exactly the eight 3-cycles, since conjugacy in $S_4$ is decided by cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). The size of a class is the index of the centraliser ([[grp.actions.class-equation]]), so $|C_{S_4}(t)| = 24 / 8 = 3$. The subgroup $\langle t \rangle$ has order 3 and commutes with $t$, so $C_{S_4}(t) = \langle t \rangle$. All of $\langle t \rangle$ is even, so $C_{A_4}(t) = C_{S_4}(t) \cap A_4 = \langle t \rangle$, and the class of $t$ in $A_4$ has $12 / 3 = 4$ elements. A conjugate of a 3-cycle is a 3-cycle, so the eight 3-cycles split into classes of size 4: exactly two classes.

*Which two.* By relabelling ([[tech.conjugate-by-relabelling]]), $g (p\,q\,r) g^{-1} = (g(p)\ g(q)\ g(r))$. With $x = (1\,2\,3)$:

$$a x a^{-1} = (2\,1\,4) = (1\,4\,2), \qquad b x b^{-1} = (3\,4\,1) = (1\,3\,4), \qquad c x c^{-1} = (4\,3\,2) = (2\,4\,3).$$

These and $x$ are four distinct elements of the class of $x$, which has four elements, so the class of $x$ is $K$. Conjugation respects inverses, $g t^{-1} g^{-1} = (g t g^{-1})^{-1}$, so the class of $x^{-1}$ is the set $K'$ of inverses of elements of $K$. The classes $K$ and $K'$ are different: the only element of $K$ fixing the point 4 is $x$, and $x^{-1} \ne x$ also fixes 4, so $x^{-1} \notin K$. Two different classes are disjoint, so $K \cup K'$ has eight elements, all eight 3-cycles. In $K$ the fixed points of $(1\,2\,3), (1\,4\,2), (1\,3\,4), (2\,4\,3)$ are $4, 3, 2, 1$, so $K$ holds exactly one 3-cycle fixing each point. A 3-cycle $t$ and its inverse $t^{-1}$ fix the same point, and $K'$ consists of the inverses of the elements of $K$, so the fixed points of the elements of $K'$ are also $4, 3, 2, 1$, and $K'$ too holds exactly one 3-cycle fixing each point.

*The class of $a$.* By relabelling, $x a x^{-1} = (2\,3)(1\,4) = c$ and $x c x^{-1} = (2\,4)(3\,1) = b$. A conjugate of a double transposition is a double transposition, so the class of $a$ is $\lbrace a, b, c \rbrace$, of size 3. Its centraliser then has order $12 / 3 = 4$; it contains $V$, because $V$ is abelian ([[grp.zoo.v4]]), so $C_{A_4}(a) = V$.

*Centre.* An element $z$ is central exactly when its class is $\lbrace z \rbrace$. The only class of size 1 is $\lbrace e \rbrace$, so $Z(A_4)$ is trivial. The class sizes give $12 = 1 + 3 + 4 + 4$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.actions.class-equation]], [[grp.zoo.v4]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group of=grp.zoo.a4-elements-and-classes check=attacked,script -->
**Proof B of the theorem on classes: conjugate only by $V$.**

*Idea.* Every element of $A_4$ is $v x^k$ with $v \in V$, and the factor $x^k$ commutes with $x$. So conjugating $x$ by all of $A_4$ gives nothing beyond conjugating by the four elements of $V$, and these four conjugates can be written down.

Part 1 is read off Case 1, as in Proof A.

*$A_4$ is $V \cup Vx \cup Vx^2$.* $V$ is a subgroup of order 4 ([[grp.zoo.v4]]). The right cosets $V$, $Vx$, $Vx^2$ are distinct: two right cosets $Vg$ and $Vh$ are equal exactly when $g h^{-1} \in V$, and $x^2 x^{-1} = x$, $x \cdot e^{-1} = x$ and $x^2$ are 3-cycles, not in $V$. Right cosets of one subgroup are disjoint and have 4 elements each ([[grp.cosets.coset]]), so the three fill all $12$ elements.

*The class of $x$.* Let $g = v x^k$ with $v \in V$. Then $g x g^{-1} = v x^k x x^{-k} v^{-1} = v x v^{-1}$. So the class of $x$ is $\lbrace v x v^{-1} : v \in V \rbrace$, and the four conjugates were computed in Proof A by relabelling: they are $x, (1\,4\,2), (1\,3\,4), (2\,4\,3)$, which is $K$. Taking inverses as in Proof A, the class of $x^{-1}$ is $K'$, and $K \cup K'$ holds all eight 3-cycles. The fixed points of the four elements of $K$ listed above are $4, 3, 2, 1$, and an element of $K'$ fixes the same point as its inverse in $K$; so, as in Proof A, each of $K$ and $K'$ holds exactly one 3-cycle fixing each point.

*The class of $a$.* A conjugate of a double transposition is a double transposition, so $V$ is closed under conjugation. For $g = v x^k$, the element $x^k a x^{-k}$ lies in $V$, and $V$ is abelian, so $g a g^{-1} = v (x^k a x^{-k}) v^{-1} = x^k a x^{-k}$. With $x a x^{-1} = c$ and $x c x^{-1} = b$, the class of $a$ is $\lbrace a, c, b \rbrace$.

*Centralisers and centre.* The size of a class is the index of the centraliser ([[grp.actions.class-equation]]). The class of $x$ is $K$, with 4 elements, so $C_{A_4}(x)$ has order $12 / 4 = 3$; it contains $\langle x \rangle = P_4$, which has order 3, so $C_{A_4}(x) = P_4$. The class of $a$ has 3 elements, so $C_{A_4}(a)$ has order $12 / 3 = 4$; it contains $V$, because $V$ is abelian, so $C_{A_4}(a) = V$. An element $z$ is central exactly when its class is $\lbrace z \rbrace$, and the only class of size 1 is $\lbrace e \rbrace$, so $Z(A_4)$ is trivial. The class sizes give $12 = 1 + 3 + 4 + 4$. $\blacksquare$

*Uses.* [[grp.zoo.v4]], [[grp.cosets.coset]], [[grp.actions.class-equation]], [[grp.permutations.conjugacy-is-cycle-type]] (only that cycle type is preserved by conjugation).
*Packaging.* Direct computation.

**Comparing the two proofs.** Proof A counts: it gets the size of each class from a centraliser in the bigger group $S_4$, and only then names the elements. It is the method for any $A_n$: a class of $S_n$ splits in $A_n$ exactly when its centraliser in $S_n$ lies inside $A_n$ ([[grp.permutations.class-splitting-in-an]]). Proof B never leaves $A_4$: it uses the decomposition $A_4 = V \langle x \rangle$ to cut the conjugating elements down to four, and computes. It shows why the class of $x$ is what it is (the four elements of $V$ each move the fixed point of $x$ to a different place), but it depends on knowing a normal subgroup and a complement in advance.

<!-- unit: kind=proof id=grp.zoo.index-two-subgroup-contains-squares.proof-two-cosets-only of=grp.zoo.index-two-subgroup-contains-squares check=attacked -->
**Proof that a subgroup of index 2 contains every square.**

*Idea.* There are only two cosets, $H$ and its complement; if $g$ and $g^2$ were both outside $H$ they would be in the same coset, and cancelling $g$ would put $e$ outside $H$.

Let $g \in G$. If $g \in H$ then $g^2 \in H$, as $H$ is a subgroup. Suppose $g \notin H$. The left cosets of $H$ partition $G$ and there are two of them ([[grp.cosets.coset]]); they are $H$ and $gH$, so $gH$ is the complement of $H$. If $g^2 \notin H$, then $g^2 \in gH$, say $g^2 = gh$ with $h \in H$; cancelling $g$ on the left gives $g = h \in H$, a contradiction. So $g^2 \in H$. $\blacksquare$

*Uses.* [[grp.cosets.coset]].
*Packaging.* Cases; the second case by contradiction.

<!-- unit: kind=proof id=grp.zoo.a4-subgroup-lattice.proof-index-two-contains-all-squares of=grp.zoo.a4-subgroup-lattice check=attacked,script -->
**Proof A of the subgroup theorem: list by order, and squares rule out order 6.**

*Idea.* Sort subgroups by order. Each order except 6 is settled by counting elements of each order ([[tech.count-elements-by-order]]). A subgroup of order 6 would have index 2 and so contain every square, and every 3-cycle is a square: eight 3-cycles do not fit in six places.

By Lagrange's theorem ([[grp.cosets.lagrange]]) a subgroup has order 1, 2, 3, 4, 6 or 12. The element orders are those of [[grp.zoo.a4-elements-and-classes]].

*Orders 1 and 12.* One each.

*Order 2.* A group of order 2 is $\lbrace e, t \rbrace$ with $t$ of order 2. $A_4$ has three elements of order 2, so there are three such subgroups: $\langle a \rangle, \langle b \rangle, \langle c \rangle$.

*Order 3.* A group of order 3 is cyclic, generated by any of its two non-identity elements, both of order 3. The eight elements of order 3 therefore fall into $8 / 2 = 4$ subgroups. A 3-cycle and its square fix the same point $i$, so the subgroup it generates is $P_i$.

*Order 4.* Every element of a subgroup of order 4 has order dividing 4, so it lies in $\lbrace e, a, b, c \rbrace = V$, the set of elements of order 1 or 2. A subgroup of order 4 inside a set of 4 elements is that set. So $V$, a subgroup by [[grp.zoo.v4]], is the only one.

*Order 6.* Suppose $H \le A_4$ with $|H| = 6$. Then $[A_4 : H] = 2$, so $H$ contains every square ([[grp.zoo.index-two-subgroup-contains-squares]]). A 3-cycle $t$ satisfies $t = t^4 = (t^2)^2$, so it is a square. So $H$ contains all eight 3-cycles, and $8 > 6$. No such $H$ exists.

*Containments.* A subgroup containing $\langle a \rangle$ has even order, so it is $\langle a \rangle$, $V$ or $A_4$. A subgroup properly containing $P_i$ has order divisible by 3 and larger than 3, so it has order 12. The only subgroup properly containing $V$ has order 12. So the containments are those drawn, and the maximal subgroups are $V$ and the $P_i$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.a4-elements-and-classes]], [[grp.zoo.index-two-subgroup-contains-squares]], [[grp.zoo.v4]].
*Packaging.* Direct, case by case on the order; the case of order 6 by contradiction.

<!-- unit: kind=proof id=grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six of=grp.zoo.a4-subgroup-lattice check=attacked,script -->
**Proof B of the subgroup theorem: a subgroup of order 6 would be a union of classes.**

*Idea.* A subgroup of index 2 is normal, so it is a union of conjugacy classes; the class sizes $1, 3, 4, 4$ cannot be chosen to add up to 6.

The orders 1, 2, 3, 4 and 12 are handled as in Proof A, by counting elements of each order; that part uses no idea beyond the element count. Once the case of order 6 is settled below, the containments are read off as in Proof A, whose step on containments uses only Lagrange's theorem, the list of subgroups of the other orders and the absence of a subgroup of order 6.

*Order 6.* Suppose $H \le A_4$ with $|H| = 6$. It has index 2, so it is normal ([[grp.cosets.index-two-normal]]). A normal subgroup contains, with each element, all its conjugates, so it is a union of conjugacy classes ([[grp.cosets.normal-subgroup]]), and it contains the class $\lbrace e \rbrace$. By [[grp.zoo.a4-elements-and-classes]] the other classes have sizes $3, 4, 4$. The possible orders of a union of classes containing $\lbrace e \rbrace$ are $1$ plus the sum of some of $3, 4, 4$:

$$1,\quad 1 + 3 = 4,\quad 1 + 4 = 5,\quad 1 + 3 + 4 = 8,\quad 1 + 4 + 4 = 9,\quad 1 + 3 + 4 + 4 = 12 .$$

Six is not among them. No such $H$ exists. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.cosets.normal-subgroup]], [[grp.zoo.a4-elements-and-classes]], and the counting part of Proof A.
*Packaging.* Contradiction.

**Comparing the two proofs.** Both start from "index 2", but they use it differently. Proof A uses only that there are two cosets; it needs to know which elements are squares, not how the group is cut into classes, and it carries over to every $A_n$ with $n \ge 3$, with the count $8 > 6$ replaced by the fact that the 3-cycles, all of them squares, generate $A_n$ (Exercise 16). Proof B uses normality and the class sizes; it needs the theorem on classes first, but it is the method that finds all normal subgroups of a group whose class sizes are known ([[tech.build-normal-subgroups-from-classes]]), and the next proof uses it again.

<!-- unit: kind=proof id=grp.zoo.a4-normal-subgroups.proof-unions-of-classes of=grp.zoo.a4-normal-subgroups check=attacked,script -->
**Proof A of the theorem on normal subgroups: sums of class sizes.**

*Idea.* A normal subgroup is a union of classes containing $\lbrace e \rbrace$ whose total divides 12; only the totals $1$, $4$ and $12$ survive.

Let $N \trianglelefteq A_4$. Then $N$ is a union of conjugacy classes and contains $\lbrace e \rbrace$ ([[grp.cosets.normal-subgroup]]). The possible totals were listed in Proof B of the subgroup theorem: $1, 4, 5, 8, 9, 12$. By Lagrange's theorem $|N|$ divides 12, which leaves $1, 4, 12$.

If $|N| = 1$ then $N = 1$; if $|N| = 12$ then $N = A_4$. A total of 4 arises only as $1 + 3$, so a normal subgroup of order 4 is $\lbrace e \rbrace \cup \lbrace a, b, c \rbrace = V$. Conversely $V$ is a subgroup and a union of classes, so it is closed under conjugation and is normal. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.lagrange]], [[grp.zoo.a4-elements-and-classes]], [[grp.zoo.v4]].
*Packaging.* Direct; a finite search.

<!-- unit: kind=proof id=grp.zoo.a4-normal-subgroups.proof-run-through-the-lattice of=grp.zoo.a4-normal-subgroups check=attacked,script -->
**Proof B of the theorem on normal subgroups: test each of the ten subgroups.**

*Idea.* The ten subgroups are known; conjugate each by one well-chosen element and see whether it moves.

By [[grp.zoo.a4-subgroup-lattice]] the subgroups are $1$, $\langle a \rangle, \langle b \rangle, \langle c \rangle$, $P_1, \dots, P_4$, $V$ and $A_4$.

- $1$ and $A_4$ are normal in any group.
- $V$ is the only subgroup of order 4, and a conjugate of a subgroup is a subgroup of the same order, so $g V g^{-1} = V$ for every $g$: $V$ is normal.
- $x \langle a \rangle x^{-1} = \langle x a x^{-1} \rangle = \langle c \rangle \ne \langle a \rangle$, by the relabelling in [[grp.zoo.a4-elements-and-classes]]. Likewise $x \langle c \rangle x^{-1} = \langle b \rangle$ and $x \langle b \rangle x^{-1} = \langle a \rangle$. None of the three is normal.
- $P_i$ is the stabiliser of $i$ in $A_4$, so $g P_i g^{-1} = P_{g(i)}$ ([[grp.actions.stabilisers-conjugate]]). For each $i$ some even permutation moves $i$ (a 3-cycle through $i$), and the $P_j$ are distinct, so $P_i$ is not normal. For example $a P_4 a^{-1} = P_3$.

So the normal subgroups are $1$, $V$ and $A_4$. $\blacksquare$

*Uses.* [[grp.zoo.a4-subgroup-lattice]], [[grp.zoo.a4-elements-and-classes]], [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct; case by case.

**Comparing the two proofs.** Proof A needs only the class sizes, not the list of subgroups; it would find the normal subgroups even if the lattice were unknown, and it shows at once that a normal subgroup of order 4 must be $V$. Proof B needs the lattice, but in return it says how each non-normal subgroup fails: the subgroups of order 2 are permuted by $x$ in a 3-cycle, and the subgroups of order 3 are permuted as the points they fix. That second description is what Proof B of [[grp.zoo.a4-automorphisms]] builds on.

<!-- unit: kind=proof id=grp.zoo.a4-derived-subgroup-and-quotient.proof-quotient-of-order-three of=grp.zoo.a4-derived-subgroup-and-quotient check=attacked,script -->
**Proof of the theorem on the derived subgroup.**

*Idea.* The quotient by $V$ has order 3, hence is abelian, so the derived subgroup sits inside $V$; it is normal and not trivial, and the list of normal subgroups leaves only $V$.

*Part 1.* $V$ is normal ([[grp.zoo.a4-normal-subgroups]]) and $A_4 / V$ has order $12 / 4 = 3$. A group of prime order is cyclic, so $A_4 / V \cong C_3$, which is abelian. The derived subgroup $A_4'$ is the smallest normal subgroup with abelian quotient ([[grp.solvable.derived-subgroup]]), so $A_4' \le V$. $A_4'$ is normal, so by [[grp.zoo.a4-normal-subgroups]] it is $1$ or $V$. It is not $1$, because $A_4$ is not abelian: the commutator $x a x^{-1} a^{-1} = c a = b$ is not $e$. So $A_4' = V$, and the abelianisation is $A_4 / V \cong C_3$.

*Part 2.* $V \cap P_4 = 1$, because $V$ has no element of order 3. By the product formula ([[grp.cosets.product-formula]]), $|V P_4| = |V| \cdot |P_4| / |V \cap P_4| = 4 \cdot 3 / 1 = 12$, so $V P_4 = A_4$. With $V$ normal, this is the internal criterion for a semidirect product ([[grp.products.internal-semidirect-product]]; the move is [[tech.recognise-a-product-from-inside]]). The action of $x$ on $V$ was computed in Proof A of [[grp.zoo.a4-elements-and-classes]]: $a \mapsto c \mapsto b \mapsto a$. $P_4$ is not normal, so the product is not direct. $\blacksquare$

*Uses.* [[grp.zoo.a4-normal-subgroups]], [[grp.solvable.derived-subgroup]], [[grp.cosets.product-formula]], [[grp.products.internal-semidirect-product]].
*Packaging.* Direct.

No proof by a different idea is offered here; Exercise 8 asks for the lines of this one in order, and Exercise 13 uses its conclusion.

<!-- unit: kind=proof id=grp.zoo.a4-unique-subgroup-of-order-12-in-s4.proof-squares-of-four-cycles of=grp.zoo.a4-unique-subgroup-of-order-12-in-s4 check=attacked,script -->
**Proof that $A_4$ is the only subgroup of order 12 in $S_4$.**

*Idea.* A subgroup of index 2 contains every square, and the squares in $S_4$ already include every element of $A_4$.

Let $H \le S_4$ with $|H| = 12$, so $[S_4 : H] = 2$ and $H$ contains every square ([[grp.zoo.index-two-subgroup-contains-squares]]). Each 3-cycle $t$ is the square of $t^2$. Each double transposition is the square of a 4-cycle:

$$(1\,2\,3\,4)^2 = (1\,3)(2\,4), \qquad (1\,2\,4\,3)^2 = (1\,4)(2\,3), \qquad (1\,3\,2\,4)^2 = (1\,2)(3\,4).$$

And $e = e^2$. So $H$ contains all twelve elements of $A_4$, and since $|H| = 12$, $H = A_4$. $\blacksquare$

*Uses.* [[grp.zoo.index-two-subgroup-contains-squares]].
*Packaging.* Direct; an inclusion and a count ([[tech.compare-sizes-to-force-equality]]).

<!-- unit: kind=proof id=grp.zoo.a4-tetrahedron.proof-act-on-the-four-vertices of=grp.zoo.a4-tetrahedron check=attacked,script -->
**Proof A of the tetrahedron theorem: count by orbit and stabiliser, then name the image.**

*Idea.* $T$ moves $v_1$ to every vertex and fixes it by exactly three rotations, so $|T| = 4 \cdot 3 = 12$. The action on the vertices is faithful, so $T$ is a subgroup of order 12 in $S_4$, and there is only one.

*$T$ is a group and $\rho$ is a homomorphism.* The identity is in $T$. A composite of two orthogonal maps of determinant 1 that permute the vertices is again one, and so is the inverse of one. If $g(v_i) = v_{\rho(g)(i)}$ and $h(v_i) = v_{\rho(h)(i)}$, then $gh(v_i) = g(v_{\rho(h)(i)}) = v_{\rho(g)(\rho(h)(i))}$, so $\rho(gh) = \rho(g)\rho(h)$ with permutations composed right to left.

*$\rho$ is injective.* The vectors $v_1, v_2, v_3$ are linearly independent: the determinant of the matrix with rows $v_1, v_2, v_3$ is $4$. A linear map fixing a basis is the identity, so $\rho(g) = e$ forces $g = \mathrm{id}$.

*The orbit of $v_1$.* The half turns about the three coordinate axes are the diagonal matrices with entries $(1, -1, -1)$, $(-1, 1, -1)$, $(-1, -1, 1)$. They are orthogonal of determinant 1, and they send $v_1$ to $v_2$, $v_3$, $v_4$ respectively, while permuting the four vertices (Case 2). So the orbit of $v_1$ is all four vertices.

*The stabiliser of $v_1$.* Let $T_1 = \lbrace g \in T : g(v_1) = v_1 \rbrace$. Each $g \in T_1$ permutes $v_2, v_3, v_4$, and by injectivity of $\rho$ different elements permute them differently; so $T_1$ is isomorphic to a subgroup of the six permutations of three things. It contains the map $(x, y, z) \mapsto (z, x, y)$, which cycles $v_2, v_3, v_4$, so it has an element of order 3. It contains no $g$ that swaps two of $v_2, v_3, v_4$: such a $g$ would fix $v_1$ and the third vertex, say $v_k$, which are linearly independent. Let $n$ be a non-zero vector orthogonal to both. As $g$ is orthogonal and fixes $v_1$ and $v_k$, it maps $n$ to a vector of the same length orthogonal to both, so $g(n) = \pm n$. In the basis $v_1, v_k, n$ the matrix of $g$ is diagonal with entries $1, 1, \pm 1$, and $\det g = 1$ forces $g(n) = n$; then $g$ fixes a basis, so $g = \mathrm{id}$, which swaps nothing. A subgroup of the permutations of three things with an element of order 3 and no transposition has order 3. So $|T_1| = 3$.

*Order and image.* By orbit–stabiliser ([[grp.actions.orbit-stabiliser]]), $|T| = 4 \cdot 3 = 12$; this is [[tech.compute-order-by-orbit-and-stabiliser]]. So $\rho(T)$ is a subgroup of $S_4$ of order 12, which is $A_4$ by [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]. The twelve rotations of Case 2 lie in $T$, so they are all of $T$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign of=grp.zoo.a4-tetrahedron check=attacked,script -->
**Proof B of the tetrahedron theorem: the determinant is the sign.**

*Idea.* Allow reflections too. Every transposition of two vertices is made by a reflection, so the orthogonal maps permuting the vertices form a copy of $S_4$, and on it the determinant and the sign are two homomorphisms to $\lbrace 1, -1 \rbrace$ that agree on the reflections. Rotations, of determinant 1, are then the even permutations.

Let $\widehat T$ be the set of orthogonal linear maps of $\mathbb R^3$, of either determinant, that permute $v_1, \dots, v_4$. It is a group, $T$ is the subset of elements of determinant 1 (a subgroup, the kernel of the determinant on $\widehat T$), and $\rho$ is defined on $\widehat T$ by the same rule; as in Proof A, $\rho$ is an injective homomorphism, because $v_1, v_2, v_3$ form a basis.

*Reflections.* Distinct vertices satisfy $v_i \cdot v_j = -1$, and $v_i \cdot v_i = 3$. For $i \ne j$ put $w = v_i - v_j$, so $w \cdot w = 3 + 3 + 2 = 8$, and let $s_{ij}$ be the reflection $s_{ij}(u) = u - \tfrac{2 (u \cdot w)}{w \cdot w} w$ in the plane through $O$ orthogonal to $w$. It is orthogonal with determinant $-1$ (it fixes that plane and negates $w$). Since $v_i \cdot w = 3 + 1 = 4$, $s_{ij}(v_i) = v_i - w = v_j$, and likewise $s_{ij}(v_j) = v_i$. For $k \ne i, j$, $v_k \cdot w = -1 - (-1) = 0$, so $s_{ij}(v_k) = v_k$. So $s_{ij} \in \widehat T$ and $\rho(s_{ij})$ is the transposition $(i\,j)$.

*$\rho$ is an isomorphism onto $S_4$.* The transpositions generate $S_4$, and they all lie in the image, so $\rho(\widehat T) = S_4$. With injectivity, $\rho : \widehat T \to S_4$ is an isomorphism, and the reflections $s_{ij}$ generate $\widehat T$.

*Determinant and sign.* The maps $g \mapsto \det g$ and $g \mapsto \operatorname{sgn} \rho(g)$ are homomorphisms from $\widehat T$ to $\lbrace 1, -1 \rbrace$. They agree on each $s_{ij}$: both give $-1$. The elements on which two homomorphisms agree form a subgroup, and it contains a generating set, so the two agree on all of $\widehat T$ ([[tech.check-on-generators]]). Hence $g \in T$, that is $\det g = 1$, exactly when $\rho(g)$ is even, and $\rho$ maps $T$ onto $A_4$. As $\rho$ is injective, it is an isomorphism from $T$ onto $A_4$, and $|T| = 12$. The twelve rotations of Case 2 are orthogonal, have determinant 1 and permute the vertices, so they lie in $T$; they make twelve different permutations of the vertices, so they are twelve different maps, and so they are all of $T$. $\blacksquare$

*Uses.* [[grp.permutations.sign]], [[grp.permutations.alternating-group]], and that the transpositions generate $S_4$ ([[grp.permutations.generators-of-sn]]).
*Packaging.* Direct.

**Comparing the two proofs.** Proof A works inside the rotations: it computes an order and then names the subgroup of $S_4$ by its order, with the help of [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]; that is [[tech.identify-by-a-faithful-action-and-order]], and the same pattern identifies the rotations of a cube with $S_4$ ([[grp.zoo.s4]]). Proof B gets more: the full symmetry group of the tetrahedron, reflections included, is $S_4$, and it explains why the rotations give even permutations (the determinant is the sign), not only that they do. It needs explicit coordinates and the fact that a reflection has determinant $-1$, which Proof A avoids.

<!-- unit: kind=proof id=grp.zoo.a4-generators-and-presentation.proof-normal-four-subgroup-bounds-the-order of=grp.zoo.a4-generators-and-presentation check=attacked,script -->
**Proof of the theorem on generators and the presentation.**

*Idea.* Part 1 is the lattice read backwards: any subgroup whose order is divisible by 6 is everything. For part 2, the three relations force $Y$ and its conjugates by $X$ to make a normal subgroup of order at most 4, so the presented group has at most $4 \cdot 3 = 12$ elements; it maps onto $A_4$, of order 12.

*Part 1.* A subgroup $H$ containing a 3-cycle and a double transposition has order divisible by 3 and by 2 (Lagrange), so $|H|$ is 6 or 12; there is no subgroup of order 6 ([[grp.zoo.a4-subgroup-lattice]]), so $H = A_4$. Two 3-cycles $s, t$ with $t \notin \lbrace s, s^{-1} \rbrace$ lie in different subgroups of order 3 (each subgroup of order 3 holds a 3-cycle and its inverse only), so $\langle s, t \rangle$ properly contains $\langle s \rangle$ and has order divisible by 3 and larger than 3: again $6$ or $12$, so $12$. The eight 3-cycles include two such, so they generate $A_4$. Finally $V$ is a subgroup, so any set of its elements generates a subgroup of $V$.

*Part 2, the relations hold in $A_4$.* Applying $y$ first and then $x$: $1 \mapsto 2 \mapsto 3$, $3 \mapsto 4 \mapsto 4$, $4 \mapsto 3 \mapsto 1$ and $2 \mapsto 1 \mapsto 2$; so $xy = (1\,3\,4)$, of order 3. Also $x^3 = e$ and $y^2 = e$. By part 1, $x$ and $y$ generate $A_4$. By von Dyck's theorem ([[grp.free.von-dyck]]; the move is [[tech.define-on-generators-and-check-relations]]) the rule $X \mapsto x$, $Y \mapsto y$ extends to a homomorphism $\pi : G \to A_4$, which is surjective because its image contains generators.

*Part 2, $|G| \le 12$.* In $G$ put $v = X Y X^{-1}$ and $w = X^{-1} Y X$. From $(XY)^3 = e$, that is $X\, (YXY)\, XY = e$, we get $YXY = X^{-1} Y^{-1} X^{-1} = X^{-1} Y X^{-1}$, using $Y^{-1} = Y$. Multiplying on the right by $X^{-1}$ and using $X^{-2} = X$ (from $X^3 = e$):

$$Y v = Y X Y X^{-1} = X^{-1} Y X^{-2} = X^{-1} Y X = w .$$

Now $Y$, $v$ and $w$ are conjugates of $Y$, so each squares to $e$. Then $vY = v^{-1} Y^{-1} = (Yv)^{-1} = w^{-1} = w$. So $Y$ and $v$ commute and their product is $w$; the set $W = \lbrace e, Y, v, w \rbrace$ is closed under multiplication (a product of two of $Y, v, w$ is the third, by $Yv = vY = w$ and the squares), so it is a subgroup with at most 4 elements. Conjugation by $X$ sends $Y \mapsto v$, $v \mapsto X^2 Y X^{-2} = X^{-1} Y X = w$, and $w \mapsto Y$, so $X W X^{-1} = W$. As $Y \in W$ also normalises $W$, and $X, Y$ generate $G$, $W$ is normal in $G$. Then $W \langle X \rangle$ is a subgroup containing $X$ and $Y$, so it is $G$, and $|G| \le |W| \cdot |\langle X \rangle| \le 4 \cdot 3 = 12$.

*Conclusion.* $\pi$ is a surjection from a group of at most 12 elements onto a group of 12 elements, so it is a bijection, and $G \cong A_4$. Under $\pi$, $W$ maps onto $V$: $\pi(v) = x y x^{-1} = c$ and $\pi(w) = x^{-1} y x = b$. $\blacksquare$

*Uses.* [[grp.zoo.a4-subgroup-lattice]], [[grp.cosets.lagrange]], [[grp.free.von-dyck]], [[grp.free.presentation]].
*Packaging.* Direct; an upper bound on one side and a surjection on the other ([[tech.compare-sizes-to-force-equality]]).

No second proof is offered. Exercise 7 hunts for other generating pairs, and the false statement on dropping a relation shows which step uses $(XY)^3 = e$.

<!-- unit: kind=proof id=grp.zoo.a4-automorphisms.proof-conjugation-by-s4 of=grp.zoo.a4-automorphisms check=attacked,script -->
**Proof A of the automorphism theorem: an injection, and a bound from generator images.**

*Idea.* Conjugation by $S_4$ gives 24 different automorphisms of $A_4$; an automorphism is fixed by where it sends $x$ and $y$, and there are only $8 \cdot 3 = 24$ possible places.

*$\gamma$ is an injective homomorphism.* $\gamma_{gh}(k) = gh k h^{-1} g^{-1} = \gamma_g(\gamma_h(k))$, so $g \mapsto \gamma_g$ is a homomorphism $S_4 \to \mathrm{Aut}(A_4)$. Its kernel is the set of $g \in S_4$ commuting with every element of $A_4$. Such a $g$ commutes with $(1\,2\,3)$ and with $(1\,2\,4)$. In Proof A of [[grp.zoo.a4-elements-and-classes]] the centraliser in $S_4$ of a 3-cycle $t$ was found to be $\langle t \rangle$. So $g \in \langle (1\,2\,3) \rangle \cap \langle (1\,2\,4) \rangle$, and these two subgroups of order 3 are different, so they meet only in $e$. The kernel is trivial.

*At most 24 automorphisms.* By [[grp.zoo.a4-generators-and-presentation]], $x$ and $y$ generate $A_4$, so an automorphism $\varphi$ is determined by $\varphi(x)$ and $\varphi(y)$ ([[tech.pin-down-a-map-by-generator-images]]). An automorphism preserves orders, so $\varphi(x)$ is one of the eight elements of order 3 and $\varphi(y)$ one of the three of order 2. That allows at most $24$ automorphisms.

*Part 1.* An injective map from a set of 24 elements into a set of at most 24 elements is a bijection, so $\gamma$ is an isomorphism and $|\mathrm{Aut}(A_4)| = 24$.

*Part 2.* The inner automorphisms are the $\gamma_g$ with $g \in A_4$, which is the image of $A_4$ under $\gamma$: twelve of them, forming a copy of $A_4$, as [[grp.homs.inner-automorphisms]] predicts ($A_4 / Z(A_4) = A_4$). Its index in $\mathrm{Aut}(A_4) \cong S_4$ is 2, and a group of order 2 is $C_2$.

*Part 3.* By relabelling, $\gamma_{(1\,2)}(1\,2\,3) = (2\,1\,3) = (1\,3\,2)$. So $\gamma_{(1\,2)}$ maps $K$ into $K'$, and being a bijection of the 3-cycles that maps classes to classes (an automorphism maps conjugates to conjugates), it exchanges $K$ and $K'$. An inner automorphism maps each element into its own class, so $\gamma_{(1\,2)}$ is not inner. Every odd $g$ is $(1\,2) h$ with $h$ even, and $\gamma_g = \gamma_{(1\,2)} \gamma_h$ exchanges $K$ and $K'$ too. $\blacksquare$

*Uses.* [[grp.zoo.a4-elements-and-classes]], [[grp.zoo.a4-generators-and-presentation]], [[grp.homs.automorphism-group]], [[grp.homs.inner-automorphisms]].
*Packaging.* Direct; an injection and an upper bound.

<!-- unit: kind=proof id=grp.zoo.a4-automorphisms.proof-act-on-the-four-subgroups-of-order-three of=grp.zoo.a4-automorphisms check=attacked,script -->
**Proof B of the automorphism theorem: automorphisms permute the four subgroups of order 3.**

*Idea.* An automorphism permutes $P_1, P_2, P_3, P_4$, and the way it does so determines it, because the $P_i$ remember the points: $g P_i g^{-1} = P_{g(i)}$. So $\mathrm{Aut}(A_4)$ embeds in the permutations of four things, and conjugation by $S_4$ already fills them.

*The basic formula.* $P_i$ is the stabiliser of $i$ in $A_4$. For $g \in S_4$, $g P_i g^{-1}$ is a subgroup of $A_4$ (since $A_4$ is normal in $S_4$) consisting of even permutations fixing $g(i)$, and it has three elements, so

$$g P_i g^{-1} = P_{g(i)} \qquad (g \in S_4). \qquad (\ast)$$

This is [[grp.actions.stabilisers-conjugate]] for $S_4$ acting on the four points, intersected with $A_4$.

*Automorphisms act on the $P_i$.* An automorphism $\varphi$ maps a subgroup of order 3 to a subgroup of order 3, and by [[grp.zoo.a4-subgroup-lattice]] these are the four $P_i$. So $\varphi$ permutes them: there is a permutation $\bar\varphi$ of $1, 2, 3, 4$ with $\varphi(P_i) = P_{\bar\varphi(i)}$, and $\varphi \mapsto \bar\varphi$ is a homomorphism $\mathrm{Aut}(A_4) \to S_4$ ([[tech.act-by-conjugation-on-subgroups]] in a wider form: automorphisms in place of conjugations).

*The kernel is trivial.* Suppose $\varphi(P_i) = P_i$ for all $i$. Let $g \in A_4$ and $i$ a point. Apply $\varphi$ to $(\ast)$: $\varphi(g) \varphi(P_i) \varphi(g)^{-1} = \varphi(P_{g(i)})$, that is $\varphi(g) P_i \varphi(g)^{-1} = P_{g(i)}$. By $(\ast)$ for $\varphi(g)$ the left side is $P_{\varphi(g)(i)}$. The four $P_j$ are distinct, so $\varphi(g)(i) = g(i)$. This holds for every $i$, so $\varphi(g) = g$ for every $g$, and $\varphi$ is the identity. Hence $|\mathrm{Aut}(A_4)| \le 24$.

*Conjugation by $S_4$ fills it.* By $(\ast)$, $\gamma_g(P_i) = P_{g(i)}$, so $\bar{\gamma_g} = g$. Thus $g \mapsto \gamma_g$ followed by $\varphi \mapsto \bar\varphi$ is the identity of $S_4$. So $g \mapsto \gamma_g$ is injective, $\varphi \mapsto \bar\varphi$ is surjective, and, as $\varphi \mapsto \bar\varphi$ is also injective, both are isomorphisms. This is part 1; parts 2 and 3 follow from part 1 exactly as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.stabilisers-conjugate]], [[grp.zoo.a4-subgroup-lattice]], [[grp.homs.automorphism-group]].
*Packaging.* Direct; a faithful action and a section of it.

**Comparing the two proofs.** Both use the conjugation map $S_4 \to \mathrm{Aut}(A_4)$; they differ in how they bound $\mathrm{Aut}(A_4)$ from above. Proof A counts possible images of a generating pair, which works for any finite group with a small generating set; both proofs end with the isomorphism $g \mapsto \gamma_g$, but Proof A's upper bound is only a count. Proof B finds a set of four objects that every automorphism must permute faithfully, so its upper bound is itself an explicit map $\varphi \mapsto \bar\varphi$ from $\mathrm{Aut}(A_4)$ to $S_4$, the inverse of $\gamma$; it does not need centralisers or generators. Proof B is the pattern used for $\mathrm{Aut}(S_n)$ ([[grp.permutations.aut-of-sn]]), where automorphisms are made to permute the point stabilisers.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-a4-as-psl2-f3 check=attacked,script -->
**Example ($A_4$ as $\mathrm{PSL}_2(\mathbb F_3)$).** Let $\mathrm{SL}_2(\mathbb F_3)$ be the $2 \times 2$ matrices of determinant 1 over the field with three elements ([[grp.zoo.sl2-f3]]). There are $(9 - 1)(9 - 3) = 48$ invertible matrices, and the determinant maps them onto the two non-zero elements of $\mathbb F_3$ with fibres of equal size, so $|\mathrm{SL}_2(\mathbb F_3)| = 24$. The plane $\mathbb F_3^2$ has $8$ non-zero vectors and each line through $0$ holds two of them, so there are four lines, spanned by $(1, 0)$, $(0, 1)$, $(1, 1)$, $(1, 2)$. A matrix maps lines to lines, so $\mathrm{SL}_2(\mathbb F_3)$ acts on the four lines. A matrix fixing every line has $(1, 0)$, $(0, 1)$ and $(1, 1)$ as eigenvectors, so it is a scalar $\lambda I$, and $\lambda^2 = 1$ gives $\lambda = \pm 1$. So the kernel of the action is $\lbrace I, -I \rbrace$, and the image is a subgroup of $S_4$ of order $24 / 2 = 12$, which is $A_4$ by [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $\mathrm{PSL}_2(\mathbb F_3) = \mathrm{SL}_2(\mathbb F_3) / \lbrace \pm I \rbrace \cong A_4$. This is the method of [[tech.identify-by-a-faithful-action-and-order]] once more.

<!-- unit: kind=example id=grp.zoo.eg-order-statistics-of-order-12 check=attacked,script -->
**Example ($A_4$ among the groups of order 12).** There are five groups of order 12 up to isomorphism ([[grp.classification.order-12]], assumed here). Counting elements of each order separates them:

| Group | order 1 | order 2 | order 3 | order 4 | order 6 | order 12 |
|---|---|---|---|---|---|---|
| $C_{12}$ | 1 | 1 | 2 | 2 | 2 | 4 |
| $C_6 \times C_2$ | 1 | 3 | 2 | 0 | 6 | 0 |
| $D_6$ (symmetries of a hexagon) | 1 | 7 | 2 | 0 | 2 | 0 |
| the dicyclic group of order 12 | 1 | 1 | 2 | 6 | 2 | 0 |
| $A_4$ | 1 | 3 | 8 | 0 | 0 | 0 |

$A_4$ is the only one with eight elements of order 3, and the only one with no element of order 6. It is also the only one with more than one subgroup of order 3: in the other four the two elements of order 3 form a single subgroup. (The dicyclic group is [[grp.zoo.dic3]]; $D_6$ is [[grp.zoo.dn]] with $n = 6$.)

<!-- unit: kind=false-statement id=grp.zoo.false-subgroup-of-every-divisor-order check=attacked,script -->
**False: "a finite group has a subgroup of every order dividing its order."**

*Why it is tempting.* It is the converse of Lagrange's theorem. It holds for cyclic groups, for all finite abelian groups ([[grp.abelian.converse-of-lagrange]]) and for $p$-groups, and Cauchy's theorem gives a subgroup of every prime order dividing $|G|$.

*Witness.* $A_4$ has order 12 and no subgroup of order 6 ([[grp.zoo.a4-subgroup-lattice]]).

*Where the argument fails.* The natural attempt takes an element of order 2 and an element of order 3 and hopes they make a subgroup of order 6. In $A_4$ they always generate the whole group ([[grp.zoo.a4-generators-and-presentation]]). To see where the hope breaks, take $t$ of order 3 and $s$ of order 2. The set $\langle t \rangle \langle s \rangle$ of products $t^i s^j$ has $3 \cdot 2 = 6$ elements, since $\langle t \rangle \cap \langle s \rangle = 1$. If it were a subgroup, $\langle t \rangle$ would have index 2 in it, so it would be normal in it and be normalised by $s$. But the normaliser $N_{A_4}(\langle t \rangle)$ is $\langle t \rangle$ itself (Exercise 11), which contains no element of order 2. So the six elements are not closed under multiplication.

<!-- unit: kind=false-statement id=grp.zoo.false-conjugate-in-sn-means-conjugate-in-an check=attacked,script -->
**False: "two even permutations of the same cycle type are conjugate in $A_n$."**

*Why it is tempting.* In $S_n$ cycle type decides conjugacy, and the double transpositions of $A_4$ do stay conjugate in $A_4$.

*Witness.* $x = (1\,2\,3)$ and $x^{-1} = (1\,3\,2)$ are both 3-cycles, but they lie in different classes $K$ and $K'$ of $A_4$ ([[grp.zoo.a4-elements-and-classes]]).

*Where the argument fails.* The relabelling argument produces a conjugating permutation, such as $(2\,3)$, with $(2\,3)\, x\, (2\,3)^{-1} = (1\,3\,2)$, and nothing makes it even. Here every permutation that conjugates $x$ to $x^{-1}$ is odd: they form the coset $(2\,3) C_{S_4}(x) = (2\,3) \langle x \rangle$, and $(2\,3)$ times an even permutation is odd.

<!-- unit: kind=false-statement id=grp.zoo.false-even-order-group-has-index-two-subgroup check=attacked,script -->
**False: "a group of even order has a subgroup of index 2."**

*Why it is tempting.* Cyclic groups of even order, dihedral groups and symmetric groups all have one, and a group of even order always has an element of order 2.

*Witness.* $A_4$, of order 12, has no subgroup of order 6.

*Where the argument fails.* A subgroup of index 2 is the kernel of a surjection onto $C_2$, and such a surjection sends every square to the identity. It is the squares, not the elements of order 2, that decide: in $A_4$ the squares are $e$ and the eight 3-cycles, and they generate $A_4$. An element of order 2 gives a subgroup of order 2, not one of index 2.

<!-- unit: kind=false-statement id=grp.zoo.false-a4-normality-is-transitive check=attacked,script -->
**False: "a normal subgroup of a normal subgroup is normal in the whole group."**

*Why it is tempting.* Being a subgroup is transitive, and so is being a characteristic subgroup ([[grp.homs.characteristic-subgroup]]).

*Witness.* $\langle a \rangle \trianglelefteq V$ because $V$ is abelian, and $V \trianglelefteq A_4$. But $x \langle a \rangle x^{-1} = \langle c \rangle$, so $\langle a \rangle$ is not normal in $A_4$.

*Where the argument fails.* Conjugating by $g \in A_4$ maps $V$ to itself, but it is an automorphism of $V$ that need not be conjugation by an element of $V$. Here conjugation by $x$ acts on $V$ by $a \mapsto c \mapsto b \mapsto a$, an automorphism of $V$ that no element of the abelian group $V$ induces. Normality of $\langle a \rangle$ in $V$ protects it only against conjugation by elements of $V$.

<!-- unit: kind=false-statement id=grp.zoo.false-a4-maximal-subgroups-have-prime-index check=attacked,script -->
**False: "a maximal subgroup of a finite group has prime index."**

*Why it is tempting.* It holds in every finite $p$-group and, more generally, in every finite nilpotent group, where maximal subgroups are normal; and in abelian groups the maximal subgroups have prime index.

*Witness.* $P_4 = \langle (1\,2\,3) \rangle$ is maximal in $A_4$ ([[grp.zoo.a4-subgroup-lattice]]) and has index 4.

*Where the argument fails.* The tempting argument says: a maximal subgroup $M$ is normal, so $G / M$ has no proper non-trivial subgroups and is cyclic of prime order. In $A_4$ the maximal subgroup $P_4$ is not normal: it has four conjugates, so the quotient does not exist. The other maximal subgroup, $V$, is normal and has prime index 3, as the argument predicts.

<!-- unit: kind=false-statement id=grp.zoo.false-a4-two-relations-suffice check=attacked,script -->
**False: "a group generated by two elements $g, h$ with $g^3 = h^2 = e$ has at most 12 elements" (the relation $(gh)^3 = e$ dropped).**

*Why it is tempting.* The presentation of $A_4$ has three relations, and the first two already fix the orders of the generators; the third looks like a detail.

*Witness.* In the plane, let $X$ be the rotation by a third of a turn about the origin and $Y$ the half turn about the point $(1, 0)$, that is $Y(u) = (2, 0) - u$. Then $X^3 = Y^2 = \mathrm{id}$. The map $X Y X^{-1}$ is the half turn about the point $q = X(1, 0)$, namely $u \mapsto 2q - u$. A half turn about $p$ after a half turn about $q$ sends $u$ to $2p - (2q - u) = u + 2(p - q)$, a translation. So $Y \cdot X Y X^{-1}$ is translation by $2((1, 0) - q)$, which is not $0$ because $q \ne (1, 0)$. A non-zero translation has infinite order, so $\langle X, Y \rangle$ is infinite.

*Where the argument fails.* The bound in [[grp.zoo.a4-generators-and-presentation]] rests on $Y$ commuting with $X Y X^{-1}$, which was derived from $(XY)^3 = e$. Here $Y$ and $X Y X^{-1}$ are half turns, so each squares to the identity. If two such elements $s, t$ commuted, then $(st)^2 = s^2 t^2 = \mathrm{id}$, so $st$ would have order 1 or 2. But their product is a non-zero translation, which has infinite order. So they do not commute, and the subgroup $W$ of that proof does not close up.

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Give the order of every element of $A_4$, the number of elements of each order, and the exponent of $A_4$ (the least $m \ge 1$ with $g^m = e$ for all $g$). Does $A_4$ have an element whose order equals the exponent?

<details>
<summary>Solution</summary>

**Answer.** One element of order 1, three of order 2 (the double transpositions), eight of order 3 (the 3-cycles). The exponent is 6. No element has order 6.

The elements are listed by cycle type in Case 1. A double transposition is a product of two disjoint transpositions, which commute, so its square is $e$; it is not $e$, so its order is 2. A 3-cycle returns each of its three points after three steps and not before, so its order is 3. The exponent is the least common multiple of the element orders, $\mathrm{lcm}(1, 2, 3) = 6$, and no element has order 6 because the orders present are 1, 2 and 3.

**Techniques.** None from the registry. The solution reads orders off cycle types.

**Where else.** The same gap between the exponent and the element orders appears in $S_3$ ([[grp.zoo.s3]]); for finite abelian groups it cannot occur ([[grp.abelian.exponent]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.02 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 2.** (a) Show that $A_4$ has at least two elements of order 2, by exhibiting them. (b) Give a second argument that exhibits at most one element of order 2: show that if a group has exactly one element of order 2 then that element lies in the centre, and use a fact about the centre of $A_4$. (c) How many elements of order 2 does $A_4$ have?

<details>
<summary>Solution</summary>

(a) $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ are products of two transpositions, so they are even and lie in $A_4$. Each is a product of two disjoint transpositions, which commute and square to $e$, so each squares to $e$ and is not $e$: each has order 2. They are different permutations (the first sends 1 to 2, the second sends 1 to 3).

(b) Suppose a group $G$ has exactly one element $t$ of order 2. For $g \in G$, the conjugate $g t g^{-1}$ satisfies $(g t g^{-1})^2 = g t^2 g^{-1} = e$ and is not $e$ (else $t = e$), so it has order 2, and therefore $g t g^{-1} = t$. So $t$ commutes with every $g$, and $t \in Z(G)$. Now $A_4$ has elements of order 2 (for instance $(1\,2)(3\,4)$), and its centre is trivial ([[grp.zoo.a4-elements-and-classes]]), so no element of order 2 is central. Hence $A_4$ does not have exactly one; it has at least two.

(c) Exactly three: $a, b, c$. An element of order 2 in $S_4$ is a transposition or a double transposition, and transpositions are odd.

**Techniques.** [[tech.act-by-conjugation-on-elements]]: part (b) uses that conjugation preserves orders, so a unique element of a given order is fixed by every conjugation and is central.

**Where else.** The same argument shows that the unique involution of $Q_8$ ([[grp.zoo.q8]]) and of the dicyclic groups ([[grp.zoo.dicn]]) is central.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** List every subgroup of $A_4$ by its elements, and give the number of subgroups of each order.

<details>
<summary>Solution</summary>

**Answer.** Ten subgroups:

- order 1: $\lbrace e \rbrace$;
- order 2: $\lbrace e, (1\,2)(3\,4) \rbrace$, $\lbrace e, (1\,3)(2\,4) \rbrace$, $\lbrace e, (1\,4)(2\,3) \rbrace$;
- order 3: $\lbrace e, (2\,3\,4), (2\,4\,3) \rbrace$, $\lbrace e, (1\,3\,4), (1\,4\,3) \rbrace$, $\lbrace e, (1\,2\,4), (1\,4\,2) \rbrace$, $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$;
- order 4: $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$;
- order 6: none;
- order 12: $A_4$.

Counts by order $1, 2, 3, 4, 6, 12$: $1, 3, 4, 1, 0, 1$.

*Reason.* Orders of subgroups divide 12 (Lagrange). A subgroup of order 2 or 3 is cyclic, generated by an element of that order; there are three elements of order 2 and eight of order 3, and a subgroup of order 3 holds two of them, so there are 3 and 4 such subgroups. A subgroup of order 4 consists of elements of order 1, 2 or 4; there are no elements of order 4, and the elements of order 1 or 2 are exactly the four of the listed set, which is closed under products (the product of two distinct double transpositions is the third). For order 6: such a subgroup would have index 2, hence contain every square; each 3-cycle $t$ is $(t^2)^2$, so it would contain eight 3-cycles, too many.

**Techniques.** [[tech.count-elements-by-order]]: subgroups of prime order are counted by dividing the number of elements of that order by $p - 1$.

**Where else.** The same count gives the subgroups of prime order of $S_4$ ([[grp.zoo.s4]]) and the number of Sylow subgroups of order 5 in $A_5$ ([[grp.zoo.a5]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) Find all normal subgroups of $A_4$. (b) Is $A_4$ generated by its proper normal subgroups taken together? (c) Is $A_4$ generated by its proper subgroups taken together?

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $V$ and $A_4$. (b) No: the proper normal subgroups $1$ and $V$ generate $V$. (c) Yes: for instance $V$ and $\langle (1\,2\,3) \rangle$ generate $A_4$.

(a) A normal subgroup is a union of conjugacy classes containing $\lbrace e \rbrace$, and its order divides 12. The classes have sizes $1, 3, 4, 4$, so the possible totals are $1, 4, 5, 8, 9, 12$, and the divisors of 12 among them are $1, 4, 12$. A total of 4 can only be $1 + 3$, giving $\lbrace e, a, b, c \rbrace = V$, which is a subgroup. So the normal subgroups are $1$, $V$, $A_4$.

(b) The subgroup generated by $1$ and $V$ is $V$, since $V$ is already a subgroup containing both. $V \ne A_4$. So $A_4$ is not the join of its proper normal subgroups; equivalently, it has a largest proper normal subgroup, $V$, and every proper normal subgroup lies in it.

(c) The subgroup generated by $V$ and $\langle (1\,2\,3) \rangle$ has order divisible by 4 and by 3, so by 12. So it is $A_4$. In fact every finite group that is not cyclic is the union, hence the join, of its proper subgroups (each element lies in the cyclic subgroup it generates, which is proper), and $A_4$ is not cyclic.

**Techniques.** [[tech.build-normal-subgroups-from-classes]]: part (a) lists the unions of classes whose sizes add up to a divisor of the order.

**Where else.** The same search finds the normal subgroups of $S_4$ ([[grp.zoo.s4]]) and proves $A_5$ simple ([[grp.permutations.a5-simple]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** True or false: the elements of $A_4$ whose order divides 3 form a subgroup.

<details>
<summary>Solution</summary>

**False.** These elements are $e$ and the eight 3-cycles: nine elements. A subgroup of $A_4$ has order dividing 12, and 9 does not divide 12. A direct witness of non-closure: applying $(1\,2\,4)$ first and then $(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 3 \mapsto 1$, $2 \mapsto 4 \mapsto 4$, $4 \mapsto 1 \mapsto 2$, so $(1\,2\,3)(1\,2\,4) = (1\,3)(2\,4)$, of order 2.

**Techniques.** None from the registry. The solution compares a count with Lagrange's theorem and then computes one product.

**Where else.** In an abelian group the elements of order dividing $m$ always form a subgroup; in the quaternion group ([[grp.zoo.q8]]) the elements of order dividing 2 do too, while in $S_3$ ([[grp.zoo.s3]]) they do not.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false: every element of $A_4$ other than $e$ lies in exactly one maximal subgroup of $A_4$.

<details>
<summary>Solution</summary>

**True.** The maximal subgroups are $V$ and the four subgroups $P_1, \dots, P_4$ of order 3 ([[grp.zoo.a4-subgroup-lattice]]). An element of order 2 lies in $V$ and in no $P_i$, since $P_i$ has odd order. A 3-cycle $t$ lies in $\langle t \rangle$, which is one of the $P_i$, and in no other: two distinct subgroups of order 3 meet in a subgroup of order dividing 3 and less than 3, so only in $e$. It does not lie in $V$, which has no element of order 3. So the five maximal subgroups split the eleven non-identity elements as $3 + 2 + 2 + 2 + 2$.

**Techniques.** None from the registry. The solution reads the containments off the subgroup list.

**Where else.** The same kind of splitting, a group as a union of subgroups meeting only in $e$, holds in $V_4$ ([[grp.zoo.v4]]) and in the Frobenius group of order 20 ([[grp.zoo.f20]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** For each pair of orders below, find two elements of $A_4$ with those orders that generate $A_4$, or show that none exist. (a) Orders 3 and 3. (b) Orders 2 and 3. (c) Orders 2 and 2. (d) Also find two elements of order 3 that do not generate $A_4$.

<details>
<summary>Solution</summary>

(a) $(1\,2\,3)$ and $(1\,2\,4)$. They lie in different subgroups of order 3 ($P_4$ and $P_3$), so the subgroup they generate properly contains $P_4$; its order is divisible by 3 and larger than 3, so it is 6 or 12, and there is no subgroup of order 6. So it is $A_4$.

(b) $(1\,2\,3)$ and $(1\,2)(3\,4)$: the subgroup they generate has order divisible by 2 and by 3, so 6 or 12, hence 12.

(c) None. The elements of order 2 are $a, b, c$, all in the subgroup $V$, so any two of them generate a subgroup of $V$.

(d) $(1\,2\,3)$ and $(1\,3\,2)$ generate only $P_4$ of order 3.

**Techniques.** None from the registry. Each part bounds the generated subgroup by Lagrange's theorem and the list of subgroups.

**Where else.** The same reasoning finds generating pairs of $S_4$ ([[grp.zoo.s4]]) and of $A_5$ ([[grp.zoo.a5]]); in a dihedral group, by contrast, two elements of order 2 can generate everything ([[grp.zoo.dn]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.08 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 8.** The lines below, with two that do not belong, make a proof that the derived subgroup $D$ of $A_4$ is $V$. Give the order of the lines that make the proof, and name the two that do not belong.

- (A) Since $D$ is $1$ or $V$, and $A_4$ is not abelian because $(1\,2\,3)$ and $(1\,2)(3\,4)$ do not commute, $D \ne 1$; therefore $D = V$.
- (B) $V$ is normal in $A_4$, and the quotient $A_4 / V$ has order $12 / 4 = 3$, so it is cyclic and in particular abelian.
- (C) $V$ is abelian, so $D \le V$.
- (D) $D$ is a normal subgroup of $A_4$, and the normal subgroups of $A_4$ are $1$, $V$ and $A_4$; since $D \le V$, $D$ is $1$ or $V$.
- (E) A quotient $G / N$ by a normal subgroup $N$ is abelian exactly when $N$ contains the derived subgroup of $G$; since $A_4 / V$ is abelian, $D \le V$.
- (F) Every commutator of two 3-cycles is a 3-cycle, so $D$ contains a 3-cycle.

<details>
<summary>Solution</summary>

**Answer.** B, E, D, A. Lines C and F do not belong.

The order is forced, because each line after the first starts from the conclusion of the line before it: B shows that $A_4 / V$ is abelian, which E uses to get $D \le V$; D uses $D \le V$ to get that $D$ is $1$ or $V$; and A uses that to conclude $D = V$. No other order of B, D, E, A has every line's premise proved before it.

C draws a true conclusion from the wrong reason: that $V$ is abelian says the derived subgroup of $V$ is trivial, not that the derived subgroup of $A_4$ lies in $V$; what puts $D$ inside $V$ is that the quotient $A_4 / V$ is abelian (line E). F is false: the commutator of $(1\,2\,3)$ and $(1\,2\,4)$ is a double transposition, and no commutator is a 3-cycle, since all commutators lie in $D = V$.

For the record, the products in A: $(1\,2\,3)(1\,2)(3\,4) = (1\,3\,4)$ while $(1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$.

**Techniques.** [[tech.abelianise]]: the proof uses that a map to an abelian quotient kills the derived subgroup.

**Where else.** The derived subgroup of $S_4$ is found the same way ([[grp.zoo.s4]]), and so is that of $D_n$ ([[grp.zoo.dn]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.09 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 9.** Supply the missing step.

*Claim.* Every homomorphism $f$ from $A_4$ to a group $C$ of order 2 sends every element to the identity.

*Step 1.* For a 3-cycle $t$, $f(t)^3 = f(t^3) = f(e)$ is the identity, and the order of $f(t)$ divides both 3 and 2 (Lagrange in $C$), so $f(t)$ is the identity.

*Step 2.* ...

*Step 3.* So the kernel of $f$, a subgroup, contains a generating set of $A_4$, and $f$ sends everything to the identity.

<details>
<summary>Solution</summary>

**Missing step.** The 3-cycles generate $A_4$. The subgroup they generate contains the eight 3-cycles and $e$, so it has at least 9 elements; its order divides 12, and the only divisor of 12 that is at least 9 is 12. So it is all of $A_4$.

**Techniques.** [[tech.check-on-generators]]: a statement (here, lying in the kernel) is proved for a generating set and then holds on the subgroup generated.

**Where else.** The same step shows that $A_n$ has no surjection onto $C_2$ for any $n$ (Exercise 16), and that the sign is the only non-trivial homomorphism from $S_n$ to $C_2$ ([[grp.permutations.sign]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find the wrong step.

*Claim.* Every group $G$ of order 12 has a normal subgroup of order 3.

1. Since $12 = 4 \cdot 3$, the Sylow 3-subgroups of $G$ have order 3.
2. Their number $n_3$ divides 4 and is congruent to 1 modulo 3.
3. The divisors of 4 are 1, 2 and 4, and of these only 1 is congruent to 1 modulo 3.
4. So $n_3 = 1$, and the only Sylow 3-subgroup is normal.

<details>
<summary>Solution</summary>

**Step 3 is wrong.** $4 = 3 + 1$ is also congruent to 1 modulo 3. So $n_3$ is 1 or 4, and the claim is false: $A_4$ has four subgroups of order 3 (the $P_i$), none of them normal.

What survives is this. If $n_3 = 4$, the four subgroups of order 3 meet pairwise only in $e$, so they contain $4 \cdot 2 = 8$ elements of order 3. That leaves $12 - 8 = 4$ elements, and a Sylow 2-subgroup has 4 elements, none of order 3; so there is exactly one Sylow 2-subgroup, and it is normal. In $A_4$ it is $V$. So every group of order 12 has a normal Sylow 3-subgroup or a normal Sylow 2-subgroup.

**Techniques.** [[tech.narrow-the-sylow-count]]: list the divisors of the index that are 1 modulo $p$. [[tech.count-elements-until-no-room]]: with $n_3 = 4$, count the elements of order 3 and see what room is left.

**Where else.** The same count is the start of the classification of groups of order 12 ([[grp.classification.order-12]]) and of the proof that a group of order $p^2 q$ has a normal Sylow subgroup ([[grp.sylow.order-p2q]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** For each subgroup $H$ of $A_4$ find the normaliser $N_{A_4}(H)$ and the number of conjugates of $H$. How many conjugacy classes of subgroups does $A_4$ have?

<details>
<summary>Solution</summary>

**Answer.**

| $H$ | $N_{A_4}(H)$ | conjugates |
|---|---|---|
| $1$ | $A_4$ | 1 |
| $\langle a \rangle$, $\langle b \rangle$, $\langle c \rangle$ | $V$ | 3 |
| $P_i$ | $P_i$ | 4 |
| $V$ | $A_4$ | 1 |
| $A_4$ | $A_4$ | 1 |

There are five conjugacy classes of subgroups.

The number of conjugates of $H$ is the index of its normaliser, since the conjugates form one orbit under conjugation and the stabiliser of $H$ is $N_{A_4}(H)$. $1$, $V$ and $A_4$ are normal. For $\langle a \rangle$: conjugation by $x$ sends it to $\langle c \rangle$ and then to $\langle b \rangle$, and every conjugate is a subgroup of order 2, so there are exactly 3 conjugates and the normaliser has order $12 / 3 = 4$; it contains $V$ because $V$ is abelian, so it is $V$. For $P_i$: $g P_i g^{-1} = P_{g(i)}$, and $A_4$ moves $i$ to every point (it contains 3-cycles through $i$), so there are 4 conjugates and the normaliser has order 3; it contains $P_i$, so it is $P_i$. The classes of subgroups are $\lbrace 1 \rbrace$, the three subgroups of order 2, the four of order 3, $\lbrace V \rbrace$ and $\lbrace A_4 \rbrace$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of $H$ is the index of $N_G(H)$.

**Where else.** The same count gives the number of Sylow subgroups as an index of a normaliser ([[grp.sylow.counting]]) and the conjugacy classes of subgroups of $S_4$ ([[grp.zoo.s4]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** Settle each statement. (a) Every automorphism of $A_4$ maps each conjugacy class of $A_4$ onto a conjugacy class. (b) Every automorphism of $A_4$ maps each conjugacy class of $A_4$ onto itself.

<details>
<summary>Solution</summary>

(a) **True.** Let $\varphi$ be an automorphism. If $h = g k g^{-1}$ then $\varphi(h) = \varphi(g) \varphi(k) \varphi(g)^{-1}$, so $\varphi$ maps the class of $k$ into the class of $\varphi(k)$. The same holds for $\varphi^{-1}$, so $\varphi$ maps the class of $k$ onto the class of $\varphi(k)$.

(b) **False.** Conjugation by the odd permutation $(1\,2)$ maps $A_4$ to itself (it is normal in $S_4$), so it is an automorphism of $A_4$. By relabelling it sends $(1\,2\,3)$ to $(2\,1\,3) = (1\,3\,2)$. These two lie in different classes of $A_4$: the class of $(1\,2\,3)$ has 4 elements, $(1\,2\,3)$ and its conjugates by $a, b, c$, which are $(1\,4\,2), (1\,3\,4), (2\,4\,3)$, and $(1\,3\,2)$ is not among them. So this automorphism moves a class to a different class, and in particular it is not inner.

**Techniques.** [[tech.conjugate-by-relabelling]]: the conjugate of a cycle is found by applying the conjugating permutation to its entries.

**Where else.** Relabelling also produces the outer automorphisms of the dihedral groups ([[grp.zoo.dn]]) and shows that conjugation by a transposition is an automorphism of $A_5$ that is not inner ([[grp.zoo.a5]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** How many homomorphisms are there (a) from $A_4$ to $C_6$, (b) from $A_4$ to $S_3$, (c) from $A_4$ to $C_2$?

<details>
<summary>Solution</summary>

**Answer.** (a) 3. (b) 3. (c) 1.

The kernel of a homomorphism out of $A_4$ is a normal subgroup, so it is $1$, $V$ or $A_4$.

(a) $C_6$ is abelian, so every homomorphism to it kills the derived subgroup $V$ and factors through $A_4 / V \cong C_3$. Homomorphisms from $C_3$ to $C_6$ are fixed by the image of a generator, which must have order dividing 3: the elements of $C_6$ of order 1 or 3 are three. So there are 3 homomorphisms.

(b) The kernel cannot be $1$, as $12 > 6$. If it is $A_4$ the homomorphism is trivial: 1 homomorphism. If it is $V$, the image has order 3, so it is the subgroup $A_3$ of order 3 in $S_3$, and the homomorphism is $A_4 \to A_4 / V \cong C_3$ followed by an isomorphism onto $A_3$; there are 2 isomorphisms from $C_3$ to $A_3$ (a generator goes to either 3-cycle). Total $1 + 2 = 3$.

(c) $C_2$ is abelian, so homomorphisms factor through $C_3$; a homomorphism from $C_3$ to $C_2$ sends a generator to an element of order dividing both 3 and 2, the identity. So only the trivial homomorphism.

**Techniques.** [[tech.abelianise]]: maps to abelian groups are counted on $A_4 / A_4' \cong C_3$. [[tech.list-the-possible-kernels]]: in (b) the kernel is one of the three normal subgroups.

**Where else.** The same count of homomorphisms through the abelianisation applies to $S_n$, whose abelianisation is $C_2$ ([[grp.permutations.sign]]), and to $Q_8$ ([[grp.zoo.q8]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** For which $n$ does $A_4$ have a transitive action on a set of $n$ points? For each such $n$, how many transitive actions are there up to equivalence (a bijection of the sets that respects the actions)?

<details>
<summary>Solution</summary>

**Answer.** $n \in \lbrace 1, 3, 4, 6, 12 \rbrace$, with exactly one transitive action for each, up to equivalence. In particular there is none on 2 points.

A transitive action of $G$ on $n$ points is equivalent to the action by left multiplication on the left cosets of a point stabiliser $H$, which has index $n$; and the actions on the cosets of $H$ and of $H'$ are equivalent exactly when $H$ and $H'$ are conjugate ([[grp.actions.transitive-is-coset-action]], [[grp.actions.equivariant-map]]). So transitive actions up to equivalence correspond to conjugacy classes of subgroups, with $n$ the index. By Exercise 11 the classes are: $\lbrace 1 \rbrace$ (index 12), the subgroups of order 2 (index 6), the subgroups of order 3 (index 4), $\lbrace V \rbrace$ (index 3), $\lbrace A_4 \rbrace$ (index 1). The five indices are distinct, so each $n$ has one action. The action on 4 points is the natural one on $1, 2, 3, 4$ (the stabiliser of a point is a $P_i$), the action on 3 points is through $A_4 / V \cong C_3$ (or, equivalently, conjugation on the three elements $a, b, c$), and the action on 12 points is the regular action.

**Techniques.** [[tech.act-on-cosets]]: every transitive action is the action on the cosets of a point stabiliser.

**Where else.** The same correspondence lists the transitive actions of $S_3$ ([[grp.zoo.s3]]) and shows that $A_5$ has no transitive action on fewer than 5 points other than the trivial one ([[grp.zoo.a5]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a group of order 12 that has more than one subgroup of order 3. Prove that $G \cong A_4$.

<details>
<summary>Solution</summary>

The subgroups of order 3 are the Sylow 3-subgroups. Their number $n_3$ divides 4 and is 1 modulo 3 ([[grp.sylow.counting]]), so it is 1 or 4, and by hypothesis $n_3 = 4$. Let $\Sigma$ be the set of the four subgroups of order 3, and let $G$ act on $\Sigma$ by conjugation, $g \cdot P = g P g^{-1}$; this gives a homomorphism $\theta : G \to \mathrm{Sym}(\Sigma) \cong S_4$.

The Sylow 3-subgroups are all conjugate ([[grp.sylow.conjugacy]]), so the action is transitive, and by orbit–stabiliser the stabiliser of $P$, which is $N_G(P)$, has index 4, so order 3. It contains $P$, so $N_G(P) = P$. The kernel of $\theta$ is the set of elements normalising every member of $\Sigma$, that is the intersection of the four normalisers, which are the four subgroups of order 3 themselves. Two distinct subgroups of order 3 meet only in $e$, so the kernel is trivial and $\theta$ is injective.

So $\theta(G)$ is a subgroup of $S_4$ of order 12. By [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]] it is $A_4$, and $\theta$ is an isomorphism from $G$ onto $A_4$. $\blacksquare$

Conversely $A_4$ has four subgroups of order 3, so the condition characterises $A_4$ among groups of order 12.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: $G$ acts on its Sylow 3-subgroups, with the normaliser as stabiliser. [[tech.identify-by-a-faithful-action-and-order]]: the action is faithful, so $G$ embeds in $S_4$, and its order names the image.

**Where else.** The same argument identifies a simple group of order 60 with $A_5$ ([[grp.sylow.simple-of-order-60]]) and the rotation group of a cube with $S_4$ ([[grp.zoo.s4]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.alternating-group-a4.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** For which $n \ge 1$ does $A_n$ have a subgroup of index 2? Investigate small cases, state a conjecture, and prove it. Then decide for which $n$ the symmetric group $S_n$ has exactly one subgroup of index 2.

<details>
<summary>Solution</summary>

*Small cases.* $A_1$ and $A_2$ are trivial and $A_3$ has order 3, odd; none has a subgroup of index 2. $A_4$ has none, by [[grp.zoo.a4-subgroup-lattice]]. For $A_5$, of order 60, a subgroup of index 2 would be normal and $A_5$ is simple ([[grp.permutations.a5-simple]]).

*Conjecture.* No $A_n$ has a subgroup of index 2.

*Proof.* For $n \le 2$, $A_n$ is trivial. Let $n \ge 3$ and suppose $H \le A_n$ has index 2. Then $H$ contains every square of an element of $A_n$ ([[grp.zoo.index-two-subgroup-contains-squares]]). Every 3-cycle $t$ is even and $t = (t^2)^2$, with $t^2$ even, so $t \in H$. The 3-cycles generate $A_n$ ([[grp.permutations.an-generated-by-3-cycles]]), so $H = A_n$, which does not have index 2. $\blacksquare$

*$S_n$.* For $n \ge 2$, $A_n$ has index 2 in $S_n$. If $H$ is any subgroup of index 2 in $S_n$, it contains every square, in particular every 3-cycle (for $n \ge 3$), so $H \supseteq A_n$, and the two have the same order, so $H = A_n$. For $n = 2$, $S_2$ has order 2 and its only subgroup of index 2 is the trivial one, which is $A_2$. So $S_n$ has exactly one subgroup of index 2 for every $n \ge 2$, and none for $n = 1$.

*What else a reader might find.* In the language of homomorphisms: $A_n$ has no surjection onto $C_2$, so every homomorphism from $A_n$ to an abelian group of order a power of 2 is trivial; and the sign is the only surjection from $S_n$ onto $C_2$. For $n \ge 5$ more is true: $A_n$ is simple and equal to its own derived subgroup, so it has no non-trivial abelian quotient at all, whereas $A_4$ has the quotient $C_3$.

**Techniques.** [[tech.reach-a-known-generating-set]]: the subgroup is shown to contain a set already known to generate, the 3-cycles.

**Where else.** The squares argument also shows that $A_4$ is the only subgroup of order 12 in $S_4$ ([[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]), and the 3-cycles generating $A_n$ are reached in the proof that $A_n$ is simple ([[grp.permutations.an-simple]]).

</details>

## Techniques in this lesson

- [[tech.build-normal-subgroups-from-classes]]: list unions of classes, containing $\lbrace e \rbrace$, whose sizes add up to a divisor of the order. Used in Proof B of [[grp.zoo.a4-subgroup-lattice]], in Proof A of [[grp.zoo.a4-normal-subgroups]] and in Exercise 4. Elsewhere: [[grp.permutations.a5-simple]], [[grp.zoo.s4]].
- [[tech.count-elements-by-order]]: sort the elements by order and count subgroups of prime order as (number of elements of order $p$) / $(p - 1)$. Used in Proof A of [[grp.zoo.a4-subgroup-lattice]], in the example on groups of order 12 and in Exercise 3. Elsewhere: [[grp.abelian.finite-structure]], [[grp.zoo.units-mod-n]].
- [[tech.identify-by-a-faithful-action-and-order]]: embed the group in $S_4$ by a faithful action and name the image by its order. Used in Proof A of [[grp.zoo.a4-tetrahedron]], in the example on $\mathrm{PSL}_2(\mathbb F_3)$ and in Exercise 15. Elsewhere: [[grp.zoo.s4]], [[grp.sylow.simple-of-order-60]].
- [[tech.compute-order-by-orbit-and-stabiliser]]: count the vertices and the rotations fixing one. Used in Proof A of [[grp.zoo.a4-tetrahedron]]. Elsewhere: [[grp.linear.order-of-gl]], [[grp.zoo.a5]].
- [[tech.conjugate-by-relabelling]]: conjugate a cycle by applying the conjugating permutation to its entries. Used in both proofs of [[grp.zoo.a4-elements-and-classes]], in Proof A of [[grp.zoo.a4-automorphisms]] and in Exercise 12. Elsewhere: [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.class-splitting-in-an]].
- [[tech.act-by-conjugation-on-elements]]: a unique element of a given order is fixed by conjugation, hence central. Used in Exercise 2. Elsewhere: [[grp.actions.class-equation]], [[grp.zoo.q8]].
- [[tech.act-by-conjugation-on-subgroups]]: the conjugates of $H$ number $[G : N_G(H)]$, and automorphisms permute a family of subgroups. Used in Proof B of [[grp.zoo.a4-automorphisms]] and in Exercises 11 and 15. Elsewhere: [[grp.sylow.counting]], [[grp.permutations.aut-of-sn]].
- [[tech.pin-down-a-map-by-generator-images]]: an automorphism is fixed by the images of $x$ and $y$, which must keep their orders. Used in Proof A of [[grp.zoo.a4-automorphisms]]. Elsewhere: [[grp.zoo.q8]], [[grp.homs.aut-of-cyclic]].
- [[tech.define-on-generators-and-check-relations]]: check the three relations on $x$ and $y$ to get a map from the presented group. Used in the proof of [[grp.zoo.a4-generators-and-presentation]]. Elsewhere: [[grp.free.von-dyck]], [[grp.zoo.dn]].
- [[tech.check-on-generators]]: two homomorphisms that agree on generators agree everywhere; a kernel that contains generators is everything. Used in Proof B of [[grp.zoo.a4-tetrahedron]] and in Exercise 9. Elsewhere: [[grp.permutations.sign]], [[grp.homs.homomorphism]].
- [[tech.recognise-a-product-from-inside]]: a normal $V$ and a complement $\langle x \rangle$ with $V \langle x \rangle = A_4$. Used in the proof of [[grp.zoo.a4-derived-subgroup-and-quotient]]. Elsewhere: [[grp.products.internal-semidirect-product]], [[grp.zoo.s4]].
- [[tech.abelianise]]: maps to abelian groups factor through $A_4 / V \cong C_3$. Used in Exercises 8 and 13. Elsewhere: [[grp.solvable.derived-subgroup]], [[grp.permutations.sign]].
- [[tech.list-the-possible-kernels]]: the kernel of a map out of $A_4$ is $1$, $V$ or $A_4$. Used in Exercise 13. Elsewhere: [[grp.homs.simple-group]], [[grp.zoo.a5]].
- [[tech.narrow-the-sylow-count]] and [[tech.count-elements-until-no-room]]: $n_3 \in \lbrace 1, 4 \rbrace$ for order 12, and with $n_3 = 4$ there is room for one Sylow 2-subgroup only. Used in Exercise 10. Elsewhere: [[grp.classification.order-12]], [[grp.sylow.order-p2q]].
- [[tech.act-on-cosets]]: transitive actions are actions on cosets of a point stabiliser. Used in Exercise 14. Elsewhere: [[grp.actions.transitive-is-coset-action]], [[grp.actions.n-factorial]].
- [[tech.compare-sizes-to-force-equality]]: an inclusion or an injection between sets of equal size is a bijection. Used in [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]], in the presentation and in Proof A of [[grp.zoo.a4-automorphisms]]. Elsewhere: [[grp.zoo.s3]], [[grp.linear.exceptional-isomorphisms]].
- [[tech.reach-a-known-generating-set]]: show that a subgroup contains every member of a set already known to generate, here the 3-cycles of $A_n$, reached as squares. Used in Exercise 16. Elsewhere: [[grp.permutations.an-generated-by-3-cycles]], [[grp.permutations.smaller-generating-sets-of-an]], [[x.grp.zoo.a5-and-s5.10]].

## Connections

The lesson takes $A_4$ as the kernel of the sign on $S_4$ ([[grp.permutations.alternating-group]]) and reads its classes off the cycle types of $S_4$ ([[grp.permutations.conjugacy-is-cycle-type]]). The splitting of the eight 3-cycles into two classes of four is the case $n = 4$ of the criterion [[grp.permutations.class-splitting-in-an]]: the cycle type $3 + 1$ has distinct odd parts. The lattice contains the standard gap in the converse of Lagrange's theorem ([[grp.permutations.a4-no-subgroup-of-order-6]]), and so $A_4$ contrasts with abelian groups, which have subgroups of every order dividing their order ([[grp.abelian.converse-of-lagrange]]). The chain $1 < V < A_4$ with factors $V_4$ and $C_3$ shows $A_4$ solvable ([[grp.solvable.solvable-group]]) and is the internal semidirect product of [[grp.products.internal-semidirect-product]]. The tetrahedron theorem is one case of the classification of finite rotation groups ([[grp.linear.finite-subgroups-of-so3]]); the example $\mathrm{PSL}_2(\mathbb F_3) \cong A_4$ is one of the small coincidences of [[grp.linear.exceptional-isomorphisms]], and it continues in [[grp.zoo.sl2-f3]]. The automorphism theorem uses the description of inner automorphisms ([[grp.homs.inner-automorphisms]]), and its Proof B is the same move as the computation of $\mathrm{Aut}(S_n)$ through point stabilisers ([[grp.permutations.aut-of-sn]]). $A_4$ sits inside $S_4$ ([[grp.zoo.s4]]) as its only subgroup of index 2, and inside $A_5$ ([[grp.zoo.a5]]) as a point stabiliser. Among groups of order 12 ([[grp.classification.order-12]]) it is the one with no normal subgroup of order 3 (Exercise 15). The easily confused neighbours are the other groups of order 12, separated in the example by element orders, and $S_4$, whose subgroups of order 6 (the four point stabilisers, each a copy of $S_3$) are exactly what $A_4$ lacks. The proof that a subgroup of index 2 contains all squares is the same idea in the lattice of $A_4$ and in the uniqueness of $A_4$ inside $S_4$, as recorded in the front matter.

## Check record

### Round 1 (5 December 2026)

**Attack.** One attacker, who saw only this file, read every unit of the lesson, so every unit is marked `attacked`. Composing right to left, the attacker recomputed the parity classification and the lists of Case 1; the conjugates $a x a^{-1} = (1\,4\,2)$, $b x b^{-1} = (1\,3\,4)$, $c x c^{-1} = (2\,4\,3)$ and $x a x^{-1} = c$, $x c x^{-1} = b$, $x b x^{-1} = a$; the class sizes $1, 3, 4, 4$, the fixed points, the centralisers and the trivial centre; the ten subgroups by brute force, the containments, the maximal subgroups and the normal subgroups $1$, $V$, $A_4$; the squares in $A_4$ and of the 4-cycles; the derived subgroup and the commutators; the semidirect decomposition; the presentation and every line of the derivation of $|G| \le 12$; Proof B of the automorphism theorem, and that every permutation conjugating $x$ to $x^{-1}$ is odd; the tetrahedron (the distances, the determinant, the half turns, all 24 signed permutation matrices preserving the vertices with determinant equal to the sign, the twelve rotations, the reflection arithmetic and the stabiliser argument); the map from $\mathrm{SL}_2(\mathbb F_3)$ onto $A_4$; the plane witness; the table of the groups of order 12; and every answer of Exercises 1 to 7 and 9 to 14, with the homomorphism counts by brute force (3 to $C_6$, 3 to $S_3$, 1 to $C_2$), the normalisers, the five classes of subgroups and the transitive degrees $1, 3, 4, 6, 12$, and Exercises 8, 15 and 16, with every witness of the false statements. No concrete computation or statement of a theorem was found wrong. Fourteen objections were raised: 2 `error`, 3 `gap`, 4 `unclear`, 5 `nit`. All are resolved.

1. **grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six** (the paragraph comparing the two proofs), `error`. It said a third route through Sylow subgroups was set as Exercise 15, but Exercise 15 proves that a group of order 12 with more than one subgroup of order 3 is $A_4$, and says nothing about subgroups of order 6. *Fixed:* the sentence is removed.
2. **grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six** (same paragraph), `nit`. "It carries over unchanged to every $A_n$" was too strong: for $A_n$ the count $8 > 6$ is replaced by generation by 3-cycles. *Fixed:* the paragraph now says that Proof A carries over to every $A_n$ with $n \ge 3$, with the count replaced by the fact that the 3-cycles, all squares, generate $A_n$ (Exercise 16).
3. **x.grp.zoo.alternating-group-a4.08**, `error`. The key accepted only A, B, C, D, E, F with D and E exchangeable, but the lines depended on each other only through B before C and A, C, D, E before F, so orders such as B, C, A, D, E, F were also valid and a fixed key would mark them wrong. *Fixed:* the exercise is rewritten with four proof lines that chain: each line after the first starts from the conclusion of the line before. The two lines that do not belong are kept (now C and F). The key is B, E, D, A. The script encodes each line's premise and conclusion and checks, over all 24 orders of the four lines, that this is the only valid one.
4. **grp.zoo.false-subgroup-of-every-divisor-order**, `gap` (and unclear). The symbols $s$ and $t$ were not introduced, and the claim that the six-element set is not closed had no reason. *Fixed:* $t$ of order 3 and $s$ of order 2 are now introduced; if $\langle t \rangle \langle s \rangle$ were a subgroup, $\langle t \rangle$ would have index 2 in it and so be normalised by $s$, but $N_{A_4}(\langle t \rangle) = \langle t \rangle$ (Exercise 11) has no element of order 2. The script asserts, for every such pair, that the six products are distinct and not closed, and that the normaliser of $\langle t \rangle$ is $\langle t \rangle$.
5. **grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six**, `gap`. It said the containments were handled as in Proof A using only the element count, but Proof A's step on containments uses the absence of a subgroup of order 6. *Fixed:* the proof now says the containments are read off as in Proof A once the case of order 6 is settled.
6. **grp.zoo.a4-generators-and-presentation.proof-normal-four-subgroup-bounds-the-order**, `unclear`. The letter $K$ named the subgroup $\lbrace e, Y, v, w \rbrace$ of the presented group, though $K$ already names a class of 3-cycles. *Fixed:* the subgroup is now $W$, in the proof and in [[grp.zoo.false-a4-two-relations-suffice]], which refers to it.
7. **grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group**, `gap`. Part 2 of the theorem says each of $K$ and $K'$ holds exactly one 3-cycle fixing each point; Proof B did not mention it, and Proof A checked it only for $K$. *Fixed:* Proof A now adds that $t$ and $t^{-1}$ fix the same point, so the same holds for $K'$; Proof B states the fact with the same reason and points to Proof A.
8. **x.grp.zoo.alternating-group-a4.02**, part (b), `unclear`. It asked for an argument that does not exhibit the elements, but the solution exhibits $(1\,2)(3\,4)$ to show that one exists. *Fixed:* part (b) now asks for an argument that exhibits at most one element of order 2.
9. **grp.zoo.a4-automorphisms.proof-act-on-the-four-subgroups-of-order-three** (the paragraph comparing the two proofs), `unclear`. It said Proof A yields only a number, but Proof A also yields the isomorphism $g \mapsto \gamma_g$. *Fixed:* the paragraph now says that both proofs end with $g \mapsto \gamma_g$, that Proof A's upper bound is only a count, and that Proof B's upper bound is itself an explicit map from $\mathrm{Aut}(A_4)$ to $S_4$, the inverse of $\gamma$.
10. **x.grp.zoo.alternating-group-a4.16**, `nit`. Its solution tags [[tech.reach-a-known-generating-set]], which was missing from the front-matter `techniques` and from the section on techniques; seven ids cited in examples and exercises were missing from `assumes`. *Fixed:* the technique is in the registry and is now listed in both places, with where else it appears. `assumes` now has entries, with reasons, for [[grp.homs.first-isomorphism]], [[grp.sylow.counting]], [[grp.sylow.conjugacy]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.equivariant-map]], [[grp.permutations.an-generated-by-3-cycles]] and [[grp.permutations.a5-simple]]. The references [[grp.zoo.dic3]] and [[grp.zoo.dicn]] resolve to units of lesson 08; they name groups and are not used as premises, so they are not in `assumes`.
11. **grp.zoo.pair-cycle-types-and-tetrahedron-axes**, `unclear`. "A 3-cycle is fixed by choosing the point it leaves alone" used "fixed" in a second sense beside "fixed point"; and "nothing in Case 2 could give an odd permutation" pointed at a list of twelve rotations that are all even anyway. *Fixed:* "determined by", and "no rotation of the tetrahedron gives an odd permutation".
12. **grp.zoo.a4**, `nit`. "The product of any two of $a, b, c$ is the third" fails for a repeated element. *Fixed:* "any two distinct elements among $a, b, c$".
13. **grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign**, `nit`. The name $O_4$ for the group of orthogonal maps permuting the vertices reads as the orthogonal group of $\mathbb R^4$. *Fixed:* renamed $\widehat T$.
14. **Connections section**, `nit`. "$S_4$, whose subgroup of order 6" suggested there is one; there are four. *Fixed:* "whose subgroups of order 6 (the four point stabilisers, each a copy of $S_3$)". The script asserts that these four are all the subgroups of order 6 in $S_4$.

Units changed in this round: grp.zoo.pair-cycle-types-and-tetrahedron-axes; grp.zoo.a4; grp.zoo.a4-elements-and-classes.proof-centraliser-of-a-three-cycle; grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group; grp.zoo.a4-subgroup-lattice.proof-class-sizes-cannot-sum-to-six; grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign; grp.zoo.a4-generators-and-presentation.proof-normal-four-subgroup-bounds-the-order; grp.zoo.a4-automorphisms.proof-act-on-the-four-subgroups-of-order-three; grp.zoo.false-subgroup-of-every-divisor-order; grp.zoo.false-a4-two-relations-suffice; x.grp.zoo.alternating-group-a4.02; x.grp.zoo.alternating-group-a4.08; the front matter, the section on techniques and the Connections section.

**Script.** `checks/a4.py` (plain Python with `assert`; permutations as tuples composed right to left, sympy used only to cross-check two orders). It builds $A_4$ inside $S_4$ and asserts: the element counts by cycle type and order; the four classes $\lbrace e \rbrace$, $\lbrace a, b, c \rbrace$, $K$, $K'$, the fixed points of their elements and the conjugates used in both proofs; the trivial centre and the centralisers of $a$ and $x$, in $A_4$ and, for $x$, in $S_4$, with their orders read off the class sizes as in Proof B; all ten subgroups found by brute force, with their orders, containments and maximal ones; that the squares of $A_4$ are $e$ and the 3-cycles; the class-size sums; the three normal subgroups; that the commutators form $V$; the semidirect decomposition and the action of $x$ on $V$; that $A_4$ is the only subgroup of order 12 in $S_4$ and the three squares of 4-cycles; the twelve rotation matrices of the tetrahedron, their action on the vertices, the orbit and stabiliser of $v_1$, the dot products, the six reflections and that the determinant equals the sign on all 24 orthogonal signed permutation matrices preserving the vertices; the products and relations of the presentation, the subgroup $W$ realised in $A_4$, and that the 3-cycles, and each pair of a 3-cycle and an involution, generate $A_4$; that the 24 candidate generator images all give automorphisms, that they coincide with conjugation by $S_4$, that $g P_i g^{-1} = P_{g(i)}$, and that an automorphism fixing each $P_i$ is the identity; the action of $\mathrm{SL}_2(\mathbb F_3)$ on four lines, with kernel $\lbrace \pm I \rbrace$ and image $A_4$; the element-order table of the five groups of order 12 (built as explicit products); every witness of the false statements, including, for every pair of an element of order 3 and one of order 2, that the six products are not closed and that the normaliser of the subgroup of order 3 has no involution, and exact arithmetic for the plane isometries (that $Y$ and $X Y X^{-1}$ are involutions, that their product is a non-zero translation whose square is not the identity, and that they do not commute); every numerical answer of Exercises 1 to 7 and 9 to 14, including brute-force counts of homomorphisms to $C_6$, $S_3$ and $C_2$; the facts used in the lines of Exercise 8 and, by trying all 24 orders, that its key is the only valid order; for Exercise 16 the squares and generation for $A_n$ and $S_n$ with $n \le 6$; and that the subgroups of order 6 in $S_4$ are the four point stabilisers.

What `script` covers here: concrete claims only (orders, counts, lists, witnesses, finite tables). A claim about every group, every $n$ or every subgroup of index 2, and every proof, is never covered by the mark; the script only tests such a claim at the instances named above. So the lemma on index-2 subgroups and its proof, and Exercise 15, which proves a statement about every group of order 12 and is tested only at $A_4$ itself, are marked `attacked` and not `script`. Exercise 16 keeps `script` for its small cases ($n \le 6$), not for its general proof.

**Not checked by the script.** The abstract parts of proofs: the bound $|G| \le 12$ for the presented group is proved in the text, and only its image in $A_4$ and the order of the presented group (by coset enumeration in sympy) are checked; the general lemma on index-2 subgroups; the general arguments of Exercises 15 and 16.

### Round 2 (5 December 2026)

**Attack.** A second attacker, who saw only this file, read every unit changed in round 1 and confirmed all fourteen round-1 objections resolved, both errors and the three gaps among them. Independently, by script and by hand, the attacker rechecked: the pair and the data sheet (the parity split, the distances between vertices, the half turns, the rotation $(x, y, z) \mapsto (z, x, y)$, the determinant); the theorem on classes (the conjugates, $K$ and $K'$ with their fixed points, the centralisers, the cosets of $V$); Proof B of the subgroup theorem; Proof B of the tetrahedron theorem (the dot products, the six reflections, all 24 linear maps preserving the vertices, with determinant equal to the sign); the presentation (every identity, the closure and normality of $W$, and coset enumeration giving 12); Proof B of the automorphism theorem; the false statements, for all $8 \cdot 3$ pairs $(t, s)$, and the plane witness; Exercise 8 over all 24 orders (only B, E, D, A is valid; C is a non-sequitur and F is false, since every commutator lies in $V$); Exercise 2; the Connections section, the claim that $A_4$ is the smallest group with such a gap (through the groups of order below 12), the four subgroups of order 6 in $S_4$, and the eighteen techniques; and the tally and the `check` attributes. Six objections were raised: 1 `gap` and 5 `nit` (the last an optional nit on this record). All are fixed.

1. **grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group**, `gap`. Its last line said the centralisers and the centre follow as in the last two steps of Proof A, but those steps give only $C_{A_4}(a) = V$ and the centre; Proof A gets $C_{A_4}(x) = \langle x \rangle$ earlier, from the centraliser in $S_4$, which Proof B avoids. So $C_{A_4}(x) = P_4$ was not proved in Proof B. *Fixed:* Proof B now ends with its own step on centralisers and centre: the class of $x$ is $K$, with 4 elements, so $C_{A_4}(x)$ has order $12 / 4 = 3$, and it contains $\langle x \rangle = P_4$, so it equals $P_4$; the class of $a$ has 3 elements, so $C_{A_4}(a)$ has order 4 and contains the abelian $V$; and the centre and the class equation follow. [[grp.actions.class-equation]] is added to its *Uses*, and the reason given for it in `assumes` now names both proofs. The script asserts the two orders from the class sizes and $C_{A_4}(x) = P_4$.
2. **x.grp.zoo.alternating-group-a4.14**, `nit`. The solution used $K$ for a generic subgroup ("the actions on the cosets of $H$ and of $K$ … $H$ and $K$ are conjugate"), against the fixed name of a class of 3-cycles. *Fixed:* $H$ and $H'$.
3. **grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign**, `nit`. The proof ended at "$\rho$ maps $T$ onto $A_4$" without drawing the theorem's last clause, that $T$ consists of the twelve rotations of Case 2. *Fixed:* the proof now says that $\rho$, being injective, is an isomorphism from $T$ onto $A_4$, so $|T| = 12$, and that the twelve rotations of Case 2 lie in $T$ and make twelve different permutations, so they are all of $T$. It also says that $T$ is a subgroup of $\widehat T$, the kernel of the determinant. The script already asserts that the maps of determinant 1 among the 24 are exactly the twelve rotations, making the twelve even permutations.
4. **grp.zoo.false-a4-two-relations-suffice**, `nit`. The statement used $x, y$ for generic elements, though $x$ is the fixed name of $(1\,2\,3)$; and "their product is a translation, not an element of order 2, so they do not commute" gave no reason. *Fixed:* the statement now uses $g, h$; the last paragraph says that two commuting elements that square to the identity have a product of order 1 or 2, while a non-zero translation has infinite order. The script now asserts that $Y$ and $X Y X^{-1}$ are involutions, that the square of their product is not the identity, and that they do not commute.
5. **Front matter `assumes`**, `nit`. The example on groups of order 12 rests on there being five groups of order 12 ([[grp.classification.order-12]]), and its claims that $A_4$ is the only one with a property need the list to be complete, but that id was not in `assumes`. *Fixed:* it is added, with a reason saying that only that example uses it and that Exercise 15 proves the claim about subgroups of order 3 without it, as lesson 08 of this cluster does for the same id; the example now says the list is assumed.
6. **Check record, round 1**, `nit` (optional). The list "Exercises 1 to 7 and 9 to 14 … and Exercises 5, 8, 10, 15 and 16" named Exercises 5 and 10 twice. *Fixed:* "Exercises 8, 15 and 16".

Units changed in this round: grp.zoo.a4-elements-and-classes.proof-conjugate-by-the-four-group; grp.zoo.a4-tetrahedron.proof-determinant-is-the-sign; grp.zoo.false-a4-two-relations-suffice; grp.zoo.eg-order-statistics-of-order-12 (the words "assumed here"); x.grp.zoo.alternating-group-a4.14; the front matter and this record. Their `check` attributes are unchanged: each was attacked in round 2, and the new concrete claims are asserted by the script, whose **Script** paragraph above is updated.
