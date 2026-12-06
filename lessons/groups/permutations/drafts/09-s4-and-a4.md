---
id: lesson.grp.permutations.s4-and-a4
title: "S_4 and A_4: normal subgroups and the missing subgroup of order 6"
cluster: grp.permutations
state: draft
assumes:
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The classes of S_4 are its five cycle types; the pair, both proofs of the list of normal subgroups of S_4, the first proof that V is normal, the false statements in S_4 and S_5 and Exercises 1, 3, 8 and 12 use it.
  - id: grp.permutations.conjugation-relabels
    reason: Every conjugate in the lesson is computed by applying the conjugator to the entries of each cycle; in particular the pair, Proof C that A_4 has no subgroup of order 6, the false statements about Klein four-groups and Exercises 2, 5, 9 and 12.
  - id: grp.permutations.eg-conjugacy-classes-of-s4
    reason: The class sizes 1, 6, 3, 8, 6 of S_4 are the input to Proof A of the list of normal subgroups and to Exercise 8.
  - id: grp.permutations.eg-class-splitting-a4
    reason: The classes of A_4 (sizes 1, 3, 4, 4, the two classes of 3-cycles being inverse to each other) are used in both proofs of the list of normal subgroups of A_4, in Proofs B and C that A_4 has no subgroup of order 6, and in Exercises 2 and 5.
  - id: grp.permutations.alternating-group
    reason: A_4 is the kernel of the sign on S_4, a normal subgroup of index 2 whose elements are the even permutations; used throughout.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: Proof B of the list of normal subgroups uses that the eight 3-cycles generate A_4.
  - id: grp.permutations.generators-of-sn
    reason: Proof B of the list of normal subgroups uses that the transpositions generate S_4; Exercise 2 uses that (1 2) and (1 2 3 4) generate S_4.
  - id: grp.permutations.unique-subgroup-of-index-two
    reason: Part (c) of Exercise 10 uses that A_4 is the only subgroup of index 2 in S_4.
  - id: grp.permutations.order-from-cycle-type
    reason: The orders of the elements of A_4 (1, 2 and 3) are used in the proof of the list of subgroups of A_4, in Proof D, and in Exercises 9 and 15.
  - id: grp.cosets.normal-subgroup
    reason: The definition of a normal subgroup, in the form "g h g^-1 lies in H for all g and h", is unwound in the proof that a subgroup is normal exactly when it is a union of classes.
  - id: grp.cosets.normal-union-of-classes
    reason: The forward half of the first theorem of the lesson is this theorem of the cosets cluster.
  - id: grp.cosets.conjugate
    reason: Conjugacy is an equivalence relation, so the classes partition the group; the proof of the first theorem uses this.
  - id: grp.cosets.lagrange
    reason: The order of a subgroup divides the order of the group; the proof of the first theorem, Proof A of the list of normal subgroups, the proof of the list of subgroups of A_4 and many solutions bound orders this way.
  - id: grp.cosets.index-two-normal
    reason: Proofs A, B and C that A_4 has no subgroup of order 6 start from the fact that a subgroup of index 2 is normal; so do Exercise 9 and the proof that every subgroup of order 6 of S_4 is a point stabiliser in the list of subgroups of S_4.
  - id: grp.cosets.index-two-contains-squares
    reason: Proof A that A_4 has no subgroup of order 6 uses that a subgroup of index 2 contains every square.
  - id: grp.cosets.quotient-group
    reason: Proof A that A_4 has no subgroup of order 6 squares cosets in the quotient of order 2; the theorem on S_4/V is about quotient groups.
  - id: grp.cosets.product-formula
    reason: Proof C that A_4 has no subgroup of order 6, Proof B on S_4/V, and Exercises 10 and 13 use |HK| = |H||K| / |H cap K|.
  - id: grp.cosets.product-is-subgroup
    reason: Proof C and Proof B on S_4/V use that HN is a subgroup when N is normal.
  - id: grp.cosets.prime-order-cyclic
    reason: A_4/V has order 3, so it is cyclic; subgroups of orders 2 and 3 are cyclic in the list of subgroups of A_4.
  - id: grp.cosets.centre
    reason: Exercise 5(d) uses that an element is central exactly when its class has one element; Proof C uses the same fact for an element of a normal subgroup of order 2.
  - id: grp.cosets.normaliser
    reason: Exercise 12 finds the normaliser of each subgroup of S_4 and counts conjugates as its index.
  - id: grp.cosets.core
    reason: Exercise 13 identifies V as the core of a subgroup of order 8, the intersection of its conjugates.
  - id: grp.actions.action
    reason: The pair and the proofs through the three pairings let S_4 act on a set of three objects, which gives a homomorphism to the symmetric group of that set.
  - id: grp.actions.orbit-stabiliser
    reason: Exercise 7 finds the order of the stabiliser of a pairing, and Exercise 12 counts the conjugates of a subgroup as the index of its normaliser.
  - id: grp.actions.cauchy
    reason: Line E of Exercise 9, the false statement about groups of even order and Exercise 16 take elements of prime order from Cauchy's theorem.
  - id: grp.pgroups.subgroups-of-every-order
    reason: The false statement about groups of even order and Exercise 16 use that a group of prime power order has a subgroup of each order dividing its order.
  - id: grp.permutations.sym-depends-only-on-cardinality
    reason: Proof A of the theorem on S_4/V uses that the symmetric group of a three-element set is a copy of S_3.
  - id: grp.homs.homomorphism
    reason: The action on the pairings and conjugation on V are homomorphisms; Exercise 11 counts homomorphisms.
  - id: grp.homs.kernel-normal
    reason: Proof B that V is normal shows that V is a kernel.
  - id: grp.homs.first-isomorphism
    reason: Proof A of the theorem on S_4/V and the solutions of Exercises 11 and 14 identify a quotient with the image of a homomorphism.
  - id: grp.homs.correspondence
    reason: Exercises 6 and 13 match the subgroups of S_4 containing V with the subgroups of S_4/V.
  - id: grp.homs.simple-group
    reason: The statement that A_4 is not simple uses the definition of a simple group.
  - id: grp.homs.automorphism-group
    reason: Exercise 14 identifies S_4/V with the automorphism group of V; Exercise 11 counts the automorphisms of S_3.
  - id: grp.classification.order-up-to-7
    reason: Proof D uses that a group of order 6 is cyclic or isomorphic to S_3.
  - id: grp.classification.order-12
    reason: Exercises 15 and 16 run through the five groups of order 12.
  - id: grp.permutations.order-twice-odd
    reason: Part (d) of Exercise 16 uses that a group of order 2m with m odd has a subgroup of index 2.
  - id: grp.zoo.d4
    reason: Exercise 4 uses the relations of the dihedral group of order 8.
  - id: grp.zoo.dic3
    reason: Exercise 15 uses the dicyclic group of order 12.
techniques: [tech.build-normal-subgroups-from-classes, tech.catch-one-generator-and-conjugate, tech.build-a-set-to-act-on, tech.show-normal-as-a-kernel, tech.identify-a-quotient-by-a-surjection, tech.recognise-a-product-from-inside, tech.distinguish-by-an-invariant, tech.conjugate-by-relabelling, tech.check-on-generators, tech.combine-all-conjugates, tech.count-by-successive-choices, tech.compare-sizes-to-force-equality, tech.lift-from-a-quotient, tech.list-the-possible-kernels, tech.act-by-conjugation-on-subgroups, tech.act-on-normal-subgroup-by-automorphisms, tech.count-elements-by-order, tech.search-the-small-groups-first, tech.ask-for-the-converse]
connections:
  - from: grp.permutations.normal-iff-union-of-classes
    rel: uses
    to: grp.cosets.normal-union-of-classes
    reason: The forward half and the count are that theorem; the lesson adds the converse for subgroups, which the lists of normal subgroups use to confirm each candidate.
  - from: grp.cosets.false-converse-of-lagrange
    rel: uses
    to: grp.permutations.a4-no-subgroup-of-order-6
    reason: A_4 has order 12 and no subgroup of order 6, so it witnesses that a divisor of the order need not be the order of a subgroup.
  - from: grp.permutations.a4-no-subgroup-of-order-6
    rel: contrasts-with
    to: grp.actions.cauchy
    reason: Every prime divisor of the order of a finite group is the order of an element, and so of a subgroup; the composite divisor 6 of 12 is not the order of any subgroup of A_4.
  - from: grp.permutations.normal-subgroups-of-s4
    rel: contrasts-with
    to: grp.permutations.normal-subgroups-of-sn
    reason: For n at least 5 the normal subgroups of S_n are 1, A_n and S_n; S_4 has the extra normal subgroup V, because its three products of two disjoint transpositions with e are closed under products.
  - from: grp.permutations.a4-not-simple
    rel: contrasts-with
    to: grp.permutations.a5-simple
    reason: The class sizes 1, 3, 4, 4 of A_4 contain the sum 1 + 3 = 4, which divides 12; the class sizes of A_5 contain no such sum other than 1 and 60.
  - from: grp.permutations.s4-modulo-v4
    rel: equivalent-to
    to: grp.zoo.s4-quotient-by-v4
    reason: The same statement, S_4/V isomorphic to S_3 with the point stabiliser as a complement, is in the data sheet of S_4; both proofs here have counterparts there.
  - from: grp.permutations.a4-no-subgroup-of-order-6.proof-index-two-contains-every-square
    rel: uses
    to: grp.cosets.index-two-contains-squares
    reason: The proof puts every 3-cycle, a square in A_4, into a subgroup of index 2.
  - from: grp.permutations.false-normal-in-normal-in-a4
    rel: illuminates
    to: grp.cosets.false-normality-transitive
    reason: The chain of a subgroup of order 2 in V in A_4 is a witness that normality is not transitive, and it shows why, since conjugation by A_4 permutes the three subgroups of order 2 of V.
checks:
  scripts: [checks/s4_a4.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "one round so far: round 1 read the whole lesson"}
---

# $S_4$ and $A_4$: normal subgroups and the missing subgroup of order $6$

Throughout, permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. Write

$$d_1 = (1\,2)(3\,4), \qquad d_2 = (1\,3)(2\,4), \qquad d_3 = (1\,4)(2\,3), \qquad V = \lbrace e, d_1, d_2, d_3 \rbrace .$$

A *pairing* is a way of splitting the set with elements $1, 2, 3, 4$ into two sets of two elements. There are three pairings; write $ab \mid cd$ for the pairing into the sets with elements $a, b$ and $c, d$, and name them

$$\pi_1 = 12 \mid 34, \qquad \pi_2 = 13 \mid 24, \qquad \pi_3 = 14 \mid 23 .$$

The order of the two sets, and the order inside each, does not matter: $21 \mid 43$ and $34 \mid 12$ are $\pi_1$. The pairing $\pi_i$ and the permutation $d_i$ are built from the same two sets.

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-pairings-and-double-transpositions check=attacked,script -->
**Three pairings, and three products of two transpositions.**

*Case 1: $S_4$ moving the pairings.* A permutation $\sigma$ carries the pairing $ab \mid cd$ to the pairing $\sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$. For instance $(1\,2\,3)$ carries $\pi_1 = 12 \mid 34$ to $23 \mid 14$, which is $\pi_3$. Working each entry out the same way:

| $\sigma$ | image of $\pi_1$ | image of $\pi_2$ | image of $\pi_3$ |
|---|---|---|---|
| $(1\,2)$ | $\pi_1$ | $\pi_3$ | $\pi_2$ |
| $(1\,2\,3)$ | $\pi_3$ | $\pi_1$ | $\pi_2$ |
| $(1\,2\,3\,4)$ | $\pi_3$ | $\pi_2$ | $\pi_1$ |
| $d_1 = (1\,2)(3\,4)$ | $\pi_1$ | $\pi_2$ | $\pi_3$ |
| $d_2 = (1\,3)(2\,4)$ | $\pi_1$ | $\pi_2$ | $\pi_3$ |
| $d_3 = (1\,4)(2\,3)$ | $\pi_1$ | $\pi_2$ | $\pi_3$ |

For instance $d_1$ carries $\pi_2 = 13 \mid 24$ to $24 \mid 13$, which is $\pi_2$ again.

*Case 2: $S_4$ conjugating $d_1, d_2, d_3$.* Conjugating by $\sigma$ applies $\sigma$ to the entries of each cycle ([[grp.permutations.conjugation-relabels]]), so $\sigma (a\,b)(c\,d) \sigma^{-1} = (\sigma(a)\,\sigma(b))(\sigma(c)\,\sigma(d))$. For instance $(1\,2\,3)\, d_1\, (1\,2\,3)^{-1} = (2\,3)(1\,4) = d_3$. Working each one out:

| $\sigma$ | $\sigma d_1 \sigma^{-1}$ | $\sigma d_2 \sigma^{-1}$ | $\sigma d_3 \sigma^{-1}$ |
|---|---|---|---|
| $(1\,2)$ | $d_1$ | $d_3$ | $d_2$ |
| $(1\,2\,3)$ | $d_3$ | $d_1$ | $d_2$ |
| $(1\,2\,3\,4)$ | $d_3$ | $d_2$ | $d_1$ |
| $d_1$ | $d_1$ | $d_2$ | $d_3$ |
| $d_2$ | $d_1$ | $d_2$ | $d_3$ |
| $d_3$ | $d_1$ | $d_2$ | $d_3$ |

The last three rows hold because $V$ is abelian: $d_1 d_2 = d_3 = d_2 d_1$, and likewise for the other pairs (see [[grp.permutations.klein-four-in-s4]]).

**Prompt.** In each case, which of the $24$ elements of $S_4$ move nothing at all? Compare the two tables row by row: what do you notice, and why? What does the answer suggest about the set of elements that move nothing?

<details>
<summary>What the two cases share</summary>

The two tables are the same table with $\pi_i$ written as $d_i$. That is no accident: $\sigma$ carries $ab \mid cd$ to $\sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$, and carries $(a\,b)(c\,d)$ by conjugation to $(\sigma(a)\,\sigma(b))(\sigma(c)\,\sigma(d))$. The two actions are one action, on three objects that can be drawn either as pairings or as permutations.

The elements that move nothing are, in both cases, exactly $e, d_1, d_2, d_3$: the set $V$. The tables show that these four move nothing and that $(1\,2)$, $(1\,2\,3)$, $(1\,2\,3\,4)$ move something. For the rest: suppose $\sigma$ fixes all three pairings, and let $v$ be the element of $V$ with $v(1) = \sigma(1)$ (the elements $e, d_1, d_2, d_3$ send $1$ to $1, 2, 3, 4$). Then $\tau = v^{-1}\sigma$ also fixes all three pairings, and $\tau(1) = 1$. Fixing $\pi_1$ means $\tau$ sends the set with elements $1, 2$ to the one of the two sets of $\pi_1$ that contains $\tau(1) = 1$, so $\tau(2) = 2$; fixing $\pi_2$ gives $\tau(3) = 3$ in the same way; so $\tau = e$ and $\sigma = v \in V$.

An action of $S_4$ on three objects is a homomorphism from $S_4$ to the symmetric group of those objects, a copy of $S_3$, and the elements that move nothing form its kernel. So $V$ is a kernel, and therefore a normal subgroup; the image has $24/4 = 6$ elements, all of the copy of $S_3$; and $S_4/V$ is isomorphic to $S_3$. That is the content of this lesson, found by looking at three objects.

</details>

## Statements

<!-- unit: kind=theorem id=grp.permutations.normal-iff-union-of-classes check=attacked -->
**Theorem (normal means a union of classes).** Let $G$ be a group and $H \le G$. Then $H \trianglelefteq G$ if and only if $H$ is a union of conjugacy classes of $G$. If $G$ is finite and $H \trianglelefteq G$, then $|H|$ is the sum of the sizes of the classes contained in $H$; one of them is $\lbrace e \rbrace$, of size $1$; and the sum divides $|G|$.

The forward half and the count are [[grp.cosets.normal-union-of-classes]]. The converse needs $H$ to be a subgroup: a union of classes containing $e$, of a size that divides $|G|$, need not be a subgroup ([[grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup]]). In practice the theorem lists candidates, and each candidate must still be tested.

<!-- unit: kind=theorem id=grp.permutations.klein-four-in-s4 check=attacked,script -->
**Theorem (the normal four-group of $S_4$).** $V = \lbrace e, d_1, d_2, d_3 \rbrace$ is a subgroup of $S_4$. It is abelian, each of its elements other than $e$ has order $2$, and the product of any two different elements of $V$ other than $e$ is the third. It is normal in $S_4$ and contained in $A_4$. Each element of $V$ other than $e$ moves every point, and for any two points $i, j$ exactly one element of $V$ sends $i$ to $j$.

<!-- unit: kind=theorem id=grp.permutations.normal-subgroups-of-s4 check=attacked,script -->
**Theorem (the normal subgroups of $S_4$ and of $A_4$).**

1. The normal subgroups of $S_4$ are exactly $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$.
2. The normal subgroups of $A_4$ are exactly $\lbrace e \rbrace$, $V$ and $A_4$.

Each list is a chain: each subgroup in it lies in the next.

<!-- unit: kind=theorem id=grp.permutations.a4-not-simple check=attacked,script -->
**Corollary ($A_4$ is not simple).** A group is *simple* if it is not trivial and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]). $A_4$ is not simple: $V$ is a normal subgroup of $A_4$ other than $\lbrace e \rbrace$ and $A_4$.

Among the alternating groups $A_n$ with $n \ge 3$, $A_4$ is the only one that is not simple. $A_3$ has prime order $3$, so its only subgroups are $\lbrace e \rbrace$ and $A_3$. That $A_n$ is simple for $n \ge 5$ is proved in the next two lessons of the route, as [[grp.permutations.a5-simple]] and [[grp.permutations.an-simple]]; nothing in this lesson depends on it.

<!-- unit: kind=theorem id=grp.permutations.s4-modulo-v4 check=attacked,script -->
**Theorem ($S_4$ modulo $V$).** Let $S = \lbrace \sigma \in S_4 : \sigma(4) = 4 \rbrace$, a copy of $S_3$ inside $S_4$, and let $\Pi$ be the set of the three pairings.

1. $S \cap V = \lbrace e \rbrace$ and $S_4 = VS$: every element of $S_4$ can be written as $v s$ with $v \in V$ and $s \in S$, in exactly one way.
2. The rule $\sigma \cdot (ab \mid cd) = \sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$ defines a homomorphism $\varphi$ from $S_4$ onto the symmetric group of $\Pi$, with kernel $V$. Hence $S_4 / V \cong S_3$. The map $S \to S_4/V$, $s \mapsto sV$, is also an isomorphism.
3. $A_4 / V$ is cyclic of order $3$, generated by $(1\,2\,3)V$.

Proof A below proves parts 2 and 3 through $\varphi$. Proof B proves part 1, the isomorphisms $S_4/V \cong S_3$ and $S \to S_4/V$ of part 2, and part 3, without using $\varphi$; it does not show that $\varphi$ is onto or that its kernel is $V$.

<!-- unit: kind=theorem id=grp.permutations.a4-no-subgroup-of-order-6 check=attacked,script -->
**Theorem ($A_4$ has no subgroup of order $6$).** $A_4$ has order $12$, and no subgroup of $A_4$ has order $6$. Equivalently, $A_4$ has no subgroup of index $2$. So the converse of Lagrange's theorem is false: a divisor of the order of a finite group need not be the order of a subgroup.

<!-- unit: kind=theorem id=grp.permutations.subgroups-of-a4 check=attacked,script -->
**Theorem (the ten subgroups of $A_4$).** $A_4$ has exactly ten subgroups:

- the trivial subgroup;
- three of order $2$: $\langle d_1 \rangle$, $\langle d_2 \rangle$, $\langle d_3 \rangle$;
- four of order $3$: $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$, $\langle (2\,3\,4) \rangle$; the one generated by a $3$-cycle fixing the point $k$ is the set of even permutations fixing $k$;
- $V$, the only subgroup of order $4$;
- $A_4$.

Of these, exactly $\lbrace e \rbrace$, $V$ and $A_4$ are normal in $A_4$.

## Proofs

<!-- unit: kind=proof id=grp.permutations.normal-iff-union-of-classes.proof-unwind-the-definition of=grp.permutations.normal-iff-union-of-classes check=attacked -->
**Proof that a subgroup is normal exactly when it is a union of classes.**

*Idea.* "$g h g^{-1} \in H$ for every $g$ and every $h \in H$" says exactly that $H$ contains the class of each of its elements.

By condition 2 of [[grp.cosets.normal-subgroup]], $H \trianglelefteq G$ means that $g h g^{-1} \in H$ for all $g \in G$ and $h \in H$. The class of $h$ is the set of all $g h g^{-1}$ with $g \in G$.

Suppose $H \trianglelefteq G$. Then for each $h \in H$ the whole class of $h$ lies in $H$. Every element of $H$ lies in its own class, so $H$ is the union of the classes of its elements.

Conversely, suppose $H$ is a union of classes, and let $h \in H$ and $g \in G$. The element $h$ lies in one of the classes $C$ whose union is $H$. Conjugacy is an equivalence relation, so its classes partition $G$ ([[grp.cosets.conjugate]]), and the class of $h$ is $C$. The element $g h g^{-1}$ lies in the class of $h$, which is $C$, which lies in $H$. So $H \trianglelefteq G$.

For the count, let $G$ be finite and $H \trianglelefteq G$. The classes contained in $H$ are disjoint and their union is $H$, so their sizes add up to $|H|$. The class of $e$ is $\lbrace e \rbrace$, because $g e g^{-1} = e$ for every $g$, and $e \in H$. Finally $|H|$ divides $|G|$ by Lagrange's theorem ([[grp.cosets.lagrange]]). $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.conjugate]], [[grp.cosets.lagrange]]; the forward half is [[grp.cosets.normal-union-of-classes]].
*Packaging.* Direct, in both directions.

<!-- unit: kind=proof id=grp.permutations.klein-four-in-s4.proof-a-whole-class-closed-under-products of=grp.permutations.klein-four-in-s4 check=attacked,script -->
**Proof A that $V$ is a normal subgroup: a whole class, closed under products.**

*Idea.* $d_1, d_2, d_3$ are all the permutations of cycle type $2, 2$, so they form one class; with $e$ they are closed under products; a subgroup that is a union of classes is normal.

*Products.* Multiplying right to left, $d_1 d_2 = (1\,2)(3\,4)(1\,3)(2\,4)$ sends $1 \mapsto 3 \mapsto 4$, $4 \mapsto 2 \mapsto 1$, $2 \mapsto 4 \mapsto 3$ and $3 \mapsto 1 \mapsto 2$, so $d_1 d_2 = (1\,4)(2\,3) = d_3$. Each $d_i$ is a product of two disjoint transpositions, so $d_i^2 = e$ and $d_i^{-1} = d_i$. Then $d_2 d_1 = d_2^{-1} d_1^{-1} = (d_1 d_2)^{-1} = d_3^{-1} = d_3$. Multiplying $d_1 d_2 = d_3$ on the left by $d_1$ gives $d_2 = d_1 d_3$, and inverting gives $d_2 = d_3 d_1$; multiplying $d_2 d_1 = d_3$ on the left by $d_2$ gives $d_1 = d_2 d_3$, and inverting gives $d_1 = d_3 d_2$. So the product of two different elements of $\lbrace d_1, d_2, d_3 \rbrace$ is the third, in either order, and the square of each is $e$. Hence $V$ is closed under products, contains $e$ and contains the inverse of each of its elements: it is a subgroup, and it is abelian, with every element other than $e$ of order $2$.

*Normal.* The elements of $S_4$ of cycle type $2, 2$ are exactly $d_1, d_2, d_3$: such an element is determined by the partner of $1$, which is $2$, $3$ or $4$. By [[grp.permutations.conjugacy-is-cycle-type]] they form one conjugacy class of $S_4$. So $V$ is the union of the classes $\lbrace e \rbrace$ and $\lbrace d_1, d_2, d_3 \rbrace$, and by [[grp.permutations.normal-iff-union-of-classes]] the subgroup $V$ is normal.

*In $A_4$.* Each $d_i$ is a product of two transpositions, so it is even ([[grp.permutations.alternating-group]]).

*Points.* Each $d_i$ consists of two $2$-cycles covering all four points, so it moves every point. The elements $e, d_1, d_2, d_3$ send $1$ to $1, 2, 3, 4$ respectively. For any $i$, two different elements $v, w$ of $V$ cannot send $i$ to the same point: if $v(i) = w(i)$ then $w^{-1} v$ fixes $i$, so $w^{-1} v = e$ and $v = w$. So the four elements of $V$ send $i$ to four different points, and exactly one of them sends $i$ to a given $j$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.normal-iff-union-of-classes]], [[grp.permutations.alternating-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.klein-four-in-s4.proof-kernel-of-a-map-to-s3 of=grp.permutations.klein-four-in-s4 check=attacked,script -->
**Proof B that $V$ is a normal subgroup: the kernel of the action on the pairings.**

*Idea.* $V$ is the set of permutations that leave each of the three pairings where it is. That set is the kernel of a homomorphism, so it is a normal subgroup, with no need to multiply.

A permutation $\sigma$ carries a pairing to a pairing: the images of two disjoint sets of two elements are two disjoint sets of two elements. The rule $\sigma \cdot (ab \mid cd) = \sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$ satisfies $e \cdot \pi = \pi$ and $(\sigma\tau) \cdot \pi = \sigma \cdot (\tau \cdot \pi)$, since both sides apply $\tau$ and then $\sigma$ to each of the four entries. So it is an action of $S_4$ on the set $\Pi$ of the three pairings ([[grp.actions.action]]), and $\sigma \mapsto (\pi \mapsto \sigma \cdot \pi)$ is a homomorphism $\varphi$ from $S_4$ to the symmetric group of $\Pi$. Its kernel $K$, the set of $\sigma$ fixing all three pairings, is a normal subgroup of $S_4$ ([[grp.homs.kernel-normal]]).

*$V \subseteq K$.* $d_1$ swaps $1$ with $2$ and $3$ with $4$, so it carries the set with elements $1, 2$ to itself and the set with elements $3, 4$ to itself, and fixes $\pi_1$; it carries the set with elements $1, 3$ to the one with elements $2, 4$ and back, so it fixes $\pi_2$; in the same way it fixes $\pi_3$. The same check works for $d_2$ and $d_3$, as the last three rows of the table in the pair record.

*$K \subseteq V$.* Let $\sigma \in K$. The elements $e, d_1, d_2, d_3$ send $1$ to $1, 2, 3, 4$, so one of them, $v$, has $v(1) = \sigma(1)$. Then $\tau = v^{-1}\sigma$ lies in $K$, since $K$ is a subgroup containing $V$, and $\tau(1) = 1$. Since $\tau$ fixes $\pi_1$, it carries the set with elements $1, 2$ to one of the two sets of $\pi_1$, and that set contains $\tau(1) = 1$; so it is the set with elements $1, 2$ itself, and $\tau(2) = 2$. The same argument with $\pi_2$ gives $\tau(3) = 3$, and then $\tau(4) = 4$. So $\tau = e$ and $\sigma = v \in V$.

So $V = K$ is a normal subgroup of $S_4$. Each $d_i$ is even, so $V \subseteq A_4$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.homs.homomorphism]], [[grp.homs.kernel-normal]], [[grp.permutations.alternating-group]].
*Packaging.* Direct: two inclusions.

This proof gives the subgroup and its normality at once, but not the multiplication of $V$ or the statement about points; Proof A gives those.

<!-- unit: kind=proof id=grp.permutations.normal-subgroups-of-s4.proof-add-up-class-sizes of=grp.permutations.normal-subgroups-of-s4 check=attacked,script -->
**Proof A of the lists of normal subgroups: add up class sizes.**

*Idea.* A normal subgroup is a union of classes containing $\lbrace e \rbrace$, of an order dividing the order of the group. Few sums of class sizes pass that test.

*$S_4$.* The classes of $S_4$ have sizes $1$ (the identity), $6$ (the transpositions), $3$ (the products of two disjoint transpositions), $8$ (the $3$-cycles) and $6$ (the $4$-cycles) ([[grp.permutations.eg-conjugacy-classes-of-s4]]). By [[grp.permutations.normal-iff-union-of-classes]] the order of a normal subgroup $N$ is $1$ plus the sum of some of $3, 6, 6, 8$ (each used at most once), and divides $24$. The sums of some of $3, 6, 6, 8$ are

$$0, 3, 6, 8, 9, 11, 12, 14, 15, 17, 20, 23,$$

so $|N|$ is one of $1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24$. Of these only $1, 4, 12, 24$ divide $24$. The sum $3$ arises only as $3$ itself, and $11$ only as $3 + 8$. So $N$ is $\lbrace e \rbrace$; or $\lbrace e \rbrace$ with the three products of two disjoint transpositions, which is $V$; or $\lbrace e \rbrace$ with those three and the eight $3$-cycles, which is $A_4$, since these are the twelve even permutations; or $S_4$. Each of these four is a subgroup and a union of classes, so each is normal ([[grp.permutations.normal-iff-union-of-classes]]).

*$A_4$.* The classes of $A_4$ have sizes $1, 3, 4, 4$: the identity, the three products of two disjoint transpositions, and the eight $3$-cycles split into two classes of four ([[grp.permutations.eg-class-splitting-a4]]). The sums of $1$ with some of $3, 4, 4$ are $1, 4, 5, 8, 9, 12$, and of these only $1, 4, 12$ divide $12$. The sum $4$ arises only as $1 + 3$, which gives $V$, and $12$ only as the sum of all four, which gives $A_4$. All three candidates are subgroups and unions of classes of $A_4$, so all three are normal in $A_4$. $\blacksquare$

*Uses.* [[grp.permutations.eg-conjugacy-classes-of-s4]], [[grp.permutations.eg-class-splitting-a4]], [[grp.permutations.normal-iff-union-of-classes]], [[grp.permutations.klein-four-in-s4]].
*Packaging.* Direct: an exhaustive list of candidates, each tested.

The same computation for $S_4$ is [[grp.cosets.eg-normal-subgroups-of-s4]].

<!-- unit: kind=proof id=grp.permutations.normal-subgroups-of-s4.proof-what-a-normal-subgroup-is-forced-to-contain of=grp.permutations.normal-subgroups-of-s4 check=attacked,script -->
**Proof B of the lists of normal subgroups: what one element forces.**

*Idea.* A normal subgroup that contains one element contains its whole class, and the classes of $S_4$ generate large subgroups. Sort by the most "expensive" element present.

*$S_4$.* Let $N \trianglelefteq S_4$.

- If $N$ contains a transposition, it contains the whole class of transpositions ([[grp.permutations.conjugacy-is-cycle-type]]). The transpositions generate $S_4$ ([[grp.permutations.generators-of-sn]]), so $N = S_4$.
- If $N$ contains a $4$-cycle, it contains every $4$-cycle, since they form one class; in particular $(1\,2\,3\,4)$ and $(1\,2\,4\,3)$ lie in $N$. Multiplying right to left, $(1\,2\,3\,4)(1\,2\,4\,3)$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 1 \mapsto 2$, $2 \mapsto 4 \mapsto 1$ and $4 \mapsto 3 \mapsto 4$, so it is the $3$-cycle $(1\,3\,2)$, and it lies in $N$. Then $N$ contains all eight $3$-cycles, which generate $A_4$ ([[grp.permutations.an-generated-by-3-cycles]]), so $A_4 \le N$. Also $N$ contains the odd permutation $\sigma = (1\,2\,3\,4)$, and so the whole coset $\sigma A_4$. $A_4$ has index $2$ in $S_4$ ([[grp.permutations.alternating-group]]), so its two cosets $A_4$ and $\sigma A_4$ make up $S_4$, and $N = S_4$.
- If $N$ contains no transposition and no $4$-cycle, then $N \subseteq A_4$. If $N$ contains a $3$-cycle, it contains all of them, so $A_4 \le N \le A_4$ and $N = A_4$.
- Otherwise every element of $N$ is $e$ or one of $d_1, d_2, d_3$, so $N \subseteq V$. These three form one class, so $N$ contains all three or none: $N = V$ or $N = \lbrace e \rbrace$.

Conversely $\lbrace e \rbrace$ and $S_4$ are normal; $A_4$ is normal as the kernel of the sign ([[grp.permutations.alternating-group]]); $V$ is normal by [[grp.permutations.klein-four-in-s4]].

*$A_4$.* Let $N \trianglelefteq A_4$. If $N$ contains a $3$-cycle $c$, it contains the class of $c$ in $A_4$, which consists of four $3$-cycles, and it contains their inverses, which form the other class of $3$-cycles in $A_4$ ([[grp.permutations.eg-class-splitting-a4]]). So $N$ contains all eight $3$-cycles and $N = A_4$. Otherwise $N \subseteq V$, and since $d_1, d_2, d_3$ form one class of $A_4$, $N$ is $V$ or $\lbrace e \rbrace$. Each of the three is normal in $A_4$: $V$ is normal in $S_4$, so a fortiori in $A_4$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.generators-of-sn]], [[grp.permutations.an-generated-by-3-cycles]], [[grp.permutations.eg-class-splitting-a4]], [[grp.permutations.alternating-group]], [[grp.permutations.klein-four-in-s4]].
*Packaging.* Cases on the element types present.

**Comparing the two proofs.** Proof A uses nothing but the class sizes and arithmetic, and then has to test each candidate set for being a subgroup; it is quick when the sizes are known and fails silently when they are not. Proof B uses the generators of $S_4$ and $A_4$, one product of two $4$-cycles and the two cosets of $A_4$, and adds up no class sizes; it shows more, namely which subgroup an element forces: the smallest normal subgroup containing $x$ is $V$, $A_4$ or $S_4$ according as $x$ is a product of two disjoint transpositions, a $3$-cycle, or odd. Proof B is the one that generalises to $A_n$ for $n \ge 5$, where a normal subgroup is forced to contain a $3$-cycle (in the next lesson, [[grp.permutations.a5-simple]]); Proof A generalises to any group whose class sizes are known.

<!-- unit: kind=proof id=grp.permutations.a4-not-simple.proof-v-is-a-proper-normal-subgroup of=grp.permutations.a4-not-simple check=attacked,script -->
**Proof that $A_4$ is not simple.**

*Idea.* $V$ is normal in $S_4$, so in $A_4$, and its order $4$ is neither $1$ nor $12$.

$A_4$ is not trivial. By [[grp.permutations.klein-four-in-s4]], $V \le A_4$ and $\sigma V \sigma^{-1} = V$ for every $\sigma \in S_4$, in particular for every $\sigma \in A_4$; so $V \trianglelefteq A_4$. It has $4$ elements, so $V \ne \lbrace e \rbrace$ and $V \ne A_4$. $\blacksquare$

*Uses.* [[grp.permutations.klein-four-in-s4]], [[grp.homs.simple-group]].
*Packaging.* Direct: a witness.

<!-- unit: kind=proof id=grp.permutations.s4-modulo-v4.proof-permute-the-three-pairings of=grp.permutations.s4-modulo-v4 check=attacked,script -->
**Proof A of parts 2 and 3: permute the three pairings.**

*Idea.* The action on the three pairings is a homomorphism to a copy of $S_3$ whose kernel is $V$. It is onto because its image contains an element of order $2$ and one of order $3$. The first isomorphism theorem does the rest.

Let $\varphi : S_4 \to \operatorname{Sym}(\Pi)$ be the homomorphism of Proof B of [[grp.permutations.klein-four-in-s4]]; it was shown there that $\ker \varphi = V$. The symmetric group of the three-element set $\Pi$ has order $6$ and is a copy of $S_3$ ([[grp.permutations.sym-depends-only-on-cardinality]]). By the table in the pair, $\varphi((1\,2))$ swaps $\pi_2$ and $\pi_3$ and fixes $\pi_1$, so it has order $2$, and $\varphi((1\,2\,3))$ sends $\pi_1 \mapsto \pi_3 \mapsto \pi_2 \mapsto \pi_1$, so it has order $3$. The image of $\varphi$ is a subgroup of $\operatorname{Sym}(\Pi)$ whose order is divisible by $2$ and by $3$, by Lagrange's theorem, and is at most $6$; so it is all of $\operatorname{Sym}(\Pi)$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $S_4 / V \cong \operatorname{Sym}(\Pi) \cong S_3$.

For part 2's last claim: an element of $S$ other than $e$ fixes the point $4$, and every element of $V$ other than $e$ moves every point ([[grp.permutations.klein-four-in-s4]]), so $S \cap V = \lbrace e \rbrace$. The restriction of $\varphi$ to $S$ has kernel $S \cap V = \lbrace e \rbrace$, so it is injective, and $S$ has $6$ elements, so it is onto $\operatorname{Sym}(\Pi)$. Composing with the inverse of the isomorphism $S_4/V \to \operatorname{Sym}(\Pi)$, $\sigma V \mapsto \varphi(\sigma)$, gives the map $s \mapsto sV$, which is therefore an isomorphism from $S$ to $S_4/V$.

For part 3: restrict $\varphi$ to $A_4$. Its kernel is $A_4 \cap V = V$, so by the first isomorphism theorem $A_4 / V$ is isomorphic to $\varphi(A_4)$, a group of order $12/4 = 3$. A group of prime order is cyclic and generated by any element other than $e$ ([[grp.cosets.prime-order-cyclic]]); $(1\,2\,3) \notin V$, so $(1\,2\,3)V$ generates $A_4/V$. $\blacksquare$

*Uses.* [[grp.permutations.klein-four-in-s4]], [[grp.permutations.sym-depends-only-on-cardinality]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.cosets.prime-order-cyclic]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.s4-modulo-v4.proof-s3-is-a-complement of=grp.permutations.s4-modulo-v4 check=attacked,script -->
**Proof B: the point stabiliser is a complement.**

*Idea.* $S$ and $V$ meet only in $e$ and their orders multiply to $24$, so $S_4 = VS$; then the quotient map, restricted to $S$, is injective and onto.

*Part 1.* $S \cap V = \lbrace e \rbrace$, as in Proof A: the elements of $V$ other than $e$ move every point. $V$ is normal ([[grp.permutations.klein-four-in-s4]]), so $VS$ is a subgroup ([[grp.cosets.product-is-subgroup]]), and by the product formula ([[grp.cosets.product-formula]]) it has $|V| \cdot |S| / |V \cap S| = 4 \cdot 6 / 1 = 24$ elements. So $VS = S_4$. If $v s = v' s'$ with $v, v' \in V$ and $s, s' \in S$, then $v'^{-1} v = s' s^{-1}$ lies in $V \cap S = \lbrace e \rbrace$, so $v = v'$ and $s = s'$.

*Part 2.* Let $q : S_4 \to S_4/V$ be the quotient map, $q(\sigma) = \sigma V$, a homomorphism with kernel $V$ ([[grp.cosets.quotient-group]]). Its restriction to $S$ has kernel $S \cap V = \lbrace e \rbrace$, so it is injective. $S$ and $S_4/V$ both have $6$ elements, so it is a bijection, and $S_4/V \cong S \cong S_3$.

*Part 3.* The same argument inside $A_4$: let $A = S \cap A_4 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, the even permutations fixing $4$. Then $A \cap V = \lbrace e \rbrace$, $|VA| = 4 \cdot 3 = 12$, so $VA = A_4$, and $a \mapsto aV$ is an isomorphism from $A$, which is cyclic of order $3$ and generated by $(1\,2\,3)$, onto $A_4/V$. $\blacksquare$

*Uses.* [[grp.permutations.klein-four-in-s4]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.cosets.quotient-group]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A builds a homomorphism from outside, by finding three objects for $S_4$ to permute, and gets the normality of $V$ free as a kernel; it would work with any set of three things that $S_4$ moves, and the isomorphism it gives says what each coset does: $(1\,2)V$ is the coset of permutations that fix $\pi_1$ and swap $\pi_2$ and $\pi_3$. Proof B works inside $S_4$, needs $V$ to be normal already, and gives more structure: the subgroup $S$ meets every coset of $V$ exactly once, so $S_4$ is put together from $V$ and $S$ (a semidirect product, in the language of [[grp.zoo.s4-quotient-by-v4]]). Proof A is how homomorphisms onto small symmetric groups are usually found; Proof B is how a group is recognised as built from a normal subgroup and a complement.

<!-- unit: kind=proof id=grp.permutations.a4-no-subgroup-of-order-6.proof-index-two-contains-every-square of=grp.permutations.a4-no-subgroup-of-order-6 check=attacked,script -->
**Proof A that $A_4$ has no subgroup of order $6$: every $3$-cycle is a square.**

*Idea.* A subgroup of index $2$ contains every square. In $A_4$ every $3$-cycle is a square, and there are eight $3$-cycles, which do not fit in six places.

Suppose $H \le A_4$ and $|H| = 6$. Then $[A_4 : H] = 12/6 = 2$, so $H$ is normal ([[grp.cosets.index-two-normal]]) and the quotient $A_4 / H$ has order $2$. In a group of order $2$ the square of every element is the identity, so for every $g \in A_4$ we have $(gH)^2 = g^2 H = H$, that is, $g^2 \in H$ ([[grp.cosets.index-two-contains-squares]]).

Let $a, b, c$ be distinct. Squaring the $3$-cycle $(a\,c\,b)$ moves each entry two places along it: $a \mapsto b$, $b \mapsto c$ and $c \mapsto a$. So $(a\,b\,c) = (a\,c\,b)^2$, and $(a\,c\,b)$ is a $3$-cycle, hence even, hence in $A_4$. So every $3$-cycle is the square of an element of $A_4$ and lies in $H$. There are eight $3$-cycles in $A_4$, and with $e$ they give nine elements of $H$. That contradicts $|H| = 6$. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.cosets.index-two-contains-squares]], [[grp.cosets.quotient-group]], [[grp.permutations.alternating-group]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.permutations.a4-no-subgroup-of-order-6.proof-add-up-class-sizes of=grp.permutations.a4-no-subgroup-of-order-6 check=attacked,script -->
**Proof B: no sum of class sizes is $6$.**

*Idea.* A subgroup of index $2$ is normal, hence a union of classes; the class sizes of $A_4$ do not add up to $6$.

Suppose $H \le A_4$ and $|H| = 6$. Then $H$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and by [[grp.permutations.normal-iff-union-of-classes]] $|H|$ is $1$ plus a sum of some of the class sizes $3, 4, 4$ of $A_4$ ([[grp.permutations.eg-class-splitting-a4]]). Those sums are $1, 4, 5, 8, 9, 12$, and $6$ is not among them. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.permutations.normal-iff-union-of-classes]], [[grp.permutations.eg-class-splitting-a4]].
*Packaging.* Contradiction.

This is part 2 of [[grp.permutations.normal-subgroups-of-s4]] read for the order $6$: $A_4$ has no normal subgroup of order $6$, and a subgroup of order $6$ would be normal.

<!-- unit: kind=proof id=grp.permutations.a4-no-subgroup-of-order-6.proof-intersect-with-the-klein-four-group of=grp.permutations.a4-no-subgroup-of-order-6 check=attacked,script -->
**Proof C: intersect with $V$.**

*Idea.* A subgroup $H$ of order $6$ and $V$ would both be normal in $A_4$; counting forces their intersection to have order $2$, and a normal subgroup of order $2$ is central. But no element of order $2$ of $A_4$ is central.

Suppose $H \le A_4$ and $|H| = 6$. Then $H \trianglelefteq A_4$ ([[grp.cosets.index-two-normal]]), and $V \trianglelefteq A_4$ ([[grp.permutations.klein-four-in-s4]]). Since $V$ is normal, $HV$ is a subgroup of $A_4$ ([[grp.cosets.product-is-subgroup]]), so $|HV| \le 12$, and by the product formula ([[grp.cosets.product-formula]])

$$|HV| = \frac{|H| \cdot |V|}{|H \cap V|} = \frac{24}{|H \cap V|} .$$

So $|H \cap V| \ge 2$. Also $H \cap V$ is a subgroup of both $H$ and $V$, so its order divides $6$ and $4$, hence divides $2$. So $H \cap V = \lbrace e, d \rbrace$ for one of $d = d_1, d_2, d_3$.

$H \cap V$ is normal in $A_4$: if $x$ lies in both $H$ and $V$ and $g \in A_4$, then $g x g^{-1}$ lies in both, since both are normal. For every $g \in A_4$, then, $g d g^{-1}$ lies in $\lbrace e, d \rbrace$, and it is not $e$ because $d \ne e$; so $g d g^{-1} = d$, and the class of $d$ in $A_4$ is $\lbrace d \rbrace$. But $d_1, d_2, d_3$ form a single class of $A_4$, of size $3$ ([[grp.permutations.eg-class-splitting-a4]]); for instance $(1\,2\,3)\, d_1\, (1\,2\,3)^{-1} = (2\,3)(1\,4) = d_3$. This is a contradiction. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.permutations.klein-four-in-s4]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.permutations.eg-class-splitting-a4]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.permutations.a4-no-subgroup-of-order-6.proof-neither-group-of-order-6-fits of=grp.permutations.a4-no-subgroup-of-order-6 check=attacked,script -->
**Proof D: neither group of order $6$ fits inside $A_4$.**

*Idea.* A group of order $6$ is $C_6$ or $S_3$. $A_4$ has no element of order $6$, and its elements of order $2$ commute with each other, while those of $S_3$ do not.

Suppose $H \le A_4$ and $|H| = 6$. By [[grp.classification.order-up-to-7]], $H$ is cyclic of order $6$ or isomorphic to $S_3$.

The elements of $A_4$ are $e$, the three products $d_1, d_2, d_3$ of two disjoint transpositions, of order $2$, and the eight $3$-cycles, of order $3$ ([[grp.permutations.order-from-cycle-type]]). None has order $6$, so $H$ is not cyclic.

In $S_3$ the transpositions $(1\,2)$ and $(1\,3)$ have order $2$ and do not commute: $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$. An isomorphism carries elements of order $2$ to elements of order $2$ and commuting pairs to commuting pairs, so if $H \cong S_3$ then $H$ contains two elements of order $2$ that do not commute. But the elements of order $2$ in $A_4$ are $d_1, d_2, d_3$, and any two of them commute, since $V$ is abelian ([[grp.permutations.klein-four-in-s4]]). So $H \not\cong S_3$ either. $\blacksquare$

*Uses.* [[grp.classification.order-up-to-7]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.klein-four-in-s4]].
*Packaging.* Contradiction, by cases on the isomorphism type of $H$.

**Comparing the four proofs.** Proofs A, B and C all begin by making $H$ normal through its index; they differ in what they then use. Proof A uses only that $A_4/H$ has order $2$, so that squares fall into $H$; of $A_4$ it needs only that every $3$-cycle is a square, with no class sizes and no product formula, and the same move works in any group in which the squares make up more than half of the group (it shows in [[grp.permutations.an-has-no-subgroup-of-index-two]] that no $A_n$ has a subgroup of index $2$, with generation in place of counting). Proof B uses the class sizes and is the special case of the list of normal subgroups. Proof C uses $V$ and the product formula; it needs the most machinery, and its pattern, two normal subgroups forced to meet in something small and central, is the one used later to pin down groups by their normal subgroups. Proof D is the only one that never uses the index: it would rule out a subgroup of order $6$ in any group whose elements have orders $1$, $2$, $3$ and whose elements of order $2$ commute, and it needs the classification of groups of order $6$. A and D are the most different ideas: one is about the quotient by $H$, the other about the inside of $H$.

<!-- unit: kind=proof id=grp.permutations.subgroups-of-a4.proof-go-through-the-possible-orders of=grp.permutations.subgroups-of-a4 check=attacked,script -->
**Proof that $A_4$ has exactly ten subgroups.**

*Idea.* By Lagrange's theorem a subgroup has order $1, 2, 3, 4, 6$ or $12$. Prime orders give cyclic subgroups, order $4$ is forced into $V$, and order $6$ is excluded.

Let $H \le A_4$. Its order divides $12$ ([[grp.cosets.lagrange]]). The elements of $A_4$ have orders $1$ ($e$), $2$ ($d_1, d_2, d_3$) and $3$ (the eight $3$-cycles) ([[grp.permutations.order-from-cycle-type]]).

- *Order $1$ or $12$.* $\lbrace e \rbrace$ and $A_4$.
- *Order $2$.* A group of prime order is cyclic, generated by any element other than $e$ ([[grp.cosets.prime-order-cyclic]]), so $H = \langle d_i \rangle = \lbrace e, d_i \rbrace$ for one $i$: three subgroups.
- *Order $3$.* Likewise $H = \langle c \rangle = \lbrace e, c, c^{-1} \rbrace$ for a $3$-cycle $c$. Each such subgroup contains exactly two $3$-cycles, $c$ and $c^{-1}$, and distinct subgroups of order $3$ meet only in $e$, since their intersection is a proper subgroup of a group of prime order $3$, whose order divides $3$ by Lagrange's theorem and is not $3$; so the eight $3$-cycles give $8/2 = 4$ subgroups. If $c$ fixes the point $k$, so does $c^{-1}$, and the even permutations fixing $k$ are the even permutations of the other three points, which form a group of order $3$; so $\langle c \rangle$ is that group.
- *Order $4$.* The orders of the elements of $H$ divide $4$ ([[grp.cosets.lagrange]]), so $H$ contains no $3$-cycle, and every element of $H$ is $e$ or one of $d_1, d_2, d_3$. So $H \subseteq V$, and both have four elements: $H = V$.
- *Order $6$.* None, by [[grp.permutations.a4-no-subgroup-of-order-6]].

That makes $1 + 3 + 4 + 1 + 1 = 10$. The normal ones are those of [[grp.permutations.normal-subgroups-of-s4]], part 2. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.permutations.order-from-cycle-type]], [[grp.cosets.prime-order-cyclic]], [[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.permutations.normal-subgroups-of-s4]].
*Packaging.* Cases on the order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.permutations.eg-cosets-of-v-in-s4 check=attacked,script -->
**Example (the chain $\lbrace e \rbrace < V < A_4 < S_4$ and the six cosets of $V$).** Each group in the chain is normal in $S_4$, and the indices are $4$, $3$, $2$. The quotients are $V$ itself (order $4$), $A_4/V$ (cyclic of order $3$) and $S_4/A_4$ (order $2$); all three are abelian.

The six left cosets of $V$ in $S_4$, each named by its one element fixing $4$ ([[grp.permutations.s4-modulo-v4]], part 1), are:

| coset | its four elements | action on $\pi_1, \pi_2, \pi_3$ |
|---|---|---|
| $V$ | $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ | fixes all three |
| $(1\,2)V$ | $(1\,2)$, $(3\,4)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$ | swaps $\pi_2, \pi_3$ |
| $(1\,3)V$ | $(1\,3)$, $(1\,2\,3\,4)$, $(2\,4)$, $(1\,4\,3\,2)$ | swaps $\pi_1, \pi_3$ |
| $(2\,3)V$ | $(2\,3)$, $(1\,3\,4\,2)$, $(1\,2\,4\,3)$, $(1\,4)$ | swaps $\pi_1, \pi_2$ |
| $(1\,2\,3)V$ | $(1\,2\,3)$, $(1\,3\,4)$, $(2\,4\,3)$, $(1\,4\,2)$ | $\pi_1 \mapsto \pi_3 \mapsto \pi_2 \mapsto \pi_1$ |
| $(1\,3\,2)V$ | $(1\,3\,2)$, $(2\,3\,4)$, $(1\,2\,4)$, $(1\,4\,3)$ | $\pi_1 \mapsto \pi_2 \mapsto \pi_3 \mapsto \pi_1$ |

Each row lists $s v$ for $v = e, d_1, d_2, d_3$ in that order; for instance $(1\,2) d_2 = (1\,2)(1\,3)(2\,4) = (1\,3\,2\,4)$. All four elements of a row act on the pairings in the same way, as they must: they differ by elements of $V$, the kernel. The cosets multiply as their representatives in $S_3$ do: $(1\,2)V \cdot (1\,3)V = (1\,2)(1\,3)V = (1\,3\,2)V$.

Three things show in the table. The three even cosets $V$, $(1\,2\,3)V$, $(1\,3\,2)V$ make up $A_4$, and the two cosets of $3$-cycles are exactly the two classes of $3$-cycles of $A_4$ ([[grp.permutations.eg-class-splitting-a4]]). Each odd coset holds two transpositions and two $4$-cycles. And no row other than $V$ is a subgroup, since none contains $e$.

<!-- unit: kind=example id=grp.permutations.eg-subgroups-of-s4-by-order check=script -->
**Example (the thirty subgroups of $S_4$).** Sorted by order:

| order | number | the subgroups |
|---|---|---|
| $1$ | $1$ | $\lbrace e \rbrace$ |
| $2$ | $9$ | six generated by a transposition, three generated by some $d_i$ |
| $3$ | $4$ | generated by a $3$-cycle |
| $4$ | $7$ | three cyclic, generated by a $4$-cycle; $V$; three of the form $\lbrace e, (a\,b), (c\,d), (a\,b)(c\,d) \rbrace$, one for each pairing $ab \mid cd$ |
| $6$ | $4$ | the stabilisers of the four points, each a copy of $S_3$ |
| $8$ | $3$ | the stabilisers of the three pairings, each a copy of $D_4$ |
| $12$ | $1$ | $A_4$ |
| $24$ | $1$ | $S_4$ |

The count is $1 + 9 + 4 + 7 + 4 + 3 + 1 + 1 = 30$. Why the list is complete, order by order:

- *Orders $2$ and $3$.* A group of prime order is cyclic, generated by any of its elements other than $e$ ([[grp.cosets.prime-order-cyclic]]). So the subgroups of order $2$ match the nine elements of order $2$ (six transpositions and $d_1, d_2, d_3$), one each; and the eight $3$-cycles fall two to a subgroup of order $3$ (a $3$-cycle and its inverse), giving four.
- *Order $4$, cyclic.* Generated by an element of order $4$, a $4$-cycle; the six $4$-cycles fall two to a subgroup (a $4$-cycle and its inverse), giving three.
- *Order $4$, not cyclic.* Then each of its three elements other than $e$ has order $2$, so each is its own inverse, and for two of them $x, y$ we get $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$: they commute. If two of them are $d_i$'s, the subgroup contains two of $d_1, d_2, d_3$, so their product, the third, and it is $V$. Otherwise it contains a transposition $(a\,b)$, and any other element $y$ of it commutes with $(a\,b)$; since $y (a\,b) y^{-1} = (y(a)\,y(b))$ ([[grp.permutations.conjugation-relabels]]), $y$ maps the set with elements $a, b$ to itself, and so also the set of the other two points $c, d$. The elements of order $2$ that do this, other than $(a\,b)$, are $(c\,d)$ and $(a\,b)(c\,d)$; so the subgroup is $\lbrace e, (a\,b), (c\,d), (a\,b)(c\,d) \rbrace$, the one for the pairing $ab \mid cd$.
- *Order $6$.* Let $K \le S_4$ with $|K| = 6$. As in Exercise 10(a), $K \cap A_4$ has order $3$, so it is $\langle c \rangle$ for a $3$-cycle $c$; let $k$ be the point $c$ fixes. $\langle c \rangle$ has index $2$ in $K$, so it is normal in $K$ ([[grp.cosets.index-two-normal]]). For $g \in K$, then, $g c g^{-1}$ lies in $\langle c \rangle$; it is a $3$-cycle fixing $g(k)$ ([[grp.permutations.conjugation-relabels]]), and the $3$-cycles in $\langle c \rangle$ fix only $k$; so $g(k) = k$. So $K$ lies in the stabiliser of $k$, which also has $6$ elements, and $K$ is that stabiliser.
- *Order $8$* is Exercise 13, and *order $12$* is Exercise 10(c).

The whole list is also the data sheet [[grp.zoo.s4-subgroups]]. The script lists all subgroups of $S_4$ by brute force and confirms the table.

So $S_4$ has a subgroup of every order dividing $24$, while its subgroup $A_4$ lacks one of order $6$. Every group of order less than $12$ has a subgroup of every order dividing its order (Exercise 16), so $A_4$, of order $12$, is a smallest group for which the converse of Lagrange's theorem fails; by Exercise 16(c) it is the only one of order $12$.

<!-- unit: kind=false-statement id=grp.permutations.false-every-klein-four-in-s4-is-normal check=attacked,script -->
**False: "every subgroup of $S_4$ isomorphic to the Klein four-group is normal."**

*Why it is tempting.* $V$ is a Klein four-group and is normal, and a subgroup isomorphic to it looks the same from inside.

*Witness.* $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. It is a subgroup, since $(1\,2)$ and $(3\,4)$ are disjoint, commute and have order $2$, and their product is $(1\,2)(3\,4)$. It is isomorphic to $V$: abelian, of order $4$, each element other than $e$ of order $2$. Conjugating $(1\,2)$ by $(1\,3)$ relabels $1$ as $3$ and gives $(3\,2)$, which is not in $W$. So $W$ is not normal.

*Where the argument fails.* Normality depends on how a subgroup sits in the group, not on its isomorphism type. $V$ is a union of classes of $S_4$; $W$ contains the transposition $(1\,2)$, whose class has six elements, and $W$ has room for only two of them.

<!-- unit: kind=false-statement id=grp.permutations.false-normal-in-normal-in-a4 check=attacked,script -->
**False: "a normal subgroup of a normal subgroup of $A_4$ is normal in $A_4$."**

*Why it is tempting.* Normality is a relation, and relations met early (inclusion, divisibility) are transitive.

*Witness.* $K = \langle d_1 \rangle = \lbrace e, (1\,2)(3\,4) \rbrace$ is normal in $V$, because $V$ is abelian, and $V$ is normal in $A_4$. But $(1\,2\,3)\, d_1\, (1\,2\,3)^{-1} = (2\,3)(1\,4) = d_3$, which is not in $K$. So $K$ is not normal in $A_4$. The chain $\lbrace e \rbrace < K < V < A_4 < S_4$ has each group normal in the next, with every quotient abelian, and still $K$ is normal neither in $A_4$ nor in $S_4$.

*Where the argument fails.* Conjugation by an element $g$ of $A_4$ carries $V$ to itself, but only conjugation by elements of $V$ is known to carry $K$ to itself. Conjugation by $(1\,2\,3)$ is an automorphism of $V$ that permutes its three subgroups of order $2$ cyclically. The general statement is [[grp.cosets.false-normality-transitive]].

<!-- unit: kind=false-statement id=grp.permutations.false-sn-maps-onto-s-n-minus-1 check=attacked,script -->
**False: "as $S_4$ maps onto $S_3$, so $S_5$ maps onto $S_4$."**

*Why it is tempting.* $S_2$ maps onto $S_1$, $S_3$ maps onto $S_2$ by the sign, and $S_4$ maps onto $S_3$ by the action on the pairings. The pattern invites a guess.

*Witness.* Suppose $f : S_5 \to S_4$ were a homomorphism onto $S_4$. By the first isomorphism theorem its kernel $K$ has order $120/24 = 5$, and it is normal. A group of order $5$ is cyclic, generated by an element of order $5$, and the elements of order $5$ in $S_5$ are the $5$-cycles ([[grp.permutations.order-from-cycle-type]]). So $K$ contains a $5$-cycle, hence the whole class of $5$-cycles, which has $5!/5 = 24$ elements ([[grp.permutations.conjugacy-is-cycle-type]]). That is more than $5$, a contradiction.

*Where the argument fails.* The map $S_4 \to S_3$ comes from the normal subgroup $V$, which exists because three products of two disjoint transpositions, with $e$, are closed under products. The witness above needs nothing more. Looking ahead: a later lesson of the route shows that for $n \ge 5$ the normal subgroups of $S_n$ are only $\lbrace e \rbrace$, $A_n$ and $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]), so that the only images of $S_n$ have order $n!$, $2$ or $1$.

<!-- unit: kind=false-statement id=grp.permutations.false-even-order-has-index-two-subgroup check=attacked -->
**False: "every group of even order has a subgroup of index $2$."**

*Why it is tempting.* $S_n$ has $A_n$, $D_n$ has its rotations, every cyclic group of even order has one, and a group of even order has an element of order $2$ by Cauchy's theorem ([[grp.actions.cauchy]]), which looks like a start.

*Witness.* $A_4$, of order $12$, by [[grp.permutations.a4-no-subgroup-of-order-6]]. It is the smallest witness. A group of even order less than $12$ has order $2$, $4$, $6$, $8$ or $10$. Order $2$: the trivial subgroup has index $2$. Orders $4$ and $8$: a group of prime power order has a subgroup of each order dividing its order ([[grp.pgroups.subgroups-of-every-order]]), so one of order $2$, respectively $4$. Orders $6$ and $10$: Cauchy's theorem gives an element of order $3$, respectively $5$, and it generates a subgroup of index $2$.

*Where the argument fails.* An element of order $2$ gives a subgroup of order $2$, not of index $2$. A subgroup of index $2$ must contain every square ([[grp.cosets.index-two-contains-squares]]), and in $A_4$ the squares are $e$ and the eight $3$-cycles, already nine of the twelve elements. The same statement is [[grp.cosets.false-even-order-has-index-two]]; it does hold for groups of order $2m$ with $m$ odd ([[grp.permutations.order-twice-odd]]).

<!-- unit: kind=false-statement id=grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup check=attacked,script -->
**False: "a union of conjugacy classes that contains $e$ and whose size divides the order of the group is a normal subgroup."**

*Why it is tempting.* It is the converse of the counting half of [[grp.permutations.normal-iff-union-of-classes]], and for $S_4$ and $A_4$ every set that passed the arithmetic in Proof A turned out to be a subgroup.

*Witness.* In $S_5$, take the identity, the $15$ products of two disjoint transpositions and the $24$ $5$-cycles: three whole classes, $1 + 15 + 24 = 40$ elements, and $40$ divides $120$. It is not a subgroup: multiplying right to left, $(1\,2)(3\,4) \cdot (1\,2\,3\,4\,5)$ sends $1 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 4$, $3 \mapsto 4 \mapsto 3$, $4 \mapsto 5 \mapsto 5$ and $5 \mapsto 1 \mapsto 2$, so it is the $3$-cycle $(2\,4\,5)$, which is not in the set. A smaller witness, without the arithmetic of $S_5$: in $\mathbb{Z}/4$, every class has one element, and the set with elements $0, 1$ has size $2$, dividing $4$, but $1 + 1 = 2$ is not in it.

*Where the argument fails.* The theorem says that a *subgroup* is normal when it is a union of classes. Closure under conjugation and a possible size say nothing about closure under products; the subgroup test must still be made. The same false statement, with other witnesses, is [[grp.cosets.false-union-of-classes-is-normal-subgroup]].

## Exercises

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Without using a formula for the size of a class, count the elements of $S_4$ of each cycle type by choosing their points. In particular show that $S_4$ has $6$ elements that are $4$-cycles and $3$ that are products of two disjoint transpositions. How many conjugacy classes does $S_4$ have? Which cycle types are even, and how many elements does $A_4$ have of each?

<details>
<summary>Solution</summary>

**Answer.** Five classes, of sizes $1$ (identity), $6$ (transpositions), $3$ (two disjoint transpositions), $8$ ($3$-cycles), $6$ ($4$-cycles). The even types are the identity, two disjoint transpositions and the $3$-cycles: $A_4$ has $1 + 3 + 8 = 12$ elements.

- *Identity.* $1$.
- *Transpositions.* A transposition is determined by the set of the two points it swaps: $\binom{4}{2} = 6$.
- *$3$-cycles.* Choose the fixed point ($4$ ways); the other three points form a $3$-cycle in $2$ ways, $(a\,b\,c)$ or $(a\,c\,b)$, since a $3$-cycle can be written starting from its least entry and then the order of the other two decides it. $4 \times 2 = 8$.
- *$4$-cycles.* Write the cycle starting from $1$, as $(1\,a\,b\,c)$; the other three points can follow in $3! = 6$ orders, and each $4$-cycle is written in exactly one of these ways. So $6$. Equivalently: $4! = 24$ ways to fill $(\cdot\,\cdot\,\cdot\,\cdot)$, and each $4$-cycle is written in $4$ ways, one for each starting point, giving $24/4 = 6$.
- *Two disjoint transpositions.* The partner of $1$ can be $2$, $3$ or $4$, and then the other two points form the other transposition: $3$. Equivalently: choose one of the two transpositions in $\binom{4}{2} = 6$ ways; the other is then forced, and each element arises twice, once from each of its transpositions, giving $6/2 = 3$.

Check: $1 + 6 + 8 + 6 + 3 = 24$. Two permutations are conjugate exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so there are five classes. A $k$-cycle is a product of $k - 1$ transpositions, so the even types are those listed.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** The general formula $n! / \prod_i i^{m_i} m_i!$ is [[grp.permutations.count-by-cycle-type]], with the class sizes of $S_4$ tabulated in [[grp.permutations.eg-conjugacy-classes-of-s4]]; the same choice-by-choice count gives $|S_n| = n!$ in [[grp.permutations.order-of-sn]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** (a) Compute the conjugates of $d_1$, $d_2$ and $d_3$ by $(1\,2)$ and by $(1\,2\,3\,4)$. Deduce that $V \trianglelefteq S_4$ without computing any other conjugate.
(b) List the left cosets of $V$ in $A_4$. Which of them are conjugacy classes of $A_4$?

<details>
<summary>Solution</summary>

**Answer.** (a) $(1\,2)$ fixes $d_1$ and swaps $d_2$ and $d_3$; $(1\,2\,3\,4)$ fixes $d_2$ and swaps $d_1$ and $d_3$. (b) $V$, $(1\,2\,3)V = \lbrace (1\,2\,3), (1\,3\,4), (2\,4\,3), (1\,4\,2) \rbrace$ and $(1\,3\,2)V = \lbrace (1\,3\,2), (2\,3\,4), (1\,2\,4), (1\,4\,3) \rbrace$; the last two are classes of $A_4$, and $V$ is the union of two classes.

(a) Conjugating applies the conjugator to the entries ([[grp.permutations.conjugation-relabels]]). By $(1\,2)$: $d_1 = (1\,2)(3\,4) \mapsto (2\,1)(3\,4) = d_1$, $d_2 = (1\,3)(2\,4) \mapsto (2\,3)(1\,4) = d_3$, $d_3 = (1\,4)(2\,3) \mapsto (2\,4)(1\,3) = d_2$. By $(1\,2\,3\,4)$, which sends $1 \mapsto 2 \mapsto 3 \mapsto 4 \mapsto 1$: $d_1 \mapsto (2\,3)(4\,1) = d_3$, $d_2 \mapsto (2\,4)(3\,1) = d_2$, $d_3 \mapsto (2\,1)(3\,4) = d_1$.

So conjugation by each of $g = (1\,2)$ and $g = (1\,2\,3\,4)$ carries $V$ onto $V$: $g V g^{-1} = V$. The set of $g \in S_4$ with $g V g^{-1} = V$ is a subgroup of $S_4$, the normaliser of $V$ ([[grp.cosets.normaliser]]). It contains $(1\,2)$ and $(1\,2\,3\,4)$, which generate $S_4$ ([[grp.permutations.generators-of-sn]]), so it is $S_4$, and $V$ is normal.

(b) $A_4$ has $12/4 = 3$ cosets of $V$. Multiplying right to left: $(1\,2\,3)d_1$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 4 \mapsto 4$, $4 \mapsto 3 \mapsto 1$ and fixes $2$, so it is $(1\,3\,4)$; likewise $(1\,2\,3)d_2 = (2\,4\,3)$ and $(1\,2\,3)d_3 = (1\,4\,2)$. The coset $(1\,3\,2)V$ consists of the inverses of the elements of $(1\,2\,3)V$, because $((1\,2\,3)V)^{-1} = V (1\,2\,3)^{-1} = (1\,3\,2) V$, using that $V$ is normal. By [[grp.permutations.eg-class-splitting-a4]], these are exactly the two classes of $3$-cycles of $A_4$, and $V$ is the union of the classes $\lbrace e \rbrace$ and $\lbrace d_1, d_2, d_3 \rbrace$.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.check-on-generators]].

**Where else.** Testing normality on generators is [[grp.cosets.normality-on-generators]]; the same relabelling decides conjugacy of any two permutations in [[grp.permutations.conjugacy-is-cycle-type]]; the cosets of $V$ in all of $S_4$ are tabulated in [[grp.permutations.eg-cosets-of-v-in-s4]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** (a) Find the smallest normal subgroup of $S_4$ that contains $(1\,2)(3\,4)$. Is it the smallest subgroup of $S_4$ that contains $(1\,2)(3\,4)$?
(b) Find the smallest normal subgroup of $S_4$ containing $(1\,2\,3)$, the one containing $(1\,2)$, and the one containing $(1\,2\,3\,4)$.
(c) Find the smallest normal subgroup of $A_4$ that contains $(1\,2)(3\,4)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $V$. No: the smallest subgroup containing $(1\,2)(3\,4)$ is $\lbrace e, (1\,2)(3\,4) \rbrace$, of order $2$, which is not normal. (b) $A_4$; $S_4$; $S_4$. (c) $V$.

(a) A normal subgroup $N$ containing $x = (1\,2)(3\,4)$ contains every conjugate of $x$, that is, the whole class of $x$, which is $\lbrace d_1, d_2, d_3 \rbrace$ ([[grp.permutations.conjugacy-is-cycle-type]]). So $N \supseteq \lbrace e, d_1, d_2, d_3 \rbrace = V$. And $V$ itself is a normal subgroup ([[grp.permutations.klein-four-in-s4]]). So $V$ is the smallest. The smallest subgroup containing $x$ is $\langle x \rangle = \lbrace e, x \rbrace$, since $x^2 = e$. It is not normal: conjugating by $(1\,3)$ gives $(3\,2)(1\,4) = d_3 \notin \langle x \rangle$.

(b) The normal subgroups of $S_4$ form the chain $\lbrace e \rbrace < V < A_4 < S_4$ ([[grp.permutations.normal-subgroups-of-s4]]), so the smallest one containing $x$ is the first in the chain that contains $x$. The $3$-cycle $(1\,2\,3)$ is even and not in $V$: answer $A_4$. The transposition $(1\,2)$ and the $4$-cycle $(1\,2\,3\,4)$ are odd, so not in $A_4$: answer $S_4$ for both.

(c) The normal subgroups of $A_4$ form the chain $\lbrace e \rbrace < V < A_4$, and $(1\,2)(3\,4) \in V$: answer $V$. Directly: $d_1, d_2, d_3$ form one class of $A_4$ ([[grp.permutations.eg-class-splitting-a4]]).

**Techniques.** [[tech.combine-all-conjugates]].

**Where else.** The smallest normal subgroup containing a set is its normal closure, [[grp.cosets.normal-closure]], generated by all conjugates. For $n \ge 5$ the normal closure of any element of $A_n$ other than $e$ is $A_n$, which is [[grp.permutations.an-simple]]; in $S_4$ part (a) is the one place where it is smaller.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find all normal subgroups of $S_3$, and all normal subgroups of the dihedral group $D_4 = \langle r, s \rangle$ of order $8$, where $r$ has order $4$, $s$ has order $2$ and $s r s^{-1} = r^{-1}$. How many does each group have?

<details>
<summary>Solution</summary>

**Answer.** $S_3$ has $3$: $\lbrace e \rbrace$, $A_3$, $S_3$. $D_4$ has $6$: $\lbrace e \rbrace$, $\lbrace e, r^2 \rbrace$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$, $D_4$.

*$S_3$.* The classes are the cycle types: $\lbrace e \rbrace$, the three transpositions and the two $3$-cycles, of sizes $1, 3, 2$. A normal subgroup has order $1$ plus a sum of some of $3, 2$, so $1, 3, 4$ or $6$, and divides $6$: so $1$, $3$ or $6$. The order $3$ arises only as $1 + 2$, the set $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, which is a subgroup. So the normal subgroups are $\lbrace e \rbrace$, $A_3$ and $S_3$.

*$D_4$.* Its elements are $r^j$ and $r^j s$ for $j = 0, 1, 2, 3$. From $s r s^{-1} = r^{-1}$: $s r^j s^{-1} = r^{-j}$, so $r$ and $r^3$ are conjugate, and $r^2 = r^{-2}$ commutes with $s$ and with $r$, so $r^2$ is central. Also $r^j s r^{-j} = r^j r^{j} s = r^{2j} s$ (since $s r^{-j} = r^{j} s$), and $(r^j s) s (r^j s)^{-1} = r^j s r^{-j} = r^{2j} s$; so the class of $s$ is $\lbrace s, r^2 s \rbrace$, and likewise the class of $rs$ is $\lbrace rs, r^3 s \rbrace$. The classes are

$$\lbrace e \rbrace,\quad \lbrace r^2 \rbrace,\quad \lbrace r, r^3 \rbrace,\quad \lbrace s, r^2 s \rbrace,\quad \lbrace rs, r^3 s \rbrace,$$

of sizes $1, 1, 2, 2, 2$. A normal subgroup has order dividing $8$ and equal to $1$ plus a sum of some of $1, 2, 2, 2$. Order $1$: $\lbrace e \rbrace$. Order $2$: only $1 + 1$, the set $\lbrace e, r^2 \rbrace$. Order $4$: the other classes must add up to $3$, and the only way is $1 + 2$, so $\lbrace r^2 \rbrace$ and one class of size $2$, in three ways, giving $\lbrace e, r^2, r, r^3 \rbrace$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$. Order $8$: $D_4$. Each candidate is a subgroup: $\langle r \rangle$ is cyclic; in $\lbrace e, r^2, s, r^2 s \rbrace$ each element is its own inverse and $s \cdot r^2 s = r^{-2} = r^2$, $r^2 \cdot s = r^2 s$, $r^2 s \cdot s = r^2$, and the products in the other order are the same since $r^2$ is central; the same holds with $rs$ in place of $s$, since $rs \cdot r^3 s = r \cdot r^{-3} = r^2$. So all six are normal.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The same arithmetic for $S_4$ and $A_4$ is Proof A of [[grp.permutations.normal-subgroups-of-s4]]; for $A_5$ it shows simplicity ([[grp.permutations.a5-simple]]); the classes of the dihedral groups in general are [[grp.cosets.eg-classes-of-dn]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Give a reason or a witness for each.

(a) $S_4$ has a normal subgroup of order $8$.
(b) $A_4$ has a normal subgroup of index $3$.
(c) Every subgroup of order $3$ of $A_4$ is normal in $A_4$.
(d) The centre of $A_4$ is trivial.
(e) Any two $3$-cycles of $A_4$ that do not generate the same subgroup of order $3$ generate $A_4$.
(f) Every proper subgroup of $A_4$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True. (e) True. (f) True.

(a) The normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.permutations.normal-subgroups-of-s4]]). The three subgroups of order $8$ exist but are not normal.

(b) $V$ is normal in $A_4$ and has index $12/4 = 3$.

(c) $\langle (1\,2\,3) \rangle = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. Conjugating $(1\,2\,3)$ by $d_1 = (1\,2)(3\,4)$ relabels it as $(2\,1\,4) = (1\,4\,2)$, which is not in the subgroup.

(d) An element $z$ is central exactly when its class is $\lbrace z \rbrace$ ([[grp.cosets.centre]]). The classes of $A_4$ have sizes $1, 3, 4, 4$ and the only class of size $1$ is $\lbrace e \rbrace$ ([[grp.permutations.eg-class-splitting-a4]]).

(e) Let $c, c'$ be $3$-cycles with $\langle c \rangle \ne \langle c' \rangle$, and $H = \langle c, c' \rangle$. $H$ contains two different subgroups of order $3$, so it has more than $3$ elements and its order is a multiple of $3$ dividing $12$: $6$ or $12$. $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). So $H = A_4$.

(f) A proper subgroup has order $1, 2, 3$ or $4$ ([[grp.permutations.subgroups-of-a4]]): a group of prime order is cyclic, and the only subgroup of order $4$ is $V$, which is abelian.

**Techniques.** [[tech.conjugate-by-relabelling]], in (c).

**Where else.** Statement (e) is the statement that every subgroup of order $3$ is maximal in $A_4$, used in [[grp.cosets.false-maximal-has-prime-index]]; statement (d) for $S_n$ is [[grp.permutations.centre-of-sn]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $\varphi : S_4 \to \operatorname{Sym}(\Pi)$ send a permutation to the permutation it induces on the three pairings $\pi_1, \pi_2, \pi_3$.

(a) Write $\varphi(\sigma)$ in cycle notation on $\pi_1, \pi_2, \pi_3$ for $\sigma = (1\,3)$, $(1\,2\,3\,4)$, $(2\,4)$, $(1\,4\,2)$.
(b) List all subgroups of $S_4$ that contain $V$, with their orders, and say which subgroup of $\operatorname{Sym}(\Pi)$ each one corresponds to.

<details>
<summary>Solution</summary>

**Answer.** (a) $\varphi((1\,3)) = \varphi((1\,2\,3\,4)) = \varphi((2\,4)) = (\pi_1\,\pi_3)$, and $\varphi((1\,4\,2)) = (\pi_1\,\pi_3\,\pi_2)$. (b) Six subgroups: $V$ (order $4$, corresponding to $\lbrace e \rbrace$); $V \cup (1\,2)V$, $V \cup (1\,3)V$, $V \cup (2\,3)V$ (order $8$, corresponding to $\langle (\pi_2\,\pi_3) \rangle$, $\langle (\pi_1\,\pi_3) \rangle$, $\langle (\pi_1\,\pi_2) \rangle$); $A_4$ (order $12$, corresponding to $\langle (\pi_1\,\pi_2\,\pi_3) \rangle$); $S_4$ (corresponding to $\operatorname{Sym}(\Pi)$).

(a) $(1\,3)$ carries $\pi_1 = 12 \mid 34$ to $32 \mid 14 = \pi_3$, $\pi_3 = 14 \mid 23$ to $34 \mid 21 = \pi_1$, and $\pi_2 = 13 \mid 24$ to $31 \mid 24 = \pi_2$. The elements $(1\,2\,3\,4)$ and $(2\,4)$ lie in the same coset $(1\,3)V$ ([[grp.permutations.eg-cosets-of-v-in-s4]]), and elements of one coset of the kernel have the same image, so they also give $(\pi_1\,\pi_3)$. For $(1\,4\,2)$: $\pi_1 = 12 \mid 34 \mapsto 41 \mid 32 = \pi_3$, $\pi_3 = 14 \mid 23 \mapsto 42 \mid 13 = \pi_2$, $\pi_2 = 13 \mid 24 \mapsto 43 \mid 12 = \pi_1$; so $\pi_1 \mapsto \pi_3 \mapsto \pi_2 \mapsto \pi_1$.

(b) $\varphi$ is onto with kernel $V$ ([[grp.permutations.s4-modulo-v4]]). By the correspondence theorem ([[grp.homs.correspondence]]), $H \mapsto \varphi(H)$ is a bijection from the subgroups of $S_4$ containing $V$ to the subgroups of $\operatorname{Sym}(\Pi)$, with inverse $L \mapsto \varphi^{-1}(L)$, and $|H| = 4\,|\varphi(H)|$. $\operatorname{Sym}(\Pi)$, a copy of $S_3$, has six subgroups: the trivial one, three of order $2$ generated by the transpositions, the one of order $3$ generated by the $3$-cycles, and the whole group. Their preimages: $\varphi^{-1}(\lbrace e \rbrace) = V$. $\varphi^{-1}(\langle (\pi_2\,\pi_3) \rangle)$ is $V$ together with the coset whose image is $(\pi_2\,\pi_3)$, which is $(1\,2)V$; this is the stabiliser of $\pi_1$, of order $8$. Likewise $(1\,3)V$ and $(2\,3)V$ give the stabilisers of $\pi_2$ and $\pi_3$ (table of [[grp.permutations.eg-cosets-of-v-in-s4]]). $\varphi^{-1}(\langle (\pi_1\,\pi_2\,\pi_3) \rangle) = V \cup (1\,2\,3)V \cup (1\,3\,2)V = A_4$. $\varphi^{-1}(\operatorname{Sym}(\Pi)) = S_4$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** The same correspondence lists the subgroups of $D_n$ containing a given rotation subgroup and the subgroups of $\mathbb{Z}$ containing $n\mathbb{Z}$ ([[grp.homs.correspondence]]); Exercise 13 uses it to find every subgroup of order $8$ of $S_4$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.07 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $P$ be the set of $\sigma \in S_4$ that carry the pairing $\pi_1 = 12 \mid 34$ to itself. The following proof that $P = V \cup (1\,2)V$ has one step missing. Supply it, with its reason.

1. $P$ is the stabiliser of $\pi_1$ for the action of $S_4$ on the three pairings, so it is a subgroup of $S_4$.
2. $(1\,2\,3)$ carries $\pi_1$ to $\pi_3$ and $\pi_3$ to $\pi_2$, so the orbit of $\pi_1$ is the set of all three pairings.
3. ?
4. Every element of $V$ fixes every pairing, so $V \subseteq P$; and $(1\,2)$ fixes $\pi_1$, so $(1\,2) \in P$ and $(1\,2)V \subseteq P$.
5. $V$ and $(1\,2)V$ are different left cosets of $V$, so they are disjoint, and together they have $8$ elements, all in $P$. Hence $P = V \cup (1\,2)V$.

<details>
<summary>Solution</summary>

**Answer.** Step 3: *$|P| = 24 / 3 = 8$, by the orbit–stabiliser theorem, since the orbit of $\pi_1$ has $3$ elements and $|S_4| = 24$* ([[grp.actions.orbit-stabiliser]]).

Without step 3, step 5 shows only that $P$ has at least $8$ elements. With it, an inclusion between two sets of $8$ elements is an equality. Explicitly, $P = \lbrace e, d_1, d_2, d_3, (1\,2), (3\,4), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace$, by the table of [[grp.permutations.eg-cosets-of-v-in-s4]].

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same squeeze, an inclusion of finite sets of equal size, gives Proof B of [[grp.permutations.s4-modulo-v4]] ($VS = S_4$) and [[grp.permutations.subgroups-of-a4]] (a subgroup of order $4$ inside $V$ is $V$). That $P$ is a copy of $D_4$, the symmetries of a square with its corners labelled $1, 3, 2, 4$ in order round the square, is [[grp.zoo.s4-sylow-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims that $S_4$ has no subgroup of order $6$. Its conclusion is false, so some step is wrong. Which step, and why?

1. Suppose $H \le S_4$ and $|H| = 6$.
2. The conjugacy classes of $S_4$ have sizes $1, 6, 3, 8, 6$.
3. $H$ is a union of conjugacy classes of $S_4$, one of which is $\lbrace e \rbrace$.
4. So $6 = 1 + s$, where $s$ is the sum of some of $3, 6, 6, 8$, each used at most once.
5. The sums of some of $3, 6, 6, 8$ are $0, 3, 6, 8, 9, 11, 12, 14, 15, 17, 20, 23$, and $5$ is not among them.
6. So $S_4$ has no subgroup of order $6$.

<details>
<summary>Solution</summary>

**Answer.** Step 3. A subgroup is a union of classes only if it is normal ([[grp.permutations.normal-iff-union-of-classes]]), and nothing makes $H$ normal: its index is $4$, not $2$.

*The conclusion is false.* The permutations fixing $4$ form a subgroup of order $6$, a copy of $S_3$. It contains $(1\,2)$ but not the conjugate $(1\,4) = (2\,4)(1\,2)(2\,4)^{-1}$, so it is not a union of classes. Steps 2, 4 and 5 are correct: the class sizes are those of [[grp.permutations.eg-conjugacy-classes-of-s4]], and the listed sums are all the sums of subsets of $3, 6, 6, 8$. The same argument, with step 3 justified, does prove something: $S_4$ has no *normal* subgroup of order $6$.

**Techniques.** None from the registry. The flaw is found by asking which hypothesis of [[grp.permutations.normal-iff-union-of-classes]] step 3 needs, and checking it against a known subgroup of order $6$.

**Where else.** Proof B of [[grp.permutations.a4-no-subgroup-of-order-6]] is the correct use of the same step, where the index is $2$; [[grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup]] is the opposite error, a union of classes taken to be a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.09 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 9.** The lines below, in the right order, prove that $A_4$ has no subgroup of order $6$. Two lines do not belong. Give the order of the others.

- A. These four $3$-cycles fix four different points, so they are distinct; their inverses are four further $3$-cycles in $H$, distinct from one another and from the first four, since the inverse of a $3$-cycle fixes the same point and is a different $3$-cycle.
- B. Suppose $H \le A_4$ and $|H| = 6$. Then $[A_4 : H] = 2$, so $H$ is normal in $A_4$.
- C. With $e$, $H$ has at least $9$ elements, which contradicts $|H| = 6$.
- D. By Lagrange's theorem, $H$ contains an element of order $6$.
- E. By Cauchy's theorem $H$ contains an element of order $3$, since $3$ divides $6$; the elements of order $3$ in $A_4$ are the $3$-cycles; so $H$ contains a $3$-cycle $c$. Let $k$ be the point that $c$ fixes.
- F. For each $v \in V$, the conjugate $v c v^{-1}$ is a $3$-cycle fixing the point $v(k)$, and it lies in $H$ because $H$ is normal in $A_4$.
- G. Since $V$ is normal in $A_4$, $V$ is contained in $H$.
- H. The four elements of $V$ send $k$ to the four points $1, 2, 3, 4$, one each; so $H$ contains a $3$-cycle fixing each of the four points.

<details>
<summary>Solution</summary>

**Answer.** B, E, F, H, A, C. Lines D and G do not belong.

B introduces $H$ and makes it normal ([[grp.cosets.index-two-normal]]). E needs $H$; it applies Cauchy's theorem ([[grp.actions.cauchy]]) to $H$, and the elements of order $3$ of $A_4$ are its $3$-cycles ([[grp.permutations.order-from-cycle-type]]). F needs the normality from B and the $c$ from E; the conjugate is computed by relabelling ([[grp.permutations.conjugation-relabels]]): if $c$ fixes $k$ then $v c v^{-1}$ fixes $v(k)$. H needs F and the fact that $V$ moves $k$ to each point exactly once ([[grp.permutations.klein-four-in-s4]]). A needs H, and C needs A. Each line uses the one before it, so the order is forced.

D is false: Lagrange's theorem says the order of an element divides $|H|$, not that every divisor occurs, and $S_3$, of order $6$, has no element of order $6$. G is false and unused: two normal subgroups need not be nested, and in fact $V \not\subseteq H$, since $4$ does not divide $6$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** Moving the fixed point of a $3$-cycle around by conjugation is also how all $3$-cycles are shown conjugate in $A_n$ for $n \ge 5$ ([[grp.permutations.three-cycles-conjugate-in-an]]); the four proofs of the same theorem are compared after Proof D of [[grp.permutations.a4-no-subgroup-of-order-6]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** For each, find a subgroup of $S_4$ with the stated property, or show that none exists.

(a) A subgroup of order $6$ that contains $(1\,2)(3\,4)$.
(b) A subgroup isomorphic to the Klein four-group that is not normal.
(c) A subgroup of order $12$ other than $A_4$.
(d) A subgroup $H \ne V$ with $H \cap A_4 = V$.

<details>
<summary>Solution</summary>

**Answer.** (a) None. (b) Any of the three subgroups $\lbrace e, (a\,b), (c\,d), (a\,b)(c\,d) \rbrace$, one for each pairing $ab \mid cd$; for example $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. These three are the only answers. (c) None. (d) The stabiliser of $\pi_1$, $V \cup (1\,2)V$; the stabilisers of $\pi_2$ and $\pi_3$ also work, and nothing else does.

(a) Let $K \le S_4$ with $|K| = 6$. $K$ is not contained in $A_4$, which has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). $A_4$ is normal, so $K A_4$ is a subgroup ([[grp.cosets.product-is-subgroup]]) strictly containing $A_4$; its order is a multiple of $12$ dividing $24$ and larger than $12$, so $K A_4 = S_4$. By the product formula ([[grp.cosets.product-formula]]), $|K \cap A_4| = 6 \cdot 12 / 24 = 3$. If $(1\,2)(3\,4) \in K$, then, being even, it lies in $K \cap A_4$, a group of order $3$; but its order $2$ does not divide $3$. So no such $K$.

(b) $W$ is the witness of [[grp.permutations.false-every-klein-four-in-s4-is-normal]]. The same argument works for each of the three: the subgroup for $ab \mid cd$ contains the transposition $(a\,b)$, whose class has six elements, and only two transpositions, so it is not a union of classes and not normal. They are the only answers: the subgroups of order $4$ with every element other than $e$ of order $2$ are $V$ and these three ([[grp.permutations.eg-subgroups-of-s4-by-order]]), and $V$ is normal.

(c) A subgroup of order $12$ has index $2$, and the only subgroup of index $2$ in $S_4$ is $A_4$ ([[grp.permutations.unique-subgroup-of-index-two]]).

(d) $H \cap A_4 = V$ and $H \ne V$ force $H \not\subseteq A_4$. As in (a), $H A_4 = S_4$, and the product formula gives $|H| = |H \cap A_4| \cdot 24 / 12 = 8$. The stabiliser of $\pi_1$ has order $8$, contains $V$, and its other four elements $(1\,2), (3\,4), (1\,3\,2\,4), (1\,4\,2\,3)$ are odd; so its intersection with $A_4$ is $V$. The subgroups of order $8$ are exactly the three pairing stabilisers (Exercise 13), and each meets $A_4$ in $V$ in the same way.

**Techniques.** None from the registry. Parts (a) and (d) intersect with $A_4$ and count with the product formula; (b) and (c) quote earlier results.

**Where else.** Intersecting with the normal subgroup $A_n$ and using $|H \cap A_n| = |H|$ or $|H|/2$ is [[grp.permutations.subgroup-half-even]]; that $S_4$ has exactly four subgroups of order $6$, the point stabilisers, is [[grp.zoo.s4-subgroups-of-order-6]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.11 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 11.** Count the homomorphisms (not only the surjective ones)

(a) from $S_4$ to $C_2$; (b) from $S_4$ to $C_3$; (c) from $A_4$ to $C_3$; (d) from $A_4$ to $C_2$; (e) from $S_4$ to $S_3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $2$. (b) $1$. (c) $3$. (d) $1$. (e) $10$.

The kernel of a homomorphism $f$ out of a group $G$ is a normal subgroup $K$, and $G/K$ is isomorphic to the image, a subgroup of the target ([[grp.homs.first-isomorphism]]). So run through the normal subgroups of $S_4$ ($\lbrace e \rbrace, V, A_4, S_4$, with quotients of orders $24, 6, 2, 1$) and of $A_4$ ($\lbrace e \rbrace, V, A_4$, with quotients of orders $12, 3, 1$) ([[grp.permutations.normal-subgroups-of-s4]]). For a given kernel $K$, the homomorphisms with kernel $K$ are the composites of the quotient map $G \to G/K$ with the injective homomorphisms $G/K \to$ target.

(a) The image has order $1$ or $2$, so the kernel is $S_4$ or $A_4$. Kernel $S_4$: the trivial homomorphism. Kernel $A_4$: $S_4/A_4$ has order $2$, and there is one injective homomorphism from a group of order $2$ to $C_2$. Total $2$; the second is the sign.

(b) The image has order $1$ or $3$, so the kernel has index $1$ or $3$, that is order $24$ or $8$. There is no normal subgroup of order $8$. Only the trivial homomorphism: $1$.

(c) Kernel $A_4$: the trivial one. Kernel $V$: $A_4/V$ is cyclic of order $3$ ([[grp.permutations.s4-modulo-v4]]), and an injective homomorphism from it to $C_3$ is determined by the image of a generator, which must be one of the $2$ generators of $C_3$: $2$ homomorphisms. Kernel $\lbrace e \rbrace$ would need an image of order $12$. Total $3$.

(d) The kernel has index $1$ or $2$, and $A_4$ has no subgroup of index $2$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). Only the trivial one: $1$.

(e) Kernel $S_4$: $1$. Kernel $A_4$: an injective homomorphism from $S_4/A_4$, of order $2$, to $S_3$ sends the non-identity coset to an element of order $2$: one of the $3$ transpositions. So $3$. Kernel $V$: $S_4/V \cong S_3$, and the injective homomorphisms from a group of order $6$ to $S_3$ are isomorphisms, as many as the automorphisms of $S_3$. An automorphism of $S_3$ permutes the three transpositions, the elements of order $2$, and is determined by what it does to them, since they generate $S_3$; so there are at most $3! = 6$. Conjugation by each of the $6$ elements of $S_3$ is an automorphism, and these are different because only $e$ is central in $S_3$; so there are exactly $6$ ([[grp.homs.automorphism-group]]). So $6$. Kernel $\lbrace e \rbrace$ would need an image of order $24$. Total $1 + 3 + 6 = 10$.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** [[grp.permutations.sign-is-unique]] is part (a) for every $S_n$; the same count for maps to abelian groups is done through the abelianisation in [[grp.solvable.eg-counting-homomorphisms-to-abelian-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.12 form=compute marking=rule level=3 check=script -->
**Exercise 12.** Two subgroups $H, K$ of a group $G$ are conjugate if $K = g H g^{-1}$ for some $g \in G$. Using the thirty subgroups of $S_4$ listed in [[grp.permutations.eg-subgroups-of-s4-by-order]], sort them into conjugacy classes of subgroups. For one subgroup in each class, find its normaliser in $S_4$ and check that the size of the class is the index of the normaliser. Then do the same for the ten subgroups of $A_4$, with conjugation by elements of $A_4$.

<details>
<summary>Solution</summary>

**Answer.** $S_4$ has $11$ classes of subgroups:

| representative $H$ | order of $H$ | normaliser $N_{S_4}(H)$ | its order | class size |
|---|---|---|---|---|
| $\lbrace e \rbrace$ | $1$ | $S_4$ | $24$ | $1$ |
| $\langle (1\,2) \rangle$ | $2$ | $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ | $4$ | $6$ |
| $\langle d_1 \rangle$ | $2$ | stabiliser of $\pi_1$ | $8$ | $3$ |
| $\langle (1\,2\,3) \rangle$ | $3$ | the permutations fixing $4$ | $6$ | $4$ |
| $\langle (1\,2\,3\,4) \rangle$ | $4$ | stabiliser of $\pi_2$ | $8$ | $3$ |
| $V$ | $4$ | $S_4$ | $24$ | $1$ |
| $W$ | $4$ | stabiliser of $\pi_1$ | $8$ | $3$ |
| permutations fixing $4$ | $6$ | itself | $6$ | $4$ |
| stabiliser of $\pi_1$ | $8$ | itself | $8$ | $3$ |
| $A_4$ | $12$ | $S_4$ | $24$ | $1$ |
| $S_4$ | $24$ | $S_4$ | $24$ | $1$ |

The class sizes add up to $1 + 6 + 3 + 4 + 3 + 1 + 3 + 4 + 3 + 1 + 1 = 30$. $A_4$ has $5$ classes of subgroups: $\lbrace e \rbrace$, $V$ and $A_4$ alone; the three subgroups of order $2$, one class, normaliser $V$ (index $3$); the four subgroups of order $3$, one class, each its own normaliser (index $4$).

*Method.* Conjugation by $g$ relabels the elements of $H$ ([[grp.permutations.conjugation-relabels]]), so conjugate subgroups contain elements of the same cycle types; and $S_4$ acts by conjugation on its subgroups, with the stabiliser of $H$ equal to $N_{S_4}(H)$, so the class of $H$ has $[S_4 : N_{S_4}(H)]$ members ([[grp.cosets.normaliser]], [[grp.actions.orbit-stabiliser]]).

*Classes.* Subgroups generated by elements of one cycle type are conjugate, since the generators are; this gives the classes of $\langle (1\,2) \rangle$ (six), $\langle d_1 \rangle$ (three), $\langle (1\,2\,3) \rangle$ (four) and $\langle (1\,2\,3\,4) \rangle$ (three). The three subgroups of the form $W$ are conjugate, since a relabelling carries any pairing to any other; so are the four point stabilisers and the three pairing stabilisers. $V$, $A_4$ and $S_4$ are normal. Different rows contain different cycle types or have different orders, so they are not conjugate.

*Normalisers.* Each is found directly, from what conjugation does to the elements of $H$; the class sizes above are not used. Two facts do most of the work. First, by the pair, $\sigma d_i \sigma^{-1} = d_i$ exactly when $\sigma$ fixes $\pi_i$. Second, conjugation carries stabilisers to stabilisers: $h$ fixes a point $k$ exactly when $g h g^{-1}$ fixes $g(k)$, and $h$ fixes a pairing $\pi$ exactly when $g h g^{-1}$ fixes $g \cdot \pi$, so $g \operatorname{Stab}(k) g^{-1} = \operatorname{Stab}(g(k))$ and $g \operatorname{Stab}(\pi) g^{-1} = \operatorname{Stab}(g \cdot \pi)$.

- $\langle (1\,2) \rangle$: $g$ normalises it exactly when $g (1\,2) g^{-1} = (g(1)\,g(2))$ is $(1\,2)$, that is, when $g$ maps the set with elements $1, 2$ to itself. These are $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$: the four elements of $W$. Index $24/4 = 6$.
- $\langle d_1 \rangle = \lbrace e, d_1 \rbrace$: $g$ normalises it exactly when $g d_1 g^{-1} = d_1$, that is, when $g$ fixes $\pi_1$. Normaliser: the stabiliser of $\pi_1$, of order $8$ (it is $V \cup (1\,2)V$, by the table of [[grp.permutations.eg-cosets-of-v-in-s4]]). Index $3$.
- $\langle (1\,2\,3) \rangle$: $g$ normalises it exactly when $(g(1)\,g(2)\,g(3))$ is $(1\,2\,3)$ or $(1\,3\,2)$, that is, when $g$ maps the set with elements $1, 2, 3$ to itself, which is when $g(4) = 4$. Normaliser: the stabiliser of $4$, of order $6$. Index $4$.
- $\langle (1\,2\,3\,4) \rangle = \lbrace e, (1\,2\,3\,4), d_2, (1\,4\,3\,2) \rbrace$: if $g$ normalises it, then $g d_2 g^{-1}$ is an element of order $2$ in it, and $d_2$ is the only one; so $g d_2 g^{-1} = d_2$ and $g$ fixes $\pi_2$. Conversely, the stabiliser of $\pi_2$ is $V \cup (1\,3)V$, the subgroup generated by $V$ and $(1\,3)$, and conjugating $(1\,2\,3\,4)$ by $d_1, d_2, d_3$ and by $(1\,3)$ relabels it as $(2\,1\,4\,3)$, $(3\,4\,1\,2)$, $(4\,3\,2\,1)$ and $(3\,2\,1\,4)$, each equal to $(1\,2\,3\,4)$ or its inverse $(1\,4\,3\,2)$; so these generators normalise the subgroup, and so does the subgroup they generate. Normaliser: the stabiliser of $\pi_2$. Index $3$.
- $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$: its only transpositions are $(1\,2)$ and $(3\,4)$, and conjugation carries transpositions to transpositions. So if $g$ normalises $W$, it permutes $(1\,2)$ and $(3\,4)$, so it permutes the sets with elements $1, 2$ and $3, 4$, and fixes $\pi_1$. Conversely if $g$ fixes $\pi_1$, then $(g(1)\,g(2))$ and $(g(3)\,g(4))$ are $(1\,2)$ and $(3\,4)$ in some order, so $g W g^{-1}$ contains $e$, $(1\,2)$, $(3\,4)$ and their product: it is $W$. Normaliser: the stabiliser of $\pi_1$. Index $3$.
- The stabiliser of $4$: by the second fact, $g$ normalises it exactly when $\operatorname{Stab}(g(4)) = \operatorname{Stab}(4)$. Different points have different stabilisers: for $j \ne 4$, $\operatorname{Stab}(j)$ contains a transposition moving $4$. So $g(4) = 4$, and the normaliser is the stabiliser of $4$ itself. Index $4$.
- The stabiliser of $\pi_1$: likewise $g$ normalises it exactly when $\operatorname{Stab}(g \cdot \pi_1) = \operatorname{Stab}(\pi_1)$. Different pairings have different stabilisers: by the table of [[grp.permutations.eg-cosets-of-v-in-s4]], $(1\,2)$ fixes $\pi_1$ only, $(1\,3)$ fixes $\pi_2$ only and $(2\,3)$ fixes $\pi_3$ only. So $g$ fixes $\pi_1$, and the normaliser is the stabiliser of $\pi_1$ itself. Index $3$.
- $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$ are normal, so each has normaliser $S_4$, index $1$.

In every row the index of the normaliser equals the size of the class found above, as the orbit–stabiliser theorem requires.

*$A_4$.* $d_1, d_2, d_3$ are conjugate in $A_4$ ([[grp.permutations.eg-class-splitting-a4]]), so $\langle d_1 \rangle, \langle d_2 \rangle, \langle d_3 \rangle$ form one class of size $3$. Directly, $N_{A_4}(\langle d_1 \rangle)$ is the set of elements of $A_4$ that fix $\pi_1$, that is, $A_4 \cap (V \cup (1\,2)V)$; the four elements of $(1\,2)V$ are odd, so this is $V$, of index $3$. The four subgroups of order $3$ are the even permutations fixing one point ([[grp.permutations.subgroups-of-a4]]), and conjugation by an element of $V$ moves that point to any other ([[grp.permutations.klein-four-in-s4]]); so they form one class of size $4$. Directly, an element $g$ of $A_4$ normalises $\langle (1\,2\,3) \rangle$ exactly when $g(4) = 4$, as in $S_4$, so the normaliser is the set of even permutations fixing $4$, which is $\langle (1\,2\,3) \rangle$ itself, of index $4$. The other three subgroups are $\lbrace e \rbrace$, $V$ and $A_4$, normal in $A_4$, each a class of size $1$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.conjugate-by-relabelling]].

**Where else.** The number of conjugates of a subgroup as the index of its normaliser counts the Sylow subgroups in [[grp.sylow.counting]]; the subgroups of order $8$ here are the Sylow $2$-subgroups of $S_4$ ([[grp.zoo.s4-sylow-subgroups]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Prove that $S_4$ has exactly three subgroups of order $8$, that they are the stabilisers of the three pairings, and that the intersection of the three is $V$.

<details>
<summary>Solution</summary>

*Every subgroup of order $8$ contains $V$.* Let $P \le S_4$ with $|P| = 8$. Since $8$ does not divide $12$, $P \not\subseteq A_4$. $A_4$ is normal, so $P A_4$ is a subgroup ([[grp.cosets.product-is-subgroup]]) strictly containing $A_4$, hence equal to $S_4$; by the product formula ([[grp.cosets.product-formula]]), $|P \cap A_4| = 8 \cdot 12 / 24 = 4$. The only subgroup of order $4$ of $A_4$ is $V$ ([[grp.permutations.subgroups-of-a4]]). So $V = P \cap A_4 \le P$.

*It is a pairing stabiliser.* Let $\varphi : S_4 \to \operatorname{Sym}(\Pi)$ be the action on the pairings, onto, with kernel $V$ ([[grp.permutations.s4-modulo-v4]]). By the correspondence theorem ([[grp.homs.correspondence]]), $\varphi(P)$ is a subgroup of order $8/4 = 2$ of $\operatorname{Sym}(\Pi)$, so it is generated by a transposition of two pairings and fixes the third, say $\pi$. So every element of $P$ fixes $\pi$: $P$ is contained in the stabiliser of $\pi$. That stabiliser has order $24/3 = 8$, since $S_4$ moves $\pi$ to each of the three pairings ([[grp.actions.orbit-stabiliser]]). So $P$ equals it.

*There are three, and they meet in $V$.* Conversely each of the three stabilisers has order $8$. They are different: the stabiliser of $\pi_1$ contains $(1\,2)$, which moves $\pi_2$ and $\pi_3$, so it is not the stabiliser of $\pi_2$ or of $\pi_3$; likewise for the others. An element lies in all three exactly when it fixes every pairing, that is, when it lies in the kernel of $\varphi$, which is $V$. $\blacksquare$

The three subgroups are conjugate, since the pairings form one orbit and stabilisers along an orbit are conjugate. So their intersection is the intersection of all conjugates of any one of them, its core ([[grp.cosets.core]]): $V$ is the core of each subgroup of order $8$, the largest normal subgroup of $S_4$ inside it.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The intersection of the stabilisers of the points of an orbit is the kernel of the action on that orbit, the core of any one stabiliser: [[grp.actions.n-factorial]]. That the three subgroups of order $8$ are conjugate also follows from [[grp.sylow.conjugacy]], since they are the Sylow $2$-subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** For $\sigma \in S_4$ let $c_\sigma : V \to V$ be $c_\sigma(v) = \sigma v \sigma^{-1}$. Prove that $\sigma \mapsto c_\sigma$ is a homomorphism from $S_4$ onto the automorphism group $\operatorname{Aut}(V)$, that $\operatorname{Aut}(V) \cong S_3$, and that the kernel is $V$. Conclude that $S_4/V \cong \operatorname{Aut}(V)$.

<details>
<summary>Solution</summary>

*$c_\sigma$ is an automorphism of $V$.* $V$ is normal ([[grp.permutations.klein-four-in-s4]]), so $c_\sigma$ maps $V$ to $V$. It respects products, $\sigma v w \sigma^{-1} = (\sigma v \sigma^{-1})(\sigma w \sigma^{-1})$, and it has inverse $c_{\sigma^{-1}}$. So $c_\sigma \in \operatorname{Aut}(V)$ ([[grp.homs.automorphism-group]]). Also $c_{\sigma\tau}(v) = \sigma\tau v \tau^{-1}\sigma^{-1} = c_\sigma(c_\tau(v))$, so $\sigma \mapsto c_\sigma$ is a homomorphism.

*$\operatorname{Aut}(V) \cong S_3$.* An automorphism fixes $e$ and permutes the three elements $d_1, d_2, d_3$ of order $2$, and it is determined by that permutation. Conversely every permutation $\alpha$ of $\lbrace d_1, d_2, d_3 \rbrace$, extended by $\alpha(e) = e$, is an automorphism: the multiplication of $V$ is described by "$d_i^2 = e$, and the product of two different $d_i$ is the third" ([[grp.permutations.klein-four-in-s4]]), a rule that does not change when the three are renamed. So $\operatorname{Aut}(V)$ is the symmetric group of $\lbrace d_1, d_2, d_3 \rbrace$, of order $6$.

*Onto.* $c_{(1\,2)}$ fixes $d_1$ and swaps $d_2, d_3$, an element of order $2$; $c_{(1\,2\,3)}$ sends $d_1 \mapsto d_3 \mapsto d_2 \mapsto d_1$, an element of order $3$ (the pair, Case 2). The image is a subgroup of a group of order $6$ whose order is divisible by $2$ and $3$, so it is all of $\operatorname{Aut}(V)$.

*Kernel.* By the first isomorphism theorem the kernel has order $24/6 = 4$. It contains $V$, since $V$ is abelian and so each $v \in V$ commutes with every element of $V$. So the kernel is $V$, which is therefore the centraliser of $V$ in $S_4$, and $S_4 / V \cong \operatorname{Aut}(V) \cong S_3$ ([[grp.homs.first-isomorphism]]). $\blacksquare$

This is the action of the pair, Case 2, written as a map into $\operatorname{Aut}(V)$, and the homomorphism is the same as $\varphi$ of [[grp.permutations.s4-modulo-v4]] once $\pi_i$ is matched with $d_i$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** Conjugation into $\operatorname{Aut}(N)$ with kernel the centraliser is the general [[grp.homs.automorphism-group]] fact behind $N_G(H)/C_G(H)$ embedding in $\operatorname{Aut}(H)$; that $\operatorname{Aut}(A_4) \cong S_4$, by conjugation in $S_4$, is [[grp.zoo.a4-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** The groups of order $12$ are $C_{12}$, $C_6 \times C_2$, $A_4$, the dihedral group $D_6$ of the twelve symmetries of a regular hexagon, and the dicyclic group $\mathrm{Dic}_3$, whose elements are $a^i x^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$, where $a$ has order $6$, $x^2 = a^3$ and $x a x^{-1} = a^{-1}$ ([[grp.classification.order-12]], [[grp.zoo.dic3]]). For each, count the elements of each order. Which of the counts tell $A_4$ apart from all the others?

<details>
<summary>Solution</summary>

**Answer.**

| group | order 1 | order 2 | order 3 | order 4 | order 6 | order 12 |
|---|---|---|---|---|---|---|
| $C_{12}$ | $1$ | $1$ | $2$ | $2$ | $2$ | $4$ |
| $C_6 \times C_2$ | $1$ | $3$ | $2$ | $0$ | $6$ | $0$ |
| $D_6$ | $1$ | $7$ | $2$ | $0$ | $2$ | $0$ |
| $\mathrm{Dic}_3$ | $1$ | $1$ | $2$ | $6$ | $2$ | $0$ |
| $A_4$ | $1$ | $3$ | $8$ | $0$ | $0$ | $0$ |

$A_4$ alone has $8$ elements of order $3$, and alone has no element of order $6$.

- *$C_{12}$.* A cyclic group of order $12$ has $\phi(d)$ elements of order $d$ for each $d$ dividing $12$: $\phi(1), \phi(2), \phi(3), \phi(4), \phi(6), \phi(12) = 1, 1, 2, 2, 2, 4$.
- *$C_6 \times C_2$.* The order of $(u, w)$ is the least common multiple of the orders. Elements with $(u, w)^2 = e$: $u \in \lbrace e, u_3 \rbrace$ where $u_3$ is the element of order $2$ in $C_6$, and $w$ either element of $C_2$, so $4$, of which $3$ have order $2$. Elements of order $3$: $u$ of order $3$ and $w = e$: $2$. The remaining $12 - 1 - 3 - 2 = 6$ have order $6$.
- *$D_6$.* The rotations form a cyclic group of order $6$ (orders $1, 2, 3, 3, 6, 6$), and the six reflections have order $2$: $1 + 6 = 7$ of order $2$.
- *$\mathrm{Dic}_3$.* The powers of $a$ have orders as in $C_6$. For the others, $(a^i x)^2 = a^i (x a^i x^{-1}) x^2 = a^i a^{-i} a^3 = a^3$, which has order $2$, so each $a^i x$ has order $4$: six of them.
- *$A_4$.* The identity, three products of two disjoint transpositions (order $2$), eight $3$-cycles (order $3$) ([[grp.permutations.order-from-cycle-type]]).

Each row adds up to $12$. Since the five rows are different, the count of elements of each order also shows that the five groups are pairwise non-isomorphic.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same table is [[grp.zoo.eg-order-statistics-of-order-12]], and its use to separate the five groups is [[grp.classification.order-12-five-distinct]]; the count of elements of each order in $S_4$ and $S_5$ is [[grp.permutations.eg-order-census-s4-s5]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.s4-and-a4.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** Call a finite group *full* if it has a subgroup of every order that divides its order.

(a) Show that every group of order less than $12$ is full.
(b) Which of the divisors of $24$ are orders of subgroups of $S_4$? Which divisors of $12$ are orders of subgroups of $A_4$?
(c) Which of the five groups of order $12$ (Exercise 15) are full?
(d) The failure of $A_4$ is the lack of a subgroup of index $2$. Find a condition on $|G|$ that guarantees a subgroup of index $2$, test it on $12$, and say what $A_4$ shows about weakening it.

<details>
<summary>Solution</summary>

(a) Let $|G| = n < 12$. If $n$ is $1$ or a prime power ($2, 3, 4, 5, 7, 8, 9, 11$), $G$ has a subgroup of each order dividing $n$ ([[grp.pgroups.subgroups-of-every-order]]). The remaining orders are $6 = 2 \cdot 3$ and $10 = 2 \cdot 5$. For $n = 2p$ with $p$ an odd prime, the divisors are $1, 2, p, 2p$; Cauchy's theorem ([[grp.actions.cauchy]]) gives elements of orders $2$ and $p$, which generate subgroups of those orders, and $\lbrace e \rbrace$ and $G$ supply the rest. So every group of order less than $12$ is full.

(b) $S_4$ has subgroups of every order dividing $24$: $1, 2, 3, 4, 6, 8, 12, 24$ ([[grp.permutations.eg-subgroups-of-s4-by-order]]). $A_4$ has subgroups of orders $1, 2, 3, 4, 12$ and none of order $6$ ([[grp.permutations.subgroups-of-a4]]). So a full group can have a subgroup that is not full.

(c) Four of the five are full. Each has subgroups of orders $1$ and $12$, of orders $2$ and $3$ by Cauchy's theorem, and of order $4$: $\langle g^3 \rangle$ in $C_{12}$, for a generator $g$; $\lbrace e, u_3 \rbrace \times C_2$ in $C_6 \times C_2$, where $u_3$ is the element of order $2$ of $C_6$; $\lbrace e, r^3, s, r^3 s \rbrace$ in $D_6$, where $r$ is a rotation of order $6$ and $s$ a reflection ($r^3$ is central, and $s \cdot r^3 s = r^{-3} = r^3$); and $\langle x \rangle = \lbrace e, x, a^3, a^3 x \rbrace$ in $\mathrm{Dic}_3$, since $x^2 = a^3$ has order $2$. For order $6$: $C_{12}$ has $\langle g^2 \rangle$ for a generator $g$; $C_6 \times C_2$ has $C_6 \times \lbrace e \rbrace$; $D_6$ has its rotations; $\mathrm{Dic}_3$ has $\langle a \rangle$. $A_4$ has none. So $A_4$ is the only group of order $12$ that is not full, and with (a) it is a smallest group that is not full.

(d) *Condition.* If $|G| = 2m$ with $m$ odd, then $G$ has a subgroup of index $2$: Cauchy's theorem gives an element of order $2$, and [[grp.permutations.order-twice-odd]], in its case of order twice an odd number, gives the subgroup, consisting of the $g$ whose left multiplication is an even permutation of $G$. *Test.* $12 = 4 \cdot 3$ is not of this form, so the condition does not apply to $A_4$, consistent with its having no subgroup of index $2$. *What $A_4$ shows.* "$m$ odd" cannot be weakened to "$|G|$ even", nor to "$|G| = 4m$ with $m$ odd": $A_4$ has order $4 \cdot 3$.

*What else a reader might find.* Fullness is not inherited by subgroups, by (b), and not by order alone: $S_4$ is full and the group $SL_2(\mathbb{F}_3)$ of $2 \times 2$ matrices of determinant $1$ over the field with three elements, also of order $24$, is not. Its elements are $1$ of order $1$, the matrix $-I$ of order $2$, $6$ of order $4$, $8$ of order $3$ and $8$ of order $6$. A subgroup of index $2$ would contain every square, hence $-I$ (the square of each element of order $4$) and the $8$ elements of order $3$ (each is the square of its own square); and with $x$ and $-I$ it contains $-x$, and for $x$ of order $3$ the elements $-x$ are the $8$ elements of order $6$. That is $1 + 1 + 8 + 8 = 18 > 12$ elements. A reader might also find that every finite abelian group is full ([[grp.abelian.converse-of-lagrange]]).

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.ask-for-the-converse]].

**Where else.** The full groups are studied as [[grp.abelian.clt-groups]]; the converse of Lagrange for $p$-groups is [[grp.pgroups.subgroups-of-every-order]], and its failure in general is [[grp.cosets.false-converse-of-lagrange]].

</details>

## Techniques in this lesson

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes whose sizes add up to a divisor of the order.** Proof A of [[grp.permutations.normal-subgroups-of-s4]], Proof B of [[grp.permutations.a4-no-subgroup-of-order-6]], and Exercise 4. Exercise 8 shows the move applied to a subgroup that is not normal, which it does not cover. Where else: [[grp.permutations.a5-simple]]; [[grp.cosets.eg-normal-subgroups-of-s4]]; [[grp.zoo.a4-normal-subgroups]].

**[[tech.catch-one-generator-and-conjugate]]: one element of a generating class forces the whole subgroup.** Proof B of [[grp.permutations.normal-subgroups-of-s4]]: a transposition forces $S_4$, a $3$-cycle forces $A_4$. Where else: [[grp.permutations.a5-simple]] and [[grp.permutations.an-simple]], through $3$-cycles.

**[[tech.build-a-set-to-act-on]]: choose a set whose stabilisers or kernel are what is wanted.** The three pairings, in the pair, in Proof B of [[grp.permutations.klein-four-in-s4]] and in Proof A of [[grp.permutations.s4-modulo-v4]]. Where else: [[grp.zoo.s4-cube]] (the four long diagonals of a cube); [[grp.actions.cauchy]] (tuples with product $e$).

**[[tech.show-normal-as-a-kernel]]: a kernel is normal.** Proof B of [[grp.permutations.klein-four-in-s4]]. Where else: [[grp.permutations.alternating-group]], as the kernel of the sign; [[grp.actions.n-factorial]].

**[[tech.identify-a-quotient-by-a-surjection]]: name a quotient by a homomorphism onto a known group.** Proof A of [[grp.permutations.s4-modulo-v4]] and Exercise 14. Where else: [[grp.homs.first-isomorphism]]; [[grp.zoo.s4-quotient-by-v4]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it only in $e$, with orders multiplying to the order of the group.** Proof B of [[grp.permutations.s4-modulo-v4]]. Where else: [[grp.zoo.eg-s4-semidirect]]; [[grp.cosets.factorisation-criterion]].

**[[tech.distinguish-by-an-invariant]]: compute something isomorphisms preserve.** Proof D of [[grp.permutations.a4-no-subgroup-of-order-6]] (element orders and commuting), Exercise 15. Where else: [[grp.classification.order-12-five-distinct]]; [[grp.permutations.false-every-klein-four-in-s4-is-normal]] runs the other way, a property that isomorphisms do not see.

**[[tech.conjugate-by-relabelling]]: conjugate by applying the conjugator to the entries.** The pair, the witnesses to the false statements, Exercises 2, 5(c), 9 and 12. Where else: [[grp.permutations.conjugation-relabels]]; [[grp.permutations.class-splitting-in-an]].

**[[tech.check-on-generators]]: test a subgroup property on generators.** Exercise 2(a): the normaliser of $V$ contains $(1\,2)$ and $(1\,2\,3\,4)$. Where else: [[grp.cosets.normality-on-generators]].

**[[tech.combine-all-conjugates]]: the smallest normal subgroup containing a set is generated by its conjugates.** Exercise 3. Where else: [[grp.cosets.normal-closure]]; [[grp.cosets.core]], the dual move, in Exercise 13.

**[[tech.count-by-successive-choices]]: build the object a choice at a time.** Exercise 1. Where else: [[grp.permutations.count-by-cycle-type]]; [[grp.permutations.order-of-sn]].

**[[tech.compare-sizes-to-force-equality]]: an inclusion of finite sets of equal size is an equality.** Exercise 7, Exercise 13, Proof B of [[grp.permutations.s4-modulo-v4]] and the case of order $4$ in [[grp.permutations.subgroups-of-a4]]. Where else: [[grp.permutations.unique-subgroup-of-index-two]].

**[[tech.lift-from-a-quotient]]: solve in $G/N$ and take preimages.** Exercises 6 and 13. Where else: [[grp.homs.correspondence]].

**[[tech.list-the-possible-kernels]]: a homomorphism has one of the normal subgroups as kernel.** Exercise 11. Where else: [[grp.permutations.sign-is-unique]]; [[grp.permutations.false-sn-maps-onto-s-n-minus-1]] uses it too, against the list for $S_5$.

**[[tech.act-by-conjugation-on-subgroups]]: the conjugates of a subgroup are counted by the index of its normaliser.** Exercise 12. Where else: [[grp.sylow.counting]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation maps the group into $\operatorname{Aut}(N)$ with kernel the centraliser.** Exercise 14. Where else: [[grp.zoo.a4-automorphisms]].

**[[tech.count-elements-by-order]]: sort the elements by their orders.** Exercise 15. Where else: [[grp.permutations.eg-order-census-s4-s5]].

**[[tech.search-the-small-groups-first]] and [[tech.ask-for-the-converse]].** Exercise 16 asks for the converse of Lagrange's theorem and tests it on every group of order up to $12$. Where else: [[grp.cosets.false-converse-of-lagrange]]; [[grp.abelian.converse-of-lagrange]].

Two moves in this lesson have no registered technique. *A subgroup of index $2$ contains every square* (Proof A of [[grp.permutations.a4-no-subgroup-of-order-6]], the false statement about groups of even order, Exercise 16(d)); and *intersect two normal subgroups and count* (Proof C, Exercises 10 and 13, which intersect with $A_4$). Exercises 8 and 10 use no registered technique and say what they use instead.

## Connections

- **What the lesson uses.** The class sizes of $S_4$ ([[grp.permutations.eg-conjugacy-classes-of-s4]]) and of $A_4$ ([[grp.permutations.eg-class-splitting-a4]]), where the eight $3$-cycles split into two classes of $A_4$; the generators of $S_4$ and $A_4$ ([[grp.permutations.generators-of-sn]], [[grp.permutations.an-generated-by-3-cycles]]); and from other clusters the description of normal subgroups by classes ([[grp.cosets.normal-union-of-classes]]), the index-two facts ([[grp.cosets.index-two-normal]], [[grp.cosets.index-two-contains-squares]]), the product formula and the first isomorphism theorem.
- **What uses it.** [[grp.cosets.false-converse-of-lagrange]] takes its witness from [[grp.permutations.a4-no-subgroup-of-order-6]]. Composition series of $S_4$, through the chain $\lbrace e \rbrace < V < A_4 < S_4$, and the solvability of $S_4$ start from [[grp.permutations.normal-subgroups-of-s4]]. The next lesson, [[grp.permutations.a5-simple]], runs the same arithmetic of class sizes for $A_5$ and finds nothing.
- **What it contrasts with.** For $n \ge 5$ the normal subgroups of $S_n$ are $\lbrace e \rbrace$, $A_n$ and $S_n$, as a later lesson shows ([[grp.permutations.normal-subgroups-of-sn]]); $S_4$ has the extra $V$, which is why $S_4$ maps onto $S_3$ and $S_5$ does not map onto $S_4$ ([[grp.permutations.false-sn-maps-onto-s-n-minus-1]]). $A_4$ is not simple while $A_5$ is ([[grp.permutations.a5-simple]]). Every prime divisor of a group's order is the order of a subgroup ([[grp.actions.cauchy]]), but the composite divisor $6$ of $12$ is not, in $A_4$.
- **The same results elsewhere.** The data sheets of $A_4$ and $S_4$ in the zoo cluster contain the same facts with some of the same proofs: [[grp.zoo.a4-subgroup-lattice]], [[grp.zoo.a4-normal-subgroups]], [[grp.zoo.s4-quotient-by-v4]], [[grp.zoo.s4-normal-series]], [[grp.zoo.s4-subgroups]]. This lesson proves them from the permutation side, with several proofs each, and is the one the permutations route relies on.
- **What it is easily confused with.** Normality is not an isomorphism invariant ([[grp.permutations.false-every-klein-four-in-s4-is-normal]]) and not transitive ([[grp.permutations.false-normal-in-normal-in-a4]]); a union of classes of a good size need not be a subgroup ([[grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup]]); a group of even order need not have a subgroup of index $2$ ([[grp.permutations.false-even-order-has-index-two-subgroup]]).

## Check record

**Attack.** This lesson has not been attacked. No unit is marked `attacked` and none is disputed.

**Script.** `checks/s4_a4.py` builds $S_4$, $A_4$ and $S_5$ as permutations composed right to left, lists every subgroup of $S_4$ and of $A_4$ by closing sets of generators, and asserts the concrete claims of the units marked `script`: the two tables of the pair and the kernel $V$; the multiplication, normality, evenness and point action of $V$; the lists of normal subgroups of $S_4$ and $A_4$, the class sizes and the sums of class sizes used in Proof A, and that $V$ is normal in $A_4$ and neither trivial nor all of $A_4$; the homomorphism to the symmetric group of the pairings, its kernel, the complement $S$ and the unique factorisation $vs$, and $A_4/V$ of order $3$; that $A_4$ has no subgroup of order $6$, that every $3$-cycle is the square of its inverse, and the class-size sums of Proof B; the ten subgroups of $A_4$ and which are normal; the six cosets of $V$ with their elements and actions; the thirty subgroups of $S_4$ by order and description; the witnesses of four false statements (the subgroup $W$, the chain through $\langle d_1 \rangle$, the $24$ conjugate $5$-cycles and the $5$-cycles as the only elements of order $5$ in $S_5$, the set of $40$ elements of $S_5$ and the product $(2\,4\,5)$); and the answers to Exercises 1 to 8 and 10 to 15, including the count of homomorphisms by brute force, the classes of subgroups with their normalisers, the three subgroups of order $8$, conjugation onto $\operatorname{Aut}(V)$, the element orders of models of the five groups of order $12$, and the element orders of $SL_2(\mathbb{F}_3)$ quoted in Exercise 16. The statements of the theorem on unions of classes, of the false statement about groups of even order, the proofs marked `none`, and Exercises 9 and 16 contain general arguments that no script checks.
