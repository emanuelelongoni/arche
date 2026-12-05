---
id: lesson.grp.zoo.a5-and-s5
title: The groups A_5 and S_5
cluster: grp.zoo
state: draft
assumes:
  - id: grp.permutations.cycle-decomposition
    reason: Proof A of the theorem on the classes of S_5 sorts the permutations of five points by the lengths of their disjoint cycles.
  - id: grp.permutations.order-from-cycle-type
    reason: The theorems on classes read the order of each element off its cycle type as a least common multiple; so do Exercises 3 and 15.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Proof A of the theorem on the classes of S_5 identifies the classes with the seven cycle types; both proofs on the classes of A_5 start from the classes of S_5.
  - id: grp.permutations.conjugation-relabels
    reason: Every centraliser in the lesson is found with the rule that conjugating a cycle by s applies s to its entries; so are the conjugators between 5-cycles and the computations in Proof B on the normal subgroups of A_5.
  - id: grp.permutations.sign
    reason: A_5 is the kernel of the sign on S_5; the proof on the normal subgroups of S_5 restricts the sign to a normal subgroup.
  - id: grp.permutations.alternating-group
    reason: The data sheets use that A_5 is a normal subgroup of S_5 of index 2 and order 60.
  - id: grp.permutations.sign-of-a-cycle
    reason: The theorem on the classes of S_5 sorts the cycle types into even and odd ones, using that a cycle of length k has sign (-1)^(k-1).
  - id: grp.permutations.splitting-by-centraliser
    reason: Proof B on the classes of A_5 decides which classes of S_5 split in A_5 by looking for an odd permutation in a centraliser.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: Proof B on the normal subgroups of A_5 ends by catching all 3-cycles, which generate A_5; Exercise 10 ends the same way.
  - id: grp.permutations.generators-of-sn
    reason: The data sheet of S_5 quotes that (1 2) and (1 2 3 4 5) generate S_5.
  - id: grp.permutations.aut-of-sn
    reason: The data sheet of S_5 quotes that every automorphism of S_5 is inner.
  - id: grp.actions.orbit-stabiliser
    reason: Class sizes are computed as indices of centralisers (Proof B on S_5, Proof A on A_5); the order of the rotation group of the icosahedron is computed from the vertices; orbit sizes divide the group order in the proof on subgroups of order 12.
  - id: grp.actions.stabilisers-conjugate
    reason: The proof on the automorphisms of A_5 uses that conjugating the stabiliser of i by s gives the stabiliser of s(i).
  - id: grp.actions.n-factorial
    reason: Proof A on the missing orders sends A_5 to S_4, S_3 or S_2 by its action on the cosets of a supposed subgroup, with kernel inside that subgroup; Exercises 11 and 12 do the same.
  - id: grp.actions.class-equation
    reason: The theorems on classes state the class equations 60 = 1 + 15 + 20 + 12 + 12 and 120 = 1 + 10 + 15 + 20 + 20 + 30 + 24.
  - id: grp.actions.cauchy
    reason: The proof of the list of subgroups of A_5 finds an element of order 3 in a subgroup of order 6 and one of order 5 in a subgroup of order 10.
  - id: grp.cosets.lagrange
    reason: The order of a normal subgroup divides the order of the group (the pair, Proof A on the normal subgroups of A_5); the list of subgroups runs over the divisors of 60.
  - id: grp.cosets.index-two-normal
    reason: A subgroup of order 30 of A_5 would be normal; in the list of subgroups, the subgroup of order 3 (or 5) of a subgroup of order 6 (or 10) is normal in it.
  - id: grp.cosets.normal-union-of-classes
    reason: The pair and Proof A on the normal subgroups of A_5 use that a normal subgroup is a union of conjugacy classes.
  - id: grp.cosets.normaliser
    reason: The list of subgroups identifies the subgroups of orders 6 and 10 as normalisers, and the subgroups of order 20 of S_5 likewise.
  - id: grp.cosets.centraliser
    reason: The theorems on classes give the centraliser of each class representative.
  - id: grp.zoo.index-two-subgroup-contains-squares
    reason: Proof B on the missing orders, and Exercise 5, use that a subgroup of index 2 contains every square.
  - id: grp.sylow.counting
    reason: Proof B on the missing orders and the proof on the subgroups of order 20 of S_5 use that the number of subgroups of order 5 in a group of order 20 divides 4 and is 1 modulo 5.
  - id: grp.sylow.order-pq
    reason: Proof B on the missing orders uses that a group of order 15 is cyclic.
  - id: grp.homs.injective-iff-trivial-kernel
    reason: The proof on the normal subgroups of S_5 restricts the sign to a normal subgroup N meeting A_5 trivially, and concludes that N has at most two elements.
  - id: grp.homs.simple-group
    reason: The theorem on the normal subgroups of A_5 says that A_5 is simple in the sense defined there.
  - id: grp.homs.conjugation-automorphism
    reason: The theorem on the automorphisms of A_5 is about the automorphisms of A_5 given by conjugation by elements of S_5.
  - id: grp.solvable.derived-subgroup
    reason: The derived subgroups of A_5 and S_5 are found using that the derived subgroup is a normal subgroup, contained in every normal subgroup with abelian quotient.
  - id: grp.solvable.solvable-group
    reason: The example on series and the false statement on proper subgroups use the definition of a solvable group.
  - id: grp.sylow.no-simple-below-60
    reason: The data sheet of A_5 quotes that no non-abelian simple group has order below 60.
  - id: grp.zoo.a4
    reason: The pair starts from the class sizes of A_4; the subgroups of order 12 of A_5 are copies of A_4.
  - id: grp.zoo.a4-normal-subgroups
    reason: The pair uses that V is normal in A_4.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The proof of the list of subgroups shows a subgroup of order 6 of A_5 is maximal, using that A_4 has no subgroup of order 6.
  - id: grp.zoo.dn
    reason: The subgroups of order 10 of A_5 are identified with D_5, the symmetry group of a regular pentagon.
  - id: grp.zoo.s3
    reason: The subgroups of order 6 of A_5 are identified with S_3.
  - id: grp.zoo.v4
    reason: The subgroups of order 4 of A_5 are Klein four-groups.
techniques: [tech.count-by-successive-choices, tech.act-by-conjugation-on-elements, tech.conjugate-by-relabelling, tech.build-normal-subgroups-from-classes, tech.commutate-to-shrink-support, tech.catch-one-generator-and-conjugate, tech.reach-a-known-generating-set, tech.act-on-cosets, tech.compare-the-order-with-n-factorial, tech.narrow-the-sylow-count, tech.count-elements-by-order, tech.orbit-sizes-divide-the-order, tech.compute-order-by-orbit-and-stabiliser, tech.build-a-set-to-act-on, tech.identify-by-a-faithful-action-and-order, tech.act-by-conjugation-on-subgroups, tech.list-the-possible-kernels, tech.pin-down-a-map-by-generator-images]
connections:
  - from: grp.zoo.a5-normal-subgroups
    rel: equivalent-to
    to: grp.permutations.a5-simple
    reason: Both say that the only normal subgroups of A_5 are 1 and A_5. This lesson proves it twice, from class sizes and by catching a 3-cycle; the permutations cluster owns the statement and its general form for n at least 5.
  - from: grp.zoo.a5-normal-subgroups
    rel: contrasts-with
    to: grp.zoo.a4-normal-subgroups
    reason: The same test on class sizes (a union of classes containing the identity, of size dividing the order) leaves the candidate 1 + 3 = 4 in A_4, which is the normal subgroup V, and leaves no candidate between 1 and 60 in A_5.
  - from: grp.zoo.a5-classes
    rel: specialises
    to: grp.permutations.class-splitting-in-an
    reason: The cycle type 5 has distinct odd parts and splits into two classes of 12; the types 3+1+1 and 2+2+1 do not have distinct odd parts and do not split.
  - from: grp.zoo.a5-missing-subgroup-orders
    rel: same-idea-as
    to: grp.permutations.a4-no-subgroup-of-order-6
    reason: In Proof B, a subgroup of order 30 would have index 2 and so contain every square, hence all 44 elements of odd order; a subgroup of order 6 of A_4 would contain all 8 squares of order 3 in the same way.
  - from: grp.zoo.a5-icosahedron
    rel: specialises
    to: grp.linear.finite-subgroups-of-so3
    reason: The rotation group of the icosahedron is the icosahedral group of order 60 in the list of finite rotation groups of space.
  - from: grp.zoo.a5-icosahedron
    rel: same-idea-as
    to: grp.actions.dodecahedron-is-a5
    reason: The dodecahedron with corners at the 20 face centres of the icosahedron has the same rotations, and the five cubes acted on there are the five cubes of the proof here.
  - from: grp.zoo.a5-automorphisms
    rel: same-idea-as
    to: grp.zoo.a4-automorphisms
    reason: In both, an automorphism permutes the point stabilisers (of order 12 in A_5, of order 3 in A_4), which gives a permutation of the points, and conjugation by that permutation agrees with the automorphism.
  - from: grp.zoo.s5-normal-subgroups-and-subgroups
    rel: specialises
    to: grp.permutations.normal-subgroups-of-sn
    reason: It is the case n = 5 of the theorem that the normal subgroups of S_n for n at least 5 are 1, A_n and S_n, proved here by intersecting with A_5.
checks:
  scripts: [checks/a5_s5.py]
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# The groups $A_5$ and $S_5$

Throughout, permutations act on the points $1, 2, 3, 4, 5$ and compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. A *double transposition* is a product of two disjoint transpositions, such as $(1\,2)(3\,4)$. For a permutation group $G$ on the five points and a point $i$, $G_i$ is the stabiliser of $i$ in $G$. $D_n$ is the dihedral group of order $2n$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-class-sums-in-a4-and-a5 check=script -->
**Two groups put through the same test for normal subgroups.**

A normal subgroup is a union of conjugacy classes ([[grp.cosets.normal-union-of-classes]]); it contains the class $\lbrace e \rbrace$ of the identity; and its order divides the order of the group ([[grp.cosets.lagrange]]). So the order of a normal subgroup is $1$ plus a sum of some of the other class sizes, each taken at most once, and it divides the order of the group.

*Case 1: $A_4$, of order $12$.* Its classes have sizes $1, 3, 4, 4$: the identity, the three double transpositions, and the eight $3$-cycles split into two classes of four ([[grp.zoo.a4]]). The possible sums are

| Classes added to $\lbrace e \rbrace$ | none | $3$ | $4$ | $3, 4$ | $4, 4$ | all |
|---|---|---|---|---|---|---|
| Sum | $1$ | $4$ | $5$ | $8$ | $9$ | $12$ |
| Divides $12$? | yes | yes | no | no | no | yes |

The sum $1 + 3 = 4$ passes, and the identity with the three double transpositions is indeed a subgroup, the Klein four-group $V$, normal in $A_4$ ([[grp.zoo.a4-normal-subgroups]]).

*Case 2: $A_5$, of order $60$.* Its classes have sizes $1, 15, 20, 12, 12$ ([[grp.zoo.a5-classes]], proved below). The sixteen ways of adding some of $15, 20, 12, 12$ to $1$ give the sums

$$1,\ 13,\ 16,\ 21,\ 25,\ 28,\ 33,\ 36,\ 40,\ 45,\ 48,\ 60$$

(some arise twice, because two classes have size $12$). The divisors of $60$ are $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. Only $1$ and $60$ lie in both lists.

**Prompt.** What does the test leave in each case, and what can be concluded from what it leaves? Is a sum that passes the test always the order of a normal subgroup?

<details>
<summary>What the two cases share, and where they differ</summary>

In both cases the test passes the two sums that always pass, $1$ (the trivial subgroup) and the order of the group (the whole group). In $A_4$ it passes one more sum, $4$, and that one is realised: $V$ is normal. In $A_5$ it passes nothing else, so $A_5$ has no normal subgroup other than $1$ and $A_5$: it is simple ([[grp.zoo.a5-normal-subgroups]]).

The test is only a necessary condition. A sum that passes need not belong to a subgroup at all: in $S_5$ the identity, the $15$ double transpositions and the $24$ five-cycles make $40$ elements, and $40$ divides $120$, but these $40$ elements do not form a subgroup (Exercise 7). So the test proves simplicity when it leaves nothing, and proves nothing when it leaves something.

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.a5 check=script -->
**Data sheet ($A_5$).** $A_5$ is the group of the $60$ even permutations of $\lbrace 1, 2, 3, 4, 5 \rbrace$, the kernel of the sign homomorphism $S_5 \to \lbrace 1, -1 \rbrace$; it is a normal subgroup of $S_5$ of index $2$ ([[grp.permutations.alternating-group]]). Its non-identity elements are the $15$ double transpositions, the $20$ three-cycles and the $24$ five-cycles. The facts below are proved in the units named.

| Invariant | Value | Where |
|---|---|---|
| Order | $60$ | above |
| Generators | $(1\,2\,3)$ and $(1\,2\,3\,4\,5)$; indeed any element of order $3$ with any element of order $5$ | [[grp.zoo.eg-a5-generated-by-orders-three-and-five]] |
| Classes | five, of sizes $1, 15, 20, 12, 12$; the $5$-cycles split into two classes | [[grp.zoo.a5-classes]] |
| Elements by order | order $1$: one; order $2$: fifteen; order $3$: twenty; order $5$: twenty-four | [[grp.zoo.a5-classes]] |
| Exponent | $30$; no element of order $4$, $6$, $10$, $15$ or $30$ | [[grp.zoo.a5-classes]] |
| Centre | trivial | [[grp.zoo.a5-classes]] |
| Normal subgroups | only $1$ and $A_5$: $A_5$ is simple | [[grp.zoo.a5-normal-subgroups]] |
| Derived subgroup | $A_5$ itself; the abelianisation is trivial | [[grp.zoo.a5-normal-subgroups]] |
| Subgroups | $59$, one conjugacy class for each of the orders $1, 2, 3, 4, 5, 6, 10, 12, 60$; none of order $15$, $20$ or $30$ | [[grp.zoo.a5-subgroups]], [[grp.zoo.a5-missing-subgroup-orders]] |
| Maximal subgroups | five $\cong A_4$ (the point stabilisers), six $\cong D_5$, ten $\cong S_3$ | [[grp.zoo.a5-subgroups]] |
| Sylow subgroups | five of order $4$, each $\cong V_4$; ten of order $3$; six of order $5$ | [[grp.zoo.a5-subgroups]] |
| Automorphisms | conjugation by $S_5$ gives them all: $\mathrm{Aut}(A_5) \cong S_5$, with $\mathrm{Inn}(A_5) \cong A_5$ of index $2$ | [[grp.zoo.a5-automorphisms]] |
| Other models | the rotations of a regular icosahedron, or of a regular dodecahedron; $\mathrm{PSL}_2(\mathbb{F}_5)$ | [[grp.zoo.a5-icosahedron]], [[grp.linear.psl2-f5-is-a5]] |
| Place among simple groups | the smallest non-abelian simple group, and the only simple group of order $60$ up to isomorphism | [[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]] |

<!-- unit: kind=definition id=grp.zoo.s5 check=script -->
**Data sheet ($S_5$).** $S_5$ is the group of the $120$ permutations of $\lbrace 1, 2, 3, 4, 5 \rbrace$. It is generated by $(1\,2)$ and $(1\,2\,3\,4\,5)$ ([[grp.permutations.generators-of-sn]]).

| Invariant | Value | Where |
|---|---|---|
| Order | $120$ | above |
| Classes | seven, one for each cycle type, of sizes $1, 10, 15, 20, 20, 30, 24$ | [[grp.zoo.s5-classes]] |
| Elements by order | order $1$: one; $2$: twenty-five; $3$: twenty; $4$: thirty; $5$: twenty-four; $6$: twenty | [[grp.zoo.s5-classes]] |
| Exponent | $60$ | [[grp.zoo.s5-classes]] |
| Centre | trivial | [[grp.zoo.s5-classes]] |
| Normal subgroups | $1$, $A_5$, $S_5$ | [[grp.zoo.s5-normal-subgroups-and-subgroups]] |
| Derived subgroup, abelianisation | $A_5$, and $S_5 / A_5 \cong C_2$ | [[grp.zoo.s5-normal-subgroups-and-subgroups]] |
| Subgroups of order $20$ | six, the normalisers of the six subgroups of order $5$; each acts transitively on the five points | [[grp.zoo.s5-normal-subgroups-and-subgroups]] |
| Subgroups of order $24$ | five, the point stabilisers, each $\cong S_4$ | Exercise 14 |
| Orders of subgroups | every divisor of $120$ except $15$, $30$ and $40$ | Exercise 12 |
| All subgroups | $156$, in $19$ conjugacy classes; by order $1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120$ there are $1, 25, 10, 35, 6, 30, 15, 6, 15, 6, 5, 1, 1$ | counted by the check script only; not proved in this lesson |
| Maximal subgroups | $A_5$; five of order $24$; six of order $20$; ten of order $12$, the stabilisers of a set of two points | counted by the check script only; not proved in this lesson |
| Sylow subgroups | fifteen of order $8$, ten of order $3$, six of order $5$ | counted by the check script only; the counts of order $3$ and $5$ are those of $A_5$ |
| Automorphisms | all inner: $\mathrm{Aut}(S_5) \cong S_5$ | [[grp.permutations.aut-of-sn]] |

<!-- unit: kind=theorem id=grp.zoo.s5-classes check=script -->
**Theorem (the classes of $S_5$).**

1. The elements of $S_5$ fall into seven cycle types:

| Cycle type | Example | Number | Order | Sign | Centraliser order |
|---|---|---|---|---|---|
| identity | $e$ | $1$ | $1$ | even | $120$ |
| transposition | $(1\,2)$ | $10$ | $2$ | odd | $12$ |
| double transposition | $(1\,2)(3\,4)$ | $15$ | $2$ | even | $8$ |
| $3$-cycle | $(1\,2\,3)$ | $20$ | $3$ | even | $6$ |
| $3$-cycle times a disjoint transposition | $(1\,2\,3)(4\,5)$ | $20$ | $6$ | odd | $6$ |
| $4$-cycle | $(1\,2\,3\,4)$ | $30$ | $4$ | odd | $4$ |
| $5$-cycle | $(1\,2\,3\,4\,5)$ | $24$ | $5$ | even | $5$ |

2. The conjugacy classes of $S_5$ are the seven cycle types, and the class equation reads $120 = 1 + 10 + 15 + 20 + 20 + 30 + 24$.
3. Elements of order $1, 2, 3, 4, 5, 6$ occur $1, 25, 20, 30, 24, 20$ times. The exponent is $60$.
4. The centralisers of the examples are: of $(1\,2)$, the $12$ products $\alpha\beta$ with $\alpha \in \lbrace e, (1\,2) \rbrace$ and $\beta$ a permutation of $\lbrace 3, 4, 5 \rbrace$; of $(1\,2)(3\,4)$, the subgroup of order $8$ generated by $(1\,2)$, $(3\,4)$ and $(1\,3)(2\,4)$; of $(1\,2\,3)$, the subgroup of order $6$ generated by $(1\,2\,3)$ and $(4\,5)$; of $(1\,2\,3)(4\,5)$, of $(1\,2\,3\,4)$ and of $(1\,2\,3\,4\,5)$, the cyclic subgroup that each generates.
5. The centre of $S_5$ is trivial.

<!-- unit: kind=theorem id=grp.zoo.a5-classes check=script -->
**Theorem (the classes of $A_5$).** Let $x = (1\,2\,3\,4\,5)$.

1. $A_5$ has five conjugacy classes: $\lbrace e \rbrace$; the $15$ double transpositions; the $20$ three-cycles; the $12$ five-cycles conjugate in $A_5$ to $x$; and the $12$ five-cycles conjugate in $A_5$ to $x^2 = (1\,3\,5\,2\,4)$. The class equation reads $60 = 1 + 15 + 20 + 12 + 12$.
2. The centralisers in $A_5$ of $(1\,2)(3\,4)$, $(1\,2\,3)$ and $x$ have orders $4$, $3$ and $5$: they are $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $\langle (1\,2\,3) \rangle$ and $\langle x \rangle$.
3. $x$ is conjugate in $A_5$ to $x^{-1} = x^4$ and not to $x^2$ or $x^3$. A permutation $\sigma$ with $\sigma x \sigma^{-1} = x^2$ is odd, for example $(2\,3\,5\,4)$.
4. Elements of order $1, 2, 3, 5$ occur $1, 15, 20, 24$ times; there are no others. The centre of $A_5$ is trivial.

<!-- unit: kind=theorem id=grp.zoo.a5-normal-subgroups check=script -->
**Theorem ($A_5$ is simple).** The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. Consequently:

1. the derived subgroup of $A_5$ is $A_5$;
2. every homomorphism from $A_5$ to a group is injective or sends everything to the identity.

<!-- unit: kind=theorem id=grp.zoo.a5-missing-subgroup-orders check=script -->
**Theorem (three missing orders).** $A_5$ has no subgroup of order $15$, $20$ or $30$, although each of these numbers divides $60$.

<!-- unit: kind=theorem id=grp.zoo.a5-subgroups check=script -->
**Theorem (all subgroups of $A_5$).** $A_5$ has exactly $59$ subgroups, and for each order the subgroups of that order form one conjugacy class:

| Order | Number | Description | Isomorphic to |
|---|---|---|---|
| $1$ | $1$ | $\lbrace e \rbrace$ | trivial |
| $2$ | $15$ | generated by one double transposition | $C_2$ |
| $3$ | $10$ | generated by one $3$-cycle | $C_3$ |
| $4$ | $5$ | for each point $i$, the identity and the three double transpositions fixing $i$ | $V_4$ |
| $5$ | $6$ | generated by one $5$-cycle | $C_5$ |
| $6$ | $10$ | for each $3$-cycle $(a\,b\,c)$, with $d, e$ the other two points: the subgroup generated by $(a\,b\,c)$ and $(a\,b)(d\,e)$, the normaliser of $\langle (a\,b\,c) \rangle$ | $S_3$ |
| $10$ | $6$ | the normaliser of a subgroup of order $5$: the rotations and reflections of a pentagon whose corners are the five points | $D_5$ |
| $12$ | $5$ | the point stabilisers $(A_5)_i$ | $A_4$ |
| $60$ | $1$ | $A_5$ | $A_5$ |

The maximal subgroups are the five of order $12$, the six of order $10$ and the ten of order $6$.

<!-- unit: kind=theorem id=grp.zoo.a5-icosahedron check=script -->
**Theorem (the icosahedron).** Let $\varphi = (1 + \sqrt 5)/2$, so that $\varphi^2 = \varphi + 1$. The twelve points

$$(0, \pm 1, \pm \varphi), \qquad (\pm 1, \pm \varphi, 0), \qquad (\pm \varphi, 0, \pm 1)$$

(all choices of signs) are the vertices of a regular icosahedron $\mathcal{I}$ centred at the origin $O$. Let $G$ be the set of rotations of space about axes through $O$, the identity included, that carry this set of twelve points to itself.

1. $G$ is a group of order $60$. Besides the identity it consists of the $24$ rotations by a fifth or two fifths of a turn (either way) about the $6$ axes through opposite vertices, the $20$ rotations by a third of a turn about the $10$ axes through the centres of opposite faces, and the $15$ half turns about the $15$ axes through the midpoints of opposite edges.
2. The $15$ edge axes fall into five triples of mutually perpendicular axes. $G$ permutes the five triples, and recording the permutation is an isomorphism from $G$ onto $A_5$. The three axes of a triple are the axes through the face centres of a cube whose eight corners are face centres of $\mathcal{I}$, so this is the action of $G$ on five inscribed cubes.

<!-- unit: kind=theorem id=grp.zoo.a5-automorphisms check=script -->
**Theorem (the automorphisms of $A_5$).** For $s \in S_5$ let $c_s$ be the map $g \mapsto s g s^{-1}$ on $A_5$, an automorphism of $A_5$ because $A_5$ is normal in $S_5$. Then $s \mapsto c_s$ is an isomorphism from $S_5$ onto $\mathrm{Aut}(A_5)$. The inner automorphisms are the $c_s$ with $s$ even, a subgroup of index $2$; conjugation by any odd permutation, such as $(1\,2)$, is an automorphism of $A_5$ that is not inner.

<!-- unit: kind=theorem id=grp.zoo.s5-normal-subgroups-and-subgroups check=script -->
**Theorem (normal subgroups of $S_5$, and its subgroups of order $20$).**

1. The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$. In particular $A_5$ is the only subgroup of index $2$.
2. The derived subgroup of $S_5$ is $A_5$.
3. $S_5$ has exactly six subgroups of order $20$. Each is the normaliser $N_{S_5}(P)$ of one of the six subgroups $P$ of order $5$, and each acts transitively on the five points. For $P = \langle (1\,2\,3\,4\,5) \rangle$ it is generated by $(1\,2\,3\,4\,5)$ and $(1\,2\,4\,3)$: label the points by the residues modulo $5$, with $5$ for $0$; then these two permutations are $i \mapsto i + 1$ and $i \mapsto 2i$, and the group consists of the twenty maps $i \mapsto a i + b$ with $a \ne 0$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.s5-classes.proof-count-by-cycle-type of=grp.zoo.s5-classes check=script -->
**Proof A of the theorem on the classes of $S_5$: count by cycle type.**

*Idea.* A cycle type of a permutation of five points is a way of writing $5$ as a sum of cycle lengths, and there are seven. Count each type by choosing its cycles one at a time; then quote that conjugacy classes are cycle types.

*Types.* By [[grp.permutations.cycle-decomposition]] every $\sigma \in S_5$ is a product of disjoint cycles, uniquely up to order, and the cycle lengths, fixed points counted as cycles of length $1$, add up to $5$. The ways of writing $5$ as a sum of positive integers, ignoring order, are $1+1+1+1+1$, $2+1+1+1$, $2+2+1$, $3+1+1$, $3+2$, $4+1$ and $5$: the seven rows of the table.

*Counts.* A transposition is fixed by its set of two points: $\binom{5}{2} = 10$. A double transposition is fixed by its fixed point ($5$ ways) and a splitting of the other four points into two pairs ($3$ ways, since the partner of the smallest of the four can be chosen in $3$ ways): $15$. A $3$-cycle is fixed by its set of three points ($\binom{5}{3} = 10$ ways) and one of the $2$ cyclic orders on them: $20$. A product of a $3$-cycle and a disjoint transposition is fixed by the same choices, the transposition then being forced on the two remaining points: $20$. A $4$-cycle is fixed by its fixed point ($5$ ways) and a $4$-cycle on the other four points, written to start with the smallest of them and followed by the other three in one of $3! = 6$ orders: $30$. A $5$-cycle can be written to start with $1$, followed by $2, 3, 4, 5$ in one of $4! = 24$ orders, each giving a different $5$-cycle: $24$. Check: $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120 = 5!$.

*Orders and signs.* By [[grp.permutations.order-from-cycle-type]] the order is the least common multiple of the cycle lengths: $1, 2, 2, 3, 6, 4, 5$ for the seven types. A cycle of length $k$ has sign $(-1)^{k-1}$ ([[grp.permutations.sign-of-a-cycle]]) and the sign is multiplicative, which gives the column of signs. So order $2$ occurs $10 + 15 = 25$ times and the other orders as stated; the exponent is $\mathrm{lcm}(1, 2, 3, 4, 5, 6) = 60$.

*Classes.* By [[grp.permutations.conjugacy-is-cycle-type]] two permutations are conjugate in $S_5$ exactly when they have the same cycle type, which is part 2.

*Centralisers.* Conjugating by $\sigma$ applies $\sigma$ to the entries of each cycle ([[grp.permutations.conjugation-relabels]]), and the decomposition into disjoint cycles is unique, so $\sigma$ commutes with $c$ exactly when relabelling the cycles of $c$ by $\sigma$ gives the same cycles. For $(1\,2)$ this says that $\sigma$ maps $\lbrace 1, 2 \rbrace$ to itself, hence also $\lbrace 3, 4, 5 \rbrace$ to itself: $2 \cdot 6 = 12$ permutations, the ones listed. For $(1\,2)(3\,4)$ it says that $\sigma$ maps the splitting of $\lbrace 1, 2, 3, 4 \rbrace$ into the pairs $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ to itself, and so fixes $5$: $\sigma(1)$ is any of $4$ points, $\sigma(2)$ is its partner, $\sigma(3)$ is one of the $2$ points left and $\sigma(4)$ its partner, giving $8$; the subgroup generated by $(1\,2)$, $(3\,4)$ and $(1\,3)(2\,4)$ consists of permutations of this kind and has $8$ elements, so it is the centraliser. For $(1\,2\,3)$, $\sigma$ maps $\lbrace 1, 2, 3 \rbrace$ to itself as one of the $3$ powers of $(1\,2\,3)$, and $\lbrace 4, 5 \rbrace$ to itself in one of $2$ ways: the $6$ products of a power of $(1\,2\,3)$ with $e$ or $(4\,5)$. For $(1\,2\,3)(4\,5)$ the same two conditions give $6$ permutations, and the $6$ powers of $(1\,2\,3)(4\,5)$, an element of order $6$, are among them, so they are all of them. For $(1\,2\,3\,4)$, $\sigma$ fixes $5$ and $(\sigma(1), \sigma(2), \sigma(3), \sigma(4))$ is one of the $4$ rotations of $(1, 2, 3, 4)$: the $4$ powers of $(1\,2\,3\,4)$. For $(1\,2\,3\,4\,5)$, $(\sigma(1), \dots, \sigma(5))$ is one of the $5$ rotations of $(1, \dots, 5)$: the $5$ powers.

*Centre.* An element is central exactly when its class has one element, and only the class of $e$ does. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.sign-of-a-cycle]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: a case split on the seven cycle types, each counted by successive choices.

<!-- unit: kind=proof id=grp.zoo.s5-classes.proof-classes-from-centralisers of=grp.zoo.s5-classes check=script -->
**Proof B of part 2 and of the counts: classes from centralisers.**

*Idea.* Let $S_5$ act on itself by conjugation. The class of $c$ is the orbit of $c$ and has $120 / |C_{S_5}(c)|$ elements. The six classes of the six non-identity examples, with $\lbrace e \rbrace$, already account for all $120$ elements.

The centraliser orders $12, 8, 6, 6, 4, 5$ of the six non-identity examples were found in Proof A from the relabelling rule alone; that step uses neither the counts nor the theorem that cycle type determines the class. The stabiliser of $c$ under conjugation is $C_{S_5}(c)$, so by [[grp.actions.orbit-stabiliser]] the classes of the six examples have

$$\frac{120}{12} = 10, \quad \frac{120}{8} = 15, \quad \frac{120}{6} = 20, \quad \frac{120}{6} = 20, \quad \frac{120}{4} = 30, \quad \frac{120}{5} = 24$$

elements. Conjugation preserves cycle type, so each class lies inside the cycle type of its example; the seven types are different, so these six classes and $\lbrace e \rbrace$ are pairwise disjoint. Their sizes add up to $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120 = |S_5|$, so they make up all of $S_5$. Hence each cycle type is a single class, and the numbers of elements of the types are $1, 10, 15, 20, 20, 30, 24$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]]; the centralisers found in Proof A by [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: six stabiliser computations and a count that leaves no room.

**Comparing the two proofs.** Proof A counts the types and quotes that a cycle type is a single class. Proof B computes centralisers and lets the arithmetic prove, for $S_5$, the half of [[grp.permutations.conjugacy-is-cycle-type]] that says permutations of the same type are conjugate. It is the same comparison as for $S_4$ ([[grp.zoo.s4-cycle-types]]): Proof A carries over to every $S_n$ unchanged, Proof B needs the arithmetic redone for each $n$, and Proof B also produces the centralisers, which the next proofs use.

<!-- unit: kind=proof id=grp.zoo.a5-classes.proof-centraliser-orders of=grp.zoo.a5-classes check=script -->
**Proof A of the theorem on the classes of $A_5$: centralisers in $A_5$.**

*Idea.* The centraliser of $x$ in $A_5$ is the even part of its centraliser in $S_5$. Where that loses half the centraliser the class keeps its size; where it loses nothing the class of $S_5$ breaks into two halves.

For $c \in A_5$, $C_{A_5}(c) = C_{S_5}(c) \cap A_5$. From part 4 of [[grp.zoo.s5-classes]]:

- the centraliser of $(1\,2)(3\,4)$ in $S_5$ has the eight elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,2)$, $(3\,4)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$, of which the first four are even;
- the centraliser of $(1\,2\,3)$ is $\langle (1\,2\,3) \rangle \times \langle (4\,5) \rangle$, whose even elements are the three powers of $(1\,2\,3)$;
- the centraliser of $x = (1\,2\,3\,4\,5)$ is $\langle x \rangle$, and all five of its elements are even.

This gives part 2. Let $A_5$ act on itself by conjugation; by [[grp.actions.orbit-stabiliser]] the $A_5$-classes of these three elements have $60/4 = 15$, $60/3 = 20$ and $60/5 = 12$ elements. An $A_5$-class lies inside an $S_5$-class, which is a cycle type. There are $15$ double transpositions and $20$ three-cycles, so each of these types is a single class of $A_5$. Every $5$-cycle $y$ has $C_{S_5}(y) = \langle y \rangle$, by the same computation with the entries of $y$ in place of $1, \dots, 5$, so its $A_5$-class also has $12$ elements; the $24$ five-cycles therefore split into exactly two classes of $12$.

*Part 3.* The permutations $\sigma$ with $\sigma x \sigma^{-1} = x^2$ form a left coset $\tau\, C_{S_5}(x) = \tau \langle x \rangle$, where $\tau$ is any one of them: indeed $\sigma x \sigma^{-1} = \tau x \tau^{-1}$ exactly when $\tau^{-1}\sigma$ commutes with $x$. By relabelling, $\tau$ can be read off from $x^2 = (1\,3\,5\,2\,4)$ by sending the entries $1, 2, 3, 4, 5$ of $x$ to the entries $1, 3, 5, 2, 4$: $\tau = (2\,3\,5\,4)$, a $4$-cycle, which is odd. Every element of $\langle x \rangle$ is even, so every element of $\tau \langle x \rangle$ is odd: no even permutation carries $x$ to $x^2$. In the same way $x^{-1} = (1\,5\,4\,3\,2)$ is reached from $x$ by $\tau' = (2\,5)(3\,4)$, which is even. So $x^{-1} = x^4$ lies in the class of $x$, and $x^2$ does not. Conjugation by $\tau'$ also carries $x^2$ to $x^{-2} = x^3$, so $x^3$ lies in the class of $x^2$.

*Part 4.* The orders are read off the cycle types: $1$ for $e$, $2$ for the $15$ double transpositions, $3$ for the $20$ three-cycles, $5$ for the $24$ five-cycles. Only the class of $e$ has one element, so the centre is trivial. $\blacksquare$

*Uses.* [[grp.zoo.s5-classes]], [[grp.actions.orbit-stabiliser]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: three stabiliser computations, then a parity count on a coset.

<!-- unit: kind=proof id=grp.zoo.a5-classes.proof-split-the-classes-of-s5 of=grp.zoo.a5-classes check=script -->
**Proof B of parts 1 and 4: the splitting criterion.**

*Idea.* An $S_5$-class inside $A_5$ stays whole in $A_5$ exactly when some odd permutation commutes with its elements, and otherwise breaks into two halves.

By [[grp.permutations.splitting-by-centraliser]], for $c \in A_5$ the $S_5$-class of $c$ is a single $A_5$-class if some odd permutation commutes with $c$, and otherwise it is the union of two $A_5$-classes of equal size, exchanged by conjugation by any odd permutation. The transposition $(1\,2)$ is odd and commutes with $(1\,2)(3\,4)$; the transposition $(4\,5)$ is odd and commutes with $(1\,2\,3)$. The centraliser of $x$ in $S_5$ is $\langle x \rangle$ ([[grp.zoo.s5-classes]]), which has no odd element. So the $15$ double transpositions and the $20$ three-cycles are classes of $A_5$, and the $24$ five-cycles form two classes of $12$, one of which is obtained from the other by conjugating by $(1\,2)$. With $\lbrace e \rbrace$ these are all the classes, and only $\lbrace e \rbrace$ has one element. Which class contains $x^2$ is part 3, proved in Proof A. $\blacksquare$

*Uses.* [[grp.permutations.splitting-by-centraliser]], [[grp.zoo.s5-classes]].
*Packaging.* Direct: three applications of a criterion.

**Comparing the two proofs.** They are one idea in two packagings. The splitting criterion is itself proved by the computation of Proof A: the $A_5$-class of $c$ has index $[C_{S_5}(c) : C_{A_5}(c)]$, which is $1$ or $2$, in the $S_5$-class, and it is $2$ exactly when an odd permutation commutes with $c$. Proof A does the computation once for each class and also gives part 3; Proof B hides the computation behind a criterion that works for every $A_n$, and with [[grp.permutations.class-splitting-in-an]] it can be read straight off the cycle type: a class splits when its cycle type, fixed points included, has distinct odd parts. Here only the type $5$ has that property; $3 + 1 + 1$ repeats the part $1$ and $2 + 2 + 1$ has even parts.

<!-- unit: kind=proof id=grp.zoo.a5-normal-subgroups.proof-class-sizes-and-lagrange of=grp.zoo.a5-normal-subgroups check=script -->
**Proof A that $A_5$ is simple: class sizes and Lagrange's theorem.**

*Idea.* A normal subgroup is a union of classes containing $\lbrace e \rbrace$, and its order divides $60$. No sum of class sizes passes that test except $1$ and $60$.

Let $N$ be a normal subgroup of $A_5$. Then $N$ is a union of conjugacy classes of $A_5$ ([[grp.cosets.normal-union-of-classes]]) and contains $e$, so $|N|$ is $1$ plus a sum of some of the numbers $15, 20, 12, 12$, each used at most once ([[grp.zoo.a5-classes]]). The possible values were listed in [[grp.zoo.pair-class-sums-in-a4-and-a5]]: $1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60$. By [[grp.cosets.lagrange]], $|N|$ divides $60$, and the only values in the list that divide $60$ are $1$ and $60$. If $|N| = 1$ then $N = \lbrace e \rbrace$; if $|N| = 60$ then $N = A_5$.

*The consequences.* The derived subgroup $A_5'$ is a normal subgroup of $A_5$ ([[grp.solvable.derived-subgroup]]). It is not $\lbrace e \rbrace$, because $A_5$ is not abelian: $(1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$ but $(3\,4\,5)(1\,2\,3) = (1\,2\,4\,5\,3)$. So $A_5' = A_5$. The kernel of a homomorphism from $A_5$ is a normal subgroup, so it is $\lbrace e \rbrace$, and the homomorphism is injective, or it is $A_5$, and everything goes to the identity. $\blacksquare$

*Uses.* [[grp.zoo.a5-classes]], [[grp.cosets.normal-union-of-classes]], [[grp.cosets.lagrange]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct: an exhaustive check of sixteen sums.

<!-- unit: kind=proof id=grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle of=grp.zoo.a5-normal-subgroups check=script -->
**Proof B: catch a $3$-cycle.**

*Idea.* A normal subgroup $N \ne \lbrace e \rbrace$ contains, with any $c$, every conjugate $g c g^{-1}$, hence every product $g c g^{-1} c^{-1}$. Choosing $g$ well makes that product a $3$-cycle. Then $N$ contains all $3$-cycles, which generate $A_5$.

Let $N$ be a normal subgroup of $A_5$ other than $\lbrace e \rbrace$, and let $c \in N$ with $c \ne e$. By [[grp.zoo.a5-classes]], $c$ is a double transposition, a $3$-cycle or a $5$-cycle.

*If $c$ is a double transposition,* write $c = (a\,b)(p\,q)$ and let $r$ be the fifth point. Put $g = (a\,b\,r) \in A_5$. Relabelling gives $g c g^{-1} = (b\,r)(p\,q)$, which lies in $N$ because $N$ is normal. So $N$ contains

$$c \cdot g c g^{-1} = (a\,b)(p\,q)(b\,r)(p\,q) = (a\,b)(b\,r) = (a\,b\,r),$$

where the middle step uses that $(p\,q)$ commutes with the disjoint $(b\,r)$ and squares to $e$, and the last step follows the points: $(b\,r)$ then $(a\,b)$ send $a \mapsto b$, $b \mapsto r$, $r \mapsto a$.

*If $c$ is a $5$-cycle,* write $c = (a\,b\,p\,q\,r)$ and put $g = (a\,b\,p)$. Relabelling gives $g c g^{-1} = (b\,p\,a\,q\,r)$, so $N$ contains $y = (g c g^{-1})\, c^{-1}$. Follow the points, applying $c^{-1} = (r\,q\,p\,b\,a)$ first: $a \mapsto r \mapsto b$; $b \mapsto a \mapsto q$; $q \mapsto p \mapsto a$; $p \mapsto b \mapsto p$; $r \mapsto q \mapsto r$. So $y = (a\,b\,q)$, a $3$-cycle. (With $c = (1\,2\,3\,4\,5)$ this is $y = (1\,4\,5\,2\,3)(1\,5\,4\,3\,2) = (1\,2\,4)$.)

*In every case* $N$ contains a $3$-cycle. The $20$ three-cycles form a single class of $A_5$ ([[grp.zoo.a5-classes]]), so the normal subgroup $N$ contains all of them. The $3$-cycles generate $A_5$ ([[grp.permutations.an-generated-by-3-cycles]]), so $N = A_5$. The consequences follow as in Proof A. $\blacksquare$

*Uses.* [[grp.zoo.a5-classes]] (only that the $3$-cycles form one class, and the list of cycle types), [[grp.permutations.conjugation-relabels]], [[grp.permutations.an-generated-by-3-cycles]].
*Packaging.* Direct: a case split on the cycle type of one element.

**Comparing the two proofs.** Proof A uses only numbers: the class sizes and the divisors of $60$. It does not even need the splitting of the $5$-cycles: with sizes $1, 15, 20, 24$ the possible sums are $1, 16, 21, 25, 36, 40, 45, 60$, and still only $1$ and $60$ divide $60$. But it says nothing about why, and it fails for $S_5$, where the sum $1 + 15 + 24 = 40$ passes the test without belonging to a subgroup (Exercise 7). Proof B uses the elements: it shows how any non-identity element of a normal subgroup leads to a $3$-cycle. Its two moves, a commutator that moves few points and then the class of $3$-cycles, are the proof of [[grp.permutations.an-simple]] for every $n \ge 5$, while Proof A has to be redone, with new arithmetic, for each group. The class-size test is the quickest way to prove a particular small group simple; it is how [[grp.zoo.psl2-f7-classes-and-simplicity]] is proved for the group of order $168$.

<!-- unit: kind=proof id=grp.zoo.a5-missing-subgroup-orders.proof-act-on-the-cosets of=grp.zoo.a5-missing-subgroup-orders check=script -->
**Proof A of the three missing orders: act on the cosets.**

*Idea.* A subgroup of index $k$ gives a homomorphism from $A_5$ to $S_k$ with kernel inside the subgroup. For $k \le 4$ the group $S_k$ is too small for the map to be injective, and a simple group has no other kernel.

Suppose $H \le A_5$ has order $15$, $20$ or $30$, so that its index $k$ is $4$, $3$ or $2$. Let $A_5$ act on the $k$ left cosets of $H$ by $g \cdot aH = gaH$. By [[grp.actions.n-factorial]] this gives a homomorphism $\varphi : A_5 \to S_k$ whose kernel is contained in $H$: an element of the kernel fixes the coset $H$, so it lies in $H$. Now $|S_k|$ is $24$, $6$ or $2$, less than $60$, so $\varphi$ is not injective. By [[grp.zoo.a5-normal-subgroups]], $\ker \varphi = A_5$. But $\ker \varphi \subseteq H \ne A_5$, a contradiction. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]], [[grp.zoo.a5-normal-subgroups]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.zoo.a5-missing-subgroup-orders.proof-element-orders-and-normalisers of=grp.zoo.a5-missing-subgroup-orders check=script -->
**Proof B: each order fails on the elements it would need.**

*Idea.* A subgroup of order $30$ would hold too many elements, one of order $15$ would need an element of order $15$, and one of order $20$ would normalise a subgroup of order $5$ whose normaliser is too small.

*Order $30$.* A subgroup $H$ of order $30$ has index $2$, so it contains $g^2$ for every $g \in A_5$ ([[grp.zoo.index-two-subgroup-contains-squares]]). An element $g$ of odd order $m$ is a square: $g = (g^{(m+1)/2})^2$, because $g^{m+1} = g$. By [[grp.zoo.a5-classes]], $A_5$ has $1 + 20 + 24 = 45$ elements of odd order, so $H$ would contain at least $45 > 30$ elements.

*Order $15$.* A group of order $15$ is cyclic ([[grp.sylow.order-pq]], since $3$ does not divide $5 - 1$), so it has an element of order $15$. The element orders in $A_5$ are $1, 2, 3, 5$.

*Order $20$.* Let $H$ have order $20$. The number of subgroups of order $5$ in $H$ divides $4$ and is $1$ modulo $5$ ([[grp.sylow.counting]]), so it is $1$, and that subgroup $P$ is normal in $H$. Hence $H \le N_{A_5}(P)$. Now count the conjugates of $P$. Each subgroup of order $5$ contains four $5$-cycles and two different ones share only $e$, so there are $24 / 4 = 6$ of them. Each is $\langle y \rangle$ for a $5$-cycle $y$ in the class of $x$ (if $y$ lies in the other class then $y^2$ lies in the class of $x$, by part 3 of [[grp.zoo.a5-classes]], and $\langle y^2 \rangle = \langle y \rangle$); so each is $g \langle x \rangle g^{-1}$ for some $g \in A_5$, and all six are conjugate. Letting $A_5$ act on its subgroups by conjugation, [[grp.actions.orbit-stabiliser]] gives $[A_5 : N_{A_5}(P)] = 6$, so $|N_{A_5}(P)| = 10 < 20$. $\blacksquare$

*Uses.* [[grp.zoo.index-two-subgroup-contains-squares]], [[grp.zoo.a5-classes]], [[grp.sylow.order-pq]], [[grp.sylow.counting]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Contradiction, once for each order.

**Comparing the two proofs.** Proof A is one argument for all three orders, and it uses only that $A_5$ is simple and that $60 > 4!$; Proof B uses no simplicity and needs a different fact for each order. Proof A generalises at once: a simple group of order $n$ has no proper subgroup of index $k$ whenever $n$ does not divide $k!$, which is how [[tech.compare-the-order-with-n-factorial]] is used in the Sylow cluster. Proof B shows what Proof A hides: the order-$30$ case is the same argument that shows $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), and the order-$20$ case computes the normaliser $N_{A_5}(P)$, which is the dihedral subgroup of order $10$ in the next theorem.

<!-- unit: kind=proof id=grp.zoo.a5-subgroups.proof-sort-by-order of=grp.zoo.a5-subgroups check=script -->
**Proof of the theorem on all subgroups of $A_5$: sort by order.**

*Idea.* Run through the divisors of $60$. Small orders are counted from the element census; orders $6$ and $10$ are forced to be normalisers; order $12$ is forced to fix a point; $15$, $20$, $30$ do not occur.

By [[grp.cosets.lagrange]] the order of a subgroup is a divisor of $60$: $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. There is none of order $15$, $20$ or $30$ ([[grp.zoo.a5-missing-subgroup-orders]]). The element census is that of [[grp.zoo.a5-classes]]: $15$ elements of order $2$, $20$ of order $3$, $24$ of order $5$, and no others besides $e$.

*Orders $2$, $3$, $5$.* A group of prime order $p$ is cyclic, generated by any of its $p - 1$ non-identity elements, and two different subgroups of order $p$ share only $e$. So the subgroups of order $p$ are counted by dividing the number of elements of order $p$ by $p - 1$: $15/1 = 15$, $20/2 = 10$, $24/4 = 6$.

*Order $4$.* $A_5$ has no element of order $4$, so every non-identity element of a subgroup $H$ of order $4$ has order $2$, and $H$ is abelian ([[grp.foundations.exponent-two-abelian]]). Let $c = (a\,b)(p\,q) \in H$, with fifth point $r$. Then $H \le C_{A_5}(c) = \lbrace e, (a\,b)(p\,q), (a\,p)(b\,q), (a\,q)(b\,p) \rbrace$ (part 2 of [[grp.zoo.a5-classes]], relabelled), which has order $4$, so $H$ is this group: the identity with the three double transpositions fixing $r$. There is one for each of the $5$ points, and each is a Klein four-group ([[grp.zoo.v4]]).

*Order $6$.* $A_5$ has no element of order $6$. By Cauchy's theorem ([[grp.actions.cauchy]]) a subgroup $H$ of order $6$ contains an element of order $3$, a $3$-cycle $c = (a\,b\,p)$; let $q, r$ be the other two points. The subgroup $\langle c \rangle$ has index $2$ in $H$, so it is normal in $H$ ([[grp.cosets.index-two-normal]]), and $H \le N_{A_5}(\langle c \rangle)$. The $10$ subgroups of order $3$ are all conjugate, because the $3$-cycles form one class, so by [[grp.actions.orbit-stabiliser]] for the action on subgroups by conjugation, $|N_{A_5}(\langle c \rangle)| = 60/10 = 6$. Hence $H = N_{A_5}(\langle c \rangle)$: there is exactly one subgroup of order $6$ containing each subgroup of order $3$, and so $10$ in all. To describe it: $t = (a\,b)(q\,r)$ satisfies $t c t^{-1} = (b\,a\,p) = c^{-1}$ by relabelling, so $t$ normalises $\langle c \rangle$; the subgroup generated by $c$ and $t$ has elements of orders $2$ and $3$, so its order is at least $6$, and it lies in $N_{A_5}(\langle c \rangle)$; so $N_{A_5}(\langle c \rangle) = \langle c, t \rangle$. Restricting its elements to $\lbrace a, b, p \rbrace$ is an injective homomorphism into the symmetric group of those three points (an even permutation fixing $a$, $b$ and $p$ is $e$, since $(q\,r)$ is odd), and both sides have order $6$, so it is isomorphic to $S_3$ ([[grp.zoo.s3]]).

*Order $10$.* In the same way, a subgroup $H$ of order $10$ contains a subgroup $P$ of order $5$, of index $2$ and so normal in $H$, and $H \le N_{A_5}(P)$, which has order $10$ (shown in Proof B of [[grp.zoo.a5-missing-subgroup-orders]]). So $H = N_{A_5}(P)$, one for each of the $6$ subgroups of order $5$. For $P = \langle x \rangle$ with $x = (1\,2\,3\,4\,5)$, the element $(2\,5)(3\,4)$ carries $x$ to $x^{-1}$ ([[grp.zoo.a5-classes]]), so $N_{A_5}(P) = \langle x, (2\,5)(3\,4) \rangle$. With the points placed in order round a regular pentagon, $x$ is the rotation by a fifth of a turn and $(2\,5)(3\,4)$ is the reflection in the line through corner $1$; so this subgroup is the symmetry group $D_5$ of the pentagon ([[grp.zoo.dn]]).

*Order $12$.* Let $H$ have order $12$ and let it act on the five points. The orbits partition the five points and each has size dividing $12$ ([[grp.actions.orbit-stabiliser]]), so the sizes are among $1, 2, 3, 4$ and add up to $5$. If no orbit has size $1$, the sizes are $2$ and $3$: say $H$ maps $\lbrace a, b \rbrace$ and $\lbrace p, q, r \rbrace$ to themselves. The permutations that do so are the $2 \cdot 6 = 12$ products of a permutation of $\lbrace a, b \rbrace$ with one of $\lbrace p, q, r \rbrace$, and exactly half of them are even, because $(a\,b)$ is odd and multiplying by it is a bijection between the even ones and the odd ones. So $|H| \le 6$, a contradiction. Hence $H$ fixes some point $i$, $H \le (A_5)_i$, and $(A_5)_i$ consists of the even permutations of the other four points, so it has order $12$ and is a copy of $A_4$ ([[grp.zoo.a4]]). So $H = (A_5)_i$: there are $5$.

*Total.* $1 + 15 + 10 + 5 + 6 + 10 + 6 + 5 + 1 = 59$.

*One class for each order.* For orders $2$, $3$ and $5$ this holds because the generators can be chosen in one class (for order $5$, as in Proof B of [[grp.zoo.a5-missing-subgroup-orders]]). The subgroups of orders $4$ and $12$ are attached to points, and $g (A_5)_i g^{-1} = (A_5)_{g(i)}$ ([[grp.actions.stabilisers-conjugate]]); likewise $g V g^{-1}$ is the four-group fixing $g(i)$ when $V$ is the one fixing $i$. Since $A_5$ moves any point to any other (by a $5$-cycle), these subgroups are conjugate. The subgroups of orders $6$ and $10$ are normalisers of conjugate subgroups, and $g N_{A_5}(K) g^{-1} = N_{A_5}(g K g^{-1})$, so they are conjugate.

*Maximal subgroups.* A subgroup of order $12$ could lie only in a subgroup of order $60$, since $24$ and $36$ do not divide $60$ and there is none of order $30$; so it is maximal. A subgroup of order $10$ could lie only in one of order $20$, $30$ or $60$; so it is maximal. A subgroup $H$ of order $6$ could lie only in one of order $12$, $30$ or $60$. Those of order $12$ are copies of $A_4$, which has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]); so $H$ is maximal. (Also visible directly: $\langle c, t \rangle$ moves all five points, so it lies in no point stabiliser.) The others are not maximal: a subgroup of order $2$ lies in a four-group, one of order $3$ in its normaliser of order $6$, one of order $4$ in a point stabiliser, one of order $5$ in its normaliser of order $10$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.a5-missing-subgroup-orders]], [[grp.zoo.a5-classes]], [[grp.foundations.exponent-two-abelian]], [[grp.actions.cauchy]], [[grp.cosets.index-two-normal]], [[grp.cosets.normaliser]], [[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.permutations.a4-no-subgroup-of-order-6]].
*Packaging.* Direct: a case split over the divisors of $60$.

