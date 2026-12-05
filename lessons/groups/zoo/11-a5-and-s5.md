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
    reason: Proof B on the normal subgroups of A_5 ends by catching all 3-cycles, which generate A_5; Exercise 10 ends the same way; the solution of Exercise 16 uses it to show that the image of A_5 in S_6 consists of even permutations.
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
    reason: Part 1 of the proof on S_5 uses that a subgroup of index 2 is normal, so that it is A_5; in the list of subgroups, the subgroup of order 3 (or 5) of a subgroup of order 6 (or 10) is normal in it; the solution of Exercise 14 uses that H ∩ A_5, of index 2 in H, is normal in H.
  - id: grp.cosets.normal-union-of-classes
    reason: The pair and Proof A on the normal subgroups of A_5 use that a normal subgroup is a union of conjugacy classes.
  - id: grp.cosets.normaliser
    reason: The list of subgroups identifies the subgroups of orders 6 and 10 as normalisers, and the subgroups of order 20 of S_5 likewise.
  - id: grp.cosets.centraliser
    reason: The theorems on classes give the centraliser of each class representative.
  - id: grp.zoo.index-two-subgroup-contains-squares
    reason: Proof B on the missing orders uses that a subgroup of index 2 contains every square; the solution of Exercise 5 recalls the fact under Where else, to read part (b) as saying that the squares in S_5 are exactly the elements of A_5.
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
  - id: grp.sylow.simple-of-order-60
    reason: The data sheet of A_5 quotes that every simple group of order 60 is isomorphic to A_5.
  - id: grp.linear.psl2-f5-is-a5
    reason: The data sheet of A_5 quotes the model PSL_2(F_5); the solution of Exercise 16 mentions the same model acting on six points.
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
  - id: grp.foundations.exponent-two-abelian
    reason: The proof of the list of subgroups uses that a group in which every element squares to the identity is abelian, for a subgroup of order 4.
techniques: [tech.count-by-successive-choices, tech.act-by-conjugation-on-elements, tech.conjugate-by-relabelling, tech.build-normal-subgroups-from-classes, tech.commutate-to-shrink-support, tech.catch-one-generator-and-conjugate, tech.reach-a-known-generating-set, tech.act-on-cosets, tech.compare-the-order-with-n-factorial, tech.narrow-the-sylow-count, tech.count-elements-by-order, tech.orbit-sizes-divide-the-order, tech.compute-order-by-orbit-and-stabiliser, tech.build-a-set-to-act-on, tech.identify-by-a-faithful-action-and-order, tech.act-by-conjugation-on-subgroups, tech.list-the-possible-kernels, tech.transport-structure-along-an-isomorphism]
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
    reason: The parts of the cycle type 5 are odd and pairwise distinct, and its class splits into two classes of 12; the type 3+1+1 repeats the part 1 and the type 2+2+1 has an even part, and their classes do not split.
  - from: grp.zoo.a5-missing-subgroup-orders
    rel: same-idea-as
    to: grp.permutations.a4-no-subgroup-of-order-6
    reason: In Proof B, a subgroup of order 30 would have index 2 and so contain every square, hence all 45 elements of odd order, the identity included; a subgroup of order 6 of A_4 would contain all 8 squares of order 3 in the same way.
  - from: grp.zoo.a5-icosahedron
    rel: specialises
    to: grp.linear.finite-subgroups-of-so3
    reason: The rotation group of the icosahedron is the icosahedral group of order 60 in the list of finite rotation groups of space.
  - from: grp.zoo.a5-icosahedron
    rel: same-idea-as
    to: grp.actions.dodecahedron-is-a5
    reason: The dodecahedron with corners at the 20 face centres of the icosahedron has the same rotations. The first of the two proofs planned there acts on the same five inscribed cubes as the proof here, but identifies the image by the cycle types of the rotations, which put all twenty 3-cycles in it, instead of by its order; the second goes through the classes and simplicity.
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
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson (2 error, 3 gap, 5 unclear, 5 nit; objection 14, called nit/gap, counted as gap); round 2 the units changed in round 1 (2 unclear, 5 nit); all fixed"}
---

# The groups $A_5$ and $S_5$

Throughout, permutations act on the points $1, 2, 3, 4, 5$ and compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. A *double transposition* is a product of two disjoint transpositions, such as $(1\,2)(3\,4)$. For a permutation group $G$ on the five points and a point $i$, $G_i$ is the stabiliser of $i$ in $G$. $D_n$ is the dihedral group of order $2n$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-class-sums-in-a4-and-a5 check=attacked,script -->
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

<!-- unit: kind=definition id=grp.zoo.a5 check=attacked,script -->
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
| Other models | the rotations of a regular icosahedron, or of a regular dodecahedron; $\mathrm{PSL}_2(\mathbb{F}_5)$ | [[grp.zoo.a5-icosahedron]], [[grp.actions.dodecahedron-is-a5]], [[grp.linear.psl2-f5-is-a5]] |
| Place among simple groups | the smallest non-abelian simple group, and the only simple group of order $60$ up to isomorphism | [[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]] |

<!-- unit: kind=definition id=grp.zoo.s5 check=attacked,script -->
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

<!-- unit: kind=theorem id=grp.zoo.s5-classes check=attacked,script -->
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

<!-- unit: kind=theorem id=grp.zoo.a5-classes check=attacked,script -->
**Theorem (the classes of $A_5$).** Let $x = (1\,2\,3\,4\,5)$.

1. $A_5$ has five conjugacy classes: $\lbrace e \rbrace$; the $15$ double transpositions; the $20$ three-cycles; the $12$ five-cycles conjugate in $A_5$ to $x$; and the $12$ five-cycles conjugate in $A_5$ to $x^2 = (1\,3\,5\,2\,4)$. The class equation reads $60 = 1 + 15 + 20 + 12 + 12$.
2. The centralisers in $A_5$ of $(1\,2)(3\,4)$, $(1\,2\,3)$ and $x$ have orders $4$, $3$ and $5$: they are $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $\langle (1\,2\,3) \rangle$ and $\langle x \rangle$.
3. $x$ is conjugate in $A_5$ to $x^{-1} = x^4$ and not to $x^2$ or $x^3$. A permutation $\sigma$ with $\sigma x \sigma^{-1} = x^2$ is odd, for example $(2\,3\,5\,4)$.
4. Elements of order $1, 2, 3, 5$ occur $1, 15, 20, 24$ times; there are no others. The centre of $A_5$ is trivial.

<!-- unit: kind=theorem id=grp.zoo.a5-normal-subgroups check=attacked,script -->
**Theorem ($A_5$ is simple).** The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. Consequently:

1. the derived subgroup of $A_5$ is $A_5$;
2. every homomorphism from $A_5$ to a group is injective or sends everything to the identity.

<!-- unit: kind=theorem id=grp.zoo.a5-missing-subgroup-orders check=attacked,script -->
**Theorem (three missing orders).** $A_5$ has no subgroup of order $15$, $20$ or $30$, although each of these numbers divides $60$.

<!-- unit: kind=theorem id=grp.zoo.a5-subgroups check=attacked,script -->
**Theorem (all subgroups of $A_5$).** $A_5$ has exactly $59$ subgroups, and for each order the subgroups of that order form one conjugacy class:

| Order | Number | Description | Isomorphic to |
|---|---|---|---|
| $1$ | $1$ | $\lbrace e \rbrace$ | trivial |
| $2$ | $15$ | generated by one double transposition | $C_2$ |
| $3$ | $10$ | generated by one $3$-cycle | $C_3$ |
| $4$ | $5$ | for each point $i$, the identity and the three double transpositions fixing $i$ | $V_4$ |
| $5$ | $6$ | generated by one $5$-cycle | $C_5$ |
| $6$ | $10$ | for each set $\lbrace a, b, p \rbrace$ of three points, with $q, r$ the other two points: the subgroup generated by $(a\,b\,p)$ and $(a\,b)(q\,r)$, the normaliser of $\langle (a\,b\,p) \rangle$ (the two $3$-cycles on $\lbrace a, b, p \rbrace$ generate the same subgroup) | $S_3$ |
| $10$ | $6$ | the normaliser of a subgroup of order $5$: the rotations and reflections of a pentagon whose corners are the five points | $D_5$ |
| $12$ | $5$ | the point stabilisers $(A_5)_i$ | $A_4$ |
| $60$ | $1$ | $A_5$ | $A_5$ |

The maximal subgroups are the five of order $12$, the six of order $10$ and the ten of order $6$.

<!-- unit: kind=theorem id=grp.zoo.a5-icosahedron check=attacked,script -->
**Theorem (the icosahedron).** Let $\varphi = (1 + \sqrt 5)/2$, so that $\varphi^2 = \varphi + 1$. The twelve points

$$(0, \pm 1, \pm \varphi), \qquad (\pm 1, \pm \varphi, 0), \qquad (\pm \varphi, 0, \pm 1)$$

(all choices of signs) are the vertices of a regular icosahedron $\mathcal{I}$ centred at the origin $O$. Let $G$ be the set of rotations of space about axes through $O$, the identity included, that carry this set of twelve points to itself.

1. $G$ is a group of order $60$. Besides the identity it consists of the $24$ rotations by a fifth or two fifths of a turn (either way) about the $6$ axes through opposite vertices, the $20$ rotations by a third of a turn about the $10$ axes through the centres of opposite faces, and the $15$ half turns about the $15$ axes through the midpoints of opposite edges.
2. The $15$ edge axes fall into five triples of mutually perpendicular axes. $G$ permutes the five triples, and recording the permutation is an isomorphism from $G$ onto $A_5$. The three axes of a triple are the axes through the face centres of a cube whose eight corners are face centres of $\mathcal{I}$, so this is the action of $G$ on five inscribed cubes.

<!-- unit: kind=theorem id=grp.zoo.a5-automorphisms check=attacked,script -->
**Theorem (the automorphisms of $A_5$).** For $s \in S_5$ let $c_s$ be the map $g \mapsto s g s^{-1}$ on $A_5$, an automorphism of $A_5$ because $A_5$ is normal in $S_5$. Then $s \mapsto c_s$ is an isomorphism from $S_5$ onto $\mathrm{Aut}(A_5)$. The inner automorphisms are the $c_s$ with $s$ even, a subgroup of index $2$; conjugation by any odd permutation, such as $(1\,2)$, is an automorphism of $A_5$ that is not inner.

<!-- unit: kind=theorem id=grp.zoo.s5-normal-subgroups-and-subgroups check=attacked,script -->
**Theorem (normal subgroups of $S_5$, and its subgroups of order $20$).**

1. The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$. In particular $A_5$ is the only subgroup of index $2$.
2. The derived subgroup of $S_5$ is $A_5$.
3. $S_5$ has exactly six subgroups of order $20$. Each is the normaliser $N_{S_5}(P)$ of one of the six subgroups $P$ of order $5$, and each acts transitively on the five points. For $P = \langle (1\,2\,3\,4\,5) \rangle$ it is generated by $(1\,2\,3\,4\,5)$ and $(1\,2\,4\,3)$: label the points by the residues modulo $5$, with $5$ for $0$; then these two permutations are $i \mapsto i + 1$ and $i \mapsto 2i$, and the group consists of the twenty maps $i \mapsto a i + b$ with $a \ne 0$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.s5-classes.proof-count-by-cycle-type of=grp.zoo.s5-classes check=attacked,script -->
**Proof A of the theorem on the classes of $S_5$: count by cycle type.**

*Idea.* A cycle type of a permutation of five points is a way of writing $5$ as a sum of cycle lengths, and there are seven. Count each type by choosing its cycles one at a time; then quote that conjugacy classes are cycle types.

*Types.* By [[grp.permutations.cycle-decomposition]] every $\sigma \in S_5$ is a product of disjoint cycles, uniquely up to order, and the cycle lengths, fixed points counted as cycles of length $1$, add up to $5$. The ways of writing $5$ as a sum of positive integers, ignoring order, are $1+1+1+1+1$, $2+1+1+1$, $2+2+1$, $3+1+1$, $3+2$, $4+1$ and $5$: the seven rows of the table.

*Counts.* A transposition is determined by its set of two points: $\binom{5}{2} = 10$. A double transposition is determined by its fixed point ($5$ ways) and a splitting of the other four points into two pairs ($3$ ways, since the partner of the smallest of the four can be chosen in $3$ ways): $15$. A $3$-cycle is determined by its set of three points ($\binom{5}{3} = 10$ ways) and one of the $2$ cyclic orders on them: $20$. A product of a $3$-cycle and a disjoint transposition is determined by the same choices, the transposition then being forced on the two remaining points: $20$. A $4$-cycle is determined by its fixed point ($5$ ways) and a $4$-cycle on the other four points, written to start with the smallest of them and followed by the other three in one of $3! = 6$ orders: $30$. A $5$-cycle can be written to start with $1$, followed by $2, 3, 4, 5$ in one of $4! = 24$ orders, each giving a different $5$-cycle: $24$. Check: $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120 = 5!$.

*Orders and signs.* By [[grp.permutations.order-from-cycle-type]] the order is the least common multiple of the cycle lengths: $1, 2, 2, 3, 6, 4, 5$ for the seven types. A cycle of length $k$ has sign $(-1)^{k-1}$ ([[grp.permutations.sign-of-a-cycle]]) and the sign is multiplicative, which gives the column of signs. So order $2$ occurs $10 + 15 = 25$ times and the other orders as stated; the exponent is $\mathrm{lcm}(1, 2, 3, 4, 5, 6) = 60$.

*Classes.* By [[grp.permutations.conjugacy-is-cycle-type]] two permutations are conjugate in $S_5$ exactly when they have the same cycle type, which is part 2.

*Centralisers.* Conjugating by $\sigma$ applies $\sigma$ to the entries of each cycle ([[grp.permutations.conjugation-relabels]]), and the decomposition into disjoint cycles is unique, so $\sigma$ commutes with $c$ exactly when relabelling the cycles of $c$ by $\sigma$ gives the same cycles. For $(1\,2)$ this says that $\sigma$ maps $\lbrace 1, 2 \rbrace$ to itself, hence also $\lbrace 3, 4, 5 \rbrace$ to itself: $2 \cdot 6 = 12$ permutations, the ones listed. For $(1\,2)(3\,4)$ it says that $\sigma$ maps the splitting of $\lbrace 1, 2, 3, 4 \rbrace$ into the pairs $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ to itself, and so fixes $5$: $\sigma(1)$ is any of $4$ points, $\sigma(2)$ is its partner, $\sigma(3)$ is one of the $2$ points left and $\sigma(4)$ its partner, giving $8$; the subgroup generated by $(1\,2)$, $(3\,4)$ and $(1\,3)(2\,4)$ consists of permutations of this kind and has $8$ elements, so it is the centraliser. For $(1\,2\,3)$, $\sigma$ maps $\lbrace 1, 2, 3 \rbrace$ to itself as one of the $3$ powers of $(1\,2\,3)$, and $\lbrace 4, 5 \rbrace$ to itself in one of $2$ ways: the $6$ products of a power of $(1\,2\,3)$ with $e$ or $(4\,5)$. For $(1\,2\,3)(4\,5)$ the same two conditions give $6$ permutations, and the $6$ powers of $(1\,2\,3)(4\,5)$, an element of order $6$, are among them, so they are all of them. For $(1\,2\,3\,4)$, $\sigma$ fixes $5$ and $(\sigma(1), \sigma(2), \sigma(3), \sigma(4))$ is one of the $4$ rotations of $(1, 2, 3, 4)$: the $4$ powers of $(1\,2\,3\,4)$. For $(1\,2\,3\,4\,5)$, $(\sigma(1), \dots, \sigma(5))$ is one of the $5$ rotations of $(1, \dots, 5)$: the $5$ powers.

*Centre.* An element is central exactly when its class has one element, and only the class of $e$ does. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.sign-of-a-cycle]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: a case split on the seven cycle types, each counted by successive choices.

<!-- unit: kind=proof id=grp.zoo.s5-classes.proof-classes-from-centralisers of=grp.zoo.s5-classes check=attacked,script -->
**Proof B of part 2 and of the counts: classes from centralisers.**

*Idea.* Let $S_5$ act on itself by conjugation. The class of $c$ is the orbit of $c$ and has $120 / |C_{S_5}(c)|$ elements. The six classes of the six non-identity examples, with $\lbrace e \rbrace$, already account for all $120$ elements.

The centraliser orders $12, 8, 6, 6, 4, 5$ of the six non-identity examples were found in Proof A from the relabelling rule alone; that step uses neither the counts nor the theorem that cycle type determines the class. The stabiliser of $c$ under conjugation is $C_{S_5}(c)$, so by [[grp.actions.orbit-stabiliser]] the classes of the six examples have

$$\frac{120}{12} = 10, \quad \frac{120}{8} = 15, \quad \frac{120}{6} = 20, \quad \frac{120}{6} = 20, \quad \frac{120}{4} = 30, \quad \frac{120}{5} = 24$$

elements. Conjugation preserves cycle type, so each class lies inside the cycle type of its example; the seven types are different, so these six classes and $\lbrace e \rbrace$ are pairwise disjoint. Their sizes add up to $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120 = |S_5|$, so they make up all of $S_5$. Hence each cycle type is a single class, and the numbers of elements of the types are $1, 10, 15, 20, 20, 30, 24$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]]; the centralisers found in Proof A by [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: six applications of orbit–stabiliser and a count that leaves no room.

**Comparing the two proofs.** Proof A counts the types and quotes that a cycle type is a single class. Proof B takes the centraliser orders from Proof A and lets the arithmetic prove, for $S_5$, the half of [[grp.permutations.conjugacy-is-cycle-type]] that says permutations of the same type are conjugate. It is the same comparison as for $S_4$ ([[grp.zoo.s4-cycle-types]]): Proof A carries over to every $S_n$ unchanged, Proof B needs the arithmetic redone for each $n$. The proofs on $A_5$ use the same centralisers from Proof A.

<!-- unit: kind=proof id=grp.zoo.a5-classes.proof-centraliser-orders of=grp.zoo.a5-classes check=attacked,script -->
**Proof A of the theorem on the classes of $A_5$: centralisers in $A_5$.**

*Idea.* The centraliser in $A_5$ of an element $c$ of $A_5$ is the even part of its centraliser in $S_5$. Where that loses half the centraliser the class keeps its size; where it loses nothing the class of $S_5$ breaks into two halves.

For $c \in A_5$, $C_{A_5}(c) = C_{S_5}(c) \cap A_5$. From part 4 of [[grp.zoo.s5-classes]]:

- the centraliser of $(1\,2)(3\,4)$ in $S_5$ has the eight elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,2)$, $(3\,4)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$, of which the first four are even;
- the centraliser of $(1\,2\,3)$ is $\langle (1\,2\,3) \rangle \times \langle (4\,5) \rangle$, whose even elements are the three powers of $(1\,2\,3)$;
- the centraliser of $x = (1\,2\,3\,4\,5)$ is $\langle x \rangle$, and all five of its elements are even.

This gives part 2. Let $A_5$ act on itself by conjugation; by [[grp.actions.orbit-stabiliser]] the $A_5$-classes of these three elements have $60/4 = 15$, $60/3 = 20$ and $60/5 = 12$ elements. An $A_5$-class lies inside an $S_5$-class, which is a cycle type. There are $15$ double transpositions and $20$ three-cycles, so each of these types is a single class of $A_5$. Every $5$-cycle $y$ has $C_{S_5}(y) = \langle y \rangle$, by the same computation with the entries of $y$ in place of $1, \dots, 5$, so its $A_5$-class also has $12$ elements; the $24$ five-cycles therefore split into exactly two classes of $12$.

*Part 3.* The permutations $\sigma$ with $\sigma x \sigma^{-1} = x^2$ form a left coset $\tau\, C_{S_5}(x) = \tau \langle x \rangle$, where $\tau$ is any one of them: indeed $\sigma x \sigma^{-1} = \tau x \tau^{-1}$ exactly when $\tau^{-1}\sigma$ commutes with $x$. By relabelling, $\tau$ can be read off from $x^2 = (1\,3\,5\,2\,4)$ by sending the entries $1, 2, 3, 4, 5$ of $x$ to the entries $1, 3, 5, 2, 4$: $\tau = (2\,3\,5\,4)$, a $4$-cycle, which is odd. Every element of $\langle x \rangle$ is even, so every element of $\tau \langle x \rangle$ is odd: no even permutation carries $x$ to $x^2$. In the same way $x^{-1} = (1\,5\,4\,3\,2)$ is reached from $x$ by $\tau' = (2\,5)(3\,4)$, which is even. So $x^{-1} = x^4$ lies in the class of $x$, and $x^2$ does not. Conjugation by $\tau'$ also carries $x^2$ to $x^{-2} = x^3$, so $x^3$ lies in the class of $x^2$.

*Part 4.* The orders are read off the cycle types: $1$ for $e$, $2$ for the $15$ double transpositions, $3$ for the $20$ three-cycles, $5$ for the $24$ five-cycles. Only the class of $e$ has one element, so the centre is trivial. $\blacksquare$

*Uses.* [[grp.zoo.s5-classes]], [[grp.actions.orbit-stabiliser]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct: three stabiliser computations, then a parity count on a coset.

<!-- unit: kind=proof id=grp.zoo.a5-classes.proof-split-the-classes-of-s5 of=grp.zoo.a5-classes check=attacked,script -->
**Proof B of parts 1 and 4: the splitting criterion.**

*Idea.* An $S_5$-class inside $A_5$ stays whole in $A_5$ exactly when some odd permutation commutes with its elements, and otherwise breaks into two halves.

By [[grp.permutations.splitting-by-centraliser]], for $c \in A_5$ the $S_5$-class of $c$ is a single $A_5$-class if some odd permutation commutes with $c$, and otherwise it is the union of two $A_5$-classes of equal size, exchanged by conjugation by any odd permutation. The transposition $(1\,2)$ is odd and commutes with $(1\,2)(3\,4)$; the transposition $(4\,5)$ is odd and commutes with $(1\,2\,3)$. The centraliser of $x$ in $S_5$ is $\langle x \rangle$ ([[grp.zoo.s5-classes]]), which has no odd element. So the $15$ double transpositions and the $20$ three-cycles are classes of $A_5$, and the $24$ five-cycles form two classes of $12$, one of which is obtained from the other by conjugating by $(1\,2)$. With $\lbrace e \rbrace$ these are all the classes, and only $\lbrace e \rbrace$ has one element. Which class contains $x^2$ is part 3, proved in Proof A. $\blacksquare$

*Uses.* [[grp.permutations.splitting-by-centraliser]], [[grp.zoo.s5-classes]].
*Packaging.* Direct: three applications of a criterion.

**Comparing the two proofs.** They are one idea in two packagings. The splitting criterion is itself proved by the computation of Proof A. For $c \in A_5$ the $S_5$-class of $c$ has $120 / |C_{S_5}(c)|$ elements and the $A_5$-class $60 / |C_{A_5}(c)|$, so the $S_5$-class is $2 / [C_{S_5}(c) : C_{A_5}(c)]$ times as large as the $A_5$-class. The index $[C_{S_5}(c) : C_{A_5}(c)]$ is $1$ or $2$, since $C_{A_5}(c)$ is the kernel of the sign restricted to $C_{S_5}(c)$. So the factor is $2$, and the class splits, exactly when the index is $1$, that is, when no odd permutation commutes with $c$; for $(1\,2\,3)$ the index is $2$ and the two classes have the same $20$ elements. Proof A does the computation once for each class and also gives part 3; Proof B hides the computation behind a criterion that works for every $A_n$, and with [[grp.permutations.class-splitting-in-an]] it can be read straight off the cycle type: a class splits exactly when all the parts of its cycle type, fixed points included, are odd and pairwise distinct. Here only the type $5$ has that property; $3 + 1 + 1$ repeats the part $1$ and $2 + 2 + 1$ has even parts.

<!-- unit: kind=proof id=grp.zoo.a5-normal-subgroups.proof-class-sizes-and-lagrange of=grp.zoo.a5-normal-subgroups check=attacked,script -->
**Proof A that $A_5$ is simple: class sizes and Lagrange's theorem.**

*Idea.* A normal subgroup is a union of classes containing $\lbrace e \rbrace$, and its order divides $60$. No sum of class sizes passes that test except $1$ and $60$.

Let $N$ be a normal subgroup of $A_5$. Then $N$ is a union of conjugacy classes of $A_5$ ([[grp.cosets.normal-union-of-classes]]) and contains $e$, so $|N|$ is $1$ plus a sum of some of the numbers $15, 20, 12, 12$, each used at most once ([[grp.zoo.a5-classes]]). The possible values were listed in [[grp.zoo.pair-class-sums-in-a4-and-a5]]: $1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60$. By [[grp.cosets.lagrange]], $|N|$ divides $60$, and the only values in the list that divide $60$ are $1$ and $60$. If $|N| = 1$ then $N = \lbrace e \rbrace$; if $|N| = 60$ then $N = A_5$.

*The consequences.* The derived subgroup $A_5'$ is a normal subgroup of $A_5$ ([[grp.solvable.derived-subgroup]]). It is not $\lbrace e \rbrace$, because $A_5$ is not abelian: $(1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$ but $(3\,4\,5)(1\,2\,3) = (1\,2\,4\,5\,3)$. So $A_5' = A_5$. The kernel of a homomorphism from $A_5$ is a normal subgroup, so it is $\lbrace e \rbrace$, and the homomorphism is injective, or it is $A_5$, and everything goes to the identity. $\blacksquare$

*Uses.* [[grp.zoo.a5-classes]], [[grp.cosets.normal-union-of-classes]], [[grp.cosets.lagrange]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct: an exhaustive check of sixteen sums.

<!-- unit: kind=proof id=grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle of=grp.zoo.a5-normal-subgroups check=attacked,script -->
**Proof B: catch a $3$-cycle.**

*Idea.* A normal subgroup $N \ne \lbrace e \rbrace$ contains, with any $c$, every conjugate $g c g^{-1}$, hence every product $g c g^{-1} c^{-1}$. Choosing $g$ well makes that product a $3$-cycle. Then $N$ contains all $3$-cycles, which generate $A_5$.

Let $N$ be a normal subgroup of $A_5$ other than $\lbrace e \rbrace$, and let $c \in N$ with $c \ne e$. By [[grp.zoo.a5-classes]], $c$ is a double transposition, a $3$-cycle or a $5$-cycle.

*If $c$ is a double transposition,* write $c = (a\,b)(p\,q)$ and let $r$ be the fifth point. Put $g = (a\,b\,r) \in A_5$. Relabelling gives $g c g^{-1} = (b\,r)(p\,q)$, which lies in $N$ because $N$ is normal. So $N$ contains

$$c \cdot g c g^{-1} = (a\,b)(p\,q)(b\,r)(p\,q) = (a\,b)(b\,r) = (a\,b\,r),$$

where the middle step uses that $(p\,q)$ commutes with the disjoint $(b\,r)$ and squares to $e$, and the last step follows the points: $(b\,r)$ then $(a\,b)$ send $a \mapsto b$, $b \mapsto r$, $r \mapsto a$.

*If $c$ is a $5$-cycle,* write $c = (a\,b\,p\,q\,r)$ and put $g = (a\,b\,p)$. Relabelling gives $g c g^{-1} = (b\,p\,a\,q\,r)$, so $N$ contains $y = (g c g^{-1})\, c^{-1}$. Follow the points, applying $c^{-1} = (r\,q\,p\,b\,a)$ first: $a \mapsto r \mapsto b$; $b \mapsto a \mapsto q$; $q \mapsto p \mapsto a$; $p \mapsto b \mapsto p$; $r \mapsto q \mapsto r$. So $y = (a\,b\,q)$, a $3$-cycle. (With $c = (1\,2\,3\,4\,5)$ this is $y = (1\,4\,5\,2\,3)(1\,5\,4\,3\,2) = (1\,2\,4)$.)

*If $c$ is a $3$-cycle* there is nothing to do.

*In every case* $N$ contains a $3$-cycle. The $20$ three-cycles form a single class of $A_5$ ([[grp.zoo.a5-classes]]), so the normal subgroup $N$ contains all of them. The $3$-cycles generate $A_5$ ([[grp.permutations.an-generated-by-3-cycles]]), so $N = A_5$. The consequences follow as in Proof A. $\blacksquare$

*Uses.* [[grp.zoo.a5-classes]] (only that the $3$-cycles form one class, and the list of cycle types), [[grp.permutations.conjugation-relabels]], [[grp.permutations.an-generated-by-3-cycles]].
*Packaging.* Direct: a case split on the cycle type of one element.

**Comparing the two proofs.** Proof A uses only numbers: the class sizes and the divisors of $60$. It does not even need the splitting of the $5$-cycles: with sizes $1, 15, 20, 24$ the possible sums are $1, 16, 21, 25, 36, 40, 45, 60$, and still only $1$ and $60$ divide $60$. But it says nothing about why, and it fails for $S_5$, where the sum $1 + 15 + 24 = 40$ passes the test without belonging to a subgroup (Exercise 7). Proof B uses the elements: it shows how any non-identity element of a normal subgroup leads to a $3$-cycle. Its two moves, a commutator that moves few points and then the class of $3$-cycles, are the proof of [[grp.permutations.an-simple]] for every $n \ge 5$, while Proof A has to be redone, with new arithmetic, for each group. The class-size test is the quickest way to prove a particular small group simple; it is how [[grp.zoo.psl2-f7-classes-and-simplicity]] is proved for the group of order $168$.

<!-- unit: kind=proof id=grp.zoo.a5-missing-subgroup-orders.proof-act-on-the-cosets of=grp.zoo.a5-missing-subgroup-orders check=attacked,script -->
**Proof A of the three missing orders: act on the cosets.**

*Idea.* A subgroup of index $k$ gives a homomorphism from $A_5$ to $S_k$ with kernel inside the subgroup. For $k \le 4$ the group $S_k$ is too small for the map to be injective, and a simple group has no other kernel.

Suppose $H \le A_5$ has order $15$, $20$ or $30$, so that its index $k$ is $4$, $3$ or $2$. Let $A_5$ act on the $k$ left cosets of $H$ by $g \cdot aH = gaH$. By [[grp.actions.n-factorial]] this gives a homomorphism $\varphi : A_5 \to S_k$ whose kernel is contained in $H$: an element of the kernel fixes the coset $H$, so it lies in $H$. Now $|S_k|$ is $24$, $6$ or $2$, less than $60$, so $\varphi$ is not injective. By [[grp.zoo.a5-normal-subgroups]], $\ker \varphi = A_5$. But $\ker \varphi \subseteq H \ne A_5$, a contradiction. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]], [[grp.zoo.a5-normal-subgroups]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.zoo.a5-missing-subgroup-orders.proof-element-orders-and-normalisers of=grp.zoo.a5-missing-subgroup-orders check=attacked,script -->
**Proof B: each order fails on the elements it would need.**

*Idea.* A subgroup of order $30$ would hold too many elements, one of order $15$ would need an element of order $15$, and one of order $20$ would normalise a subgroup of order $5$ whose normaliser is too small.

*Order $30$.* A subgroup $H$ of order $30$ has index $2$, so it contains $g^2$ for every $g \in A_5$ ([[grp.zoo.index-two-subgroup-contains-squares]]). An element $g$ of odd order $m$ is a square: $g = (g^{(m+1)/2})^2$, because $g^{m+1} = g$. By [[grp.zoo.a5-classes]], $A_5$ has $1 + 20 + 24 = 45$ elements of odd order, so $H$ would contain at least $45 > 30$ elements.

*Order $15$.* A group of order $15$ is cyclic ([[grp.sylow.order-pq]], since $3$ does not divide $5 - 1$), so it has an element of order $15$. The element orders in $A_5$ are $1, 2, 3, 5$.

*Order $20$.* Let $H$ have order $20$. The number of subgroups of order $5$ in $H$ divides $4$ and is $1$ modulo $5$ ([[grp.sylow.counting]]), so it is $1$, and that subgroup $P$ is normal in $H$. Hence $H \le N_{A_5}(P)$. Now count the conjugates of $P$. Each subgroup of order $5$ contains four $5$-cycles and two different ones share only $e$, so there are $24 / 4 = 6$ of them. Each is $\langle y \rangle$ for a $5$-cycle $y$ in the class of $x$ (if $y$ lies in the other class then $y^2$ lies in the class of $x$, by part 3 of [[grp.zoo.a5-classes]], and $\langle y^2 \rangle = \langle y \rangle$); so each is $g \langle x \rangle g^{-1}$ for some $g \in A_5$, and all six are conjugate. Letting $A_5$ act on its subgroups by conjugation, [[grp.actions.orbit-stabiliser]] gives $[A_5 : N_{A_5}(P)] = 6$, so $|N_{A_5}(P)| = 10 < 20$. $\blacksquare$

*Uses.* [[grp.zoo.index-two-subgroup-contains-squares]], [[grp.zoo.a5-classes]], [[grp.sylow.order-pq]], [[grp.sylow.counting]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Contradiction, once for each order.

**Comparing the two proofs.** Proof A is one argument for all three orders, and it uses only that $A_5$ is simple and that $60 > 4!$; Proof B uses no simplicity and needs a different fact for each order. Proof A generalises at once: a simple group of order $n$ has no proper subgroup of index $k$ whenever $n$ does not divide $k!$, which is how [[tech.compare-the-order-with-n-factorial]] is used in the Sylow cluster. Proof B shows what Proof A hides: the order-$30$ case is the same argument that shows $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), and the order-$20$ case computes the normaliser $N_{A_5}(P)$, which is the dihedral subgroup of order $10$ in the next theorem.

<!-- unit: kind=proof id=grp.zoo.a5-subgroups.proof-sort-by-order of=grp.zoo.a5-subgroups check=attacked,script -->
**Proof of the theorem on all subgroups of $A_5$: sort by order.**

*Idea.* Run through the divisors of $60$. Small orders are counted from the element census; orders $6$ and $10$ are forced to be normalisers; order $12$ is forced to fix a point; $15$, $20$, $30$ do not occur.

By [[grp.cosets.lagrange]] the order of a subgroup is a divisor of $60$: $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. There is none of order $15$, $20$ or $30$ ([[grp.zoo.a5-missing-subgroup-orders]]). The element census is that of [[grp.zoo.a5-classes]]: $15$ elements of order $2$, $20$ of order $3$, $24$ of order $5$, and no others besides $e$.

*Orders $2$, $3$, $5$.* A group of prime order $p$ is cyclic, generated by any of its $p - 1$ non-identity elements, and two different subgroups of order $p$ share only $e$. So the subgroups of order $p$ are counted by dividing the number of elements of order $p$ by $p - 1$: $15/1 = 15$, $20/2 = 10$, $24/4 = 6$.

*Order $4$.* $A_5$ has no element of order $4$, so every non-identity element of a subgroup $H$ of order $4$ has order $2$, and $H$ is abelian ([[grp.foundations.exponent-two-abelian]]). Let $c = (a\,b)(p\,q) \in H$, with fifth point $r$. Then $H \le C_{A_5}(c) = \lbrace e, (a\,b)(p\,q), (a\,p)(b\,q), (a\,q)(b\,p) \rbrace$ (part 2 of [[grp.zoo.a5-classes]], relabelled), which has order $4$, so $H$ is this group: the identity with the three double transpositions fixing $r$. There is one for each of the $5$ points, and each is a Klein four-group ([[grp.zoo.v4]]).

*Order $6$.* $A_5$ has no element of order $6$. By Cauchy's theorem ([[grp.actions.cauchy]]) a subgroup $H$ of order $6$ contains an element of order $3$, a $3$-cycle $c = (a\,b\,p)$; let $q, r$ be the other two points. The subgroup $\langle c \rangle$ has index $2$ in $H$, so it is normal in $H$ ([[grp.cosets.index-two-normal]]), and $H \le N_{A_5}(\langle c \rangle)$. The $10$ subgroups of order $3$ are all conjugate, because the $3$-cycles form one class, so by [[grp.actions.orbit-stabiliser]] for the action on subgroups by conjugation, $|N_{A_5}(\langle c \rangle)| = 60/10 = 6$. Hence $H = N_{A_5}(\langle c \rangle)$: there is exactly one subgroup of order $6$ containing each subgroup of order $3$. Conversely $H$ contains only one subgroup of order $3$: two different subgroups $K, K'$ of order $3$ meet only in $e$ ([[grp.cosets.lagrange]]), and the nine products $k k'$ with $k \in K$, $k' \in K'$ are different (if $k k' = l l'$ then $l^{-1} k = l' k'^{-1} \in K \cap K' = \lbrace e \rbrace$), which is more than $6$. So $K \mapsto N_{A_5}(K)$ is a bijection from the $10$ subgroups of order $3$ to the subgroups of order $6$, and there are $10$ of these. To describe it: $t = (a\,b)(q\,r)$ satisfies $t c t^{-1} = (b\,a\,p) = c^{-1}$ by relabelling, so $t$ normalises $\langle c \rangle$; the subgroup generated by $c$ and $t$ has elements of orders $2$ and $3$, so its order is at least $6$, and it lies in $N_{A_5}(\langle c \rangle)$; so $N_{A_5}(\langle c \rangle) = \langle c, t \rangle$. Its six elements are $c^k$ and $c^k t$ for $k = 0, 1, 2$, and each $c^k t$ is an involution, because $(c^k t)^2 = c^k (t c^k t^{-1}) = c^k c^{-k} = e$; this shows again that $c$ and $c^{-1}$ are its only elements of order $3$. Restricting its elements to $\lbrace a, b, p \rbrace$ is an injective homomorphism into the symmetric group of those three points (an even permutation fixing $a$, $b$ and $p$ is $e$, since $(q\,r)$ is odd), and both sides have order $6$, so it is isomorphic to $S_3$ ([[grp.zoo.s3]]).

*Order $10$.* In the same way, a subgroup $H$ of order $10$ contains a subgroup $P$ of order $5$, of index $2$ and so normal in $H$, and $H \le N_{A_5}(P)$, which has order $10$ (shown in Proof B of [[grp.zoo.a5-missing-subgroup-orders]]). So $H = N_{A_5}(P)$. As for order $6$, $H$ contains only one subgroup of order $5$, since two different ones would give $25 > 10$ different products; so $P \mapsto N_{A_5}(P)$ is a bijection from the $6$ subgroups of order $5$ to the subgroups of order $10$, and there are $6$ of these. For $P = \langle x \rangle$ with $x = (1\,2\,3\,4\,5)$, the element $(2\,5)(3\,4)$ carries $x$ to $x^{-1}$ ([[grp.zoo.a5-classes]]), so it lies in $N_{A_5}(P)$; the subgroup generated by $x$ and $(2\,5)(3\,4)$ has elements of orders $5$ and $2$, so its order is at least $10$, and it lies in $N_{A_5}(P)$, of order $10$; so $N_{A_5}(P) = \langle x, (2\,5)(3\,4) \rangle$. With the points placed in order round a regular pentagon, $x$ is the rotation by a fifth of a turn and $(2\,5)(3\,4)$ is the reflection in the line through corner $1$; so this subgroup is the symmetry group $D_5$ of the pentagon ([[grp.zoo.dn]]), whose five elements other than the rotations are the five reflections, all involutions.

*Order $12$.* Let $H$ have order $12$ and let it act on the five points. The orbits partition the five points and each has size dividing $12$ ([[grp.actions.orbit-stabiliser]]), so the sizes are among $1, 2, 3, 4$ and add up to $5$. If no orbit has size $1$, the sizes are $2$ and $3$: say $H$ maps $\lbrace a, b \rbrace$ and $\lbrace p, q, r \rbrace$ to themselves. The permutations that do so are the $2 \cdot 6 = 12$ products of a permutation of $\lbrace a, b \rbrace$ with one of $\lbrace p, q, r \rbrace$, and exactly half of them are even, because $(a\,b)$ is odd and multiplying by it is a bijection between the even ones and the odd ones. So $|H| \le 6$, a contradiction. Hence $H$ fixes some point $i$, $H \le (A_5)_i$, and $(A_5)_i$ consists of the even permutations of the other four points, so it has order $12$ and is a copy of $A_4$ ([[grp.zoo.a4]]). So $H = (A_5)_i$: there are $5$.

*Total.* $1 + 15 + 10 + 5 + 6 + 10 + 6 + 5 + 1 = 59$.

*One class for each order.* For orders $2$, $3$ and $5$ this holds because the generators can be chosen in one class (for order $5$, as in Proof B of [[grp.zoo.a5-missing-subgroup-orders]]). The subgroups of orders $4$ and $12$ are attached to points, and $g (A_5)_i g^{-1} = (A_5)_{g(i)}$ ([[grp.actions.stabilisers-conjugate]]); likewise $g V g^{-1}$ is the four-group fixing $g(i)$ when $V$ is the one fixing $i$. Since $A_5$ moves any point to any other (by a $5$-cycle), these subgroups are conjugate. The subgroups of orders $6$ and $10$ are normalisers of conjugate subgroups, and $g N_{A_5}(K) g^{-1} = N_{A_5}(g K g^{-1})$, so they are conjugate.

*Maximal subgroups.* A subgroup of order $12$ could lie only in a subgroup whose order is a multiple of $12$ dividing $60$, and the only such multiple other than $12$ is $60$; so it is maximal. A subgroup of order $10$ could lie only in one of order $20$, $30$ or $60$; so it is maximal. A subgroup $H$ of order $6$ could lie only in one of order $12$, $30$ or $60$. Those of order $12$ are copies of $A_4$, which has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]); so $H$ is maximal. (Also visible directly: $\langle c, t \rangle$ moves all five points, so it lies in no point stabiliser.) The others are not maximal: a subgroup of order $2$ lies in a four-group, one of order $3$ in its normaliser of order $6$, one of order $4$ in a point stabiliser, one of order $5$ in its normaliser of order $10$, and $\lbrace e \rbrace$ lies in any of them. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.a5-missing-subgroup-orders]], [[grp.zoo.a5-classes]], [[grp.foundations.exponent-two-abelian]], [[grp.actions.cauchy]], [[grp.cosets.index-two-normal]], [[grp.cosets.normaliser]], [[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.permutations.a4-no-subgroup-of-order-6]].
*Packaging.* Direct: a case split over the divisors of $60$.

<!-- unit: kind=proof id=grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes of=grp.zoo.a5-icosahedron check=attacked,script -->
**Proof of the theorem on the icosahedron: count the rotations, then act on five cubes.**

*Idea.* Count $G$ from the orbit and the stabiliser of a vertex, and sort its elements by their axes. Then find five objects that $G$ permutes, the five triples of perpendicular edge axes, and show that only the identity fixes all five. A faithful action of a group of order $60$ on five objects lands in $A_5$, because $A_5$ has no subgroup of order $30$.

*Facts of geometry taken as known.* (G1) The rotations of space about axes through $O$, with the identity, are exactly the linear maps given by orthogonal $3 \times 3$ matrices of determinant $1$; they preserve lengths and angles. (G2) A rotation other than the identity fixes exactly the points of its axis. (G3) The composite of two such rotations, and the inverse of one, is again one or the identity; the inverse of a rotation is the rotation about the same axis through the opposite angle.

Write $\mathcal{V}$ for the set of twelve points, and call two of them *neighbours* when their distance is $2$. Throughout, $\varphi^2 = \varphi + 1$ is used to simplify.

*Step 1: $G$ is a group, and it is transitive on $\mathcal{V}$.* By (G3), composites and inverses of elements of $G$ are rotations or the identity, and they carry $\mathcal{V}$ to itself; so $G$ is a group. The matrices of $C : (x, y, z) \mapsto (z, x, y)$ and of $D_1 = \mathrm{diag}(1, -1, -1)$, $D_2 = \mathrm{diag}(-1, 1, -1)$, $D_3 = \mathrm{diag}(-1, -1, 1)$ are orthogonal of determinant $1$, so these maps are rotations by (G1). Each $D_i$ changes two signs, so it carries each of the three families $(0, \pm 1, \pm \varphi)$, $(\pm 1, \pm \varphi, 0)$, $(\pm \varphi, 0, \pm 1)$ to itself; $C$ carries the first family to the third, the third to the second and the second to the first. So all four lie in $G$. Starting from $v_0 = (0, 1, \varphi)$, the maps $D_1, D_2, D_3$ reach the four points $(0, \pm 1, \pm \varphi)$, and $C$ and $C^2$ carry these to the other two families. So the orbit of $v_0$ is $\mathcal{V}$.

*Step 2: the stabiliser of $v_0$ has $5$ elements.* The squared distance from $v_0$ to $(0, -1, \varphi)$ is $4$; to $(\pm 1, \varphi, 0)$ it is $1 + (\varphi - 1)^2 + \varphi^2 = 2\varphi^2 - 2\varphi + 2 = 4$; to $(\pm \varphi, 0, 1)$ it is $\varphi^2 + 1 + (\varphi - 1)^2 = 4$; to each of the six other points it is $4\varphi + 4$ or $4 + 4\varphi^2$, neither of which is $4$: to $(0, 1, -\varphi)$ it is $4\varphi^2 = 4\varphi + 4$; to $(\pm 1, -\varphi, 0)$ it is $1 + (1 + \varphi)^2 + \varphi^2$ and to $(\pm \varphi, 0, -1)$ it is $\varphi^2 + 1 + (1 + \varphi)^2$, both $2\varphi^2 + 2\varphi + 2 = 4\varphi + 4$; and to the opposite point $-v_0 = (0, -1, -\varphi)$ it is $4 + 4\varphi^2$. So $v_0$ has exactly five neighbours,

$$w_1 = (1, \varphi, 0),\quad w_2 = (-1, \varphi, 0),\quad w_3 = (-\varphi, 0, 1),\quad w_4 = (0, -1, \varphi),\quad w_5 = (\varphi, 0, 1).$$

An element of $G_{v_0}$ preserves distances, so it permutes these five. If $g, h \in G_{v_0}$ have $g(w_1) = h(w_1)$, then $h^{-1}g$ fixes $v_0$ and $w_1$, which do not lie on one line through $O$, so $h^{-1}g = e$ by (G2). Hence $g \mapsto g(w_1)$ is injective on $G_{v_0}$ and $|G_{v_0}| \le 5$. Now let

$$R = \frac{1}{2} \begin{pmatrix} \varphi - 1 & -\varphi & 1 \\ \varphi & 1 & \varphi - 1 \\ -1 & \varphi - 1 & \varphi \end{pmatrix} .$$

Its columns have length $1$ and are pairwise perpendicular (for instance the first has squared length $\tfrac14((\varphi - 1)^2 + \varphi^2 + 1) = \tfrac14 (2\varphi^2 - 2\varphi + 2) = 1$), and its determinant is $1$, so it is a rotation. It fixes $v_0$: the first entry of $R v_0$ is $\tfrac12(-\varphi + \varphi) = 0$, the second $\tfrac12(1 + \varphi^2 - \varphi) = 1$, the third $\tfrac12(\varphi - 1 + \varphi^2) = \varphi$. It sends $w_1 \mapsto w_2 \mapsto w_3 \mapsto w_4 \mapsto w_5 \mapsto w_1$; for instance $R w_1 = \tfrac12(\varphi - 1 - \varphi^2,\ \varphi + \varphi,\ -1 + \varphi^2 - \varphi) = (-1, \varphi, 0) = w_2$. Being linear, it fixes $-v_0$ and sends $-w_k \mapsto -w_{k+1}$. These are all twelve points, so $R \in G_{v_0}$, and $R$ moves $w_1$ round a cycle of length $5$, so $R, R^2, \dots, R^5 = e$ are five different elements of $G_{v_0}$. So $G_{v_0} = \langle R \rangle$ has order $5$.

*Step 3: $|G| = 60$.* By [[grp.actions.orbit-stabiliser]], $|G| = |G \cdot v_0| \cdot |G_{v_0}| = 12 \times 5$.

*Step 4: faces and edges.* Since $G$ is transitive on $\mathcal{V}$ and preserves distances, every point has exactly five neighbours. Call a pair of neighbours an *edge* and a set of three pairwise neighbours a *face*. There are $12 \times 5 / 2 = 30$ edges. Among the neighbours of $v_0$, $w_k$ and $w_{k+1}$ are neighbours (indices modulo $5$; for instance $w_1$ and $w_2$ are at distance $2$, and $R$ carries each such pair to the next), and $w_k$, $w_{k+2}$ are not ($w_1$ and $w_3$ are at squared distance $(1 + \varphi)^2 + \varphi^2 + 1 = 4\varphi + 4$); so there are $5$ faces at $v_0$, hence at every point, and $12 \times 5 / 3 = 20$ faces. Let $f$ be a face with corner $u$, and $\varepsilon$ an edge with end $u$. The stabiliser $G_u$ is generated by a rotation that moves the five neighbours of $u$ round a $5$-cycle (Step 2, carried to $u$ by an element of $G$), so no element of $G_u$ other than $e$ carries the face $f$ or the edge $\varepsilon$ to itself. So $g \mapsto g(u)$ is injective on $G_f$ (if $g(u) = h(u)$ with $g, h \in G_f$ then $h^{-1}g \in G_f \cap G_u = \lbrace e \rbrace$), with values among the $3$ corners of $f$; likewise on $G_\varepsilon$, with values among the $2$ ends. So $|G_f| \le 3$ and $|G_\varepsilon| \le 2$, and by [[grp.actions.orbit-stabiliser]] the orbit of $f$ has at least $20$ faces and that of $\varepsilon$ at least $30$ edges. So $G$ is transitive on faces and on edges, with $|G_f| = 3$ and $|G_\varepsilon| = 2$.

*Step 5: the census.* The map $x \mapsto -x$ carries $\mathcal{V}$ to itself and preserves distances, so it carries faces to faces and edges to edges. The non-identity elements of $G_v$ (four of them, of order $5$) fix $v$, so they are rotations about the line through $v$ and $-v$, and $G_v = G_{-v}$ by linearity. The non-identity elements of $G_f$ (two, of order $3$) fix the centre of $f$, the average of its corners, so they are rotations about the line through the centres of $f$ and $-f$. The non-identity element of $G_\varepsilon$ (one, of order $2$) fixes the midpoint of $\varepsilon$ and is the half turn about the line through the midpoints of $\varepsilon$ and $-\varepsilon$. Each axis meets the twelve points, the twenty face centres and the thirty edge midpoints in at most two points, one on each side of $O$, because the points of each kind are all at the same distance from $O$ (each vertex at squared distance $1 + \varphi^2$; the face centres, and the edge midpoints, because $G$ is transitive on faces and on edges and preserves distances). So the pairs $\pm v$, $\pm f$, $\pm \varepsilon$ give $12/2 = 6$ vertex axes, $20/2 = 10$ face axes and $30/2 = 15$ edge axes. Rotations about different axes are different by (G2), and rotations of different orders are different, so these give $6 \times 4 + 10 \times 2 + 15 \times 1 = 59$ different elements of $G$. With $e$ that is $60 = |G|$: every element of $G$ is one of them. This proves part 1. In particular every element of order $2$ in $G$ is the half turn about an edge axis, and every element of order $3$ is a rotation about a face axis.

*Step 6: five triples of perpendicular edge axes.* The edge with ends $(0, \pm 1, \varphi)$ has midpoint $(0, 0, \varphi)$, so the $z$-axis is an edge axis; likewise the $x$-axis (through $(\varphi, 0, 0)$, the midpoint of the edge with ends $(\varphi, 0, \pm 1)$) and the $y$-axis (through $(0, \varphi, 0)$). An edge axis is perpendicular to the $z$-axis exactly when the midpoint of its edge has $z$-coordinate $0$, that is, when the two ends of the edge have opposite $z$-coordinates. The $z$-coordinates of the points of $\mathcal{V}$ are $0$, $\pm 1$ and $\pm \varphi$. Two points with $z = 0$ are neighbours only as $(\pm 1, \varphi, 0)$ or as $(\pm 1, -\varphi, 0)$, giving the $y$-axis; a point with $z = 1$ and one with $z = -1$ are neighbours only as $(\varphi, 0, \pm 1)$ or $(-\varphi, 0, \pm 1)$, giving the $x$-axis; a point with $z = \varphi$ and one with $z = -\varphi$ are never neighbours (their squared distance is $4\varphi^2$ or $4 + 4\varphi^2$). So exactly two edge axes are perpendicular to the $z$-axis, the $x$-axis and the $y$-axis, and they are perpendicular to each other. Every edge axis is $g(z\text{-axis})$ for some $g \in G$, by Step 4, and $g$ preserves angles and permutes the edge axes; so every edge axis is perpendicular to exactly two others, which are perpendicular to each other. Hence "equal or perpendicular" is an equivalence relation on the $15$ edge axes (if $\ell \perp m$ and $m \perp n$ with $\ell \ne n$, then $\ell$ and $n$ are the two axes perpendicular to $m$, so $\ell \perp n$), and each class is a triple of mutually perpendicular axes. There are $15 / 3 = 5$ triples. Call them $\mathcal{T}_1, \dots, \mathcal{T}_5$, with $\mathcal{T}_1$ the three coordinate axes.

The centre of the face with corners $v_0, w_1, w_5$ is $\tfrac13(1 + \varphi)(1, 1, 1)$; applying $D_1, D_2, D_3$ and $x \mapsto -x$ shows that the eight points $\tfrac13 \varphi^2 (\pm 1, \pm 1, \pm 1)$ are face centres. They are the corners of a cube whose face axes are the coordinate axes, $\mathcal{T}_1$. An element $g \in G$ carries this cube to a cube with corners at face centres and face axes $g(\mathcal{T}_1)$, and $g(\mathcal{T}_1)$ is a set of three mutually perpendicular edge axes, so it is one of the triples. Every triple is of this form: it contains an edge axis, which is $g(z\text{-axis})$ for some $g \in G$ by Step 4, and the only triple containing $g(z\text{-axis})$ is $g(\mathcal{T}_1)$. So each triple is the set of face axes of an inscribed cube, as the theorem says. The rest of the proof uses only the triples.

*Step 7: $G$ is transitive on the triples, and the stabiliser of $\mathcal{T}_1$ is $T = \langle C, D_1 \rangle$.* Every $g \in G$ permutes the edge axes and preserves perpendicularity, so it permutes the five triples; this is an action of $G$ on $\lbrace \mathcal{T}_1, \dots, \mathcal{T}_5 \rbrace$, recorded by a homomorphism $\rho : G \to S_5$. The twelve elements of $T$, namely $e$, the half turns $D_1, D_2, D_3$ and the eight rotations $C^{\pm 1} D_i$ and $C^{\pm 1}$ by a third of a turn about the lines through $(\pm 1, \pm 1, \pm 1)$, permute the coordinate axes, so they fix $\mathcal{T}_1$. The rotation $R$ does not: the third column of $R$ shows $R(0, 0, 1) = \tfrac12 (1, \varphi - 1, \varphi)$, which is on no coordinate axis. The orbit of $\mathcal{T}_1$ under $\langle R \rangle$, a group of order $5$, has size dividing $5$ and greater than $1$, so it is all five triples. By [[grp.actions.orbit-stabiliser]] the stabiliser of $\mathcal{T}_1$ has $60/5 = 12$ elements, so it is $T$. Note that $T$ has no element of order $5$.

*Step 8: the action is faithful.* The kernel $K$ of $\rho$ is a normal subgroup of $G$ contained in $T$, so $|K| \le 12$ and $K$ has no element of order $5$. Suppose $K \ne \lbrace e \rbrace$, and take $k \in K$ with $k \ne e$; replacing $k$ by a power, $k$ has order $2$ or $3$. If $k$ has order $2$, it is the half turn about an edge axis $\ell$ (Step 5). For any edge axis $m$ choose $g \in G$ with $g(\ell) = m$; then $g k g^{-1}$ has order $2$ and fixes every point of $m$, so it is the half turn about $m$, and it lies in $K$ because $K$ is normal. So $K$ contains all $15$ half turns and $e$, and $|K| \ge 16 > 12$. If $k$ has order $3$, the same argument with the $10$ face axes, on which $G$ is transitive, puts in $K$ a rotation of order $3$ about every face axis, and with each its inverse, a different rotation about the same axis: $20$ elements of order $3$ and $e$, so $|K| \ge 21 > 12$. Both are impossible, so $K = \lbrace e \rbrace$ and $\rho$ is injective.

*Step 9: the image is $A_5$.* The image $\rho(G)$ is a subgroup of $S_5$ of order $60$. The elements of $\rho(G) \cap A_5$ form the kernel of the sign restricted to $\rho(G)$, a subgroup of index $1$ or $2$ in $\rho(G)$, so of order $60$ or $30$. $A_5$ has no subgroup of order $30$ ([[grp.zoo.a5-missing-subgroup-orders]]), so $\rho(G) \cap A_5 = \rho(G)$, that is $\rho(G) \le A_5$, and the orders are equal. So $\rho : G \to A_5$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.zoo.a5-missing-subgroup-orders]], [[grp.homs.injective-iff-trivial-kernel]], and the facts of geometry (G1) to (G3).
*Packaging.* Direct: a count by orbit and stabiliser, a sorting by axes, and a faithful action whose image is identified by its order.

One proof only is given here. Two proofs are planned for the dodecahedron in [[grp.actions.dodecahedron-is-a5]]; the dodecahedron whose corners are the twenty face centres of $\mathcal{I}$ has the same rotations as $\mathcal{I}$. The first acts on the same five inscribed cubes as the proof above but identifies the image differently: it finds the permutation that each kind of rotation makes of the cubes, which shows that the action is faithful and that its image contains all twenty $3$-cycles, which generate $A_5$. The second sorts the rotations by angle into sets of sizes $1, 15, 20, 12, 12$, each inside one class, shows by the class-size test of [[grp.zoo.a5-normal-subgroups]] that the group is simple, and deduces that the action on the five cubes is faithful with image in $A_5$.

<!-- unit: kind=proof id=grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers of=grp.zoo.a5-automorphisms check=attacked,script -->
**Proof of the theorem on automorphisms: follow the point stabilisers.**

*Idea.* An automorphism of $A_5$ permutes the subgroups of order $12$, and these are the five point stabilisers. So it gives a permutation $\pi$ of the five points, and the automorphism must be conjugation by $\pi$.

Write $H_i = (A_5)_i$ for the stabiliser of the point $i$ in $A_5$. For $s \in S_5$ and every $i$,

$$s H_i s^{-1} = H_{s(i)} , \qquad (\ast)$$

because $s (S_5)_i s^{-1} = (S_5)_{s(i)}$ ([[grp.actions.stabilisers-conjugate]]) and conjugation by $s$ carries $A_5$ to itself. The five subgroups $H_i$ are different: $i$ is the only point fixed by every element of $H_i$, since $H_i$ contains a $3$-cycle moving any given point other than $i$.

*$s \mapsto c_s$ is a homomorphism into $\mathrm{Aut}(A_5)$.* $c_s$ is the restriction to the normal subgroup $A_5$ of the automorphism $g \mapsto s g s^{-1}$ of $S_5$ ([[grp.homs.conjugation-automorphism]]), so it is an automorphism of $A_5$, and $c_{st} = c_s c_t$.

*It is injective.* If $c_s$ is the identity, then $s H_i s^{-1} = H_i$ for every $i$, so $H_{s(i)} = H_i$ by $(\ast)$, so $s(i) = i$ for every $i$, and $s = e$.

*It is surjective.* Let $\alpha$ be an automorphism of $A_5$. It carries subgroups of order $12$ to subgroups of order $12$, and these are exactly $H_1, \dots, H_5$ ([[grp.zoo.a5-subgroups]]). So there is a permutation $\pi$ of the points with $\alpha(H_i) = H_{\pi(i)}$ for each $i$. Let $g \in A_5$. Apply $\alpha$ to $(\ast)$ with $s = g$:

$$\alpha(g)\, H_{\pi(i)}\, \alpha(g)^{-1} = \alpha(g H_i g^{-1}) = \alpha(H_{g(i)}) = H_{\pi(g(i))} .$$

By $(\ast)$ with $s = \alpha(g)$, the left side is $H_{\alpha(g)(\pi(i))}$. The $H_j$ are different, so $\alpha(g)(\pi(i)) = \pi(g(i))$ for every $i$; that is, $\alpha(g)\pi = \pi g$, or $\alpha(g) = \pi g \pi^{-1} = c_\pi(g)$. So $\alpha = c_\pi$.

*The inner automorphisms.* They are the $c_s$ with $s \in A_5$, the image of a subgroup of index $2$. If conjugation by $(1\,2)$ were inner, $c_{(1\,2)} = c_h$ for some $h \in A_5$, and injectivity would give $(1\,2) = h$, which is odd. $\blacksquare$

*Uses.* [[grp.actions.stabilisers-conjugate]], [[grp.homs.conjugation-automorphism]], [[grp.zoo.a5-subgroups]].
*Packaging.* Direct: the automorphism is identified by its action on a family of subgroups that it must permute.

One proof only is given. The same argument with the five Sylow $2$-subgroups $V_i$ (the four-groups, also attached to the points) in place of the $H_i$ works as well; with the six subgroups of order $5$ it gives a map from $\mathrm{Aut}(A_5)$ to $S_6$ instead, which, through $\mathrm{Aut}(A_5) \cong S_5$, is the action of $S_5$ on its six subgroups of order $5$ explored in Exercise 16 (they are also the six subgroups of order $5$ of $A_5$, since every $5$-cycle is even).

<!-- unit: kind=proof id=grp.zoo.s5-normal-subgroups-and-subgroups.proof-intersect-with-a5 of=grp.zoo.s5-normal-subgroups-and-subgroups check=attacked,script -->
**Proof of the theorem on $S_5$: intersect with $A_5$.**

*Idea.* A normal subgroup of $S_5$ meets $A_5$ in a normal subgroup of $A_5$, which is $1$ or $A_5$. In the first case the sign is injective on it, so it has at most two elements, and an element of order $2$ in it would be central.

*Part 1.* Let $N$ be a normal subgroup of $S_5$. Then $N \cap A_5$ is normal in $A_5$, so it is $\lbrace e \rbrace$ or $A_5$ ([[grp.zoo.a5-normal-subgroups]]). If $N \cap A_5 = A_5$, then $A_5 \le N$, so $|N|$ is a multiple of $60$ dividing $120$, and $N$ is $A_5$ or $S_5$. If $N \cap A_5 = \lbrace e \rbrace$, the sign restricted to $N$ is a homomorphism $N \to \lbrace 1, -1 \rbrace$ with kernel $N \cap A_5 = \lbrace e \rbrace$, so it is injective ([[grp.homs.injective-iff-trivial-kernel]]) and $|N| \le 2$. If $N = \lbrace e, t \rbrace$ with $t \ne e$, then for each $g \in S_5$ the conjugate $g t g^{-1}$ lies in $N$ and is not $e$, so it is $t$; then $t$ is central, but the centre of $S_5$ is trivial ([[grp.zoo.s5-classes]]). So $N = \lbrace e \rbrace$. A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]) of order $60$, so it is $A_5$.

*Part 2.* $S_5 / A_5$ has order $2$, so it is abelian, and the derived subgroup $S_5'$ is contained in $A_5$ ([[grp.solvable.derived-subgroup]]). It is normal in $S_5$, and it is not $\lbrace e \rbrace$, because $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$ differ. By part 1, $S_5' = A_5$.

*Part 3.* Let $P = \langle x \rangle$ with $x = (1\,2\,3\,4\,5)$. The six subgroups of order $5$ are the $\langle y \rangle$ with $y$ a $5$-cycle (each contains four of the $24$ five-cycles, and two of them share only $e$). All $5$-cycles are conjugate in $S_5$ ([[grp.zoo.s5-classes]]), and $y = s x s^{-1}$ gives $\langle y \rangle = s P s^{-1}$, so $S_5$ permutes the six subgroups transitively by conjugation. The stabiliser of $P$ under this action is $N_{S_5}(P)$, so by [[grp.actions.orbit-stabiliser]] $|N_{S_5}(P)| = 120/6 = 20$. The same holds for each of the six subgroups of order $5$.

Conversely let $H \le S_5$ have order $20$. By [[grp.sylow.counting]] the number of subgroups of order $5$ in $H$ divides $4$ and is $1$ modulo $5$, so $H$ has exactly one, $Q$, and it is normal in $H$. Then $H \le N_{S_5}(Q)$, and both have order $20$, so $H = N_{S_5}(Q)$. In particular $N_{S_5}(Q)$ contains only one subgroup of order $5$, namely $Q$, so the six normalisers are different: there are exactly six subgroups of order $20$. Each contains a $5$-cycle, whose powers carry $1$ to every point, so each is transitive.

For $P$: relabelling gives $(1\,2\,4\,3)\, x\, (1\,2\,4\,3)^{-1} = (2\,4\,1\,3\,5) = (1\,3\,5\,2\,4) = x^2$, so $(1\,2\,4\,3) \in N_{S_5}(P)$. The subgroup generated by $x$ and $(1\,2\,4\,3)$ has elements of orders $5$ and $4$, so its order is a multiple of $20$; it lies in $N_{S_5}(P)$, so it is $N_{S_5}(P)$. With the points labelled by residues modulo $5$ ($5$ standing for $0$), $x$ is $i \mapsto i + 1$ and $(1\,2\,4\,3)$ is $i \mapsto 2i$ (it sends $1 \mapsto 2 \mapsto 4 \mapsto 8 = 3 \mapsto 6 = 1$ and fixes $0$). The twenty maps $i \mapsto ai + b$ with $a \in \lbrace 1, 2, 3, 4 \rbrace$ and $b$ a residue are different permutations, they contain both generators, and composites and inverses of such maps are again such maps; so they form a subgroup of order $20$ containing $\langle x, (1\,2\,4\,3) \rangle$, and it is $N_{S_5}(P)$. $\blacksquare$

*Uses.* [[grp.zoo.a5-normal-subgroups]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.zoo.s5-classes]], [[grp.cosets.index-two-normal]], [[grp.solvable.derived-subgroup]], [[grp.actions.orbit-stabiliser]], [[grp.sylow.counting]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct; part 1 is a case split on $N \cap A_5$.

One proof only is given. The class-size test of the pair does not settle part 1 on its own: it passes the sum $1 + 15 + 24 = 40$, which is not the order of a subgroup ([[grp.permutations.false-class-arithmetic-proves-s5]], and Exercise 7).

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-a5-generated-by-orders-three-and-five check=attacked,script -->
**Example (any element of order $3$ and any element of order $5$ generate $A_5$).** Let $u, v \in A_5$ have orders $3$ and $5$, and let $H = \langle u, v \rangle$. By [[grp.cosets.lagrange]], $3$ and $5$ divide $|H|$, so $15$ does, and $|H|$ is $15$, $30$ or $60$. There is no subgroup of order $15$ or $30$ ([[grp.zoo.a5-missing-subgroup-orders]]), so $H = A_5$. For instance $(1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$, so $(1\,2\,3)$ and $(3\,4\,5)$ already generate $A_5$: the subgroup they generate contains elements of orders $3$ and $5$. The argument fails for other pairs of orders: $(1\,2\,3\,4\,5)$ and $(2\,5)(3\,4)$ generate only the subgroup $D_5$ of order $10$, and two elements of order $3$ may generate a subgroup $A_4$, such as $(1\,2\,3)$ and $(2\,3\,4)$, which both fix $5$.

<!-- unit: kind=example id=grp.zoo.eg-s5-series check=attacked,script -->
**Example (series of $S_5$, and why neither group is solvable).** By [[grp.zoo.s5-normal-subgroups-and-subgroups]] and [[grp.zoo.a5-normal-subgroups]], the only chain of subgroups of $S_5$, each normal in the next, with simple factors, is $S_5 > A_5 > \lbrace e \rbrace$, with factors $C_2$ and $A_5$. The derived series is $S_5 > A_5 = A_5' = A_5'' = \cdots$: it stops at $A_5$ and never reaches $\lbrace e \rbrace$, so neither $S_5$ nor $A_5$ is solvable ([[grp.solvable.solvable-group]]). Compare $S_4 > A_4 > V > \lbrace e \rbrace$, whose factors are all abelian ([[grp.zoo.eg-s4-series]]).

<!-- unit: kind=example id=grp.zoo.eg-icosahedron-classes-by-angle check=attacked,script -->
**Example (the two classes of $5$-cycles seen on the icosahedron).** The isomorphism $\rho : G \to A_5$ of [[grp.zoo.a5-icosahedron]] carries conjugacy classes to conjugacy classes, and elements of order $k$ to elements of order $k$. So the $15$ half turns form one class of $G$, matching the double transpositions; the $20$ rotations by a third of a turn form one class, matching the $3$-cycles; and the $24$ rotations of order $5$ split into two classes of $12$. Geometry says which: if $r$ is the rotation by an angle $\theta$ about the axis through a vertex $v$, measured anticlockwise as seen from $v$, then $g r g^{-1}$ is the rotation by $\theta$ about the axis through $g(v)$, measured the same way, because $g$ is a rotation and preserves orientation. The rotation by $\theta$ seen from $v$ is the rotation by $-\theta$ seen from $-v$. So the $12$ rotations by a fifth of a turn, either way, about the six vertex axes form a set closed under conjugation, and so do the $12$ rotations by two fifths of a turn. Each set has $12$ elements and the classes of order-$5$ elements have $12$, so these are the two classes. The rotation $R$ of the proof (a fifth of a turn about the axis through $v_0$) and $R^{-1} = R^4$ lie in one class and $R^2$ in the other, just as $x$ and $x^{-1}$ are conjugate in $A_5$ and $x$ and $x^2$ are not.

<!-- unit: kind=false-statement id=grp.zoo.false-simple-groups-have-prime-order check=attacked,script -->
**False: "a finite simple group has prime order."**

*Why it is tempting.* A finite abelian group is simple exactly when its order is prime ([[grp.homs.simple-abelian]]), and every group met before this lesson that is simple is cyclic of prime order. All groups of order less than $60$ that are simple have prime order.

*Witness.* $A_5$ is simple ([[grp.zoo.a5-normal-subgroups]]) and has order $60 = 2^2 \cdot 3 \cdot 5$.

*Where the argument fails.* The statement is true for abelian groups because in an abelian group every subgroup is normal, so a subgroup of each prime order dividing $|G|$ (Cauchy's theorem) is a normal subgroup. In a non-abelian group a subgroup need not be normal: $A_5$ has subgroups of orders $2, 3, 4, 5, 6, 10, 12$, and none is normal. By [[grp.sylow.no-simple-below-60]], $60$ is the least order of a non-abelian simple group.

<!-- unit: kind=false-statement id=grp.zoo.false-derived-subgroup-is-always-proper check=attacked,script -->
**False: "the derived subgroup of a non-trivial finite group is a proper subgroup."**

*Why it is tempting.* In every group met so far it is: $S_3' = A_3$, $A_4' = V$, $S_4' = A_4$, and the derived subgroup of an abelian group is trivial. And for solvable groups it is always so, since the derived series must reach $\lbrace e \rbrace$.

*Witness.* $A_5' = A_5$ ([[grp.zoo.a5-normal-subgroups]]). Indeed every $3$-cycle is a commutator in $A_5$: with $a = (2\,3)(4\,5)$ and $b = (1\,2)(4\,5)$, both of order $2$, one finds $ab = (1\,3\,2)$ and $a b a^{-1} b^{-1} = (ab)^2 = (1\,2\,3)$; and the $3$-cycles generate $A_5$.

*Where the argument fails.* $G/G'$ is the largest abelian quotient of $G$. A non-trivial finite group has a non-trivial abelian quotient only if it has a proper normal subgroup with abelian quotient; a non-abelian simple group has no proper normal subgroup other than $\lbrace e \rbrace$, and $G/\lbrace e \rbrace = G$ is not abelian. So $G' = G$.

<!-- unit: kind=false-statement id=grp.zoo.false-five-cycles-form-one-class-in-a5 check=attacked,script -->
**False: "the $24$ five-cycles form one conjugacy class of $A_5$."**

*Why it is tempting.* They form one class of $S_5$, and the double transpositions and the $3$-cycles, which also form single classes of $S_5$, stay single classes in $A_5$.

*Witness.* $x = (1\,2\,3\,4\,5)$ and $x^2 = (1\,3\,5\,2\,4)$ are not conjugate in $A_5$: every permutation carrying $x$ to $x^2$ is odd, for instance $(2\,3\,5\,4)$ ([[grp.zoo.a5-classes]]). Each class of $5$-cycles in $A_5$ has $12$ elements.

*Where the argument fails.* An $S_5$-class of elements of $A_5$ stays whole in $A_5$ only if the conjugating permutations can be taken even. For the double transpositions and the $3$-cycles an odd permutation commutes with the element, so an odd conjugator can be corrected to an even one by multiplying by it; the centraliser of a $5$-cycle in $S_5$ is the cyclic group it generates, which has no odd element, so no correction is possible.

<!-- unit: kind=false-statement id=grp.zoo.false-all-proper-subgroups-solvable-means-solvable check=attacked,script -->
**False: "a finite group whose proper subgroups are all solvable is solvable."**

*Why it is tempting.* Solvability passes to subgroups and quotients, and is built up from a normal subgroup and its quotient; a minimal counterexample to a statement about solvable groups usually yields to induction on the order.

*Witness.* $A_5$. Its maximal subgroups are copies of $A_4$, $D_5$ and $S_3$ ([[grp.zoo.a5-subgroups]]), all solvable ($A_4 > V > \lbrace e \rbrace$, $D_5 > C_5 > \lbrace e \rbrace$, $S_3 > A_3 > \lbrace e \rbrace$, each with abelian factors), so every proper subgroup is solvable. But $A_5$ is not ([[grp.zoo.eg-s5-series]]).

*Where the argument fails.* Induction on the order needs a proper non-trivial normal subgroup $N$ to split $G$ into $N$ and $G/N$. A simple group has none, and its proper subgroups, however well behaved, do not assemble into the whole group. A non-solvable group all of whose proper subgroups are solvable is called minimal simple when it is simple; $A_5$ is the smallest, since no non-abelian simple group has order below $60$ ([[grp.sylow.no-simple-below-60]]).

<!-- unit: kind=false-statement id=grp.zoo.false-automorphisms-fix-each-class check=attacked,script -->
**False: "an automorphism of a group carries each conjugacy class to itself."**

*Why it is tempting.* Inner automorphisms do, by the definition of a class; and an automorphism preserves element orders and class sizes, so it can only exchange classes of the same size and order, which are rare in the small groups.

*Witness.* Conjugation by $(1\,2)$ is an automorphism of $A_5$ ([[grp.zoo.a5-automorphisms]]). It carries $x = (1\,2\,3\,4\,5)$ to $(2\,1\,3\,4\,5) = (1\,3\,4\,5\,2)$, which lies in the class of $x^2$, not in the class of $x$. So it exchanges the two classes of $5$-cycles.

*Where the argument fails.* An automorphism carries classes to classes of the same size made of elements of the same order. $A_5$ has two classes with these data equal (size $12$, order $5$), and an automorphism that is not inner is free to swap them. (In $A_4$ the outer automorphisms likewise swap the two classes of $3$-cycles.)

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List the elements of $S_5$ that commute with $(1\,2)(3\,4)$. Which of them lie in $A_5$?

<details>
<summary>Solution</summary>

**Answer.** In $S_5$: $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,2)$, $(3\,4)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$. In $A_5$: the first four.

A permutation $\sigma$ commutes with $c = (1\,2)(3\,4)$ exactly when $\sigma c \sigma^{-1} = c$. By the relabelling rule, $\sigma c \sigma^{-1} = (\sigma(1)\,\sigma(2))(\sigma(3)\,\sigma(4))$, and this equals $c$ exactly when $\sigma$ carries the pairs $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ to the same two pairs, possibly swapped. Then $\sigma$ also fixes $5$. Choose $\sigma(1)$ among $1, 2, 3, 4$ ($4$ ways); $\sigma(2)$ is the partner of $\sigma(1)$; $\sigma(3)$ is one of the other two ($2$ ways); $\sigma(4)$ is its partner. That gives $8$ permutations, the ones listed. The two transpositions and the two $4$-cycles are odd; the other four are even.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** Part 4 of [[grp.zoo.s5-classes]]; the same eight permutations, fixing $5$, are the centraliser of $(1\,2)(3\,4)$ in $S_4$ ([[grp.zoo.s4-cycle-types]]), a dihedral group of order $8$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** How many elements $\sigma$ of $S_5$, the identity included, satisfy $\sigma^2 = e$? How many satisfy $\sigma^3 = e$, $\sigma^4 = e$, $\sigma^6 = e$?

<details>
<summary>Solution</summary>

**Answer.** $26$, $21$, $56$ and $66$.

$\sigma^k = e$ exactly when the order of $\sigma$ divides $k$. From [[grp.zoo.s5-classes]] the numbers of elements of orders $1, 2, 3, 4, 5, 6$ are $1, 25, 20, 30, 24, 20$. So:

- $\sigma^2 = e$: orders $1, 2$: $1 + 25 = 26$;
- $\sigma^3 = e$: orders $1, 3$: $1 + 20 = 21$;
- $\sigma^4 = e$: orders $1, 2, 4$: $1 + 25 + 30 = 56$;
- $\sigma^6 = e$: orders $1, 2, 3, 6$: $1 + 25 + 20 + 20 = 66$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The same counts for $S_4$ come from [[grp.zoo.s4-cycle-types]]. The number of solutions of $\sigma^k = e$ in a finite group is always a multiple of $\gcd(k, |G|)$ (Frobenius); here $26$, $21$, $56$, $66$ are multiples of $2$, $3$, $4$, $6$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a reason or a witness for each.

(a) $A_5$ has an element of order $6$.
(b) $S_5$ has an element of order $6$.
(c) $A_5$ has an element of order $4$.
(d) Every element of order $2$ in $A_5$ fixes exactly one of the five points.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True.

The order of a permutation is the least common multiple of its cycle lengths, and the cycle lengths of a permutation of five points add up to $5$.

(a) and (b) Order $6$ needs a cycle of length $6$, impossible, or cycles of lengths $2$ and $3$, which use all five points: the type $3 + 2$. That type is odd, as the product of an even $3$-cycle and an odd transposition. So $(1\,2\,3)(4\,5)$ has order $6$ in $S_5$, and no element of $A_5$ has order $6$.

(c) Order $4$ needs a cycle of length $4$, and the only such type is $4 + 1$, a $4$-cycle, which is odd.

(d) Order $2$ needs cycles of length $1$ and $2$ only, and at least one of length $2$: the types $2 + 1 + 1 + 1$ (odd) and $2 + 2 + 1$ (even). So the elements of order $2$ in $A_5$ are the double transpositions, and each fixes exactly one point.

**Techniques.** None from the registry. Each part reads the order and the sign off the possible cycle types.

**Where else.** [[grp.zoo.s5-classes]]; the same bound on cycle types decides the orders in $S_4$ ([[grp.zoo.s4-cycle-types]]); [[grp.permutations.false-order-at-most-n]], whose witness is the element of order $6$ in (b).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $x = (1\,2\,3\,4\,5)$. Which of the following are conjugate to $x$ in $A_5$?

(a) $(1\,3\,2\,5\,4)$ (b) $(1\,2\,3\,5\,4)$ (c) $(2\,4\,1\,5\,3)$ (d) $(1\,2\,4\,3\,5)$

<details>
<summary>Solution</summary>

**Answer.** (a) and (c) are; (b) and (d) are not.

For a $5$-cycle $y = (y_1\,y_2\,y_3\,y_4\,y_5)$, the permutation $\sigma$ with $\sigma(i) = y_i$ satisfies $\sigma x \sigma^{-1} = y$, by relabelling. Every permutation carrying $x$ to $y$ lies in the coset $\sigma\, C_{S_5}(x) = \sigma \langle x \rangle$, and every element of $\langle x \rangle$ is even, so all of them have the sign of $\sigma$. Hence $y$ is conjugate to $x$ in $A_5$ exactly when $\sigma$ is even. (Writing $y$ starting from a different entry multiplies $\sigma$ by a power of $x$, which does not change the sign.)

(a) $\sigma$ sends $1, 2, 3, 4, 5$ to $1, 3, 2, 5, 4$: $\sigma = (2\,3)(4\,5)$, even. Conjugate.
(b) $\sigma = (4\,5)$, odd. Not conjugate.
(c) $\sigma$ sends $1, 2, 3, 4, 5$ to $2, 4, 1, 5, 3$: $\sigma = (1\,2\,4\,5\,3)$, even. Conjugate.
(d) $\sigma = (3\,4)$, odd. Not conjugate.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** Part 3 of [[grp.zoo.a5-classes]]; [[grp.zoo.false-five-cycles-form-one-class-in-a5]]; the general rule for which elements of $A_n$ are conjugate to their inverses, [[grp.permutations.conjugate-to-inverse-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false?

(a) Every element of $A_5$ is the square of some element of $A_5$.
(b) Every element of $A_5$ is the square of some element of $S_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

An element $g$ of odd order $m$ is a square of one of its own powers: $g = (g^{(m+1)/2})^2$. So the identity, the $3$-cycles and the $5$-cycles are squares of elements of $A_5$. The double transpositions are the question.

(a) If $y^2 = (1\,2)(3\,4)$ then $y^2$ has order $2$, so $y$ has order $4$ (if $y$ has order $m$, then $y^2$ has order $m / \gcd(m, 2)$, which is $2$ only for $m = 4$). $A_5$ has no element of order $4$ ([[grp.zoo.a5-classes]]). So $(1\,2)(3\,4)$ is not a square in $A_5$.

(b) $(1\,3\,2\,4)^2 = (1\,2)(3\,4)$: the square of a $4$-cycle $(a\,b\,c\,d)$ is $(a\,c)(b\,d)$. Every double transposition $(a\,c)(b\,d)$ is the square of the $4$-cycle $(a\,b\,c\,d)$. With the odd-order elements above, every element of $A_5$ is a square in $S_5$.

**Techniques.** None from the registry. The solution uses the order of a power and the census of element orders.

**Where else.** Every square lies in $A_5$, since a subgroup of index $2$ contains every square ([[grp.zoo.index-two-subgroup-contains-squares]]); (b) says that in $S_5$ the squares are exactly the elements of $A_5$. Which permutations are squares in $S_n$ is [[grp.permutations.squares-in-sn]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a subgroup of $S_5$ isomorphic to $S_3$ that fixes none of the five points. Is it conjugate in $S_5$ to the subgroup of all permutations of $\lbrace 1, 2, 3 \rbrace$ (fixing $4$ and $5$)?

<details>
<summary>Solution</summary>

**Answer.** $H = \langle (1\,2\,3), (1\,2)(4\,5) \rangle = \lbrace e, (1\,2\,3), (1\,3\,2), (1\,2)(4\,5), (1\,3)(4\,5), (2\,3)(4\,5) \rbrace$. It is not conjugate to $K = \mathrm{Sym}(\lbrace 1, 2, 3 \rbrace)$.

Let $c = (1\,2\,3)$ and $t = (1\,2)(4\,5)$. By relabelling $t c t^{-1} = (2\,1\,3) = c^{-1}$, so the six listed elements are closed under multiplication ($t c^k = c^{-k} t$, and the list is the set of $c^k$ and $c^k t$); restricting each to $\lbrace 1, 2, 3 \rbrace$ gives the six permutations of that set, injectively, so $H \cong S_3$. The points $1, 2, 3$ are moved by $c$, and $4, 5$ by $t$, so $H$ fixes no point.

Conjugation preserves cycle type. $K$ contains three transpositions, $(1\,2)$, $(1\,3)$, $(2\,3)$; $H$ contains none. So no conjugate of $K$ is $H$.

**Techniques.** None from the registry. The subgroup is built by hand, and conjugacy is ruled out by counting transpositions.

**Where else.** $H$ is one of the ten subgroups of order $6$ of $A_5$ ([[grp.zoo.a5-subgroups]]); [[grp.zoo.false-isomorphic-subgroups-are-conjugate]], where the witness is in $S_4$; the two kinds of subgroup isomorphic to $S_3$ in $S_5$ are the first case of the general distinction between intransitive and twisted embeddings in [[grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims that $S_5$ has a normal subgroup of order $40$. Find the step that fails and say why. Is the conclusion true?

1. A normal subgroup of $S_5$ is a union of conjugacy classes containing $\lbrace e \rbrace$, and its order divides $120$.
2. The classes of $S_5$ have sizes $1, 10, 15, 20, 20, 30, 24$.
3. $1 + 15 + 24 = 40$, and $40$ divides $120$.
4. So the set $N$ consisting of $e$, the $15$ double transpositions and the $24$ five-cycles is a normal subgroup of order $40$.
5. Then $S_5 / N$ has order $3$, so $S_5$ maps onto a cyclic group of order $3$.

<details>
<summary>Solution</summary>

**Answer.** Step 4 fails. The conclusion is false.

Steps 1 to 3 are correct, but step 1 is a necessary condition, not a sufficient one: a union of classes containing $e$ whose size divides $120$ need not be closed under multiplication. Here $(1\,2)(3\,4)$ and $(1\,2)(3\,5)$ lie in $N$, and their product is

$$(1\,2)(3\,4)(1\,2)(3\,5) = (3\,4)(3\,5) = (3\,5\,4),$$

a $3$-cycle, which is not in $N$. So $N$ is not a subgroup. The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]), and $S_5$ has no subgroup of order $40$ at all (Exercise 12).

**Techniques.** None from the registry. One product of two elements of the set is computed.

**Where else.** [[grp.permutations.false-class-arithmetic-proves-s5]] and [[grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup]]; the pair [[grp.zoo.pair-class-sums-in-a4-and-a5]], where the same test is conclusive because it leaves nothing.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove that the derived subgroup $A_5'$ (the subgroup generated by all $g h g^{-1} h^{-1}$ with $g, h \in A_5$) is $A_5$. Two lines do not belong. Give the order and name the two.

- A. $A_5$ is not abelian: $(1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$, but $(3\,4\,5)(1\,2\,3) = (1\,2\,4\,5\,3)$.
- B. Moreover $A_5'$ is normal in $A_5$, because a conjugate of a commutator is a commutator: $k (g h g^{-1} h^{-1}) k^{-1} = (k g k^{-1})(k h k^{-1})(k g k^{-1})^{-1}(k h k^{-1})^{-1}$.
- C. A normal subgroup of $A_5$ other than $\lbrace e \rbrace$ is $A_5$ itself; so $A_5' = A_5$.
- D. Hence some commutator $g h g^{-1} h^{-1}$ is not $e$, and $A_5' \ne \lbrace e \rbrace$.
- E. $A_5 / A_5'$ has order $2$, since $A_5$ has index $2$ in $S_5$.
- F. Every element of $A_5$ is a square, so every element of $A_5$ is a commutator.

<details>
<summary>Solution</summary>

**Answer.** A, D, B, C. The lines E and F do not belong.

A gives two elements that do not commute, which D turns into a non-trivial commutator; "hence" ties D to A. B adds the second property needed ("moreover" places it after a first one), and C combines the two with the simplicity of $A_5$ ([[grp.zoo.a5-normal-subgroups]]).

E is false: the index of $A_5$ in $S_5$ says nothing about $A_5 / A_5'$, which is trivial. F is false in its premise, since the double transpositions are not squares in $A_5$ (Exercise 5), and the step from squares to commutators would not follow anyway.

**Techniques.** None from the registry. The proof applies the definition of a simple group to one normal subgroup.

**Where else.** [[grp.zoo.false-derived-subgroup-is-always-proper]]; the same argument shows that every non-abelian simple group equals its derived subgroup; [[grp.permutations.commutators-in-sn]] for $S_n$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.09 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following proof that a subgroup $H$ of order $12$ in $A_5$ fixes one of the five points has a step missing, marked $[\ \ast\ ]$. Supply it.

*$H$ acts on the five points. Each orbit has size dividing $12$, the orbits partition the five points, and so their sizes are among $1, 2, 3, 4$ and add up to $5$. If no orbit has size $1$, the sizes are $2$ and $3$; say $H$ maps $\lbrace a, b \rbrace$ to itself and $\lbrace p, q, r \rbrace$ to itself. $[\ \ast\ ]$ So $|H| \le 6$, which is false. Hence some orbit has size $1$, and its point is fixed by $H$.*

<details>
<summary>Solution</summary>

**The missing step.** A permutation mapping $\lbrace a, b \rbrace$ and $\lbrace p, q, r \rbrace$ to themselves is a product of a permutation of $\lbrace a, b \rbrace$ ($2$ choices) and one of $\lbrace p, q, r \rbrace$ ($6$ choices): there are $12$ such permutations. Multiplying by $(a\,b)$ maps this set of $12$ to itself and changes the sign, so it is a bijection between its even and its odd elements; so exactly $6$ are even. $H$ consists of even permutations of this kind, so it has at most $6$ elements.

**Techniques.** None from the registry. The step counts the even permutations in a set closed under multiplication by an odd element.

**Where else.** The proof of [[grp.zoo.a5-subgroups]], order $12$; [[grp.permutations.subgroup-half-even]], which says the same of any subgroup of $S_n$ not inside $A_n$; Proof B of [[grp.zoo.s4-subgroups-of-order-6]], which also forces a fixed point from orbit sizes.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Show that the $15$ double transpositions generate $A_5$, without using the list of subgroups of $A_5$ or its simplicity.

<details>
<summary>Solution</summary>

Let $H$ be the subgroup generated by the double transpositions. They are even, so $H \le A_5$.

For distinct points $a, b, c, d, f$,

$$(a\,b)(c\,d) \cdot (a\,b)(c\,f) = (c\,d)(a\,b)(a\,b)(c\,f) = (c\,d)(c\,f) = (c\,f\,d),$$

using that the disjoint $(a\,b)$ and $(c\,d)$ commute; for the last step follow the points, applying $(c\,f)$ first: $c \mapsto f$, $f \mapsto c \mapsto d$, $d \mapsto c$. So $H$ contains $(c\,f\,d)$. Every $3$-cycle arises this way: given a $3$-cycle $(p\,q\,r)$, let $a, b$ be the other two points and take $c = p$, $f = q$, $d = r$. So $H$ contains every $3$-cycle, and the $3$-cycles generate $A_5$ ([[grp.permutations.an-generated-by-3-cycles]]). Hence $H = A_5$. $\blacksquare$

**Techniques.** [[tech.reach-a-known-generating-set]].

**Where else.** [[grp.permutations.smaller-generating-sets-of-an]], which states this for every $n \ge 5$; [[grp.permutations.false-double-transpositions-generate-a4]], which shows that it fails for $n = 4$, where the double transpositions generate only $V$; Proof B of [[grp.zoo.a5-normal-subgroups]], which reaches the $3$-cycles from one element instead of from all.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** Show that whenever $A_5$ acts on a set with at most four elements, every element of $A_5$ fixes every point. Deduce that $A_5$ has no subgroup of index $2$, $3$ or $4$.

<details>
<summary>Solution</summary>

An action of $A_5$ on a set $X$ with $k \le 4$ elements is a homomorphism $\theta : A_5 \to \mathrm{Sym}(X)$, a group of order $k! \le 24 < 60$. So $\theta$ is not injective, and its kernel, a normal subgroup other than $\lbrace e \rbrace$, is $A_5$ ([[grp.zoo.a5-normal-subgroups]]). So every element acts as the identity.

If $H$ were a subgroup of index $k \in \lbrace 2, 3, 4 \rbrace$, then $A_5$ would act on the $k$ left cosets of $H$ by $g \cdot aH = gaH$. An element $g \notin H$ carries the coset $H$ to $gH \ne H$, so not every element fixes every point, contradicting the first part. $\blacksquare$

**Techniques.** [[tech.list-the-possible-kernels]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** Proof A of [[grp.zoo.a5-missing-subgroup-orders]], the same argument for indices $4$, $3$, $2$; [[grp.actions.n-factorial]]; [[grp.permutations.homomorphic-images-of-sn]], for every $n \ge 5$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** Which divisors of $120$ are orders of subgroups of $S_5$? Give a subgroup for each order that occurs and a proof for each that does not.

<details>
<summary>Solution</summary>

**Answer.** Every divisor of $120$ except $15$, $30$ and $40$: the orders $1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120$ occur.

*Subgroups.* $\lbrace e \rbrace$; $\langle (1\,2) \rangle$; $\langle (1\,2\,3) \rangle$; $\langle (1\,2\,3\,4) \rangle$; $\langle (1\,2\,3\,4\,5) \rangle$; $\langle (1\,2\,3)(4\,5) \rangle$, cyclic of order $6$; a subgroup of order $8$ of the copy of $S_4$ fixing $5$, such as the symmetry group of a square with corners $1, 3, 2, 4$ ([[grp.zoo.s4-sylow-subgroups]]); a subgroup $D_5$ of order $10$ ([[grp.zoo.a5-subgroups]]); $A_4$ fixing $5$, of order $12$; a subgroup of order $20$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]); $S_4$ fixing $5$; $A_5$; $S_5$.

*No order $15$.* A group of order $15$ is cyclic ([[grp.sylow.order-pq]]), so it would contain an element of order $15$. The element orders in $S_5$ are at most $6$.

*No order $30$.* Let $|H| = 30$. The sign restricted to $H$ has kernel $H \cap A_5$, of index $1$ or $2$ in $H$, so $H \cap A_5$ is a subgroup of $A_5$ of order $30$ or $15$. $A_5$ has neither ([[grp.zoo.a5-missing-subgroup-orders]]).

*No order $40$.* Let $|H| = 40$, of index $3$. $S_5$ acts on the three left cosets of $H$, giving a homomorphism $S_5 \to S_3$ whose kernel $K$ is contained in $H$. Its image has order at most $6$, so $|K| \ge 20$. $K$ is normal in $S_5$, so it is $A_5$ or $S_5$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]). Either way $K$ has at least $60$ elements and cannot lie in $H$, which has $40$.

**Techniques.** [[tech.compare-the-order-with-n-factorial]], [[tech.list-the-possible-kernels]].

**Where else.** [[grp.permutations.false-sn-has-subgroups-of-every-order]], of which $S_5$ is the smallest witness; [[grp.zoo.a5-missing-subgroup-orders]]; [[grp.zoo.false-subgroup-of-every-divisor-order]], with the witness $A_4$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** How many homomorphisms are there from $A_5$ to $S_5$? How many from $S_5$ to $A_5$?

<details>
<summary>Solution</summary>

**Answer.** $121$ and $16$.

*From $A_5$ to $S_5$.* The kernel is a normal subgroup of $A_5$, so it is $A_5$ or $\lbrace e \rbrace$ ([[grp.zoo.a5-normal-subgroups]]). Kernel $A_5$: the trivial homomorphism, one. Kernel $\lbrace e \rbrace$: the image is a subgroup of $S_5$ of order $60$, which has index $2$, so it is $A_5$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]). Such a homomorphism is an automorphism of $A_5$ followed by the inclusion $A_5 \le S_5$, and different automorphisms give different homomorphisms. There are $|\mathrm{Aut}(A_5)| = |S_5| = 120$ automorphisms ([[grp.zoo.a5-automorphisms]]). Total $121$.

*From $S_5$ to $A_5$.* The kernel $K$ is $\lbrace e \rbrace$, $A_5$ or $S_5$. Not $\lbrace e \rbrace$, because $120 > 60$. Kernel $S_5$: the trivial homomorphism. Kernel $A_5$: the image has order $2$, generated by an element $t$ of order $2$ in $A_5$, and the homomorphism sends even permutations to $e$ and odd ones to $t$; conversely, for each of the $15$ elements $t$ of order $2$ in $A_5$ this rule is a homomorphism, the sign followed by the isomorphism $\lbrace 1, -1 \rbrace \to \lbrace e, t \rbrace$. Total $1 + 15 = 16$.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** The homomorphisms from $S_4$ to $S_3$ ([[x.grp.zoo.symmetric-group-s4.12]]), where the kernel list is longer; [[grp.homs.homs-from-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Show that $S_5$ has exactly five subgroups of order $24$, namely the five point stabilisers, and that each is isomorphic to $S_4$.

<details>
<summary>Solution</summary>

Each point stabiliser $(S_5)_i$ consists of the permutations of the other four points, so it has order $24$ and restricting to those four points is an isomorphism onto their symmetric group, a copy of $S_4$. The five are different, since $(S_5)_i$ moves every point except $i$.

Let $H \le S_5$ have order $24$. Since $24$ does not divide $60$, $H \not\le A_5$, so the sign restricted to $H$ is onto $\lbrace 1, -1 \rbrace$ and its kernel $H \cap A_5$ has order $12$. By [[grp.zoo.a5-subgroups]], $H \cap A_5 = (A_5)_i$ for some point $i$. It has index $2$ in $H$, so it is normal in $H$, and $H$ lies in the normaliser $N_{S_5}((A_5)_i)$.

For $s \in S_5$, $s (A_5)_i s^{-1} = (A_5)_{s(i)}$ (conjugating the stabiliser of $i$ gives the stabiliser of $s(i)$, and conjugation by $s$ maps $A_5$ to itself), and the five subgroups $(A_5)_j$ are different. So $s$ normalises $(A_5)_i$ exactly when $s(i) = i$: $N_{S_5}((A_5)_i) = (S_5)_i$, of order $24$. Hence $H \le (S_5)_i$, and the orders are equal, so $H = (S_5)_i$. $\blacksquare$

**Techniques.** [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The same argument one size down gives the subgroups of order $6$ of $S_4$ ([[grp.zoo.s4-subgroups-of-order-6]]); the proof of [[grp.zoo.a5-automorphisms]] uses the same identity $s (A_5)_i s^{-1} = (A_5)_{s(i)}$; [[grp.permutations.false-index-n-subgroup-fixes-a-point]], which shows that the analogous statement for $S_6$ fails.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $G$ be the rotation group of the icosahedron, acting on the five triples of perpendicular edge axes as in [[grp.zoo.a5-icosahedron]]. For each kind of rotation other than the identity (a half turn about an edge axis; a third of a turn about a face axis; a fifth or two fifths of a turn about a vertex axis), give the cycle type of the permutation it makes of the five triples, and the number of triples it fixes.

<details>
<summary>Solution</summary>

**Answer.** Half turn: a double transposition, fixing $1$ triple. Third of a turn: a $3$-cycle, fixing $2$. Rotation of order $5$: a $5$-cycle, fixing none.

The action is an isomorphism $\rho : G \to A_5$ ([[grp.zoo.a5-icosahedron]]), so $\rho(g)$ has the same order as $g$. In $A_5$ the elements of order $2$ are the double transpositions, those of order $3$ the $3$-cycles, and those of order $5$ the $5$-cycles ([[grp.zoo.a5-classes]]), which fix $1$, $2$ and $0$ points.

A check by hand: the half turn $D_3 = \mathrm{diag}(-1, -1, 1)$ about the $z$-axis carries each coordinate axis to itself, so it fixes the triple $\mathcal{T}_1$, as a double transposition must fix one triple.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The kinds of rotation of the cube and the cycle types of $S_4$ ([[grp.zoo.s4-cube]]); the rotations of the tetrahedron and $A_4$ ([[grp.zoo.a4-tetrahedron]]); [[grp.zoo.eg-icosahedron-classes-by-angle]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.a5-and-s5.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** $S_5$ acts by conjugation on the set of its six subgroups of order $5$. Explore this action. Is it transitive? Is it faithful? What is the stabiliser of one of the six? The action gives a subgroup of $S_6$ isomorphic to $S_5$: does it fix any of the six points, and how does it compare with the subgroup of $S_6$ fixing a point? What does a transposition of $S_5$ become?

<details>
<summary>Solution</summary>

*One line of development.*

*Transitive, with stabiliser of order $20$.* All $5$-cycles are conjugate in $S_5$, so all six subgroups of order $5$ are conjugate; the stabiliser of $P = \langle (1\,2\,3\,4\,5) \rangle$ is $N_{S_5}(P)$, of order $120/6 = 20$, the group of maps $i \mapsto ai + b$ modulo $5$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]).

*Faithful.* The kernel $K$ is a normal subgroup of $S_5$ contained in the stabiliser of $P$, of order $20$. The normal subgroups are $\lbrace e \rbrace$, $A_5$ and $S_5$, and only $\lbrace e \rbrace$ has at most $20$ elements. So $K = \lbrace e \rbrace$, and the action embeds $S_5$ in $S_6$ as a subgroup $\Sigma$ of order $120$.

*No fixed point.* $\Sigma$ is transitive on the six points, so it fixes none. The stabiliser of a point in $S_6$ is also a copy of $S_5$, of order $120$, but it fixes a point; conjugation in $S_6$ carries a subgroup fixing a point to a subgroup fixing a point. So $\Sigma$ is a subgroup of index $6$ in $S_6$, isomorphic to $S_5$, and not conjugate to a point stabiliser.

*A transposition.* $(1\,2)$ fixes the subgroup $Q$ exactly when $(1\,2) \in N_{S_5}(Q)$. The elements of order $2$ in $N_{S_5}(P)$ are the five maps $i \mapsto -i + b$, each fixing one residue ($b/2$) and swapping the other four in two pairs: double transpositions. The same holds for every $N_{S_5}(Q)$, which is a conjugate of $N_{S_5}(P)$. So no stabiliser contains a transposition, and $(1\,2)$ fixes none of the six subgroups. Its image is a permutation of order $2$ of six points with no fixed point: a product of three disjoint transpositions, which is odd. So $\Sigma \not\le A_6$. The image of $A_5$, on the other hand, lies in $A_6$: $A_5$ is generated by its $3$-cycles ([[grp.permutations.an-generated-by-3-cycles]]), the image of a $3$-cycle is a permutation of the six points of order $3$, hence a product of one or two disjoint $3$-cycles, which is even, and the even permutations form a subgroup. It is transitive, because the six subgroups of order $5$ are already conjugate under $A_5$ (Proof B of [[grp.zoo.a5-missing-subgroup-orders]]); so it is a transitive copy of $A_5$ in $A_6$. A $5$-cycle, by contrast, fixes its own subgroup and permutes the other five in a $5$-cycle.

*What else a reader might find.* Transpositions of $S_5$ go to triple transpositions of $S_6$, and $S_6$ has subgroups $S_5$ of two kinds. Both are shadows of the outer automorphism of $S_6$, which exchanges the two kinds of subgroup and the transpositions with the triple transpositions ([[grp.permutations.aut-of-sn]]); [[grp.permutations.false-index-n-subgroup-fixes-a-point]] records the subgroup $\Sigma$. The same construction for $A_5$ alone gives $A_5 \cong \mathrm{PSL}_2(\mathbb{F}_5)$ acting on the six points of the projective line over $\mathbb{F}_5$ ([[grp.linear.psl2-f5-is-a5]]).

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.list-the-possible-kernels]].

**Where else.** [[grp.zoo.a5-automorphisms]], where an action on a family of subgroups identifies automorphisms; [[grp.sylow.counting]], where the action on the Sylow subgroups is the basic tool; [[grp.zoo.s4-quotient-by-v4]], another action on a small family of subsets with a different kernel.

</details>

## Techniques in this lesson

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes, with total size dividing the order.** Used in the pair and in Proof A of [[grp.zoo.a5-normal-subgroups]]. Where else: [[grp.zoo.s4-normal-series]], [[grp.zoo.a4-normal-subgroups]], [[grp.zoo.psl2-f7-classes-and-simplicity]]. It fails as a sufficient condition in $S_5$ (Exercise 7).

**[[tech.commutate-to-shrink-support]] and [[tech.catch-one-generator-and-conjugate]]: from any element of a normal subgroup to a $3$-cycle, then to all of them.** Used in Proof B of [[grp.zoo.a5-normal-subgroups]], where $g c g^{-1} c^{-1}$ (or $c \cdot g c g^{-1}$) is a $3$-cycle for a well-chosen $3$-cycle $g$, and normality then catches the whole class of $3$-cycles. Where else: [[grp.permutations.an-simple]] and [[grp.permutations.normal-subgroup-containing-a-3-cycle]]; [[grp.linear.psl-simple]], where transvections play the part of the $3$-cycles.

**[[tech.reach-a-known-generating-set]]: build a known generating set from the given one.** Used in Exercise 10, where products of two double transpositions give every $3$-cycle. Where else: [[grp.permutations.smaller-generating-sets-of-an]]; [[grp.permutations.an-generated-by-3-cycles]].

**[[tech.act-on-cosets]] and [[tech.compare-the-order-with-n-factorial]]: a subgroup of small index gives a map to a small symmetric group, which cannot be injective.** Used in Proof A of [[grp.zoo.a5-missing-subgroup-orders]] (both) and in Exercises 11 and 12 (the second). Where else: [[grp.actions.n-factorial]]; [[grp.sylow.simple-of-order-60]], where a group of order $60$ with a subgroup of index $5$ is mapped to $S_5$.

**[[tech.list-the-possible-kernels]]: the kernel of a homomorphism is one of the few normal subgroups.** Used in Exercises 11, 12, 13 and 16. Where else: [[grp.homs.homs-from-simple]]; [[x.grp.zoo.symmetric-group-s4.12]]; [[grp.zoo.s3]].

**[[tech.narrow-the-sylow-count]]: the number of subgroups of order $5$ in a group of order $20$ divides $4$ and is $1$ modulo $5$.** Used in Proof B of [[grp.zoo.a5-missing-subgroup-orders]] and in part 3 of [[grp.zoo.s5-normal-subgroups-and-subgroups]]. Where else: [[grp.sylow.counting]]; [[grp.sylow.no-simple-below-60]].

**[[tech.act-by-conjugation-on-subgroups]]: a subgroup has $[G : N_G(H)]$ conjugates.** Used to find the normalisers of the subgroups of orders $3$ and $5$ (Proof B of [[grp.zoo.a5-missing-subgroup-orders]], the proof of [[grp.zoo.a5-subgroups]], part 3 of [[grp.zoo.s5-normal-subgroups-and-subgroups]]), in the proof of [[grp.zoo.a5-automorphisms]] (an automorphism permutes the point stabilisers, which conjugation by $s$ moves as $s$ moves the points), and in Exercises 14 and 16. Where else: [[grp.sylow.counting]]; [[grp.zoo.a4-automorphisms]].

**[[tech.act-by-conjugation-on-elements]] and [[tech.conjugate-by-relabelling]]: classes are orbits, centralisers are stabilisers, and a conjugate of a cycle is the relabelled cycle.** Used in both proofs of [[grp.zoo.s5-classes]], in Proof A of [[grp.zoo.a5-classes]], in Proof B of [[grp.zoo.a5-normal-subgroups]], and in Exercises 1 and 4 (the second). Where else: [[grp.zoo.s4-cycle-types]]; [[grp.zoo.a4-elements-and-classes]]; [[grp.actions.class-equation]].

**[[tech.count-by-successive-choices]] and [[tech.count-elements-by-order]]: count the elements of each cycle type, then of each order.** Used in Proof A of [[grp.zoo.s5-classes]], in the proof of [[grp.zoo.a5-subgroups]] (subgroups of prime order counted from elements), and in Exercise 2 (the second). Where else: [[grp.zoo.s4-cycle-types]]; [[grp.permutations.count-by-cycle-type]].

**[[tech.orbit-sizes-divide-the-order]]: the orbit sizes of a subgroup of order $12$ on five points.** Used in the proof of [[grp.zoo.a5-subgroups]] for order $12$; Exercise 9 asks for the step of that proof which does not use it. Where else: Proof B of [[grp.zoo.s4-subgroups-of-order-6]]; [[grp.actions.fixed-point-congruence]].

**[[tech.compute-order-by-orbit-and-stabiliser]], [[tech.build-a-set-to-act-on]] and [[tech.identify-by-a-faithful-action-and-order]]: count a rotation group, find five objects it permutes, and name it by the order of the image.** Used in the proof of [[grp.zoo.a5-icosahedron]]. Where else: [[grp.zoo.s4-cube]] (four diagonals); [[grp.zoo.a4-tetrahedron]] (four vertices); [[grp.actions.dodecahedron-is-a5]].

**[[tech.transport-structure-along-an-isomorphism]]: read a property off the other side of an isomorphism.** Used in Exercise 15 and in [[grp.zoo.eg-icosahedron-classes-by-angle]] in words. Where else: [[grp.zoo.s4-cube]]; [[grp.zoo.a4-tetrahedron]].

Exercises 3, 5, 6, 7, 8 and 9 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The classes of $S_5$ come from cycle types ([[grp.permutations.conjugacy-is-cycle-type]]) and the classes of $A_5$ from centralisers in $S_5$ ([[grp.permutations.splitting-by-centraliser]]). Simplicity is proved from these. It is then used in Proof A of the missing orders, in the normal subgroups and the derived subgroup of $S_5$, in the example on series and the false statements on simple groups, derived subgroups and solvability, and in Exercises 7 (to show the conclusion false), 8, 11, 12 (order $40$), 13 and 16. The rest is proved without it: Proof B of the missing orders, the list of subgroups of $A_5$, the automorphisms (which need only the subgroups of order $12$), the subgroups of order $20$ of $S_5$, and the icosahedron, whose Step 8 counts the kernel directly and whose Step 9 needs only that $A_5$ has no subgroup of order $30$, which Proof B of the missing orders gives.
- **What it specialises.** The theorem on the classes of $A_5$ is a case of [[grp.permutations.class-splitting-in-an]]; the simplicity of $A_5$ is [[grp.permutations.a5-simple]], the first case of [[grp.permutations.an-simple]]; the normal subgroups of $S_5$ are the case $n = 5$ of [[grp.permutations.normal-subgroups-of-sn]]; the icosahedral group is one of the finite rotation groups of space ([[grp.linear.finite-subgroups-of-so3]]).
- **What it is the same idea as.** The automorphisms of $A_5$ are found as those of $A_4$ were ([[grp.zoo.a4-automorphisms]]): by following the point stabilisers. Proof B of the missing order $30$ is the argument that $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). The proof of the icosahedron theorem acts on the same five cubes as the first of the two proofs planned for the dodecahedron ([[grp.actions.dodecahedron-is-a5]]), whose rotations are the same; that proof identifies the image by the $3$-cycles in it, this one by its order. The second proof planned there goes through the classes and simplicity, as the remark after the proof here says.
- **What it contrasts with.** The same class-size test leaves the normal subgroup $V$ in $A_4$ ([[grp.zoo.a4-normal-subgroups]]) and nothing in $A_5$; it leaves a false candidate in $S_5$ (Exercise 7). $S_4$ is solvable ([[grp.zoo.eg-s4-series]]) and $S_5$ is not ([[grp.zoo.eg-s5-series]]).
- **What uses it.** $A_5$ is the smallest non-abelian simple group ([[grp.sylow.no-simple-below-60]]) and the only simple group of order $60$ ([[grp.sylow.simple-of-order-60]]); among the simple groups $\mathrm{PSL}_n(F)$ of [[grp.linear.psl-simple]] it is the smallest, in the form $\mathrm{PSL}_2(\mathbb{F}_5)$ ([[grp.linear.psl2-f5-is-a5]]). The group of order $168$ ([[grp.zoo.psl2-f7]]) is proved simple by the same class-size test.

## Check record

### Round 1 (5 December 2026)

**Attack.** One attacker, given only the lesson file, read every unit, so every unit is marked `attacked`. By hand the attacker recomputed the subset sums of class sizes of $A_4$ and $A_5$ in the pair, and the variant with one class of $24$; the cycle-type counts, orders, signs and centraliser orders of $S_5$ and both class equations; the centralisers in $A_5$ and the parity argument on a coset in Proof A on the classes of $A_5$; the two computations of Proof B on simplicity; both proofs of the missing orders; the proof of the list of subgroups (all orders, conjugacy, maximality); the proof on automorphisms; all three parts of the proof on $S_5$; every step on the icosahedron (squared distances, the cyclic order of the $w_k$, the count of faces, the bounds on stabilisers, the census, the edge axes perpendicular to the $z$-axis, $T = \langle C, D_1 \rangle$, Steps 8 and 9); the orientation argument in the example on angles; the witnesses of all five false statements; and the solutions of all sixteen exercises, including the multiples in Exercise 2 and the counts $121$ and $16$ in Exercise 13. By script the attacker checked that every conjugator from $x$ to $x^2$ is odd; $\tau$ and $\tau'$; the products of permutations printed; Exercise 4; the element-order counts of $S_5$ and the answers $26$, $21$, $56$, $66$ of Exercise 2; all subgroups of $S_5$ ($156$ in $19$ conjugacy classes, with the counts by order as printed) and of $A_5$ ($59$ in $9$ classes); and the matrix $R$ exactly (orthogonal, determinant $1$, trace $\varphi$, fixing $v_0$, cycling the $w_k$, $R^5 = I$, the image of $(0, 0, 1)$, the face centre). The attacker did not recompute claims quoted from other units by id, or the facts of geometry (G1) to (G3). No exercise answer was found wrong. Fifteen objections were raised; all are fixed.

1. **grp.zoo.a5-classes.proof-split-the-classes-of-s5** (the comparison after it), `error`. It said that the $A_5$-class of $c$ has index $[C_{S_5}(c) : C_{A_5}(c)]$ in the $S_5$-class, $2$ exactly when an odd permutation commutes with $c$. That is backwards: the ratio of the class sizes is $2 / [C_{S_5}(c) : C_{A_5}(c)]$; for $(1\,2\,3)$ an odd permutation commutes and the class does not split. *Fixed:* the paragraph now derives the ratio from the two class sizes, says that the index is $1$ or $2$ because $C_{A_5}(c)$ is the kernel of the sign on $C_{S_5}(c)$, and concludes that the class splits exactly when no odd permutation commutes with $c$, with $(1\,2\,3)$ as the instance. The script asserts the ratio for every element of $A_5$.
2. **grp.zoo.s5-classes.proof-classes-from-centralisers** (the comparison after it), `error`. It said that Proof B produces the centralisers; they are computed in Proof A, and Proof B takes them from there. *Fixed:* "The centralisers come from Proof A, which Proof B and the proofs on $A_5$ use."
3. **grp.zoo.a5-classes.proof-split-the-classes-of-s5** (the comparison) and the front-matter connection to [[grp.permutations.class-splitting-in-an]], `unclear`. "Has distinct odd parts" could be read as "its odd parts are distinct", which $2 + 2 + 1$ satisfies. *Fixed:* both now say that all the parts, fixed points included, are odd and pairwise distinct.
4. **grp.zoo.a5-subgroups.proof-sort-by-order**, orders $6$ and $10$, `gap`. The counts $10$ and $6$ need each subgroup of order $6$ (or $10$) to contain only one subgroup of order $3$ (or $5$), which was not shown. *Fixed:* two different subgroups of order $3$ (or $5$) would give $9 > 6$ (or $25 > 10$) different products, so $K \mapsto N_{A_5}(K)$ is a bijection; and the description now shows that the elements $c^k t$ of $\langle c, t \rangle$, and the five reflections of $D_5$, are involutions. The script asserts that each subgroup of order $6$ (or $10$) has exactly one subgroup of order $3$ (or $5$), that the normalisers of different subgroups of order $3$ (or $5$) are different, and that each $c^k t$ squares to $e$.
5. **grp.zoo.a5-subgroups.proof-sort-by-order**, maximal subgroups, `nit`. "Since $24$ and $36$ do not divide $60$ and there is none of order $30$": $30$ is not a multiple of $12$, so it was irrelevant. *Fixed:* "the only such multiple other than $12$ is $60$". The script asserts the multiples of $12$ dividing $60$.
6. **grp.zoo.a5-subgroups** (row for order $6$), `unclear`. "For each $3$-cycle" suggested $20$ subgroups against the $10$ in the row, and the point $e$ clashed with the identity. *Fixed:* the row now runs over the sets $\lbrace a, b, p \rbrace$ of three points with $q, r$ the other two, as in the proof, and says that the two $3$-cycles on a set generate the same subgroup. The script asserts the description for every set of three points.
7. **x.grp.zoo.a5-and-s5.10**, `unclear`. The solution used a point called $e$, which is the name of the identity. *Fixed:* the point is now $f$.
8. **grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes**, Step 6, last paragraph, `gap`. "So each triple is the set of face axes of an inscribed cube" needed every triple to be some $g(\mathcal{T}_1)$, which was only proved in Step 7. *Fixed:* the paragraph now says that $g(\mathcal{T}_1)$ is a triple, that every triple contains an edge axis $g(z\text{-axis})$ by Step 4, and that the only triple containing it is $g(\mathcal{T}_1)$. The script asserts that every triple is $g(\mathcal{T}_1)$ for an element $g$ carrying the $z$-axis into it.
9. **grp.zoo.s5-classes.proof-count-by-cycle-type**, *Counts*, `unclear`. "Fixed by" was used for "determined by", which misleads in a lesson about stabilisers. *Fixed:* "determined by", five times.
10. **grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle**, `nit`. Three cycle types were listed and only two treated; "in every case" silently covered the $3$-cycles. *Fixed:* "If $c$ is a $3$-cycle there is nothing to do."
11. Front-matter connection from [[grp.zoo.a5-missing-subgroup-orders]] to [[grp.permutations.a4-no-subgroup-of-order-6]], `nit`. It said $44$ elements of odd order; the proof counts $45$, the identity included. *Fixed:* "all 45 elements of odd order, the identity included". The script already asserts $45$.
12. Connections section, "What the lesson uses", `unclear`. It said that everything else in the lesson leans on simplicity, naming the icosahedron and the automorphisms; neither proof uses it (Step 8 counts the kernel directly, Step 9 needs only the missing order $30$, which Proof B gives without simplicity, and the automorphisms need only the subgroups of order $12$). *Fixed:* the sentence now lists where simplicity is used (Proof A of the missing orders, the normal and derived subgroups of $S_5$, the example on series and three false statements, Exercises 7, 8, 11, 12, 13 and 16), each checked against its proof, and lists what is proved without it.
13. **grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers**, closing remark, `nit`. It called the map from $\mathrm{Aut}(A_5)$ to $S_6$ "Exercise 16", which is about $S_5$ acting by conjugation. *Fixed:* the remark says that through $\mathrm{Aut}(A_5) \cong S_5$ it is the action of Exercise 16, and why the subgroups of order $5$ of $A_5$ and of $S_5$ are the same six. The script asserts that they are, and that the two actions agree.
14. **x.grp.zoo.a5-and-s5.16**, `gap` (the attacker called it a nit or a gap; it is counted as a gap). "The image of $A_5$ lies in $A_6$" had no reason. *Fixed:* $A_5$ is generated by $3$-cycles, whose images have order $3$ and so are products of one or two disjoint $3$-cycles, which are even; transitivity of the image is now also given a reason. The script asserts the cycle types of the images of all $3$-cycles.
15. **grp.zoo.a5-classes.proof-centraliser-orders**, *Idea*, `nit`. It used $x$ for an arbitrary element, though $x$ is fixed as $(1\,2\,3\,4\,5)$. *Fixed:* the idea now speaks of an element $c$ of $A_5$.

Units changed in round 1, for round 2: grp.zoo.a5-subgroups, grp.zoo.s5-classes.proof-count-by-cycle-type, grp.zoo.s5-classes.proof-classes-from-centralisers (comparison), grp.zoo.a5-classes.proof-centraliser-orders, grp.zoo.a5-classes.proof-split-the-classes-of-s5 (comparison), grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle, grp.zoo.a5-subgroups.proof-sort-by-order, grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes, grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers (closing remark), x.grp.zoo.a5-and-s5.10, x.grp.zoo.a5-and-s5.16, the front matter and the Connections section.

Every unit is marked `script` as well, except Exercise 8, whose order of lines is a judgement.

**Script.** `checks/a5_s5.py` (plain Python, no sympy; about 25 seconds) builds $S_5$ and $A_5$ as tuples with the lesson's right-to-left product, finds every subgroup of each by closure, and asserts: the pair (the class sizes of $A_4$ and $A_5$, every sum of class sizes containing $1$, which of them divide the order, and that $V$ is a normal subgroup); both data sheets (generators, element-order counts, exponents, centres, the $59$ subgroups of $A_5$ in $9$ conjugacy classes, the $156$ subgroups of $S_5$ in $19$ classes with the counts by order, the normal subgroups, the derived subgroups, the maximal subgroups of both groups with their orders and, for $S_5$, their description, and the numbers of subgroups of orders $3$, $4$, $5$ and $8$); the seven cycle types of $S_5$ with counts, orders, signs and centralisers as printed; the five classes of $A_5$, the three centralisers, the conjugators $(2\,3\,5\,4)$ and $(2\,5)(3\,4)$ and that every conjugator from $x$ to $x^2$ is odd; that no union of classes of $A_5$ other than $\lbrace e \rbrace$ and $A_5$ has size dividing $60$, also with the $5$-cycles taken as one class; the two computations of Proof B for every double transposition and every $5$-cycle; the facts used in both proofs of the missing orders; the list of subgroups of $A_5$ with each description (the four-groups, the three involutions inverting $(1\,2\,3)$, the normalisers of orders $6$ and $10$, the point stabilisers, the count $(S_2 \times S_3) \cap A_5$ of order $6$, maximality); the icosahedron, computed exactly in $\mathbb{Q}(\sqrt 5)$ (the twelve points, neighbours, the $30$ edges and $20$ faces, the matrices $R$, $C$, $D_1$, $D_2$, $D_3$ and the images printed, the closure of order $60$, that every rotation carrying the twelve points to themselves is in it, the stabilisers of a vertex, a face and an edge, the census by order and axis, the squared distances in Step 2, the $15$ edge axes and the two perpendicular to the $z$-axis, the five triples, the face centres $\tfrac13\varphi^2(\pm 1, \pm 1, \pm 1)$, the five cubes of eight face centres, the stabiliser $T$ of $\mathcal{T}_1$, that $\rho$ is a homomorphism onto $A_5$ with trivial kernel, the cycle type of the image of each rotation, and the classes of the rotation group with $R$, $R^4$ in one and $R^2$ in another); the automorphisms (by brute force: exactly $120$ assignments of images to $(1\,2\,3)$ and $(1\,2\,3\,4\,5)$ extend to automorphisms, each is conjugation by exactly one element of $S_5$, the identity $s H_i s^{-1} = H_{s(i)}$, and that conjugation by $(1\,2)$ is not inner); the normal subgroups and derived subgroup of $S_5$, the six subgroups of order $20$ as normalisers, transitive, with the generators and the affine description; the examples; the witnesses of all five false statements, including the commutator for $(1\,2\,3)$ and the derived subgroups of $S_3$, $A_4$, $S_4$; and the concrete claims in the solutions of all sixteen exercises (homomorphisms counted by brute force over images of generators, and the action of $S_5$ on its six subgroups of order $5$ computed in full). Added in round 1: for every $c \in A_5$, that $[C_{S_5}(c) : C_{A_5}(c)]$ is $1$ or $2$, that the $S_5$-class is $2 / [C_{S_5}(c) : C_{A_5}(c)]$ times the $A_5$-class, and that it splits exactly when no odd permutation commutes with $c$; that each subgroup of order $6$ (or $10$) of $A_5$ contains exactly one subgroup of order $3$ (or $5$), that their normalisers are different, and that the elements $c^k t$ and $x^k (2\,5)(3\,4)$ are involutions; the multiples of $12$ dividing $60$; the row for order $6$ for every set of three points; that every triple of edge axes is $g(\mathcal{T}_1)$ for each $g$ carrying the $z$-axis into it; that the images in $S_6$ of the $3$-cycles are products of two disjoint $3$-cycles, hence even; and that $A_5$ and $S_5$ have the same six subgroups of order $5$.

**Not asserted by the script.** The facts of geometry (G1) to (G3) used for the icosahedron; that the twelve points form a regular icosahedron, beyond the distances, edges and faces that the script counts; the claims quoted from other units with their ids, among them that $A_5$ is the smallest non-abelian simple group and the only simple group of order $60$ ([[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]]), that $A_5 \cong \mathrm{PSL}_2(\mathbb{F}_5)$, and that every automorphism of $S_5$ is inner; and the order of the lines in Exercise 8, which is a judgement about the proof; Exercise 8 is therefore marked `attacked` and not `script`, although the two products in its line A are asserted. The rows of the data sheet of $S_5$ giving all $156$ subgroups, the maximal subgroups and the Sylow $2$-subgroups are counts by the script and are not proved in the lesson; they are labelled so in the table.

### Round 2 (5 December 2026)

**Attack.** A fresh attacker, given only the lesson, examined every unit changed in round 1 and confirmed all fifteen round-1 objections resolved, one with a leftover (objection 1 below). By hand the attacker re-derived every proof and solution in scope: the class counts of $S_5$ and both proofs; Proofs A and B on the classes of $A_5$, including the parity step on a coset, $\tau$, $\tau'$ and the ratio $2 / [C_{S_5}(c) : C_{A_5}(c)]$; both commutator computations of Proof B on simplicity; the list of subgroups (order $4$, the bijections for orders $6$ and $10$, order $12$ by orbit sizes, the total $59$, one class for each order, maximality); every step on the icosahedron, including the new argument in Step 6; the proof on automorphisms; Exercises 10 and 16; and every reason in `assumes` and every connection. By script the attacker checked the cycle-type counts, element orders, centraliser orders and generators of $S_5$; the centralisers in $A_5$ and their signs, $\tau$, $\tau'$, the ratio of class sizes and the splitting criterion for every $c \in A_5$; the computations on simplicity for every double transposition and every labelling of the $5$-cycle; Exercise 10 for all $120$ labellings; the subgroups of $A_5$ ($59$ by order in $9$ classes, the maximal ones, and that the subgroups of order $12$ fix a point); the icosahedron exactly in $\mathbb{Q}(\sqrt 5)$ (distances, the $w_k$, $R$, $C$, $T$, the face centre) and numerically ($|\langle R, C, D_1 \rangle| = 60$ and the census, edges, faces, stabilisers, cube corners, the $15$ edge axes, the five triples, $\rho$ faithful onto the $60$ even permutations, the stabiliser of $\mathcal{T}_1$ of order $12$); and Exercise 16 (faithful, transitive, $N_{S_5}(P)$ of order $20$, images even, fixed points). The check attributes and the round-1 tally were found to agree with the record. No error and no gap was found. Seven objections were raised; all are fixed.

1. **grp.zoo.s5-classes.proof-classes-from-centralisers** (the comparison after it, and its *Packaging*), `unclear`. A leftover of round-1 objection 2: the comparison still said "Proof B computes centralisers", while its last sentence said the centralisers come from Proof A, and the *Packaging* "six stabiliser computations" gave the same impression. *Fixed:* "Proof B takes the centraliser orders from Proof A and lets the arithmetic prove…"; the last sentence now says only that the proofs on $A_5$ use the same centralisers; *Packaging:* "six applications of orbit–stabiliser and a count that leaves no room".
2. **grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes** (closing remark), the Connections section ("What it is the same idea as") and the front-matter connection to [[grp.actions.dodecahedron-is-a5]], `unclear`. The Connections section said the proof here "is the proof planned for the dodecahedron", while the closing remark said a second proof, through classes and simplicity, is the one planned there. *Fixed,* after reading the blueprint of the actions cluster, which plans two proofs of [[grp.actions.dodecahedron-is-a5]]: one acts on the five inscribed cubes and identifies the image by the permutation each kind of rotation makes (the action is faithful and its image contains all twenty $3$-cycles, which generate $A_5$); the other sorts the rotations by angle into sets of sizes $1, 15, 20, 12, 12$, proves simplicity by the class-size test, and deduces faithfulness and an image in $A_5$. All three places now say this: the first planned proof uses the same five cubes as the proof here but identifies the image by its $3$-cycles, not by its order; the second goes through classes and simplicity. (The actions cluster's own plan lists the same two proofs for an optional, unwritten lesson, under the id `grp.actions.dodecahedron-rotations`; this lesson keeps the blueprint id.)
3. Front matter, [[grp.cosets.index-two-normal]], `nit`. The reason said "a subgroup of order 30 of $A_5$ would be normal", which no unit argues (Proof A acts on cosets, Proof B uses squares), and omitted part 1 of the proof on $S_5$ and Exercise 14. *Fixed:* the reason now names part 1 of the proof on $S_5$ (a subgroup of index $2$ is normal), the subgroups of order $3$ and $5$ inside those of order $6$ and $10$, and Exercise 14 ($H \cap A_5$ is normal in $H$).
4. Front matter, [[grp.zoo.index-two-subgroup-contains-squares]] and [[grp.permutations.an-generated-by-3-cycles]], `nit`. The first reason said Exercise 5 uses the fact, but its solution only recalls it under **Where else**; the second omitted Exercise 16, which cites it. *Fixed:* the first reason now says the solution of Exercise 5 recalls the fact under Where else; the second adds Exercise 16, where it shows that the image of $A_5$ in $S_6$ is even.
5. **grp.zoo.a5-classes.proof-split-the-classes-of-s5** (the comparison), `nit`. "A class splits when all the parts … are odd and pairwise distinct" should be "exactly when", since the next sentence uses the converse. *Fixed.* The script now asserts the criterion on the cycle type, in both directions, for every element of $A_5$.
6. **grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes**, Step 2, `nit`. The squared distances "$4\varphi^2$, $4 + 4\varphi^2$ … or $2\varphi^2 + 2\varphi + 2 = 4\varphi + 4$" read as three values, though $4\varphi^2 = 4\varphi + 4$. *Fixed:* Step 2 now says the squared distance is $4\varphi + 4$ or $4 + 4\varphi^2$, and gives it point by point: $4\varphi^2 = 4\varphi + 4$ for $(0, 1, -\varphi)$, $2\varphi^2 + 2\varphi + 2 = 4\varphi + 4$ for $(\pm 1, -\varphi, 0)$ and $(\pm\varphi, 0, -1)$, and $4 + 4\varphi^2$ for $-v_0$. The surrounding text (Step 4, and Step 6, where $4\varphi^2$ and $4 + 4\varphi^2$ are two different values) was checked and needed no change. The script asserts $4\varphi^2 = 4\varphi + 4$ and each of these distances.
7. **grp.zoo.a5-subgroups.proof-sort-by-order**, maximal subgroups, `nit`. "The others are not maximal" went through orders $2, 3, 4, 5$ and skipped the trivial subgroup. *Fixed:* "and $\lbrace e \rbrace$ lies in any of them". The script asserts each containment and that the maximal subgroups are exactly those of orders $12$, $10$ and $6$.

**Found sound in round 2.** Apart from the objections above, every unit changed in round 1: grp.zoo.a5-subgroups, grp.zoo.s5-classes.proof-count-by-cycle-type, grp.zoo.a5-classes.proof-centraliser-orders, grp.zoo.a5-normal-subgroups.proof-reach-a-three-cycle, grp.zoo.a5-subgroups.proof-sort-by-order, grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes, grp.zoo.a5-automorphisms.proof-act-on-the-point-stabilisers, x.grp.zoo.a5-and-s5.10, x.grp.zoo.a5-and-s5.16, and the comparisons after the proofs on the classes of $S_5$ and $A_5$.

**Script, added in round 2.** `checks/a5_s5.py` now also asserts: for every $c \in A_5$, that its $S_5$-class splits in $A_5$ exactly when the parts of its cycle type, fixed points included, are odd and pairwise distinct, that is, exactly for the type $5$; that $4\varphi^2 = 4\varphi + 4$, that neither $4\varphi + 4$ nor $4 + 4\varphi^2$ is $4$, and that of the six points of $\mathcal{V}$ other than $v_0$ and its neighbours, five are at squared distance $4\varphi + 4$ and only $-v_0$ at $4 + 4\varphi^2$, with the sums printed in Step 2; and that each subgroup of order $2$, $3$, $4$, $5$ and $\lbrace e \rbrace$ lies in a larger proper subgroup as stated, the maximal subgroups being exactly those of orders $12$, $10$ and $6$. The description of the two proofs planned for [[grp.actions.dodecahedron-is-a5]] reports the blueprint and is not asserted.
