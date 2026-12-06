---
id: lesson.grp.zoo.symmetric-group-s4
title: The symmetric group S_4
cluster: grp.zoo
state: draft
assumes:
  - id: grp.permutations.cycle-decomposition
    reason: The theorem on cycle types and Exercise 3 sort the elements of S_4 by the unique decomposition of a permutation into disjoint cycles.
  - id: grp.permutations.order-from-cycle-type
    reason: The theorem on cycle types and Exercises 1 and 2 read the order of each element off its cycle type as a least common multiple.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Proof A of the theorem on cycle types identifies the conjugacy classes with the five cycle types. The relabelling rule for a conjugate of a cycle is used in both proofs of that theorem (the centralisers of part 4, and that conjugation preserves cycle type), in part 3 of Proof A on the quotient by V_4 (conjugation by G_4 permutes v_1, v_2, v_3), and in the proof on subgroups of order 8 (P_k is the centraliser of v_k).
  - id: grp.permutations.sign
    reason: Proof A of the theorem on cycle types finds the sign of each cycle type, using that the sign is a homomorphism taking the value -1 on every transposition; the data sheet and the theorem on normal subgroups describe A_4 as its kernel.
  - id: grp.permutations.cycle-as-transpositions
    reason: Proof A of the theorem on cycle types writes an r-cycle as a product of r - 1 transpositions to find its sign; Exercise 5(e) does the same for a 4-cycle.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The solution of Exercise 14 identifies a subgroup containing all 3-cycles with A_4.
  - id: grp.permutations.aut-of-sn
    reason: The data sheet quotes that every automorphism of S_4 is inner, so that Aut(S_4) is isomorphic to S_4; the false statement on isomorphic subgroups uses it to show that no automorphism of S_4 carries V to another copy of V_4.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The solution of Exercise 15(a) uses that for n at least 5 the only normal subgroups of S_n are 1, A_n and S_n; the false statement on normal subgroups of S_n quotes it as the true statement it is confused with.
  - id: grp.permutations.generators-of-sn
    reason: The data sheet quotes that a transposition and a 4-cycle such as (1 2) and (1 2 3 4) generate S_4.
  - id: grp.cosets.lagrange
    reason: The proof of the subgroup theorem limits subgroup orders to the divisors of 24, and the proof on normal subgroups does the same for the order of a normal subgroup; Proof A on the quotient by V_4 finds the order of the image of the action divisible by 6, from elements of orders 2 and 3 in it; the proof on subgroups of order 8 uses that the order of the intersection of P and V divides 4 and the order of PV divides 24; several solutions, among them Step 1 of Exercise 6, use that element orders divide subgroup orders.
  - id: grp.cosets.index-two-normal
    reason: Proof A on subgroups of order 6 and Step 1 of Exercise 6 use that the subgroup of order 3 has index 2 in a subgroup of order 6, so is normal in it; the subgroup theorem, Exercise 5(c) and Exercise 14 use that a subgroup of order 12 is normal.
  - id: grp.cosets.product-formula
    reason: Proof B on the quotient by V_4 computes the order of the product of a point stabiliser and V_4; the proof on subgroups of order 8 computes the order of PV.
  - id: grp.homs.first-isomorphism
    reason: Proof A on the quotient by V_4 gets the order of the kernel of the action on the three splittings from the order of its image, and identifies S_4 / V_4 with that image.
  - id: grp.homs.correspondence
    reason: The proof on subgroups of order 8 matches subgroups of S_4 containing V_4 with subgroups of S_4 / V_4.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the theorem on cycle types gets class sizes as indices of centralisers; Proof B on subgroups of order 6 uses that orbit sizes divide the group order; the proof on the cube counts the rotations a second time from the orbit and stabiliser of a face centre; Exercise 9 counts conjugates of a subgroup as the index of its normaliser.
  - id: grp.actions.stabilisers-conjugate
    reason: Both proofs on subgroups of order 6 show that the four point stabilisers are conjugate, by conjugating with a permutation that moves one point to the other.
  - id: grp.actions.cauchy
    reason: Both proofs on subgroups of order 6, and the solution of Exercise 6, start from an element of order 3 in a group of order 6.
  - id: grp.products.internal-semidirect-product
    reason: Proof B on the quotient by V_4 recognises S_4 as V_4 extended by a point stabiliser.
  - id: grp.sylow.sylow-of-sn
    reason: Named, not used as a warrant. The subgroups of order 8 are the Sylow 2-subgroups of S_4, the case n = 4 of the general description there; the lesson finds them and shows they are conjugate directly, in the theorem on subgroups of order 8 and the subgroup theorem.
  - id: grp.sylow.counting
    reason: The solution of Exercise 11, and the remark after the proof on subgroups of order 8, use the two conditions on the number of Sylow 2-subgroups.
  - id: grp.solvable.derived-subgroup
    reason: The theorem on normal subgroups and the example on the derived series bound S_4' and A_4' using that the derived subgroup is the smallest normal subgroup with abelian quotient.
  - id: grp.zoo.s3
    reason: Point stabilisers and S_4 / V_4 are identified with S_3; the proof on subgroups of order 8 uses that S_3 has exactly three subgroups of order 2; Exercise 12 uses that S_3 has six automorphisms and three subgroups of order 2; the false statement on normal subgroups of S_n and Exercise 15(b) use that the normal subgroups of S_3 are 1, A_3 and S_3.
  - id: grp.zoo.v4
    reason: The data sheet identifies V with the Klein four-group; the example on S_4 as V extended by its automorphisms uses that the automorphisms of V_4 are the six permutations of its three involutions.
  - id: grp.zoo.d4
    reason: The subgroups of order 8 are identified with the symmetry group of a square, the dihedral group of order 8.
  - id: grp.nilpotent.normal-meets-centre
    reason: The false statement on nilpotence uses its part 1, that a non-trivial nilpotent group has non-trivial centre, to show that S_4 is not nilpotent.
  - id: grp.nilpotent.finite-characterisation
    reason: Named, not used as a warrant. The false statement on nilpotence explains the failure by the description of a finite nilpotent group as the product of its Sylow subgroups, each normal; its witness rests on the centre alone.
  - id: grp.foundations.exponent-two-abelian
    reason: The subgroup theorem sorts groups of order 4 into cyclic groups and groups in which every element squares to the identity.
techniques: [tech.count-by-successive-choices, tech.conjugate-by-relabelling, tech.act-by-conjugation-on-elements, tech.count-elements-by-order, tech.build-normal-subgroups-from-classes, tech.build-a-set-to-act-on, tech.list-the-possible-kernels, tech.identify-a-quotient-by-a-surjection, tech.recognise-a-product-from-inside, tech.compare-sizes-to-force-equality, tech.orbit-sizes-divide-the-order, tech.identify-by-a-faithful-action-and-order, tech.lift-from-a-quotient, tech.act-by-conjugation-on-subgroups, tech.narrow-the-sylow-count, tech.distinguish-by-an-invariant]
connections:
  - from: grp.zoo.s4-normal-series
    rel: contrasts-with
    to: grp.permutations.normal-subgroups-of-sn
    reason: For n at least 5 the only normal subgroups of S_n are 1, A_n and S_n; S_4 has a fourth, V_4, and it is the only symmetric group with a normal subgroup other than these.
  - from: grp.zoo.s4-quotient-by-v4
    rel: uses
    to: grp.homs.first-isomorphism
    reason: Proof A finds a surjection from S_4 onto the symmetric group of the three splittings into pairs with kernel V_4 and concludes S_4 / V_4 is isomorphic to S_3.
  - from: grp.zoo.s4-sylow-subgroups
    rel: specialises
    to: grp.sylow.sylow-of-sn
    reason: The three subgroups of order 8 of S_4 are the Sylow 2-subgroups of S_4, each the symmetry group of a square on the four points.
  - from: grp.zoo.s4-cube
    rel: specialises
    to: grp.linear.finite-subgroups-of-so3
    reason: The rotation group of the cube is the octahedral group among the finite rotation groups of space, and it is S_4.
  - from: grp.zoo.s4-subgroups-of-order-6
    rel: contrasts-with
    to: grp.permutations.a4-no-subgroup-of-order-6
    reason: A_4 has no subgroup of index 2, while in S_4 every subgroup of order 6 is a point stabiliser; Proof A uses the same normaliser argument that, inside A_4, finds no room.
  - from: grp.zoo.s4-quotient-by-v4
    rel: illuminates
    to: grp.products.holomorph
    reason: A point stabiliser acts on V_4 by conjugation through all six automorphisms of V_4, so S_4 is V_4 extended by its full automorphism group, the holomorph of V_4.
checks:
  scripts: [checks/s4.py]
  attack: {date: 2026-12-05, objections: 24, open: 0, note: "two rounds: round 1 read the whole lesson (2 error, 4 gap, 4 unclear, 7 nit; all fixed or answered); round 2 the units changed in round 1 (2 gap, 1 unclear, 4 nit; all fixed); no false mathematical statement found in either round; none disputed"}
---

# The symmetric group $S_4$

Throughout, $S_4$ is the group of all bijections of $\lbrace 1, 2, 3, 4 \rbrace$ to itself, and permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. The following names are fixed for the whole lesson.

- The three **double transpositions** are named by the partner of $4$:

$$v_1 = (1\,4)(2\,3), \qquad v_2 = (2\,4)(1\,3), \qquad v_3 = (3\,4)(1\,2), \qquad V = \lbrace e, v_1, v_2, v_3 \rbrace .$$

- The three **splittings** of $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs are named the same way: $\Pi_k$ is the splitting in which $4$ is paired with $k$. So $\Pi_1 = 14/23$, $\Pi_2 = 24/13$, $\Pi_3 = 34/12$, where $ab/cd$ is short for $\lbrace \lbrace a, b \rbrace, \lbrace c, d \rbrace \rbrace$. The double transposition $v_k$ swaps the two points inside each block of $\Pi_k$.
- $G_x$ is the stabiliser of the point $x$ in $S_4$: the permutations with $\sigma(x) = x$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-diagonals-and-pairings check=attacked,script -->
**Two actions of groups of order $24$ on a few objects.**

*Case 1: the rotations of a cube acting on its four long diagonals.* Take the cube with corners $(\pm 1, \pm 1, \pm 1)$. Its rotations are the $3 \times 3$ matrices that permute the coordinate axes with signs (each row and each column has one entry $\pm 1$ and the rest $0$) and have determinant $1$; this description of the rotations is taken from geometry. There are $24$: the first column is one of the $6$ vectors $\pm e_i$, the second one of the $4$ vectors $\pm e_j$ with $j \ne i$, and the third column is then $\pm e_k$ for the remaining $k$, with the sign forced by the determinant. A rotation sends a corner to a corner and the opposite corner to the opposite corner, so it permutes the four long diagonals

$$d_1 \ni \pm(1,1,1), \qquad d_2 \ni \pm(-1,1,1), \qquad d_3 \ni \pm(1,-1,1), \qquad d_4 \ni \pm(1,1,-1).$$

The rotations fall into five kinds, and each kind permutes the diagonals in one way:

| Kind of rotation | How many | One of them | Permutation of the diagonals | Diagonals fixed |
|---|---|---|---|---|
| identity | $1$ | $(x, y, z) \mapsto (x, y, z)$ | $e$ | $4$ |
| quarter turn about an axis through two face centres | $6$ | $(x, y, z) \mapsto (-y, x, z)$ | $(1\,2\,4\,3)$ | $0$ |
| half turn about an axis through two face centres | $3$ | $(x, y, z) \mapsto (-x, -y, z)$ | $(1\,4)(2\,3)$ | $0$ |
| third of a turn about a long diagonal | $8$ | $(x, y, z) \mapsto (z, x, y)$ | $(2\,3\,4)$ | $1$ |
| half turn about an axis through midpoints of two opposite edges | $6$ | $(x, y, z) \mapsto (-x, z, y)$ | $(1\,2)$ | $2$ |

For instance the quarter turn sends $(1,1,1) \mapsto (-1,1,1)$, so $d_1 \mapsto d_2$; $(-1,1,1) \mapsto (-1,-1,1) = -(1,1,-1)$, so $d_2 \mapsto d_4$; $(1,1,-1) \mapsto (-1,1,-1) = -(1,-1,1)$, so $d_4 \mapsto d_3$; and $(1,-1,1) \mapsto (1,1,1)$, so $d_3 \mapsto d_1$. Every rotation other than the identity moves at least two diagonals. **Only the identity fixes all four diagonals**, and the $24$ rotations give $24$ different permutations of the diagonals.

*Case 2: $S_4$ acting on the three splittings.* A permutation $\sigma$ sends a splitting $ab/cd$ to the splitting $\sigma(a)\sigma(b)/\sigma(c)\sigma(d)$. For example $(1\,2\,3)$ sends $\Pi_3 = 34/12$ to $14/23 = \Pi_1$, $\Pi_1$ to $24/31 = \Pi_2$, and $\Pi_2$ to $34/21 = \Pi_3$. By cycle type:

| Cycle type in $S_4$ | How many | One of them | Permutation of $\Pi_1, \Pi_2, \Pi_3$ | Splittings fixed |
|---|---|---|---|---|
| identity | $1$ | $e$ | identity | $3$ |
| double transposition | $3$ | $(1\,4)(2\,3)$ | identity | $3$ |
| transposition | $6$ | $(1\,2)$ | swaps $\Pi_1$ and $\Pi_2$ | $1$ |
| $4$-cycle | $6$ | $(1\,2\,3\,4)$ | swaps $\Pi_1$ and $\Pi_3$ | $1$ |
| $3$-cycle | $8$ | $(1\,2\,3)$ | $\Pi_3 \mapsto \Pi_1 \mapsto \Pi_2 \mapsto \Pi_3$ | $0$ |

**Exactly four permutations fix all three splittings**: $e$ and the three double transpositions. Each of the six permutations of $\lbrace \Pi_1, \Pi_2, \Pi_3 \rbrace$ is made by exactly four elements of $S_4$.

*What do the two cases share? And where do they differ?*

<details>
<summary>Answer</summary>

In each case a group of order $24$ acts on a small set built from it (four diagonals, three splittings), and so maps to the symmetric group of that set by a homomorphism. The elements that fix everything form the kernel, a normal subgroup, and the size of the group is the size of the kernel times the size of the image: $24 = 1 \cdot 24$ in Case 1 and $24 = 4 \cdot 6$ in Case 2. In both cases the image is the whole symmetric group of the set.

They differ in the kernel. In Case 1 it is trivial, so the rotation group of the cube is a copy of $S_4$ ([[grp.zoo.s4-cube]]). In Case 2 it is $V$, so $V$ is a normal subgroup of $S_4$ and $S_4 / V \cong S_3$ ([[grp.zoo.s4-quotient-by-v4]]). The tables also line up: the five kinds of rotation correspond to the five cycle types, with the same counts $1, 6, 3, 8, 6$.

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.s4 check=attacked,script -->
**Data sheet ($S_4$).** $S_4$ is the group of the $24$ permutations of $\lbrace 1, 2, 3, 4 \rbrace$ under composition. It is generated by $(1\,2)$ and $(1\,2\,3\,4)$ ([[grp.permutations.generators-of-sn]]). $A_4$ is the kernel of the sign homomorphism $S_4 \to \lbrace \pm 1 \rbrace$: the $12$ even permutations, namely $e$, the three double transpositions and the eight $3$-cycles (by the column of signs in [[grp.zoo.s4-cycle-types]]).

| Invariant | Value | Where |
|---|---|---|
| Order | $24$ | above |
| Cycle types and class sizes | identity $1$, transpositions $6$, double transpositions $3$, $3$-cycles $8$, $4$-cycles $6$ | [[grp.zoo.s4-cycle-types]] |
| Elements by order | order $1$: one; order $2$: nine; order $3$: eight; order $4$: six | [[grp.zoo.s4-cycle-types]] |
| Exponent | $12$; no element of order $6$ or $12$ | [[grp.zoo.s4-cycle-types]] |
| Centre | trivial | [[grp.zoo.s4-cycle-types]] |
| Subgroups | $30$, in $11$ conjugacy classes; at least one of each order dividing $24$ | [[grp.zoo.s4-subgroups]] |
| Subgroups of order $6$ | four, the point stabilisers, each $\cong S_3$ | [[grp.zoo.s4-subgroups-of-order-6]] |
| Normal subgroups | $1 < V < A_4 < S_4$, quotients $V_4$, $C_3$, $C_2$ | [[grp.zoo.s4-normal-series]] |
| Derived subgroup, abelianisation | $A_4$, and $S_4 / A_4 \cong C_2$ | [[grp.zoo.s4-normal-series]] |
| Quotient by $V$ | $S_4 / V \cong S_3$, and $S_4$ is $V$ extended by $G_4 \cong S_3$ | [[grp.zoo.s4-quotient-by-v4]] |
| Sylow subgroups | three of order $8$, each $\cong D_4$; four of order $3$ | [[grp.zoo.s4-sylow-subgroups]] |
| Other model | the rotation group of a cube | [[grp.zoo.s4-cube]] |
| Automorphisms | all inner, $\mathrm{Aut}(S_4) \cong S_4$ | [[grp.permutations.aut-of-sn]] |

The double transpositions multiply like the non-identity elements of $V_4$: $v_1 v_2 = v_3$, $v_2 v_3 = v_1$, $v_3 v_1 = v_2$, and each squares to $e$. For instance $v_1 v_2 = (1\,4)(2\,3)(2\,4)(1\,3)$ sends $1 \mapsto 3 \mapsto 2$, $2 \mapsto 4 \mapsto 1$, $3 \mapsto 1 \mapsto 4$, $4 \mapsto 2 \mapsto 3$, which is $(1\,2)(3\,4) = v_3$. So $V$ is a subgroup isomorphic to $V_4$ ([[grp.zoo.v4]]).

<!-- unit: kind=theorem id=grp.zoo.s4-cycle-types check=attacked,script -->
**Theorem (cycle types, orders, classes, centre).**

1. Every element of $S_4$ other than $e$ is a $2$-cycle, a $3$-cycle, a $4$-cycle, or a product of two disjoint $2$-cycles. The numbers of elements of the five cycle types are:

| Cycle type | Example | Number | Order | Sign |
|---|---|---|---|---|
| identity | $e$ | $1$ | $1$ | even |
| transposition | $(1\,2)$ | $6$ | $2$ | odd |
| double transposition | $(1\,2)(3\,4)$ | $3$ | $2$ | even |
| $3$-cycle | $(1\,2\,3)$ | $8$ | $3$ | even |
| $4$-cycle | $(1\,2\,3\,4)$ | $6$ | $4$ | odd |

2. Elements of order $1, 2, 3, 4$ occur $1, 9, 8, 6$ times; no other order occurs, and the exponent of $S_4$ is $12$.
3. The conjugacy classes of $S_4$ are the five cycle types, and the class equation reads $24 = 1 + 6 + 3 + 8 + 6$.
4. The centralisers of the examples have orders $24$, $4$, $8$, $3$, $4$:

$$\begin{aligned} C_{S_4}((1\,2)) &= \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace, \\ C_{S_4}((1\,2)(3\,4)) &= \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace, \\ C_{S_4}((1\,2\,3)) &= \langle (1\,2\,3) \rangle, \qquad C_{S_4}((1\,2\,3\,4)) = \langle (1\,2\,3\,4) \rangle . \end{aligned}$$

5. The centre $Z(S_4)$ is trivial.

<!-- unit: kind=theorem id=grp.zoo.s4-subgroups-of-order-6 check=attacked,script -->
**Theorem (subgroups of order $6$).** $S_4$ has exactly four subgroups of order $6$: the point stabilisers $G_1, G_2, G_3, G_4$. Each $G_x$ is isomorphic to $S_3$, by restricting its permutations to the three points other than $x$. The four are conjugate to one another, and none of them is cyclic.

<!-- unit: kind=theorem id=grp.zoo.s4-normal-series check=attacked,script -->
**Theorem (normal subgroups).** The normal subgroups of $S_4$ are exactly $1$, $V$, $A_4$ and $S_4$. They form a chain

$$1 < V < A_4 < S_4$$

with quotients $V / 1 \cong V_4$, $A_4 / V \cong C_3$ and $S_4 / A_4 \cong C_2$. The derived subgroup of $S_4$ is $A_4$.

<!-- unit: kind=theorem id=grp.zoo.s4-quotient-by-v4 check=attacked,script -->
**Theorem (the quotient by $V$).**

1. Let $S_4$ act on the set $\Pi = \lbrace \Pi_1, \Pi_2, \Pi_3 \rbrace$ of splittings into two pairs, and let $\varphi : S_4 \to \mathrm{Sym}(\Pi)$ record the action. Then $\varphi$ is surjective with kernel $V$, so $S_4 / V \cong \mathrm{Sym}(\Pi) \cong S_3$.
2. For each point $x$, $G_x \cap V = 1$ and $G_x V = S_4$. So $S_4$ is the internal semidirect product of the normal subgroup $V$ by $G_x \cong S_3$, and $\sigma \mapsto \sigma V$ is an isomorphism $G_x \to S_4 / V$.
3. For $\sigma \in G_4$, $\varphi(\sigma)$ sends $\Pi_k$ to $\Pi_{\sigma(k)}$, and conjugation by $\sigma$ sends $v_k$ to $v_{\sigma(k)}$. So $\varphi$ restricted to $G_4$ is "the same permutation, written on the splittings", and $G_4$ permutes the three non-identity elements of $V$ in all six ways.

<!-- unit: kind=theorem id=grp.zoo.s4-cube check=attacked,script -->
**Theorem (the cube).** Let $R$ be the group of the $24$ rotations of the cube with corners $(\pm 1, \pm 1, \pm 1)$, described in [[grp.zoo.pair-diagonals-and-pairings]]. Recording each rotation by the permutation it makes of the four long diagonals is an isomorphism $R \to S_4$.

<!-- unit: kind=theorem id=grp.zoo.s4-sylow-subgroups check=attacked,script -->
**Theorem (subgroups of order $8$ and $3$).**

1. $S_4$ has exactly three subgroups of order $8$. They are the stabilisers of the three splittings: $P_k = \lbrace \sigma \in S_4 : \sigma(\Pi_k) = \Pi_k \rbrace$, which is also the centraliser of $v_k$. Each contains $V$, any two of them meet in $V$, and each is isomorphic to $D_4$. For example

$$P_3 = V \cup (1\,2)V = \lbrace e, v_1, v_2, v_3, (1\,2), (3\,4), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace$$

is the symmetry group of a square whose corners are labelled $1, 3, 2, 4$ in order round it, so that $1, 2$ are opposite and $3, 4$ are opposite.
2. $S_4$ has exactly four subgroups of order $3$, the subgroups $\langle (a\,b\,c) \rangle$; the one generated by a $3$-cycle fixing $x$ lies in $G_x$.

<!-- unit: kind=theorem id=grp.zoo.s4-subgroups check=attacked,script -->
**Theorem (all subgroups).** $S_4$ has exactly $30$ subgroups. By order:

| Order | $1$ | $2$ | $3$ | $4$ | $6$ | $8$ | $12$ | $24$ |
|---|---|---|---|---|---|---|---|---|
| Number of subgroups | $1$ | $9$ | $4$ | $7$ | $4$ | $3$ | $1$ | $1$ |

They fall into $11$ conjugacy classes:

| Order | Representative | Isomorphic to | Conjugates | Normal |
|---|---|---|---|---|
| $1$ | $1$ | trivial | $1$ | yes |
| $2$ | $\langle (1\,2) \rangle$ | $C_2$ | $6$ | no |
| $2$ | $\langle (1\,2)(3\,4) \rangle$ | $C_2$ | $3$ | no |
| $3$ | $\langle (1\,2\,3) \rangle$ | $C_3$ | $4$ | no |
| $4$ | $\langle (1\,2\,3\,4) \rangle$ | $C_4$ | $3$ | no |
| $4$ | $V$ | $V_4$ | $1$ | yes |
| $4$ | $\langle (1\,2), (3\,4) \rangle$ | $V_4$ | $3$ | no |
| $6$ | $G_4$ | $S_3$ | $4$ | no |
| $8$ | $P_3$ | $D_4$ | $3$ | no |
| $12$ | $A_4$ | $A_4$ | $1$ | yes |
| $24$ | $S_4$ | $S_4$ | $1$ | yes |

In particular $S_4$ has a subgroup of every order dividing $24$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles of=grp.zoo.s4-cycle-types check=attacked,script -->
**Proof A of the theorem on cycle types: count by choosing the cycles.**

*Idea.* The cycle type of a permutation of four points is a way of writing $4$ as a sum of cycle lengths, and there are five. Count the permutations of each type by choosing their cycles; conjugacy classes are cycle types by the general theorem.

1. By [[grp.permutations.cycle-decomposition]] every $\sigma \in S_4$ is a product of disjoint cycles, uniquely up to order, and the lengths of the cycles, counting fixed points as cycles of length $1$, add up to $4$. The ways of writing $4$ as a sum of positive integers, ignoring order, are $1+1+1+1$, $2+1+1$, $2+2$, $3+1$ and $4$. They give the identity, the transpositions, the double transpositions, the $3$-cycles and the $4$-cycles. Every non-identity element is of one of the last four types, which is the first sentence of part 1.

*Counts.* A transposition is determined by the set of its two points: $\binom{4}{2} = 6$. A double transposition is determined by a splitting of the four points into two pairs: $3$, since the partner of $4$ can be chosen in $3$ ways. A $3$-cycle is determined by its fixed point ($4$ ways) and a cyclic order on the other three points: $(a\,b\,c)$ and $(a\,c\,b)$ are the two, since a $3$-cycle can be written to start with $a$, and then the next entry is $b$ or $c$. That gives $4 \cdot 2 = 8$. A $4$-cycle can be written to start with $1$, as $(1\,a\,b\,c)$, and then $a, b, c$ are $2, 3, 4$ in one of $3! = 6$ orders, each giving a different $4$-cycle. So $6$. Check: $1 + 6 + 3 + 8 + 6 = 24 = 4!$.

*Signs.* An $r$-cycle is a product of $r - 1$ transpositions, $(a_1\,a_2\,\dots\,a_r) = (a_1\,a_r) \cdots (a_1\,a_3)(a_1\,a_2)$ ([[grp.permutations.cycle-as-transpositions]]); for instance $(1\,2\,3) = (1\,3)(1\,2)$. The sign is a homomorphism to $\lbrace \pm 1 \rbrace$ that sends every transposition to $-1$ ([[grp.permutations.sign]]), so an $r$-cycle has sign $(-1)^{r-1}$, and a product of disjoint cycles has the product of their signs. So the identity is even, a transposition odd ($-1$), a double transposition even ($(-1)^2$), a $3$-cycle even ($(-1)^2$) and a $4$-cycle odd ($(-1)^3$), which is the last column of the table.

2. By [[grp.permutations.order-from-cycle-type]] the order of a permutation is the least common multiple of its cycle lengths: $1, 2, \mathrm{lcm}(2,2) = 2, 3, 4$ for the five types. So the orders $1, 2, 3, 4$ occur $1$, $6 + 3 = 9$, $8$ and $6$ times. The exponent is the least common multiple of the element orders, $\mathrm{lcm}(1, 2, 3, 4) = 12$.

3. By [[grp.permutations.conjugacy-is-cycle-type]] two permutations are conjugate in $S_4$ exactly when they have the same cycle type. So the classes are the five types, of sizes $1, 6, 3, 8, 6$.

4. Conjugating a cycle by $\sigma$ applies $\sigma$ to its entries, so $\sigma$ commutes with $c$ exactly when relabelling $c$ by $\sigma$ gives $c$ back. For $(1\,2)$ this says $\sigma$ maps $\lbrace 1, 2 \rbrace$ to itself, hence also $\lbrace 3, 4 \rbrace$ to itself: $2 \cdot 2 = 4$ permutations, the ones listed. For $(1\,2)(3\,4)$ it says $\sigma$ maps the splitting $12/34$ to itself: $\sigma(1)$ is any of $4$ points, $\sigma(2)$ is then its partner, $\sigma(3)$ is one of the $2$ remaining points and $\sigma(4)$ its partner, giving $8$, the ones listed. For $(1\,2\,3)$ it says $(\sigma(1)\,\sigma(2)\,\sigma(3)) = (1\,2\,3)$. The left side fixes $\sigma(4)$ and the right side fixes only $4$, so $\sigma(4) = 4$, and $(\sigma(1), \sigma(2), \sigma(3))$ is $(1,2,3)$, $(2,3,1)$ or $(3,1,2)$: these are the powers of $(1\,2\,3)$. For $(1\,2\,3\,4)$, $(\sigma(1), \dots, \sigma(4))$ must be one of the four rotations of $(1,2,3,4)$: the powers of $(1\,2\,3\,4)$.

5. An element is central exactly when its class has one element. Only the class of $e$ does. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.cycle-as-transpositions]], [[grp.permutations.sign]].
*Packaging.* Direct: a case split on the five cycle types, each counted by successive choices.

<!-- unit: kind=proof id=grp.zoo.s4-cycle-types.proof-classes-from-centralisers of=grp.zoo.s4-cycle-types check=attacked,script -->
**Proof B of parts 1 (counts) and 3: classes from centralisers.**

*Idea.* Let $S_4$ act on itself by conjugation. The class of $x$ is its orbit and has $24 / |C_{S_4}(x)|$ elements. Take the four centralisers from part 4, which Proof A computes by relabelling; the four classes found, with $\lbrace e \rbrace$, already fill $24$ elements, which both counts each cycle type and shows each type is a single class.

Conjugation preserves cycle type, since $\sigma (a_1\, \dots\, a_r) \sigma^{-1} = (\sigma(a_1)\, \dots\, \sigma(a_r))$ for each cycle. Part 4 of the theorem, computed in Proof A from this rule alone (it does not use the counts or the classification of classes), gives centralisers of orders $4, 8, 3, 4$ for $(1\,2)$, $(1\,2)(3\,4)$, $(1\,2\,3)$, $(1\,2\,3\,4)$. By [[grp.actions.orbit-stabiliser]] applied to the conjugation action, whose stabilisers are centralisers, their classes have $24/4 = 6$, $24/8 = 3$, $24/3 = 8$ and $24/4 = 6$ elements. Each class lies inside the cycle type of its representative, and the four types are different, so these four classes and $\lbrace e \rbrace$ are disjoint. Their sizes add to $1 + 6 + 3 + 8 + 6 = 24 = |S_4|$, so they are all of $S_4$. Hence each cycle type is exactly one class, and the types have $6$, $3$, $8$, $6$ elements. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]]; the relabelling rule for conjugates and the list of five types from step 1 of Proof A.
*Packaging.* Direct: four class sizes read off as indices of known stabilisers, and a count that leaves no room.

**Comparing the two proofs.** Proof A counts the elements and quotes that cycle type determines the class; Proof B turns the centralisers of part 4 into class sizes and lets the arithmetic $1 + 6 + 3 + 8 + 6 = 24$ prove, for $S_4$ alone, the half of [[grp.permutations.conjugacy-is-cycle-type]] that says two permutations of the same type are conjugate. Proof B does not compute the centralisers itself: it takes them from part 4 of Proof A, which the rest of the lesson also uses (the centraliser of $v_3 = (1\,2)(3\,4)$ is the subgroup $P_3$ of order $8$, and the centraliser of a $3$-cycle is as small as it can be). Proof A generalises to $S_n$ without change; Proof B needs a different arithmetic for each $n$.

<!-- unit: kind=proof id=grp.zoo.s4-subgroups-of-order-6.proof-normal-three-cycle-subgroup-fixes-a-point of=grp.zoo.s4-subgroups-of-order-6 check=attacked -->
**Proof A of the theorem on subgroups of order $6$: the normal subgroup of order $3$ fixes a point.**

*Idea.* A subgroup $H$ of order $6$ contains a $3$-cycle $c$, and $\langle c \rangle$ has index $2$ in $H$, so $H$ normalises it. Conjugating $c$ moves its fixed point; since $H$ maps $\langle c \rangle$ to itself, $H$ must fix that point.

Let $H \le S_4$ with $|H| = 6$. By Cauchy's theorem ([[grp.actions.cauchy]]) $H$ has an element $c$ of order $3$; by [[grp.zoo.s4-cycle-types]] it is a $3$-cycle, so it fixes exactly one point $x$. The subgroup $N = \langle c \rangle = \lbrace e, c, c^{-1} \rbrace$ has index $2$ in $H$, so it is normal in $H$ ([[grp.cosets.index-two-normal]]). Let $h \in H$. Then $h c h^{-1} \in N$, and it is not $e$, so it is $c$ or $c^{-1}$; both fix exactly the point $x$. On the other hand $h c h^{-1}$ fixes $h(x)$, because $h c h^{-1}(h(x)) = h(c(x)) = h(x)$. So $h(x) = x$. Hence $H \le G_x$.

The stabiliser $G_x$ consists of the permutations of the three points other than $x$, extended by $x \mapsto x$; restricting to those three points is an isomorphism $G_x \to S_3$, and $|G_x| = 6$. Since $H \le G_x$ and both have six elements, $H = G_x$. Conversely each $G_x$ is a subgroup of order $6$, and different points give different stabilisers ($G_x$ contains a transposition moving $y$ for each $y \ne x$). So there are exactly four.

The four are conjugate: for any $\tau$ with $\tau(x) = y$, $\tau G_x \tau^{-1} = G_y$ ([[grp.actions.stabilisers-conjugate]]). None is cyclic, because $S_4$ has no element of order $6$ ([[grp.zoo.s4-cycle-types]]). $\blacksquare$

*Uses.* [[grp.actions.cauchy]], [[grp.cosets.index-two-normal]], [[grp.zoo.s4-cycle-types]], [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six of=grp.zoo.s4-subgroups-of-order-6 check=attacked -->
**Proof B: the orbits of $H$ on the four points.**

*Idea.* Let $H$ act on $\lbrace 1, 2, 3, 4 \rbrace$. Orbit sizes divide $6$, so no orbit has size $4$; a $3$-cycle in $H$ makes an orbit of size $3$, and the leftover point is fixed by all of $H$.

Let $H \le S_4$ with $|H| = 6$, acting on $\lbrace 1, 2, 3, 4 \rbrace$ by restricting the natural action. By [[grp.actions.orbit-stabiliser]] each orbit has size $[H : H_y]$, which divides $6$; an orbit has at most $4$ points, so its size is $1$, $2$ or $3$. By Cauchy's theorem ([[grp.actions.cauchy]]) $H$ contains an element of order $3$, which is a $3$-cycle $(a\,b\,c)$ by [[grp.zoo.s4-cycle-types]], and it carries $a$ to $b$ and $b$ to $c$, so $a, b, c$ lie in one orbit. That orbit has at least $3$ points and at most $3$, so it is $\lbrace a, b, c \rbrace$. The orbits partition the four points, so the fourth point $x$ forms an orbit by itself: $h(x) = x$ for every $h \in H$. So $H \le G_x$, and $H = G_x$ since both have six elements.

The rest is the second and third paragraphs of Proof A, repeated here. Conversely each $G_x$ is a subgroup of order $6$, isomorphic to $S_3$ by restricting its permutations to the three points other than $x$, and different points give different stabilisers, since $G_x$ contains a transposition moving $y$ for each $y \ne x$; so there are exactly four. They are conjugate, since $\tau G_x \tau^{-1} = G_{\tau(x)}$ for every $\tau \in S_4$ ([[grp.actions.stabilisers-conjugate]]), and none is cyclic, since $S_4$ has no element of order $6$ ([[grp.zoo.s4-cycle-types]]). $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.cauchy]], [[grp.zoo.s4-cycle-types]] (an element of order $3$ is a $3$-cycle; no element has order $6$), [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct: the $3$-cycle gives an orbit of size $3$, divisibility rules out an orbit of size $4$, and the point left over is fixed.

**Comparing the two proofs.** Both find a $3$-cycle with Cauchy's theorem. Proof A then uses the group structure of $H$ (the index-$2$ subgroup is normal). Proof B uses the action of $H$ on the four points: the $3$-cycle puts three points in one orbit, and divisibility ([[tech.orbit-sizes-divide-the-order]]) stops that orbit from growing to all four. Divisibility alone would not force a fixed point, since orbit sizes $2 + 2$ also cover four points; the orbit of size $3$ is what does it. Proof B reaches the fixed point in fewer steps, and its pattern generalises: if $H \le S_n$ contains an element with a cycle of length $n - 1$, and $n$ does not divide $|H|$, then $H$ fixes the point that cycle misses, because the orbit containing the cycle has $n - 1$ or $n$ points and cannot have $n$. Both proofs also show why $A_4$, which also contains $3$-cycles, has no subgroup of order $6$: either one puts such an $H$ inside some $G_x$, and $G_x \cap A_4 = \langle c \rangle$ for a $3$-cycle $c$ fixing $x$, which has only three elements ([[grp.permutations.a4-no-subgroup-of-order-6]]). They differ in what they look at. Proof A uses only that $H$ normalises $\langle c \rangle$, so it shows more: every permutation normalising $\langle c \rangle$ fixes $x$, that is, $N_{S_4}(\langle c \rangle) \le G_x$, with equality, as Exercise 9 finds for $c = (1\,2\,3)$. Proof B uses only the orbits of $H$ on the four points, and needs no subgroup of $H$ to be normal. Exercise 6 runs Proof A element by element.

<!-- unit: kind=proof id=grp.zoo.s4-normal-series.proof-unions-of-classes of=grp.zoo.s4-normal-series check=attacked,script -->
**Proof of the theorem on normal subgroups: unions of classes.**

*Idea.* A normal subgroup is a union of conjugacy classes containing $\lbrace e \rbrace$, and its order divides $24$. Only four unions of the classes of sizes $1, 6, 3, 8, 6$ pass that test.

Let $N \trianglelefteq S_4$. Then $N$ contains $e$, and with any element it contains its whole class, so $N$ is $\lbrace e \rbrace$ together with some of the classes of sizes $6$ (transpositions), $3$ (double transpositions), $8$ ($3$-cycles) and $6$ ($4$-cycles), by [[grp.zoo.s4-cycle-types]]. By [[grp.cosets.lagrange]], $|N|$ divides $24$, so $|N| \in \lbrace 1, 2, 3, 4, 6, 8, 12, 24 \rbrace$. The sums $1 + (\text{a sub-collection of } 6, 3, 8, 6)$ are

$$1,\ 4,\ 7,\ 9,\ 10,\ 12,\ 13,\ 15,\ 16,\ 18,\ 21,\ 24 ,$$

and only $1$, $4 = 1 + 3$, $12 = 1 + 3 + 8$ and $24$ divide $24$. (Some sums arise in two ways, for instance $7 = 1 + 6$ with either class of size $6$; the same is true of $10$, $15$ and $18$, and none of them divides $24$.) So $N$ is one of: $\lbrace e \rbrace$; $\lbrace e \rbrace$ with the double transpositions, which is $V$; $\lbrace e \rbrace$ with the double transpositions and the $3$-cycles, which is the set of even permutations $A_4$; or $S_4$. Each of these is a subgroup ($V$ by the products computed in the data sheet [[grp.zoo.s4]], $A_4$ as the kernel of the sign [[grp.permutations.sign]]) and is a union of classes, so each is normal.

*Quotients.* $V / 1 \cong V \cong V_4$. $A_4 / V$ has order $12/4 = 3$, a prime, so it is cyclic. $S_4 / A_4$ has order $2$, so it is cyclic.

*Derived subgroup.* The derived subgroup $S_4'$ is the smallest normal subgroup of $S_4$ with abelian quotient ([[grp.solvable.derived-subgroup]]), and $S_4 / A_4$ is abelian, so $S_4' \le A_4$. The commutator of $(1\,2)$ and $(1\,3)$ is

$$(1\,2)(1\,3)(1\,2)^{-1}(1\,3)^{-1} = \big((1\,2)(1\,3)\big)^2 = (1\,3\,2)^2 = (1\,2\,3),$$

using that a transposition is its own inverse; and $(1\,2)(1\,3)$ sends $1 \mapsto 3$, $3 \mapsto 1 \mapsto 2$, $2 \mapsto 1$, so it is $(1\,3\,2)$. So $S_4'$ contains a $3$-cycle. $S_4'$ is normal, so it is one of $1, V, A_4, S_4$; it lies in $A_4$ and is not inside $V$, so $S_4' = A_4$. $\blacksquare$

*Uses.* [[grp.zoo.s4]], [[grp.zoo.s4-cycle-types]], [[grp.cosets.lagrange]], [[grp.permutations.sign]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct: an exhaustive check of the twelve possible sums.

<!-- unit: kind=proof id=grp.zoo.s4-quotient-by-v4.proof-act-on-the-three-pairings of=grp.zoo.s4-quotient-by-v4 check=attacked,script -->
**Proof A of parts 1 and 3 of the theorem on the quotient: act on the three splittings.**

*Idea.* Build a set of three things that $S_4$ permutes, the splittings into pairs. The action is a homomorphism to a group of order $6$. Two elements show it is onto, so its kernel has $24/6 = 4$ elements; the kernel contains $V$, so it is $V$, and $V$ is normal because it is a kernel.

*A homomorphism.* For $\sigma \in S_4$ and a splitting $ab/cd$, the image $\sigma(a)\sigma(b)/\sigma(c)\sigma(d)$ is again a splitting, and $(\sigma\tau)$ acts as $\sigma$ after $\tau$. So $\sigma \mapsto \varphi(\sigma)$ is a homomorphism $S_4 \to \mathrm{Sym}(\Pi)$.

*The kernel contains $V$.* Let $v = (a\,b)(c\,d)$ be a double transposition. It maps the splitting $ab/cd$ to $ba/dc$, the same splitting. It maps $ac/bd$ to $bd/ac$ and $ad/bc$ to $bc/ad$, the same splittings again. These are all three splittings, so $v \in \ker \varphi$.

*Surjective.* The transposition $(1\,2)$ sends $\Pi_1 = 14/23$ to $24/13 = \Pi_2$, $\Pi_2$ to $14/23 = \Pi_1$, and $\Pi_3 = 34/12$ to $34/21 = \Pi_3$, so $\varphi((1\,2))$ is a transposition of $\Pi$, of order $2$. The $3$-cycle $(1\,2\,3)$ sends $\Pi_3 \mapsto \Pi_1 \mapsto \Pi_2 \mapsto \Pi_3$ (computed in the pair [[grp.zoo.pair-diagonals-and-pairings]]), so $\varphi((1\,2\,3))$ has order $3$. The image of $\varphi$ is a subgroup of $\mathrm{Sym}(\Pi)$ containing elements of orders $2$ and $3$, so by [[grp.cosets.lagrange]] its order is divisible by $6$; as $|\mathrm{Sym}(\Pi)| = 3! = 6$, the image is all of $\mathrm{Sym}(\Pi)$.

*The kernel is $V$.* By [[grp.homs.first-isomorphism]], $S_4 / \ker \varphi \cong \mathrm{Sym}(\Pi)$, so $|\ker \varphi| = 24/6 = 4$. The kernel contains the four elements of $V$, so $\ker \varphi = V$. In particular $V$ is a normal subgroup of $S_4$, being a kernel, and $S_4 / V \cong \mathrm{Sym}(\Pi) \cong S_3$.

*Part 3.* If $\sigma(4) = 4$, then $\sigma$ sends $\Pi_k$, the splitting pairing $4$ with $k$, to the splitting pairing $\sigma(4) = 4$ with $\sigma(k)$, which is $\Pi_{\sigma(k)}$. Similarly $v_k = (k\,4)(i\,j)$ with $\lbrace i, j, k \rbrace = \lbrace 1, 2, 3 \rbrace$, and relabelling gives $\sigma v_k \sigma^{-1} = (\sigma(k)\,4)(\sigma(i)\,\sigma(j)) = v_{\sigma(k)}$. As $\sigma$ runs over $G_4$, $k \mapsto \sigma(k)$ runs over all six permutations of $\lbrace 1, 2, 3 \rbrace$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.zoo.pair-diagonals-and-pairings]] (the action of $(1\,2\,3)$), [[grp.permutations.conjugacy-is-cycle-type]] (the relabelling rule).
*Packaging.* Direct: a homomorphism, shown onto by two elements, and its kernel found by a count.

<!-- unit: kind=proof id=grp.zoo.s4-quotient-by-v4.proof-point-stabiliser-is-a-complement of=grp.zoo.s4-quotient-by-v4 check=attacked,script -->
**Proof B of part 2, and of $S_4 / V \cong S_3$ in part 1: a point stabiliser is a complement.**

*Idea.* The non-identity elements of $V$ move every point, so $V$ meets $G_4$ only in $e$; the product of their orders is $24$. Then $G_4$ maps isomorphically onto $S_4 / V$, with no action and no list of normal subgroups needed.

$V$ is a subgroup (data sheet, [[grp.zoo.s4]]) and a union of conjugacy classes, $\lbrace e \rbrace$ and the double transpositions ([[grp.zoo.s4-cycle-types]]), so it is normal. Each of $v_1, v_2, v_3$ is a product of two disjoint transpositions covering all four points, so it fixes no point; hence $G_x \cap V = \lbrace e \rbrace$ for every point $x$. By [[grp.cosets.product-formula]], $|G_x V| = |G_x| |V| / |G_x \cap V| = 6 \cdot 4 / 1 = 24$, so $G_x V = S_4$. With $V$ normal this is part 2: $S_4$ is the internal semidirect product of $V$ by $G_x$ ([[grp.products.internal-semidirect-product]]).

Let $\psi : G_x \to S_4 / V$, $\psi(\sigma) = \sigma V$; it is the inclusion followed by the quotient map, so a homomorphism. Its kernel is $G_x \cap V = 1$, so it is injective. Both groups have $6$ elements ($|S_4 / V| = 24/4$), so it is a bijection. Hence $S_4 / V \cong G_x \cong S_3$. $\blacksquare$

*Uses.* [[grp.zoo.s4]], [[grp.zoo.s4-cycle-types]], [[grp.cosets.product-formula]], [[grp.products.internal-semidirect-product]].
*Packaging.* Direct: an injective homomorphism and a count.

**Comparing the two proofs.** Proof A needs no list of normal subgroups: it shows the action onto, counts the kernel and so finds $V$ normal along the way. It gives a concrete meaning to the quotient: a coset of $V$ is the set of four permutations that move the three splittings in the same way. Proof B needs that $V$ is normal, which it gets from the conjugacy classes, and that $V$ is fixed-point-free, and gives a concrete complement. Each shows what the other hides: Proof A explains why $V$ is normal (it is the kernel of an action), Proof B why the extension splits. Proof A generalises to any group acting on a small set built from it (it is the method of [[grp.zoo.s4-cube]] and of the action of $A_5$ on inscribed cubes, [[grp.zoo.a5]]); Proof B generalises to any normal subgroup that has a subgroup of the complementary order meeting it only in $e$. Part 3 joins them: on the complement $G_4$, the action of Proof A is the identity map of $S_3$ in disguise.

<!-- unit: kind=proof id=grp.zoo.s4-cube.proof-act-on-the-four-diagonals of=grp.zoo.s4-cube check=attacked,script -->
**Proof of the theorem on the cube: act on the four diagonals.**

*Idea.* The action on the diagonals is a homomorphism $R \to S_4$. A rotation fixing every diagonal sends each corner to itself or to its opposite, and linearity forces the same choice at all four, hence $\pm I$, and $-I$ is not a rotation. An injective map between two sets of $24$ elements is onto.

*Order of $R$.* $R$ is the set of signed permutation matrices of determinant $1$, a group under multiplication (products and inverses of signed permutation matrices are signed permutation matrices, and the determinant is multiplicative). Counting the columns one at a time, as in the pair, gives $6 \cdot 4 \cdot 1 = 24$. The same number comes from [[grp.actions.orbit-stabiliser]]: $R$ moves the face centre $e_3$ to each of the six face centres $\pm e_i$, and the rotations fixing $e_3$ are the four turns about the vertical axis.

*A homomorphism.* Each $g \in R$ is linear and permutes the corners, so it sends the diagonal through $\pm u$ to the diagonal through $\pm g u$. Let $\theta(g) \in S_4$ be the permutation with $g(d_i) = d_{\theta(g)(i)}$. Since $(gh)(d_i) = g(h(d_i))$, $\theta(gh) = \theta(g)\theta(h)$.

*Injective.* Let $u_1 = (1,1,1)$, $u_2 = (-1,1,1)$, $u_3 = (1,-1,1)$, $u_4 = (1,1,-1)$, so $d_i$ is the diagonal through $\pm u_i$. Suppose $\theta(g) = e$. Then $g u_i = \varepsilon_i u_i$ with $\varepsilon_i \in \lbrace 1, -1 \rbrace$ for each $i$. Now $u_2 + u_3 + u_4 = u_1$, so applying $g$,

$$\varepsilon_2 u_2 + \varepsilon_3 u_3 + \varepsilon_4 u_4 = \varepsilon_1 u_1 = \varepsilon_1 u_2 + \varepsilon_1 u_3 + \varepsilon_1 u_4 .$$

The vectors $u_2, u_3, u_4$ are linearly independent (the matrix with these rows has determinant $4$), so $\varepsilon_2 = \varepsilon_3 = \varepsilon_4 = \varepsilon_1$. Then $g$ agrees with $\varepsilon_1 I$ on the basis $u_2, u_3, u_4$, so $g = \varepsilon_1 I$. But $\det(-I) = -1$, so $-I \notin R$, and $g = I$. So $\theta$ has trivial kernel and is injective.

*Surjective.* $|R| = 24 = |S_4|$ and $\theta$ is injective, so it is a bijection. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]] (for the second count of $|R|$ only); linear algebra in $\mathbb{R}^3$.
*Packaging.* Direct: a faithful action and a comparison of orders.

The pair [[grp.zoo.pair-diagonals-and-pairings]] shows more than the theorem: rotations of each geometric kind go to one cycle type, so the five kinds are the five conjugacy classes of $R$.

<!-- unit: kind=proof id=grp.zoo.s4-sylow-subgroups.proof-stabilisers-of-the-splittings of=grp.zoo.s4-sylow-subgroups check=attacked,script -->
**Proof of the theorem on subgroups of order $8$ and $3$: every subgroup of order $8$ contains $V$, so it comes from the quotient.**

*Idea.* $V$ is normal, so $PV$ is a subgroup for any $P$; its order is forced to be $8$, so $V \le P$. Subgroups containing $V$ match subgroups of $S_4 / V \cong S_3$, which has three subgroups of order $2$.

1. Let $P \le S_4$ with $|P| = 8$. As $V$ is normal, $PV$ is a subgroup of $S_4$, and by [[grp.cosets.product-formula]] $|PV| = 8 \cdot 4 / |P \cap V|$. Here $|P \cap V|$ divides $4$ and $|PV|$ divides $24$; the candidates $32$, $16$, $8$ leave only $|PV| = 8$, $|P \cap V| = 4$. So $V \le P$. By the correspondence theorem ([[grp.homs.correspondence]]), subgroups of $S_4$ of order $8$ containing $V$ correspond to subgroups of order $2$ of $S_4 / V$. By [[grp.zoo.s4-quotient-by-v4]] that quotient is $\mathrm{Sym}(\Pi) \cong S_3$ through $\varphi$, and it has exactly three subgroups of order $2$ ([[grp.zoo.s3]]), namely the stabilisers of $\Pi_1$, $\Pi_2$, $\Pi_3$ in $\mathrm{Sym}(\Pi)$. The preimage under $\varphi$ of the stabiliser of $\Pi_k$ is the stabiliser of $\Pi_k$ in $S_4$, which is $P_k$. So there are exactly three subgroups of order $8$, $P_1, P_2, P_3$, each containing $V$. Two different ones meet in a subgroup that contains $V$ and is proper in each, so of order $4$, so equal to $V$.

*$P_k$ is the centraliser of $v_k$.* By the relabelling rule, $\sigma v_k \sigma^{-1}$ is the double transposition that swaps within the blocks of $\sigma(\Pi_k)$; it equals $v_k$ exactly when $\sigma(\Pi_k) = \Pi_k$.

*$P_3$ explicitly, and $D_4$.* $P_3 = V \cup \tau V$ for any $\tau \in P_3 \setminus V$; take $\tau = (1\,2)$, which fixes $\Pi_3 = 34/12$. Then $(1\,2) v_3 = (3\,4)$, $(1\,2) v_1 = (1\,2)(1\,4)(2\,3) = (1\,4\,2\,3)$ and $(1\,2) v_2 = (1\,2)(2\,4)(1\,3) = (1\,3\,2\,4)$, which gives the list in the statement. Place $1, 3, 2, 4$ in order round a square. Its eight symmetries permute the corners, different symmetries giving different permutations; they are the permutations that keep the two pairs of opposite corners, $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, as pairs, because a symmetry of a square sends opposite corners to opposite corners and there are exactly eight permutations of four points preserving a splitting (Proof A of [[grp.zoo.s4-cycle-types]], part 4). Those are the elements of $P_3$, so $P_3$ is the symmetry group of this square, $D_4$ ([[grp.zoo.d4]]). Relabelling gives the same for $P_1$ and $P_2$, which are conjugate to $P_3$.

2. A subgroup of order $3$ is generated by any of its two elements of order $3$, which are $3$-cycles; the eight $3$-cycles fall into four pairs $\lbrace c, c^{-1} \rbrace$, so there are four such subgroups. A $3$-cycle fixing $x$ lies in $G_x$, and so does its subgroup. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]] (the orders of $P \cap V$ and $PV$), [[grp.cosets.product-formula]], [[grp.homs.correspondence]], [[grp.zoo.s4-quotient-by-v4]], [[grp.zoo.s3]], [[grp.zoo.d4]], [[grp.zoo.s4-cycle-types]], [[grp.permutations.conjugacy-is-cycle-type]] (the relabelling rule).
*Packaging.* Direct: a subgroup of order $8$ is pushed into the quotient and pulled back.

The count of subgroups of order $8$ also follows from Sylow's theorems: the number is odd and divides $3$, so it is $1$ or $3$, and it is not $1$ since $P_3$ is not normal (it is not on the list of [[grp.zoo.s4-normal-series]]). The proof above does not use Sylow's theorems and shows in addition that every subgroup of order $8$ contains $V$.

<!-- unit: kind=proof id=grp.zoo.s4-subgroups.proof-sort-by-order of=grp.zoo.s4-subgroups check=attacked,script -->
**Proof of the theorem on all subgroups: sort by order.**

*Idea.* Lagrange's theorem leaves eight possible orders. Orders $2$ and $3$ are counted through elements; order $4$ through what an involution commutes with; orders $6$, $8$ and $12$ come from the theorems already proved.

Let $L \le S_4$. By [[grp.cosets.lagrange]], $|L|$ divides $24$.

*Order $2$.* $L = \lbrace e, t \rbrace$ with $t$ an involution; by [[grp.zoo.s4-cycle-types]] there are $9$ involutions, giving $9$ subgroups: $6$ generated by transpositions, all conjugate, and $3$ by double transpositions, all conjugate (conjugation preserves the cycle type and each type is one class).

*Order $3$.* Four, by [[grp.zoo.s4-sylow-subgroups]], all conjugate since the $3$-cycles form one class.

*Order $4$.* A group of order $4$ either has an element of order $4$, and is cyclic, or has every element squaring to $e$ ([[grp.foundations.exponent-two-abelian]]), and then it is $\lbrace e, a, b, ab \rbrace$ with $a, b, ab$ involutions that commute. Cyclic: generated by one of the six $4$-cycles, and each such subgroup holds two of them, $c$ and $c^{-1}$ (the square of a $4$-cycle is a double transposition): $3$ subgroups, all conjugate. Not cyclic, containing a transposition $(a\,b)$: the other two non-identity elements commute with $(a\,b)$, so they lie in $C_{S_4}((a\,b)) = \lbrace e, (a\,b), (c\,d), (a\,b)(c\,d) \rbrace$, which has order $4$ ([[grp.zoo.s4-cycle-types]], part 4, relabelled); so $L$ is that centraliser. This gives one subgroup for each splitting $ab/cd$: $3$ subgroups, conjugate by relabelling. Not cyclic and with no transposition: its three involutions are the three double transpositions, and $L = V$. Total $3 + 3 + 1 = 7$.

*Order $6$.* Four, conjugate, by [[grp.zoo.s4-subgroups-of-order-6]].

*Order $8$.* Three, by [[grp.zoo.s4-sylow-subgroups]]; they are conjugate, since $\sigma P_k \sigma^{-1}$ is the stabiliser of $\sigma(\Pi_k)$ and $S_4$ moves any splitting to any other.

*Order $12$.* A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), and the only normal subgroup of order $12$ is $A_4$ ([[grp.zoo.s4-normal-series]]).

*Orders $1$ and $24$.* One each.

The total is $1 + 9 + 4 + 7 + 4 + 3 + 1 + 1 = 30$, and the classes are the eleven rows of the table. The normal ones are those with one conjugate, matching [[grp.zoo.s4-normal-series]]. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.s4-cycle-types]], [[grp.foundations.exponent-two-abelian]], [[grp.zoo.s4-subgroups-of-order-6]], [[grp.zoo.s4-sylow-subgroups]], [[grp.cosets.index-two-normal]], [[grp.zoo.s4-normal-series]].
*Packaging.* Direct: a case split on the order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-s4-series check=attacked,script -->
**Example (derived series and composition series).** The derived series of $S_4$ is $S_4 > A_4 > V > 1$: $S_4' = A_4$ ([[grp.zoo.s4-normal-series]]), $A_4' = V$ (shown next), and $V' = 1$ since $V$ is abelian.

*Why $A_4' = V$.* The quotient $A_4 / V$ has order $3$, so it is abelian, and $A_4' \le V$ because $A_4'$ is the smallest normal subgroup of $A_4$ with abelian quotient ([[grp.solvable.derived-subgroup]]). The commutator of $x = (1\,2\,3)$ and $y = (1\,2\,4)$ is $x y x^{-1} y^{-1}$; applying $y^{-1} = (1\,4\,2)$, then $x^{-1} = (1\,3\,2)$, then $y$, then $x$ sends $1 \mapsto 4 \mapsto 4 \mapsto 1 \mapsto 2$, $2 \mapsto 1 \mapsto 3 \mapsto 3 \mapsto 1$, $3 \mapsto 3 \mapsto 2 \mapsto 4 \mapsto 4$ and $4 \mapsto 2 \mapsto 1 \mapsto 2 \mapsto 3$, so it is $(1\,2)(3\,4) = v_3$, and $A_4' \ne 1$. Finally $A_4'$ is normal in $S_4$: for $\sigma \in S_4$, conjugation by $\sigma$ maps $A_4$ onto itself (as $A_4$ is normal in $S_4$), so it maps each commutator $[a, b] = a b a^{-1} b^{-1}$ of elements of $A_4$ to $[\sigma a \sigma^{-1}, \sigma b \sigma^{-1}]$, again a commutator of elements of $A_4$, and so maps the subgroup they generate to itself. The normal subgroups of $S_4$ inside $V$ are $1$ and $V$ ([[grp.zoo.s4-normal-series]]), so $A_4' = V$.

So $S_4$ is solvable, with abelian factors $C_2$, $C_3$, $V_4$. Refining at $V$ gives a composition series

$$1 < \langle v_1 \rangle < V < A_4 < S_4$$

with factors $C_2, C_2, C_3, C_2$, each step normal in the next. The group $\langle v_1 \rangle$ is normal in $V$ (which is abelian) but not in $S_4$, since its conjugates are $\langle v_1 \rangle$, $\langle v_2 \rangle$, $\langle v_3 \rangle$. So the series $1 < V < A_4 < S_4$ of normal subgroups of $S_4$ cannot be refined by normal subgroups of $S_4$: $V$ is a minimal normal subgroup that is not simple.

<!-- unit: kind=example id=grp.zoo.eg-s4-semidirect check=attacked,script -->
**Example ($S_4$ as $V$ extended by its automorphisms).** By part 3 of [[grp.zoo.s4-quotient-by-v4]], conjugation by $G_4$ permutes $v_1, v_2, v_3$ in all six ways. Every automorphism of $V_4$ fixes $e$ and permutes the three involutions, and every permutation of them is an automorphism ([[grp.zoo.v4]]), so $\mathrm{Aut}(V_4) \cong S_3$ and conjugation gives an isomorphism $G_4 \to \mathrm{Aut}(V)$. So $S_4 \cong V_4 \rtimes \mathrm{Aut}(V_4)$, the holomorph of $V_4$ ([[grp.products.holomorph]]). In matrix terms: $V_4 \cong \mathbb{F}_2^2$ and $\mathrm{Aut}(V_4) \cong GL_2(\mathbb{F}_2)$, so $S_4$ is the group of affine maps $w \mapsto Aw + b$ of the plane $\mathbb{F}_2^2$, acting on its four points.

<!-- unit: kind=false-statement id=grp.zoo.false-permutations-of-equal-order-are-conjugate check=attacked,script -->
**False: "two permutations in $S_n$ with the same order are conjugate."**

*Why it is tempting.* Conjugacy in $S_n$ is decided by a numerical invariant, the cycle type; conjugate elements always have the same order; and in $S_3$ the order does determine the class.

*Witness.* In $S_4$, $(1\,2)$ and $(1\,2)(3\,4)$ both have order $2$. They are not conjugate: conjugation preserves cycle type ([[grp.zoo.s4-cycle-types]]). Another way to see it: their centralisers have orders $4$ and $8$, and conjugate elements have conjugate, hence equally large, centralisers.

*Where the argument fails.* The order of a permutation is the least common multiple of the cycle lengths, which forgets the cycle type: $\mathrm{lcm}(2) = \mathrm{lcm}(2, 2)$. The class remembers the type.

<!-- unit: kind=false-statement id=grp.zoo.false-isomorphic-subgroups-are-conjugate check=attacked,script -->
**False: "two isomorphic subgroups of a group are conjugate."**

*Why it is tempting.* Conjugate subgroups are isomorphic, and in many small cases (subgroups of prime order in $S_3$, Sylow subgroups) the converse holds.

*Witness.* $V = \lbrace e, v_1, v_2, v_3 \rbrace$ and $K = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ are both isomorphic to $V_4$. $V$ is normal, so its only conjugate is $V$, and $K \ne V$. A smaller witness in the same group: $\langle (1\,2) \rangle$ and $\langle (1\,2)(3\,4) \rangle$, both $C_2$, not conjugate since their generators are not.

*Where the argument fails.* An isomorphism $V \to K$ exists, but it is not the restriction of any inner automorphism of $S_4$; and since every automorphism of $S_4$ is inner ([[grp.permutations.aut-of-sn]]), no automorphism of $S_4$ at all carries $V$ to $K$. Being normal is preserved by automorphisms; $V$ has it and $K$ does not.

<!-- unit: kind=false-statement id=grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two check=attacked,script -->
**False: "a non-trivial proper normal subgroup of $S_n$ is $A_n$."**

*Why it is tempting.* It is true for $n = 3$ ([[grp.zoo.s3]]) and for every $n \ge 5$ ([[grp.permutations.normal-subgroups-of-sn]]); the sign is the only obvious homomorphism out of $S_n$.

*Witness.* $V \trianglelefteq S_4$, of order $4$ and index $6$ ([[grp.zoo.s4-normal-series]]). The action on the three splittings, $S_4 \to \mathrm{Sym}(\Pi) \cong S_3$, is a homomorphism out of $S_4$ whose kernel, $V$, is none of $1$, $A_4$, $S_4$ ([[grp.zoo.s4-quotient-by-v4]]).

*Where the argument fails.* The proof for $n \ge 5$ has two steps. Let $N \ne 1$ be normal in $S_n$. First, $N \cap A_n \ne 1$: otherwise $N$ maps injectively to $S_n / A_n$ (the kernel of that map is $N \cap A_n$), so $|N| \le 2$; then the non-identity element of $N$ is alone in its conjugacy class, so it is central; but $Z(S_n) = 1$ for $n \ge 3$, since if $\sigma(i) = j \ne i$ and $k \notin \lbrace i, j \rbrace$, conjugating $\sigma$ by $(j\,k)$ gives a permutation sending $i$ to $k$ rather than $j$. Second, $N \cap A_n$ is a non-trivial normal subgroup of $A_n$, hence equal to $A_n$ because $A_n$ is simple; so $A_n \le N$, and $N$ is $A_n$ or $S_n$. For $n = 4$ the first step still works, and the second fails: $A_4$ is not simple, $V$ is normal in it, and $N = V$ meets $A_4$ in $V \ne A_4$.

<!-- unit: kind=false-statement id=grp.zoo.false-involutions-in-sn-are-transpositions check=attacked,script -->
**False: "every element of order $2$ in $S_n$ is a transposition."**

*Why it is tempting.* It is true in $S_2$ and $S_3$, and transpositions are the involutions that come to mind.

*Witness.* $(1\,2)(3\,4) \in S_4$ has order $2$. In $S_4$ there are $9$ involutions, of which $6$ are transpositions ([[grp.zoo.s4-cycle-types]]); the other three are even, so they cannot be transpositions.

*Where the argument fails.* Order $2$ says the least common multiple of the cycle lengths is $2$: every cycle has length $1$ or $2$, and there is at least one $2$-cycle. Nothing limits the number of $2$-cycles to one; that needs $n < 4$.

<!-- unit: kind=false-statement id=grp.zoo.false-subgroups-of-every-order-means-nilpotent check=attacked,script -->
**False: "a finite group with a subgroup of every order dividing its order is nilpotent."**

*Why it is tempting.* The familiar families with this property are abelian groups ([[grp.abelian.converse-of-lagrange]]) and $p$-groups ([[grp.pgroups.subgroups-of-every-order]]), and the smallest failure of the converse of Lagrange's theorem, $A_4$, is not nilpotent.

*Witness.* $S_4$ has subgroups of orders $1, 2, 3, 4, 6, 8, 12, 24$ ([[grp.zoo.s4-subgroups]]) and trivial centre ([[grp.zoo.s4-cycle-types]]). A non-trivial nilpotent group has non-trivial centre ([[grp.nilpotent.normal-meets-centre]], part 1), so $S_4$ is not nilpotent.

*Where the argument fails.* Having subgroups of all orders is a statement about sizes; nilpotence is about how subgroups sit (a finite nilpotent group is the product of its Sylow subgroups, each normal, [[grp.nilpotent.finite-characterisation]]). In $S_4$ the Sylow $2$-subgroups are not normal ([[grp.zoo.s4-sylow-subgroups]]). The property is not even inherited by subgroups: $A_4 \le S_4$ has no subgroup of order $6$, since every subgroup of order $6$ of $S_4$ is a point stabiliser $G_x$ ([[grp.zoo.s4-subgroups-of-order-6]]), which contains the three transpositions fixing $x$; transpositions are odd, so no $G_x$ lies in $A_4$.

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List all elements of order $3$ in $S_4$. How many are there?

<details>
<summary>Solution</summary>

**Answer.** Eight: $(1\,2\,3)$, $(1\,3\,2)$, $(1\,2\,4)$, $(1\,4\,2)$, $(1\,3\,4)$, $(1\,4\,3)$, $(2\,3\,4)$, $(2\,4\,3)$.

Write $\sigma \ne e$ as a product of disjoint cycles. Its order is the least common multiple of the cycle lengths ([[grp.permutations.order-from-cycle-type]]), and this equals $3$ exactly when every cycle has length $1$ or $3$ and at least one has length $3$. Two $3$-cycles would need six points, so $\sigma$ is a single $3$-cycle and fixes the fourth point. For each choice of the fixed point ($4$ ways) the other three points carry exactly two $3$-cycles, $(a\,b\,c)$ and $(a\,c\,b)$, inverse to each other. That gives the eight listed, grouped by fixed point $4, 3, 2, 1$.

**Techniques.** [[tech.count-by-successive-choices]]: the fixed point, then the cyclic order.

**Where else.** [[grp.zoo.s4-cycle-types]]; the count of $3$-cycles in $A_5$ ([[grp.zoo.a5]]); [[grp.permutations.conjugacy-is-cycle-type]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** List all elements $\sigma \in S_4$ with $\sigma^2 = e$ and $\sigma \ne e$.

<details>
<summary>Solution</summary>

**Answer.** Nine: the six transpositions $(1\,2)$, $(1\,3)$, $(1\,4)$, $(2\,3)$, $(2\,4)$, $(3\,4)$ and the three double transpositions $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$.

$\sigma^2 = e$ with $\sigma \ne e$ means $\sigma$ has order $2$, so every cycle of $\sigma$ has length $1$ or $2$ and at least one has length $2$. On four points that is one $2$-cycle (and two fixed points) or two disjoint $2$-cycles. A transposition is determined by its two points, $\binom{4}{2} = 6$ ways. Two disjoint transpositions are determined by the splitting of the four points into two pairs, and the partner of $1$ can be chosen in $3$ ways. Each listed element does square to $e$, because disjoint cycles commute and each $2$-cycle squares to $e$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** [[grp.zoo.false-involutions-in-sn-are-transpositions]]; the count of involutions in $D_4$ and $Q_8$ ([[grp.zoo.d4]], [[grp.zoo.q8]]); Exercise 13.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Show that every element of $S_4$ other than the identity is either a cycle or a product of two disjoint transpositions.

<details>
<summary>Solution</summary>

Let $\sigma \in S_4$, $\sigma \ne e$. Write $\sigma$ as a product of disjoint cycles of length at least $2$, leaving out fixed points ([[grp.permutations.cycle-decomposition]]); since $\sigma \ne e$ there is at least one cycle. The cycles are disjoint, so their lengths add up to at most $4$, and each length is at least $2$.

If there is one cycle, $\sigma$ is a cycle (of length $2$, $3$ or $4$). If there are two or more, two of them already use at least $2 + 2 = 4$ points, so there are exactly two, each of length exactly $2$, and they use all four points: $\sigma$ is a product of two disjoint transpositions. Three or more cycles would need at least $6$ points. $\blacksquare$

**Techniques.** None from the registry. The solution reads the claim off the disjoint cycle decomposition by bounding the total length.

**Where else.** The cycle types of [[grp.zoo.s4-cycle-types]]; the same bound in $S_5$ leaves the types $2$, $3$, $4$, $5$, $2+2$, $3+2$ ([[grp.zoo.s5]]); [[grp.zoo.a4]], whose non-identity elements are $3$-cycles and double transpositions.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.04 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 4.** The following proof that $S_4 / V \cong S_3$ has a step missing, marked $[\ \ast\ ]$. Supply it.

*(a)* $V$ is a normal subgroup of $S_4$ of order $4$, and $G_4$, the stabiliser of the point $4$, is a subgroup of order $6$ isomorphic to $S_3$.
*(b)* $[\ \ast\ ]$
*(c)* So $|G_4 V| = 6 \cdot 4 / |G_4 \cap V| = 24$, and $G_4 V = S_4$.
*(d)* The map $G_4 \to S_4 / V$, $\sigma \mapsto \sigma V$, is a homomorphism with kernel $G_4 \cap V = 1$.
*(e)* It is injective between groups of order $6$, hence an isomorphism, and $S_4 / V \cong G_4 \cong S_3$.

<details>
<summary>Solution</summary>

**Answer.** *(b)* $G_4 \cap V = \lbrace e \rbrace$, because each of $(1\,4)(2\,3)$, $(2\,4)(1\,3)$, $(3\,4)(1\,2)$ moves the point $4$ (indeed every point), so none of them lies in $G_4$.

Without *(b)* step *(c)* has no value for $|G_4 \cap V|$ and step *(d)* has no reason for the kernel to be trivial. (Step *(c)* is not needed for the conclusion in *(e)*, which uses only *(d)* and the two orders; it shows in addition that $G_4$ is a complement to $V$.)

**Techniques.** [[tech.recognise-a-product-from-inside]]: a normal subgroup, a subgroup meeting it only in $e$, and the product of the orders.

**Where else.** Proof B of [[grp.zoo.s4-quotient-by-v4]]; [[grp.products.internal-semidirect-product]]; the affine group of $\mathbb{F}_p$ as translations extended by a point stabiliser ([[grp.zoo.f20]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Give a proof or a witness for each.

*(a)* $S_4$ has an element of order $6$.
*(b)* Every subgroup of order $4$ of $S_4$ is normal.
*(c)* Every subgroup of order $12$ of $S_4$ is normal.
*(d)* $S_4$ is generated by its elements of order $3$.
*(e)* The product of two elements of order $4$ in $S_4$ never has order $4$.

<details>
<summary>Solution</summary>

**Answer.** *(a)* False. *(b)* False. *(c)* True. *(d)* False. *(e)* True.

*(a)* Element orders in $S_4$ are $1, 2, 3, 4$ ([[grp.zoo.s4-cycle-types]]): order $6$ would need cycle lengths with least common multiple $6$, such as $3 + 2$ or $6$, which need at least five points.

*(b)* $\langle (1\,2\,3\,4) \rangle = \lbrace e, (1\,2\,3\,4), (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$ is not normal: conjugating $(1\,2\,3\,4)$ by $(1\,2)$ gives $(2\,1\,3\,4) = (1\,3\,4\,2)$, which is not in the subgroup. $\langle (1\,2), (3\,4) \rangle$ is not normal either: conjugating $(1\,2)$ by $(2\,3)$ gives $(1\,3)$. Only $V$ is normal.

*(c)* A subgroup of order $12$ has index $2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). (There is exactly one, $A_4$.)

*(d)* The elements of order $3$ are $3$-cycles, which are even, so they lie in $A_4$ and generate at most $A_4$ (in fact exactly $A_4$).

*(e)* A $4$-cycle is odd: $(a\,b\,c\,d) = (a\,d)(a\,c)(a\,b)$, a product of three transpositions. So the product of two $4$-cycles is even and lies in $A_4$, whose elements are $e$, double transpositions and $3$-cycles, of orders $1, 2, 3$. So the product never has order $4$. For instance $(1\,2\,3\,4)(1\,2\,3\,4) = (1\,3)(2\,4)$, of order $2$, and $(1\,2\,3\,4)(1\,2\,4\,3)$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 1 \mapsto 2$, $2 \mapsto 4 \mapsto 1$ and fixes $4$, so it is $(1\,3\,2)$, of order $3$.

**Techniques.** [[tech.conjugate-by-relabelling]] in *(b)*. Parts *(a)*, *(c)*, *(d)*, *(e)* use no technique from the registry: they read element orders off cycle types and use the sign.

**Where else.** [[grp.zoo.s4-subgroups]]; [[grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two]]; the parity argument in [[grp.zoo.a4]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.06 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 6.** Without quoting the theorem on subgroups of order $6$ stated above, find all subgroups of order $6$ of $S_4$ and prove that your list is complete. (A good first question: can such a subgroup contain a product of two disjoint transpositions?) The argument is marked, not only the list.

<details>
<summary>Solution</summary>

**Answer.** Four: for each point $x$, the stabiliser $G_x$, which consists of $e$, the two $3$-cycles fixing $x$ and the three transpositions fixing $x$. For $x = 4$: $\lbrace e, (1\,2\,3), (1\,3\,2), (1\,2), (1\,3), (2\,3) \rbrace$.

Let $H \le S_4$ with $|H| = 6$.

*Step 1: the elements of $H$.* Element orders divide $6$ (Lagrange's theorem applied to cyclic subgroups), and $S_4$ has elements of orders $1, 2, 3, 4$ only, so elements of $H$ have order $1$, $2$ or $3$. By Cauchy's theorem $H$ has an element $c$ of order $3$, a $3$-cycle; let $x$ be its fixed point. $N = \langle c \rangle = \lbrace e, c, c^{-1} \rbrace$ has index $2$ in $H$, so it is normal in $H$, and $H/N$ has order $2$. An element $h$ of order $3$ maps to an element of $H/N$ whose order divides both $3$ and $2$, so $h \in N$. So $c$ and $c^{-1}$ are the only elements of order $3$ in $H$, and the other three non-identity elements are involutions.

*Step 2: no double transposition.* Suppose $s = (p\,q)(r\,w) \in H$, a double transposition. Then $s c s^{-1} \in N$ and has order $3$, so it is $c$ or $c^{-1}$, which both fix only $x$. But $s c s^{-1}$ fixes $s(x)$, and $s(x) \ne x$ since a double transposition moves every point. Contradiction.

*Step 3: which transpositions.* So the three involutions of $H$ are transpositions. Let $t = (y\,z) \in H$. If $t$ moved $x$, say $y = x$, then $t c t^{-1}$ would be a $3$-cycle fixing $t(x) = z \ne x$, and again not in $N$. So each transposition in $H$ fixes $x$. There are exactly three transpositions fixing $x$, so all three are in $H$, and

$$H = \lbrace e, c, c^{-1} \rbrace \cup \lbrace \text{the three transpositions fixing } x \rbrace = G_x .$$

*Step 4: these are subgroups.* $G_x$ is a stabiliser, hence a subgroup, of order $3! = 6$. The four points give four different subgroups. So there are exactly four.

**Techniques.** [[tech.conjugate-by-relabelling]] in Steps 2 and 3: the conjugate of a $3$-cycle fixes the image of its fixed point.

**Where else.** Proof A of [[grp.zoo.s4-subgroups-of-order-6]], which is the same argument with the elements hidden; [[grp.permutations.a4-no-subgroup-of-order-6]], where Step 3 finds no transposition at all; [[grp.zoo.a5]], where the subgroups of $A_5$ of order $6$ are found the same way.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Find subgroups $K \le H \le S_4$ such that $K$ is normal in $H$ and $H$ is normal in $S_4$, but $K$ is not normal in $S_4$.

<details>
<summary>Solution</summary>

**Answer.** $H = V$ and $K = \langle v_k \rangle = \lbrace e, v_k \rbrace$ for $k = 1$, $2$ or $3$. These three pairs are the only answers, and each is accepted.

*Why $(V, \langle v_3 \rangle)$ works.* $V$ is normal in $S_4$ ([[grp.zoo.s4-normal-series]]). $V$ is abelian, since its three involutions multiply as $v_1 v_2 = v_3 = v_2 v_1$ and so on, so every subgroup of $V$ is normal in $V$; in particular $K \trianglelefteq V$. But $(1\,3) v_3 (1\,3)^{-1} = (3\,2)(1\,4) = v_1 \notin K$, by relabelling the entries of $v_3 = (1\,2)(3\,4)$ with $1 \leftrightarrow 3$. So $K$ is not normal in $S_4$. Relabelling gives the same for $\langle v_1 \rangle$ and $\langle v_2 \rangle$, which are the conjugates of $\langle v_3 \rangle$.

*Why there are no others.* $H$ is normal in $S_4$, so it is $1$, $V$, $A_4$ or $S_4$ ([[grp.zoo.s4-normal-series]]). If $H = 1$, then $K = 1$, which is normal. If $H = S_4$, then $K$ normal in $H$ means normal in $S_4$. Suppose $H = A_4$. By the table of [[grp.zoo.s4-subgroups]], the subgroups of $S_4$ inside $A_4$ (those containing no transposition and no $4$-cycle) are $1$, the three $\langle v_k \rangle$, the four subgroups of order $3$, $V$ and $A_4$. A subgroup $\langle v_k \rangle$ is not normal in $A_4$: conjugating $v_3$ by $(1\,2\,3)$ gives $(2\,3)(1\,4) = v_1$, and relabelling does the same for $v_1$ and $v_2$. A subgroup $\langle c \rangle$ of order $3$ is not normal in $A_4$: if $c$ fixes $x$, then for a double transposition $v$, $v c v^{-1}$ is a $3$-cycle fixing $v(x) \ne x$, so it is not in $\langle c \rangle$. So the normal subgroups of $A_4$ are $1$, $V$ and $A_4$, all normal in $S_4$, and $H = A_4$ gives nothing. So $H = V$, and $K$ is a subgroup of $V$ that is not normal in $S_4$: not $1$ or $V$, so of order $2$, one of the three $\langle v_k \rangle$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The smallest example, inside $D_4$ ([[grp.zoo.d4]]); [[grp.cosets.normal-subgroup]]; the normal subgroups of $A_4$ ([[grp.zoo.a4-normal-subgroups]]); [[grp.homs.characteristic-subgroup]], which says what extra hypothesis on $K$ would make it normal in $S_4$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** With the cube and the labelling of the diagonals of [[grp.zoo.pair-diagonals-and-pairings]], find a rotation of the cube that swaps $d_1$ and $d_2$ and fixes $d_3$ and $d_4$. Describe its axis and give its matrix. Then find all rotations that act on the diagonals as $(1\,2)(3\,4)$.

<details>
<summary>Solution</summary>

**Answer.** The half turn about the line through $(0, 1, 1)$ and $(0, -1, -1)$, the midpoints of the edge from $(-1,1,1)$ to $(1,1,1)$ and of the opposite edge; its matrix sends $(x, y, z) \mapsto (-x, z, y)$. The only rotation acting as $(1\,2)(3\,4)$ is the half turn about the $x$-axis, $(x, y, z) \mapsto (x, -y, -z)$.

*First part.* The edge joining $u_1 = (1,1,1)$ and $u_2 = (-1,1,1)$ has midpoint $(0,1,1)$. The half turn $g$ about the line through that point and the origin reverses the edge, so it swaps $u_1$ and $u_2$: $g(x,y,z) = (-x, z, y)$ sends $(1,1,1) \mapsto (-1,1,1)$ and $(-1,1,1) \mapsto (1,1,1)$. It sends $u_3 = (1,-1,1) \mapsto (-1,1,-1) = -u_3$ and $u_4 = (1,1,-1) \mapsto (-1,-1,1) = -u_4$, so it fixes $d_3$ and $d_4$. Its matrix has rows $(-1,0,0)$, $(0,0,1)$, $(0,1,0)$ and determinant $1$.

*Second part.* By [[grp.zoo.s4-cube]] exactly one rotation acts as each permutation, so there is exactly one. The half turn $h(x,y,z) = (x, -y, -z)$ sends $u_1 \mapsto (1,-1,-1) = -u_2$, $u_2 \mapsto (-1,-1,-1) = -u_1$, $u_3 \mapsto (1,1,-1) = u_4$ and $u_4 \mapsto (1,-1,1) = u_3$. So it acts as $(1\,2)(3\,4)$, and it is the one.

**Techniques.** None from the registry. The solution computes in the model and uses the injectivity of the action proved in the theorem.

**Where else.** The pair [[grp.zoo.pair-diagonals-and-pairings]]; [[grp.linear.finite-subgroups-of-so3]]; the tetrahedron model of [[grp.zoo.a4]], in which the three half turns about face axes form $V$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** Find the normaliser in $S_4$ of $\langle (1\,2\,3) \rangle$ and of $\langle (1\,2\,3\,4) \rangle$. How many conjugates does each subgroup have?

<details>
<summary>Solution</summary>

**Answer.** $N_{S_4}(\langle (1\,2\,3) \rangle) = G_4$, of order $6$, so $\langle (1\,2\,3) \rangle$ has $4$ conjugates. $N_{S_4}(\langle (1\,2\,3\,4) \rangle) = P_2 = \lbrace e, v_1, v_2, v_3, (1\,3), (2\,4), (1\,2\,3\,4), (1\,4\,3\,2) \rbrace$, of order $8$, so $\langle (1\,2\,3\,4) \rangle$ has $3$ conjugates.

*First subgroup.* $\sigma$ normalises $\langle (1\,2\,3) \rangle$ exactly when $\sigma (1\,2\,3) \sigma^{-1} = (\sigma(1)\,\sigma(2)\,\sigma(3))$ is $(1\,2\,3)$ or $(1\,3\,2)$, since a conjugate of a generator generates the conjugate subgroup. Those two $3$-cycles are the ones fixing $4$, and $(\sigma(1)\,\sigma(2)\,\sigma(3))$ fixes $\sigma(4)$. So the condition is $\sigma(4) = 4$, and the normaliser is $G_4$. The conjugates of a subgroup are in bijection with the cosets of its normaliser (the stabiliser for the conjugation action on subgroups), so there are $24/6 = 4$; they are the four subgroups of order $3$.

*Second subgroup.* $\sigma$ normalises $\langle (1\,2\,3\,4) \rangle$ exactly when $(\sigma(1)\,\sigma(2)\,\sigma(3)\,\sigma(4))$ is $(1\,2\,3\,4)$ or its inverse $(1\,4\,3\,2)$. The first happens for the $4$ permutations with $(\sigma(1), \dots, \sigma(4))$ a rotation of $(1,2,3,4)$, the second for the $4$ with it a rotation of $(1,4,3,2)$. These $8$ permutations are the symmetries of the square with corners $1, 2, 3, 4$ in order, whose diagonals are $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$, that is, the stabiliser $P_2$ of the splitting $\Pi_2 = 24/13$. There are $24/8 = 3$ conjugates, the three cyclic subgroups of order $4$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]; [[tech.conjugate-by-relabelling]].

**Where else.** [[grp.cosets.normaliser]]; the count of Sylow subgroups as the index of a normaliser ([[grp.sylow.counting]]); [[grp.zoo.a4]], where the normaliser of a subgroup of order $3$ is the subgroup itself.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.10 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 10.** The lines below, put in a right order, prove that the derived subgroup $S_4'$ is $A_4$. Two of the lines do not belong to the proof. Give an order and name the two. (More than one order is right; give any one.)

*(A)* $S_4 / A_4$ has order $2$, so it is abelian, and therefore $S_4' \le A_4$.
*(B)* $S_4'$ is normal in $S_4$, so it is one of $1$, $V$, $A_4$, $S_4$.
*(C)* The commutator $(1\,2)(1\,3)(1\,2)^{-1}(1\,3)^{-1}$ equals $\big((1\,2)(1\,3)\big)^2 = (1\,3\,2)^2 = (1\,2\,3)$.
*(D)* Since $S_4'$ contains every commutator, it contains a $3$-cycle, and it is neither $1$ nor $V$, whose non-identity elements are double transpositions.
*(E)* Hence $S_4' = A_4$.
*(F)* Every transposition is a commutator, since all transpositions are conjugate.
*(G)* Every element of $A_4$ is a commutator, since $A_4$ is generated by $3$-cycles.

<details>
<summary>Solution</summary>

**Answer.** Lines F and G do not belong. An order of A, B, C, D, E is right exactly when C comes before D and E comes last; A and B may stand anywhere before E. There are $12$ such orders, for instance B, A, C, D, E and A, C, D, B, E. The marking rule is: F and G named, E last, C before D.

Each line uses only what the lines before it established. C computes a commutator from nothing; D draws its conclusion from C (it needs the $3$-cycle); A and B each stand alone; E needs A and B (which between them leave $S_4' \in \lbrace 1, V, A_4 \rbrace$) and D (which excludes $1$ and $V$). No other line needs a line before it, so these are the only constraints. F is false: a commutator $x y x^{-1} y^{-1}$ has sign $\mathrm{sgn}(x)\mathrm{sgn}(y)\mathrm{sgn}(x)^{-1}\mathrm{sgn}(y)^{-1} = +1$, so it is even, and transpositions are odd. G does not follow from what it cites: a set of generators of $A_4$ that are commutators shows only that $A_4 \le S_4'$, not that each element of $A_4$ is a single commutator. (Each element of $A_4$ is in fact a commutator in $S_4$, but that needs a separate check.)

**Techniques.** [[tech.build-normal-subgroups-from-classes]]: line B rests on the list of normal subgroups, which was found by that move.

**Where else.** [[grp.zoo.s4-normal-series]]; [[grp.zoo.s3]], where $S_3' = A_3$ is found the same way; [[grp.solvable.derived-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** The following argument claims that $S_4$ has a normal subgroup of order $8$. Find the step that fails and say why. Is the conclusion true?

*(1)* $|S_4| = 24 = 2^3 \cdot 3$.
*(2)* So $S_4$ has a subgroup of order $8$, and the number $n_2$ of such subgroups satisfies $n_2 \equiv 1 \pmod 2$ and $n_2$ divides $3$.
*(3)* The number $1$ satisfies both conditions.
*(4)* Hence $n_2 = 1$.
*(5)* A subgroup of order $8$ that is the only one of its order is normal.
*(6)* So $S_4$ has a normal subgroup of order $8$.

<details>
<summary>Solution</summary>

**Answer.** Step *(4)* fails. The conditions of *(2)* are necessary, not sufficient: they allow $n_2 = 1$ and $n_2 = 3$, and *(3)* checks only one of the candidates. In fact $n_2 = 3$ ([[grp.zoo.s4-sylow-subgroups]]), and the conclusion is false: the normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.zoo.s4-normal-series]]). Concretely, $P_3$ is not normal: conjugating its element $(1\,2)$ by $(2\,3)$ gives $(1\,3)$, which is not in $P_3$.

Steps *(1)*, *(2)*, *(3)*, *(5)* are correct: *(2)* is Sylow's theorems, and *(5)* holds because a conjugate of a subgroup of order $8$ is a subgroup of order $8$.

**Techniques.** [[tech.narrow-the-sylow-count]], whose output is a list of candidates and not a single value.

**Where else.** [[grp.sylow.counting]]; [[grp.sylow.normal-iff-unique]]; the count $n_3 = 4$ for $S_4$ and $A_4$ ([[grp.zoo.a4]]), where the conditions allow $1$ and $4$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** How many homomorphisms are there from $S_4$ to $S_3$? How many of them are surjective?

<details>
<summary>Solution</summary>

**Answer.** $10$ homomorphisms, of which $6$ are surjective.

The kernel of a homomorphism $f : S_4 \to S_3$ is a normal subgroup of $S_4$, so by [[grp.zoo.s4-normal-series]] it is $1$, $V$, $A_4$ or $S_4$, and $S_4 / \ker f$ is isomorphic to the image, a subgroup of $S_3$.

*Kernel $1$.* Impossible: the image would have $24 > 6$ elements.

*Kernel $V$.* Then $f$ is onto (the image has $24/4 = 6$ elements). Such $f$ are the maps $\alpha \circ \varphi$, with $\varphi : S_4 \to S_3$ any one surjection with kernel $V$ (the action on splittings, [[grp.zoo.s4-quotient-by-v4]], with the splittings numbered) and $\alpha$ an automorphism of $S_3$: indeed $f$ and $\varphi$ both factor through $S_4 / V$ as isomorphisms onto $S_3$, and $\alpha$ is the composite of one with the inverse of the other. Different $\alpha$ give different $f$ because $\varphi$ is onto. $S_3$ has $6$ automorphisms ([[grp.zoo.s3]]), so there are $6$.

*Kernel $A_4$.* The image has order $2$, so it is one of the three subgroups of order $2$ of $S_3$, and $f$ is the sign followed by the isomorphism $\lbrace \pm 1 \rbrace \to \lbrace e, t \rbrace$ for a transposition $t$. That gives $3$.

*Kernel $S_4$.* The trivial homomorphism: $1$.

Total $6 + 3 + 1 = 10$, of which the $6$ with kernel $V$ are surjective.

**Techniques.** [[tech.list-the-possible-kernels]]; [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** [[grp.homs.simple-group]]; homomorphisms out of $A_5$ ([[grp.zoo.a5]]), where the list is only $1$ and $A_5$; Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $SL_2(\mathbb{F}_3)$ be the group of $2 \times 2$ matrices of determinant $1$ over the field with three elements; it has order $24$. Show that it is not isomorphic to $S_4$.

<details>
<summary>Solution</summary>

Count the elements of order $2$. In $S_4$ there are $9$ (Exercise 2). In $SL_2(\mathbb{F}_3)$, let $A^2 = I$. By the Cayley–Hamilton theorem, $A^2 - \mathrm{tr}(A) A + \det(A) I = 0$, and $\det A = 1$, so $I - \mathrm{tr}(A) A + I = 0$, that is, $\mathrm{tr}(A) A = 2I$. As $2I \ne 0$ in $\mathbb{F}_3$, $\mathrm{tr}(A) \ne 0$, and $A = (2 / \mathrm{tr}(A)) I$ is a scalar matrix $\lambda I$. Its determinant is $\lambda^2 = 1$, so $\lambda = \pm 1$. So the only element of order $2$ is $-I$.

An isomorphism maps elements of order $2$ bijectively to elements of order $2$, and $9 \ne 1$. So $SL_2(\mathbb{F}_3) \not\cong S_4$. $\blacksquare$

The two groups have the same order and the same number of elements of order $3$, eight. Another invariant also tells them apart: $SL_2(\mathbb{F}_3)$ has centre $\lbrace \pm I \rbrace$, while $Z(S_4)$ is trivial.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the number of involutions; [[tech.count-elements-by-order]].

**Where else.** [[grp.zoo.sl2-f3]]; [[grp.zoo.q8]] against [[grp.zoo.d4]], told apart the same way; [[grp.zoo.dic3]] against $S_3 \times C_2$ ([[grp.zoo.s3]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Show, without using the list of normal subgroups of $S_4$, that $A_4$ is the only subgroup of index $2$ in $S_4$.

<details>
<summary>Solution</summary>

Let $H \le S_4$ with $[S_4 : H] = 2$. Then $H$ is normal ([[grp.cosets.index-two-normal]]) and $S_4 / H$ has order $2$, so for every $g \in S_4$, $(gH)^2 = H$, that is, $g^2 \in H$. Every $3$-cycle is a square: $c = c^4 = (c^2)^2$ since $c^3 = e$. So $H$ contains all eight $3$-cycles. The $3$-cycles generate $A_4$ ([[grp.permutations.an-generated-by-3-cycles]]), so $A_4 \le H$. Both have order $12$, so $H = A_4$. And $A_4$ does have index $2$, as the kernel of the sign. $\blacksquare$

**Techniques.** [[tech.compare-sizes-to-force-equality]]: an inclusion between subgroups of order $12$.

**Where else.** [[grp.zoo.a4]], where the same squares argument shows $A_4$ has no subgroup of index $2$; [[grp.permutations.normal-subgroups-of-sn]]; [[grp.zoo.sl2-f3]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.symmetric-group-s4.15 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 15.** $S_4$ acts on a set of $3$ objects with a kernel of order $4$. Explore which symmetric groups $S_n$ can act on fewer than $n$ objects in an interesting way.

*(a)* Show that for $n \ge 5$, any action of $S_n$ on a set with fewer than $n$ elements has a kernel containing $A_n$, so its image has at most two elements.
*(b)* Which step of your argument fails for $n = 4$, and for which other $n$ does it fail?
*(c)* $S_6$ acts on the $15$ ways of splitting $\lbrace 1, \dots, 6 \rbrace$ into three pairs, and on the $10$ ways of splitting it into two triples. Find the kernels.

<details>
<summary>Solution</summary>

*(a)* An action of $S_n$ on a set $X$ with $m < n$ elements is a homomorphism $S_n \to \mathrm{Sym}(X) \cong S_m$. Its kernel $K$ is normal in $S_n$, so for $n \ge 5$ it is $1$, $A_n$ or $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]). If $K = 1$, $S_n$ would embed in $S_m$, but $n! > m!$. So $K \supseteq A_n$, and the image, isomorphic to $S_n / K$, has order $1$ or $2$. Both occur: the trivial action, and the action on the two cosets of $A_n$, in which even permutations fix both cosets and odd ones swap them.

*(b)* The step that fails for $n = 4$ is the list of normal subgroups: $S_4$ has the extra normal subgroup $V$, and $S_4 / V \cong S_3$ acts faithfully on three objects ([[grp.zoo.s4-quotient-by-v4]]). For $n = 3$ the normal subgroups are $1$, $A_3$, $S_3$ ([[grp.zoo.s3]]), and the argument of (a) goes through unchanged; for $n \le 2$ a set with fewer than $n$ elements has at most one element, so every action on it is trivial. So $n = 4$ is the only exception. One way to say it: $S_4$ is the only symmetric group with a surjection onto a smaller non-abelian symmetric group.

*(c)* Both kernels are trivial. Each kernel is normal in $S_6$, so it is $1$, $A_6$ or $S_6$. The $3$-cycle $(1\,2\,3) \in A_6$ moves the splitting $12/34/56$ to $23/14/56$, and moves the splitting $124/356$ to $234/156$, so the kernel is not $A_6$ or $S_6$. So $S_6$ acts faithfully on $15$ and on $10$ objects.

*What else a reader might find.* The splittings of $\lbrace 1, \dots, 2k \rbrace$ into pairs number $(2k-1)(2k-3)\cdots 3 \cdot 1$; for $2k = 4$ that is $3 < 4$, and this is the coincidence behind $V$. Splittings of four points into two pairs are the same as the three pairs of opposite edges of a tetrahedron, or the three coordinate axes of the cube in [[grp.zoo.pair-diagonals-and-pairings]]: under the isomorphism of [[grp.zoo.s4-cube]], $V$ is the group of half turns about those axes. For $S_6$, a further surprise is an action on $6$ objects that is not the natural one; it comes from the outer automorphism ([[grp.permutations.aut-of-sn]]).

**Techniques.** [[tech.list-the-possible-kernels]]; [[tech.build-a-set-to-act-on]] in (c).

**Where else.** [[grp.zoo.s4-quotient-by-v4]]; [[grp.actions.n-factorial]]; [[grp.zoo.a5]], whose action on five inscribed cubes is faithful for the same reason.

</details>

## Techniques in this lesson

**[[tech.count-by-successive-choices]]: build the object a piece at a time and multiply the options.** Used in Proof A of [[grp.zoo.s4-cycle-types]] (each cycle type, and each centraliser), in the pair (the $24$ rotations, column by column), and in Exercises 1 and 2. Where else: [[grp.linear.order-of-gl]]; [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.conjugate-by-relabelling]]: conjugate a permutation by applying the conjugator to its entries.** Used in Proof A of [[grp.zoo.s4-cycle-types]] (the centralisers of part 4) and in Proof B (that conjugation preserves cycle type), Proof A of [[grp.zoo.s4-subgroups-of-order-6]], part 3 of [[grp.zoo.s4-quotient-by-v4]], and Exercises 5, 6, 7 and 9. Where else: [[grp.permutations.class-splitting-in-an]]; [[grp.zoo.s3]].

**[[tech.act-by-conjugation-on-elements]]: classes are orbits and centralisers are stabilisers.** Used in Proof B of [[grp.zoo.s4-cycle-types]]. Where else: [[grp.actions.class-equation]]; [[grp.zoo.a5]].

**[[tech.count-elements-by-order]]: count cyclic subgroups through elements of each order.** Used in the proof of [[grp.zoo.s4-subgroups]] (orders $2$, $3$ and cyclic $4$), part 2 of [[grp.zoo.s4-sylow-subgroups]], and Exercise 13. Where else: [[grp.zoo.cn]]; [[grp.zoo.q8]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes with total size dividing the order.** Used in the proof of [[grp.zoo.s4-normal-series]], Proof B of [[grp.zoo.s4-quotient-by-v4]] (that $V$ is normal), and Exercise 10. Where else: [[grp.zoo.a4]]; [[grp.zoo.a5]]; [[grp.permutations.a5-simple]].

**[[tech.build-a-set-to-act-on]]: choose a set whose behaviour under the group answers the question.** Used in Proof A of [[grp.zoo.s4-quotient-by-v4]] (the three splittings), in the pair, and in Exercise 15. Where else: [[grp.permutations.sign]]; [[grp.linear.exceptional-isomorphisms]].

**[[tech.list-the-possible-kernels]]: the kernel of a homomorphism out of $G$ is on the list of normal subgroups of $G$.** Used in Exercises 12 and 15. Where else: [[grp.homs.simple-group]]; [[grp.permutations.aut-of-sn]].

**[[tech.identify-a-quotient-by-a-surjection]]: find a quotient as the image of a surjection with the right kernel.** Used in Proof A of [[grp.zoo.s4-quotient-by-v4]] and Exercise 12. Where else: [[grp.homs.first-isomorphism]]; [[grp.permutations.alternating-group]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it only in $e$ with the right product of orders.** Used in Proof B of [[grp.zoo.s4-quotient-by-v4]], the example [[grp.zoo.eg-s4-semidirect]], and Exercise 4. Where else: [[grp.products.internal-semidirect-product]]; [[grp.zoo.f20]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion or injectivity and let the count finish.** Used in both proofs of [[grp.zoo.s4-subgroups-of-order-6]] ($H \le G_x$), both proofs of [[grp.zoo.s4-quotient-by-v4]] ($V \le \ker \varphi$ in Proof A, an injection in Proof B), the proof of [[grp.zoo.s4-cube]], and Exercise 14. Where else: [[grp.zoo.s3]]; [[grp.cosets.product-formula]].

**[[tech.orbit-sizes-divide-the-order]]: orbit sizes divide the group order, which limits the sizes an orbit can have.** Used in Proof B of [[grp.zoo.s4-subgroups-of-order-6]], where it stops the orbit of a $3$-cycle from growing to all four points. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.identify-by-a-faithful-action-and-order]]: a faithful action on four objects and a group of order $24$.** Used in the proof of [[grp.zoo.s4-cube]] and in the pair. Where else: [[grp.zoo.a4]] (the tetrahedron); [[grp.zoo.a5]] (the icosahedron); [[grp.zoo.gl2-f3]].

**[[tech.lift-from-a-quotient]]: solve in $G / N$ and take preimages.** Used in the proof of [[grp.zoo.s4-sylow-subgroups]] (subgroups of order $8$ from subgroups of order $2$ of $S_3$). Where else: [[grp.homs.correspondence]]; [[grp.sylow.frattini-argument]].

**[[tech.act-by-conjugation-on-subgroups]].** Used in Exercise 9. Where else: [[grp.sylow.conjugacy]]; [[grp.cosets.normaliser]].

**[[tech.narrow-the-sylow-count]].** Used in Exercise 11 and in the remark after the proof of [[grp.zoo.s4-sylow-subgroups]]. Where else: [[grp.sylow.order-pq]]; [[grp.sylow.no-simple-below-60]].

**[[tech.distinguish-by-an-invariant]].** Used in Exercise 13 and in the false statement [[grp.zoo.false-permutations-of-equal-order-are-conjugate]] (centraliser orders). Where else: [[grp.zoo.q8]]; [[grp.zoo.counterexamples]].

Exercises 3, 8 and parts of 5 use none of the registered techniques; each says so in its solution, with what it uses instead.

## Connections

- **What this lesson uses.** Cycle decomposition, orders from cycle types and conjugacy by cycle type ([[grp.permutations.cycle-decomposition]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.conjugacy-is-cycle-type]]); the sign ([[grp.permutations.sign]]); Lagrange, orbit–stabiliser and Cauchy ([[grp.cosets.lagrange]], [[grp.actions.orbit-stabiliser]], [[grp.actions.cauchy]]); the first isomorphism and correspondence theorems ([[grp.homs.first-isomorphism]], [[grp.homs.correspondence]]); internal semidirect products ([[grp.products.internal-semidirect-product]]); the data of $S_3$, $V_4$ and $D_4$ ([[grp.zoo.s3]], [[grp.zoo.v4]], [[grp.zoo.d4]]).
- **What it specialises.** The subgroups of order $8$ are the Sylow $2$-subgroups of $S_4$, the case $n = 4$ of [[grp.sylow.sylow-of-sn]]. The rotation group of the cube is the octahedral group of [[grp.linear.finite-subgroups-of-so3]]. The quoted fact $\mathrm{Aut}(S_4) \cong S_4$ is a case of [[grp.permutations.aut-of-sn]].
- **What it contrasts with.** For $n \ge 5$ the normal subgroups of $S_n$ are $1$, $A_n$, $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]); $S_4$ has $V$ as well, and so a surjection onto $S_3$, the only one of its kind among symmetric groups (Exercise 15). $S_4$ has subgroups of order $6$, while its subgroup $A_4$ has none ([[grp.permutations.a4-no-subgroup-of-order-6]]); either proof on subgroups of order $6$ explains both. $SL_2(\mathbb{F}_3)$ has the same order and the same number of elements of order $3$ but a single involution (Exercise 13, [[grp.zoo.sl2-f3]]).
- **What it illuminates.** $S_4$ is $V_4$ extended by all of its automorphisms, the holomorph of $V_4$, and the affine group of the plane over $\mathbb{F}_2$ ([[grp.zoo.eg-s4-semidirect]], [[grp.products.holomorph]]). It is the standard witness for several false statements: same order without being conjugate, isomorphic without being conjugate, an involution that is not a transposition, a subgroup of every order without nilpotence.
- **What uses it, and what it meets.** The lesson on $A_4$, earlier in the route, finds that the automorphism group of $A_4$ is $S_4$, acting by conjugation ([[grp.zoo.a4]]); it uses $S_4$ only as the group of permutations of four points, not the results of this lesson, and this lesson in turn proves what it needs about $A_4$ in place. The subgroups $\langle v_3 \rangle \trianglelefteq V \trianglelefteq S_4$ show that normality is not transitive (Exercise 7), and $S_4$ reappears in the mixed sheet of the cluster ([[grp.zoo.counterexamples]]).

## Check record

### Round 1 (5 December 2026)

**Attack.** One attacker, given only this file, read every unit, so every unit is marked `attacked`. Composing right to left, the attacker recomputed by brute force: the products of the data sheet and generation by $(1\,2)$ and $(1\,2\,3\,4)$; all $30$ subgroups, the counts $1, 9, 4, 7, 4, 3, 1, 1$ by order and the $11$ conjugacy classes; the four centralisers; $P_3$ as the centraliser of $v_3$; the normalisers of Exercise 9; the commutator $[(1\,2), (1\,3)] = (1\,2\,3)$, the set of commutators of $S_4$ (equal to $A_4$) and $A_4' = V$; Exercise 5(e); the action on the splittings; the homomorphisms $S_4 \to S_3$ ($10$, of which $6$ are onto); the cube ($24$ rotations, $24$ different permutations of the diagonals, the five kinds and the four sample rotations); Exercise 8; and the element orders of $SL_2(\mathbb{F}_3)$. By hand the attacker checked the table of Case 2 and the example with $(1\,2\,3)$, the subset sums in the proof on normal subgroups, the injectivity argument for the cube, the bound on $|PV|$, part 3 of the theorem on the quotient, every proof for circularity, every exercise solution (including Steps 1–4 of Exercise 6, and Exercises 14 and 15) and the witnesses of the false statements. No false mathematical statement was found. Seventeen objections were raised: 2 errors, 4 gaps, 4 unclear, 7 nits. All are fixed or answered; none is disputed.

1. **x.grp.zoo.symmetric-group-s4.10**, `error`. The rule-marked key accepted only "B, A, C, D, E, with A and B swappable", but line C stands alone and the only constraints are C before D and A, B, D before E, so $12$ orders are right. *Fixed:* the statement now says more than one order is right; the key is the rule "F and G named, E last, C before D", with the reason each line needs only the lines named, and two sample orders. The script enumerates all $120$ orders of the five lines under these dependencies and asserts that exactly $12$ pass, that they are exactly the orders with E last and C before D, and that B, A, C, D, E and the proof's own order A, C, D, B, E are among them.
2. **grp.zoo.s4-cycle-types** and **grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles**, `gap`. The column of signs was proved nowhere, and the data sheet's description of $A_4$ rests on it. *Fixed:* Proof A has a new step, *Signs*: an $r$-cycle is a product of $r - 1$ transpositions ([[grp.permutations.cycle-as-transpositions]]) and the sign is a homomorphism sending each transposition to $-1$ ([[grp.permutations.sign]]), which gives each entry of the column. Both ids are in the proof's *Uses* and in `assumes`; the data sheet now points to this column instead of to the lesson on $A_4$. The script asserts the factorisation into transpositions for every $3$-cycle and $4$-cycle, and the signs a second time by counting inversions.
3. **grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six** (with the comparison after it), `gap`. The comparison said Proof B uses only divisibility and generalised it to "whenever the orbit sizes $|H|$ allows cannot cover all $n$ points without an orbit of size $1$", which is false in the lesson's own case ($4 = 2 + 2$); the *Packaging* line had the same flaw. *Fixed:* the comparison now says that the orbit of size $3$ from the $3$-cycle, together with divisibility excluding an orbit of size $4$, forces the fixed point, and that divisibility alone does not. The generalisation is restated as: if $H \le S_n$ contains an element with a cycle of length $n - 1$ and $n \nmid |H|$, then $H$ fixes the remaining point, with its one-line reason. *Packaging* and the Techniques line for [[tech.orbit-sizes-divide-the-order]] are reworded to match. The script tests the restated pattern on all $30$ subgroups of $S_4$ and on every subgroup of $S_5$ generated by a $4$-cycle and one more element, and asserts that $V$ has no fixed point.
4. **grp.zoo.s4-cycle-types.proof-classes-from-centralisers** (the comparison after it), `unclear`. "Proof B also yields the centralisers" was wrong: Proof B takes them from part 4 of Proof A. *Fixed:* the sentence now says Proof B does not compute the centralisers itself but takes them from Proof A, part 4.
5. **grp.zoo.s4-quotient-by-v4.proof-act-on-the-three-pairings** (with the comparison after Proof B), `gap`. The comparison said Proof A explains why $V$ is normal, but Proof A found its kernel from the list of normal subgroups, whose proof already shows $V$ normal; the *Idea* depended on that list too. *Fixed:* Proof A no longer uses [[grp.zoo.s4-normal-series]]. It shows that $(1\,2)$ acts as a transposition and $(1\,2\,3)$ as a $3$-cycle of the splittings, so the image has order divisible by $6$ and $\varphi$ is onto; the kernel then has order $24/6 = 4$ and contains $V$, so it is $V$, which is normal as a kernel. *Idea*, *Uses* (now with [[grp.cosets.lagrange]]), *Packaging*, the comparison, the Techniques lines and the reason for [[grp.homs.first-isomorphism]] in `assumes` are updated. The script asserts the two images and the kernel size.
6. **grp.zoo.eg-s4-series** and **grp.zoo.s4**, `gap`. Both cited [[grp.zoo.a4]], which was not in `assumes`, and the Connections section said the lesson on $A_4$ uses this one, suggesting a cycle. Also cited without an entry in `assumes`: [[grp.zoo.v4]] (data sheet and [[grp.zoo.eg-s4-semidirect]]) and [[grp.permutations.normal-subgroups-of-sn]] (Exercise 15(a)). *Fixed:* $A_4' = V$ is now proved in place in the example: $A_4 / V$ has order $3$, so $A_4' \le V$; $[(1\,2\,3), (1\,2\,4)] = v_3$, computed point by point, so $A_4' \ne 1$; conjugation by $S_4$ maps commutators of elements of $A_4$ to such commutators, so $A_4'$ is normal in $S_4$; the only normal subgroups of $S_4$ inside $V$ are $1$ and $V$. The data sheet no longer cites the lesson on $A_4$. [[grp.zoo.v4]] and [[grp.permutations.normal-subgroups-of-sn]] are added to `assumes` with reasons. *Answered:* there is no cycle. The lesson on $A_4$ comes earlier in the route and its `assumes` contains no id of this lesson; its proofs use $S_4$ only as the group of permutations of four points, and the Connections section now says so. References under **Where else.** are pointers, not warrants, and need no entry in `assumes`. The script asserts the commutator and that $A_4'$ is normal in $S_4$.
7. **Front matter `assumes`**, `nit`. Three reasons were wrong: [[grp.actions.orbit-stabiliser]] was credited to the proof on subgroups of order $8$ (which does not use it) and not to the cube; [[grp.actions.stabilisers-conjugate]] was credited to the subgroup theorem rather than to Proof A on subgroups of order $6$; [[grp.sylow.sylow-of-sn]] was said to supply conjugacy, which the lesson shows directly. *Fixed:* each reason now names where the result is used (orbit–stabiliser: Proof B on cycle types, Proof B on order $6$, the second count of the cube, Exercise 9; stabilisers conjugate: Proof A on order $6$). For [[grp.sylow.sylow-of-sn]] no proof uses it as a warrant, and the reason now says it is named only. The reasons for [[grp.permutations.sign]], [[grp.permutations.aut-of-sn]] and [[grp.solvable.derived-subgroup]] were brought up to date at the same time.
8. **grp.zoo.s4-normal-series.proof-unions-of-classes**, `unclear`. The sentence on the derived subgroup put "smallest" on $A_4$. *Fixed:* "$S_4'$ is the smallest normal subgroup of $S_4$ with abelian quotient, and $S_4 / A_4$ is abelian, so $S_4' \le A_4$." [[grp.zoo.s4]] is added to *Uses*.
9. **grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles**, `unclear`. "Is fixed by" meant "is determined by". *Fixed* there, and in the same phrasing in the solution of Exercise 2.
10. **grp.zoo.s4-cycle-types.proof-count-by-choosing-cycles**, part 4, `nit`. The step to "$\sigma$ fixes $4$" gave no reason. *Fixed:* the left side fixes $\sigma(4)$ and $(1\,2\,3)$ fixes only $4$.
11. **x.grp.zoo.symmetric-group-s4.07**, `unclear`. An example hunt with a rule-marked key that named one answer, though exactly three exist. *Fixed:* the key accepts $H = V$ with $K = \langle v_k \rangle$ for $k = 1, 2, 3$, and the solution proves there are no others: $H$ is $1$, $V$, $A_4$ or $S_4$; $1$ and $S_4$ give nothing; the subgroups inside $A_4$ are read off the table of [[grp.zoo.s4-subgroups]], and the normal ones in $A_4$ ($1$, $V$, $A_4$) are normal in $S_4$, so $H = A_4$ gives nothing; so $H = V$ and $|K| = 2$. The script finds all pairs $(H, K)$ by brute force over the $30$ subgroups and asserts these three.
12. **x.grp.zoo.symmetric-group-s4.06**, `nit`. The theorem asked for was stated and proved twice above, the exercise did not say whether it may be quoted, and Step 2 reused letters ($c$ a $3$-cycle and $c'$ a point). *Fixed:* the statement now says "without quoting the theorem on subgroups of order $6$", and says the argument is marked; the unit is now `form=prove marking=judged`, still level $3$. Step 2 now names the double transposition $s = (p\,q)(r\,w)$.
13. **x.grp.zoo.symmetric-group-s4.05**, part (b), `nit`. "So is $\langle (1\,2), (3\,4) \rangle$" could be read as "so it is normal". *Fixed:* "$\langle (1\,2), (3\,4) \rangle$ is not normal either".
14. **grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two**, `nit`. "The second homomorphism out of $S_4$" was vague, and *Where the argument fails* skipped the step $N \cap A_n \ne 1$. *Fixed:* the witness is now "a homomorphism out of $S_4$ whose kernel is none of $1$, $A_4$, $S_4$". The failure paragraph now gives both steps of the proof for $n \ge 5$, including why $N \cap A_n \ne 1$ (otherwise $|N| \le 2$, so $N$ is central, but $Z(S_n) = 1$ for $n \ge 3$, with a one-line reason), and says that for $n = 4$ the first step holds and the second fails. The script asserts that every non-trivial normal subgroup of $S_4$ meets $A_4$ in more than $e$, and that $Z(S_n) = 1$ for $n = 3, 4, 5$.
15. **grp.zoo.false-subgroups-of-every-order-means-nilpotent**, `nit`. "The finite groups first shown to have this property" was an unsupported historical claim. *Fixed:* "The familiar families with this property are …".
16. **x.grp.zoo.symmetric-group-s4.11**, `nit`. Level $3$ was high for seeing that the Sylow conditions are necessary and not sufficient. *Fixed:* level $2$ (standard). Levels $1$, $2$ and $3$ are still all present (level $3$: Exercises 6, 12, 13).
17. **Check record**, `error`. It spoke of "the witnesses of all six false statements"; the lesson has five false-statement units. *Fixed:* the **Script** paragraph below says five. The script also printed a wrong id for the first of them; it now prints `grp.zoo.false-permutations-of-equal-order-are-conjugate`.

**Script.** `checks/s4.py` builds $S_4$ as tuples with the lesson's right-to-left product (it does not use sympy's product), and asserts: the pair (the $24$ signed permutation matrices of determinant $1$, the five kinds with their counts, the permutation of the diagonals of each listed rotation, that only the identity fixes all four diagonals and that the map to $S_4$ is a bijective homomorphism; the action on splittings by cycle type, with the four elements in the kernel and four preimages of each permutation); the data sheet (generation by $(1\,2)$ and $(1\,2\,3\,4)$, $A_4$ as the even permutations, the products in $V$, the element-order counts and exponent); the cycle types, counts, orders, signs (also by counting inversions, and each $3$-cycle and $4$-cycle as a product of transpositions), classes, class equation, the four centralisers as printed, and the trivial centre; all subgroups by brute-force closure ($30$, the counts by order, the $11$ conjugacy classes with their sizes and isomorphism types by element-order statistics, normality); the four subgroups of order $6$ as point stabilisers; the normal subgroups, the subset sums, the quotient orders and the derived subgroup, including the commutator of $(1\,2)$ and $(1\,3)$; the kernel and image of the action on splittings, the images of $(1\,2)$ and $(1\,2\,3)$, part 3 of the quotient theorem, and the complement $G_x$; the three subgroups of order $8$ as stabilisers of splittings and centralisers of $v_k$, their pairwise intersections, the list for $P_3$, and their isomorphism with the symmetry group of a square; the examples (derived series, the commutator $[(1\,2\,3), (1\,2\,4)] = v_3$ and the normality of $A_4'$ in $S_4$, the composition series, the conjugates of $\langle v_1 \rangle$, conjugation by $G_4$ inducing all six permutations of $v_1, v_2, v_3$, and $S_4$ as the affine group of $\mathbb{F}_2^2$); the witnesses of all five false statements (for the one on nilpotence, also that each $G_x$ holds three transpositions, all odd, so no subgroup of order $6$ lies in $A_4$); the end of both proofs on subgroups of order $6$ (a transposition in $G_x$ moving each $y \ne x$, and $\tau G_x \tau^{-1} = G_{\tau(x)}$ for all $\tau$ and $x$) and the comparison after them ($G_x \cap A_4 = \langle c \rangle$ and $N_{S_4}(\langle c \rangle) = G_x$ for each $3$-cycle $c$ fixing $x$); and the concrete answers of Exercises 1, 2, 4, 5, 6, 7 (all pairs $(H, K)$ by brute force), 8, 9, 10 (all orders of the lines under their dependencies), 11, 12 (all homomorphisms $S_4 \to S_3$ by brute force over images of two generators), 13 (involutions and centre of $SL_2(\mathbb{F}_3)$ by brute force) and 15 (all homomorphisms $S_5 \to S_4$ by brute force, and the kernels of $S_6$ on its $15$ and $10$ splittings).

What `script` covers here: concrete claims only (orders, counts, lists, products, witnesses, the answers of exercises). A claim about every $n$, and every proof, is never covered by the mark; the script only tests it at instances. Those instances are: the pattern stated after Proof B on subgroups of order $6$, on all subgroups of $S_4$ and on the subgroups of $S_5$ generated by a $4$-cycle and one more element; $Z(S_n) = 1$ in the false statement on normal subgroups, for $n = 3, 4, 5$; Exercise 15(a), for $n = 5$ only; the factorisation of a cycle into transpositions, for the cycles of $S_4$. The two proofs on subgroups of order $6$ and Exercises 3 and 14 are reasoning, so they are marked `attacked` only; the few concrete claims in the two proofs and in the comparison after them are asserted (since round 2, under the theorem's id and Proof B's id), but the proofs themselves are not something a script checks. Exercise 6 keeps `script` for its list and for Step 2 checked on every $3$-cycle and double transposition; its proof is judged by a reader. The constraint "without quoting the theorem" in Exercise 6, and "without using the list of normal subgroups" in Exercise 14, are not something a script can check.

### Round 2 (5 December 2026)

**Attack.** A fresh attacker, given only this file, examined every unit changed in round 1 and found all $17$ round-1 objections resolved, including both errors and the four gaps. Composing right to left, the attacker recomputed by brute force: the data sheet (generation, the products in $V$, $A_4$ as the even permutations); the cycle types (counts, orders, signs by inversion count, the factorisations into transpositions, the four centralisers); the subset sums of the proof on normal subgroups with their repeats, the normal subgroups, and all $30$ subgroups by order; the quotient by $V$ (the images of $(1\,2)$ and $(1\,2\,3)$ on the splittings, the kernel, surjectivity, part 3 on $G_4$, $G_x \cap V = 1$ and $G_x V = S_4$); commutators, $A_4' = V$, and the set of commutators of $S_4$, equal to $A_4$; Exercises 5(b), 5(e) (all $36$ products of two $4$-cycles), 6, 7 (exactly three pairs), 10 (all $120$ orders of the five lines: exactly the $12$ the key accepts) and 11; and the pattern after Proof B on subgroups of order $6$, tested on subgroups of $S_5$ and $S_6$. By hand the attacker checked every proof and solution in scope, the argument for $Z(S_n) = 1$, both steps of the proof for $n \ge 5$, the round-1 tally and the count of five false statements. No false mathematical statement was found. Seven objections were raised: 2 gaps, 1 unclear, 4 nits. All are fixed; none is disputed.

1. **grp.zoo.s4-quotient-by-v4.proof-point-stabiliser-is-a-complement**, `gap`. It was headed "Proof B of parts 1 and 2", but part 1 also says that $\varphi$, the action on the splittings, is onto with kernel $V$, and Proof B never mentions $\varphi$; it proves part 2 and only the isomorphism $S_4 / V \cong S_3$ of part 1. Proof A, headed "of the theorem on the quotient", proves parts 1 and 3 and not part 2. *Fixed:* the headings are now "Proof A of parts 1 and 3 of the theorem on the quotient" and "Proof B of part 2, and of $S_4 / V \cong S_3$ in part 1". No other reference to the two proofs claimed more for either.
2. **grp.zoo.false-subgroups-of-every-order-means-nilpotent**, `gap`. The witness rested on "a non-trivial nilpotent group has non-trivial centre" with no citation and no entry in `assumes`, and *Where the argument fails* cited [[grp.abelian.clt-groups]], also not in `assumes`, for "$A_4$ lacks a subgroup of order $6$". *Fixed:* the witness now cites part 1 of [[grp.nilpotent.normal-meets-centre]], added to `assumes` with its reason. The fact about $A_4$ is now argued from this lesson: every subgroup of order $6$ of $S_4$ is some $G_x$ ([[grp.zoo.s4-subgroups-of-order-6]]), which contains the three transpositions fixing $x$, and these are odd, so none lies in $A_4$. The parenthetical "a finite nilpotent group is the product of its Sylow subgroups, each normal" was uncited in the same way; it now cites [[grp.nilpotent.finite-characterisation]], added to `assumes` as named and not used as a warrant, since the witness rests on the centre alone. The lesson on nilpotent groups assumes nothing from this lesson, so there is no cycle. The script asserts that each $G_x$ holds exactly three transpositions, all odd.
3. **The comparison after the proofs on subgroups of order $6$** (in the unit **grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six**), `unclear`. "Proof A shows what Proof B hides: why $A_4$ has no subgroup of order $6$" was misleading, since Proof B shows it equally: it puts $H$ in some $G_x$, which contains transpositions. *Fixed:* the comparison now says both proofs rule out $A_4$, since either puts $H$ in some $G_x$ and $G_x \cap A_4 = \langle c \rangle$ has three elements, and gives a true contrast: Proof A uses only that $H$ normalises $\langle c \rangle$, and so shows that $N_{S_4}(\langle c \rangle) \le G_x$ (with equality, as Exercise 9 finds for $(1\,2\,3)$); Proof B uses only the orbits of $H$ and needs no normal subgroup of $H$. "Proof B is shorter" became "Proof B reaches the fixed point in fewer steps", since Proof B now spells out its last paragraph (objection 7). The sentence in the Connections section that credited Proof A alone now says either proof explains both. The script asserts $G_x \cap A_4 = \langle c \rangle$ and $N_{S_4}(\langle c \rangle) = G_x$ for all eight $3$-cycles.
4. **grp.zoo.s4-cycle-types.proof-classes-from-centralisers**, `nit`. Its *Idea* still said "Compute four centralisers", against the body and the comparison, which take them from part 4 of Proof A; and the Techniques line for [[tech.conjugate-by-relabelling]] credited both proofs with the centralisers, though Proof B uses relabelling only to show that conjugation preserves cycle type. *Fixed:* the *Idea* now says to take the four centralisers from part 4, computed in Proof A by relabelling. The Techniques line now says Proof A uses relabelling for the centralisers and Proof B for the preservation of cycle type. The *Packaging* line ("four stabiliser computations") and the first sentence of the comparison ("Proof B computes stabilisers") had the same fault and are reworded: Proof B reads four class sizes off as indices of known stabilisers.
5. **x.grp.zoo.symmetric-group-s4.10**, `nit`. Line D opened with "So", which reads as following from the line before it, though the key accepts orders in which D follows A or B. *Fixed:* line D now reads "Since $S_4'$ contains every commutator, it contains a $3$-cycle, and it is neither $1$ nor $V$ …". The suggested "By (C)" was not used, because in a shuffled-lines exercise naming C inside D gives away half of the marking rule; the new wording still needs the computation of line C without naming it. The dependencies, and so the twelve accepted orders, are unchanged.
6. **Front matter `assumes`**, `nit`. The reasons were not exhaustive. [[grp.cosets.lagrange]] omitted the proof on normal subgroups ($|N|$ divides $24$) and Proof A on the quotient (the image has order divisible by $6$); [[grp.permutations.conjugacy-is-cycle-type]] omitted part 3 of Proof A on the quotient; [[grp.zoo.s3]] omitted the proof on subgroups of order $8$ (three subgroups of order $2$). *Fixed:* each was checked against the text and added. Grepping every cited id of `assumes` found more, also fixed: Lagrange is used silently in the proof on subgroups of order $8$ (the orders of $P \cap V$ and $PV$), now in its *Uses* and the reason, and in Step 1 of Exercise 6; the relabelling rule is used in the same proof ($P_k$ is the centraliser of $v_k$), now in its *Uses* and the reason; [[grp.zoo.s3]] is also used by the false statement on normal subgroups of $S_n$ and Exercise 15(b); [[grp.cosets.index-two-normal]] by Exercise 5(c) and Step 1 of Exercise 6; [[grp.sylow.counting]] by the remark after the proof on subgroups of order $8$; and [[grp.actions.stabilisers-conjugate]] by both proofs on subgroups of order $6$ (objection 7).
7. **grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six**, `nit`. *Uses* omitted [[grp.zoo.s4-cycle-types]] (an element of order $3$ is a $3$-cycle) and what "the rest is as in Proof A" relies on. *Fixed:* the proof now cites [[grp.zoo.s4-cycle-types]] where it calls the element of order $3$ a $3$-cycle, and writes out the rest, saying it repeats the second and third paragraphs of Proof A: each $G_x$ has order $6$ and is $S_3$ by restriction, different points give different stabilisers, the four are conjugate ([[grp.actions.stabilisers-conjugate]]) and none is cyclic ([[grp.zoo.s4-cycle-types]]). *Uses* now lists both, with what each gives. The script asserts the transposition in $G_x$ moving each $y \ne x$ and $\tau G_x \tau^{-1} = G_{\tau(x)}$ for all $\tau$ and $x$.

**Script after round 2.** The **Script** paragraph above is updated for the new assertions (objections 2, 3 and 7), which print under `grp.zoo.false-subgroups-of-every-order-means-nilpotent` and `grp.zoo.s4-subgroups-of-order-6.proof-orbit-sizes-divide-six`. The proof keeps the mark `attacked` only: the script checks its concrete claims, not its reasoning. The script tests the pattern after Proof B on $S_4$ and $S_5$, not on $S_6$; the attacker's test on $S_6$ is not repeated there.
