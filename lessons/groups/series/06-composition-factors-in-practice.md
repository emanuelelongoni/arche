---
id: lesson.grp.series.composition-factors-in-practice
title: Composition factors of the standard groups, and what they do not determine
cluster: grp.series
state: draft
assumes:
  - id: grp.series.composition-series
    reason: Every statement is about composition series; that a composition series has no repeated terms and that its length is its number of factors are used throughout.
  - id: grp.homs.maximal-normal-subgroup
    reason: A normal subgroup M is a maximal normal subgroup exactly when G/M is simple; so the second term of a composition series is a maximal normal subgroup, which drives the count of series and every proof that a series is unique.
  - id: grp.series.maximal-normal-subgroup
    reason: Every non-trivial finite group has a maximal normal subgroup; used in the recursion for the number of series and in the proof that a unique series forces a unique maximal normal subgroup.
  - id: grp.series.composition-series-through-a-normal-subgroup
    reason: Proof A for abelian factors refines a series with abelian factors to a composition series, and Proof B of the criterion for a unique series uses that every subnormal subgroup is a term of some composition series.
  - id: grp.series.jordan-holder
    reason: The composition factors of a group are read off one composition series, which is legitimate because every composition series has the same factors.
  - id: grp.series.composition-factors
    reason: The multiplicities m_S(G) and the composition length l(G) are used in the statements on products and in the exercises.
  - id: grp.series.length-additive
    reason: Proof B for abelian factors adds multiplicities along a series; part 3 of Proof A of the counting theorem uses it for the lengths of M x B and A x N; the false statement on groups of equal order uses it for a group of order 60 that is not simple.
  - id: grp.series.composition-factors-of-products
    reason: The factors of direct products in Exercises 1, 2 and 13.
  - id: grp.series.order-from-factors
    reason: The orders of the factors multiply to the order of the group; used in every identification of factors by arithmetic.
  - id: grp.series.composition-series-of-cyclic-groups
    reason: The number of composition series of C_n, used in Exercises 3, 4 and 12 and in the false statement on the number of series.
  - id: grp.series.abelian-composition-series
    reason: The composition factors of a finite abelian group; part 1 of the theorem on abelian and dihedral groups restates it, and Proof B starts from it.
  - id: grp.series.subnormal-closure-properties
    reason: Proof B of the criterion for a unique series intersects a subnormal subgroup with a term and takes its image in a factor (parts 2 and 4); Exercise 5 (c) uses transitivity (part 1).
  - id: grp.homs.simple-abelian
    reason: A simple abelian group has prime order; used for every abelian factor.
  - id: grp.permutations.an-simple
    reason: Both proofs of the theorem on symmetric groups use that A_n is simple for n >= 5.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: Proof A of the theorem on symmetric groups reads the maximal normal subgroup of S_n off the list of its normal subgroups; Exercise 13 uses it to show that the centraliser of A_n in S_n is trivial.
  - id: grp.permutations.centre-of-sn
    reason: Proof B of the theorem on symmetric groups uses that the centre of S_n is trivial for n >= 3.
  - id: grp.cosets.index-two-normal
    reason: A subgroup of index 2 is normal, and so contains every square and every element of odd order. A_n is normal in S_n in both proofs of the theorem on symmetric groups; the rotations are normal in D_n in Proof A for abelian pieces and in Exercises 6 (b) and 12; <a> is normal in Dic_3 in Exercise 1 (a); the squares are used in the pair (Case 2) and in Exercises 3 (Dic_3) and 13; and Exercise 14 rules out a subgroup of order 30 of A_5.
  - id: grp.order.product-of-coprime-lattices
    reason: Both proofs of the count for a direct product of groups of coprime orders use that every subgroup of such a product is a product of subgroups.
  - id: grp.linear.order-of-gl
    reason: Proof B of the count for C_p^n divides the order of GL_n(F_p) by the order of the triangular group, and the example of the flags in C_2^3 uses |GL_3(F_2)| = 168; Exercise 1 (b) and Exercise 2 find the orders of GL_2(F_2) and GL_2(F_4).
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the count for C_p^n counts the complete flags as one orbit of GL_n(F_p).
  - id: grp.sylow.order-pq
    reason: Proof A of the theorem on groups with given small factors reads the groups of order pq off their classification; Exercise 14 uses that a group of order 15 is cyclic.
  - id: grp.classification.order-12
    reason: The groups with composition factors C_2, C_2, C_3 are the five groups of order 12.
  - id: grp.homs.aut-of-cyclic
    reason: Proof B of the theorem on small factors and Exercise 8 use that Aut(C_p) is the unit group of Z/p, of order p - 1.
  - id: grp.homs.n-over-c
    reason: Proof B of the theorem on small factors, and Exercises 8 and 14, embed G/C_G(N) in Aut(N) for a normal subgroup N.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Proof B of the theorem on small factors and Exercise 8 conclude that a group which is cyclic modulo a central subgroup is abelian.
  - id: grp.products.internal-semidirect-product
    reason: Proof B of the theorem on small factors recognises a group with a normal C_q and a complement C_p as a semidirect product.
  - id: grp.sylow.no-simple-below-60
    reason: A simple group of order less than 60 is abelian, so of prime order. Used for the minimality of order 60 in the false statement on groups of equal order; in Case 2 of the pair, to see that the maximal normal subgroups of SL_2(F_3) have prime index; in part 2 of Proof A of the theorem on small factors, for the factors of a group of order 12; and in Exercises 1 (b) and 6 (b).
  - id: grp.homs.third-isomorphism
    reason: Proof A for abelian factors identifies a factor of the refined series with a quotient of a subgroup of an old factor.
  - id: grp.homs.correspondence
    reason: Exercise 4 finds the subgroups of index p through a quotient, and Exercise 11 pulls a composition series of G/N back to G.
  - id: grp.series.eg-s3-a4-s4
    reason: The series of S_3, A_4 and S_4, used in the pair, in the theorem on symmetric groups and in several exercises.
  - id: grp.series.eg-composition-factors-of-standard-groups
    reason: Lesson 05 lists the normal subgroups of A_5 x C_2, used in the example of the three groups with factors C_2 and A_5, and finds the factors of D_n, which part 3 of the theorem on abelian pieces restates.
  - id: grp.series.eg-s5
    reason: The single composition series of S_5, in the example of the three groups with factors C_2 and A_5.
  - id: grp.permutations.normal-subgroups-of-s4
    reason: Exercise 7 reads the normal subgroups of A_4 off it.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The witness in Exercise 5 (a).
  - id: grp.permutations.an-generated-by-3-cycles
    reason: Exercise 13 shows that a subgroup of index 2 of S_n x C_2 contains A_n x 1 because it contains every 3-cycle.
  - id: grp.permutations.aut-of-an
    reason: Exercise 14 compares its bound on the automorphisms of A_5 with the exact order 120; the Connections section uses it for one half of the groups with factors C_2, A_5.
  - id: grp.products.internal-direct-product
    reason: The example of the three groups with factors C_2 and A_5 (for SL_2(F_5)) and Exercises 2, 8 and 14 recognise a group as the internal direct product of two normal subgroups that meet only in the identity.
  - id: grp.products.semidirect-product
    reason: Proof B of the theorem on small factors builds the non-abelian group of order pq as a semidirect product.
  - id: grp.products.subgroups-of-cp-squared
    reason: Exercise 4 counts the subgroups of order p of C_p x C_p.
  - id: grp.products.crt
    reason: Exercise 15 splits C_10 as C_2 x C_5.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Proof B of the theorem on small factors uses that the units modulo q form a cyclic group, so they have one subgroup of order p.
  - id: grp.linear.centre-of-gl
    reason: The centre of GL_2(F_4) is the group of non-zero scalar matrices, in Exercise 2. For SL_2(F_5) and SL_2(F_4) the lesson also proves directly that a 2 x 2 matrix commuting with the two transvections I + E_12 and I + E_21 is scalar, so it does not rely on the part of this theorem about SL_n.
  - id: grp.linear.psl-simple
    reason: PSL_2(F_5) and PSL_2(F_4) are simple, in the example of the three groups and in Exercise 2.
  - id: grp.sylow.simple-of-order-60
    reason: A simple group of order 60 is A_5; used to name the factor of SL_2(F_5) and of GL_2(F_4), and in the false statement on groups of equal order.
  - id: grp.classification.order-up-to-7
    reason: The minimal witnesses of the false statements on uniqueness and on the number of series run through the groups of order less than 6.
  - id: grp.classification.order-up-to-15
    reason: Exercise 6 compares all the groups of each order up to 12; Exercise 3 names the groups of orders 8 and 12.
  - id: grp.classification.order-18
    reason: Exercise 6 (b) names the other non-abelian groups of order 18.
techniques: [tech.take-a-maximal-normal-subgroup, tech.stabilise-a-flag, tech.act-on-normal-subgroup-by-automorphisms, tech.trap-a-commutator-in-two-normal-subgroups, tech.lift-from-a-quotient, tech.bezout-on-exponents, tech.pin-down-a-map-by-generator-images, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.series.counting-composition-series
    rel: generalises
    to: grp.series.composition-series-of-cyclic-groups
    reason: The recursion c(G) = sum of c(M) over the maximal normal subgroups M holds in every finite group; for C_n the maximal normal subgroups are the subgroups of prime index, and the recursion becomes Proof B of the count for cyclic groups.
  - from: grp.series.counting-composition-series
    rel: same-idea-as
    to: grp.linear.flag-action
    reason: The composition series of C_p^n are the complete flags of subspaces of F_p^n, and Proof B counts them as one orbit of GL_n(F_p) with the triangular group as stabiliser.
  - from: grp.series.composition-factors-of-symmetric-groups
    rel: uses
    to: grp.permutations.an-simple
    reason: A_n is a composition factor of S_n for n >= 5 because it is simple; both proofs of uniqueness use it.
  - from: grp.series.composition-factors-of-symmetric-groups
    rel: uses
    to: grp.permutations.normal-subgroups-of-sn
    reason: Proof A of uniqueness of the composition series of S_n reads off that A_n is the only proper non-trivial normal subgroup; Proof B avoids it.
  - from: grp.series.groups-with-given-small-factors
    rel: illuminates
    to: grp.classification.order-12
    reason: The five groups of order 12 are exactly the groups with composition factors C_2, C_2, C_3.
  - from: grp.series.groups-with-given-small-factors
    rel: equivalent-to
    to: grp.sylow.order-pq
    reason: A group has composition factors C_p, C_q exactly when it has order pq, so part 1 of the theorem is the classification of the groups of order pq; Proof B proves it from the bottom term of a composition series.
  - from: grp.series.extension-problem
    rel: illuminates
    to: grp.extensions.extension
    reason: Jordan-Hölder reduces the classification of finite groups to the simple groups and to the question of which groups have a given normal subgroup and quotient.
  - from: grp.series.composition-factors-of-abelian-and-dihedral-groups
    rel: illuminates
    to: grp.solvable.solvable-group
    reason: Part 2 says that a finite group with a subnormal series with abelian factors has only composition factors of prime order, which is one half of the description of finite solvable groups by their composition factors.
  - from: grp.series.unique-composition-series
    rel: contrasts-with
    to: grp.homs.unique-maximal-subgroup
    reason: A finite group with exactly one maximal subgroup is cyclic of prime power order, but a finite group with exactly one maximal normal subgroup at every step of its composition series need not be cyclic or abelian (S_3, S_5, D_9).
checks:
  scripts: [checks/composition_factors_in_practice.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 8 changed units and units with an error or gap, and the assumes list"}
---

# Composition factors of the standard groups, and what they do not determine

Throughout, groups are finite unless a unit says otherwise. Series are written downwards, $G = G_0 > G_1 > \cdots > G_n = 1$, as in [[grp.series.subnormal-subgroup]]. For a finite group $G$ write $c(G)$ for the number of composition series of $G$; $c(1) = 1$, counting the series of length $0$. The composition factors of $G$, its composition length $l(G)$ and the multiplicities $m_S(G)$ are as in [[grp.series.composition-factors]]. $D_n$ is the dihedral group of order $2n$, with $D_1 = C_2$ and $D_2 = V_4$.

Lessons 03 and 05 found the composition series of $C_n$, $V_4$, $D_4$, $Q_8$, $D_6$, $S_3$, $A_4$, $S_4$ and $S_5$, and the factors of $GL_2(\mathbb{F}_3)$ ([[grp.series.eg-s3-a4-s4]], [[grp.series.eg-s5]], [[grp.series.eg-composition-factors-of-standard-groups]], [[x.grp.series.composition-series.02]], [[x.grp.series.jordan-holder.04]]). This lesson does three new things: it counts composition series in general, it says when a group has only one, and it asks which groups share a given list of factors.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-s4-and-sl2-f3 check=attacked,script -->
**Two groups of order $24$, all their composition series.**

*Case 1: $S_4$.* By [[grp.series.eg-s3-a4-s4]], the normal subgroups of $S_4$ are $1$, $V_4$, $A_4$ and $S_4$; the only maximal normal subgroup of $S_4$ is $A_4$, the only one of $A_4$ is $V_4$, and below $V_4$ the next term can be any of its three subgroups $K$ of order $2$. So $S_4$ has exactly three composition series,

$$S_4 > A_4 > V_4 > K > 1 ,$$

with factors, from the top, $C_2, C_3, C_2, C_2$. The three bottom terms $K$ are different, and none of them is normal in $S_4$.

*Case 2: $SL_2(\mathbb{F}_3)$*, the $24$ matrices of determinant $1$ over the field with three elements. For such a matrix $g$ with trace $t$, multiplying out gives $g^2 = t g - I$, as in [[x.grp.series.jordan-holder.04]]. This sorts the elements by trace:

- trace $0$: $g^2 = -I$, so $g$ has order $4$. There are six such matrices.
- trace $2$, that is $-1$: $g^2 + g + I = 0$, and multiplying by $g - I$ gives $g^3 = I$. There are nine: $I$ and eight elements of order $3$.
- trace $1$: $g^2 - g + I = 0$, and multiplying by $g + I$ gives $g^3 = -I$. There are nine: $-I$ and eight elements of order $6$.

(The counts: a matrix with rows $(a, b)$ and $(c, t - a)$ has determinant $1$ when $bc = a(t - a) - 1$, and for each $a$ this has $5$ solutions $(b, c)$ when the right side is $0$ and $2$ otherwise; summing over $a$ gives $6$, $9$, $9$.) So $-I$ is the only element of order $2$. By [[x.grp.series.jordan-holder.04]], the set $Q$ of the eight elements of order $1$, $2$ or $4$ is a normal subgroup isomorphic to $Q_8$.

Now find the maximal normal subgroups $M$. The group is not simple, since $Q$ is normal, so $SL_2(\mathbb{F}_3)/M$ is a simple group of order dividing $24$ other than $1$; it is less than $60$, so of prime order $2$ or $3$ ([[grp.sylow.no-simple-below-60]], [[grp.homs.simple-abelian]]).

- *No subgroup of index $2$.* A subgroup $H$ of index $2$ is normal, and $SL_2(\mathbb{F}_3)/H$ has order $2$, so $H$ contains every square and every element of odd order. It would contain $I$, the eight elements of order $3$, the square $-I = J^2$ (any $J$ of trace $0$), and so the eight products $-y$ with $y$ of order $3$, which have trace $1$ and order $6$. That is $18$ elements, more than $12$.
- *Index $3$.* Then $|M| = 8$, and the elements of $M$ have order dividing $8$. No element has order $8$, so $M$ lies inside the set of elements of order $1$, $2$ or $4$, which is $Q$; as $|M| = |Q|$, $M = Q$.

So $Q$ is the only maximal normal subgroup. In $Q \cong Q_8$ the composition series are $Q > X > Z > 1$ with $X$ one of the three cyclic subgroups of order $4$ and $Z = \lbrace \pm I \rbrace$, the only subgroup of order $2$ ([[x.grp.series.composition-series.02]]). So $SL_2(\mathbb{F}_3)$ has exactly three composition series,

$$SL_2(\mathbb{F}_3) > Q > X > Z > 1 ,$$

with factors, from the top, $C_3, C_2, C_2, C_2$. All three end in the same term $Z$.

**Prompt.** Write down, for each group, its composition factors with multiplicity, its number of composition series, and the order in which the factors occur from the top. Which of these agree for the two groups? Is there a property, visible in the series, that tells the two groups apart? Is there another that does not need the series at all?

<details>
<summary>What the two cases share</summary>

The two groups have the same order, the same composition factors ($C_2$ three times and $C_3$ once), the same composition length $4$, and the same number of composition series, $3$. They are not isomorphic: $S_4$ has nine elements of order $2$ (six transpositions and three double transpositions) and $SL_2(\mathbb{F}_3)$ has one ([[grp.linear.false-sl2-f3-is-s4]]).

The series see the difference. In $S_4$ every composition series has $C_2$ at the top, in $SL_2(\mathbb{F}_3)$ every one has $C_3$ at the top: the top factor is a simple quotient $G/M$, and $S_4$ has the simple quotient $C_2$ and not $C_3$, while $SL_2(\mathbb{F}_3)$ has $C_3$ and not $C_2$. And the bottom terms differ: three different subgroups in $S_4$, one subgroup, the centre, in $SL_2(\mathbb{F}_3)$.

So the multiset of composition factors, which is what [[grp.series.jordan-holder]] makes an invariant, forgets the order in which the factors can be stacked, which subgroups carry them, and how they are glued. This lesson measures some of what it forgets: the number of composition series, whether there is only one, and how many groups share one list of factors.

</details>

## Statements

<!-- unit: kind=theorem id=grp.series.composition-factors-of-symmetric-groups check=attacked -->
**Theorem (composition factors of the symmetric and alternating groups).**

1. $S_1$ is trivial, with composition length $0$. $S_2 \cong C_2$. $S_3$ has the factors $C_2, C_3$ and exactly one composition series, $S_3 > A_3 > 1$. $S_4$ has the factors $C_2, C_3, C_2, C_2$ and exactly three composition series, $S_4 > A_4 > V_4 > K > 1$.
2. For $n \ge 5$, the composition factors of $S_n$ are $C_2$ and $A_n$, and $S_n > A_n > 1$ is its only composition series.
3. $A_1$ and $A_2$ are trivial, $A_3 \cong C_3$, $A_4$ has the factors $C_3, C_2, C_2$ and exactly three composition series, and for $n \ge 5$ the group $A_n$ is simple, with the one composition series $A_n > 1$.

So $l(S_n)$ is $0, 1, 2, 4$ for $n = 1, 2, 3, 4$ and $2$ for every $n \ge 5$, although $|S_n| = n!$ has more and more prime factors. Parts 1 and 3 for $n \le 4$ are [[grp.series.eg-s3-a4-s4]]; part 2 for $n = 5$ is [[grp.series.eg-s5]].

<!-- unit: kind=theorem id=grp.series.composition-factors-of-abelian-and-dihedral-groups check=attacked -->
**Theorem (groups built from abelian pieces).** Let $G$ be a finite group of order $n$.

1. If $G$ is abelian, its composition factors are the groups $C_p$, one for each prime factor $p$ of $n$ counted with multiplicity.
2. More generally, the same holds if $G$ has a subnormal series whose factors are all abelian.
3. In particular, for $n \ge 1$ the dihedral group $D_n$ has the composition factors of $C_n$ and one more $C_2$; and every semidirect product $C_a \rtimes C_b$ has one factor $C_p$ for each prime factor $p$ of $ab$, counted with multiplicity.

Part 1 is part 2 of [[grp.series.abelian-composition-series]], restated. Part 3 for $D_n$ is in [[grp.series.eg-composition-factors-of-standard-groups]]. The new content is part 2: a group need not be abelian, only assembled from abelian pieces, for its composition factors to be read off its order.

<!-- unit: kind=theorem id=grp.series.counting-composition-series check=attacked -->
**Theorem (counting composition series).** Let $G$ be a finite group.

1. *The recursion.* If $G \ne 1$, then

$$c(G) = \sum_{M} c(M),$$

the sum over the maximal normal subgroups $M$ of $G$. With $c(1) = 1$ this determines $c$ on all finite groups.
2. *Elementary abelian groups.* For a prime $p$ and $n \ge 0$,

$$c(C_p^n) = \prod_{i=1}^{n} \frac{p^i - 1}{p - 1} ,$$

the number of complete flags of subspaces of $\mathbb{F}_p^n$. For $p = 2$ the values are $1, 3, 21, 315, 9765$ for $n = 1, \dots, 5$.
3. *Products of coprime order.* If $A$ and $B$ are finite groups with $\gcd(|A|, |B|) = 1$, then

$$c(A \times B) = \binom{l(A) + l(B)}{l(A)}\, c(A)\, c(B) .$$

The hypothesis $\gcd(|A|, |B|) = 1$ in part 3 cannot be dropped ([[grp.series.false-count-multiplies-over-direct-products]]). Part 2 for $n = 2$ is the count $p + 1$ of [[x.grp.series.composition-series.11]]; part 1 for cyclic groups is Proof B of [[grp.series.composition-series-of-cyclic-groups]]. The values for the groups of orders $8$ and $12$, among them $D_4$, $Q_8$ and $D_6$, are in Exercise 3, and those for every $D_n$ in Exercise 12.

<!-- unit: kind=theorem id=grp.series.unique-composition-series check=attacked -->
**Theorem (when a finite group has only one composition series).** For a finite group $G$ the following are equivalent.

(a) $G$ has exactly one composition series.

(b) $G = 1$, or $G$ has exactly one maximal normal subgroup $M$ and $M$ has exactly one composition series.

(c) The subnormal subgroups of $G$ are totally ordered by inclusion: of any two, one contains the other.

When they hold, the composition series consists of all the subnormal subgroups of $G$, and every term other than $1$ has exactly one maximal normal subgroup, namely the next term. Unwinding (b): $G$ has exactly one composition series if and only if, in the descent $G = M_0 > M_1 > \cdots$ in which each $M_{i+1}$ is a maximal normal subgroup of $M_i$, every non-trivial $M_i$ has exactly one maximal normal subgroup.

Examples: every simple group; $C_{p^a}$ for a prime $p$; $S_3$; $S_n$ for $n \ge 5$; $D_{p^a}$ for an odd prime $p$, whose only maximal normal subgroup is its rotation subgroup $C_{p^a}$ (Exercise 12).

<!-- unit: kind=definition id=grp.series.extension-problem check=attacked -->
**Definition (Hölder's programme and the extension problem).** By [[grp.series.jordan-holder]] every finite group $G$ has a well-defined list of composition factors, and a composition series $G = G_0 > \cdots > G_n = 1$ builds $G$ in $n$ steps: $G_{n-1}$ is simple, and each $G_{i}$ is a group with a normal subgroup $G_{i+1}$, already built, and a simple quotient $G_i / G_{i+1}$. *Hölder's programme* for classifying finite groups has two parts:

1. find all finite simple groups;
2. for given groups $N$ and $Q$, find all groups $G$ with a normal subgroup isomorphic to $N$ and quotient $G/N$ isomorphic to $Q$.

Part 2 is the *extension problem*; such a $G$ is an extension of $N$ by $Q$, made precise in [[grp.extensions.extension]] and studied in [[grp.extensions.extension-problem]]. Applied once at each step of a composition series, it asks for all groups with a given list of composition factors, stacked in a given order.

The factors alone forget how each step is glued. $C_6$ and $S_3$ both have a normal subgroup $C_3$ with quotient $C_2$; in $C_6$ that $C_3$ is central and in $S_3$ it is not, and the list $C_2, C_3$ cannot say which.

<!-- unit: kind=theorem id=grp.series.groups-with-given-small-factors check=attacked -->
**Theorem (the groups with a few small composition factors).** Let $p < q$ be primes.

1. The groups whose composition factors are $C_p$ and $C_q$ are $C_{pq}$ and, when $p$ divides $q - 1$, exactly one more, a non-abelian semidirect product $C_q \rtimes C_p$. When $p$ does not divide $q - 1$ there is only $C_{pq}$.
2. The groups whose composition factors are $C_2, C_2, C_3$ are exactly the five groups of order $12$: $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$.

The case $p = 2$, $q = 3$ of part 1 gives $C_6$ and $S_3$; the groups with factors $C_2, C_2$ are $C_4$ and $V_4$ ([[x.grp.series.jordan-holder.05]]), and those with factors $C_p, C_p$ for any prime $p$ are found in Exercise 8. Lists of non-abelian simple factors behave differently: the factors $A_5, A_5$ belong to one group only (Exercise 14), and the factors $C_2, A_5$ to at least three ([[grp.series.eg-three-groups-with-factors-c2-and-a5]]).

## Proofs

<!-- unit: kind=proof id=grp.series.composition-factors-of-symmetric-groups.proof-normal-subgroups-of-sn of=grp.series.composition-factors-of-symmetric-groups check=attacked -->
**Proof A: read the maximal normal subgroup off the list of normal subgroups.**

*Idea.* The second term of a composition series is a maximal normal subgroup, and for $n \ge 5$ the list of normal subgroups of $S_n$ leaves only $A_n$.

*Small $n$.* $S_1$ has one element, and its only composition series is the series of length $0$. $S_2$ has order $2$, so it is simple and its only composition series is $S_2 > 1$; here $A_2 = 1$. For $n = 3, 4$, and for $A_3$ and $A_4$, see [[grp.series.eg-s3-a4-s4]]; $A_1 = A_2 = 1$ since the only even permutation of at most two points is the identity, and $A_3$ has order $3$, so $A_3 \cong C_3$.

*$n \ge 5$.* Let $S_n = G_0 > G_1 > \cdots$ be a composition series. Then $G_1$ is a normal subgroup of $S_n$, different from $S_n$, with $S_n / G_1$ simple ([[grp.homs.maximal-normal-subgroup]]). By [[grp.permutations.normal-subgroups-of-sn]] the normal subgroups of $S_n$ are $1$, $A_n$ and $S_n$. $G_1 = 1$ is impossible: then $S_n \cong S_n / 1$ would be simple, but $A_n$ is a normal subgroup of $S_n$ other than $1$ (it contains the $3$-cycle $(1\,2\,3)$) and other than $S_n$ (it has index $2$). So $G_1 = A_n$, and the top factor $S_n / A_n$ has order $2$, so it is $C_2$. $A_n$ is simple ([[grp.permutations.an-simple]]): its only normal subgroups are $1$ and $A_n$, so its only maximal normal subgroup is $1$, and $G_2 = 1$. So every composition series of $S_n$ is $S_n > A_n > 1$, and one exists, so there is exactly one; its factors are $C_2$ and $A_n$. Part 3 for $n \ge 5$ is the simplicity of $A_n$ again: a simple group $S$ has the single composition series $S > 1$. $\blacksquare$

*Uses.* [[grp.homs.maximal-normal-subgroup]], [[grp.permutations.normal-subgroups-of-sn]], [[grp.permutations.an-simple]], [[grp.series.eg-s3-a4-s4]].
*Packaging.* Direct, by cases on $n$.

<!-- unit: kind=proof id=grp.series.composition-factors-of-symmetric-groups.proof-simple-subgroup-of-index-two-and-trivial-centre of=grp.series.composition-factors-of-symmetric-groups check=attacked -->
**Proof B for $n \ge 5$: use only that $A_n$ is simple and that $S_n$ has trivial centre.**

*Idea.* A maximal normal subgroup $M$ meets the simple normal subgroup $A_n$ either in all of $A_n$, and then $M = A_n$, or only in the identity, and then $M$ is tiny and normal, hence central.

Let $n \ge 5$ and let $M$ be a maximal normal subgroup of $S_n$. The intersection $M \cap A_n$ is normal in $S_n$, as an intersection of two normal subgroups ($A_n$ is normal because it has index $2$, [[grp.cosets.index-two-normal]]), so it is normal in $A_n$. As $A_n$ is simple ([[grp.permutations.an-simple]]), $M \cap A_n$ is $A_n$ or $1$.

*Case $M \cap A_n = A_n$.* Then $A_n \le M < S_n$, and $[S_n : A_n] = 2$ leaves no room for a subgroup strictly between, so $M = A_n$.

*Case $M \cap A_n = 1$.* Restrict the quotient map $S_n \to S_n / A_n$ to $M$: its kernel is $M \cap A_n = 1$, so $M$ embeds in a group of order $2$ and $|M| \le 2$. If $M = 1$, then $S_n / M \cong S_n$ would be simple, which it is not, since $A_n$ is a normal subgroup other than $1$ and $S_n$. So $M = \lbrace e, t \rbrace$ with $t$ of order $2$. For every $g \in S_n$, $g t g^{-1}$ lies in $M$, since $M$ is normal, and is not $e$, so it is $t$: $t$ commutes with every element and lies in the centre of $S_n$. But the centre of $S_n$ is trivial for $n \ge 3$ ([[grp.permutations.centre-of-sn]]). This case cannot occur.

So $A_n$ is the only maximal normal subgroup of $S_n$, and $S_n / A_n \cong C_2$. Since $A_n$ is simple, the only composition series of $A_n$ is $A_n > 1$, and by the first step of every composition series ([[grp.homs.maximal-normal-subgroup]]) the only composition series of $S_n$ is $S_n > A_n > 1$. $\blacksquare$

*Uses.* [[grp.permutations.an-simple]], [[grp.permutations.centre-of-sn]], [[grp.cosets.index-two-normal]], [[grp.homs.maximal-normal-subgroup]].
*Packaging.* Case analysis on $M \cap A_n$; the second case is ruled out by contradiction.

**Comparing the two proofs.** Proof A takes as input the full list of normal subgroups of $S_n$, a theorem whose own proof needs the simplicity of $A_n$ and more. Proof B needs only that simplicity and that the centre is trivial. Its case analysis uses that $M$ is maximal only to exclude $M = 1$ and $M = S_n$, so applied to any normal subgroup $K \ne 1$ it re-derives that list: $K \cap A_n$ is $A_n$ or $1$; in the first case $K$ is $A_n$ or $S_n$; in the second $|K| \le 2$, so $|K| = 2$ and $K$ is central, which is impossible. So for $n \ge 5$ the normal subgroups of $S_n$ are $1$, $A_n$ and $S_n$, and Proof B makes Proof A's input unnecessary. The same argument, with the last step of the second case replaced as follows, shows: *if a finite group $G$ has a simple normal subgroup $N$ of prime index $p$ and trivial centre, then $G > N > 1$ is its only composition series.* (In the second case $M$ embeds in $G/N$, so it has order $p$ and is cyclic; it commutes with $N$ because $M$ and $N$ are normal and meet only in the identity; and $G = NM$, since $|NM| = |N|\,|M| = |G|$, so $M$ is central. The step "$g t g^{-1}$ lies in $M$ and is not $e$, so it is $t$" used $|M| = 2$ and is replaced by this.) The hypothesis on the centre is needed: $A_5 \times C_2$ has the simple normal subgroup $A_5 \times 1$ of index $2$ and two composition series ([[grp.series.eg-three-groups-with-factors-c2-and-a5]]).

<!-- unit: kind=proof id=grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-prime-order-factors-and-the-order-formula of=grp.series.composition-factors-of-abelian-and-dihedral-groups check=attacked -->
**Proof A: refine, then count primes.**

*Idea.* Refining a series with abelian factors gives a composition series whose factors are still abelian, so of prime order; the primes then multiply to $|G|$.

Let $G = G_0 \ge G_1 \ge \cdots \ge G_k = 1$ be a subnormal series with every factor $G_i / G_{i+1}$ abelian; for part 1 take the series $G \ge 1$. Delete repeated terms; the factors left are among the old ones. By [[grp.series.composition-series-through-a-normal-subgroup]] the series has a refinement that is a composition series $G = H_0 > H_1 > \cdots > H_m = 1$. Each factor $H_j / H_{j+1}$ lies between two consecutive terms of the old series: $G_{i+1} \le H_{j+1} < H_j \le G_i$ for some $i$. Both $H_j$ and $H_{j+1}$ contain $G_{i+1}$, which is normal in $G_i$ and so in $H_j$, and

$$H_j / H_{j+1} \cong (H_j / G_{i+1}) \big/ (H_{j+1} / G_{i+1})$$

by the third isomorphism theorem ([[grp.homs.third-isomorphism]]). The right side is a quotient of a subgroup of the abelian group $G_i / G_{i+1}$, so it is abelian. It is also simple, so it has prime order ([[grp.homs.simple-abelian]]). By [[grp.series.order-from-factors]] the orders of the factors $H_j / H_{j+1}$ multiply to $|G| = n$, so they are the prime factors of $n$, each as often as it divides $n$, by uniqueness of factorisation. By [[grp.series.jordan-holder]] every composition series of $G$ has these factors.

For part 3: $D_n$ has the series $D_n \ge \langle r \rangle \ge 1$, with $r$ a rotation of order $n$, whose factors $C_2$ and $C_n$ are abelian ($\langle r \rangle$ has index $2$, so it is normal); its order is $2n$. A semidirect product $C_a \rtimes C_b$ has the series $C_a \rtimes C_b \ge C_a \ge 1$ with factors $C_b$ and $C_a$, and order $ab$. $\blacksquare$

*Uses.* [[grp.series.composition-series-through-a-normal-subgroup]], [[grp.homs.third-isomorphism]], [[grp.homs.simple-abelian]], [[grp.series.order-from-factors]], [[grp.series.jordan-holder]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-add-up-along-the-series of=grp.series.composition-factors-of-abelian-and-dihedral-groups check=attacked -->
**Proof B: add the multiplicities factor by factor.**

*Idea.* Composition factors are additive along a series, so the factors of $G$ are the factors of the pieces, and the pieces are abelian.

Take the subnormal series $G = G_0 \ge \cdots \ge G_k = 1$ with abelian factors. For each $i$, $G_{i+1}$ is normal in $G_i$, so by [[grp.series.length-additive]], for every simple group $S$,

$$m_S(G_i) = m_S(G_{i+1}) + m_S(G_i / G_{i+1}) .$$

Adding these equations for $i = 0, \dots, k - 1$, and using $m_S(G_k) = m_S(1) = 0$, gives $m_S(G) = \sum_i m_S(G_i / G_{i+1})$. Each $G_i / G_{i+1}$ is finite abelian of order $n_i$, so by part 1 ([[grp.series.abelian-composition-series]]) its composition factors are one $C_p$ for each prime factor of $n_i$, counted with multiplicity. Summing, $m_{C_p}(G)$ is the total exponent of $p$ in $n_0 n_1 \cdots n_{k-1}$, which is $|G|$ by [[grp.series.order-from-factors]]; and $m_S(G) = 0$ for every non-abelian $S$. Part 3 follows from the series given in Proof A. $\blacksquare$

*Uses.* [[grp.series.length-additive]], [[grp.series.abelian-composition-series]], [[grp.series.order-from-factors]].
*Packaging.* Direct; a telescoping sum.

**Comparing the two proofs.** Proof A builds one composition series and looks at it; it uses the refinement theorem and nothing about multiplicities. Proof B never writes down a composition series of $G$: it takes part 1 as known and adds. Proof A proves part 1 as the special case of the series $G \ge 1$; Proof B needs part 1 as input. Proof B is the one that generalises: whenever $G$ has a subnormal series with known pieces, the composition factors of $G$ are the union, with multiplicity, of those of the pieces, abelian or not. That is how the factors of $S_4 \times C_2$, $A_5 \times S_3$ or $GL_2(\mathbb{F}_4)$ are found in Exercises 1 and 2.

<!-- unit: kind=proof id=grp.series.counting-composition-series.proof-sum-over-maximal-normal-subgroups of=grp.series.counting-composition-series check=attacked -->
**Proof A: the recursion over maximal normal subgroups.**

*Idea.* A composition series is a choice of a maximal normal subgroup followed by a composition series of it. Every count then follows by induction from that recursion.

*Part 1.* Let $G \ne 1$. If $G = G_0 > G_1 > \cdots > G_n = 1$ is a composition series, then $n \ge 1$, $G/G_1$ is simple, so $G_1$ is a maximal normal subgroup of $G$ ([[grp.homs.maximal-normal-subgroup]]), and $G_1 > \cdots > G_n$ is a composition series of $G_1$. Conversely, if $M$ is a maximal normal subgroup and $M = H_1 > \cdots > H_n = 1$ is a composition series of $M$, then $G > H_1 > \cdots > H_n$ is a composition series of $G$, since $G/M$ is simple. The two constructions are inverse to each other. So the composition series of $G$ are in bijection with the pairs ($M$, a composition series of $M$), and $c(G) = \sum_M c(M)$. Each $M$ is smaller than $G$, so this computes $c$ by induction on the order, starting from $c(1) = 1$.

*Part 2.* Write $V = C_p^n$ additively. Every subgroup of $V$ is closed under adding an element to itself, so under multiplication by integers, and so it is a subspace of $V$ seen as a vector space over $\mathbb{F}_p$. Every subgroup is normal, as $V$ is abelian, and $V/M$ is simple exactly when it has prime order ([[grp.homs.simple-abelian]]), that is, order $p$. So the maximal normal subgroups of $V$ are its subspaces of dimension $n - 1$, its hyperplanes. Each hyperplane is the kernel of a non-zero linear map $f : V \to \mathbb{F}_p$ (choose a vector outside it, and a basis of the hyperplane; together they form a basis of $V$, and $f$ is the coordinate of that vector), and two non-zero linear maps have the same kernel exactly when one is a non-zero multiple of the other. There are $p^n - 1$ non-zero linear maps, in classes of $p - 1$, so $V$ has $(p^n - 1)/(p - 1)$ hyperplanes, each isomorphic to $C_p^{n-1}$. By part 1,

$$c(C_p^n) = \frac{p^n - 1}{p - 1}\, c(C_p^{n-1}),$$

and with $c(C_p^0) = c(1) = 1$ induction on $n$ gives the product. A composition series $V = V_0 > V_1 > \cdots > V_n = 0$ has $\dim V_i = n - i$, so it is a complete flag, read downwards.

*Part 3.* Let $\gcd(|A|, |B|) = 1$. By [[grp.order.product-of-coprime-lattices]], every subgroup of $A \times B$ is $H \times K$ with $H \le A$, $K \le B$. Such a subgroup is normal exactly when $H \trianglelefteq A$ and $K \trianglelefteq B$ (conjugate by $(a, e)$ and by $(e, b)$), and then $(A \times B)/(H \times K) \cong A/H \times B/K$. This is simple exactly when one of $A/H$, $B/K$ is trivial and the other simple: a direct product of two non-trivial groups has each of them as a normal subgroup other than $1$ and itself. So the maximal normal subgroups of $A \times B$ are the $M \times B$ with $M$ maximal normal in $A$ and the $A \times N$ with $N$ maximal normal in $B$. These are again products of groups of coprime orders, with $l(M) = l(A) - 1$ and $l(N) = l(B) - 1$ ([[grp.series.length-additive]]). Write $a = l(A)$, $b = l(B)$, and prove the formula by induction on $a + b$. If $a = 0$ or $b = 0$, one factor is trivial and both sides equal $c$ of the other. Otherwise, by part 1 and the induction hypothesis,

$$c(A \times B) = \sum_M \binom{a + b - 1}{a - 1} c(M)\, c(B) + \sum_N \binom{a + b - 1}{a} c(A)\, c(N) = \left[\binom{a + b - 1}{a - 1} + \binom{a + b - 1}{a}\right] c(A)\, c(B),$$

using $\sum_M c(M) = c(A)$ and $\sum_N c(N) = c(B)$ from part 1. By Pascal's rule the bracket is $\binom{a + b}{a}$. $\blacksquare$

*Uses.* [[grp.homs.maximal-normal-subgroup]], [[grp.homs.simple-abelian]], [[grp.order.product-of-coprime-lattices]], [[grp.series.length-additive]].
*Packaging.* Part 1 is a bijection; parts 2 and 3 are inductions (on $n$, on $l(A) + l(B)$) driven by part 1.

<!-- unit: kind=proof id=grp.series.counting-composition-series.proof-flags-and-shuffles of=grp.series.counting-composition-series check=attacked -->
**Proof B of parts 2 and 3: count all the series at once.**

*Idea.* Describe the set of all composition series in one stroke: for $C_p^n$ as a single orbit of the linear group, for $A \times B$ as shuffles of a series of $A$ with a series of $B$.

*Part 2.* As in Proof A, a composition series of $V = \mathbb{F}_p^n$ is a complete flag $0 = V_n < V_{n-1} < \cdots < V_0 = V$ with $\dim V_i = n - i$. The group $GL_n(\mathbb{F}_p)$ acts on complete flags by applying a matrix to every subspace. The action is transitive: for a flag, choose $v_1$ spanning $V_{n-1}$, then $v_2$ so that $v_1, v_2$ span $V_{n-2}$, and so on; the matrix with columns $v_1, \dots, v_n$ carries the standard flag, whose $i$-dimensional term is spanned by the first $i$ standard basis vectors $e_1, \dots, e_i$, to the given one. A matrix $g$ fixes the standard flag exactly when $g e_j$ lies in the span of $e_1, \dots, e_j$ for every $j$, that is, when $g$ is upper triangular. An invertible upper triangular matrix has $p - 1$ choices for each diagonal entry and $p$ for each of the $n(n-1)/2$ entries above the diagonal. By [[grp.actions.orbit-stabiliser]] and [[grp.linear.order-of-gl]], the number of complete flags is

$$\frac{|GL_n(\mathbb{F}_p)|}{(p-1)^n\, p^{n(n-1)/2}} = \frac{p^{n(n-1)/2} \prod_{i=1}^{n} (p^i - 1)}{(p-1)^n\, p^{n(n-1)/2}} = \prod_{i=1}^{n} \frac{p^i - 1}{p - 1} .$$

*Part 3.* Let $A \times B = G_0 > G_1 > \cdots > G_L = 1$ be a composition series, $L = l(A) + l(B)$. By [[grp.order.product-of-coprime-lattices]], $G_i = A_i \times B_i$ with $A_i \le A$, $B_i \le B$, and $A_{i+1} \trianglelefteq A_i$, $B_{i+1} \trianglelefteq B_i$ because $G_{i+1} \trianglelefteq G_i$. The factor $G_i / G_{i+1} \cong A_i / A_{i+1} \times B_i / B_{i+1}$ is simple, so exactly one of the two is trivial and the other simple. Call step $i$ an $A$-step if $A_{i+1} \ne A_i$. Deleting repetitions from $A_0 \ge A_1 \ge \cdots \ge A_L$ gives a composition series of $A$, which must have $l(A)$ steps, and likewise for $B$. So a composition series of $A \times B$ determines three things: a composition series of $A$, one of $B$, and the set of $l(A)$ positions, among the $L$ steps, at which $A$ moves. Conversely, any such triple gives a composition series: interleave the two series in the order the set prescribes, and take products. These maps are inverse, so $c(A \times B) = \binom{L}{l(A)} c(A) c(B)$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.linear.order-of-gl]], [[grp.order.product-of-coprime-lattices]].
*Packaging.* Direct: one orbit count and one explicit bijection.

**Comparing the two proofs.** Proof A is local: it only ever looks one step down, and part 1 works in every finite group, which is why it is the tool for $D_n$, $S_n \times C_2$ and every group in the exercises. Proof B is global and needs structure: a vector space with its linear group, or a lattice of subgroups that splits as a product. In return it shows more. For $C_p^n$ every composition series is carried to every other by an automorphism of the group, since $\mathrm{Aut}(C_p^n) = GL_n(\mathbb{F}_p)$; and Proof B is the case $q = p$ of [[grp.linear.flag-action]]. For $A \times B$ it lists the series: they are shuffles, and the binomial coefficient counts the ways to interleave. The two proofs of part 2 are the two standard ways to count flags, from the top by hyperplanes and all at once by a group action; counting from the bottom by lines is a third, with the same recursion as Proof A read upwards.

<!-- unit: kind=proof id=grp.series.unique-composition-series.proof-first-step-is-forced of=grp.series.unique-composition-series check=attacked -->
**Proof A of (a) $\Leftrightarrow$ (b): the first step is forced.**

*Idea.* By the recursion, $c(G)$ is a sum of positive numbers, one for each maximal normal subgroup; it is $1$ only if the sum has one term and that term is $1$.

If $G = 1$, both (a) and (b) hold. Let $G \ne 1$. By part 1 of [[grp.series.counting-composition-series]], $c(G) = \sum_M c(M)$ over the maximal normal subgroups $M$ of $G$. There is at least one $M$ ([[grp.series.maximal-normal-subgroup]]), and $c(M) \ge 1$ for each, since every finite group has a composition series. So $c(G) = 1$ exactly when there is one $M$ and $c(M) = 1$. That is (a) $\Leftrightarrow$ (b). Applying (b) to $M$, then to its unique maximal normal subgroup, and so on, gives the unwound form: the descent is forced at every step, and the forced descent is the composition series. Each of its terms other than $1$ therefore has exactly one maximal normal subgroup, the next term. $\blacksquare$

*Uses.* [[grp.series.counting-composition-series]], [[grp.series.maximal-normal-subgroup]].
*Packaging.* Direct; the unwinding is an induction on the order.

<!-- unit: kind=proof id=grp.series.unique-composition-series.proof-subnormal-subgroups-form-a-chain of=grp.series.unique-composition-series check=attacked -->
**Proof B of (a) $\Leftrightarrow$ (c): the subnormal subgroups form a chain.**

*Idea.* Every subnormal subgroup lies on some composition series; and if the subnormal subgroups form a chain, each of them is trapped between two consecutive terms of any composition series and must equal one of them.

*(a) $\Rightarrow$ (c).* By [[grp.series.composition-series-through-a-normal-subgroup]], every subnormal subgroup of $G$ is a term of some composition series. If there is only one composition series, every subnormal subgroup is one of its terms, and the terms form a chain.

*(c) $\Rightarrow$ (a).* Let $G = G_0 > G_1 > \cdots > G_n = 1$ be any composition series and $X$ any subnormal subgroup. We show that $X$ is a term. Let $i$ be the largest index with $X \le G_i$. If $i = n$, then $X = 1 = G_n$. Otherwise $X \not\le G_{i+1}$; but $X$ and $G_{i+1}$ are both subnormal (a term of a subnormal series is subnormal), so by (c) one contains the other, and $G_{i+1} < X \le G_i$. Now $X$ is subnormal in $G_i$, by part 2 of [[grp.series.subnormal-closure-properties]], and $G_{i+1}$, being normal in $G_i$, is normal in $X$. The image $X / G_{i+1}$ of $X$ in the simple group $G_i / G_{i+1}$ is subnormal there, by part 4 of the same theorem. A subnormal subgroup $Y$ of a simple group $S$ is $1$ or $S$: in a chain $Y = Y_d \trianglelefteq \cdots \trianglelefteq Y_1 \trianglelefteq S$, the term $Y_1$ is $1$ or $S$, and if it is $S$ the chain is one step shorter, so induction on $d$ applies. As $X \ne G_{i+1}$, the image is not trivial, so $X / G_{i+1} = G_i / G_{i+1}$ and $X = G_i$. So every subnormal subgroup is a term of every composition series; the terms are subnormal; so the set of terms of each composition series is exactly the set of subnormal subgroups. A strictly decreasing chain is determined by its set of terms, so there is only one composition series. $\blacksquare$

*Uses.* [[grp.series.composition-series-through-a-normal-subgroup]], [[grp.series.subnormal-closure-properties]].
*Packaging.* Direct in both directions; the lemma on simple groups is an induction on the length of a chain.

**Comparing the two proofs.** Proof A is a computation that a reader can run: find the maximal normal subgroups, and stop as soon as there are two. Proof B gives a description without choices: the series is unique exactly when the subnormal subgroups line up, and then the series is the list of all of them. From (c) one reads off at once that a group with a unique composition series has exactly one minimal normal subgroup and exactly one maximal normal subgroup (Exercise 7), and that every normal subgroup of it again has a unique composition series (Exercise 5). Proof A uses the count of [[grp.series.counting-composition-series]] and so finiteness throughout; Proof B uses finiteness only to know that composition series exist and that subnormal subgroups lie on them.

<!-- unit: kind=proof id=grp.series.groups-with-given-small-factors.proof-order-and-a-normal-subgroup-of-prime-index of=grp.series.groups-with-given-small-factors check=attacked -->
**Proof A: the factors fix the order, and the groups of that order are known.**

*Idea.* The composition factors determine the order of the group; turn the question into a list of groups of that order, and check that each has the right factors.

*Part 1.* If $G$ has composition factors $C_p, C_q$, then $|G| = pq$ by [[grp.series.order-from-factors]]. Conversely, let $|G| = pq$. By [[grp.sylow.order-pq]], $G$ has a normal subgroup $N$ of order $q$ (in the non-abelian case it is the unique Sylow $q$-subgroup; in the cyclic case every subgroup is normal), and $G > N > 1$ has factors $G/N$ of order $p$ and $N$ of order $q$, both of prime order and so simple. So the groups with factors $C_p, C_q$ are exactly the groups of order $pq$, and [[grp.sylow.order-pq]] lists them: $C_{pq}$ only when $p \nmid q - 1$, and $C_{pq}$ and one non-abelian group $C_q \rtimes C_p$ when $p \mid q - 1$.

*Part 2.* A group with factors $C_2, C_2, C_3$ has order $12$. Conversely, a group of order $12$ has a composition series whose factors are simple of order less than $60$, so abelian ([[grp.sylow.no-simple-below-60]]) and of prime order ([[grp.homs.simple-abelian]]), with product $12$ ([[grp.series.order-from-factors]]): they are $C_2, C_2, C_3$. The five groups of order $12$ are listed in [[grp.classification.order-12]]. $\blacksquare$

*Uses.* [[grp.series.order-from-factors]], [[grp.sylow.order-pq]], [[grp.sylow.no-simple-below-60]], [[grp.homs.simple-abelian]], [[grp.classification.order-12]].
*Packaging.* Direct; a reduction to a classification by order.

<!-- unit: kind=proof id=grp.series.groups-with-given-small-factors.proof-act-on-the-bottom-term of=grp.series.groups-with-given-small-factors check=attacked -->
**Proof B of part 1: let the group act on the bottom term of a composition series.**

*Idea.* The bottom term $N$ of a composition series $G > N > 1$ is a normal subgroup of prime order, and $G$ acts on it by conjugation through the small group $\mathrm{Aut}(N)$. If $|N| = p$ the action is forced to be trivial; if $|N| = q$ it is a choice of an element of order dividing $p$ in $\mathrm{Aut}(C_q)$.

Let $G$ have a composition series $G > N > 1$ with factors $C_p$ and $C_q$ in some order, so $|G| = pq$ ([[grp.series.order-from-factors]]) and $N$ is normal of order $p$ or $q$. Conjugation gives a homomorphism $G \to \mathrm{Aut}(N)$ with kernel the centraliser $C_G(N)$ ([[grp.homs.n-over-c]]), and $\mathrm{Aut}(N)$ has order $|N| - 1$ ([[grp.homs.aut-of-cyclic]]).

*Case $|N| = p$.* The order of $G / C_G(N)$ divides $|G| = pq$ and $|\mathrm{Aut}(N)| = p - 1$. It is prime to $p$, and $q$ does not divide $p - 1$ because $0 < p - 1 < q$. So $G / C_G(N)$ is trivial and $N$ lies in the centre $Z(G)$. Then $G / Z(G)$ is a quotient of $G / N$, which has prime order $q$ and so is cyclic; so $G / Z(G)$ is cyclic, and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). An abelian group of order $pq$ contains elements $a$ of order $p$ and $b$ of order $q$. For $a$ take a generator of $N$. For $b$, take any $g \notin N$: its image in $G/N$ has order $q$, so $q$ divides the order of $g$, which divides $pq$; so $g$ has order $q$ or $pq$, and $b = g$ or $b = g^p$ has order $q$. As $a$ and $b$ commute and have coprime orders, $ab$ has order $pq$, so $G \cong C_{pq}$.

*Case $|N| = q$.* Take $g \notin N$. Its image in $G/N \cong C_p$ has order $p$, so $p$ divides the order of $g$, and some power $x$ of $g$ has order exactly $p$. Let $P = \langle x \rangle$. Then $P \cap N = 1$, because the orders $p$ and $q$ are coprime, and $|PN| = pq$, so $G = N \rtimes P$ internally ([[grp.products.internal-semidirect-product]]). Write $N = \langle a \rangle$. Conjugation by $x$ is an automorphism of $N$, so $x a x^{-1} = a^r$ for some $r$ prime to $q$ ([[grp.homs.aut-of-cyclic]]), and $x^p = e$ gives $r^p \equiv 1 \pmod q$. If $r \equiv 1$, then $x$ and $a$ commute, $G$ is abelian, and $G \cong C_{pq}$ as before. Otherwise $r$ has order $p$ in the group of units modulo $q$, which has order $q - 1$, so $p \mid q - 1$, and $G$ is not abelian. The units modulo $q$ form a cyclic group of order $q - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]); fix once and for all a unit $r_0$ of order $p$ in it, the one chosen in *Existence* below. A cyclic group has exactly one subgroup of order $p$, so $r_0 \equiv r^k \pmod q$ for some $k$ with $p \nmid k$, and $x' = x^k$, which again has order $p$ and lies outside $N$, has $x' a x'^{-1} = a^{r^k} = a^{r_0}$. Replacing $x$ by $x'$, every non-abelian $G$ in this case has generators $a$, $x'$ with $a^q = x'^p = e$ and $x' a x'^{-1} = a^{r_0}$, and its elements are the $a^i x'^j$ with $0 \le i < q$, $0 \le j < p$, multiplied by these rules. So any two such groups are isomorphic.

*Existence.* $C_{pq}$ exists for all $p$ and $q$. Now let $p \mid q - 1$. The units modulo $q$ form a cyclic group of order $q - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]); if $u$ generates it, $r_0 = u^{(q-1)/p}$ has order $p$. On $C_q = \langle a \rangle$ the map $a^i \mapsto a^{i r_0}$ is an automorphism ([[grp.homs.aut-of-cyclic]]) of order $p$, since $r_0$ has order $p$ modulo $q$. Let a generator of $C_p$ act by it; the semidirect product $C_q \rtimes C_p$ so built ([[grp.products.semidirect-product]]) has order $pq$, contains $C_q$ as a normal subgroup with quotient $C_p$, and is not abelian, because the generator of $C_p$ sends $a$ to $a^{r_0} \ne a$, as $r_0 \not\equiv 1 \pmod q$. So when $p \mid q - 1$ there is exactly one non-abelian group in the list, and when $p \nmid q - 1$ there is none, since then the case $r \not\equiv 1$ cannot occur. Finally $C_{pq}$ and this group both have the factors $C_p, C_q$: each has a normal subgroup of order $q$ with quotient of order $p$. $\blacksquare$

*Uses.* [[grp.series.order-from-factors]], [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.products.internal-semidirect-product]], [[grp.products.semidirect-product]], [[grp.abelian.finite-subgroup-of-field-cyclic]].
*Packaging.* Direct, by cases on the order of the bottom term.

**Comparing the two proofs.** Proof A hands the work to the classification of groups of order $pq$, which is usually proved with Sylow's theorems; it is short, and it covers part 2 as well, but only because the groups of order $12$ have been listed elsewhere. Proof B uses no Sylow theorem: the composition series supplies the normal subgroup of prime order that Sylow's theorems would otherwise be needed for. Its move, letting $G$ act on a normal subgroup and bounding the image by $|\mathrm{Aut}(N)|$, is the move that settles the factors $C_p, C_p$ (Exercise 8) and $A_5, A_5$ (Exercise 14). What it shows that Proof A hides is where the second group comes from: the bottom factor must be $C_q$, and the top factor $C_p$ must act on it through the $p$-part of $\mathrm{Aut}(C_q)$. In the non-abelian group the factors can be stacked only one way, $C_p$ above $C_q$, as in $S_3$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-flags-in-c2-cubed check=attacked,script -->
**Example (the $21$ composition series of $C_2 \times C_2 \times C_2$).** Write $V = C_2^3$ additively, a vector space of dimension $3$ over $\mathbb{F}_2$. Its subgroups of order $2$ are the lines $\lbrace 0, v \rbrace$, one for each of the $7$ non-zero vectors $v$; its subgroups of order $4$ are the planes, the kernels of the $7$ non-zero linear maps $V \to \mathbb{F}_2$. Each plane contains $3$ non-zero vectors, so $3$ lines. Each line lies in $3$ planes: the linear maps vanishing on a fixed $v \ne 0$ form a space of dimension $2$, with $3$ non-zero elements. A composition series is $V > P > L > 0$ with $P$ a plane and $L$ a line inside it, so there are $7 \times 3 = 21$, as part 2 of [[grp.series.counting-composition-series]] gives: $1 \cdot 3 \cdot 7 = 21$. Proof B there gives the same number as $|GL_3(\mathbb{F}_2)| / 8 = 168 / 8$, the order of the linear group divided by that of its triangular subgroup.

The $7$ lines and $7$ planes are the points and lines of the Fano plane, with a point on a line when the line of $V$ lies in the plane of $V$; the $21$ composition series are the $21$ pairs (point, line through it). All $21$ have the factors $C_2, C_2, C_2$, and the automorphisms of $V$, the $168$ invertible matrices, carry any one of them to any other.

<!-- unit: kind=example id=grp.series.eg-three-groups-with-factors-c2-and-a5 check=attacked,script -->
**Example (three groups with the factors $C_2$ and $A_5$, and where the $C_2$ sits).** Each of the following has order $120$ and the composition factors $C_2$ and $A_5$ ([[x.grp.series.jordan-holder.05]]).

- $A_5 \times C_2$. Its normal subgroups are $1$, $1 \times C_2$, $A_5 \times 1$ and the whole group ([[grp.series.eg-composition-factors-of-standard-groups]]), so it has two composition series, $A_5 \times C_2 > A_5 \times 1 > 1$ and $A_5 \times C_2 > 1 \times C_2 > 1$. The factor $C_2$ is a direct factor: it can be put at the top or at the bottom.
- $S_5$. One composition series, $S_5 > A_5 > 1$ ([[grp.series.eg-s5]]). The $C_2$ is only at the top: $S_5$ has the quotient $C_2$ but no normal subgroup of order $2$, since its centre is trivial.
- $SL_2(\mathbb{F}_5)$, the $2 \times 2$ matrices of determinant $1$ over $\mathbb{F}_5$. Its centre is $Z = \lbrace \pm I \rbrace$. A central matrix $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ commutes with the two matrices $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ of determinant $1$; multiplying out, the first gives $c = 0$ and $a = d$, the second $b = 0$ and $a = d$, so $g = aI$ is scalar. The scalar matrices $aI$ of determinant $a^2 = 1$ are $\pm I$, as $\mathbb{F}_5$ is a field, and they are central. So $SL_2(\mathbb{F}_5)/Z$ is the quotient of $SL_2(\mathbb{F}_5)$ by its scalar matrices, which is $PSL_2(\mathbb{F}_5)$, and it is simple of order $60$ ([[grp.linear.psl-simple]]), so isomorphic to $A_5$ ([[grp.sylow.simple-of-order-60]]). So $SL_2(\mathbb{F}_5) > Z > 1$ is a composition series, with factors $A_5$ and $C_2$. It is the only one. First find the normal subgroups. Let $N$ be a normal subgroup. Its image $NZ/Z$ is normal in the simple group $SL_2(\mathbb{F}_5)/Z$, so $NZ = Z$ or $NZ = SL_2(\mathbb{F}_5)$. In the first case $N \le Z$, so $N$ is $1$ or $Z$. In the second, if $N$ did not contain $Z$ then $N \cap Z = 1$, $|N| = 60$, and the group would be the internal direct product $N \times Z$ with $N \cong NZ/Z$ simple of order $60$; $N$ would contain elements of order $2$ (its order is even), and with $-I$ the group would have more than one element of order $2$. But $-I$ is its only element of order $2$ ([[x.grp.series.jordan-holder.05]]). So $N \supseteq Z$ and $N$ is the whole group. The normal subgroups are $1$, $Z$ and the whole group. Now the second term of any composition series is a maximal normal subgroup ([[grp.homs.maximal-normal-subgroup]]); $1$ is not one, since $Z$ is a normal subgroup other than $1$ and the whole group; so the second term is $Z$, and as $Z$ has order $2$ the series ends $Z > 1$. So $SL_2(\mathbb{F}_5) > Z > 1$ is the only composition series, and the $C_2$ is only at the bottom.

So the same two factors are stacked in three ways: side by side, $C_2$ on top, $C_2$ underneath. The groups are pairwise non-isomorphic: $A_5 \times C_2$ has $31$ elements of order $2$, $S_5$ has $25$ and a trivial centre, $SL_2(\mathbb{F}_5)$ has one element of order $2$. And their numbers of composition series, $2$, $1$, $1$, show again that the factors do not fix that number. Which simple quotients a group has, and which normal subgroups of prime order, is information about the group that the multiset of factors does not carry.

<!-- unit: kind=false-statement id=grp.series.false-sn-an-is-always-a-composition-series check=attacked,script -->
**False: "for every $n \ge 2$, $S_n > A_n > 1$ is a composition series of $S_n$."**

*Why it is tempting.* It holds for $n = 3$ and for every $n \ge 5$ ([[grp.series.composition-factors-of-symmetric-groups]]), and $S_n / A_n \cong C_2$ is simple for every $n \ge 2$.

*Witness.* $n = 4$: $A_4$ is not simple, since $V_4$ is a normal subgroup of it other than $1$ and $A_4$. The degenerate case $n = 2$ fails too: $A_2 = 1$, so the chain is $S_2 \ge 1 \ge 1$, which has a repeated term and a trivial factor. The statement holds exactly for $n = 3$ and $n \ge 5$.

*Where the argument fails.* The top factor is always simple; the bottom factor is $A_n$ itself, and $A_n$ is simple only for $n = 3$ and $n \ge 5$. For $n = 4$ the series must be refined through $V_4$ and a subgroup of order $2$, which gives the three composition series of $S_4$.

<!-- unit: kind=false-statement id=grp.series.false-same-order-same-composition-factors check=attacked -->
**False: "two finite groups of the same order have the same composition factors."**

*Why it is tempting.* It is true for abelian groups, for groups built from abelian pieces ([[grp.series.composition-factors-of-abelian-and-dihedral-groups]]), and for every pair of groups of order less than $60$.

*Witness.* $C_{60}$, with factors $C_2, C_2, C_3, C_5$, and $A_5$, with the single factor $A_5$ ([[grp.series.eg-c60-and-a5]]). Order $60$ is the least possible. In a group of order less than $60$ every composition factor is a simple group of order less than $60$, hence abelian ([[grp.sylow.no-simple-below-60]]) and of prime order ([[grp.homs.simple-abelian]]); the primes multiply to the order of the group ([[grp.series.order-from-factors]]), so they are its prime factors and the factors depend only on the order. At order $60$ itself, $A_5$ is the only exception: a group of order $60$ that is not simple has a normal subgroup $N \ne 1, G$, and $N$ and $G/N$ have order less than $60$, so by [[grp.series.length-additive]] all its factors have prime order. That $A_5$ is the only simple group of order $60$ is [[grp.sylow.simple-of-order-60]].

*Where the argument fails.* The order of a group is the product of the orders of its factors, and a non-abelian simple factor contributes several primes at once. Even the order and the composition length together do not fix the factors: $A_8$ and $PSL_3(\mathbb{F}_4)$ are simple, of the same order $20160$, and not isomorphic, since $A_8$ contains the element $(1\,2\,3)(4\,5\,6\,7\,8)$ of order $15$ and $PSL_3(\mathbb{F}_4)$ has no element of order $15$. That fact belongs to the cluster on linear groups and is neither proved nor checked here.

<!-- unit: kind=false-statement id=grp.series.false-unique-composition-series-implies-cyclic check=attacked,script -->
**False: "a finite group with only one composition series is cyclic."**

*Why it is tempting.* For abelian groups it is true, and the first examples are $C_{p^a}$. Indeed, if an abelian group $G$ has one composition series then, by (c) of [[grp.series.unique-composition-series]], its subgroups, which are all normal and so subnormal, form a chain; take $g$ of largest order; for every $h$ the subgroups $\langle g \rangle$ and $\langle h \rangle$ are comparable, and $\langle g \rangle < \langle h \rangle$ would make $h$ of larger order, so $h \in \langle g \rangle$ and $G = \langle g \rangle$. A cyclic group of order divisible by two primes $p \ne q$ has subgroups of orders $p$ and $q$, neither inside the other, so $G \cong C_{p^a}$.

*Witness.* $S_3$, whose only composition series is $S_3 > A_3 > 1$ ([[grp.series.eg-s3-a4-s4]]). Order $6$ is the least possible: the groups of order less than $6$ are $1$, $C_2$, $C_3$, $C_4$, $V_4$ and $C_5$ ([[grp.classification.order-up-to-7]]), and the only one that is not cyclic, $V_4$, has three composition series. This is [[x.grp.series.composition-series.07]] (b).

*Where the argument fails.* The criterion (b) of [[grp.series.unique-composition-series]] asks for one maximal normal subgroup at each step, a condition on normal subgroups only. The three subgroups of order $2$ of $S_3$ are not subnormal, so they do not spoil the chain of (c). For abelian groups every subgroup is subnormal, and the chain condition then reaches all subgroups.

<!-- unit: kind=false-statement id=grp.series.false-same-factors-same-number-of-series check=attacked,script -->
**False: "two groups with the same composition factors have the same number of composition series."**

*Why it is tempting.* The factors determine the order and the length, and for cyclic groups they determine the number: it is the number of orderings of the factors ([[grp.series.composition-series-of-cyclic-groups]]).

*Witness.* $C_4$ has one composition series and $V_4$ has three, both with factors $C_2, C_2$ ([[x.grp.series.jordan-holder.11]] (b)). Order $4$ is the least: groups with the same factors have the same order, and for each of the orders $1$, $2$, $3$ there is only one group. With factors $C_2, C_2, C_3$: $C_{12}$ has three, $D_6$ has four, $\mathrm{Dic}_3$ has two and $C_6 \times C_2$ has nine (Exercise 3). The converse fails as well: equal factors and equal numbers of series do not make two groups isomorphic ([[grp.series.pair-s4-and-sl2-f3]]).

*Where the argument fails.* By [[grp.series.counting-composition-series]], the number is a sum over the maximal normal subgroups, and how many of these a group has, and what they look like, is decided by its lattice of normal subgroups, which the factors do not record.

<!-- unit: kind=false-statement id=grp.series.false-count-multiplies-over-direct-products check=attacked,script -->
**False: "for all finite groups $A$ and $B$, $c(A \times B) = \binom{l(A) + l(B)}{l(A)} c(A)\, c(B)$"** (the hypothesis $\gcd(|A|, |B|) = 1$ of part 3 of [[grp.series.counting-composition-series]], dropped).

*Why it is tempting.* Taking a composition series of $A$ and one of $B$ and interleaving them always gives a composition series of $A \times B$, and the count of interleavings is the binomial coefficient.

*Witness.* $A = B = C_2$: the formula gives $\binom{2}{1} \cdot 1 \cdot 1 = 2$, and $V_4 = C_2 \times C_2$ has three composition series. Order $4$ is the least possible: if $A$ or $B$ is trivial the formula holds, and the least order of a product of two non-trivial groups whose orders are not coprime is $2 \cdot 2$. Larger witnesses: $S_3 \times C_2 \cong D_6$, where the formula gives $3$ and the true number is $4$; and $S_3 \times S_3$, where the formula gives $\binom{4}{2} = 6$ and the true number is $14$.

*Where the argument fails.* The interleavings are composition series, but they need not be all of them, because a subgroup of $A \times B$ need not be a product $H \times K$. In $V_4$ the third series passes through the diagonal $\lbrace (0, 0), (1, 1) \rbrace$. In $S_3 \times S_3$ the maximal normal subgroups are $A_3 \times S_3$ and $S_3 \times A_3$, which the interleavings use, and the subgroup of pairs $(\sigma, \tau)$ of equal sign, which they miss; the three carry $5$, $5$ and $4$ composition series.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Give the composition factors, with multiplicity, and the composition length of each group.

(a) $\mathrm{Dic}_3$, the group of order $12$ generated by $a$ of order $6$ and $x$ with $x^2 = a^3$ and $x a x^{-1} = a^{-1}$.
(b) $GL_2(\mathbb{F}_2)$, the invertible $2 \times 2$ matrices over the field with two elements.
(c) $S_4 \times C_2$.
(d) $A_5 \times S_3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_2, C_2, C_3$; length $3$. (b) $C_2, C_3$; length $2$. (c) $C_2, C_2, C_2, C_2, C_3$; length $5$. (d) $A_5, C_2, C_3$; length $3$.

(a) $\langle a \rangle$ has index $2$, so it is normal, and $\mathrm{Dic}_3 \ge \langle a \rangle \ge 1$ has the abelian factors $C_2$ and $C_6$. By [[grp.series.composition-factors-of-abelian-and-dihedral-groups]] the factors are one $C_p$ for each prime factor of $12 = 2 \cdot 2 \cdot 3$.

(b) The first column of an invertible matrix is any of the $3$ non-zero vectors and the second any of the $2$ vectors off the line through the first, so the order is $6$ ([[grp.linear.order-of-gl]]). A group of order $6$ has a composition series whose factors have prime order (they are simple of order less than $60$) with product $6$: $C_2, C_3$. The group acts faithfully on its three non-zero vectors, and is isomorphic to $S_3$.

(c) By [[grp.series.composition-factors-of-products]], the factors of $S_4$, which are $C_2, C_3, C_2, C_2$ ([[grp.series.composition-factors-of-symmetric-groups]]), and one more $C_2$.

(d) The factor $A_5$ of $A_5$ and the factors $C_2, C_3$ of $S_3$. The order $360 = 2^3 \cdot 3^2 \cdot 5$ has six prime factors with multiplicity, and the length is only $3$.

**Techniques.** None from the registry. Each part reads the factors off a normal subgroup and its quotient, or off a direct product.

**Where else.** [[x.grp.series.jordan-holder.01]] does the same for $Q_8$, $A_4 \times C_2$, $S_3 \times S_3$ and $D_{15}$; [[x.grp.series.jordan-holder.10]] compares the length with the number of prime factors of the order.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Let $\mathbb{F}_4$ be the field with four elements and $G = GL_2(\mathbb{F}_4)$. Find $|G|$, the order of the centre $Z(G)$, the composition factors of $G$ with multiplicity, its composition length, and the number of its composition series.

<details>
<summary>Solution</summary>

**Answer.** $|G| = 180$; $|Z(G)| = 3$; factors $C_3$ and $A_5$; length $2$; two composition series.

*Order.* $(4^2 - 1)(4^2 - 4) = 15 \cdot 12 = 180$ ([[grp.linear.order-of-gl]]).

*Centre.* The central matrices are the scalar matrices $cI$ with $c \in \mathbb{F}_4^\times$ ([[grp.linear.centre-of-gl]]), so $|Z| = 3$.

*Two normal subgroups.* The determinant is a homomorphism onto $\mathbb{F}_4^\times$, of order $3$; its kernel $SL = SL_2(\mathbb{F}_4)$ is normal of order $60$. $\det(cI) = c^2$, and $c^2 = 1$ with $c^3 = 1$ forces $c = c^3 / c^2 = 1$, so $Z \cap SL = 1$. Both are normal, they meet only in the identity, and $|SL| \cdot |Z| = 180$, so $G$ is the internal direct product $SL \times Z$. The same computation shows that the only scalar matrix in $SL$ is $I$. A matrix commuting with every element of $SL$ commutes with $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, both of determinant $1$, and so is scalar, by the computation in [[grp.series.eg-three-groups-with-factors-c2-and-a5]], which holds over any field. So the centre of $SL$ is trivial, and $PSL_2(\mathbb{F}_4)$, the quotient of $SL$ by its scalar matrices, is $SL$ itself. It is simple ([[grp.linear.psl-simple]]; $q = 4$ is not one of the two exceptions), of order $60$, so isomorphic to $A_5$ ([[grp.sylow.simple-of-order-60]]).

*Factors.* By [[grp.series.composition-factors-of-products]], those of $SL$ and of $Z$: $A_5$ and $C_3$. The length is $2$, against five prime factors of $180$.

*Number of series.* A maximal normal subgroup $M$ has $G/M$ simple, and $G/M$ is the top factor of a composition series, so $C_3$ or $A_5$. If $G/M \cong C_3$, then $G/M$ is abelian, so $M$ contains every commutator; the commutators of elements of $SL$ generate a normal subgroup of the simple non-abelian group $SL$ other than $1$, so all of $SL$; so $M \supseteq SL$, and $M = SL$ by orders. If $G/M \cong A_5$, then $|M| = 3$. $M \cap SL$ is normal in the simple group $SL$ and has order at most $3$, so it is $1$. For $m \in M$ and $y \in SL$ the commutator $m y m^{-1} y^{-1}$ lies in both $M$ and $SL$, both normal, so it is $e$: $M$ centralises $SL$, and as $G = SL \times Z$ with $Z$ central, $M$ is central. So $M \le Z$ and $M = Z$. The two maximal normal subgroups $SL$ and $Z$ are simple, so each has one composition series, and $c(G) = 1 + 1 = 2$: the series $G > SL > 1$ and $G > Z > 1$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]] for $M \le C_G(SL)$.

**Where else.** The decomposition $GL_2(\mathbb{F}_4) \cong A_5 \times C_3$ is planned as an example in the cluster on linear groups; the same commutator argument finds the maximal normal subgroups of $S_n \times C_2$ in Exercise 13 and, in the comparison after the two proofs of [[grp.series.composition-factors-of-symmetric-groups]], shows that a normal subgroup of prime order meeting a simple normal subgroup only in the identity commutes with it. Part 3 of [[grp.series.counting-composition-series]] does not apply, since $3$ divides $60$; the answer agrees with it all the same.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** (a) For each of the five groups of order $8$ ($C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$, $Q_8$) and the five groups of order $12$ ($C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$, $\mathrm{Dic}_3$), give the number of composition series. Which of the ten have exactly one?
(b) For each group of order $12$, how many of its composition series are normal series, that is, have every term normal in the whole group?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_8$: $1$; $C_4 \times C_2$: $5$; $C_2^3$: $21$; $D_4$: $7$; $Q_8$: $3$; $C_{12}$: $3$; $C_6 \times C_2$: $9$; $A_4$: $3$; $D_6$: $4$; $\mathrm{Dic}_3$: $2$. Only $C_8$ has exactly one. (b) $C_{12}$: all $3$; $C_6 \times C_2$: all $9$; $A_4$: none of its $3$; $D_6$: all $4$; $\mathrm{Dic}_3$: both.

(a) $C_8$ and $C_{12}$: by [[grp.series.composition-series-of-cyclic-groups]], $1$ and $3!/2! = 3$. $C_2^3$: $21$ ([[grp.series.eg-flags-in-c2-cubed]]). $D_4$: $7$ ([[grp.series.pair-c12-and-d4]]); $Q_8$: $3$; $D_6$: $4$ ([[x.grp.series.composition-series.02]]). $A_4$: $3$ ([[grp.series.eg-s3-a4-s4]]).

$C_4 \times C_2$: it is an abelian group of order $8$, so its maximal normal subgroups are its subgroups of index $2$. Written additively these are $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$, both cyclic of order $4$, and $\lbrace (0, 0), (2, 0), (0, 1), (2, 1) \rbrace \cong V_4$: a subgroup of index $2$ contains all doubles, so it contains $(2, 0)$, and it corresponds to one of the three subgroups of order $2$ of the quotient by $\langle (2, 0) \rangle$, which is $C_2 \times C_2$. So $c = 1 + 1 + 3 = 5$ by [[grp.series.counting-composition-series]].

$C_6 \times C_2 \cong V_4 \times C_3$, a product of groups of coprime orders, so by part 3 of [[grp.series.counting-composition-series]], $c = \binom{3}{1} \cdot 3 \cdot 1 = 9$.

$\mathrm{Dic}_3$, with $a$ and $x$ as in Exercise 1: a maximal normal subgroup has quotient of prime order, $2$ or $3$. A subgroup of index $2$ contains all squares, among them $a^2$ (of order $3$) and $x^2 = a^3$, so it contains $\langle a^2, a^3 \rangle = \langle a \rangle$ and equals it. A normal subgroup of index $3$ would have order $4$. The six elements outside $\langle a \rangle$ all have square $a^3$: from $x a x^{-1} = a^{-1}$, $(a^i x)^2 = a^i (x a^i x^{-1}) x^2 = a^i a^{-i} a^3 = a^3$. So $a^3$ is the only element of order $2$, a subgroup of order $4$ is cyclic, $\langle a^i x \rangle = \lbrace e, a^i x, a^3, a^{i+3} x \rbrace$, and conjugating by $a$ gives $a (a^i x) a^{-1} = a^{i+2} x$, which is not in it. So $\langle a \rangle \cong C_6$ is the only maximal normal subgroup, and $c = c(C_6) = 2$.

(b) In an abelian group every subgroup is normal. In $A_4$ every composition series passes through a subgroup of order $2$ of $V_4$, and none is normal: conjugation by a $3$-cycle permutes the three double transpositions cyclically. In $D_6 = \langle r, s \rangle$ the four series are

$$D_6 > \langle r \rangle > \langle r^2 \rangle > 1, \quad D_6 > \langle r \rangle > \langle r^3 \rangle > 1, \quad D_6 > \langle r^2, s \rangle > \langle r^2 \rangle > 1, \quad D_6 > \langle r^2, rs \rangle > \langle r^2 \rangle > 1,$$

and every term is normal: the subgroups of the rotations are normal because conjugation sends $r^k$ to $r^{\pm k}$, and the other terms have index $2$. In $\mathrm{Dic}_3$ the two series are $\mathrm{Dic}_3 > \langle a \rangle > \langle a^2 \rangle > 1$ and $\mathrm{Dic}_3 > \langle a \rangle > \langle a^3 \rangle > 1$; the subgroups of $\langle a \rangle$ are normal because conjugation sends $a^k$ to $a^{\pm k}$.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]]: every count goes through the maximal normal subgroups.

**Where else.** [[grp.series.false-same-factors-same-number-of-series]] uses these numbers; part (b) shows that whether a composition series can be chosen with all terms normal in $G$ is another thing the factors do not decide, a theme of [[grp.series.chief-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.04 form=prove marking=judged level=3 check=attacked -->
**Exercise 4.** Let $p$ be a prime. Prove that $C_{p^2} \times C_p$ has exactly $2p + 1$ composition series.

<details>
<summary>Solution</summary>

Write $G = C_{p^2} \times C_p$ additively, $C_{p^2} = \mathbb{Z}/p^2$ and $C_p = \mathbb{Z}/p$. It is abelian of order $p^3$, so its maximal normal subgroups are its subgroups $M$ of index $p$ ([[grp.homs.simple-abelian]]).

*There are $p + 1$ of them.* If $[G : M] = p$ then $p (x + M) = M$ for every $x$, so $px \in M$: $M$ contains $pG = \lbrace px : x \in G \rbrace = \langle (p, 0) \rangle$, of order $p$. By the correspondence theorem, subgroups of index $p$ containing $pG$ correspond to subgroups of index $p$ of $G / pG$. This quotient has order $p^2$ and is $C_p \times C_p$: the map $\mathbb{Z}/p \times \mathbb{Z}/p \to G/pG$ sending $(i, j)$ to the coset of $(i, j)$ is well defined, because changing $i$ or $j$ by a multiple of $p$ changes $(i, j)$ by an element of $pG$; it is a homomorphism; it is onto, because for $(u, v) \in G$ with $0 \le u < p^2$, writing $u = u_0 + pu_1$ with $0 \le u_0 < p$, the coset of $(u, v)$ is the image of $(u_0, v)$, as $(pu_1, 0) \in \langle (p, 0) \rangle = pG$; and both groups have order $p^2$, so it is an isomorphism. $C_p \times C_p$ has $p + 1$ subgroups of order $p$, that is of index $p$ ([[grp.products.subgroups-of-cp-squared]]).

*What they are.* Let $\Omega = \lbrace x : px = 0 \rbrace = \lbrace (pa, b) \rbrace$, a subgroup of order $p^2$ isomorphic to $C_p \times C_p$. It has index $p$, so it is one of the $M$. Every other $M$ has order $p^2$ and is not contained in $\Omega$ (it is a different subgroup of the same order), so it contains an element $x$ with $px \ne 0$, of order $p^2$: $M = \langle x \rangle \cong C_{p^2}$.

*The count.* By part 1 of [[grp.series.counting-composition-series]], $c(G) = c(\Omega) + p \cdot c(C_{p^2}) = (p + 1) + p \cdot 1 = 2p + 1$, using $c(C_p \times C_p) = p + 1$ (part 2) and $c(C_{p^2}) = 1$ ([[grp.series.composition-series-of-cyclic-groups]]). $\blacksquare$

For $p = 2$ this is the $5$ of $C_4 \times C_2$ in Exercise 3.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]]; [[tech.lift-from-a-quotient]] to find the subgroups of index $p$ as preimages from $G / pG$.

**Where else.** The same sum over hyperplanes is Proof A of part 2 of [[grp.series.counting-composition-series]]; counting the subgroups of index $p$ of a $p$-group through its quotient of exponent $p$ is the idea of [[grp.pgroups.burnside-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** True or false? Only the four verdicts are marked; the solution gives a proof or a witness for each.

(a) If every composition factor of a finite group $G$ has prime order, then $G$ has a subgroup of every order dividing $|G|$.
(b) If $H$ is a subgroup of a finite group $G$, then $c(H) \le c(G)$.
(c) If a finite group $G$ has exactly one composition series and $N \trianglelefteq G$, then $N$ has exactly one composition series.
(d) If $G$ and $H$ are non-trivial finite groups, then $G \times H$ has at least two composition series.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) True.

(a) $A_4$ has the factors $C_3, C_2, C_2$, all of prime order, and no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]).

(b) $D_4$ is a subgroup of $S_4$, for instance $\langle (1\,2\,3\,4), (2\,4) \rangle$, the symmetries of a square with corners $1, 2, 3, 4$. $c(D_4) = 7$ and $c(S_4) = 3$. For a normal subgroup the inequality is true (Exercise 11), and so, step by step, for a subnormal one; $D_4$ is not subnormal in $S_4$.

(c) Every subnormal subgroup of $N$ is subnormal in $G$, by transitivity ([[grp.series.subnormal-closure-properties]], part 1, with $N \trianglelefteq G$). By (c) of [[grp.series.unique-composition-series]] the subnormal subgroups of $G$ form a chain, so those of $N$ do, and by the same theorem $N$ has exactly one composition series.

(d) Let $M$ be a maximal normal subgroup of $G$ and $K$ one of $H$; they exist because $G$ and $H$ are finite and non-trivial. Then $M \times H$ and $G \times K$ are normal in $G \times H$ with simple quotients $G/M$ and $H/K$, so both are maximal normal subgroups. They are different, since $M \times H$ does not contain $G \times 1$. By part 1 of [[grp.series.counting-composition-series]], $c(G \times H) \ge 2$.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (b).

**Where else.** (a) is why the converse of Lagrange's theorem needs more than solvability ([[grp.abelian.clt-groups]]); (c) and (d) together show that no direct product of two non-trivial groups is a normal subgroup of a group with a unique composition series.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) Find two non-isomorphic groups with the same composition factors and the same number of composition series, of the least possible order.
(b) Find a non-abelian group with exactly one composition series, of length $3$, of the least possible order.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{12}$ and $A_4$, of order $12$, each with three composition series. (b) $D_9$, of order $18$.

(a) Groups with the same factors have the same order ([[grp.series.order-from-factors]]), so compare the groups of each order ([[grp.classification.order-up-to-15]]). Orders $1, 2, 3, 5, 7, 11$ have one group each. Order $4$: $C_4$ has $1$, $V_4$ has $3$. Order $6$: $C_6$ has $2$, $S_3$ has $1$. Order $8$: $1, 5, 21, 7, 3$ (Exercise 3), all different. Order $9$: $C_9$ has $1$, $C_3 \times C_3$ has $4$ (part 2 of [[grp.series.counting-composition-series]]). Order $10$: $C_{10}$ has $2$, and $D_5$ has $1$, since its only maximal normal subgroup is its rotation subgroup (Exercise 12). Order $12$: $3, 9, 3, 4, 2$ (Exercise 3), and $C_{12}$ and $A_4$ share the number $3$. They are not isomorphic, one being abelian. They also differ in what the series look like: the three series of $C_{12}$ put $C_3$ at each of the three places, and all three series of $A_4$ put it on top.

(b) A group of order less than $60$ has all its composition factors of prime order, so its length is the number of prime factors of its order with multiplicity. Length $3$ and order less than $18$ leave orders $8$ and $12$. Their non-abelian groups are $D_4$, $Q_8$, $A_4$, $D_6$ and $\mathrm{Dic}_3$, with $7, 3, 3, 4, 2$ composition series (Exercise 3). So the order is at least $18$. In $D_9 = \langle r, s \rangle$ every quotient by a maximal normal subgroup $M$ has prime order, so it is abelian and $M$ contains the commutator $r s r^{-1} s^{-1} = r^2$; as $9$ is odd, $\langle r^2 \rangle = \langle r \rangle$, which has index $2$. So $\langle r \rangle \cong C_9$ is the only maximal normal subgroup, and $C_9$ has one composition series. $D_9 > \langle r \rangle > \langle r^3 \rangle > 1$ is the only composition series of $D_9$. The other non-abelian groups of order $18$, $C_3 \times S_3$ and the group $(C_3 \times C_3) \rtimes C_2$ in which the involution inverts every element ([[grp.classification.order-18]]), have $5$ and $4$; another example is the group $C_5 \rtimes C_4$ of order $20$, in which a generator of $C_4$ acts on $C_5$ by an automorphism of order $4$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.series.pair-s4-and-sl2-f3]] is a pair of the kind asked for in (a), of order $24$; (b) is the non-abelian side of [[grp.series.false-unique-composition-series-implies-cyclic]], one step longer than $S_3$.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $G$ be a non-trivial finite group with exactly one composition series.

(a) Prove that $G$ has exactly one maximal normal subgroup and exactly one minimal normal subgroup.
(b) Show by an example that a finite group with exactly one maximal normal subgroup and exactly one minimal normal subgroup may have more than one composition series.

<details>
<summary>Solution</summary>

(a) *Maximal.* This is (b) of [[grp.series.unique-composition-series]].

*Minimal.* A minimal normal subgroup is a normal subgroup $N \ne 1$ containing no normal subgroup of $G$ other than $1$ and $N$. There is at least one, since $G \ne 1$ is finite: take a normal subgroup $N \ne 1$ of least order. Let $N$ and $N'$ be minimal normal. Both are normal, so subnormal, and by (c) of [[grp.series.unique-composition-series]] one contains the other, say $N' \le N$. Then $N'$ is a normal subgroup of $G$ inside $N$ other than $1$, so $N' = N$ by minimality. $\blacksquare$

(b) $A_4$. Its normal subgroups are $1$, $V_4$ and $A_4$ ([[grp.permutations.normal-subgroups-of-s4]]), so $V_4$ is both its only maximal normal subgroup and its only minimal normal subgroup. It has three composition series ([[grp.series.eg-s3-a4-s4]]). The uniqueness fails one step down: $V_4$ has three maximal normal subgroups.

**Techniques.** None from the registry. The solution reads off (b) and (c) of the criterion and tests it on a known list of normal subgroups.

**Where else.** Minimal normal subgroups are the subject of [[grp.series.minimal-normal-subgroup]]; the criterion (b) applied at every term, not only at the top, is what [[grp.series.unique-composition-series]] requires, and $A_4$ and $\mathrm{Dic}_3$, of order $12$, are the smallest groups where checking only the top goes wrong: each has exactly one maximal normal subgroup and more than one composition series, while every group of order less than $12$ with exactly one maximal normal subgroup has exactly one composition series. $A_4$ is the smallest such group that also has exactly one minimal normal subgroup; $\mathrm{Dic}_3$ has two, $\langle a^2 \rangle$ and $\langle a^3 \rangle$.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $p$ be a prime. Prove that the groups whose composition factors are $C_p, C_p$ are, up to isomorphism, exactly $C_{p^2}$ and $C_p \times C_p$, and that these two are not isomorphic.

<details>
<summary>Solution</summary>

Let $G$ have a composition series $G > N > 1$ with both factors of order $p$; then $|G| = p^2$ ([[grp.series.order-from-factors]]) and $N$ is a normal subgroup of order $p$.

*$N$ is central.* Conjugation gives a homomorphism $G \to \mathrm{Aut}(N)$ with kernel $C_G(N)$ ([[grp.homs.n-over-c]]), and $|\mathrm{Aut}(N)| = p - 1$ ([[grp.homs.aut-of-cyclic]]). The order of $G / C_G(N)$ divides both $p^2$ and $p - 1$, which are coprime, so it is $1$ and $N \le Z(G)$.

*$G$ is abelian.* $G/Z(G)$ is a quotient of $G/N$, which has order $p$ and is cyclic; so $G/Z(G)$ is cyclic and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]).

*The two cases.* If $G$ has an element of order $p^2$, $G \cong C_{p^2}$. Otherwise every element other than $e$ has order $p$. Take $a \ne e$ in $N$ and $b \notin N$. Then $\langle a \rangle = N$ and $\langle b \rangle$ are different subgroups of order $p$, so they meet only in $e$, and $\langle a \rangle \langle b \rangle$ has $p^2$ elements, so it is $G$. As $G$ is abelian, $G$ is the internal direct product $\langle a \rangle \times \langle b \rangle \cong C_p \times C_p$.

*Both occur, and differ.* Both are abelian of order $p^2$, so their factors are $C_p, C_p$ ([[grp.series.composition-factors-of-abelian-and-dihedral-groups]]). $C_{p^2}$ has an element of order $p^2$; in $C_p \times C_p$ every element $x$ satisfies $x^p = e$. $\blacksquare$

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]; [[tech.distinguish-by-an-invariant]] for the last step.

**Where else.** Proof B of [[grp.series.groups-with-given-small-factors]] makes the same move with factors $C_p, C_q$; [[grp.pgroups.order-p-squared]] proves that groups of order $p^2$ are abelian through the centre of a $p$-group instead; Exercise 14 makes the move with non-abelian factors.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.09 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 9.** The following argument claims that every group with composition factors $C_2, C_3$ has a normal subgroup of order $2$. Exactly one step is wrong. Which, and why?

> (1) $G$ has a composition series $G = G_0 > G_1 > G_2 = 1$ whose factors are $C_2$ and $C_3$ in some order.
> (2) $|G| = 2 \cdot 3 = 6$, since the orders of the factors multiply to $|G|$.
> (3) By the Jordan–Hölder theorem all composition series of $G$ have the same factors, so we may choose the series in (1) with $G_1 / G_2 \cong C_2$.
> (4) Then $G_1 = G_1 / G_2$ has order $2$.
> (5) $G_1$ is normal in $G = G_0$, because in a subnormal series each term is normal in the one before.
> So $G$ has a normal subgroup of order $2$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

The Jordan–Hölder theorem says that any two composition series have the same factors up to order and isomorphism. It does not say that every ordering of the factors is realised by some series. In $S_3$, whose factors are $C_2, C_3$, the only composition series is $S_3 > A_3 > 1$, with $C_3$ at the bottom ([[grp.series.eg-s3-a4-s4]]), and $S_3$ has no normal subgroup of order $2$: its three subgroups of order $2$ are conjugate to one another. Steps (1), (2), (4) and (5) are correct; (5) is the definition of a subnormal series. The conclusion holds for the other group with these factors, $C_6$.

**Techniques.** None from the registry. Each step is tested against what the theorem it cites actually says.

**Where else.** [[grp.series.false-every-order-of-factors-occurs]] is the false statement behind step (3); in [[grp.series.pair-s4-and-sl2-f3]] the order of the factors along the series is forced in both groups and tells them apart.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $A$ and $B$ be finite groups of coprime orders $m$ and $n$. Put seven of the following lines in order to prove that every subgroup $H$ of $A \times B$ is a product $H_A \times H_B$ with $H_A \le A$ and $H_B \le B$. Two lines do not belong.

- A. Let $H \le A \times B$. Since $\gcd(m, n) = 1$, choose an integer $k$ with $k \equiv 1 \pmod m$ and $k \equiv 0 \pmod n$.
- B. Let $(a, b) \in H$.
- C. Then $(a, b)^k = (a^k, b^k) = (a, e)$, since $a^m = e$ and $b^n = e$ by Lagrange's theorem.
- D. So $(a, e) \in H$; with the roles of the two congruences exchanged, also $(e, b) \in H$.
- E. Let $H_A$ be the set of $a \in A$ with $(a, e) \in H$, and $H_B$ the set of $b \in B$ with $(e, b) \in H$; they are subgroups. By the previous line, $H \subseteq H_A \times H_B$.
- F. Conversely, for $a \in H_A$ and $b \in H_B$, $(a, b) = (a, e)(e, b)$ lies in $H$.
- G. So $H = H_A \times H_B$.
- X. Since $H$ is normal in $A \times B$, conjugating by elements $(x, e)$ shows that $H_A$ is normal in $A$.
- Y. In the same way every subgroup of $C_2 \times C_2$ is a product of a subgroup of the first factor and one of the second.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F, G. Lines X and Y do not belong.

A introduces $H$ and $k$; B takes an element of $H$; C needs both; D draws the conclusion of C; E needs D for the inclusion; F needs the sets defined in E; G joins E and F. $H_A$ is a subgroup because it is the preimage of $H$ under the homomorphism $a \mapsto (a, e)$, and likewise $H_B$.

X does not belong: $H$ is any subgroup, not assumed normal, and normality is not needed. Y does not belong and is false: the diagonal $\lbrace (0, 0), (1, 1) \rbrace$ of $C_2 \times C_2$ is not a product, and the proof breaks at A, since no $k$ is $1$ modulo $2$ and $0$ modulo $2$. That diagonal is what gives $V_4$ its third composition series ([[grp.series.false-count-multiplies-over-direct-products]]).

**Techniques.** [[tech.bezout-on-exponents]]: a power of $(a, b)$ chosen by the Chinese remainder theorem splits off each coprime part.

**Where else.** This is the statement [[grp.order.product-of-coprime-lattices]], used by both proofs of part 3 of [[grp.series.counting-composition-series]]; the same splitting of an element into parts of coprime orders is [[grp.foundations.commuting-coprime-orders]] read backwards.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.11 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 11.** In the following proof one step is missing, marked $[\ \ ?\ \ ]$. Supply it.

*Claim.* If $N$ is a normal subgroup of a finite group $G$, then $c(N) \le c(G)$.

> (1) $G/N$ is finite, so it has a composition series $G/N = Q_0 > Q_1 > \cdots > Q_k = 1$. Let $G_i$ be the preimage of $Q_i$ in $G$, so that $G = G_0 > G_1 > \cdots > G_k = N$.
> (2) Each $G_{i+1}$ is normal in $G_i$, and $G_i / G_{i+1} \cong Q_i / Q_{i+1}$ is simple, by the correspondence and third isomorphism theorems.
> (3) $[\ \ ?\ \ ]$
> (4) Different composition series of $N$ give different composition series of $G$ in this way, because the series of $N$ is the part of its image from $N$ down.
> So $c(N) \le c(G)$.

<details>
<summary>Solution</summary>

**Answer.** (3) For each composition series $N = N_0 > N_1 > \cdots > N_m = 1$ of $N$, the chain $G = G_0 > \cdots > G_k = N_0 > N_1 > \cdots > N_m = 1$ is a composition series of $G$, since every term is normal in the one before and every factor is simple. This gives a map from the composition series of $N$ to those of $G$.

**Marking.** The answer is right when it has three parts: it starts from an arbitrary composition series of $N$; it appends that series below $G_k = N$; and it says why the result is a composition series of $G$, namely that each term is normal in the one before and every factor is simple (the top factors by step (2), the bottom ones because the series of $N$ is a composition series). The wording does not matter; an answer missing any of the three parts is marked wrong.

Step (4) then says the map is injective. Applied along a subnormal series, the claim gives $c(H) \le c(G)$ for every subnormal subgroup $H$; Exercise 5 (b) shows that it fails for other subgroups. Equality can hold: $V_4 \trianglelefteq A_4$ and $c(V_4) = c(A_4) = 3$.

**Techniques.** [[tech.lift-from-a-quotient]]: the top of the series is pulled back from $G/N$.

**Where else.** The same splicing of a series of $G/N$ with a series of $N$ is [[grp.series.splicing-series]] and the proof of [[grp.series.length-additive]] through $N$.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.12 form=explore marking=judged level=3 check=attacked -->
**Exercise 12.** How many composition series does the dihedral group $D_n$ of order $2n$ have? (Take $D_1 = C_2$ and $D_2 = V_4$.)

(a) Compute the number for $n = 1, \dots, 8$.
(b) Find a rule that gives the number for $D_n$ from the numbers for a cyclic group and a smaller dihedral group, and prove it.
(c) Find a closed formula when $n$ is a power of $2$, and one in general in terms of the factorisation of $n$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1, 3, 1, 7, 1, 4, 1, 15$. (b) $c(D_n) = c(C_n)$ for $n$ odd, and $c(D_n) = c(C_n) + 2\, c(D_{n/2})$ for $n$ even. (c) $c(D_{2^a}) = 2^{a+1} - 1$; in general, for $n = 2^a m$ with $m$ odd and $m = p_1^{e_1} \cdots p_r^{e_r}$ with distinct odd primes $p_j$, and $k = e_1 + \cdots + e_r$,

$$c(D_n) = \frac{k!}{e_1! \cdots e_r!} \sum_{i=0}^{a} 2^{a-i} \binom{i + k}{k} ,$$

where the first factor is $c(C_m)$.

*A route to the rule.* For $n = 1, 3, 5, 7$ a count by hand gives $1$ each time, and for $n = 2, 4, 6, 8$ it gives $3, 7, 4, 15$; the differences from $c(C_n)$, namely $2, 6, 2, 14$, are twice $1, 3, 1, 7$, the values at $n/2$. That suggests (b).

*Proof of (b).* Let $D_n = \langle r, s \rangle$ with $r$ of order $n$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$; for $n = 1, 2$ this describes $C_2$ and $V_4$. The series $D_n \ge \langle r \rangle \ge 1$ has abelian factors, so every composition factor has prime order ([[grp.series.composition-factors-of-abelian-and-dihedral-groups]]). So for a maximal normal subgroup $M$, $D_n / M$ has prime order, hence is abelian, and $M$ contains the commutator $r s r^{-1} s^{-1} = r \cdot r = r^2$.

If $n$ is odd, $\langle r^2 \rangle = \langle r \rangle$, of index $2$, hence normal ([[grp.cosets.index-two-normal]]) with quotient $C_2$, so $M = \langle r \rangle$ is the only maximal normal subgroup and $c(D_n) = c(C_n)$.

If $n$ is even, $\langle r^2 \rangle$ is normal of index $4$, and $D_n / \langle r^2 \rangle$ is generated by the images of $r$ and $s$, which have order at most $2$ and commute (their commutator $r^2$ maps to the identity); so it is $C_2 \times C_2$, with three subgroups of index $2$. Their preimages are the three maximal normal subgroups of $D_n$: $\langle r \rangle \cong C_n$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. The last two are generated by $r^2$, of order $n/2$, and a reflection $t$ with $t r^2 t^{-1} = r^{-2}$ and $t \notin \langle r^2 \rangle$, so each is a dihedral group of order $n$, $D_{n/2}$. By part 1 of [[grp.series.counting-composition-series]], $c(D_n) = c(C_n) + 2\, c(D_{n/2})$. $\blacksquare$

*Proof of (c).* Unwinding the rule $a$ times gives $c(D_n) = \sum_{i=0}^{a} 2^{a-i} c(C_{2^i m})$, where the last step uses $c(D_m) = c(C_m)$ for $m$ odd. By [[grp.series.composition-series-of-cyclic-groups]], if $m$ has prime exponents $e_1, \dots, e_r$ with $e_1 + \cdots + e_r = k$, then $c(C_{2^i m}) = \frac{(i + k)!}{i!\, e_1! \cdots e_r!} = \binom{i + k}{k} c(C_m)$. For $m = 1$, $k = 0$ and the sum is $2^a + 2^{a-1} + \cdots + 1 = 2^{a+1} - 1$. For example $c(D_{12}) = c(C_3)(4 \cdot 1 + 2 \cdot 2 + 1 \cdot 3) = 11$, and $c(D_{16}) = 31$.

*What else a reader might find.* $D_n$ has exactly one composition series exactly when $n$ is odd and $C_n$ has one, that is, $n = p^a$ with $p$ odd (or $n = 1$); so $D_p$ for every odd prime $p$, and $D_9$, $D_{25}$, $D_{27}$ and every $D_{p^a}$ with $p$ odd, join $S_3 = D_3$ as non-abelian groups with a unique composition series; $D_5$ and $D_7$ are the next after $S_3$. For $n = 2^a$ every reflection subgroup is subnormal ([[x.grp.series.composition-series.17]]), and in $2^{a+1} - 1 = \sum_{i=0}^{a} 2^{a-i}$ the term $2^{a-i}$ counts the series that pass through $a - i$ dihedral subgroups, with two choices at each step, before they enter a cyclic group of order $2^i$, which has one composition series.

**Techniques.** [[tech.tabulate-and-guess]]; [[tech.take-a-maximal-normal-subgroup]].

**Where else.** [[x.grp.series.composition-series.17]] asks which reflection subgroups lie on a composition series; the same recursion over maximal normal subgroups for cyclic groups is Proof B of [[grp.series.composition-series-of-cyclic-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $n \ge 5$. Prove that $S_n \times C_2$ has exactly four composition series, and write them down.

<details>
<summary>Solution</summary>

Let $G = S_n \times C_2$ with $C_2 = \lbrace e, z \rbrace$, and write $A = A_n \times 1$, a normal subgroup isomorphic to $A_n$. By [[grp.series.composition-factors-of-products]] and [[grp.series.composition-factors-of-symmetric-groups]], the factors of $G$ are $C_2, A_n, C_2$. Let $M$ be a maximal normal subgroup. $G/M$ is the top factor of a composition series, so it is $C_2$ or $A_n$ ([[grp.series.jordan-holder]]).

*$G/M \cong A_n$ is impossible.* Then $|M| = 4$. $M \cap A$ is normal in $A$, which is simple, and smaller than $A$, so $M \cap A = 1$. For $m \in M$ and $x \in A$, the commutator $m x m^{-1} x^{-1}$ lies in $M$ and in $A$, both normal, so it is $e$: $M$ centralises $A$. The centraliser of $A_n$ in $S_n$ is normal in $S_n$ (it is the centraliser of a normal subgroup), so by [[grp.permutations.normal-subgroups-of-sn]] it is $1$, $A_n$ or $S_n$; it is not $A_n$ or $S_n$, which are not abelian, so it is $1$. Hence the centraliser of $A$ in $G$ is $1 \times C_2$, of order $2$, and cannot contain $M$.

*$G/M \cong C_2$.* Then $M$ has index $2$ and contains every square. Every $3$-cycle $t$ is a square, $t = (t^2)^2$, so $M \supseteq A$, since the $3$-cycles generate $A_n$ ([[grp.permutations.an-generated-by-3-cycles]]). The quotient $G/A$ has order $4$, and the square of every element of $G$ lies in $A$ (the square of a permutation is even, and $z^2 = e$), so $G/A \cong C_2 \times C_2$. Its three subgroups of order $2$ pull back to the three subgroups of index $2$ containing $A$:

$$M_1 = A_n \times C_2, \qquad M_2 = S_n \times 1, \qquad M_3 = \lbrace (\sigma, w) : w = e \text{ exactly when } \sigma \text{ is even} \rbrace .$$

*Counting.* $M_2 \cong S_n$ has one composition series. $\sigma \mapsto (\sigma, w_\sigma)$, with $w_\sigma = e$ for even $\sigma$ and $z$ for odd, is an isomorphism $S_n \to M_3$ (it is a homomorphism because the sign is), so $M_3$ has one, $M_3 > A > 1$. In $M_1 = A_n \times C_2$ the same two arguments, with $M_1$ in place of $G$, show that its maximal normal subgroups are $A$ (quotient $C_2$: index $2$, so it contains every $3$-cycle) and a normal subgroup of order $2$ (quotient $A_n$), which centralises $A$ and so is $1 \times C_2$; each is simple, so $c(M_1) = 2$. In all, $c(G) = 2 + 1 + 1 = 4$, and the series are

$$\begin{aligned} &G > A_n \times C_2 > A_n \times 1 > 1, && G > A_n \times C_2 > 1 \times C_2 > 1, \\ &G > S_n \times 1 > A_n \times 1 > 1, && G > M_3 > A_n \times 1 > 1. \end{aligned}$$

$\blacksquare$

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]]; [[tech.take-a-maximal-normal-subgroup]].

**Where else.** The same pair of arguments gives $c(GL_2(\mathbb{F}_4)) = 2$ in Exercise 2 and the two series of $A_5 \times C_2$ in [[grp.series.eg-three-groups-with-factors-c2-and-a5]]. The third subgroup $M_3$, a "diagonal" copy of $S_n$, is what part 3 of [[grp.series.counting-composition-series]] would miss: the formula would give $\binom{3}{1} \cdot 1 \cdot 1 = 3$.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.14 form=prove marking=judged level=4 check=attacked -->
**Exercise 14.** Prove that every group whose composition factors are $A_5, A_5$ is isomorphic to $A_5 \times A_5$.

<details>
<summary>Solution</summary>

Let $G$ have a composition series $G > N > 1$ with $N \cong A_5$ and $G/N \cong A_5$; so $|G| = 3600$. Let $C = C_G(N)$, the centraliser of $N$. It is normal in $G$: for $g \in G$, $g C g^{-1}$ centralises $g N g^{-1} = N$.

*$C$ meets $N$ only in the identity.* $C \cap N$ is the centre of $N$. The centre of a non-abelian simple group is a normal subgroup other than the whole group, so it is trivial.

*$C$ is all of a complement.* $CN/N$ is normal in the simple group $G/N$, so $CN = N$ or $CN = G$. Suppose $CN = N$, that is $C \le N$, so $C = C \cap N = 1$. Then conjugation $G \to \mathrm{Aut}(N)$ is injective ([[grp.homs.n-over-c]]) and $3600 \le |\mathrm{Aut}(A_5)|$. But $|\mathrm{Aut}(A_5)| \le 480$. The elements $u = (1\,2\,3\,4\,5)$ and $v = (1\,2\,3)$ generate $A_5$: the subgroup they generate contains elements of orders $5$ and $3$, so its order is divisible by $15$ and is $15$, $30$ or $60$; not $30$, since a subgroup of index $2$ is normal and $A_5$ is simple; not $15$, since a group of order $15$ is cyclic ([[grp.sylow.order-pq]]) and $A_5$ has no element of order $15$ (the orders of its elements are $1, 2, 3, 5$, by cycle type). An automorphism is fixed by the images of $u$ and $v$, which have orders $5$ and $3$; $A_5$ has $24$ elements of order $5$ and $20$ of order $3$, so there are at most $24 \cdot 20 = 480$ automorphisms. ([[grp.permutations.aut-of-an]] gives the exact order, $120$.) This contradiction shows $CN = G$.

*Conclusion.* $C \cong C/(C \cap N) \cong CN/N = G/N \cong A_5$. $C$ and $N$ are normal, they meet only in the identity, and $CN = G$, so $G$ is the internal direct product $C \times N \cong A_5 \times A_5$ ([[grp.products.internal-direct-product]]). $\blacksquare$

The argument uses of $A_5$ only that it is simple and non-abelian and that $|\mathrm{Aut}(A_5)| < |A_5|^2$. For the factors $C_p, C_p$ the centre is not trivial and there are two groups (Exercise 8).

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]; [[tech.pin-down-a-map-by-generator-images]] to bound $|\mathrm{Aut}(A_5)|$.

**Where else.** Proof B of [[grp.series.groups-with-given-small-factors]] and Exercise 8 bound the action on the bottom term in the same way; [[grp.series.normal-subgroups-of-products-of-simple-groups]] describes all normal subgroups of $A_5 \times A_5$, which has two composition series.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-factors-in-practice.15 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 15.** Find the number of composition series of (a) $C_2^4$; (b) $C_5^3$; (c) $C_{10} \times C_{10}$; (d) $C_3 \times C_3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $315$. (b) $186$. (c) $108$. (d) $4$.

(a) and (b) by part 2 of [[grp.series.counting-composition-series]]: $1 \cdot 3 \cdot 7 \cdot 15 = 315$ and $1 \cdot 6 \cdot 31 = 186$. (d) is $3 + 1 = 4$. (c) $C_{10} \times C_{10} \cong (C_2 \times C_2) \times (C_5 \times C_5)$, by $C_{10} \cong C_2 \times C_5$ ([[grp.products.crt]]); the two parts have coprime orders $4$ and $25$, lengths $2$ and $2$, and $3$ and $6$ composition series, so part 3 gives $\binom{4}{2} \cdot 3 \cdot 6 = 108$.

**Techniques.** None from the registry. Each part evaluates the formulas of the counting theorem.

**Where else.** [[x.grp.series.composition-series.11]] counts $C_p \times C_p$ and $C_{p^a q^b}$; Exercise 4 counts a non-elementary abelian group, where the formulas do not apply directly.

</details>

## Techniques in this lesson

**[[tech.take-a-maximal-normal-subgroup]]: choose a maximal normal subgroup and continue inside it.** Here it is turned into a count: the composition series of $G$ are the pairs (maximal normal subgroup $M$, composition series of $M$). Used in Proof A of [[grp.series.counting-composition-series]], in Proof A of [[grp.series.unique-composition-series]], in both proofs for symmetric groups, in the pair, and in Exercises 3, 4, 12 and 13. Where else: [[grp.series.composition-series]] (existence by descent), [[grp.series.jordan-holder]] (the proof through two maximal normal subgroups), [[grp.solvable.solvable-group]].

**[[tech.stabilise-a-flag]]: read the triangular matrices as the stabiliser of a flag.** Used in Proof B of part 2 of [[grp.series.counting-composition-series]], which counts the composition series of $C_p^n$ as the index of the triangular group in $GL_n(\mathbb{F}_p)$, and in [[grp.series.eg-flags-in-c2-cubed]]. Where else: [[grp.linear.order-of-gl]], [[grp.sylow.sylow-of-gl]], [[grp.linear.bruhat]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let the group act on a normal subgroup by conjugation and bound the image by the automorphism group.** Used in Proof B of [[grp.series.groups-with-given-small-factors]] (on the bottom term of a composition series), in Exercise 8 (factors $C_p, C_p$) and in Exercise 14 (factors $A_5, A_5$, with the bound $|\mathrm{Aut}(A_5)| \le 480$). Where else: [[grp.homs.n-over-c]], [[grp.sylow.order-pq]], [[grp.extensions.burnside-normal-complement]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: two normal subgroups that meet only in the identity commute elementwise.** Used in Exercises 2 and 13 to show that a small normal subgroup centralises a simple one, and in the comparison after the proofs for symmetric groups. Where else: [[grp.products.internal-direct-product]], [[grp.series.minimal-normal-subgroup]], [[grp.sylow.order-pq]].

**[[tech.lift-from-a-quotient]]: solve in $G/N$ and take preimages.** Used in Exercise 4 (the subgroups of index $p$ of $C_{p^2} \times C_p$, from the quotient by $pG$) and Exercise 11 (the top of a composition series, from $G/N$). Where else: [[grp.homs.correspondence]], [[grp.pgroups.maximal-subgroups]], [[grp.pgroups.subgroups-of-every-order]].

**[[tech.bezout-on-exponents]]: split an element by a power chosen with the Chinese remainder theorem.** Used in Exercise 10, which proves that the subgroups of a product of groups of coprime orders are products. Where else: [[grp.foundations.commuting-coprime-orders]], [[grp.products.crt]], [[grp.abelian.primary-decomposition]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators, whose orders are constrained.** Used in Exercise 14 to bound $|\mathrm{Aut}(A_5)|$. Where else: [[grp.homs.aut-of-cyclic]], [[grp.homs.automorphism-group]], [[grp.products.semidirect-isomorphism-criterion]].

**[[tech.distinguish-by-an-invariant]]: separate two groups by something isomorphisms preserve.** Used in the pair (the number of elements of order $2$ in $S_4$ and $SL_2(\mathbb{F}_3)$), in [[grp.series.eg-three-groups-with-factors-c2-and-a5]] (centres and elements of order $2$) and in Exercise 8 (an element of order $p^2$). Where else: [[grp.classification.order-8]], [[grp.classification.order-12]], [[grp.abelian.finite-structure]].

**[[tech.search-the-small-groups-first]]: test a statement on the standard small groups in turn.** Used for the minimal witnesses of the false statements (of orders $4$, $6$ and $60$) and in Exercises 5 and 6. Where else: [[grp.zoo.counterexamples]], [[grp.permutations.a4-no-subgroup-of-order-6]], [[x.grp.series.composition-series.07]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Used in Exercise 12, where the table of $c(D_n)$ for $n \le 8$ suggests the recursion. Where else: [[grp.pgroups.counting-subgroups]], [[grp.classification.order-up-to-15]], [[x.grp.series.series-and-refinements.15]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in [[grp.series.false-count-multiplies-over-direct-products]], which drops the coprimality of part 3 of the counting theorem. Where else: [[grp.cosets.lagrange]], [[grp.abelian.converse-of-lagrange]], [[grp.actions.smallest-prime-index]].

Exercises 1, 7, 9 and 15 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The definitions of composition series and composition factors and the Jordan–Hölder theorem ([[grp.series.composition-series]], [[grp.series.composition-factors]], [[grp.series.jordan-holder]]); additivity of the factors along a normal subgroup ([[grp.series.length-additive]]); and, from other clusters, the simplicity of $A_n$ and the normal subgroups and centre of $S_n$ ([[grp.permutations.an-simple]], [[grp.permutations.normal-subgroups-of-sn]], [[grp.permutations.centre-of-sn]]), the order of $GL_n(\mathbb{F}_p)$ ([[grp.linear.order-of-gl]]), the subgroups of a product of coprime order ([[grp.order.product-of-coprime-lattices]]), and the classification of groups of order $pq$ and $12$ ([[grp.sylow.order-pq]], [[grp.classification.order-12]]).
- **What it generalises and specialises.** The recursion for $c(G)$ generalises the count for cyclic groups ([[grp.series.composition-series-of-cyclic-groups]]), where the maximal normal subgroups are the subgroups of prime index. The count for $C_p^n$ is the count of complete flags, [[grp.linear.flag-action]] for $q = p$. Part 1 of [[grp.series.groups-with-given-small-factors]] is the classification of groups of order $pq$ restated, since the groups with factors $C_p, C_q$ are exactly the groups of order $pq$; Proof B reproves it without Sylow's theorems.
- **What it illuminates.** [[grp.series.extension-problem]] is the second half of Hölder's programme; the extension problem itself is studied in [[grp.extensions.extension-problem]]. The five groups of order $12$ are exactly the groups with factors $C_2, C_2, C_3$ ([[grp.classification.order-12]]). Part 2 of [[grp.series.composition-factors-of-abelian-and-dihedral-groups]] is one half of the description of finite solvable groups as the finite groups whose composition factors all have prime order ([[grp.solvable.solvable-group]]).
- **What it is easily confused with.** A unique maximal normal subgroup at every step does not make a group cyclic ($S_3$, $S_5$, $D_9$), while a unique maximal subgroup does ([[grp.homs.unique-maximal-subgroup]]). Equal factors do not give equal numbers of series, and equal factors with equal numbers of series do not give isomorphic groups; the pair and the false statements give witnesses.
- **What is stated and not proved here.** It is known that $A_5 \times C_2$, $S_5$ and $SL_2(\mathbb{F}_5)$ are, up to isomorphism, all the groups with composition factors $C_2$ and $A_5$. The half with a normal subgroup isomorphic to $A_5$ follows as in Exercise 14 from $\mathrm{Aut}(A_5) \cong S_5$ ([[grp.permutations.aut-of-an]]); the half with a central $C_2$ needs a fact about the central extensions of $A_5$ that no unit of the library supplies yet. That $A_8$ and $PSL_3(\mathbb{F}_4)$ are not isomorphic is used only as a remark. No connection outside group theory was looked for.

## Check record

**Attack.** Two rounds. In round 1 a second agent read the whole lesson, re-derived every proof and solution, and checked every count and list of factors with its own permutation-group code; it found no false claim and no broken proof, and raised the eleven objections below. In round 2 a further agent read the eight units changed in round 1 or carrying an objection of kind `error` or `gap` (Proof B for symmetric groups with the comparison after it, Proof B of the theorem on small factors, the example of the three groups with factors $C_2$ and $A_5$, and Exercises 2, 4, 7, 11 and 12), the `assumes` list, and the round-1 record and Script paragraph as they concern these. It recomputed $c(D_n)$ for $n \le 16$, $c(C_{p^2} \times C_p)$ for $p = 5, 7, 11$, the normal subgroups of $GL_2(\mathbb{F}_4)$, $SL_2(\mathbb{F}_5)$, $A_5 \times C_2$, $S_5$ and $S_5 \times C_2$, and found every round-1 fix present and correct and no false claim or broken proof; it raised the ten objections of round 2, all nits or unclear wording. All twenty-one are answered, so every unit is marked `attacked` and none is disputed.

### Round 1 (attack of the whole lesson)

1. *[x.grp.series.composition-factors-in-practice.07], unclear.* "Where else" said that $A_4$ is the smallest group where checking only the top goes wrong, but $\mathrm{Dic}_3$, also of order $12$, has one maximal normal subgroup and two composition series. **Fixed.** The sentence now names $A_4$ and $\mathrm{Dic}_3$ as the smallest such groups, says that every group of order less than $12$ with one maximal normal subgroup has one composition series, and says that $A_4$ is the smallest that also has one minimal normal subgroup ($\mathrm{Dic}_3$ has two). The script now asserts all of this over the $24$ groups of order at most $12$.
2. *[grp.series.composition-factors-of-symmetric-groups.proof-simple-subgroup-of-index-two-and-trivial-centre], comparison paragraph, unclear.* "Nothing at all lies between $1$ and $S_n$ apart from $A_n$" is false of subgroups. **Fixed:** "no normal subgroup lies strictly between $1$ and $S_n$ apart from $A_n$".
3. *[grp.series.eg-three-groups-with-factors-c2-and-a5], gap.* The centre of $SL_2(\mathbb{F}_5)$ was justified by the centre of $GL$, and the centre of a subgroup is not in general its intersection with the centre of the larger group; and $SL_2(\mathbb{F}_5)/Z = PSL_2(\mathbb{F}_5)$ depends on how $PSL$ is defined. **Fixed.** The example now proves that a matrix commuting with the two transvections $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ is scalar, finds the scalar matrices of determinant $1$, and says that $PSL_2$ is the quotient of $SL_2$ by its scalar matrices. The same gap was in [x.grp.series.composition-factors-in-practice.02] (the centre of $SL_2(\mathbb{F}_4)$), fixed the same way, and the reason for `grp.linear.centre-of-gl` in the front matter is rewritten. The script now asserts that the centraliser of the two transvections in $SL_2(\mathbb{F}_5)$ is $\lbrace \pm I \rbrace$ and that the centre of $SL_2(\mathbb{F}_4)$ is trivial.
4. *[grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-prime-order-factors-and-the-order-formula], [grp.series.unique-composition-series.proof-subnormal-subgroups-form-a-chain], gap (conditional).* Both cite `grp.series.composition-series-through-a-normal-subgroup` for refining a whole subnormal series, and for placing a subnormal subgroup on a composition series. **Answered.** That unit, in lesson 03, states both: every subnormal series of a finite group without repeated terms has a refinement that is a composition series, and every subnormal subgroup is a term of some composition series. Proof A deletes repeated terms before citing it. No change.
5. *[x.grp.series.composition-factors-in-practice.04], gap.* "$G/pG$ has order $p^2$ and exponent $p$, so it is $C_p \times C_p$" had no reason. **Fixed.** The solution now gives an explicit isomorphism $\mathbb{Z}/p \times \mathbb{Z}/p \to G/pG$, checking that it is well defined and onto.
6. *[x.grp.series.composition-factors-in-practice.02], nit.* "Where else" said the commutator argument recognises a direct product in Exercise 14, which uses the centraliser instead. **Fixed.** The second place is now the comparison after the proofs for symmetric groups, which the Techniques section already lists.
7. *[x.grp.series.composition-factors-in-practice.11], nit.* The missing step is free prose but the exercise is marked `rule`. **Fixed.** A **Marking.** paragraph lists the three parts a right answer must contain, so the mark `rule` stands.
8. *Front matter `assumes`, nit.* Four reasons left out uses. **Fixed:** `grp.sylow.order-pq` now names Exercise 14, `grp.permutations.normal-subgroups-of-sn` Exercise 13, `grp.products.internal-direct-product` the example with $SL_2(\mathbb{F}_5)$, and `grp.series.subnormal-closure-properties` part 1 in Exercise 5 (c).
9. *[x.grp.series.composition-factors-in-practice.12], nit.* Part (c) asked for a formula in the factorisation of $n$ and the answer left $c(C_m)$ unevaluated; and the list of dihedral groups with a unique series skipped $D_5$ and $D_7$. **Fixed.** The answer now writes $c(C_m) = k!/(e_1! \cdots e_r!)$, and the list now begins with $D_p$ for every odd prime $p$, naming $D_5$ and $D_7$.
10. *[grp.series.groups-with-given-small-factors.proof-act-on-the-bottom-term], nit.* In the case $|N| = p$, "any element outside $N$, raised to the power $p$ if needed" did not say why it has order $q$ or $pq$. **Fixed.** The proof now says that its image in $G/N$ has order $q$, so $q$ divides its order, which divides $pq$.
11. *[grp.series.composition-factors-of-abelian-and-dihedral-groups.proof-add-up-along-the-series], nit.* That the orders $n_i$ multiply to $|G|$ for an arbitrary subnormal series needs a citation that says so. **Answered.** Part 2 of `grp.series.order-from-factors`, in lesson 02, states exactly this for every subnormal series of $G$, repeated terms allowed. No change.

Units with an objection of kind `gap`: [grp.series.eg-three-groups-with-factors-c2-and-a5] and, by the same gap, [x.grp.series.composition-factors-in-practice.02]; [x.grp.series.composition-factors-in-practice.04]; and, conditionally, the two proofs of objection 4, where the condition was not met.

### Round 2 (second attack: changed units and units with an error or gap)

1. *[grp.series.composition-factors-of-symmetric-groups.proof-simple-subgroup-of-index-two-and-trivial-centre], comparison paragraph, unclear.* The paragraph said that Proof A shows that no normal subgroup lies strictly between $1$ and $S_n$ apart from $A_n$, but Proof A takes that list as input, and Proof B's case analysis re-derives it. **Fixed.** The paragraph now says that Proof A takes the full list of normal subgroups as input, and that Proof B's case analysis, which uses maximality only to exclude $M = 1$ and $M = S_n$, re-derives it when applied to any normal subgroup $K \ne 1$, with the three steps written out; the sentence claiming more for Proof A is removed.
2. *[same comparison paragraph], nit.* "Word for word with $2$ replaced by a prime $p$" was inaccurate: the step "$g t g^{-1}$ lies in $M$ and is not $e$, so it is $t$" uses $|M| = 2$. **Fixed.** The paragraph now says the argument holds "with the last step of the second case replaced as follows", gives the replacement (why $|M| = p$, why $M$ commutes with $N$, why $G = NM$), and names the step it replaces.
3. *[grp.series.eg-three-groups-with-factors-c2-and-a5], nit.* The body proved $SL_2(\mathbb{F}_5)/Z$ simple of order $60$ without saying it is $A_5$, while the `assumes` reason for `grp.sylow.simple-of-order-60` said it names that factor. **Fixed.** The body now says "so isomorphic to $A_5$ ([[grp.sylow.simple-of-order-60]])" and names the factors $A_5$ and $C_2$ of the series.
4. *[grp.series.eg-three-groups-with-factors-c2-and-a5], nit (small gap).* "It is the only one" was followed by the list of normal subgroups without the step to uniqueness. **Fixed.** After the list the example now says that the second term of a composition series is a maximal normal subgroup, that $1$ is not one because $Z$ is a normal subgroup other than $1$ and the whole group, so the second term is $Z$, and that the series then ends $Z > 1$.
5. *Front matter `assumes`, nit.* `grp.series.eg-composition-factors-of-standard-groups` was cited in the body but not listed. **Fixed.** It is listed, with the reason that it gives the normal subgroups of $A_5 \times C_2$ and the factors of $D_n$.
6. *Front matter `assumes`, nit.* Three reasons under-listed uses, and `grp.cosets.index-two-normal` was never cited in the body. **Fixed.** The reason for `grp.linear.order-of-gl` now names Exercises 1 (b) and 2 and the example of the flags in $C_2^3$; that for `grp.sylow.no-simple-below-60` names Case 2 of the pair, part 2 of Proof A of the theorem on small factors and Exercises 1 (b) and 6 (b); that for `grp.cosets.index-two-normal` names both proofs for symmetric groups, Proof A for abelian pieces, the pair and Exercises 1, 3, 6, 12, 13 and 14. The unit is now cited in Proof B for symmetric groups (where $A_n$ is used as a normal subgroup) and in Exercise 12 (where $\langle r \rangle$ is), and added to the Uses of that proof.
7. *[grp.series.groups-with-given-small-factors.proof-act-on-the-bottom-term], nit.* Existence of the non-abelian group was asserted inside the branch that starts from a given non-abelian $G$, while the theorem claims existence whenever $p \mid q - 1$. **Fixed.** A separate paragraph *Existence* now takes $p \mid q - 1$, finds $r_0$ of order $p$ in the cyclic group of units modulo $q$ ([[grp.abelian.finite-subgroup-of-field-cyclic]], which resolves to the unit planned in the cluster on abelian groups), checks that $a^i \mapsto a^{i r_0}$ is an automorphism of order $p$, and shows that the semidirect product built from it has order $pq$, a normal $C_q$ with quotient $C_p$, and is not abelian. The uniqueness branch now only fixes $r_0$ and replaces $x$ by a power; it also says why $x' = x^k$ still has order $p$.
8. *[same proof], nit.* The Uses omitted `grp.series.order-from-factors`, which gives $|G| = pq$. **Fixed.** It is cited at that step and added to the Uses.
9. *[x.grp.series.composition-factors-in-practice.11], nit, low confidence.* `marking=rule` for a free-prose answer with a checklist. **Answered.** Section 5 of `lessons/FORMAT.md` lists `fill-step` among the forms that a fixed rule can mark, and the **Marking.** paragraph added in round 1 is that rule: three named parts, each present or absent. No change.
10. *Check record, round-1 entry 1 against the Script paragraph, nit.* Entry 1 said that the script asserts all the claims of the "Where else" of Exercise 7 over the $24$ groups of order at most $12$, but the Script paragraph listed only one of them. **Fixed** in the Script paragraph, which now lists what the script asserts: that among the $24$ groups of order at most $12$ exactly $A_4$ and $\mathrm{Dic}_3$ have one maximal normal subgroup and more than one composition series (so every group of order less than $12$ with one maximal normal subgroup has one series), that $A_4$ has exactly one minimal normal subgroup, and that $\mathrm{Dic}_3$ has two, of orders $2$ and $3$. Entry 1 is then accurate and is left as it was.

Units changed in round 2: the Proof B for symmetric groups and the comparison after it; Proof B of the theorem on small factors; the example of the three groups with factors $C_2$ and $A_5$; Exercise 12 (a citation only); the front matter; this record and the Script paragraph. No objection of round 2 was of kind `error` or `gap`; objection 4 was a nit describing a small gap in [grp.series.eg-three-groups-with-factors-c2-and-a5].

**Script.** `checks/composition_factors_in_practice.py` (plain Python, no libraries) builds every group as a permutation group: symmetric, alternating, cyclic and dihedral groups directly, $Q_8$, $SL_2(\mathbb{F}_3)$, $SL_2(\mathbb{F}_5)$, $GL_2(\mathbb{F}_2)$, $GL_2(\mathbb{F}_4)$ and $SL_2(\mathbb{F}_4)$ through their action on non-zero vectors, the groups $C_a \rtimes C_b$ through their regular action, and direct products on disjoint sets of points. It finds normal subgroups as joins of normal closures of elements, maximal normal subgroups by inclusion, and the number of composition series by the recursion of [[grp.series.counting-composition-series]]. For seven groups it also counts, by a second routine, the chains with simple factors built from all normal subgroups; that routine uses the same function for normal subgroups, so it checks the recursion and not that function, which is tested only through the lists of normal subgroups and the counts it reproduces. Units marked `script`, with every concrete claim asserted: the pair (element orders by trace in $SL_2(\mathbb{F}_3)$, its normal subgroups and three series, the series of $S_4$); the two examples; the false statements on $S_n > A_n > 1$, on uniqueness and cyclicity (with all groups of order less than $6$), on the number of series, and on products; Exercises 1, 2, 3, 6 and 15. In Exercise 6 the search covers every group of order at most $12$ (all $24$, from the classification) and the three non-abelian groups of order $18$; that $D_9$ is least uses, in addition, the argument in the solution that a group of length $3$ and order less than $60$ has order with three prime factors. In Exercise 2 the script checks that $SL_2(\mathbb{F}_4)$ is simple, non-abelian, of order $60$ and with trivial centre; in the example with $SL_2(\mathbb{F}_5)$ it checks that the matrices commuting with the two transvections are $\pm I$; its identification with $A_5$ is cited, not computed.

The script also checks instances only, which do not earn the mark `script`: the theorem on symmetric and alternating groups for $n \le 6$; the theorem on abelian pieces for $D_n$ with $n \le 15$ and for several groups $C_a \rtimes C_b$ and abelian groups; the counting theorem for $C_p^n$ with $(p, n)$ among $(2, 1), \dots, (2, 5), (3, 2), (3, 3), (5, 2), (7, 2)$, the ratio $|GL_n(\mathbb{F}_p)| / |B|$ for five pairs, and the coprime product formula for eight pairs; the equivalence of (a), (b) and (c) of the uniqueness theorem on $32$ groups; the theorem on small factors for seven pairs of primes; Exercise 4 for $p = 2, 3, 5$; Exercise 5 (a), (b), and instances of (c) and (d); Exercise 7 (b), and the claims in its "Where else": that among the $24$ groups of order at most $12$ exactly $A_4$ and $\mathrm{Dic}_3$ have one maximal normal subgroup and more than one composition series, so every group of order less than $12$ with one maximal normal subgroup has one composition series; that $A_4$ has exactly one minimal normal subgroup; and that $\mathrm{Dic}_3$ has two, of orders $2$ and $3$; Exercise 8 for $p = 2, 3$; Exercise 9 (the witness $S_3$); Exercise 12 for $n \le 20$, both the recursion and the closed formula; Exercise 13 for $n = 5$; and in Exercise 14 the facts about $A_5$ (element counts, generation by $(1\,2\,3\,4\,5)$ and $(1\,2\,3)$, trivial centre, no element of order $15$). The minimality of order $60$ in [[grp.series.false-same-order-same-composition-factors]] rests on an argument, not on the script, so that unit is marked `attacked` but not `script`.
