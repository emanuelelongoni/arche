---
id: lesson.grp.series.jordan-holder
title: The Jordan–Hölder theorem
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: Series, subnormal series, their factors and their length (which counts repeated terms) are as defined there; the lemma on trivial factors and every count of factors in this lesson use those definitions.
  - id: grp.series.refinement
    reason: The theorem is stated with equivalence of series as defined there (same length, a bijection of factors up to isomorphism), and Proofs B and D build and compose such bijections; Proof A and Exercise 12 use refinements and proper refinements.
  - id: grp.series.composition-series
    reason: Every statement is about composition series; the remark there that a composition series has no repeated terms is used in Proof A and in the lemma on trivial factors.
  - id: grp.series.composition-iff-unrefinable
    reason: Proof A uses that a composition series has no proper subnormal refinement; Exercise 12 uses the converse for a series without repeated terms.
  - id: grp.series.composition-series-exists
    reason: Proof C needs a composition series of the finite group M ∩ N; the existence half of unique factorisation and the solutions of Exercises 4, 10, 11 and 15 use that finite groups have composition series.
  - id: grp.series.composition-series-of-cyclic-groups
    reason: The pair and Exercise 3 read off the series of C_12 and C_30; the example of standard groups and the false statement on orderings of factors use the series of C_n; Exercise 17 uses that C_n and C_p x C_(n/p) have the factors C_(p_1), ..., C_(p_k). The proof of unique factorisation writes out part 1 again rather than citing it, so that no count of prime factors is presupposed.
  - id: grp.series.schreier-refinement
    reason: Proof A starts from equivalent refinements of the two composition series.
  - id: grp.series.refine-to-composition-series
    reason: Proof A of additivity refines G > N > 1 to a composition series. No proof of the theorem itself uses it except through the refinement theorem in Proof A.
  - id: x.grp.series.composition-series.13
    reason: Proof B of the theorem uses part (b) to give M ∩ N a composition series. Proof D of the theorem and Proof B of additivity cut a composition series of G by a normal subgroup N, giving composition series of N and G/N in which each factor of the given series appears on exactly one side.
  - id: grp.series.splicing-series
    reason: Proof A of additivity splits a composition series through N into a series of G/N and a series of N; Proof A of the theorem on products splices a series of H under a series of G.
  - id: grp.series.series-on-subgroups-and-quotients
    reason: Exercise 8 restricts a composition series of M to the normal subgroup M ∩ N; Exercise 14 restricts and projects a normal series.
  - id: grp.series.order-from-factors
    reason: Unique factorisation, the false statements whose witnesses need a least order, and Exercises 4, 10, 11 and 15 use that the order of a finite group is the product of the orders of its composition factors.
  - id: grp.homs.simple-group
    reason: Composition factors are simple; the trivial group is not simple, so a factor of a composition series is never trivial.
  - id: grp.homs.maximal-normal-subgroup
    reason: The diamond lemma, Proofs B and C of the theorem and Exercise 2 use that a normal subgroup M is a maximal normal subgroup exactly when G/M is simple.
  - id: grp.homs.simple-abelian
    reason: The existence half of unique factorisation, the pair and Exercise 4 use that an abelian simple group has prime order.
  - id: grp.homs.second-isomorphism
    reason: Proof A of the diamond lemma gets G/M ≅ N/(M ∩ N) from G = MN.
  - id: grp.homs.third-isomorphism
    reason: Proof A of additivity identifies (G_i/N)/(G_(i+1)/N) with G_i/G_(i+1).
  - id: grp.homs.first-isomorphism
    reason: Proof B of the diamond lemma and Proof A of the theorem on products find a quotient as the image of a homomorphism.
  - id: grp.homs.correspondence
    reason: Proof B of the diamond lemma gets MN = G from MN/D = G/D.
  - id: grp.cosets.index-two-normal
    reason: The pair and Exercises 1, 3 and 4 use that a subgroup of index 2 is normal (in Exercise 4, for the steps Q > <J> > Z > 1).
  - id: grp.cosets.normal-intersection-and-product
    reason: The diamond lemma uses that MN and M ∩ N are normal when M and N are.
  - id: grp.products.direct-product
    reason: The theorem on products and Exercises 1, 13 and 16 are about direct products.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The proof of unique factorisation uses directly that C_n has exactly one subgroup of each order d dividing n, the set of solutions of x^d = e, and so builds a chain of subgroups from any ordering of the prime factors.
  - id: grp.classification.order-up-to-7
    reason: The least witnesses of three false statements, and Exercise 5, use the list of the groups of order at most 7.
  - id: grp.sylow.no-simple-below-60
    reason: Used to show that A_5 is a least witness for two false statements, and in Exercise 4 to show that every composition factor of a group of order 48 has prime order.
  - id: grp.cosets.lagrange
    reason: The proof of unique factorisation finds the orders of the factors of a chain in C_n; the minimality arguments for the two false statements with witness A_5, the remark on Euclid's lemma, and Exercises 14 and 15 use that the order of a subgroup or quotient divides the order of the group.
  - id: grp.linear.order-of-gl
    reason: Exercise 4 counts the invertible 2 x 2 matrices over F_3.
  - id: grp.classification.order-8
    reason: The example of the groups of order 8 uses the list of the five groups.
  - id: x.grp.series.composition-series.12
    reason: The example of the groups of order 8 uses that a group of order p^n has n composition factors, all C_p.
  - id: grp.series.abelian-composition-series
    reason: Exercise 13(b) uses that an infinite abelian group has no composition series.
  - id: grp.products.order-pq-inside-affine-group
    reason: Exercise 17 uses the non-abelian group of order pq when p divides q - 1.
  - id: grp.homs.n-over-c
    reason: Exercise 17 embeds G/C_G(M) in Aut(M).
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Exercise 17 deduces that G is abelian from a cyclic quotient by a central subgroup.
  - id: grp.zoo.cn-automorphisms
    reason: Exercise 17 uses that the automorphism group of a cyclic group of order m has order phi(m).
  - id: grp.cosets.euler-phi
    reason: Exercise 17 uses Euler's function and phi(p^a) = p^(a-1)(p - 1).
  - id: grp.products.crt-units
    reason: Exercise 17 uses that phi(mn) = phi(m) phi(n) for coprime m and n, to write phi(n) as a product over the prime powers dividing n.
  - id: grp.cosets.coprime-orders-meet-trivially
    reason: Exercise 17 shows that a product of commuting elements of coprime orders has order the product of the orders, using that the cyclic subgroups they generate meet trivially.
  - id: grp.actions.cauchy
    reason: Exercise 17 finds an element of each prime order in an abelian group of squarefree order.
  - id: grp.permutations.an-simple
    reason: The examples of S_5, A_5 and C_2 × A_5 use that A_5 is simple.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The example of S_5 uses that its normal subgroups are 1, A_5 and S_5.
  - id: grp.linear.psl-simple
    reason: The remark on SL_2(F_5) in Exercise 5 uses that PSL_2(F_5), of order 60, is simple.
techniques: [tech.induct-along-a-series, tech.take-a-maximal-normal-subgroup, tech.slide-across-the-diamond, tech.induct-on-the-order, tech.restrict-and-project-a-series, tech.map-into-a-product-by-components, tech.assemble-from-normal-subgroup-and-quotient, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.choose-an-extremal-object, tech.drop-a-hypothesis, tech.multiply-by-a-normal-subgroup]
connections:
  - from: grp.series.jordan-holder
    rel: uses
    to: grp.series.schreier-refinement
    reason: Proof A takes equivalent refinements of two composition series and notes that a composition series can gain only repeated terms.
  - from: grp.series.two-maximal-normal-subgroups
    rel: uses
    to: grp.homs.second-isomorphism
    reason: G = MN gives G/M ≅ N/(M ∩ N), and symmetrically G/N ≅ M/(M ∩ N).
  - from: grp.series.jordan-holder
    rel: same-idea-as
    to: grp.free.reduced-words
    reason: Proof B joins two different first steps of composition series through M ∩ N and inducts on length; uniqueness of the reduced form of a word is proved by the same diamond argument with induction on length.
  - from: grp.series.arithmetic-from-jordan-holder
    rel: specialises
    to: grp.series.jordan-holder
    reason: Unique factorisation of n into primes is the theorem for the cyclic group C_n, whose composition series correspond to orderings of the prime factors of n.
  - from: grp.series.operator-jordan-holder
    rel: generalises
    to: grp.series.jordan-holder
    reason: Proofs A and B use only products, intersections and the second isomorphism theorem, so they go through for subgroups invariant under a set of operators; the theorem here is the case with no operators.
  - from: grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups
    rel: same-idea-as
    to: grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups
    reason: Both compare two series that differ at their first step (two maximal normal subgroups at the top, two minimal normal subgroups at the bottom) by passing through the intersection or the product of the two.
  - from: grp.series.length-additive
    rel: uses
    to: grp.series.refine-to-composition-series
    reason: Proof A refines G > N > 1 to a composition series and reads off the factors above and below N.
  - from: grp.linear.psl-simple
    rel: illuminates
    to: grp.series.composition-factors
    reason: Apart from two small exceptions, the composition factors of GL_n(F_q) are PSL_n(F_q) and cyclic groups of prime order; Exercise 4 is the case n = 2, q = 3, one of the exceptions.
checks:
  scripts: [checks/jordan_holder.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 12 changed units and units with an error or gap, and the assumes list"}
---

# The Jordan–Hölder theorem

Throughout, series are written downwards, $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$, as in [[grp.series.subnormal-subgroup]]. The *length* of a series is $n$, the number of steps, and it counts repeated terms: a repeated term gives a trivial factor. Where the number of non-trivial factors is meant, this lesson says so in those words. A composition series has no repeated terms ([[grp.series.composition-series]]), so for it the two numbers agree. $D_n$ is the dihedral group of order $2n$, generated by a rotation $r$ of order $n$ and a reflection $s$ with $s r s^{-1} = r^{-1}$. For a divisor $d$ of $n$, $U_d$ is the subgroup of order $d$ of $C_n$.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-c12-and-d4 check=attacked,script -->
**Two groups, all their composition series.**

*Case 1: $C_{12}$.* By [[grp.series.composition-series-of-cyclic-groups]], $C_{12}$ has exactly three composition series, one for each ordering of the prime factors $2, 2, 3$ of $12$:

| Series | Orders of the terms | Factors, from the top |
|---|---|---|
| $C_{12} > U_6 > U_3 > 1$ | $12, 6, 3, 1$ | $C_2, C_2, C_3$ |
| $C_{12} > U_6 > U_2 > 1$ | $12, 6, 2, 1$ | $C_2, C_3, C_2$ |
| $C_{12} > U_4 > U_2 > 1$ | $12, 4, 2, 1$ | $C_3, C_2, C_2$ |

*Case 2: $D_4$.* $D_4 = \langle r, s \rangle$ has order $8$. A composition series starts $D_4 > M$ with $D_4/M$ simple. $D_4$ itself is not simple, since $\langle r \rangle$ is a normal subgroup of index $2$, and a group of order $4$ is abelian of order not a prime, so not simple ([[grp.homs.simple-abelian]]). So $D_4/M$ has order $2$ and $M$ is one of the three subgroups of index $2$: $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. Each has order $4$, so the next term is any subgroup $K$ of order $2$ of $M$, normal in $M$ because $M$ is abelian. The cyclic group $\langle r \rangle$ has one such $K$, namely $\langle r^2 \rangle$; each of the other two is a copy of $V_4$ and has three. So $D_4$ has $1 + 3 + 3 = 7$ composition series:

$$D_4 > \langle r \rangle > \langle r^2 \rangle > 1, \qquad D_4 > \langle r^2, s \rangle > K > 1 \ \ (K = \langle r^2 \rangle, \langle s \rangle, \langle r^2 s \rangle), \qquad D_4 > \langle r^2, rs \rangle > K > 1 \ \ (K = \langle r^2 \rangle, \langle rs \rangle, \langle r^3 s \rangle).$$

Five different subgroups of order $2$ occur as third terms, and $\langle s \rangle$ among them is not even normal in $D_4$. Every factor is $C_2$.

**Prompt.** In each case the series differ in their terms, and in Case 1 the factors come in different orders. Write down, for each series, the list of its factors. What is the same for all the series of one group? Is there anything in Case 2 that the list of factors does not tell you about $D_4$?

<details>
<summary>What the two cases share</summary>

In both cases every composition series has the same length, $3$, and the same factors counted with multiplicity: $C_2$ twice and $C_3$ once for $C_{12}$, in any of the three orders; $C_2$ three times for $D_4$. The terms of the series, and the order of the factors, depend on the series; the list of factors up to order does not. That is the Jordan–Hölder theorem, [[grp.series.jordan-holder]].

The list does not determine the group. The factors of $D_4$ are those of $C_8$, of $C_4 \times C_2$, of $C_2 \times C_2 \times C_2$ and of $Q_8$ ([[grp.series.eg-groups-of-order-8]]). Nor does it determine the number of composition series: $C_8$ has one, $D_4$ has seven.

</details>

## Statements

<!-- unit: kind=theorem id=grp.series.equivalence-ignores-trivial-factors check=attacked -->
**Lemma (trivial factors, and deleting repetitions).** Let $S$ be a subnormal series $G = G_0 \ge G_1 \ge \cdots \ge G_a = 1$ and $T$ a subnormal series $G = H_0 \ge \cdots \ge H_b = 1$ of a group $G$. A factor $G_i / G_{i+1}$ is trivial exactly when $G_i = G_{i+1}$.

1. Delete from $S$ every term that equals the term before it. The result, $S^\circ$, is a subnormal series of $G$ without repeated terms. Its factors are the non-trivial factors of $S$, in the same order, so its length is the number of non-trivial factors of $S$.
2. If $S$ and $T$ are equivalent, then $S^\circ$ and $T^\circ$ are equivalent, and $S$ and $T$ have the same number of trivial factors.
3. If $S^\circ$ and $T^\circ$ are equivalent and $a = b$, then $S$ and $T$ are equivalent.

So $S$ and $T$ are equivalent exactly when they have the same length and the same non-trivial factors, up to order and isomorphism and counted with multiplicity. Trivial factors enter only through the length.

<!-- unit: kind=theorem id=grp.series.two-maximal-normal-subgroups check=attacked -->
**Lemma (two maximal normal subgroups: the diamond).** Let $M$ and $N$ be two different maximal normal subgroups of a group $G$, and put $D = M \cap N$. Then

1. $G = MN$;
2. $G/M \cong N/D$ and $G/N \cong M/D$;
3. $D$ is a maximal normal subgroup of $M$ and of $N$;
4. $G/D \cong G/M \times G/N$.

The name comes from the picture: $G$ at the top, $M$ and $N$ on either side, $D$ at the bottom, and opposite sides of the diamond give isomorphic quotients. Statement 2 uses only that $M$ is a maximal normal subgroup and $N$ a normal subgroup not contained in $M$, for $G/M \cong N/D$ (Exercise 2).

<!-- unit: kind=theorem id=grp.series.jordan-holder check=attacked -->
**Theorem (Jordan–Hölder).** Let $G$ be a group that has a composition series, finite or not. Any two composition series

$$G = G_0 > G_1 > \cdots > G_n = 1 \qquad \text{and} \qquad G = H_0 > H_1 > \cdots > H_m = 1$$

of $G$ are equivalent: $n = m$, and there is a bijection $\sigma$ of $\lbrace 0, 1, \dots, n-1 \rbrace$ with $G_i / G_{i+1} \cong H_{\sigma(i)} / H_{\sigma(i)+1}$ for every $i$.

*How the factors are counted.* A composition series has no repeated terms, so its length is its number of factors and every factor is non-trivial. The bijection $\sigma$ matches factors one to one, so a simple group that occurs $k$ times among the factors of one series occurs exactly $k$ times among the factors of the other. Conversely, if for every simple group $S$ the two series have the same number of factors isomorphic to $S$, a bijection $\sigma$ exists: match the factors isomorphic to $S$ in any way, for each $S$. So the theorem says that the list of factors, up to isomorphism and order and with multiplicity, depends only on $G$.

The theorem says nothing about a group without a composition series ([[grp.series.eg-integers-no-composition-series]]), nor about series that are not composition series ([[grp.series.false-same-length-series-are-equivalent]], [[grp.series.false-unrefinable-series-are-equivalent]]).

<!-- unit: kind=definition id=grp.series.composition-factors check=attacked -->
**Definition (composition factors and composition length).** Let $G$ have a composition series. For a simple group $S$, let $m_S(G)$ be the number of factors of a composition series of $G$ that are isomorphic to $S$; by [[grp.series.jordan-holder]] it is the same for every composition series. The *composition factors* of $G$ are the simple groups $S$ with $m_S(G) > 0$, up to isomorphism, each counted $m_S(G)$ times; they form a multiset. The *composition length* $l(G)$ is the number of composition factors counted with multiplicity, $\sum_S m_S(G)$, which is the length of every composition series of $G$.

The trivial group has $l(1) = 0$ and no composition factors. A group is simple exactly when $l(G) = 1$. A group with no composition series has no composition factors and no composition length in this sense.

<!-- unit: kind=theorem id=grp.series.length-additive check=attacked -->
**Theorem (composition factors of a normal subgroup and its quotient).** Let $G$ have a composition series and let $N \trianglelefteq G$. Then $N$ and $G/N$ have composition series, and for every simple group $S$

$$m_S(G) = m_S(N) + m_S(G/N), \qquad \text{so} \qquad l(G) = l(N) + l(G/N).$$

If $H$ is a subnormal subgroup of $G$, then $H$ has a composition series and $m_S(H) \le m_S(G)$ for every simple $S$: the composition factors of $H$ are among those of $G$, with multiplicity.

The word "subnormal" cannot be dropped ([[grp.series.false-subgroup-factors-among-group-factors]]).

<!-- unit: kind=theorem id=grp.series.composition-factors-of-products check=attacked -->
**Theorem (direct products).** Let $G$ and $H$ be groups. Then $G \times H$ has a composition series if and only if both $G$ and $H$ have one, and then $m_S(G \times H) = m_S(G) + m_S(H)$ for every simple $S$, so $l(G \times H) = l(G) + l(H)$.

<!-- unit: kind=theorem id=grp.series.arithmetic-from-jordan-holder check=attacked -->
**Theorem (unique factorisation, from Jordan–Hölder).** Every integer $n \ge 1$ is a product of primes $n = p_1 p_2 \cdots p_k$ (the empty product, $k = 0$, for $n = 1$), and if also $n = q_1 \cdots q_l$ with every $q_j$ prime, then $k = l$ and the $q_j$ are the $p_i$ in some order. This follows from [[grp.series.jordan-holder]] for the cyclic group $C_n$, with no other use of arithmetic than division with remainder.

## Proofs

<!-- unit: kind=proof id=grp.series.equivalence-ignores-trivial-factors.proof-isomorphisms-preserve-triviality of=grp.series.equivalence-ignores-trivial-factors check=attacked -->
**Proof of the lemma on trivial factors.**

*Idea.* Equal terms of a descending chain sit next to each other, so deleting the repeats removes exactly the trivial factors; and an isomorphism never matches a trivial group with a non-trivial one.

A factor $G_i / G_{i+1}$ has one element exactly when $G_{i+1} = G_i$.

*1.* If $G_i = G_k$ with $i < k$, then every $G_j$ with $i \le j \le k$ satisfies $G_i \ge G_j \ge G_k = G_i$, so $G_j = G_i$: equal terms form a block of consecutive positions. Deleting every term equal to the one before it keeps the first term of each block. If one block ends at position $k$, so that $G_{k+1} \ne G_k$, the next term kept is $G_{k+1}$, and the term kept just before it equals $G_k$. So two consecutive terms of $S^\circ$ are $G_k$ and $G_{k+1}$ for an index $k$ with $G_k \ne G_{k+1}$, and every such index arises exactly once, in order. Each kept pair satisfies $G_{k+1} \trianglelefteq G_k$, because $S$ is subnormal. So $S^\circ$ is a subnormal series without repeated terms, and its factors are the factors $G_k / G_{k+1}$ with $G_k \ne G_{k+1}$, that is, the non-trivial factors of $S$, in their order in $S$.

*2.* As $S$ and $T$ are equivalent, $a = b$ and there is a bijection $\sigma$ of $\lbrace 0, \dots, a-1 \rbrace$ with $G_i / G_{i+1} \cong H_{\sigma(i)} / H_{\sigma(i)+1}$. Isomorphic groups have the same number of elements, so $\sigma$ sends the indices of trivial factors of $S$ to indices of trivial factors of $T$, and the indices of non-trivial factors to indices of non-trivial factors. As $\sigma$ is a bijection, $S$ and $T$ have the same number of non-trivial factors, and so, having the same length $a$, the same number of trivial ones. Restricted to the indices of non-trivial factors, $\sigma$ is a bijection between them, and by 1 these are the factors of $S^\circ$ and of $T^\circ$, which have the same length. So $S^\circ$ and $T^\circ$ are equivalent.

*3.* If $S^\circ$ and $T^\circ$ are equivalent, they have the same length $c$, so $S$ and $T$ each have $c$ non-trivial factors, and, as $a = b$, each has $a - c$ trivial factors. Match the non-trivial factors by the given bijection (through 1) and the trivial factors in any way; all trivial groups are isomorphic. This is a bijection of $\lbrace 0, \dots, a-1 \rbrace$ of the kind required. $\blacksquare$

*Uses.* [[grp.series.subnormal-subgroup]], [[grp.series.refinement]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.two-maximal-normal-subgroups.proof-product-is-normal-and-larger of=grp.series.two-maximal-normal-subgroups check=attacked -->
**Proof A of the diamond lemma: the product is too large to be proper.**

*Idea.* $MN$ is a normal subgroup that contains $M$ and is not $M$, so it is $G$; then the second isomorphism theorem reads off the opposite sides of the diamond.

*1.* $M$ and $N$ are normal, so $MN$ is a normal subgroup of $G$ and $D = M \cap N$ is normal in $G$ ([[grp.cosets.normal-intersection-and-product]]). Suppose $N \le M$. Then $N \le M < G$ with $N$ a maximal normal subgroup and $M$ normal, so $M = N$, which is excluded. So $N \not\le M$, and $M < MN \trianglelefteq G$. Since $M$ is a maximal normal subgroup, $MN = G$.

*2.* By the second isomorphism theorem ([[grp.homs.second-isomorphism]]) applied to the subgroup $N$ and the normal subgroup $M$,

$$G/M = MN/M \cong N/(N \cap M) = N/D .$$

Exchanging the roles of $M$ and $N$ gives $G/N \cong M/D$.

*3.* $D$ is normal in $G$, so in $M$. By 2, $M/D \cong G/N$, which is simple because $N$ is a maximal normal subgroup ([[grp.homs.maximal-normal-subgroup]]). So $D$ is a maximal normal subgroup of $M$, by the same equivalence. Likewise for $N$.

*4.* The map $\varphi : G \to G/M \times G/N$, $g \mapsto (gM, gN)$, is a homomorphism with kernel $M \cap N = D$. It is onto: given $(xM, yN)$, write $x^{-1} y = mn$ with $m \in M$ and $n \in N$, using $G = MN$ from 1. Put $g = xm = y n^{-1}$. Then $gM = xM$ and $gN = yN$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $G/D \cong G/M \times G/N$. $\blacksquare$

*Uses.* [[grp.cosets.normal-intersection-and-product]], [[grp.homs.second-isomorphism]], [[grp.homs.maximal-normal-subgroup]], and for 4 [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients of=grp.series.two-maximal-normal-subgroups check=attacked -->
**Proof B of the diamond lemma: map into the product of the two simple quotients.**

*Idea.* $G/D$ embeds in $G/M \times G/N$, a product of two simple groups. The image is a subgroup that maps onto each factor; since $M \ne N$ it is not the graph of an isomorphism, and that forces it to be everything. The other statements are then read off the product.

Write $P = G/M$ and $Q = G/N$, both simple, and let $\varphi : G \to P \times Q$, $g \mapsto (gM, gN)$. It is a homomorphism with kernel $D$, so $G/D \cong \varphi(G)$ by the first isomorphism theorem. Let $\pi_P$ and $\pi_Q$ be the two projections; $\pi_P \circ \varphi$ is the quotient map $G \to P$, so $\varphi(G)$ maps onto $P$, and likewise onto $Q$.

Let $K = \varphi(G) \cap (1 \times Q)$, the elements of the image with first coordinate trivial. It is the image under $\varphi$ of $M$, since $\varphi(g)$ has first coordinate trivial exactly when $g \in M$; so $K = \lbrace (1, mN) : m \in M \rbrace$. As $M$ is normal in $G$, its image $MN/N$ is a normal subgroup of the simple group $Q$, so it is $1$ or $Q$. If it were $1$, then $M \le N$, and $M = N$ because $M$ is a maximal normal subgroup and $N \ne G$; this is excluded. So $K = 1 \times Q$, and $\varphi(G)$ contains $1 \times Q$. It also contains, for each $p \in P$, an element $(p, q)$, hence $(p, q)(1, q^{-1}) = (p, 1)$. So $\varphi(G) = P \times Q$, which is statement 4.

Now read off the rest. The kernel of $G \to P$ is $M$, and its image in $G/D \cong P \times Q$ is the kernel of the projection to $P$, namely $1 \times Q$. So $M/D \cong 1 \times Q \cong Q = G/N$, and symmetrically $N/D \cong G/M$: statement 2. Both are simple, so $D$ is a maximal normal subgroup of $M$ and of $N$ ([[grp.homs.maximal-normal-subgroup]]): statement 3. Finally $MN/D$ contains $M/D$ and $N/D$, that is $1 \times Q$ and $P \times 1$ inside $P \times Q$, so $MN/D$ is all of $G/D$ and $MN = G$ by the correspondence of subgroups containing $D$ ([[grp.homs.correspondence]]): statement 1. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.homs.maximal-normal-subgroup]], [[grp.homs.correspondence]], [[grp.products.direct-product]].
*Packaging.* Direct; the key step is a dichotomy forced by simplicity.

**Comparing the two proofs of the diamond lemma.** Proof A finds $G = MN$ first, by maximality, and then uses the second isomorphism theorem for each side of the diamond. Proof B starts from the map into the product of the two simple quotients; its key step is that $MN/N$, the image of $M$ in the simple group $Q$, is $1$ or $Q$, and it reads statements 1 to 3 off the product only after showing that the map is onto. Both arguments extend to $k$ maximal normal subgroups $M_1, \dots, M_k$, one quotient at a time. Suppose the map $\varphi_J$ from $G$ to the product of the $G/M_j$ with $j$ in a set $J$ is onto, put $D_J = \bigcap_{j \in J} M_j$, and take $i \notin J$. In Proof A's form: $D_J M_i$ is a normal subgroup containing $M_i$, so it is $M_i$ or $G$, and if it is $G$ coordinates are lifted as in step 4 of Proof A. In Proof B's form: the image $D_J M_i / M_i$ of $D_J$ in the simple group $G/M_i$ is $1$ or $G/M_i$, and if it is $G/M_i$ the image of $G$ in the larger product contains $1 \times G/M_i$, and so is everything. In either form, what does not extend is the exclusion of the first case. For $k = 2$, $D_J = M_1 \le M_2$ would force $M_1 = M_2$; for $k \ge 3$, $D_J \le M_i$ can happen (the three subgroups of order $2$ of $V_4$), so $G/(M_1 \cap \cdots \cap M_k)$ is a direct product of only some of the $G/M_i$, and the proof of that (Exercise 16) must choose the set $J$. Proof A is the one that generalises to modular lattices, where there is no product of quotients but there is a join $M \vee N$ and the second isomorphism theorem becomes the statement that the intervals $[M, M \vee N]$ and $[M \wedge N, N]$ are isomorphic.

<!-- unit: kind=proof id=grp.series.jordan-holder.proof-equivalent-refinements-of-unrefinable-series of=grp.series.jordan-holder check=attacked -->
**Proof A of the Jordan–Hölder theorem: refine both series and count the repetitions.**

*Idea.* The refinement theorem gives two equivalent refinements. A composition series cannot be properly refined, so its refinement only repeats terms: it has the same non-trivial factors as the composition series, padded with trivial ones. Equivalent series have the same non-trivial factors.

Let $S$ be $G = G_0 > \cdots > G_n = 1$ and $T$ be $G = H_0 > \cdots > H_m = 1$, two composition series of $G$. By the Schreier refinement theorem ([[grp.series.schreier-refinement]]) there are subnormal series $S^\ast$ refining $S$ and $T^\ast$ refining $T$ that are equivalent; let $L$ be their common length.

*The factors of $S^\ast$.* $S^\ast$ is a subnormal refinement of $S$, and $S$ is a composition series, so $S$ has no proper subnormal refinement ([[grp.series.composition-iff-unrefinable]]). So $S^\ast$ is not a proper refinement: every term of $S^\ast$ is a term of $S$. By the definition of refinement ([[grp.series.refinement]]) there are positions $0 = j_0 < j_1 < \cdots < j_n = L$ with $G_i$ at position $j_i$ of $S^\ast$. Fix $i < n$ and look at the terms of $S^\ast$ at the positions from $j_i$ to $j_{i+1}$. They descend from $G_i$ to $G_{i+1}$, and each is a term of $S$ lying between $G_i$ and $G_{i+1}$. The terms of $S$ strictly decrease, so the only terms of $S$ between $G_i$ and $G_{i+1}$ are these two. So this stretch of $S^\ast$ reads $G_i, \dots, G_i, G_{i+1}, \dots, G_{i+1}$: exactly one of its steps has factor $G_i / G_{i+1}$, and all its other steps have trivial factors. Taking all $i$, the non-trivial factors of $S^\ast$ are $G_0/G_1, \dots, G_{n-1}/G_n$, each once, and the other $L - n$ factors are trivial. In the notation of [[grp.series.equivalence-ignores-trivial-factors]], $(S^\ast)^\circ = S$.

*The factors of $T^\ast$.* In the same way $(T^\ast)^\circ = T$: its non-trivial factors are the $m$ factors of $T$, and the other $L - m$ are trivial.

*Conclusion.* $S^\ast$ and $T^\ast$ are equivalent, so by part 2 of [[grp.series.equivalence-ignores-trivial-factors]], $(S^\ast)^\circ = S$ and $(T^\ast)^\circ = T$ are equivalent. $\blacksquare$

*Uses.* [[grp.series.schreier-refinement]], [[grp.series.composition-iff-unrefinable]], [[grp.series.refinement]], [[grp.series.equivalence-ignores-trivial-factors]].
*Packaging.* Direct; no induction.

<!-- unit: kind=proof id=grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups of=grp.series.jordan-holder check=attacked -->
**Proof B of the Jordan–Hölder theorem: induction on length through two maximal normal subgroups.**

*Idea.* The second terms $M$ and $N$ of the two series are maximal normal subgroups. If they are equal, induct inside $M$. If not, pass both series through $D = M \cap N$: by the diamond lemma the two new series differ only by swapping their top two factors, and induction inside $M$ and inside $N$ joins each old series to its new one.

We prove, by strong induction on $n \ge 0$, the statement

> $P(n)$: if a group $G$ has a composition series $S$ of length $n$, then every composition series of $G$ is equivalent to $S$.

The statement is about every group at once, and that is what lets the induction be applied to subgroups of $G$.

*Base, $n = 0$.* Then $G = G_0 = 1$, and the only series of the trivial group without repeated terms is $1$ itself, of length $0$.

*Step.* Let $n \ge 1$ and suppose $P(k)$ for all $k < n$. Let $S$ be $G = G_0 > G_1 > \cdots > G_n = 1$ and $T$ be $G = H_0 > \cdots > H_m = 1$, composition series of $G$. As $n \ge 1$, $G \ne 1$, so $m \ge 1$. Put $M = G_1$ and $N = H_1$. As $G/M$ and $G/N$ are simple, $M$ and $N$ are maximal normal subgroups of $G$ ([[grp.homs.maximal-normal-subgroup]]).

*Case $M = N$.* $M$ has the composition series $M = G_1 > \cdots > G_n = 1$ of length $n - 1$, and also $M = H_1 > \cdots > H_m = 1$. By $P(n-1)$ these are equivalent: $m - 1 = n - 1$, and there is a bijection matching their factors. Extend it by matching the top factor $G/M$ of $S$ with the top factor $G/N = G/M$ of $T$. So $S$ and $T$ are equivalent.

*Case $M \ne N$.* Put $D = M \cap N$. By the diamond lemma [[grp.series.two-maximal-normal-subgroups]], $G/M \cong N/D$, $G/N \cong M/D$, and $D$ is a maximal normal subgroup of $M$ and of $N$, so $M/D$ and $N/D$ are simple. $D$ is a normal subgroup of $M$, and $M$ has the composition series $M = G_1 > \cdots > G_n = 1$, so $D$ has a composition series $D = D_0 > D_1 > \cdots > D_k = 1$. This is part (b) of [[x.grp.series.composition-series.13]], applied in the group $M$ to the normal subgroup $D$; Exercise 8 gives a direct argument. Neither uses the refinement theorem. (This case needs $n \ge 2$. If $n = 1$, then $G = G_0/G_1$ is simple, its only maximal normal subgroup is $1$, and $M = N = 1$, which is the first case.) Consider

$$S' : \ G > M > D > D_1 > \cdots > D_k = 1, \qquad T' : \ G > N > D > D_1 > \cdots > D_k = 1 .$$

Each step is a normal subgroup with simple quotient, so both are composition series of $G$, of length $k + 2$.

- *$S$ is equivalent to $S'$.* In $M$, both $M > G_2 > \cdots > G_n = 1$ (length $n - 1$) and $M > D > D_1 > \cdots > D_k = 1$ (length $k + 1$) are composition series. By $P(n-1)$ they are equivalent; in particular $k + 1 = n - 1$. Adding the common top factor $G/M$ shows that $S$ and $S'$ are equivalent.
- *$S'$ is equivalent to $T'$.* Their factors are $G/M, M/D, D_0/D_1, \dots$ and $G/N, N/D, D_0/D_1, \dots$. Match position $0$ of $S'$ with position $1$ of $T'$ ($G/M \cong N/D$), position $1$ with position $0$ ($M/D \cong G/N$), and every later position with itself.
- *$T'$ is equivalent to $T$.* $N$ has the composition series $N > D > D_1 > \cdots > D_k = 1$, of length $k + 1 = n - 1$. By $P(n-1)$, applied to $N$ with this series, the composition series $N = H_1 > \cdots > H_m = 1$ of $N$ is equivalent to it; in particular $m - 1 = n - 1$. Adding the common top factor $G/N$ shows that $T'$ and $T$ are equivalent.

Equivalence of series is transitive: compose the bijections. So $S$ is equivalent to $T$. This proves $P(n)$, and the theorem follows. $\blacksquare$

*Uses.* [[grp.series.two-maximal-normal-subgroups]], [[grp.homs.maximal-normal-subgroup]], [[x.grp.series.composition-series.13]] (only that a normal subgroup of a group with a composition series has one), [[grp.series.composition-series]], [[grp.series.refinement]] (the definition of equivalence, used with its transitivity).
*Packaging.* Strong induction on the length of one composition series, with the statement quantified over all groups. The point to watch is the third bullet: nothing is known in advance about the length of $T$, so the induction hypothesis is applied to $N$ through the series $N > D > \cdots$, whose length $n - 1$ was found in the first bullet.

<!-- unit: kind=proof id=grp.series.jordan-holder.proof-induction-on-the-order of=grp.series.jordan-holder check=attacked -->
**Proof C of the Jordan–Hölder theorem, for finite groups: the same diamond, by induction on the order.**

*Idea.* As in Proof B, but induct on $|G|$. Then $M$ and $N$ are smaller than $G$ whatever their series look like, and $D$ has a composition series because it is finite.

Let $G$ be finite, and suppose the theorem holds for all groups of order less than $|G|$. If $G = 1$ its only composition series is $1$. Otherwise let $S$ and $T$ be composition series with second terms $M$ and $N$, maximal normal subgroups of $G$, both of order less than $|G|$. If $M = N$, the parts of $S$ and $T$ below $M$ are composition series of $M$, equivalent by the hypothesis on $M$; add the common top factor. If $M \ne N$, let $D = M \cap N$; it is finite, so it has a composition series $D > D_1 > \cdots > 1$ ([[grp.series.composition-series-exists]]). Form $S'$ and $T'$ as in Proof B. By the hypothesis on $M$, the part of $S$ below $M$ is equivalent to $M > D > D_1 > \cdots > 1$, so $S$ is equivalent to $S'$; by the hypothesis on $N$, $T$ is equivalent to $T'$; and $S'$, $T'$ are equivalent by the diamond lemma [[grp.series.two-maximal-normal-subgroups]], swapping the top two factors. $\blacksquare$

*Uses.* [[grp.series.two-maximal-normal-subgroups]], [[grp.series.composition-series-exists]], [[grp.homs.maximal-normal-subgroup]].
*Packaging.* Strong induction on $|G|$. This is the idea of Proof B in another packaging, not a second idea: the induction on the order removes the bookkeeping of lengths, and the price is that it proves the theorem only for finite groups.

<!-- unit: kind=proof id=grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term of=grp.series.jordan-holder check=attacked -->
**Proof D of the Jordan–Hölder theorem: cut one series by the first term of the other below $G$.**

*Idea.* Intersect the terms of $S$ with the first term of $T$ below $G$, $N = H_1$, and multiply them by $N$. Each factor of $S$ survives on exactly one side: inside $N$ or in $G/N$. Since $G/N$ is simple, exactly one factor of $S$ goes to the quotient side and it is isomorphic to $G/N$; the others make a composition series of $N$, and induction compares it with the rest of $T$.

We prove $P(n)$ of Proof B by strong induction on $n$; the base $n = 0$ is as there. Let $n \ge 1$, assume $P(k)$ for $k < n$, and let $S$ be $G = G_0 > \cdots > G_n = 1$ and $T$ be $G = H_0 > H_1 > \cdots > H_m = 1$, composition series of $G$; $m \ge 1$ as $G \ne 1$. Put $N = H_1$, a normal subgroup of $G$ with $G/N$ simple.

For each $i$ put $A_i = N \cap G_i$ and $B_i = G_i N$. By [[x.grp.series.composition-series.13]], each index $i \in \lbrace 0, \dots, n-1 \rbrace$ falls in exactly one of two cases: in the first, $A_i \ne A_{i+1}$ and $A_i / A_{i+1} \cong G_i / G_{i+1}$, while $B_i = B_{i+1}$; in the second, $B_i \ne B_{i+1}$ and $B_i / B_{i+1} \cong G_i / G_{i+1}$, while $A_i = A_{i+1}$. Deleting repeated terms from $N = A_0 \ge \cdots \ge A_n = 1$ gives a composition series $S_N$ of $N$ whose factors are the $G_i / G_{i+1}$ for $i$ in the first case; deleting repeated terms from $G/N = B_0/N \ge \cdots \ge B_n/N = 1$ gives a composition series of $G/N$ whose factors are the $G_i / G_{i+1}$ for $i$ in the second case.

$G/N$ is simple, and a simple group $Q$ has exactly one composition series, $Q > 1$: the term after $Q$ is a normal subgroup $K \ne Q$ with $Q/K$ simple, so $K = 1$. So exactly one index $i_0$ is in the second case, and $G_{i_0} / G_{i_0+1} \cong G/N$. The other $n - 1$ indices are in the first case, so $S_N$ has length $n - 1$.

By $P(n-1)$ applied to $N$ and $S_N$, the composition series $N = H_1 > \cdots > H_m = 1$ of $N$ is equivalent to $S_N$; so $m - 1 = n - 1$, and there is a bijection from the indices $i \ne i_0$ to $\lbrace 1, \dots, m-1 \rbrace$ matching $G_i / G_{i+1}$ with an isomorphic factor $H_j / H_{j+1}$. Extend it by $i_0 \mapsto 0$, which matches $G_{i_0} / G_{i_0+1} \cong G/N = H_0 / H_1$. This is a bijection of $\lbrace 0, \dots, n-1 \rbrace$ showing that $S$ and $T$ are equivalent. $\blacksquare$

*Uses.* [[x.grp.series.composition-series.13]] (which uses the second isomorphism theorem and Dedekind's law), [[grp.series.equivalence-ignores-trivial-factors]] (part 1, deleting repeated terms), [[grp.series.refinement]] (the definition of equivalence). That $G/N$ is simple comes from $T$ being a composition series; the proof does not need the name "maximal normal subgroup".
*Packaging.* Strong induction on the length of $S$, as in Proof B.

**Comparing the four proofs.** There are three ideas here; Proof C is Proof B with induction on the order in place of induction on length.

- *What each uses.* Proof A needs the refinement theorem, and so the butterfly lemma ([[grp.series.butterfly-grid]]); given that, it is a count of repetitions with no induction, and it is a proof that works word for word for groups with operators ([[grp.series.operator-jordan-holder]]). Proof B needs only the second isomorphism theorem and the fact that normal subgroups of groups with composition series have them, which comes from restricting a composition series (Exercise 8), not from the refinement theorem. Proof D needs the behaviour of one composition series under one normal subgroup, which is the Schreier grid of $S$ against the series $G > N > 1$, not against $T$ (the terms $N \cap G_i$ are not terms of the grid of $S$ against $T$ unless $H_2 = 1$); it repeats this by induction.
- *What each shows that the others hide.* Proof B builds the bijection $\sigma$ step by step. Unwinding its induction, $S$ and $T$ are joined by a chain of composition series of $G$ in which each series differs from the next in exactly one term: in Proof B, $S'$ and $T'$ differ only in their second term, and by induction the passages from $S$ to $S'$ (inside $M$) and from $T'$ to $T$ (inside $N$) are chains of the same kind, with $G$ put on top. Where a term changes, two adjacent factors are exchanged. Proof A shows something different: a refinement of a composition series only repeats its terms. Proof A itself treats two composition series, but its count combines with the refinement theorem applied to an arbitrary subnormal series and a composition series: the composition series side of the two equivalent refinements has the composition factors as its non-trivial factors, so the refinement of the arbitrary series has them too. So every subnormal series of a group with a composition series refines to one whose non-trivial factors are the composition factors, and composition factors control every series ([[grp.series.refine-to-composition-series]]). That stronger statement is the refinement theorem together with Proof A's count, not Proof A alone. Proof D shows which factor of $S$ "is" the top factor of $T$: the one at the unique index where $G_i N \ne G_{i+1} N$.
- *Which generalises.* All three go through for groups with operators. Proof B is the one that reappears elsewhere: the same diamond, with two minimal normal subgroups in place of two maximal ones, proves the uniqueness of chief factors ([[grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups]]), and the same pattern (two different first steps, rejoined below) proves that reduced words are unique ([[grp.free.reduced-words]]). Proofs A and B both carry over to modular lattices of finite length, where the second isomorphism theorem becomes the isomorphism of the intervals $[M, M \vee N]$ and $[M \wedge N, N]$.

<!-- unit: kind=proof id=grp.series.length-additive.proof-composition-series-through-n of=grp.series.length-additive check=attacked -->
**Proof A of additivity: a composition series through $N$.**

*Idea.* Refine $G > N > 1$ to a composition series; the part above $N$ is a composition series of $G/N$ and the part below is one of $N$.

If $N = 1$ then $G/N \cong G$ and $N$ has the composition series $1$ with no factors; if $N = G$ then $G/N$ is trivial; in both cases the statement is immediate. Otherwise $G > N > 1$ is a subnormal series without repeated terms, so it refines to a composition series ([[grp.series.refine-to-composition-series]])

$$G = G_0 > G_1 > \cdots > G_k = N > G_{k+1} > \cdots > G_n = 1 .$$

The part $N = G_k > \cdots > G_n = 1$ is a composition series of $N$, with the factors $G_i / G_{i+1}$ for $i \ge k$. By the splicing theorem ([[grp.series.splicing-series]], part 2), $G/N = G_0/N > G_1/N > \cdots > G_k/N = 1$ is a subnormal series of $G/N$, and by the third isomorphism theorem ([[grp.homs.third-isomorphism]]) its factors $(G_i/N)/(G_{i+1}/N) \cong G_i/G_{i+1}$, for $i < k$, are simple; so it is a composition series of $G/N$. Hence the factors of the composition series of $G$ are those of a composition series of $G/N$ followed by those of a composition series of $N$, and counting the factors isomorphic to $S$ gives $m_S(G) = m_S(G/N) + m_S(N)$. By [[grp.series.jordan-holder]] each of the three numbers is the same for every composition series of its group, so this is a statement about $G$, $N$ and $G/N$, not about the series chosen.

For a subnormal subgroup $H$, take a chain $H = K_d \trianglelefteq K_{d-1} \trianglelefteq \cdots \trianglelefteq K_0 = G$. By induction on $j$, each $K_j$ has a composition series and $m_S(K_j) \le m_S(G)$: the case $j = 0$ is trivial, and if it holds for $K_j$ then, as $K_{j+1} \trianglelefteq K_j$, the first part gives that $K_{j+1}$ has a composition series and $m_S(K_{j+1}) = m_S(K_j) - m_S(K_j / K_{j+1}) \le m_S(K_j)$. $\blacksquare$

*Uses.* [[grp.series.refine-to-composition-series]], [[grp.series.splicing-series]], [[grp.homs.third-isomorphism]], [[grp.series.jordan-holder]].
*Packaging.* Direct, then induction on the length of a chain for the subnormal case.

<!-- unit: kind=proof id=grp.series.length-additive.proof-cut-a-composition-series-by-n of=grp.series.length-additive check=attacked -->
**Proof B of additivity: cut a given composition series by $N$.**

*Idea.* No refinement theorem is needed: intersecting a composition series of $G$ with $N$, and multiplying it by $N$, sends each factor to exactly one side.

Let $G = G_0 > \cdots > G_n = 1$ be a composition series. By [[x.grp.series.composition-series.13]], deleting repeated terms from $(N \cap G_i)_i$ and from $(G_i N / N)_i$ gives composition series of $N$ and of $G/N$, and each index $i$ contributes its factor $G_i / G_{i+1}$, up to isomorphism, to exactly one of the two. So for each simple $S$, the factors of the series of $G$ isomorphic to $S$ are split between the two new series, and $m_S(G) = m_S(N) + m_S(G/N)$, where by [[grp.series.jordan-holder]] each number does not depend on the series used. The subnormal case follows as in Proof A. $\blacksquare$

*Uses.* [[x.grp.series.composition-series.13]], [[grp.series.equivalence-ignores-trivial-factors]] (part 1, deleting repeated terms), [[grp.series.jordan-holder]].
*Packaging.* Direct.

The two proofs differ in where the series through $N$ comes from: Proof A asks the refinement theorem for a composition series with $N$ as a term, Proof B takes any composition series and makes its own series of $N$ and of $G/N$. Proof B is the more economical, and its first half is all that Proof D of the theorem uses.

<!-- unit: kind=proof id=grp.series.composition-factors-of-products.proof-product-of-two-series of=grp.series.composition-factors-of-products check=attacked -->
**Proof A of the theorem on direct products: put one series on top of the other.**

*Idea.* A composition series of $G$ times $H$, followed by $1$ times a composition series of $H$, is a composition series of $G \times H$.

Suppose $G = G_0 > \cdots > G_n = 1$ and $H = H_0 > \cdots > H_k = 1$ are composition series. Consider

$$G \times H = G_0 \times H > G_1 \times H > \cdots > G_n \times H = 1 \times H_0 > 1 \times H_1 > \cdots > 1 \times H_k = 1 \times 1 .$$

$G_{i+1} \times H$ is normal in $G_i \times H$, since conjugating $(g, h)$ by $(x, y)$ conjugates each coordinate. The map $G_i \times H \to G_i / G_{i+1}$, $(g, h) \mapsto g G_{i+1}$, is a surjective homomorphism with kernel $G_{i+1} \times H$, so $(G_i \times H)/(G_{i+1} \times H) \cong G_i / G_{i+1}$ by the first isomorphism theorem. In the same way $(1 \times H_j)/(1 \times H_{j+1}) \cong H_j / H_{j+1}$. So this is a composition series of $G \times H$ whose factors are those of $G$ followed by those of $H$, which gives the formula.

Conversely, if $G \times H$ has a composition series, then its normal subgroup $G \times 1 \cong G$ and the quotient $(G \times H)/(G \times 1) \cong H$ have composition series by [[grp.series.length-additive]]. $\blacksquare$

*Uses.* [[grp.products.direct-product]], [[grp.homs.first-isomorphism]], and for the converse [[grp.series.length-additive]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.composition-factors-of-products.proof-series-through-a-direct-factor of=grp.series.composition-factors-of-products check=attacked -->
**Proof B of the theorem on direct products: additivity at the normal subgroup $G \times 1$.**

*Idea.* $G \times 1$ is normal in $G \times H$ with quotient $H$; apply additivity.

If $G \times H$ has a composition series, apply [[grp.series.length-additive]] to the normal subgroup $G \times 1 \cong G$, whose quotient is isomorphic to $H$ by the map $(g, h)(G \times 1) \mapsto h$: both have composition series and $m_S(G \times H) = m_S(G) + m_S(H)$. If $G$ and $H$ have composition series, so does $G \times H$, by splicing a composition series of $(G \times H)/(G \times 1) \cong H$ above one of $G \times 1 \cong G$ ([[grp.series.splicing-series]]). $\blacksquare$

*Uses.* [[grp.series.length-additive]], [[grp.series.splicing-series]].
*Packaging.* Direct. Proof A writes down the spliced series that Proof B only asserts to exist; the two are one idea.

<!-- unit: kind=proof id=grp.series.arithmetic-from-jordan-holder.proof-composition-series-of-a-cyclic-group of=grp.series.arithmetic-from-jordan-holder check=attacked -->
**Proof of unique factorisation from the Jordan–Hölder theorem.**

*Idea.* A factorisation of $n$ into primes is the list of factors of a composition series of $C_n$, and the theorem says that list is unique.

*Existence.* $C_n$ is finite, so it has a composition series ([[grp.series.composition-series-exists]]). Each factor is simple and abelian, so has prime order ([[grp.homs.simple-abelian]]), and the product of the orders of the factors is $n$ ([[grp.series.order-from-factors]]). So $n$ is a product of primes.

*Uniqueness.* Let $n = p_1 \cdots p_k = q_1 \cdots q_l$ with all $p_i$ and $q_j$ prime. For each divisor $d$ of $n$, $C_n$ has exactly one subgroup $U_d$ of order $d$, namely the set of solutions of $x^d = e$ ([[grp.foundations.subgroups-of-cyclic]]); so $U_c \le U_d$ whenever $c$ divides $d$, since $x^c = e$ implies $x^d = e$. Put $d_i = n / (q_1 \cdots q_i)$ for $0 \le i \le l$. Then $d_0 = n$, $d_l = 1$, and $d_{i+1}$ divides $d_i$, so

$$C_n = U_{d_0} \ge U_{d_1} \ge \cdots \ge U_{d_l} = 1$$

is a chain of subgroups, each normal in the one before because $C_n$ is abelian. By Lagrange's theorem the factor $U_{d_i} / U_{d_{i+1}}$ has order $d_i / d_{i+1} = q_{i+1}$, a prime, so it is cyclic of order $q_{i+1}$ and simple. So this is a composition series of $C_n$ with factors $C_{q_1}, \dots, C_{q_l}$, and in the same way $(p_1, \dots, p_k)$ gives one with factors $C_{p_1}, \dots, C_{p_k}$. (This is part 1 of [[grp.series.composition-series-of-cyclic-groups]], written out so that no count of prime factors is presupposed.) By [[grp.series.jordan-holder]], $k = l$ and there is a bijection $\sigma$ with $C_{p_i} \cong C_{q_{\sigma(i)}}$. Isomorphic groups have the same order, so $p_i = q_{\sigma(i)}$ for every $i$. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.lagrange]], [[grp.series.composition-series-exists]], [[grp.homs.simple-abelian]], [[grp.series.order-from-factors]], [[grp.series.jordan-holder]].
*Packaging.* Direct.

*Is this circular?* The Jordan–Hölder theorem uses no arithmetic. Of the facts used above, the one about subgroups of $C_n$ is the only one with arithmetic content; the proofs planned for it ([[grp.foundations.subgroups-of-cyclic.proof-least-positive-exponent]], [[grp.foundations.subgroups-of-cyclic.proof-uniqueness-by-solutions]]) use division with remainder and the count of solutions of $x^d = e$, not unique factorisation. This lesson has not checked the written proofs of the units it cites for that point. Specialised to $C_n$, the diamond lemma contains a form of Euclid's lemma: if distinct primes $p$ and $q$ divide $n$, the maximal normal subgroups $U_{n/p}$ and $U_{n/q}$ meet in a subgroup $D$ with $U_{n/p} / D \cong C_n / U_{n/q} \cong C_q$, so $|D| = n/(pq)$ by Lagrange's theorem, and $pq$ divides $n$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-composition-factors-of-standard-groups check=attacked,script -->
**Example (composition factors of some standard groups).** Each line gives the composition factors with multiplicity and the composition length.

- $C_n$: one $C_p$ for each prime factor $p$ of $n$, counted with multiplicity ([[grp.series.composition-series-of-cyclic-groups]]); $l(C_n)$ is the number of prime factors of $n$ with multiplicity.
- $D_n$, $n \ge 3$: the rotations $\langle r \rangle \cong C_n$ form a normal subgroup of index $2$, so by [[grp.series.length-additive]] the factors are those of $C_n$ and one more $C_2$, and $l(D_n) = l(C_n) + 1$. For example $D_6$ has $C_2, C_2, C_3$.
- $Q_8$: $Q_8 > \langle i \rangle > \langle -1 \rangle > 1$ has three steps of index $2$, so the factors are $C_2, C_2, C_2$.
- $S_3$: $C_2, C_3$; $A_4$: $C_3, C_2, C_2$; $S_4$: $C_2, C_3, C_2, C_2$ ([[grp.series.eg-s3-a4-s4]]).
- $S_5$: $C_2, A_5$, from its only composition series $S_5 > A_5 > 1$ ([[grp.series.eg-s5]]).
- $C_2 \times A_5$: by [[grp.series.composition-factors-of-products]], $C_2$ and $A_5$, the same as $S_5$. Its normal subgroups are $1$, $C_2 \times 1$, $1 \times A_5$ and the whole group, so it has exactly two composition series, $C_2 \times A_5 > 1 \times A_5 > 1$ and $C_2 \times A_5 > C_2 \times 1 > 1$, with the two factors in the two orders. $S_5$ has the same factors and one composition series. The two groups are not isomorphic: $C_2 \times A_5$ has a centre of order $2$ and $S_5$ has a trivial centre.

<!-- unit: kind=example id=grp.series.eg-diamonds-in-d4-and-c6 check=attacked,script -->
**Example (two diamonds).**

- In $D_4$ take $M = \langle r \rangle$ and $N = \langle r^2, s \rangle$, two subgroups of index $2$, so two maximal normal subgroups. $MN$ contains $r$ and $s$, so it is $D_4$. $D = M \cap N = \langle r^2 \rangle$. The diamond lemma says $D_4/M \cong N/D$ and $D_4/N \cong M/D$; here all four groups have order $2$. The two series $D_4 > M > D > 1$ and $D_4 > N > D > 1$ of Proof B have the factors $C_2, C_2, C_2$ in both, and the swap is invisible.
- In $C_6$ take $M = U_3$ and $N = U_2$. Then $D = 1$ and $MN = C_6$. Now the diamond lemma says $C_6 / U_3 \cong U_2 \cong C_2$ and $C_6/U_2 \cong U_3 \cong C_3$, and the series $C_6 > U_3 > 1$ and $C_6 > U_2 > 1$ have factors $C_2, C_3$ and $C_3, C_2$: the swap of the top two factors is the whole of Proof B. Statement 4 of the lemma is $C_6 \cong C_2 \times C_3$.

<!-- unit: kind=example id=grp.series.eg-c60-and-a5 check=attacked,script -->
**Example ($60$ two ways).** $60 = 2 \cdot 2 \cdot 3 \cdot 5$, and $C_{60}$ has $4!/2! = 12$ composition series, one for each ordering of these four primes; all have the factors $C_2, C_2, C_3, C_5$, and [[grp.series.arithmetic-from-jordan-holder]] reads this as the uniqueness of the factorisation of $60$. $A_5$ has the same order and one composition series, $A_5 > 1$, with the single factor $A_5$. So the composition factors of a finite group determine its order (by [[grp.series.order-from-factors]]), but the order does not determine the factors, nor even their number.

<!-- unit: kind=example id=grp.series.eg-groups-of-order-8 check=attacked,script -->
**Example (the groups of order $8$).** There are five groups of order $8$ up to isomorphism, $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$ ([[grp.classification.order-8]]). Each has order $2^3$, and every composition series of a group of order $p^n$ has $n$ factors, all $C_p$ ([[x.grp.series.composition-series.12]]). So all five have the composition factors $C_2, C_2, C_2$. They are told apart by other invariants: $C_8$ has an element of order $8$; $C_4 \times C_2$ and $C_2^3$ are abelian and differ in their largest element order; $D_4$ has five elements of order $2$ and $Q_8$ has one.

<!-- unit: kind=example id=grp.series.eg-integers-no-composition-series check=attacked -->
**Non-example (the integers).** $\mathbb{Z}$ has no composition series ([[grp.series.false-every-group-has-a-composition-series]]), so the theorem says nothing about it, and nothing like it holds. The series $\mathbb{Z} > 2\mathbb{Z} > 0$ and $\mathbb{Z} > 3\mathbb{Z} > 0$ have the equivalent refinements

$$\mathbb{Z} > 2\mathbb{Z} > 6\mathbb{Z} > 0 \qquad \text{and} \qquad \mathbb{Z} > 3\mathbb{Z} > 6\mathbb{Z} > 0,$$

with factors $C_2, C_3, 6\mathbb{Z}$ and $C_3, C_2, 6\mathbb{Z}$, where $6\mathbb{Z} \cong \mathbb{Z}$. The infinite factor can always be refined again, and never to simple factors. For any primes $p_1, \dots, p_k$ the series $\mathbb{Z} > p_1 \mathbb{Z} > p_1 p_2 \mathbb{Z} > \cdots > p_1 \cdots p_k \mathbb{Z} > 0$ has the finite factors $C_{p_1}, \dots, C_{p_k}$ and one factor isomorphic to $\mathbb{Z}$. So the finite simple factors of a series of $\mathbb{Z}$ can be any list of cyclic groups of prime order: there is no multiset of "composition factors" to be invariant.

<!-- unit: kind=false-statement id=grp.series.false-same-composition-factors-implies-isomorphic check=attacked,script -->
**False: "two finite groups with the same composition factors are isomorphic."**

*Why it is tempting.* The factorisation of an integer determines it, and [[grp.series.arithmetic-from-jordan-holder]] makes composition factors look like a factorisation of the group.

*Witness.* $C_4$ and $V_4$: both have the factors $C_2, C_2$, and $C_4$ has an element of order $4$ while $V_4$ does not. Order $4$ is the least possible: two finite groups with the same factors have the same order, the product of the orders of the factors ([[grp.series.order-from-factors]]), and for each of the orders $1$, $2$, $3$ there is only one group ([[grp.classification.order-up-to-7]]). Another witness is $C_6$ and $S_3$, both with factors $C_2, C_3$.

*Where the argument fails.* An integer is the product of its prime factors, so it is determined by them. A group is not determined by its composition factors: it is built from them by repeated extensions, and the same factors can be put together in different ways. That is the extension problem.

<!-- unit: kind=false-statement id=grp.series.false-every-order-of-factors-occurs check=attacked,script -->
**False: "every ordering of the composition factors of a group is the sequence of factors of some composition series."**

*Why it is tempting.* For cyclic groups every ordering of the prime factors gives a composition series ([[grp.series.composition-series-of-cyclic-groups]]), and the theorem treats the factors as an unordered list.

*Witness.* $S_3$. Its only composition series is $S_3 > A_3 > 1$ ([[grp.series.eg-s3-a4-s4]]), with $C_2$ on top and $C_3$ below. A series with $C_3$ on top would need a normal subgroup of order $2$, and $S_3$ has none. Order $6$ is the least possible: a group of order less than $6$ has order $1$ or a prime or $4$, and its composition factors are all isomorphic to one another ($C_p$ for the one prime $p$ dividing the order), so there is only one ordering to find. At order $6$, $C_6$ realises both orderings and $S_3$ only one.

*Where the argument fails.* The top factor of a composition series is $G/M$ for a maximal normal subgroup $M$, and which simple groups occur as quotients of $G$ depends on the normal subgroups of $G$, not on its composition factors. Only the bottom factor in $S_3$ can be $C_3$, because $A_3$ is the only normal subgroup with a simple quotient.

<!-- unit: kind=false-statement id=grp.series.false-subgroup-factors-among-group-factors check=attacked,script -->
**False: "the composition factors of a subgroup are among those of the group."**

*Why it is tempting.* It is true for subnormal subgroups ([[grp.series.length-additive]]), and true for every subgroup of every group of order less than $60$.

*Witness.* The subgroup $H = \langle (1\,2)(3\,4) \rangle$ of order $2$ of $A_5$. Its only composition factor is $C_2$, and the only composition factor of $A_5$ is $A_5$. Order $60$ is the least possible. Let $|G| < 60$ and $H \le G$. Every composition factor of $G$ or of $H$ is simple of order less than $60$, so abelian ([[grp.sylow.no-simple-below-60]]) and of prime order ([[grp.homs.simple-abelian]]). By [[grp.series.order-from-factors]], $m_{C_p}(G)$ is then the exponent of $p$ in $|G|$, and $m_{C_p}(H)$ the exponent of $p$ in $|H|$; since $|H|$ divides $|G|$ by Lagrange's theorem, $m_{C_p}(H) \le m_{C_p}(G)$ for every $p$.

*Where the argument fails.* The proof of [[grp.series.length-additive]] goes down a chain of normal subgroups and uses at each step that a normal subgroup takes a share of the factors. A subgroup that is not subnormal is reached by no such chain. Restricting a composition series of $G$ to $H$ gives factors that are subgroups of the factors of $G$ ([[grp.series.series-on-subgroups-and-quotients]]), and a subgroup of a simple group need not be simple: here $A_5 > 1$ restricts to $H > 1$, and $H$ is a subgroup of $A_5$ that is not a factor of anything in $A_5$'s list.

<!-- unit: kind=false-statement id=grp.series.false-composition-length-monotone check=attacked,script -->
**False: "if $H \le G$ are finite groups then $l(H) \le l(G)$."**

*Why it is tempting.* It holds for subnormal subgroups, by [[grp.series.length-additive]], and for groups of order less than $60$, where $l$ is the number of prime factors of the order with multiplicity.

*Witness.* $A_4$, as the subgroup of $A_5$ of even permutations fixing $5$: $l(A_4) = 3$ and $l(A_5) = 1$. Order $60$ is the least possible for $G$, by the argument for the previous false statement: below $60$, $l(G)$ is the number of prime factors of $|G|$ with multiplicity, and that number for $|H|$, which divides $|G|$, is no larger.

*Where the argument fails.* As for the previous statement: a non-subnormal subgroup can have a longer composition series than the group, because one non-abelian simple factor of $G$ can contain a subgroup with many factors.

<!-- unit: kind=false-statement id=grp.series.false-all-factors-c2-implies-abelian check=attacked,script -->
**False: "a group all of whose composition factors are $C_2$ is abelian."**

*Why it is tempting.* Every factor is abelian, and so are the smallest examples: $C_2$, $C_4$, $V_4$.

*Witness.* $D_4$ and $Q_8$, both with factors $C_2, C_2, C_2$ ([[grp.series.eg-groups-of-order-8]]), and neither abelian. Order $8$ is the least possible: a group whose composition factors are all $C_2$ has order a power of $2$ ([[grp.series.order-from-factors]]), and the groups of order $1$, $2$ and $4$ are abelian ([[grp.classification.order-up-to-7]]).

*Where the argument fails.* Abelian factors make a group solvable, not abelian. Commutativity of each factor says that commutators of elements of $G_i$ lie in $G_{i+1}$; it says nothing about whether they are trivial.

<!-- unit: kind=false-statement id=grp.series.false-same-length-series-are-equivalent check=attacked,script -->
**False: "two subnormal series of a group without repeated terms and of the same length are equivalent"** (the hypothesis "composition series" of [[grp.series.jordan-holder]], weakened to "no repeated terms and equal length").

*Why it is tempting.* The theorem's conclusion is about length and factors, and the hypothesis that the factors are simple looks as if it were needed only to make the lengths agree.

*Witness.* In $D_4$, the series $D_4 > \langle r \rangle > 1$ has factors $C_2, C_4$, and $D_4 > \langle r^2 \rangle > 1$ has factors $D_4 / \langle r^2 \rangle$, a non-cyclic group of order $4$, so $V_4$, and $\langle r^2 \rangle \cong C_2$. Both have length $2$ and no repeated terms, and $C_4 \not\cong V_4$. The same happens in $C_4 \times C_2$, written additively, with the subgroups $C_4 \times 0$ (factors $C_2, C_4$) and $\langle (2, 0) \rangle$ (factors $V_4, C_2$), and in $Q_8$ with $\langle i \rangle$ and $\langle -1 \rangle$. Order $8$ is the least possible: the script lists every subnormal series without repeated terms of each of the nine groups of order at most $7$ ([[grp.classification.order-up-to-7]]) and finds that, in each group, series of equal length have the same factors up to order and isomorphism. Among the groups of order $8$, $C_8$ and $C_2 \times C_2 \times C_2$ are not witnesses.

*Where the argument fails.* In Proof A, a composition series gains only repetitions when refined. A series with a non-simple factor gains new non-trivial factors: $D_4 > \langle r \rangle > 1$ refines to $D_4 > \langle r \rangle > \langle r^2 \rangle > 1$, and $D_4 > \langle r^2 \rangle > 1$ to $D_4 > \langle r^2, s \rangle > \langle r^2 \rangle > 1$. The refinements are equivalent; the series are not.

<!-- unit: kind=false-statement id=grp.series.false-unrefinable-series-are-equivalent check=attacked,script -->
**False: "two subnormal series that cannot be properly refined are equivalent"** (the hypothesis "without repeated terms", dropped).

*Why it is tempting.* A composition series is the same thing as a series without repeated terms that cannot be properly refined ([[grp.series.composition-iff-unrefinable]]), and "cannot be refined" sounds like the whole condition.

*Witness.* In $C_2$, the series $C_2 \ge C_2 \ge 1$, of length $2$, and $C_2 \ge 1$, of length $1$. The only subgroups of $C_2$ are $1$ and $C_2$, both already terms of each series, so neither has a proper refinement. They are not equivalent, because their lengths differ. In the trivial group, $1 \ge 1$ and $1$ give a degenerate witness of the same kind.

*Where the argument fails.* Equivalence counts trivial factors, through the length ([[grp.series.equivalence-ignores-trivial-factors]]). What is true is that two series that cannot be properly refined have the same non-trivial factors, the composition factors of $G$, and are equivalent exactly when they have the same length (Exercise 12).

## Exercises

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Give the composition factors, with multiplicity, and the composition length of each group: (a) $Q_8$; (b) $A_4 \times C_2$; (c) $S_3 \times S_3$; (d) $D_{15}$, of order $30$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_2, C_2, C_2$; $l = 3$. (b) $C_3, C_2, C_2, C_2$; $l = 4$. (c) $C_2, C_2, C_3, C_3$; $l = 4$. (d) $C_2, C_3, C_5$; $l = 3$.

(a) $Q_8 > \langle i \rangle > \langle -1 \rangle > 1$ has each term of index $2$ in the one before, so normal in it ([[grp.cosets.index-two-normal]]), and each factor has order $2$, so is $C_2$. This is a composition series of length $3$.

(b) $A_4$ has the factors $C_3, C_2, C_2$ ([[grp.series.eg-s3-a4-s4]]) and $C_2$ has the factor $C_2$. By [[grp.series.composition-factors-of-products]] the factors of $A_4 \times C_2$ are all four.

(c) $S_3$ has the factors $C_2, C_3$, so $S_3 \times S_3$ has $C_2, C_3, C_2, C_3$, by the same theorem.

(d) The rotations form a normal subgroup $\langle r \rangle \cong C_{15}$ of index $2$. By [[grp.series.length-additive]], the factors are those of $C_{15}$, namely $C_3, C_5$, and those of $D_{15} / \langle r \rangle \cong C_2$.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]] in (b), (c) and (d): the factors of the group are those of a normal subgroup and of its quotient.

**Where else.** [[grp.series.eg-composition-factors-of-standard-groups]] for $D_n$ in general; [[tech.assemble-from-normal-subgroup-and-quotient]] is used for solvability in [[grp.solvable.closure-properties]].

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $M$ be a maximal normal subgroup of a group $G$, and let $N$ be a normal subgroup of $G$ not contained in $M$. Put $D = M \cap N$. True or false?

(a) $D$ is a maximal normal subgroup of $N$, and $N/D \cong G/M$.
(b) $D$ is a maximal normal subgroup of $M$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) $MN$ is a normal subgroup containing $M$ ([[grp.cosets.normal-intersection-and-product]]), and it is not $M$, because $N \not\le M$. As $M$ is a maximal normal subgroup, $MN = G$. The second isomorphism theorem gives $G/M = MN/M \cong N/(N \cap M) = N/D$. This is simple, and $D$ is normal in $N$ (as $M \trianglelefteq G$), so $D$ is a maximal normal subgroup of $N$ ([[grp.homs.maximal-normal-subgroup]]).

(b) Take $N = G$: then $N \not\le M$, and $D = M$, which is not a maximal normal subgroup of itself. A less degenerate witness: $G = C_2 \times C_4$, $M = 1 \times C_4$ (of index $2$, so maximal normal), $N = C_2 \times 1$. Then $D = 1$, and $1$ is not a maximal normal subgroup of $M \cong C_4$, because $C_4$ is not simple. Statement 3 of the diamond lemma needs $N$ to be a maximal normal subgroup too, which makes $M/D \cong G/N$ simple.

**Techniques.** [[tech.slide-across-the-diamond]] in (a): pass from $N/(N \cap M)$ to $NM/M$. [[tech.drop-a-hypothesis]] in (b): the diamond lemma with one of its two maximality hypotheses removed.

**Where else.** [[grp.series.two-maximal-normal-subgroups]]; the same slide gives the factors of an induced series in [[grp.series.series-on-subgroups-and-quotients]].

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** For each pair of composition series, list the factors of each and give every bijection $\sigma$ that shows them equivalent (write $\sigma$ as the list $\sigma(0), \sigma(1), \sigma(2)$).

(a) In $C_{30}$: $S : C_{30} > U_{15} > U_5 > 1$ and $T : C_{30} > U_{10} > U_2 > 1$.
(b) In $D_6 = \langle r, s \rangle$, of order $12$: $S : D_6 > \langle r^2, s \rangle > \langle r^2 \rangle > 1$ and $T : D_6 > \langle r \rangle > \langle r^3 \rangle > 1$.

<details>
<summary>Solution</summary>

**Answer.** (a) $S$: $C_2, C_3, C_5$; $T$: $C_3, C_5, C_2$; one bijection, $\sigma = (2, 0, 1)$. (b) $S$: $C_2, C_2, C_3$; $T$: $C_2, C_3, C_2$; two bijections, $\sigma = (0, 2, 1)$ and $\sigma = (2, 0, 1)$.

(a) The orders of the terms of $S$ are $30, 15, 5, 1$, so its factors have orders $2, 3, 5$; those of $T$ are $30, 10, 2, 1$, giving $3, 5, 2$. Each factor is cyclic, as a quotient of a cyclic group, so determined by its order. The factor $C_2$ at position $0$ of $S$ must go to position $2$ of $T$, $C_3$ to position $0$, $C_5$ to position $1$. The factors of $S$ are pairwise non-isomorphic, so this is the only bijection.

(b) $\langle r^2, s \rangle$ has order $6$ and index $2$, $\langle r^2 \rangle$ has order $3$ and index $2$ in it, so $S$ has factors of orders $2, 2, 3$. $\langle r \rangle$ has order $6$, $\langle r^3 \rangle$ order $2$, so $T$ has factors of orders $2, 3, 2$. Groups of order $2$ and $3$ are cyclic. The factor $C_3$ at position $2$ of $S$ must go to position $1$ of $T$; the two copies of $C_2$ at positions $0$ and $1$ of $S$ go to positions $0$ and $2$ of $T$ in either order. Two bijections.

Proof B finds one of them by its diamond: $M = \langle r^2, s \rangle$ and $N = \langle r \rangle$ meet in $D = \langle r^2 \rangle$, so $D_6/M \cong N/D$ and $D_6/N \cong M/D$. In $M$, the series through $D$ is the rest of $S$ itself; in $N$, the series $N > D > 1$ and $N > \langle r^3 \rangle > 1$ swap their two factors.

**Techniques.** None from the registry. The solution reads factors off the orders of the terms and matches isomorphic factors.

**Where else.** The count of bijections is a product of factorials, one for each isomorphism type: $1!\,1!\,1!$ in (a) and $2!\,1!$ in (b). The pair compares all the series of $C_{12}$ in the same way; [[grp.series.composition-series-of-cyclic-groups]] counts the series of $C_n$.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** $GL_2(\mathbb{F}_3)$ is the group of invertible $2 \times 2$ matrices over the field with three elements. Find its order, its composition factors and its composition length. Then write down a composition series. Only the order, the factors with multiplicity and the length are marked; there are many composition series, and the one in the solution is one of them.

<details>
<summary>Solution</summary>

**Answer.** Order $48$; factors $C_2, C_2, C_2, C_2, C_3$; $l = 5$.

*Order.* The first column of an invertible matrix is any of the $3^2 - 1 = 8$ non-zero vectors, and the second any of the $3^2 - 3 = 6$ vectors not on the line through the first. So $|GL_2(\mathbb{F}_3)| = 48 = 2^4 \cdot 3$ ([[grp.linear.order-of-gl]]).

*Factors, without finding a series.* Let $G_0 > \cdots > G_n = 1$ be a composition series (one exists as the group is finite). The orders of the factors multiply to $48$ ([[grp.series.order-from-factors]]), so each factor is a simple group of order at most $48$, less than $60$. A simple group of order less than $60$ is abelian ([[grp.sylow.no-simple-below-60]]), so it has prime order ([[grp.homs.simple-abelian]]). The primes multiply to $48 = 2^4 \cdot 3$, so by unique factorisation there are four factors $C_2$ and one $C_3$.

*A series.* Let $SL$ be the matrices of determinant $1$, the kernel of $\det : GL_2(\mathbb{F}_3) \to \mathbb{F}_3^\times \cong C_2$, which is onto; so $SL$ is normal of index $2$ and order $24$. Let $Q$ be the set of elements of $SL$ of order $1$, $2$ or $4$. To find it, let $g \in SL$ have trace $t$. Then $g^2 = t g - I$: for $g$ with rows $(a, b)$ and $(c, d)$, multiplying out gives $g^2 = (a + d) g - (ad - bc) I$, the Cayley–Hamilton theorem for $2 \times 2$ matrices, and here $ad - bc = 1$. So $g^2 = -I$ exactly when $t g = 0$, that is $t = 0$; and $g^2 = I$ exactly when $t g = 2I = -I$, which forces $t \ne 0$ and $g$ scalar, so $g = \pm I$. An element of order $4$ has a square of order $2$, so equal to $-I$. Hence $Q$ consists of $I$, $-I$ and the matrices of trace $0$ and determinant $1$. These have rows $(a, b)$ and $(c, -a)$ with $bc = -1 - a^2$, which has two solutions $(b, c)$ for each of the three values of $a$: six matrices, and $|Q| = 8$. Let $J$ be the matrix with rows $(0, -1)$ and $(1, 0)$ and $K$ the matrix with rows $(1, 1)$ and $(1, -1)$, both in $SL$ with trace $0$. Multiplying out, $J^2 = K^2 = -I$ and $KJ = -JK$, and $JK$, with rows $(-1, 1)$ and $(1, 1)$, has trace $0$ too. So the six matrices of trace $0$ are $\pm J$, $\pm K$, $\pm JK$, and $Q = \lbrace \pm I, \pm J, \pm K, \pm JK \rbrace$. The three relations turn every product of two elements of $Q$ into an element of $Q$, so $Q$ is a subgroup, and $J \mapsto i$, $K \mapsto j$ is an isomorphism $Q \cong Q_8$. $Q$ is normal in $SL$, because conjugation preserves orders and $Q$ is the set of all elements of $SL$ of order $1$, $2$ or $4$. Let $Z = \lbrace I, -I \rbrace$. Then

$$GL_2(\mathbb{F}_3) > SL > Q > \langle J \rangle > Z > 1$$

has orders $48, 24, 8, 4, 2, 1$, each term normal in the one before (index $2$, or the kernel of a map, or $Q$ as above), and factors $C_2, C_3, C_2, C_2, C_2$.

**Techniques.** None from the registry. The first solution uses the order formula and the absence of non-abelian simple groups below $60$; the second builds a series by hand.

**Where else.** The same argument shows that every group of order less than $60$ has all its composition factors of prime order; [[grp.linear.psl-simple]] gives the factors of $GL_n(\mathbb{F}_q)$ in general, and $q = 3$, $n = 2$ is one of its two exceptions, where $PSL_2(\mathbb{F}_3) \cong A_4$ is not simple.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** (a) List, up to isomorphism, all groups whose composition factors are $C_2, C_3$. (b) The same for $C_2, C_2$. (c) Give two non-isomorphic groups whose composition factors are $C_2, A_5$, and prove they are not isomorphic. Only the lists in (a) and (b) and the two groups in (c) are marked; the solution gives the proofs.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_6$ and $S_3$. (b) $C_4$ and $V_4$. (c) For instance $S_5$ and $C_2 \times A_5$.

(a) A group with these factors has order $2 \cdot 3 = 6$ ([[grp.series.order-from-factors]]). The groups of order $6$ are $C_6$ and $S_3$ ([[grp.classification.order-up-to-7]]), and both have the factors $C_2, C_3$: $C_6 > U_3 > 1$ and $S_3 > A_3 > 1$.

(b) In the same way: order $4$, so $C_4$ or $V_4$, and both have $C_2, C_2$.

(c) $S_5 > A_5 > 1$ and $C_2 \times A_5 > 1 \times A_5 > 1$ are composition series with factors $C_2, A_5$ ([[grp.series.eg-composition-factors-of-standard-groups]]). $C_2 \times A_5$ has the central element $(t, e)$, $t$ the generator of $C_2$; $S_5$ has trivial centre, since for each $\sigma \ne e$ some transposition does not commute with it: take $i$ with $\sigma(i) = j \ne i$ and $k \notin \lbrace i, j \rbrace$; then $\sigma (i\,k) \sigma^{-1} = (j\,\sigma(k))$, which is not $(i\,k)$ because $j \notin \lbrace i, k \rbrace$. A third example is $SL_2(\mathbb{F}_5)$, with centre $\lbrace \pm I \rbrace$ and quotient $PSL_2(\mathbb{F}_5)$, a simple group of order $60$ ([[grp.linear.psl-simple]]), which is isomorphic to $A_5$ (every simple group of order $60$ is; that is not proved here); it differs from $C_2 \times A_5$ in having only one element of order $2$, and from $S_5$ in having a centre of order $2$. That $-I$ is the only element of order $2$: if $g \in SL_2(\mathbb{F}_5)$ has trace $t$ and $g^2 = I$, then $g^2 = t g - I$ (as in Exercise 4) gives $t g = 2I$, so $t \ne 0$ and $g$ is a scalar $cI$; then $c^2 = \det g = 1$, so $g = \pm I$. $C_2 \times A_5$ has $1 + 15 + 15 = 31$ elements of order $2$: $(t, e)$, and $(e, x)$ and $(t, x)$ for the $15$ elements $x$ of order $2$ of $A_5$.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the order of an element in (b), the centre in (c).

**Where else.** [[grp.series.false-same-composition-factors-implies-isomorphic]]; [[grp.series.groups-with-given-small-factors]] lists the groups with factors $C_2, C_2, C_3$; [[tech.distinguish-by-an-invariant]] is used to separate the groups of order $8$ in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.06 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 6.** The following argument claims that any two composition series $G = G_0 > \cdots > G_n = 1$ and $G = H_0 > \cdots > H_m = 1$ of a group $G$ have $m = n$ and $G_i / G_{i+1} \cong H_i / H_{i+1}$ for every $i$: the factors agree position by position. Exactly one step is wrong. Which, and why?

1. Induct on $n$, assuming the claim for every group with a composition series of length less than $n$. If $n = 0$, then $G = 1$ and $m = 0$; if $n = 1$, $G$ is simple and both series are $G > 1$.
2. Let $M = G_1$ and $N = H_1$. If $M = N$, the induction hypothesis in $M$, which has the composition series $G_1 > \cdots > G_n$ of length $n - 1$, gives $m = n$ and $G_i/G_{i+1} \cong H_i/H_{i+1}$ for $i \ge 1$, and the top factors are both $G/M$.
3. If $M \ne N$, put $D = M \cap N$. By the diamond lemma, $G/M \cong N/D$, $G/N \cong M/D$, and $D$ is a maximal normal subgroup of $M$ and of $N$.
4. $D$ has a composition series $D = D_0 > \cdots > D_k = 1$. By the induction hypothesis in $M$, applied to $M > G_2 > \cdots$ (length $n - 1$) and $M > D > D_1 > \cdots$, we get $k = n - 2$, $M/G_2 \cong M/D$ and $G_{i+1}/G_{i+2} \cong D_{i-1}/D_i$ for $i \ge 1$. Then $N > D > D_1 > \cdots$ has length $n - 1$, and the induction hypothesis in $N$ gives $m = n$, $N/H_2 \cong N/D$ and $H_{i+1}/H_{i+2} \cong D_{i-1}/D_i$ for $i \ge 1$.
5. Hence $G_i / G_{i+1} \cong H_i / H_{i+1}$ for every $i \ge 2$.
6. At positions $0$ and $1$: the series $G > M > D > \cdots$ and $G > N > D > \cdots$ have top factors $G/M$ and $G/N$, and $G/M \cong N/D$; so $G_0/G_1 \cong H_0/H_1$, and in the same way $G_1/G_2 \cong H_1/H_2$.

<details>
<summary>Solution</summary>

**Answer.** Step 6. The diamond lemma gives $G/M \cong N/D$, which is the factor at position $1$ of $G > N > D > \cdots$, not at position $0$. Nothing gives $G/M \cong G/N$, and it is false in general: in $C_6$ with $M = U_3$, $N = U_2$, the top factors are $C_6/U_3 \cong C_2$ and $C_6/U_2 \cong C_3$. Steps 1 to 5 are correct deductions from the induction hypothesis, which is the claim for shorter series; an induction is allowed to assume it, so these steps are not where the argument breaks. The correct conclusion, in Proof B, is that the two series are equivalent by a bijection that exchanges positions $0$ and $1$.

**Techniques.** None from the registry. The solution checks each step against the diamond lemma and tests the claim on the smallest group with two composition series whose factors come in different orders.

**Where else.** [[grp.series.false-every-order-of-factors-occurs]]; [[grp.series.false-equivalent-refinements-match-in-order]] is the same mistake for the refinements of the Schreier theorem.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Put eight of the following lines in order to prove the Jordan–Hölder theorem for every group with a composition series. Two lines do not belong.

(a) Equivalence of series is transitive, so $S$ is equivalent to $T$.
(b) Otherwise put $M = G_1$, $N = H_1$ and $D = M \cap N$. Then $G/M \cong N/D$, $G/N \cong M/D$, and $D$ is a maximal normal subgroup of $M$ and of $N$.
(c) Since $G$ is finite, the induction hypothesis applies to every proper subgroup of $G$.
(d) Let $S : G = G_0 > \cdots > G_n = 1$ and $T : G = H_0 > \cdots > H_m = 1$ be composition series, and suppose that for every $k < n$, in every group with a composition series of length $k$, all composition series are equivalent to it. If $n = 0$, then $G = 1$, whose only composition series is $1$, so $T = S$; so let $n \ge 1$.
(e) So $S$ is equivalent to $S' : G > M > D > D_1 > \cdots > 1$. Also $N$ has the composition series $N > D > D_1 > \cdots > 1$, of length $n - 1$, so by the hypothesis the series $N = H_1 > \cdots > H_m$ is equivalent to it, and $T$ is equivalent to $T' : G > N > D > D_1 > \cdots > 1$.
(f) $D$ is normal in $M$, and $M$ has a composition series, so $D$ has a composition series $D > D_1 > \cdots > D_k = 1$.
(g) $D$ is a maximal normal subgroup of $G$, so $G/D$ is simple.
(h) If $G_1 = H_1$, the hypothesis applied to $G_1$ and its series $G_1 > \cdots > G_n$, of length $n - 1$, makes the rest of $T$ equivalent to the rest of $S$; add the common top factor.
(i) $S'$ and $T'$ are equivalent: exchange their first two factors and keep the rest in place.
(j) In $M$, the series $M > G_2 > \cdots > 1$, of length $n - 1$, and $M > D > D_1 > \cdots > 1$ are composition series, so by the hypothesis they are equivalent, and $k + 1 = n - 1$.

<details>
<summary>Solution</summary>

**Answer.** (d), (h), (b), (f), (j), (e), (i), (a). Lines (c) and (g) do not belong.

(d) sets up the induction and settles the base case $n = 0$. (h) is the first case; (b) opens the other, with "otherwise". (f) needs $D$, defined in (b). (j) needs the series of $D$ from (f). (e) uses the length $k + 1 = n - 1$ found in (j) to apply the hypothesis to $N$. (i) compares $S'$ and $T'$, named in (e), and (a) concludes. Line (c) belongs to the induction on the order, for finite groups (Proof C); this proof is for every group with a composition series and inducts on length. Line (g) is false: $G/D$ has the normal subgroup $M/D$, which is proper because $M \ne G$ and non-trivial because $D \ne M$ (as $M/D \cong G/N$ is simple), so $G/D$ is not simple.

**Techniques.** [[tech.induct-along-a-series]]: induction on the length of a composition series, handling the top factor at each step. [[tech.take-a-maximal-normal-subgroup]]: the second terms of the two series are maximal normal subgroups.

**Where else.** [[grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups]] is this proof; [[tech.induct-along-a-series]] is also how [[grp.solvable.derived-series]] arguments go.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** In the following argument one step is missing, marked $[\ \ ?\ \ ]$. Supply it, using only the series that a subnormal series induces on a subgroup.

*Claim.* Let $M$ have a composition series $M = G_1 > G_2 > \cdots > G_n = 1$ and let $D \trianglelefteq M$. Then $D$ has a composition series of length at most $n - 1$.

*Argument.* The subgroups $D_i = D \cap G_i$, for $1 \le i \le n$, form a subnormal series $D = D_1 \ge D_2 \ge \cdots \ge D_n = 1$ of $D$, and $D_i / D_{i+1} \cong D_i G_{i+1} / G_{i+1}$, a subgroup of $G_i / G_{i+1}$. $[\ \ ?\ \ ]$ So each factor $D_i / D_{i+1}$ is trivial or isomorphic to the simple group $G_i / G_{i+1}$. Deleting repeated terms leaves a subnormal series of $D$ whose factors are all simple, that is a composition series, with at most $n - 1$ factors.

<details>
<summary>Solution</summary>

**Answer.** *Since $D$ is normal in $M$ and $G_i \le M$, the subgroup $D_i = D \cap G_i$ is normal in $G_i$, so its image $D_i G_{i+1} / G_{i+1}$ is a normal subgroup of $G_i / G_{i+1}$; a normal subgroup of a simple group is trivial or the whole group.*

The first part of the argument is [[grp.series.series-on-subgroups-and-quotients]], part 1. The missing step is where normality of $D$ is used: for a subgroup that is not normal the image is only a subgroup of the simple factor, and need not be trivial or everything ([[grp.series.false-subgroups-inherit-composition-series]]). The image of a normal subgroup under the quotient map $G_i \to G_i / G_{i+1}$ is normal because the map is onto. The last step uses [[grp.series.equivalence-ignores-trivial-factors]], part 1.

**Techniques.** [[tech.restrict-and-project-a-series]]: restrict a composition series of $M$ to the subgroup $D$, whose factors embed in those of $M$.

**Where else.** Proof B of [[grp.series.jordan-holder]] uses this claim for $D = M \cap N$; [[x.grp.series.composition-series.13]] does the same together with the quotient; [[grp.solvable.closure-properties]] passes solvability to subgroups by the same restriction.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Prove, without using any form of the refinement theorem: if a group $G$ has a composition series $G > M > 1$ of length $2$, then every composition series of $G$ has length $2$, and its factors are $G/M$ and $M$ in some order.

<details>
<summary>Solution</summary>

Let $G = H_0 > H_1 > \cdots > H_m = 1$ be a composition series, and $N = H_1$. As $G \ne 1$, $m \ge 1$; and $m \ne 1$, since $G > 1$ would make $G$ simple, while $M$ is a normal subgroup of $G$ other than $1$ and $G$. So $N \ne 1$ and $N$ is a maximal normal subgroup of $G$ ($G/N$ is simple), and so is $M$.

*If $N = M$:* $M$ is simple (it is $M/1$), so its only composition series is $M > 1$: the term after $M$ is a normal subgroup $K \ne M$ with $M/K$ simple, so $K = 1$. So the series is $G > M > 1$.

*If $N \ne M$:* by the diamond lemma [[grp.series.two-maximal-normal-subgroups]], $D = M \cap N$ is a maximal normal subgroup of $M$. $M$ is simple, so its only maximal normal subgroup is $1$, and $D = 1$. Then the lemma gives $N = N/D \cong G/M$ and $M = M/D \cong G/N$. So $N$ is simple, its only composition series is $N > 1$, and the series is $G > N > 1$, with factors $G/N \cong M$ and $N \cong G/M$: those of $G > M > 1$ in the other order.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]]: the second terms $M$ and $N$ of the two series are maximal normal subgroups. [[tech.slide-across-the-diamond]]: the two sides of the diamond with $D = 1$.

**Where else.** [[grp.series.eg-diamonds-in-d4-and-c6]] for $C_6$; this is the induction step of Proof B when $n = 2$; [[grp.series.eg-composition-factors-of-standard-groups]] for $C_2 \times A_5$, where both orders occur.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $G$ be a finite group and let $\Omega(n)$ denote the number of prime factors of $n$, counted with multiplicity. Prove that $l(G) \le \Omega(|G|)$, with equality exactly when every composition factor of $G$ has prime order. Compute both sides for $A_5$ and for $S_5$.

<details>
<summary>Solution</summary>

$G$ has a composition series ([[grp.series.composition-series-exists]]), with factors $F_1, \dots, F_l$, $l = l(G)$. By [[grp.series.order-from-factors]], $|G| = |F_1| \cdots |F_l|$, so $\Omega(|G|) = \Omega(|F_1|) + \cdots + \Omega(|F_l|)$, since $\Omega$ adds over products (by unique factorisation, or by [[grp.series.arithmetic-from-jordan-holder]]). Each $F_i$ is simple, so non-trivial, so $\Omega(|F_i|) \ge 1$. Hence $\Omega(|G|) \ge l$, with equality exactly when $\Omega(|F_i|) = 1$ for every $i$, that is, every $F_i$ has prime order.

$A_5$: $l = 1$, $\Omega(60) = 4$. $S_5$: $l = 2$, $\Omega(120) = 5$. A non-abelian simple factor $F$ has $\Omega(|F|) \ge 2$, since a group of prime order is abelian.

**Techniques.** None from the registry. The proof applies the order formula and counts prime factors.

**Where else.** [[grp.series.false-length-is-the-number-of-prime-factors]]; equality holds exactly for the finite solvable groups ([[grp.solvable.solvable-group]]), whose composition factors are the abelian simple groups.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** True or false? Only the four verdicts are marked; the solution gives a proof or a witness for each.

(a) Two finite groups with the same composition factors have the same order.
(b) Two finite groups with the same composition factors have the same number of composition series.
(c) If $N$ is a normal subgroup of a finite group $G$, then $l(N) \le l(G)$, with equality only if $N = G$.
(d) If the composition factors of a finite group are pairwise non-isomorphic, the group has only one composition series.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) The order of a finite group is the product of the orders of its composition factors ([[grp.series.order-from-factors]]).

(b) $C_4$ has one composition series and $V_4$ has three, and both have the factors $C_2, C_2$.

(c) By [[grp.series.length-additive]], $l(G) = l(N) + l(G/N) \ge l(N)$, with equality exactly when $l(G/N) = 0$, that is when $G/N$ is trivial, that is $N = G$.

(d) $C_6$ has the factors $C_2$ and $C_3$, not isomorphic, and two composition series, $C_6 > U_3 > 1$ and $C_6 > U_2 > 1$. Distinct factors force the factors of any two series to be matched in one way only (Exercise 3(a)), not the series to be equal.

**Techniques.** [[tech.search-the-small-groups-first]] for (b) and (d).

**Where else.** [[grp.series.false-composition-length-monotone]] shows that (c) fails for subgroups that are not subnormal; [[grp.series.false-composition-series-is-unique]].

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $S$ be a subnormal series of a group $G$ that has no proper subnormal refinement; $S$ may have repeated terms. Prove:

(a) deleting the repeated terms of $S$ gives a composition series of $G$;
(b) the non-trivial factors of $S$ are the composition factors of $G$, with multiplicity;
(c) the length of $S$ is at least $l(G)$, with equality exactly when $S$ has no repeated terms; and two such series are equivalent exactly when they have the same length.

<details>
<summary>Solution</summary>

(a) Let $S^\circ$ be $S$ with repeated terms deleted. It is a subnormal series without repeated terms, and two consecutive terms of $S^\circ$ are consecutive terms $G_k > G_{k+1}$ of $S$ ([[grp.series.equivalence-ignores-trivial-factors]], part 1). Suppose $S^\circ$ had a proper subnormal refinement. Then some subgroup $K$, not a term of $S^\circ$, is inserted between two consecutive terms $G_k > G_{k+1}$ of $S^\circ$, with the inserted chain from $G_k$ to $G_{k+1}$ subnormal. Insert the same chain between the same two terms of $S$, which are consecutive in $S$ too. The terms of $S$ are those of $S^\circ$, so $K$ is not a term of $S$, and this is a proper subnormal refinement of $S$, a contradiction. So $S^\circ$ has no repeated terms and no proper subnormal refinement, and it is a composition series by [[grp.series.composition-iff-unrefinable]].

(b) By part 1 of the lemma the factors of $S^\circ$ are the non-trivial factors of $S$; by (a) and [[grp.series.jordan-holder]] they are the composition factors of $G$.

(c) The length of $S$ is its number of non-trivial factors, $l(G)$ by (b), plus its number of trivial factors, which is $0$ exactly when $S$ has no repeated terms. If $S$ and $T$ are two such series, $S^\circ$ and $T^\circ$ are composition series, so equivalent; by parts 2 and 3 of the lemma, $S$ and $T$ are equivalent exactly when they have the same length.

**Techniques.** None from the registry. The solution transfers a refinement from $S^\circ$ to $S$ and then uses the lemma on trivial factors.

**Where else.** [[grp.series.false-unrefinable-series-are-equivalent]]; [[grp.series.false-unrefinable-series-is-a-composition-series]], from the lesson on composition series, is part (a) without the deletion.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** (a) Let $G$ have a composition series and let $H$ be a group with $G \cong G \times H$. Prove that $H$ is trivial.
(b) Show that the hypothesis on $G$ cannot be dropped: find a group $V$ with $V \cong V \times C_2$.

<details>
<summary>Solution</summary>

(a) $G \times H$ is isomorphic to $G$, so it has a composition series, of length $l(G)$, because an isomorphism carries composition series to composition series. By [[grp.series.composition-factors-of-products]], $H$ has a composition series and $l(G \times H) = l(G) + l(H)$. So $l(G) = l(G) + l(H)$, and $l(H) = 0$. A group with a composition series of length $0$ is trivial.

(b) Let $V$ be the group of sequences $(x_1, x_2, \dots)$ with each $x_i \in \mathbb{Z}/2$ and only finitely many $x_i \ne 0$, under addition in each place. The map $V \to V \times \mathbb{Z}/2$, $(x_1, x_2, x_3, \dots) \mapsto ((x_2, x_3, \dots), x_1)$, is a homomorphism, since addition is in each place; it is a bijection, with inverse $((y_1, y_2, \dots), z) \mapsto (z, y_1, y_2, \dots)$. So $V \cong V \times C_2$, and $V$ is not trivial. $V$ is infinite and abelian, so it has no composition series ([[grp.series.abelian-composition-series]]), and the argument of (a) has no length to compare.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the composition length is preserved by isomorphism and adds over direct products.

**Where else.** [[grp.products.cancellation]], which concerns $G \times H \cong G \times K$; [[grp.series.eg-groups-without-composition-series]] has the group $V$; the same counting shows that, for $n \ge 2$, $C_n^a \cong C_n^b$ forces $a = b$.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $G$ be a finite group with a series $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$ in which every term is normal in $G$ and every factor has prime order. Prove that every subgroup $H$ of $G$, and every quotient $G/K$ by a normal subgroup $K$, has a series of the same kind (every term normal in $H$, resp. in $G/K$, and every factor of prime order).

<details>
<summary>Solution</summary>

*Subgroups.* By [[grp.series.series-on-subgroups-and-quotients]], parts 1 and 3, the subgroups $H \cap G_i$ form a normal series of $H$ (each $H \cap G_i$ is normal in $H$, because $G_i$ is normal in $G$), and $(H \cap G_i)/(H \cap G_{i+1})$ is isomorphic to a subgroup of $G_i / G_{i+1}$. A subgroup of a group of prime order has order $1$ or that prime, by Lagrange's theorem. Delete repeated terms: what is left is a series of $H$ with every term normal in $H$ and every factor of prime order.

*Quotients.* By the same theorem, parts 2 and 3, the subgroups $G_i K / K$ form a normal series of $G/K$, and each factor is a quotient of $G_i / G_{i+1}$, so has order $1$ or a prime. Delete repeated terms.

A finite group with such a series is called supersolvable. Its composition factors all have prime order, but the condition asks more: the series must consist of subgroups normal in $G$, not only subnormal.

**Techniques.** [[tech.restrict-and-project-a-series]].

**Where else.** [[grp.solvable.supersolvable-group]]; the same restriction and projection pass solvability to subgroups and quotients in [[grp.solvable.closure-properties]]; Exercise 8.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite group and $N$ a normal subgroup such that $|N|$ and $[G : N]$ have no common prime factor.

(a) Prove that $N$ is the only subgroup of $G$ of order $|N|$.
(b) Prove that a composition factor of $G$ of order dividing $|N|$ occurs in $G$ exactly as often as in $N$, and that every other composition factor of $G$ occurs exactly as often as in $G/N$.

<details>
<summary>Solution</summary>

(a) Let $K \le G$ with $|K| = |N|$. As $N$ is normal, $KN$ is a subgroup and $KN/N \cong K/(K \cap N)$ by the second isomorphism theorem. Its order divides $|K| = |N|$, and, being the order of a subgroup of $G/N$, it divides $[G:N]$. The two numbers have no common prime factor, so $|KN/N| = 1$, $K \le N$, and $K = N$ because they have the same order.

(b) By [[grp.series.length-additive]], $m_S(G) = m_S(N) + m_S(G/N)$ for every simple $S$. The orders of the composition factors of $N$ multiply to $|N|$ ([[grp.series.order-from-factors]]), so each divides $|N|$; likewise each factor of $G/N$ has order dividing $[G : N]$. A composition factor $S$ is not trivial, so $|S| > 1$ has a prime factor, which cannot divide both $|N|$ and $[G:N]$. If $|S|$ divides $|N|$, then $|S|$ does not divide $[G:N]$, so $m_S(G/N) = 0$ and $m_S(G) = m_S(N)$. Otherwise $m_S(N) = 0$ and $m_S(G) = m_S(G/N)$.

For example in $A_4$ with $N = V_4$: $V_4$ is the only subgroup of order $4$, and the factors $C_2, C_2$ come from $N$, $C_3$ from $A_4 / V_4$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]] in (a). [[tech.assemble-from-normal-subgroup-and-quotient]] in (b).

**Where else.** [[grp.series.subnormal-coprime-index-normal]], from the first lesson of this cluster, where a subnormal subgroup of order coprime to its index is shown to be normal; [[grp.sylow.normal-iff-unique]] is the case of a Sylow subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $M_1, \dots, M_k$ be distinct maximal normal subgroups of a group $G$, and $D = M_1 \cap \cdots \cap M_k$. Prove that $G/D$ is isomorphic to $G/M_{j_1} \times \cdots \times G/M_{j_r}$ for some indices $j_1 < \cdots < j_r$. Show by an example that one cannot always take all $k$ of them.

<details>
<summary>Solution</summary>

For a set $J$ of indices, let $D_J = \bigcap_{j \in J} M_j$ and let $\varphi_J : G \to \prod_{j \in J} G/M_j$ be the homomorphism $g \mapsto (g M_j)_{j \in J}$. Its kernel is $D_J$, so $G / D_J$ is isomorphic to the image of $\varphi_J$. Call $J$ *good* if $\varphi_J$ is onto. Every one-element set is good. Choose a good $J$ with as many elements as possible.

*Claim: $D_J \le M_i$ for every $i$.* For $i \in J$ this holds by definition. Let $i \notin J$ and suppose $D_J \not\le M_i$. $D_J$ is normal in $G$, so $D_J M_i$ is a normal subgroup properly containing $M_i$, and $D_J M_i = G$ as $M_i$ is a maximal normal subgroup. Then $J \cup \lbrace i \rbrace$ is good: given $(x_j M_j)_{j \in J}$ and $y M_i$, choose $g$ with $\varphi_J(g) = (x_j M_j)_j$ and write $g^{-1} y = d m$ with $d \in D_J$, $m \in M_i$. Then $gd$ has the same image as $g$ under $\varphi_J$, since $d \in D_J$, and $gd = y m^{-1} \in y M_i$. This contradicts the choice of $J$.

So $D_J \le M_1 \cap \cdots \cap M_k = D \le D_J$, and $D = D_J$. Hence $G/D = G/D_J \cong \prod_{j \in J} G/M_j$.

*Example.* $V_4$ has three subgroups of order $2$, $M_1$, $M_2$, $M_3$, all maximal normal, and $D = 1$. Then $G/D \cong V_4$ has order $4$, while the product of all three quotients has order $8$. Any two of them form a good set. Another example: $S_3 \times S_3$ has three normal subgroups of index $2$ (the kernels of $(a, b) \mapsto \operatorname{sgn} a$, of $(a, b) \mapsto \operatorname{sgn} b$ and of $(a, b) \mapsto \operatorname{sgn} a \cdot \operatorname{sgn} b$), meeting in $A_3 \times A_3$ of index $4$.

For $k = 2$ the claim gives statement 4 of the diamond lemma: $J = \lbrace 1, 2 \rbrace$ is good because $M_1 \not\le M_2$.

**Techniques.** [[tech.map-into-a-product-by-components]]: $G/D$ embeds in the product of the quotients. [[tech.choose-an-extremal-object]]: a largest good set of indices.

**Where else.** [[grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients]]; [[grp.products.false-subdirect-of-simple-is-everything]], where a subgroup of a product of two simple groups maps onto both factors and is still not the whole product: there the two projections have the same kernel, which the distinct $M_i$ here rule out; the Chinese remainder theorem is the case $G = \mathbb{Z}$ with $M_i = p_i \mathbb{Z}$ for distinct primes.

</details>

<!-- unit: kind=exercise id=x.grp.series.jordan-holder.17 form=explore marking=judged level=4 check=attacked -->
**Exercise 17.** Some lists of composition factors belong to only one group: $C_2, C_3$ do not (Exercise 5), but $C_3, C_5$ do, since every group of order $15$ is cyclic. Which finite lists of cyclic groups of prime order, $C_{p_1}, \dots, C_{p_k}$ with repetition allowed, are the composition factors of exactly one group up to isomorphism? Test small cases, state a conjecture in terms of $n = p_1 \cdots p_k$, and prove it.

<details>
<summary>Solution</summary>

**One line of development.** Every group with these factors has order $n = p_1 \cdots p_k$, and $C_n$ is always one of them. The question is when there is no other.

*Repeated prime.* If two of the primes are equal, say to $p$, then $p$ divides $n/p$. The groups $C_n$ and $C_p \times C_{n/p}$ both have the factors $C_{p_1}, \dots, C_{p_k}$ ([[grp.series.composition-series-of-cyclic-groups]], [[grp.series.composition-factors-of-products]]), and they are not isomorphic: $C_n$ has an element of order $n$, while in $C_p \times C_{n/p}$ the order of $(a, b)$ is the least common multiple of the orders of $a$ and $b$, which divide $p$ and $n/p$, so it divides $n/p$, as $p$ divides $n/p$. So the primes must be distinct, $n$ squarefree.

*A prime dividing another prime minus one.* If $p$ and $q$ are among the primes and $p$ divides $q - 1$, there is a non-abelian group $F$ of order $pq$, the maps $x \mapsto ax + b$ of $\mathbb{Z}/q$ with $a^p = 1$ ([[grp.products.order-pq-inside-affine-group]]). Then $F \times C_{n/(pq)}$ is non-abelian with the factors $C_{p_1}, \dots, C_{p_k}$, so it is a second group.

*Conjecture.* Exactly one group has the factors $C_{p_1}, \dots, C_{p_k}$ if and only if the $p_i$ are distinct and no $p_i$ divides $p_j - 1$; equivalently, $\gcd(n, \varphi(n)) = 1$, where $\varphi$ is Euler's function ([[grp.cosets.euler-phi]]). The two forms agree because $\varphi(u v) = \varphi(u) \varphi(v)$ for coprime $u$ and $v$ ([[grp.products.crt-units]]) and $\varphi(p^a) = p^{a-1}(p - 1)$, so $\varphi(n)$ is the product of the numbers $p^{a-1}(p - 1)$ over the prime powers $p^a$ that divide $n$ exactly. If $p^2$ divides $n$, then $p$ divides $\varphi(n)$, so $\gcd(n, \varphi(n)) = 1$ forces $n$ to be squarefree; and for squarefree $n$, $\varphi(n) = \prod (p_i - 1)$, which has no prime factor in common with $n$ exactly when no $p_i$ divides any $p_j - 1$. The numbers below $60$ with this property are $1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47, 51, 53, 59$.

*Proof of the converse.* Suppose $\gcd(n, \varphi(n)) = 1$ and $G$ has the factors $C_{p_1}, \dots, C_{p_k}$; we show $G$ is cyclic, by induction on $k$. For $k \le 1$, $G$ has order $1$ or a prime. For $k \ge 2$, let $M$ be the second term of a composition series, so $G/M \cong C_p$ for one of the primes $p$, and $M$ has the remaining factors. As $n$ is squarefree, $\varphi(n) = \varphi(n/p)(p - 1)$, so $\varphi(n/p)$ divides $\varphi(n)$ and $n/p$ also satisfies $\gcd(n/p, \varphi(n/p)) = 1$; so $M$ is cyclic of order $n/p$ by induction. $G$ acts on $M$ by conjugation, and $G/C_G(M)$ embeds in $\operatorname{Aut}(M)$ ([[grp.homs.n-over-c]]), which has order $\varphi(n/p)$ ([[grp.zoo.cn-automorphisms]]). As $M$ is abelian, $M \le C_G(M)$, so $[G : C_G(M)]$ divides $[G : M] = p$. And $p$ does not divide $\varphi(n/p)$, which divides $\varphi(n)$. So $C_G(M) = G$, and $M$ lies in the centre $Z(G)$. Then $G/Z(G)$ is a quotient of $G/M \cong C_p$, so cyclic, and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). An abelian group of squarefree order $n$ has an element of each prime order dividing $n$ (Cauchy's theorem, [[grp.actions.cauchy]]), and the product of these commuting elements of coprime orders has order $n$; so $G$ is cyclic. For the order of the product: if $a$ and $b$ commute and have coprime orders $r$ and $s$, then $(ab)^{rs} = a^{rs} b^{rs} = e$; and if $(ab)^t = e$, then $a^t = b^{-t}$ lies in $\langle a \rangle \cap \langle b \rangle$, which is trivial because the orders of the two subgroups are coprime (`grp.cosets.coprime-orders-meet-trivially`), so $a^t = b^t = e$, $r$ and $s$ divide $t$, and $rs$ divides $t$. So $ab$ has order $rs$, and multiplying in the elements of prime order one at a time gives an element of order $n$.

**What else a reader might find.** The condition $\gcd(n, \varphi(n)) = 1$ is known to characterise the $n$ for which every group of order $n$ is cyclic; the step from "every group with these composition factors" to "every group of this order" needs that every group of such an order has cyclic composition factors, which is a harder theorem. The case $k = 2$ is [[grp.sylow.order-pq]].

**Techniques.** [[tech.induct-along-a-series]]: induction on the number of composition factors, removing the top one. [[tech.search-the-small-groups-first]] to find the pattern.

**Where else.** [[grp.sylow.order-pq]]; [[grp.series.groups-with-given-small-factors]]; [[grp.cosets.quotient-by-centre-cyclic]] is used the same way in [[grp.pgroups.order-p-squared]].

</details>

## Techniques in this lesson

**[[tech.induct-along-a-series]]: induct on the length of a series, handling one factor at each step.** Used in Proofs B and D of the theorem (induction on the length of a composition series, removing the top factor), in Exercise 7, and in Exercise 17 (induction on the number of composition factors). Where else: [[grp.solvable.derived-series]], [[grp.nilpotent.central-series]].

**[[tech.take-a-maximal-normal-subgroup]]: choose a maximal normal subgroup, so that the quotient is simple, and continue inside it.** The second term of a composition series is a maximal normal subgroup, and Proofs B, C and D and Exercises 7 and 9 start there. Where else: [[grp.series.composition-series-exists]], [[grp.homs.simple-group]].

**[[tech.slide-across-the-diamond]]: pass between $H/(H \cap N)$ and $HN/N$.** The diamond lemma is this move applied twice, once to each side; used in Proofs B and C and in Exercises 2 and 9. Where else: [[grp.homs.second-isomorphism]], [[grp.homs.butterfly]].

**[[tech.induct-on-the-order]].** Proof C. Where else: [[grp.sylow.existence]], [[grp.series.composition-series-exists]].

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or project it to a quotient.** Proof D of the theorem and Proof B of additivity (through [[x.grp.series.composition-series.13]]), Exercises 8 and 14. Where else: [[grp.solvable.closure-properties]], [[grp.series.series-on-subgroups-and-quotients]].

**[[tech.map-into-a-product-by-components]]: a homomorphism into a product, one coordinate at a time.** Proof B of the diamond lemma and Exercise 16. Where else: the Chinese remainder theorem ([[grp.products.crt]]).

**[[tech.assemble-from-normal-subgroup-and-quotient]].** Exercises 1 and 15, where the factors of $G$ are those of $N$ and of $G/N$. Where else: [[grp.solvable.closure-properties]].

**[[tech.distinguish-by-an-invariant]].** Exercises 5 and 13; the witnesses to [[grp.series.false-same-composition-factors-implies-isomorphic]] and the example of the groups of order $8$. Where else: [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]].** The least witnesses of the false statements; Exercises 11 and 17. Where else: [[grp.zoo.counterexamples]].

**[[tech.multiply-by-a-normal-subgroup]]: form $KN$ with $N$ normal.** Exercise 15(a), where $KN/N$ is a subgroup of $G/N$ whose order divides both $|N|$ and $[G:N]$. Where else: [[grp.cosets.product-is-subgroup]], [[grp.homs.second-isomorphism]].

**[[tech.choose-an-extremal-object]].** Exercise 16: a largest set of indices for which the map is onto. Where else: [[grp.abelian.finite-structure]].

**[[tech.drop-a-hypothesis]].** Exercise 2(b) and the false statements on series of equal length and on unrefinable series, which drop one hypothesis of the theorem each. Where else: [[grp.series.false-unrefinable-series-is-a-composition-series]].

Two moves of this lesson have no entry in the registry, and a proposal is made in the writer's report: refining an arbitrary series against a composition series and noting that the composition series only gains repetitions (Proof A, Exercise 12, and [[grp.series.refine-to-composition-series]]), and the diamond of two maximal normal subgroups as a step of an induction (Proofs B and C, Exercises 7 and 9, and [[grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups]]).

Exercises 3, 4, 6, 10 and 12 use none of the registered techniques; each says what it does instead.

## Connections

- **What the theorem uses.** Proof A uses the Schreier refinement theorem ([[grp.series.schreier-refinement]]) and the fact that composition series cannot be refined ([[grp.series.composition-iff-unrefinable]]). Proofs B and C use the diamond lemma, which is the second isomorphism theorem ([[grp.homs.second-isomorphism]]) applied to two maximal normal subgroups. Proof D uses the way one composition series is cut by a normal subgroup ([[x.grp.series.composition-series.13]]).
- **What uses it.** The definition of composition factors and composition length ([[grp.series.composition-factors]]), additivity ([[grp.series.length-additive]]), the factors of products, the computations of the next lesson ([[grp.series.composition-factors-of-symmetric-groups]]), and every later uniqueness theorem of the cluster: chief series ([[grp.series.chief-jordan-holder]]) and groups with operators ([[grp.series.operator-jordan-holder]]), of which the uniqueness of the dimension of a vector space is a case ([[grp.series.dimension-from-jordan-holder]]).
- **What it specialises to.** Unique factorisation of integers, for cyclic groups ([[grp.series.arithmetic-from-jordan-holder]]).
- **What it is the same idea as.** Proof B is a diamond argument: two different first steps are rejoined one level down, and induction does the rest. The uniqueness of reduced words in a free group is proved the same way ([[grp.free.reduced-words]]), and so is the uniqueness of chief factors from two minimal normal subgroups ([[grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups]]).
- **What it is easily confused with.** The composition factors do not determine the group ([[grp.series.false-same-composition-factors-implies-isomorphic]]), nor the order in which the factors may appear ([[grp.series.false-every-order-of-factors-occurs]]), nor the factors of arbitrary subgroups ([[grp.series.false-subgroup-factors-among-group-factors]]). Series that are not composition series need not be equivalent, even when they have equal length and no repeated terms, or cannot be refined. The theorem is about subnormal series; for chains of arbitrary subgroups the analogue fails ([[grp.series.false-maximal-chains-of-subgroups-have-equal-length]]).
- **What generalises it.** The theorem for groups with operators ([[grp.series.operator-jordan-holder]]), and beyond group theory the theorem for modules of finite length and for modular lattices of finite length. No connection was looked for outside algebra.

## Check record

**Script.** `checks/jordan_holder.py` (plain Python, no libraries) builds the groups as permutation groups, finds normal subgroups as joins of normal closures of elements, and lists all composition series by descending through maximal normal subgroups; for each group whose composition factors it reports, it checks that every composition series gives the same multiset. Factors of prime order are identified by their order; the one factor of order $60$ that occurs is checked to be non-abelian and is labelled $A_5$. It asserts: every claim of the pair (the three series of $C_{12}$ with their orders and factors; the seven series of $D_4$, their second terms, the five third terms, and that $\langle s \rangle$ is one and is not normal); the diamond lemma on every pair of maximal normal subgroups of nine groups ($C_6$, $C_{12}$, $V_4$, $D_4$, $Q_8$, $S_4$, $A_4$, $S_3 \times S_3$, $A_4 \times C_2$), which earns the mark `script` only for the concrete claims, not for the lemma; the examples of standard groups ($C_n$ for $n \le 12$, $D_n$ for $3 \le n \le 12$, $Q_8$, $S_3$, $A_4$, $S_4$, $S_5$, $C_2 \times A_5$ with its two series and its centre), of the two diamonds, of $C_{60}$ (twelve series) and $A_5$, and of the five groups of order $8$ (pairwise non-isomorphic, all with factors $C_2, C_2, C_2$); the witnesses to all seven false statements; and the answers to Exercises 1, 2(b), 3, 4 (including the explicit series, the matrices $J$, $K$ and $JK$ with $J^2 = K^2 = -I$ and $KJ = -JK$, that exactly six matrices of $SL_2(\mathbb{F}_3)$ square to $-I$, namely those of trace $0$, that only $\pm I$ square to $I$, that $\lbrace \pm I, \pm J, \pm K, \pm JK \rbrace$ is closed and equals $Q$, and the identity $g^2 = (a + d) g - (ad - bc) I$ for all $81$ matrices over $\mathbb{F}_3$), 5 (including, for $SL_2(\mathbb{F}_5)$, its order, factors, centre $\lbrace \pm I \rbrace$ and that only $\pm I$ square to $I$; the $31$ elements of order $2$ of $C_2 \times A_5$ and the $15$ of $A_5$; and the centres of $S_5$ and $C_2 \times A_5$) and 11(b), 11(d). The unit [[grp.series.two-maximal-normal-subgroups]] is a general statement and is not marked `script`. Minimality: for the false statements on isomorphism, on the order of factors and on series of equal length, the script checks every group of order at most $7$ in the list $C_1, C_2, C_3, C_4, V_4, C_5, C_6, S_3, C_7$, which is complete by [[grp.classification.order-up-to-7]]; the script does not prove that the list is complete. For the two false statements with witness $A_5$, minimality is proved in the unit from [[grp.sylow.no-simple-below-60]]; the script also checks, on 226 groups of order less than $60$ that it builds (the cyclic groups $C_1$ to $C_{59}$, the dihedral groups $D_3$ to $D_{29}$, $S_4$, $SL_2(\mathbb{F}_3)$, $Q_8$, $V_4$, $A_4$, the groups of maps $x \mapsto ax + b$ of orders $20$, $42$, $21$, $39$, $55$ and $57$, and direct products of two or three small groups), that every composition factor has prime order, which with Lagrange's theorem gives both claims for those groups. That search is not exhaustive. For the false statement on groups with factors $C_2$, minimality is by the proof in the unit. The example of $\mathbb{Z}$ is not checked by script. The script also checks instances only, which do not earn the mark `script` on their own: Exercise 10 for six groups, Exercise 15 for $S_3$, $A_4$ and $D_{15}$, Exercise 16 for $V_4$, $S_3 \times S_3$, $C_6$, $C_{12}$ and $D_4$, and in Exercise 17 the list of $n < 60$, the equivalence of the two forms of the condition for $n < 200$, the non-abelian groups for $n = 6, 10, 14, 21, 30, 39, 42$, and, for every $n$ in $4, 8, 9, 12, 16, 18, 20, 24, 27, 28, 36$ and every prime $p$ with $p^2$ dividing $n$, that $C_n$ and $C_p \times C_{n/p}$ have the same factors and that every element of the second has order dividing $n/p$. Exercise 10 is marked `script` because its values for $A_5$ and $S_5$ are asserted; Exercises 15, 16 and 17 are not marked `script`, as their concrete claims are only instances of what is proved.

**Attack.**

*Round 1 (attack of the whole lesson), 5 December 2026.* The attacker read every unit and re-derived the four proofs of the theorem (Proof A with no induction; Proof B by strong induction on the length, each use of the hypothesis on something shorter; Proof C on $|G|$; Proof D on $n$), the counting of repeated terms (the lemma, $(S^\ast)^\circ = S$, the paragraph on how factors are counted, Exercise 12), and the computations ($D_4$ with seven series; the normal subgroups and two series of $C_2 \times A_5$; $S_5$; $GL_2(\mathbb{F}_3)$ and the element orders of $SL_2(\mathbb{F}_3)$; Exercise 3; the twelve series of $C_{60}$; the list of $n < 60$ with $\gcd(n, \varphi(n)) = 1$; the least witnesses of orders $8$, $6$, $4$, $8$), and found them correct. Every unit is marked `attacked`. Thirteen objections, all resolved:

1. [[x.grp.series.jordan-holder.17]], error. In the step on a repeated prime, "$C_p \times C_p \times C_m$ has no element of order $p^2$" is false when $p^4$ divides $n$ (for $n = 16$, $C_2 \times C_2 \times C_4$ has elements of order $4$). *Fixed:* the step now compares $C_n$ with $C_p \times C_{n/p}$, in which every element has order dividing $n/p$ because $p$ divides $n/p$. The script asserts the new comparison for eleven values of $n$, $16$ among them.
2. [[x.grp.series.jordan-holder.07]], gap. No line proved the base case $n = 0$, which line (h) needs when $n = 1$. *Fixed:* line (d) now settles $n = 0$; the number of lines and the answer are unchanged.
3. [[grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients]], unclear. The comparison said Proof B is the one that generalises to $k$ maximal normal subgroups, but Exercise 16 shows surjectivity by Proof A's maximality argument. *Fixed:* the comparison now says that Exercise 16 combines Proof B's map with Proof A's argument, and that Proof B's step through simplicity does not extend directly. (Superseded in round 2, entry 1.)
4. [[x.grp.series.jordan-holder.04]], gap. That the eight elements of $SL_2(\mathbb{F}_3)$ of order $1$, $2$ or $4$ form a subgroup isomorphic to $Q_8$ was stated without reason. *Fixed:* the solution finds these elements by the Cayley–Hamilton theorem ($\pm I$ and the six matrices of trace $0$), names them as $\pm I, \pm J, \pm K, \pm JK$, and checks closure and the relations of $Q_8$. The script asserts each new concrete claim.
5. [[grp.series.arithmetic-from-jordan-holder.proof-composition-series-of-a-cyclic-group]], unclear. The letter $e$ stood both for a divisor and for the identity. *Fixed:* the divisor is now $c$.
6. [[x.grp.series.jordan-holder.13]], nit. "$C_n^a \cong C_n^b$ forces $a = b$" fails for $n = 1$. *Fixed:* "for $n \ge 2$".
7. [[x.grp.series.jordan-holder.07]], nit. The reason against line (g) used orders, meaningless for infinite $G$. *Fixed:* the order clause is gone; the reason is that $M/D$ is a proper non-trivial normal subgroup of $G/D$.
8. [[x.grp.series.jordan-holder.05]], nit. The remark on $SL_2(\mathbb{F}_5)$ used that $PSL_2(\mathbb{F}_5)$ is simple without citing it. *Fixed:* it cites [[grp.linear.psl-simple]], now in the front matter's `assumes`.
9. [[grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term]], nit. The id says "first term" and the title "second term"; the Uses line, and that of [[grp.series.length-additive.proof-cut-a-composition-series-by-n]], omitted the lemma on trivial factors, whose part 1 both proofs use. *Fixed:* the id is kept; the title and the idea now speak of the first term of $T$ below $G$, $N = H_1$; both Uses lines cite [[grp.series.equivalence-ignores-trivial-factors]].
10. [[grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups]], nit. The Uses line omitted [[grp.series.refinement]], whose definition of equivalence the proof uses with its transitivity. *Fixed:* added.
11. Techniques section, nit. [[tech.take-a-maximal-normal-subgroup]] was said to be used in Exercise 9, whose Techniques line did not list it. *Fixed:* Exercise 9 now lists it ([[x.grp.series.jordan-holder.09]]).
12. Comparison of the four proofs (in [[grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term]]), nit. "Proof A is the proof that works for groups with operators" read as the only one. *Fixed:* "a proof".
13. [[grp.series.false-every-order-of-factors-occurs]], nit. The title was ambiguous. *Fixed:* it now says that every ordering of the composition factors is the sequence of factors of some composition series.

*Round 2 (second attack: changed units and units with an error or gap), 5 December 2026.* The attacker examined twelve units: [[x.grp.series.jordan-holder.17]], [[x.grp.series.jordan-holder.07]], [[x.grp.series.jordan-holder.04]], [[x.grp.series.jordan-holder.05]], [[x.grp.series.jordan-holder.09]], [[x.grp.series.jordan-holder.13]], [[grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients]] with its comparison paragraph, [[grp.series.arithmetic-from-jordan-holder.proof-composition-series-of-a-cyclic-group]], [[grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term]] with the comparison of the four proofs, [[grp.series.length-additive.proof-cut-a-composition-series-by-n]], [[grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups]] and [[grp.series.false-every-order-of-factors-occurs]]; also the `assumes` list and the round-1 entries on these units. The attacker found round-1 fixes 1, 2, 4 to 7 and 9 to 13 right, and recomputed the list of $n < 60$ with $\gcd(n, \varphi(n)) = 1$, the element orders, trace-$0$ matrices and series of $SL_2(\mathbb{F}_3)$, the single element of order $2$ of $SL_2(\mathbb{F}_5)$ against the $31$ of $C_2 \times A_5$, the answer to Exercise 7, Proofs B and D, Proof B of additivity, Exercises 9 and 13, unique factorisation, the remark on Euclid's lemma and the minimality argument, and found them sound. Nine objections, all resolved:

1. [[grp.series.two-maximal-normal-subgroups.proof-embed-in-the-product-of-quotients]], comparison paragraph, unclear. The round-1 fix went too far: Proof B's key step does extend to more quotients, one at a time (the image of $D_J$ in the simple group $G/M_i$ is $1$ or $G/M_i$); what fails for three or more is that $D_J \le M_i$ becomes possible, as in $V_4$. "Neither proof alone handles more than two" and "combines the two" were doubtful, and "Proof B never mentions $MN$ until the end" conflicted with its key step, which uses $MN/N$. *Fixed:* the paragraph now says that both arguments extend one quotient at a time (Proof A: $D_J M_i$ is $M_i$ or $G$; Proof B: $D_J M_i/M_i$ is $1$ or $G/M_i$), that what does not extend is the exclusion of the first case, which $M_1 \ne M_2$ gives for two but $V_4$ defeats for three, and that this is why Exercise 16 chooses $J$. The sentence on $MN$ now names the key step through $MN/N$.
2. [[x.grp.series.jordan-holder.17]], gap. The converse used, without citation, that $|\operatorname{Aut}(C_m)| = \varphi(m)$ with $\varphi(m) = \prod (p - 1)$ for squarefree $m$, and that a product of commuting elements of coprime orders has order the product. *Fixed:* the first is cited from [[grp.zoo.cn-automorphisms]], and the product formula for $\varphi$ from [[grp.products.crt-units]] and [[grp.cosets.euler-phi]]; the second is proved in the solution from `grp.cosets.coprime-orders-meet-trivially`. All four are in `assumes`.
3. [[x.grp.series.jordan-holder.17]], unclear. "$\varphi(n) = \prod (p_i - 1)$ for squarefree $n$" defined $\varphi$ only for squarefree $n$ while the equivalence was claimed for all $n$; and "if $p_1 = p_2 = p$" should say that two of the primes are equal. *Fixed:* $\varphi$ is Euler's function; the solution now shows that $p^2 \mid n$ implies $p \mid \varphi(n)$, so the gcd condition forces $n$ squarefree, where $\varphi(n) = \prod (p_i - 1)$. The other wording is changed as asked.
4. [[x.grp.series.jordan-holder.04]], nit. The Cayley–Hamilton identity was used without reason; the reason for [[grp.cosets.index-two-normal]] in `assumes` omitted Exercise 4; and a composition series has many correct answers under `marking=rule`. *Fixed:* the solution verifies $g^2 = (a + d) g - (ad - bc) I$ by multiplying out, and the script asserts it for every matrix over $\mathbb{F}_3$; the reason now names Exercise 4; the exercise says that only the order, the factors and the length are marked.
5. [[x.grp.series.jordan-holder.05]], nit. Part (c) asked for a proof under `marking=rule`; the remark separated $SL_2(\mathbb{F}_5)$ from $C_2 \times A_5$ but not from $S_5$; the claim on transpositions and the single element of order $2$ of $SL_2(\mathbb{F}_5)$ lacked reasons. *Fixed:* the exercise says that only the lists and the two groups are marked; the remark separates $SL_2(\mathbb{F}_5)$ from $S_5$ by the centre; the solution gives the conjugation $\sigma (i\,k) \sigma^{-1} = (j\,\sigma(k))$ and derives $g^2 = I \Rightarrow g = \pm I$ from the Cayley–Hamilton identity; the script asserts the centres, the $31$ and $15$ elements of order $2$, and that only $\pm I$ square to $I$ in $SL_2(\mathbb{F}_5)$.
6. [[grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term]], nit. The Uses line listed [[grp.homs.maximal-normal-subgroup]], which the proof does not need, and omitted [[grp.series.refinement]]. *Fixed:* swapped, with a note that $G/N$ is simple because $T$ is a composition series; the reasons for both in `assumes` are updated (Proofs B and C, not D, for maximal normal subgroups).
7. Comparison of the four proofs, unclear. Proof D does not use "one row of the grid of Proof A": the terms $N \cap G_i$ are not terms of the grid of $S$ against $T$ unless $H_2 = 1$. And Proof A was credited with a claim about arbitrary subnormal series, though it treats only two composition series. *Fixed:* Proof D is now said to use the grid of $S$ against $G > N > 1$; the paragraph on Proof A says that the stronger claim is the refinement theorem, applied to an arbitrary series and a composition series, together with Proof A's count.
8. `assumes`, for [[grp.series.arithmetic-from-jordan-holder.proof-composition-series-of-a-cyclic-group]], nit. The reasons for [[grp.series.composition-series-of-cyclic-groups]] and [[grp.foundations.subgroups-of-cyclic]] did not match the proof, which re-derives part 1 and cites the second directly. *Fixed:* both reasons are reworded; the first now names the pair, Exercises 3 and 17, the example of standard groups and the false statement on orderings, and says that the proof of unique factorisation writes part 1 out again.
9. Round-1 entry 1 of this record, nit. $C_4 \times C_4$ is not of the form $C_p \times C_p \times C_m$. *Fixed:* dropped from that entry.
