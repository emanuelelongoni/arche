---
id: lesson.grp.solvable.supersolvable-groups
title: Supersolvable groups
cluster: grp.solvable
state: draft
assumes:
  - id: grp.series.chief-series
    reason: The formulations of supersolvability by chief factors, the theorem on chief factors, the theorem on the derived subgroup and both proofs of the tower theorem are stated with chief series and chief factors.
  - id: grp.series.chief-series-exists
    reason: Proof A of the theorem on chief factors and the step (d) => (a) of Proof B of that theorem use that a finite group has a chief series; Proof A of the theorem on chief factors (for a minimal normal subgroup), the second proof of part 2 of the closure theorem, Proof B of the tower theorem and Proof B of the theorem on subgroups of every order take a chief series through a given normal subgroup.
  - id: grp.series.chief-jordan-holder
    reason: Proof B of the theorem on chief factors compares the factors of two chief series.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Subgroups of cyclic groups are cyclic (Proof A of the theorem on chief factors, the closure theorem, and the theorem on the derived subgroup, where G/C embeds in a cyclic group of order p - 1); a finite cyclic group has exactly one subgroup of each order dividing its order (both proofs of the theorem on chief factors).
  - id: grp.homs.first-isomorphism
    reason: The closure theorem, Proof A of the theorem on chief factors and Exercise 10 compare a factor of an induced series with a factor of the original one through a homomorphism and its kernel; the proof of the theorem on the derived subgroup embeds G/C in Aut(H/K), where C is the kernel of the action by conjugation.
  - id: grp.solvable.commutator-trivial-iff-commute
    reason: Part 2 of the proof of the theorem on the derived subgroup reads [x, y] in D_{i+1} as saying that x and y commute modulo D_{i+1}.
  - id: grp.homs.third-isomorphism
    reason: Part 4 of the closure theorem identifies the factors of a series lifted from G/N with the factors of the series of G/N.
  - id: grp.homs.correspondence
    reason: Series are lifted from G/N to G throughout, with normality in G and orders preserved; maximal subgroups of G/N are the M/N with M maximal in G and containing N (Exercises 14 and 15).
  - id: grp.homs.aut-of-cyclic
    reason: The theorem on the derived subgroup uses that the automorphisms of a cyclic group of prime order p form an abelian group of order p - 1; Proof B of the tower theorem uses the order p - 1.
  - id: grp.homs.characteristic-subgroup
    reason: Proof A of the theorem on chief factors, both proofs of the tower theorem and Exercises 7 and 20 pass a subgroup that is unique of its order in a normal subgroup (or normal section) on to normality in G.
  - id: grp.solvable.abelian-quotient-criterion
    reason: The theorem on the derived subgroup uses that G' is normal and lies in every normal subgroup with abelian quotient; the false converse of that theorem and Exercise 11 use the same fact to bound a derived subgroup (A_4' in V_4, G' in U).
  - id: grp.solvable.solvable-equivalent-definitions
    reason: Part 5 of the closure theorem uses formulation (b') of solvability, a normal series with abelian factors; the false statement on subnormal series uses formulation (c).
  - id: grp.solvable.closure-properties
    reason: Exercise 14 concludes that a group is solvable from a solvable normal subgroup and a solvable quotient.
  - id: grp.solvable.maximal-subgroup-prime-power-index
    reason: Proof A of the theorem on maximal subgroups uses that every minimal normal subgroup of the quotient of a finite solvable group by the core of a maximal subgroup has order equal to the index of that maximal subgroup.
  - id: grp.solvable.maximal-subgroup-complements-minimal-normal
    reason: Exercise 15 uses that a maximal subgroup not containing an abelian minimal normal subgroup N has index |N|.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: Exercise 15 uses that a minimal normal subgroup of a finite solvable group is an elementary abelian p-group.
  - id: grp.solvable.schur-zassenhaus-abelian-case
    reason: Proof A of the theorem on subgroups of every order takes a complement of a normal subgroup of prime order p in a subgroup of order dp with p not dividing d.
  - id: grp.solvable.schur-zassenhaus
    reason: Proof B of the theorem on subgroups of every order takes a complement of a normal Sylow subgroup that need not be abelian.
  - id: grp.solvable.hall-converse
    reason: Exercise 13 derives solvability from the existence of a p-complement for every prime p.
  - id: grp.solvable.p-groups-solvable
    reason: Exercise 14 uses that a finite p-group is solvable.
  - id: grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4
    reason: The examples of A_4 and S_4 use the lists of their normal subgroups, 1, V_4, A_4 and 1, V_4, A_4, S_4.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof A of the theorem on p-groups chooses a central subgroup of order p.
  - id: grp.pgroups.normal-meets-centre
    reason: Proof B of the theorem on p-groups shows that a minimal normal subgroup of a p-group is central.
  - id: grp.actions.cauchy
    reason: Proof A of the tower theorem, the example of A_4 and Exercises 7 and 20 take a subgroup of prime order.
  - id: grp.actions.smallest-prime-index
    reason: Proof A of the tower theorem uses that in a group of order pq with p < q a subgroup of index p is normal.
  - id: grp.sylow.existence
    reason: Proof B of the tower theorem and Proof B of the theorem on subgroups of every order take a Sylow subgroup of a subgroup.
  - id: grp.sylow.normal-iff-unique
    reason: The pair, both proofs of the tower theorem and the false statement on the smallest prime use that a Sylow subgroup is normal exactly when it is the only Sylow subgroup for its prime.
  - id: grp.sylow.counting
    reason: Exercises 3, 7, 14, 19 and 20 use that the number of Sylow p-subgroups is congruent to 1 mod p, divides the index of a Sylow p-subgroup and equals the index of its normaliser.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The example of A_4 uses that A_4 has no subgroup of order 6.
  - id: grp.products.direct-product
    reason: Part 3 of the closure theorem and Exercises 1, 15 and 18 work in direct products.
  - id: grp.cosets.lagrange
    reason: Used throughout to compare orders and indices.
  - id: grp.cosets.product-formula
    reason: Proof B of the tower theorem, Proof B of the theorem on maximal subgroups, both proofs of the theorem on subgroups of every order and Exercises 7, 9 and 16 compute the order of a product HK.
  - id: grp.cosets.index-two-normal
    reason: The pair, the infinite dihedral group among the definition's examples, the examples of dihedral groups and of A_4, the false statements on the smallest prime and on normal subgroups of every order (A_3 normal in S_3), and Exercises 1, 7, 9, 16, 17 and 19 use that a subgroup of index 2 is normal.
  - id: grp.cosets.product-is-subgroup
    reason: Proof A of the theorem on chief factors, Proof B of the theorem on maximal subgroups, Proof B of the theorem on subgroups of every order and Exercise 19 use that a product of a subgroup with a normal subgroup is a subgroup.
  - id: grp.cosets.dedekind-law
    reason: The remark after the proofs of the theorem on maximal subgroups and Exercise 12 intersect a factorisation G = MX with a subgroup containing X.
  - id: grp.homs.quotient-universal-property
    reason: The closure theorem and Proof A of the theorem on chief factors pass from a homomorphism whose kernel contains a subgroup to a homomorphism out of the quotient.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The theorem on the derived subgroup and Exercise 12 use that the multiplicative group of a finite field is cyclic.
  - id: grp.pgroups.order-p-squared
    reason: The false statement on the smallest prime and Exercises 7 and 20 use that a group of order p^2 is abelian.
  - id: grp.sylow.conjugacy
    reason: Exercise 20 uses that the Sylow 3-subgroups of a group of order 12 are conjugate.
  - id: grp.sylow.order-pq
    reason: Exercise 19 uses that a group of order 15 is cyclic.
techniques: [tech.restrict-and-project-a-series, tech.pass-through-a-characteristic-subgroup, tech.lift-from-a-quotient, tech.induct-through-the-centre, tech.act-on-normal-subgroup-by-automorphisms, tech.work-in-a-quotient, tech.use-the-smallest-prime-divisor, tech.induct-on-the-order, tech.take-a-minimal-normal-subgroup, tech.supplement-a-maximal-subgroup, tech.multiply-by-a-normal-subgroup, tech.induct-along-a-series, tech.narrow-the-sylow-count, tech.build-normal-subgroups-from-classes, tech.search-the-small-groups-first, tech.realise-inside-a-concrete-group, tech.tabulate-and-guess, tech.ask-for-the-converse, tech.act-by-conjugation-on-subgroups, tech.take-a-minimal-counterexample, tech.map-into-a-product-by-components, tech.do-linear-algebra-over-fp, tech.build-a-semidirect-product, tech.count-elements-until-no-room, tech.drop-a-hypothesis]
connections:
  - from: grp.solvable.supersolvable-chief-factors
    rel: contrasts-with
    to: grp.solvable.chief-factors-elementary-abelian
    reason: A finite group is solvable iff every chief factor is elementary abelian, and supersolvable iff every chief factor has prime order; A_4 and S_4, with the chief factor V_4, are solvable and not supersolvable.
  - from: grp.solvable.supersolvable-maximal-subgroups-prime-index
    rel: uses
    to: grp.solvable.maximal-subgroup-prime-power-index
    reason: Proof A reads the index of a maximal subgroup as the order of a minimal normal subgroup of a quotient, which that theorem gives, and supersolvability makes that order prime.
  - from: grp.solvable.supersolvable-subgroups-of-every-order
    rel: uses
    to: grp.solvable.schur-zassenhaus-abelian-case
    reason: Proof A needs, at each step, a complement of a normal subgroup of prime order p in a subgroup of order dp with p not dividing d.
  - from: grp.solvable.supersolvable-subgroups-of-every-order
    rel: contrasts-with
    to: grp.solvable.false-solvable-has-subgroup-of-every-order
    reason: A supersolvable group has a subgroup of every order dividing its order; a solvable group need not (A_4 has none of order 6), and Hall's theorem gives only the orders coprime to their index.
  - from: grp.solvable.huppert-converse
    rel: contrasts-with
    to: grp.solvable.false-prime-power-indices-imply-solvable
    reason: Prime index of every maximal subgroup forces supersolvability, while prime power index does not even force solvability (the simple group of order 168).
  - from: grp.nilpotent.chief-factors-central
    rel: specialises
    to: grp.solvable.supersolvable-group
    reason: A central chief factor has prime order, so a finite nilpotent group, whose chief factors are all central, is supersolvable.
  - from: grp.solvable.supersolvable-derived-subgroup
    rel: illuminates
    to: grp.nilpotent.nilpotent-group
    reason: The series of the theorem, with each factor central in G' modulo the next term, is a central series of G', so the derived subgroup of a finite supersolvable group is nilpotent.
  - from: grp.solvable.false-subgroups-of-every-order-implies-supersolvable
    rel: illuminates
    to: grp.abelian.clt-groups
    reason: The groups with a subgroup of every order dividing their order lie strictly between the supersolvable and the solvable groups; S_4 and A_4 are the witnesses (Exercise 13).
checks:
  scripts: [checks/supersolvable_groups.py]
  attack: {date: 2026-12-05, objections: 9, open: 0, note: "two rounds: round 1 read the whole lesson, every unit, and raised 5 nits (no errors, gaps or unclear points), all accepted and fixed, part of one answered without change; round 2 examined the 4 units changed in round 1, every assumes reason, and re-derived in full the theorems on maximal subgroups, on subgroups of every order and on the derived subgroup, and raised 4 nits (no errors, gaps or unclear points), all accepted and fixed. The changes of round 2 (2 units and the assumes list) have not been re-examined."}
---

# Supersolvable groups

Throughout, $G$ is a group with identity $e$; the trivial subgroup is written $1$. Conjugation is written out as $gxg^{-1}$ and $gHg^{-1}$, and the commutator is $[a, b] = aba^{-1}b^{-1}$. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. $D_n$ is the dihedral group of order $2n$, and $V_4$ is the subgroup of $A_4$ formed by $e$ and the three products of two disjoint transpositions.

A **normal series** of $G$ is a finite chain $G = G_0 \ge G_1 \ge \dots \ge G_n = 1$ in which every $G_i$ is normal in $G$; its **factors** are the groups $G_i/G_{i+1}$. A **subnormal series** asks less: only that each $G_{i+1}$ be normal in $G_i$. A **chief series** of a finite group is a normal series $G = G_0 > G_1 > \dots > G_n = 1$ without repeated terms that cannot be refined by inserting a further normal subgroup of $G$; its factors are the **chief factors** of $G$ ([[grp.series.chief-series]]). Equivalently, each $G_i/G_{i+1}$ is a minimal normal subgroup of $G/G_{i+1}$, since by the correspondence theorem ([[grp.homs.correspondence]]) the normal subgroups of $G/G_{i+1}$ inside $G_i/G_{i+1}$ are the $L/G_{i+1}$ with $L$ normal in $G$ and $G_{i+1} \le L \le G_i$.

## Two cases first

<!-- unit: kind=pair id=grp.solvable.pair-normal-chains-in-d6-and-c7-c3 check=attacked,script -->
**Two chains of normal subgroups with prime steps.**

*Case 1: $D_6$, of order $12$.* Let $r$ be a rotation of order $6$ and $s$ a reflection, so that $D_6 = \lbrace r^k, r^k s : 0 \le k < 6 \rbrace$ and $srs^{-1} = r^{-1}$. Consider

$$1 \;<\; \langle r^2 \rangle \;<\; \langle r \rangle \;<\; D_6 .$$

Each term is normal in $D_6$, not only in the next term up. $\langle r \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). $\langle r^2 \rangle = \lbrace e, r^2, r^4 \rbrace$ is normalised by $r$, which commutes with it, and by $s$, since $s r^2 s^{-1} = r^{-2} = r^4$; so it is normalised by the generators $r$ and $s$, hence by all of $D_6$. Read from the bottom, the steps have sizes $|\langle r^2 \rangle| = 3$, $[\langle r \rangle : \langle r^2 \rangle] = 2$ and $[D_6 : \langle r \rangle] = 2$: all primes. There is a second such chain, $1 < \langle r^3 \rangle < \langle r \rangle < D_6$, with steps $2, 3, 2$: the subgroup $\langle r^3 \rangle$ is the centre of $D_6$, so it is normal too.

*Case 2: the non-abelian group of order $21$.* Let $G$ be the set of maps $x \mapsto ax + b$ of $\mathbb{F}_7$ to itself with $a \in \lbrace 1, 2, 4 \rbrace$ and $b \in \mathbb{F}_7$, under composition. Since $2^3 = 8 = 1$ in $\mathbb{F}_7$, the set $\lbrace 1, 2, 4 \rbrace$ is a subgroup of order $3$ of $\mathbb{F}_7^{\times}$, and composing $x \mapsto ax + b$ after $x \mapsto cx + d$ gives $x \mapsto acx + (ad + b)$; so $G$ is a group of order $21$, and $(x \mapsto ax + b) \mapsto a$ is a homomorphism onto $\lbrace 1, 2, 4 \rbrace$. Its kernel is the group $T$ of the seven translations $x \mapsto x + b$. Consider

$$1 \;<\; T \;<\; G .$$

$T$ is a kernel, so it is normal. The steps are $|T| = 7$ and $[G : T] = 3$. Here the order cannot be changed. The stabiliser of a point $x$ is the set of the three maps $t \mapsto a(t - x) + x$, a subgroup of order $3$. For $a \ne 1$ such a map fixes only $x$, since $a(t - x) + x = t$ means $(a - 1)(t - x) = 0$; so the seven points give seven different subgroups of order $3$. None of them is normal, since a normal subgroup of order $3$ would be the only Sylow $3$-subgroup ([[grp.sylow.normal-iff-unique]]). A normal subgroup of $G$ has order $1$, $3$, $7$ or $21$; order $3$ is excluded, and $T$, a normal Sylow $7$-subgroup, is the only subgroup of order $7$. So the normal subgroups of $G$ are $1$, $T$ and $G$.

**Prompt.** List the steps of each chain from the bottom up. What do the two chains have in common? In which group can the steps be taken in another order, and in which can they not? Look at the step at the bottom of each chain: which prime is it, and what subgroup does the bottom of the chain become when you collect all the steps for that prime?

<details>
<summary>What the two cases share</summary>

In both, every term of the chain is normal in the whole group, and every step is a prime. The primes that occur are the prime factors of the order, each as often as it divides the order: $3, 2, 2$ for $12 = 2^2 \cdot 3$, and $7, 3$ for $21$. These are the *supersolvable* groups of this lesson.

In both chains the largest prime is at the bottom. Collecting the steps for it gives a normal subgroup whose order is the full power of that prime dividing $|G|$: a normal Sylow subgroup, $\langle r^2 \rangle$ in $D_6$ and $T$ in the group of order $21$. The tower theorem ([[grp.solvable.supersolvable-sylow-tower]]) says that such a chain, with the primes not increasing from the bottom up, can always be found. In $D_6$ another order is possible as well ($2, 3, 2$), because $D_6$ happens to have a central subgroup of order $2$; in the group of order $21$ no normal subgroup of order $3$ exists, so $7$ must come first. The smallest prime need not be at the top as a normal Sylow subgroup: in $D_6$ the subgroup $\langle s, r^3 \rangle$ is a Sylow $2$-subgroup, and $r \langle s, r^3 \rangle r^{-1} = \langle r^2 s, r^3 \rangle$ is a different one.

Set beside these $A_4$, also of order $12$. Its normal subgroups are $1$, $V_4$ and $A_4$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]), so the only chains of normal subgroups are $1 < A_4$ and $1 < V_4 < A_4$, with steps $12$, or $4$ and $3$. No chain with prime steps exists, although $A_4$ is solvable.

</details>

## Statements

<!-- unit: kind=definition id=grp.solvable.supersolvable-group check=attacked -->
**Definition (supersolvable group).** A group $G$ is *supersolvable* if it has a normal series with cyclic factors: a chain

$$G = G_0 \ge G_1 \ge \dots \ge G_n = 1$$

in which every $G_i$ is normal in $G$, not merely in $G_{i-1}$, and every factor $G_i/G_{i+1}$ is cyclic. Repeated terms are allowed, since a group of order $1$ is cyclic.

For a **finite** group $G$ the following formulations are equivalent; the theorem [[grp.solvable.supersolvable-chief-factors]] proves it.

- **(a)** $G$ has a normal series with cyclic factors (the definition).
- **(b)** $G$ has a normal series all of whose factors have prime order.
- **(c)** $G$ has a chief series all of whose factors have prime order.
- **(d)** Every chief factor of every chief series of $G$ has prime order.

The word *normal* carries the definition. Every finite solvable group has a *subnormal* series with factors of prime order (formulation (c) of [[grp.solvable.solvable-group]]), and that does not make it supersolvable ([[grp.solvable.false-cyclic-subnormal-series-is-supersolvable]]).

*Examples.* A finite cyclic group, a finite abelian group and a group of prime power order are supersolvable ([[grp.solvable.p-groups-supersolvable]] for the last). Every dihedral group is ([[grp.solvable.eg-dihedral-groups-supersolvable]]). Among infinite groups, $\mathbb{Z}$ is supersolvable, with the series $\mathbb{Z} \ge 0$; so is the infinite dihedral group, which has the infinite cyclic subgroup of rotations as a normal subgroup of index $2$; so is every finitely generated abelian group, and an abelian group that is not finitely generated, such as $\mathbb{Q}$, is not (Exercise 2). *Non-examples.* $A_4$ ([[grp.solvable.eg-a4-not-supersolvable]]) and $S_4$ ([[grp.solvable.eg-s4-has-subgroups-of-every-order]]).

<!-- unit: kind=theorem id=grp.solvable.supersolvable-chief-factors check=attacked -->
**Theorem (supersolvability by chief factors).** For a finite group $G$ the formulations (a), (b), (c) and (d) of [[grp.solvable.supersolvable-group]] are equivalent. In particular, every minimal normal subgroup of a finite supersolvable group has prime order.

The "in particular" applies to every quotient as well: a chief factor $H/K$ of $G$ is a minimal normal subgroup of $G/K$, and $G/K$ is supersolvable when $G$ is ([[grp.solvable.supersolvable-closure]]). The converse of the "in particular" is false: a finite group all of whose minimal normal subgroups have prime order need not be supersolvable ([[grp.solvable.false-minimal-normal-prime-order-implies-supersolvable]]).

<!-- unit: kind=theorem id=grp.solvable.supersolvable-closure check=attacked -->
**Theorem (closure properties).** Let $G$ be a group, finite or not.

1. If $G$ is supersolvable, every subgroup of $G$ is supersolvable.
2. If $G$ is supersolvable and $f : G \to K$ is a homomorphism, then $f(G)$ is supersolvable. In particular every quotient $G/N$ is supersolvable.
3. A direct product $G_1 \times \dots \times G_m$ of finitely many supersolvable groups is supersolvable.
4. If $N$ is a **cyclic** normal subgroup of $G$ and $G/N$ is supersolvable, then $G$ is supersolvable.
5. Every supersolvable group is solvable.

Part 4 cannot be extended to an arbitrary supersolvable normal subgroup $N$: an extension of a supersolvable group by a supersolvable group need not be supersolvable ([[grp.solvable.false-supersolvable-closed-under-extensions]]). Part 3 needs finitely many factors (Exercise 2). Part 5 has no converse: $A_4$ is solvable and not supersolvable.

<!-- unit: kind=theorem id=grp.solvable.p-groups-supersolvable check=attacked -->
**Theorem ($p$-groups are supersolvable).** Let $p$ be a prime and $G$ a group of order $p^n$. Then $G$ is supersolvable: it has a normal series $G = G_0 > G_1 > \dots > G_n = 1$ in which every factor has order $p$.

This sharpens [[grp.solvable.p-groups-solvable]], whose series had each term normal only in the one before.

<!-- unit: kind=theorem id=grp.solvable.supersolvable-derived-subgroup check=attacked -->
**Theorem (the derived subgroup centralises the chief factors).** Let $G$ be a finite supersolvable group.

1. Let $H/K$ be a chief factor of $G$, of prime order $p$. For every $g \in G'$ and every $h \in H$, the commutator $[g, h]$ lies in $K$. More fully: the elements $g \in G$ with $[g, h] \in K$ for all $h \in H$ form a normal subgroup $C$ of $G$, the centraliser of the chief factor, and $G/C$ is cyclic of order dividing $p - 1$; and $G' \le C$.
2. Let $G = G_0 > G_1 > \dots > G_n = 1$ be a chief series and put $D_i = G' \cap G_i$. Then $G' = D_0 \ge D_1 \ge \dots \ge D_n = 1$, each $D_i$ is normal in $G$, and $[x, y] \in D_{i+1}$ for all $x \in G'$ and $y \in D_i$. So each factor $D_i/D_{i+1}$ lies in the centre of $G'/D_{i+1}$.

Part 2 describes $G'$ by a series of subgroups each of whose factors is central in what lies above it; the Connections section says what such groups are called.

<!-- unit: kind=theorem id=grp.solvable.supersolvable-sylow-tower check=attacked -->
**Theorem (the Sylow tower).** Let $G$ be a finite supersolvable group with $|G| = p_1^{a_1} p_2^{a_2} \cdots p_k^{a_k}$, where $p_1 > p_2 > \dots > p_k$ are primes and every $a_j \ge 1$.

1. $G$ has a chief series $G = G_0 > G_1 > \dots > G_n = 1$ whose factor orders, read from the bottom up, do not increase:

$$|G_{n-1}/G_n| \;\ge\; |G_{n-2}/G_{n-1}| \;\ge\; \dots \;\ge\; |G_0/G_1| .$$

So the lowest $a_1$ factors have order $p_1$, the next $a_2$ have order $p_2$, and so on, with $n = a_1 + \dots + a_k$.

2. Hence, for each $j$, $G$ has a normal subgroup of order $p_1^{a_1} \cdots p_j^{a_j}$. In particular the Sylow $p_1$-subgroup, for the **largest** prime, is normal, and so it is the only Sylow $p_1$-subgroup.
3. $G$ has a normal subgroup of index $p_k$, the **smallest** prime dividing $|G|$.

The Sylow subgroup for the smallest prime need not be normal ([[grp.solvable.false-sylow-for-smallest-prime-is-normal]]), and without supersolvability the Sylow subgroup for the largest prime need not be normal ([[grp.solvable.false-largest-prime-sylow-normal-in-solvable-group]]).

<!-- unit: kind=theorem id=grp.solvable.supersolvable-maximal-subgroups-prime-index check=attacked -->
**Theorem (maximal subgroups have prime index).** Let $G$ be a finite supersolvable group and $M$ a maximal subgroup of $G$. Then $[G:M]$ is a prime.

In a finite solvable group the index is only a prime power, and need not be a prime ([[grp.solvable.maximal-subgroup-prime-power-index]], [[grp.solvable.false-maximal-subgroup-has-prime-index]]). The converse of this theorem is true and is stated next.

<!-- unit: kind=theorem id=grp.solvable.huppert-converse check=attacked -->
**Theorem (Huppert). Stated, not proved.** A finite group all of whose maximal subgroups have prime index is supersolvable. With [[grp.solvable.supersolvable-maximal-subgroups-prime-index]]: a finite group is supersolvable if and only if every maximal subgroup has prime index.

*What is proved in this lesson.* Two steps, in full. Exercise 14 proves that a finite group all of whose maximal subgroups have prime index has a normal Sylow subgroup for the largest prime dividing its order, and is solvable. Exercise 15 proves that a counterexample of least order would have exactly one minimal normal subgroup $N$, elementary abelian of order $p^d$ with $d \ge 2$, contained in every maximal subgroup of $G$, and that $G/N$ would be supersolvable.

*What the proof needs.* The case left open by Exercise 15 is the case of a group $G$ whose minimal normal subgroup $N$ lies in the intersection $\Phi(G)$ of all maximal subgroups, the Frattini subgroup ([[grp.nilpotent.frattini-subgroup]]). It is closed by a further theorem, also due to Huppert: *if $G/\Phi(G)$ is supersolvable, then $G$ is supersolvable.* Granted that theorem, $G/\Phi(G)$ is a quotient of the supersolvable group $G/N$, so it is supersolvable, so $G$ is, and no counterexample exists. That theorem is not proved in this library, and no outline of its proof is given here. So Huppert's theorem is proved here only modulo the theorem on $G/\Phi(G)$.

*How far it reaches.* "Prime" cannot be weakened to "prime power": all maximal subgroups of the simple group of order $168$ have prime power index ([[grp.solvable.false-prime-power-indices-imply-solvable]]).

<!-- unit: kind=theorem id=grp.solvable.supersolvable-subgroups-of-every-order check=attacked -->
**Theorem (subgroups of every order).** Let $G$ be a finite supersolvable group. For every positive divisor $d$ of $|G|$, $G$ has a subgroup of order $d$.

For a finite solvable group this fails ([[grp.solvable.false-solvable-has-subgroup-of-every-order]]: $A_4$ has no subgroup of order $6$); Hall's theorem gives a subgroup of order $d$ only when $d$ is coprime to $|G|/d$. The converse fails too ([[grp.solvable.false-subgroups-of-every-order-implies-supersolvable]]: $S_4$).

## Proofs

<!-- unit: kind=proof id=grp.solvable.supersolvable-chief-factors.proof-restrict-and-project of=grp.solvable.supersolvable-chief-factors check=attacked -->
**Proof A of the theorem on chief factors: push a cyclic factor onto each chief factor.**

*Idea.* A chief factor $H/K$ is a minimal normal subgroup of $G/K$. Cutting a normal series with cyclic factors down to $H$ and adding $K$ shows that $H/K$ is a section of one cyclic factor, so it is cyclic; and a cyclic minimal normal subgroup has prime order, because its subgroup of prime order is normal.

*The easy implications.* (d) $\Rightarrow$ (c): a finite group has a chief series ([[grp.series.chief-series-exists]]), and by (d) its factors have prime order. (c) $\Rightarrow$ (b): a chief series is a normal series. (b) $\Rightarrow$ (a): a group of prime order is cyclic, since by Lagrange's theorem ([[grp.cosets.lagrange]]) any element other than $e$ generates it.

*(a) $\Rightarrow$ (d).* Let $G = G_0 \ge G_1 \ge \dots \ge G_n = 1$ be a normal series with cyclic factors. Let $H/K$ be a chief factor of $G$: $K < H$ are consecutive terms of a chief series, so both are normal in $G$ and no normal subgroup $L$ of $G$ satisfies $K < L < H$.

For each $i$ put $X_i = (G_i \cap H)K$. The intersection $G_i \cap H$ of two normal subgroups is normal in $G$, and the product of two normal subgroups is a normal subgroup ([[grp.cosets.product-is-subgroup]]: $AB = BA$ when $A$ is normal, and $g AB g^{-1} = (gAg^{-1})(gBg^{-1})$). So $X_i$ is normal in $G$ with $K \le X_i \le H$, and therefore $X_i = K$ or $X_i = H$. Since $G_0 = G$ and $G_n = 1$, we have $X_0 = HK = H$ and $X_n = K$, and $X_0 \ge X_1 \ge \dots \ge X_n$ because the $G_i$ decrease. So there is an index $i$ with $X_i = H$ and $X_{i+1} = K$.

For that $i$, let $\varphi : G_i \cap H \to H/K$ send $x$ to $xK$; it is the restriction of the quotient map, so a homomorphism. It is surjective: an element of $H = X_i$ has the form $xk$ with $x \in G_i \cap H$ and $k \in K$, and $xkK = xK = \varphi(x)$. Its kernel $G_i \cap H \cap K$ contains $G_{i+1} \cap H$, because $G_{i+1} \cap H \le X_{i+1} = K$ and $G_{i+1} \cap H \le G_i \cap H$. So $\varphi$ induces a surjective homomorphism from $(G_i \cap H)/(G_{i+1} \cap H)$ onto $H/K$ ([[grp.homs.quotient-universal-property]]). On the other side, $x \mapsto xG_{i+1}$ is a homomorphism from $G_i \cap H$ to $G_i/G_{i+1}$ with kernel $G_i \cap H \cap G_{i+1} = G_{i+1} \cap H$, so by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $(G_i \cap H)/(G_{i+1} \cap H)$ is isomorphic to a subgroup of the cyclic group $G_i/G_{i+1}$, hence cyclic ([[grp.foundations.subgroups-of-cyclic]]). A quotient of a cyclic group is cyclic (it is generated by the image of a generator). So $H/K$ is cyclic, finite and non-trivial.

Let $q$ be a prime dividing $|H/K|$. The cyclic group $H/K$ has exactly one subgroup of order $q$ ([[grp.foundations.subgroups-of-cyclic]]); by the correspondence theorem it is $L/K$ for a subgroup $L$ with $K < L \le H$. For $g \in G$, conjugation by $gK$ is an automorphism of $G/K$ that maps $H/K$ onto itself, because $H$ is normal in $G$; so it maps $L/K$ onto a subgroup of $H/K$ of order $q$, which must be $L/K$. So $L/K$ is normal in $G/K$, and $L$ is normal in $G$ by the correspondence theorem. Since no normal subgroup lies strictly between $K$ and $H$, $L = H$, and $|H/K| = q$ is prime.

*The minimal normal subgroups.* If $N$ is a minimal normal subgroup of a finite supersolvable group $G$, the normal series $G \ge N \ge 1$ refines to a chief series ([[grp.series.chief-series-exists]]), and nothing can be inserted between $1$ and $N$; so $N/1$ is a chief factor and has prime order by (d). $\blacksquare$

*Uses.* [[grp.series.chief-series-exists]], [[grp.cosets.lagrange]], [[grp.cosets.product-is-subgroup]], [[grp.homs.quotient-universal-property]], [[grp.homs.first-isomorphism]], [[grp.homs.correspondence]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* A cycle of implications; the main one, (a) $\Rightarrow$ (d), is direct.

<!-- unit: kind=proof id=grp.solvable.supersolvable-chief-factors.proof-refine-and-compare of=grp.solvable.supersolvable-chief-factors check=attacked -->
**Proof B of the theorem on chief factors: refine to prime steps, then compare chief series.**

*Idea.* A cyclic factor can be cut into prime steps by subgroups that are normal in $G$, because a cyclic group has only one subgroup of each order. A normal series with prime steps is a chief series, and all chief series have the same factors.

*(a) $\Rightarrow$ (b).* Let $G = G_0 \ge \dots \ge G_n = 1$ be a normal series with cyclic factors. Suppose some factor $G_i/G_{i+1}$ has order $m$ that is neither $1$ nor a prime, and let $q$ be a prime dividing $m$. The cyclic group $G_i/G_{i+1}$ has exactly one subgroup of order $m/q$ ([[grp.foundations.subgroups-of-cyclic]]); write it $Y/G_{i+1}$ with $G_{i+1} \le Y \le G_i$. For $g \in G$, conjugation by $g$ maps $G_i$ onto $G_i$ and $G_{i+1}$ onto $G_{i+1}$, both being normal in $G$, so it maps $Y$ onto a subgroup $Y'$ with $G_{i+1} \le Y' \le G_i$ and $|Y'/G_{i+1}| = |Y/G_{i+1}| = m/q$; by uniqueness $Y' = Y$. So $Y$ is normal in $G$. Inserting $Y$ replaces the factor $G_i/G_{i+1}$ by $G_i/Y$, of prime order $q$, and $Y/G_{i+1}$, a subgroup of a cyclic group and so cyclic, of order $m/q$. Both new factors have order greater than $1$, since $m/q > 1$ when $m$ is not a prime, so the number of factors of order greater than $1$ has grown by one. That number cannot exceed the number of prime factors of $|G|$, counted with multiplicity, because the orders of the factors multiply to $|G|$ (Lagrange's theorem, one step at a time). So after finitely many insertions every factor has order $1$ or a prime; deleting repeated terms gives (b).

*(b) $\Rightarrow$ (c).* Let $G = G_0 > \dots > G_n = 1$ be a normal series whose factors have prime order; it has no repeated terms. A normal subgroup $L$ of $G$ with $G_{i+1} < L < G_i$ would give $|L/G_{i+1}|$ a divisor of the prime $|G_i/G_{i+1}|$ other than $1$ and that prime, which Lagrange's theorem rules out. So the series cannot be refined, and it is a chief series.

*(c) $\Rightarrow$ (d).* Any two chief series of $G$ have the same factors up to isomorphism and order ([[grp.series.chief-jordan-holder]]). If one has all its factors of prime order, so has every other.

*(d) $\Rightarrow$ (a).* $G$ has a chief series ([[grp.series.chief-series-exists]]); its factors have prime order, so they are cyclic. The "in particular" follows as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.lagrange]], [[grp.series.chief-jordan-holder]], [[grp.series.chief-series-exists]].
*Packaging.* A cycle of implications; (a) $\Rightarrow$ (b) by repeated insertion, which stops because the number of non-trivial factors is bounded.

*Comparing the two proofs.* Proof B is shorter, but it leans on the Jordan–Hölder theorem for chief series, and the step (c) $\Rightarrow$ (d) is where all the work of that theorem is spent. Proof A needs no comparison of series: it shows directly that every chief factor is a section of one factor of any given normal series, which is a small case of the Schreier refinement theorem ([[grp.series.schreier-refinement]]) proved by hand, and it explains *why* the answer is a prime: a cyclic minimal normal subgroup has only one subgroup of each prime order, and that subgroup is normal. Proof B's step (b) $\Rightarrow$ (c) is what Proof A of the tower theorem reuses, to see that a reordered series is still a chief series. Both proofs use the same fact about cyclic groups, that a subgroup is determined by its order; in Proof A it makes a subgroup of a chief factor normal, in Proof B it makes a subgroup of a cyclic factor normal.

<!-- unit: kind=proof id=grp.solvable.supersolvable-closure.proof-restrict-and-project-a-series of=grp.solvable.supersolvable-closure check=attacked -->
**Proof of the closure theorem.**

*Idea.* Intersect the series with a subgroup, push it forward along a homomorphism, place two series one above the other, or lift one: in each case the new terms are still normal in the whole group, and the new factors are subgroups or quotients of cyclic groups.

Let $G = G_0 \ge \dots \ge G_n = 1$ be a normal series of $G$ with cyclic factors.

*Part 1.* Let $H \le G$ and $H_i = H \cap G_i$. For $h \in H$, $hH_ih^{-1} = hHh^{-1} \cap hG_ih^{-1} = H \cap G_i = H_i$, so $H_i$ is normal in $H$. The map $H_i \to G_i/G_{i+1}$, $x \mapsto xG_{i+1}$, is a homomorphism with kernel $H_i \cap G_{i+1} = H \cap G_{i+1} = H_{i+1}$, so $H_i/H_{i+1}$ is isomorphic to a subgroup of $G_i/G_{i+1}$ ([[grp.homs.first-isomorphism]]), and is cyclic ([[grp.foundations.subgroups-of-cyclic]]). Since $H_0 = H$ and $H_n = 1$, $H$ is supersolvable.

*Part 2.* Let $f : G \to K$ be a homomorphism. For $g \in G$, $f(g) f(G_i) f(g)^{-1} = f(gG_ig^{-1}) = f(G_i)$, so $f(G_i)$ is normal in $f(G)$. The map $G_i \to f(G_i)/f(G_{i+1})$, $x \mapsto f(x) f(G_{i+1})$, is a surjective homomorphism whose kernel contains $G_{i+1}$; so $f(G_i)/f(G_{i+1})$ is a quotient of $G_i/G_{i+1}$ ([[grp.homs.quotient-universal-property]]), and a quotient of a cyclic group is cyclic. Since $f(G_0) = f(G)$ and $f(G_n) = 1$, $f(G)$ is supersolvable. For a quotient $G/N$, take $f$ to be the quotient map.

*Part 3.* By induction on $m$ it is enough to take two factors, $G$ and $H$, with $H = H_0 \ge \dots \ge H_k = 1$ a normal series of $H$ with cyclic factors ([[grp.products.direct-product]]). In $G \times H$ consider

$$G \times H = G_0 \times H \ge G_1 \times H \ge \dots \ge G_n \times H = 1 \times H_0 \ge 1 \times H_1 \ge \dots \ge 1 \times H_k = 1 .$$

Conjugation in $G \times H$ acts in each coordinate separately, so every term is normal. The map $G_i \times H \to G_i/G_{i+1}$, $(x, y) \mapsto xG_{i+1}$, is a surjective homomorphism with kernel $G_{i+1} \times H$, so $(G_i \times H)/(G_{i+1} \times H) \cong G_i/G_{i+1}$; in the same way $(1 \times H_j)/(1 \times H_{j+1}) \cong H_j/H_{j+1}$. All factors are cyclic.

*Part 4.* Let $N$ be a cyclic normal subgroup with $G/N$ supersolvable. By the correspondence theorem ([[grp.homs.correspondence]]) a normal series of $G/N$ with cyclic factors has the form $G/N = X_0/N \ge X_1/N \ge \dots \ge X_m/N = N/N$ with every $X_i$ normal in $G$ and $N \le X_i$. By the third isomorphism theorem ([[grp.homs.third-isomorphism]]) $X_i/X_{i+1} \cong (X_i/N)/(X_{i+1}/N)$, which is cyclic. Append the step from $N$ to $1$: the series $G = X_0 \ge \dots \ge X_m = N \ge 1$ consists of normal subgroups of $G$, and its last factor $N$ is cyclic.

*Part 5.* A cyclic group is abelian, so a normal series with cyclic factors is a normal series with abelian factors, which is formulation (b$'$) of [[grp.solvable.solvable-equivalent-definitions]]. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.homs.quotient-universal-property]], [[grp.homs.third-isomorphism]], [[grp.homs.correspondence]], [[grp.foundations.subgroups-of-cyclic]], [[grp.products.direct-product]], [[grp.solvable.solvable-equivalent-definitions]].
*Packaging.* Direct, part by part; part 3 by induction on the number of factors.

For finite groups part 2 has a second proof, through chief factors. A chief series of $G/N$ lifts to a chain of normal subgroups of $G$ from $G$ down to $N$ that no normal subgroup of $G$ refines; continued below $N$ by the terms below $N$ of a chief series of $G$ through $N$ ([[grp.series.chief-series-exists]]), it is a chief series of $G$. So every chief factor of $G/N$ is isomorphic to a chief factor of $G$, and has prime order when $G$ is supersolvable. This uses finiteness and the theorem on chief factors; the proof above uses neither. Part 1 has no such second proof: the chief factors of a subgroup are not chief factors of the group.

<!-- unit: kind=proof id=grp.solvable.p-groups-supersolvable.proof-induct-through-the-centre of=grp.solvable.p-groups-supersolvable check=attacked -->
**Proof A that $p$-groups are supersolvable: a central subgroup of order $p$, then induction.**

*Idea.* A central subgroup is normal in the whole group, so it can sit at the bottom of a normal series; the centre of a non-trivial $p$-group is non-trivial, so a central subgroup of order $p$ exists, and the rest is the quotient.

Induction on $n$. If $n = 0$, $G = 1$ and the series $G = G_0 = 1$ has no factors. Let $n \ge 1$. The centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]); choose $z \in Z(G)$ with $z \ne e$. Its order is $p^m$ for some $m \ge 1$, by Lagrange's theorem, so $w = z^{p^{m-1}}$ has order $p$. The subgroup $Z = \langle w \rangle$ lies in the centre, so $gZg^{-1} = Z$ for every $g$, and $Z$ is normal of order $p$. The group $G/Z$ has order $p^{n-1}$, so by induction it has a normal series $G/Z = X_0/Z > X_1/Z > \dots > X_{n-1}/Z = Z/Z$ with every factor of order $p$, where the $X_i$ are normal in $G$ ([[grp.homs.correspondence]]) and $|X_i/X_{i+1}| = |X_i/Z| / |X_{i+1}/Z| = p$. Then $G = X_0 > \dots > X_{n-1} = Z > 1$ is a normal series of $G$ with every factor of order $p$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.cosets.lagrange]], [[grp.homs.correspondence]]; the lifting is part 4 of [[grp.solvable.supersolvable-closure]] made explicit.
*Packaging.* Induction on $n$.

<!-- unit: kind=proof id=grp.solvable.p-groups-supersolvable.proof-minimal-normal-subgroups-are-central of=grp.solvable.p-groups-supersolvable check=attacked -->
**Proof B that $p$-groups are supersolvable: every chief factor is central of order $p$.**

*Idea.* In a $p$-group a non-trivial normal subgroup meets the centre, and a central subgroup is normal; so a minimal normal subgroup is central of order $p$. Apply this to every chief factor and use the theorem on chief factors.

Let $H/K$ be a chief factor of $G$. Then $H/K$ is a minimal normal subgroup of $G/K$: a normal subgroup of $G/K$ strictly between $1$ and $H/K$ would be $L/K$ with $L$ normal in $G$ and $K < L < H$ ([[grp.homs.correspondence]]). The group $G/K$ has order a power of $p$, and $H/K$ is a non-trivial normal subgroup, so $H/K$ meets the centre of $G/K$ in a non-trivial subgroup ([[grp.pgroups.normal-meets-centre]]). Choose $c \ne e$ in that intersection and, as in Proof A, a power $w$ of $c$ of order $p$. Then $\langle w \rangle$ is central in $G/K$, hence normal in $G/K$, and $1 < \langle w \rangle \le H/K$; by minimality $\langle w \rangle = H/K$, which has order $p$. So every chief factor of $G$ has order $p$, and by (d) $\Rightarrow$ (b) of [[grp.solvable.supersolvable-chief-factors]] $G$ has a normal series with factors of order $p$; there are $n$ of them, since the orders multiply to $p^n$. $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]], [[grp.homs.correspondence]], [[grp.solvable.supersolvable-chief-factors]].
*Packaging.* Direct, factor by factor.

*Comparing the two proofs.* Both rest on one fact, that a $p$-group has a non-trivial centre (the fact that a normal subgroup meets the centre is proved from it). Proof A builds the series from the bottom up, one central subgroup at a time; it uses nothing from this lesson. Proof B shows more: every chief factor of a $p$-group is central, that is, every element of $G$ acts on it by conjugation as the identity. This is the property that singles out the nilpotent groups among the supersolvable ones ([[grp.nilpotent.chief-factors-central]]); for a supersolvable group in general, $G$ acts on a chief factor of order $p$ through a cyclic group of order dividing $p - 1$ ([[grp.solvable.supersolvable-derived-subgroup]]), and for $p$-groups that group must be trivial because $p$ does not divide $p - 1$.

<!-- unit: kind=proof id=grp.solvable.supersolvable-derived-subgroup.proof-automorphisms-of-a-group-of-prime-order of=grp.solvable.supersolvable-derived-subgroup check=attacked -->
**Proof of the theorem on the derived subgroup.**

*Idea.* $G$ acts by conjugation on each chief factor, a cyclic group of order $p$. The automorphisms of such a group commute with one another, so the image of $G$ is abelian, and the commutators of $G$ act as the identity.

*Part 1.* Let $H/K$ be a chief factor of $G$; it has prime order $p$ ([[grp.solvable.supersolvable-chief-factors]]). For $g \in G$ define $\alpha_g : H/K \to H/K$ by $\alpha_g(hK) = ghg^{-1}K$. This is well defined: $ghg^{-1} \in H$ because $H$ is normal in $G$, and if $hK = h'K$ then $h' = hk$ with $k \in K$, so $gh'g^{-1} = (ghg^{-1})(gkg^{-1})$ with $gkg^{-1} \in K$ because $K$ is normal. Each $\alpha_g$ is a homomorphism, $\alpha_{gg'} = \alpha_g \alpha_{g'}$, and $\alpha_e$ is the identity; so each $\alpha_g$ is an automorphism, with inverse $\alpha_{g^{-1}}$, and $\alpha : g \mapsto \alpha_g$ is a homomorphism from $G$ to $\operatorname{Aut}(H/K)$.

Its kernel is $C = \lbrace g \in G : [g, h] \in K \text{ for all } h \in H \rbrace$. Indeed $\alpha_g(hK) = hK$ means $h^{-1}ghg^{-1} \in K$, and conjugating by $h$, which preserves $K$, turns this into $ghg^{-1}h^{-1} = [g, h] \in K$; the steps reverse. So $C$ is a normal subgroup and $G/C$ is isomorphic to a subgroup of $\operatorname{Aut}(H/K)$ ([[grp.homs.first-isomorphism]]).

The group $H/K$ is cyclic of order $p$, so $\operatorname{Aut}(H/K)$ is isomorphic to the group of units of $\mathbb{Z}/p\mathbb{Z}$ ([[grp.homs.aut-of-cyclic]]). That group is abelian, because multiplication of residues is commutative, and it has $p - 1$ elements; it is even cyclic, being the multiplicative group of a finite field ([[grp.abelian.finite-subgroup-of-field-cyclic]]). So $G/C$ is cyclic of order dividing $p - 1$, by Lagrange's theorem and [[grp.foundations.subgroups-of-cyclic]]. In particular $G/C$ is abelian, so $G' \le C$ by [[grp.solvable.abelian-quotient-criterion]]. That is: $[g, h] \in K$ for every $g \in G'$ and $h \in H$.

*Part 2.* Each $D_i = G' \cap G_i$ is the intersection of two normal subgroups of $G$ ($G'$ is normal by [[grp.solvable.abelian-quotient-criterion]]), so it is normal in $G$. $D_0 = G' \cap G = G'$ and $D_n = G' \cap 1 = 1$, and the $D_i$ decrease with the $G_i$. Let $x \in G'$ and $y \in D_i$. Then $y \in G_i$, and $G_i/G_{i+1}$ is a chief factor, so part 1 with $H = G_i$ and $K = G_{i+1}$ gives $[x, y] \in G_{i+1}$. Also $[x, y] \in G'$, since $x$ and $y$ both lie in the subgroup $G'$. So $[x, y] \in D_{i+1}$. In $G'/D_{i+1}$ this says that $xD_{i+1}$ and $yD_{i+1}$ commute, because $[x, y] D_{i+1} = D_{i+1}$ ([[grp.solvable.commutator-trivial-iff-commute]]); so $D_i/D_{i+1}$ lies in the centre of $G'/D_{i+1}$. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-chief-factors]], [[grp.homs.aut-of-cyclic]], [[grp.homs.first-isomorphism]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.foundations.subgroups-of-cyclic]], [[grp.solvable.abelian-quotient-criterion]], [[grp.solvable.commutator-trivial-iff-commute]].
*Packaging.* Direct.

There is one idea here, and a second proof would repeat it in other words. In coordinates: write $H/K = \langle xK \rangle$; then $gxg^{-1}K = x^{k(g)}K$ for an integer $k(g)$ determined modulo $p$, $g \mapsto k(g)$ is a homomorphism to the units modulo $p$, and the image of a commutator $[g, g']$ of $G$ is $k(g)k(g')k(g)^{-1}k(g')^{-1} = 1$. That is the same argument with the automorphism group written as numbers.

<!-- unit: kind=proof id=grp.solvable.supersolvable-sylow-tower.proof-swap-neighbouring-factors of=grp.solvable.supersolvable-sylow-tower check=attacked -->
**Proof A of the tower theorem: exchange neighbouring factors that are in the wrong order.**

*Idea.* Two neighbouring factors of a chief series span a section of order $pq$. If $p < q$, a group of order $pq$ has only one subgroup of order $q$, so it can be moved to the bottom of the section; repeating this sorts the factors.

By [[grp.solvable.supersolvable-chief-factors]], every chief series of $G$ has all its factors of prime order; the orders, with multiplicity, multiply to $|G|$, so each $p_j$ occurs exactly $a_j$ times. Call a pair of factors of a chief series an *inversion* if the lower of the two has smaller order than the upper one. Among all chief series of $G$ choose one, $G = G_0 > G_1 > \dots > G_n = 1$, with the fewest inversions.

Suppose it has an inversion. Then it has one between neighbouring factors: if every factor, read from the bottom up, were at least as large as the next one up, then by transitivity every factor would be at least as large as every factor above it, and there would be no inversion. So for some $i$ the factor $G_i/G_{i+1}$ has prime order $p$, the factor $G_{i-1}/G_i$ just above it has prime order $q$, and $p < q$.

Work in $X = G_{i-1}/G_{i+1}$, a group of order $pq$ ([[grp.homs.correspondence]]). By Cauchy's theorem ([[grp.actions.cauchy]]) $X$ has a subgroup $Q/G_{i+1}$ of order $q$. Its index $p$ is the smallest prime dividing $|X|$, so it is normal in $X$ ([[grp.actions.smallest-prime-index]]); it is a Sylow $q$-subgroup of $X$, so, being normal, it is the only subgroup of $X$ of order $q$ ([[grp.sylow.normal-iff-unique]]). For $g \in G$, conjugation by $gG_{i+1}$ is an automorphism of $G/G_{i+1}$ that maps $X$ onto itself, because $G_{i-1}$ is normal in $G$; it therefore maps $Q/G_{i+1}$ onto a subgroup of $X$ of order $q$, which must be $Q/G_{i+1}$. So $Q/G_{i+1}$ is normal in $G/G_{i+1}$, and $Q$ is normal in $G$ ([[grp.homs.correspondence]]).

Replace $G_i$ by $Q$. The new chain $\dots > G_{i-1} > Q > G_{i+1} > \dots$ consists of normal subgroups of $G$; its new factors are $G_{i-1}/Q$, of order $p$, and $Q/G_{i+1}$, of order $q$, and all other factors are unchanged. A normal series whose factors have prime order cannot be refined (Proof B of [[grp.solvable.supersolvable-chief-factors]], step (b) $\Rightarrow$ (c)), so the new chain is a chief series. Count its inversions. The pair at positions $i-1$ and $i$ was an inversion and is not one now. A factor at any other position lies above both of these positions or below both, and the two orders at these positions are still $p$ and $q$, in the other order; so it forms the same number of inversions with them as before. Pairs not meeting these positions are unchanged. So the new chief series has one inversion fewer, against the choice of the old one. Hence the chosen series has no inversions, which is statement 1.

*Statement 2.* In that series the lowest $a_1 + \dots + a_j$ factors have orders $p_1, \dots, p_1, \dots, p_j, \dots, p_j$, so the term $G_{n - a_1 - \dots - a_j}$ is a normal subgroup of order $p_1^{a_1} \cdots p_j^{a_j}$. For $j = 1$ it is a Sylow $p_1$-subgroup, normal, and so the only one ([[grp.sylow.normal-iff-unique]]).

*Statement 3.* The top factor $G_0/G_1$ has order $p_k$, so $G_1$ is a normal subgroup of index $p_k$. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-chief-factors]], [[grp.actions.cauchy]], [[grp.actions.smallest-prime-index]], [[grp.sylow.normal-iff-unique]], [[grp.homs.correspondence]].
*Packaging.* Extremal choice: a chief series with the fewest inversions, and a contradiction if it has any.

<!-- unit: kind=proof id=grp.solvable.supersolvable-sylow-tower.proof-induct-from-the-largest-prime of=grp.solvable.supersolvable-sylow-tower check=attacked -->
**Proof B of the tower theorem: the largest prime first, by induction through a minimal normal subgroup.**

*Idea.* Take a minimal normal subgroup $N$, of prime order $r$, and get a normal Sylow $p_1$-subgroup of $G/N$ by induction. If $r < p_1$, a Sylow $p_1$-subgroup acts on $N$ through a group of order $r - 1$, which is too small for a $p_1$-group to act on by any automorphism other than the identity; so it centralises $N$ and is normal. Then the whole tower follows by induction on the quotient.

*Step 1: the Sylow $p_1$-subgroup is normal.* Write $p = p_1$ and $a = a_1$. We prove, by induction on $|G|$, that every non-trivial finite supersolvable group has a normal Sylow subgroup for the largest prime dividing its order. Let $N$ be a minimal normal subgroup of $G$; it has prime order $r$ ([[grp.solvable.supersolvable-chief-factors]]), and $r \le p$.

If $p$ does not divide $|G/N|$, then $p$ divides $|N| = r$, so $r = p$ and $a = 1$, and $N$ is a normal Sylow $p$-subgroup.

Otherwise $p$ divides $|G/N|$ and is the largest prime dividing it. $G/N$ is supersolvable ([[grp.solvable.supersolvable-closure]]) and smaller than $G$, so by induction it has a normal Sylow $p$-subgroup, of the form $P_1/N$ with $P_1$ normal in $G$ ([[grp.homs.correspondence]]). If $r = p$, then $|P_1| = p \cdot p^{a-1} = p^a$, and $P_1$ is a normal Sylow $p$-subgroup of $G$. If $r \ne p$, then $r < p$ and $|P_1| = r p^a$. Let $S$ be a Sylow $p$-subgroup of $P_1$ ([[grp.sylow.existence]]), of order $p^a$. Then $S \cap N = 1$ by Lagrange's theorem, so $|NS| = r p^a$ ([[grp.cosets.product-formula]]) and $P_1 = NS$. The group $S$ acts on $N$ by conjugation, since $N$ is normal: this is a homomorphism from $S$ to $\operatorname{Aut}(N)$, which has order $r - 1$ ([[grp.homs.aut-of-cyclic]]). The order of its image divides $|S| = p^a$ and $r - 1$. Now $0 < r - 1 < p$, so $p$ does not divide $r - 1$, and the image is trivial: every element of $S$ commutes with every element of $N$. Then every element $ns$ of $P_1 = NS$ normalises $S$, since $(ns) S (ns)^{-1} = n S n^{-1} = S$. So $S$ is a normal Sylow $p$-subgroup of $P_1$, hence the only subgroup of $P_1$ of order $p^a$ ([[grp.sylow.normal-iff-unique]]). Every automorphism of $P_1$ maps $S$ to a subgroup of order $p^a$, so to $S$; that is, $S$ is characteristic in $P_1$, and since $P_1$ is normal in $G$, $S$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]). It is a Sylow $p$-subgroup of $G$.

*Step 2: the tower.* By induction on $|G|$ we prove statement 1. If $G = 1$ there is nothing to prove. Otherwise let $P$ be the normal Sylow $p_1$-subgroup from Step 1. The group $G/P$ is supersolvable, of order $p_2^{a_2} \cdots p_k^{a_k}$, so by induction it has a chief series with factor orders not increasing from the bottom up, made of primes among $p_2, \dots, p_k$. Its terms are $Y/P$ with $Y$ normal in $G$, and the chain of the $Y$ runs from $G$ down to $P$ with the same factor orders. Below $P$, take a chief series of $G$ through $P$ ([[grp.series.chief-series-exists]]); its terms below $P$ form a chain of normal subgroups of $G$ from $P$ to $1$ whose factors have prime order dividing $|P| = p_1^{a_1}$, so order $p_1$. Joined, the two chains form a normal series of $G$ with factors of prime order, hence a chief series; from the bottom up its factor orders are $a_1$ copies of $p_1$ followed by the non-increasing orders above $P$, all at most $p_2 < p_1$. That is statement 1, and statements 2 and 3 follow from it as in Proof A. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-chief-factors]], [[grp.solvable.supersolvable-closure]], [[grp.homs.correspondence]], [[grp.sylow.existence]], [[grp.cosets.product-formula]], [[grp.homs.aut-of-cyclic]], [[grp.sylow.normal-iff-unique]], [[grp.homs.characteristic-subgroup]], [[grp.series.chief-series-exists]].
*Packaging.* Two inductions on $|G|$: one for the normal Sylow subgroup, one for the tower.

*Comparing the two proofs.* Proof A is local: it never looks beyond a section of order $pq$, and the fact it needs, that a group of order $pq$ with $p < q$ has a normal subgroup of order $q$, is a fact about the smallest prime. Proof B is global: it finds the Sylow subgroup for the largest prime directly, and the fact it needs is that a $p$-group can act on a group of prime order $r < p$ only as the identity, because $p$ does not divide $r - 1$. That is the same arithmetic seen from the other side. Proof A gives more along the way: any chief series can be sorted by exchanges of neighbours, so for instance a normal subgroup of $G$ that is a term of some chief series can be kept while the factors above and below it are sorted separately. Proof B shows where supersolvability is spent: on $N$ having prime order. For $A_4$ the same step fails because $N = V_4$ has $\operatorname{Aut}(V_4)$ of order $6$, divisible by $3$ ([[grp.solvable.false-largest-prime-sylow-normal-in-solvable-group]]).

<!-- unit: kind=proof id=grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-index-of-a-chief-factor of=grp.solvable.supersolvable-maximal-subgroups-prime-index check=attacked -->
**Proof A that maximal subgroups have prime index: the index is the order of a chief factor.**

*Idea.* In a solvable group the index of a maximal subgroup is the order of a minimal normal subgroup of a quotient, and in a supersolvable group those orders are primes.

$G$ is solvable ([[grp.solvable.supersolvable-closure]], part 5). Let $K$ be the core of $M$, the intersection of its conjugates, a normal subgroup of $G$ inside $M$. Since $K \le M < G$, the group $G/K$ is not trivial, so it has a minimal normal subgroup. By [[grp.solvable.maximal-subgroup-prime-power-index]] every minimal normal subgroup of $G/K$ has order $[G:M]$. The group $G/K$ is supersolvable ([[grp.solvable.supersolvable-closure]], part 2), so its minimal normal subgroups have prime order ([[grp.solvable.supersolvable-chief-factors]]). So $[G:M]$ is a prime. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-closure]], [[grp.solvable.maximal-subgroup-prime-power-index]], [[grp.solvable.supersolvable-chief-factors]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.solvable.supersolvable-maximal-subgroups-prime-index.proof-supplement-by-a-term-of-the-series of=grp.solvable.supersolvable-maximal-subgroups-prime-index check=attacked -->
**Proof B that maximal subgroups have prime index: find the first term of the series that $M$ swallows.**

*Idea.* Walk down a normal series with prime factors until the first term that lies in $M$. The term just above it is normal and not in $M$, so together with $M$ it generates $G$, and the index of $M$ is the order of the one factor that $M$ could not absorb.

Let $G = G_0 > G_1 > \dots > G_n = 1$ be a normal series whose factors have prime order ([[grp.solvable.supersolvable-chief-factors]]). $G_0 = G$ does not lie in $M$, and $G_n = 1$ does; let $i \ge 1$ be the least index with $G_i \le M$. Then $G_{i-1} \not\le M$.

$G_{i-1}$ is normal in $G$, so $MG_{i-1}$ is a subgroup of $G$ ([[grp.cosets.product-is-subgroup]]), and it contains $M$ properly because $G_{i-1} \not\le M$. As $M$ is maximal, $MG_{i-1} = G$. By the product formula ([[grp.cosets.product-formula]]),

$$[G : M] = \frac{|MG_{i-1}|}{|M|} = \frac{|G_{i-1}|}{|M \cap G_{i-1}|} .$$

Now $G_i \le M \cap G_{i-1}$, because $G_i \le M$ and $G_i \le G_{i-1}$; and $M \cap G_{i-1} \ne G_{i-1}$, because $G_{i-1} \not\le M$. The index $[G_{i-1} : G_i]$ is a prime $p$, so by Lagrange's theorem the only subgroups between $G_i$ and $G_{i-1}$ are these two, and $M \cap G_{i-1} = G_i$. Hence $[G:M] = |G_{i-1}|/|G_i| = p$. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-chief-factors]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct, after choosing an extremal index.

*Comparing the two proofs.* Proof A is short because lesson 6 has done the work: it uses the core of $M$, the complement theorem behind [[grp.solvable.maximal-subgroup-prime-power-index]] and solvability. Proof B uses nothing but a normal series with prime factors and the product formula. It also shows where the index comes from: $[G:M]$ is the order of the factor $G_{i-1}/G_i$, and $M$ meets $G_{i-1}$ exactly in $G_i$. Proof B is the one that generalises, to infinite supersolvable groups, with a normal series whose factors are cyclic and possibly infinite. The walk gives $G = MG_{i-1}$ as before, and $J = M \cap G_{i-1}$ contains $G_i$. Every subgroup $X$ with $G_i \le X \le G_{i-1}$ is normal in $G$, since $X/G_i$ is the only subgroup of its index in the cyclic group $G_{i-1}/G_i$ and conjugation by elements of $G$ permutes those subgroups preserving the index. If $J < X \le G_{i-1}$, then $MX$ is a subgroup properly containing $M$ (else $X \le M \cap G_{i-1} = J$), so $MX = G$ and $G_{i-1} = MX \cap G_{i-1} = X(M \cap G_{i-1}) = X$ ([[grp.cosets.dedekind-law]]). So $J/G_i$ is a maximal subgroup of a cyclic group, of prime index, and $[G:M] = [G_{i-1} : J]$ because $G = MG_{i-1}$. So maximal subgroups of every supersolvable group have prime index.

<!-- unit: kind=proof id=grp.solvable.supersolvable-subgroups-of-every-order.proof-normal-subgroup-of-prime-order-and-schur-zassenhaus of=grp.solvable.supersolvable-subgroups-of-every-order check=attacked -->
**Proof A of the theorem on subgroups of every order: peel off a normal subgroup of prime order.**

*Idea.* Take a normal subgroup $N$ of prime order $p$ and find a subgroup in $G/N$. If $p$ divides $d$, lift a subgroup of order $d/p$. If not, lift a subgroup of order $d$, getting a subgroup of order $dp$ that contains $N$ with coprime index, and take a complement of $N$ in it.

Induction on $|G|$. If $|G| = 1$, the only divisor is $1$. Let $|G| > 1$ and $d$ a positive divisor of $|G|$. Let $N$ be a minimal normal subgroup of $G$; it has prime order $p$ ([[grp.solvable.supersolvable-chief-factors]]). The quotient $G/N$ is supersolvable ([[grp.solvable.supersolvable-closure]]) and smaller than $G$.

*If $p$ divides $d$.* Then $d/p$ divides $|G|/p = |G/N|$, so by induction $G/N$ has a subgroup of order $d/p$, which is $H/N$ for a subgroup $H$ of $G$ containing $N$ ([[grp.homs.correspondence]]); $|H| = (d/p) \cdot p = d$.

*If $p$ does not divide $d$.* Then $d$ divides $|G|$ and is coprime to $p$, so $d$ divides $|G|/p = |G/N|$. By induction $G/N$ has a subgroup of order $d$, which is $K/N$ with $N \le K \le G$ and $|K| = dp$. $N$ is normal in $K$, abelian (it has prime order), and $\gcd(|N|, [K:N]) = \gcd(p, d) = 1$. By the abelian case of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-abelian-case]]) $N$ has a complement $H$ in $K$: $NH = K$ and $N \cap H = 1$. By the product formula $|H| = |K|/|N| = d$. $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-chief-factors]], [[grp.solvable.supersolvable-closure]], [[grp.homs.correspondence]], [[grp.solvable.schur-zassenhaus-abelian-case]], [[grp.cosets.product-formula]].
*Packaging.* Induction on $|G|$, in two cases.

<!-- unit: kind=proof id=grp.solvable.supersolvable-subgroups-of-every-order.proof-sylow-tower-and-a-complement of=grp.solvable.supersolvable-subgroups-of-every-order check=attacked -->
**Proof B of the theorem on subgroups of every order: a normal piece of the top Sylow subgroup times a complement.**

*Idea.* Split $d$ into its part for the largest prime $p$ and the rest. The Sylow $p$-subgroup $P$ is normal; find a subgroup of the right order above it by induction, split off $P$ by the Schur–Zassenhaus theorem, and multiply the complement by a subgroup of $P$ of the right order that is normal in the subgroup found.

Induction on $|G|$; the case $|G| = 1$ is empty. Let $p$ be the largest prime dividing $|G|$, $|G| = p^a m$ with $p \nmid m$, and $d = p^b e$ with $b \le a$ and $p \nmid e$; then $e$ divides $m$. By the tower theorem ([[grp.solvable.supersolvable-sylow-tower]]) $G$ has a normal Sylow $p$-subgroup $P$, of order $p^a$. The group $G/P$ is supersolvable of order $m < |G|$, so by induction it has a subgroup of order $e$, which is $K/P$ with $P \le K$ and $|K| = p^a e$ ([[grp.homs.correspondence]]).

$P$ is normal in $K$ with $\gcd(|P|, [K:P]) = \gcd(p^a, e) = 1$, so by the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) $P$ has a complement $L$ in $K$, of order $|K|/|P| = e$.

$K$ is supersolvable ([[grp.solvable.supersolvable-closure]], part 1), and $P$ is normal in $K$, so $K$ has a chief series through $P$ ([[grp.series.chief-series-exists]]). Its factors have prime order ([[grp.solvable.supersolvable-chief-factors]]), and those below $P$ have order dividing $|P| = p^a$, so order $p$; so the terms below $P$ have orders $p^a, p^{a-1}, \dots, p, 1$, and they are normal in $K$. Let $Q$ be the one of order $p^b$. Since $Q$ is normal in $K$, $QL$ is a subgroup ([[grp.cosets.product-is-subgroup]]); $Q \cap L = 1$, because its order divides both $p^b$ and $e$; so $|QL| = p^b e = d$ ([[grp.cosets.product-formula]]). $\blacksquare$

*Uses.* [[grp.solvable.supersolvable-sylow-tower]], [[grp.homs.correspondence]], [[grp.solvable.schur-zassenhaus]], [[grp.solvable.supersolvable-closure]], [[grp.series.chief-series-exists]], [[grp.solvable.supersolvable-chief-factors]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]].
*Packaging.* Induction on $|G|$.

*Comparing the two proofs.* Proof A peels off one prime at a time and needs only the abelian case of the Schur–Zassenhaus theorem, for a normal subgroup of prime order. Proof B peels off a whole Sylow subgroup and needs the general theorem, whose proof for a non-abelian normal subgroup is longer; in exchange, it shows the shape of the subgroup found: a normal piece of the top Sylow subgroup times a subgroup of the right order for the other primes, which is the tower theorem at work. Each proof spends supersolvability at one point: Proof A needs a normal subgroup of prime order, and Proof B needs a normal Sylow subgroup for the largest prime with subgroups of every order inside it that are normal in $K$. $A_4$ offers neither: its only minimal normal subgroup has order $4$, and its Sylow $3$-subgroups are not normal; and it has no subgroup of order $6$. Neither proof runs backwards, and the converse is false ([[grp.solvable.false-subgroups-of-every-order-implies-supersolvable]]).

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-dihedral-groups-supersolvable check=attacked,script -->
**Example: every dihedral group is supersolvable.** Let $D_n = \langle r, s \rangle$ with $r$ of order $n$, $s$ of order $2$ and $srs^{-1} = r^{-1}$, of order $2n$. The rotation subgroup $R = \langle r \rangle$ has index $2$, so it is normal, and $D_n \ge R \ge 1$ is a normal series with factors $C_2$ and $C_n$, both cyclic. So $D_n$ is supersolvable.

Every subgroup of $R$ is even normal in $D_n$: a subgroup of the cyclic group $R$ is $\langle r^m \rangle$ for some $m$, it is normalised by $r$, which commutes with it, and by $s$, since $s r^m s^{-1} = r^{-m}$. So any chain of subgroups of $R$ with prime steps, followed by the step from $R$ to $D_n$, is a chief series; its factor orders are the prime factors of $n$, with multiplicity, and then $2$ at the top.

*The tower.* Let $q$ be the largest prime dividing $2n$. If $n$ is a power of $2$, $D_n$ is a $2$-group and its Sylow $2$-subgroup is $D_n$ itself. Otherwise $q$ is odd and divides $n$; the Sylow $q$-subgroup is the unique subgroup of $R$ of order the full power of $q$ dividing $n$, a subgroup of $R$ and so normal, as the theorem says.

*The smallest prime.* In $D_3 = S_3$ the Sylow $2$-subgroups are $\langle s \rangle$, $\langle rs \rangle$ and $\langle r^2 s \rangle$, three of them, so none is normal. Only the Sylow subgroup for the largest prime is forced to be normal ([[grp.solvable.false-sylow-for-smallest-prime-is-normal]]).

<!-- unit: kind=example id=grp.solvable.eg-a4-not-supersolvable check=attacked,script -->
**Example: $A_4$ is solvable and not supersolvable, and no group of smaller order fails to be supersolvable.**

$A_4$ is solvable: $A_4 > V_4 > 1$ is a normal series with factors $C_3$ and $V_4$, both abelian. It is not supersolvable, and this can be seen in four ways.

1. *From the definition.* The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]). So a normal series of $A_4$ without repeated terms is $A_4 > 1$ or $A_4 > V_4 > 1$, and each has a factor that is not cyclic: $A_4$ itself, or $V_4$, in which every element other than $e$ has order $2$.
2. *By chief factors.* $V_4$ is the only minimal normal subgroup, and it has order $4$, not a prime ([[grp.solvable.supersolvable-chief-factors]]).
3. *By orders of subgroups.* $A_4$ has order $12$ and no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), against [[grp.solvable.supersolvable-subgroups-of-every-order]].
4. *By maximal subgroups.* A subgroup $P$ of order $3$ is maximal: a subgroup strictly between $P$ and $A_4$ would have order $6$, and there is none. Its index is $4$, not a prime, against [[grp.solvable.supersolvable-maximal-subgroups-prime-index]]. The maximal subgroups of $A_4$ are $V_4$, of index $3$, and the four subgroups of order $3$.

The tower fails too: $3$ is the largest prime dividing $12$, and the Sylow $3$-subgroups are the four subgroups of order $3$, so none is normal.

*No group of order less than $12$ fails.* The orders $1, 2, 3, 4, 5, 7, 8, 9, 11$ are prime powers, and groups of prime power order are supersolvable ([[grp.solvable.p-groups-supersolvable]]). The orders $6$ and $10$ are $2p$ with $p$ an odd prime; a group of order $2p$ has a subgroup $P$ of order $p$ (Cauchy's theorem, [[grp.actions.cauchy]]) of index $2$, so normal ([[grp.cosets.index-two-normal]]), and $G > P > 1$ is a normal series with factors of orders $2$ and $p$. So $A_4$, of order $12$, is a smallest group that is not supersolvable. Exercise 7 shows that a group of order $12$ is supersolvable exactly when its Sylow $3$-subgroup is normal.

<!-- unit: kind=example id=grp.solvable.eg-s4-has-subgroups-of-every-order check=attacked,script -->
**Example: $S_4$ has a subgroup of every order dividing $24$ and is not supersolvable.**

*Subgroups of every order.* The divisors of $24$ are $1, 2, 3, 4, 6, 8, 12, 24$. Subgroups of these orders are $1$; $\langle (1\,2) \rangle$; $\langle (1\,2\,3) \rangle$; $V_4$; the stabiliser of the point $4$, a copy of $S_3$; $\langle (1\,2\,3\,4), (1\,3) \rangle$, the symmetries of a square with corners $1, 2, 3, 4$ in that order, a copy of $D_4$; $A_4$; and $S_4$. In all $S_4$ has $30$ subgroups, and its maximal subgroups are $A_4$, the three subgroups of order $8$ and the four point stabilisers ([[grp.solvable.eg-maximal-subgroups-of-s4]]).

*Not supersolvable.* Three reasons, each enough. The normal subgroups of $S_4$ are $1$, $V_4$, $A_4$, $S_4$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]), so its only chief series is $S_4 > A_4 > V_4 > 1$, with the chief factor $V_4$ of order $4$. $S_4$ contains $A_4$, which is not supersolvable, and subgroups of supersolvable groups are supersolvable ([[grp.solvable.supersolvable-closure]]). The point stabilisers are maximal of index $4$.

So the theorem on subgroups of every order has no converse ([[grp.solvable.false-subgroups-of-every-order-implies-supersolvable]]), while $A_4$, a subgroup of $S_4$, shows that having subgroups of every order does not pass to subgroups.

<!-- unit: kind=false-statement id=grp.solvable.false-supersolvable-closed-under-extensions check=attacked,script -->
**False: "if $N$ is a normal subgroup of $G$ and both $N$ and $G/N$ are supersolvable, then $G$ is supersolvable."**

*Why it is tempting.* The same statement with "solvable" is true ([[grp.solvable.closure-properties]]), and it is true here when $N$ is cyclic (part 4 of [[grp.solvable.supersolvable-closure]]).

*Witness.* $G = A_4$ and $N = V_4$. $V_4$ is abelian of order $4$, so supersolvable (for instance $V_4 > \langle (1\,2)(3\,4) \rangle > 1$, every subgroup of an abelian group being normal). $A_4/V_4$ has order $3$, so it is cyclic. $A_4$ is not supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]). This is a witness of least order, since every group of order less than $12$ is supersolvable (same example).

*Where the argument fails.* The natural proof lifts a normal series of $G/N$ to $G$ and continues it by a normal series of $N$. The lifted terms are normal in $G$; the terms from $N$ are normal in $N$ but need not be normal in $G$. Here $\langle (1\,2)(3\,4) \rangle$ is normal in $V_4$ and not in $A_4$: conjugating by $(1\,2\,3)$ gives $\langle (2\,3)(1\,4) \rangle$. Exercise 8 is this argument with the flaw hidden. What the argument does prove is that $G$ is supersolvable when $N$ has a series of subgroups **normal in $G$** with cyclic factors.

<!-- unit: kind=false-statement id=grp.solvable.false-cyclic-subnormal-series-is-supersolvable check=attacked,script -->
**False: "a group with a subnormal series with cyclic factors is supersolvable."**

*Why it is tempting.* It is the definition with one word changed: each term normal in the one before, instead of normal in $G$. For abelian groups the two words mean the same.

*Witness.* $A_4 > V_4 > \langle (1\,2)(3\,4) \rangle > 1$. Each term is normal in the one before ($V_4$ in $A_4$; the subgroup of order $2$ in the abelian group $V_4$), and the factors have orders $3, 2, 2$, so they are cyclic. But $A_4$ is not supersolvable. In fact every finite solvable group has such a series, a composition series with factors of prime order (formulation (c) of [[grp.solvable.solvable-group]]), so the statement would make "solvable" and "supersolvable" the same for finite groups. Order $12$ is least, as for the previous false statement.

*Where the argument fails.* Every theorem of this lesson uses normality in $G$. Proof A of [[grp.solvable.supersolvable-chief-factors]] intersects the terms with a normal subgroup $H$ and multiplies by $K$, and needs the results to be normal in $G$ so that minimality of $H/K$ can be applied. With $\langle (1\,2)(3\,4) \rangle$, which is not normal in $A_4$, nothing can be compared with the chief factor $V_4$.

<!-- unit: kind=false-statement id=grp.solvable.false-subgroups-of-every-order-implies-supersolvable check=attacked,script -->
**False: "a finite group with a subgroup of every order dividing its order is supersolvable."**

*Why it is tempting.* It is the converse of [[grp.solvable.supersolvable-subgroups-of-every-order]], and among groups of order less than $24$ it is true (Exercise 20: the only groups of order less than $24$ that are not supersolvable have no subgroup of order $6$).

*Witness.* $S_4$ ([[grp.solvable.eg-s4-has-subgroups-of-every-order]]). A second witness of the same order is $C_2 \times A_4$, with subgroups $C_2 \times \langle (1\,2\,3) \rangle$ of order $6$, $C_2 \times V_4$ of order $8$ and $1 \times A_4$ of order $12$; it is not supersolvable since it contains a copy of $A_4$. By Exercise 20, $24$ is the least order of a witness.

*Where the argument fails.* Both proofs of the theorem build a subgroup of order $d$ from normal subgroups of prime power order inside a chain of normal subgroups; nothing goes the other way. $S_4$ finds its subgroups of orders $6$ and $8$ as a point stabiliser and a Sylow subgroup, without any normal subgroup of order $2$ or $3$; its subgroups of order $2$ and $3$ exist but none is normal.

<!-- unit: kind=false-statement id=grp.solvable.false-sylow-for-smallest-prime-is-normal check=attacked,script -->
**False: "in a finite supersolvable group the Sylow subgroup for the smallest prime dividing the order is normal."**

*Why it is tempting.* The tower theorem gives a normal subgroup of index the smallest prime, and a normal Sylow subgroup for the largest; it is easy to put the two halves together the wrong way round. In finite abelian groups and $p$-groups every Sylow subgroup is normal.

*Witness.* $S_3$, of order $6$. It is supersolvable ($S_3 > A_3 > 1$ has factors of orders $2$ and $3$, and $A_3$ is normal because it has index $2$, [[grp.cosets.index-two-normal]]). Its Sylow $2$-subgroups $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$ are three, so none is normal ([[grp.sylow.normal-iff-unique]]). This is a witness of least order: a group of order less than $6$ has order $1$, a prime or $4$, so it is abelian ([[grp.pgroups.order-p-squared]] for order $4$), and every subgroup of an abelian group is normal.

*Where the argument fails.* The tower is built from the bottom with the **largest** prime. In Proof B of [[grp.solvable.supersolvable-sylow-tower]] the decisive step is that a $p$-group acts as the identity on a normal subgroup of prime order $r$ because $p$ does not divide $r - 1$, which needs $r < p$. For $p = 2$ and $r = 3$ it fails: $2$ divides $3 - 1$, and a transposition acts on $A_3$ by inversion.

<!-- unit: kind=false-statement id=grp.solvable.false-minimal-normal-prime-order-implies-supersolvable check=attacked,script -->
**False: "a finite group all of whose minimal normal subgroups have prime order is supersolvable."**

*Why it is tempting.* It is the converse of the "in particular" of [[grp.solvable.supersolvable-chief-factors]], and Proof A of that theorem treats each chief factor as a minimal normal subgroup.

*Witness.* $SL_2(\mathbb{F}_3)$, the $2 \times 2$ matrices of determinant $1$ over $\mathbb{F}_3$, of order $24$. Its normal subgroups are $1$, the centre $Z = \lbrace I, -I \rbrace$, a subgroup $Q$ of order $8$, and the whole group; $Q$ is non-abelian and $-I$ is its only element of order $2$, which among the groups of order $8$ marks it as a copy of $Q_8$. So $Z$, of order $2$, is the only minimal normal subgroup. But the only chief series is $SL_2(\mathbb{F}_3) > Q > Z > 1$, and its factor $Q/Z$ has order $4$; so the group is not supersolvable. By Exercise 20 no group of order less than $24$ is a witness.

*Where the argument fails.* The condition has to hold in every quotient, not only in $G$: a chief factor $H/K$ is a minimal normal subgroup of $G/K$, not of $G$. Here $SL_2(\mathbb{F}_3)/Z$ has the minimal normal subgroup $Q/Z$ of order $4$.

<!-- unit: kind=false-statement id=grp.solvable.false-supersolvable-has-normal-subgroup-of-every-order check=attacked,script -->
**False: "a finite supersolvable group has a normal subgroup of every order dividing its order."**

*Why it is tempting.* Groups of prime power order do ([[grp.pgroups.subgroups-of-every-order]]), supersolvable groups have subgroups of every order, and their chief series give normal subgroups with prime steps.

*Witness.* $S_3$: its normal subgroups are $1$, $A_3$ and $S_3$, of orders $1, 3, 6$, and it has no normal subgroup of order $2$. Order $6$ is least, since every group of order less than $6$ is abelian, as shown under [[grp.solvable.false-sylow-for-smallest-prime-is-normal]].

*Where the argument fails.* The terms of a chief series have orders that are products of the factor orders from the bottom up, and the tower theorem forces the largest prime to the bottom. A divisor of $|G|$ that is not such a partial product, like $2$ in $S_3$, where the only chief series is $S_3 > A_3 > 1$, need not be the order of a normal subgroup. The subgroups of every order are found by complements, which are not normal.

<!-- unit: kind=false-statement id=grp.solvable.false-converse-of-derived-subgroup-theorem check=attacked,script -->
**False: "a finite group whose derived subgroup centralises every chief factor is supersolvable."**

*Why it is tempting.* It is the converse of part 1 of [[grp.solvable.supersolvable-derived-subgroup]]. That theorem said the action of $G$ on each chief factor factors through an abelian group; it seems the abelian action should force the factors to be small.

*Witness.* $A_4$. Its derived subgroup is $V_4$: the quotient $A_4/V_4$ has order $3$, so it is abelian and $A_4' \le V_4$ ([[grp.solvable.abelian-quotient-criterion]]); $A_4' \ne 1$ because $A_4$ is not abelian; and $A_4'$ is normal, while the only normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$. Its only chief series is $A_4 > V_4 > 1$. For the chief factor $A_4/V_4$: every commutator $[g, h]$ with $g \in V_4$ lies in $V_4$, since $V_4$ is normal. For the chief factor $V_4/1$: $[g, h] = e$ for $g, h \in V_4$, since $V_4$ is abelian. So $V_4$ centralises both chief factors, and $A_4$ is not supersolvable. Order $12$ is least, since every group of smaller order is supersolvable.

*Where the argument fails.* The proof went from "prime order" to "abelian action", and the step does not reverse: an abelian group can act on a chief factor of order $p^2$ with no invariant subgroup of order $p$. Here $A_4/V_4 \cong C_3$ acts on $V_4$ by permuting its three elements of order $2$ cyclically, so it fixes none of the three subgroups of order $2$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]). In the language of [[grp.solvable.minimal-normal-irreducible-action]], an element of order $3$ in $GL_2(\mathbb{F}_2)$ has no eigenvector.

<!-- unit: kind=false-statement id=grp.solvable.false-largest-prime-sylow-normal-in-solvable-group check=attacked,script -->
**False: "in a finite solvable group the Sylow subgroup for the largest prime dividing the order is normal."**

*Why it is tempting.* It holds for supersolvable groups ([[grp.solvable.supersolvable-sylow-tower]]), and for the groups of order $pq$ met earlier.

*Witness.* $A_4$: the largest prime dividing $12$ is $3$, and $A_4$ has four Sylow $3$-subgroups. $S_4$ is another, with four Sylow $3$-subgroups. Order $12$ is least, since groups of smaller order are supersolvable and the theorem applies to them.

*Where the argument fails.* Proof B of the tower theorem uses a minimal normal subgroup $N$ of prime order $r$, whose automorphism group has order $r - 1 < p$. In $A_4$ the minimal normal subgroup is $V_4$, and $\operatorname{Aut}(V_4)$ has order $6$, which the prime $3$ divides; a Sylow $3$-subgroup acts on $V_4$ by an automorphism of order $3$ and does not centralise it.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each group, write down a normal series whose factors all have prime order, or show that none exists: (a) $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$; (b) $S_3 \times C_3$; (c) $C_2 \times A_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $Q_8 > \langle i \rangle > \lbrace \pm 1 \rbrace > 1$. (b) $S_3 \times C_3 > A_3 \times C_3 > A_3 \times 1 > 1$. (c) None.

(a) $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$ has index $2$, so it is normal. $\lbrace \pm 1 \rbrace$ is the centre of $Q_8$, since $-1$ commutes with everything and $i, j, k$ do not commute with one another; a subgroup of the centre is normal. The factors have orders $2, 2, 2$.

(b) $A_3 \times C_3$ has index $2$ in $S_3 \times C_3$, so it is normal. $A_3 \times 1$ is normal because conjugation acts in each coordinate and $A_3$ is normal in $S_3$. The factors, from the top, have orders $2$, $3$, $3$.

(c) $C_2 \times A_4$ contains $1 \times A_4$, a copy of $A_4$, which is not supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]). A normal series with factors of prime order would make $C_2 \times A_4$ supersolvable, and then every subgroup would be supersolvable ([[grp.solvable.supersolvable-closure]], part 1).

**Techniques.** None from the registry. Parts (a) and (b) exhibit a series and check normality term by term; part (c) applies the closure theorem.

**Where else.** The series in (a) is the one Proof A of [[grp.solvable.p-groups-supersolvable]] produces from a central subgroup of order $2$. Ruling a group out because it contains a bad subgroup is also how [[grp.solvable.eg-s4-has-subgroups-of-every-order]] handles $S_4$.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.02 form=prove marking=judged level=2 check=attacked -->
**Exercise 2.** (a) Show that every supersolvable group is finitely generated. (b) Show that an abelian group is supersolvable if and only if it is finitely generated. (c) Let $W$ be the group of all sequences $(x_1, x_2, \dots)$ with entries in $\mathbb{Z}/2\mathbb{Z}$, only finitely many of them non-zero, under entrywise addition. Show that $W$ and the additive group $\mathbb{Q}$ are abelian and not supersolvable. What does $W$ say about part 3 of the closure theorem?

<details>
<summary>Solution</summary>

(a) Let $G = G_0 \ge \dots \ge G_n = 1$ be a normal series with cyclic factors, and choose $g_i \in G_i$ with $G_i/G_{i+1} = \langle g_i G_{i+1} \rangle$. We show by induction on $n - i$ that $G_i = \langle g_i, g_{i+1}, \dots, g_{n-1} \rangle$. For $i = n$ both sides are trivial. Suppose $G_{i+1} = \langle g_{i+1}, \dots, g_{n-1} \rangle$, and let $x \in G_i$. Then $xG_{i+1} = g_i^k G_{i+1}$ for some integer $k$, so $g_i^{-k}x \in G_{i+1}$, and $x = g_i^k (g_i^{-k}x)$ lies in the subgroup generated by $g_i$ and $G_{i+1}$. So $G_i \le \langle g_i, \dots, g_{n-1} \rangle$, and the reverse inclusion holds because all the $g_j$ with $j \ge i$ lie in $G_i$. For $i = 0$: $G$ is generated by $n$ elements.

(b) If an abelian group $A$ is supersolvable, it is finitely generated by (a). Conversely let $A = \langle a_1, \dots, a_k \rangle$ be abelian, and put $A_i = \langle a_{i+1}, \dots, a_k \rangle$, so $A = A_0 \ge A_1 \ge \dots \ge A_k = 0$. Every subgroup of an abelian group is normal. Each $x \in A_i$ is $m a_{i+1} + y$ with $m \in \mathbb{Z}$ and $y \in A_{i+1}$ (written additively), so $A_i/A_{i+1}$ is generated by $a_{i+1} + A_{i+1}$ and is cyclic.

(c) Both groups are abelian. $\mathbb{Q}$ is not finitely generated: finitely many fractions $p_1/q_1, \dots, p_k/q_k$ generate only integer multiples of $1/(q_1 \cdots q_k)$, and $1/(2q_1 \cdots q_k)$ is not one of them. $W$ is not finitely generated: finitely many sequences have their non-zero entries among the first $N$ places for some $N$, so the subgroup they generate has all its non-zero entries among the first $N$ places too, and the sequence with a single $1$ in place $N + 1$ is not in it. By (b), neither group is supersolvable.

$W$ is the direct sum of infinitely many copies of $C_2$, each supersolvable. So part 3 of [[grp.solvable.supersolvable-closure]] fails for infinitely many factors, and the full direct product of the copies, which contains $W$, is not supersolvable either, by part 1. Solvable groups behave differently here: a direct product of infinitely many abelian groups is abelian, so solvable.

**Techniques.** [[tech.induct-along-a-series]].

**Where else.** The same induction up a series shows in [[grp.solvable.false-solvable-has-series-with-cyclic-factors]] that $\mathbb{Q}$ has no subnormal series with cyclic factors at all. For solvable groups the failure for infinite products comes from unbounded derived length instead ([[grp.solvable.false-infinite-product-of-solvable-is-solvable]]).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $p$ and $q$ be primes. True or false?

(a) Every group of order $pq$ is supersolvable.
(b) Every group of order $p^2 q$, with $p \ne q$, that has a normal **cyclic** Sylow subgroup is supersolvable.
(c) Every group of order $p^2 q$, with $p \ne q$, that has a normal Sylow subgroup is supersolvable.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) If $p = q$, the group has order $p^2$ and is supersolvable ([[grp.solvable.p-groups-supersolvable]]). Let $p < q$ and let $n_q$ be the number of Sylow $q$-subgroups. Then $n_q \equiv 1 \pmod q$ and $n_q$ divides $p$ ([[grp.sylow.counting]]); the divisors of $p$ are $1$ and $p$, and since $2 \le p < q$ the number $p$ is not $1$ modulo $q$; so $n_q = 1$. The Sylow $q$-subgroup $Q$ is normal and cyclic of order $q$, and $G/Q$ has order $p$, so it is cyclic. $G > Q > 1$ is a normal series with cyclic factors.

(b) Let $S$ be the normal cyclic Sylow subgroup. Then $G/S$ has order $q$ or $p^2$. A group of order $q$ is cyclic, and a group of order $p^2$ is supersolvable; so $G/S$ is supersolvable, $S$ is cyclic and normal, and $G$ is supersolvable by part 4 of [[grp.solvable.supersolvable-closure]].

(c) $A_4$, with $p = 2$ and $q = 3$: its Sylow $2$-subgroup $V_4$ is normal, and $A_4$ is not supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]). The normal Sylow subgroup $V_4$ is not cyclic, which is exactly what (b) required. An aside, not used in the answer: every group of order $p^2 q$ has a normal Sylow subgroup ([[grp.sylow.order-p2q]]), so (c) says the same as "every group of order $p^2q$ is supersolvable".

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** The count $n_q = 1$ in (a) is the first step of [[grp.sylow.order-pq]], and of Proof A of the tower theorem in the form "a subgroup of index the smallest prime is normal". The role of "cyclic" in (b) is the role it plays in part 4 of the closure theorem against [[grp.solvable.false-supersolvable-closed-under-extensions]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $D_6 = \langle r, s \rangle$ with $r$ of order $6$, $s$ of order $2$ and $srs^{-1} = r^{-1}$. Find every chief series of $D_6$. In how many of them do the orders of the factors, read from the bottom up, not increase?

<details>
<summary>Solution</summary>

**Answer.** Four chief series:

- $D_6 > \langle r \rangle > \langle r^2 \rangle > 1$, factor orders from the bottom up $3, 2, 2$;
- $D_6 > \langle r \rangle > \langle r^3 \rangle > 1$, from the bottom up $2, 3, 2$;
- $D_6 > \langle r^2, s \rangle > \langle r^2 \rangle > 1$, from the bottom up $3, 2, 2$;
- $D_6 > \langle r^2, rs \rangle > \langle r^2 \rangle > 1$, from the bottom up $3, 2, 2$.

Three of them have factor orders that do not increase from the bottom up.

*The normal subgroups.* The conjugacy classes of $D_6$ are $\lbrace e \rbrace$, $\lbrace r^3 \rbrace$, $\lbrace r, r^5 \rbrace$, $\lbrace r^2, r^4 \rbrace$, $\lbrace s, r^2 s, r^4 s \rbrace$ and $\lbrace rs, r^3 s, r^5 s \rbrace$: conjugating $r^k$ by $s$ gives $r^{-k}$, and conjugating $r^k s$ by $r$ gives $r^{k+2} s$. A normal subgroup is a union of classes that contains $e$ and has order dividing $12$. Order $2$: only $\lbrace e, r^3 \rbrace$. Order $3$: only $\lbrace e, r^2, r^4 \rbrace$, since the elements of order $3$ are $r^2$ and $r^4$. The class sizes other than that of $e$ are $1, 2, 2, 3, 3$. Order $4$: the unions are $\lbrace e, r^3, r, r^5 \rbrace$, not closed since $r \cdot r = r^2$; $\lbrace e, r^3, r^2, r^4 \rbrace$, which contains $r^2$ of order $3$, not dividing $4$; and $\lbrace e \rbrace$ with a class of three reflections, not closed since the product of two different reflections is a rotation other than $e$ (for instance $s \cdot r^2 s = r^{-2}$). Order $6$: the sizes must add up to $5$, so the union is $\lbrace e \rbrace$ with the classes of sizes $1, 2, 2$, which is $\langle r \rangle$; or with a class of size $2$ and a class of size $3$. With $\lbrace r, r^5 \rbrace$ the set is not closed ($r \cdot r = r^2$); with $\lbrace r^2, r^4 \rbrace$ it is $\lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace = \langle r^2, s \rangle$ or $\lbrace e, r^2, r^4, rs, r^3 s, r^5 s \rbrace = \langle r^2, rs \rangle$, both subgroups. So the normal subgroups are $1$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ and $D_6$.

*The chains.* Below $D_6$ the next term of a chief series is a normal subgroup of order $6$ (nothing normal has order strictly between $6$ and $12$). Inside $\langle r \rangle$ the normal subgroups of $D_6$ are $1$, $\langle r^3 \rangle$ and $\langle r^2 \rangle$; inside $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ they are $1$ and $\langle r^2 \rangle$. That gives two chains through $\langle r \rangle$ and one through each of the other two, four in all.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The same sorting of class sizes lists the normal subgroups of $A_4$ and $S_4$ in [[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]. The series with orders $2, 3, 2$ is the one Proof A of [[grp.solvable.supersolvable-sylow-tower]] would sort by exchanging its two lowest factors.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** (a) Let $G$ be a finite group. Show that $G$ is supersolvable if and only if $G/Z(G)$ is supersolvable. (b) Show that (a) fails for infinite groups.

<details>
<summary>Solution</summary>

(a) If $G$ is supersolvable, so is its quotient $G/Z(G)$ ([[grp.solvable.supersolvable-closure]], part 2). Conversely, suppose $G/Z(G)$ is supersolvable, and write $Z = Z(G)$. By the correspondence and third isomorphism theorems a normal series of $G/Z$ with cyclic factors lifts to a chain $G = X_0 \ge \dots \ge X_m = Z$ of normal subgroups of $G$ with $X_i/X_{i+1} \cong (X_i/Z)/(X_{i+1}/Z)$ cyclic. Now $Z$ is a finite abelian group, so it is finitely generated, and by Exercise 2(b) it has a chain $Z = Z_0 \ge Z_1 \ge \dots \ge Z_t = 1$ of subgroups with cyclic factors. Every $Z_j$ is a subgroup of the centre, so $gzg^{-1} = z$ for all $g \in G$ and $z \in Z_j$, and $gZ_jg^{-1} = Z_j$: each $Z_j$ is normal in $G$, not only in $Z$. So $G = X_0 \ge \dots \ge X_m = Z = Z_0 \ge \dots \ge Z_t = 1$ is a normal series of $G$ with cyclic factors.

(b) The additive group $\mathbb{Q}$ is abelian, so $\mathbb{Q}/Z(\mathbb{Q})$ is trivial, hence supersolvable; but $\mathbb{Q}$ is not supersolvable (Exercise 2). In (a) finiteness was used only to give the centre a chain with cyclic factors. For any group, $G$ is supersolvable if and only if $G/Z(G)$ is supersolvable and $Z(G)$ is finitely generated: the argument of (a), with Exercise 2(b), gives one direction. For the other, $G/Z(G)$ is supersolvable by part 2 of [[grp.solvable.supersolvable-closure]], and $Z(G)$ is supersolvable by part 1, so finitely generated by Exercise 2(a).

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** Part 4 of [[grp.solvable.supersolvable-closure]] lifts in the same way through a cyclic normal subgroup, and Proof A of [[grp.solvable.p-groups-supersolvable]] through a central subgroup of order $p$. What made the centre harmless is that every subgroup of it is normal in $G$; that is exactly what $V_4$ in $A_4$ lacks ([[grp.solvable.false-supersolvable-closed-under-extensions]]).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a finite group of least possible order that is not supersolvable although every proper subgroup of it is.

<details>
<summary>Solution</summary>

**Answer.** $A_4$, of order $12$.

$A_4$ is not supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]). Its proper subgroups have orders $1, 2, 3$ and $4$: there are one of order $1$, three of order $2$, four of order $3$ and one of order $4$ ($V_4$), and none of order $6$. Each has prime power order, so each is supersolvable ([[grp.solvable.p-groups-supersolvable]]). No smaller group is an answer, because every group of order less than $12$ is supersolvable (the same example).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** $A_4$ is the first witness against several statements of this lesson ([[grp.solvable.false-supersolvable-closed-under-extensions]], [[grp.solvable.false-converse-of-derived-subgroup-theorem]]) and of lesson 8 ([[grp.solvable.false-solvable-has-subgroup-of-every-order]]). A group that fails a property while all its proper subgroups have it is the natural object of [[tech.take-a-minimal-counterexample]]; Exercise 15 studies one.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $G$ be a group of order $12$. Show that the following are equivalent: (i) $G$ is supersolvable; (ii) a Sylow $3$-subgroup of $G$ is normal; (iii) $G$ has a subgroup of order $6$.

<details>
<summary>Solution</summary>

*(i) $\Rightarrow$ (ii).* $3$ is the largest prime dividing $12$, so by the tower theorem ([[grp.solvable.supersolvable-sylow-tower]]) the Sylow $3$-subgroup is normal.

*(ii) $\Rightarrow$ (iii).* Let $P$ be the normal Sylow $3$-subgroup and $t$ an element of order $2$ ([[grp.actions.cauchy]]). Since $P$ is normal, $P\langle t \rangle$ is a subgroup, and $P \cap \langle t \rangle = 1$ by Lagrange's theorem, so $|P \langle t \rangle| = 3 \cdot 2 = 6$ ([[grp.cosets.product-formula]]).

*(iii) $\Rightarrow$ (i).* Let $H$ have order $6$. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). The number of Sylow $3$-subgroups of $H$ is congruent to $1$ modulo $3$ and divides $2$ ([[grp.sylow.counting]]), so it is $1$: $H$ has exactly one subgroup $P$ of order $3$. Every automorphism of $H$ maps $P$ to a subgroup of order $3$, so to $P$; so $P$ is characteristic in $H$, and normal in $G$ because $H$ is ([[grp.homs.characteristic-subgroup]]). Now $G/P$ has order $4$, so it is abelian ([[grp.pgroups.order-p-squared]]), and it has a subgroup of order $2$ (Cauchy), which is $X/P$ with $X$ normal in $G$, every subgroup of an abelian group being normal and the correspondence theorem preserving normality. So $G > X > P > 1$ is a normal series with factors of orders $2, 2, 3$, and $G$ is supersolvable.

So exactly the groups of order $12$ with a non-normal Sylow $3$-subgroup fail; $A_4$ is one ([[grp.solvable.eg-a4-not-supersolvable]]). In fact it is the only one up to isomorphism (a fact of the classification of groups of order $12$, not used here).

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.pass-through-a-characteristic-subgroup]], [[tech.multiply-by-a-normal-subgroup]].

**Where else.** The step "unique in a normal subgroup, hence normal" is the step of both proofs of [[grp.solvable.supersolvable-sylow-tower]]. The criterion (iii) is the case of [[grp.permutations.a4-no-subgroup-of-order-6]] turned into a test; Exercise 20 uses it for every group of order less than $24$.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** The following argument claims to show that if $N$ is a normal subgroup of $G$ and both $N$ and $G/N$ are supersolvable, then $G$ is supersolvable. Exactly one step is wrong. Which, and why?

> (1) $G/N$ has a normal series $G/N = X_0/N \ge X_1/N \ge \dots \ge X_m/N = N/N$ with cyclic factors, every $X_i/N$ normal in $G/N$.
> (2) By the correspondence theorem each $X_i$ is normal in $G$ and contains $N$, and $X_i/X_{i+1} \cong (X_i/N)/(X_{i+1}/N)$ is cyclic by the third isomorphism theorem.
> (3) $N$ has a series $N = Y_0 \ge Y_1 \ge \dots \ge Y_k = 1$ with every $Y_j$ normal in $N$ and every $Y_j/Y_{j+1}$ cyclic.
> (4) The chain $G = X_0 \ge \dots \ge X_m = N = Y_0 \ge \dots \ge Y_k = 1$ has cyclic factors, by (2) and (3).
> (5) Every term of that chain is normal in $G$: the $X_i$ by (2), and each $Y_j$ because it is normal in $N$ and $N$ is normal in $G$.
> (6) So $G$ has a normal series with cyclic factors, and is supersolvable.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Normality is not transitive: a normal subgroup of a normal subgroup need not be normal in the whole group. Step (3) gives the $Y_j$ normal in $N$, because that is all the supersolvability of $N$ provides. In $A_4$ with $N = V_4$, the series of $N$ may be $V_4 > \langle (1\,2)(3\,4) \rangle > 1$, and $\langle (1\,2)(3\,4) \rangle$ is not normal in $A_4$; indeed no series of $V_4$ with cyclic factors has its terms normal in $A_4$, because $A_4$ is not supersolvable ([[grp.solvable.false-supersolvable-closed-under-extensions]]). Every other step is correct: (1) and (3) are the definitions, (2) is correct, and (4) only collects the factors.

**Techniques.** None from the registry. Each step is tested against its stated warrant.

**Where else.** The same broken step would prove that a subnormal series with cyclic factors makes a group supersolvable ([[grp.solvable.false-cyclic-subnormal-series-is-supersolvable]]). For solvable groups the argument is correct, because solvability asks only for a subnormal series ([[grp.solvable.closure-properties]]). The argument does become correct when $N$ is cyclic, since every subgroup of a cyclic normal subgroup is normal in $G$ (part 4 of [[grp.solvable.supersolvable-closure]] and Exercise 5).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $M$ be a maximal subgroup of a finite supersolvable group $G$. The lines below, put in the right order, prove that $[G:M]$ is a prime. Two lines do not belong. Give the order and name the two lines.

- **A.** In the quotient just obtained, the denominator satisfies $G_i \le M \cap G_{i-1} < G_{i-1}$, and $[G_{i-1} : G_i]$ is a prime $p$, so by Lagrange's theorem $M \cap G_{i-1} = G_i$.
- **B.** Since $M$ is maximal, it is normal in $G$, so $G/M$ has no subgroups other than itself and the trivial one.
- **C.** Let $G = G_0 > G_1 > \dots > G_n = 1$ be a normal series of $G$ all of whose factors have prime order.
- **D.** Because $G_{i-1}$, the term found in the previous line, is normal in $G$ and not contained in $M$, the product $MG_{i-1}$ is a subgroup properly containing $M$; so $MG_{i-1} = G$.
- **E.** Hence $[G:M] = [G_{i-1} : G_i] = p$.
- **F.** By the product formula and the equation $G = MG_{i-1}$, $[G:M] = |G_{i-1}| / |M \cap G_{i-1}|$.
- **G.** Since $G_0 = G \not\le M$ and $G_n = 1 \le M$, there is a least $i \ge 1$ with $G_i \le M$, and then $G_{i-1} \not\le M$.
- **H.** $M$ contains $G_1$, because $G_1$ has prime index.

<details>
<summary>Solution</summary>

**Answer.** C, G, D, F, A, E. Lines B and H do not belong.

C sets up the series. G chooses the index $i$ and needs the series. D uses "the term found in the previous line", $G_{i-1}$, so it follows G. F uses the equation $G = MG_{i-1}$ that D reaches. A refers to "the quotient just obtained", the formula of F. E combines F and A. Line B is false: a maximal subgroup need not be normal (in $S_3$ the subgroup $\langle (1\,2) \rangle$ is maximal and not normal), and the proof does not need it. Line H is false: in $S_3$ with the normal series $S_3 > A_3 > 1$, the maximal subgroup $\langle (1\,2) \rangle$ does not contain $A_3$.

**Techniques.** [[tech.supplement-a-maximal-subgroup]].

**Where else.** The same move, $M$ maximal and $N$ normal not inside $M$ give $G = MN$, opens the complement theorem [[grp.solvable.maximal-subgroup-complements-minimal-normal]] in lesson 6. In Exercise 15 it is combined with that theorem to show a minimal normal subgroup lies in every maximal subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.10 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 10.** Supply the missing step in this proof that a subgroup $H$ of a supersolvable group $G$ is supersolvable.

> Let $G = G_0 \ge \dots \ge G_n = 1$ be a normal series of $G$ with cyclic factors, and put $H_i = H \cap G_i$. For $h \in H$, $hH_ih^{-1} = hHh^{-1} \cap hG_ih^{-1} = H \cap G_i = H_i$, so $H_i$ is normal in $H$. $\underline{\qquad\qquad}$ A subgroup of a cyclic group is cyclic, so every $H_i/H_{i+1}$ is cyclic, and $H = H_0 \ge \dots \ge H_n = 1$ is a normal series of $H$ with cyclic factors.

<details>
<summary>Solution</summary>

**Answer.** *The map $H_i \to G_i/G_{i+1}$, $x \mapsto xG_{i+1}$, is a homomorphism with kernel $H_i \cap G_{i+1} = H \cap G_{i+1} = H_{i+1}$; so by the first isomorphism theorem $H_i/H_{i+1}$ is isomorphic to a subgroup of $G_i/G_{i+1}$.*

The map is the restriction to $H_i$ of the quotient map $G_i \to G_i/G_{i+1}$, so it is a homomorphism. An element $x \in H_i$ is in its kernel exactly when $x \in G_{i+1}$, so the kernel is $H \cap G_i \cap G_{i+1} = H \cap G_{i+1}$, using $G_{i+1} \le G_i$. The image is a subgroup of $G_i/G_{i+1}$, isomorphic to $H_i/H_{i+1}$ by [[grp.homs.first-isomorphism]].

**Techniques.** [[tech.restrict-and-project-a-series]].

**Where else.** The same restriction proves part 1 of [[grp.solvable.closure-properties]] for solvable groups, where only $H_{i+1} \trianglelefteq H_i$ is needed. Proof A of [[grp.solvable.supersolvable-chief-factors]] restricts to a normal subgroup $H$ and then projects modulo $K$, both halves of the move at once.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.11 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 11.** True or false: the derived subgroup of a finite supersolvable group is abelian.

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* Let $G$ be the set of $3 \times 3$ matrices over $\mathbb{F}_3$ of the form

$$\begin{pmatrix} 1 & a & c \\ 0 & \varepsilon & b \\ 0 & 0 & 1 \end{pmatrix}, \qquad a, b, c \in \mathbb{F}_3, \ \varepsilon = \pm 1 .$$

A product of two upper triangular matrices is upper triangular, with diagonal entries the products of the diagonal entries, so the product of two such matrices is again one; the inverse of an invertible upper triangular matrix is upper triangular with the inverse diagonal entries. So $G$ is a group, of order $27 \cdot 2 = 54$, and $\varepsilon$ is a homomorphism from $G$ onto $\lbrace \pm 1 \rbrace$. Its kernel $U$, the matrices with $\varepsilon = 1$, has order $27$. Let $X$, $Y$, $Z$ be the matrices of $U$ with $(a, b, c)$ equal to $(1, 0, 0)$, $(0, 1, 0)$, $(0, 0, 1)$, and $D = \operatorname{diag}(1, -1, 1)$.

*$G' = U$, which is not abelian.* $G/U$ has order $2$, so it is abelian and $G' \le U$ ([[grp.solvable.abelian-quotient-criterion]]). Conjugating by $D$ multiplies the entries $a$ and $b$ by $-1$ and fixes $c$, so $DXD^{-1} = X^{-1}$, and $[X, D] = X (DXD^{-1})^{-1} = X \cdot X = X^2$. As $X^3 = I$, $X = (X^2)^2 \in G'$; in the same way $Y \in G'$. Multiplying out, $XY$ has $(a, b, c) = (1, 1, 1)$ and $YX$ has $(a, b, c) = (1, 1, 0)$, so $X$ and $Y$ do not commute, and $[X, Y] = Z$. The subgroup $\langle X, Y \rangle$ therefore contains $X$, $Y$ and $Z$, and every matrix of $U$ lies in it: $X^a Y^b$ has entries $(a, b, ab)$, and multiplying it by $Z^{c - ab}$, which adds $c - ab$ to the corner entry, gives the matrix with entries $(a, b, c)$. So $\langle X, Y \rangle = U$ and $U \le G'$. Hence $G' = U$, which is not abelian.

*$G$ is supersolvable.* Consider $G > U > \langle X, Z \rangle > \langle Z \rangle > 1$. $\langle Z \rangle$ is the set of matrices with $a = b = 0$ and $\varepsilon = 1$; conjugation by $X$ and $Y$ fixes $Z$ (by a direct multiplication), and so does conjugation by $D$, which leaves the entry $c$ unchanged because the first and third diagonal entries of $D$ are equal; so $Z$ is central and $\langle Z \rangle$ is normal. $\langle X, Z \rangle$, the matrices of $U$ with $b = 0$, has order $9$; it is normalised by $X$ and $Z$, which lie in it, by $Y$, since $YXY^{-1} = X Z^{-1}$, and by $D$, since $DXD^{-1} = X^{-1}$ and $DZD^{-1} = Z$. So it is normal, as are $U$ (a kernel) and $G$. The factors have orders $2, 3, 3, 3$, all prime.

So $G$ is supersolvable and $G'$ is not abelian. What [[grp.solvable.supersolvable-derived-subgroup]] does say holds here: $U$ has the series $U > \langle X, Z \rangle > \langle Z \rangle > 1$ of normal subgroups of $G$, and commutators of $U$ with $\langle X, Z \rangle$ fall in $\langle Z \rangle$, while $\langle Z \rangle$ is central.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** The same group of unitriangular matrices over $\mathbb{F}_3$ is the Heisenberg group of [[grp.solvable.eg-commutators-in-heisenberg]], whose commutators are all central. Diagonal matrices acting on triangular ones by conjugation also give the triangular groups of [[grp.solvable.eg-triangular-matrices-2x2]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** For a finite field $F$ with $q$ elements, let $\mathrm{AGL}_1(F)$ be the group of maps $t \mapsto at + b$ of $F$ to itself with $a \ne 0$, of order $q(q - 1)$. (a) Decide whether $\mathrm{AGL}_1(\mathbb{F}_p)$ is supersolvable for a prime $p$. (b) Do the same for $q = 4$, with $\mathbb{F}_4 = \lbrace 0, 1, \omega, \omega^2 \rbrace$ and $\omega^2 = \omega + 1$, and identify the group. (c) State a conjecture for all $q$ and prove it.

<details>
<summary>Solution</summary>

(a) Supersolvable. The translations $t \mapsto t + b$ form the kernel $T$ of the homomorphism $(t \mapsto at + b) \mapsto a$ onto $\mathbb{F}_p^{\times}$; so $T$ is normal, cyclic of order $p$, and the quotient is isomorphic to $\mathbb{F}_p^{\times}$, which is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]). $\mathrm{AGL}_1(\mathbb{F}_p) > T > 1$ is a normal series with cyclic factors. The group of order $21$ in the pair is a subgroup of $\mathrm{AGL}_1(\mathbb{F}_7)$, and the affine group of order $42$ of lesson 6 ([[grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42]]) is $\mathrm{AGL}_1(\mathbb{F}_7)$ itself.

(b) Not supersolvable; the group is $A_4$ acting on the four elements of $\mathbb{F}_4$. The $12$ maps permute the four points. A translation by $b \ne 0$ moves every point and has order $2$ (since $b + b = 0$), so it is a product of two disjoint transpositions; a map $t \mapsto \omega t$ fixes $0$ and permutes $1 \mapsto \omega \mapsto \omega^2 \mapsto 1$ in a $3$-cycle; and every element is a product of such maps. All of these are even permutations, so the group, of order $12$, is the alternating group of the four points, which is not supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]).

(c) *Conjecture: $\mathrm{AGL}_1(F)$ is supersolvable if and only if $q$ is a prime.* The script computes $q = 2, 3, 5, 7, 11, 13$ (supersolvable) and $q = 4, 8, 9$ (not).

*Proof.* If $q$ is prime, this is (a). Let $q = p^n$ with $n \ge 2$, and let $T$ be the group of translations, a normal subgroup of order $q$ as in (a). Conjugating the translation $\tau_w : t \mapsto t + w$ by $\mu_a : t \mapsto at$ gives $\mu_a \tau_w \mu_a^{-1} : t \mapsto a(a^{-1}t + w) = t + aw$, that is $\tau_{aw}$. Let $N$ be a normal subgroup of $\mathrm{AGL}_1(F)$ with $1 < N \le T$, and let $\tau_w \in N$ with $w \ne 0$. For every non-zero $c \in F$, taking $a = cw^{-1}$ shows $\tau_c \in N$; so $N = T$. Hence $T$ is a minimal normal subgroup, of order $p^n$, not a prime, and $\mathrm{AGL}_1(F)$ is not supersolvable ([[grp.solvable.supersolvable-chief-factors]]). It is solvable, with abelian $T$ and abelian quotient $F^{\times}$.

*What else a reader might find.* A second proof, through maximal subgroups. Let $S$ be the stabiliser of $0$, the maps $t \mapsto at$; it has index $q$. If $H$ is a subgroup with $S < H$, then $H \cap T$ is normalised by $H$, which contains $S$, and by the abelian group $T$; so it is normal in $G = TS$, and the computation above shows it is $1$ or $T$. Since $S \le H$, the Dedekind law ([[grp.cosets.dedekind-law]]) gives $H = TS \cap H = S(T \cap H)$, so $H = S$ or $H = G$. So $S$ is maximal of index $q$, which for $q = p^n$ with $n \ge 2$ is not a prime ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]). One may also look at the subgroups $T \rtimes A$ with $A$ a subgroup of $F^{\times}$: by the same computation the normal subgroups of $T \rtimes A$ inside $T$ are the $\mathbb{F}_p$-subspaces of $F$ mapped to themselves by multiplication by $A$, so $T \rtimes A$ is supersolvable exactly when there is a chain of such subspaces with steps of dimension $1$; for $A = \mathbb{F}_p^{\times}$, acting by scalars, every subspace qualifies.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.realise-inside-a-concrete-group]].

**Where else.** Minimal normal subgroups found by a transitive action on non-zero vectors appear in [[grp.solvable.minimal-normal-irreducible-action]] and in Exercise 16. The case $q = 4$ gives $V_4$ inside $A_4$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]), and the pair of lesson 6 ([[grp.solvable.pair-v4-in-s4-and-c7-in-affine-group]]) sets $V_4$ in $S_4$ beside the translations of an affine group of prime degree.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** Consider three properties of a finite group $G$: (S) $G$ is supersolvable; (L) $G$ has a subgroup of every order dividing $|G|$; (R) $G$ is solvable. Which implications hold between them, and with what witnesses do the others fail? Say on what each implication rests.

<details>
<summary>Solution</summary>

*(S) $\Rightarrow$ (L)* is [[grp.solvable.supersolvable-subgroups-of-every-order]], proved in this lesson from the abelian case of the Schur–Zassenhaus theorem.

*(L) $\Rightarrow$ (R).* Let $p$ be a prime and $|G| = p^a m$ with $p \nmid m$. By (L) there is a subgroup $H$ of order $m$; its index $p^a$ is coprime to $m$, so $H$ is a $p$-complement ([[grp.solvable.p-complement]]). So $G$ has a $p$-complement for every prime $p$, and by Hall's converse ([[grp.solvable.hall-converse]]) $G$ is solvable. Hall's converse is proved in this library from Burnside's $p^aq^b$ theorem, which is stated without proof ([[grp.solvable.burnside-paqb]]); so this implication is proved here only modulo Burnside's theorem.

*(S) $\Rightarrow$ (R)* also follows by composing (S) $\Rightarrow$ (L) $\Rightarrow$ (R), but that route rests on Burnside's theorem through (L) $\Rightarrow$ (R). It follows directly from part 5 of [[grp.solvable.supersolvable-closure]], with no appeal to Burnside.

*The converses fail.* (L) does not imply (S): $S_4$ ([[grp.solvable.eg-s4-has-subgroups-of-every-order]]). (R) does not imply (L): $A_4$, solvable with no subgroup of order $6$. So (S) $\Rightarrow$ (L) $\Rightarrow$ (R), with both arrows strict.

*What else a reader might find.* (S) and (R) pass to subgroups; (L) does not, since $S_4$ has (L) and its subgroup $A_4$ does not. (L) does not pass from $G \times H$ to its factors either: $C_2 \times A_4$ has (L) and $A_4$ does not. The groups with (L) are studied in [[grp.abelian.clt-groups]].

**Techniques.** [[tech.ask-for-the-converse]].

**Where else.** The converse of Hall's theorem, asked in [[grp.solvable.hall-converse]], and the converse of Lagrange's theorem ([[grp.abelian.converse-of-lagrange]]) are the same question one class at a time.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a non-trivial finite group all of whose maximal subgroups have prime index. Let $p$ be the largest prime dividing $|G|$ and $P$ a Sylow $p$-subgroup. Show that $P$ is normal in $G$, and deduce that $G$ is solvable.

<details>
<summary>Solution</summary>

*$P$ is normal.* Suppose not. Then $N_G(P) \ne G$, so $N_G(P)$ lies in some maximal subgroup $M$ of $G$ ($G$ is finite), of prime index $q$. The number of Sylow $p$-subgroups of $G$ is $n_p(G) = [G : N_G(P)]$, the size of the conjugacy class of $P$, and $n_p(G) \equiv 1 \pmod p$ ([[grp.sylow.counting]]). Inside $M$: $P \le N_G(P) \le M$, and $|P|$ is the full power of $p$ dividing $|G|$, hence dividing $|M|$; so $P$ is a Sylow $p$-subgroup of $M$, with normaliser $N_M(P) = M \cap N_G(P) = N_G(P)$. So $n_p(M) = [M : N_G(P)] \equiv 1 \pmod p$. Now

$$n_p(G) = [G : N_G(P)] = [G : M] \, [M : N_G(P)] = q \cdot n_p(M),$$

and reducing modulo $p$ gives $1 \equiv q \cdot 1$, so $q \equiv 1 \pmod p$. A prime $q$ with $q \equiv 1 \pmod p$ is at least $p + 1$, so $q > p$. But $q = [G:M]$ divides $|G|$, against the choice of $p$ as the largest prime dividing $|G|$. So $P$ is normal.

*$G$ is solvable.* By induction on $|G|$, with the statement: every finite group whose maximal subgroups all have prime index is solvable. The trivial group is solvable. For $G \ne 1$, let $P$ be as above; $P \ne 1$. The maximal subgroups of $G/P$ are the $M/P$ with $M$ maximal in $G$ and $P \le M$, and $[G/P : M/P] = [G:M]$ ([[grp.homs.correspondence]]); so $G/P$ satisfies the hypothesis, and by induction it is solvable. $P$ is a $p$-group, so it is solvable ([[grp.solvable.p-groups-solvable]]). So $G$ is solvable ([[grp.solvable.closure-properties]], part 3).

The argument shows more. Repeating it in $G/P$, whose maximal subgroups also have prime index, gives normal subgroups of $G$ of orders $p_1^{a_1}$, $p_1^{a_1}p_2^{a_2}$, and so on, for the primes $p_1 > p_2 > \dots$ dividing $|G|$: a Sylow tower as in statement 2 of [[grp.solvable.supersolvable-sylow-tower]]. It is the first step of Huppert's theorem ([[grp.solvable.huppert-converse]]).

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.induct-on-the-order]].

**Where else.** Comparing the Sylow count of $G$ with that of a subgroup containing the normaliser also proves that a subgroup containing $N_G(P)$ is self-normalising ([[grp.sylow.normaliser-self-normalising]]). The induction through a normal Sylow subgroup is Step 2 of Proof B of [[grp.solvable.supersolvable-sylow-tower]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Suppose Huppert's theorem ([[grp.solvable.huppert-converse]]) had a counterexample, and let $G$ be one of least order: every maximal subgroup of $G$ has prime index and $G$ is not supersolvable. Show that (a) $G/N$ is supersolvable for every normal subgroup $N \ne 1$; (b) $G$ has exactly one minimal normal subgroup $N$, and $N$ is an elementary abelian $p$-group of order $p^d$ with $d \ge 2$; (c) $N$ lies in every maximal subgroup of $G$. Say what would be needed to finish the proof.

<details>
<summary>Solution</summary>

(a) The maximal subgroups of $G/N$ are the $M/N$ with $M$ maximal in $G$ and $N \le M$, of index $[G:M]$, a prime ([[grp.homs.correspondence]]). So $G/N$ satisfies the hypothesis, and it is smaller than $G$; by the choice of $G$ it is supersolvable.

(b) $G \ne 1$, since the trivial group is supersolvable, so $G$ has a minimal normal subgroup. By Exercise 14, $G$ is solvable, so each minimal normal subgroup is an elementary abelian $p$-group for some prime $p$ ([[grp.solvable.minimal-normal-elementary-abelian]]). Suppose $N_1 \ne N_2$ are minimal normal subgroups. $N_1 \cap N_2$ is normal and properly inside one of them, so it is trivial. The homomorphism $G \to G/N_1 \times G/N_2$, $g \mapsto (gN_1, gN_2)$, has kernel $N_1 \cap N_2 = 1$, so $G$ is isomorphic to a subgroup of $G/N_1 \times G/N_2$. Both factors are supersolvable by (a), so their product is, and so is every subgroup of it ([[grp.solvable.supersolvable-closure]], parts 1 and 3); so $G$ is supersolvable, a contradiction. So $G$ has exactly one minimal normal subgroup $N$, of order $p^d$. If $d = 1$, $N$ is cyclic and normal and $G/N$ is supersolvable by (a), so $G$ is supersolvable by part 4 of [[grp.solvable.supersolvable-closure]], a contradiction. So $d \ge 2$.

(c) Let $M$ be a maximal subgroup with $N \not\le M$. $N$ is an abelian minimal normal subgroup, so by [[grp.solvable.maximal-subgroup-complements-minimal-normal]] $[G:M] = |N| = p^d$ with $d \ge 2$, which is not a prime, against the hypothesis. So $N \le M$ for every maximal subgroup $M$.

*What is missing.* By (c), $N$ lies in the Frattini subgroup $\Phi(G)$, the intersection of all maximal subgroups ([[grp.nilpotent.frattini-subgroup]]). Then $G/\Phi(G)$ is a quotient of $G/N$, so it is supersolvable. To reach a contradiction one needs Huppert's further theorem that a finite group $G$ with $G/\Phi(G)$ supersolvable is itself supersolvable; that theorem is not proved in this library. Nothing in (a)–(c) rules out the remaining case by itself.

**Techniques.** [[tech.take-a-minimal-counterexample]], [[tech.map-into-a-product-by-components]].

**Where else.** A least counterexample is cut down in the same way in [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]] and in [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]]. The embedding of $G/(M \cap N)$ in $G/M \times G/N$ is also the step of the Chinese remainder theorem for cyclic groups ([[grp.products.crt]]).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.16 form=example-hunt marking=rule level=4 check=attacked,script -->
**Exercise 16.** Find a finite group $G$ with two normal subgroups $A$ and $B$, both supersolvable, such that $G = AB$ and $G$ is not supersolvable.

<details>
<summary>Solution</summary>

**Answer.** One example, of order $200$: $G = V \rtimes Q$, where $V = \mathbb{F}_5^2$ and $Q$ is the group of order $8$ generated by the matrices

$$i = \begin{pmatrix} 2 & 0 \\ 0 & 3 \end{pmatrix}, \qquad j = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix}$$

over $\mathbb{F}_5$; concretely, $G$ is the group of maps $v \mapsto Mv + w$ of $\mathbb{F}_5^2$ with $M \in Q$ and $w \in V$. Take $A = V \rtimes \langle i \rangle$ and $B = V \rtimes \langle j \rangle$.

*The group $Q$.* $i^2 = j^2 = \operatorname{diag}(4, 4) = -I$, and $ij = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$ while $ji = \begin{pmatrix} 0 & 3 \\ 3 & 0 \end{pmatrix} = -ij$. So $\langle i \rangle$ and $\langle j \rangle$ have order $4$ and meet in $\lbrace \pm I \rbrace$; $Q = \langle i, j \rangle$ is a copy of $Q_8$, of order $8$, and $|G| = 25 \cdot 8 = 200$.

*$A$ and $B$ are normal and $G = AB$.* Conjugating the translation by $w$ by the map $v \mapsto Mv + u$ gives the translation by $Mw$; so the translations $V$ form a normal subgroup, and $G/V \cong Q$ by $v \mapsto Mv + w \mapsto M$. The subgroups $\langle i \rangle$ and $\langle j \rangle$ have index $2$ in $Q$, so they are normal, and their preimages $A$ and $B$ are normal in $G$, each of order $100$. $A \cap B = V \rtimes \lbrace \pm I \rbrace$ has order $50$, so $|AB| = 100 \cdot 100/50 = 200$ ([[grp.cosets.product-formula]]): $G = AB$.

*$A$ and $B$ are supersolvable.* The matrix $i$ maps $(1, 0)$ to $2(1, 0)$, so it fixes the line $L$ spanned by $(1, 0)$, and so do its powers. The translations by vectors of $L$ form a subgroup $T_L$ of order $5$. Conjugating a translation by $w \in L$ by an element $v \mapsto Mv + u$ of $A$ gives the translation by $Mw$, which lies in $L$ because $M$ is a power of $i$; so $T_L$ is normal in $A$. So $A > V > T_L > 1$ is a normal series of $A$ with factors $\langle i \rangle \cong C_4$, $C_5$ and $C_5$, all cyclic. For $B$: $j$ maps $(1, 2)$ to $(2, 4) = 2(1, 2)$, so it fixes the line spanned by $(1, 2)$, and the same argument applies.

*$G$ is not supersolvable.* A normal subgroup of $G$ inside $V$ is a subgroup $W$ of $V$, that is a subspace over $\mathbb{F}_5$, with $MW = W$ for all $M \in Q$. A line fixed by $i$ is spanned by an eigenvector of $i$; as $i$ is diagonal with distinct entries $2$ and $3$, these lines are the two axes. But $j$ maps $(1, 0)$ to $(0, 4)$ and $(0, 1)$ to $(1, 0)$, so it fixes neither axis. So $V$ is a minimal normal subgroup of $G$ of order $25$, and $G$ is not supersolvable ([[grp.solvable.supersolvable-chief-factors]]).

*Why this cannot happen for solvable groups.* If $A$ and $B$ are normal and solvable, $AB$ is solvable ([[grp.solvable.products-of-solvable-groups]]). The proof there uses that $AB/B \cong A/(A \cap B)$ is solvable and that solvability passes to extensions; supersolvability does not pass to extensions ([[grp.solvable.false-supersolvable-closed-under-extensions]]), and that is the step that fails here: $G/B$ and $B$ are supersolvable, $G$ is not.

**Techniques.** [[tech.build-a-semidirect-product]], [[tech.do-linear-algebra-over-fp]].

**Where else.** Deciding normality inside $V$ by invariant subspaces is [[grp.solvable.minimal-normal-irreducible-action]]; Exercises 12 and 18 use it again. Groups such as $A$, $B$ and $G$, a vector space extended by a group of matrices, are the affine groups of [[grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** How many of the $30$ subgroups of $S_4$ are supersolvable?

<details>
<summary>Solution</summary>

**Answer.** $28$.

By order, the subgroups of $S_4$ are: $1$ of order $1$; $9$ of order $2$ (generated by the six transpositions and the three products of two disjoint transpositions); $4$ of order $3$; $7$ of order $4$ ($V_4$, three cyclic subgroups generated by $4$-cycles, and three subgroups such as $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$); $4$ of order $6$ (the point stabilisers); $3$ of order $8$; $1$ of order $12$ ($A_4$); and $S_4$. That is $1 + 9 + 4 + 7 + 4 + 3 + 1 + 1 = 30$. Subgroups of order $1, 2, 3, 4$ or $8$ have prime power order and are supersolvable ([[grp.solvable.p-groups-supersolvable]]); those of order $6$ are copies of $S_3$, supersolvable with $S_3 > A_3 > 1$. $A_4$ and $S_4$ are not ([[grp.solvable.eg-a4-not-supersolvable]], [[grp.solvable.eg-s4-has-subgroups-of-every-order]]). So $28$ are supersolvable.

**Techniques.** None from the registry. The subgroups are sorted by order, and each class is settled by a theorem or an example of the lesson.

**Where else.** The list of $30$ subgroups is found in [[grp.solvable.eg-maximal-subgroups-of-s4]]. The two that fail are exactly the subgroups containing $A_4$, as part 1 of [[grp.solvable.supersolvable-closure]] predicts: a subgroup containing a non-supersolvable subgroup is not supersolvable.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.18 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 18.** True or false?

(a) $S_3 \times S_3$, of order $36$, is supersolvable.
(b) Every group of order $36$ with a normal Sylow $3$-subgroup is supersolvable.
(c) Every group of order $36$ with a normal **cyclic** Sylow $3$-subgroup is supersolvable.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) $S_3$ is supersolvable, and a direct product of finitely many supersolvable groups is supersolvable ([[grp.solvable.supersolvable-closure]], part 3).

(b) Let $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{F}_3$, so $R^2 = -I$ and $R$ has order $4$, and let $G$ be the group of maps $v \mapsto R^k v + w$ of $\mathbb{F}_3^2$, of order $9 \cdot 4 = 36$. The translations form a normal subgroup $V$ of order $9$, the Sylow $3$-subgroup. A normal subgroup of $G$ of order $3$ inside $V$ would be a line of $\mathbb{F}_3^2$ mapped to itself by $R$, so spanned by an eigenvector of $R$. The eigenvalues of $R$ are the roots of $x^2 + 1$, and $x^2 + 1$ has no root in $\mathbb{F}_3$ ($0^2 + 1 = 1$, $1^2 + 1 = 2$, $2^2 + 1 = 5 = 2$). So $V$ is a minimal normal subgroup of order $9$, and $G$ is not supersolvable ([[grp.solvable.supersolvable-chief-factors]]).

(c) Let $C$ be a normal cyclic Sylow $3$-subgroup, of order $9$. Then $G/C$ has order $4$, a prime power, so it is supersolvable, and $C$ is cyclic and normal; by part 4 of [[grp.solvable.supersolvable-closure]] $G$ is supersolvable.

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** The same computation over $\mathbb{F}_5$, where $x^2 + 1$ does have roots, is what makes the subgroups $A$ and $B$ of Exercise 16 supersolvable. Exercise 3 makes the same distinction between "normal" and "normal cyclic" for order $p^2q$.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.19 form=true-false marking=rule level=2 check=attacked -->
**Exercise 19.** True or false: every group of order $30$ is supersolvable.

<details>
<summary>Solution</summary>

**Answer.** True.

Let $|G| = 30 = 2 \cdot 3 \cdot 5$. The number $n_5$ of Sylow $5$-subgroups divides $6$ and is $1$ modulo $5$, so it is $1$ or $6$; the number $n_3$ divides $10$ and is $1$ modulo $3$, so it is $1$ or $10$ ([[grp.sylow.counting]]). If $n_5 = 6$ and $n_3 = 10$, then, since distinct subgroups of prime order meet only in $e$, $G$ has $6 \cdot 4 = 24$ elements of order $5$ and $10 \cdot 2 = 20$ of order $3$, more than $30$ in all. So a Sylow $5$-subgroup $P_5$ or a Sylow $3$-subgroup $P_3$ is normal, and $H = P_3 P_5$ is a subgroup ([[grp.cosets.product-is-subgroup]]) of order $15$. It has index $2$, so it is normal. A group of order $15$ is cyclic, since $3$ does not divide $5 - 1$ ([[grp.sylow.order-pq]]). So $G > H > 1$ is a normal series with cyclic factors $C_2$ and $C_{15}$, and $G$ is supersolvable.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]].

**Where else.** The same count shows that groups of order $pqr$ have a normal Sylow subgroup ([[grp.sylow.order-pqr]]). A cyclic normal subgroup with a cyclic quotient is the situation of part 4 of [[grp.solvable.supersolvable-closure]], used also in Exercises 3 and 18.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.supersolvable-groups.20 form=prove marking=judged level=3 check=attacked -->
**Exercise 20.** Let $G$ be a group of order less than $24$ that is not supersolvable. Show that $|G| = 12$, that $G$ has no subgroup of order $6$, and that $G$ has a minimal normal subgroup of order $4$.

<details>
<summary>Solution</summary>

*The order.* Every group of order less than $12$ is supersolvable ([[grp.solvable.eg-a4-not-supersolvable]]). Of the orders from $13$ to $23$: $13, 17, 19, 23$ are primes and $16$ is a prime power, so those groups are supersolvable ([[grp.solvable.p-groups-supersolvable]]); $14, 15, 21, 22$ are products of two primes, so those groups are supersolvable (Exercise 3(a)). That leaves $18$ and $20$.

*Order $20$.* $n_5$ divides $4$ and is $1$ modulo $5$, so $n_5 = 1$ ([[grp.sylow.counting]]); the Sylow $5$-subgroup $P$ is normal and cyclic, and $G/P$ has order $4$, so it is supersolvable. By part 4 of [[grp.solvable.supersolvable-closure]] $G$ is supersolvable.

*Order $18$.* $n_3$ divides $2$ and is $1$ modulo $3$, so the Sylow $3$-subgroup $P$, of order $9$, is normal; it is abelian ([[grp.pgroups.order-p-squared]]). Let $t$ be an element of order $2$ (Cauchy). If $P$ is cyclic, its subgroup $Y$ of order $3$ is the only one of that order in $P$, so it is characteristic in $P$ and normal in $G$ ([[grp.homs.characteristic-subgroup]]). If $P \cong C_3 \times C_3$, regard $P$ as a plane over $\mathbb{F}_3$, written additively; conjugation by $t$ is a linear map $T$ with $T^2 = I$, since $t^2 = e$. Take any $v \ne 0$. If $v + Tv \ne 0$, then $T(v + Tv) = Tv + v$, so $T$ maps the line through $v + Tv$ to itself. If $v + Tv = 0$, then $Tv = -v$, and $T$ maps the line through $v$ to itself. In both cases $P$ has a subgroup $Y$ of order $3$ mapped to itself by $t$; it is normalised by $P$, which is abelian, and by $t$, so by $G = P\langle t \rangle$. Then $G > P > Y > 1$ is a normal series with factors of orders $2, 3, 3$.

*Order $12$.* So $|G| = 12$, and by Exercise 7 $G$ has no subgroup of order $6$ and its Sylow $3$-subgroups are not normal. So $n_3 = 4$ (it divides $4$ and is $1$ modulo $3$). The four subgroups of order $3$ contain $8$ elements of order $3$; the other $4$ elements must form the only Sylow $2$-subgroup $V$, which is therefore normal.

*The minimal normal subgroup.* Let $N$ be a minimal normal subgroup. If $3$ divides $|N|$, $N$ contains a subgroup of order $3$ and, being normal, all its conjugates, which are all four Sylow $3$-subgroups ([[grp.sylow.conjugacy]]); so $|N| \ge 9$, $N = G$, and then $V$, normal with $1 < V < G$, contradicts minimality. So $N \le V$ and $|N|$ is $2$ or $4$. Suppose $|N| = 2$. Then $G/N$ has order $6$, and it has a normal subgroup of order $3$ (the number of its Sylow $3$-subgroups divides $2$ and is $1$ modulo $3$), which is $X/N$ with $X$ normal in $G$ of order $6$. That is a subgroup of order $6$, which $G$ does not have. So $|N| = 4$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]], [[tech.pass-through-a-characteristic-subgroup]], [[tech.search-the-small-groups-first]].

**Where else.** The same order-by-order sweep shows in [[grp.solvable.false-solvable-has-normal-sylow-subgroup]] that $S_4$ is the smallest solvable group without a normal Sylow subgroup, and in [[grp.solvable.order-below-60-solvable]] that every group of order less than $60$ is solvable. The result is used in [[grp.solvable.false-subgroups-of-every-order-implies-supersolvable]] and [[grp.solvable.false-minimal-normal-prime-order-implies-supersolvable]] to show that their witnesses of order $24$ are of least order.

</details>

## Techniques in this lesson

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or take its image in a quotient.** Used in the proof of the closure theorem (parts 1 and 2), in Proof A of [[grp.solvable.supersolvable-chief-factors]] (restrict to $H$, then project modulo $K$), and in Exercise 10. Where else: [[grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series]]; [[grp.series.series-on-subgroups-and-quotients]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup unique of its kind inside a normal subgroup is normal.** Used in Proof A of the theorem on chief factors (the subgroup of prime order of a cyclic chief factor), in both proofs of the tower theorem (the subgroup of order $q$ of a section of order $pq$; the Sylow $p$-subgroup of $P_1$), and in Exercises 7 and 20. Where else: [[grp.solvable.abelian-minimal-normal-prime-exponent]]; [[grp.homs.characteristic-subgroup]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** Used in part 4 of the closure theorem, in Proof A for $p$-groups, in both proofs of the theorem on subgroups of every order, in Step 2 of Proof B of the tower theorem, and in Exercise 5. Where else: [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.induct-through-the-centre]]: pick a central subgroup of order $p$ in a $p$-group, induct on the quotient.** Proof A of [[grp.solvable.p-groups-supersolvable]]. Where else: [[grp.solvable.p-groups-solvable.proof-induct-through-the-centre]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let $G$ act on a normal subgroup or a chief factor by conjugation and look at the image in its automorphism group.** The proof of [[grp.solvable.supersolvable-derived-subgroup]] (the image is in the abelian group of automorphisms of a cyclic group of order $p$) and Step 1 of Proof B of the tower theorem (a $p$-group acting on a group of order $r < p$). Where else: [[grp.homs.n-over-c]]; [[grp.sylow.order-pq]].

**[[tech.work-in-a-quotient]]: replace $G$ by a section to make a problem smaller.** Proof A of the tower theorem works in the section $G_{i-1}/G_{i+1}$ of order $pq$. Where else: [[grp.solvable.maximal-subgroup-prime-power-index.proof-pass-to-the-core]]; [[grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument]].

**[[tech.use-the-smallest-prime-divisor]]: a subgroup of index the smallest prime is normal.** Proof A of the tower theorem, in a section of order $pq$; Proof B uses the mirror image, that a prime larger than $r$ cannot divide $r - 1$. Where else: [[grp.actions.smallest-prime-index]]; [[grp.sylow.order-pq]].

**[[tech.induct-on-the-order]]: strong induction on $|G|$ through a smaller subgroup or quotient.** Both proofs of the theorem on subgroups of every order, Proof B of the tower theorem, and Exercise 14. Where else: [[grp.solvable.hall-existence]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.take-a-minimal-normal-subgroup]]: start the induction with a minimal normal subgroup, here of prime order.** Proof A of the theorem on subgroups of every order and Step 1 of Proof B of the tower theorem. Where else: [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus]]; [[grp.solvable.maximal-subgroup-prime-power-index.proof-induct-through-a-minimal-normal-subgroup]].

**[[tech.supplement-a-maximal-subgroup]]: a maximal subgroup and a normal subgroup outside it generate $G$.** Proof B of [[grp.solvable.supersolvable-maximal-subgroups-prime-index]] and Exercise 9. Exercise 15 uses it only through [[grp.solvable.maximal-subgroup-complements-minimal-normal]], which it cites. Where else: [[grp.solvable.maximal-subgroup-complements-minimal-normal]]; [[grp.nilpotent.frattini-subgroup]].

**[[tech.multiply-by-a-normal-subgroup]]: the product of a subgroup with a normal subgroup is a subgroup of known order.** Proof B of the theorem on subgroups of every order ($QL$) and Exercise 7 ($P\langle t \rangle$). Where else: [[grp.cosets.product-formula]]; [[grp.solvable.products-of-solvable-groups]].

**[[tech.induct-along-a-series]]: carry a statement up a series one factor at a time.** Exercise 2(a), finite generation lifted up a normal series. Where else: [[grp.solvable.false-solvable-has-series-with-cyclic-factors]]; [[grp.solvable.derived-series-descends-fastest]].

**[[tech.narrow-the-sylow-count]]** in Exercises 3, 7, 19 and 20; **[[tech.count-elements-until-no-room]]** in Exercises 19 and 20; **[[tech.act-by-conjugation-on-subgroups]]** in Exercise 14 (the number of Sylow subgroups as the index of a normaliser). Where else for all three: [[grp.sylow.order-pq]]; [[grp.sylow.order-pqr]]; [[grp.sylow.no-simple-below-60]].

**[[tech.build-normal-subgroups-from-classes]]** in Exercise 4. Where else: [[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]].

**[[tech.search-the-small-groups-first]]** in Exercises 6 and 20, and behind every witness among the false statements. **[[tech.drop-a-hypothesis]]** in the false statements: supersolvability dropped from the tower theorem ([[grp.solvable.false-largest-prime-sylow-normal-in-solvable-group]]), cyclicity of $N$ dropped from part 4 of the closure theorem ([[grp.solvable.false-supersolvable-closed-under-extensions]]), normality in $G$ dropped from the definition ([[grp.solvable.false-cyclic-subnormal-series-is-supersolvable]]). **[[tech.ask-for-the-converse]]** in Exercise 13 and in the false statements on subgroups of every order, on minimal normal subgroups and on the derived subgroup. Where else: [[grp.zoo.a4]]; [[grp.solvable.hall-converse]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.realise-inside-a-concrete-group]]** in Exercises 11 and 12 (matrices over $\mathbb{F}_3$, affine maps of a finite field); **[[tech.build-a-semidirect-product]]** and **[[tech.do-linear-algebra-over-fp]]** in Exercises 16 and 18 (a vector space extended by a group of matrices, and its invariant lines). **[[tech.tabulate-and-guess]]** in Exercise 12. Where else: [[grp.solvable.eg-triangular-matrices-2x2]]; [[grp.solvable.minimal-normal-irreducible-action]].

**[[tech.take-a-minimal-counterexample]]** and **[[tech.map-into-a-product-by-components]]** in Exercise 15. Where else: [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]]; [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]].

Exercises 1, 8 and 17 use no registered technique; each says what it does in place of one.

## Connections

- **What the lesson uses.** Chief series and the existence of chief series through a given normal subgroup ([[grp.series.chief-series]], [[grp.series.chief-series-exists]]), with the Jordan–Hölder theorem for chief series in one proof ([[grp.series.chief-jordan-holder]]). The structure of cyclic groups and of their automorphisms ([[grp.foundations.subgroups-of-cyclic]], [[grp.homs.aut-of-cyclic]]). From earlier lessons of this cluster: the abelian quotient criterion, the theorem on maximal subgroups of solvable groups ([[grp.solvable.maximal-subgroup-prime-power-index]]) and the abelian case of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-abelian-case]]).
- **What it sharpens.** Each main theorem sharpens one of lesson 6 by a single word: chief factors of prime order instead of elementary abelian ([[grp.solvable.chief-factors-elementary-abelian]]), maximal subgroups of prime index instead of prime power index ([[grp.solvable.maximal-subgroup-prime-power-index]]); and the theorem on $p$-groups sharpens [[grp.solvable.p-groups-solvable]] from a subnormal to a normal series. Lesson 8 gave a solvable group subgroups of the orders coprime to their index ([[grp.solvable.hall-existence]]); here a supersolvable group gets subgroups of every order. $A_4$ and $S_4$ separate the classes throughout.
- **What it is easily confused with.** Normal against subnormal series; largest against smallest prime in the tower; subgroups against normal subgroups of every order; "minimal normal subgroups of prime order" in $G$ against "every chief factor of prime order". Each is a false statement above.
- **Nilpotent groups.** The theorem on the derived subgroup says that $G'$ has a series of subgroups, each factor central in what lies above it: that is, $G'$ is nilpotent ([[grp.nilpotent.nilpotent-group]]), which cluster grp.nilpotent will make precise. In the other direction, a finite nilpotent group has all its chief factors central, hence of prime order, so it is supersolvable ([[grp.nilpotent.chief-factors-central]]); $S_3$ is supersolvable and not nilpotent. So for finite groups: nilpotent $\Rightarrow$ supersolvable $\Rightarrow$ solvable, both strict. Proof B for $p$-groups is the first instance of the nilpotent criterion. The theorem on the derived subgroup has no converse: $A_4$ has an abelian, hence nilpotent, derived subgroup and is not supersolvable ([[grp.solvable.false-converse-of-derived-subgroup-theorem]]).
- **What is left open.** Huppert's converse ([[grp.solvable.huppert-converse]]) is proved here only up to the theorem that $G/\Phi(G)$ supersolvable implies $G$ supersolvable, which involves the Frattini subgroup of cluster grp.nilpotent. The implication "subgroups of every order $\Rightarrow$ solvable" (Exercise 13) rests on Hall's converse and so on Burnside's theorem. The groups with subgroups of every order are discussed in [[grp.abelian.clt-groups]], with $S_4$ as [[grp.abelian.eg-s4-is-clt]].
- **What else was looked for.** The class of finite supersolvable groups is closed under subgroups, quotients and finite direct products, but not under extensions, and not under products of normal subgroups (Exercise 16), unlike the solvable groups ([[grp.solvable.products-of-solvable-groups]]). No connection outside group theory was looked for.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only this lesson file, read the whole lesson, every unit: the front matter, the pair, the definition and all seven theorem statements, every proof (including the second proof of part 2 of the closure theorem and the extension of Proof B on maximal subgroups to infinite groups), the three examples, the nine false statements, Exercises 1 to 20, the techniques and the connections. It re-derived every proof and solution and re-checked the concrete claims by its own brute-force computation on permutation groups. It found no false statement and no unfillable gap, and raised five nits. So every unit is now marked `attacked`; the units the script covers keep `script`.

1. *Nit, Proof A on maximal subgroups and the `assumes` reason for [[grp.solvable.maximal-subgroup-prime-power-index]].* The proof says *every* minimal normal subgroup of $G/K$ has order $[G:M]$, while the `assumes` reason described the cited fact as the order of *a* minimal normal subgroup. **Accepted, fixed in the front matter.** The cited theorem, as stated in lesson 6, does say "every minimal normal subgroup of $G/K$ has order $[G:M]$", so the proof cites it correctly; the `assumes` reason was the inexact one and now matches the theorem. The proof text is unchanged.
2. *Nit, [[grp.solvable.eg-a4-not-supersolvable]].* The heading called $A_4$ *the* smallest group that is not supersolvable, a uniqueness the lesson does not prove (Exercise 7 leaves the classification of groups of order $12$ aside). **Accepted, fixed.** The heading now says that no group of smaller order fails to be supersolvable, which is what the unit proves.
3. *Nit, Exercise 13.* "(S) $\Rightarrow$ (R) follows from either chain" was unclear: only one chain is displayed, and going through (L) rests on Burnside's theorem. **Accepted, fixed.** The sentence now says that composing (S) $\Rightarrow$ (L) $\Rightarrow$ (R) rests on Burnside's theorem and that part 5 of the closure theorem gives (S) $\Rightarrow$ (R) directly.
4. *Nit, Exercise 5(b).* The forward direction of "supersolvable iff $G/Z(G)$ supersolvable and $Z(G)$ finitely generated" cited only Exercise 2(a) and part 1 of the closure theorem, which give only that $Z(G)$ is finitely generated. **Accepted, fixed.** The solution now cites part 2 for $G/Z(G)$ and part 1 with Exercise 2(a) for $Z(G)$.
5. *Nit, the `assumes` list.* (i) The reason for [[grp.cosets.index-two-normal]] named Exercise 20, which does not use it, and omitted units that do. **Accepted, fixed.** Re-checked by searching the text for every index-$2$ step: the pair, the dihedral example, the example of $A_4$, and Exercises 1, 7, 16 and 19; the reason now lists these (round 2 found further units that use the fact; see objection 6). (ii) Four ids from other clusters are cited in the text without an `assumes` entry. **Accepted for one, answered for three.** [[grp.sylow.order-p2q]] appears in a remark at the end of the solution of Exercise 3(c); the verdict rests only on the witness $A_4$, so the remark is now labelled as an aside not used in the answer. The other three are not added: section 4 of the format says `assumes` lists what the lesson's default route takes as known, and none of them is a step of any proof or solution. [[grp.pgroups.subgroups-of-every-order]] appears in a "why it is tempting" line and in "where else" lists; [[grp.series.schreier-refinement]] in the paragraph comparing the two proofs on chief factors; [[grp.nilpotent.frattini-subgroup]] only names $\Phi(G)$ when the Huppert unit and Exercise 15 say what is missing from the proof of Huppert's converse, which is stated and not proved.

Counts for round 1: error 0, gap 0, unclear 0, nit 5; accepted and fixed 5 (objection 5 partly answered without change, as above), rejected 0, disputed 0. Open: 0.

*Units whose text changed in round 1:* [[grp.solvable.eg-a4-not-supersolvable]] (heading), [[x.grp.solvable.supersolvable-groups.03]] (the aside in (c)), [[x.grp.solvable.supersolvable-groups.05]] (citation in (b)), [[x.grp.solvable.supersolvable-groups.13]] (the sentence on (S) $\Rightarrow$ (R)). The front matter `assumes` reasons for [[grp.solvable.maximal-subgroup-prime-power-index]] and [[grp.cosets.index-two-normal]] also changed. No concrete claim checked by the script changed, so the script is unchanged. Round 2 re-examined these four units.

**Attack, round 2 (2026-12-05).** A fresh agent, given only this lesson file, examined the four units whose text changed in round 1, re-checked the two `assumes` reasons changed in round 1 and cross-checked every other `assumes` reason against the units whose text cites that id. Because the lesson is marked hard, it also re-derived in full [[grp.solvable.supersolvable-maximal-subgroups-prime-index]] (both proofs, and the extension of Proof B to infinite groups), [[grp.solvable.supersolvable-subgroups-of-every-order]] (both proofs) and [[grp.solvable.supersolvable-derived-subgroup]] (both parts of the proof, the coordinate remark, and the claim in Connections that the series is a central series of $G'$). It found no error and no gap in any of these, and raised four nits.

6. *Nit, the `assumes` reason for [[grp.cosets.index-two-normal]].* Round 1 said the reason listed exactly the units with an index-$2$ step, but more units use the fact: the infinite dihedral group among the definition's examples, and the series $S_3 > A_3 > 1$ in [[grp.solvable.false-sylow-for-smallest-prime-is-normal]] (where "$A_3$ is normal" had no reason), in Exercise 17 and in Exercise 9. **Accepted, fixed.** Re-checked by searching for every place an index-$2$ subgroup is taken as normal, including every use of $A_3 \trianglelefteq S_3$; the reason now also names the definition's examples, the false statements on the smallest prime and on normal subgroups of every order (whose witness lists $A_3$ among the normal subgroups of $S_3$), and Exercises 9 and 17. In the false statement on the smallest prime the text now gives the reason, index $2$, with the citation.
7. *Nit, other `assumes` reasons omit units that cite the id.* **Accepted, fixed.** Each reason was extended after finding each citation in the text: [[grp.cosets.product-formula]] now names Proof B of the tower theorem, both proofs on subgroups of every order and Exercise 9 (line F); [[grp.homs.first-isomorphism]] the proof on the derived subgroup and Exercise 10; [[grp.foundations.subgroups-of-cyclic]] the proof on the derived subgroup and Proof A on chief factors; [[grp.homs.characteristic-subgroup]] Exercises 7 and 20; [[grp.solvable.abelian-quotient-criterion]] Exercise 11, [[grp.solvable.false-converse-of-derived-subgroup-theorem]] and the normality of $G'$ in part 2 of the proof on the derived subgroup; [[grp.series.chief-series-exists]] the step (d) $\Rightarrow$ (a) of Proof B on chief factors, the second proof of part 2 of the closure theorem and the minimal normal subgroup in Proof A on chief factors; [[grp.sylow.normal-iff-unique]] the pair and the false statement on the smallest prime. No proof text changed.
8. *Nit, [[grp.solvable.supersolvable-derived-subgroup.proof-automorphisms-of-a-group-of-prime-order]].* Part 2 cites [[grp.solvable.commutator-trivial-iff-commute]], a step on the default route, and that id had no `assumes` entry. **Accepted, fixed in the front matter.** The id is added to `assumes` (it is a theorem of lesson 1 of this cluster), with the reason that part 2 reads $[x, y] \in D_{i+1}$ as $x$ and $y$ commuting modulo $D_{i+1}$. The proof text is unchanged.
9. *Nit, the same proof, the coordinate remark.* It wrote the image of a commutator as $k(g)k(h)k(g)^{-1}k(h)^{-1}$, with $h$ an arbitrary element of $G$, while in the theorem and the proof $h$ always lies in $H$. **Accepted, fixed.** The remark now speaks of a commutator $[g, g']$ of $G$ and its image $k(g)k(g')k(g)^{-1}k(g')^{-1} = 1$.

Counts for round 2: error 0, gap 0, unclear 0, nit 4; accepted and fixed 4, rejected 0, disputed 0. Open: 0. Over both rounds: 9 objections, all nits, all accepted and fixed (part of objection 5 answered without change); open 0.

*Units whose text changed in round 2:* [[grp.solvable.false-sylow-for-smallest-prime-is-normal]] (the reason why $A_3$ is normal) and [[grp.solvable.supersolvable-derived-subgroup.proof-automorphisms-of-a-group-of-prime-order]] (the coordinate remark). The front matter `assumes` also changed: the reasons for [[grp.cosets.index-two-normal]], [[grp.cosets.product-formula]], [[grp.homs.first-isomorphism]], [[grp.foundations.subgroups-of-cyclic]], [[grp.homs.characteristic-subgroup]], [[grp.solvable.abelian-quotient-criterion]], [[grp.series.chief-series-exists]] and [[grp.sylow.normal-iff-unique]], and the new entry [[grp.solvable.commutator-trivial-iff-commute]]. No concrete claim checked by the script changed, so the script is unchanged. These changes have not been re-examined by an attacker; this was the last round.

**Script.** `checks/supersolvable_groups.py` tests supersolvability straight from the definition, by brute force over multiplication tables: it lists all normal subgroups of a group (all products of normal closures of single elements) and searches for a chain of them from $1$ to $G$ with cyclic steps; it lists all chief series as maximal chains of normal subgroups, and all subgroups of a small group by closing under one more element. Permutations compose right to left.

It asserts the concrete claims of the units marked `script`:

- *The pair.* The two chains of $D_6$, the normality of their terms and their step sizes; that $\langle r^3 \rangle$ is the centre; that $\langle s, r^3 \rangle$ is a Sylow $2$-subgroup and its conjugate by $r$ is the different subgroup $\langle r^2 s, r^3 \rangle$; for the group of order $21$, the translations $T$, the seven distinct point stabilisers of order $3$, its seven Sylow $3$-subgroups and its normal subgroups $1, T, G$; the normal subgroups of $A_4$ and that $A_4$ is not supersolvable.
- *The examples.* For $D_n$ with $n = 3, \dots, 15$: every subgroup of the rotations is normal, $D_n$ is supersolvable, and the Sylow subgroup for the largest prime is unique (the general argument is checked on these instances only); the three Sylow $2$-subgroups of $S_3$. For $A_4$: its only minimal normal subgroup $V_4$, its subgroup orders, that its proper subgroups are abelian, its five maximal subgroups, its four Sylow $3$-subgroups, and that every group of order less than $12$ in the standard list is supersolvable. For $S_4$: a subgroup of each order, the four named subgroups, its $30$ subgroups, its normal subgroups, its eight maximal subgroups and its only chief series $S_4 > A_4 > V_4 > 1$.
- *The false statements.* Each witness: $A_4$ with $V_4$, and that $\langle (1\,2)(3\,4) \rangle$ is normal in $V_4$ and not in $A_4$; the subnormal series of $A_4$ with cyclic factors; $S_4$ and $C_2 \times A_4$ with subgroups of every order, and $SL_2(\mathbb{F}_3)$ with none of order $12$; the Sylow and normal subgroups of $S_3$; for $SL_2(\mathbb{F}_3)$, its normal subgroups, its only minimal normal subgroup $\lbrace \pm I \rbrace$ (the centre), that the normal subgroup of order $8$ is non-abelian with $-I$ its only element of order $2$, and its only chief series; for $A_4$, that $A_4' = V_4$, that $V_4$ centralises both chief factors, and that an element of order $3$ permutes the three involutions of $V_4$ cyclically; the four Sylow $3$-subgroups of $A_4$ and of $S_4$.
- *The exercises.* The answers to Exercises 1, 4, 6, 13 and 17 and every concrete claim in their solutions (for Exercise 17 the number of subgroups of each order); the witness of Exercise 3(c) and instances of (a) and (b); for Exercise 11 the order of $G$, that $U$ is non-abelian of order $27$, that $G' = U$, the products $XY$, $YX$ and $X^aY^b$, the commutators $[X, D] = X^2$ and $[X, Y] = Z$, the conjugates of $X$, $Y$, $Z$ named in the text, the normal series with factor orders $2, 3, 3, 3$, and that $G$ is supersolvable; for Exercise 12 the cases $q = 2, 3, 5, 7, 11, 13$ and $q = 4, 8, 9$, that for $q = 4, 8, 9$ the translations are a minimal normal subgroup and the stabiliser of $0$ is maximal of index $q$, that $\mathrm{AGL}_1(\mathbb{F}_4)$ acts on the four field elements by even permutations, and one instance ($q = 9$, $A = \mathbb{F}_3^{\times}$) of the remark on $T \rtimes A$; for Exercise 16 the order of $G$, the relations of $i$ and $j$, the eigenvectors used, that $A$ and $B$ are normal of order $100$ and supersolvable, that $AB = G$, that $V$ is a minimal normal subgroup and that $G$ is not supersolvable; for Exercise 18 that $S_3 \times S_3$ is supersolvable and the group of order $36$ is not, with its minimal normal subgroup of order $9$, and that $x^2 + 1$ has no root modulo $3$.

The lists of groups of order less than $12$, of order $12$ (five groups), of order $30$ (four groups) and of a few orders from $14$ to $22$ are the standard ones, taken from the classification of small groups and not re-derived by the script. The general arguments in the text (the example of $A_4$, Exercises 3, 7, 19 and 20) do not depend on those lists; the script checks them on the listed groups as instances only, so Exercises 7, 19 and 20 are not marked `script`. Nor are the definition, whose examples include infinite groups, every theorem and proof, and Exercises 2, 5, 8, 9, 10, 14 and 15, which are general arguments; these units are marked `attacked` only. As sanity checks with no unit of their own, the script also tests on $35$ groups the statements of the theorems on chief factors, on the derived subgroup (both parts, and that $G$ modulo the centraliser of each chief factor is cyclic of order dividing $p - 1$), on the tower, on maximal subgroups and on subgroups of every order, and that all chief series of each group have the same factor orders; these instances do not make the general statements `script`.
