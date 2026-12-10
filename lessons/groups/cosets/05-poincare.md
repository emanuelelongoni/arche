---
id: lesson.grp.cosets.poincare
title: Intersections of subgroups of finite index
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.intersection-of-subgroups
    reason: "Every statement is about the subgroup H ∩ K (or A ∩ B ∩ C), which is a subgroup by this result."
  - id: grp.cosets.coset
    reason: "The proof of the theorem on intersections of cosets uses that two left cosets with a common element are equal."
  - id: grp.cosets.coset-equality
    reason: "The proofs of the theorem on intersections of cosets, of the injectivity of h(H ∩ K) ↦ hK and of the bound for several subgroups rewrite aH = bH as a^{-1} b ∈ H."
  - id: grp.cosets.index
    reason: "Every statement is about indices, that is numbers of left cosets."
  - id: grp.cosets.index-multiplicative
    reason: "Proof A of Poincaré's inequality, Proof A of the equality criterion, the divisibility theorem and the theorem on coprime indices all use the tower law [G:K] = [G:H][H:K] for K ≤ H ≤ G of finite index."
  - id: grp.cosets.product-formula
    reason: "The witness for several subgroups in S_3 × S_3 and Exercise 2 compute the sizes of product sets HK of finite subgroups as |H||K| / |H ∩ K|."
  - id: grp.cosets.lagrange
    reason: "Exercise 4(b) and the witness in S_3 × S_3 turn indices in a finite group into quotients of orders, and the witness uses that a set of 24 elements is not a subgroup of a group of order 36."
  - id: grp.foundations.lattice-of-z
    reason: "The example on lcm and gcd in Z, the pair at the start and Exercises 1, 9 and 13(c) use mZ ∩ nZ = lcm(m, n)Z and mZ + nZ = gcd(m, n)Z."
  - id: grp.products.direct-product
    reason: "The witness to the false statement on pairwise products lives in S_3 × S_3, with entrywise multiplication."
  - id: grp.cosets.product-is-subgroup
    reason: "Exercise 12(b) only: if AB = BA then AB is a subgroup."
  - id: grp.cosets.normal-subgroup
    reason: "Exercises 10(b), 12(b), 14 and 16(b) only, from a later lesson of this cluster: they use or prove that a subgroup N satisfies xNx^{-1} = N for every x. The statements and proofs of this lesson do not use normal subgroups."
  - id: grp.cosets.subgroup-times-normal
    reason: "Exercise 12(b) only, from a later lesson of this cluster: the product of a subgroup with a normal subgroup is a subgroup."
  - id: grp.cosets.index-two-normal
    reason: "Exercise 10(b) only, from a later lesson of this cluster: a subgroup of index 2 is normal."
  - id: grp.cosets.index-two-contains-squares
    reason: "Exercise 10(b) only, from a later lesson of this cluster: a subgroup of index 2 contains the square of every element."
  - id: grp.cosets.quotient-group
    reason: "Exercise 10(b) only, from a later lesson of this cluster: the cosets of a normal subgroup form a group."
  - id: grp.cosets.conjugate-subgroup
    reason: "Exercises 14 and 16(b) only, from a later lesson of this cluster: a conjugate of a subgroup is a subgroup of the same index."
  - id: grp.cosets.conjugation-preserves-structure
    reason: "Exercise 14 only, from a later lesson of this cluster: conjugation by x is a bijection of G that respects products."
  - id: grp.cosets.power-lands-in-finite-index
    reason: "Exercise 15 only: some multiple ky with 1 ≤ k ≤ n lies in a subgroup of index n."
  - id: grp.actions.coset-action
    reason: "Exercise 16(a) only, from another cluster: left multiplication permutes the left cosets of a subgroup."
techniques: [tech.bound-the-index-of-an-intersection, tech.turn-coset-equality-into-membership, tech.check-well-definedness, tech.compare-sizes-to-force-equality, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.combine-all-conjugates, tech.act-on-cosets, tech.pin-down-a-map-by-generator-images]
connections:
  - from: grp.cosets.poincare
    rel: uses
    to: grp.cosets.index-multiplicative
    reason: "Proof A writes [G : H ∩ K] = [G:H][H : H ∩ K] by the tower law and bounds the second factor by [G:K]."
  - from: grp.cosets.index-of-intersection
    rel: same-idea-as
    to: grp.cosets.product-formula
    reason: "Both rest on the rule h(H ∩ K) ↦ hK, which matches the left cosets of H ∩ K in H with the left cosets of K inside the product set HK; the product formula counts elements with it, this lesson counts cosets."
  - from: grp.cosets.index-of-intersection-equality
    rel: generalises
    to: grp.cosets.factorisation-criterion
    reason: "For a finite group, [G : H ∩ K] = [G:H][G:K] says |G| / |H ∩ K| = |G|^2 / (|H||K|), that is |H||K| = |G||H ∩ K|, so the equality criterion becomes the factorisation criterion; the equality criterion needs only finite indices."
  - from: grp.cosets.index-of-intersection-equality
    rel: same-idea-as
    to: grp.products.crt
    reason: "In Z with H = mZ and K = nZ the map g(H ∩ K) ↦ (gH, gK) is the map from Z/lcm(m,n) to Z/m × Z/n, and the equality criterion says it is onto exactly when mZ + nZ = Z, that is when gcd(m, n) = 1."
  - from: grp.cosets.core
    rel: uses
    to: grp.cosets.poincare-several-subgroups
    reason: "The core of a subgroup H of index n is the intersection of at most n conjugates of H, each of index n, so it has index at most n^n by the bound for several subgroups (Exercise 14)."
  - from: grp.cosets.false-index-of-intersection-divides-product
    rel: contrasts-with
    to: grp.cosets.index-of-intersection-divides
    reason: "Divisibility holds when HK is a subgroup and fails for two subgroups of order 2 in S_3, whose product set has 4 elements."
checks:
  scripts: [checks/poincare.py]
  attack: {date: 2026-12-04, objections: 19, open: 0, note: "two rounds. Round 1 examined every unit: 15 objections (3 gap, 3 unclear, 9 nit), all fixed. A second attack ran on the units changed in round 1 and those with gap objections: 4 objections (1 gap, 2 unclear, 1 nit), all fixed; no error of mathematics found in either round"}
---

# Intersections of subgroups of finite index

Throughout, $G$ is a group with identity $e$, and $H$ and $K$ are subgroups of $G$. The group $G$ may be infinite; what is assumed finite is always stated, and is usually an index. $G/H$ is the set of left cosets of $H$ (a set, not a group, unless something more is said), and $[G:H]$ is the number of them ([[grp.cosets.index]]). The intersection $H \cap K$ is a subgroup ([[grp.foundations.intersection-of-subgroups]]). Groups of numbers under addition are written additively: the cosets of $4\mathbb{Z}$ in $\mathbb{Z}$ are the sets $a + 4\mathbb{Z}$, and the product set $HK$ becomes the sum $H + K$.

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-4z-6z-and-3z-4z check=attacked,script -->
**Two pairs of subgroups of $\mathbb{Z}$.**

*Case 1: $H = 4\mathbb{Z}$ and $K = 6\mathbb{Z}$.* An integer lies in both exactly when it is a multiple of $12$, so $H \cap K = 12\mathbb{Z}$, with $12$ cosets. Send the coset $r + 12\mathbb{Z}$ to the pair of cosets $(r + 4\mathbb{Z},\ r + 6\mathbb{Z})$; write the pair as (remainder mod $4$, remainder mod $6$).

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| mod 4, mod 6 | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 0, 4 | 1, 5 | 2, 0 | 3, 1 | 0, 2 | 1, 3 | 2, 4 | 3, 5 |

There are $4 \times 6 = 24$ possible pairs, and $12$ of them occur. The pair $(0, 1)$ does not: no integer is a multiple of $4$ and leaves remainder $1$ on division by $6$.

*Case 2: $H = 3\mathbb{Z}$ and $K = 4\mathbb{Z}$.* Again $H \cap K = 12\mathbb{Z}$, and the same rule, now with remainders mod $3$ and mod $4$, gives

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| mod 3, mod 4 | 0, 0 | 1, 1 | 2, 2 | 0, 3 | 1, 0 | 2, 1 | 0, 2 | 1, 3 | 2, 0 | 0, 1 | 1, 2 | 2, 3 |

There are $3 \times 4 = 12$ possible pairs, and all $12$ occur.

**Prompt.** In both cases, do two different cosets of $H \cap K$ ever go to the same pair? Why not, in terms of $H$ and $K$? Which pairs are hit in Case 1, and how could you have predicted from $H$ and $K$ alone that every pair is hit in Case 2? What do the answers say about $[\mathbb{Z} : H \cap K]$ compared with $[\mathbb{Z}:H][\mathbb{Z}:K]$?

<details>
<summary>What the two cases share</summary>

In both tables the twelve pairs are different. The reason is general: if $r$ and $s$ give the same pair then $s - r$ lies in $H$ and in $K$, so in $H \cap K$, and $r$ and $s$ name the same coset of $H \cap K$. So the cosets of $H \cap K$ never outnumber the pairs: $[\mathbb{Z} : H \cap K] \le [\mathbb{Z}:H][\mathbb{Z}:K]$, here $12 \le 24$ and $12 \le 12$.

Which pairs are hit is a question about two cosets meeting. The pair $(a + H,\ b + K)$ is hit when some integer lies in both, that is when $a + h = b + k$ for some $h \in H$ and $k \in K$, that is when $b - a \in H + K$. In Case 1, $H + K = 4\mathbb{Z} + 6\mathbb{Z} = 2\mathbb{Z}$, so exactly the pairs whose two remainders have the same parity are hit: half of them. In Case 2, $H + K = 3\mathbb{Z} + 4\mathbb{Z}$ contains $4 - 3 = 1$, so it is all of $\mathbb{Z}$ and every pair is hit. The bound is an equality exactly when $H + K$ is the whole group. This lesson proves both facts in every group, with $HK$ in place of $H + K$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.cosets.intersection-of-cosets check=attacked -->
**Proposition (intersections of cosets).** Let $a, b \in G$.

1. $a(H \cap K) = aH \cap aK$.
2. Two elements $x, y \in G$ lie in the same left coset of $H \cap K$ if and only if they lie in the same left coset of $H$ and in the same left coset of $K$.
3. $aH \cap bK$ is either empty or a single left coset of $H \cap K$; it is non-empty exactly when $a^{-1} b \in HK$.

Part 2 says that a congruence modulo $H$ and a congruence modulo $K$ together amount to one congruence modulo $H \cap K$. Part 3 says that a pair of such congruences, $x \in aH$ and $x \in bK$, has either no solution or a whole coset of $H \cap K$ of solutions.

<!-- unit: kind=theorem id=grp.cosets.index-of-intersection check=attacked -->
**Theorem (the index of $H \cap K$ in $H$).** The rule $h(H \cap K) \mapsto hK$, for $h \in H$, is a well-defined injective map from $H/(H \cap K)$ to $G/K$. Its image is the set of left cosets of $K$ contained in the product set $HK$. Consequently:

1. $[H : H \cap K] \le [G : K]$, in the sense that there is an injection from the first set of cosets into the second. No finiteness is needed.
2. If $[G:K]$ is finite, then $[H : H \cap K]$ is finite, and $[H : H \cap K] = [G:K]$ if and only if $HK = G$.

<!-- unit: kind=theorem id=grp.cosets.poincare check=attacked -->
**Theorem (Poincaré's inequality).** If $[G:H]$ and $[G:K]$ are finite, then

$$[G : H \cap K] \le [G:H]\,[G:K] .$$

In particular $H \cap K$ has finite index, and the intersection of finitely many subgroups of finite index has finite index.

<!-- unit: kind=theorem id=grp.cosets.index-of-intersection-equality check=attacked -->
**Theorem (when the bound is attained).** Let $[G:H]$ and $[G:K]$ be finite. Then

$$[G : H \cap K] = [G:H]\,[G:K] \iff HK = G \iff KH = G .$$

<!-- unit: kind=theorem id=grp.cosets.index-of-intersection-divides check=attacked -->
**Theorem (divisibility when $HK$ is a subgroup).** Let $[G:H]$ and $[G:K]$ be finite, and suppose that the product set $HK$ is a subgroup of $G$. Then $[G : HK]$ is finite and

$$[G:H]\,[G:K] = [G : H \cap K]\,[G : HK] .$$

In particular $[G : H \cap K]$ divides $[G:H][G:K]$. In $\mathbb{Z}$, with $H = m\mathbb{Z}$ and $K = n\mathbb{Z}$, this is the identity $mn = \mathrm{lcm}(m, n) \cdot \gcd(m, n)$ (see [[grp.cosets.eg-lcm-and-gcd-in-z]]).

<!-- unit: kind=theorem id=grp.cosets.coprime-indices check=attacked -->
**Theorem (coprime indices).** If $[G:H] = m$ and $[G:K] = n$ are finite and $\gcd(m, n) = 1$, then $[G : H \cap K] = mn$ and $G = HK = KH$.

<!-- unit: kind=theorem id=grp.cosets.poincare-several-subgroups check=attacked -->
**Theorem (several subgroups).** Let $H_1, \dots, H_r$ be subgroups of finite index in $G$, and let $D = H_1 \cap \dots \cap H_r$. The rule

$$gD \mapsto (gH_1, \dots, gH_r)$$

is a well-defined injective map from $G/D$ to the set of $r$-tuples of cosets $G/H_1 \times \dots \times G/H_r$. Consequently

$$[G : D] \le [G:H_1] \cdots [G:H_r] ,$$

with equality if and only if the map is onto, that is, if and only if for every choice of $a_1, \dots, a_r \in G$ the cosets $a_1 H_1, \dots, a_r H_r$ have an element in common.

## Proofs

<!-- unit: kind=proof id=grp.cosets.intersection-of-cosets.proof-translate-a-common-point of=grp.cosets.intersection-of-cosets check=attacked -->
**Proof of the proposition on intersections of cosets.**

*Idea.* Membership of a coset is membership of the subgroup after translating back; and two cosets with a common point can both be renamed by that point.

*Part 1.* Let $x \in G$. By [[grp.cosets.coset-equality]], $x \in a(H \cap K)$ if and only if $a^{-1} x \in H \cap K$, that is, if and only if $a^{-1} x \in H$ and $a^{-1} x \in K$, that is, if and only if $x \in aH$ and $x \in aK$.

*Part 2.* By [[grp.cosets.coset-equality]], $x$ and $y$ lie in the same left coset of $H \cap K$ if and only if $x^{-1} y \in H \cap K$. That holds if and only if $x^{-1} y \in H$ and $x^{-1} y \in K$, which by the same criterion says that $x$ and $y$ lie in the same left coset of $H$ and in the same left coset of $K$.

*Part 3.* Suppose $c \in aH \cap bK$. Two left cosets of $H$ with a common element are equal ([[grp.cosets.coset]]), and $c \in cH$, so $aH = cH$; in the same way $bK = cK$. By Part 1, $aH \cap bK = cH \cap cK = c(H \cap K)$, a left coset of $H \cap K$. As for when the intersection is non-empty: an element of $aH \cap bK$ is $ah = bk$ with $h \in H$ and $k \in K$, and then $a^{-1} b = h k^{-1} \in HK$. Conversely, if $a^{-1} b = h k'$ with $h \in H$ and $k' \in K$, then $ah = b k'^{-1}$ lies in $aH$ and in $bK$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.foundations.intersection-of-subgroups]].
*Packaging.* Direct; chains of equivalences.

<!-- unit: kind=proof id=grp.cosets.index-of-intersection.proof-inject-cosets of=grp.cosets.index-of-intersection check=attacked -->
**Proof of the theorem on $[H : H \cap K]$.**

*Idea.* For two elements of $H$, being congruent modulo $K$ is the same as being congruent modulo $H \cap K$, because the element that measures the difference already lies in $H$.

Let $h, h' \in H$. By [[grp.cosets.coset-equality]], applied once in the group $H$ to its subgroup $H \cap K$ and once in $G$ to $K$,

$$h(H \cap K) = h'(H \cap K) \iff h^{-1} h' \in H \cap K \iff h^{-1} h' \in K \iff hK = h'K .$$

The middle step holds because $h^{-1} h'$ lies in $H$ in any case, so it lies in $H \cap K$ exactly when it lies in $K$. Read from left to right, the chain says that the value $hK$ does not depend on which element $h$ of the coset $h(H \cap K)$ is used to name it, so the rule $\varphi(h(H \cap K)) = hK$ is well defined. Read from right to left, it says that $\varphi$ is injective.

*The image.* Every $hK$ with $h \in H$ is contained in $HK$. Conversely, if a coset $gK$ is contained in $HK$, then $g = ge \in HK$, say $g = hk$, and $gK = hkK = hK$ is in the image. So the image is the set of left cosets of $K$ contained in $HK$.

*Statement 1* is the existence of the injection $\varphi$.

*Statement 2.* Let $[G:K] = n$ be finite. An injective map into a set of $n$ elements has a domain of at most $n$ elements, so $[H : H \cap K]$ is finite and at most $n$. An injective map between two finite sets of the same size is onto, and an injective map onto a finite set has a domain of the same size as that set; so $[H : H \cap K] = n$ exactly when $\varphi$ is onto. Finally, $\varphi$ is onto exactly when every left coset of $K$ is contained in $HK$, and since the left cosets of $K$ cover $G$, that happens exactly when $HK = G$. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]].
*Packaging.* Direct: an explicit injection, then a count.

<!-- unit: kind=proof id=grp.cosets.poincare.proof-tower-then-inject of=grp.cosets.poincare check=attacked -->
**Proof A of Poincaré's inequality: the tower law, then the cosets inside $H$.**

*Idea.* Pass from $G$ down to $H$ and then from $H$ down to $H \cap K$. The first step costs $[G:H]$; the second costs the number of cosets of $H \cap K$ inside $H$, which is at most the number of cosets of $K$ in $G$.

By [[grp.cosets.index-of-intersection]], since $[G:K]$ is finite, $[H : H \cap K]$ is finite and at most $[G:K]$. Apply the tower law ([[grp.cosets.index-multiplicative]]) to $H \cap K \le H \le G$, where both $[G:H]$ and $[H : H \cap K]$ are finite:

$$[G : H \cap K] = [G:H]\,[H : H \cap K] \le [G:H]\,[G:K] .$$

So $[G : H \cap K]$ is finite. For finitely many subgroups $H_1, \dots, H_r$ of finite index, argue by induction on $r$: the case $r = 1$ is the hypothesis, and $H_1 \cap \dots \cap H_r = (H_1 \cap \dots \cap H_{r-1}) \cap H_r$ is the intersection of two subgroups of finite index, the first by the induction hypothesis. $\blacksquare$

*Uses.* [[grp.cosets.index-of-intersection]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct; the last sentence is an induction on the number of subgroups.

<!-- unit: kind=proof id=grp.cosets.poincare.proof-inject-into-pairs-of-cosets of=grp.cosets.poincare check=attacked -->
**Proof B of Poincaré's inequality: a coset of $H \cap K$ is fixed by a pair of cosets.**

*Idea.* Send each coset of $H \cap K$ to the coset of $H$ and the coset of $K$ that contain it. Different cosets go to different pairs, so there are at most as many cosets of $H \cap K$ as pairs.

Define $\psi$ from $G/(H \cap K)$ to the set of pairs $G/H \times G/K$ by $\psi(g(H \cap K)) = (gH, gK)$. By Part 2 of [[grp.cosets.intersection-of-cosets]], $g(H \cap K) = g'(H \cap K)$ if and only if $gH = g'H$ and $gK = g'K$. The forward direction says that $\psi$ is well defined; the backward direction says that $\psi$ is injective. The set of pairs has $[G:H][G:K]$ elements, so $[G : H \cap K] \le [G:H][G:K]$. For finitely many subgroups the same argument, with tuples in place of pairs, is the proof of [[grp.cosets.poincare-several-subgroups]] below. $\blacksquare$

*Uses.* [[grp.cosets.intersection-of-cosets]].
*Packaging.* Direct: an explicit injection.

**Comparing the two proofs.** Both rest on the same fact: two elements are congruent modulo $H \cap K$ exactly when they are congruent modulo $H$ and modulo $K$. Proof A uses it only for elements of $H$, and so is Proof B read one fibre at a time: the cosets of $H \cap K$ that lie inside $H$ are those that $\psi$ sends to a pair with first entry $H$. They differ in what they need and what they give.

- Proof A needs the tower law. In return it says exactly how much is lost: $[G:H][G:K] - [G : H \cap K] = [G:H]\,([G:K] - [H : H \cap K])$, which is $[G:H]$ times the number of cosets of $K$ not contained in $HK$. The equality criterion and the divisibility theorem fall out of it (Proof A of [[grp.cosets.index-of-intersection-equality]], and [[grp.cosets.index-of-intersection-divides.proof-two-towers]]).
- Proof B needs nothing beyond the description of cosets of $H \cap K$. It treats $H$ and $K$ alike, it gives an injection with no finiteness assumed at all, and it carries over at once to any finite number of subgroups. Its image is the set of pairs of congruences that have a common solution, which is what the equality criterion is about (Proof B of [[grp.cosets.index-of-intersection-equality]]). It is the move recorded as [[tech.bound-the-index-of-an-intersection]].

<!-- unit: kind=proof id=grp.cosets.index-of-intersection-equality.proof-tower of=grp.cosets.index-of-intersection-equality check=attacked -->
**Proof A of the equality criterion: compare the second factor of the tower.**

*Idea.* In Proof A of Poincaré's inequality the only loss is in the second factor, and that factor is compared with $[G:K]$ by a theorem that also says when the two are equal.

By the tower law ([[grp.cosets.index-multiplicative]]), $[G : H \cap K] = [G:H]\,[H : H \cap K]$, all three numbers being finite by [[grp.cosets.index-of-intersection]]. Since $[G:H]$ is a positive whole number, $[G:H]\,[H : H \cap K] = [G:H]\,[G:K]$ holds if and only if $[H : H \cap K] = [G:K]$, and by statement 2 of [[grp.cosets.index-of-intersection]] that holds if and only if $HK = G$.

For the second equivalence: the set of inverses of the elements of $HK$ is $KH$, because $(hk)^{-1} = k^{-1} h^{-1}$ and $h, k$ range over the subgroups $H, K$ exactly when $h^{-1}, k^{-1}$ do. The set of inverses of the elements of $G$ is $G$. So $HK = G$ if and only if $KH = G$. $\blacksquare$

*Uses.* [[grp.cosets.index-multiplicative]], [[grp.cosets.index-of-intersection]].
*Packaging.* Direct; a chain of equivalences.

<!-- unit: kind=proof id=grp.cosets.index-of-intersection-equality.proof-onto-pairs of=grp.cosets.index-of-intersection-equality check=attacked -->
**Proof B of the equality criterion: every pair of congruences has a solution.**

*Idea.* The injection $\psi$ of Proof B of Poincaré's inequality is a bijection exactly when every coset of $H$ meets every coset of $K$; and when two cosets meet is known.

Let $\psi(g(H \cap K)) = (gH, gK)$, injective by Proof B of [[grp.cosets.poincare]]. Its target has $[G:H][G:K]$ elements, a finite number. An injective map into a finite set has a domain as large as the target exactly when it is onto, so equality holds if and only if $\psi$ is onto.

The pair $(aH, bK)$ is in the image if and only if some $g$ has $gH = aH$ and $gK = bK$, that is (since $gH = aH$ exactly when $g \in aH$), if and only if $aH \cap bK$ is non-empty. By Part 3 of [[grp.cosets.intersection-of-cosets]] that holds if and only if $a^{-1} b \in HK$. So $\psi$ is onto if and only if $a^{-1} b \in HK$ for all $a, b \in G$. Taking $a = e$ shows that this requires every $b$ to lie in $HK$; conversely, if $HK = G$ there is nothing to check. So $\psi$ is onto if and only if $HK = G$. The equivalence with $KH = G$ is shown at the end of Proof A. $\blacksquare$

*Uses.* [[grp.cosets.poincare]] (Proof B), [[grp.cosets.intersection-of-cosets]].
*Packaging.* Direct.

**Comparing the two proofs of the equality criterion.** Proof A finds the condition inside $H$: the cosets of $K$ that $H$ reaches must be all of them. Proof B finds it in the pairs: every congruence modulo $H$ must be compatible with every congruence modulo $K$. Proof A extends, when $HK$ is a subgroup, to the divisibility theorem [[grp.cosets.index-of-intersection-divides]], which says by how much the bound fails; when $HK$ is not a subgroup there is no such divisibility ([[grp.cosets.false-index-of-intersection-divides-product]]). Proof B extends to any number of subgroups, where it becomes the tuple map of Proof A of [[grp.cosets.poincare-several-subgroups]] and so is the source of the symmetric condition in Exercise 13(a); the ordered condition of Exercise 11 comes from the route of Proof A of the equality criterion, applied twice, which is the induction proof (Proof B) of [[grp.cosets.poincare-several-subgroups]] followed through for equality. The labels A and B are local to each theorem: the tuple-map proof is Proof B here and Proof A there. In $\mathbb{Z}$, Proof B is the familiar statement that two congruences $x \equiv a \pmod m$ and $x \equiv b \pmod n$ can always be solved together exactly when $\gcd(m, n) = 1$.

<!-- unit: kind=proof id=grp.cosets.index-of-intersection-divides.proof-two-towers of=grp.cosets.index-of-intersection-divides check=attacked -->
**Proof of the divisibility theorem: two towers through $HK$.**

*Idea.* When $HK$ is a subgroup, the number of cosets of $K$ inside $HK$ is an index, $[HK : K]$, and it appears in a tower from $K$ up to $G$ as well as in the tower from $H \cap K$ up to $G$.

Write $L = HK$, a subgroup by hypothesis, with $K \le L \le G$. By the tower law ([[grp.cosets.index-multiplicative]]), $[G:K] = [G:L]\,[L:K]$; since the left side is finite, so are $[G:L]$ and $[L:K]$.

Inside the group $L$, the sets $H$ and $K$ are subgroups whose product set is $HK = L$, and $[L:K]$ is finite. So statement 2 of [[grp.cosets.index-of-intersection]], applied with $L$ in place of $G$, gives $[H : H \cap K] = [L : K]$. The tower law for $H \cap K \le H \le G$ then gives

$$[G : H \cap K] = [G:H]\,[H : H \cap K] = [G:H]\,[L:K] .$$

Multiply both sides by $[G:L]$ and use $[L:K]\,[G:L] = [G:K]$:

$$[G : H \cap K]\,[G : L] = [G:H]\,[G:K] .$$

So $[G : H \cap K]$ divides $[G:H][G:K]$, with quotient $[G : HK]$. $\blacksquare$

*Uses.* [[grp.cosets.index-multiplicative]], [[grp.cosets.index-of-intersection]].
*Packaging.* Direct.

The hypothesis that $HK$ is a subgroup is used once, to give the number of cosets of $K$ inside $HK$ a place in a tower. Without it the number $[G:H][G:K] / [G : H \cap K] = [G:K] / [H : H \cap K]$ need not be a whole number: see [[grp.cosets.false-index-of-intersection-divides-product]].

<!-- unit: kind=proof id=grp.cosets.coprime-indices.proof-both-indices-divide of=grp.cosets.coprime-indices check=attacked -->
**Proof of the theorem on coprime indices.**

*Idea.* The index of $H \cap K$ is a multiple of $m$ and of $n$, so of $mn$, and it is at most $mn$.

By Poincaré's inequality ([[grp.cosets.poincare]]), $N = [G : H \cap K]$ is finite and $N \le mn$. By the tower law ([[grp.cosets.index-multiplicative]]) for $H \cap K \le H \le G$, $N = m\,[H : H \cap K]$, so $m$ divides $N$; by the tower law for $H \cap K \le K \le G$, $n$ divides $N$. Write $N = mt$. Then $n$ divides $mt$ and $\gcd(m, n) = 1$, so $n$ divides $t$ (Euclid's lemma), and $mn$ divides $N$. A positive multiple of $mn$ that is at most $mn$ equals $mn$. So $N = mn = [G:H][G:K]$, and by [[grp.cosets.index-of-intersection-equality]], $G = HK = KH$. $\blacksquare$

*Uses.* [[grp.cosets.poincare]], [[grp.cosets.index-multiplicative]], [[grp.cosets.index-of-intersection-equality]].
*Packaging.* Direct: a number squeezed between a divisibility from below and a bound from above.

A variant counts inside $H$ instead: with $t = [H : H \cap K]$, the number $mt$ is a multiple of $n$, since $mt = [G : H \cap K] = n\,[K : H \cap K]$ by the two towers, so $n$ divides $t$, while $t \le n$ by [[grp.cosets.index-of-intersection]]; so $t = n$ and $HK = G$. It is the same idea in a different order, not a second idea. No proof by a different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.cosets.poincare-several-subgroups.proof-inject-into-tuples of=grp.cosets.poincare-several-subgroups check=attacked -->
**Proof A of the theorem on several subgroups: tuples of cosets.**

*Idea.* Proof B of Poincaré's inequality, with $r$ subgroups in place of two.

Let $g, g' \in G$. By [[grp.cosets.coset-equality]], $gD = g'D$ if and only if $g^{-1} g' \in D$, that is, if and only if $g^{-1} g' \in H_i$ for every $i$, that is, if and only if $gH_i = g'H_i$ for every $i$. The forward direction says the map is well defined and the backward direction says it is injective. The set of tuples has $[G:H_1] \cdots [G:H_r]$ elements, a finite number, which gives the bound. An injective map into a finite set has a domain as large as the target exactly when it is onto. The tuple $(a_1 H_1, \dots, a_r H_r)$ is in the image if and only if some $g$ has $gH_i = a_i H_i$ for every $i$, that is, $g \in a_i H_i$ for every $i$. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]].
*Packaging.* Direct: an explicit injection.

<!-- unit: kind=proof id=grp.cosets.poincare-several-subgroups.proof-induct-on-the-number of=grp.cosets.poincare-several-subgroups check=attacked -->
**Proof B of the bound for several subgroups: induction on $r$.**

*Idea.* Add one subgroup at a time and use the case of two subgroups at each step.

The case $r = 1$ is an equality. For $r \ge 2$ put $D' = H_1 \cap \dots \cap H_{r-1}$, which by the induction hypothesis has finite index at most $[G:H_1] \cdots [G:H_{r-1}]$. Then $D = D' \cap H_r$, and Poincaré's inequality ([[grp.cosets.poincare]]) gives $[G:D] \le [G:D']\,[G:H_r] \le [G:H_1] \cdots [G:H_r]$. $\blacksquare$

*Uses.* [[grp.cosets.poincare]].
*Packaging.* Induction on the number $r$ of subgroups.

**Comparing the two proofs.** Proof B gives the bound only. Proof A also gives the criterion for equality, in a form that treats the $r$ subgroups alike. Proof B, followed through with the equality criterion for two subgroups at each step, gives a criterion of a different shape, one that depends on the order in which the subgroups are taken; Exercises 11 and 13 work this out for three subgroups and show why the two shapes agree.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-lcm-and-gcd-in-z check=attacked,script -->
**Example (subgroups of $\mathbb{Z}$).** For positive integers $m$ and $n$, $m\mathbb{Z} \cap n\mathbb{Z} = \mathrm{lcm}(m, n)\mathbb{Z}$ and $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]). So

$$[\mathbb{Z} : m\mathbb{Z} \cap n\mathbb{Z}] = \mathrm{lcm}(m, n) \le mn ,$$

with equality exactly when $\gcd(m, n) = 1$, that is, exactly when $m\mathbb{Z} + n\mathbb{Z} = \mathbb{Z}$, as [[grp.cosets.index-of-intersection-equality]] predicts. In an abelian group every product set of two subgroups is a subgroup, so [[grp.cosets.index-of-intersection-divides]] applies to every pair and reads $mn = \mathrm{lcm}(m, n) \cdot \gcd(m, n)$. For $m = 4$ and $n = 6$: $24 = 12 \times 2$.

<!-- unit: kind=example id=grp.cosets.eg-s4-dihedral-meets-others check=attacked,script -->
**Example (a dihedral subgroup of $S_4$ and two others).** Let $D$ be the subgroup of $S_4$ generated by $(1\,2\,3\,4)$ and $(1\,3)$: the eight symmetries of a square with corners $1, 2, 3, 4$ in order,

$$D = \lbrace e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2),\ (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \rbrace ,$$

of index $3$.

- With $A_4$, of index $2$: the even elements of $D$ are $e$, $(1\,3)(2\,4)$, $(1\,2)(3\,4)$ and $(1\,4)(2\,3)$, so $D \cap A_4 = V_4$, of index $6 = 3 \times 2$.
- With the stabiliser $T$ of the point $4$, the six permutations of $1, 2, 3$, of index $4$: the elements of $D$ fixing $4$ are $e$ and $(1\,3)$, so $D \cap T$ has order $2$ and index $12 = 3 \times 4$.

In both cases the indices are coprime and the bound is attained, as [[grp.cosets.coprime-indices]] says it must be, and so $S_4 = D A_4 = D T$.

<!-- unit: kind=example id=grp.cosets.eg-simultaneous-congruences check=attacked,script -->
**Example (simultaneous congruences).** The integers $x$ with $x \equiv 1 \pmod 4$ and $x \equiv 3 \pmod 6$ form the set $(1 + 4\mathbb{Z}) \cap (3 + 6\mathbb{Z})$. By Part 3 of [[grp.cosets.intersection-of-cosets]] it is non-empty, since $3 - 1 = 2 \in 4\mathbb{Z} + 6\mathbb{Z} = 2\mathbb{Z}$, and it is a single coset of $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$. The number $9$ lies in it ($9 = 1 + 8 = 3 + 6$), so the solutions are exactly $9 + 12\mathbb{Z}$. By contrast, $x \equiv 1 \pmod 4$ and $x \equiv 2 \pmod 6$ have no common solution, since $2 - 1 = 1 \notin 2\mathbb{Z}$: the first forces $x$ odd and the second forces $x$ even.

<!-- unit: kind=false-statement id=grp.cosets.false-index-of-intersection-is-product check=attacked,script -->
**False: "$[G : H \cap K] = [G:H][G:K]$ for any two subgroups of finite index."**

*Why it is tempting.* It holds whenever the indices are coprime, and the first examples one meets in $\mathbb{Z}$ often have coprime indices.

*Witness.* $H = K = 2\mathbb{Z}$ in $\mathbb{Z}$: $[\mathbb{Z} : H \cap K] = 2$ and $[\mathbb{Z}:H][\mathbb{Z}:K] = 4$. A witness with $H \ne K$ is $4\mathbb{Z}$ and $6\mathbb{Z}$: $12 < 24$, as in the pair at the start.

*Where the argument fails.* The argument behind it counts pairs of cosets, and the map $\psi$ of Proof B of [[grp.cosets.poincare]] is injective but need not be onto. By [[grp.cosets.index-of-intersection-equality]] it is onto exactly when $HK = G$; here $H + K = H \ne \mathbb{Z}$.

<!-- unit: kind=false-statement id=grp.cosets.false-index-of-intersection-is-lcm check=attacked,script -->
**False: "$[G : H \cap K] = \mathrm{lcm}([G:H], [G:K])$ for any two subgroups of finite index."**

*Why it is tempting.* It is exactly right in $\mathbb{Z}$ ([[grp.cosets.eg-lcm-and-gcd-in-z]]), and the left side is always a multiple of the right side, because both $[G:H]$ and $[G:K]$ divide $[G : H \cap K]$ by the tower law.

*Witness.* In $S_3$, let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. Then $H \cap K = \lbrace e \rbrace$ has index $6$, while $\mathrm{lcm}(3, 3) = 3$.

*Where the argument fails.* In $\mathbb{Z}$ the least common multiple comes out of the divisibility theorem [[grp.cosets.index-of-intersection-divides]]: $[\mathbb{Z} : m\mathbb{Z} \cap n\mathbb{Z}] = mn / [\mathbb{Z} : m\mathbb{Z} + n\mathbb{Z}]$, and $[\mathbb{Z} : m\mathbb{Z} + n\mathbb{Z}] = \gcd(m, n)$. That theorem needs $HK$ to be a subgroup, and here $HK = \lbrace e, (1\,2), (1\,3), (1\,2)(1\,3) \rbrace$ has four elements, so it is not a subgroup of a group of order $6$. Even where $HK$ is a subgroup, $[G : HK]$ need not be $\gcd([G:H], [G:K])$: in $V_4$ with two different subgroups of order $2$, $HK = V_4$ and $[V_4 : H \cap K] = 4 \ne \mathrm{lcm}(2, 2)$.

<!-- unit: kind=false-statement id=grp.cosets.false-index-of-intersection-divides-product check=attacked,script -->
**False: "$[G : H \cap K]$ divides $[G:H][G:K]$ for any two subgroups of finite index."**

*Why it is tempting.* It holds in every abelian group, and whenever $HK$ is a subgroup ([[grp.cosets.index-of-intersection-divides]]); and indices of subgroups usually divide things.

*Witness.* The same two subgroups of $S_3$: $[S_3 : H \cap K] = 6$ and $[S_3:H][S_3:K] = 9$. No abelian group is a witness, by [[grp.cosets.index-of-intersection-divides]].

*Where the argument fails.* The proof of [[grp.cosets.index-of-intersection-divides]] turns $[H : H \cap K]$, the number of cosets of $K$ inside $HK$, into the index $[HK : K]$ of a subgroup, and divides $[G:K]$ by it. Here $HK$ is a set of $4$ elements made of $2$ cosets of $K$, and $2$ does not divide $[S_3 : K] = 3$. Exercise 7 is this argument, with the wrong step to be found.

<!-- unit: kind=false-statement id=grp.cosets.false-infinite-intersection-finite-index check=attacked,script -->
**False: "the intersection of any family of subgroups of finite index has finite index."**

*Why it is tempting.* It holds for every finite family, by [[grp.cosets.poincare]], and the proof seems to have nothing to do with the number of subgroups.

*Witness.* In $\mathbb{Z}$, every $n\mathbb{Z}$ with $n \ge 1$ has finite index $n$, and the only integer divisible by every $n \ge 1$ is $0$ (a non-zero $x$ is not divisible by $|x| + 1$). So the intersection is $\lbrace 0 \rbrace$, of infinite index.

*Where the argument fails.* The induction at the end of Proof A of [[grp.cosets.poincare]] (and Proof B of [[grp.cosets.poincare-several-subgroups]]) reaches every finite number of subgroups and no further. In the tuple map of Proof A of [[grp.cosets.poincare-several-subgroups]] the target becomes a product of infinitely many sets of cosets, infinitely many of which have more than one element; that product is an infinite set, so the injection into it bounds nothing.

<!-- unit: kind=false-statement id=grp.cosets.false-equality-criterion-infinite-index check=attacked -->
**False: "if $[G : H \cap K] = [G:H][G:K]$ as cardinals, then $HK = G$" (the hypothesis that the indices are finite, dropped).**

*Why it is tempting.* The equality criterion mentions no finiteness in its conclusion, and Proof B of Poincaré's inequality gives an injection with no finiteness at all.

*Witness.* $G = \mathbb{Z}$ and $H = K = \lbrace 0 \rbrace$. Then $H \cap K = \lbrace 0 \rbrace$, and $G/\lbrace 0 \rbrace$ is in bijection with $\mathbb{Z}$, which is countably infinite; the set of pairs $\mathbb{Z} \times \mathbb{Z}$ is countably infinite too, so $[G : H \cap K] = [G:H][G:K]$ as cardinals. But $H + K = \lbrace 0 \rbrace \ne \mathbb{Z}$.

*Where the argument fails.* Both proofs of [[grp.cosets.index-of-intersection-equality]] use that an injective map between two finite sets of the same size is onto. For infinite sets this fails: here $\psi$ is the map $n \mapsto (n, n)$ from $\mathbb{Z}$ to $\mathbb{Z} \times \mathbb{Z}$, injective, between sets of the same cardinality, and not onto.

<!-- unit: kind=false-statement id=grp.cosets.false-converse-of-coprime-indices check=attacked,script -->
**False: "if $G = HK$ with $[G:H]$ and $[G:K]$ finite, then $[G:H]$ and $[G:K]$ are coprime."**

*Why it is tempting.* It is the converse of [[grp.cosets.coprime-indices]], and in $\mathbb{Z}$ it is true: $m\mathbb{Z} + n\mathbb{Z} = \mathbb{Z}$ exactly when $\gcd(m, n) = 1$.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ with $H = \lbrace e, a \rbrace$ and $K = \lbrace e, b \rbrace$. Then $HK = \lbrace e, a, b, ab \rbrace = V_4$, and both indices are $2$.

*Where the argument fails.* Coprimality was used only to force $[G : H \cap K]$ up to $[G:H][G:K]$. The equality can hold for other reasons, here because $H \cap K$ is trivial and $|H||K| = |G|$. In $\mathbb{Z}$ the converse holds because $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$, a fact about $\mathbb{Z}$ and not about indices.

<!-- unit: kind=false-statement id=grp.cosets.false-pairwise-products-give-three-subgroup-divisibility check=attacked,script -->
**False: "if $A$, $B$, $C$ have finite index and the three product sets $AB$, $BC$, $CA$ are subgroups, then $[G : A \cap B \cap C]$ divides $[G:A][G:B][G:C]$."**

*Why it is tempting.* For two subgroups, $HK$ being a subgroup is exactly what gives divisibility, so it is natural to ask the same of each pair.

*Witness.* Let $G = S_3 \times S_3$, the pairs $(\sigma, \tau)$ of elements of $S_3$ multiplied entry by entry ([[grp.products.direct-product]]), of order $36$. Let

$$A = S_3 \times \lbrace e, (1\,2) \rbrace, \qquad B = \lbrace (\sigma, \sigma) : \sigma \in S_3 \rbrace, \qquad C = \lbrace e, (1\,3) \rbrace \times S_3 ,$$

of orders $12$, $6$, $12$ and indices $3$, $6$, $3$. Then $A \cap B = \lbrace (e, e), ((1\,2), (1\,2)) \rbrace$, $B \cap C = \lbrace (e, e), ((1\,3), (1\,3)) \rbrace$ and $A \cap C = \lbrace e, (1\,3) \rbrace \times \lbrace e, (1\,2) \rbrace$, of order $4$. By the product formula ([[grp.cosets.product-formula]]) the three product sets have $12 \cdot 6 / 2 = 36$, $6 \cdot 12 / 2 = 36$ and $12 \cdot 12 / 4 = 36$ elements, so $AB = BC = CA = G$, and each is a subgroup. But $((1\,2), (1\,2)) \notin C$, because its first entry is not in $\lbrace e, (1\,3) \rbrace$; so $A \cap B \cap C$ is trivial, of index $36$, and $36$ does not divide $3 \cdot 6 \cdot 3 = 54$.

*Where the argument fails.* The three-subgroup argument (Exercise 12) applies the two-subgroup theorem to $A$ and $B$, and then to $A \cap B$ and $C$. The second step needs $(A \cap B)C$ to be a subgroup, and nothing about the three pairwise products controls it. Here $(A \cap B)C$ has $2 \cdot 12 / 1 = 24$ elements, and $24$ does not divide $36$, so by Lagrange's theorem ([[grp.cosets.lagrange]]) it is not a subgroup.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.poincare.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Find $[\mathbb{Z} : 6\mathbb{Z} \cap 10\mathbb{Z}]$ and $[\mathbb{Z} : 6\mathbb{Z} \cap 35\mathbb{Z}]$, compare each with the product of the two indices, and find $6\mathbb{Z} + 10\mathbb{Z}$ and $6\mathbb{Z} + 35\mathbb{Z}$.

(b) A group $G$ of order $30$ has a subgroup $H$ of order $10$ and a subgroup $K$ of order $6$. Find $|H \cap K|$ and the number of elements of the product set $HK$.

<details>
<summary>Solution</summary>

**Answer.** (a) $30$, against $60$, with $6\mathbb{Z} + 10\mathbb{Z} = 2\mathbb{Z}$; and $210$, equal to $6 \times 35$, with $6\mathbb{Z} + 35\mathbb{Z} = \mathbb{Z}$. (b) $|H \cap K| = 2$ and $HK = G$, with $30$ elements.

(a) An integer lies in $6\mathbb{Z} \cap 10\mathbb{Z}$ exactly when it is a multiple of $\mathrm{lcm}(6, 10) = 30$, so the index is $30 < 60$. The sum $6\mathbb{Z} + 10\mathbb{Z}$ is $\gcd(6, 10)\mathbb{Z} = 2\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]), not all of $\mathbb{Z}$, which is why the bound is not attained. Likewise $6\mathbb{Z} \cap 35\mathbb{Z} = 210\mathbb{Z}$, since $\mathrm{lcm}(6, 35) = 210$, and $6\mathbb{Z} + 35\mathbb{Z} = \mathbb{Z}$ since $\gcd(6, 35) = 1$; the bound $6 \times 35 = 210$ is attained.

(b) By Lagrange's theorem $[G:H] = 30/10 = 3$ and $[G:K] = 30/6 = 5$, which are coprime. By [[grp.cosets.coprime-indices]], $[G : H \cap K] = 15$ and $G = HK$. So $|H \cap K| = 30/15 = 2$ and $|HK| = 30$. Such subgroups exist: in the dihedral group $D_{15}$, with a rotation $r$ of order $15$ and a reflection $s$, the subgroup generated by $r^3$ and $s$ has order $10$, the one generated by $r^5$ and $s$ has order $6$, and they meet in $\lbrace e, s \rbrace$.

**Techniques.** [[tech.bound-the-index-of-an-intersection]], in (b): two subgroups of coprime index meet in a subgroup whose index is the product.

**Where else.** [[grp.cosets.eg-s4-dihedral-meets-others]]; Hall subgroups of coprime index in [[grp.solvable.hall-existence]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $S_4$ let $T$ be the stabiliser of the point $4$ (the six permutations of $1, 2, 3$), $R$ the subgroup generated by $(1\,2\,3\,4)$, $D$ the subgroup generated by $(1\,2\,3\,4)$ and $(1\,3)$, and $D'$ the subgroup generated by $(1\,2\,4\,3)$ and $(1\,4)$. For each of the pairs

(a) $A_4$ and $T$, (b) $R$ and $T$, (c) $D$ and $D'$, (d) $R$ and $A_4$,

find the index of the intersection, compare it with the product of the two indices, and say whether the product set of the two subgroups is $S_4$.

<details>
<summary>Solution</summary>

**Answer.**

| Pair | Indices | Intersection | Its index | Product of indices | Product set is $S_4$ |
|---|---|---|---|---|---|
| (a) $A_4$, $T$ | 2, 4 | $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ | 8 | 8 | yes |
| (b) $R$, $T$ | 6, 4 | $\lbrace e \rbrace$ | 24 | 24 | yes |
| (c) $D$, $D'$ | 3, 3 | $V_4$ | 6 | 9 | no |
| (d) $R$, $A_4$ | 6, 2 | $\lbrace e, (1\,3)(2\,4) \rbrace$ | 12 | 12 | yes |

Here $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, and the indices are $24$ divided by the orders $|A_4| = 12$, $|T| = 6$, $|R| = 4$, $|D| = |D'| = 8$.

(a) The even permutations fixing $4$ are $e$ and the two $3$-cycles on $1, 2, 3$.

(b) $R = \lbrace e, (1\,2\,3\,4), (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$, and only $e$ fixes $4$.

(c) $D$ is listed in [[grp.cosets.eg-s4-dihedral-meets-others]]. $D'$ is the group of symmetries of a square with corners $1, 2, 4, 3$ in order: $e$, $(1\,2\,4\,3)$, $(1\,4)(2\,3)$, $(1\,3\,4\,2)$, the diagonal reflections $(1\,4)$ and $(2\,3)$, and the edge reflections $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$. The common elements are the four elements of $V_4$.

(d) The even elements of $R$ are $e$ and $(1\,3)(2\,4)$.

In (a), (b) and (d) the bound is attained, so the product set is $S_4$ by [[grp.cosets.index-of-intersection-equality]]. In (c) it is not, so $DD' \ne S_4$; by the product formula $DD'$ has $8 \cdot 8 / 4 = 16$ elements. Note (c): the index $6$ does not divide $9$. Note (d): the bound is attained although the indices $6$ and $2$ are not coprime.

**Techniques.** None from the registry. The intersections are found by listing elements, and the last column is read off from the equality criterion.

**Where else.** The factorisation in (b) is the case $n = 4$ of $S_n$ as the product of a point stabiliser and the subgroup generated by an $n$-cycle, from the lesson on product sets ([[grp.cosets.factorisation-criterion]]); (c) is a second witness for [[grp.cosets.false-index-of-intersection-divides-product]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In $G = \mathbb{Z} \times \mathbb{Z}$ under addition let

$$H = \lbrace (x, y) : x \text{ even} \rbrace, \qquad K = \lbrace (x, y) : y \text{ even} \rbrace, \qquad L = \lbrace (x, y) : x + y \text{ even} \rbrace .$$

(a) Find the indices of $H$, $K$, $L$, of the three intersections of two of them, and of $H \cap K \cap L$.
(b) For which of the four intersections is the index the product of the indices of the subgroups intersected?
(c) Find $(H \cap K) + L$.

<details>
<summary>Solution</summary>

**Answer.** (a) $2$, $2$, $2$; $4$, $4$, $4$; and $4$. (b) For each of the three intersections of two subgroups, and not for the intersection of all three ($4 < 8$). (c) $L$.

(a) Each of $H$, $K$, $L$ is defined by the parity of one integer-valued expression ($x$, $y$, $x + y$) that respects addition and takes an odd value somewhere (at $(1, 0)$, $(0, 1)$, $(1, 0)$ respectively), so it has two cosets: the elements where the expression is even and those where it is odd. Let $E = \lbrace (x, y) : x, y \text{ both even} \rbrace$. Then $H \cap K = E$ by definition; $H \cap L = E$, because if $x$ and $x + y$ are even then so is $y$; and $K \cap L = E$ in the same way. The cosets of $E$ are determined by the parities of $x$ and $y$, so there are four: $E$, $(1, 0) + E$, $(0, 1) + E$, $(1, 1) + E$. Finally $H \cap K \cap L = E \cap L = E$, since $E \subseteq L$; its index is $4$.

(b) Each pairwise intersection has index $4 = 2 \times 2$; the triple intersection has index $4 < 2 \times 2 \times 2$.

(c) $E \subseteq L$, so $E + L = L$, which is not $G$: it does not contain $(1, 0)$.

By the equality criterion, each pairwise sum is all of $G$; for example $(1, 0) = (1, 1) + (0, -1)$ with $(1, 1) \in L$ and $(0, -1) \in H$. So all three pairwise sums are $G$, and still the bound for three subgroups is not attained. Part (c) shows where the obstruction lies.

**Techniques.** None from the registry. The cosets are listed by parities, and the comparison in (b) is read off from the indices.

**Where else.** The same three subgroups, reduced modulo $E$, are the three subgroups of order $2$ in $V_4$ (Exercise 13); the criterion that (c) tests is proved in Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Throughout, $H$ and $K$ are subgroups of $G$. Give a proof or a witness for each.

(a) If $[G:H]$ and $[G:K]$ are finite, then $[G : H \cap K]$ is a multiple of $\mathrm{lcm}([G:H], [G:K])$.
(b) If $G$ is finite, Poincaré's inequality for $H$ and $K$ says the same as $|H \cap K| \ge |H||K| / |G|$.
(c) If $[G:H]$ is finite and $K$ is infinite, then $H \cap K$ is infinite.
(d) If $[G:H] = 4$ and $[G:K] = 6$, then $[G : H \cap K]$ is $12$ or $24$, and both values occur.

<details>
<summary>Solution</summary>

**Answer.** All four are true.

(a) By Poincaré's inequality $[G : H \cap K]$ is finite. The tower law for $H \cap K \le H \le G$ gives $[G : H \cap K] = [G:H]\,[H : H \cap K]$, a multiple of $[G:H]$; in the same way it is a multiple of $[G:K]$. A common multiple of two numbers is a multiple of their least common multiple.

(b) By Lagrange's theorem each index in a finite group is a quotient of orders, so the inequality reads $|G| / |H \cap K| \le (|G| / |H|)(|G| / |K|)$. Multiplying both sides by the positive number $|H||K||H \cap K| / |G|$ turns it into $|H||K| \le |G||H \cap K|$, which is the second inequality multiplied by $|G|$. Each step can be reversed. The second form is [[grp.cosets.intersection-lower-bound]].

(c) Apply [[grp.cosets.index-of-intersection]] with the roles of $H$ and $K$ exchanged: $[K : K \cap H] \le [G:H]$, which is finite. So $K$ is the union of finitely many left cosets of $K \cap H$, each with as many elements as $K \cap H$. If $K \cap H$ were finite, $K$ would be finite.

(d) By (a), $[G : H \cap K]$ is a multiple of $\mathrm{lcm}(4, 6) = 12$, and by Poincaré's inequality it is at most $24$; so it is $12$ or $24$. In $\mathbb{Z}$, $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$ gives $12$. In $\mathbb{Z} \times \mathbb{Z}$, $H = 4\mathbb{Z} \times \mathbb{Z}$ and $K = \mathbb{Z} \times 6\mathbb{Z}$ have indices $4$ and $6$, and $H \cap K = 4\mathbb{Z} \times 6\mathbb{Z}$ has index $24$, its cosets being fixed by a remainder mod $4$ and a remainder mod $6$.

**Techniques.** [[tech.bound-the-index-of-an-intersection]], in (d), together with the lower bound from (a).

**Where else.** The argument of (c), through [[grp.cosets.index-of-intersection]], reappears in Exercise 15; statement (b) is [[grp.cosets.intersection-lower-bound]]; the squeeze in (d) is the proof of [[grp.cosets.coprime-indices]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** For each line, find a group $G$ and subgroups $H$ and $K$ with the stated indices, or show that none exist.

| | $[G:H]$ | $[G:K]$ | $[G : H \cap K]$ |
|---|---|---|---|
| (a) | 3 | 3 | 9 |
| (b) | 2 | 3 | 3 |
| (c) | 2 | 2 | 4 |
| (d) | 3 | 3 | 6 |
| (e) | 2 | 4 | 6 |
| (f) | 3 | 3 | 3, with $H \ne K$ |

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathbb{Z}/3 \times \mathbb{Z}/3$ with $H = \mathbb{Z}/3 \times \lbrace 0 \rbrace$ and $K = \lbrace 0 \rbrace \times \mathbb{Z}/3$. (b) None. (c) $V_4$ with two different subgroups of order $2$. (d) $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. (e) None. (f) None.

(a) $|G| = 9$, $|H| = |K| = 3$, and $H \cap K = \lbrace (0, 0) \rbrace$, of index $9$.

(b) $2$ and $3$ are coprime, so $[G : H \cap K] = 6$ by [[grp.cosets.coprime-indices]].

(c) $H \cap K$ is trivial, of index $4$ in $V_4$.

(d) $H \cap K = \lbrace e \rbrace$, of index $6$ in $S_3$.

(e) By the tower law $[G : H \cap K]$ is a multiple of $[G:K] = 4$, and $6$ is not.

(f) If $[G : H \cap K] = 3 = [G:H]$, the tower law gives $[H : H \cap K] = 1$, so $H = H \cap K \subseteq K$. Then $[G:H] = [G:K]\,[K:H]$ gives $[K:H] = 1$, so $H = K$.

So the index of the intersection of two subgroups of index $3$ can be $3$, $6$ or $9$, every multiple of $3$ up to $9$.

**Techniques.** [[tech.search-the-small-groups-first]], for (a), (c) and (d); [[tech.bound-the-index-of-an-intersection]], for (b).

**Where else.** [[grp.cosets.false-index-of-intersection-divides-product]] is the line (d); [[grp.cosets.false-same-index-isomorphic]] is another false statement whose witness, in $D_4$, turns up in the same search.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Put the lines in order to prove: *if $[G:H] = m$ and $[G:K] = n$ are finite and coprime, then $G = HK$.* Two lines do not belong.

- **A.** By Poincaré's inequality $[G : H \cap K]$ is finite, and by the tower law for $H \cap K \le H \le G$ it equals $m\,[H : H \cap K]$; so $m$ divides $[G : H \cap K]$.
- **B.** In the same way, from the chain through $K$ in place of $H$, $n$ divides $[G : H \cap K]$.
- **C.** Let $H$ and $K$ be subgroups of $G$ with $[G:H] = m$ and $[G:K] = n$ finite and $\gcd(m, n) = 1$.
- **D.** Since $m$ and $n$ are coprime and both divide $[G : H \cap K]$, so does $mn$.
- **E.** By Poincaré's inequality $[G : H \cap K] \le mn$, so the positive multiple $[G : H \cap K]$ of $mn$ equals $mn$.
- **F.** By the equality criterion, $[G : H \cap K] = [G:H][G:K]$ gives $G = HK$.
- **X.** Since $m$ and $n$ are coprime, $H \cap K = \lbrace e \rbrace$.
- **Y.** By Lagrange's theorem $m$ and $n$ divide $|G|$, so $mn$ divides $|G|$.

<details>
<summary>Solution</summary>

**Answer.** C, A, B, D, E, F. Lines X and Y do not belong.

C introduces the objects. A and B give the two divisibilities; A first makes sure that $[G : H \cap K]$ is a finite number, so that dividing it has a meaning, and B refers back to A, so it comes after it. D combines them, which needs both. E needs the divisibility from D and the bound. F applies the equality criterion to the equality from E.

X is false: in $S_4$, the subgroups $D$ of order $8$ and $A_4$ of order $12$ have coprime indices $3$ and $2$ and meet in $V_4$ ([[grp.cosets.eg-s4-dihedral-meets-others]]). Y is a correct deduction when $G$ is finite, but it assumes $G$ finite, which the statement does not, and the proof has no use for $|G|$.

**Techniques.** [[tech.bound-the-index-of-an-intersection]]: the bound of line E, with equality from coprime indices.

**Where else.** [[grp.cosets.coprime-indices]]; [[grp.solvable.hall-existence]], where Hall subgroups of coprime indices are intersected.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** Here is a "proof" that $[G : H \cap K]$ divides $[G:H][G:K]$ whenever both indices are finite. Exactly one step is unjustified: it makes a claim that does not follow from the hypotheses, from known results and from the steps before it, and that claim is false in general. Every other step is a valid deduction from what comes before it. Which step is unjustified, and why?

1. By the tower law for $H \cap K \le H \le G$, $[G : H \cap K] = [G:H]\,[H : H \cap K]$.
2. The rule $h(H \cap K) \mapsto hK$ is a bijection from $H/(H \cap K)$ onto the set of left cosets of $K$ contained in $HK$, so $[H : H \cap K]$ is the number of those cosets.
3. The product set $HK$ is a subgroup of $G$ containing $K$, and the left cosets of $K$ contained in $HK$ are the left cosets of $K$ in that subgroup, so their number is $[HK : K]$.
4. By step 3, $K \le HK \le G$ is a chain of subgroups, and by the tower law for it, $[G:K] = [G : HK]\,[HK : K]$, so $[HK : K]$ divides $[G:K]$.
5. By steps 1 to 4, $[G : H \cap K] = [G:H]\,[HK:K]$, which divides $[G:H][G:K]$.

<details>
<summary>Solution</summary>

**Answer.** Step 3. Its claim that the product set $HK$ is a subgroup follows from nothing before it and is false in general, so the index $[HK : K]$ has no meaning in general. Step 4 is a valid deduction from step 3, and step 5 from steps 1 to 4. In the witness below their claims are false too, but only because they rest on step 3: they are not where the argument goes wrong.

Step 2 is [[grp.cosets.index-of-intersection]], and step 1 is the tower law, so both are right. The conclusion is false: in $S_3$, with $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$, $[S_3 : H \cap K] = 6$ does not divide $9$. Here $HK$ has $4$ elements, two cosets of $K$, and $4$ does not divide $6$, so $HK$ is not a subgroup by Lagrange's theorem. When $HK$ is a subgroup, steps 3 to 5 are correct, and the argument is the proof of [[grp.cosets.index-of-intersection-divides]].

**Techniques.** None from the registry. The flaw is found by asking where the argument treats a product set as a subgroup, and the witness is taken from [[grp.cosets.false-product-is-subgroup]].

**Where else.** [[grp.cosets.false-product-size-divides-means-subgroup]] and [[grp.cosets.product-is-subgroup]] are about the same gap between a product set and a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** The following proves: *if $G = HK$, then every left coset of $H$ meets every left coset of $K$.* One line is missing. Supply it.

1. Let $a, b \in G$. Since $G = HK$, the element $a^{-1} b$ can be written as $hk$ with $h \in H$ and $k \in K$.
2. *(missing)*
3. Then $g \in aH$, because $h \in H$.
4. Also $g = b k^{-1}$, so $g \in bK$, because $k^{-1} \in K$.
5. So $g \in aH \cap bK$, and the two cosets meet.

<details>
<summary>Solution</summary>

**Answer.** Line 2: *Put $g = ah$.*

With that choice line 3 holds by the definition of $aH$. Line 4 holds because $a^{-1} b = hk$ gives $h = a^{-1} b k^{-1}$ on multiplying on the right by $k^{-1}$, and then $ah = a a^{-1} b k^{-1} = b k^{-1}$.

The other order of factors does not work: writing $a^{-1} b = k' h'$ with $k' \in K$ and $h' \in H$ (also possible, since $KH = G$ as well) and putting $g = ak'$ gives $g \in bK$ only if $ak' \in bK$, which there is no reason to expect, and $g \in aH$ only if $k' \in H$. The factor of $a^{-1} b$ that is multiplied onto $a$ must be the one from $H$.

Together with Proof B of [[grp.cosets.index-of-intersection-equality]], the statement shows that $G = HK$ makes the map $g(H \cap K) \mapsto (gH, gK)$ onto, and hence, when the indices are finite, $[G : H \cap K] = [G:H][G:K]$.

**Techniques.** [[tech.turn-coset-equality-into-membership]]: a question about two cosets meeting becomes the membership $a^{-1} b \in HK$.

**Where else.** Part 3 of [[grp.cosets.intersection-of-cosets]]; the solution of simultaneous congruences in [[grp.cosets.eg-simultaneous-congruences]] and Exercise 9.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) Find all integers $x$ with $x \equiv 2 \pmod 9$ and $x \equiv 5 \pmod{12}$.
(b) Find all integers $x$ with $x \equiv 1 \pmod 9$ and $x \equiv 5 \pmod{12}$.
(c) For how many of the twelve residues $b$ modulo $12$ do the congruences $x \equiv 2 \pmod 9$ and $x \equiv b \pmod{12}$ have a common solution?

<details>
<summary>Solution</summary>

**Answer.** (a) The coset $29 + 36\mathbb{Z}$. (b) None. (c) Four: $b = 2, 5, 8, 11$.

The solutions of a pair of congruences form $(a + 9\mathbb{Z}) \cap (b + 12\mathbb{Z})$. By Part 3 of [[grp.cosets.intersection-of-cosets]], written additively, this set is non-empty exactly when $b - a \in 9\mathbb{Z} + 12\mathbb{Z}$, and then it is one coset of $9\mathbb{Z} \cap 12\mathbb{Z}$. By [[grp.foundations.lattice-of-z]], $9\mathbb{Z} + 12\mathbb{Z} = 3\mathbb{Z}$ and $9\mathbb{Z} \cap 12\mathbb{Z} = 36\mathbb{Z}$.

(a) $5 - 2 = 3 \in 3\mathbb{Z}$, so the solutions form one coset of $36\mathbb{Z}$. Running through $5, 17, 29$, the numbers that are $5$ mod $12$ below $36$, the remainders mod $9$ are $5$, $8$, $2$; so $29$ is a solution, and the solutions are $29 + 36\mathbb{Z}$.

(b) $5 - 1 = 4 \notin 3\mathbb{Z}$, so there are none.

(c) A solution exists exactly when $b - 2 \in 3\mathbb{Z}$, that is, $b \equiv 2 \pmod 3$: $b = 2, 5, 8, 11$. So the map $x + 36\mathbb{Z} \mapsto (x + 9\mathbb{Z},\ x + 12\mathbb{Z})$ hits $9 \times 4 = 36$ of the $9 \times 12 = 108$ pairs: as many as there are cosets of $36\mathbb{Z}$, since the map is injective, and a fraction $1/3 = 1/[\mathbb{Z} : 9\mathbb{Z} + 12\mathbb{Z}]$ of all pairs, as [[grp.cosets.index-of-intersection-divides]] predicts.

**Techniques.** None from the registry. The solution applies Part 3 of [[grp.cosets.intersection-of-cosets]] and the description of sums and intersections of subgroups of $\mathbb{Z}$.

**Where else.** [[grp.products.crt]] treats the coprime case as an isomorphism of groups; [[grp.cosets.eg-simultaneous-congruences]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $H$ and $K$ be two different subgroups of index $2$ in a group $G$, which may be infinite.

(a) Show that $HK = G$ and $[G : H \cap K] = 4$.
(b) Show that $H \cap K$ is normal in $G$, and that every element of the group $G/(H \cap K)$ has square equal to the identity.

<details>
<summary>Solution</summary>

(a) First, $H \not\subseteq K$. Otherwise $H \le K \le G$, and the tower law gives $2 = [G:H] = [G:K]\,[K:H] = 2\,[K:H]$, so $[K:H] = 1$ and $H = K$, against the hypothesis. Choose $h \in H$ with $h \notin K$. Then $hK \ne K$, so $K$ and $hK$ are two different left cosets of $K$, and since $[G:K] = 2$ they are all of them. Both lie in $HK$ ($K = eK$ and $hK$, with $e, h \in H$), so $HK \supseteq K \cup hK = G$. By [[grp.cosets.index-of-intersection-equality]], $[G : H \cap K] = 2 \times 2 = 4$.

(b) A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), so $xHx^{-1} = H$ and $xKx^{-1} = K$ for every $x \in G$. If $y \in H \cap K$ then $xyx^{-1}$ lies in $xHx^{-1} = H$ and in $xKx^{-1} = K$; so $x(H \cap K)x^{-1} \subseteq H \cap K$ for every $x$, and $H \cap K$ is normal. So the cosets of $H \cap K$ form a group $G/(H \cap K)$ under $(x(H \cap K))(y(H \cap K)) = xy(H \cap K)$ ([[grp.cosets.quotient-group]]), of order $4$ by (a). A subgroup of index $2$ contains the square of every element ([[grp.cosets.index-two-contains-squares]]), so $g^2 \in H \cap K$ for every $g \in G$, and $(g(H \cap K))^2 = g^2 (H \cap K) = H \cap K$, the identity of the quotient. $\blacksquare$

So the quotient is a group of order $4$ in which every element other than the identity has order $2$, like the Klein four-group [[grp.zoo.v4]].

**Techniques.** [[tech.compare-sizes-to-force-equality]], in (a): two different cosets of $K$ inside $HK$, and only two cosets of $K$ in all, force $HK = G$.

**Where else.** [[grp.cosets.two-subgroups-of-index-two]] continues this: the elements in both subgroups or in neither form a third subgroup of index $2$. [[grp.cosets.coprime-indices]] forces $HK = G$ by a count of the same kind.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $A$, $B$, $C$ be subgroups of finite index in $G$.

(a) Show that $[G : A \cap B \cap C] \le [G:A]\,[G:B]\,[G:C]$.
(b) Show that equality holds if and only if $AB = G$ and $(A \cap B)C = G$.

<details>
<summary>Solution</summary>

Put $D = A \cap B$. By [[grp.cosets.poincare]], $[G:D]$ is finite and $[G:D] \le [G:A][G:B]$. Note $A \cap B \cap C = D \cap C$.

(a) The bound is a case of [[grp.cosets.poincare-several-subgroups]]; here is a proof that uses only results about two subgroups at a time, because it is the one that leads to (b). By [[grp.cosets.index-of-intersection]], applied to $D$ and $C$, $[D : D \cap C] \le [G:C]$. By the tower law for $D \cap C \le D \le G$,

$$[G : D \cap C] = [G:D]\,[D : D \cap C] \le [G:A]\,[G:B]\,[G:C] .$$

(b) Write $x = [G:D]$, $X = [G:A][G:B]$, $y = [D : D \cap C]$ and $Y = [G:C]$: positive whole numbers with $x \le X$ and $y \le Y$, and the claim is that $xy = XY$ exactly when $x = X$ and $y = Y$. If both equalities hold, so does $xy = XY$. If $x < X$ then $xy < Xy \le XY$, since $y \ge 1$; if $y < Y$ then $xy < xY \le XY$, since $x \ge 1$. So $xy = XY$ if and only if $x = X$ and $y = Y$.

By [[grp.cosets.index-of-intersection-equality]], $x = X$ if and only if $AB = G$. By statement 2 of [[grp.cosets.index-of-intersection]], applied to $D$ and $C$ with $[G:C]$ finite, $y = Y$ if and only if $DC = G$. $\blacksquare$

The condition in (b) mentions $A$, $B$ and $C$ unequally, although the equality it characterises does not; Exercise 13 resolves this. Exercise 3 is an instance in which $AB = G$ and $(A \cap B)C \ne G$.

**Techniques.** [[tech.bound-the-index-of-an-intersection]], applied twice, to $A$ and $B$ and to $A \cap B$ and $C$.

**Where else.** [[grp.cosets.poincare-several-subgroups]], Proof B, is the same induction for any number of subgroups; [[grp.cosets.core]] bounds the index of an intersection of many conjugates.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $A$, $B$, $C$ be subgroups of finite index in $G$.

(a) Suppose that the product sets $AB$ and $(A \cap B)C$ are subgroups. Show that

$$[G:A]\,[G:B]\,[G:C] = [G : A \cap B \cap C]\,[G : AB]\,[G : (A \cap B)C] ,$$

so that $[G : A \cap B \cap C]$ divides $[G:A][G:B][G:C]$.

(b) Deduce that the divisibility holds whenever $AB = BA$ and $C$ is normal in $G$.

<details>
<summary>Solution</summary>

(a) Put $D = A \cap B$, of finite index by [[grp.cosets.poincare]]. Since $AB$ is a subgroup, [[grp.cosets.index-of-intersection-divides]] for $A$ and $B$ gives $[G:A][G:B] = [G:D]\,[G:AB]$. Since $DC$ is a subgroup and $[G:D]$, $[G:C]$ are finite, the same theorem for $D$ and $C$ gives $[G:D][G:C] = [G : D \cap C]\,[G : DC]$. Multiply the first equation by $[G:C]$ and substitute the second:

$$[G:A][G:B][G:C] = [G:D][G:C]\,[G:AB] = [G : D \cap C]\,[G:DC]\,[G:AB] .$$

Since $D \cap C = A \cap B \cap C$, this is the identity claimed. All the numbers are positive whole numbers, so $[G : A \cap B \cap C]$ divides the left side.

(b) If $AB = BA$ then $AB$ is a subgroup ([[grp.cosets.product-is-subgroup]]). If $C$ is normal, then for any subgroup $D$ the product set $DC$ is a subgroup ([[grp.cosets.subgroup-times-normal]]); take $D = A \cap B$. So (a) applies. $\blacksquare$

The hypothesis on $(A \cap B)C$ cannot be replaced by one on the three pairwise products: [[grp.cosets.false-pairwise-products-give-three-subgroup-divisibility]] has $AB = BC = CA = G$ and no divisibility.

**Techniques.** None from the registry. The solution applies [[grp.cosets.index-of-intersection-divides]] twice and multiplies the two identities.

**Where else.** The two-subgroup identity in [[grp.cosets.eg-lcm-and-gcd-in-z]]; Exercise 11 has the same two-step shape for the bound.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $A$, $B$, $C$ be subgroups of finite index in $G$. By Exercise 11, $[G : A \cap B \cap C] = [G:A][G:B][G:C]$ if and only if $AB = G$ and $(A \cap B)C = G$.

(a) The equality does not change if $A$, $B$, $C$ are permuted, but the condition seems to. Explain why the condition is unchanged all the same. Find a condition for the equality that treats $A$, $B$, $C$ alike.
(b) Is it enough that $AB$, $BC$ and $CA$ are all equal to $G$?
(c) Now let $G = \mathbb{Z}$ and $A = a\mathbb{Z}$, $B = b\mathbb{Z}$, $C = c\mathbb{Z}$ with $a, b, c$ positive. What does the condition say about $a$, $b$, $c$, and does the answer to (b) change?

<details>
<summary>Solution</summary>

(a) By [[grp.cosets.poincare-several-subgroups]], equality holds if and only if the map $g(A \cap B \cap C) \mapsto (gA, gB, gC)$ is onto, that is, if and only if *every three cosets $xA$, $yB$, $zC$ have a common element*. This condition treats $A$, $B$, $C$ alike. Since "$AB = G$ and $(A \cap B)C = G$" is equivalent to it, so is each of the conditions obtained by permuting the letters, for instance "$AC = G$ and $(A \cap C)B = G$". The asymmetric form comes from the induction proof of [[grp.cosets.poincare-several-subgroups]] (its Proof B, induction on $r$), which adds the subgroups one at a time and, followed through for equality, uses at each step the route of Proof A of [[grp.cosets.index-of-intersection-equality]] (the tower law and statement 2 of [[grp.cosets.index-of-intersection]]); the order of adding was a free choice. The symmetric form comes from the tuple map of Proof A of [[grp.cosets.poincare-several-subgroups]], which is Proof B of the equality criterion with three subgroups in place of two.

The equivalence can also be seen directly. Suppose $AB = G$ and $(A \cap B)C = G$, and let $x, y, z \in G$. By Exercise 8 there is $g \in xA \cap yB$. Since $g$ lies in $xA$ and in $yB$, [[grp.cosets.coset]] gives $xA = gA$ and $yB = gB$, and then Part 1 of [[grp.cosets.intersection-of-cosets]] gives $xA \cap yB = gA \cap gB = g(A \cap B)$. By Part 3 of the same proposition, $g(A \cap B) \cap zC$ is non-empty because $g^{-1} z \in G = (A \cap B)C$. An element of it lies in all three cosets. Conversely, suppose every three cosets $xA$, $yB$, $zC$ have a common element. For any $z \in G$, the cosets $A$, $B$, $zC$ have one, so $(A \cap B) \cap zC$ is non-empty, and Part 3 (with $a = e$, $b = z$ and the subgroups $A \cap B$ and $C$) gives $z \in (A \cap B)C$; so $(A \cap B)C = G$. For any $y \in G$, the cosets $A$, $yB$, $C$ have one, so $A \cap yB$ is non-empty, and Part 3 (with $a = e$, $b = y$) gives $y \in AB$; so $AB = G$.

(b) No. In $V_4 = \lbrace e, a, b, ab \rbrace$ take the three subgroups of order $2$: $A = \lbrace e, a \rbrace$, $B = \lbrace e, b \rbrace$, $C = \lbrace e, ab \rbrace$. Each pairwise product set has $2 \cdot 2 / 1 = 4$ elements, so it is $V_4$. But $A \cap B \cap C = \lbrace e \rbrace$ has index $4$, not $2 \cdot 2 \cdot 2 = 8$. The condition of (a) fails for the cosets $A$, $B$ and $aC = \lbrace a, b \rbrace$, which have no common element ($A \cap B = \lbrace e \rbrace$ and $e \notin aC$). Indeed $(A \cap B)C = C \ne V_4$. The quaternion group gives another instance: its three subgroups of order $4$, generated by $i$, $j$ and $k$, each of index $2$, have pairwise product sets of $4 \cdot 4 / 2 = 8$ elements, all of $Q_8$, and their intersection $\lbrace 1, -1 \rbrace$ has index $4 < 2 \cdot 2 \cdot 2$. Exercise 3 is the same phenomenon in $\mathbb{Z} \times \mathbb{Z}$.

(c) The pairwise conditions say $\gcd(a, b) = \gcd(b, c) = \gcd(c, a) = 1$. Then $A \cap B = \mathrm{lcm}(a, b)\mathbb{Z} = ab\mathbb{Z}$, and $(A \cap B) + C = \gcd(ab, c)\mathbb{Z} = \mathbb{Z}$, because a prime dividing $ab$ and $c$ would divide $a$ and $c$ or $b$ and $c$. Conversely, if the condition holds then by (a) it holds for every order of $A$, $B$, $C$, so $A + B$, $B + C$ and $C + A$ are all $\mathbb{Z}$; directly, $\gcd(\mathrm{lcm}(a, b), c) = 1$ forces $\gcd(a, c) = \gcd(b, c) = 1$, since $a$ and $b$ divide $\mathrm{lcm}(a, b)$, and $A + B = \mathbb{Z}$ is $\gcd(a, b) = 1$. So the condition holds if and only if $a$, $b$, $c$ are pairwise coprime, and in $\mathbb{Z}$ the pairwise conditions are enough: three pairwise coprime moduli allow every three congruences to be solved together. The difference from (b): in $\mathbb{Z}$, $(A \cap B) + C$ is the intersection of $A + C$ and $B + C$, because $\gcd(\mathrm{lcm}(a, b), c) = \mathrm{lcm}(\gcd(a, c), \gcd(b, c))$, so the pairwise conditions control it. In $V_4$ they do not: $(A \cap B)C = C$, while $AC \cap BC = V_4$. This is the failure of distributivity in the lattice of subgroups of $V_4$.

*What else a reader might find.* For $r$ subgroups the same argument shows that equality holds if and only if $(H_1 \cap \dots \cap H_{i-1}) H_i = G$ for $i = 2, \dots, r$, in any order of the $H_i$. A reader might also ask for the smallest group with three subgroups whose pairwise products are all $G$ and for which the bound is not attained: $V_4$ is one. A witness needs three different proper subgroups. If one of the three is $G$, say $A = G$, the equality to be attained reads $[G : B \cap C] = [G:B][G:C]$, which $BC = G$ gives by [[grp.cosets.index-of-intersection-equality]]; the other cases are the same with the letters exchanged. If two are equal, say $A = B$, then $AB = A$, so $AB = G$ forces $A = G$, the case just treated. And no group of order less than $4$ has three different proper subgroups: a group of order $1$ has none, and a group of order $2$ or $3$ has prime order, so its only proper subgroup is the trivial one.

**Techniques.** [[tech.search-the-small-groups-first]], in (b).

**Where else.** [[grp.products.crt]] for the case of $\mathbb{Z}$; [[grp.foundations.false-lattice-distributive]], where the same three subgroups of $V_4$ are the witness.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $H$ be a subgroup of finite index $n$ in $G$, and let $N$ be the intersection of all the subgroups $gHg^{-1}$, for $g \in G$. Show that $N$ is a normal subgroup of $G$, contained in $H$, of index at most $n^n$.

<details>
<summary>Solution</summary>

*At most $n$ different subgroups are intersected.* If $g' = gh$ with $h \in H$, then $g'Hg'^{-1} = g(hHh^{-1})g^{-1} = gHg^{-1}$, because $hHh^{-1} = H$ for $h$ in the subgroup $H$. So $gHg^{-1}$ depends only on the left coset $gH$, and there are at most $n$ different subgroups $gHg^{-1}$; call them $H_1, \dots, H_r$ with $r \le n$. One of them is $H$ itself ($g = e$), so $N \subseteq H$.

*Each has index $n$.* A conjugate of a subgroup is a subgroup of the same index ([[grp.cosets.conjugate-subgroup]]).

*The index of $N$.* $N = H_1 \cap \dots \cap H_r$ is a subgroup, and by [[grp.cosets.poincare-several-subgroups]], $[G:N] \le n^r \le n^n$.

*$N$ is normal.* Let $x \in G$. Conjugation by $x$ is a bijection of $G$ ([[grp.cosets.conjugation-preserves-structure]]), so it carries the intersection of a family of subsets to the intersection of their images. The image of $gHg^{-1}$ is $xgHg^{-1}x^{-1} = (xg)H(xg)^{-1}$. As $g$ runs over $G$, so does $xg$, so the family of images is the family of all conjugates of $H$ again, and $xNx^{-1} = N$. $\blacksquare$

**Techniques.** [[tech.combine-all-conjugates]], to make a normal subgroup out of $H$; [[tech.check-well-definedness]], in showing that $gHg^{-1}$ depends only on $gH$; [[tech.bound-the-index-of-an-intersection]], for the bound.

**Where else.** $N$ is the core of $H$ ([[grp.cosets.core]]); [[grp.actions.n-factorial]] improves the bound to $n!$ by letting $G$ act on the cosets of $H$; Exercise 16 uses the same pattern of a finite family closed under conjugation.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** For a group $G$, let $R(G)$ be the intersection of all subgroups of finite index in $G$. Find $R(\mathbb{Z})$, $R(\mathbb{Q})$ and $R(\mathbb{Z} \times \mathbb{Q})$, all under addition.

<details>
<summary>Solution</summary>

**Answer.** $R(\mathbb{Z}) = \lbrace 0 \rbrace$, $R(\mathbb{Q}) = \mathbb{Q}$ and $R(\mathbb{Z} \times \mathbb{Q}) = \lbrace 0 \rbrace \times \mathbb{Q}$.

*$\mathbb{Z}$.* The subgroups $n\mathbb{Z}$, $n \ge 1$, have finite index and meet only in $0$ ([[grp.cosets.false-infinite-intersection-finite-index]]).

*$\mathbb{Q}$.* Let $H$ have finite index $n$ in $\mathbb{Q}$, and let $x \in \mathbb{Q}$. Put $y = x / n!$. In additive notation, [[grp.cosets.power-lands-in-finite-index]] says that $ky \in H$ for some $k$ with $1 \le k \le n$. Since $k$ divides $n!$, the element $x = n!\,y = (n!/k)(ky)$ is a sum of copies of $ky$, so $x \in H$. So $H = \mathbb{Q}$: the only subgroup of finite index is $\mathbb{Q}$ itself, and $R(\mathbb{Q}) = \mathbb{Q}$.

*$\mathbb{Z} \times \mathbb{Q}$.* Let $H$ have finite index in $G = \mathbb{Z} \times \mathbb{Q}$, and let $Q_0 = \lbrace 0 \rbrace \times \mathbb{Q}$. By [[grp.cosets.index-of-intersection]], $[Q_0 : Q_0 \cap H] \le [G:H]$, which is finite. The bijection $(0, q) \mapsto q$ from $Q_0$ to $\mathbb{Q}$ respects addition, so it carries $Q_0 \cap H$ to a subgroup of $\mathbb{Q}$ of the same finite index, which is all of $\mathbb{Q}$ by the previous paragraph. So $Q_0 \subseteq H$ for every such $H$, and $Q_0 \subseteq R(G)$. Conversely, the subgroups $n\mathbb{Z} \times \mathbb{Q}$ have index $n$, and their intersection is $Q_0$. So $R(G) = Q_0$.

*What else a reader might find.* A group with $R(G)$ trivial is called residually finite: its elements are told apart by its finite quotients (by Exercise 14, every subgroup of finite index contains a normal subgroup of finite index, so the subgroups of finite index may be taken normal). $\mathbb{Z}$ and every finite group are residually finite, and $\mathbb{Q}$ is as far from it as possible. By Poincaré's inequality every finite set of subgroups of finite index meets in a subgroup of finite index, but $R(G)$ itself need not have finite index ([[grp.cosets.false-infinite-intersection-finite-index]]). A reader might also look for a description of $R(G)$ for other abelian groups, such as $\mathbb{Z} \times \mathbb{Q}/\mathbb{Z}$.

**Techniques.** [[tech.test-against-infinite-groups]]: the three groups are standard infinite test cases.

**Where else.** [[grp.cosets.false-proper-subgroup-infinite-index]], which contrasts $2\mathbb{Z}$ in $\mathbb{Z}$ with $\mathbb{Q}$; [[grp.foundations.q-no-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.poincare.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $G$ be generated by finitely many elements $g_1, \dots, g_r$, and let $n \ge 1$.

(a) Show that $G$ has at most $(n!)^r$ subgroups of index $n$.
(b) Deduce that the intersection $M_n$ of all subgroups of index at most $n$ in $G$ is a normal subgroup of finite index.

<details>
<summary>Solution</summary>

(a) Let $H$ be a subgroup of index $n$. Choose a numbering $c_1, \dots, c_n$ of its left cosets with $c_1 = H$. For $x \in G$ let $\rho_H(x)$ be the permutation of $1, \dots, n$ with $\rho_H(x)(i) = j$ when $x c_i = c_j$. Left multiplication by $x$ carries left cosets of $H$ to left cosets ($x(yH) = (xy)H$) and is undone by $x^{-1}$, so $\rho_H(x)$ is indeed a permutation ([[grp.actions.coset-action]]). It respects products, with permutations composed right to left: if $y c_i = c_k$ and $x c_k = c_j$ then $(xy) c_i = x(y c_i) = c_j$, so $\rho_H(xy) = \rho_H(x)\rho_H(y)$. So $\rho_H$ is a homomorphism from $G$ to $S_n$.

Two facts about $\rho_H$:

- $H = \lbrace x \in G : \rho_H(x)(1) = 1 \rbrace$, because $xH = H$ if and only if $x \in H$ ([[grp.cosets.coset-equality]]).
- $\rho_H$ is fixed by the $r$ permutations $\rho_H(g_1), \dots, \rho_H(g_r)$. Every element of $G$ is a product of the $g_i$ and their inverses, and a homomorphism sends such a product to the corresponding product of the images and their inverses.

Now send $H$ to the $r$-tuple $(\rho_H(g_1), \dots, \rho_H(g_r))$ of elements of $S_n$, with one numbering chosen for each $H$. If two subgroups $H$ and $H'$ of index $n$ give the same tuple, then $\rho_H = \rho_{H'}$ by the second fact, and $H = H'$ by the first. So this rule is injective, and there are at most $|S_n|^r = (n!)^r$ subgroups of index $n$.

(b) By (a) there are finitely many subgroups of each index $k \le n$, so finitely many of index at most $n$; each has finite index, so their intersection $M_n$ has finite index, at most the product of their indices, by [[grp.cosets.poincare-several-subgroups]]. For $x \in G$, conjugation by $x$ carries a subgroup of index $k$ to a subgroup of index $k$ ([[grp.cosets.conjugate-subgroup]]), and is a bijection on subgroups (its inverse is conjugation by $x^{-1}$); so it permutes the finitely many subgroups of index at most $n$, and, being a bijection of $G$, carries their intersection to itself: $x M_n x^{-1} = M_n$. $\blacksquare$

The hypothesis that $G$ is finitely generated is needed. The group of all sequences of elements of $\mathbb{Z}/2$, added entry by entry, has infinitely many subgroups of index $2$, for instance the sequences whose $i$-th entry is $0$, one for each $i$; so (a) fails. The intersection of those subgroups is the trivial subgroup, since a sequence in all of them has every entry $0$; so $M_2$ is trivial, of infinite index in an infinite group, and (b) fails as well.

**Techniques.** [[tech.act-on-cosets]], to turn a subgroup of index $n$ into a homomorphism to $S_n$; [[tech.pin-down-a-map-by-generator-images]], to bound the number of such homomorphisms; [[tech.bound-the-index-of-an-intersection]], in (b); [[tech.combine-all-conjugates]], in (b), where the family is closed under conjugation.

**Where else.** [[grp.actions.n-factorial]] uses the same homomorphism to embed $G/\mathrm{core}(H)$ in $S_n$; [[grp.free.schreier-lemma]] works with a finitely generated group and a subgroup of finite index; Exercise 14.

</details>

## Techniques in this lesson

**[[tech.bound-the-index-of-an-intersection]]: send a coset of an intersection to the tuple of cosets containing it.** The map is injective, so the index of the intersection is at most the product of the indices, with equality when every tuple of cosets has a common element, in particular when two indices are coprime. Used here in Proof B of [[grp.cosets.poincare]], in [[grp.cosets.poincare-several-subgroups]], in the proof of [[grp.cosets.coprime-indices]], and in Exercises 1, 4, 5, 6, 11, 14 and 16. Where else: [[grp.cosets.core]], whose index is bounded in this way; [[grp.solvable.hall-existence]] and [[grp.solvable.hall-converse]], where Hall subgroups of coprime index are intersected.

**[[tech.turn-coset-equality-into-membership]]: rewrite $aH = bH$ as $a^{-1} b \in H$.** The proofs that start this way are those of the proposition on intersections of cosets, of the injectivity of $h(H \cap K) \mapsto hK$ and of the tuple map for several subgroups (Proof A); also Exercise 8, where two cosets meeting becomes the membership $a^{-1} b \in HK$. Where else: [[grp.cosets.coset]], [[grp.cosets.quotient-group]], [[grp.actions.coset-action]].

**[[tech.check-well-definedness]]: a map defined by naming a coset must not depend on the name.** Used for the maps $h(H \cap K) \mapsto hK$ and $g(H \cap K) \mapsto (gH, gK)$, where the same chain of equivalences gives well-definedness one way and injectivity the other, and in Exercise 14, where $gHg^{-1}$ depends only on $gH$. Where else: the product of cosets in [[grp.cosets.quotient-group]]; the bijection from cosets to an orbit in [[grp.actions.orbit-stabiliser]].

**[[tech.compare-sizes-to-force-equality]]: between finite sets of the same size, injective is enough.** Both proofs of the equality criterion reduce "the bound is attained" to "an injective map is onto", which needs the sets to be finite; [[grp.cosets.false-equality-criterion-infinite-index]] shows what happens without that. Used also in Exercise 10(a). Where else: [[grp.products.crt]]; [[grp.products.internal-direct-product]].

**[[tech.search-the-small-groups-first]]: test on $V_4$, $S_3$, $D_4$, $Q_8$ before anything larger.** Used in Exercises 5 and 13; the witnesses $S_3$ and $V_4$ for the false statements were found this way. The witness for three subgroups is in a group of order $36$; the check script searches $S_3$, $D_4$, $Q_8$, $(\mathbb{Z}/2)^3$, $A_4$, $D_6$ and $S_4$ and finds no witness in them. Where else: [[grp.cosets.false-left-coset-is-right-coset]]; [[grp.cosets.false-same-index-isomorphic]].

**[[tech.test-against-infinite-groups]]: does a statement proved by counting survive in $\mathbb{Z}$ or $\mathbb{Q}$?** The equality criterion does not survive without finite indices ([[grp.cosets.false-equality-criterion-infinite-index]]), Poincaré's inequality does not survive for infinite families ([[grp.cosets.false-infinite-intersection-finite-index]]), and Exercise 15 measures how far from finite the intersection can be. Where else: [[grp.cosets.false-proper-subgroup-infinite-index]]; [[grp.foundations.false-counting-criterion-infinite]].

**[[tech.combine-all-conjugates]]: intersect all conjugates to get a normal subgroup.** Used in Exercise 14, and in Exercise 16(b), where the family of subgroups of index at most $n$ is closed under conjugation. Where else: [[grp.cosets.core]]; [[grp.cosets.normal-closure]].

**[[tech.act-on-cosets]] and [[tech.pin-down-a-map-by-generator-images]].** Used together in Exercise 16: a subgroup of index $n$ gives a homomorphism to $S_n$, and a homomorphism from a finitely generated group is fixed by the images of the generators. Where else: [[grp.actions.n-factorial]]; [[grp.homs.aut-of-cyclic]].

Exercises 2, 3, 7, 9 and 12 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** Only the description of cosets ([[grp.cosets.coset]], [[grp.cosets.coset-equality]]) and the tower law ([[grp.cosets.index-multiplicative]]). Proof B of Poincaré's inequality and the theorem on several subgroups use only the first; Proof A, the divisibility theorem and the theorem on coprime indices use the tower law as well.
- **What it is the same idea as.** The rule $h(H \cap K) \mapsto hK$ that proves [[grp.cosets.index-of-intersection]] is the rule behind the product formula ([[grp.cosets.product-formula]]): there it counts the elements of $HK$, here the cosets of $K$ in it. In $\mathbb{Z}$, the map $g(H \cap K) \mapsto (gH, gK)$ is the map of the Chinese remainder theorem ([[grp.products.crt]]), and the equality criterion is the statement that it is onto exactly for coprime moduli. When $H$ and $K$ are normal, the same map is an injective homomorphism $G/(H \cap K) \to G/H \times G/K$ ([[tech.map-into-a-product-by-components]]).
- **What it generalises.** For finite groups, the equality criterion is the factorisation criterion $G = HK \iff |H||K| = |G||H \cap K|$ ([[grp.cosets.factorisation-criterion]]), and Poincaré's inequality is the lower bound $|H \cap K| \ge |H||K| / |G|$ ([[grp.cosets.intersection-lower-bound]]). The divisibility theorem generalises $mn = \mathrm{lcm}(m, n)\gcd(m, n)$ ([[grp.cosets.eg-lcm-and-gcd-in-z]]).
- **What uses it.** The core of a subgroup of finite index has finite index ([[grp.cosets.core]], Exercise 14); its sharper bound comes from [[grp.actions.n-factorial]]. Intersections of Hall subgroups ([[grp.solvable.hall-existence]]). Finiteness arguments for finitely generated groups (Exercise 16).
- **What it is easily confused with.** The index of the intersection is a multiple of the least common multiple of the indices and at most their product; it need not equal either, and need not divide the product unless $HK$ is a subgroup. Coprime indices force $G = HK$, but $G = HK$ does not force coprime indices. Each of these is a false statement above, with a witness. For three subgroups, the pairwise products tell neither when the bound is attained nor when it divides.
- No connection was looked for outside group theory, beyond the congruences of elementary number theory.

## Check record

**Attack, round 1 (2026-12-04).** A second agent, given only the text of the lesson, examined every unit, recomputed every element list, intersection, index and product-set size in $S_4$, $S_3 \times S_3$ and $\mathbb{Z}$, and searched every triple of subgroups of fifteen small groups (up to order $24$, and $S_3 \times S_3$) for witnesses and counter-examples. It found no error of mathematics, and raised fifteen objections: three gaps, three unclear passages and nine nits. All fifteen are fixed; none is open. Every unit is now marked `attacked`.

1. *gap*, x.grp.cosets.poincare.06. In the intended order, line A says that $m$ divides $[G : H \cap K]$ before anything has shown that this index is finite; the finiteness came only in line E. **fixed:** line A now begins "By Poincaré's inequality $[G : H \cap K]$ is finite", so the divisibility has a meaning where it is stated; the answer C, A, B, D, E, F is unchanged and the solution says why A needs the finiteness.
2. *unclear*, x.grp.cosets.poincare.07. Step 4 applied the tower law to "$K \le HK \le G$" on its own authority, so it could be read as a second wrong step, and "exactly one step is wrong" was then false. **fixed:** step 3 now asserts outright that $HK$ is a subgroup containing $K$, step 4 says "by step 3" and is a valid deduction from it, and the statement of the exercise says that exactly one step asserts something false and every other step follows from those before it. The answer is still step 3.
3. *gap*, x.grp.cosets.poincare.13. Part (c) showed only that pairwise coprime moduli give the condition, not the converse. **fixed:** the solution now proves the converse ($\gcd(\mathrm{lcm}(a, b), c) = 1$ forces $\gcd(a, c) = \gcd(b, c) = 1$) and states the equivalence; the script asserts it, and the equivalence with $[\mathbb{Z} : A \cap B \cap C] = abc$, for $a, b, c \le 30$.
4. *gap*, x.grp.cosets.poincare.13. The minimality of $V_4$ used that no group of order less than $4$ has three different proper subgroups, without reducing to different proper subgroups. **fixed:** the solution now shows that if one subgroup is $G$ the bound is attained by the equality criterion, and that if two are equal the product condition forces them to be $G$; the script asserts the count of proper subgroups for orders $1$, $2$, $3$.
5. *unclear*, lesson-level (Exercise 15, Exercises 10, 12, 14, 16; `assumes`). Exercise 15 said "once normal subgroups are available" while other exercises use normal subgroups and quotient groups; and `assumes` missed [[grp.foundations.lattice-of-z]], [[grp.products.direct-product]] and the results the exercises cite. **fixed:** the decision is that the statements, proofs and examples of this lesson do not use normal subgroups, while Exercises 10(b), 12(b), 14 and 16(b) deliberately draw on later lessons of this cluster, as cross-lesson exercises. `assumes` now lists lattice-of-z and direct-product for the body, and every result the exercises cite, each reason naming the exercise and saying when it comes from a later lesson. The parenthesis in Exercise 15 now reads "by Exercise 14, every subgroup of finite index contains a normal subgroup of finite index".
6. *unclear*, grp.cosets.false-infinite-intersection-finite-index. "Proof A" and "Proof B" did not say of which theorem, and "a product of infinitely many indices greater than $1$" overlooked $1\mathbb{Z} = \mathbb{Z}$. **fixed:** the proofs are named with their theorems, and the failure is stated as an injection into an infinite product of sets of cosets, infinitely many with more than one element, which bounds nothing.
7. *unclear*, the comparison after the proofs of grp.cosets.index-of-intersection-equality (inside the unit grp.cosets.index-of-intersection-equality.proof-onto-pairs). It credited Proof B with the conditions of both Exercises 11 and 13. **fixed:** Proof B is now credited with the symmetric condition of Exercise 13(a), and the ordered condition of Exercise 11 with the route of Proof A applied twice.
8. *nit*, x.grp.cosets.poincare.11 and x.grp.cosets.poincare.13. "Test small groups" and "using only results about two subgroups at a time" prescribed the method in the statement. **fixed:** both phrases are removed from the statements; the solution of 11(a) says that the bound is a case of the theorem on several subgroups and why it gives the two-subgroup route instead.
9. *nit*, grp.cosets.false-index-of-intersection-is-lcm and grp.cosets.false-index-of-intersection-divides-product. The false statements omitted "of finite index". **fixed:** both now read "for any two subgroups of finite index".
10. *nit*, Techniques section, [[tech.turn-coset-equality-into-membership]]. "Every proof in this lesson starts this way" was false. **fixed:** the entry now lists the proofs that do.
11. *nit*, x.grp.cosets.poincare.03. "Two cosets" needs each defining expression to take an odd value somewhere. **fixed:** the solution names the expressions and the points $(1, 0)$, $(0, 1)$, $(1, 0)$ where they are odd; the script asserts it.
12. *nit*, grp.cosets.coprime-indices.proof-both-indices-divide (variant paragraph). "$mt$ is a multiple of $n$" was not justified in place. **fixed:** the paragraph now gives $mt = [G : H \cap K] = n\,[K : H \cap K]$ by the two towers.
13. *nit*, x.grp.cosets.poincare.06. Distractor Y read as a non sequitur. **fixed:** Y now reads "By Lagrange's theorem $m$ and $n$ divide $|G|$, so $mn$ divides $|G|$", and the solution says it is a correct deduction for finite $G$ that does not belong because the statement does not assume $G$ finite.
14. *nit*, x.grp.cosets.poincare.04. "Statement (c) is used in Exercise 15" was inexact. **fixed:** "The argument of (c), through [[grp.cosets.index-of-intersection]], reappears in Exercise 15".
15. *nit*, x.grp.cosets.poincare.16. The closing witness showed only that (a) fails without finite generation. **fixed:** the solution now adds that the intersection of the coordinate subgroups of index $2$ is trivial, so $M_2$ is trivial, of infinite index, and (b) fails too.

Units changed in substance in round 1, for a second attack: x.grp.cosets.poincare.06, .07, .11, .13, .16; grp.cosets.false-infinite-intersection-finite-index; grp.cosets.index-of-intersection-equality.proof-onto-pairs (the comparison paragraph). Changed in wording only: x.grp.cosets.poincare.03, .04, .15; grp.cosets.coprime-indices.proof-both-indices-divide; grp.cosets.false-index-of-intersection-is-lcm; grp.cosets.false-index-of-intersection-divides-product; the front matter `assumes`; the Techniques section.

**Attack, round 2 (2026-12-04).** A second attack, again given only the text, examined the units changed in substance in round 1 and those with gap objections: x.grp.cosets.poincare.06, .07, .11, .13, .16, grp.cosets.false-infinite-intersection-finite-index, and the comparison paragraph inside grp.cosets.index-of-intersection-equality.proof-onto-pairs. It recomputed the identities of Exercise 13(c) for $a, b, c \le 30$ and the instances in $Q_8$ and $V_4$, and found them as stated. It found the fixes of round 1 entries 1, 3 and 4 right, and Exercises 6, 11, 13(b), 13(c), 16 and the false statement sound. It raised four objections; all four are fixed and none is open.

16. *unclear*, x.grp.cosets.poincare.07. "Exactly one step asserts something false" is false read literally: in the $S_3$ witness, steps 4 and 5 also assert false things, as valid deductions from the false step 3. **fixed:** the statement now says that exactly one step is unjustified (its claim follows from nothing before it and is false in general) and that every other step is a valid deduction from what comes before it, and asks which step is unjustified. The first paragraph of the solution now says that steps 4 and 5 are false in the witness only because they rest on step 3. The answer, step 3, is unchanged.
17. *gap*, x.grp.cosets.poincare.13 (a). The direct argument gave only one direction of the equivalence, and cited Part 1 of [[grp.cosets.intersection-of-cosets]] for $xA \cap yB = g(A \cap B)$, which also needs $xA = gA$ and $yB = gB$. **fixed:** the solution now cites [[grp.cosets.coset]] for $xA = gA$ and $yB = gB$ before Part 1, and adds the converse: the cosets $A$, $B$, $zC$ meeting gives $z \in (A \cap B)C$, and $A$, $yB$, $C$ meeting gives $y \in AB$, both by Part 3. The script already asserts, on every triple of subgroups of the seven small groups, that the tuple map is onto exactly when $AB = G$ and $(A \cap B)C = G$.
18. *unclear*, grp.cosets.index-of-intersection-equality.proof-onto-pairs (comparison paragraph). "Proof A extends to a divisibility statement when the bound is not attained" read as if divisibility held whenever the bound fails, which two subgroups of order $2$ in $S_3$ refute. **fixed:** the sentence now says that Proof A extends, when $HK$ is a subgroup, to [[grp.cosets.index-of-intersection-divides]], which says by how much the bound fails, and that without that hypothesis there is no divisibility ([[grp.cosets.false-index-of-intersection-divides-product]]).
19. *nit*, the same comparison paragraph and x.grp.cosets.poincare.13 (a). The labels "Proof A" and "Proof B" belong to different theorems in the two places, so the two passages seemed to credit the ordered condition to opposite proofs. **fixed:** 13(a) now names "the induction proof of [[grp.cosets.poincare-several-subgroups]] (its Proof B, induction on $r$)" for the ordered form, saying it uses the route of Proof A of the equality criterion at each step, and "the tuple map of Proof A of [[grp.cosets.poincare-several-subgroups]]" for the symmetric form; the comparison paragraph matches and says that the labels are local to each theorem.

Units changed in substance in round 2: x.grp.cosets.poincare.07 (statement and the first paragraph of the solution), x.grp.cosets.poincare.13 (part (a)), grp.cosets.index-of-intersection-equality.proof-onto-pairs (the comparison paragraph). This was the last round of fixes; no unit is disputed.

**Script.** `checks/poincare.py` asserts the concrete claims of: the pair (both tables, the twelve pairs hit in Case 1 and the parity rule, all twelve in Case 2); the examples in $\mathbb{Z}$ (the identities for $m, n \le 30$), in $S_4$ (the listed elements of $D$, the intersections with $A_4$ and with the stabiliser of $4$, and both factorisations) and of the congruences; the witnesses to the false statements about $\mathbb{Z}$ (the intersection of the $n\mathbb{Z}$ is checked on a finite range only), $S_3$, $V_4$ and $S_3 \times S_3$ (every order, intersection and product set quoted); and the answers to Exercises 1 to 5, 7, 9 and 13 (the instances in $V_4$ and $Q_8$). Indices in $\mathbb{Z} \times \mathbb{Z}$ are computed in the finite quotient by a subgroup $m\mathbb{Z} \times n\mathbb{Z}$ contained in all the subgroups concerned. The script also tests, without earning the mark `script` for any unit, the theorems of the Statements section, the criterion of Exercise 11, its equivalence with the tuple map being onto (Exercise 13(a)), and the identity of Exercise 12 on every pair and every triple of subgroups of $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$, $D_6$ and $(\mathbb{Z}/2)^3$; and the count of Exercise 16 for $\mathbb{Z} \times \mathbb{Z}$ and $n \le 4$.

**Not checked by script.** The proofs, the witness for infinite indices ([[grp.cosets.false-equality-criterion-infinite-index]], a statement about countable sets), Exercises 6, 8, 10, 11, 12, 14, 15 and 16, which have no concrete claim beyond what is listed above.

**Independent mathematics review, 10 December 2026.** Re-derived the coset injections, the equality criteria and both tower arguments. SageMath independently reproduced the bounds and equality conditions for subgroup pairs through $S_4$, the simultaneous integer congruences, and the witness in $S_3 \times S_3$. The lesson's computation script passed.
