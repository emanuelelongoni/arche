---
id: lesson.grp.series.schreier-refinement
title: The Schreier refinement theorem
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: Series, subnormal and normal series, their length (repeated terms counted) and their factors are defined there; every statement of this lesson is about them, and the proof of part 2 of the theorem on composition series uses the chain that defines a subnormal subgroup.
  - id: grp.series.refinement
    reason: Refinement, proper refinement and equivalence of series are defined there. The theorem asserts an equivalence of refinements, and each proof checks the index condition that makes a longer series a refinement.
  - id: grp.series.series-on-subgroups-and-quotients
    reason: The second proof of the theorem uses the series induced on a normal subgroup N (part 1) and the normality of H_(i+1)N in H_iN (part 2).
  - id: grp.series.composition-series
    reason: The theorem on refining to a composition series is about composition series, which have no repeated terms.
  - id: grp.series.composition-iff-unrefinable
    reason: The proof of the theorem on refining to a composition series uses that a composition series has no proper subnormal refinement, so that refining it only repeats terms.
  - id: grp.series.splicing-series
    reason: The proof that G/N inherits a composition series reads a series of G/N off a series of G that has N as a term (parts 1 and 2 of the splicing theorem), and Proof B of the theorem on refining to a composition series splices a composition series of G/N with one of N into a composition series of G (part 1).
  - id: x.grp.series.composition-series.13
    reason: Proof B of the theorem on refining to a composition series takes from part (b) that, for any group G with a composition series of length n and any N normal in G, the groups N and G/N have composition series with lengths adding up to n; that solution does not use the refinement theorem.
  - id: x.grp.series.series-and-refinements.12
    reason: Proof B of the refinement theorem takes the first step of each segment, the subgroup H_(i+1)(H_i ∩ N) and the isomorphism of its quotient with H_iN / H_(i+1)N, from parts (a) and (c) of that exercise.
  - id: grp.series.order-from-factors
    reason: The false statement on repeated terms and Exercise 12(c) bound the number of non-trivial factors of a series of a finite group by the number of prime factors of its order, because the orders of the factors multiply to the order of the group.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The false statement on unrefinable chains, Exercise 13 and Exercise 16 use that A_4 has no subgroup of order 6, to show that C_3 is maximal in A_4 and that C_3 and C_2 generate A_4.
  - id: grp.permutations.a5-simple
    reason: Exercise 13 uses the simplicity of A_5 to show that D_5 is a maximal subgroup of A_5.
  - id: grp.classification.order-up-to-15
    reason: The minimality of A_4 in the false statement on unrefinable chains rests on the list of all groups of order at most 12 up to isomorphism, which the script then searches.
  - id: grp.cosets.lagrange
    reason: The false statement on unrefinable chains and Exercise 16 bound the orders of intermediate subgroups of A_4 by Lagrange's theorem, and Exercise 13 those of intermediate subgroups of A_5 (they divide 60).
  - id: grp.actions.coset-action
    reason: Exercise 13 lets A_5 act on the three left cosets of a subgroup T of order 20, a homomorphism A_5 -> S_3 whose kernel, the core of T, lies in T (part 5).
  - id: x.grp.series.series-and-refinements.16
    reason: Exercise 14 takes from part (a) its assumption, that refining a series with cyclic factors keeps the factors cyclic and the number of infinite factors; the example in Z points to that exercise.
  - id: grp.homs.butterfly
    reason: The proof of the grid theorem is one application of the butterfly lemma in each cell.
  - id: grp.homs.first-isomorphism
    reason: The first step of each segment in the second proof of the refinement theorem identifies H_i / H_(i+1)(H_i ∩ N) with H_iN / H_(i+1)N as the image of a surjective homomorphism.
  - id: grp.homs.second-isomorphism
    reason: Perspective quotients are isomorphic by part 5 of this theorem; the second proof of the refinement theorem and the lattice proof use it to turn a perspective pair into isomorphic factors.
  - id: grp.cosets.dedekind-law
    reason: The grid proof identifies the intersection of a wing with the body by Dedekind's law, and the lifting step of the second proof computes an intersection the same way.
  - id: grp.cosets.product-is-subgroup
    reason: Each term H_(i+1)(H_i ∩ K_j) of the grid is a subgroup because its two factors permute; the same holds for the products in the second proof.
  - id: grp.cosets.index-two-normal
    reason: The example in D_4 checks that its series are subnormal because <r> and each later term of the second series have index 2 in the term before; Exercise 3 checks that every term of its two series has index 2 in the one before.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The opening pair and Exercises 1 and 12 compute sums and intersections of subgroups of cyclic groups through divisors; the example in Z uses that every subgroup of the cyclic group Z is cyclic, so of the form aZ.
  - id: grp.order.modular-lattice
    reason: The second proof of the theorem on normal series works in the modular lattice of normal subgroups.
  - id: grp.zoo.d4
    reason: The worked example of a subnormal series that is not normal, and Exercise 3, are in D_4.
  - id: grp.zoo.a4
    reason: The smallest witness to the false statement on unrefinable chains of subgroups is A_4.
  - id: grp.zoo.s4
    reason: The second case of the opening pair, an example and Exercise 2 are in S_4.
techniques: [tech.slide-across-the-diamond, tech.apply-dedekind-modular-law, tech.multiply-by-a-normal-subgroup, tech.restrict-and-project-a-series, tech.induct-along-a-series, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.tabulate-and-guess]
connections:
  - from: grp.series.schreier-refinement
    rel: uses
    to: grp.homs.butterfly
    reason: Each cell of the refinement grid is one application of the butterfly lemma to H_(i+1) normal in H_i and K_(j+1) normal in K_j.
  - from: grp.series.refinement-of-normal-series
    rel: uses
    to: grp.order.modular-lattice
    reason: The second proof is the refinement of two finite chains in a modular lattice, applied to the lattice of normal subgroups.
  - from: grp.series.refinement-of-normal-series
    rel: uses
    to: grp.cosets.dedekind-law
    reason: Modularity of the lattice of normal subgroups is Dedekind's law; the lattice proof uses it once in each cell.
  - from: x.grp.series.series-and-refinements.12
    rel: specialises
    to: grp.series.schreier-refinement
    reason: With K the series G ≥ N ≥ 1 the grid inserts exactly H_(i+1)(H_i ∩ N) between H_i and H_(i+1), the subgroup L_i of that exercise, and the two isomorphisms of the exercise are the matching of the grid.
  - from: grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time
    rel: uses
    to: x.grp.series.series-and-refinements.12
    reason: The first step of each segment of the refined series is the subgroup L_i of that exercise, with the isomorphism of its part (c).
  - from: grp.series.composition-series-through-a-normal-subgroup
    rel: specialises
    to: grp.series.refine-to-composition-series
    reason: The lesson on composition series proves, for finite groups, that a series without repetition refines to a composition series, the second half of part 1, with the length bound log_2 |G| in place of the refinement theorem; it does not give the bound k <= n.
  - from: grp.series.jordan-holder
    rel: uses
    to: grp.series.schreier-refinement
    reason: Two composition series have equivalent refinements, and those refinements only repeat terms, so the series are equivalent.
  - from: grp.order.modular-chain-lengths
    rel: same-idea-as
    to: grp.series.schreier-refinement
    reason: One planned proof of equal chain lengths in a modular lattice inserts x_(i+1) ∨ (x_i ∧ y_j) into one chain and matches intervals in pairs, which is the refinement grid with joins and meets in place of products and intersections.
  - from: grp.series.false-maximal-chains-of-subgroups-have-equal-length
    rel: contrasts-with
    to: grp.order.modular-chain-lengths
    reason: In a modular lattice all maximal chains have the same length; the subgroup lattice of A_4 has maximal chains of lengths 2 and 3, so it is not modular (Exercise 16 finds the failing triple).
checks:
  scripts: [checks/schreier_refinement.py]
  attack: {date: 2026-12-05, objections: 26, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 17 changed units and units with a gap, the opening paragraph, Connections and the assumes list"}
---

# The Schreier refinement theorem

Throughout, $G$ is a group with identity $e$, written $1$ when it is the trivial subgroup. A series of $G$ is written downwards, $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$; its *length* is $n$, repeated terms counted; it is *subnormal* if $G_{i+1} \trianglelefteq G_i$ for each $i$, and its factors are the $n$ groups $G_i / G_{i+1}$, a repeated term giving a trivial factor ([[grp.series.subnormal-subgroup]]). A series $G = G'_0 \ge \cdots \ge G'_{n'} = 1$ is a *refinement* of $G = G_0 \ge \cdots \ge G_n = 1$ if there are positions $0 = j_0 < j_1 < \cdots < j_n = n'$ with $G'_{j_i} = G_i$ for every $i$: every term keeps its place, the first and last terms stay at the ends, and further terms, possibly copies of terms already there, are inserted between them. It is *proper* if some term of it is not a term of the series refined. Two subnormal series are *equivalent* if they have the same length $n$, repeated terms counted, and their factors can be matched by a bijection of $\lbrace 0, \dots, n-1 \rbrace$ into isomorphic pairs ([[grp.series.refinement]]). So equivalence counts trivial factors: a series with a repeated term is not equivalent to the same series with the repetition deleted.

Where a group is written additively (the cyclic groups $\mathbb{Z}/N$ and $\mathbb{Z}$), the product $AB$ of two subgroups is their sum $A + B$, and $\langle d \rangle$ is the subgroup of multiples of $d$.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-z12-and-s4 check=attacked,script -->
**Two pairs of series, each refined against the other.**

*Case 1: two series of $\mathbb{Z}/12$.* Take

$$\mathcal{H}:\ \mathbb{Z}/12 \ \ge\ \langle 2 \rangle \ \ge\ 0, \qquad \mathcal{K}:\ \mathbb{Z}/12 \ \ge\ \langle 3 \rangle \ \ge\ 0 .$$

Here $\langle 2 \rangle$ has order $6$ and $\langle 3 \rangle$ has order $4$. The factors of $\mathcal{H}$ are $C_2$ and $C_6$, those of $\mathcal{K}$ are $C_3$ and $C_4$, so the two series are not equivalent. In $\mathbb{Z}/12$ the sum of $\langle d \rangle$ and $\langle d' \rangle$ is $\langle \gcd(d, d') \rangle$ and their intersection is $\langle \operatorname{lcm}(d, d') \rangle$, for divisors $d, d'$ of $12$ ([[grp.foundations.subgroups-of-cyclic]]).

Refine $\mathcal{H}$ as follows: between each term and the next, insert the next term plus the intersection of the term with $\langle 3 \rangle$.

- Between $\mathbb{Z}/12$ and $\langle 2 \rangle$ insert $\langle 2 \rangle + (\mathbb{Z}/12 \cap \langle 3 \rangle) = \langle 2 \rangle + \langle 3 \rangle = \mathbb{Z}/12$.
- Between $\langle 2 \rangle$ and $0$ insert $0 + (\langle 2 \rangle \cap \langle 3 \rangle) = \langle 6 \rangle$.

This gives $\mathbb{Z}/12 \ge \mathbb{Z}/12 \ge \langle 2 \rangle \ge \langle 6 \rangle \ge 0$, with factors, from the top, $1, C_2, C_3, C_2$ (the orders of the terms are $12, 12, 6, 2, 1$). Refine $\mathcal{K}$ the same way, using $\langle 2 \rangle$: between $\mathbb{Z}/12$ and $\langle 3 \rangle$ insert $\langle 3 \rangle + \langle 2 \rangle = \mathbb{Z}/12$; between $\langle 3 \rangle$ and $0$ insert $\langle 3 \rangle \cap \langle 2 \rangle = \langle 6 \rangle$. This gives $\mathbb{Z}/12 \ge \mathbb{Z}/12 \ge \langle 3 \rangle \ge \langle 6 \rangle \ge 0$, with factors $1, C_3, C_2, C_2$.

*Case 2: two series of $S_4$.* Take $\mathcal{H}: S_4 \ge A_4 \ge 1$ and $\mathcal{K}: S_4 \ge V_4 \ge 1$, where $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. Their factors are $C_2, A_4$ and $S_3, V_4$ (the quotient $S_4 / V_4$ has order $6$ and is not abelian), so again they are not equivalent. Refine with products and intersections:

- In $\mathcal{H}$, between $S_4$ and $A_4$ insert $A_4 (S_4 \cap V_4) = A_4 V_4 = A_4$; between $A_4$ and $1$ insert $1 \cdot (A_4 \cap V_4) = V_4$. Result: $S_4 \ge A_4 \ge A_4 \ge V_4 \ge 1$, factors $C_2, 1, C_3, V_4$.
- In $\mathcal{K}$, between $S_4$ and $V_4$ insert $V_4 (S_4 \cap A_4) = A_4$; between $V_4$ and $1$ insert $V_4 \cap A_4 = V_4$. Result: $S_4 \ge A_4 \ge V_4 \ge V_4 \ge 1$, factors $C_2, C_3, 1, V_4$.

**Prompt.** In each case compare the two new series: their lengths, their lists of factors, and the positions at which isomorphic factors stand. Then delete the repeated terms from each new series. What is left, and are the two series that are left equivalent?

<details>
<summary>What the two cases share</summary>

In both cases the two new series have the same length, $4 = 2 \times 2$, and the same factors up to order and isomorphism: $1, C_2, C_2, C_3$ in Case 1 and $1, C_2, C_3, V_4$ in Case 2. So the new series are equivalent, although the series we started from were not.

The matching is not position by position. Number the two pieces into which the step $H_i \ge H_{i+1}$ of $\mathcal{H}$ was cut by $j = 0, 1$, and likewise for $\mathcal{K}$. Then piece $j$ of step $i$ of the first series matches piece $i$ of step $j$ of the second: in Case 1, $\mathbb{Z}/12 / \langle 2 \rangle \cong C_2$ (step $0$, piece $1$) matches $\langle 3 \rangle / \langle 6 \rangle \cong C_2$ (step $1$, piece $0$), and $\langle 2 \rangle / \langle 6 \rangle \cong C_3$ (step $1$, piece $0$) matches $(\mathbb{Z}/12) / \langle 3 \rangle \cong C_3$ (step $0$, piece $1$). The trivial factors are matched with trivial factors.

So deleting the repeated terms removes the same number of trivial factors from each side and leaves two equivalent series without repetition. In Case 1 they are $\mathbb{Z}/12 > \langle 2 \rangle > \langle 6 \rangle > 0$ and $\mathbb{Z}/12 > \langle 3 \rangle > \langle 6 \rangle > 0$: different series with the same factors $C_2, C_3, C_2$ and $C_3, C_2, C_2$. In Case 2 they are the same series $S_4 > A_4 > V_4 > 1$, obtained twice.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.perspective-factors check=attacked -->
**Definition (perspective and projective quotients).** In this lesson a *quotient of subgroups* of $G$ is a pair of subgroups $B \trianglelefteq A \le G$, written $A/B$. Two quotients of subgroups $A/B$ and $C/D$ are *perspective* if one of the following holds:

1. $C \le A$, $A = BC$ and $D = B \cap C$;
2. $A \le C$, $C = DA$ and $B = D \cap A$ (the first condition with the two quotients exchanged).

They are *projective* if there is a finite sequence $A/B = A_0/B_0,\ A_1/B_1,\ \dots,\ A_k/B_k = C/D$ of quotients of subgroups, each perspective to the next. Projectivity is an equivalence relation: take $k = 0$ for reflexivity, reverse the sequence for symmetry (perspectivity is symmetric by definition), and join two sequences for transitivity.

*Perspective quotients are isomorphic.* In case 1, $C \le A$ and $B \trianglelefteq A$, so every element of $C$ normalises $B$. By part 5 of [[grp.homs.second-isomorphism]], $BC$ is a subgroup, $B \cap C \trianglelefteq C$, and $cD \mapsto cB$ is an isomorphism $C/(B \cap C) \to BC/B$, that is $C/D \cong A/B$. Case 2 is the same with the roles exchanged. Hence projective quotients are isomorphic. The converse fails: [[grp.series.false-isomorphic-factors-are-projective]].

In the lattice of subgroups, the four subgroups $D = B \cap C \le C$ and $B \le A = BC$ are the corners of a parallelogram whose two opposite sides are the quotients $C/D$ and $A/B$.

<!-- unit: kind=theorem id=grp.series.butterfly-grid check=attacked -->
**Theorem (the refinement grid).** Let

$$\mathcal{H}:\ G = H_0 \ge H_1 \ge \cdots \ge H_m = 1, \qquad \mathcal{K}:\ G = K_0 \ge K_1 \ge \cdots \ge K_n = 1$$

be subnormal series of $G$ with $m \ge 1$ and $n \ge 1$. Put

$$H_{i,j} = H_{i+1}\,(H_i \cap K_j) \quad (0 \le i \le m-1,\ 0 \le j \le n), \qquad K_{j,i} = K_{j+1}\,(K_j \cap H_i) \quad (0 \le j \le n-1,\ 0 \le i \le m) .$$

1. Each $H_{i,j}$ is a subgroup with $H_{i+1} \le H_{i,j} \le H_i$. Moreover $H_{i,0} = H_i$, $H_{i,n} = H_{i+1}$, and for $j < n$ we have $H_{i,j+1} \le H_{i,j}$ and $H_{i,j+1} \trianglelefteq H_{i,j}$. The same holds for the $K_{j,i}$ with the letters exchanged: $K_{j,0} = K_j$, $K_{j,m} = K_{j+1}$, and $K_{j,i+1} \trianglelefteq K_{j,i}$.
2. Consequently

$$\mathcal{H}^\ast:\ G = H_{0,0} \ge H_{0,1} \ge \cdots \ge H_{0,n-1} \ge H_{1,0} \ge H_{1,1} \ge \cdots \ge H_{m-1,n-1} \ge H_{m-1,n} = 1$$

is a subnormal series of length $mn$ that refines $\mathcal{H}$, with $H_i$ at position $in$. Its factor at position $in + j$ is $H_{i,j} / H_{i,j+1}$, called its $(i,j)$ factor. Likewise the series $\mathcal{K}^\ast$ of the $K_{j,i}$, listed with $j$ outer and $i$ inner, is a subnormal refinement of $\mathcal{K}$ of length $mn$, whose factor at position $jm + i$, its $(j,i)$ factor, is $K_{j,i} / K_{j,i+1}$.
3. For $i < m$ and $j < n$ put

$$X_{i,j} = H_i \cap K_j, \qquad Y_{i,j} = (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$

Then $Y_{i,j} \trianglelefteq X_{i,j}$, and the $(i,j)$ factor of $\mathcal{H}^\ast$ and the $(j,i)$ factor of $\mathcal{K}^\ast$ are both perspective to $X_{i,j} / Y_{i,j}$ ([[grp.series.perspective-factors]]). In particular they are projective, and

$$\frac{H_{i,j}}{H_{i,j+1}} \ \cong\ \frac{X_{i,j}}{Y_{i,j}} \ \cong\ \frac{K_{j,i}}{K_{j,i+1}} .$$

Nothing else is claimed about normality. A term $H_{i,j}$ need not be normal in $H_i$, let alone in $G$: if $\mathcal{H}$ is the series $G \ge 1$ of length $1$, then $H_{0,j} = 1 \cdot (G \cap K_j) = K_j$, and a term of a subnormal series need not be normal in $G$; in $D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$, with $r$ and $s$ as in [[grp.series.eg-grid-in-d4]], the term $\langle s \rangle$ is not.

<!-- unit: kind=theorem id=grp.series.schreier-refinement check=attacked -->
**Theorem (Schreier's refinement theorem).** Let $G$ be a group.

1. Any two subnormal series of $G$, each of length at least $1$, have refinements that are subnormal series and are equivalent to each other.
2. If neither of the two given series has a repeated term, the two refinements can be chosen without repeated terms.

*On the hypothesis of length at least $1$.* Every series of a non-trivial group has length at least $1$, because its first term $G$ differs from its last term $1$. The hypothesis matters only for the trivial group: its series of length $0$, the single term $1$, has no refinement other than itself, because the definition of a refinement, with $n = 0$, asks for positions $0 = j_0 = n'$, so the refinement has length $0$ as well. So it has no refinement equivalent to any refinement of the series $1 \ge 1$ of length $1$, every one of which has length at least $1$.

*On repeated terms.* The refinements of part 1 usually have repeated terms, even when the given series have none ([[grp.series.false-grid-refinements-have-no-repetitions]]). Since equivalence counts trivial factors, part 2 is not a formality: it says the trivial factors can be removed from both refinements at once.

<!-- unit: kind=theorem id=grp.series.refinement-of-normal-series check=attacked -->
**Theorem (two normal series).** Let $\mathcal{H}$ and $\mathcal{K}$ be normal series of $G$, each of length at least $1$. Then every term $H_{i,j}$ and $K_{j,i}$ of their refinement grid is normal in $G$. So two normal series of $G$ have equivalent refinements that are again normal series; each factor of one refinement is projective to the factor of the other matched with it; and if the given series have no repeated terms, the refinements can be chosen normal and without repeated terms.

<!-- unit: kind=theorem id=grp.series.refine-to-composition-series check=attacked -->
**Theorem (refining to a composition series).** Let $G$ be a group, finite or not, with a composition series of length $n$.

1. Every subnormal series of $G$ without repeated terms has length at most $n$, and has a refinement that is a composition series.
2. Every subnormal subgroup of $G$ has a composition series, and so does $G/N$ for every normal subgroup $N$ of $G$.

The hypothesis "without repeated terms" in part 1 is needed for the bound: $C_2 \ge C_2 \ge 1$ has length $2$, and $C_2 > 1$ is a composition series of length $1$. The hypothesis that $G$ has a composition series cannot be dropped either: $\mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > \cdots > 2^k \mathbb{Z} > 0$ is a series without repetition of length $k + 1$ for every $k$. Part 2 says nothing about subgroups that are not subnormal, and for those it is false ([[grp.series.false-subgroups-inherit-composition-series]]).

## Proofs

<!-- unit: kind=proof id=grp.series.butterfly-grid.proof-apply-the-butterfly-lemma-in-each-cell of=grp.series.butterfly-grid check=attacked -->
**Proof of the grid theorem: the butterfly lemma in each cell.**

*Idea.* Fix a cell $(i, j)$. The four subgroups $H_{i+1} \trianglelefteq H_i$ and $K_{j+1} \trianglelefteq K_j$ are exactly the data of the butterfly lemma, and the two wings of the butterfly are the $(i,j)$ factor of $\mathcal{H}^\ast$ and the $(j,i)$ factor of $\mathcal{K}^\ast$.

*The lemma, recalled.* The butterfly lemma ([[grp.homs.butterfly]]) says: let $A^\ast \trianglelefteq A$ and $B^\ast \trianglelefteq B$ be subgroups of a group. Then $A^\ast(A \cap B^\ast)$ and $A^\ast(A \cap B)$ are subgroups and the first is normal in the second; $B^\ast(A^\ast \cap B)$ and $B^\ast(A \cap B)$ are subgroups and the first is normal in the second; the product $(A^\ast \cap B)(A \cap B^\ast)$ is a normal subgroup of $A \cap B$; and

$$\frac{A^\ast(A \cap B)}{A^\ast(A \cap B^\ast)} \ \cong\ \frac{A \cap B}{(A^\ast \cap B)(A \cap B^\ast)} \ \cong\ \frac{B^\ast(A \cap B)}{B^\ast(A^\ast \cap B)} .$$

*Step 1: the cell is an instance of the lemma.* Put $A = H_i$, $A^\ast = H_{i+1}$, $B = K_j$, $B^\ast = K_{j+1}$. The two hypotheses of the lemma are $H_{i+1} \trianglelefteq H_i$, which holds because $\mathcal{H}$ is subnormal, and $K_{j+1} \trianglelefteq K_j$, which holds because $\mathcal{K}$ is subnormal. No other normality is assumed. With these choices

$$A^\ast(A \cap B) = H_{i,j}, \quad A^\ast(A \cap B^\ast) = H_{i,j+1}, \quad B^\ast(A \cap B) = K_{j,i}, \quad B^\ast(A^\ast \cap B) = K_{j,i+1},$$

and $A \cap B = X_{i,j}$, $(A^\ast \cap B)(A \cap B^\ast) = Y_{i,j}$. So the lemma gives exactly the following, and nothing more: $H_{i,j}$ and $H_{i,j+1}$ are subgroups with $H_{i,j+1} \trianglelefteq H_{i,j}$; $K_{j,i}$ and $K_{j,i+1}$ are subgroups with $K_{j,i+1} \trianglelefteq K_{j,i}$; $Y_{i,j} \trianglelefteq X_{i,j}$; and the three quotients displayed in part 3 are isomorphic.

For the record, here is why each of these normalities holds; this is the content of the lemma's normality part, and only the two hypotheses enter. The product $H_{i,j}$ is a subgroup because $H_i \cap K_j \le H_i$ normalises $H_{i+1}$ ([[grp.cosets.product-is-subgroup]]). The subgroups $H_{i+1} \cap K_j$ and $H_i \cap K_{j+1}$ are normal in $X_{i,j}$: the first is $X_{i,j} \cap H_{i+1}$ with $X_{i,j} \le H_i$ and $H_{i+1} \trianglelefteq H_i$; the second is $X_{i,j} \cap K_{j+1}$ with $X_{i,j} \le K_j$ and $K_{j+1} \trianglelefteq K_j$. So their product $Y_{i,j}$ is a normal subgroup of $X_{i,j}$. Next, $H_{i,j+1} = H_{i+1} Y_{i,j}$, because $H_{i+1}(H_{i+1} \cap K_j) = H_{i+1}$. The group $H_{i,j}$ is generated by $H_{i+1}$ and $X_{i,j}$, and both normalise $H_{i+1} Y_{i,j}$: an element of $X_{i,j}$ normalises $H_{i+1}$ (it lies in $H_i$) and $Y_{i,j}$; an element $h \in H_{i+1}$ sends $y \in Y_{i,j}$ to $h y h^{-1} = \big(h \cdot y h^{-1} y^{-1}\big) y$, which lies in $H_{i+1} Y_{i,j}$ because $y h^{-1} y^{-1} \in H_{i+1}$, as $y \in H_i$. Hence $H_{i,j+1} \trianglelefteq H_{i,j}$, and the same argument with $H$ and $K$ exchanged gives $K_{j,i+1} \trianglelefteq K_{j,i}$.

*Step 2: part 1.* The subgroup $H_i \cap K_j$ lies in $H_i$, and so does $H_{i+1}$; hence $H_{i+1} \le H_{i,j} \le H_i$. Since $K_0 = G$, $H_{i,0} = H_{i+1} H_i = H_i$; since $K_n = 1$, $H_{i,n} = H_{i+1}$. Since $K_{j+1} \le K_j$, we have $H_i \cap K_{j+1} \le H_i \cap K_j$, so $H_{i,j+1} \le H_{i,j}$. The normality is Step 1. The same argument applies to the $K_{j,i}$.

*Step 3: part 2.* The consecutive terms of $\mathcal{H}^\ast$ are the pairs $H_{i,j} \ge H_{i,j+1}$ with $0 \le i < m$ and $0 \le j < n$. For $j = n - 1$ the second term is $H_{i,n} = H_{i+1}$ (part 1), which is listed as $H_{i+1,0}$ when $i < m - 1$ and is the last term $H_m = 1$ when $i = m - 1$. In every pair the second term is normal in the first by Step 1, so $\mathcal{H}^\ast$ is subnormal. It has $mn + 1$ terms, so length $mn$. The term $H_i = H_{i,0}$ stands at position $in$, for $0 \le i \le m - 1$, and $H_m = 1$ at position $mn$. The positions $0 < n < 2n < \cdots < mn$ increase strictly because $n \ge 1$, so $\mathcal{H}^\ast$ is a refinement of $\mathcal{H}$ ([[grp.series.refinement]]). For $\mathcal{K}^\ast$ the positions are $0 < m < \cdots < nm$, and $m \ge 1$.

*Step 4: part 3, perspectivity.* We show $H_{i,j} = H_{i,j+1} X_{i,j}$ and $H_{i,j+1} \cap X_{i,j} = Y_{i,j}$, with $X_{i,j} \le H_{i,j}$. These are the two equalities that the proof of the lemma computes; we write them out because they say more than an isomorphism.

- $X_{i,j} \le H_{i,j}$ by the definition of $H_{i,j}$, and $H_{i,j+1} X_{i,j} = H_{i+1}(H_i \cap K_{j+1})(H_i \cap K_j) = H_{i+1}(H_i \cap K_j) = H_{i,j}$, because $H_i \cap K_{j+1} \le H_i \cap K_j$.
- Apply Dedekind's law ([[grp.cosets.dedekind-law]]) to the subgroup $H_i \cap K_{j+1}$, which is contained in $X_{i,j}$, and to $H_{i+1}$:

$$(H_i \cap K_{j+1})(H_{i+1} \cap X_{i,j}) = (H_i \cap K_{j+1}) H_{i+1} \cap X_{i,j} .$$

On the left, $H_{i+1} \cap X_{i,j} = H_{i+1} \cap K_j$ because $H_{i+1} \le H_i$; so the left side is $(H_i \cap K_{j+1})(H_{i+1} \cap K_j)$, which equals $Y_{i,j}$ because these two normal subgroups of $X_{i,j}$ permute. On the right, $(H_i \cap K_{j+1}) H_{i+1} = H_{i+1}(H_i \cap K_{j+1}) = H_{i,j+1}$, because the two permute. So $H_{i,j+1} \cap X_{i,j} = Y_{i,j}$.

With $A = H_{i,j}$, $B = H_{i,j+1}$, $C = X_{i,j}$, $D = Y_{i,j}$ this is case 1 of [[grp.series.perspective-factors]]: $H_{i,j}/H_{i,j+1}$ is perspective to $X_{i,j}/Y_{i,j}$. Exchange the letters $H$ and $K$: the subgroup $X_{i,j} = K_j \cap H_i$ is unchanged, and so is $Y_{i,j}$, because exchanging the letters only reverses the order of its two normal factors, which permute. So $K_{j,i}/K_{j,i+1}$ is perspective to $X_{i,j}/Y_{i,j}$ as well. The two are therefore projective, and isomorphic. $\blacksquare$

*Uses.* [[grp.homs.butterfly]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.dedekind-law]], [[grp.series.refinement]], [[grp.series.perspective-factors]].
*Packaging.* Direct, one cell at a time.

<!-- unit: kind=proof id=grp.series.schreier-refinement.proof-butterfly-grid of=grp.series.schreier-refinement check=attacked -->
**Proof A of the refinement theorem: refine each series by the grid.**

*Idea.* Refine $\mathcal{H}$ to $\mathcal{H}^\ast$ and $\mathcal{K}$ to $\mathcal{K}^\ast$. Cell $(i,j)$ of the first and cell $(j,i)$ of the second are the two wings of one butterfly, so the swap $(i,j) \mapsto (j,i)$ matches isomorphic factors. Trivial factors match trivial factors, so the repetitions can be deleted on both sides at once.

*Part 1.* Let $\mathcal{H}$ and $\mathcal{K}$ be subnormal series of lengths $m, n \ge 1$. By [[grp.series.butterfly-grid]], $\mathcal{H}^\ast$ and $\mathcal{K}^\ast$ are subnormal refinements of $\mathcal{H}$ and $\mathcal{K}$, both of length $mn$. Every integer $p$ with $0 \le p < mn$ can be written as $p = in + j$ with $0 \le i < m$ and $0 \le j < n$ in exactly one way (divide by $n$ with remainder), and also as $jm + i$ in exactly one way (divide by $m$). So

$$\sigma(in + j) = jm + i$$

defines a bijection $\sigma$ of $\lbrace 0, \dots, mn - 1 \rbrace$. The factor of $\mathcal{H}^\ast$ at position $in + j$ is $H_{i,j}/H_{i,j+1}$, and by part 3 of the grid theorem it is isomorphic to $K_{j,i}/K_{j,i+1}$, the factor of $\mathcal{K}^\ast$ at position $\sigma(in + j)$. So $\mathcal{H}^\ast$ and $\mathcal{K}^\ast$ are equivalent.

*Deleting repeated terms.* In a series the terms decrease, so equal terms stand next to each other: if $T_p = T_q$ with $p < q$, then $T_p \ge T_{p+1} \ge \cdots \ge T_q = T_p$ forces all of them to be equal. If $T_{p+1} = T_p$ in a subnormal series, deleting $T_{p+1}$ leaves a subnormal series, since $T_{p+2} \trianglelefteq T_{p+1} = T_p$; it removes the one trivial factor $T_p / T_{p+1}$ and changes no other factor. Repeating this until no two consecutive terms are equal turns a subnormal series into a subnormal series without repetition, whose factors are the non-trivial factors of the old one, in the same order; call it the *reduced* series.

*Part 2.* Suppose neither $\mathcal{H}$ nor $\mathcal{K}$ has a repeated term. Two isomorphic groups are both trivial or both not, so $\sigma$ sends the positions of the non-trivial factors of $\mathcal{H}^\ast$ onto the positions of the non-trivial factors of $\mathcal{K}^\ast$. Let $t$ be their common number. The reduced series of $\mathcal{H}^\ast$ and $\mathcal{K}^\ast$ both have length $t$, and $\sigma$, restricted to those positions and renumbered in order, is a bijection of $\lbrace 0, \dots, t-1 \rbrace$ matching isomorphic factors; so the reduced series are equivalent. Each is still a refinement of the series it came from: the terms $H_0 > H_1 > \cdots > H_m$ are distinct terms of $\mathcal{H}^\ast$, the reduced series keeps one copy of every term of $\mathcal{H}^\ast$, in decreasing order, so it contains $H_0, \dots, H_m$ at strictly increasing positions, the first at position $0$ and the last at the end. The same holds for $\mathcal{K}$. $\blacksquare$

*Uses.* [[grp.series.butterfly-grid]], [[grp.series.refinement]].
*Packaging.* Direct: an explicit pair of refinements and an explicit bijection.

<!-- unit: kind=proof id=grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time of=grp.series.schreier-refinement check=attacked -->
**Proof B of the refinement theorem, part 1: one normal subgroup at a time.**

*Idea.* The top step $G \ge K_1$ of $\mathcal{K}$ is a normal subgroup $N = K_1$. Refining $\mathcal{H}$ against the series $G \ge N \ge 1$ needs only the first and second isomorphism theorems, Dedekind's law and the series that $\mathcal{H}$ induces on $N$ and on $G/N$: it cuts each factor of $\mathcal{H}$ into a piece that lives in $G/N$ and a piece that lives in $N$. The pieces in $G/N$ also refine the step $G \ge N$ of $\mathcal{K}$, and the pieces in $N$ form a series of $N$ that can be compared with the rest of $\mathcal{K}$ by induction on its length.

We prove, by induction on $n \ge 1$, the statement $P(n)$: *for every group $G$, every subnormal series $\mathcal{K}$ of $G$ of length $n$ and every subnormal series $\mathcal{H}$ of $G$ of length $m \ge 1$ have subnormal refinements that are equivalent.* The induction is over all groups at once, because the hypothesis is applied to a subgroup of $G$.

*Base, $n = 1$.* Then $\mathcal{K}$ is $G \ge 1$. The series $\mathcal{H}$ refines it: $G = H_0$ and $1 = H_m$ stand at positions $0 < m$. So $\mathcal{H}$, as a refinement of $\mathcal{H}$ and as a refinement of $\mathcal{K}$, is equivalent to itself.

*Step.* Let $n \ge 2$ and assume $P(n-1)$. Put $N = K_1$; it is normal in $K_0 = G$.

(a) *Two series of $N$.* The tail $\mathcal{K}' : N = K_1 \ge K_2 \ge \cdots \ge K_n = 1$ is a subnormal series of $N$ of length $n - 1 \ge 1$. The series $\mathcal{T} : N = H_0 \cap N \ge H_1 \cap N \ge \cdots \ge H_m \cap N = 1$ is a subnormal series of $N$ of length $m$, by part 1 of [[grp.series.series-on-subgroups-and-quotients]]. By $P(n-1)$, applied to the group $N$, they have equivalent subnormal refinements $\mathcal{T}'$ of $\mathcal{T}$ and $\mathcal{K}''$ of $\mathcal{K}'$, of a common length $\ell$, with a bijection $\tau$ of $\lbrace 0, \dots, \ell - 1 \rbrace$ such that $T'_k / T'_{k+1} \cong K''_{\tau(k)} / K''_{\tau(k)+1}$. Since $\mathcal{T}'$ refines $\mathcal{T}$, there are positions $0 = t_0 < t_1 < \cdots < t_m = \ell$ with $T'_{t_i} = H_i \cap N$.

(b) *A refinement of $\mathcal{K}$.* Let $\mathcal{K}^{+}$ be

$$G = H_0 N \ \ge\ H_1 N \ \ge\ \cdots\ \ge\ H_m N = N \ \ge\ K''_1 \ \ge\ \cdots\ \ge\ K''_\ell = 1 ,$$

the series $H_i N$ followed by $\mathcal{K}''$, the shared term $N = K''_0$ written once. Each $H_i N$ is a subgroup containing $N$, and $H_{i+1} N \trianglelefteq H_i N$, by part 2 of [[grp.series.series-on-subgroups-and-quotients]]; with $\mathcal{K}''$ subnormal, $\mathcal{K}^{+}$ is subnormal, of length $m + \ell$. It refines $\mathcal{K}$: $K_0 = G$ stands at position $0$, $K_1 = N$ at position $m \ge 1$, and each later $K_j$ at $m$ plus its position in $\mathcal{K}''$, and these positions increase strictly. Its factors are $H_i N / H_{i+1} N$ for $0 \le i < m$, followed by the factors of $\mathcal{K}''$.

(c) *A refinement of $\mathcal{H}$.* Fix $i < m$ and write $M = H_{i+1}$. For $t_i \le k \le t_{i+1}$ the term $T'_k$ lies between $T'_{t_{i+1}} = H_{i+1} \cap N$ and $T'_{t_i} = H_i \cap N$. Between $H_i$ and $H_{i+1}$ insert

$$H_i \ \ge\ M T'_{t_i} \ \ge\ M T'_{t_i + 1} \ \ge\ \cdots\ \ge\ M T'_{t_{i+1}} = M(H_{i+1} \cap N) = H_{i+1} .$$

*The first step.* $M T'_{t_i} = H_{i+1}(H_i \cap N)$ is a product of two normal subgroups of $H_i$ ($H_{i+1} \trianglelefteq H_i$ because $\mathcal{H}$ is subnormal, and $H_i \cap N \trianglelefteq H_i$ because $N \trianglelefteq G$), so it is a normal subgroup of $H_i$. The map $H_i \to H_i N / H_{i+1} N$, $g \mapsto g H_{i+1} N$, is a surjective homomorphism, and its kernel is $H_i \cap H_{i+1} N = H_{i+1}(H_i \cap N)$ by Dedekind's law with $H_{i+1} \le H_i$. (It is surjective because an element $hx$ of $H_i N$, with $h \in H_i$ and $x \in N \le H_{i+1}N$, lies in the coset $h H_{i+1} N$.) So $H_i / M T'_{t_i} \cong H_i N / H_{i+1} N$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]). This is worked in full in [[x.grp.series.series-and-refinements.12]], parts (a) and (c).

*The later steps: lifting a factor of $\mathcal{T}'$.* Let $L = T'_k$ and $L' = T'_{k+1}$ with $t_i \le k < t_{i+1}$; so $L' \trianglelefteq L$ and $H_{i+1} \cap N \le L' \le L \le H_i \cap N$. We show that $ML$ and $ML'$ are subgroups, that $ML' \trianglelefteq ML$, and that $ML / ML' \cong L / L'$.

- *Subgroups.* $L$ and $L'$ lie in $H_i$, so their elements normalise $M \trianglelefteq H_i$; hence $ML = LM$ and $ML' = L'M$ are subgroups ([[grp.cosets.product-is-subgroup]]).
- *Normality.* Every element of $ML$ is a product of an element of $M$ and an element of $L$, so it is enough that conjugation by each of these maps $ML'$ into itself. For $l \in L$: $l M l^{-1} = M$ and $l L' l^{-1} = L'$, since $L' \trianglelefteq L$. For $x \in M$ and an element $y l'$ of $ML'$ ($y \in M$, $l' \in L'$): $x\, y l'\, x^{-1} = (x y)\,(l' x^{-1} l'^{-1})\, l'$, and $l' x^{-1} l'^{-1} \in M$ because $l' \in H_i$ normalises $M$. So $x (y l') x^{-1} \in ML'$.
- *The intersection.* Dedekind's law with $L' \le L$ gives $L \cap ML' = L \cap L'M = L'(M \cap L)$. Now $M \cap L \le H_{i+1} \cap N \le L'$, because $L \le N$. So $L \cap ML' = L'$.
- *The isomorphism.* Inside the group $ML$, the subgroup $ML'$ is normal and $L$ is a subgroup with $L \cdot ML' = ML$ (it contains $LM = ML$ and lies in $ML$). By [[grp.homs.second-isomorphism]], $ML / ML' = L(ML')/ML' \cong L / (L \cap ML') = L / L'$.

So the inserted terms make a subnormal series from $H_i$ down to $H_{i+1}$ with $1 + (t_{i+1} - t_i)$ factors: one isomorphic to $H_i N / H_{i+1} N$, then one isomorphic to $T'_k / T'_{k+1}$ for each $k$ with $t_i \le k < t_{i+1}$. Doing this for every $i$ gives a subnormal series $\mathcal{H}^{+}$. It refines $\mathcal{H}$: $H_i$ stands at position $i + t_i$, and these positions increase strictly. Its length is $\sum_{i<m} (1 + t_{i+1} - t_i) = m + \ell$, and its factors are, up to isomorphism, the $m$ groups $H_i N / H_{i+1} N$ and the $\ell$ factors of $\mathcal{T}'$, each once.

(d) *The matching.* $\mathcal{H}^{+}$ and $\mathcal{K}^{+}$ both have length $m + \ell$. Match the factor of $\mathcal{H}^{+}$ isomorphic to $H_i N / H_{i+1} N$ with the factor at position $i$ of $\mathcal{K}^{+}$, and the factor isomorphic to $T'_k / T'_{k+1}$ with the factor at position $m + \tau(k)$ of $\mathcal{K}^{+}$, which is $K''_{\tau(k)} / K''_{\tau(k)+1}$. This is a bijection of positions matching isomorphic factors, so $\mathcal{H}^{+}$ and $\mathcal{K}^{+}$ are equivalent. This proves $P(n)$. $\blacksquare$

Part 2 of the theorem follows from part 1 by deleting repeated terms, exactly as in Proof A: that argument uses only that the two refinements are equivalent refinements of the given series, and that those have no repeated terms.

*Uses.* [[grp.series.series-on-subgroups-and-quotients]], [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]], [[grp.cosets.dedekind-law]], [[grp.cosets.product-is-subgroup]], [[grp.series.refinement]], [[x.grp.series.series-and-refinements.12]]; for part 2, the deletion of repeated terms in [[grp.series.schreier-refinement.proof-butterfly-grid]].
*Packaging.* Induction on the length $n$ of the second series, for all groups at once.

**Comparing the two proofs.** Proof A uses the butterfly lemma and gives an explicit, symmetric answer: the formula $H_{i+1}(H_i \cap K_j)$, the length $mn$, the matching $(i,j) \mapsto (j,i)$, and the fact that matched factors are projective, not merely isomorphic. Proof B uses only the first and second isomorphism theorems, Dedekind's law and the series induced on a normal subgroup and on the products $H_i N$ (parts 1 and 2 of [[grp.series.series-on-subgroups-and-quotients]]), through the special case $\mathcal{K} = (G \ge N \ge 1)$ that the lesson on series worked as an exercise; it treats the two series unequally, and the refinements it builds come out of a recursion, so it hides the formula, the length and the projectivity. What Proof B shows that Proof A hides is that the theorem is a consequence of its simplest case: once a series can be refined against one normal subgroup, induction does the rest. That is also why Proof B is the one to reach for in a setting where only "refine against one normal subgroup" is available. Both proofs carry over without change to groups with operators, where every subgroup in sight is required to be invariant ([[grp.series.operator-jordan-holder]]); Proof A also carries over to modular lattices, as the second proof of the next theorem shows.

<!-- unit: kind=proof id=grp.series.refinement-of-normal-series.proof-butterfly-with-normal-terms of=grp.series.refinement-of-normal-series check=attacked -->
**Proof A of the theorem on normal series: the grid with normal terms.**

*Idea.* Every term of the grid is made from the $H_i$ and $K_j$ by intersections and products, and both operations keep normal subgroups normal.

Suppose every $H_i$ and every $K_j$ is normal in $G$. An intersection of two normal subgroups is normal, so $H_i \cap K_j \trianglelefteq G$. For normal subgroups $P$ and $Q$ of $G$ the product $PQ$ is a subgroup, because $PQ = QP$ ([[grp.cosets.product-is-subgroup]]), and it is normal, because $g PQ g^{-1} = (g P g^{-1})(g Q g^{-1}) = PQ$ for $g \in G$. Hence $H_{i,j} = H_{i+1}(H_i \cap K_j) \trianglelefteq G$, and likewise $K_{j,i} \trianglelefteq G$. So $\mathcal{H}^\ast$ and $\mathcal{K}^\ast$ are normal series. By Proof A of [[grp.series.schreier-refinement]] they are equivalent refinements of $\mathcal{H}$ and $\mathcal{K}$ through the matching $\sigma$, and by part 3 of [[grp.series.butterfly-grid]] each matched pair of factors is perspective to one common quotient $X_{i,j}/Y_{i,j}$, so the pair is projective. Deleting repeated terms removes terms and keeps the others, so the reduced series are still normal series. $\blacksquare$

*Uses.* [[grp.series.butterfly-grid]], [[grp.series.schreier-refinement.proof-butterfly-grid]], [[grp.cosets.product-is-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.refinement-of-normal-series.proof-modular-lattice-perspectivity of=grp.series.refinement-of-normal-series check=attacked -->
**Proof B of the theorem on normal series: a computation in a modular lattice.**

*Idea.* Forget the elements. The normal subgroups of $G$ form a modular lattice, and the computation in each cell of the grid uses nothing but the modular law. Group theory enters once, at the end: the second isomorphism theorem makes a perspective pair of quotients isomorphic.

*The lattice.* Let $\mathcal{L}$ be the set of normal subgroups of $G$, ordered by inclusion. For $P, Q \in \mathcal{L}$ write $P \wedge Q = P \cap Q$ and $P \vee Q = PQ$; both lie in $\mathcal{L}$ (Proof A), and they are the greatest lower and least upper bounds of $P$ and $Q$ in $\mathcal{L}$. By [[grp.order.modular-lattice]], $\mathcal{L}$ is modular: if $P \le R$ then $P \vee (Q \wedge R) = (P \vee Q) \wedge R$, which for normal subgroups is Dedekind's law $P(Q \cap R) = PQ \cap R$ ([[grp.cosets.dedekind-law]]).

*The chains.* The series $\mathcal{H}$ and $\mathcal{K}$ are chains $G = H_0 \ge \cdots \ge H_m = 1$ and $G = K_0 \ge \cdots \ge K_n = 1$ in $\mathcal{L}$, with $G$ the greatest element and $1$ the least. Put $H_{i,j} = H_{i+1} \vee (H_i \wedge K_j)$ for $i < m$ and $0 \le j \le n$. Then $H_{i,0} = H_{i+1} \vee (H_i \wedge G) = H_{i+1} \vee H_i = H_i$, because $H_{i+1} \le H_i$; and $H_{i,n} = H_{i+1} \vee (H_i \wedge 1) = H_{i+1} \vee 1 = H_{i+1}$. If $j \le j'$ then $K_{j'} \le K_j$, so $H_i \wedge K_{j'} \le H_i \wedge K_j$ and $H_{i,j'} \le H_{i,j}$. So, listed with $i$ outer and $j$ inner as in part 2 of [[grp.series.butterfly-grid]], the $H_{i,j}$ form a chain of length $mn$ in $\mathcal{L}$, which passes through $H_i$ at position $in$ for every $i \le m$; that is the index condition for a refinement of $\mathcal{H}$. Every term lies in $\mathcal{L}$, so it is normal in $G$, and in particular normal in the term before it: the chain is a normal series. The same holds for the $K_{j,i} = K_{j+1} \vee (K_j \wedge H_i)$, with the letters exchanged.

*The cell.* Fix $i < m$ and $j < n$, and write

$$u = H_i \wedge K_j, \qquad w = H_{i+1} \vee (H_i \wedge K_{j+1}) = H_{i,j+1}, \qquad d = (H_{i+1} \wedge K_j) \vee (H_i \wedge K_{j+1}) .$$

So $u = X_{i,j}$ and $d = Y_{i,j}$. Two equalities hold in any modular lattice.

- $u \vee w = H_{i,j}$. Indeed $u \vee w = H_{i+1} \vee (H_i \wedge K_{j+1}) \vee (H_i \wedge K_j) = H_{i+1} \vee (H_i \wedge K_j)$, because $H_i \wedge K_{j+1} \le H_i \wedge K_j$ and $x \vee y = y$ whenever $x \le y$.
- $u \wedge w = d$. Put $p = H_i \wedge K_{j+1}$, so $p \le u$. The modular law gives $p \vee (H_{i+1} \wedge u) = (p \vee H_{i+1}) \wedge u$. On the left, $H_{i+1} \wedge u = H_{i+1} \wedge H_i \wedge K_j = H_{i+1} \wedge K_j$, since $H_{i+1} \le H_i$; so the left side is $d$. The right side is $w \wedge u$.

So the interval from $w = H_{i,j+1}$ up to $H_{i,j} = u \vee w$ and the interval from $d = u \wedge w$ up to $u$ are the two opposite sides of the parallelogram with corners $u \wedge w$, $u$, $w$, $u \vee w$. The elements $u$ and $d$ do not change when the letters $H$ and $K$ are exchanged, so the same holds for $K_{j,i+1}$ and $K_{j,i}$.

*Back to groups.* For normal subgroups $P$ and $Q$ of $G$, the quotients $PQ/Q$ and $P/(P \cap Q)$ are perspective (case 1 of [[grp.series.perspective-factors]] with $A = PQ$, $B = Q$, $C = P$), hence isomorphic by [[grp.homs.second-isomorphism]]. With $P = u$ and $Q = w$ this says that $H_{i,j}/H_{i,j+1}$ is perspective to $X_{i,j}/Y_{i,j}$, and likewise $K_{j,i}/K_{j,i+1}$. What remains is bookkeeping of positions, which uses neither elements nor the grid theorem: the bijection $\sigma(in + j) = jm + i$ of $\lbrace 0, \dots, mn - 1 \rbrace$ sends the $(i,j)$ factor of the first chain to the $(j,i)$ factor of the second, which is isomorphic to it, so the two refinements are equivalent; and deleting repeated terms, as in Proof A of [[grp.series.schreier-refinement]], removes the same number of trivial factors from each side and keeps the remaining terms, which are still normal in $G$. $\blacksquare$

*Uses.* [[grp.order.modular-lattice]], [[grp.cosets.dedekind-law]], [[grp.homs.second-isomorphism]], [[grp.series.perspective-factors]], [[grp.series.refinement]], [[grp.series.schreier-refinement.proof-butterfly-grid]] (for the bookkeeping of positions only).
*Packaging.* Direct; a computation in a lattice, then one translation.

**Comparing the two proofs.** They compute the same thing: the two equalities of Proof B are those of Step 4 of the grid proof. The difference is in what is used and where. Proof A works with elements and needs, in each cell, only the normalities that make the products subgroups; that is why the grid theorem holds for subnormal series, where the subgroups involved do not lie in any modular lattice given in advance. Proof B uses no elements until its last paragraph. It shows that the refinement theorem, with its projectivity, is a statement about two finite chains in a modular lattice, true for submodules of a module and for normal subgroups invariant under a set of operators alike, and that the group theory needed is exactly the second isomorphism theorem. Proof B does not apply as written to subnormal series: the lattice of all subgroups of a group need not be modular ([[grp.order.false-subgroup-lattice-modular]]), and the join of two subgroups need not be their product. Exercise 16 runs Proof B's construction in the lattice of all subgroups of $A_4$ and finds where it breaks.

<!-- unit: kind=proof id=grp.series.refine-to-composition-series.proof-refine-against-a-composition-series of=grp.series.refine-to-composition-series check=attacked -->
**Proof A of the theorem on refining to a composition series: against a composition series.**

*Idea.* Refine the given series and a composition series until they are equivalent. A composition series cannot be properly refined, so its refinement only repeats terms and has exactly $n$ non-trivial factors, all simple. The refinement of the given series then has the same non-trivial factors, and deleting its repetitions leaves a composition series.

*Part 1.* Let $\mathcal{C} : G = C_0 > C_1 > \cdots > C_n = 1$ be a composition series and $\mathcal{S} : G = S_0 > S_1 > \cdots > S_k = 1$ a subnormal series without repeated terms. If $G = 1$, both have length $0$ (a series of the trivial group without repetition has the single term $1$), and $\mathcal{S}$ is itself a composition series. Let $G \ne 1$, so $n, k \ge 1$. By [[grp.series.schreier-refinement]] there are subnormal refinements $\mathcal{C}^\ast$ of $\mathcal{C}$ and $\mathcal{S}^\ast$ of $\mathcal{S}$ that are equivalent, of a common length $\ell$.

*Every term of $\mathcal{C}^\ast$ is a term of $\mathcal{C}$.* A composition series has no repeated terms, and by [[grp.series.composition-iff-unrefinable]] it has no proper refinement that is a subnormal series. The series $\mathcal{C}^\ast$ is a subnormal refinement of $\mathcal{C}$, so it is not proper: every term of $\mathcal{C}^\ast$ is a term of $\mathcal{C}$.

*$\mathcal{C}^\ast$ has exactly $n$ non-trivial factors, the factors of $\mathcal{C}$.* Since $\mathcal{C}^\ast$ refines $\mathcal{C}$, there are positions $0 = j_0 < j_1 < \cdots < j_n = \ell$ with $C^\ast_{j_i} = C_i$ ([[grp.series.refinement]]); $C_i$ may stand at other positions too, but we use these. Fix $i < n$ and put $p = j_i$ and $q = j_{i+1}$. A term $C^\ast_r$ with $p \le r \le q$ satisfies $C_{i+1} \le C^\ast_r \le C_i$ and is a term $C_s$ of $\mathcal{C}$; since $\mathcal{C}$ decreases strictly, $s = i$ or $s = i + 1$. So positions $p, \dots, q$ hold $C_i$ some number of times and then $C_{i+1}$ some number of times; exactly one of the $q - p$ factors at positions $p, \dots, q - 1$ is $C_i / C_{i+1}$, which is simple, and the others are trivial. The ranges $j_i \le r < j_{i+1}$, for $0 \le i < n$, divide the factor positions $0, \dots, \ell - 1$ among themselves, each position in exactly one range. Over all $i$: $n$ simple factors and $\ell - n$ trivial ones.

*The refinement of $\mathcal{S}$.* By the equivalence, $\mathcal{S}^\ast$ also has $n$ factors isomorphic to simple groups, hence simple, and $\ell - n$ trivial factors. Let $\mathcal{S}^{\ast\ast}$ be the reduced series of $\mathcal{S}^\ast$ (delete repeated terms, as in Proof A of the refinement theorem). It is a subnormal series without repetition whose factors are the $n$ non-trivial factors of $\mathcal{S}^\ast$, all simple: a composition series of $G$. It refines $\mathcal{S}$, because $\mathcal{S}$ has no repeated terms and the reduced series keeps one copy of each term, in order. Since $\mathcal{S}$ is a subsequence of $\mathcal{S}^{\ast\ast}$, which has length $n$, we get $k \le n$.

*Part 2, subnormal subgroups.* Let $A$ be a subnormal subgroup of $G$. If $A = 1$, the series $1$ of length $0$ is a composition series of $A$. Otherwise there is a chain $A = A_d \trianglelefteq A_{d-1} \trianglelefteq \cdots \trianglelefteq A_0 = G$ ([[grp.series.subnormal-subgroup]]). Append the term $1$ and delete repeated terms: the result is a subnormal series of $G$ without repetition that has $A$ as a term. By part 1 it refines to a composition series $\mathcal{C}'$ of $G$, and $A$, being a term of the series refined, is a term of $\mathcal{C}'$, say $A = C'_p$. Then $A = C'_p > C'_{p+1} > \cdots > C'_n = 1$ is a subnormal series of $A$ whose factors are factors of $\mathcal{C}'$, so simple: a composition series of $A$.

*Part 2, quotients.* Let $N \trianglelefteq G$. If $N = G$, the trivial group $G/N$ has the composition series of length $0$. Otherwise $G > N \ge 1$, with the last term deleted if $N = 1$, is a subnormal series without repetition; refine it to a composition series $\mathcal{C}'$ of $G$ with $N = C'_p$. By part 2 of [[grp.series.splicing-series]], with $Q_i = C'_i / N$ for $i \le p$, the series $G/N = C'_0/N > C'_1/N > \cdots > C'_p/N = 1$ is a subnormal series of $G/N$, and by part 1 of the same theorem its factors are isomorphic to $C'_i / C'_{i+1}$ for $i < p$, so they are simple. It is a composition series of $G/N$. $\blacksquare$

*Uses.* [[grp.series.schreier-refinement]], [[grp.series.composition-iff-unrefinable]], [[grp.series.composition-series]], [[grp.series.subnormal-subgroup]], [[grp.series.splicing-series]], [[grp.series.refinement]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.refine-to-composition-series.proof-induct-through-the-first-term of=grp.series.refine-to-composition-series check=attacked -->
**Proof B of part 1: through the first term, by induction on $n$.**

*Idea.* The second term $N = S_1$ of the given series is a proper normal subgroup. A composition series of $G$ cut along $N$ gives composition series of $N$ and of $G/N$ whose lengths add up to $n$, so $N$ has a composition series of length less than $n$; induction inside $N$ handles the rest of the given series, and splicing puts the pieces together.

We prove part 1 by strong induction on $n$, for all groups at once. If $n = 0$ then $G = 1$, and a series of the trivial group without repetition is the series $1$ of length $0$, which is a composition series. Let $n \ge 1$, so $G \ne 1$, and let $\mathcal{S} : G = S_0 > S_1 > \cdots > S_k = 1$ be a subnormal series without repetition; $k \ge 1$. Put $N = S_1$, a normal subgroup of $G$ with $N \ne G$.

By part (b) of [[x.grp.series.composition-series.13]], applied to a composition series of $G$ of length $n$ and to $N$, the groups $N$ and $G/N$ have composition series of lengths $a$ and $b$ with $a + b = n$. That exercise assumes only that $G$, finite or not, has a composition series and that $N \trianglelefteq G$; its solution uses the series induced on $N$ and on $G/N$, the second and third isomorphism theorems and Dedekind's law, and not the refinement theorem, so Proof B does not depend on the refinement theorem. Since $G/N \ne 1$, its composition series has length $b \ge 1$, so $a \le n - 1$.

The tail $N = S_1 > \cdots > S_k = 1$ is a subnormal series of $N$ without repetition, of length $k - 1$. By the induction hypothesis for $N$, $k - 1 \le a$, and the tail has a refinement $\mathcal{C}_N$ that is a composition series of $N$. Let $G/N = Q_0 > \cdots > Q_b = 1$ be a composition series of $G/N$. Splicing it with $\mathcal{C}_N$ ([[grp.series.splicing-series]], part 1) gives a subnormal series of $G$ whose factors are those of the two series, all simple: a composition series of $G$. Its terms above $N$ are the preimages of the $Q_i$, beginning with $G = S_0$; its term $N = S_1$ comes next after them; and below $N$ it is $\mathcal{C}_N$, which contains $S_2, \dots, S_k$ in order. So it refines $\mathcal{S}$. Finally $k \le a + 1 \le a + b = n$. $\blacksquare$

Part 2 then follows from part 1 exactly as in Proof A.

*Uses.* [[x.grp.series.composition-series.13]], [[grp.series.splicing-series]], [[grp.series.composition-series]].
*Packaging.* Strong induction on the length $n$ of a composition series, for all groups at once.

**Comparing the two proofs.** Proof A needs the refinement theorem and nothing about how a composition series meets a normal subgroup; its mechanism is to compare the given series with a reference series that cannot be refined, so that every new factor on the reference side is trivial. Proof B avoids the refinement theorem and uses instead the finer fact, proved in the lesson on composition series, that cutting a composition series along a normal subgroup sends each of its factors to exactly one side; it then peels off one term of the given series at a time. Proof A generalises unchanged to any setting with a refinement theorem (chief series, groups with operators); Proof B shows that the length bound is already a consequence of the behaviour of composition series under one normal subgroup. For finite groups there is a third route, from the lesson on composition series: refine while possible, and stop because a series without repetition has length at most $\log_2 |G|$ ([[grp.series.composition-series-through-a-normal-subgroup.proof-refine-until-the-length-bound]]); it needs a bound that an infinite group does not supply in advance.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-grid-in-d4 check=attacked,script -->
**Example (a grid with a subnormal series that is not normal).** Permutations compose right to left, $(\sigma\tau)(x) = \sigma(\tau(x))$, as everywhere in this library. Label the corners of a square $1, 2, 3, 4$ anticlockwise, and let $r = (1\,2\,3\,4)$ and $s = (2\,4)$, so that $D_4 = \lbrace e, r, r^2, r^3, s, rs, r^2 s, r^3 s \rbrace$ with $r^2 = (1\,3)(2\,4)$, $rs = (1\,2)(3\,4)$, $r^2 s = (1\,3)$ and $r^3 s = (1\,4)(2\,3)$. Take

$$\mathcal{H}:\ D_4 \ \ge\ \langle r \rangle \ \ge\ 1, \qquad \mathcal{K}:\ D_4 \ \ge\ \langle r^2, s \rangle \ \ge\ \langle s \rangle \ \ge\ 1 .$$

Here $\langle r^2, s \rangle = \lbrace e, r^2, s, r^2 s \rbrace$. Both are subnormal: $\langle r \rangle$ has index $2$ in $D_4$, and so does each term of $\mathcal{K}$ in the one before, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]); the last term $1$ of $\mathcal{H}$ has index $4$ in $\langle r \rangle$, but $1$ is normal in every group. The series $\mathcal{K}$ is not a normal series, because $\langle s \rangle$ is not normal in $D_4$: $r s r^{-1} = r^2 s \notin \langle s \rangle$. So $m = 2$, $n = 3$ and the grid has $6$ cells.

*The terms $H_{i,j} = H_{i+1}(H_i \cap K_j)$.* For $i = 0$: $\langle r \rangle K_j$, which is $D_4$ for $j = 0, 1, 2$ (each $K_j$ with $j \le 2$ contains $s \notin \langle r \rangle$, and a subgroup strictly containing $\langle r \rangle$ is $D_4$) and $\langle r \rangle$ for $j = 3$. For $i = 1$: $\langle r \rangle \cap K_j$, which is $\langle r \rangle$, $\langle r^2 \rangle$, $1$, $1$ for $j = 0, 1, 2, 3$. So

$$\mathcal{H}^\ast:\ D_4 \ \ge\ D_4 \ \ge\ D_4 \ \ge\ \langle r \rangle \ \ge\ \langle r^2 \rangle \ \ge\ 1 \ \ge\ 1, \qquad \text{factors } 1, 1, C_2, C_2, C_2, 1 .$$

*The terms $K_{j,i} = K_{j+1}(K_j \cap H_i)$.* For $j = 0$: $\langle r^2, s \rangle H_i$, which is $D_4$, $D_4$, $\langle r^2, s \rangle$ for $i = 0, 1, 2$. For $j = 1$: $\langle s \rangle (\langle r^2, s \rangle \cap H_i)$, which is $\langle r^2, s \rangle$, $\langle s \rangle \langle r^2 \rangle = \langle r^2, s \rangle$, $\langle s \rangle$. For $j = 2$: $\langle s \rangle \cap H_i$, which is $\langle s \rangle$, $1$, $1$. So

$$\mathcal{K}^\ast:\ D_4 \ \ge\ D_4 \ \ge\ \langle r^2, s \rangle \ \ge\ \langle r^2, s \rangle \ \ge\ \langle s \rangle \ \ge\ 1 \ \ge\ 1, \qquad \text{factors } 1, C_2, 1, C_2, C_2, 1 .$$

*The matching.* The $(i,j)$ factor of $\mathcal{H}^\ast$ stands at position $3i + j$, the $(j,i)$ factor of $\mathcal{K}^\ast$ at position $2j + i$. The three non-trivial pairs are: $(0,2)$, $D_4/\langle r \rangle$, with $(2,0)$, $\langle s \rangle / 1$; $(1,0)$, $\langle r \rangle / \langle r^2 \rangle$, with $(0,1)$, $D_4 / \langle r^2, s \rangle$; and $(1,1)$, $\langle r^2 \rangle / 1$, with $(1,1)$, $\langle r^2, s \rangle / \langle s \rangle$. The top factor of $\mathcal{H}$ is matched with the bottom factor of $\mathcal{K}$. That pair is perspective directly: $\langle s \rangle \le D_4$, $D_4 = \langle r \rangle \langle s \rangle$ and $\langle r \rangle \cap \langle s \rangle = 1$.

The series $\mathcal{K}$ was already a composition series, and $\mathcal{K}^\ast$ only repeats its terms. Deleting the repetitions gives $D_4 > \langle r \rangle > \langle r^2 \rangle > 1$ and $D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$, two composition series with three factors $C_2$ each.

<!-- unit: kind=example id=grp.series.eg-grid-in-z check=attacked -->
**Example (an infinite group).** In $\mathbb{Z}$ take $\mathcal{H} : \mathbb{Z} \ge 2\mathbb{Z} \ge 0$ and $\mathcal{K} : \mathbb{Z} \ge 3\mathbb{Z} \ge 0$. Their factors are $C_2, \mathbb{Z}$ and $C_3, \mathbb{Z}$ (using $2\mathbb{Z} \cong \mathbb{Z} \cong 3\mathbb{Z}$), so they are not equivalent. For integers $a, b \ge 1$, $a\mathbb{Z} + b\mathbb{Z} = \gcd(a,b)\mathbb{Z}$ and $a\mathbb{Z} \cap b\mathbb{Z} = \operatorname{lcm}(a,b)\mathbb{Z}$. The grid gives $H_{0,1} = 2\mathbb{Z} + 3\mathbb{Z} = \mathbb{Z}$ and $H_{1,1} = 2\mathbb{Z} \cap 3\mathbb{Z} = 6\mathbb{Z}$, and symmetrically for $\mathcal{K}$:

$$\mathcal{H}^\ast:\ \mathbb{Z} \ge \mathbb{Z} \ge 2\mathbb{Z} \ge 6\mathbb{Z} \ge 0, \qquad \mathcal{K}^\ast:\ \mathbb{Z} \ge \mathbb{Z} \ge 3\mathbb{Z} \ge 6\mathbb{Z} \ge 0,$$

with factors $1, C_2, C_3, \mathbb{Z}$ and $1, C_3, C_2, \mathbb{Z}$. After deleting repetitions: $\mathbb{Z} > 2\mathbb{Z} > 6\mathbb{Z} > 0$ and $\mathbb{Z} > 3\mathbb{Z} > 6\mathbb{Z} > 0$. Neither is a composition series, since the factor $6\mathbb{Z} \cong \mathbb{Z}$ is not simple, and no refinement ever will be: $\mathbb{Z}$ has no composition series ([[grp.series.false-every-group-has-a-composition-series]]). The theorem still applies, because it needs no finiteness. Each refinement has exactly one infinite factor, as every series of $\mathbb{Z}$ does. Every term is $a\mathbb{Z}$ for some $a \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]), and the first term $\mathbb{Z}$ is not $0$; let $A$ be the last term other than $0$. The factor $A/0 \cong A \cong \mathbb{Z}$ is infinite. Every factor above it is $a\mathbb{Z}/b\mathbb{Z}$ with $b \ne 0$, so $a$ divides $b$ and the factor has order $b/a$; every factor below it is $0/0$. Exercise 14 proves the same count, that two series with cyclic factors have equally many infinite factors, for any group, under an assumption about refinements that part (a) of [[x.grp.series.series-and-refinements.16]] proves.

<!-- unit: kind=example id=grp.series.eg-unrefinable-chains-in-s4 check=attacked,script -->
**Example (unrefinable chains of subgroups of $S_4$).** Drop "subnormal" and look at chains of subgroups from $S_4$ down to $1$ that cannot be refined by any subgroup, normal or not. Two of them are

$$S_4 > S_3 > C_3 > 1 \qquad\text{and}\qquad S_4 > A_4 > V_4 > \langle (1\,2)(3\,4) \rangle > 1,$$

where $S_3$ is the stabiliser of the point $4$ and $C_3 = \langle (1\,2\,3) \rangle$. They have lengths $3$ and $4$. The script lists every unrefinable chain of subgroups of $S_4$: they have length $3$, with indices $2, 3, 4$ in some order, or length $4$, with indices $2, 2, 2, 3$ in some order. So neither the length nor the list of indices is the same for all of them. The refinement theorem is silent here because a chain such as $S_4 > S_3 > C_3 > 1$ is not a subnormal series ($S_3$ is not normal in $S_4$); [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]] shows, in $A_4$, where the argument breaks without normality.

<!-- unit: kind=false-statement id=grp.series.false-two-series-have-a-common-refinement check=attacked,script -->
**False: "any two subnormal series of a group have a common refinement."**

*Why it is tempting.* The theorem gives refinements with the same factors, and in a cyclic group of prime-power order, whose subgroups form a chain, any two series do have a common refinement.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$, with the series $V_4 > \langle a \rangle > 1$ and $V_4 > \langle b \rangle > 1$. A common refinement would be a chain of subgroups containing both $\langle a \rangle$ and $\langle b \rangle$ as terms, and any two terms of a chain are comparable; but neither of $\langle a \rangle$ and $\langle b \rangle$ contains the other. In fact neither series has a proper refinement at all, since no subgroup lies strictly between $V_4$ and a subgroup of order $2$, or between that subgroup and $1$.

Order $4$ is the least possible among non-trivial groups. A group of order $2$ or $3$ has only the subgroups $1$ and $G$, so any series is $G$ repeated some number of times and then $1$ repeated some number of times, and two such series have the common refinement that repeats $G$ and $1$ as often as the more generous of the two. (The trivial group is degenerate: its series $1$ of length $0$ refines only to itself, so it has no common refinement with $1 \ge 1$.)

*Where the argument fails.* The refinement theorem produces two different refinements with matching factors, not one refinement of both. In the witness the two grid refinements are $V_4 \ge V_4 \ge \langle a \rangle \ge 1 \ge 1$ and $V_4 \ge V_4 \ge \langle b \rangle \ge 1 \ge 1$: equivalent, with different terms.

<!-- unit: kind=false-statement id=grp.series.false-grid-refinements-have-no-repetitions check=attacked,script -->
**False: "if two subnormal series have no repeated terms, neither do their grid refinements."**

*Why it is tempting.* Each new term $H_{i+1}(H_i \cap K_j)$ looks like a genuinely new subgroup, built from two different series.

*Witness.* In $\mathbb{Z}/6$ take $\mathcal{H} : \mathbb{Z}/6 > \langle 3 \rangle > 0$ and $\mathcal{K} : \mathbb{Z}/6 > \langle 2 \rangle > 0$, where $\langle 3 \rangle = \lbrace 0, 3 \rbrace$ and $\langle 2 \rangle = \lbrace 0, 2, 4 \rbrace$. Then $H_{0,0} = \mathbb{Z}/6$ and $H_{0,1} = \langle 3 \rangle + (\mathbb{Z}/6 \cap \langle 2 \rangle) = \langle 3 \rangle + \langle 2 \rangle = \mathbb{Z}/6$, a repetition. In full, $\mathcal{H}^\ast$ is $\mathbb{Z}/6 \ge \mathbb{Z}/6 \ge \langle 3 \rangle \ge 0 \ge 0$ and $\mathcal{K}^\ast$ is $\mathbb{Z}/6 \ge \mathbb{Z}/6 \ge \langle 2 \rangle \ge 0 \ge 0$.

The least order of a witness is $4$. In a group of order $2$ or $3$ the only series without repetition is $G > 1$, and its grid against itself is itself. In $C_4$ and in $V_4$, every pair of series without repetition of length $2$ gives repeated terms on both sides; for instance in $V_4$ the series through $\langle a \rangle$ and through $\langle b \rangle$ give $V_4 \ge V_4 \ge \langle a \rangle \ge 1 \ge 1$.

*Where the argument fails.* The grid refinements have length $mn$, but in a finite group the orders of the factors multiply to $|G|$ ([[grp.series.order-from-factors]]), so there are at most as many non-trivial factors as prime factors of $|G|$, counted with multiplicity. Here $mn = 4$ and $|G| = 6$ has two prime factors, so at least two factors must be trivial. Part 2 of the theorem deletes them.

<!-- unit: kind=false-statement id=grp.series.false-maximal-chains-of-subgroups-have-equal-length check=attacked,script -->
**False: "the refinement theorem holds for chains of arbitrary subgroups, with indices in place of factors; in particular all unrefinable chains of subgroups of a finite group have the same length."** (The hypothesis "subnormal" dropped.)

*Why it is tempting.* The indices along a chain multiply to $|G|$, as the orders of the factors of a series do, and the grid formula $H_{i+1}(H_i \cap K_j)$ can be written down for any two chains.

*Witness.* $A_4$, with the chains

$$A_4 > C_3 > 1 \qquad\text{and}\qquad A_4 > V_4 > C_2 > 1,$$

where $C_3 = \langle (1\,2\,3) \rangle$ and $C_2 = \langle (1\,2)(3\,4) \rangle$. Neither can be refined. A subgroup strictly between $C_3$ and $A_4$ would have order $6$, and $A_4$ has none ([[grp.permutations.a4-no-subgroup-of-order-6]]); a subgroup strictly between $V_4$ and $A_4$ would have order a multiple of $4$ dividing $12$ and strictly between $4$ and $12$ (Lagrange's theorem [[grp.cosets.lagrange]] in the subgroup and in $A_4$), and there is no such number; the other steps have prime index. The chains have lengths $2$ and $3$, and indices $4, 3$ and $3, 2, 2$, which are not rearrangements of each other. A refinement of an unrefinable chain only repeats terms, which adds steps of index $1$; so no refinements of the two chains have the same indices, in any order, and both clauses of the statement fail.

Order $12$ is the least possible, and $A_4$ is the only witness of order $12$, for both clauses. The script checks all $19$ groups of order less than $12$, which by [[grp.classification.order-up-to-15]] are all groups of those orders up to isomorphism, and all five groups of order $12$. In each of them except $A_4$, all unrefinable chains of subgroups have the same length, and also the same multiset of indices. That gives the first clause there as well: refine two chains, each until no subgroup can be inserted between consecutive distinct terms, keeping the repeated terms they already have; repeat a term of the one with fewer steps until the lengths agree. Each refined chain then consists of an unrefinable chain together with some steps of index $1$, so the two have the same length and the same indices up to order. (By a theorem of Iwasawa, not proved in this library, a finite group has all its unrefinable chains of subgroups of the same length exactly when it is supersolvable, [[grp.solvable.supersolvable-group]]; the groups of order less than $12$ all are.)

*Where the argument fails.* Run the grid on the two chains: $H_{0,2} = C_3 (A_4 \cap C_2) = C_3 C_2$, a set of $6$ elements, which is not a subgroup because $A_4$ has no subgroup of order $6$. The proof that $H_{i+1}(H_i \cap K_j)$ is a subgroup uses that $H_{i+1}$ is normal in $H_i$, and the butterfly lemma needs both normalities.

<!-- unit: kind=false-statement id=grp.series.false-equivalent-refinements-match-in-order check=attacked,script -->
**False: "the refinements in the refinement theorem can be chosen so that their factors agree position by position."**

*Why it is tempting.* Equivalent series are often drawn side by side, and in the case $S_4$ of the opening pair the two refinements reduce to the same series.

*Witness.* $\mathbb{Z}/6$ with $\mathcal{H} : \mathbb{Z}/6 > \langle 3 \rangle > 0$, with factors $C_3, C_2$ from the top, and $\mathcal{K} : \mathbb{Z}/6 > \langle 2 \rangle > 0$, with factors $C_2, C_3$. The only subgroups of $\mathbb{Z}/6$ are $0$, $\langle 3 \rangle$, $\langle 2 \rangle$ and $\mathbb{Z}/6$, and none lies strictly between two consecutive terms of either series; so every refinement of $\mathcal{H}$ only repeats terms, and its non-trivial factors are $C_3$ and then $C_2$; every refinement of $\mathcal{K}$ has $C_2$ and then $C_3$. If two refinements agreed position by position, the first non-trivial factor of each would stand at the same position and be isomorphic, but one is $C_3$ and the other $C_2$. The grid refinements have factors $1, C_3, C_2, 1$ and $1, C_2, C_3, 1$; the matching $\sigma$ sends position $1$, cell $(0,1)$, to position $2$, cell $(1,0)$.

*Where the argument fails.* Equivalence allows any bijection of positions, and the bijection the grid provides is $(i,j) \mapsto (j,i)$, which moves positions. The theorem says nothing about the order in which the factors appear.

<!-- unit: kind=false-statement id=grp.series.false-isomorphic-factors-are-projective check=attacked,script -->
**False: "two isomorphic quotients of subgroups of a group are projective."**

*Why it is tempting.* Projective quotients are isomorphic, and the refinement theorem matches factors that are both.

*Witness.* $C_4 = \lbrace e, g, g^2, g^3 \rbrace$, with the quotients $C_4 / \langle g^2 \rangle$ and $\langle g^2 \rangle / 1$, both of order $2$. The subgroups of $C_4$ form a chain $1 < \langle g^2 \rangle < C_4$. In a chain the product of two subgroups is the larger of them and the intersection the smaller. Let $A/B$ with $B \ne A$ be perspective to $C/D$. In case 1 of the definition, $C \le A$ and $A = BC$ is the larger of $B$ and $C$; as $B \ne A$, this forces $C = A$, and then $D = B \cap A = B$. In case 2, $A \le C$ and $B = D \cap A$; as $B \ne A$, $B$ is the smaller of $D$ and $A$, so $D = B$, and then $C = DA = A$. Either way $C/D$ is $A/B$ itself. So a non-trivial quotient of subgroups of $C_4$ is perspective, and hence projective, only to itself.

$C_4$ is the smallest witness. The trivial group has no non-trivial quotient of subgroups; in a group of order $2$ or $3$ the only one is $G/1$. In all three, every trivial quotient $A/A$ is projective to $1/1$ (with $C = 1 \le A$, $A = A \cdot 1$, $1 = A \cap 1$). In $V_4$ every quotient of order $2$ is projective to every other, as the script checks.

*Where the argument fails.* Projectivity remembers where the quotient sits in the lattice of subgroups; isomorphism forgets it. The refinement theorem gives the finer relation, and that is what passes to operator groups and modules, where isomorphic factors in different places need not be related.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\mathbb{Z}/30$, written additively, let $\langle d \rangle$ be the subgroup of multiples of $d$. Compute the grid refinements of

$$\mathcal{H}:\ \mathbb{Z}/30 > \langle 2 \rangle > \langle 6 \rangle > 0 \qquad\text{and}\qquad \mathcal{K}:\ \mathbb{Z}/30 > \langle 5 \rangle > \langle 15 \rangle > 0,$$

list the factors of each, and say which factor of one is matched with which factor of the other.

<details>
<summary>Solution</summary>

**Answer.** $\mathcal{H}^\ast$ is $\mathbb{Z}/30, \mathbb{Z}/30, \mathbb{Z}/30, \langle 2 \rangle, \langle 2 \rangle, \langle 6 \rangle, \langle 6 \rangle, 0, 0, 0$, with factors $1, 1, C_2, 1, C_3, 1, C_5, 1, 1$. $\mathcal{K}^\ast$ is $\mathbb{Z}/30, \mathbb{Z}/30, \mathbb{Z}/30, \langle 5 \rangle, \langle 5 \rangle, \langle 15 \rangle, \langle 15 \rangle, 0, 0, 0$, with factors $1, 1, C_5, 1, C_3, 1, C_2, 1, 1$. The non-trivial matches are $(\mathbb{Z}/30)/\langle 2 \rangle \leftrightarrow \langle 15 \rangle / 0$ (both $C_2$), $\langle 2 \rangle / \langle 6 \rangle \leftrightarrow \langle 5 \rangle / \langle 15 \rangle$ (both $C_3$) and $\langle 6 \rangle / 0 \leftrightarrow (\mathbb{Z}/30)/\langle 5 \rangle$ (both $C_5$).

For divisors $d, d'$ of $30$: $\langle d \rangle$ has order $30/d$, $\langle d \rangle + \langle d' \rangle = \langle \gcd(d, d') \rangle$ and $\langle d \rangle \cap \langle d' \rangle = \langle \operatorname{lcm}(d, d') \rangle$ ([[grp.foundations.subgroups-of-cyclic]]); $\langle 30 \rangle = 0$. With $H_0, \dots, H_3 = \langle 1 \rangle, \langle 2 \rangle, \langle 6 \rangle, \langle 30 \rangle$ and $K_0, \dots, K_3 = \langle 1 \rangle, \langle 5 \rangle, \langle 15 \rangle, \langle 30 \rangle$:

- $H_{0,j} = \langle 2 \rangle + K_j$: $\langle 1 \rangle, \langle 1 \rangle, \langle 1 \rangle, \langle 2 \rangle$ for $j = 0, 1, 2, 3$, since $\gcd(2, 5) = \gcd(2, 15) = 1$.
- $H_{1,j} = \langle 6 \rangle + (\langle 2 \rangle \cap K_j)$: for $j = 1$, $\langle 2 \rangle \cap \langle 5 \rangle = \langle 10 \rangle$ and $\langle 6 \rangle + \langle 10 \rangle = \langle 2 \rangle$; for $j = 2$, $\langle 2 \rangle \cap \langle 15 \rangle = \langle 30 \rangle = 0$. So $\langle 2 \rangle, \langle 2 \rangle, \langle 6 \rangle, \langle 6 \rangle$.
- $H_{2,j} = \langle 6 \rangle \cap K_j$: $\langle 6 \rangle, 0, 0, 0$, since $\operatorname{lcm}(6, 5) = 30$.
- $K_{0,i} = \langle 5 \rangle + H_i$: $\langle 1 \rangle, \langle 1 \rangle, \langle 1 \rangle, \langle 5 \rangle$.
- $K_{1,i} = \langle 15 \rangle + (\langle 5 \rangle \cap H_i)$: $\langle 5 \rangle$; $\langle 15 \rangle + \langle 10 \rangle = \langle 5 \rangle$; $\langle 15 \rangle + 0$; $\langle 15 \rangle$.
- $K_{2,i} = \langle 15 \rangle \cap H_i$: $\langle 15 \rangle, 0, 0, 0$.

The orders along $\mathcal{H}^\ast$ are $30, 30, 30, 15, 15, 5, 5, 1, 1, 1$ and along $\mathcal{K}^\ast$ they are $30, 30, 30, 6, 6, 2, 2, 1, 1, 1$; the factors are cyclic of the quotient orders. The non-trivial cells of $\mathcal{H}^\ast$ are $(0,2)$, $(1,1)$ and $(2,0)$, and the swap $(i,j) \mapsto (j,i)$ sends them to the non-trivial cells $(2,0)$, $(1,1)$ and $(0,2)$ of $\mathcal{K}^\ast$. The given series were already equivalent, with factors $C_2, C_3, C_5$ and $C_5, C_3, C_2$; the grid matches the top of each with the bottom of the other.

**Techniques.** None from the registry. The grid formulas are applied directly, with sums and intersections of subgroups of a cyclic group read off from divisors.

**Where else.** The same divisor arithmetic gives the opening pair ([[grp.series.pair-z12-and-s4]]) and the composition series of cyclic groups ([[grp.series.composition-series-of-cyclic-groups]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** In $S_4$ let $V_4$ be the normal subgroup of order $4$, $a = (1\,2)(3\,4)$ and $b = (1\,3)(2\,4)$. Compute the grid refinements of

$$\mathcal{H}:\ S_4 > A_4 > V_4 > \langle a \rangle > 1 \qquad\text{and}\qquad \mathcal{K}:\ S_4 > V_4 > \langle b \rangle > 1,$$

give the factors of each and the matched pairs of non-trivial factors, and delete the repeated terms. Is either reduced series a normal series of $S_4$?

<details>
<summary>Solution</summary>

**Answer.** $\mathcal{H}^\ast$: $S_4, A_4, A_4, A_4, V_4, V_4, V_4, V_4, V_4, \langle a \rangle, \langle a \rangle, 1, 1$, factors $C_2, 1, 1, C_3, 1, 1, 1, 1, C_2, 1, C_2, 1$. $\mathcal{K}^\ast$: $S_4, A_4, V_4, V_4, V_4, V_4, V_4, V_4, \langle b \rangle, \langle b \rangle, \langle b \rangle, 1, 1$, factors $C_2, C_3, 1, 1, 1, 1, 1, C_2, 1, 1, C_2, 1$. Reduced: $S_4 > A_4 > V_4 > \langle a \rangle > 1$ and $S_4 > A_4 > V_4 > \langle b \rangle > 1$. Neither is a normal series, since $\langle a \rangle$ and $\langle b \rangle$ are not normal in $S_4$.

Here $m = 4$ and $n = 3$. Both series are subnormal: $A_4$ and $V_4$ are normal in $S_4$, and $\langle a \rangle$, $\langle b \rangle$ have index $2$ in $V_4$. The subgroups needed: $V_4 \le A_4$, so $A_4 V_4 = A_4$ and $A_4 \cap V_4 = V_4$; $\langle a \rangle \cap \langle b \rangle = 1$ and $\langle a \rangle \langle b \rangle = V_4$.

- $H_{0,j} = A_4 K_j$: $S_4, A_4, A_4, A_4$ for $j = 0, \dots, 3$.
- $H_{1,j} = V_4 (A_4 \cap K_j)$: $A_4, V_4, V_4, V_4$.
- $H_{2,j} = \langle a \rangle (V_4 \cap K_j)$: $V_4, V_4, \langle a \rangle \langle b \rangle = V_4, \langle a \rangle$.
- $H_{3,j} = \langle a \rangle \cap K_j$: $\langle a \rangle, \langle a \rangle, 1, 1$.
- $K_{0,i} = V_4 H_i$: $S_4, A_4, V_4, V_4, V_4$ for $i = 0, \dots, 4$.
- $K_{1,i} = \langle b \rangle (V_4 \cap H_i)$: $V_4, V_4, V_4, \langle b \rangle \langle a \rangle = V_4, \langle b \rangle$.
- $K_{2,i} = \langle b \rangle \cap H_i$: $\langle b \rangle, \langle b \rangle, \langle b \rangle, 1, 1$.

Listing the $H_{i,j}$ with $j < 3$ in order, and the $K_{j,i}$ with $i < 4$, gives the two series above. The non-trivial factors of $\mathcal{H}^\ast$ are the cells $(0,0)$: $S_4/A_4$; $(1,0)$: $A_4/V_4$; $(2,2)$: $V_4/\langle a \rangle$; $(3,1)$: $\langle a \rangle / 1$. They are matched with the cells $(0,0)$: $S_4/A_4$; $(0,1)$: $A_4/V_4$; $(2,2)$: $\langle b \rangle / 1$; $(1,3)$: $V_4 / \langle b \rangle$ of $\mathcal{K}^\ast$. The series $\mathcal{H}$ was a composition series, so $\mathcal{H}^\ast$ only repeats its terms; $\mathcal{K}$ gained $A_4$.

**Techniques.** None from the registry. The grid formulas are applied directly; each product is read off from inclusions among the five subgroups involved.

**Where else.** [[x.grp.series.schreier-refinement.01]] is the same computation in a cyclic group; [[grp.series.eg-grid-in-d4]] another with a subnormal series that is not normal.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** In $D_4$, with $r$ and $s$ as in [[grp.series.eg-grid-in-d4]], take

$$\mathcal{H}:\ D_4 > \langle r^2, s \rangle > \langle s \rangle > 1 \qquad\text{and}\qquad \mathcal{K}:\ D_4 > \langle r^2, rs \rangle > \langle rs \rangle > 1 .$$

For the cell $(1,1)$: (a) list the elements of $H_{1,1}$, $H_{1,2}$, $K_{1,1}$, $K_{1,2}$, $X_{1,1} = H_1 \cap K_1$ and $Y_{1,1}$; (b) list the cosets in $H_{1,1}/H_{1,2}$ and in $K_{1,1}/K_{1,2}$, and write down the isomorphism between them that passes through $X_{1,1}/Y_{1,1}$; (c) is the rule $x H_{1,2} \mapsto x K_{1,2}$ a map from $H_{1,1}/H_{1,2}$ to $K_{1,1}/K_{1,2}$? Are the two quotients perspective?

<details>
<summary>Solution</summary>

**Answer.** (a) $H_{1,1} = \lbrace e, r^2, s, r^2 s \rbrace$, $H_{1,2} = \lbrace e, s \rbrace$, $K_{1,1} = \lbrace e, r^2, rs, r^3 s \rbrace$, $K_{1,2} = \lbrace e, rs \rbrace$, $X_{1,1} = \lbrace e, r^2 \rbrace$, $Y_{1,1} = \lbrace e \rbrace$. (b) Cosets $\lbrace e, s \rbrace, \lbrace r^2, r^2 s \rbrace$ and $\lbrace e, rs \rbrace, \lbrace r^2, r^3 s \rbrace$; the isomorphism sends $\lbrace e, s \rbrace \mapsto \lbrace e, rs \rbrace$ and $\lbrace r^2, r^2 s \rbrace \mapsto \lbrace r^2, r^3 s \rbrace$. (c) No, and no.

(a) Both series are subnormal, each term having index $2$ in the one before ([[grp.cosets.index-two-normal]]). $H_1 = \langle r^2, s \rangle$ and $K_1 = \langle r^2, rs \rangle$ meet in $\langle r^2 \rangle$, since $s, r^2 s \notin K_1$. So $H_{1,1} = H_2 (H_1 \cap K_1) = \langle s \rangle \langle r^2 \rangle = \lbrace e, s, r^2, r^2 s \rbrace = H_1$, and $H_{1,2} = \langle s \rangle (H_1 \cap \langle rs \rangle) = \langle s \rangle$, because $rs \notin H_1$. Likewise $K_{1,1} = \langle rs \rangle \langle r^2 \rangle = \lbrace e, rs, r^2, r^3 s \rbrace$ (as $r^2 \cdot rs = r^3 s$) and $K_{1,2} = \langle rs \rangle (K_1 \cap \langle s \rangle) = \langle rs \rangle$. Then $X_{1,1} = \langle r^2 \rangle$ and $Y_{1,1} = (H_2 \cap K_1)(H_1 \cap K_2) = 1 \cdot 1$.

(b) Each coset of $H_{1,2}$ in $H_{1,1}$ contains exactly one element of $X_{1,1}$: $e$ in the first, $r^2$ in the second. That is the perspectivity $H_{1,1} = H_{1,2} X_{1,1}$, $H_{1,2} \cap X_{1,1} = Y_{1,1}$, and the isomorphism $X_{1,1}/Y_{1,1} \to H_{1,1}/H_{1,2}$ is $x \mapsto x H_{1,2}$ ([[grp.homs.second-isomorphism]]). The same holds on the $K$ side. Composing one with the inverse of the other: the coset of $H_{1,2}$ containing $x \in X_{1,1}$ goes to the coset of $K_{1,2}$ containing the same $x$.

(c) No. The coset $\lbrace e, s \rbrace$ can be named $e H_{1,2}$ or $s H_{1,2}$; the rule gives $K_{1,2}$ for the first name and $s K_{1,2} = \lbrace s, s \cdot rs \rbrace$ for the second, which is not even a coset inside $K_{1,1}$, because $s \notin K_{1,1}$. Different names give different answers, so the rule defines no map. The two quotients are not perspective, since perspectivity needs one of $H_{1,1}$, $K_{1,1}$ to contain the other, and neither does. They are projective, through $X_{1,1}/Y_{1,1}$, which is all the grid theorem claims.

**Techniques.** [[tech.slide-across-the-diamond]]: each wing is identified with $X/(X \cap B)$ for the subgroup $B$ below it.

**Where else.** [[grp.homs.butterfly]], of which this cell is an instance; [[x.grp.series.schreier-refinement.11]], where perspectivity is followed through intermediate subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $H_{i+1} \trianglelefteq H_i$ and $K_j \trianglelefteq K_{j-1}$ be subgroups of $G$. Without quoting the butterfly lemma, show that $P = H_{i+1}(H_i \cap K_j)$ and $Q = H_{i+1}(H_i \cap K_{j-1})$ are subgroups of $G$ and that $P \trianglelefteq Q$.

<details>
<summary>Solution</summary>

*Subgroups.* $H_i \cap K_j$ and $H_i \cap K_{j-1}$ are subgroups of $H_i$, and $H_{i+1}$ is normal in $H_i$, so each element of them normalises $H_{i+1}$. So $H_{i+1}(H_i \cap K_j) = (H_i \cap K_j) H_{i+1}$, and a product of two subgroups that permute is a subgroup ([[grp.cosets.product-is-subgroup]]). The same for $Q$. Also $P \le Q$, since $K_j \le K_{j-1}$.

*Normality.* Every element of $Q$ is a product $hx$ with $h \in H_{i+1}$ and $x \in H_i \cap K_{j-1}$, and conjugation by $hx$ is conjugation by $x$ followed by conjugation by $h$. So it is enough to show that conjugation by such $x$ and by such $h$ maps $P$ into $P$.

- Let $x \in H_i \cap K_{j-1}$. Then $x H_{i+1} x^{-1} = H_{i+1}$, because $x \in H_i$. And $x (H_i \cap K_j) x^{-1} = H_i \cap K_j$: it lies in $H_i$ because $x \in H_i$, and in $K_j$ because $x \in K_{j-1}$ and $K_j \trianglelefteq K_{j-1}$. So $x P x^{-1} = (x H_{i+1} x^{-1})(x (H_i \cap K_j) x^{-1}) = P$.
- Let $h \in H_{i+1}$ and let $h'y \in P$, with $h' \in H_{i+1}$ and $y \in H_i \cap K_j$. Then

$$h\,(h' y)\,h^{-1} = (h h')\,(y h^{-1} y^{-1})\, y ,$$

and $y h^{-1} y^{-1} \in H_{i+1}$ because $y \in H_i$ normalises $H_{i+1}$. So $h (h' y) h^{-1} \in H_{i+1}(H_i \cap K_j) = P$.

Hence $P \trianglelefteq Q$. Both normality hypotheses were used: $H_{i+1} \trianglelefteq H_i$ for the subgroups and for conjugation by $h$, $K_j \trianglelefteq K_{j-1}$ for conjugation by $x$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]]: each product is a subgroup because one factor normalises the other.

**Where else.** The normality part of [[grp.homs.butterfly]]; part (a) of [[x.grp.series.series-and-refinements.12]], the case $K_{j-1} = G$, $K_j = N$.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $M$ and $N$ be normal subgroups of $G$.

(a) Without the refinement theorem or the butterfly lemma, find equivalent refinements of $G \ge M \ge 1$ and $G \ge N \ge 1$, and say which factor matches which.
(b) Show that your refinements are the grid refinements.
(c) Let $H \le G$. Write out the butterfly lemma for $A = G$, $A^\ast = N$, $B = H$, $B^\ast = 1$, and say which theorem it becomes.

<details>
<summary>Solution</summary>

(a) $MN$ and $M \cap N$ are normal subgroups of $G$ (a product and an intersection of normal subgroups), and $M \cap N \le M, N \le MN$. Take

$$G \ \ge\ MN \ \ge\ M \ \ge\ M \cap N \ \ge\ 1 \qquad\text{and}\qquad G \ \ge\ MN \ \ge\ N \ \ge\ M \cap N \ \ge\ 1 .$$

Every term is normal in $G$, so each is normal in the one before, and the first refines $G \ge M \ge 1$, the second $G \ge N \ge 1$. The factors are $G/MN$, $MN/M$, $M/(M \cap N)$, $M \cap N$ and $G/MN$, $MN/N$, $N/(M \cap N)$, $M \cap N$. By [[grp.homs.second-isomorphism]], $MN/M \cong N/(M \cap N)$ and $M/(M \cap N) \cong MN/N$. So the bijection that fixes positions $0$ and $3$ and swaps positions $1$ and $2$ matches isomorphic factors, and the two series are equivalent.

(b) Here $m = n = 2$, with $H_1 = M$ and $K_1 = N$. $H_{0,0} = G$, $H_{0,1} = M(G \cap N) = MN$, $H_{1,0} = M$, $H_{1,1} = 1 \cdot (M \cap N) = M \cap N$, and $H_{1,2} = 1$: the first series of (a). Symmetrically $\mathcal{K}^\ast$ is the second. The swap $(i,j) \mapsto (j,i)$ fixes cells $(0,0)$ and $(1,1)$ and exchanges $(0,1)$ and $(1,0)$, which are positions $1$ and $2$ on both sides.

(c) The hypotheses $N \trianglelefteq G$ and $1 \trianglelefteq H$ hold. The four products are $A^\ast(A \cap B) = NH$, $A^\ast(A \cap B^\ast) = N$, $B^\ast(A \cap B) = H$, $B^\ast(A^\ast \cap B) = N \cap H$, so the lemma reads $NH/N \cong H/(N \cap H)$: the second isomorphism theorem. The lemma generalises it from one normal subgroup to two pairs.

**Techniques.** [[tech.slide-across-the-diamond]]: $MN/M$ is compared with $N/(M \cap N)$, and $MN/N$ with $M/(M \cap N)$.

**Where else.** [[x.grp.series.series-and-refinements.12]], the case where only one of the two series is $G \ge N \ge 1$; [[grp.homs.butterfly]].

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ have a composition series.

(a) Show that all composition series of $G$ have the same length.
(b) Let $S$ be a subnormal subgroup of $G$ with $S \ne G$. Show that every composition series of $S$ is shorter than every composition series of $G$.

<details>
<summary>Solution</summary>

(a) Let $\mathcal{C}$ and $\mathcal{C}'$ be composition series of lengths $n$ and $n'$. A composition series has no repeated terms ([[grp.series.composition-series]]), so $\mathcal{C}'$ is a subnormal series without repetition, and part 1 of [[grp.series.refine-to-composition-series]], applied with $\mathcal{C}$, gives $n' \le n$. Exchanging the two gives $n \le n'$.

(b) Let $n$ be the common length from (a). $G \ne 1$ because $S \ne G$, so $n \ge 1$. If $S = 1$, its only composition series has length $0 < n$. Otherwise take a chain $S = S_d \trianglelefteq \cdots \trianglelefteq S_0 = G$, append $1$ and delete repeated terms: a subnormal series of $G$ without repetition with $S$ as a term. By the theorem it refines to a composition series $\mathcal{C}$ of $G$, which has length $n$ by (a), and $S = C_p$ for some $p$ with $p \ge 1$, since $C_0 = G \ne S$. Then $C_p > \cdots > C_n = 1$ is a composition series of $S$ of length $n - p < n$, and by (a) applied to $S$ every composition series of $S$ has this length.

**Techniques.** None from the registry. Both parts apply the length bound of the theorem on refining to a composition series, once in each direction in (a).

**Where else.** The Jordan–Hölder theorem [[grp.series.jordan-holder]] gives the same factors as well as the same length; [[grp.series.length-additive]] refines (b) for normal subgroups; [[x.grp.series.composition-series.13]] reaches the lengths for a normal subgroup and its quotient directly.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** True or false? Give a proof or a witness for each.

(a) Any two normal series of a group have a common refinement that is a normal series.
(b) Any two chains of subgroups $G = G_0 \ge G_1 \ge \cdots \ge G_k = 1$ of a non-trivial abelian group $G$ have equivalent refinements.
(c) Any two series of the trivial group have equivalent refinements.
(d) If $G$ has a composition series of length $n$, every subnormal series of $G$ has length at most $n$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) False.

(a) In $V_4 = \lbrace e, a, b, ab \rbrace$, the series $V_4 \ge \langle a \rangle \ge 1$ and $V_4 \ge \langle b \rangle \ge 1$ are normal series, since $V_4$ is abelian. A common refinement would be a chain with $\langle a \rangle$ and $\langle b \rangle$ among its terms, and terms of a chain are comparable, but neither of these contains the other. This is [[grp.series.false-two-series-have-a-common-refinement]].

(b) Every subgroup of an abelian group is normal, so each chain is a normal series, in particular subnormal. Since $G \ne 1$, both have length at least $1$, and [[grp.series.schreier-refinement]] applies.

(c) The series $1$ of length $0$ and the series $1 \ge 1$ of length $1$. A refinement of the first is given by indices $0 = j_0 = n'$, so it has length $0$; every refinement of the second has length at least $1$. Equivalent series have the same length.

(d) $C_2 \ge C_2 \ge 1$ has length $2$, and $C_2 > 1$ is a composition series of length $1$. The statement is true for series without repeated terms ([[grp.series.refine-to-composition-series]]), which is why that hypothesis is there.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (d); [[tech.drop-a-hypothesis]] for (c) and (d), which drop "length at least $1$" and "without repeated terms" from the two theorems.

**Where else.** [[grp.series.false-unrefinable-series-is-a-composition-series]], another statement that fails only because of repeated terms; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.08 form=prove marking=judged level=3 check=attacked -->
**Exercise 8.** Let $G$ have a composition series of length $n$.

(a) Let $G = A_0 > A_1 > \cdots > A_k$ be subgroups with $A_{t+1} \trianglelefteq A_t$ for each $t$. Show that $k \le n$. Deduce that there is no infinite sequence $G = A_0 > A_1 > A_2 > \cdots$ of subgroups, each normal in the one before.
(b) Show that any family of subnormal subgroups of $G$ that is totally ordered by inclusion has at most $n + 1$ members.

<details>
<summary>Solution</summary>

(a) If $A_k = 1$, then $G = A_0 > \cdots > A_k = 1$ is a subnormal series without repetition of length $k$; otherwise appending $1$ gives one of length $k + 1$. Either way, by [[grp.series.refine-to-composition-series]], its length is at most $n$, so $k \le n$. An infinite sequence $G = A_0 > A_1 > \cdots$ with each term normal in the one before would begin with such a chain with $k = n + 1$, which is impossible.

(b) First, if $T \le S$ are both subnormal in $G$, then $T$ is subnormal in $S$. Take a chain $T = T_d \trianglelefteq T_{d-1} \trianglelefteq \cdots \trianglelefteq T_0 = G$ and intersect each term with $S$. If $T_{c+1} \trianglelefteq T_c$ then $T_{c+1} \cap S \trianglelefteq T_c \cap S$, since conjugating by an element of $T_c \cap S$ preserves both $T_{c+1}$ and $S$. The chain becomes $T = T \cap S \trianglelefteq T_{d-1} \cap S \trianglelefteq \cdots \trianglelefteq G \cap S = S$, using $T \le S$.

Now let $S_0 > S_1 > \cdots > S_k$ be distinct members of the family, in decreasing order. Join a chain from $S_0$ up to $G$, a chain from $S_1$ up to $S_0$, and so on, down to a chain from $S_k$ up to $S_{k-1}$, and finish with $S_k \ge 1$. The result is a subnormal series of $G$ in which every $S_t$ is a term. Deleting repeated terms keeps a subnormal series, without repetition, in which the $k + 1$ distinct subgroups $S_0, \dots, S_k$ are still terms; so its length is at least $k$. By [[grp.series.refine-to-composition-series]] it is at most $n$. So $k \le n$, and the family has at most $n + 1$ members.

**Techniques.** [[tech.restrict-and-project-a-series]]: in (b) the chain from $T$ to $G$ is intersected with $S$.

**Where else.** [[grp.series.chain-conditions]], where a group with a composition series is shown to satisfy both chain conditions on subnormal subgroups, and the converse is studied; [[grp.series.subnormal-closure-properties]] for the step "subnormal in $G$ and contained in $S$ implies subnormal in $S$".

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $\mathcal{H} : G = H_0 \ge \cdots \ge H_m = 1$ and $\mathcal{K} : G = K_0 \ge \cdots \ge K_n = 1$ be subnormal series. The argument below claims that inserting $H_i \cap K_1, \dots, H_i \cap K_{n-1}$ between $H_i$ and $H_{i+1}$, for each $i$, gives a subnormal refinement of $\mathcal{H}$ of length $mn$. Exactly one step is wrong. Which, and why?

> (1) Each $H_i \cap K_j$ is a subgroup of $H_i$.
> (2) $H_i \cap K_{j+1} \trianglelefteq H_i \cap K_j$: conjugation by an element of $H_i \cap K_j$ preserves $H_i$, and preserves $K_{j+1}$ because $K_{j+1} \trianglelefteq K_j$.
> (3) $H_i \cap K_0 = H_i$, since $K_0 = G$.
> (4) $H_i \cap K_j \ge H_i \cap K_{j+1}$, since $K_j \ge K_{j+1}$.
> (5) The last inserted term $H_i \cap K_{n-1}$ contains $H_{i+1}$, because $H_{i+1} \le H_i$ and $H_{i+1} \le K_{n-1}$.
> (6) $H_{i+1} \trianglelefteq H_i \cap K_{n-1}$, because $H_{i+1}$ is normal in $H_i$ and contained in this subgroup of $H_i$.
> (7) So $H_i \ge H_i \cap K_1 \ge \cdots \ge H_i \cap K_{n-1} \ge H_{i+1}$ is a chain, each term normal in the one before, with $n$ steps; doing this for each $i$ gives a subnormal refinement of length $mn$.

<details>
<summary>Solution</summary>

**Answer.** Step (5): nothing says $H_{i+1} \le K_{n-1}$.

Steps (1) to (4) hold for any two subnormal series, and (6) and (7) follow correctly once (5) is granted. But (5) asserts an inclusion between a term of one series and a term of the other, and the two series are unrelated. In $\mathbb{Z}/6$ with $\mathcal{H} : \mathbb{Z}/6 > \langle 3 \rangle > 0$ and $\mathcal{K} : \mathbb{Z}/6 > \langle 2 \rangle > 0$, the step $i = 0$ would insert $H_0 \cap K_1 = \langle 2 \rangle = \lbrace 0, 2, 4 \rbrace$ between $\mathbb{Z}/6$ and $\langle 3 \rangle = \lbrace 0, 3 \rbrace$, and $\langle 2 \rangle$ does not contain $\langle 3 \rangle$: the "refinement" is not a descending chain.

The repair is to multiply by $H_{i+1}$ before inserting: $H_{i,j} = H_{i+1}(H_i \cap K_j)$ contains $H_{i+1}$ by construction, and is still a subgroup because $H_i \cap K_j$ normalises $H_{i+1}$ ([[grp.series.butterfly-grid]]).

**Techniques.** None from the registry. Each step is checked against the hypotheses, and the one that uses an unproved inclusion is found.

**Where else.** The intersections $H_i \cap K_j$ alone are right for a different purpose: they are the series induced by $\mathcal{K}$ on the subgroup $H_i$ ([[grp.series.series-on-subgroups-and-quotients]]), a series of $H_i$ rather than of the factor $H_i / H_{i+1}$.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.10 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 10.** Supply the missing step in this argument.

> Let $\mathcal{C} : G = C_0 > C_1 > \cdots > C_n = 1$ be a composition series of $G$ and let $\mathcal{C}^\ast$ be a refinement of $\mathcal{C}$ that is a subnormal series.
> $\underline{\qquad\qquad}$
> So every term of $\mathcal{C}^\ast$ is a term of $\mathcal{C}$. A term of $\mathcal{C}^\ast$ standing between $C_i$ and $C_{i+1}$ lies between them as a subgroup, so it is $C_s$ with $C_{i+1} \le C_s \le C_i$, and since $\mathcal{C}$ decreases strictly, $s = i$ or $s = i + 1$. Hence $\mathcal{C}^\ast$ is $\mathcal{C}$ with some terms repeated, and its non-trivial factors are the $n$ factors of $\mathcal{C}$.

<details>
<summary>Solution</summary>

**Answer.** "The refinement $\mathcal{C}^\ast$ is not proper, because a composition series, which has no repeated terms, has no proper refinement that is a subnormal series."

That is [[grp.series.composition-iff-unrefinable]]. A refinement is proper exactly when some term of it is not a term of the original ([[grp.series.refinement]]), so "not proper" is the statement that every term of $\mathcal{C}^\ast$ is a term of $\mathcal{C}$, which the next line uses. The hypothesis that $\mathcal{C}^\ast$ is subnormal is needed: $A_5 > 1$ is a composition series, and $A_5 > A_4 > 1$ is a refinement of it by a subgroup, a series that is not subnormal, with a new term.

**Techniques.** None from the registry. The step is the definition of a proper refinement combined with one theorem.

**Where else.** The same step is in the proof of [[grp.series.refine-to-composition-series]] and in the proof of the Jordan–Hölder theorem from the refinement theorem ([[grp.series.jordan-holder]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** (a) Let $H$, $K$, $L$ be subgroups of $G$ with $H \le L$. Prove that $H(K \cap L) = HK \cap L$, as sets.

(b) Let $B \trianglelefteq A \le G$ and $C \le A$ with $A = BC$, and put $D = B \cap C$. Show that $X \mapsto X \cap C$ and $Y \mapsto BY$ are mutually inverse bijections, preserving inclusion, between the subgroups $X$ with $B \le X \le A$ and the subgroups $Y$ with $D \le Y \le C$.

(c) For $X$ as in (b), show that $X/B$ is perspective to $(X \cap C)/D$, and that if $X \trianglelefteq A$ then $A/X$ is perspective to $C/(X \cap C)$.

<details>
<summary>Solution</summary>

(a) *$\subseteq$.* Let $h \in H$ and $k \in K \cap L$. Then $hk \in HK$, and $hk \in L$ because $h \in H \le L$ and $k \in L$. *$\supseteq$.* Let $x = hk \in L$ with $h \in H$, $k \in K$. Then $k = h^{-1} x$ lies in $L$, because $h \in L$; so $k \in K \cap L$ and $x \in H(K \cap L)$.

(b) For $D \le Y \le C$: $Y \le A$ normalises $B$, so $BY$ is a subgroup ([[grp.cosets.product-is-subgroup]]), and $B \le BY \le BC = A$. For $B \le X \le A$: $X \cap C$ is a subgroup with $D = B \cap C \le X \cap C \le C$. Both maps preserve inclusion. Now compose.

- $B(X \cap C) = B(C \cap X) = BC \cap X$, by (a) with $B \le X$; and $BC \cap X = A \cap X = X$.
- $BY \cap C = YB \cap C$, since $BY = YB$; by (a) with $Y \le C$ this is $Y(B \cap C) = YD = Y$, since $D \le Y$.

So the maps are inverse to each other.

(c) Both are quotients of subgroups. $B \trianglelefteq X$, since $B \trianglelefteq A$ and $B \le X \le A$. $D \trianglelefteq X \cap C$: $D = B \cap (X \cap C)$, because $D = B \cap C$ and $B \le X$, and every element of $X \cap C \le A$ normalises $B$ and $X \cap C$. If $X \trianglelefteq A$, then $X \cap C \trianglelefteq C$, since every element of $C \le A$ normalises $X$ and $C$.

For the first: $X \cap C \le X$; $X = B(X \cap C)$ by (b); and $B \cap (X \cap C) = B \cap C = D$, because $B \le X$. That is case 1 of [[grp.series.perspective-factors]] with $A, B, C, D$ replaced by $X$, $B$, $X \cap C$, $D$. For the second: $C \le A$; $A = BC \le XC \le A$, so $A = XC$; and $X \cap C$ is the intersection. That is case 1 with $X$ in place of $B$.

*A remark beyond the exercise: whole refinements.* Parts (a) to (c) do not ask for what follows. The same holds for two consecutive inserted terms. Let $B \le X' \le X \le A$ with $X' \trianglelefteq X$. Then $X' \cap C \trianglelefteq X \cap C$, since conjugation by an element of $X \cap C$ preserves $X'$ and $C$. Further $X \cap C \le X$; $X = B(X \cap C) \le X'(X \cap C) \le X$, by (b) and because $B \le X'$, so $X = X'(X \cap C)$; and $X' \cap (X \cap C) = X' \cap C$, because $X' \le X$. That is case 1 of [[grp.series.perspective-factors]] for $X/X'$ and $(X \cap C)/(X' \cap C)$. In the other direction, if $D \le Y' \le Y \le C$ with $Y' \trianglelefteq Y$, then $BY' \trianglelefteq BY$: an element of $Y$ normalises $Y'$, and $B$ because $Y \le A$; an element $b \in B$ sends $y' \in Y'$ to $b y' b^{-1} = y' \cdot (y'^{-1} b y') b^{-1} \in Y'B = BY'$, because $B \trianglelefteq A$. So, through the bijection of (b), a subnormal refinement $A = X_0 \ge X_1 \ge \cdots \ge X_r = B$ of the step $A \ge B$ corresponds term by term to a subnormal refinement $C = X_0 \cap C \ge X_1 \cap C \ge \cdots \ge X_r \cap C = D$ of the step $C \ge D$, and back, with each factor $X_t/X_{t+1}$ perspective to $(X_t \cap C)/(X_{t+1} \cap C)$.

**Techniques.** [[tech.apply-dedekind-modular-law]], used twice in (b).

**Where else.** [[grp.order.diamond-isomorphism]], the same bijection in any modular lattice; [[grp.homs.correspondence]], read through the case $D = 1$: then $C$ is a complement to $B$ in $A$, $C \cong A/B$, and the bijection matches the subgroups of $C$ with the subgroups of $A$ containing $B$, that is with the subgroups of $A/B$; the lifting step of [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]].

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** For which pairs of series is the grid refinement free of repeated terms? Explore this in cyclic groups. For a divisor $d$ of $N$ let $U_d$ be the subgroup of $C_N$ of order $d$.

(a) Take $\mathcal{H} : C_N > U_a > 1$ and $\mathcal{K} : C_N > U_b > 1$, with $a$ and $b$ divisors of $N$ other than $1$ and $N$. Find a condition on $N$, $a$, $b$ for both grid refinements to have no repeated terms, and the least $N$ for which it can hold.
(b) Show that in $C_{p^k}$, for a prime $p$, two series without repetition of lengths at least $2$ always produce a repeated term.
(c) State a bound in any finite group that forces repetitions.

<details>
<summary>Solution</summary>

*Tabulate.* In $C_N$, $U_a \cap U_b = U_{\gcd(a,b)}$ and $U_a U_b = U_{\operatorname{lcm}(a,b)}$ ([[grp.foundations.subgroups-of-cyclic]]). The grid for (a) is $C_N \ge U_{\operatorname{lcm}(a,b)} \ge U_a \ge U_{\gcd(a,b)} \ge 1$ on one side and the same with $b$ in place of $a$ on the other. The four cell factors have orders

$$\frac{N}{\operatorname{lcm}(a,b)}, \qquad \frac{\operatorname{lcm}(a,b)}{a} = \frac{b}{\gcd(a,b)}, \qquad \frac{a}{\gcd(a,b)}, \qquad \gcd(a,b) .$$

*Conjecture and proof for (a).* Both refinements are free of repetition exactly when all four orders exceed $1$ (the matched factors are isomorphic, so a trivial factor on one side means a trivial factor on the other):

$$\operatorname{lcm}(a,b) < N, \qquad a \nmid b, \qquad b \nmid a, \qquad \gcd(a,b) > 1 .$$

So repetition comes from coprimality ($\gcd(a,b) = 1$), from comparability (one subgroup inside the other), or from the two subgroups generating the whole group. The four factors are non-trivial, so $N$ has at least four prime factors with multiplicity; with $a$ and $b$ incomparable, $N$ is not a prime power. Below $24$ the only $N$ with at least four prime factors is $16$, a prime power. In $C_{24}$ the pair $a = 4$, $b = 6$ works ($\gcd = 2$, $\operatorname{lcm} = 12$), giving $C_{24} > U_{12} > U_4 > U_2 > 1$ and $C_{24} > U_{12} > U_6 > U_2 > 1$. The script checks every $N < 49$ and every pair: the condition is right, $24$ is the least $N$, and $\lbrace 4, 6 \rbrace$ is the only pair for $N = 24$.

(b) The subgroups of $C_{p^k}$ form a chain. In a chain, $H_{i+1}(H_i \cap K_j)$ is the larger of $H_{i+1}$ and the smaller of $H_i$, $K_j$, so every term of $\mathcal{H}^\ast$ is a term of $\mathcal{H}$ or of $\mathcal{K}$. These two series have $m + n$ distinct terms between them at most (both contain $G$ and $1$), so $\mathcal{H}^\ast$ has at most $m + n - 1$ non-trivial factors. Its length is $mn$, and $mn - (m + n - 1) = (m - 1)(n - 1) \ge 1$ when $m, n \ge 2$. So some factor is trivial.

(c) In a finite group the orders of the factors of $\mathcal{H}^\ast$ multiply to $|G|$ ([[grp.series.order-from-factors]]), and a non-trivial factor has order at least $2$; so $\mathcal{H}^\ast$ has at most $\Omega(|G|)$ non-trivial factors, $\Omega$ counting prime factors with multiplicity. If $mn > \Omega(|G|)$ there are repetitions. In (b), $\Omega(p^k) = k$. There the exact count is known: every term of $\mathcal{K}$ also appears in $\mathcal{H}^\ast$ (if $H_{i+1} \le K_j \le H_i$ then $H_{i,j} = K_j$), so the terms of $\mathcal{H}^\ast$ are exactly the distinct terms of $\mathcal{H}$ and $\mathcal{K}$, and the number of non-trivial factors is that number of distinct terms minus $1$, which is at most $\min(k, m + n - 1)$. As a bound on the count, $m + n - 1$ is not always the smaller ($m = n = k = 3$ gives $5 > 3$). As a test for repetitions the chain argument is the stronger: $mn > m + n - 1$ holds whenever $m, n \ge 2$, while $mn > k$ can fail ($m = n = 2$, $k = 5$).

*What else a reader might find.* The general cell order in a cyclic group: with $h_i = |H_i|$ and $k_j = |K_j|$, the $(i,j)$ factor has order $\gcd(h_i, k_j) / \operatorname{lcm}(\gcd(h_{i+1}, k_j), \gcd(h_i, k_{j+1}))$. Or that taking $\mathcal{K}$ to be a composition series always produces repetitions unless $\mathcal{H}$ has length $1$, since $\mathcal{K}^\ast$ only repeats terms of $\mathcal{K}$.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** [[grp.series.composition-series-of-cyclic-groups]], which uses the same divisor lattice; [[grp.series.false-grid-refinements-have-no-repetitions]].

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.13 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 13.** Find a finite group $G$ and two chains of subgroups from $G$ down to $1$, each of which cannot be refined by any subgroup, that have the same length but whose sequences of indices are not rearrangements of each other.

<details>
<summary>Solution</summary>

**Answer.** $A_5 > A_4 > C_3 > 1$ (indices $5, 4, 3$) and $A_5 > D_5 > C_5 > 1$ (indices $6, 2, 5$), with $A_4$ the even permutations fixing $5$, $C_3 = \langle (1\,2\,3) \rangle$, $D_5 = \langle (1\,2\,3\,4\,5), (2\,5)(3\,4) \rangle$ of order $10$ and $C_5 = \langle (1\,2\,3\,4\,5) \rangle$. Any group and pair of chains with the stated properties is a correct answer; marking checks those properties (each step maximal, equal lengths, different multisets of indices), not agreement with this one.

*$A_4$ is maximal in $A_5$.* A subgroup strictly between them has order a proper multiple of $12$ dividing $60$ ([[grp.cosets.lagrange]]), and there is none other than $60$ itself.

*$C_3$ is maximal in $A_4$.* A subgroup strictly between would have order $6$, and $A_4$ has none ([[grp.permutations.a4-no-subgroup-of-order-6]]).

*$D_5$ is maximal in $A_5$.* A subgroup strictly between has order $20$ or $30$. A subgroup of order $30$ has index $2$ and is normal, against the simplicity of $A_5$ ([[grp.permutations.a5-simple]]). A subgroup $T$ of order $20$ has index $3$; $A_5$ permutes the three left cosets of $T$, which gives a homomorphism $A_5 \to S_3$ whose kernel, the core of $T$, lies in $T$ ([[grp.actions.coset-action]], part 5), so is not all of $A_5$, and has order at least $60/6 = 10$, so is not trivial: a proper non-trivial normal subgroup, again impossible.

*The rest.* $C_5$ has index $2$ in $D_5$ and $1$ has prime index in $C_3$ and in $C_5$, so these steps cannot be refined.

Both chains have length $3$; the index multisets $\lbrace 3, 4, 5 \rbrace$ and $\lbrace 2, 5, 6 \rbrace$ differ. (A third, $A_5 > S_3 > C_3 > 1$ with $S_3 = \langle (1\,2\,3), (1\,2)(4\,5) \rangle$, has indices $10, 2, 3$.) The script lists all $59$ subgroups of $A_5$ and confirms both chains are unrefinable. No smaller example is claimed: the script finds none in $S_4$, $A_4$, $A_4 \times C_2$ or $\mathrm{SL}_2(\mathbb{F}_3)$, but the groups of order less than $60$ were not searched exhaustively.

**Techniques.** [[tech.search-the-small-groups-first]]: $A_4$ and $S_4$, the first places to look, fail, since their unrefinable chains of one length all have the same indices.

**Where else.** [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]] and [[grp.series.eg-unrefinable-chains-in-s4]], where the lengths already differ.

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $G$ be a group with a subnormal series whose factors are all cyclic. Assume that every subnormal refinement of such a series again has cyclic factors and has the same number of infinite factors. Prove that any two subnormal series of $G$ with cyclic factors have the same number of infinite factors.

<details>
<summary>Solution</summary>

Let $\mathcal{S}$ and $\mathcal{T}$ be subnormal series of $G$ with cyclic factors. If $G = 1$, all factors of both are trivial, and both have no infinite factor. Otherwise both have length at least $1$, and by [[grp.series.schreier-refinement]] they have equivalent subnormal refinements $\mathcal{S}^\ast$ and $\mathcal{T}^\ast$. By the assumption, $\mathcal{S}^\ast$ has as many infinite factors as $\mathcal{S}$, and $\mathcal{T}^\ast$ as many as $\mathcal{T}$. Equivalent series have the same factors up to order and isomorphism, and a group isomorphic to an infinite group is infinite; so $\mathcal{S}^\ast$ and $\mathcal{T}^\ast$ have the same number of infinite factors. Hence so do $\mathcal{S}$ and $\mathcal{T}$.

The assumption is part (a) of [[x.grp.series.series-and-refinements.16]]: a subgroup or quotient of a cyclic group is cyclic, and refining an infinite cyclic factor $C$ produces exactly one infinite piece, because every non-trivial subgroup of $C$ has finite index. The number found is the Hirsch length of $G$.

**Techniques.** None from the registry. The refinement theorem is applied, and an invariant of factors that survives refinement and isomorphism is read off.

**Where else.** Part (b) of [[x.grp.series.series-and-refinements.16]] proves the same statement without the refinement theorem, by induction on the length of one series; the Jordan–Hölder theorem [[grp.series.jordan-holder]] is the same argument with "simple" in place of "infinite cyclic".

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.15 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 15.** The lines below, in the right order, prove: *if $G$ has a composition series, every subnormal subgroup $T \ne 1$ of $G$ has one.* Two lines do not belong. Give the order and name the two lines.

- **A.** So $T$ is a term of $\mathcal{C}$, say $T = C_p$.
- **B.** Since $T$ is subnormal, there is a chain $T = T_d \trianglelefteq T_{d-1} \trianglelefteq \cdots \trianglelefteq T_0 = G$.
- **C.** By the Jordan–Hölder theorem every composition series of $G$ passes through $T$.
- **D.** Append the term $1$ and delete repeated terms; the result $\mathcal{S}$ is a subnormal series of $G$ without repetition, with $T$ among its terms.
- **E.** Then $T = C_p > C_{p+1} > \cdots > 1$ is a subnormal series of $T$ whose factors are factors of $\mathcal{C}$, hence simple: a composition series of $T$.
- **F.** By the theorem on refining to a composition series, $\mathcal{S}$ has a refinement $\mathcal{C}$ that is a composition series of $G$, and every term of $\mathcal{S}$ is a term of $\mathcal{C}$.
- **G.** Since $T$ is normal in $G$, the quotient $G/T$ has a composition series as well.

<details>
<summary>Solution</summary>

**Answer.** B, D, F, A, E. Lines C and G do not belong.

B introduces the chain that the definition of a subnormal subgroup provides ([[grp.series.subnormal-subgroup]]); D turns it into a series without repetition, which is what the refinement theorem needs; F applies [[grp.series.refine-to-composition-series]], part 1, and notes that a refinement keeps the old terms; A reads off that $T$ is a term; E takes the tail. Line C is false: a composition series need not pass through a given subnormal subgroup (in $V_4 = \lbrace e, a, b, ab \rbrace$ the composition series $V_4 > \langle a \rangle > 1$ does not pass through $\langle b \rangle$). Line G assumes $T$ normal, which is not given, and proves something else.

**Techniques.** None from the registry. The order is forced by which line introduces each object the next one uses.

**Where else.** The same proof is part 2 of [[grp.series.refine-to-composition-series.proof-refine-against-a-composition-series]]; for finite groups, [[grp.series.composition-series-through-a-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.series.schreier-refinement.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** The construction of Proof B of the theorem on normal series can be run in the lattice of all subgroups of a group, with $P \vee Q = \langle P, Q \rangle$ in place of the product. Run it in $A_4$ on the chains

$$a:\ A_4 > C_3 > 1 \qquad\text{and}\qquad b:\ A_4 > V_4 > C_2 > 1,$$

with $C_3 = \langle (1\,2\,3) \rangle$ and $C_2 = \langle (1\,2)(3\,4) \rangle$, putting $a_{i,j} = a_{i+1} \vee (a_i \wedge b_j)$ and $b_{j,i} = b_{j+1} \vee (b_j \wedge a_i)$.

(a) Write out both refined chains and count their strict steps.
(b) Find a cell in which one of the two matched steps is strict and the other is not, and find there an instance of the modular law $P \vee (Q \wedge R) = (P \vee Q) \wedge R$, with $P \le R$, that fails.
(c) Why can this not happen with the lattice of normal subgroups?

<details>
<summary>Solution</summary>

(a) $\langle (1\,2\,3), (1\,2)(3\,4) \rangle = A_4$: a subgroup containing an element of order $3$ and one of order $2$ has order divisible by $6$, by Lagrange's theorem, and $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), so the subgroup is $A_4$. Also $C_3 \wedge V_4 = 1$, $C_3 \vee V_4 = A_4$.

- $a_{0,j} = C_3 \vee b_j$: $A_4, A_4, A_4, C_3$ for $j = 0, 1, 2, 3$. $a_{1,j} = C_3 \wedge b_j$: $C_3, 1, 1, 1$. Refined $a$: $A_4, A_4, A_4, C_3, 1, 1, 1$, with $2$ strict steps.
- $b_{0,i} = V_4 \vee a_i$: $A_4, A_4, V_4$ for $i = 0, 1, 2$. $b_{1,i} = C_2 \vee (V_4 \wedge a_i)$: $V_4, C_2, C_2$. $b_{2,i} = C_2 \wedge a_i$: $C_2, 1, 1$. Refined $b$: $A_4, A_4, V_4, C_2, C_2, 1, 1$, with $3$ strict steps.

Both have length $6$, but the numbers of strict steps differ, so no matching of steps can pair strict with strict.

(b) The cell $(i,j) = (0,1)$: on the $a$ side the step $a_{0,1} = A_4 \ge a_{0,2} = A_4$ is not strict; on the $b$ side the matched step $b_{1,0} = V_4 \ge b_{1,1} = C_2$ is. In Proof B the cell needs $u \wedge w = d$ with $u = a_0 \wedge b_1 = V_4$, $w = a_{0,2} = A_4$ and $d = (a_1 \wedge b_1) \vee (a_0 \wedge b_2) = 1 \vee C_2 = C_2$. Here $u \wedge w = V_4 \ne C_2$. The instance of the modular law that the proof uses is $P = a_0 \wedge b_2 = C_2$, $Q = a_1 = C_3$, $R = u = V_4$, with $P \le R$:

$$P \vee (Q \wedge R) = C_2 \vee 1 = C_2, \qquad (P \vee Q) \wedge R = A_4 \wedge V_4 = V_4 .$$

So the lattice of subgroups of $A_4$ is not modular, and the reason is visible: the join $C_2 \vee C_3$ is $A_4$, much larger than the set $C_2 C_3$ of $6$ elements.

(c) For normal subgroups the join is the product, and Dedekind's law $P(Q \cap R) = PQ \cap R$ for $P \le R$ is exactly the modular law ([[grp.order.modular-lattice]]). With it, every cell has $u \wedge w = d$ and $u \vee w = a_{i,j}$, and matched steps are perspective to the same quotient, so strict exactly together. In fact any modular lattice has all its maximal chains between two elements of the same length ([[grp.order.modular-chain-lengths]]); the two chains of $A_4$ have lengths $2$ and $3$, which shows non-modularity before any computation.

**Techniques.** [[tech.drop-a-hypothesis]]: the proof is run without the modular law, and the step that needed it is found.

**Where else.** [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]]; [[grp.order.false-subgroup-lattice-modular]], the smallest non-modular subgroup lattice, in $D_4$.

</details>

## Techniques in this lesson

**[[tech.slide-across-the-diamond]]: pass between $H/(H \cap N)$ and $HN/N$.** Each wing of a cell is a quotient $BC/B$ that is slid across to $C/(B \cap C)$, the body of the butterfly. Used in Step 4 of [[grp.series.butterfly-grid.proof-apply-the-butterfly-lemma-in-each-cell]], in the remark that perspective quotients are isomorphic ([[grp.series.perspective-factors]]), in the lifting step of [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]], at the end of [[grp.series.refinement-of-normal-series.proof-modular-lattice-perspectivity]], and in Exercises 3 and 5. Where else: [[grp.homs.second-isomorphism]] itself; [[grp.homs.butterfly]], two slides in one group; [[grp.series.series-on-subgroups-and-quotients]].

**[[tech.apply-dedekind-modular-law]]: intersect a product with a subgroup containing one factor.** It finds the intersection of a wing with the body, $H_{i,j+1} \cap X_{i,j} = Y_{i,j}$, in the grid proof; the intersection $L \cap ML' = L'$ in Proof B of the refinement theorem; the kernel $H_i \cap H_{i+1} N$ there; the equality $u \wedge w = d$ in the lattice proof; and both compositions in Exercise 11. Where else: [[grp.cosets.dedekind-law]]; [[grp.order.modular-lattice]]; [[x.grp.series.series-and-refinements.12]].

**[[tech.multiply-by-a-normal-subgroup]]: a product of a subgroup with a subgroup it normalises is a subgroup.** Every term $H_{i+1}(H_i \cap K_j)$ of the grid is a subgroup for this reason, and so is every $ML$ in Proof B; Exercise 4 proves the normality that comes with it. Where else: [[grp.cosets.product-is-subgroup]]; [[grp.homs.second-isomorphism]].

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or push it into a quotient.** Proof B of the refinement theorem intersects $\mathcal{H}$ with $N$ and pushes it into $G/N$; Exercise 8(b) intersects a chain with a subnormal subgroup. Where else: [[grp.series.series-on-subgroups-and-quotients]]; [[grp.series.subnormal-closure-properties]].

**[[tech.induct-along-a-series]]: induct on the length of a series, removing one step at a time.** Proof B of the refinement theorem removes the top step $G \ge K_1$ of $\mathcal{K}$ and applies the hypothesis to the rest, inside $K_1$. Where else: [[x.grp.series.series-and-refinements.16]], part (b); [[grp.series.jordan-holder]].

**[[tech.search-the-small-groups-first]]: test on the standard small groups.** Used to find the witnesses of the false statements and to certify the least ones: order $4$ for common refinements, for repetitions in the grid and for projectivity ($V_4$, $C_4$ and $V_4$, $C_4$), and $A_4$, checked against all $24$ groups of order at most $12$, for unrefinable chains. Also in Exercises 7 and 13. Where else: [[grp.zoo.counterexamples]]; [[grp.series.false-unrefinable-series-is-a-composition-series]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Dropping "subnormal" gives [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]]; dropping "length at least $1$" and "without repeated terms" gives parts (c) and (d) of Exercise 7; dropping modularity is Exercise 16. Where else: [[grp.series.false-unrefinable-series-is-a-composition-series]]; [[grp.cosets.lagrange]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Exercise 12, on cyclic groups. Where else: [[grp.classification.order-up-to-15]]; [[grp.abelian.finite-structure]].

Two moves in this lesson are not in the registry, and are proposed for it: refining two series against each other cell by cell (the grid), and comparing a series with a reference series whose refinements can only repeat terms (a composition series), as in the proof of [[grp.series.refine-to-composition-series]] and in Exercises 6, 8 and 10.

Exercises 1, 2, 6, 9, 10, 14 and 15 use no technique from the registry; each says so in its solution, with what it does instead.

## Connections

- **What the theorem uses.** The butterfly lemma ([[grp.homs.butterfly]]) in Proof A; the first and second isomorphism theorems ([[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]]) and Dedekind's law ([[grp.cosets.dedekind-law]]) in Proof B, through the induced series of [[grp.series.series-on-subgroups-and-quotients]] and the special case worked in [[x.grp.series.series-and-refinements.12]]. The theorem on normal series also has a proof that uses only the modular lattice of normal subgroups ([[grp.order.modular-lattice]]).
- **What it specialises to.** Exercise 12 of the lesson on series is the case where one series is $G \ge N \ge 1$. Exercise 5 here is the case of two normal subgroups, which is the second isomorphism theorem used twice.
- **What uses it.** The Jordan–Hölder theorem ([[grp.series.jordan-holder]]): two composition series have equivalent refinements, and those only repeat terms. The theorem on refining to a composition series, proved here, gives the invariance of the length ([[x.grp.series.schreier-refinement.06]]) and the chain conditions on subnormal subgroups ([[grp.series.chain-conditions]]). For finite groups, [[grp.series.composition-series-through-a-normal-subgroup]] of the lesson on composition series proves, without the refinement theorem, that a series without repetition refines to a composition series; it does not give the bound on the length in part 1. The theorem on normal series is the refinement step for chief series ([[grp.series.chief-series]], [[grp.series.chief-jordan-holder]]), and the whole lesson passes to groups with operators ([[grp.series.operator-jordan-holder]]). The invariance of the number of infinite cyclic factors (Exercise 14) is a further use.
- **What it is the same idea as.** The equality of lengths of maximal chains in a modular lattice ([[grp.order.modular-chain-lengths]]), one proof of which inserts $x_{i+1} \vee (x_i \wedge y_j)$ into one chain and matches intervals in pairs: the grid, with joins and meets.
- **What it is easily confused with.** Equivalent refinements are not a common refinement ([[grp.series.false-two-series-have-a-common-refinement]]); their factors do not stand in the same positions ([[grp.series.false-equivalent-refinements-match-in-order]]); the grid refinements usually repeat terms ([[grp.series.false-grid-refinements-have-no-repetitions]]); and nothing like the theorem holds for chains of arbitrary subgroups ([[grp.series.false-maximal-chains-of-subgroups-have-equal-length]]). Projective quotients are isomorphic, but isomorphic quotients need not be projective ([[grp.series.false-isomorphic-factors-are-projective]]).

## Check record

**Script.** `checks/schreier_refinement.py` (plain Python, about two seconds) recomputes, from the definitions, every grid in the lesson: the two cases of the opening pair, the example in $D_4$, the witnesses in $\mathbb{Z}/6$ and $V_4$, and Exercises 1, 2 and 3. For every cell of every grid it checks that the terms are subgroups, that $H_{i,j+1} \trianglelefteq H_{i,j}$, $K_{j,i+1} \trianglelefteq K_{j,i}$ and $Y_{i,j} \trianglelefteq X_{i,j}$, that both wings are perspective to $X_{i,j}/Y_{i,j}$ (the three set equalities of the definition), and that the swap $(i,j) \mapsto (j,i)$ matches factors of the same isomorphism type. It lists the unrefinable chains of subgroups of $S_4$, $A_4$ and $A_5$; checks the minimality claims of the false statements, over the $19$ groups of order less than $12$ and the five of order $12$ for the statement on chains, over the groups of order at most $4$ for the others; computes the projectivity classes of quotients in the groups of order at most $4$; tabulates Exercise 12 for every $N < 49$ and every pair of divisors, and for the cyclic groups of orders $8$, $16$, $27$ and $32$; and runs the lattice computation of Exercise 16. It also checks one instance of the remark on normality in the grid theorem ($H$ of length $1$ in $D_4$), which does not earn the theorem the mark `script`. Its assertion of the products $rs$, $r^2 s$, $r^3 s$ in $D_4$ under right-to-left composition is now labelled with the units that use them. New after round 1: for Exercise 12(c) it asserts that in the cyclic groups of orders $8$, $16$, $27$ and $32$ the terms of $\mathcal{H}^\ast$ are exactly the distinct terms of $\mathcal{H}$ and $\mathcal{K}$, with one fewer non-trivial factor than there are such terms, together with the two numerical cases of (c). New after round 2: for the false statement on chains it asserts that in each of the $23$ groups of order at most $12$ other than $A_4$ all unrefinable chains have one multiset of indices, and that $A_4$ has exactly two, $\lbrace 3, 4 \rbrace$ and $\lbrace 2, 2, 3 \rbrace$; for the example in $D_4$ it asserts the indices and normalities that make both series subnormal.

### Round 1 (attack of the whole lesson)

The attacker, given only the text, examined every unit and found no false claim and no broken proof. It recomputed the opening pair, the grids in $D_4$, $\mathbb{Z}$ and $\mathbb{Z}/6$, the $V_4$ witness, Exercises 1, 2, 3, 12(a), 13 and 16, and the unrefinable chains of $S_4$, $A_4$, $A_5$ and of the $24$ groups of order at most $12$, and re-derived the grid proof, the Dedekind step, the normality argument, Proof B's bookkeeping and both proofs of refining to a composition series. It raised sixteen objections.

1. [[grp.series.refine-to-composition-series.proof-induct-through-the-first-term]], gap. The proof rests on part (b) of [[x.grp.series.composition-series.13]] for groups "finite or not"; it was unclear whether that exercise covers infinite groups and avoids the refinement theorem, and the id was not in `assumes`. **Fixed.** That exercise is stated for a group "not necessarily finite" with a composition series and any normal subgroup, and its solution uses the induced series, the second and third isomorphism theorems and Dedekind's law, not the refinement theorem. The proof now says so, and the id is in `assumes`. Proof B stays independent of Proof A.
2. [[x.grp.series.schreier-refinement.11]], gap. The closing remark claimed that whole refinements of the two wings correspond with perspective factors, but (c) proved it only for one intermediate subgroup. **Fixed.** The solution now proves it for consecutive terms $X' \trianglelefteq X$ (normality of $X' \cap C$ in $X \cap C$, $X = X'(X \cap C)$, $X' \cap (X \cap C) = X' \cap C$) and, in the other direction, that $BY' \trianglelefteq BY$.
3. [[grp.series.refine-to-composition-series.proof-refine-against-a-composition-series]], gap. "Let $C_i$ and $C_{i+1}$ stand at positions $p < q$" is ambiguous when $\mathcal{C}^\ast$ repeats terms. **Fixed.** The proof now takes $p = j_i$ and $q = j_{i+1}$ from the refinement indices and notes that the ranges $j_i \le r < j_{i+1}$ divide the factor positions among themselves.
4. [[grp.series.refinement-of-normal-series.proof-modular-lattice-perspectivity]], gap. The proof claimed to use no elements until the end but deferred the chain structure to Proof A. **Fixed.** A paragraph "The chains" now shows in the lattice that $H_{i,0} = H_i$, $H_{i,n} = H_{i+1}$ and that the terms decrease in $j$, so the chain refines $\mathcal{H}$; the last paragraph borrows from Proof A only the bookkeeping of positions.
5. [[grp.series.eg-unrefinable-chains-in-s4]], unclear. "The next false statement" pointed to the wrong unit. **Fixed.** It now cites [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]].
6. [[grp.series.schreier-refinement]], unclear. The remark on length at least $1$ used indices $0 = j_0 = n'$ that the lesson had not introduced. **Fixed.** The opening paragraph now gives the index form of a refinement, as in [[grp.series.refinement]], and the remark refers to it.
7. [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]], unclear. The Idea and the comparison said Proof B needs only the second isomorphism theorem (and Dedekind's law), but it also uses the first isomorphism theorem and part 2 of [[grp.series.series-on-subgroups-and-quotients]]. **Fixed** in the Idea, in the comparison and in the Connections.
8. [[x.grp.series.schreier-refinement.12]], unclear. In (c), $m + n - 1$ is not always a sharper bound than $k$. **Fixed.** Part (c) now gives the exact count in $C_{p^k}$ (distinct terms of the two series, minus $1$, at most $\min(k, m + n - 1)$), says that $m + n - 1$ can exceed $k$, and says in which sense the chain argument is stronger: as a test for repetitions. The script asserts the new claims.
9. [[x.grp.series.schreier-refinement.02]], unclear. The question presupposed that one reduced series is normal. **Fixed.** It now asks whether either is.
10. [[grp.series.eg-grid-in-d4]], unclear. The products $rs$, $r^2 s$, $r^3 s$ depend on the order of composition. **Fixed.** The example states the convention of the library, right to left; the script, which already composed that way, now labels the assertion with this unit and Exercise 3.
11. [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]], nit. A subgroup strictly between $V_4$ and $A_4$ need not have order $8$ a priori. **Fixed.** The text now says its order would be a multiple of $4$ dividing $12$ strictly between $4$ and $12$, and there is none.
12. [[grp.series.false-isomorphic-factors-are-projective]], nit. The trivial group has no non-trivial quotient of subgroups. **Fixed** with a separate clause.
13. [[grp.series.eg-grid-in-z]], nit. Exercise 14 proves the claim about infinite factors only under an assumption. **Fixed.** The example now cites part (a) of [[x.grp.series.series-and-refinements.16]] for that assumption.
14. [[grp.series.butterfly-grid]], nit. The two index ranges of the definition were paired with the two formulas without saying which goes with which, and Step 4 of the proof named an unused letter $L$. **Fixed.** Each formula now carries its own range, and the letter is gone.
15. Front matter, nit. Several units used for essential steps were missing from `assumes`. **Fixed.** Added, each with a reason: [[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.permutations.a5-simple]], [[grp.series.order-from-factors]], [[grp.classification.order-up-to-15]], [[x.grp.series.composition-series.13]], [[x.grp.series.series-and-refinements.12]]; also [[grp.cosets.lagrange]] and [[x.grp.series.series-and-refinements.16]], which the fixes of objections 11 and 13 cite.
16. [[x.grp.series.schreier-refinement.13]] and [[x.grp.series.schreier-refinement.07]], nit. Marking of an example hunt with many valid answers, and of "a proof or a witness for each". **Answered.** FORMAT section 5 lists `example-hunt` and `true-false` as rule-marked: an example hunt is marked by checking the stated properties of whatever is produced, and a true-false exercise is marked on its verdict, with the reason in the solution; "with a proof or a witness" is that section's own wording. Exercise 13's solution now says that any answer with the stated properties is correct.

All sixteen objections are resolved; none is open. Every unit is marked `attacked`; the units already marked `script` keep that mark, since the script still asserts each of their concrete claims, including the claims added in this round.

### Round 2 (second attack: changed units and units with an error or gap)

The second attacker examined seventeen units: [[grp.series.butterfly-grid]] and its proof, [[grp.series.schreier-refinement]] with [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]], [[grp.series.refinement-of-normal-series.proof-modular-lattice-perspectivity]], both proofs of [[grp.series.refine-to-composition-series]], [[grp.series.eg-grid-in-d4]], [[grp.series.eg-grid-in-z]], [[grp.series.eg-unrefinable-chains-in-s4]], [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]], [[grp.series.false-isomorphic-factors-are-projective]] and Exercises 2, 7, 11, 12 and 13; also the `assumes` list, the opening paragraph, the Connections and the round-1 record. It found no broken proof. It recomputed the products in $D_4$, both grids in $D_4$, both grids of Exercise 2, the grid in $\mathbb{Z}$, the unrefinable chains of $S_4$, $A_4$ and $A_5$, all $24$ groups of order at most $12$, the negative claims of Exercise 13, Exercise 12(a) for $N < 49$, and projectivity in $C_4$ and $V_4$. It judged round-1 answers 3 to 12, 14 and 16 right, and 2, 13 and 15 incomplete; items 5, 6 and 8 below complete them. It raised ten objections.

1. [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]], gap. The minimality claim was argued only for the second clause (equal lengths), not for the first (refinements with matching indices). **Fixed.** The unit now says that in every group of order at most $12$ other than $A_4$ all unrefinable chains have one multiset of indices, and shows how that gives the first clause there; it also says why the witness breaks both clauses. The script asserts one multiset per group, and two for $A_4$.
2. [[grp.series.eg-grid-in-d4]], error (harmless). "Each term has index $2$ in the one before" is false for $\langle r \rangle \ge 1$, of index $4$. **Fixed** in the example and in the `assumes` reason for [[grp.cosets.index-two-normal]]: $\langle r \rangle$ and each term of $\mathcal{K}$ have index $2$ in the term before, and $1$ is normal in every group. The script asserts these indices and normalities.
3. Connections and the front-matter connection from [[grp.series.composition-series-through-a-normal-subgroup]], unclear. Both said the lesson on composition series proves part 1 for finite groups, but that route gives the refinement, not the bound $k \le n$. **Fixed.** Both now say it proves, for finite groups, that a series without repetition refines to a composition series, and that it does not give the bound.
4. [[x.grp.series.schreier-refinement.11]], unclear. The correspondence theorem is not "the case $C = A$", which gives $D = B$ and the identity. **Fixed.** It is now cited as the case $D = 1$, read through $C \cong A/B$.
5. [[x.grp.series.schreier-refinement.11]], unclear. The paragraph on whole refinements answers no part of the exercise, and (c) did not show that $D \trianglelefteq X \cap C$. **Fixed.** The paragraph is labelled as a remark beyond the exercise; (c) now shows $B \trianglelefteq X$, $D \trianglelefteq X \cap C$ (elements of $X \cap C \le A$ normalise $B$), and, for the second claim, $X \cap C \trianglelefteq C$.
6. [[grp.series.eg-grid-in-z]], gap. Exercise 14 gives only that two series have equally many infinite factors, not that the number is one. **Fixed.** The example now proves directly that every series of $\mathbb{Z}$ has exactly one infinite factor (the last non-zero term over $0$; every other factor is finite or trivial), and cites Exercise 14 only for the general count. The `assumes` reason for [[x.grp.series.series-and-refinements.16]] now names Exercise 14, which uses it.
7. [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]], nit. Proof A's part-2 argument uses also that the refinements refine series without repetition. **Fixed.** The sentence says so, and *Uses* cites [[grp.series.schreier-refinement.proof-butterfly-grid]] for part 2.
8. Front matter, nit. The reason for [[grp.series.splicing-series]] named only part 2, though Proof B of refining to a composition series uses part 1; the reason for [[grp.cosets.lagrange]] omitted Exercise 13; the action on cosets used in Exercise 13 had no entry. **Fixed.** Both reasons are extended, [[grp.actions.coset-action]] is added with its reason, and Exercise 13 cites both at the steps that use them.
9. [[grp.series.butterfly-grid]], nit. The closing remark used $D_4$, $r$, $s$ before the example defines them. **Fixed** with a pointer to [[grp.series.eg-grid-in-d4]].
10. [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]], nit. "A subgroup only because $H_{i+1}$ is normal" overstated. **Fixed.** It now says that the proof that the product is a subgroup uses that normality.

All ten objections are resolved; none is open. The seventeen units examined keep the mark `attacked`. The units marked `script` keep it: the script asserts the claims added in this round to [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]] and [[grp.series.eg-grid-in-d4]], and Exercise 13 gained citations, not concrete claims. Units changed in this round: [[grp.series.butterfly-grid]], [[grp.series.schreier-refinement.proof-one-normal-subgroup-at-a-time]], [[grp.series.eg-grid-in-d4]], [[grp.series.eg-grid-in-z]], [[grp.series.false-maximal-chains-of-subgroups-have-equal-length]], [[x.grp.series.schreier-refinement.11]] and [[x.grp.series.schreier-refinement.13]].
