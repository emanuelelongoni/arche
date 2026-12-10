---
id: lesson.grp.series.mixed-sheet
title: Mixed sheet on series, chief factors and direct decompositions
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-closure-properties
    reason: The theorem on lengths makes a chain of subnormal subgroups into a subnormal series; Exercises 16 and 21 use images and intersections of subnormal subgroups.
  - id: grp.series.refine-to-composition-series
    reason: Proof A of the theorem on lengths refines a subnormal series without repeated terms to a composition series; Exercise 3 uses the same refinement.
  - id: grp.series.order-from-factors
    reason: The bound of the composition length by the logarithm of the order multiplies the orders of the composition factors.
  - id: grp.series.butterfly-grid
    reason: Exercise 4 computes the grid of two chief series.
  - id: grp.series.jordan-holder
    reason: Composition length and composition factors are used throughout.
  - id: grp.series.composition-factors
    reason: The multiplicities m_S(G) and the length l(G) are used in the theorem on lengths and in Exercises 1, 12 and 16.
  - id: grp.series.length-additive
    reason: Proof B of the theorem on lengths, and Exercises 1, 12 and 16, add lengths and multiplicities over a normal subgroup and its quotient.
  - id: grp.series.composition-factors-of-products
    reason: The length of a direct product of simple groups is the number of factors.
  - id: grp.series.two-maximal-normal-subgroups
    reason: The false statement on length 2 says when a group of length 2 is a product.
  - id: grp.series.counting-composition-series
    reason: The recursion over maximal normal subgroups counts the composition series in the pair, the examples and Exercises 2, 11, 13, 16 and 18; Exercise 16 extends its product formula.
  - id: grp.series.unique-composition-series
    reason: Exercise 9 examines an argument that ends with its criterion.
  - id: grp.series.eg-three-groups-with-factors-c2-and-a5
    reason: Exercise 7 ends with the three groups listed there.
  - id: grp.series.operator-group
    reason: A characteristic series is a composition series for the operator set Aut(G).
  - id: grp.series.operator-composition-series
    reason: The definition of a characteristic series is that of a W-composition series.
  - id: grp.series.operator-jordan-holder
    reason: The theorem on characteristic series is deduced from it.
  - id: grp.series.special-cases-of-operators
    reason: It identifies the W-subgroups for W = Aut(G) and W = End(G); Exercise 8 computes with all four standard choices.
  - id: grp.series.minimal-normal-subgroup
    reason: Both proofs of the theorem on completely reducible groups, and Exercises 5 and 15, work with minimal normal subgroups.
  - id: grp.series.minimal-normal-subgroup-exists
    reason: A non-trivial normal subgroup of a finite group contains a minimal normal subgroup.
  - id: grp.series.minimal-normal-subgroups-commute
    reason: A minimal normal subgroup not contained in a normal subgroup meets it only in the identity; Proof A of the theorem on completely reducible groups and Exercise 5 rest on this.
  - id: grp.series.direct-factors-and-normality
    reason: A normal subgroup of a direct factor is normal in the whole group; the centraliser of a factor is used in Exercise 19.
  - id: grp.series.characteristically-simple-group
    reason: The factors of a characteristic series are characteristically simple, so powers of a simple group.
  - id: grp.series.normal-subgroups-of-products-of-simple-groups
    reason: Exercises 15 and 19 use the list of normal subgroups of a product of non-abelian simple groups.
  - id: grp.series.socle
    reason: One of the three descriptions of a completely reducible group is that it equals its socle; Proof B uses that the socle of a finite group is a product of simple groups.
  - id: grp.series.chief-series
    reason: Chief series and chief length are compared with the other lengths throughout.
  - id: grp.series.chief-jordan-holder
    reason: A normal series without repeated terms is no longer than a chief series and refines to one; matched chief factors are isomorphic as groups acted on by G.
  - id: grp.series.chief-factor-structure
    reason: The chief length is at most the composition length, with equality exactly when every chief factor is simple.
  - id: grp.series.centraliser-of-a-chief-factor
    reason: The pair and Exercises 2 and 18 count central chief factors.
  - id: grp.series.chain-conditions
    reason: Exercises 5, 14 and 17 assume Max-n or Min-n.
  - id: grp.series.indecomposable-group
    reason: The number of indecomposable factors is one of the lengths compared.
  - id: grp.series.indecomposability-criteria
    reason: A group with only one minimal normal subgroup is indecomposable; used for S_4, SL_2(F_3), GL_2(F_3), A_4 and D_4.
  - id: grp.series.direct-factors-compose
    reason: Decompositions of two factors are put together in Proof A of the theorem on completely reducible groups; the third false statement is its false neighbour.
  - id: grp.series.direct-decomposition-exists
    reason: Exercise 14 starts from a Remak decomposition of a group with one chain condition.
  - id: grp.series.direct-factors-and-idempotents
    reason: Exercise 19 uses that the projections of a direct decomposition are normal endomorphisms.
  - id: grp.series.normal-endomorphism
    reason: Exercises 1 and 19 are about normal endomorphisms.
  - id: grp.series.krull-remak-schmidt
    reason: The examples and Exercises 2, 6, 13, 18 and 23 read r(G) off one Remak decomposition, which is legitimate because every Remak decomposition has the same number of members; the theorem on lengths does not use it.
  - id: grp.cosets.dedekind-law
    reason: A complement in G of a subgroup L of K is cut down to a complement in K, in the theorem on completely reducible groups and in Exercises 14 and 20.
  - id: grp.products.internal-direct-product
    reason: Two normal subgroups with trivial intersection and product G give a direct decomposition.
  - id: grp.products.internal-product-of-many
    reason: Direct products of several minimal normal subgroups are recognised by its one-sided criterion.
  - id: grp.homs.characteristic-subgroup
    reason: Characteristic series are series of characteristic subgroups.
  - id: grp.homs.second-isomorphism
    reason: Exercises 1 and 12 compare HK/K with H/(H n K).
  - id: grp.homs.n-over-c
    reason: Exercise 7 maps a group into the automorphism group of a normal subgroup.
  - id: grp.zoo.a5-automorphisms
    reason: Exercise 7 uses that Aut(A_5) is isomorphic to S_5.
  - id: grp.zoo.sl2-f3-data-sheet
    reason: The example of order 24 uses the normal subgroups and element orders of SL_2(F_3).
  - id: grp.zoo.gl2-f3-data-sheet
    reason: Exercise 18 finds the normal subgroups of GL_2(F_3) from its class sizes.
  - id: grp.zoo.gl2-f3-acts-on-four-lines
    reason: Exercise 18 uses the homomorphism from GL_2(F_3) onto S_4 with kernel the scalar matrices.
  - id: grp.zoo.dn-normal-subgroups
    reason: The example on D_6 starts from its seven normal subgroups.
  - id: grp.zoo.a4-normal-subgroups
    reason: The normal subgroups of A_4 are 1, V_4 and A_4; used in the pair, the second false statement and several exercises.
  - id: grp.zoo.dic3
    reason: Exercise 2 computes in the dicyclic group of order 12.
  - id: grp.pgroups.maximal-subgroup-count
    reason: Exercise 11 uses that the number of maximal subgroups of a non-trivial p-group is 1 modulo p.
  - id: grp.pgroups.maximal-subgroups
    reason: Exercise 11 uses that the maximal subgroups of a p-group are normal of index p.
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 11 counts composition series of a p-group modulo p.
  - id: grp.sylow.simple-of-order-60
    reason: The example on small orders uses that A_5 is the only simple group of order 60.
  - id: grp.series.composition-series-through-a-normal-subgroup
    reason: Exercise 3 uses that every subnormal subgroup of a finite group is a term of a composition series.
  - id: grp.pgroups.centre-nontrivial
    reason: Part 2 of the theorem on lengths uses it to show that a simple group of 2-power order has order 2.
  - id: grp.pgroups.subgroups-subnormal
    reason: Exercises 3 and 21 use that every subgroup of a group of prime power order is subnormal.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The pair starts from the four normal subgroups of S_4.
  - id: grp.zoo.q8-automorphisms
    reason: The example on characteristic series uses that the three subgroups of order 4 of Q_8 are permuted transitively by automorphisms.
  - id: grp.sylow.no-simple-below-60
    reason: The example on small orders uses that a non-abelian simple group has order at least 60.
  - id: grp.order.modular-lattice
    reason: Exercise 21 contrasts the lattice of subnormal subgroups with the modular lattice of normal subgroups.
techniques: [tech.take-a-minimal-normal-subgroup, tech.choose-an-extremal-object, tech.apply-dedekind-modular-law, tech.induct-on-the-order, tech.recognise-a-product-from-inside, tech.pass-through-a-characteristic-subgroup, tech.distinguish-by-an-invariant, tech.act-by-conjugation-on-subgroups, tech.count-fixed-points-mod-p, tech.interpret-the-fixed-points, tech.project-onto-a-factor, tech.build-normal-subgroups-from-classes, tech.act-on-normal-subgroup-by-automorphisms, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.do-linear-algebra-over-fp, tech.induct-along-a-series, tech.count-by-successive-choices, tech.multiply-by-a-normal-subgroup, tech.tabulate-and-guess, tech.slide-across-the-diamond, tech.take-a-maximal-normal-subgroup, tech.intersection-and-image-determine-the-subgroup, tech.read-invariants-of-a-product-factorwise, tech.maximal-direct-product-of-conjugates]
connections:
  - from: grp.series.characteristic-series
    rel: specialises
    to: grp.series.operator-jordan-holder
    reason: A characteristic series is a composition series for the operator set Aut(G), so existence, refinement and uniqueness of the factors are the operator theorem for that set.
  - from: grp.series.characteristic-series
    rel: same-idea-as
    to: grp.series.chief-series
    reason: A chief series is the same construction with the inner automorphisms as operators; its factors are minimal normal subgroups of quotients, and here they are characteristically simple.
  - from: grp.series.length-inequalities
    rel: uses
    to: grp.series.chief-factor-structure
    reason: The inequality between chief length and composition length, and its case of equality, come from refining a chief series to a composition series.
  - from: grp.series.krull-remak-schmidt
    rel: illuminates
    to: grp.series.length-inequalities
    reason: By that theorem every Remak decomposition has r(G) members, so the first term of the chain of inequalities can be read off any one of them.
  - from: grp.series.completely-reducible-groups
    rel: uses
    to: grp.series.minimal-normal-subgroups-commute
    reason: Both the complement of a normal subgroup and the product of simple groups are built by adding minimal normal subgroups that meet what is already there trivially.
  - from: grp.series.completely-reducible-groups
    rel: same-idea-as
    to: grp.series.characteristically-simple-group
    reason: Both theorems grow a largest direct product of simple or minimal normal subgroups and show that it is everything.
  - from: grp.series.false-normal-series-with-simple-factors-exists
    rel: contrasts-with
    to: grp.series.chief-series-exists
    reason: Every finite group has a chief series, but its factors need not be simple, so a normal series with simple factors need not exist.
  - from: grp.series.false-direct-factor-of-a-normal-subgroup-is-a-direct-factor
    rel: contrasts-with
    to: grp.series.direct-factors-compose
    reason: A direct factor of a direct factor is a direct factor; with normal subgroup in place of the outer direct factor this fails in D_4.
checks:
  scripts: [checks/mixed_sheet.py]
  attack: {date: "2026-12-10", objections: 7, open: 0, note: "Mathematical review with SageMath."}
---

This sheet mixes the thirteen lessons of the cluster: subnormal series, refinement, composition series and the Jordan–Hölder theorem, groups with operators, minimal normal subgroups and the socle, chief series, chain conditions, and direct decompositions up to the Krull–Remak–Schmidt theorem. It adds three statements that tie these together, and then twenty-three exercises in no particular order.

Notation. For a finite group $G$: $l(G)$ is the composition length ([[grp.series.composition-factors]]) and $c(G)$ the number of composition series ([[grp.series.counting-composition-series]]). We write $\operatorname{cl}(G)$ for the chief length ([[grp.series.chief-series]]); and we write $r(G)$ for the largest $k$ such that $G$ is the internal direct product of $k$ subgroups other than $1$, with $r(1) = 0$. For $G \ne 1$, a decomposition with $r(G)$ members is a Remak decomposition, since none of its members can be split further; and by the Krull–Remak–Schmidt theorem every Remak decomposition of $G$ has $r(G)$ members ([[grp.series.krull-remak-schmidt]]). The theorem on lengths below needs only the definition; the examples and exercises read $r(G)$ off any Remak decomposition and so use that theorem. A chief factor $H/K$ is *central* if $H/K \le Z(G/K)$ ([[grp.series.centraliser-of-a-chief-factor]]). In $D_n$, of order $2n$, $r$ is a rotation of order $n$ and $s$ a reflection, so $s r s^{-1} = r^{-1}$. In $A_4$ and $S_4$, $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-s4-and-c2-times-a4 check=attacked,script -->
**Two groups of order $24$ with the same factors.**

*Case 1: $S_4$.* Its normal subgroups are $1$, $V_4$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-sn]]). They form a chain, so $S_4$ has exactly one chief series,

$$S_4 > A_4 > V_4 > 1,$$

with factors of orders $2$, $3$, $4$ from the top: the groups $C_2$, $C_3$ and $V_4$. The factor $V_4$ is not simple; refining by a subgroup $\langle v \rangle$ of order $2$ of $V_4$ gives a composition series, so the composition factors are $C_2, C_3, C_2, C_2$.

*Case 2: $C_2 \times A_4$.* Write $Z = C_2 \times 1$, $A = 1 \times A_4$ and $V = 1 \times V_4$. The normal subgroups are $1$, $Z$, $V$, $ZV$, $A$ and the whole group $G$, of orders $1, 2, 4, 8, 12, 24$ ([[x.grp.series.chief-series.03]]). There are three chief series:

$$G > A > V > 1, \qquad G > ZV > V > 1, \qquad G > ZV > Z > 1,$$

with factors of orders $2, 3, 4$; $\ 3, 2, 4$; $\ 3, 4, 2$. In each the factors are the groups $C_2$, $C_3$ and $V_4$ (for $ZV/Z$ note that $ZV = Z \times V$). The composition factors are again $C_2, C_2, C_2, C_3$.

*What the two cases show.* The two groups have the same order, the same composition factors, the same chief length $3$, and chief factors that are isomorphic as groups. What differs is how the factors are put together, and each topic of this cluster sees the difference in its own way.

- *Minimal normal subgroups.* $S_4$ has one, $V_4$, so its socle has order $4$. $C_2 \times A_4$ has two, $Z$ and $V$, and its socle $ZV$ has order $8$.
- *Chief series.* One against three. Moreover the number of central chief factors differs. In $S_4$ only the top factor is central: $A_4/V_4$ is not central in $S_4/V_4$, a non-abelian group of order $6$, and $V_4$ is not central because $Z(S_4) = 1$. In $C_2 \times A_4$ two factors of each chief series are central (those of orders $2$ and $3$; for instance $G/V$ is abelian of order $6$, so $A/V$ is central). By the Jordan–Hölder theorem for chief series the matched factors are isomorphic as groups on which $G$ acts ([[grp.series.chief-jordan-holder]]), so the number of central factors does not depend on the chief series.
- *Direct decompositions.* $S_4$ is indecomposable, since it has only one minimal normal subgroup (part 2 of [[grp.series.indecomposability-criteria]]). $C_2 \times A_4 = Z \times A$ is a Remak decomposition with two members, because $A_4$ also has only one minimal normal subgroup.
- *Composition series.* $c(S_4) = 3$, one for each subgroup of order $2$ of $V_4$. For $G = C_2 \times A_4$ the maximal normal subgroups are $A$ and $ZV$, so $c(G) = c(A_4) + c(C_2^3) = 3 + 21 = 24$ ([[grp.series.counting-composition-series]]).

So neither the composition factors nor the chief factors, taken as abstract groups, determine a group. The statements below compare the lengths that the cluster has attached to a group, and describe the groups in which nothing is hidden in the way the factors are stacked: the direct products of simple groups.

## Statements

<!-- unit: kind=theorem id=grp.series.characteristic-series check=attacked -->
**Definition and theorem (characteristic series).** Let $G$ be a finite group. A *characteristic series* of $G$ is a series

$$G = G_0 > G_1 > \cdots > G_n = 1$$

of characteristic subgroups of $G$ ([[grp.homs.characteristic-subgroup]]), without repeated terms, such that no characteristic subgroup $X$ of $G$ satisfies $G_{i+1} < X < G_i$ for any $i$. In the language of operators it is a $W$-composition series of $G$ for $W = \operatorname{Aut}(G)$, each automorphism acting as itself ([[grp.series.operator-composition-series]], part 4 of [[grp.series.special-cases-of-operators]]).

1. $G$ has a characteristic series, and every series of characteristic subgroups of $G$ without repeated terms can be refined to one.
2. Any two characteristic series of $G$ have the same length, written $\operatorname{ch}(G)$, and their factors can be matched so that matched factors are isomorphic by an isomorphism that commutes with the action of every automorphism of $G$.
3. Every factor $G_i/G_{i+1}$ of a characteristic series is a characteristically simple group, so it is isomorphic to $S \times \cdots \times S$ for a simple group $S$ ([[grp.series.characteristically-simple-group]]).
4. $\operatorname{ch}(G) \le \operatorname{cl}(G)$, with equality if and only if $G$ has a chief series all of whose terms are characteristic subgroups.

The converse of part 3 fails: a series of characteristic subgroups whose factors are all characteristically simple need not be a characteristic series ([[grp.series.eg-characteristic-series-of-small-groups]], the group $D_4 \times C_2$). The reason is that a subgroup strictly between $G_{i+1}$ and $G_i$ can be characteristic in $G$ without its image being characteristic in the group $G_i/G_{i+1}$: that group may have automorphisms that do not come from $G$.

<!-- unit: kind=theorem id=grp.series.length-inequalities check=attacked -->
**Theorem (the lengths compared).** Let $G$ be a finite group.

1. Let $G = H_0 > H_1 > \cdots > H_m = 1$ be a chain of subgroups each of which is subnormal in $G$. Then $m \le l(G)$, and $m = l(G)$ if and only if the chain is a composition series of $G$.
2. $2^{l(G)} \le |G|$, and equality holds if and only if every composition factor of $G$ has order $2$, that is, if and only if $|G|$ is a power of $2$.
3. $\operatorname{cl}(G) \le l(G)$, and equality holds if and only if every chief factor of $G$ is a simple group.
4. $r(G) \le \operatorname{cl}(G)$. Moreover $r(G) = \operatorname{cl}(G)$ if and only if $r(G) = l(G)$, if and only if $G$ is a direct product of simple groups.

Together with part 4 of [[grp.series.characteristic-series]]:

$$r(G) \le \operatorname{cl}(G) \le l(G) \le \log_2 |G| \qquad \text{and} \qquad \operatorname{ch}(G) \le \operatorname{cl}(G) .$$

Part 3 is [[x.grp.series.chief-series.17]] and part 4 contains [[x.grp.series.krull-remak-schmidt.10]]; they are restated here to have the whole chain in one place. A sharper bound than part 2 is $l(G) \le \Omega(|G|)$, the number of prime factors of $|G|$ counted with multiplicity ([[x.grp.series.jordan-holder.10]]). There is no inequality between $r(G)$ and $\operatorname{ch}(G)$: $V_4$ has $r = 2$ and $\operatorname{ch} = 1$, and $C_4$ has $r = 1$ and $\operatorname{ch} = 2$.

<!-- unit: kind=theorem id=grp.series.completely-reducible-groups check=attacked -->
**Theorem (direct products of simple groups).** For a finite group $G$ the following are equivalent.

- (i) $G$ is the internal direct product of finitely many simple subgroups. (The trivial group is the product of none.)
- (ii) Every normal subgroup of $G$ is a direct factor of $G$: for every $N \trianglelefteq G$ there is $K \trianglelefteq G$ with $G = N \times K$.
- (iii) $G = \operatorname{Soc}(G)$, that is, $G$ is generated by its minimal normal subgroups ([[grp.series.socle]]).

A finite group with these properties is called *completely reducible*. In (ii), when $G = S_1 \times \cdots \times S_k$ with simple $S_i$, the complement $K$ can be chosen to be the product of some of the $S_i$.

The theorem is about finite groups. Among infinite groups (ii) can hold in a group that is not a product of finitely many simple groups, and a chain condition restores the equivalence of (i) and (ii) (Exercise 14).

## Proofs

<!-- unit: kind=proof id=grp.series.characteristic-series.proof-operators-are-all-automorphisms of=grp.series.characteristic-series check=attacked -->
**Proof.**

*Idea.* Let all automorphisms of $G$ act as operators. Then the admissible subgroups are the characteristic subgroups, and the Jordan–Hölder theorem for groups with operators does the work.

Let $W = \operatorname{Aut}(G)$, each automorphism acting as itself. The $W$-subgroups of $G$ are the characteristic subgroups (part 4 of [[grp.series.special-cases-of-operators]]), and they are normal in $G$. So a $W$-series of $G$ is a series of characteristic subgroups. Its factor $G_i/G_{i+1}$ is $W$-simple exactly when it is not trivial and no normal $W$-subgroup of the $W$-group $G_i$ lies strictly between $G_{i+1}$ and $G_i$; the normal $W$-subgroups of $G_i$ are the characteristic subgroups of $G$ contained in $G_i$, since those are normal in $G$. So the characteristic series of the definition are exactly the $W$-composition series of $G$.

*Part 1.* A series of characteristic subgroups without repeated terms has length at most $\log_2 |G|$, because each index is at least $2$. So among the refinements of a given such series by characteristic subgroups, without repeated terms, there is one of greatest length. It has no proper refinement of the same kind, so it is a characteristic series. Starting from the series $G > 1$ (or from the series of length $0$ if $G = 1$) shows that one exists.

*Part 2.* This is part 3 of [[grp.series.operator-jordan-holder]] for the set $W$: any two $W$-composition series are $W$-equivalent, which means equal length and a matching of the factors by $W$-isomorphisms.

*Part 3.* Let $H/K$ be a factor of a characteristic series, and let $X/K$ be a characteristic subgroup of the group $H/K$, with $K \le X \le H$. Take any automorphism $\alpha$ of $G$. Since $\alpha(H) = H$ and $\alpha(K) = K$, the rule $hK \mapsto \alpha(h)K$ is an automorphism of $H/K$. It maps $X/K$ onto itself, so $\alpha(X) = X$. Hence $X$ is a characteristic subgroup of $G$ between $K$ and $H$, and so $X = K$ or $X = H$. As $H/K \ne 1$, the group $H/K$ is characteristically simple, and the description of such groups is (i) $\Rightarrow$ (ii) of [[grp.series.characteristically-simple-group]].

*Part 4.* A characteristic series is a normal series without repeated terms, so its length is at most $\operatorname{cl}(G)$ and it can be refined to a chief series (part 2 of [[grp.series.chief-jordan-holder]]). If $\operatorname{ch}(G) = \operatorname{cl}(G)$, that refinement has the same length, so it adds nothing: the characteristic series is itself a chief series, and its terms are characteristic. Conversely, let a chief series consist of characteristic subgroups. No normal subgroup of $G$ can be inserted in it, so no characteristic subgroup can; it is a characteristic series, and $\operatorname{ch}(G) = \operatorname{cl}(G)$.

*Uses.* [[grp.series.operator-jordan-holder]]; [[grp.series.special-cases-of-operators]]; [[grp.series.characteristically-simple-group]]; [[grp.series.chief-jordan-holder]].

*Packaging.* No new argument is needed for existence, refinement or uniqueness: the choice $W = \operatorname{Aut}(G)$ turns the operator theorems into statements about characteristic subgroups, as the choice $W = \operatorname{Inn}(G)$ turned them into statements about chief series. The only step special to this case is part 3, where an automorphism of $G$ is pushed down to a factor.

<!-- unit: kind=proof id=grp.series.length-inequalities.proof-refine-and-count of=grp.series.length-inequalities check=attacked -->
**Proof A (refine and count).**

*Idea.* Each of the four kinds of chain can be refined to a chain of the next kind, and refining cannot shorten a chain.

*Part 1.* Each $H_{i+1}$ is subnormal in $G$ and contained in $H_i$, so it is subnormal in $H_i$ (part 2 of [[grp.series.subnormal-closure-properties]]): there are subgroups $H_i = L_0 \trianglerighteq L_1 \trianglerighteq \cdots \trianglerighteq L_d = H_{i+1}$, which we take without repetition. Inserting them for every $i$ gives a subnormal series of $G$ without repeated terms, of length at least $m$, that contains every $H_i$. It refines to a composition series (part 1 of [[grp.series.refine-to-composition-series]]), whose length is $l(G)$. So $m \le l(G)$. If $m = l(G)$, neither step added a term: each $H_{i+1}$ is normal in $H_i$, and the chain is a subnormal series equal to its refinement, a composition series. Conversely a composition series has length $l(G)$.

*Part 2.* $|G|$ is the product of the orders of its composition factors ([[grp.series.order-from-factors]]), and each of these $l(G)$ orders is at least $2$. Equality holds exactly when each is $2$. If so, $|G| = 2^{l(G)}$ is a power of $2$. Conversely, if $|G|$ is a power of $2$, each composition factor is a simple group whose order is a power of $2$; such a group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]), which is a normal subgroup, so the group is abelian, and a simple abelian group has prime order. So each factor has order $2$.

*Part 3.* Write the factors of a chief series as products of $k_0, \dots, k_{n-1}$ simple groups, where $n = \operatorname{cl}(G)$. Then $l(G) = k_0 + \cdots + k_{n-1} \ge n$ (part 3 of [[grp.series.chief-factor-structure]]), with equality exactly when every $k_i = 1$, that is, when every factor of that chief series is simple. Every chief factor of $G$ is isomorphic to a factor of any given chief series (part 2 of [[grp.series.chief-jordan-holder]]), so this is the same as every chief factor being simple.

*Part 4.* For $G = 1$ all three numbers are $0$. Let $G \ne 1$ and let $G = G_1 \times \cdots \times G_r$ be a direct decomposition with $r = r(G)$ members, none of them trivial. Put $P_i = G_{i+1} \cdots G_r$ for $0 \le i \le r$, so $P_0 = G$ and $P_r = 1$. Then $G = P_0 > P_1 > \cdots > P_r = 1$ is a normal series without repeated terms, so $r \le \operatorname{cl}(G)$ (part 2 of [[grp.series.chief-jordan-holder]]).

Suppose $r = \operatorname{cl}(G)$. The series refines to a chief series of the same length, so it is a chief series, and its last non-trivial term $G_r$ is a minimal normal subgroup of $G$. A normal subgroup of $G_r$ is normal in $G$ (part 3 of [[grp.series.direct-factors-and-normality]]), so it is $1$ or $G_r$: $G_r$ is simple. The members of the decomposition can be numbered in any order, so every $G_i$ is simple.

Suppose $G$ is a direct product of $k$ simple groups. Then $k \le r(G)$ by the definition of $r(G)$, and $l(G) = k$ ([[grp.series.composition-factors-of-products]]). So $k \le r(G) \le \operatorname{cl}(G) \le l(G) = k$, and $r(G) = l(G)$.

Finally, if $r(G) = l(G)$ then $r(G) = \operatorname{cl}(G)$, by $r(G) \le \operatorname{cl}(G) \le l(G)$. This closes the circle.

*Uses.* [[grp.series.subnormal-closure-properties]]; [[grp.series.refine-to-composition-series]]; [[grp.series.order-from-factors]]; [[grp.series.chief-factor-structure]]; [[grp.series.chief-jordan-holder]]; [[grp.series.direct-factors-and-normality]]; [[grp.series.composition-factors-of-products]]. The Krull–Remak–Schmidt theorem is not used.

*Packaging.* A direct decomposition gives a normal series; a normal series refines to a chief series; a chief series refines to a composition series; and a composition series has factors of order at least $2$. Each inequality is one refinement, and each case of equality says that the refinement added nothing.

<!-- unit: kind=proof id=grp.series.length-inequalities.proof-length-is-strictly-monotone of=grp.series.length-inequalities check=attacked -->
**Proof B of part 1 (the length drops at every step).**

*Idea.* The composition length is a function on subnormal subgroups that strictly decreases along proper inclusions. A strictly decreasing sequence of integers from $l(G)$ to $0$ has at most $l(G)$ steps.

*Step 1.* Let $H < K$ be subgroups with $H$ normal in $K$, and suppose $K$ has a composition series. Then $l(K) = l(H) + l(K/H)$ ([[grp.series.length-additive]]), and $l(K/H) \ge 1$ because $K/H \ne 1$. So $l(H) \le l(K) - 1$, with equality exactly when $K/H$ is simple.

*Step 2.* Let $H < K$ with $H$ subnormal in $K$, and choose $K = L_0 \triangleright L_1 \triangleright \cdots \triangleright L_d = H$ without repetition, $d \ge 1$. By Step 1 applied $d$ times, $l(H) \le l(K) - d$. So $l(H) \le l(K) - 1$, and equality forces $d = 1$ and $K/H$ simple: that is, $H$ is normal in $K$ with simple quotient.

*Step 3.* In the chain of the theorem, each $H_{i+1}$ is subnormal in $H_i$ (part 2 of [[grp.series.subnormal-closure-properties]]), and each $H_i$ has a composition series, being finite. By Step 2 the integers $l(H_0) = l(G) > l(H_1) > \cdots > l(H_m) = 0$ decrease strictly, so $m \le l(G)$. If $m = l(G)$ each drop is exactly $1$, and by Step 2 each $H_{i+1}$ is normal in $H_i$ with simple quotient: the chain is a composition series.

*Uses.* [[grp.series.length-additive]]; [[grp.series.subnormal-closure-properties]].

*Packaging.* Step 2 is the reusable part: among subnormal subgroups, $H < K$ implies $l(H) < l(K)$. It fails for subgroups that are not subnormal: $A_4 < A_5$, and $l(A_4) = 3 > 1 = l(A_5)$.

**The two proofs compared.** Proof A works with series: it needs the refinement theorem, and it gives the four inequalities by one method. Proof B never refines anything. It uses only that lengths add over a normal subgroup and its quotient, and it yields a statement about two subnormal subgroups, with no series in sight. Proof A is the one that generalises to operators (replace "subnormal" by "admissible" throughout, [[grp.series.operator-jordan-holder]]); Proof B is the one to remember when a quick bound is needed, as in Exercise 21.

<!-- unit: kind=proof id=grp.series.completely-reducible-groups.proof-split-off-a-minimal-normal-subgroup of=grp.series.completely-reducible-groups check=attacked -->
**Proof A (split off a minimal normal subgroup).** We prove (i) $\Rightarrow$ (iii) $\Rightarrow$ (ii) $\Rightarrow$ (i).

*Idea.* A minimal normal subgroup either lies inside a given normal subgroup or meets it only in the identity. So minimal normal subgroups can be added to a normal subgroup one at a time, keeping a product direct, and split off one at a time when every normal subgroup has a complement.

*(i) $\Rightarrow$ (iii).* Let $G = S_1 \times \cdots \times S_k$ with simple $S_i$. Each $S_i$ is normal in $G$ and not trivial, and a normal subgroup of $G$ contained in $S_i$ is a normal subgroup of $S_i$, so it is $1$ or $S_i$. So each $S_i$ is a minimal normal subgroup of $G$, and they generate $G$.

*(iii) $\Rightarrow$ (ii).* Let $N \trianglelefteq G$. Among the normal subgroups $K$ of $G$ with $N \cap K = 1$ (there is one, $K = 1$) choose one of greatest order. Suppose $NK \ne G$. Since the minimal normal subgroups generate $G$, some minimal normal subgroup $M$ is not contained in the normal subgroup $NK$, and then $M \cap NK = 1$ (part 1 of [[grp.series.minimal-normal-subgroups-commute]]). The subgroup $KM$ is normal in $G$, and it is larger than $K$ because $M \ne 1$ and $M \cap K = 1$. It still meets $N$ only in the identity: if $n = km$ with $n \in N$, $k \in K$, $m \in M$, then $m = k^{-1}n \in NK \cap M = 1$, so $n = k \in N \cap K = 1$. This contradicts the choice of $K$. So $NK = G$, and with $N \cap K = 1$ and both normal, $G = N \times K$ ([[grp.products.internal-direct-product]]).

*(ii) $\Rightarrow$ (i).* By induction on $|G|$; for $G = 1$ there is nothing to prove. Let $G \ne 1$ and let $N$ be a minimal normal subgroup of $G$ ([[grp.series.minimal-normal-subgroup-exists]]). By (ii), $G = N \times K$ for some $K$.

- $N$ is simple: a normal subgroup of $N$ is normal in $G$ because $N$ is a direct factor (part 3 of [[grp.series.direct-factors-and-normality]]), so it is $1$ or $N$.
- $K$ satisfies (ii). Let $L \trianglelefteq K$. Then $L \trianglelefteq G$ for the same reason, so $G = L \times L'$ for some $L' \trianglelefteq G$. As $L \le K$, Dedekind's law gives $K = K \cap LL' = L\,(K \cap L')$ ([[grp.cosets.dedekind-law]]). Here $K \cap L'$ is normal in $K$ and meets $L$ only in the identity, so $K = L \times (K \cap L')$.

Since $|K| < |G|$, the induction hypothesis gives $K = S_2 \times \cdots \times S_k$ with simple $S_i$, and then $G = N \times S_2 \times \cdots \times S_k$ (part 2 of [[grp.series.direct-factors-compose]]).

*Uses.* [[grp.series.minimal-normal-subgroups-commute]]; [[grp.series.minimal-normal-subgroup-exists]]; [[grp.series.direct-factors-and-normality]]; [[grp.cosets.dedekind-law]]; [[grp.products.internal-direct-product]]; [[grp.series.direct-factors-compose]].

*Packaging.* Two moves. To build a complement: take a normal subgroup that is as large as possible subject to meeting $N$ only in the identity, and show that a minimal normal subgroup outside $NK$ would enlarge it. To pass (ii) to a direct factor: cut a complement in $G$ down to $K$ with Dedekind's law.

<!-- unit: kind=proof id=grp.series.completely-reducible-groups.proof-maximal-direct-product-of-simple-normal-subgroups of=grp.series.completely-reducible-groups check=attacked -->
**Proof B (a largest direct product of simple normal subgroups).** We prove (i) $\Leftrightarrow$ (iii), (i) $\Rightarrow$ (ii) with the complement a product of some of the $S_i$, and (ii) $\Rightarrow$ (i) without induction.

*Idea.* Choose a direct product of simple normal subgroups that cannot be enlarged, and show that it is everything; or, for a given $N$, a product of some of the $S_i$ that is as large as possible subject to meeting $N$ only in the identity.

*(i) $\Leftrightarrow$ (iii).* (i) $\Rightarrow$ (iii) is as in Proof A. Conversely the socle of a finite group is an internal direct product of simple groups (part 4 of [[grp.series.socle]]), so $G = \operatorname{Soc}(G)$ gives (i).

*(i) $\Rightarrow$ (ii).* Let $G = S_1 \times \cdots \times S_k$ and $N \trianglelefteq G$. For a set $I$ of indices write $S_I$ for the product of the $S_i$ with $i \in I$. Choose $I$ with $N \cap S_I = 1$ and with as many elements as possible ($I = \emptyset$ is allowed). Let $j \notin I$. By the choice of $I$, $N \cap S_I S_j \ne 1$: take $n \ne e$ in it and write $n = t s$ with $t \in S_I$ and $s \in S_j$. Then $s \ne e$, as otherwise $n \in N \cap S_I$. So $s = t^{-1}n$ is an element other than $e$ of $N S_I \cap S_j$. This is a normal subgroup of $G$ contained in $S_j$, so a normal subgroup of the simple group $S_j$, and it is not trivial; so $S_j \le N S_I$. This holds for every $j \notin I$, and $S_i \le N S_I$ for $i \in I$. So $N S_I = G$, and $G = N \times S_I$.

*(ii) $\Rightarrow$ (i).* Consider the lists $S_1, \dots, S_k$ ($k \ge 0$) of simple normal subgroups of $G$ whose product $P = S_1 \cdots S_k$ is direct, and choose one for which $|P|$ is greatest. By (ii), $G = P \times C$ for some $C \trianglelefteq G$. Suppose $C \ne 1$. Then $C$ contains a minimal normal subgroup $N$ of $G$ (part 1 of [[grp.series.minimal-normal-subgroup-exists]]). By (ii) again $N$ is a direct factor of $G$, so a normal subgroup of $N$ is normal in $G$ (part 3 of [[grp.series.direct-factors-and-normality]]) and $N$ is simple. Also $N \cap P \le C \cap P = 1$. So $S_1, \dots, S_k, N$ is a longer list with direct product $P \times N$ ([[grp.products.internal-product-of-many]]), contradicting the choice. Hence $C = 1$ and $G = P$.

*Uses.* [[grp.series.socle]] (part 4); [[grp.series.minimal-normal-subgroup-exists]]; [[grp.series.direct-factors-and-normality]]; [[grp.products.internal-product-of-many]].

*Packaging.* The same extremal choice twice: something as large as possible subject to a product staying direct. This is how the structure of a minimal normal subgroup and of a characteristically simple group was found ([[grp.series.characteristically-simple-group]]).

**The two proofs compared.** Proof A goes round the circle once and uses nothing from the lesson on the socle beyond the fact that a minimal normal subgroup lies in a normal subgroup or meets it only in the identity; its step (ii) $\Rightarrow$ (i) is an induction that needs (ii) to pass to a direct factor. Proof B avoids the induction and gives more in (i) $\Rightarrow$ (ii): the complement can be taken among the $2^k$ products $S_I$. In exchange it quotes the structure of the socle for (iii) $\Rightarrow$ (i). Proof A's step (iii) $\Rightarrow$ (ii) and Proof B's step (i) $\Rightarrow$ (ii) are the same extremal argument, run once with all normal subgroups and once with the products $S_I$ only.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-three-groups-of-order-24 check=attacked,script -->
**Example (three groups of order $24$ with the factors $C_2, C_2, C_2, C_3$).** Add $SL_2(\mathbb{F}_3)$ to the pair. Its normal subgroups are $1$, $Z = \lbrace \pm I \rbrace$, the quaternion subgroup $Q$ of order $8$, and the whole group ([[grp.zoo.sl2-f3-data-sheet]]). They form a chain, so there is one chief series, $SL_2(\mathbb{F}_3) > Q > Z > 1$, with factors of orders $3, 4, 2$; the factor $Q/Z$ has order $4$ and is not cyclic, since the six elements of $Q$ outside $Z$ have square $-I$, so it is $V_4$.

| | $S_4$ | $C_2 \times A_4$ | $SL_2(\mathbb{F}_3)$ |
|---|---|---|---|
| orders of the normal subgroups | $1, 4, 12, 24$ | $1, 2, 4, 8, 12, 24$ | $1, 2, 8, 24$ |
| chief series, by orders of factors from the top | $2, 3, 4$ | $2, 3, 4$; $\ 3, 2, 4$; $\ 3, 4, 2$ | $3, 4, 2$ |
| central chief factors | $1$ | $2$ | $2$ |
| order of the socle | $4$ | $8$ | $2$ |
| $r(G)$ | $1$ | $2$ | $1$ |
| $c(G)$ | $3$ | $24$ | $3$ |

For $SL_2(\mathbb{F}_3)$: the top factor is central because the quotient by $Q$ is abelian, and $Z$ is the centre; $Q/Z$ is not central, since conjugation by an element of order $3$ permutes the three subgroups of order $4$ of $Q$ cyclically. The only minimal normal subgroup is $Z$, so the socle is $Z$ and the group is indecomposable (part 2 of [[grp.series.indecomposability-criteria]]). The only maximal normal subgroup is $Q$, so $c(SL_2(\mathbb{F}_3)) = c(Q_8) = 3$.

All three groups have chief length $3$ and chief factors $C_2$, $C_3$, $V_4$. The row of central chief factors separates $S_4$ from the other two but not $C_2 \times A_4$ from $SL_2(\mathbb{F}_3)$; the socle separates all three. In $S_4$ the factor $V_4$ is at the bottom and $C_2$ at the top, in $SL_2(\mathbb{F}_3)$ the factor $V_4$ is in the middle and $C_2$ is at the bottom, and in $C_2 \times A_4$ the factor $C_2$ can be put in any of the three positions.

<!-- unit: kind=example id=grp.series.eg-characteristic-series-of-small-groups check=attacked,script -->
**Example (characteristic series of five $2$-groups).**

- $V_4$. Its automorphisms permute the three elements of order $2$ in all six ways, so the characteristic subgroups are $1$ and $V_4$: $\operatorname{ch}(V_4) = 1$, while $\operatorname{cl}(V_4) = 2$.
- $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$. The squares form the subgroup $\langle a^2 \rangle$, and the elements with $x^2 = e$ form $\Omega = \lbrace e, a^2, b, a^2 b \rbrace$. Both are characteristic, and $G > \Omega > \langle a^2 \rangle > 1$ has length $3 = \operatorname{cl}(G)$. So it is a characteristic series and $\operatorname{ch} = \operatorname{cl} = 3$.
- $Q_8$. The centre $Z$ is characteristic. The three subgroups of order $4$ are permuted transitively by automorphisms ([[grp.zoo.q8-automorphisms]]), so none is characteristic, and the characteristic subgroups are $1$, $Z$, $Q_8$: $\operatorname{ch}(Q_8) = 2 < 3 = \operatorname{cl}(Q_8)$. The factor $Q_8/Z$ is $V_4 \cong C_2 \times C_2$.
- $D_4$. Here $\langle r \rangle$ is the only cyclic subgroup of order $4$, so it is characteristic, and $D_4 > \langle r \rangle > \langle r^2 \rangle > 1$ is a characteristic series: $\operatorname{ch} = \operatorname{cl} = 3$.
- $G = D_4 \times C_2$, with $C_2 = \langle z \rangle$. Three characteristic subgroups: the derived subgroup $G' = \langle r^2 \rangle \times 1$ of order $2$; the centre $Z(G) = \langle r^2 \rangle \times \langle z \rangle$ of order $4$; and the subgroup $X$ generated by the elements of order $4$, which are $(r^{\pm 1}, z^i)$, so that $X = \langle r \rangle \times \langle z \rangle$ has order $8$. Then $G > X > Z(G) > G' > 1$ has length $4 = \operatorname{cl}(G)$, so it is a characteristic series and $\operatorname{ch}(G) = 4$. These five are in fact all the characteristic subgroups of $G$, whose automorphism group has order $64$.

The last group shows that part 3 of [[grp.series.characteristic-series]] has no converse. The series $G > Z(G) > 1$ consists of characteristic subgroups, and both factors, $G/Z(G)$ and $Z(G)$, are isomorphic to $V_4$, a characteristically simple group. Yet it is not a characteristic series, because $X$ and $G'$ can be inserted.

<!-- unit: kind=example id=grp.series.eg-completely-reducible-groups-of-small-order check=attacked,script -->
**Example (the completely reducible groups of order at most $60$).** Let $n = p_1^{a_1} \cdots p_t^{a_t} < 60$. A completely reducible group of order $n$ is a direct product of simple groups whose orders divide $n$. A simple group that is not abelian has order at least $60$ ([[grp.sylow.simple-of-order-60]], [[grp.sylow.no-simple-below-60]]), so every factor is cyclic of prime order, and collecting the factors by their primes,

$$G \cong C_{p_1}^{a_1} \times \cdots \times C_{p_t}^{a_t} .$$

So for each $n < 60$ there is exactly one completely reducible group of order $n$: the abelian group all of whose Sylow subgroups are elementary abelian. It is cyclic exactly when $n$ is squarefree. For $n = 12$ it is $C_2 \times C_2 \times C_3 \cong C_6 \times C_2$; the other four groups of order $12$ each have a normal subgroup that is not a direct factor.

For $n = 60$ there are two: $C_2 \times C_2 \times C_3 \times C_5 \cong C_{30} \times C_2$, and $A_5$, the only non-abelian simple group of order $60$ (a product with a non-abelian simple factor of order $60$ has no room for another factor). They have $r = \operatorname{cl} = l = 4$ and $r = \operatorname{cl} = l = 1$.

<!-- unit: kind=example id=grp.series.eg-reading-the-lattice-of-normal-subgroups check=attacked,script -->
**Example (what the lattice of normal subgroups shows: $D_6$).** The normal subgroups of $D_6$ are

$$1, \quad \langle r^3 \rangle, \quad \langle r^2 \rangle, \quad \langle r \rangle, \quad \langle r^2, s \rangle, \quad \langle r^2, rs \rangle, \quad D_6,$$

of orders $1, 2, 3, 6, 6, 6, 12$ ([[grp.zoo.dn-normal-subgroups]]). The inclusions among them are: $\langle r^3 \rangle$ and $\langle r^2 \rangle$ lie in $\langle r \rangle$; $\langle r^2 \rangle$ lies in $\langle r^2, s \rangle$ and in $\langle r^2, rs \rangle$; $\langle r^3 \rangle$ lies in neither of these two, each of which has the three powers of $r^2$ and three reflections. Several invariants of this cluster can be read from this picture alone.

- *Chief series* are the chains from $D_6$ to $1$ that cannot be made longer. There are four: through $\langle r \rangle$ and $\langle r^2 \rangle$; through $\langle r \rangle$ and $\langle r^3 \rangle$; through $\langle r^2, s \rangle$ and $\langle r^2 \rangle$; through $\langle r^2, rs \rangle$ and $\langle r^2 \rangle$. So $\operatorname{cl}(D_6) = 3$.
- *Minimal normal subgroups* are the normal subgroups directly above $1$: $\langle r^3 \rangle$ and $\langle r^2 \rangle$. The socle is their product $\langle r \rangle$.
- *Direct decompositions* into two factors are the pairs of normal subgroups with intersection $1$ and product $D_6$. The orders must multiply to $12$, and there is no normal subgroup of order $4$, so one member is $\langle r^3 \rangle$ and the other has order $6$ and does not contain $r^3$: there are two, $\langle r^2, s \rangle \times \langle r^3 \rangle$ and $\langle r^2, rs \rangle \times \langle r^3 \rangle$. Both are Remak decompositions, as a group of order $2$ or one isomorphic to $S_3$ is indecomposable; so $r(D_6) = 2$.
- *The maximal normal subgroups* are the three of order $6$; their intersection is $\langle r^2 \rangle$ (Exercise 10 is about this subgroup).

What the picture does not show: which chief factors are central, and what the factors are as groups. For those one has to look inside the group.

<!-- unit: kind=false-statement id=grp.series.false-length-two-means-a-product check=attacked,script -->
**False: "a group of composition length $2$ is the direct product of two simple groups."**

*Why it is tempting.* If $l(G) = 2$ there is a simple normal subgroup $M$ with $G/M$ simple, and $M \times G/M$ is a group with the same composition factors. Conversely a product of two simple groups has length $2$. It is easy to slide from "has the factors $M$ and $G/M$" to "is built from them in the simplest way".

*Witness.* $C_4$. Its composition series is $C_4 > C_2 > 1$, with factors $C_2, C_2$, so $l(C_4) = 2$. It has only one subgroup of order $2$, so it is not the internal direct product of two subgroups of order $2$. This is the least order possible: a group of order $1$, $2$ or $3$ has length at most $1$.

*The failing step.* "$G/M$ is a factor of $G$" does not give a subgroup of $G$ isomorphic to $G/M$ that is normal and meets $M$ only in the identity. In $C_4$ the only subgroup with $H \cap C_2 = 1$ is $H = 1$. In $S_3$, of length $2$, the normal subgroup $A_3$ has complements, but none is normal. In $SL_2(\mathbb{F}_5)$, with composition series $SL_2(\mathbb{F}_5) > \lbrace \pm I \rbrace > 1$ ([[grp.series.eg-three-groups-with-factors-c2-and-a5]]), the subgroup $\lbrace \pm I \rbrace$ has no complement: a complement would have order $60$ and so contain an element of order $2$, and the only element of order $2$ is $-I$ (a matrix $g$ with $g^2 = I$ and $g \ne \pm I$ has both eigenvalues $1$ and $-1$, so determinant $-1$).

*What is true.* A group $G$ of length $2$ is a direct product of two simple groups exactly when it has two different maximal normal subgroups $M$ and $N$. Indeed $M \cap N$ is then a maximal normal subgroup of $M$, which is simple because $l(M) = 1$; so $M \cap N = 1$ and $G \cong G/M \times G/N$ ([[grp.series.two-maximal-normal-subgroups]], parts 3 and 4). Otherwise $G$ has one maximal normal subgroup $M$, and $G > M > 1$ is its only composition series.

<!-- unit: kind=false-statement id=grp.series.false-normal-series-with-simple-factors-exists check=attacked,script -->
**False: "every finite group has a normal series all of whose factors are simple."**

*Why it is tempting.* Every finite group has a composition series, whose factors are simple, and a chief series, whose terms are normal. One expects a series with both properties, or reads "normal series" where "subnormal series" is meant.

*Witness.* $A_4$. Its normal subgroups are $1$, $V_4$ and $A_4$ ([[grp.zoo.a4-normal-subgroups]]), so its normal series without repeated terms are $A_4 > 1$ and $A_4 > V_4 > 1$. The first has the factor $A_4$ and the second the factor $V_4$; neither is simple. In terms of lengths: $\operatorname{cl}(A_4) = 2 < 3 = l(A_4)$.

*Least order.* A normal series without repeated terms and with simple factors is a chief series and a composition series at once, so it exists exactly when $\operatorname{cl}(G) = l(G)$ (part 3 of [[grp.series.length-inequalities]]). For a group of order less than $12$ this holds. A group of prime order is simple. A group of order $4$, $8$ or $9$ has a chief series with factors of prime order ([[x.grp.series.chief-series.07]]). A group of order $6$ or $10$ has a subgroup of order $3$ or $5$, of index $2$ and so normal, and $G > C_q > 1$ is such a series. Among the five groups of order $12$, $A_4$ is the only one for which it fails (Exercise 23).

*The failing step.* In "refine a chief series to a composition series; its terms are normal": the terms that the refinement adds are normal in the term above, not in $G$. The three subgroups of order $2$ of $V_4$ are permuted by conjugation with a $3$-cycle. The same witness refutes "chief factors are simple" ([[grp.series.false-chief-factors-are-simple]]); the present statement is what that one would give for series.

<!-- unit: kind=false-statement id=grp.series.false-direct-factor-of-a-normal-subgroup-is-a-direct-factor check=attacked,script -->
**False: "let $M \trianglelefteq G$ and $M = A \times B$ with $A \ne 1$, $B \ne 1$ and $A \trianglelefteq G$; then $A$ is a direct factor of $G$."**

*Why it is tempting.* A direct factor of a direct factor of $G$ is a direct factor of $G$ (part 1 of [[grp.series.direct-factors-compose]]). The statement replaces the outer "direct factor" by "normal subgroup" and, to make up for it, asks $A$ to be normal in $G$.

*Witness.* $G = D_4$, $M = \langle r^2, s \rangle = \lbrace e, r^2, s, r^2 s \rbrace$, $A = \langle r^2 \rangle$, $B = \langle s \rangle$. Here $M$ is normal in $D_4$ (index $2$), $M = A \times B$ is a Klein four-group, and $A = Z(D_4)$ is normal in $D_4$. But $A$ is not a direct factor of $D_4$: every normal subgroup of $D_4$ other than $1$ contains $r^2$ (a non-trivial normal subgroup of a $2$-group contains an element of the centre other than $e$, and the centre is $\langle r^2 \rangle$), so no normal subgroup $K \ne 1$ has $A \cap K = 1$, and $D_4$ is indecomposable (part 2 of [[grp.series.indecomposability-criteria]]).

*Least order.* $M$ is the product of two subgroups other than $1$, so $|M| \ge 4$; and $M \ne G$, as otherwise the statement is true. (Without the condition $B \ne 1$ the statement would say that every normal subgroup is a direct factor, which fails already in $C_4$.) So $|G| \ge 8$, and $D_4$ has the least possible order. An abelian witness of order $8$: in $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$ take $M = \langle a^2 \rangle \times \langle b \rangle$ and $A = \langle a^2 \rangle$. A complement $K$ of $A$ would have order $4$ and no element of order $4$ (its square would be $a^2$), so $K = M$, which contains $a^2$.

*The failing step.* The proof for a direct factor $H$ of $G = H \times K$ builds the complement of $A$ as $BK$; it uses $K$. When $M$ is only normal there is no $K$ to multiply $B$ by, and the candidate $B$ itself need not be normal in $G$: here $\langle s \rangle$ is not normal in $D_4$ ([[grp.zoo.false-normal-in-normal-is-normal]]).

## Exercises

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.01 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 1.** True or false? All groups are finite.

(a) An indecomposable group of composition length $2$ has exactly one composition series.
(b) If every normal subgroup $N$ of $G$ has a complement (a subgroup $H$ with $NH = G$ and $N \cap H = 1$), then $G$ is a direct product of simple groups.
(c) Every non-trivial group has a characteristic subgroup isomorphic to $S \times \cdots \times S$ for some simple group $S$.
(d) If $f$ is a normal endomorphism of a direct product $G$ of simple groups, then $G = \ker f \times \operatorname{im} f$.
(e) If $H$ and $K$ are normal subgroups of $G$, then $l(HK) + l(H \cap K) = l(H) + l(K)$.
(f) If $H$ and $K$ are subnormal subgroups of $G$, then $l(\langle H, K \rangle) + l(H \cap K) = l(H) + l(K)$.
(g) Two indecomposable groups of the same order, with the same chief factors up to isomorphism and with socles of the same order, are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) True. (f) False. (g) False.

(a) Let $l(G) = 2$. A composition series is $G > M > 1$ with $M$ a maximal normal subgroup. If there were two, $G > M > 1$ and $G > N > 1$ with $M \ne N$, then $M \cap N$ would be a maximal normal subgroup of the simple group $M$, so $M \cap N = 1$; and $G = MN$ ([[grp.series.two-maximal-normal-subgroups]]). Then $G = M \times N$ would be decomposable.

(b) $S_3$. Its normal subgroups are $1$, $A_3$ and $S_3$, and $A_3$ has the complement $\langle (1\,2) \rangle$. But $S_3$ is not a direct product of simple groups: such a group of order $6$ is $C_2 \times C_3$, which is abelian. The complement is not normal, and (ii) of [[grp.series.completely-reducible-groups]] asks for a normal one.

(c) Take a characteristic series $G = G_0 > \cdots > G_n = 1$; $n \ge 1$ as $G \ne 1$. Its last factor $G_{n-1}/1 = G_{n-1}$ is a characteristic subgroup of $G$ and a characteristically simple group, so a product of copies of one simple group (parts 1 and 3 of [[grp.series.characteristic-series]]).

(d) Let $G = V_4 = \lbrace e, a, b, ab \rbrace$ and let $f$ be the endomorphism with $f(a) = e$ and $f(b) = a$. It is normal, as $G$ is abelian. Its kernel is $\lbrace e, a \rbrace$ and its image is $\lbrace e, a \rbrace$, so their product is not $G$. Fitting's lemma gives a decomposition for a power of $f$ only; here $f^2$ is trivial and $G = \ker f^2 \times \operatorname{im} f^2 = G \times 1$.

(e) $K$ is normal in $HK$ and $H \cap K$ in $H$, and $HK/K \cong H/(H \cap K)$ ([[grp.homs.second-isomorphism]]). By [[grp.series.length-additive]], $l(HK) = l(K) + l(HK/K)$ and $l(H) = l(H \cap K) + l(H/(H \cap K))$. Subtracting gives the claim.

(f) In $D_4$ take $H = \langle s \rangle$ and $K = \langle rs \rangle$. Both are subnormal: $\langle s \rangle \trianglelefteq \langle r^2, s \rangle \trianglelefteq D_4$ and $\langle rs \rangle \trianglelefteq \langle r^2, rs \rangle \trianglelefteq D_4$. They generate $D_4$, since $(rs)s = r$, and meet in $1$. So the left side is $3 + 0$ and the right side is $1 + 1$.

(g) $D_4$ and $Q_8$. Each has order $8$ and three chief factors of order $2$ ([[x.grp.series.chief-series.07]]); in each the only minimal normal subgroup is the centre, of order $2$, so the socles have order $2$ and both groups are indecomposable (part 2 of [[grp.series.indecomposability-criteria]]). They are not isomorphic: $Q_8$ has six elements of order $4$ and $D_4$ has two; also $c(D_4) = 7$ and $c(Q_8) = 3$.

**Techniques.** [[tech.slide-across-the-diamond]] in (a) and (e): the quotient on one side of a diamond is moved to the other. [[tech.distinguish-by-an-invariant]] in (g). [[tech.pass-through-a-characteristic-subgroup]] in (c).

**Where else.** (a) completes [[grp.series.false-length-two-means-a-product]]; (d) is the warning attached to [[grp.series.fitting-lemma]]; for (f) see Exercise 21, where the two subgroups reappear; (g) repeats the lesson of [[grp.zoo.pair-q8-and-d4]] in the language of this cluster.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** There are five groups of order $12$: $C_{12}$, $C_6 \times C_2$, $D_6$, the dicyclic group $\mathrm{Dic}_3 = \langle a, x : a^6 = e,\ x^2 = a^3,\ x a x^{-1} = a^{-1} \rangle$, and $A_4$. For each find: the chief length; the order of the socle; $r(G)$; the number of central factors in a chief series; and the number of chief series. Which of the five columns tells all five groups apart?

<details>
<summary>Solution</summary>

**Answer.**

| | $\operatorname{cl}$ | order of socle | $r$ | central chief factors | chief series |
|---|---|---|---|---|---|
| $C_{12}$ | $3$ | $6$ | $2$ | $3$ | $3$ |
| $C_6 \times C_2$ | $3$ | $12$ | $3$ | $3$ | $9$ |
| $D_6$ | $3$ | $6$ | $2$ | $2$ | $4$ |
| $\mathrm{Dic}_3$ | $3$ | $6$ | $1$ | $2$ | $2$ |
| $A_4$ | $2$ | $4$ | $1$ | $1$ | $1$ |

Only the last column separates all five.

*$C_{12}$.* Every subgroup is normal and there is one of each order dividing $12$. A chief series has factors of orders $2, 2, 3$ in some order, and the order determines the series: three chief series. The minimal normal subgroups are those of orders $2$ and $3$, with product of order $6$. $C_{12} \cong C_4 \times C_3$ with both factors indecomposable, so $r = 2$. In an abelian group every chief factor is central.

*$C_6 \times C_2 \cong C_2 \times C_2 \times C_3$.* A product of three simple groups, so it is its own socle and $r = \operatorname{cl} = l = 3$ ([[grp.series.length-inequalities]]). Chief series are composition series, as the group is abelian, and $c(V_4 \times C_3) = \binom{3}{1} \cdot 3 \cdot 1 = 9$ (part 3 of [[grp.series.counting-composition-series]]).

*$D_6$.* By [[grp.series.eg-reading-the-lattice-of-normal-subgroups]]: chief length $3$, socle $\langle r \rangle$ of order $6$, $r(D_6) = 2$, four chief series. In the chief series $D_6 > \langle r \rangle > \langle r^3 \rangle > 1$ the top factor is central (the quotient has order $2$), the bottom one is central ($r^3$ commutes with $r$ and $s$), and the middle one is not: $D_6/\langle r^3 \rangle$ has order $6$ and is not abelian, since $s r s^{-1} r^{-1} = r^{-2} \notin \langle r^3 \rangle$.

*$\mathrm{Dic}_3$.* The six elements outside $\langle a \rangle$ are $a^i x$, and $(a^i x)^2 = a^i (x a^i x^{-1}) x^2 = a^i a^{-i} a^3 = a^3$, so they have order $4$ ([[grp.zoo.dic3]]). A normal subgroup containing one of them has order divisible by $4$; it is not of order $4$, because $a x a^{-1} = a (x a^{-1} x^{-1}) x = a^2 x \notin \langle x \rangle = \lbrace e, x, a^3, a^3 x \rbrace$ and likewise for the other two subgroups of order $4$; so it is the whole group. The other normal subgroups lie in $\langle a \rangle$: they are $1$, $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle a \rangle$, all normal. So the chief series are $G > \langle a \rangle > \langle a^2 \rangle > 1$ and $G > \langle a \rangle > \langle a^3 \rangle > 1$; the socle is $\langle a^2 \rangle \langle a^3 \rangle = \langle a \rangle$. A decomposition into two factors would need normal subgroups of orders $2$ and $6$ or $3$ and $4$ with intersection $1$, and there are none ($\langle a^3 \rangle \le \langle a \rangle$): $r = 1$. In the second series the top and bottom factors are central ($a^3 = x^2$ commutes with $a$ and $x$) and the middle one is not, as for $D_6$.

*$A_4$.* Normal subgroups $1$, $V_4$, $A_4$: one chief series, of length $2$; socle $V_4$; indecomposable; the top factor is central and $V_4$ is not, as $Z(A_4) = 1$.

The number of central factors is the same for every chief series of a group ([[grp.series.chief-jordan-holder]]), so it may be computed from any one. $C_{12}$ and $D_6$ agree in the first three columns.

**Techniques.** [[tech.distinguish-by-an-invariant]]. [[tech.count-by-successive-choices]] for the chief series of the abelian groups.

**Where else.** The numbers of composition series of these groups are in [[x.grp.series.composition-factors-in-practice.03]], the chief series of $D_6$ in [[x.grp.series.chief-series.02]], and its Remak decompositions in [[x.grp.series.krull-remak-schmidt.02]]. [[grp.zoo.eg-order-statistics-of-order-12]] tells the five groups apart by element orders.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.03 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 3.** Let $G$ be a finite group. Prove that the following are equivalent: (i) every composition series of $G$ is a chief series of $G$; (ii) every subnormal subgroup of $G$ is normal in $G$. Decide which of $Q_8$, $D_4$, $S_3$, $A_4$, $S_4$ have these properties. Which groups of prime power order have them?

<details>
<summary>Solution</summary>

*(ii) $\Rightarrow$ (i).* The terms of a composition series are subnormal in $G$, so by (ii) they are normal: the series is a normal series without repeated terms. A normal subgroup $X$ of $G$ with $G_{i+1} < X < G_i$ would give the proper non-trivial normal subgroup $X/G_{i+1}$ of the simple group $G_i/G_{i+1}$. So nothing can be inserted, and the series is a chief series.

*(i) $\Rightarrow$ (ii).* Let $H$ be subnormal in $G$, and take a series $G = H_0 \trianglerighteq H_1 \trianglerighteq \cdots \trianglerighteq H_d = H \trianglerighteq 1$; delete repeated terms. It refines to a composition series ([[grp.series.composition-series-through-a-normal-subgroup]]), of which $H$ is a term. By (i) this is a chief series, so $H$ is normal in $G$.

*The five groups.*

- $Q_8$: yes. Every subgroup is normal ([[grp.zoo.q8-hamiltonian]]).
- $S_3$: yes. A proper subnormal subgroup lies in a proper normal subgroup, so in $A_3$; the subnormal subgroups are $1$, $A_3$, $S_3$, all normal.
- $D_4$: no. $\langle s \rangle \trianglelefteq \langle r^2, s \rangle \trianglelefteq D_4$, and $\langle s \rangle$ is not normal.
- $A_4$: no. A subgroup of order $2$ of $V_4$ is subnormal and not normal.
- $S_4$: no, for the same subgroup.

*Prime power order.* In a group of order $p^n$ every subgroup is subnormal ([[grp.pgroups.subgroups-subnormal]]). So (ii) says that every subgroup is normal. These are the abelian $p$-groups and, for $p = 2$, some non-abelian groups such as $Q_8$ ([[grp.nilpotent.dedekind-groups]]).

In a group with (i) and (ii), $\operatorname{cl}(G) = l(G)$ and the number of chief series equals $c(G)$. The converse fails: $D_4$ has $\operatorname{cl} = l = 3$.

**Techniques.** None from the registry. The proof passes between subgroups and series: a subnormal subgroup is a term of a composition series.

**Where else.** [[grp.zoo.d4-normality-not-transitive]]; [[grp.zoo.false-a4-normality-is-transitive]]; Exercise 20(c) shows that completely reducible groups have property (ii); Exercise 11 counts the composition series that are chief series.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** In $G = C_2 \times A_4$, with $Z$, $V$, $A$ as in the pair, take the two chief series

$$\mathcal{H}:\ G = H_0 > H_1 = A > H_2 = V > H_3 = 1, \qquad \mathcal{K}:\ G = K_0 > K_1 = ZV > K_2 = Z > K_3 = 1 .$$

Compute the orders of all the subgroups $H_{i,j} = H_{i+1}(H_i \cap K_j)$ and $K_{j,i} = K_{j+1}(K_j \cap H_i)$ of the refinement grid ([[grp.series.butterfly-grid]]). Which factors $H_{i,j}/H_{i,j+1}$ are not trivial, and with which factor of the other grid is each matched?

<details>
<summary>Solution</summary>

**Answer.** Orders of $H_{i,j}$ (rows $i = 0, 1, 2$; columns $j = 0, 1, 2, 3$) and of $K_{j,i}$ (rows $j = 0, 1, 2$; columns $i = 0, 1, 2, 3$):

$$\begin{pmatrix} 24 & 24 & 24 & 12 \\ 12 & 4 & 4 & 4 \\ 4 & 4 & 1 & 1 \end{pmatrix} \qquad \begin{pmatrix} 24 & 24 & 8 & 8 \\ 8 & 8 & 8 & 2 \\ 2 & 1 & 1 & 1 \end{pmatrix}$$

The non-trivial factors are $H_{0,2}/H_{0,3} = G/A$ of order $2$, $H_{1,0}/H_{1,1} = A/V$ of order $3$ and $H_{2,1}/H_{2,2} = V$ of order $4$. They are matched with $K_{2,0}/K_{2,1} = Z$, $K_{0,1}/K_{0,2} = G/ZV$ and $K_{1,2}/K_{1,3} = ZV/Z$.

*First grid.* Row $0$: $H_{0,j} = A K_j$, which is $G$ for $K_j = G, ZV, Z$ (each contains $Z$, and $AZ = G$) and $A$ for $K_3 = 1$. Row $1$: $H_{1,j} = V (A \cap K_j)$; $A \cap G = A$, $A \cap ZV = V$, $A \cap Z = 1$, so the row is $A, V, V, V$. Row $2$: $H_{2,j} = V \cap K_j$, which is $V, V, 1, 1$.

*Second grid.* Row $0$: $K_{0,i} = ZV \cdot H_i$, which is $G, G, ZV, ZV$. Row $1$: $K_{1,i} = Z (ZV \cap H_i)$; $ZV \cap A = V$, so the row is $ZV, ZV, ZV, Z$. Row $2$: $K_{2,i} = Z \cap H_i$, which is $Z, 1, 1, 1$.

*Matching.* The theorem matches the factor at $(i, j)$ of the first grid with the factor at $(j, i)$ of the second. At $(0,2)$: $G/A$ against $Z/1$. At $(1,0)$: $A/V$ against $G/ZV$. At $(2,1)$: $V/1$ against $ZV/Z$. In each pair the two factors have the same order, and all other factors are trivial in both grids.

Each series is its own refinement once repeated terms are deleted, as it must be for two series that cannot be refined. The isomorphisms are those of the second isomorphism theorem, for instance $v \mapsto vZ$ from $V$ to $ZV/Z$, and they commute with conjugation by $G$: this is the Jordan–Hölder theorem for chief series seen in one grid.

**Techniques.** None from the registry beyond computing intersections and products; the grid itself is the method of [[grp.series.schreier-refinement]].

**Where else.** [[grp.series.butterfly-grid]] has the same computation for composition series; [[x.grp.series.chief-series.03]] lists the three chief series of this group; the third chief series $G > ZV > V > 1$ gives two more grids to try.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.05 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 5.** Let $G$ be a group that satisfies Max-n. Here is a proof that $\operatorname{Soc}(G)$ is the internal direct product of finitely many minimal normal subgroups of $G$. One step is missing; supply it.

1. If $G$ has no minimal normal subgroup, $\operatorname{Soc}(G) = 1$ is the product of none. Otherwise choose a minimal normal subgroup $M_1$ and put $P_1 = M_1$.
2. Suppose $M_1, \dots, M_j$ have been chosen and $P_j = M_1 \cdots M_j$ is their internal direct product. If every minimal normal subgroup of $G$ lies in $P_j$, stop. Otherwise choose a minimal normal subgroup $M_{j+1}$ not contained in $P_j$ and put $P_{j+1} = P_j M_{j+1}$.
3. $[\ \ ?\ \ ]$
4. So $P_1 < P_2 < \cdots$ is a strictly ascending sequence of normal subgroups of $G$. By Max-n it stops, say at $P_k$. Then every minimal normal subgroup lies in $P_k$, so $\operatorname{Soc}(G) \le P_k$; and $P_k \le \operatorname{Soc}(G)$ because $P_k$ is generated by minimal normal subgroups.

<details>
<summary>Solution</summary>

**Answer.** Step 3: *$P_{j+1}$ is the internal direct product of $M_1, \dots, M_{j+1}$, and $P_j < P_{j+1}$.*

The reason: $P_j$ is a normal subgroup of $G$ and $M_{j+1}$ is a minimal normal subgroup not contained in it, so $M_{j+1} \cap P_j = 1$ (part 1 of [[grp.series.minimal-normal-subgroups-commute]]). The subgroups $M_1, \dots, M_{j+1}$ are normal in $G$, the first $j$ form a direct product, and the last meets the product of the earlier ones only in the identity; by the one-sided criterion they form an internal direct product ([[grp.products.internal-product-of-many]]). And $P_j \ne P_{j+1}$ because $M_{j+1}$ is not contained in $P_j$.

Without this step, Step 2 could not be repeated (it assumes the product is direct) and Step 4 would have no strict inequality.

For a finite group this is part 2 of [[grp.series.socle]]. The conclusion also holds under Min-n in place of Max-n, with a different reason for stopping. If the process never stopped, let $Q_j$ be the subgroup generated by $M_j, M_{j+1}, M_{j+2}, \dots$. Each element of $Q_{j+1}$ lies in a product $M_{j+1} \cdots M_t$ for some $t$, and $M_1, \dots, M_t$ form a direct product, so $M_j \cap Q_{j+1} = 1$ and $Q_j \ne Q_{j+1}$. Then $Q_1 > Q_2 > \cdots$ would be a strictly descending sequence of normal subgroups.

**Techniques.** [[tech.take-a-minimal-normal-subgroup]].

**Where else.** [[grp.series.socle]]; Proof A of [[grp.series.completely-reducible-groups]] adds minimal normal subgroups in the same way; [[grp.series.direct-decomposition-exists]] uses a chain condition to stop a similar process.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.06 form=example-hunt marking=judged level=2 check=attacked,script -->
**Exercise 6.** Find each of the following, or show that none exists. All groups are finite.

(a) A group with $r(G) = 2$, $\operatorname{cl}(G) = 3$ and $l(G) = 4$, of the least possible order.
(b) A group with $\operatorname{cl}(G) = 1$ and $l(G) = 2$.
(c) A group with $\operatorname{ch}(G) = 1$ that is neither simple nor abelian.
(d) A group with exactly one chief series and more than one composition series.

<details>
<summary>Solution</summary>

(a) $C_2 \times A_4$, of order $24$. It has $l = 4$ (factors $C_2, C_2, C_2, C_3$), $\operatorname{cl} = 3$ (the pair), and $r = 2$: $C_2$ and $A_4$ are indecomposable. No smaller group will do. From $2^{l(G)} \le |G|$ we get $|G| \ge 16$. A group of order $16$ has $\operatorname{cl} = l = 4$ ([[x.grp.series.chief-series.07]]). For $17 \le n \le 23$ the number of prime factors of $n$, with multiplicity, is at most $3$ (it is $3$ for $18$ and $20$), and $l(G)$ is at most that number ([[x.grp.series.jordan-holder.10]]).

(b) None. $\operatorname{cl}(G) = 1$ says that $G > 1$ is a chief series, so $G$ is a minimal normal subgroup of itself, that is, $G$ is simple; then $l(G) = 1$.

(c) $A_5 \times A_5$. It is characteristically simple, as a product of two isomorphic simple groups ((ii) $\Rightarrow$ (i) of [[grp.series.characteristically-simple-group]]), so $G > 1$ is its characteristic series. It is not simple, and not abelian. (An abelian example would be $V_4$; a simple one $A_5$.)

(d) $A_4$: one chief series $A_4 > V_4 > 1$ and three composition series. $S_4$ and $SL_2(\mathbb{F}_3)$ also qualify.

**Techniques.** [[tech.search-the-small-groups-first]] in (a): the inequalities cut the search down to order $24$.

**Where else.** [[grp.series.eg-three-groups-of-order-24]]; [[grp.series.length-inequalities]]; for (d) see Exercise 9, which examines a false proof that no such group exists.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $G$ be a group with a normal subgroup $N$ of index $2$ that is isomorphic to $A_5$. Prove that $G$ is isomorphic to $S_5$ or to $A_5 \times C_2$, and that these two are not isomorphic. Is every group with composition factors $C_2$ and $A_5$ one of these two?

<details>
<summary>Solution</summary>

Let $C = C_G(N)$. It is a normal subgroup of $G$, as the centraliser of a normal subgroup. Since $Z(N) = 1$, $C \cap N = 1$. So $C \cong CN/N \le G/N$, and $|C|$ is $1$ or $2$.

*If $|C| = 2$.* Then $C$ and $N$ are normal, $C \cap N = 1$ and $|CN| = 120 = |G|$. So $G = N \times C \cong A_5 \times C_2$.

*If $C = 1$.* Conjugation gives a homomorphism $G \to \operatorname{Aut}(N)$ with kernel $C_G(N) = 1$ ([[grp.homs.n-over-c]]). So $G$ is isomorphic to a subgroup of order $120$ of $\operatorname{Aut}(A_5)$, which is isomorphic to $S_5$ and has order $120$ ([[grp.zoo.a5-automorphisms]]). Hence $G \cong S_5$.

*Not isomorphic.* $Z(S_5) = 1$, and $A_5 \times C_2$ has a centre of order $2$. In the terms of this cluster: $S_5$ is indecomposable with socle $A_5$, while $A_5 \times C_2$ is its own socle.

*The last question.* No. A group with composition factors $C_2, A_5$ has a composition series $G > M > 1$, and the hypothesis of the exercise is the case $M \cong A_5$. The other case is $M \cong C_2$ with $G/M \cong A_5$, and it contains a third group, $SL_2(\mathbb{F}_5)$ ([[grp.series.eg-three-groups-with-factors-c2-and-a5]]). That these three are all the groups with these factors is true, but the case $M \cong C_2$ needs more than this cluster has, and it is not proved here.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]: the group is compared with $\operatorname{Aut}(N)$ through its action on $N$, and the centraliser measures what the comparison loses.

**Where else.** [[x.grp.series.indecomposable-groups.08]] is the case in which every automorphism of $N$ is inner, where $G = N \times C$ always; [[x.grp.series.minimal-normal-subgroups.08]] embeds a group with one non-abelian minimal normal subgroup in its automorphism group; [[x.grp.series.composition-factors-in-practice.14]] treats the factors $A_5, A_5$.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** For a group $G$ and a set $W$ of endomorphisms of $G$, write $l_W(G)$ for the length of a $W$-composition series. For each of $G = D_4$, $Q_8$, $A_4$, $C_6 \times C_2$, $D_6$ find $l_W(G)$ for $W = \emptyset$, $W = \operatorname{Inn}(G)$, $W = \operatorname{Aut}(G)$ and $W = \operatorname{End}(G)$.

<details>
<summary>Solution</summary>

**Answer.**

| $G$ | $W = \emptyset$ | $\operatorname{Inn}(G)$ | $\operatorname{Aut}(G)$ | $\operatorname{End}(G)$ |
|---|---|---|---|---|
| $D_4$ | $3$ | $3$ | $3$ | $2$ |
| $Q_8$ | $3$ | $3$ | $2$ | $2$ |
| $A_4$ | $3$ | $2$ | $2$ | $2$ |
| $C_6 \times C_2$ | $3$ | $3$ | $2$ | $2$ |
| $D_6$ | $3$ | $3$ | $3$ | $2$ |

The four columns are $l(G)$, $\operatorname{cl}(G)$, $\operatorname{ch}(G)$ and the greatest length of a chain of fully invariant subgroups ([[grp.series.special-cases-of-operators]]). The first two columns are known: $l = 3$ for each group; $\operatorname{cl} = 3$ for the $2$-groups, for the abelian group and for $D_6$, and $\operatorname{cl}(A_4) = 2$. In each case the admissible subgroups turn out to form a chain, or to have all their longest chains visible, so the length is read off from the list.

*$D_4$.* Characteristic subgroups: $1$, $\langle r^2 \rangle$, $\langle r \rangle$, $D_4$ ([[grp.series.eg-characteristic-series-of-small-groups]]; the other two subgroups of order $4$ are exchanged by the automorphism $r \mapsto r$, $s \mapsto rs$, and no other subgroup of order $2$ is normal). So $\operatorname{ch} = 3$. Fully invariant: $\langle r^2 \rangle$ is, because every square in $D_4$ is $e$ or $r^2$, so an endomorphism sends $r^2 = r \cdot r$ to a square. $\langle r \rangle$ is not: the endomorphism with kernel $\langle r^2, s \rangle$ and image $\langle s \rangle$ sends $r$ to $s$. So the fully invariant subgroups are $1$, $\langle r^2 \rangle$, $D_4$.

*$Q_8$.* Characteristic: $1$, $Z$, $Q_8$. $Z = \lbrace \pm 1 \rbrace$ is the set of squares, so it is fully invariant.

*$A_4$.* The normal subgroups are $1$, $V_4$, $A_4$. $V_4$ consists of the elements with $x^2 = e$, and an endomorphism maps such an element to such an element; so $V_4$ is fully invariant, and all three columns after the first are $2$.

*$C_6 \times C_2$.* Let $V$ be the set of elements with $x^2 = e$ and $T$ the set with $x^3 = e$; $V \cong V_4$, $T \cong C_3$ and $G = V \times T$. Both are fully invariant. A characteristic subgroup $X$ is $(X \cap V) \times (X \cap T)$, as the orders of $V$ and $T$ are coprime ([[x.grp.series.composition-factors-in-practice.10]]); every automorphism of $V$ extends to $G$ by the identity on $T$, so $X \cap V$ is $1$ or $V$. So the characteristic subgroups are $1$, $V$, $T$, $G$, all fully invariant, and the longest chains have length $2$.

*$D_6$.* Characteristic: $1$, $\langle r^3 \rangle$ (the centre), $\langle r^2 \rangle$ (the only subgroup of order $3$), $\langle r \rangle$ (the only cyclic subgroup of order $6$), $D_6$; the other two normal subgroups are exchanged by $r \mapsto r$, $s \mapsto rs$. So $\operatorname{ch} = 3$. Fully invariant: $\langle r^2 \rangle$ is the set of elements with $x^3 = e$. Let $f$ be the projection of $D_6 = \langle r^2, s \rangle \times \langle r^3 \rangle$ onto $\langle r^3 \rangle$ followed by $r^3 \mapsto s$; then $f(r^3) = s$ and $f(r) = f(r^3 \cdot r^{-2}) = s$, so neither $\langle r^3 \rangle$ nor $\langle r \rangle$ is fully invariant. The fully invariant subgroups are $1$, $\langle r^2 \rangle$, $D_6$.

The rows never increase from left to right: more operators leave fewer admissible subgroups.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]: subgroups defined by a property of their elements (squares, elements of a given order) are characteristic or fully invariant without further checking.

**Where else.** [[x.grp.series.groups-with-operators.09]] sorts the subgroups of $D_4$ in this way; [[grp.series.characteristic-series]] is the third column; Exercise 22 computes the third column for abelian groups of prime power order.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims that a non-trivial finite group with exactly one chief series has exactly one composition series. Exactly one step is wrong. Which, and why? Give a witness that the claim is false.

1. Let $G = G_0 > G_1 > \cdots > G_n = 1$ be the only chief series of $G$. Every normal subgroup of $G$ is a term of some chief series, so the normal subgroups of $G$ are exactly $G_0, \dots, G_n$.
2. Hence $G$ has exactly one maximal normal subgroup, $G_1$.
3. For each non-trivial $G_i$, the normal subgroups of $G_i$ are $G_i, \dots, G_n$, so $G_i$ has exactly one maximal normal subgroup, $G_{i+1}$.
4. A finite group in which each term of the descent through maximal normal subgroups has only one maximal normal subgroup has exactly one composition series.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong. The witness is $A_4$.

Step 1 is right (part 2 of [[grp.series.chief-jordan-holder]]), Step 2 follows, and Step 4 is the criterion of [[grp.series.unique-composition-series]]. Step 3 lists the normal subgroups of $G$ that lie in $G_1$, but a normal subgroup of $G_1$ need not be normal in $G$. In $A_4$ the only chief series is $A_4 > V_4 > 1$, and $G_1 = V_4$ has five normal subgroups, three of them maximal; so $A_4$ has three composition series.

What is true: a finite group has exactly one chief series if and only if its normal subgroups form a chain (Steps 1 and 2 and their converse). And the converse of the claim holds: if $G$ has one composition series, its subnormal subgroups form a chain ([[grp.series.unique-composition-series]]), so its normal subgroups do, and it has one chief series.

**Techniques.** None from the registry. The check is to ask of each subgroup in which group it is normal.

**Where else.** [[grp.zoo.false-normal-in-normal-is-normal]]; [[grp.series.false-normal-series-with-simple-factors-exists]]; Exercise 6(d).

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** For a finite group $G$ let $R(G)$ be the intersection of all maximal normal subgroups of $G$, with $R(1) = 1$.

(a) Show that $G/R(G)$ is a direct product of simple groups.
(b) Show that if $N \trianglelefteq G$ and $G/N$ is a direct product of simple groups, then $R(G) \le N$.
(c) Deduce that $G$ is completely reducible if and only if $R(G) = 1$.
(d) Find the orders of $R(G)$ and of $\operatorname{Soc}(G)$ for $G = S_4$, $D_4$, $C_{12}$ and $SL_2(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

(a) Let $M_1, \dots, M_k$ be all the maximal normal subgroups of $G$. Then $G/R(G)$ is isomorphic to the direct product of some of the groups $G/M_j$ ([[x.grp.series.jordan-holder.16]]), and each $G/M_j$ is simple. (For $G = 1$ there are none and the product is empty.)

(b) Let $G/N$ be the internal direct product of simple subgroups $T_1/N, \dots, T_k/N$. If $k = 0$ then $N = G$. Otherwise, for each $i$ let $P_i/N$ be the product of the $T_j/N$ with $j \ne i$. Then $P_i \trianglelefteq G$ and $G/P_i \cong T_i/N$ is simple, so $P_i$ is a maximal normal subgroup of $G$. An element of $G/N$ lying in every $P_i/N$ has trivial component in every $T_i/N$, so it is trivial: $P_1 \cap \cdots \cap P_k = N$. Hence $R(G) \le N$.

(c) If $R(G) = 1$, then $G \cong G/R(G)$ is a product of simple groups by (a). If $G$ is a product of simple groups, (b) with $N = 1$ gives $R(G) = 1$.

(d)

| $G$ | order of $R(G)$ | order of $\operatorname{Soc}(G)$ |
|---|---|---|
| $S_4$ | $12$ | $4$ |
| $D_4$ | $2$ | $2$ |
| $C_{12}$ | $2$ | $6$ |
| $SL_2(\mathbb{F}_3)$ | $8$ | $2$ |

$S_4$ has one maximal normal subgroup, $A_4$, and one minimal normal subgroup, $V_4$. $D_4$ has three maximal normal subgroups, of order $4$, meeting in $\langle r^2 \rangle$, which is also its only minimal normal subgroup. $C_{12} = \langle g \rangle$ has the maximal subgroups $\langle g^2 \rangle$ and $\langle g^3 \rangle$, meeting in $\langle g^6 \rangle$; its socle is $\langle g^2 \rangle$, of order $6$. The normal subgroups of $SL_2(\mathbb{F}_3)$ form the chain $1 < Z < Q < SL_2(\mathbb{F}_3)$, so $R = Q$ and the socle is $Z$.

By (a) and (b), $R(G)$ is the smallest normal subgroup with a completely reducible quotient. The socle looks at the bottom of the group and $R(G)$ at the top; $G$ is completely reducible exactly when the socle is everything, and exactly when $R(G)$ is nothing.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]]: the quotient by one is simple, and the quotient by an intersection of several is a product of simple groups.

**Where else.** [[x.grp.series.jordan-holder.16]]; [[grp.series.completely-reducible-groups]]; for a $p$-group, $R(G)$ is the Frattini subgroup ([[grp.pgroups.maximal-subgroups]]), and $G/R(G)$ is elementary abelian.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.11 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 11.** Let $G$ be a finite group and $\mathcal{C}$ the set of its composition series. For $g \in G$ and a series $\sigma = (G_0 > G_1 > \cdots > G_n)$ in $\mathcal{C}$ put $g \cdot \sigma = (g G_0 g^{-1} > g G_1 g^{-1} > \cdots > g G_n g^{-1})$.

(a) Show that this is an action of $G$ on $\mathcal{C}$, that the stabiliser of $\sigma$ is the intersection of the normalisers $N_G(G_i)$, and that the fixed points are the composition series that are chief series.
(b) Let $|G| = p^n$ for a prime $p$. Show that $c(G)$, the number of chief series of $G$, and $1$ are all congruent modulo $p$.
(c) Describe the orbits for $G = S_4$ and for $G = D_4$.

<details>
<summary>Solution</summary>

(a) Conjugation by $g$ is an automorphism $\gamma$ of $G$. It maps $G$ to $G$, $1$ to $1$, and if $G_{i+1} \trianglelefteq G_i$ with simple quotient then $\gamma(G_{i+1}) \trianglelefteq \gamma(G_i)$ with quotient isomorphic to $G_i/G_{i+1}$. So $g \cdot \sigma \in \mathcal{C}$; and $e \cdot \sigma = \sigma$, $g \cdot (h \cdot \sigma) = (gh) \cdot \sigma$ because conjugation by $gh$ is conjugation by $h$ followed by conjugation by $g$. An element $g$ fixes $\sigma$ exactly when $g G_i g^{-1} = G_i$ for every $i$, that is, $g \in N_G(G_i)$ for every $i$. So $\sigma$ is a fixed point exactly when every $G_i$ is normal in $G$. A composition series with all terms normal is a chief series (nothing can be inserted, as its factors are simple), and a composition series that is a chief series has all terms normal.

(b) A group of order $p^n$ acting on a finite set $X$ has $|X|$ congruent modulo $p$ to the number of fixed points ([[grp.actions.fixed-point-congruence]]). By (a) the fixed points on $\mathcal{C}$ are the chief series that are composition series; in a $p$-group every chief series is a composition series ([[x.grp.series.chief-series.07]]). So $c(G)$ is congruent to the number of chief series.

For $c(G) \equiv 1$ use induction on $n$; $c(1) = 1$. Let $n \ge 1$. By the recursion, $c(G)$ is the sum of $c(M)$ over the maximal normal subgroups $M$ of $G$ ([[grp.series.counting-composition-series]]). A maximal normal subgroup $M$ has a simple quotient of $p$-power order, so of order $p$, and is therefore a maximal subgroup; conversely every maximal subgroup of $G$ is normal ([[grp.pgroups.maximal-subgroups]]). So the sum runs over the maximal subgroups, whose number is congruent to $1$ modulo $p$ ([[grp.pgroups.maximal-subgroup-count]]), and each term is congruent to $1$ by the induction hypothesis. Hence $c(G) \equiv 1$.

(c) *$S_4$.* The composition series are $S_4 > A_4 > V_4 > \langle v \rangle > 1$ for the three elements $v \ne e$ of $V_4$. These are conjugate in $S_4$, so there is one orbit of size $3$; the stabiliser of a series is the centraliser of $v$, of order $8$. There is no fixed point, in agreement with (a): the chief series of $S_4$ is not a composition series.

*$D_4$.* The seven composition series pass through one of the three subgroups of order $4$. Through $\langle r \rangle$: one series, fixed. Through $\langle r^2, s \rangle$: three, ending in $\langle r^2 \rangle$, $\langle s \rangle$ or $\langle r^2 s \rangle$; the first is fixed and the other two are exchanged by $r$, since $r s r^{-1} = r^2 s$. Through $\langle r^2, rs \rangle$: likewise. So the orbits have sizes $1, 1, 1, 2, 2$, and the three fixed points are the three chief series of $D_4$; $7 \equiv 3 \equiv 1$ modulo $2$.

For $D_4 \times C_2$ the two numbers are $75$ and $27$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], here on chains of subgroups; [[tech.interpret-the-fixed-points]]: they are the chief series; [[tech.count-fixed-points-mod-p]]; [[tech.induct-on-the-order]] for the second congruence.

**Where else.** [[grp.pgroups.maximal-subgroup-count]] is the same congruence for one step; [[x.grp.series.composition-series.11]] and [[x.grp.series.chief-series.10]] count the series of $C_p \times C_p$ and of $D_4 \times C_2$ directly; [[grp.series.counting-composition-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.12 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 12.** Let $G$ be a finite group, $H$ a subgroup and $N$ a normal subgroup with $G = HN$. The lines below, put in the right order, prove that $m_S(G) \le m_S(H) + m_S(N)$ for every simple group $S$; in particular every composition factor of $G$ is a composition factor of $H$ or of $N$. Two lines do not belong to the proof. Give an order for the others.

- (P) Hence $m_S(G/N) = m_S(H) - m_S(H \cap N) \le m_S(H)$.
- (Q) Since $H$ is a subgroup of $G$, $m_S(H) \le m_S(G)$.
- (R) Since $N$ is normal in $G$, $m_S(G) = m_S(N) + m_S(G/N)$.
- (S) Since $H \cap N = 1$, $G/N \cong H$.
- (T) Since $G = HN$, $G/N = HN/N \cong H/(H \cap N)$.
- (U) Therefore $m_S(G) \le m_S(N) + m_S(H)$.
- (V) Since $H \cap N$ is normal in $H$, $m_S(H) = m_S(H \cap N) + m_S(H/(H \cap N))$.

<details>
<summary>Solution</summary>

**Answer.** T, V, P, R, U. Any order is accepted in which T and V come before P, and P and R come before U. The lines Q and S do not belong.

(T) is the second isomorphism theorem ([[grp.homs.second-isomorphism]]); (V) and (R) are [[grp.series.length-additive]] for $H \cap N \trianglelefteq H$ and $N \trianglelefteq G$; (P) combines (T) and (V); (U) puts (P) into (R).

(Q) is false in general: $A_4 \le A_5$ and $m_{C_2}(A_4) = 2 > 0 = m_{C_2}(A_5)$. It holds for subnormal $H$, and $H$ is not assumed subnormal. (S) assumes $H \cap N = 1$, which is not given.

Two instances. $S_4 = S_3 V_4$ with $S_3 \cap V_4 = 1$: the factors $C_2, C_3$ of $S_3$ and $C_2, C_2$ of $V_4$ together are those of $S_4$. $S_4 = D A_4$ with $D$ a subgroup of order $8$: $m_{C_2}(S_4) = 3 \le 3 + 2$, with strict inequality because $D \cap A_4 = V_4 \ne 1$.

**Techniques.** [[tech.slide-across-the-diamond]]: the quotient $G/N$ at the top of the diamond is replaced by $H/(H \cap N)$ at the side.

**Where else.** [[grp.series.length-additive]]; [[grp.series.false-subgroup-factors-among-group-factors]] is line (Q); Exercise 1(e) is the case in which $H$ is normal too.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** Let $G = V_4 \times C_3 \times A_5$, of order $720$. Find the number of normal subgroups, of subnormal subgroups, of chief series, of composition series and of Remak decompositions of $G$, and find $\operatorname{cl}(G)$, $l(G)$ and $\operatorname{ch}(G)$.

<details>
<summary>Solution</summary>

**Answer.** $20$ normal subgroups; $20$ subnormal subgroups; $36$ chief series; $36$ composition series; $3$ Remak decompositions; $\operatorname{cl}(G) = l(G) = 4$ and $\operatorname{ch}(G) = 3$.

Write $V$, $T$, $A$ for the three coordinate subgroups and $B = VT$, an abelian group of order $12$; $G = B \times A$.

*Normal subgroups.* Let $N \trianglelefteq G$. Then $N \cap A$ is normal in the simple group $A$. If $N \cap A = A$, then $N = N \cap BA = (N \cap B) A$ by Dedekind's law ([[grp.cosets.dedekind-law]]). If $N \cap A = 1$, then for $n \in N$ and $x \in A$ the commutator $n x n^{-1} x^{-1}$ lies in $N \cap A = 1$, so $N \le C_G(A) = B \times Z(A) = B$ (part 4 of [[grp.series.direct-factors-and-normality]]). So the normal subgroups are $U$ and $U \times A$ for the subgroups $U$ of $B$. As $|V|$ and $|T|$ are coprime, a subgroup of $B$ is a subgroup of $V$ times a subgroup of $T$: $5 \cdot 2 = 10$ of them. Total $20$.

*Subnormal subgroups, lengths.* $G$ is a direct product of four simple groups, $C_2, C_2, C_3, A_5$. So $r = \operatorname{cl} = l = 4$ ([[grp.series.length-inequalities]]), every subnormal subgroup is normal (Exercise 20(c)), and every composition series is a chief series and conversely (Exercise 3). So there are $20$ subnormal subgroups, and the two counts of series agree.

*Composition series.* By the recursion ([[grp.series.counting-composition-series]]). The maximal normal subgroups of $G$ are $X \times T \times A$ for the three subgroups $X$ of order $2$ of $V$; $V \times A$; and $V \times T = B$.

- $c(C_p \times A_5) = 2$ for $p = 2, 3$: the maximal normal subgroups are $A_5$ and $C_p$.
- $c(C_2 \times C_3 \times A_5) = c(C_3 \times A_5) + c(C_2 \times A_5) + c(C_6) = 2 + 2 + 2 = 6$.
- $c(V \times A_5) = 3 \cdot c(C_2 \times A_5) + c(V_4) = 6 + 3 = 9$.
- $c(B) = c(V_4 \times C_3) = 9$ (Exercise 2).

So $c(G) = 3 \cdot 6 + 9 + 9 = 36$. As a check, Exercise 16 gives $c(B \times A_5) = \binom{4}{1} \cdot 9 \cdot 1 = 36$.

*Remak decompositions.* The members are indecomposable normal subgroups of orders $2, 2, 3, 60$, by the Krull–Remak–Schmidt theorem applied to the decomposition into four simple groups. From the list of normal subgroups: the only one of order $60$ is $A$, the only one of order $3$ is $T$, and those of order $2$ are the three subgroups of $V$. Two different subgroups of order $2$ of $V$ can be chosen in $3$ ways, and each choice gives a decomposition.

*Characteristic series.* $V$ is the set of elements of $Z(G) = B$ with $x^2 = e$, $T$ the set of those with $x^3 = e$, and $A$ is the derived subgroup of $G$. So $V$, $T$, $A$ and the products of some of them are characteristic: eight subgroups. A normal subgroup that meets $V$ in a subgroup $X$ of order $2$ is not characteristic, because an automorphism of $V$ moving $X$ extends to $G$ by the identity on $T \times A$. So the characteristic subgroups are those eight. A longest chain among them adds one of $V$, $T$, $A$ at a time: $\operatorname{ch}(G) = 3$, and there are $3! = 6$ characteristic series.

**Techniques.** [[tech.read-invariants-of-a-product-factorwise]]; [[tech.count-by-successive-choices]]; [[tech.apply-dedekind-modular-law]] for the normal subgroups containing $A$.

**Where else.** [[grp.series.eg-three-groups-with-factors-c2-and-a5]] has the normal subgroups of $A_5 \times C_2$; [[grp.series.normal-subgroups-of-products-of-simple-groups]] is the case with no abelian factor; [[grp.series.eg-decomposable-in-more-than-one-way]] has the three decompositions of $V_4$ that reappear here.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a group, finite or not, that satisfies Max-n or Min-n and in which every normal subgroup is a direct factor. Prove that $G$ is a direct product of finitely many simple groups. Show by an example that the chain condition cannot be dropped.

<details>
<summary>Solution</summary>

If $G = 1$ there is nothing to prove. Otherwise $G$ has a Remak decomposition $G = G_1 \times \cdots \times G_r$ ([[grp.series.direct-decomposition-exists]]). We show that each $G_i$ is simple.

Let $L \trianglelefteq G_i$. Then $L \trianglelefteq G$ (part 3 of [[grp.series.direct-factors-and-normality]]), so by hypothesis $G = L \times L'$ for some $L' \trianglelefteq G$. Since $L \le G_i$, Dedekind's law gives $G_i = G_i \cap L L' = L\,(G_i \cap L')$ ([[grp.cosets.dedekind-law]]), and $G_i \cap L'$ is normal in $G_i$ and meets $L$ only in the identity. So $G_i = L \times (G_i \cap L')$. As $G_i$ is indecomposable, $L = 1$ or $G_i \cap L' = 1$, and in the second case $L = G_i$. Since $G_i \ne 1$, it is simple.

*The chain condition is needed.* Let $E$ be the group of all sequences $(x_1, x_2, \dots)$ of elements of $C_2$ with only finitely many $x_i \ne e$. It is an abelian group in which every element has square $e$, so a vector space over $\mathbb{F}_2$, and its subgroups are its subspaces. It is countable; list its elements as $v_1, v_2, \dots$. Given a subgroup $U$, put $W_0 = 0$ and let $W_n = W_{n-1} + \langle v_n \rangle$ if $v_n \notin U + W_{n-1}$, and $W_n = W_{n-1}$ otherwise; let $W$ be the union of the $W_n$. Then $U \cap W_n = 0$ for all $n$ by induction: if $u = w + v_n$ with $u \in U$, $w \in W_{n-1}$, then $v_n \in U + W_{n-1}$. And $v_n \in U + W_n$ for every $n$. So $E = U \times W$: every subgroup of $E$ is a direct factor. But $E$ is infinite and abelian, and a direct product of finitely many simple abelian groups is finite. ($E$ satisfies neither Max-n nor Min-n.)

**Techniques.** [[tech.apply-dedekind-modular-law]]; [[tech.test-against-infinite-groups]].

**Where else.** (ii) $\Rightarrow$ (i) of [[grp.series.completely-reducible-groups]] is the finite case, proved there in two other ways; [[grp.series.eg-infinite-direct-sum-has-no-remak-decomposition]] is a relative of $E$; Exercise 17(f) asks whether "finitely many simple groups" can be improved to "finite".

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.15 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 15.** The following argument claims that if $N$ is a normal subgroup of a finite group $G$ and $N$ is a direct product of simple groups, then $N \le \operatorname{Soc}(G)$. Exactly one step is wrong. Which, and why? Give a witness that the claim is false.

1. Write $N = S_1 \times \cdots \times S_k$ with each $S_i$ simple.
2. Each $S_i$ is a normal subgroup of $N$.
3. Each $S_i$ is a minimal normal subgroup of $G$, since $S_i$ is simple and so has no normal subgroups other than $1$ and $S_i$.
4. So each $S_i$ lies in $\operatorname{Soc}(G)$, and therefore so does $N$.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong. A witness: $G = D_4$ and $N = \langle r^2, s \rangle$.

A minimal normal subgroup of $G$ must first be normal in $G$, and Step 2 gives only normality in $N$. Being simple is about the normal subgroups of $S_i$ itself and says nothing about how $G$ conjugates $S_i$. In $D_4$, $N = \langle r^2 \rangle \times \langle s \rangle$ is a normal Klein four-group, a product of two simple groups, but $\langle s \rangle$ is not normal in $D_4$, and $\operatorname{Soc}(D_4) = \langle r^2 \rangle$ does not contain $N$.

What is true:

- $N \cap \operatorname{Soc}(G) \ne 1$ when $N \ne 1$ (part 3 of [[grp.series.socle]]).
- If the $S_i$ are not abelian, the claim holds. Conjugation by $g \in G$ is an automorphism of $N$, so it permutes $S_1, \dots, S_k$ (part 4 of [[grp.series.normal-subgroups-of-products-of-simple-groups]]). Let $M$ be the product of the $S_i$ in one orbit. It is normal in $G$. A normal subgroup of $G$ inside $M$ is normal in $N$, so it is a product of some of the $S_i$ (part 1 of the same theorem), and the set of those is closed under the permutations; so it is $1$ or $M$. Thus $M$ is a minimal normal subgroup of $G$, and $N$ is the product of such subgroups.

**Techniques.** None from the registry. The check is the same as in Exercise 9: in which group is the subgroup normal?

**Where else.** [[grp.series.false-direct-factor-of-a-normal-subgroup-is-a-direct-factor]] has the same witness; [[x.grp.series.minimal-normal-subgroups.11]] is a flawed proof in the opposite direction, that a minimal normal subgroup is simple; [[grp.series.chief-factor-structure]] uses the orbit argument.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $H$ and $K$ be finite groups with no composition factor in common, and $G = H \times K$. Identify $H$ and $K$ with the coordinate subgroups.

(a) Prove that every subnormal subgroup $U$ of $G$ satisfies $U = (U \cap H) \times (U \cap K)$.
(b) Deduce that $c(G) = \binom{l(H) + l(K)}{l(H)}\, c(H)\, c(K)$.
(c) Find $c(A_5 \times C_2)$ and $c(A_5 \times S_3)$.
(d) Show that (a) and (b) both fail for $S_3 \times C_2$.

<details>
<summary>Solution</summary>

(a) Let $p : G \to H$ and $q : G \to K$ be the projections, and put $A = U \cap H$, $B = U \cap K$. Both are normal in $U$, since $H$ and $K$ are normal in $G$. The image $p(U)$ is subnormal in $H$ (part 4 of [[grp.series.subnormal-closure-properties]]), and $A = p(A)$ is normal in $p(U)$.

Consider the homomorphism $U \to p(U)/A$, $u \mapsto p(u)A$. It is surjective. Its kernel consists of the $u = hk$ ($h \in H$, $k \in K$) with $h \in A$; then $h \in U$, so $k = h^{-1}u \in U \cap K = B$. So the kernel is $AB = A \times B$, and

$$U/(A \times B) \cong p(U)/A, \qquad \text{and in the same way} \qquad U/(A \times B) \cong q(U)/B .$$

Now $p(U)$ is subnormal in $H$, so the composition factors of $p(U)$, and hence those of its quotient $p(U)/A$, are among those of $H$ ([[grp.series.length-additive]]). Likewise those of $q(U)/B$ are among those of $K$. If $U/(A \times B)$ were not trivial it would have a composition factor, and that would be a composition factor of both $H$ and $K$. So $U = A \times B$.

(b) Let $a = l(H)$, $b = l(K)$; then $l(G) = a + b$. Let $G = U_0 > U_1 > \cdots > U_{a+b} = 1$ be a composition series, and write $U_i = A_i \times B_i$ by (a), with $A_i = U_i \cap H$ and $B_i = U_i \cap K$. Then $A_{i+1} = U_{i+1} \cap A_i$ is normal in $A_i$, likewise $B_{i+1}$ in $B_i$, and

$$U_i/U_{i+1} \cong A_i/A_{i+1} \times B_i/B_{i+1}$$

is simple. So at each step exactly one of $A_i > A_{i+1}$, $B_i > B_{i+1}$ is a proper inclusion, with simple quotient, and the other is an equality. Deleting repetitions, the $A_i$ form a composition series of $H$ and the $B_i$ one of $K$; the first moves at $a$ of the $a + b$ steps. Conversely, a composition series of $H$, one of $K$, and a choice of the $a$ steps at which the first one moves define a composition series of $G$, and different data give different series. Hence the formula.

(c) $c(A_5 \times C_2) = \binom{2}{1} \cdot 1 \cdot 1 = 2$ and $c(A_5 \times S_3) = \binom{3}{1} \cdot 1 \cdot 1 = 3$, as $A_5$, $C_2$ and $S_3$ each have one composition series.

(d) $S_3$ and $C_2 = \langle z \rangle$ share the factor $C_2$. Let $D$ be the set of pairs $(\sigma, z^{\varepsilon})$ where $\varepsilon = 0$ for even $\sigma$ and $1$ for odd $\sigma$. It is a subgroup of index $2$, so normal, and $D \cap H = A_3 \times 1$, $D \cap K = 1$: the product has order $3$, not $6$. For the count: a maximal normal subgroup of $S_3 \times C_2$ has index $2$ (a quotient of order $3$ would be abelian, and the largest abelian quotient has order $4$), and there are three: $S_3 \times 1$, $A_3 \times C_2$ and $D \cong S_3$. So $c = 1 + 2 + 1 = 4$, while the formula would give $\binom{3}{1} = 3$.

**Techniques.** [[tech.project-onto-a-factor]] and [[tech.intersection-and-image-determine-the-subgroup]]: a subgroup of a product is compared with the product of its intersections through its projections. [[tech.count-by-successive-choices]] in (b).

**Where else.** Part 3 of [[grp.series.counting-composition-series]] is the case of coprime orders, where (a) holds for all subgroups ([[x.grp.series.composition-factors-in-practice.10]], [[x.grp.series.indecomposable-groups.16]]); here the orders $60$ and $2$ are not coprime, and (a) holds only for subnormal subgroups. [[grp.series.false-count-multiplies-over-direct-products]]; [[grp.products.goursat]] describes all subgroups of a product; [[x.grp.series.composition-factors-in-practice.13]] finds four series for $S_n \times C_2$.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.17 form=true-false marking=rule level=2 check=attacked -->
**Exercise 17.** True or false? The groups may be infinite. A characteristic series of an infinite group is defined as for a finite one: a series $G = G_0 > \cdots > G_n = 1$ of characteristic subgroups with no characteristic subgroup strictly between two neighbours.

(a) Every non-trivial group that satisfies Min-n has a minimal normal subgroup.
(b) Every non-trivial group that satisfies Max-n has a minimal normal subgroup.
(c) A group with a chief series all of whose factors are finite is finite.
(d) $\mathbb{Q}$ has a characteristic series.
(e) $\mathbb{Z}$ has a characteristic series.
(f) A group that satisfies Max-n and Min-n and in which every normal subgroup is a direct factor is finite.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True. (e) False. (f) False.

(a) If there were none, every normal subgroup other than $1$ would properly contain another one, and starting from $G$ one would get a strictly descending sequence of normal subgroups.

(b) $\mathbb{Z}$ satisfies Max-n (every subgroup is $n\mathbb{Z}$, and $n\mathbb{Z} \le m\mathbb{Z}$ means $m$ divides $n$), and every subgroup $n\mathbb{Z} \ne 0$ properly contains $2n\mathbb{Z} \ne 0$.

(c) The order of a group with a subnormal series is the product of the orders of the factors (part 2 of [[grp.series.order-from-factors]]).

(d) Multiplication by a rational number $q \ne 0$ is an automorphism of $\mathbb{Q}$. A characteristic subgroup $X \ne 0$ contains some $x \ne 0$, hence $(y/x) \cdot x = y$ lies in $X$ for every non-zero $y \in \mathbb{Q}$. The subgroup also contains $0$. So the characteristic subgroups are $0$ and $\mathbb{Q}$, and $\mathbb{Q} > 0$ is a characteristic series. But $\mathbb{Q}$ has no chief series and no composition series: the last non-trivial term would be a subgroup $M \ne 0$ with no subgroup strictly between $0$ and $M$, and for $x \ne 0$ in $M$ the subgroup $\langle 2x \rangle$ is one.

(e) Every subgroup $n\mathbb{Z}$ of $\mathbb{Z}$ is characteristic (an automorphism is $x \mapsto \pm x$). A series ends with $n\mathbb{Z} > 0$ for some $n \ge 1$, and $2n\mathbb{Z}$ lies strictly between.

(f) An infinite simple group, such as the group of even permutations of $\mathbb{N}$ that move only finitely many points ([[grp.series.eg-chain-conditions-in-the-finitary-alternating-group]]). Its normal subgroups are $1$ and itself; both are direct factors and both chain conditions hold. Exercise 14 gives what is true: such a group is a direct product of finitely many simple groups.

**Techniques.** [[tech.test-against-infinite-groups]]: $\mathbb{Z}$, $\mathbb{Q}$ and an infinite simple group are the three standard tests for statements about series.

**Where else.** [[grp.series.false-every-group-has-a-minimal-normal-subgroup]]; [[grp.series.eg-integers-have-no-chief-series]]; [[grp.series.composition-series-iff-chain-conditions]]; part (d) shows that part 4 of [[grp.series.characteristic-series]] has no meaning for a group without a chief series.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.18 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 18.** The group $G = GL_2(\mathbb{F}_3)$ has order $48$ and conjugacy classes of sizes $1, 1, 12, 8, 8, 6, 6, 6$: the classes of $I$ and $-I$; a class of $12$ elements of determinant $-1$; two classes of $8$ elements of determinant $1$, of orders $3$ and $6$; a class of $6$ elements of order $4$ and determinant $1$; and two classes of $6$ elements of order $8$ and determinant $-1$. Find all normal subgroups of $G$, all chief series with their factors, which chief factors are central, the socle, $r(G)$, $c(G)$, $l(G)$ and $\operatorname{ch}(G)$.

<details>
<summary>Solution</summary>

**Answer.** The normal subgroups are $1 < Z < Q < SL_2(\mathbb{F}_3) < G$, of orders $1, 2, 8, 24, 48$. There is one chief series, with factors $C_2, C_3, V_4, C_2$ from the top, of which the first and the last are central. The socle is $Z = \lbrace \pm I \rbrace$; $r(G) = 1$; $c(G) = 3$; $l(G) = 5$; $\operatorname{cl}(G) = \operatorname{ch}(G) = 4$.

*Normal subgroups.* A normal subgroup $N$ is a union of classes, contains $I$, and has order dividing $48$. Let $S = SL_2(\mathbb{F}_3)$, the union of the classes of determinant $1$, of sizes $1, 1, 8, 8, 6$.

- $N \le S$. The possible orders are sums of $1$ and some of $1, 8, 8, 6$ that divide $48$: $1$, $2 = 1 + 1$, $8 = 1 + 1 + 6$, $16 = 1 + 1 + 6 + 8$ and $24$. Order $16$ does not occur: such an $N$ would contain $-I$ and one class of size $8$; if it contains an element $u$ of order $3$ it contains $-u$, of order $6$, which lies in the other class of size $8$; and if it contains an element of order $6$ it contains its square, of order $3$. So $N$ is $1$, $Z = \lbrace \pm I \rbrace$, $Q$ (the union of $\pm I$ and the class of elements of order $4$) or $S$. Each of these is a subgroup: $Z$ is the centre, $S$ the kernel of the determinant, and $Q$ is the quaternion subgroup of $S$ ([[grp.zoo.sl2-f3-data-sheet]]).
- $N \not\le S$. Then the determinant maps $N$ onto $\lbrace \pm 1 \rbrace$, so $|N| = 2\,|N \cap S|$, and $N \cap S$ is a normal subgroup of $G$ inside $S$, of order $1, 2, 8$ or $24$. So $N$ contains $1$, $2$, $8$ or $24$ elements of determinant $-1$, forming a union of classes of sizes $12, 6, 6$. Only $24 = 12 + 6 + 6$ is possible, and $N = G$.

*Chief series.* The normal subgroups form a chain, so $G > S > Q > Z > 1$ is the only chief series, with factors of orders $2, 3, 4, 2$. The factor $Q/Z$ is $V_4$ ([[grp.series.eg-three-groups-of-order-24]]). So $l(G) = 1 + 1 + 2 + 1 = 5$, the composition factors being $C_2$ four times and $C_3$.

*Central factors.* $G/S$ is central, as the quotient has order $2$; $Z$ is the centre. For the other two, use the homomorphism $\pi$ from $G$ onto $S_4$ with kernel $Z$, which maps $S$ onto $A_4$ and $Q$ onto $V_4$ ([[grp.zoo.gl2-f3-acts-on-four-lines]]). It identifies $S/Q$ and $Q/Z$, with the action of $G$, with the chief factors $A_4/V_4$ and $V_4$ of $S_4$, and these are not central (the pair).

*Socle and decompositions.* Every normal subgroup other than $1$ contains $Z$. So $Z$ is the only minimal normal subgroup, the socle is $Z$, and $G$ is indecomposable (part 2 of [[grp.series.indecomposability-criteria]]): $r(G) = 1$.

*Composition series.* Each of $G$ and $S$ has one maximal normal subgroup, so $c(G) = c(S) = c(Q) = c(Q_8) = 3$.

*Characteristic series.* Each normal subgroup is the only normal subgroup of its order, so it is characteristic. The chief series consists of characteristic subgroups, and $\operatorname{ch}(G) = \operatorname{cl}(G) = 4$ (part 4 of [[grp.series.characteristic-series]]).

So $r = 1 < \operatorname{ch} = \operatorname{cl} = 4 < l = 5 < \log_2 48$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]]. [[tech.distinguish-by-an-invariant]] is used in reverse: the invariants of $S_4$ are carried over through $\pi$.

**Where else.** [[grp.zoo.gl2-f3-data-sheet]] has the classes; [[x.grp.series.jordan-holder.04]] finds the composition factors of this group; [[grp.zoo.gl2-f3-not-a-direct-product]] proves the indecomposability in another way; [[grp.solvable.eg-solvable-not-supersolvable-of-order-24]] uses the subgroup $S$.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.19 form=prove marking=judged level=3 check=attacked -->
**Exercise 19.** Let $G$ be the internal direct product of non-abelian simple subgroups $S_1, \dots, S_k$. For a set $I \subseteq \lbrace 1, \dots, k \rbrace$ let $\pi_I$ be the projection of $G$ onto the product $S_I$ of the $S_i$ with $i \in I$, whose kernel is the product of the others. Prove that the normal endomorphisms of $G$ are exactly the $2^k$ maps $\pi_I$. How many normal endomorphisms has $C_p \times \cdots \times C_p$ ($k$ factors)?

<details>
<summary>Solution</summary>

Each $\pi_I$ is a normal endomorphism, as the projection of the decomposition $G = S_I \times S_J$, where $J$ is the complement of $I$ ([[grp.series.direct-factors-and-idempotents]]); and different sets $I$ give different images.

Let $f$ be a normal endomorphism of $G$.

*Step 1: the image.* For $g, x \in G$, $g f(x) g^{-1} = f(g x g^{-1})$, so $\operatorname{im} f$ is a normal subgroup of $G$. Hence $\operatorname{im} f = S_I$ for a set $I$ (part 1 of [[grp.series.normal-subgroups-of-products-of-simple-groups]]). Let $J$ be the complement of $I$.

*Step 2: $g^{-1} f(g)$ centralises the image.* For $g, x \in G$,

$$f(g)\, f(x)\, f(g)^{-1} = f(g x g^{-1}) = g\, f(x)\, g^{-1},$$

so $g^{-1} f(g)$ commutes with $f(x)$. Thus $g^{-1} f(g) \in C_G(S_I)$. By part 4 of [[grp.series.direct-factors-and-normality]], an element centralises $S_i$ exactly when its $i$-th component is in $Z(S_i) = 1$; so $C_G(S_I) = S_J$.

*Step 3.* Write $g = g_I g_J$ with $g_I \in S_I$, $g_J \in S_J$. By Step 2, $f(g) = g_I g_J t$ with $t \in S_J$. But $f(g) \in S_I$, and the decomposition of an element as a product of an element of $S_I$ and one of $S_J$ is unique; so $f(g) = g_I$ (and $t = g_J^{-1}$). That is, $f = \pi_I$.

*The abelian contrast.* In an abelian group every endomorphism is normal. The endomorphisms of $C_p^k$, a vector space of dimension $k$ over $\mathbb{F}_p$, are its linear maps: $p^{k^2}$ of them. For $k = 2$, $p = 2$ this is $16$, against $4$ for $A_5 \times A_5$.

So all normal endomorphisms of $G$ are idempotent, and there is nothing for Fitting's lemma to do. This fits the fact that $G$ has only one Remak decomposition ([[grp.series.unique-decomposition-without-central-automorphisms]]).

**Techniques.** [[tech.project-onto-a-factor]]: the endomorphism is identified by comparing components in $S_I \times S_J$.

**Where else.** [[x.grp.series.fitting-lemma.05]] counts the normal endomorphisms of $V_4$, $S_3$, $D_4$ and $Q_8$; [[grp.series.central-automorphism]] treats the endomorphisms that differ from the identity by central elements, of which this group has only the identity; [[x.grp.series.minimal-normal-subgroups.14]] finds the automorphisms of $S \times \cdots \times S$.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.20 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 20.** Call a finite group completely reducible if it is a direct product of simple groups.

(a) Prove that every normal subgroup and every quotient of a completely reducible group is completely reducible.
(b) Prove that the direct product of two completely reducible groups is completely reducible.
(c) Prove that every subnormal subgroup of a completely reducible group is normal.
(d) Show that a subgroup of a completely reducible group need not be completely reducible, and that a group $G$ with a normal subgroup $N$ such that $N$ and $G/N$ are completely reducible need not be.

<details>
<summary>Solution</summary>

Use the description (ii) of [[grp.series.completely-reducible-groups]]: every normal subgroup is a direct factor.

(a) Let $G$ be completely reducible and $N \trianglelefteq G$; then $G = N \times K$ for some $K$. Let $L \trianglelefteq N$. As $N$ is a direct factor, $L \trianglelefteq G$ (part 3 of [[grp.series.direct-factors-and-normality]]), so $G = L \times L'$, and $N = N \cap L L' = L\,(N \cap L')$ by Dedekind's law ([[grp.cosets.dedekind-law]]); so $N = L \times (N \cap L')$. Thus every normal subgroup of $N$ is a direct factor of $N$, and $N$ is completely reducible. The quotient $G/N$ is isomorphic to $K$, a normal subgroup of $G$, so it is completely reducible by what was just shown.

(b) If $H$ and $K$ are internal direct products of simple subgroups, so is $H \times K$, of all of them together (part 2 of [[grp.series.direct-factors-compose]]).

(c) Let $G = U_0 \trianglerighteq U_1 \trianglerighteq \cdots \trianglerighteq U_d = U$. We show by induction on $j$ that $U_j \trianglelefteq G$. For $j = 0$ this is clear. If $U_j \trianglelefteq G$, then $U_j$ is a direct factor of $G$, and the normal subgroup $U_{j+1}$ of $U_j$ is normal in $G$ (part 3 of [[grp.series.direct-factors-and-normality]]).

(d) $A_5$ is simple, so completely reducible, and its subgroup $A_4$ is not: $V_4 \trianglelefteq A_4$ has no normal complement, as $A_4$ has no normal subgroup of order $3$. For extensions: $C_4$ has the normal subgroup $N$ of order $2$ with $N \cong C_4/N \cong C_2$ simple, and $C_4$ is not a product of two groups of order $2$.

**Techniques.** [[tech.apply-dedekind-modular-law]] in (a); [[tech.induct-along-a-series]] in (c).

**Where else.** Proof A of [[grp.series.completely-reducible-groups]] has the step of (a) for a complement of a minimal normal subgroup; Exercise 3 characterises the groups with property (c); [[grp.series.false-length-two-means-a-product]] is the second example of (d).

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.21 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 21.** The intersection of two subnormal subgroups is subnormal. What about the subgroup they generate?

(a) List the subnormal subgroups of $D_4$, $A_4$ and $S_4$. In each group, check whether the subgroup generated by two subnormal subgroups is always subnormal.
(b) Prove that if $H$ is subnormal in $G$ and $N$ is normal in $G$, then $HN$ is subnormal in $G$.
(c) In $D_4$, find two subnormal subgroups $H$ and $K$ such that the set $HK$ is not a subgroup.
(d) For a finite group, the subnormal subgroups form a lattice if your finding in (a) is general. Is it modular? Do all chains from $G$ to $1$ in it that cannot be made longer have the same length?

<details>
<summary>Solution</summary>

(a) *$D_4$:* all ten subgroups are subnormal ([[grp.pgroups.subgroups-subnormal]]), so there is nothing to check. *$A_4$:* $1$, the three subgroups of order $2$, $V_4$, $A_4$; six in all. A subgroup of order $3$ is not subnormal: a proper subnormal subgroup lies in a proper normal subgroup, so in $V_4$. Two different subgroups of order $2$ generate $V_4$. *$S_4$:* the same six subgroups of $A_4$ and $S_4$ itself, seven in all ([[x.grp.series.subnormal-series.05]]); a proper subnormal subgroup lies in $A_4$ and is subnormal there. In all three groups the subgroup generated by two subnormal subgroups is subnormal.

(b) Let $G = H_0 \trianglerighteq H_1 \trianglerighteq \cdots \trianglerighteq H_d = H$. Then each $H_i N$ is a subgroup, and we claim $H_{i+1} N \trianglelefteq H_i N$. Conjugation by $h \in H_i$ maps $H_{i+1}$ to itself and $N$ to itself. Conjugation by $n \in N$ maps $xm$ ($x \in H_{i+1}$, $m \in N$) to $n x m n^{-1} = x\,(x^{-1} n x)\, m n^{-1} \in H_{i+1} N$. So $G = H_0 N \trianglerighteq H_1 N \trianglerighteq \cdots \trianglerighteq H_d N = HN$.

(c) $H = \langle s \rangle$ and $K = \langle rs \rangle$. The set $HK = \lbrace e, s, rs, s \cdot rs \rbrace$ has four elements and contains $s \cdot rs = r^{-1}$ but not $r^{-2} = r^2$; it is not a subgroup. The subgroup generated is $D_4$. So for two subnormal subgroups there is no formula like $HK$ for the join, and (b) does not extend by the same proof.

(d) *What is true in general.* In a finite group the subgroup generated by two subnormal subgroups is subnormal. This is a theorem of Wielandt ([[grp.series.join-of-subnormals]]); it is not proved in this cluster, and the proof needs a new idea, because of (c). Granting it, the subnormal subgroups of a finite group form a lattice under intersection and generated subgroup.

*Not modular.* In $D_4$ take $X = \langle s \rangle \le Y = \langle r^2, s \rangle$ and $K = \langle rs \rangle$. Then $K \cap Y = 1$ and $\langle X, K \rangle = D_4$, so

$$\langle X, K \cap Y \rangle = X \ne Y = \langle X, K \rangle \cap Y .$$

The five subgroups $1$, $X$, $Y$, $K$, $D_4$ form a pentagon. The lattice of normal subgroups of a group is modular ([[grp.order.modular-lattice]]); the lattice of subnormal subgroups is not.

*Chains.* Even so, all chains from $G$ to $1$ that cannot be made longer have the same length $l(G)$. Such a chain $G = H_0 > \cdots > H_m = 1$ of subnormal subgroups has $H_{i+1}$ subnormal in $H_i$; if $H_{i+1}$ were not a maximal normal subgroup of $H_i$, a term of a subnormal series from $H_i$ to $H_{i+1}$, or a normal subgroup of $H_i$ strictly between, could be added, and it would be subnormal in $G$. So the chain is a composition series, and the Jordan–Hölder theorem applies (part 1 of [[grp.series.length-inequalities]]). In a finite modular lattice equal length of such chains is automatic; here it holds for a different reason.

*What else a reader might find.* The pentagon also explains Exercise 1(f): the formula $l(HK) + l(H \cap K) = l(H) + l(K)$ holds for normal subgroups, whose lattice is modular, and fails at the pentagon.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]] in (b); [[tech.induct-along-a-series]]; [[tech.search-the-small-groups-first]] in (a).

**Where else.** [[grp.series.subnormal-closure-properties]] has the closure properties that do hold; [[grp.series.subnormal-times-normal]] is statement (b); [[grp.series.unique-composition-series]] treats the case in which the lattice is a chain; [[grp.cosets.dedekind-law]] is the modular law for subgroups, which needs one of the products to be a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.22 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 22.** Let $p$ be a prime, $a \ge b \ge 1$, and $G = C_{p^a} \times C_{p^b}$. Find $\operatorname{ch}(G)$ for $(p^a, p^b) = (2,2), (4,2), (4,4), (8,2), (8,4), (3,3), (9,3)$; guess a formula; prove as much of it as you can.

<details>
<summary>Solution</summary>

**The values.** $1, 3, 2, 4, 5, 1, 3$.

**The formula.** $\operatorname{ch}(G) = a + b$ if $a > b$, and $\operatorname{ch}(G) = a$ if $a = b$.

Write $G$ additively, $G = \langle x \rangle \oplus \langle y \rangle$ with $x$ of order $p^a$ and $y$ of order $p^b$, and put

$$U_{i,j} = p^i \langle x \rangle \oplus p^j \langle y \rangle \qquad (0 \le i \le a,\ 0 \le j \le b),$$

a subgroup of order $p^{(a - i) + (b - j)}$. Then $U_{i,j} \cap U_{i',j'} = U_{\max(i,i'),\,\max(j,j')}$ and $U_{i,j} + U_{i',j'} = U_{\min(i,i'),\,\min(j,j')}$. Two families of characteristic subgroups are of this form: $p^k G = U_{k,\,\min(k,b)}$, and the subgroup $G[p^m]$ of elements $g$ with $p^m g = 0$, which for $m \le b$ is $U_{a-m,\,b-m}$. Sums and intersections of characteristic subgroups are characteristic.

*The case $a > b$.* Here $\operatorname{ch}(G) \le \operatorname{cl}(G) = l(G) = a + b$, so it is enough to find a chain of $a + b + 1$ characteristic subgroups. For $0 \le i < b$,

$$p^{i+1} G + \big( p^i G \cap G[p^{b-i}] \big) = U_{i+1,\,i+1} + \big( U_{i,i} \cap U_{a-b+i,\,i} \big) = U_{i+1,\,i+1} + U_{a-b+i,\,i} = U_{i+1,\,i},$$

using $a - b + i \ge i + 1$. So $U_{i+1,i}$ is characteristic, and

$$G = U_{0,0} > U_{1,0} > U_{1,1} > U_{2,1} > \cdots > U_{b,b} > U_{b+1,b} > \cdots > U_{a,b} = 0$$

is a chain of characteristic subgroups in which each index is $p$ (the terms after $U_{b,b}$ are $p^k G$ for $k > b$). It has length $2b + (a - b) = a + b$.

*The case $a = b$.* The subgroups $G > pG > p^2 G > \cdots > p^a G = 0$ are characteristic, with factors of order $p^2$. We show that no characteristic subgroup lies strictly between $p^{i+1} G$ and $p^i G$; then this chain is a characteristic series, and all characteristic series have its length $a$. The map $g \mapsto p^i g$ induces an isomorphism from $G/pG$ onto $p^i G / p^{i+1} G$ that commutes with every automorphism of $G$. So a characteristic subgroup strictly between would give a subgroup of order $p$ of $G/pG \cong \mathbb{F}_p^2$ mapped to itself by every automorphism of $G$. But every invertible $2 \times 2$ matrix over $\mathbb{F}_p$ is the reduction of an integer matrix $\begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ with determinant prime to $p$, and since $x$ and $y$ have the same order, $x \mapsto \alpha x + \gamma y$, $y \mapsto \beta x + \delta y$ defines an automorphism of $G$. So every invertible linear map of $\mathbb{F}_p^2$ comes from an automorphism of $G$, and no line of $\mathbb{F}_p^2$ is mapped to itself by all of them: a non-zero vector can be sent to any other non-zero vector, and there are more of those than lie on one line.

*What else a reader might find.* For more factors, the values $\operatorname{ch}(C_4 \times C_2 \times C_2) = 3$, $\operatorname{ch}(C_2^3) = 1$ and $\operatorname{ch}(C_8 \times C_8) = 3$ suggest that for an abelian $p$-group $\operatorname{ch}$ is the sum of the *different* exponents $e$ occurring among the cyclic factors $C_{p^e}$: equal factors are mixed by automorphisms and count once. This is a guess supported by these cases; it is not proved here. In the chain for $a > b$ the automorphisms cannot mix $x$ and $y$ freely, because $y$ can be sent to $y + p^{a-b}x$ but $x$ cannot be sent to an element of smaller order.

**Techniques.** [[tech.tabulate-and-guess]]; [[tech.pass-through-a-characteristic-subgroup]], here building new characteristic subgroups as sums and intersections of the standard ones; [[tech.do-linear-algebra-over-fp]] for the case $a = b$.

**Where else.** [[grp.series.eg-characteristic-series-of-small-groups]] has $V_4$ and $C_4 \times C_2$; [[grp.abelian.finite-structure]] gives the exponents; [[x.grp.series.fitting-lemma.14]] uses the same maps $x \mapsto px$.

</details>

<!-- unit: kind=exercise id=x.grp.series.mixed-sheet.23 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 23.** Among the groups of order at most $15$, which satisfy (a) $r(G) = \operatorname{cl}(G)$; (b) $\operatorname{cl}(G) = l(G)$; (c) $2^{l(G)} = |G|$? Which satisfy all three? You may use that the groups of order $12$ are the five of Exercise 2.

<details>
<summary>Solution</summary>

**Answer.** (a) Exactly one group of each order: $C_n$ for $n$ squarefree, and $V_4$, $C_2^3$, $C_3^2$, $C_6 \times C_2$ for $n = 4, 8, 9, 12$. (b) All except $A_4$. (c) The groups of orders $1, 2, 4, 8$. All three: $1$, $C_2$, $V_4$ and $C_2^3$.

(a) $r = \operatorname{cl}$ exactly when $G$ is a direct product of simple groups (part 4 of [[grp.series.length-inequalities]]), and for each order below $60$ there is one such group ([[grp.series.eg-completely-reducible-groups-of-small-order]]).

(b) $\operatorname{cl} = l$ exactly when $G$ has a normal series with factors of prime order, the simple groups of these orders being cyclic. This was shown for all orders below $12$ in [[grp.series.false-normal-series-with-simple-factors-exists]]. Order $13$ is prime. A group of order $14$ has a normal subgroup of order $7$, of index $2$, and one of order $15$ has a normal Sylow $5$-subgroup (the number of Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$); in both cases $G > P > 1$ is such a series. Order $12$: the two abelian groups qualify; $D_6 > \langle r \rangle > \langle r^2 \rangle > 1$ and $\mathrm{Dic}_3 > \langle a \rangle > \langle a^2 \rangle > 1$ are normal series with factors of prime order; and $A_4$ fails, with $\operatorname{cl} = 2$ and $l = 3$.

(c) By part 2 of [[grp.series.length-inequalities]], exactly the groups whose order is a power of $2$.

For all three, $G$ must be a completely reducible $2$-group: $C_2^k$ with $2^k \le 15$.

**Techniques.** [[tech.search-the-small-groups-first]], organised by the theorems so that only order $12$ needs a list.

**Where else.** [[grp.series.length-inequalities]]; [[x.grp.series.chief-series.08]] characterises (b) as the groups with a normal series with cyclic factors; Exercise 6(a) continues the search to order $24$.

</details>

## Techniques in this lesson

**[[tech.take-a-minimal-normal-subgroup]] and [[tech.choose-an-extremal-object]].** A minimal normal subgroup lies in a given normal subgroup or meets it only in the identity, so it can be added to a direct product or split off. Both proofs of [[grp.series.completely-reducible-groups]] choose something largest (a normal subgroup meeting $N$ only in the identity, a direct product of simple normal subgroups) and enlarge it with a minimal normal subgroup; Exercise 5 does the same under a chain condition. Where else: [[grp.series.socle]]; [[grp.series.chief-series-exists]].

**[[tech.maximal-direct-product-of-conjugates]].** Proof B of [[grp.series.completely-reducible-groups]] is this move with simple normal subgroups of $G$ in place of the conjugates of one minimal normal subgroup. Where else: [[grp.series.characteristically-simple-group]].

**[[tech.apply-dedekind-modular-law]] and [[tech.recognise-a-product-from-inside]].** A complement in $G$ of a subgroup $L$ of a direct factor $K$ is cut down to a complement in $K$: Proof A of [[grp.series.completely-reducible-groups]], Exercises 13, 14 and 20. Where else: [[grp.cosets.dedekind-intermediate]]; [[grp.series.direct-factors-compose]].

**[[tech.pass-through-a-characteristic-subgroup]].** Subgroups defined by a property of elements, and sums and intersections of such, are characteristic: the examples of characteristic series, Exercises 1(c), 8, 13 and 22. Where else: [[grp.homs.characteristic-subgroup]].

**[[tech.distinguish-by-an-invariant]] and [[tech.read-invariants-of-a-product-factorwise]].** Socle, number of chief series, central chief factors, number of Remak factors: the pair, [[grp.series.eg-three-groups-of-order-24]], Exercises 1(g), 2, 7, 13, 18. Where else: [[grp.zoo.pair-q8-and-d4]].

**[[tech.act-by-conjugation-on-subgroups]], [[tech.interpret-the-fixed-points]], [[tech.count-fixed-points-mod-p]], [[tech.induct-on-the-order]].** Exercise 11 lets $G$ act on its composition series; the fixed points are composition series with all terms normal in $G$. In a finite $p$-group these are all its chief series. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.maximal-subgroup-count]].

**[[tech.act-on-normal-subgroup-by-automorphisms]].** Exercise 7 compares a group with the automorphism group of a normal subgroup. Where else: [[grp.homs.n-over-c]]; [[x.grp.series.minimal-normal-subgroups.08]].

**[[tech.project-onto-a-factor]] and [[tech.intersection-and-image-determine-the-subgroup]].** A subgroup or an endomorphism of a direct product is studied through its components: Exercises 16 and 19. Where else: [[grp.products.goursat]].

**[[tech.slide-across-the-diamond]].** $HK/K \cong H/(H \cap K)$ moves a quotient to the other side: Exercises 1(a), 1(e) and 12. Where else: [[grp.series.two-maximal-normal-subgroups]].

**[[tech.take-a-maximal-normal-subgroup]].** Exercise 10 intersects all of them; the recursion for $c(G)$ sums over them (the pair, Exercises 11, 13, 16, 18). Where else: [[grp.series.counting-composition-series]].

**[[tech.build-normal-subgroups-from-classes]].** Exercise 18. Where else: [[grp.zoo.gl2-f3-data-sheet]].

**[[tech.count-by-successive-choices]].** Exercises 2, 13 and 16(b). Where else: [[grp.series.counting-composition-series]].

**[[tech.induct-along-a-series]] and [[tech.multiply-by-a-normal-subgroup]].** Exercises 20(c) and 21(b) carry a property down a subnormal series one step at a time. Where else: [[grp.series.subnormal-closure-properties]].

**[[tech.search-the-small-groups-first]] and [[tech.tabulate-and-guess]].** The least orders in the false statements, Exercises 6, 21, 22 and 23. Where else: [[grp.zoo.eg-order-statistics-of-order-12]].

**[[tech.test-against-infinite-groups]].** Exercises 14 and 17. Where else: [[grp.series.eg-integers-have-no-chief-series]].

**[[tech.do-linear-algebra-over-fp]].** The case $a = b$ of Exercise 22. Where else: [[grp.series.chief-factor-structure]].

## Connections

- [[grp.series.characteristic-series]] is [[grp.series.operator-jordan-holder]] for the operator set $\operatorname{Aut}(G)$, as [[grp.series.chief-jordan-holder]] is for $\operatorname{Inn}(G)$. Exercise 8 puts the four standard operator sets side by side.
- [[grp.series.length-inequalities]] collects [[x.grp.series.chief-series.17]], [[x.grp.series.krull-remak-schmidt.10]] and [[x.grp.series.jordan-holder.10]] into one chain, and its part 1 sharpens the bound on chains of subnormal subgroups in [[grp.series.composition-series-iff-chain-conditions]] by saying when it is attained.
- [[grp.series.completely-reducible-groups]] describes the groups in which the three kinds of decomposition of this cluster coincide: composition series, chief series and Remak decompositions all have the same length, and every subnormal subgroup is a direct factor. The semisimple modules of linear algebra and ring theory are the same notion for the operator set of a ring ([[grp.series.special-cases-of-operators]], part 6).
- A finite solvable group is completely reducible exactly when it is abelian with elementary abelian Sylow subgroups; in general chief factors of solvable groups are elementary abelian ([[grp.solvable.chief-factors-elementary-abelian]]) and those of nilpotent groups are central ([[grp.nilpotent.chief-factors-central]]), which is what the count of central chief factors in the pair measures.
- Wielandt's theorem on the join of subnormal subgroups ([[grp.series.join-of-subnormals]]) is stated in Exercise 21 and not proved in this cluster.
- The exercises draw on lesson 1 (Exercises 3, 16, 21), lesson 2 (Exercise 17), lesson 3 (Exercises 3, 9), lesson 4 (Exercise 4), lesson 5 (Exercises 1, 10, 12, 16), lesson 6 (Exercises 2, 7, 9, 11, 13, 16), lesson 7 (Exercises 1, 8, 22), lesson 8 (Exercises 5, 10, 15, 19), lesson 9 (Exercises 2, 4, 6, 9, 11, 18, 23), lesson 10 (Exercises 5, 14, 17), lesson 11 (Exercises 1, 2, 13, 14, 20), lesson 12 (Exercises 1, 19) and lesson 13 (Exercises 2, 6, 13, 23); and on the clusters on homomorphisms (Exercise 7), actions and $p$-groups (Exercise 11), the zoo (Exercises 2, 7, 18) and the order of subgroups (Exercise 21).

## Check record

Written 9 December 2026. **Mathematics review, 10 December 2026.** Re-derived the arguments and checked finite examples with SageMath/GAP in `lessons/audit/cas/sage/series_mixed_sheet.py`, including matrix conjugacy classes, characteristic series, and the groups with composition factors $C_2$ and $A_5$. Corrected factor positions, a reflection count and several hypotheses and boundary cases.

**Script.** `checks/mixed_sheet.py` builds the groups as permutation groups (matrix groups over $\mathbb{F}_3$ through their action on vectors) and computes by brute force. It asserts:

- for the pair and the example of order $24$: the orders of the normal subgroups, all chief series with the orders of their factors, that every chief factor is elementary abelian, which factors are central, the orders of the socles, which groups are indecomposable, and the numbers $3, 24, 3$ of composition series;
- for the example on characteristic series: the characteristic subgroups of the five groups (found from all automorphisms), the orders of the automorphism groups of $V_4$, $C_4 \times C_2$, $Q_8$, $D_4$ and $D_4 \times C_2$, the lengths $1, 3, 2, 3, 4$, and that the five characteristic subgroups of $D_4 \times C_2$ are those named;
- for the example on small orders: that among the groups of each order from $1$ to $15$ exactly one has every normal subgroup a direct factor, that it is abelian with elements of squarefree order, and that $A_5$ and $C_{30} \times C_2$ have the property;
- for the example on $D_6$: the seven normal subgroups, four chief series, the socle and the two decompositions;
- for the three false statements: the witnesses $C_4$, $A_4$ and $D_4$ (and $C_4 \times C_2$), and the statements about smaller orders;
- for Exercises 1 to 4, 6 to 11, 13, 15, 16, 18 and 20 to 23: the answers and the witnesses, as listed in the comments of the script.

The three theorems carry no `script` check. The script tests instances of them on $41$ groups (all groups of order at most $15$ from a quoted list, and some of orders $16$ to $120$): the chain $r \le \operatorname{cl} \le l \le \Omega(|G|)$ and $2^l \le |G|$ with the stated case of equality; the agreement of the three descriptions of a completely reducible group with each other, with $r = l$, with $r = \operatorname{cl}$ and with $R(G) = 1$; that all longest chains of subnormal subgroups have length $l(G)$ (groups of order at most $24$); and, on $36$ of the groups, that all characteristic series have one length, at most the chief length. These are tests of instances, not checks of the proofs.

Not tested by the script: anything about infinite groups (Exercises 5, 14, 17); Exercise 12; the general statement of Exercise 16 beyond the instances named; Exercise 19, which carries no `script` check because the script tests it for $A_5$ only ($k = 1$) and counts the $16$ endomorphisms of $V_4$; the witness $A_5 \times A_5$ of Exercise 6(c); the formula of Exercise 22 beyond the ten groups listed there; the statement about $SL_2(\mathbb{F}_5)$ in the first false statement. The completeness of the list of groups of order at most $15$ is quoted, not checked.

The number $r(G)$ in the examples and exercises is read off one Remak decomposition. That every Remak decomposition has the same number of members is the Krull–Remak–Schmidt theorem of lesson 13, which uses Fitting’s lemma and the theorem on sums of nilpotents from lesson 12. The theorem on lengths is stated with a definition of $r(G)$ that does not need it.

**Departures from the plan.**

- The plan's idea for [[grp.series.characteristic-series]] says that each factor is a minimal characteristic subgroup of the quotient. That is not true in general (in $C_4 \times C_2$ the factor $\Omega / \langle a^2 \rangle$ is not a characteristic subgroup of $G/\langle a^2 \rangle \cong V_4$). Part 3 is proved directly, by pushing an automorphism of $G$ down to the factor, and the remark after the theorem says why the converse fails.
- [[grp.series.length-inequalities]] has a second proof of part 1, with its own idea, that the plan does not list. Its parts 3 and 4 restate existing exercises, which are cited.
- [[grp.series.completely-reducible-groups]] is stated for finite groups only; the plan's two proof ids are kept, each proving the whole equivalence by a different route.
- The plan's second false statement has the same witness as [[grp.series.false-chief-factors-are-simple]] of lesson 9. It is written under the plan's id as a statement about series, and cites that unit.
- Four examples are added under ids of their own, and the plan's pair is written as planned.
- Several exercise themes of the plan already exist as exercises of lessons 1 to 13. They are not repeated: some are cited where their results are used, the others are dropped, and the exercises here take other angles.
- $r(G)$ is defined as the largest number of non-trivial members of a direct decomposition, so that the theorem on lengths does not depend on the Krull–Remak–Schmidt theorem.
- That $S_5$, $A_5 \times C_2$ and $SL_2(\mathbb{F}_5)$ are all the groups with composition factors $C_2, A_5$ is stated in Exercise 7 and proved only for the case of a normal subgroup $A_5$.
- There is no exercise of level 4.
