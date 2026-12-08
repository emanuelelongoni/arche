---
id: lesson.grp.nilpotent.fitting-subgroup
title: Fitting's theorem and the Fitting subgroup
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.nilpotent.nilpotent-group
    reason: Every statement is about nilpotent subgroups and their classes; a group has class at most c exactly when gamma_{c+1} is trivial, which is how Proof A of Fitting's theorem bounds the class.
  - id: grp.nilpotent.lower-central-series
    reason: Proof A of Fitting's theorem computes the lower central series of HK, and the counting lemma inside it places a commutator subgroup in gamma_m(H).
  - id: grp.nilpotent.central-series-definition
    reason: The proof that the intersection of the centralisers of the chief factors is nilpotent, and the flawed proof of Exercise 9, build chains and test them against the definition of a central series.
  - id: grp.nilpotent.series-terms-characteristic
    reason: Proof A of Fitting's theorem uses that gamma_m(H) is characteristic in H; the proof that F(G) centralises minimal normal subgroups uses that Z(F) is characteristic in F.
  - id: grp.nilpotent.commutator-subgroup-basics
    reason: Proof A of Fitting's theorem uses [A, B] = [B, A] and monotonicity of commutator subgroups; several proofs use that [H, K] = 1 means that H and K commute elementwise.
  - id: grp.nilpotent.commutator-of-normal-products
    reason: Proof A of Fitting's theorem rests on its two parts, that [H, K] is a normal subgroup inside H cap K and that [HK, L] = [H, L][K, L], for normal subgroups; the first part is used again for minimal normal subgroups.
  - id: grp.nilpotent.closure-properties
    reason: Subgroups, quotients and finite direct products of nilpotent groups are nilpotent; used in the proofs about F(N), about F(G/N) and in Exercises 3, 5 and 9.
  - id: grp.nilpotent.central-quotient-criterion
    reason: The proof that F(G/N) = F(G)/N for central N lifts nilpotency of M/N to M.
  - id: grp.nilpotent.normal-meets-centre
    reason: Proof A that F(G) centralises a minimal normal subgroup N inside F(G) uses that N meets Z(F(G)).
  - id: grp.nilpotent.p-groups-nilpotent
    reason: Each p-core is a finite p-group, hence nilpotent; used in the theorem on the product of the p-cores and in several computations.
  - id: grp.nilpotent.finite-characterisation
    reason: A finite group is nilpotent exactly when every Sylow subgroup is normal; Proof B of Fitting's theorem, Proof B of the theorem on F(G) and many computations use it in both directions, and Exercise 17 uses that elements of coprime orders commute in a nilpotent group.
  - id: grp.nilpotent.direct-product-of-sylows
    reason: The theorem on the product of the p-cores uses that a finite group with all Sylow subgroups normal is their internal direct product.
  - id: grp.nilpotent.normaliser-condition
    reason: The solution of Exercise 13 uses that a proper subgroup of a nilpotent group is smaller than its normaliser.
  - id: grp.nilpotent.subgroups-subnormal
    reason: Part 3 of the theorem on subnormal nilpotent subgroups uses that every subgroup of the nilpotent group F(G) is subnormal in it.
  - id: grp.nilpotent.dihedral-nilpotent
    reason: The examples and Exercises 1, 2 and 17 use that D_n is nilpotent exactly when n is a power of 2, and that D_{2^k} has class k.
  - id: grp.nilpotent.frattini-subgroup-definition
    reason: The theorem on F(G/N) is stated with the Frattini subgroup, and Exercise 12 shows that a subgroup lies in every maximal subgroup.
  - id: grp.nilpotent.frattini-nilpotent
    reason: The proof that Phi(G) lies in F(G) is that Phi(G) is a nilpotent normal subgroup.
  - id: grp.nilpotent.nilpotent-modulo-frattini
    reason: The proof that F(G/N) = F(G)/N for N inside Phi(G) lifts nilpotency of M Phi(G)/Phi(G) to M Phi(G).
  - id: grp.nilpotent.wielandt-derived-in-frattini
    reason: The solution of Exercise 10 uses that the derived subgroup of a finite nilpotent group lies in its Frattini subgroup.
  - id: grp.nilpotent.frattini-of-normal-subgroup
    reason: The solution of Exercise 10 uses that Phi(N) lies in Phi(G) for N normal in G.
  - id: grp.nilpotent.nilpotent-implies-solvable
    reason: The solution of Exercise 14 uses that the nilpotent factors of the Fitting series are solvable.
  - id: grp.solvable.derived-series
    reason: Exercise 14 compares the Fitting series with the derived series and uses that the terms of the derived series are characteristic.
  - id: grp.linear.centre-of-gl
    reason: The solution of Exercise 12 uses that the centre of SL_2(F_5) consists of its scalar matrices.
  - id: grp.homs.characteristic-subgroup
    reason: F(G) and the p-cores are shown to be characteristic; the definition is used.
  - id: grp.homs.characteristic-in-normal
    reason: The move made most often in the lesson, that a characteristic subgroup of a normal subgroup is normal, in Proofs A and B of Fitting's theorem and in the theorems on p-cores, on F(N) and on minimal normal subgroups.
  - id: grp.homs.correspondence
    reason: Subgroups of G/N are written M/N with N inside M, and normality passes both ways, in the theorem on F(G/N), in the definition of the Fitting series and in Exercises 6, 14 and 15.
  - id: grp.homs.second-isomorphism
    reason: The proof of the theorem on F(G/N) uses M Phi/Phi isomorphic to M/(M cap Phi); Proof B of Fitting's theorem and Exercise 9 use HN/N isomorphic to H/(H cap N).
  - id: grp.homs.first-isomorphism
    reason: The centraliser of a chief factor is described as the kernel of a homomorphism, and the solution of Exercise 5 uses that the image of a normal subgroup under a surjective homomorphism is normal.
  - id: grp.sylow.sylow-subgroup
    reason: p-cores are compared with Sylow p-subgroups throughout.
  - id: grp.sylow.containment
    reason: A p-subgroup lies in a Sylow p-subgroup; used to place O_p(G) in a Sylow subgroup and to place a p-subgroup of a group with one Sylow p-subgroup inside that subgroup.
  - id: grp.sylow.conjugacy
    reason: The proof that O_p(G) is the intersection of the Sylow p-subgroups uses that they are the conjugates of any one of them.
  - id: grp.sylow.normal-iff-unique
    reason: A normal Sylow subgroup is the only one, hence characteristic; used in Proof B of Fitting's theorem and in the theorem on the product of the p-cores.
  - id: grp.sylow.product-with-normal-p-subgroup
    reason: The proof that O_p(G) is a p-group multiplies normal p-subgroups.
  - id: grp.cosets.product-formula
    reason: Orders of products of subgroups are counted in Proof B of Fitting's theorem and in Proof B of the theorem on F(G).
  - id: grp.cosets.normal-intersection-and-product
    reason: Products and intersections of normal subgroups are normal; used in almost every proof.
  - id: grp.cosets.lagrange
    reason: Subgroups of coprime orders meet in 1, and orders of subgroups divide the order of the group; used throughout the computations.
  - id: grp.cosets.core
    reason: The intersection of the conjugates of a Sylow p-subgroup is its core.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The argument that no group of order below 24 has a non-nilpotent quotient by its Fitting subgroup uses that a group with a cyclic quotient by a central subgroup is abelian.
  - id: grp.foundations.maximal-subgroup
    reason: Exercises 12 and 13 are about maximal subgroups.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 12 finds an involution in a subgroup of even order; the argument on groups of order below 24 finds an element of order q.
  - id: grp.products.normal-trivial-intersection-commute
    reason: Normal subgroups that meet in 1 commute elementwise; used for p-cores of different primes and in Exercises 1 and 15.
  - id: grp.products.internal-product-of-many
    reason: F(G) is stated to be the internal direct product of the p-cores.
  - id: grp.products.direct-product
    reason: Exercises 1, 5 and 17 work in direct products.
  - id: grp.products.wreath-product
    reason: Exercise 15 computes in the wreath product of S_3 by C_2.
  - id: grp.series.subnormal-subgroup
    reason: The theorem on subnormal nilpotent subgroups is stated with subnormal subgroups and their defect.
  - id: grp.series.minimal-normal-subgroup
    reason: Minimal normal subgroups are the subject of two theorems; only the definition and their existence in a non-trivial finite group are used.
  - id: grp.series.chief-series
    reason: The theorem on chief factors uses the definition of a chief series and that every finite group has one.
  - id: grp.solvable.solvable-group
    reason: The last theorem and Exercise 14 are about finite solvable groups.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: The proof that F(G) is non-trivial in a solvable group uses that a minimal normal subgroup of a finite solvable group is abelian.
  - id: grp.solvable.closure-properties
    reason: The solution of Exercise 14 uses that quotients of solvable groups are solvable and that an extension of a solvable group by a solvable group is solvable.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The example on S_5 and the solution of Exercise 4 read F(S_n) off the list of normal subgroups of S_n.
  - id: grp.permutations.an-simple
    reason: The example on A_5 and the solution of Exercise 4 use that A_n is simple for n at least 5.
  - id: grp.linear.psl-simple
    reason: The solution of Exercise 12 uses that SL_2(F_5) modulo its centre is a simple group of order 60.
  - id: grp.zoo.sl2-f3
    reason: The examples and Exercise 15 use that SL_2(F_3) has order 24 and a normal Sylow 2-subgroup isomorphic to Q_8.
  - id: grp.zoo.gl2-f3
    reason: The examples and Exercise 15 compute in GL_2(F_3), of order 48.
  - id: grp.zoo.f20
    reason: The examples and Exercise 1 compute in the group of affine maps of F_5, of order 20.
  - id: grp.zoo.infinite-dihedral
    reason: Exercise 16 computes in the infinite dihedral group.
  - id: grp.zoo.dicn
    reason: Exercise 17 computes in the dicyclic groups of orders 12 and 24.
techniques: [tech.expand-a-commutator-of-products, tech.pass-through-a-characteristic-subgroup, tech.argue-one-prime-at-a-time, tech.choose-an-extremal-object, tech.induct-on-subnormal-defect, tech.meet-with-the-centre, tech.commute-down-a-normal-subgroup, tech.lift-from-a-quotient, tech.restrict-and-project-a-series, tech.project-onto-a-factor, tech.search-the-small-groups-first, tech.supplement-a-maximal-subgroup, tech.climb-by-normalisers, tech.iterate-until-the-chain-stabilises, tech.count-elements-until-no-room, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.distinguish-by-an-invariant, tech.induct-along-a-series, tech.linearise-commutators-on-an-abelian-normal-subgroup]
connections:
  - from: grp.nilpotent.fitting-theorem
    rel: uses
    to: grp.nilpotent.commutator-of-normal-products
    reason: Proof A expands gamma_n(HK) with the rule [HK, L] = [H, L][K, L] and keeps each piece inside H cap K with the rule [H, K] <= H cap K.
  - from: grp.nilpotent.fitting-theorem
    rel: contrasts-with
    to: grp.nilpotent.closure-properties
    reason: For a direct product the class is the maximum of the classes of the factors; for a product of normal subgroups that overlap, the bound is the sum, and D_4 = <r><s, r^2> attains it.
  - from: grp.nilpotent.fitting-subgroup
    rel: uses
    to: grp.nilpotent.fitting-theorem
    reason: Proof A shows that a nilpotent normal subgroup of largest order absorbs every other one, because the product of the two is again nilpotent and normal.
  - from: grp.nilpotent.fitting-as-product-of-p-cores
    rel: uses
    to: grp.nilpotent.finite-characterisation
    reason: F(G) is nilpotent, so its Sylow subgroups are normal in it and it is their direct product; they are then identified with the p-cores of G.
  - from: grp.nilpotent.fitting-as-product-of-p-cores
    rel: generalises
    to: grp.nilpotent.direct-product-of-sylows
    reason: When G is nilpotent, O_p(G) is the Sylow p-subgroup of G and the statement becomes the decomposition of G into its Sylow subgroups.
  - from: grp.nilpotent.fitting-contains-subnormal-nilpotent
    rel: uses
    to: grp.nilpotent.subgroups-subnormal
    reason: The description of F(G) as the set of elements generating a subnormal subgroup needs that every subgroup of the nilpotent group F(G) is subnormal in it.
  - from: grp.nilpotent.frattini-in-fitting
    rel: uses
    to: grp.nilpotent.nilpotent-modulo-frattini
    reason: The preimage of F(G/Phi(G)) is nilpotent because nilpotency lifts through the Frattini subgroup.
  - from: grp.nilpotent.frattini-in-fitting
    rel: uses
    to: grp.nilpotent.central-quotient-criterion
    reason: The preimage of F(G/N) for central N is nilpotent because nilpotency lifts through a central subgroup.
  - from: grp.nilpotent.frattini-in-fitting
    rel: uses
    to: grp.nilpotent.frattini-nilpotent
    reason: Phi(G) lies in F(G) because it is a nilpotent normal subgroup.
  - from: grp.nilpotent.fitting-centralises-chief-factors
    rel: generalises
    to: grp.nilpotent.chief-factors-central
    reason: G is nilpotent exactly when F(G) = G, and F(G) is the intersection of the centralisers of the chief factors, so G is nilpotent exactly when G centralises every chief factor.
  - from: grp.nilpotent.fitting-centralises-chief-factors
    rel: uses
    to: grp.nilpotent.normal-meets-centre
    reason: A minimal normal subgroup inside F(G) meets Z(F(G)), and that intersection is normal in G.
  - from: grp.nilpotent.fitting-nontrivial-in-solvable
    rel: uses
    to: grp.solvable.minimal-normal-elementary-abelian
    reason: A minimal normal subgroup of a finite solvable group is abelian, hence a nilpotent normal subgroup, hence inside F(G).
  - from: grp.nilpotent.fitting-subgroup
    rel: contrasts-with
    to: grp.nilpotent.frattini-subgroup-definition
    reason: Phi(G) is an intersection, taken from above, and F(G) is a join, taken from below; both are characteristic and nilpotent, and Phi(G) <= F(G), with equality possible (SL_2(F_5)) and usually strict (S_4).
  - from: grp.nilpotent.fitting-nontrivial-in-solvable
    rel: illuminates
    to: grp.nilpotent.fitting-self-centralising
    reason: That F(G) is non-trivial in a solvable group is the first step towards C_G(F(G)) <= F(G), which says that F(G) is large enough to control G.
checks:
  scripts: [checks/fitting_subgroup.py]
  attack: {date: 2026-12-08, objections: 4, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the changed units"}
---

# Fitting's theorem and the Fitting subgroup

Subgroups of a nilpotent group are nilpotent, but two nilpotent subgroups of a group can generate a group that is not nilpotent: two elements of order $2$ generate $S_3$. This lesson shows that normality repairs this. The product of two nilpotent **normal** subgroups is nilpotent, so a finite group has a largest nilpotent normal subgroup, its Fitting subgroup $F(G)$. The lesson then describes $F(G)$ from four sides: through the primes, through subnormal subgroups, through quotients by the Frattini subgroup and the centre, and through the chief factors.

Conventions, as in the rest of the cluster: $[x, y] = x^{-1}y^{-1}xy$; for subgroups $H$ and $K$, $[H, K]$ is the subgroup generated by all $[h, k]$ with $h \in H$ and $k \in K$; $[X_1, \dots, X_n] = [[X_1, \dots, X_{n-1}], X_n]$; $\gamma_1(G) = G$ and $\gamma_{i+1}(G) = [\gamma_i(G), G]$; a group has class at most $c$ when $\gamma_{c+1}(G) = 1$; and $1$ stands for the trivial subgroup. $D_n$ is the dihedral group of order $2n$, generated by $r$ of order $n$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-s4-and-d6 check=attacked,script -->
**Two groups and their nilpotent normal subgroups.**

*The group $S_4$.* Its normal subgroups are $1$, $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $A_4$ and $S_4$. The first two are abelian, so nilpotent. The other two are not nilpotent: a non-trivial nilpotent group has a non-trivial centre ([[grp.nilpotent.normal-meets-centre]]), and $Z(A_4) = Z(S_4) = 1$. So the nilpotent normal subgroups of $S_4$ are $1$ and $V_4$, and one of them contains the other. The subgroup $V_4$ is far from containing every nilpotent subgroup: a Sylow $2$-subgroup of $S_4$ has order $8$, is nilpotent, and is not normal.

*The group $D_6$,* of order $12$. Its normal subgroups are

$$1, \quad \langle r^3 \rangle, \quad \langle r^2 \rangle, \quad \langle r \rangle, \quad \langle r^2, s \rangle, \quad \langle r^2, rs \rangle, \quad D_6 ,$$

of orders $1, 2, 3, 6, 6, 6, 12$. The first four are cyclic, so nilpotent. The two subgroups $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ are isomorphic to $S_3$: each is generated by the element $r^2$ of order $3$ and an element of order $2$ that inverts it. They are not nilpotent, and neither is $D_6$, since $6$ is not a power of $2$ ([[grp.nilpotent.dihedral-nilpotent]]). So the nilpotent normal subgroups of $D_6$ are $1$, $\langle r^3 \rangle$, $\langle r^2 \rangle$ and $\langle r \rangle$. Here the two subgroups $\langle r^3 \rangle$ and $\langle r^2 \rangle$, of orders $2$ and $3$, are not comparable, but their product $\langle r^3 \rangle \langle r^2 \rangle = \langle r \rangle$ is again nilpotent and normal, and it contains all four.

**Prompt.** In each group, look at the collection of nilpotent normal subgroups as a whole. What do the two collections have in common, and what in $D_6$ suggests a reason for it?

<details>
<summary>Answer</summary>

In both groups the collection has a largest member, one that contains all the others: $V_4$ in $S_4$ and $\langle r \rangle$ in $D_6$. In $D_6$ the reason is visible: the product of the two nilpotent normal subgroups $\langle r^3 \rangle$ and $\langle r^2 \rangle$ is again nilpotent and normal. If that holds for every pair of nilpotent normal subgroups of a finite group, then a nilpotent normal subgroup of largest order must contain every other one, because multiplying it by another cannot make it larger. That the product of two nilpotent normal subgroups is nilpotent is Fitting's theorem ([[grp.nilpotent.fitting-theorem]]), and the largest nilpotent normal subgroup is the Fitting subgroup ([[grp.nilpotent.fitting-subgroup]]). Normality matters: the nilpotent subgroups of $S_4$ have no largest member, since the three Sylow $2$-subgroups are nilpotent and generate $S_4$.

</details>

## Statements

Throughout, $p$ is a prime. A *$p$-subgroup* is a subgroup whose order is a power of $p$; the trivial subgroup is one.

<!-- unit: kind=definition id=grp.nilpotent.p-core check=attacked -->
**Definition (the $p$-core).** Let $G$ be a finite group. The *$p$-core* of $G$, written $O_p(G)$, is the subgroup generated by all the normal $p$-subgroups of $G$.

The next theorem shows that $O_p(G)$ is itself a normal $p$-subgroup, so that it is the largest one. If $p$ does not divide $|G|$ then $O_p(G) = 1$.

<!-- unit: kind=theorem id=grp.nilpotent.p-core-is-intersection-of-sylows check=attacked -->
**Theorem (the $p$-core).** Let $G$ be a finite group and $p$ a prime.

1. $O_p(G)$ is a normal $p$-subgroup of $G$, and it contains every normal $p$-subgroup of $G$.
2. $O_p(G)$ is the intersection of all the Sylow $p$-subgroups of $G$. Equivalently, for any one Sylow $p$-subgroup $P$, it is the core $\bigcap_{g \in G} gPg^{-1}$ of $P$ ([[grp.cosets.core]]).
3. $O_p(G)$ is characteristic in $G$.

So $O_p(G)$ is a Sylow $p$-subgroup of $G$ exactly when $G$ has a normal Sylow $p$-subgroup, and by [[grp.nilpotent.finite-characterisation]] a finite group $G$ is nilpotent exactly when $|O_p(G)|$ is the full power of $p$ dividing $|G|$, for every prime $p$.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-theorem check=attacked -->
**Theorem (Fitting's theorem).** Let $H$ and $K$ be normal subgroups of a group $G$. Suppose that $H$ is nilpotent of class $c$ and $K$ is nilpotent of class $d$. Then $HK$ is a normal subgroup of $G$, and it is nilpotent of class at most $c + d$.

$G$ may be infinite. Both subgroups must be normal: if only one is, the product is a subgroup and can fail to be nilpotent ([[grp.nilpotent.false-product-of-nilpotent-subgroups]]). The bound $c + d$ cannot be replaced by $\max(c, d)$: two abelian normal subgroups can have a non-abelian product ([[grp.nilpotent.false-product-of-abelian-normal-is-abelian]]). By induction, the product of finitely many nilpotent normal subgroups of classes $c_1, \dots, c_k$ is a nilpotent normal subgroup of class at most $c_1 + \dots + c_k$; for infinitely many the conclusion fails ([[grp.nilpotent.false-fitting-in-infinite-groups]]).

<!-- unit: kind=definition id=grp.nilpotent.fitting-subgroup-definition check=attacked -->
**Definition (the Fitting subgroup).** Let $G$ be a finite group. The *Fitting subgroup* $F(G)$ of $G$ is the subgroup generated by all the nilpotent normal subgroups of $G$.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-subgroup check=attacked -->
**Theorem (the Fitting subgroup is the largest nilpotent normal subgroup).** Let $G$ be a finite group.

1. $F(G)$ is a nilpotent normal subgroup of $G$.
2. $F(G)$ contains every nilpotent normal subgroup of $G$. In particular it contains every abelian normal subgroup of $G$, the centre $Z(G)$, and $O_p(G)$ for every prime $p$.
3. $F(G)$ is characteristic in $G$.
4. $G$ is nilpotent if and only if $F(G) = G$.

Finiteness is used in part 1, and there it cannot be dropped ([[grp.nilpotent.false-fitting-in-infinite-groups]]). For an infinite group $G$, with $F(G)$ defined as the subgroup generated by the nilpotent normal subgroups of $G$, part 3 and the first sentence of part 2, with its consequences for abelian normal subgroups and for $Z(G)$, still hold: part 2 because a subgroup contains each of its generators, and part 3 because an automorphism of $G$ and its inverse both map nilpotent normal subgroups to nilpotent normal subgroups, so that an automorphism permutes the generators of $F(G)$. The direction "$G$ nilpotent implies $F(G) = G$" of part 4 also holds. The clause of part 2 on $O_p(G)$ is not claimed for infinite groups: $O_p(G)$ is defined in this lesson for finite groups only, and the reason for the clause, that a $p$-group is nilpotent, fails for infinite $p$-groups, since the group $W$ named in the next sentence is a $2$-group. Part 1 fails, and with it the direction "$F(G) = G$ implies $G$ nilpotent" of part 4: the witness $W$ of [[grp.nilpotent.false-fitting-in-infinite-groups]] is generated by its nilpotent normal subgroups and is not nilpotent. Part 4 follows from parts 1 and 2: if $G$ is nilpotent it is a nilpotent normal subgroup of itself, so $G \le F(G)$; and if $F(G) = G$ then $G$ is nilpotent by part 1.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-as-product-of-p-cores check=attacked -->
**Theorem (the Fitting subgroup is the product of the $p$-cores).** Let $G$ be a finite group, and let $p_1, \dots, p_k$ be the primes dividing $|G|$. Then

$$F(G) = O_{p_1}(G) \times \dots \times O_{p_k}(G) ,$$

an internal direct product ([[grp.products.internal-product-of-many]]), and $O_p(G)$ is the unique Sylow $p$-subgroup of $F(G)$ for every prime $p$. In particular $|F(G)| = \prod_p |O_p(G)|$, and by part 2 of [[grp.nilpotent.p-core-is-intersection-of-sylows]] the Sylow $p$-subgroup of $F(G)$ is the intersection of the Sylow $p$-subgroups of $G$.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-contains-subnormal-nilpotent check=attacked -->
**Theorem (subnormal nilpotent subgroups).** Let $G$ be a finite group.

1. Every nilpotent subgroup of $G$ that is subnormal in $G$ ([[grp.series.subnormal-subgroup]]) lies in $F(G)$.
2. If $N$ is a subnormal subgroup of $G$, in particular if $N$ is normal, then $F(N) = N \cap F(G)$.
3. An element $x \in G$ lies in $F(G)$ if and only if the cyclic subgroup $\langle x \rangle$ is subnormal in $G$.

Subnormality cannot be dropped in parts 1 and 2 ([[grp.nilpotent.false-fitting-monotone]]). For an arbitrary subgroup $H$ only the inclusion $H \cap F(G) \le F(H)$ holds (Exercise 3).

<!-- unit: kind=theorem id=grp.nilpotent.frattini-in-fitting check=attacked -->
**Theorem (the Fitting subgroup of a quotient).** Let $G$ be a finite group and $N$ a normal subgroup of $G$.

1. $F(G)N/N \le F(G/N)$.
2. If $N \le \Phi(G)$, then $N \le F(G)$ and $F(G/N) = F(G)/N$. In particular $\Phi(G) \le F(G)$ and $F(G/\Phi(G)) = F(G)/\Phi(G)$.
3. If $N \le Z(G)$, then $N \le F(G)$ and $F(G/N) = F(G)/N$. In particular $Z(G) \le F(G)$ and $F(G/Z(G)) = F(G)/Z(G)$.

For a general normal subgroup the inclusion in part 1 can be strict ([[grp.nilpotent.false-fitting-of-quotient]]). Here $\Phi(G)$ is the Frattini subgroup ([[grp.nilpotent.frattini-subgroup-definition]]).

<!-- unit: kind=theorem id=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Theorem (the Fitting subgroup and the chief factors).** Let $G$ be a finite group. For normal subgroups $K \le H$ of $G$ write

$$C_G(H/K) = \lbrace g \in G : [h, g] \in K \text{ for every } h \in H \rbrace ,$$

the set of elements whose conjugation action on $H/K$ is the identity. It is a normal subgroup of $G$, the kernel of the homomorphism $G \to \operatorname{Aut}(H/K)$ that sends $g$ to the map $hK \mapsto ghg^{-1}K$. (An element $g$ lies in this kernel exactly when $g^{-1}$ does, that is, when $g^{-1}hg \in hK$ for every $h \in H$; and $[h, g] = h^{-1}(g^{-1}hg)$.)

1. If $N$ is a minimal normal subgroup of $G$ ([[grp.series.minimal-normal-subgroup]]), then $[N, F(G)] = 1$: every element of $F(G)$ commutes with every element of $N$. Consequently, if $N \le F(G)$ then $N \le Z(F(G))$.
2. If $H/K$ is a chief factor of $G$ ([[grp.series.chief-series]]), then $[H, F(G)] \le K$, that is, $F(G) \le C_G(H/K)$.
3. $F(G)$ is the intersection of the subgroups $C_G(H/K)$ over all chief factors $H/K$ of $G$. The factors of any one chief series of $G$ already suffice.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-nontrivial-in-solvable check=attacked -->
**Theorem (when the Fitting subgroup is trivial).** Let $G$ be a finite group.

1. $F(G) = 1$ if and only if $G$ has no abelian normal subgroup other than $1$, if and only if every minimal normal subgroup of $G$ is non-abelian.
2. If $G$ is solvable and $G \ne 1$, then every minimal normal subgroup of $G$ lies in $Z(F(G))$. In particular $F(G) \ne 1$.

Solvability cannot be dropped in part 2: $F(A_5) = 1$ ([[grp.nilpotent.eg-trivial-fitting-subgroup-in-a5-and-s5]]).

<!-- unit: kind=definition id=grp.nilpotent.fitting-series check=attacked -->
**Definition (the Fitting series and the Fitting length).** Let $G$ be a finite group. Put $F_0(G) = 1$, and let $F_{i+1}(G)$ be the subgroup of $G$ containing $F_i(G)$ with

$$F_{i+1}(G)/F_i(G) = F\big(G/F_i(G)\big) .$$

Each $F_i(G)$ is a characteristic subgroup of $G$, by induction on $i$: an automorphism of $G$ maps $F_i(G)$ to itself, so it induces an automorphism of $G/F_i(G)$, which maps the characteristic subgroup $F(G/F_i(G))$ to itself. The chain $1 = F_0(G) \le F_1(G) = F(G) \le F_2(G) \le \cdots$ is the *(upper) Fitting series* of $G$. If $F_n(G) = G$ for some $n$, the least such $n$ is the *Fitting length* of $G$. The series reaches $G$ exactly when $G$ is solvable (Exercise 14). A group has Fitting length $0$ when it is trivial, and $1$ when it is nilpotent and not trivial.

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.p-core-is-intersection-of-sylows.proof-normal-p-subgroups-multiply of=grp.nilpotent.p-core-is-intersection-of-sylows check=attacked -->
**Proof (multiply the normal $p$-subgroups, then conjugate a Sylow subgroup).**

*Idea.* The product of two normal $p$-subgroups is a normal $p$-subgroup, so the product of all of them is the largest one. A normal $p$-subgroup inside one Sylow $p$-subgroup is inside all of them, because they are conjugate.

*Part 1.* $G$ has finitely many normal $p$-subgroups; call them $A_1, \dots, A_k$. If $A$ and $B$ are normal $p$-subgroups, then $AB$ is a $p$-subgroup by [[grp.sylow.product-with-normal-p-subgroup]], and it is normal by [[grp.cosets.normal-intersection-and-product]]. By induction on $k$ the product $A_1 A_2 \cdots A_k$ is a normal $p$-subgroup. It contains every $A_i$ and lies in the subgroup they generate, so it equals $O_p(G)$. Hence $O_p(G)$ is a normal $p$-subgroup containing every normal $p$-subgroup.

*Part 2.* Let $P$ be a Sylow $p$-subgroup of $G$ and put $D = \bigcap_{g \in G} gPg^{-1}$. Every Sylow $p$-subgroup of $G$ is a conjugate of $P$ ([[grp.sylow.conjugacy]]), and every conjugate of $P$ is a Sylow $p$-subgroup, so $D$ is the intersection of all the Sylow $p$-subgroups.

$D \le O_p(G)$: conjugation by an element of $G$ permutes the conjugates of $P$, so it maps $D$ to itself, and $D$ is normal. It is a subgroup of $P$, so a $p$-subgroup. By part 1, $D \le O_p(G)$.

$O_p(G) \le D$: by part 1, $O_p(G)$ is a $p$-subgroup, so it lies in some Sylow $p$-subgroup ([[grp.sylow.containment]]), which is $hPh^{-1}$ for some $h \in G$. For every $g \in G$, conjugating by $gh^{-1}$ gives $O_p(G) = (gh^{-1})\,O_p(G)\,(gh^{-1})^{-1} \le gPg^{-1}$, the equality because $O_p(G)$ is normal. So $O_p(G) \le D$.

*Part 3.* An automorphism $\alpha$ of $G$ maps a normal $p$-subgroup $A$ to a subgroup $\alpha(A)$ of the same order, which is normal because $\alpha(g)\,\alpha(A)\,\alpha(g)^{-1} = \alpha(gAg^{-1}) = \alpha(A)$ and every element of $G$ has the form $\alpha(g)$. So $\alpha$ permutes the normal $p$-subgroups, and maps the subgroup they generate to itself ([[grp.homs.characteristic-subgroup]]). $\blacksquare$

*Uses.* [[grp.sylow.product-with-normal-p-subgroup]], [[grp.cosets.normal-intersection-and-product]], [[grp.sylow.conjugacy]], [[grp.sylow.containment]], [[grp.homs.characteristic-subgroup]].

*Packaging.* Direct; part 1 by induction on the number of normal $p$-subgroups.

<!-- unit: kind=proof id=grp.nilpotent.fitting-theorem.proof-expand-the-lower-series-of-the-product of=grp.nilpotent.fitting-theorem check=attacked -->
**Proof A of Fitting's theorem (expand the lower central series of the product).**

*Idea.* The $n$-th term of the lower central series of $HK$ is the product of the $2^n$ subgroups $[X_1, \dots, X_n]$ in which each $X_i$ is $H$ or $K$. A subgroup of this kind with $m$ entries equal to $H$ lies in $\gamma_m(H)$. When $n = c + d + 1$, each one has more than $c$ entries $H$ or more than $d$ entries $K$, so each one is trivial.

$HK$ is a normal subgroup of $G$ because $H$ and $K$ are ([[grp.cosets.normal-intersection-and-product]]). A *word* of length $n \ge 1$ is a sequence $w = (X_1, \dots, X_n)$ in which each $X_i$ is one of the two subgroups $H$, $K$. For a word $w$ put

$$C_w = [X_1, \dots, X_n] , \qquad \text{with } C_w = X_1 \text{ when } n = 1 .$$

*Step 1: every $C_w$ is a normal subgroup of $G$.* For $n = 1$ this is the hypothesis. If $C_w$ is normal and $X$ is $H$ or $K$, then $[C_w, X]$ is normal by part 1 of [[grp.nilpotent.commutator-of-normal-products]]. Induct on $n$.

*Step 2: $\gamma_n(HK)$ is the product of the $C_w$ over all words $w$ of length $n$.* The product of finitely many normal subgroups is a normal subgroup and does not depend on the order of the factors. For $n = 1$ the claim reads $HK = HK$. Suppose it holds for $n$. Part 2 of [[grp.nilpotent.commutator-of-normal-products]] says $[AB, L] = [A, L][B, L]$ for normal subgroups $A$, $B$, $L$ of $G$; applied repeatedly, it gives $[A_1 \cdots A_k, L] = [A_1, L] \cdots [A_k, L]$ for normal subgroups $A_1, \dots, A_k, L$. With $L = HK$ and the $A_i$ the subgroups $C_w$,

$$\gamma_{n+1}(HK) = [\gamma_n(HK), HK] = \prod_{w} [C_w, HK] .$$

For one normal subgroup $A$ of $G$, using $[A, B] = [B, A]$ (part 1 of [[grp.nilpotent.commutator-subgroup-basics]]) before and after the same product rule,

$$[A, HK] = [HK, A] = [H, A][K, A] = [A, H][A, K] .$$

So $\gamma_{n+1}(HK) = \prod_w [C_w, H][C_w, K]$, and the subgroups $[C_w, H]$ and $[C_w, K]$, as $w$ runs over the words of length $n$, are exactly the $C_{w'}$ for the words $w'$ of length $n + 1$.

*Step 3: if at least $m \ge 1$ of the entries of $w$ are equal to $H$, then $C_w \le \gamma_m(H)$.* Induct on the length $n$ of $w$. For $n = 1$ the only case is $w = (H)$ and $m = 1$, and $C_w = H = \gamma_1(H)$. Let $n \ge 2$, write $w = (X_1, \dots, X_n)$ and $A = C_{(X_1, \dots, X_{n-1})}$, so that $C_w = [A, X_n]$; $A$ is normal in $G$ by Step 1.

- If $X_n = K$, then at least $m$ of $X_1, \dots, X_{n-1}$ are $H$, so $A \le \gamma_m(H)$ by the induction hypothesis. Now $\gamma_m(H)$ is characteristic in $H$ ([[grp.nilpotent.series-terms-characteristic]]) and $H$ is normal in $G$, so $\gamma_m(H)$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). Then every commutator $[a, k] = a^{-1}(k^{-1}ak)$ with $a \in \gamma_m(H)$ and $k \in K$ lies in $\gamma_m(H)$, so $C_w = [A, K] \le [\gamma_m(H), K] \le \gamma_m(H)$.
- If $X_n = H$ and $m = 1$, then $C_w = [A, H] \le A \cap H \le H = \gamma_1(H)$ by part 1 of [[grp.nilpotent.commutator-of-normal-products]].
- If $X_n = H$ and $m \ge 2$, then at least $m - 1 \ge 1$ of $X_1, \dots, X_{n-1}$ are $H$, so $A \le \gamma_{m-1}(H)$ by the induction hypothesis, and $C_w = [A, H] \le [\gamma_{m-1}(H), H] = \gamma_m(H)$.

The same holds with $H$ and $K$ exchanged: if at least $m \ge 1$ entries of $w$ are $K$ then $C_w \le \gamma_m(K)$.

*Step 4: the count.* Let $w$ be a word of length $c + d + 1$. If at most $c$ of its entries were $H$ and at most $d$ were $K$, its length would be at most $c + d$. So at least $c + 1$ entries are $H$, and then $C_w \le \gamma_{c+1}(H) = 1$, or at least $d + 1$ entries are $K$, and then $C_w \le \gamma_{d+1}(K) = 1$. By Step 2, $\gamma_{c+d+1}(HK) = 1$: the group $HK$ is nilpotent of class at most $c + d$ ([[grp.nilpotent.nilpotent-group]]). $\blacksquare$

*Uses.* [[grp.nilpotent.commutator-of-normal-products]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.nilpotent.series-terms-characteristic]], [[grp.homs.characteristic-in-normal]], [[grp.cosets.normal-intersection-and-product]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.nilpotent-group]]. The techniques are [[tech.expand-a-commutator-of-products]] in Step 2 and [[tech.pass-through-a-characteristic-subgroup]] in Step 3.

*Packaging.* Direct, with two inductions on the length of a word.

<!-- unit: kind=proof id=grp.nilpotent.fitting-theorem.proof-sylow-subgroups-of-the-factors of=grp.nilpotent.fitting-theorem check=attacked -->
**Proof B of Fitting's theorem, for finite $HK$ and without the bound on the class (multiply the Sylow subgroups of the factors).**

*Idea.* A finite group is nilpotent when each of its Sylow subgroups is normal. The Sylow $p$-subgroups of $H$ and of $K$ are normal in $G$, and their product is a normal Sylow $p$-subgroup of $HK$.

Suppose $H$ and $K$ are finite, and fix a prime $p$. Since $H$ is nilpotent, it has a normal Sylow $p$-subgroup $P$ ([[grp.nilpotent.finite-characterisation]]), which is its only Sylow $p$-subgroup ([[grp.sylow.normal-iff-unique]]). An automorphism of $H$ maps $P$ to a subgroup of $H$ of the same order, that is, to a Sylow $p$-subgroup of $H$, which can only be $P$. So $P$ is characteristic in $H$, and normal in $G$ by [[grp.homs.characteristic-in-normal]]. In the same way the Sylow $p$-subgroup $Q$ of $K$ is normal in $G$.

$PQ$ is a normal $p$-subgroup of $G$, of order $|P||Q|/|P \cap Q|$ ([[grp.cosets.product-formula]]), and $PQ \le HK$. Its index in $HK$ is prime to $p$: the subgroups $H(PQ)$ and $K(PQ)$ of $HK$ have product $HK$, so in the quotient $HK/PQ$,

$$\Big\lvert \frac{HK}{PQ} \Big\rvert \ \text{ divides } \ \Big\lvert \frac{H(PQ)}{PQ} \Big\rvert \cdot \Big\lvert \frac{K(PQ)}{PQ} \Big\rvert$$

by the product formula in $HK/PQ$. By [[grp.homs.second-isomorphism]], $H(PQ)/PQ \cong H/(H \cap PQ)$, whose order divides $[H : P]$ because $P \le H \cap PQ$; and $[H : P]$ is prime to $p$. Likewise $|K(PQ)/PQ|$ divides $[K : Q]$, which is prime to $p$. So $[HK : PQ]$ is prime to $p$, and the $p$-subgroup $PQ$ is a Sylow $p$-subgroup of $HK$. It is normal in $HK$.

This holds for every prime $p$, so every Sylow subgroup of the finite group $HK$ is normal, since a normal Sylow $p$-subgroup is the only one. By [[grp.nilpotent.finite-characterisation]], $HK$ is nilpotent. $\blacksquare$

*Uses.* [[grp.nilpotent.finite-characterisation]], [[grp.sylow.normal-iff-unique]], [[grp.homs.characteristic-in-normal]], [[grp.cosets.product-formula]], [[grp.homs.second-isomorphism]], [[grp.cosets.lagrange]]. The techniques are [[tech.argue-one-prime-at-a-time]] and [[tech.pass-through-a-characteristic-subgroup]].

*Packaging.* Direct, one prime at a time.

**Comparing the two proofs of Fitting's theorem.** Proof A works in any group and gives the bound $c + d$ on the class; it uses only the commutator rules for normal subgroups. Proof B needs finiteness and gives no bound on the class by itself, but it shows where the Sylow subgroups of $HK$ are: the Sylow $p$-subgroup of $HK$ is the product of the Sylow $p$-subgroups of $H$ and of $K$. Proof B reduces the question to $p$-groups and then has nothing left to prove, because every finite $p$-group is nilpotent; Proof A is the one that generalises, for instance to products of finitely many subgroups with the bound $c_1 + \dots + c_k$. The two proofs share one move: a subgroup of $H$ defined without choices ($\gamma_m(H)$ in A, the Sylow $p$-subgroup in B) is normal in $G$.

<!-- unit: kind=proof id=grp.nilpotent.fitting-subgroup.proof-nilpotent-normal-subgroup-of-largest-order of=grp.nilpotent.fitting-subgroup check=attacked -->
**Proof A of the theorem on $F(G)$ (a nilpotent normal subgroup of largest order).**

*Idea.* Take a nilpotent normal subgroup $M$ of largest order. Its product with any other nilpotent normal subgroup is nilpotent and normal by Fitting's theorem, and cannot be larger than $M$.

*Parts 1 and 2.* The set of nilpotent normal subgroups of $G$ is finite and contains $1$. Choose a member $M$ of largest order. Let $N$ be any nilpotent normal subgroup. By [[grp.nilpotent.fitting-theorem]], $MN$ is a nilpotent normal subgroup, and it contains $M$, so $|MN| \ge |M|$. By the choice of $M$, $|MN| = |M|$, so $MN = M$ and $N \le M$. Hence $M$ contains every nilpotent normal subgroup, so it contains the subgroup $F(G)$ that they generate; and $M \le F(G)$ because $M$ is one of the generators. So $F(G) = M$ is nilpotent, normal, and contains every nilpotent normal subgroup. An abelian normal subgroup is nilpotent of class at most $1$; $Z(G)$ is abelian and normal; and $O_p(G)$ is a normal $p$-subgroup by [[grp.nilpotent.p-core-is-intersection-of-sylows]], hence nilpotent by [[grp.nilpotent.p-groups-nilpotent]].

*Part 3.* Let $\alpha$ be an automorphism of $G$. Then $\alpha(F(G))$ is isomorphic to $F(G)$, so it is nilpotent, and it is normal in $G$, by the computation in part 3 of the proof of [[grp.nilpotent.p-core-is-intersection-of-sylows]]. By part 2, $\alpha(F(G)) \le F(G)$. This holds for every automorphism, so also for $\alpha^{-1}$: $\alpha^{-1}(F(G)) \le F(G)$, and applying $\alpha$ to both sides gives $F(G) \le \alpha(F(G))$. Hence $\alpha(F(G)) = F(G)$. (This step compares no orders; the part uses finiteness only through part 1, which makes $F(G)$ nilpotent.)

*Part 4* was derived from parts 1 and 2 below the statement. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-theorem]], [[grp.nilpotent.p-core-is-intersection-of-sylows]], [[grp.nilpotent.p-groups-nilpotent]], [[grp.homs.characteristic-subgroup]]. The technique is [[tech.choose-an-extremal-object]].

*Packaging.* Direct, through an object of largest order. The same idea can be packaged as an induction: list the nilpotent normal subgroups as $N_1, \dots, N_k$ and show by induction on $j$ that $N_1 \cdots N_j$ is nilpotent and normal; the product of all of them is then $F(G)$. That version also gives the bound $c_1 + \dots + c_k$ for the class of $F(G)$, which is far from sharp.

<!-- unit: kind=proof id=grp.nilpotent.fitting-subgroup.proof-product-of-p-cores of=grp.nilpotent.fitting-subgroup check=attacked -->
**Proof B of parts 1 and 2 of the theorem on $F(G)$ (build it from the $p$-cores).**

*Idea.* The product $E$ of the $p$-cores is a group whose Sylow subgroups are the $p$-cores, all normal, so $E$ is nilpotent. Every nilpotent normal subgroup is the product of its Sylow subgroups, and each of those is a normal $p$-subgroup of $G$, so it lies in a $p$-core.

Let $p_1, \dots, p_k$ be the primes dividing $|G|$ and put $E = O_{p_1}(G) \cdots O_{p_k}(G)$, a product of normal subgroups ([[grp.nilpotent.p-core-is-intersection-of-sylows]]) and so a normal subgroup of $G$.

*$E$ is nilpotent.* For $j < k$ the subgroups $O_{p_1}(G) \cdots O_{p_j}(G)$ and $O_{p_{j+1}}(G)$ have coprime orders, by induction on $j$, so they meet in $1$ ([[grp.cosets.lagrange]]) and the order of their product is the product of their orders ([[grp.cosets.product-formula]]). Hence $|E| = \prod_i |O_{p_i}(G)|$. So $O_{p_i}(G)$ is a subgroup of $E$ whose order is the full power of $p_i$ dividing $|E|$: it is a Sylow $p_i$-subgroup of $E$, and it is normal in $E$. Every Sylow subgroup of $E$ is therefore normal ([[grp.sylow.normal-iff-unique]]), and $E$ is nilpotent by [[grp.nilpotent.finite-characterisation]].

*$E$ contains every nilpotent normal subgroup $N$.* For each prime $p$, the Sylow $p$-subgroup $N_p$ of $N$ is normal in $N$ ([[grp.nilpotent.finite-characterisation]]), so it is the only one and is characteristic in $N$, as in Proof B of Fitting's theorem. Hence $N_p$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). It is a normal $p$-subgroup of $G$, so $N_p \le O_p(G) \le E$. Since $N$ is the product of its Sylow subgroups ([[grp.nilpotent.direct-product-of-sylows]]), $N \le E$.

So $E$ is a nilpotent normal subgroup that contains every nilpotent normal subgroup. It follows that $F(G) = E$, as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.nilpotent.p-core-is-intersection-of-sylows]], [[grp.nilpotent.finite-characterisation]], [[grp.nilpotent.direct-product-of-sylows]], [[grp.sylow.normal-iff-unique]], [[grp.homs.characteristic-in-normal]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]]. The technique is [[tech.argue-one-prime-at-a-time]].

*Packaging.* Direct.

**Comparing the two proofs of the theorem on $F(G)$.** Proof A uses Fitting's theorem and nothing about primes; it uses finiteness once, in the choice of a subgroup of largest order in part 1. In Proof A the arguments for parts 3 and 4 use part 1, so they too use finiteness. Part 3 itself, and the direction "$G$ nilpotent implies $F(G) = G$" of part 4, need no finiteness, as the remark under the statement shows by another argument; only "$F(G) = G$ implies $G$ nilpotent" depends on part 1. With "largest order" replaced by "maximal under inclusion", the same argument works in any group whose nilpotent normal subgroups satisfy the maximal condition. Proof B does not use Fitting's theorem at all: it replaces it by the fact that normal $p$-subgroups multiply to a $p$-subgroup, which is a matter of counting. It gives more, namely the structure of $F(G)$, and it is the proof that tells one how to compute $F(G)$. It has no meaning for infinite groups.

<!-- unit: kind=proof id=grp.nilpotent.fitting-as-product-of-p-cores.proof-sylow-subgroups-of-f of=grp.nilpotent.fitting-as-product-of-p-cores check=attacked -->
**Proof (the Sylow subgroups of $F(G)$ are the $p$-cores).**

*Idea.* A Sylow subgroup of $F(G)$ is characteristic in $F(G)$, so it is a normal $p$-subgroup of $G$ and lies in $O_p(G)$. In the other direction $O_p(G)$ is a $p$-subgroup of $F(G)$.

Write $F = F(G)$ and fix a prime $p$. By [[grp.nilpotent.fitting-subgroup]], $F$ is nilpotent, so it has a normal Sylow $p$-subgroup $F_p$ ([[grp.nilpotent.finite-characterisation]]), which is its only one ([[grp.sylow.normal-iff-unique]]) and is therefore characteristic in $F$: an automorphism of $F$ maps $F_p$ to a Sylow $p$-subgroup of $F$. Since $F$ is normal in $G$, $F_p$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). So $F_p$ is a normal $p$-subgroup of $G$, and $F_p \le O_p(G)$ by [[grp.nilpotent.p-core-is-intersection-of-sylows]].

Conversely $O_p(G) \le F$ by part 2 of [[grp.nilpotent.fitting-subgroup]]. So $O_p(G)$ is a $p$-subgroup of $F$; it lies in a Sylow $p$-subgroup of $F$ ([[grp.sylow.containment]]), and the only one is $F_p$. Hence $O_p(G) = F_p$.

Every Sylow subgroup of $F$ is normal, so $F$ is the internal direct product of its Sylow subgroups, one for each prime dividing $|F|$ ([[grp.nilpotent.direct-product-of-sylows]]). For a prime $p$ that divides $|G|$ and not $|F|$, $O_p(G) = F_p = 1$, and a trivial factor changes nothing. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-subgroup]], [[grp.nilpotent.p-core-is-intersection-of-sylows]], [[grp.nilpotent.finite-characterisation]], [[grp.nilpotent.direct-product-of-sylows]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.containment]], [[grp.homs.characteristic-in-normal]]. The technique is [[tech.pass-through-a-characteristic-subgroup]].

*Packaging.* Direct. Proof B of [[grp.nilpotent.fitting-subgroup]] reaches the same decomposition from the other side, starting from the $p$-cores.

<!-- unit: kind=proof id=grp.nilpotent.fitting-contains-subnormal-nilpotent.proof-induct-on-the-defect of=grp.nilpotent.fitting-contains-subnormal-nilpotent check=attacked -->
**Proof (induct on the length of a subnormal chain).**

*Idea.* If $H$ reaches $G$ through a normal subgroup $M$, then by induction $H \le F(M)$; and $F(M)$ is characteristic in $M$, so it is a nilpotent normal subgroup of $G$.

*Part 1.* For $n \ge 0$ let $S(n)$ be the statement: for every finite group $G$ and every nilpotent subgroup $H$ of $G$ for which there is a chain

$$H = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_n = G ,$$

we have $H \le F(G)$. In $S(0)$, $H = G$ is nilpotent, and $F(G) = G$ by part 4 of [[grp.nilpotent.fitting-subgroup]]. Let $n \ge 1$ and assume $S(n-1)$. Put $M = H_{n-1}$, a normal subgroup of $G$. The chain $H_0 \trianglelefteq \cdots \trianglelefteq H_{n-1} = M$ has length $n - 1$ and ends at the finite group $M$, so $H \le F(M)$ by $S(n-1)$ applied to $M$. Now $F(M)$ is characteristic in $M$ (part 3 of [[grp.nilpotent.fitting-subgroup]]) and $M$ is normal in $G$, so $F(M)$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). It is nilpotent, so $F(M) \le F(G)$. Hence $H \le F(G)$, which is $S(n)$. A subnormal subgroup has such a chain for some $n$, so part 1 holds.

*Part 2.* Let $N$ be subnormal in $G$. The subgroup $N \cap F(G)$ is normal in $N$, because $F(G)$ is normal in $G$, and it is nilpotent, being a subgroup of $F(G)$ ([[grp.nilpotent.closure-properties]]). So $N \cap F(G) \le F(N)$. Conversely, $F(N)$ is normal in $N$ and $N$ is subnormal in $G$, so $F(N)$ is subnormal in $G$: put $F(N)$ in front of a chain from $N$ to $G$. It is nilpotent, so $F(N) \le F(G)$ by part 1, and $F(N) \le N$. Hence $F(N) = N \cap F(G)$.

*Part 3.* If $\langle x \rangle$ is subnormal in $G$, then, being cyclic and so nilpotent, it lies in $F(G)$ by part 1. If $x \in F(G)$, then $\langle x \rangle$ is subnormal in the nilpotent group $F(G)$ by [[grp.nilpotent.subgroups-subnormal]], and $F(G)$ is normal in $G$; adding $G$ at the end of the chain shows that $\langle x \rangle$ is subnormal in $G$. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-subgroup]], [[grp.homs.characteristic-in-normal]], [[grp.nilpotent.closure-properties]], [[grp.nilpotent.subgroups-subnormal]], [[grp.series.subnormal-subgroup]]. The techniques are [[tech.induct-on-subnormal-defect]] and [[tech.pass-through-a-characteristic-subgroup]].

*Packaging.* Part 1 by induction on the length of a subnormal chain, over all finite groups at once; parts 2 and 3 direct. No second proof with a different idea is given: for $N$ normal, part 2 can be proved without part 1 (the same two inclusions, with "characteristic in normal" in place of part 1), but for subnormal subgroups some induction along the chain is needed.

<!-- unit: kind=proof id=grp.nilpotent.frattini-in-fitting.proof-pull-back-through-phi of=grp.nilpotent.frattini-in-fitting check=attacked -->
**Proof (pull the Fitting subgroup of the quotient back).**

*Idea.* The image of $F(G)$ in any quotient is nilpotent and normal. For the reverse inclusion, the preimage $M$ of $F(G/N)$ has to be nilpotent; this holds when nilpotency lifts through $N$, which is the case for $N$ inside the Frattini subgroup and for $N$ inside the centre.

*Part 1.* The quotient map $G \to G/N$ sends $F(G)$ onto $F(G)N/N$. A homomorphic image of a nilpotent group is nilpotent ([[grp.nilpotent.closure-properties]]), and the image of a normal subgroup under a surjective homomorphism is normal. So $F(G)N/N$ is a nilpotent normal subgroup of $G/N$, and it lies in $F(G/N)$.

*Parts 2 and 3, first half.* If $N \le \Phi(G)$, then $N$ is a subgroup of the nilpotent group $\Phi(G)$ ([[grp.nilpotent.frattini-nilpotent]]), so $N$ is nilpotent; if $N \le Z(G)$, then $N$ is abelian. In both cases $N$ is a nilpotent normal subgroup, so $N \le F(G)$, and part 1 gives $F(G)/N \le F(G/N)$. Taking $N = \Phi(G)$, which is normal because it is characteristic, gives $\Phi(G) \le F(G)$.

*Parts 2 and 3, second half.* Let $M$ be the subgroup of $G$ containing $N$ with $M/N = F(G/N)$. It is normal in $G$ ([[grp.homs.correspondence]]). It is enough to show that $M$ is nilpotent, for then $M \le F(G)$ and $F(G/N) = M/N \le F(G)/N$.

If $N \le Z(G)$: then $N \le Z(M)$, and $M/N$ is nilpotent, so $M$ is nilpotent by part 1 of [[grp.nilpotent.central-quotient-criterion]].

If $N \le \Phi(G)$: write $\Phi = \Phi(G)$. By [[grp.homs.second-isomorphism]], $M\Phi/\Phi \cong M/(M \cap \Phi)$. Since $N \le M \cap \Phi$, the map $M/N \to M/(M \cap \Phi)$, $mN \mapsto m(M \cap \Phi)$, is a well-defined surjective homomorphism, so $M/(M \cap \Phi)$ is a homomorphic image of the nilpotent group $M/N$ and is nilpotent. Thus $M\Phi$ is a normal subgroup of $G$ that contains $\Phi$ and has $M\Phi/\Phi$ nilpotent. By [[grp.nilpotent.nilpotent-modulo-frattini]], $M\Phi$ is nilpotent, and so is its subgroup $M$. $\blacksquare$

*Uses.* [[grp.nilpotent.closure-properties]], [[grp.nilpotent.frattini-nilpotent]], [[grp.nilpotent.nilpotent-modulo-frattini]], [[grp.nilpotent.central-quotient-criterion]], [[grp.homs.correspondence]], [[grp.homs.second-isomorphism]], [[grp.nilpotent.fitting-subgroup]]. The technique is [[tech.lift-from-a-quotient]].

*Packaging.* Direct, two inclusions. The two cases have one idea: a normal subgroup $N$ through which nilpotency lifts. They differ in the theorem that does the lifting.

<!-- unit: kind=proof id=grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f of=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Proof A of the theorem on chief factors (meet the centre of $F$).**

*Idea.* A minimal normal subgroup $N$ either misses $F = F(G)$, and then commutators of $N$ with $F$ are trapped in $N \cap F = 1$, or lies in $F$, and then it meets $Z(F)$ in a non-trivial normal subgroup of $G$, which must be all of $N$.

*Part 1.* Write $F = F(G)$. The subgroup $N \cap F$ is normal in $G$ and lies in $N$, so by minimality of $N$ it is $1$ or $N$.

If $N \cap F = 1$: by part 1 of [[grp.nilpotent.commutator-of-normal-products]], $[N, F] \le N \cap F = 1$.

If $N \cap F = N$, that is $N \le F$: then $N$ is a non-trivial normal subgroup of the nilpotent group $F$, so $N \cap Z(F) \ne 1$ by [[grp.nilpotent.normal-meets-centre]]. The centre $Z(F)$ is characteristic in $F$ ([[grp.nilpotent.series-terms-characteristic]], since $Z(F) = Z_1(F)$) and $F$ is normal in $G$, so $Z(F)$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). Hence $N \cap Z(F)$ is a non-trivial normal subgroup of $G$ inside $N$, and by minimality it is $N$. So $N \le Z(F)$, and $[N, F] = 1$.

In both cases $[N, F] = 1$, which by part 4 of [[grp.nilpotent.commutator-subgroup-basics]] says that $N$ and $F$ commute elementwise. If $N \le F$, this says $N \le Z(F)$.

*Part 2.* Let $H/K$ be a chief factor of $G$: $K < H$ are normal subgroups of $G$ with no normal subgroup of $G$ strictly between them. By [[grp.homs.correspondence]], $H/K$ is a minimal normal subgroup of $G/K$. By part 1 applied to the group $G/K$, $[H/K, F(G/K)] = 1$. By part 1 of [[grp.nilpotent.frattini-in-fitting]], $F(G)K/K \le F(G/K)$, so the images of $H$ and of $F(G)$ in $G/K$ commute elementwise, which says $[H, F(G)] \le K$ (part 5 of [[grp.nilpotent.commutator-subgroup-basics]]).

*Part 3.* Let $1 = H_0 < H_1 < \dots < H_n = G$ be a chief series of $G$; a finite group has one ([[grp.series.chief-series]]). Put

$$C = \bigcap_{i=1}^{n} C_G(H_i/H_{i-1}) ,$$

a normal subgroup of $G$, being an intersection of normal subgroups. By part 2, $F(G) \le C$. To see that $C$ is nilpotent, consider the chain

$$1 = C \cap H_0 \le C \cap H_1 \le \dots \le C \cap H_n = C .$$

For $1 \le i \le n$, $[C \cap H_i, C] \le [H_i, C] \le H_{i-1}$ because $C \le C_G(H_i/H_{i-1})$, and $[C \cap H_i, C] \le C$ because $C$ is a subgroup. So $[C \cap H_i, C] \le C \cap H_{i-1}$: the chain is a central series of $C$ ([[grp.nilpotent.central-series-definition]]), and $C$ is nilpotent ([[grp.nilpotent.nilpotent-group]]). Being nilpotent and normal, $C \le F(G)$. Hence $C = F(G)$.

Finally, the intersection $C'$ of $C_G(H/K)$ over all chief factors of $G$ contains $F(G)$ by part 2, and is contained in $C$, because the factors of the chosen chief series are among all the chief factors. So $C' = F(G)$ too. $\blacksquare$

*Uses.* [[grp.nilpotent.commutator-of-normal-products]], [[grp.nilpotent.normal-meets-centre]], [[grp.nilpotent.series-terms-characteristic]], [[grp.homs.characteristic-in-normal]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.homs.correspondence]], [[grp.nilpotent.frattini-in-fitting]], [[grp.series.chief-series]], [[grp.nilpotent.central-series-definition]], [[grp.nilpotent.fitting-subgroup]]. The techniques are [[tech.meet-with-the-centre]] in part 1 and [[tech.restrict-and-project-a-series]] in part 3.

*Packaging.* Part 1 by two cases; part 2 by passing to $G/K$; part 3 by two inclusions.

<!-- unit: kind=proof id=grp.nilpotent.fitting-centralises-chief-factors.proof-commute-down-with-f of=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Proof B of part 1 of the theorem on chief factors (commute $N$ down with $F$).**

*Idea.* $[N, F]$ is a normal subgroup of $G$ inside $N$, so it is $1$ or $N$. If it were $N$, then $N = [N, F] = [N, F, F] = \cdots$ would lie in every term of the lower central series of $F$.

Write $F = F(G)$. By part 1 of [[grp.nilpotent.commutator-of-normal-products]], $[N, F]$ is a normal subgroup of $G$ and $[N, F] \le N \cap F$. By minimality of $N$, $[N, F] = 1$ or $[N, F] = N$.

Suppose $[N, F] = N$. Then $N \le N \cap F$, so $N \le F = \gamma_1(F)$. If $N \le \gamma_k(F)$ for some $k \ge 1$, then $N = [N, F] \le [\gamma_k(F), F] = \gamma_{k+1}(F)$. By induction $N \le \gamma_k(F)$ for every $k \ge 1$. But $F$ is nilpotent, so $\gamma_k(F) = 1$ for some $k$, and then $N = 1$, which contradicts the definition of a minimal normal subgroup. So $[N, F] = 1$. $\blacksquare$

*Uses.* [[grp.nilpotent.commutator-of-normal-products]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.fitting-subgroup]]. The technique is [[tech.commute-down-a-normal-subgroup]].

*Packaging.* Contradiction, with an induction along the lower central series of $F$.

**Comparing the two proofs of part 1.** Proof A works from the bottom of $F$: it uses the centre, through the theorem that a normal subgroup of a nilpotent group meets the centre, and needs that $Z(F)$ is normal in $G$. Proof B works from the top of $F$: it uses the lower central series and no theorem beyond the rule $[N, F] \le N \cap F$. The two are the two proofs of [[grp.nilpotent.normal-meets-centre]] itself, carried out with $F$ acting on $N$. Proof B shows more with no extra work: it never uses that $F$ is the whole Fitting subgroup, so a minimal normal subgroup of $G$ is centralised by every nilpotent normal subgroup, and the same argument shows that a minimal normal subgroup $N$ satisfies $[N, L] = 1$ for every normal subgroup $L$ of $G$ with $[N, L, \dots, L] = 1$ for some number of entries $L$.

<!-- unit: kind=proof id=grp.nilpotent.fitting-nontrivial-in-solvable.proof-abelian-normal-subgroups-lie-in-f of=grp.nilpotent.fitting-nontrivial-in-solvable check=attacked -->
**Proof (abelian normal subgroups lie in $F(G)$, and $Z(F(G))$ is one of them).**

*Idea.* $F(G)$ contains every abelian normal subgroup, and if $F(G) \ne 1$ its centre is a non-trivial abelian normal subgroup. In a solvable group the minimal normal subgroups are abelian.

*Part 1.* Call the three conditions (i) $F(G) = 1$, (ii) $G$ has no abelian normal subgroup other than $1$, (iii) every minimal normal subgroup of $G$ is non-abelian.

(i) implies (ii): an abelian normal subgroup lies in $F(G)$ by part 2 of [[grp.nilpotent.fitting-subgroup]].

(ii) implies (i): $Z(F(G))$ is abelian, and it is normal in $G$ because it is characteristic in the normal subgroup $F(G)$ ([[grp.homs.characteristic-in-normal]]). By (ii), $Z(F(G)) = 1$. A non-trivial nilpotent group has a non-trivial centre (part 1 of [[grp.nilpotent.normal-meets-centre]]), so $F(G) = 1$.

(ii) implies (iii): a minimal normal subgroup is a normal subgroup other than $1$, so by (ii) it is not abelian.

(iii) implies (ii): let $A \ne 1$ be an abelian normal subgroup. Among the normal subgroups of $G$ that lie in $A$ and are not $1$, choose one of least order, $N$. A normal subgroup of $G$ strictly inside $N$ and other than $1$ would be a smaller choice, so $N$ is a minimal normal subgroup of $G$, and it is abelian, against (iii).

*Part 2.* Let $G \ne 1$ be solvable and $N$ a minimal normal subgroup. By [[grp.solvable.minimal-normal-elementary-abelian]], $N$ is abelian. So $N \le F(G)$ by part 2 of [[grp.nilpotent.fitting-subgroup]], and then $N \le Z(F(G))$ by part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]]. A finite group $G \ne 1$ has a minimal normal subgroup (a normal subgroup of least order among those other than $1$), so $F(G) \ne 1$. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-subgroup]], [[grp.homs.characteristic-in-normal]], [[grp.nilpotent.normal-meets-centre]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.nilpotent.fitting-centralises-chief-factors]], [[grp.series.minimal-normal-subgroup]]. The techniques are [[tech.pass-through-a-characteristic-subgroup]] and [[tech.choose-an-extremal-object]].

*Packaging.* Direct; part 1 as a cycle of implications. There is one idea here and no second proof.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-fitting-subgroups-of-ten-groups check=attacked,script -->
**Example (the Fitting subgroups of ten groups).** In each case a nilpotent normal subgroup is exhibited and then shown to be the largest.

- $S_3$: $F = A_3$. The normal subgroups are $1$, $A_3$, $S_3$, and $S_3$ is not nilpotent because $Z(S_3) = 1$. The quotient $S_3/F$ is $C_2$.
- $D_n$ for $n \ge 3$: $F = \langle r \rangle$ if $n$ is not a power of $2$, and $F = D_n$ if it is. The cyclic subgroup $\langle r \rangle$ has index $2$, so it is normal and $F$ is $\langle r \rangle$ or $D_n$; and $D_n$ is nilpotent exactly when $n$ is a power of $2$ ([[grp.nilpotent.dihedral-nilpotent]]).
- $A_4$: $F = V_4$. The normal subgroups are $1$, $V_4$, $A_4$, and $Z(A_4) = 1$. The quotient is $C_3$.
- $S_4$: $F = V_4$, by the first case of the pair. The quotient $S_4/V_4$ has order $6$ and is isomorphic to $S_3$.
- $SL_2(\mathbb{F}_3)$, of order $24$: $F = Q$, the normal Sylow $2$-subgroup, which is isomorphic to $Q_8$ ([[grp.zoo.sl2-f3]]). Its index is $3$, so $F$ is $Q$ or the whole group; and the group is not nilpotent, because the subgroups of order $3$ generated by $\left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right)$ and by $\left(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\right)$ are two different Sylow $3$-subgroups. The quotient is $C_3$.
- $GL_2(\mathbb{F}_3)$, of order $48$: $F$ is the same subgroup $Q$, and the quotient is $S_3$ (Exercise 15).
- The group $F_{20}$ of the maps $x \mapsto ax + b$ on $\mathbb{F}_5$ with $a \ne 0$ ([[grp.zoo.f20]]): $F$ is the subgroup $T$ of the five translations $x \mapsto x + b$, and the quotient is $C_4$ (Exercise 1).
- $S_3 \times S_3$: $F = A_3 \times A_3$, of order $9$, with quotient $V_4$ (Exercises 1 and 5).
- $A_5$ and $S_5$: $F = 1$ ([[grp.nilpotent.eg-trivial-fitting-subgroup-in-a5-and-s5]]).

In every case $|F(G)|$ is the product of the orders of the $p$-cores, as [[grp.nilpotent.fitting-as-product-of-p-cores]] says; for $S_4$ this is worked out next.

<!-- unit: kind=example id=grp.nilpotent.eg-p-cores-of-s4 check=attacked,script -->
**Example (the $p$-cores of $S_4$ as intersections of Sylow subgroups).** $S_4$ has three Sylow $2$-subgroups, of order $8$. Each is the group of permutations that preserve one of the three ways of splitting $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs:

$$\begin{aligned}
P_1 &= V_4 \cup \lbrace (1\,3),\ (2\,4),\ (1\,2\,3\,4),\ (1\,4\,3\,2) \rbrace , \\
P_2 &= V_4 \cup \lbrace (1\,2),\ (3\,4),\ (1\,3\,2\,4),\ (1\,4\,2\,3) \rbrace , \\
P_3 &= V_4 \cup \lbrace (1\,4),\ (2\,3),\ (1\,2\,4\,3),\ (1\,3\,4\,2) \rbrace .
\end{aligned}$$

Their intersection is $V_4$, so $O_2(S_4) = V_4$ by [[grp.nilpotent.p-core-is-intersection-of-sylows]]. The four Sylow $3$-subgroups $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$, $\langle (2\,3\,4) \rangle$ meet in $1$, so $O_3(S_4) = 1$. Hence $F(S_4) = O_2(S_4) \times O_3(S_4) = V_4$, in agreement with the list of normal subgroups. This is the practical way to compute a Fitting subgroup: one prime at a time.

<!-- unit: kind=example id=grp.nilpotent.eg-class-bound-attained-in-d4-and-d8 check=attacked,script -->
**Example (the bound $c + d$ is attained).** In $D_4 = \langle r, s \rangle$, of order $8$, put $H = \langle r \rangle$ and $K = \langle s, r^2 \rangle = \lbrace e, r^2, s, r^2 s \rbrace$. Both have index $2$, so both are normal; $H$ is cyclic and $K \cong V_4$, so both are abelian, of class $1$. Their product contains $r$ and $s$, so $HK = D_4$, which has class $2 = 1 + 1$. In $D_8$, of order $16$, the subgroups $H = \langle r \rangle$ and $K = \langle r^2, s \rangle \cong D_4$ are normal of classes $1$ and $2$, and $HK = D_8$ has class $3 = 1 + 2$ (Exercise 2). So the bound of [[grp.nilpotent.fitting-theorem]] is attained for $(c, d) = (1, 1)$ and $(1, 2)$. This lesson does not settle for which pairs $(c, d)$ it is attained.

<!-- unit: kind=example id=grp.nilpotent.eg-fitting-series-of-s4 check=attacked,script -->
**Example (the Fitting series of $S_4$).** $F_1(S_4) = V_4$. The quotient $S_4/V_4 \cong S_3$ has Fitting subgroup of order $3$, and the subgroup of $S_4$ of order $12$ containing $V_4$ is $A_4$, so $F_2(S_4) = A_4$. The quotient $S_4/A_4$ has order $2$ and is its own Fitting subgroup, so $F_3(S_4) = S_4$. The Fitting series is

$$1 < V_4 < A_4 < S_4 ,$$

and $S_4$ has Fitting length $3$ ([[grp.nilpotent.fitting-series]]). The factors $V_4$, $C_3$, $C_2$ are nilpotent, as the factors of a Fitting series always are. Here the Fitting series is also the derived series read upwards; in general the two differ, since the factors of a Fitting series need not be abelian ($F(SL_2(\mathbb{F}_3)) = Q_8$).

<!-- unit: kind=example id=grp.nilpotent.eg-trivial-fitting-subgroup-in-a5-and-s5 check=attacked,script -->
**Non-example (a trivial Fitting subgroup).** $A_5$ is simple ([[grp.permutations.an-simple]]), so its normal subgroups are $1$ and $A_5$, and $A_5$ is not nilpotent because its centre, a normal subgroup other than $A_5$, is trivial. So $F(A_5) = 1$. The normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]); $A_5$ is not nilpotent, and so neither is $S_5$, which contains it. So $F(S_5) = 1$. Every $p$-core of these groups is trivial, and their Fitting series never leaves $1$. Consistently with [[grp.nilpotent.fitting-nontrivial-in-solvable]], the only minimal normal subgroup of each is $A_5$, which is not abelian, and neither group is solvable.

<!-- unit: kind=false-statement id=grp.nilpotent.false-product-of-nilpotent-subgroups check=attacked,script -->
**False statement (products of nilpotent subgroups).** *"If $H$ and $K$ are nilpotent subgroups of $G$ and $HK$ is a subgroup, then $HK$ is nilpotent. At least this holds when $H$ is normal in $G$."*

*Why it is tempting.* Fitting's theorem has this shape, and when one factor is normal the product is automatically a subgroup, so the second hypothesis of normality looks like a convenience.

*Witness.* In $S_3$ take $H = A_3$ and $K = \langle (1\,2) \rangle$. Both are cyclic, $H$ is normal, and $HK = S_3$, which is not nilpotent. So a group generated by two nilpotent subgroups, one of them normal, need not be nilpotent.

*Where the tempting argument fails.* In Step 3 of Proof A, a commutator subgroup with $m$ entries $K$ is placed in $\gamma_m(K)$. That step uses that $\gamma_m(K)$ is normal in $G$, so that commutating with $H$ does not leave it. Here $[K, H] = A_3$, which is not inside $K = \gamma_1(K)$. Step 2 fails as well: the rule $[HK, L] = [H, L][K, L]$ is stated for normal subgroups.

<!-- unit: kind=false-statement id=grp.nilpotent.false-product-of-abelian-normal-is-abelian check=attacked,script -->
**False statement (products of abelian normal subgroups).** *"The product of two abelian normal subgroups is abelian."*

*Why it is tempting.* For a direct product the class is the maximum of the classes ([[grp.nilpotent.closure-properties]]), and one might expect the same of a product of normal subgroups.

*Witness.* $D_4 = \langle r \rangle \langle s, r^2 \rangle$, as in [[grp.nilpotent.eg-class-bound-attained-in-d4-and-d8]]. Also $Q_8 = \langle i \rangle \langle j \rangle$: both factors are cyclic of order $4$ and of index $2$, hence normal, and $Q_8$ is not abelian.

*Where the tempting argument fails.* An element of $H$ and an element of $K$ need not commute. Their commutator lies in $H \cap K$, by part 1 of [[grp.nilpotent.commutator-of-normal-products]]; it is forced to be $e$ only when $H \cap K = 1$, the case of a direct product. In $D_4$, $H \cap K = \langle r^2 \rangle$ and $[r, s] = r^{-1} s^{-1} r s = r^{-2} = r^2$. What is true is that $HK$ has class at most $2$, and that $[H, K] \le H \cap K \le Z(HK)$: an element of $H \cap K$ commutes with $H$ and with $K$, because both are abelian.

*No smaller witness.* If $A$ and $B$ are abelian normal subgroups and $AB$ is not abelian, then $AB$ is a non-abelian nilpotent group, and its order is at least $8$: the only non-abelian group of order less than $8$ is $S_3$, which is not nilpotent.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-in-infinite-groups check=attacked -->
**False statement (infinite groups).** *"In any group, the nilpotent normal subgroups generate a nilpotent subgroup."*

*Why it is tempting.* It is true for finite groups, and Fitting's theorem itself needs no finiteness.

*Witness.* Let $W$ be the direct sum of the groups $D_{2^k}$ for $k = 1, 2, 3, \dots$: the sequences $(g_1, g_2, \dots)$ with $g_k \in D_{2^k}$ and $g_k = e$ for all but finitely many $k$, multiplied entry by entry ([[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]]). Each summand $D_{2^k}$, placed in the $k$-th entry, is a normal subgroup of $W$ and is nilpotent of class $k$ ([[grp.nilpotent.dihedral-nilpotent]]). These subgroups generate $W$. But $W$ is not nilpotent: a nilpotent group of class $c$ has no subgroup of class $c + 1$ ([[grp.nilpotent.closure-properties]]). So $W$ has no largest nilpotent normal subgroup: one would contain every summand, and so be $W$.

*Where the tempting argument fails.* Fitting's theorem gives the bound $c_1 + \dots + c_k$ for a product of $k$ nilpotent normal subgroups, and Proof A of [[grp.nilpotent.fitting-subgroup]] chooses a nilpotent normal subgroup of largest order. In $W$ every finite product of the summands is nilpotent, but there is no largest one, and the bound grows without limit. This unit is not marked `script`: the script can only confirm that $D_{2^k}$ has class $k$ for $k \le 5$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-of-quotient check=attacked,script -->
**False statement (the Fitting subgroup of a quotient).** *"$F(G/N) = F(G)N/N$ for every normal subgroup $N$ of a finite group $G$."*

*Why it is tempting.* The inclusion $F(G)N/N \le F(G/N)$ always holds, and equality holds for $N \le \Phi(G)$ and for $N \le Z(G)$ ([[grp.nilpotent.frattini-in-fitting]]).

*Witness.* $G = S_3$ and $N = A_3$. Here $F(G) = A_3 = N$, so $F(G)N/N$ is trivial, while $G/N \cong C_2$ is nilpotent and $F(G/N) = G/N$. Any group $G \ne F(G)$ with $N = F(G)$ and $F(G/N) \ne 1$ is a witness; by [[grp.nilpotent.fitting-nontrivial-in-solvable]], every finite solvable group that is not nilpotent is one.

*Where the tempting argument fails.* The reverse inclusion needs the preimage $M$ of $F(G/N)$ to be nilpotent. An extension of a nilpotent group by a nilpotent group need not be nilpotent: here $M = S_3$, with $N = A_3$ and $M/N \cong C_2$ both nilpotent.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-monotone check=attacked,script -->
**False statement (subgroups).** *"If $H \le G$ then $F(H) \le F(G)$."*

*Why it is tempting.* It holds for normal and for subnormal subgroups $H$, where even $F(H) = H \cap F(G)$ ([[grp.nilpotent.fitting-contains-subnormal-nilpotent]]).

*Witness.* $H = \langle (1\,2) \rangle$ in $G = S_3$: $F(H) = H$, which is not inside $F(S_3) = A_3$. Any nilpotent subgroup that is not inside $F(G)$ is a witness, for instance a Sylow $2$-subgroup of $S_4$.

*Where the tempting argument fails.* For $N$ normal, $F(N)$ is normal in $G$ because it is characteristic in $N$. For an arbitrary subgroup $H$, $F(H)$ need not be normal, or even subnormal, in $G$: $\langle (1\,2) \rangle$ is not subnormal in $S_3$: it is not normal in $S_3$, and no subgroup lies strictly between it and $S_3$, because its index is the prime $3$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-quotient-is-nilpotent check=attacked,script -->
**False statement (the quotient by the Fitting subgroup).** *"If $G$ is a finite solvable group then $G/F(G)$ is nilpotent."*

*Why it is tempting.* It holds for every solvable group of order less than $24$, among them $S_3$, $A_4$, the dihedral groups and $F_{20}$.

*Witness.* $G = S_4$: $F(G) = V_4$ and $G/F(G) \cong S_3$, which is not nilpotent. In the terms of [[grp.nilpotent.fitting-series]], the statement says that every solvable group has Fitting length at most $2$, and $S_4$ has Fitting length $3$.

*Where the tempting argument fails.* There is no argument to repair: $F(G)$ is the largest nilpotent normal subgroup of $G$, and this says nothing about how far the quotient is from nilpotent.

*No smaller witness.* Let $G$ be solvable with $|G| < 24$ and $G/F(G)$ not nilpotent. Write $F = F(G)$. Then $F \ne 1$ by [[grp.nilpotent.fitting-nontrivial-in-solvable]], so $|G/F| \le 11$. Groups of prime power order, and the trivial group, are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), so $|G/F|$ is $6$ or $10$; write it as $2q$ with $q \in \lbrace 3, 5 \rbrace$. Then $|F| \le 3$.

If $|F| = 2$: a normal subgroup of order $2$ is central, since conjugation fixes its only element other than $e$. The group $G/F$ of order $2q$ has an element of order $q$ ([[grp.actions.cauchy]]), which generates a subgroup of index $2$, hence a normal one. Its preimage $M$ in $G$ is normal of order $2q$, with $F \le Z(M)$ and $M/F$ cyclic. So $M/Z(M)$, a quotient of $M/F$, is cyclic, and $M$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). Then $M$ is an abelian normal subgroup of order $2q > 2$, which must lie in $F$. This is a contradiction.

If $|F| = 3$: then $|G/F| = 6$ and $|G| = 18$. A Sylow $3$-subgroup of $G$ has order $9$ and index $2$, so it is normal, and it is nilpotent. So $|F| \ge 9$, a contradiction.

## Exercises

All groups in Exercises 1 to 15 and 17 are finite.

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each group $G$ find $O_p(G)$ for every prime $p$ dividing $|G|$, then $F(G)$ and the order of $G/F(G)$.

(a) $G = A_4$.
(b) $G = D_9$, of order $18$.
(c) $G = F_{20}$, the group of the maps $x \mapsto ax + b$ from $\mathbb{F}_5$ to itself, with $a, b \in \mathbb{F}_5$ and $a \ne 0$, under composition.
(d) $G = S_3 \times S_3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $O_2 = V_4$, $O_3 = 1$, $F = V_4$, $|G/F| = 3$. (b) $O_3 = \langle r \rangle$, $O_2 = 1$, $F = \langle r \rangle$, $|G/F| = 2$. (c) $O_5 = T$, the translations; $O_2 = 1$; $F = T$; $|G/F| = 4$. (d) $O_3 = A_3 \times A_3$, $O_2 = 1$, $F = A_3 \times A_3$, $|G/F| = 4$.

In each case $F(G)$ is the product of the $p$-cores ([[grp.nilpotent.fitting-as-product-of-p-cores]]), and a $p$-core is the intersection of the Sylow $p$-subgroups; it is a Sylow $p$-subgroup when that subgroup is normal ([[grp.nilpotent.p-core-is-intersection-of-sylows]]).

(a) $V_4$ is a normal subgroup of order $4$, the full power of $2$ in $12$, so $O_2(A_4) = V_4$. The Sylow $3$-subgroups $\langle (1\,2\,3) \rangle$ and $\langle (1\,2\,4) \rangle$ are different subgroups of order $3$, so they meet in $1$, and $O_3(A_4) = 1$.

(b) $\langle r \rangle$ has order $9$ and index $2$, so it is a normal Sylow $3$-subgroup and $O_3(D_9) = \langle r \rangle$. The Sylow $2$-subgroups $\langle s \rangle$ and $\langle rs \rangle$ have order $2$ and are different, so $O_2(D_9) = 1$.

(c) The map sending $x \mapsto ax + b$ to $a$ is a homomorphism from $G$ onto the multiplicative group of $\mathbb{F}_5$, of order $4$; its kernel is the subgroup $T$ of the five translations. So $T$ is a normal Sylow $5$-subgroup and $O_5(G) = T$. The subgroups $O_2(G)$ and $T$ are normal and of coprime orders, so they meet in $1$ and commute elementwise ([[grp.products.normal-trivial-intersection-commute]]). If $x \mapsto ax + b$ commutes with $x \mapsto x + 1$, then $a(x + 1) + b = (ax + b) + 1$ for all $x$, so $a = 1$. Hence only translations commute with $T$, and $O_2(G) \le T \cap O_2(G) = 1$.

(d) $A_3 \times A_3$ has order $9$, the full power of $3$ in $36$, and it is normal, so it is $O_3(G)$. The subgroups $\langle (1\,2) \rangle \times \langle (1\,2) \rangle$ and $\langle (1\,3) \rangle \times \langle (1\,3) \rangle$ have order $4$, so they are Sylow $2$-subgroups, and they meet in $1$. So $O_2(G) = 1$.

**Techniques.** [[tech.argue-one-prime-at-a-time]]: the Fitting subgroup is found prime by prime, each $p$-core from the Sylow $p$-subgroups.

**Where else.** The decomposition of a finite nilpotent group into its Sylow subgroups, [[grp.nilpotent.direct-product-of-sylows]]; the splitting of subgroups and quotients over the primes, [[grp.nilpotent.subgroups-split-over-primes]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $D_8 = \langle r, s \rangle$, of order $16$, let $H = \langle r \rangle$ and $K = \langle r^2, s \rangle$.

(a) Find the classes of $H$, of $K$ and of $HK$.
(b) Give two nilpotent normal subgroups $A \ne 1$ and $B \ne 1$ of $D_8$ for which the class of $AB$ is smaller than the sum of the classes of $A$ and $B$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $2$ and $3$. (b) For instance $A = \langle r^4 \rangle$ and $B = \langle r \rangle$, with $AB = \langle r \rangle$ of class $1 < 1 + 1$.

(a) $H$ is cyclic of order $8$, so abelian and not trivial: class $1$. The subgroup $K$ consists of the eight elements $r^{2i}$ and $r^{2i}s$. It is generated by $\rho = r^2$, of order $4$, and $s$, of order $2$, with $s\rho s^{-1} = \rho^{-1}$, so $K \cong D_4$, which has class $2$ ([[grp.nilpotent.dihedral-nilpotent]], with $4 = 2^2$). Both $H$ and $K$ have index $2$, so they are normal. $HK$ contains $r$ and $s$, so $HK = D_8$, which has class $3$ by the same theorem, with $8 = 2^3$. So the bound $c + d = 1 + 2$ of [[grp.nilpotent.fitting-theorem]] is attained.

(b) $\langle r^4 \rangle$ and $\langle r \rangle$ are normal: every subgroup of $\langle r \rangle$ is mapped to itself by $r$ and by $s$, which inverts its elements. Both are abelian and non-trivial, of class $1$, and their product is $\langle r \rangle$, of class $1$. Another answer: $A = B = D_8$, where the product has class $3 < 6$.

**Techniques.** None from the registry. The classes are read off the theorem on dihedral groups.

**Where else.** The lower central series of $D_{2^k}$ in [[grp.nilpotent.dihedral-nilpotent]]; the two abelian normal subgroups of $D_4$ in [[grp.nilpotent.eg-class-bound-attained-in-d4-and-d8]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness.

(a) $F(G/F(G)) = 1$ for every finite group $G$.
(b) $F(H) = H \cap F(G)$ for every subgroup $H$ of a finite group $G$.
(c) $H \cap F(G) \le F(H)$ for every subgroup $H$ of a finite group $G$.
(d) If $H$ and $K$ are nilpotent subgroups of a finite group $G$, both subnormal in $G$, then $\langle H, K \rangle$ is nilpotent.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) True.

(a) $G = S_3$: $F(G) = A_3$ and $G/F(G) \cong C_2$, which is nilpotent, so $F(G/F(G)) = G/F(G) \ne 1$.

(b) $G = S_3$ and $H = \langle (1\,2) \rangle$: $F(H) = H$ and $H \cap F(G) = H \cap A_3 = 1$.

(c) $F(G)$ is normal in $G$, so $H \cap F(G)$ is normal in $H$: for $h \in H$, conjugation by $h$ maps $H$ to itself and $F(G)$ to itself. It is a subgroup of the nilpotent group $F(G)$, so it is nilpotent ([[grp.nilpotent.closure-properties]]). A nilpotent normal subgroup of $H$ lies in $F(H)$ ([[grp.nilpotent.fitting-subgroup]]).

(d) By part 1 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], $H \le F(G)$ and $K \le F(G)$. So $\langle H, K \rangle$ is a subgroup of the nilpotent group $F(G)$, and is nilpotent.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (b): $S_3$ is the smallest group that is not nilpotent, and it settles both.

**Where else.** $S_3$ as the witness in [[grp.nilpotent.false-fitting-of-quotient]] and [[grp.nilpotent.false-fitting-monotone]]; the smallest witnesses collected in [[grp.nilpotent.false-extension-closed]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find $F(S_n)$ and $F(A_n)$ for every $n \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** $F(S_1) = 1$, $F(S_2) = S_2$, $F(S_3) = A_3$, $F(S_4) = V_4$, and $F(S_n) = 1$ for $n \ge 5$. $F(A_n) = A_n$ for $n \le 3$, $F(A_4) = V_4$, and $F(A_n) = 1$ for $n \ge 5$.

*The symmetric groups.* $S_1$ and $S_2$ are abelian, so each is its own Fitting subgroup. $F(S_3) = A_3$ and $F(S_4) = V_4$ were found in [[grp.nilpotent.eg-fitting-subgroups-of-ten-groups]] and in the pair. Let $n \ge 5$. The normal subgroups of $S_n$ are $1$, $A_n$ and $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]). $A_n$ is simple and not abelian ([[grp.permutations.an-simple]]), so its centre, a normal subgroup other than $A_n$, is trivial; a non-trivial nilpotent group has a non-trivial centre ([[grp.nilpotent.normal-meets-centre]]), so $A_n$ is not nilpotent, and $S_n$, which contains it, is not nilpotent either ([[grp.nilpotent.closure-properties]]). The only nilpotent normal subgroup of $S_n$ is $1$.

*The alternating groups.* $A_n$ is normal in $S_n$, so $F(A_n) = A_n \cap F(S_n)$ by part 2 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]]. This gives $A_1 \cap 1 = 1 = A_1$, $A_2 \cap S_2 = 1 = A_2$, $A_3 \cap A_3 = A_3$, $A_4 \cap V_4 = V_4$, and $1$ for $n \ge 5$.

**Techniques.** None from the registry. The answer is read off the list of normal subgroups of $S_n$, and passed to $A_n$ by the theorem on normal subgroups.

**Where else.** The same list decides which $S_n$ are solvable, [[grp.solvable.sn-not-solvable]]; the composition series of $S_n$ in [[grp.series.composition-series]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ and $H$ be finite groups. Prove that $F(G \times H) = F(G) \times F(H)$.

<details>
<summary>Solution</summary>

Write $F = F(G \times H)$, and let $\pi_1 \colon G \times H \to G$ and $\pi_2 \colon G \times H \to H$ be the projections, which are surjective homomorphisms.

$F(G) \times F(H) \le F$: the group $F(G) \times F(H)$ is nilpotent, as a direct product of two nilpotent groups (part 3 of [[grp.nilpotent.closure-properties]]). It is normal in $G \times H$, since conjugation in a direct product is done entry by entry and $F(G)$, $F(H)$ are normal in $G$, $H$. So it lies in $F$ ([[grp.nilpotent.fitting-subgroup]]).

$F \le F(G) \times F(H)$: the image $\pi_1(F)$ is nilpotent, as a homomorphic image of the nilpotent group $F$, and it is normal in $G$, as the image of a normal subgroup under a surjective homomorphism. So $\pi_1(F) \le F(G)$. Likewise $\pi_2(F) \le F(H)$. An element $(g, h) \in F$ has $g = \pi_1(g, h) \in F(G)$ and $h = \pi_2(g, h) \in F(H)$, so $(g, h) \in F(G) \times F(H)$.

*Check.* For $S_3 \times S_3$ this gives $A_3 \times A_3$, as in Exercise 1(d).

**Techniques.** [[tech.project-onto-a-factor]]: a subgroup of a direct product is caught between the product of its intersections with the factors and the product of its projections.

**Where else.** The centre and the terms of the central series of a product, [[grp.nilpotent.series-of-products]]; the Frattini subgroup of a product, [[grp.nilpotent.frattini-of-product]]; subgroups of a product in general, [[grp.products.goursat]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ be a finite group and $p$ a prime.

(a) Prove that $O_p\big(G/O_p(G)\big) = 1$.
(b) Prove that $O_p(N) = N \cap O_p(G)$ for every normal subgroup $N$ of $G$.

<details>
<summary>Solution</summary>

Both parts use [[grp.nilpotent.p-core-is-intersection-of-sylows]]: $O_p(G)$ is a normal $p$-subgroup, contains every normal $p$-subgroup, and is characteristic.

(a) Let $M$ be the subgroup of $G$ containing $O_p(G)$ with $M/O_p(G) = O_p(G/O_p(G))$. It is normal in $G$, because $M/O_p(G)$ is normal in $G/O_p(G)$ ([[grp.homs.correspondence]]). Its order is $|O_p(G)| \cdot |M/O_p(G)|$, a product of two powers of $p$. So $M$ is a normal $p$-subgroup of $G$, and $M \le O_p(G)$. Hence $M = O_p(G)$ and $M/O_p(G)$ is trivial.

(b) $N \cap O_p(G)$ is normal in $N$, because $O_p(G)$ is normal in $G$, and it is a $p$-subgroup. So $N \cap O_p(G) \le O_p(N)$. Conversely $O_p(N)$ is characteristic in $N$ and $N$ is normal in $G$, so $O_p(N)$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]). It is a normal $p$-subgroup of $G$, so $O_p(N) \le O_p(G)$, and $O_p(N) \le N$.

*Remark.* The Fitting subgroup behaves differently in (a): $F(G/F(G))$ is usually not trivial (Exercise 3(a)). An extension of a $p$-group by a $p$-group is a $p$-group, while an extension of a nilpotent group by a nilpotent group need not be nilpotent.

**Techniques.** [[tech.lift-from-a-quotient]] in (a): the $p$-core of the quotient is pulled back to a normal subgroup of $G$ whose order can be read off. [[tech.pass-through-a-characteristic-subgroup]] in (b).

**Where else.** The same pull-back with the centre gives $Z_{i+1}/Z_i = Z(G/Z_i)$ in [[grp.nilpotent.upper-central-series]], where the series does grow; the statement $F(N) = N \cap F(G)$ in [[grp.nilpotent.fitting-contains-subnormal-nilpotent]] is (b) for all primes at once.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.07 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 7.** Let $G$ be a finite group and $P$ a Sylow $p$-subgroup of $G$. The following proof that $P \cap F(G) = O_p(G)$ has one step missing. Supply it.

1. $O_p(G) \le P$, because $O_p(G)$ is the intersection of all the Sylow $p$-subgroups of $G$.
2. $O_p(G) \le F(G)$, because $O_p(G)$ is a nilpotent normal subgroup of $G$.
3. So $O_p(G) \le P \cap F(G)$.
4. (Missing.) Hence $P \cap F(G) \le O_p(G)$.
5. By 3 and 4, $P \cap F(G) = O_p(G)$.

<details>
<summary>Solution</summary>

**The missing step.** $P \cap F(G)$ is a subgroup of $P$, so it is a $p$-subgroup of $F(G)$. It lies in a Sylow $p$-subgroup of $F(G)$ ([[grp.sylow.containment]]). The group $F(G)$ has only one Sylow $p$-subgroup, and it is $O_p(G)$ ([[grp.nilpotent.fitting-as-product-of-p-cores]]).

So the Sylow $p$-subgroup of $F(G)$ can be read off from any one Sylow $p$-subgroup of $G$, without intersecting them all.

**Techniques.** None from the registry. The step applies the theorem on the product of the $p$-cores and the fact that a $p$-subgroup lies in a Sylow $p$-subgroup.

**Where else.** For $N$ normal in $G$ and $P$ a Sylow $p$-subgroup of $G$, $P \cap N$ is a Sylow $p$-subgroup of $N$, [[grp.sylow.sylow-of-normal-subgroup]]; this exercise is the case $N = F(G)$, where the answer does not depend on $P$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $H$ and $K$ be normal subgroups of a group $G$. For subgroups $X_1, \dots, X_n$, each equal to $H$ or to $K$, the subgroup $[X_1, \dots, X_n]$ is normal in $G$; take this as known. The lines below, put in the right order, prove by induction on $n$ the claim:

*if at least $m \ge 1$ of $X_1, \dots, X_n$ are equal to $H$, then $[X_1, \dots, X_n] \le \gamma_m(H)$.*

Two of the lines do not belong to the proof. The proof treats the case $X_n = K$ first, then the case $X_n = H$ with $m = 1$, then the case $X_n = H$ with $m \ge 2$. Give the order of the lines that belong.

- (A) Hence $[A, K] \le [\gamma_m(H), K] \le \gamma_m(H)$, the last step because $\gamma_m(H)$ is characteristic in the normal subgroup $H$, and so normal in $G$.
- (B) Suppose $X_n = H$ and $m \ge 2$. Then at least $m - 1 \ge 1$ of $X_1, \dots, X_{n-1}$ are $H$, so $A \le \gamma_{m-1}(H)$ by the induction hypothesis.
- (C) For $n = 1$ the only case is $X_1 = H$ and $m = 1$, and $H = \gamma_1(H)$.
- (D) Suppose $X_n = K$. Since $H$ and $K$ commute elementwise, $[A, K] = 1 \le \gamma_m(H)$.
- (E) Suppose $X_n = H$ and $m = 1$. Then $[A, H] \le H = \gamma_1(H)$, because $H$ is normal in $G$.
- (F) Hence $[A, H] \le [\gamma_{m-1}(H), H] = \gamma_m(H)$.
- (G) Let $n \ge 2$ and put $A = [X_1, \dots, X_{n-1}]$, so that $[X_1, \dots, X_n] = [A, X_n]$.
- (H) Suppose $X_n = K$. Then at least $m$ of $X_1, \dots, X_{n-1}$ are $H$, so $A \le \gamma_m(H)$ by the induction hypothesis.
- (I) Hence $[A, H] \le [\gamma_m(H), H] = \gamma_{m+1}(H) \le \gamma_m(H)$.

<details>
<summary>Solution</summary>

**Answer.** C, G, H, A, E, B, F. The lines D and I do not belong.

C is the base of the induction, and G sets up the inductive step. If the last entry is $K$, all the entries $H$ are among the first $n - 1$, so the induction hypothesis applies with the same $m$ (H), and the extra commutation with $K$ stays inside $\gamma_m(H)$ because that subgroup is normal in $G$ (A). If the last entry is $H$, it may be the only $H$, and then the induction hypothesis says nothing about $A$; this is why $m = 1$ is treated apart (E). For $m \ge 2$ the first $n - 1$ entries contain at least $m - 1$ entries $H$ (B), and commutating $\gamma_{m-1}(H)$ with $H$ gives $\gamma_m(H)$ by the definition of the lower central series (F).

Line D is false: nothing says that $H$ and $K$ commute elementwise; $[H, K]$ lies in $H \cap K$, which need not be trivial. Line I is a true statement when $A \le \gamma_m(H)$, but no line that belongs to the proof establishes $A \le \gamma_m(H)$ in a case where $X_n = H$: with $X_n = H$ one knows only that $m - 1$ of the earlier entries are $H$.

This is Step 3 of Proof A of [[grp.nilpotent.fitting-theorem]].

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] in line A: $\gamma_m(H)$ is normal in $G$ although it was defined inside $H$.

**Where else.** The centre of a normal subgroup in the proof of [[grp.nilpotent.fitting-centralises-chief-factors]]; the Sylow subgroups of a nilpotent normal subgroup in Proof B of [[grp.nilpotent.fitting-subgroup]]; [[grp.homs.characteristic-in-normal]] itself.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims to prove: *if $H$ and $K$ are nilpotent subgroups of a group $G$ and $H$ is normal in $G$, then $HK$ is nilpotent.* Exactly one step is wrong. Which one, and why?

1. Since $H$ is normal in $G$, the set $HK$ is a subgroup of $G$, and $H$ is normal in $HK$.
2. $HK/H \cong K/(H \cap K)$, which is nilpotent because it is a quotient of $K$.
3. Since $H$ is nilpotent, there is a chain $1 = H_0 \le H_1 \le \dots \le H_c = H$ with $[H_{i+1}, H] \le H_i$ for $0 \le i < c$.
4. Since $HK/H$ is nilpotent, it has a central series; taking preimages in $HK$ gives a chain $H = M_0 \le M_1 \le \dots \le M_d = HK$ with $[M_{j+1}, HK] \le M_j$ for $0 \le j < d$.
5. The chain $1 = H_0 \le \dots \le H_c = M_0 \le \dots \le M_d = HK$ is therefore a central series of $HK$.
6. A group with a central series is nilpotent, so $HK$ is nilpotent.

<details>
<summary>Solution</summary>

**Answer.** Step 5.

A central series of $HK$ needs $[H_{i+1}, HK] \le H_i$ for the lower part of the chain. Step 3 gives only $[H_{i+1}, H] \le H_i$: the terms $H_i$ are central modulo the previous term in $H$, not in $HK$. (They need not even be normal in $HK$.) The upper part of the chain is as required, by step 4.

Steps 1 to 4 and 6 are correct: 1 is [[grp.cosets.normal-intersection-and-product]] for a normal subgroup and a subgroup, 2 is [[grp.homs.second-isomorphism]] with [[grp.nilpotent.closure-properties]], 3 and 6 are the definition of a nilpotent group, and 4 is the correspondence between subgroups of $HK/H$ and subgroups of $HK$ containing $H$.

*A witness that the claim is false.* $G = S_3$, $H = A_3$, $K = \langle (1\,2) \rangle$. The chain of steps 3 to 5 is $1 \le A_3 \le S_3$, and $[A_3, S_3] = A_3$, which is not inside $1$.

*What the argument does prove.* If $H$ and $HK/H$ are nilpotent, then $HK$ has a chain of normal subgroups with nilpotent factors. That is all: nilpotency does not pass to extensions. In Fitting's theorem the normality of $K$ is what rescues the conclusion.

**Techniques.** [[tech.search-the-small-groups-first]]: the claim is tested on $S_3$ before the argument is read line by line, and the failing step is then found by evaluating each line in $S_3$.

**Where else.** The same chain $1 \le A_3 \le S_3$ in [[grp.nilpotent.eg-abelian-factors-not-central]] and in [[grp.nilpotent.false-extension-closed]]; the correct lifting statements [[grp.nilpotent.central-quotient-criterion]] and [[grp.nilpotent.nilpotent-modulo-frattini]], where the subgroup at the bottom is central or inside the Frattini subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $G$ be a finite group.

(a) Prove that the derived subgroup of $F(G)$ lies in $\Phi(G)$, and deduce that $F(G)/\Phi(G)$ is abelian.
(b) Deduce that if $\Phi(G) = 1$ then $F(G)$ is abelian.
(c) Find $F(G)/\Phi(G)$ for $G = SL_2(\mathbb{F}_3)$, given that $\Phi(G) = \lbrace I, -I \rbrace$ and that $F(G)$ is isomorphic to $Q_8$.

<details>
<summary>Solution</summary>

(a) Write $F = F(G)$. Since $F$ is nilpotent, $F' \le \Phi(F)$ ([[grp.nilpotent.wielandt-derived-in-frattini]]). Since $F$ is normal in $G$, $\Phi(F) \le \Phi(G)$ ([[grp.nilpotent.frattini-of-normal-subgroup]]). So $F' \le \Phi(G)$. Also $\Phi(G) \le F$ ([[grp.nilpotent.frattini-in-fitting]]), so the quotient $F/\Phi(G)$ makes sense. For $x, y \in F$ the commutator $[x, y]$ lies in $F' \le \Phi(G)$, so the cosets $x\Phi(G)$ and $y\Phi(G)$ commute. Hence $F/\Phi(G)$ is abelian.

(b) If $\Phi(G) = 1$ then $F \cong F/\Phi(G)$ is abelian by (a).

(c) $F/\Phi(G)$ has order $8/2 = 4$. In $Q_8$ the squares of the six elements of order $4$ are all equal to the element of order $2$, which here is $-I$, the only element of order $2$ in $F$. So every element of $F/\Phi(G)$ has order at most $2$, and $F/\Phi(G) \cong V_4$. This is abelian, as (a) requires, although $F$ is not.

*Check on $S_4$.* The four point stabilisers are maximal subgroups of $S_4$: a subgroup strictly between one of them and $S_4$ would have order $12$, hence index $2$, hence be normal, hence be $A_4$, which contains no transposition. They meet in $1$, so $\Phi(S_4) = 1$, and $F(S_4) = V_4$ is abelian, as (b) requires.

**Techniques.** None from the registry. The solution chains two theorems about the Frattini subgroup.

**Where else.** For solvable $G$ with $\Phi(G) = 1$ much more is true of the abelian group $F(G)$: [[grp.nilpotent.fitting-of-frattini-free]]. The inclusion $N' \le \Phi(G)$ for a nilpotent normal subgroup $N$ is the first step of one proof of [[grp.nilpotent.hall-criterion]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a finite group.

(a) Prove that $F(G) = Z(G)$ if and only if $F(G/Z(G)) = 1$, and that $F(G) = \Phi(G)$ if and only if $F(G/\Phi(G)) = 1$.
(b) Deduce that if $G$ is solvable and $G \ne 1$ then $\Phi(G) \ne F(G)$, and that if $G$ is solvable and not abelian then $Z(G) \ne F(G)$.

<details>
<summary>Solution</summary>

(a) By [[grp.nilpotent.frattini-in-fitting]], $F(G/Z(G)) = F(G)/Z(G)$, and this quotient is trivial exactly when $F(G) = Z(G)$. In the same way $F(G/\Phi(G)) = F(G)/\Phi(G)$ is trivial exactly when $F(G) = \Phi(G)$.

(b) Let $G \ne 1$ be solvable. A finite group other than $1$ has a maximal subgroup, so $\Phi(G) \ne G$ and $G/\Phi(G) \ne 1$. Quotients of solvable groups are solvable ([[grp.solvable.closure-properties]]), so $F(G/\Phi(G)) \ne 1$ by [[grp.nilpotent.fitting-nontrivial-in-solvable]], and $F(G) \ne \Phi(G)$ by (a). If $G$ is solvable and not abelian, then $G/Z(G)$ is solvable and not trivial, so $F(G/Z(G)) \ne 1$ and $F(G) \ne Z(G)$ by (a).

**Techniques.** None from the registry. Both parts apply the theorem on the Fitting subgroup of a quotient.

**Where else.** The quotient $G/Z(G)$ of a nilpotent group has class one less, [[grp.nilpotent.central-quotient-criterion]]; $\Phi(G/\Phi(G)) = 1$ in [[grp.nilpotent.frattini-of-quotient]]. For solvable groups (b) is strengthened by [[grp.nilpotent.fitting-self-centralising]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.12 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 12.** Find a finite group $G$ with $F(G) = Z(G) = \Phi(G) \ne 1$, or prove that there is none.

<details>
<summary>Solution</summary>

**Answer.** $G = SL_2(\mathbb{F}_5)$, of order $120$, with $F(G) = Z(G) = \Phi(G) = \lbrace I, -I \rbrace$.

*Where to look.* A solvable group $G \ne 1$ has $F(G) \ne \Phi(G)$ (Exercise 11(b)), so $G$ must be non-solvable; and $F(G) = Z(G)$ means that $G/Z(G)$ has trivial Fitting subgroup (Exercise 11(a)). The simplest group with trivial Fitting subgroup is $A_5$, so one looks for a group with a non-trivial centre $Z$ and $G/Z \cong A_5$ in which $Z$ cannot be split off.

*The centre.* The centre of $SL_2(\mathbb{F}_5)$ consists of its scalar matrices ([[grp.linear.centre-of-gl]]): $\lambda I$ with $\lambda^2 = 1$, so $Z = Z(G) = \lbrace I, -I \rbrace$, of order $2$.

*$F(G) = Z$.* The quotient $G/Z = PSL_2(\mathbb{F}_5)$ is a simple group of order $60$ ([[grp.linear.psl-simple]]). A simple non-abelian group has trivial centre, so it is not nilpotent, and its Fitting subgroup, a nilpotent normal subgroup, is $1$. By Exercise 11(a), $F(G) = Z$.

*$-I$ is the only element of order $2$.* Let $A \in G$ with $A^2 = I$. By the Cayley–Hamilton theorem, $A^2 - tA + I = 0$ with $t$ the trace of $A$, since $\det A = 1$. So $tA = 2I$. As $2 \ne 0$ in $\mathbb{F}_5$, $t \ne 0$, and $A = (2/t)I$ is a scalar matrix. So $A = \pm I$.

*$\Phi(G) = Z$.* Let $M$ be a maximal subgroup of $G$ and suppose $Z \not\le M$. Since $Z$ is normal, $MZ$ is a subgroup; it is strictly larger than $M$, so $MZ = G$. As $|Z| = 2$ and $Z \not\le M$, $M \cap Z = 1$, so $|M| = 120/2 = 60$. A group of even order has an element of order $2$ ([[grp.actions.cauchy]]), and the only one in $G$ is $-I$. So $-I \in M$, a contradiction. Hence $Z$ lies in every maximal subgroup: $Z \le \Phi(G)$. And $\Phi(G) \le F(G) = Z$ by [[grp.nilpotent.frattini-in-fitting]].

*Remark.* $A_5 \times C_2$ also has $F = Z$ of order $2$, by Exercise 5, but there $\Phi = 1$, because $A_5 \times 1$ is a maximal subgroup that misses the centre.

**Techniques.** [[tech.supplement-a-maximal-subgroup]]: a maximal subgroup that does not contain the normal subgroup $Z$ satisfies $MZ = G$, which fixes its order.

**Where else.** The proof that $\Phi(G)$ has no proper supplement, [[grp.nilpotent.frattini-supplement]]; a group with one element of order $2$ in [[grp.pgroups.unique-subgroup-of-order-p]]; central extensions that do not split in [[grp.extensions.central-extension]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $M$ be a maximal subgroup of a finite group $G$.

(a) Prove that either $F(G) \le M$ or $M \cap F(G)$ is a normal subgroup of $G$.
(b) Show that both cases occur for $G = S_4$.

<details>
<summary>Solution</summary>

(a) Write $F = F(G)$ and $D = M \cap F$, and suppose $F \not\le M$, so that $D$ is a proper subgroup of $F$.

$M$ normalises $D$: for $m \in M$, conjugation by $m$ maps $M$ to itself, and maps $F$ to itself because $F$ is normal in $G$; so it maps $D = M \cap F$ to itself.

Some element of $F$ outside $M$ normalises $D$: $F$ is nilpotent and $D$ is a proper subgroup of it, so $D$ is strictly smaller than $N_F(D)$ ([[grp.nilpotent.normaliser-condition]]). Take $x \in N_F(D)$ with $x \notin D$. Then $x \notin M$, because $x \in F$ and $M \cap F = D$.

So $N_G(D)$ is a subgroup of $G$ that contains $M$ and the element $x \notin M$. Since $M$ is maximal, $N_G(D) = G$: the subgroup $D$ is normal in $G$.

(b) $F(S_4) = V_4$. The maximal subgroup $A_4$ contains $V_4$. The stabiliser $M$ of the point $4$ is a maximal subgroup (see the check at the end of the solution of Exercise 10), and no element of $V_4$ other than $e$ fixes a point, so $M \cap V_4 = 1$, which is normal in $S_4$, and $V_4 \not\le M$.

**Techniques.** [[tech.climb-by-normalisers]]: inside the nilpotent group $F$ the proper subgroup $D$ is smaller than its normaliser, and that one extra element is enough once $M$ is maximal.

**Where else.** Maximal subgroups of a nilpotent group are normal, [[grp.nilpotent.maximal-subgroups-normal]], by the same step from $M$ to its normaliser; normalisers grow in $p$-groups, [[grp.pgroups.normalisers-grow]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $G$ be a finite group with Fitting series $1 = F_0 \le F_1 \le F_2 \le \cdots$, and write $G^{(i)}$ for the terms of the derived series: $G^{(0)} = G$ and $G^{(i+1)} = [G^{(i)}, G^{(i)}]$.

(a) Prove that if $F_n = G$ for some $n$ then $G$ is solvable.
(b) Prove that if $G$ is solvable with $G^{(d)} = 1$, then $F_d = G$. So the Fitting series of a solvable group reaches $G$, and the Fitting length is at most the derived length.

<details>
<summary>Solution</summary>

(a) Induct on $i$ to show that $F_i$ is solvable. $F_0 = 1$ is. If $F_i$ is solvable: $F_{i+1}/F_i = F(G/F_i)$ is nilpotent, hence solvable ([[grp.nilpotent.nilpotent-implies-solvable]]), and a group with a solvable normal subgroup and solvable quotient is solvable ([[grp.solvable.closure-properties]]); so $F_{i+1}$ is solvable. If $F_n = G$ then $G$ is solvable.

(b) Claim: $G^{(d-i)} \le F_i$ for $0 \le i \le d$. For $i = 0$ this reads $G^{(d)} = 1 \le F_0$. Suppose $G^{(d-i)} \le F_i$ with $i < d$, and put $A = G^{(d-i-1)}$, so that $[A, A] = G^{(d-i)} \le F_i$. The terms of the derived series are characteristic ([[grp.solvable.derived-series]]), so $A$ is normal in $G$, and $AF_i/F_i$ is a normal subgroup of $G/F_i$. It is abelian: the commutator of two elements of $AF_i$ lies in $[A, A]F_i = F_i$, since modulo $F_i$ each element of $AF_i$ is an element of $A$. An abelian normal subgroup lies in the Fitting subgroup ([[grp.nilpotent.fitting-subgroup]]), so $AF_i/F_i \le F(G/F_i) = F_{i+1}/F_i$, and $A \le F_{i+1}$. This proves the claim; for $i = d$ it says $G = G^{(0)} \le F_d$.

*Remarks.* The existence half of (b) also follows from [[grp.nilpotent.fitting-nontrivial-in-solvable]]: while $F_i \ne G$, the solvable group $G/F_i \ne 1$ has a non-trivial Fitting subgroup, so $F_i < F_{i+1}$, and a strictly increasing chain in a finite group ends at $G$. For $S_4$ the derived length and the Fitting length are both $3$. For a nilpotent group of derived length $2$, such as $D_4$, the Fitting length is $1 < 2$.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]] for the remark, and induction up the derived series for (b), which is [[tech.induct-along-a-series]] with the series read from its last term.

**Where else.** The upper central series reaches $G$ exactly when $G$ is nilpotent, [[grp.nilpotent.central-series]]; a solvable group has a normal series with abelian factors, [[grp.solvable.derived-series]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.15 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 15.** Find the Fitting series and the Fitting length of each group.

(a) $G = GL_2(\mathbb{F}_3)$, of order $48$. You may use that $SL_2(\mathbb{F}_3)$, of order $24$, has a normal Sylow $2$-subgroup $Q$ of order $8$.
(b) $W = S_3 \wr C_2$, of order $72$: the group generated by the base $B = S_3 \times S_3$ and an element $\tau$ of order $2$ with $\tau (a, b) \tau^{-1} = (b, a)$ for all $(a, b) \in B$; $B$ is normal of index $2$ in $W$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1 < Q < SL_2(\mathbb{F}_3) < GL_2(\mathbb{F}_3)$, of orders $1, 8, 24, 48$; Fitting length $3$. (b) $1 < A_3 \times A_3 < W$, of orders $1, 9, 72$; Fitting length $2$.

(a) Write $S = SL_2(\mathbb{F}_3)$, the kernel of the determinant, a normal subgroup of index $2$.

*$O_2(G) = Q$.* $Q$ is the only Sylow $2$-subgroup of $S$, so it is characteristic in $S$ and normal in $G$ ([[grp.homs.characteristic-in-normal]]). So $Q \le O_2(G)$, and $|O_2(G)|$ is $8$ or $16$. If it were $16$, then $O_2(G)$ would be a normal Sylow $2$-subgroup of $G$, the only one, and it would contain every element of $G$ whose order is a power of $2$. Count such elements. $Q$ has $8$. Let $A \in G$ with $A^2 = I$ and $A \ne \pm I$. The polynomial $x^2 - 1 = (x - 1)(x + 1)$ has distinct roots in $\mathbb{F}_3$ and vanishes at $A$, so $A$ is diagonalisable with eigenvalues among $1, -1$; as $A \ne \pm I$ both occur, so $A$ is conjugate to $\left(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\right)$ and $\det A = -1$. The matrices commuting with $\left(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\right)$ are the $4$ invertible diagonal matrices, so its conjugacy class has $48/4 = 12$ elements. These $12$ elements of order $2$ are outside $S$, hence outside $Q$. That makes at least $8 + 12 = 20 > 16$ elements of $2$-power order. So $|O_2(G)| = 8$ and $O_2(G) = Q$.

*$O_3(G) = 1$.* The Sylow $3$-subgroups have order $3$, and $\left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right)$ and $\left(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\right)$ generate two different ones, which meet in $1$.

So $F_1 = F(G) = Q$ ([[grp.nilpotent.fitting-as-product-of-p-cores]]).

*$F_2 = S$.* $G/Q$ has order $6$, and $S/Q$ is a normal subgroup of order $3$ in it, so $F(G/Q)$ has order $3$ or $6$. If it had order $6$, then $G/Q$ would be nilpotent and its Sylow $2$-subgroup $P/Q$ would be normal, where $P$ is a subgroup of $G$ of order $16$ containing $Q$; then $P$ would be a normal Sylow $2$-subgroup of $G$, which was excluded. So $F(G/Q) = S/Q$ and $F_2 = S$.

*$F_3 = G$,* because $G/S$ has order $2$. The Fitting length is $3$.

(b) Write $E = A_3 \times A_3 \le B$, of order $9$.

*$F(B) = E$,* by Exercise 5. Since $B$ is normal in $W$, $F(W) \cap B = F(B) = E$ by part 2 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]].

*$O_2(W) = 1$.* $O_2(W) \cap B$ is a normal $2$-subgroup of $B$, so it lies in $F(B) = E$, of odd order; hence $O_2(W) \cap B = 1$, and $|O_2(W)| = |O_2(W)B/B| \le 2$. Suppose $O_2(W) = \lbrace e, t \rbrace$ with $t \ne e$. A normal subgroup of order $2$ is central, so $t$ commutes with every element of $W$. But $t \notin B$, so $t = (a, b)\tau$ for some $(a, b) \in B$, and for $x \in A_3$ with $x \ne e$,

$$t\,(x, e)\,t^{-1} = (a, b)\,\tau (x, e) \tau^{-1}\,(a, b)^{-1} = (a, b)(e, x)(a, b)^{-1} = (e, bxb^{-1}) \ne (x, e) .$$

This is a contradiction, so $O_2(W) = 1$.

*$O_3(W) = E$.* $E = F(B)$ is characteristic in the normal subgroup $B$, so it is normal in $W$; its order $9$ is the full power of $3$ in $72$.

So $F_1 = F(W) = E$. The quotient $W/E$ has order $8$, so it is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]) and $F(W/E) = W/E$. Hence $F_2 = W$ and the Fitting length is $2$.

**Techniques.** [[tech.count-elements-until-no-room]] in (a): a normal Sylow $2$-subgroup would have to hold $20$ elements. [[tech.pass-through-a-characteristic-subgroup]] for $Q$ in $G$ and for $E$ in $W$, and [[tech.argue-one-prime-at-a-time]] throughout.

**Where else.** Counting elements of prime power order to force a normal Sylow subgroup, [[grp.sylow.no-simple-below-60]]; the same three-step series for $S_4 \cong PGL_2(\mathbb{F}_3)$ in [[grp.nilpotent.eg-fitting-series-of-s4]], of which (a) is a double cover; the structure of $GL_2(\mathbb{F}_3)$ in [[grp.zoo.gl2-f3]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.16 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 16.** Give an infinite group that is not nilpotent and has a largest nilpotent normal subgroup $L$ with $L \ne 1$, and prove your claim.

<details>
<summary>Solution</summary>

**Answer.** The infinite dihedral group $D_\infty$, generated by $r$ of infinite order and $s$ of order $2$ with $s r s^{-1} = r^{-1}$ ([[grp.zoo.infinite-dihedral]]); $L = \langle r \rangle$.

The elements of $D_\infty$ are the $r^i$ and the $r^i s$ with $i \in \mathbb{Z}$; each $r^i s$ has order $2$ and conjugates $r$ to $r^{-1}$, in either direction since it is its own inverse.

*$\langle r \rangle$ is a nilpotent normal subgroup.* It is abelian and has index $2$.

*A normal subgroup $N$ that contains some $r^i s$ is not nilpotent.* Conjugating by $r$ gives $r (r^i s) r^{-1} = r^{i+2} s \in N$, using $s r^{-1} = r s$. So $r^{i+2}s\,(r^i s)^{-1} = r^2 \in N$. Put $t = r^i s$. For any integer $k$,

$$[r^k, t] = r^{-k}\,(t^{-1} r^k t) = r^{-k} r^{-k} = r^{-2k} .$$

So from $r^2 \in N = \gamma_1(N)$ we get $r^{-4} = [r^2, t] \in \gamma_2(N)$, then $r^{8} = [r^{-4}, t] \in \gamma_3(N)$, and by induction $\gamma_j(N)$ contains $r^{2^j}$ or its inverse for every $j \ge 1$. Since $r$ has infinite order, no $\gamma_j(N)$ is trivial, and $N$ is not nilpotent.

So every nilpotent normal subgroup lies in $\langle r \rangle$, which is therefore the largest one; and $D_\infty$ itself is not nilpotent (take $N = D_\infty$).

*Contrast.* In the direct sum of the groups $D_{2^k}$ there is no largest nilpotent normal subgroup ([[grp.nilpotent.false-fitting-in-infinite-groups]]). So for infinite groups the definition of $F(G)$ as a largest nilpotent normal subgroup sometimes works and sometimes does not.

**Techniques.** [[tech.test-against-infinite-groups]]: the infinite dihedral group is one of the standard test cases. The computation of $[r^k, t]$ is the move of [[tech.linearise-commutators-on-an-abelian-normal-subgroup]]: on $\langle r \rangle$, written additively, commutation with $t$ is multiplication by $-2$.

**Where else.** The lower central series of the finite dihedral groups by the same computation, [[grp.nilpotent.dihedral-nilpotent]]; infinite groups against the finite characterisations in [[grp.nilpotent.false-coprime-commuting-in-infinite-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.17 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 17.** How much of a finite group $G$ is determined by the pair $\big(F(G),\ G/F(G)\big)$, each taken up to isomorphism?

(a) Compute the pair for the groups $A_4$, $D_6$ and $\mathrm{Dic}_3 = \langle a, b : a^6 = e,\ b^2 = a^3,\ b^{-1} a b = a^{-1} \rangle$, each of order $12$. Is a group of order $12$ determined by its pair?

(b) Compute the pair for the following four groups of order $24$:

$$D_{12}, \qquad \mathrm{Dic}_6 = \langle a, b : a^{12} = e,\ b^2 = a^6,\ b^{-1} a b = a^{-1} \rangle, \qquad C_4 \times S_3, \qquad C_3 \rtimes C_8 = \langle c, b : c^3 = b^8 = e,\ b c b^{-1} = c^{-1} \rangle .$$

Show that no two of the four are isomorphic.

(c) The group $G/F(G)$ acts on $F(G)$ when $F(G)$ is abelian: the coset $gF(G)$ acts as conjugation by $g$. Does the pair together with this action determine $G$? State what further information separates the groups in (a) and (b).

You may use that $\mathrm{Dic}_3$ and $\mathrm{Dic}_6$ have orders $12$ and $24$, that $C_3 \rtimes C_8$ has order $24$, and that in each of these three groups the elements are the products $x y$ with $x$ in the cyclic normal subgroup generated by the first generator and $y$ a power of the second.

<details>
<summary>Solution</summary>

One line of development follows.

*A lemma for all the groups with a cyclic normal subgroup.* Let $G$ be a group of order $2m$ that is not nilpotent, with an abelian subgroup $A$ of index $2$. Then $F(G) = A$ and $G/F(G) \cong C_2$. For $A$ is normal and nilpotent, so $A \le F(G)$; the index is $2$, so $F(G)$ is $A$ or $G$; and $F(G) = G$ would make $G$ nilpotent. To see that a group is not nilpotent it is enough to find two elements of coprime orders that do not commute ([[grp.nilpotent.finite-characterisation]]).

(a) $A_4$: the pair is $(V_4, C_3)$ ([[grp.nilpotent.eg-fitting-subgroups-of-ten-groups]]). $D_6$: $A = \langle r \rangle \cong C_6$; the elements $r^2$, of order $3$, and $s$, of order $2$, do not commute. The pair is $(C_6, C_2)$. $\mathrm{Dic}_3$: $A = \langle a \rangle \cong C_6$; the elements $a^2$, of order $3$, and $b$, of order $4$, do not commute, since $b^{-1} a^2 b = a^{-2} \ne a^2$. The pair is $(C_6, C_2)$.

So $D_6$ and $\mathrm{Dic}_3$ have the same pair. They are not isomorphic. In $D_6$ the six elements $r^i s$ have order $2$. In $\mathrm{Dic}_3$ an element outside $\langle a \rangle$ is $a^i b$, and

$$(a^i b)^2 = a^i\,(b a^i b^{-1})\,b^2 = a^i a^{-i} a^3 = a^3 \ne e ,$$

so it has order $4$; the only element of order $2$ is $a^3$. A group of order $12$ is not determined by its pair.

(b) Each of the four groups has an abelian subgroup $A \cong C_{12}$ of index $2$ and is not nilpotent:

- $D_{12}$: $A = \langle r \rangle$; $r^4$, of order $3$, does not commute with $s$.
- $\mathrm{Dic}_6$: $A = \langle a \rangle$; $a^4$, of order $3$, does not commute with $b$, of order $4$.
- $C_4 \times S_3$: $A = C_4 \times A_3$, cyclic of order $12$ because $4$ and $3$ are coprime; $(e, (1\,2\,3))$ and $(e, (1\,2))$ do not commute. (Exercise 5 gives $F = F(C_4) \times F(S_3) = C_4 \times A_3$ directly.)
- $C_3 \rtimes C_8$: $b^2$ commutes with $c$, since $b^2 c b^{-2} = b c^{-1} b^{-1} = c$. So $A = \langle c, b^2 \rangle \cong C_3 \times C_4 \cong C_{12}$, of index $2$; and $c$, of order $3$, does not commute with $b$, of order $8$.

By the lemma, all four have the pair $(C_{12}, C_2)$.

To separate them, count the elements of order $2$ and look for elements of order $8$.

- $D_{12}$: the twelve elements $r^i s$ and $r^6$: $13$ elements of order $2$.
- $\mathrm{Dic}_6$: as in (a), $(a^i b)^2 = a^6 \ne e$, so the elements outside $A$ have order $4$; the only element of order $2$ is $a^6$, and no element has order $8$.
- $C_4 \times S_3$: $(x, y)$ has order $2$ when $x^2 = e$, $y^2 = e$ and $(x, y) \ne (e, e)$: $2 \cdot 4 - 1 = 7$ elements.
- $C_3 \rtimes C_8$: an element outside $A$ is $c^i b^j$ with $j$ odd, and $(c^i b^j)^2 = c^i\,(b^j c^i b^{-j})\,b^{2j} = c^i c^{-i} b^{2j} = b^{2j}$, of order $4$. So these twelve elements have order $8$, and the only element of order $2$ is $b^4$.

The numbers of elements of order $2$ are $13, 1, 7, 1$, and of the two groups with one such element only $C_3 \rtimes C_8$ has elements of order $8$. No two of the four are isomorphic. So four groups share the pair $(C_{12}, C_2)$.

(c) In each group $F = F(G)$ is cyclic, generated by some $u$, and an element $g$ outside $F$ acts by $g u g^{-1} = u^k$ for some $k$; since $F$ is abelian, $k$ does not depend on the choice of $g$ outside $F$.

- $D_6$ and $\mathrm{Dic}_3$: $k = -1$ in both.
- $D_{12}$ and $\mathrm{Dic}_6$: $k = -1$ in both.
- $C_4 \times S_3$, with $u = (z, (1\,2\,3))$ for a generator $z$ of $C_4$: conjugation by $(e, (1\,2))$ gives $(z, (1\,3\,2)) = u^5$, since $z^5 = z$ and $(1\,2\,3)^5 = (1\,3\,2)$. So $k = 5$.
- $C_3 \rtimes C_8$, with $u = c b^2$: $b u b^{-1} = c^{-1} b^2 = u^5$, since $c^5 = c^{-1}$ and $b^{10} = b^2$. So $k = 5$.

The answer $k$ does not depend on the choice of generator $u$ either, because $F$ is abelian and conjugation is then the map $x \mapsto x^k$ on all of $F$. So the action does not determine $G$: it splits the four groups of (b) into two pairs, and does not separate $D_6$ from $\mathrm{Dic}_3$.

What separates the groups inside each pair is whether some element outside $F$ has order $2$, that is, whether $G$ has a subgroup of order $2$ that meets $F$ in $1$, a complement to $F$. In $D_6$, $D_{12}$ and $C_4 \times S_3$ there is one; in $\mathrm{Dic}_3$, $\mathrm{Dic}_6$ and $C_3 \rtimes C_8$ every element outside $F$ has its square in $F$ and not equal to $e$. So the triple (Fitting subgroup, quotient, action) fixes $G$ only up to the way the quotient is glued on, split or not.

*What else one might find.* By Exercise 5 and part (a), the groups $C_2 \times D_6$ and $C_2 \times \mathrm{Dic}_3$ both have the pair $(C_6 \times C_2, C_2)$, and they are not isomorphic: they have $2 \cdot 8 - 1 = 15$ and $2 \cdot 2 - 1 = 3$ elements of order $2$. The groups $S_4$ and $SL_2(\mathbb{F}_3)$ have the pairs $(V_4, S_3)$ and $(Q_8, C_3)$; whether another group of order $24$ shares one of these needs the classification of the groups of order $24$, which this lesson does not carry out. A conjecture worth testing: for solvable $G$ the action of $G/F(G)$ on $F(G)$ by conjugation is as faithful as it can be, which is the subject of [[grp.nilpotent.fitting-self-centralising]] and [[grp.nilpotent.quotient-by-fitting-embeds]].

**Techniques.** [[tech.tabulate-and-guess]] for the table of pairs, and [[tech.distinguish-by-an-invariant]]: the number of elements of order $2$ and the presence of elements of order $8$ separate groups that the pair cannot.

**Where else.** The groups of order $12$ in [[grp.classification.order-12]]; the dicyclic groups in [[grp.zoo.dicn]]; the data that fix an extension, [[grp.extensions.extension]]; split and non-split extensions of $C_2$ by $C_4$ distinguishing $D_4$ from $Q_8$ in [[grp.zoo.q8]].

</details>

## Techniques in this lesson

- [[tech.expand-a-commutator-of-products]]. *The move:* reduce a commutator of products to commutators of the factors by the product rules. *Here:* Step 2 of Proof A of [[grp.nilpotent.fitting-theorem]], where $\gamma_n(HK)$ becomes a product of $2^n$ subgroups $[X_1, \dots, X_n]$. *Where else:* [[grp.nilpotent.commutator-of-normal-products]], from which the rule comes; [[grp.nilpotent.lower-factors-from-generators]]; [[grp.nilpotent.class-two-identities]].
- [[tech.pass-through-a-characteristic-subgroup]]. *The move:* a subgroup of a normal subgroup $N$ that is defined without choices is characteristic in $N$, hence normal in $G$. *Here:* $\gamma_m(H)$ in Proof A of Fitting's theorem; the Sylow subgroups of $H$, of a nilpotent normal subgroup and of $F(G)$ in the proofs by primes; $F(M)$ in the induction on the subnormal chain; $Z(F)$ in the theorem on minimal normal subgroups; Exercises 6, 8 and 15. *Where else:* [[grp.homs.characteristic-in-normal]]; [[grp.nilpotent.frattini-of-normal-subgroup]]; [[grp.nilpotent.fitting-self-centralising]].
- [[tech.argue-one-prime-at-a-time]]. *The move:* split a finite nilpotent group into its Sylow subgroups and handle each prime separately. *Here:* Proof B of Fitting's theorem, Proof B of [[grp.nilpotent.fitting-subgroup]], the theorem [[grp.nilpotent.fitting-as-product-of-p-cores]], and the computations of Exercises 1 and 15. *Where else:* [[grp.nilpotent.direct-product-of-sylows]]; [[grp.nilpotent.converse-of-lagrange]]; [[grp.abelian.primary-decomposition]].
- [[tech.choose-an-extremal-object]]. *The move:* choose an object of largest or smallest size and show that it has the property wanted. *Here:* the nilpotent normal subgroup of largest order in Proof A of [[grp.nilpotent.fitting-subgroup]]; the normal subgroup of least order inside an abelian normal subgroup in the proof of [[grp.nilpotent.fitting-nontrivial-in-solvable]]. *Where else:* [[grp.nilpotent.abelian-normal-self-centralising]]; [[grp.nilpotent.normaliser-condition]].
- [[tech.induct-on-subnormal-defect]] (proposed in this cluster). *The move:* prove a statement about a subnormal subgroup $H$ of $G$ by induction on the length of a chain from $H$ to $G$, passing to the last proper term $M$ of the chain, which is normal in $G$. *Here:* part 1 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]]. *Where else:* [[grp.nilpotent.powers-land-in-subgroups-of-finite-index]]; the second proof of [[grp.nilpotent.no-proper-supplement-of-derived]].
- [[tech.meet-with-the-centre]] (proposed in this cluster). *The move:* a non-trivial normal subgroup $N$ of a nilpotent group meets the centre; if the centre is normal in a larger group in which $N$ is minimal normal, then $N$ is central. *Here:* Proof A of part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]]. *Where else:* [[grp.nilpotent.normal-meets-centre]]; [[grp.pgroups.normal-meets-centre]]; [[grp.nilpotent.chief-factors-central]].
- [[tech.commute-down-a-normal-subgroup]] (proposed in this cluster). *The move:* the chain $N \ge [N, G] \ge [N, G, G] \ge \cdots$ reaches $1$ in a nilpotent group. *Here:* Proof B of part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]], with $F(G)$ in place of $G$. *Where else:* the first proof of [[grp.nilpotent.normal-meets-centre]].
- [[tech.lift-from-a-quotient]]. *The move:* solve the problem in $G/N$ and take the preimage. *Here:* the preimage of $F(G/N)$ in the proof of [[grp.nilpotent.frattini-in-fitting]]; Exercise 6(a); the definition of the Fitting series. *Where else:* [[grp.nilpotent.central-quotient-criterion]]; [[grp.nilpotent.nilpotent-modulo-frattini]]; [[grp.nilpotent.upper-central-series]].
- [[tech.restrict-and-project-a-series]]. *The move:* intersect a series of $G$ with a subgroup, or push it to a quotient. *Here:* part 3 of the proof of [[grp.nilpotent.fitting-centralises-chief-factors]], where a chief series of $G$ is intersected with $C$ and becomes a central series of $C$. *Where else:* the second proof of [[grp.nilpotent.closure-properties]].
- [[tech.project-onto-a-factor]]. *Here:* Exercise 5. *Where else:* [[grp.nilpotent.series-of-products]]; [[grp.products.goursat]].
- [[tech.search-the-small-groups-first]]. *Here:* Exercises 3 and 9, and all six false statements, three of which are settled by $S_3$. *Where else:* [[grp.nilpotent.false-extension-closed]].
- [[tech.supplement-a-maximal-subgroup]]. *Here:* Exercise 12. *Where else:* [[grp.nilpotent.frattini-supplement]].
- [[tech.climb-by-normalisers]]. *Here:* Exercise 13. *Where else:* [[grp.nilpotent.maximal-subgroups-normal]]; [[grp.pgroups.normalisers-grow]].
- [[tech.iterate-until-the-chain-stabilises]] and [[tech.induct-along-a-series]]. *Here:* Exercise 14. *Where else:* [[grp.nilpotent.central-series]].
- [[tech.count-elements-until-no-room]]. *Here:* Exercise 15(a). *Where else:* [[grp.sylow.no-simple-below-60]].
- [[tech.test-against-infinite-groups]] and [[tech.linearise-commutators-on-an-abelian-normal-subgroup]]. *Here:* Exercise 16 and [[grp.nilpotent.false-fitting-in-infinite-groups]]. *Where else:* [[grp.nilpotent.dihedral-nilpotent]].
- [[tech.tabulate-and-guess]] and [[tech.distinguish-by-an-invariant]]. *Here:* Exercise 17. *Where else:* [[grp.classification.order-12]].

## Connections

Fitting's theorem *uses* the commutator rules for normal subgroups ([[grp.nilpotent.commutator-of-normal-products]]) and *contrasts with* the rule for direct products ([[grp.nilpotent.closure-properties]]): for a direct product the class is the maximum of the classes, for a product of overlapping normal subgroups it can be the sum. The theorem on $F(G)$ *uses* Fitting's theorem in its first proof and avoids it in its second, which rests on the description of finite nilpotent groups by their Sylow subgroups ([[grp.nilpotent.finite-characterisation]]). The decomposition of $F(G)$ into $p$-cores *generalises* the decomposition of a finite nilpotent group into its Sylow subgroups ([[grp.nilpotent.direct-product-of-sylows]]), which is the case $F(G) = G$.

The theorem on subnormal nilpotent subgroups *uses* that subgroups of nilpotent groups are subnormal ([[grp.nilpotent.subgroups-subnormal]]). The theorem on quotients *uses* the two lifting theorems of the cluster: through the centre ([[grp.nilpotent.central-quotient-criterion]]) and through the Frattini subgroup ([[grp.nilpotent.nilpotent-modulo-frattini]], with [[grp.nilpotent.frattini-nilpotent]] for $\Phi(G) \le F(G)$). The theorem on chief factors *generalises* the statement that a finite group is nilpotent exactly when its chief factors are central ([[grp.nilpotent.chief-factors-central]]), and *uses* [[grp.nilpotent.normal-meets-centre]]. The last theorem *uses* the structure of minimal normal subgroups of solvable groups ([[grp.solvable.minimal-normal-elementary-abelian]]).

What uses this lesson: in a solvable group $F(G)$ contains its own centraliser ([[grp.nilpotent.fitting-self-centralising]]), which the last theorem here only begins; that result turns $G/F(G)$ into a group of automorphisms of $F(G)$ ([[grp.nilpotent.quotient-by-fitting-embeds]]). For groups that are not solvable $F(G)$ can be trivial, and its role is taken by a larger subgroup ([[grp.nilpotent.generalised-fitting-statement]]).

Easily confused: $F(G)$ with $\Phi(G)$. Both are characteristic and nilpotent, and $\Phi(G) \le F(G)$. But $\Phi(G)$ is an intersection of maximal subgroups and $F(G)$ is generated by normal subgroups; $\Phi(G/\Phi(G)) = 1$ always, while $F(G/F(G))$ is usually not trivial; and $F(G)$ is the largest nilpotent normal subgroup, while $\Phi(G)$ is not the largest of anything defined by nilpotency. Also easily confused: $O_p(G)$, the largest normal $p$-subgroup, with a Sylow $p$-subgroup, a largest $p$-subgroup; they agree exactly when the Sylow $p$-subgroup is normal. No connection to the Fitting lemma on endomorphisms ([[grp.series.fitting-lemma]]) was found beyond the name.

## Check record

**Status.** Two attack rounds were run on 8 December 2026: round 1 over the whole lesson, round 2 over the units changed in round 1. In round 1 a second agent, given only the lesson file, re-derived every proof and solution and ran two brute-force checks of its own (the three Sylow $2$-subgroups of $S_4$ as listed, and the element orders of $\mathrm{GL}_2(\mathbb{F}_3)$). It raised two objections. In round 2 a third agent read the changed units and raised two more. All four are listed under Objections below; all are answered and none is open. Every unit is marked `attacked`, and none is disputed. No person has read the lesson.

**Script.** `checks/fitting_subgroup.py` builds each group as a multiplication table (permutation groups from sympy, matrix groups over $\mathbb{F}_3$ and $\mathbb{F}_5$, and the dihedral, dicyclic and metacyclic groups from their multiplication rules, with the group axioms checked by brute force for the latter). It finds the Fitting subgroup by brute force, as the largest nilpotent normal subgroup, with nilpotency tested by computing the lower central series; it never computes $F(G)$ through a theorem of this lesson. Units marked `check=script` have every concrete claim asserted there, beside the unit id:

- the pair: the normal subgroups of $S_4$ and of $D_6$, which of them are nilpotent, and that the Sylow $2$-subgroups of $S_4$ are nilpotent, not normal, and generate $S_4$;
- the examples: $F(G)$ and $G/F(G)$ for the ten groups; the three Sylow $2$-subgroups and four Sylow $3$-subgroups of $S_4$ as listed and their intersections; the classes in $D_4$ and $D_8$; the Fitting series of $S_4$ and its agreement with the derived series; the trivial Fitting subgroups of $A_5$ and $S_5$;
- the false statements: each witness in a finite group. The false statement about infinite groups is not marked `script`: the script confirms the classes of $D_{2^k}$ for $k \le 5$, and that the direct sum is not nilpotent is the argument in the text. For "no smaller witness" the script checks only the groups of orders $12$, $18$ and $20$ that it builds; the general claim rests on the argument in the text;
- Exercises 1, 2, 3, 4 (for $n \le 5$, and that $A_6$ has no proper non-trivial normal subgroup), 5 (four products), 9 (the witness), 10 (on seventeen groups, with $\Phi$ computed from the maximal subgroups), 12, 13 (on seventeen groups), 15 and 17.

Exercises 6, 7, 8, 11, 14 and 16 and all definitions, theorems and proofs are not marked `script`; the two statements of Exercise 6 are tested by the script on seventeen groups, which is a test of instances. As a test of instances, not a proof, the script also verifies seven of the eight theorems of the lesson on a stock of twenty-two groups of order at most $120$: the class bound of Fitting's theorem for every pair of nilpotent normal subgroups; that each $p$-core is the intersection of the Sylow $p$-subgroups; that $F(G)$ is the product of the $p$-cores; that $x \in F(G)$ exactly when $\langle x \rangle$ is subnormal; that $F(N) = N \cap F(G)$ for every normal $N$; that $F(G)$ centralises every minimal normal subgroup and equals the intersection of the centralisers of the factors of a chief series; that $F(G) = 1$ exactly when no minimal normal subgroup is abelian; and the two statements on $F(G/Z(G))$ and $F(G/\Phi(G))$. The eighth theorem, [[grp.nilpotent.fitting-subgroup]], has no test of its own: its parts 1 and 2 are asserted for finite groups each time the script computes $F(G)$, because the brute-force routine asserts that one nilpotent normal subgroup contains all the others, and its parts 3 and 4 are not tested.

**Against the plan.** No planned statement or witness was found to be false. Changes and additions:

- The plan's technique ids `tech.commutator-expansion`, `tech.characteristic-in-normal` and `tech.reduce-to-p-groups` are not in the registry; the lesson uses the registry's [[tech.expand-a-commutator-of-products]], [[tech.pass-through-a-characteristic-subgroup]] and [[tech.argue-one-prime-at-a-time]], whose moves are the same. `tech.induct-on-subnormal-defect` and `tech.meet-with-the-centre` are proposed in the cluster's `proposals.yaml`.
- Added units: the definitions [[grp.nilpotent.p-core]], [[grp.nilpotent.fitting-subgroup-definition]] and [[grp.nilpotent.fitting-series]]; the theorem [[grp.nilpotent.p-core-is-intersection-of-sylows]] with its proof, which the plan folded into the statement on the product of the $p$-cores; two proofs of [[grp.nilpotent.fitting-subgroup]], for which the plan had none; a second proof of part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]]; and a proof of [[grp.nilpotent.fitting-nontrivial-in-solvable]].
- [[grp.nilpotent.frattini-in-fitting]] is stated for every normal subgroup $N$ inside $\Phi(G)$ or inside $Z(G)$, not only for $N = \Phi(G)$ and $N = Z(G)$; the proof is the same. [[grp.nilpotent.fitting-contains-subnormal-nilpotent]] has a third part, that $F(G)$ is the set of elements generating a subnormal subgroup. [[grp.nilpotent.fitting-nontrivial-in-solvable]] has a first part, for all finite groups, which covers the plan's exercise that a group with trivial Fitting subgroup has a non-abelian minimal normal subgroup.
- All of the plan's assumed units are used, [[grp.nilpotent.subgroups-subnormal]] in the new third part of the theorem on subnormal subgroups.
- The plan's exploration of all groups of order $24$ is cut down to six groups whose Fitting subgroups can be found by hand, together with the three non-abelian groups of order $12$; the lesson says that the full table needs the classification of the groups of order $24$.
- The witness "no group of smaller order" for [[grp.nilpotent.false-fitting-quotient-is-nilpotent]] is proved in the text for solvable groups of order below $24$, without a classification.
- Whether the bound $c + d$ of Fitting's theorem is attained for every pair $(c, d)$ is left open in [[grp.nilpotent.eg-class-bound-attained-in-d4-and-d8]]; only $(1, 1)$ and $(1, 2)$ are shown.

**Objections.** Four were raised in the two rounds of 8 December 2026; all were accepted and fixed, the last by a different change from the one proposed.

*Round 1 (the whole lesson).*

1. *On [[grp.nilpotent.fitting-subgroup]] (the remark under the statement) and the paragraph comparing its two proofs; severity: error.* The remark said "Finiteness is used in part 1 only", and the comparing paragraph said that Proof A's "only use of finiteness is the choice of a subgroup of largest order". The attacker objected that the proof of part 3 also used finiteness, by concluding $\alpha(F(G)) = F(G)$ from an inclusion and an equality of orders, and that part 4 rests on part 1 and fails for infinite groups: the direct sum $W$ of the groups $D_{2^k}$ is generated by its nilpotent normal subgroups and is not nilpotent. *Answer: accepted.* Both points are correct. The remark now says which parts survive for an infinite group when $F(G)$ is defined as the subgroup generated by the nilpotent normal subgroups (parts 2 and 3, and "$G$ nilpotent implies $F(G) = G$"), with the reason for each, and which fail (part 1, and "$F(G) = G$ implies $G$ nilpotent"). Part 3 of Proof A now applies the inclusion to $\alpha^{-1}$ in place of comparing orders. The comparing paragraph now says that Proof A's arguments for parts 3 and 4 use part 1 (reworded in round 2, objection 1), and that the generalisation to groups with the maximal condition needs "maximal under inclusion" in place of "largest order". The statement of the theorem, which is for finite groups, is unchanged, and no concrete claim changed, so the script is unchanged.
2. *On this Check record; severity: nit.* It said that the script verifies "the seven theorems of the lesson", but the lesson has eight theorem units and the list covers seven. *Answer: accepted.* The record now says "seven of the eight" and names the eighth, [[grp.nilpotent.fitting-subgroup]], with what the script does and does not assert about it. The script's printed line still reads "the seven theorems"; that count matches what it tests.

*Round 2 (the units changed in round 1).*

1. *On [[grp.nilpotent.fitting-subgroup.proof-nilpotent-normal-subgroup-of-largest-order]] (the paragraph comparing the two proofs); severity: unclear.* The paragraph said that "parts 3 and 4 rest on part 1, so they depend on finiteness through it". The attacker objected that this is true of Proof A's arguments but, read as a claim about the parts themselves, contradicts the remark under the statement, by which part 3 and "$G$ nilpotent implies $F(G) = G$" hold in every group; and that the round 1 answer in this record repeated the wording. *Answer: accepted.* The objection is correct: Proof A's part 3 applies part 2 to $\alpha(F(G))$, which needs $F(G)$ nilpotent, while the remark's argument for part 3 permutes the generators and needs nothing. The paragraph now separates what Proof A's arguments use from what the parts need, in the wording the attacker proposed, and the round 1 answer above is corrected to match.
2. *On [[grp.nilpotent.fitting-subgroup]] (the remark under the statement); severity: nit.* The remark said "parts 2 and 3 still hold" for an infinite group, but part 2 includes "$O_p(G)$ for every prime $p$", and the lesson defines $O_p(G)$ for finite groups only. The attacker proposed "parts 2 (with $O_p(G)$ defined by the same formula) and 3 still hold". *Answer: the defect is accepted, the proposed fix is rejected.* With $O_p(G)$ defined by the same formula, the inclusion $O_p(G) \le F(G)$ rests on a normal $p$-subgroup being nilpotent, and an infinite $p$-group need not be: the witness $W$ of [[grp.nilpotent.false-fitting-in-infinite-groups]] is a $2$-group. So the proposed sentence would assert something the remark's reason ("a subgroup contains each of its generators") does not give. The inclusion is in fact false in general: an infinite simple $p$-group $T$ has $O_p(T) = T$ and $F(T) = 1$; such groups exist (the Tarski monsters), a deep result that this lesson does not use and this record has not checked. The remark now claims for infinite groups only the first sentence of part 2, with abelian normal subgroups and $Z(G)$, and says that the clause on $O_p(G)$ is not claimed and why. No concrete claim changed, so the script is unchanged.
