---
id: lesson.grp.series.chief-series
title: Chief series and chief factors
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: The definition of a chief series uses series, normal series, length and "without repetition" as defined there.
  - id: grp.series.refinement
    reason: A chief series is defined by having no proper refinement that is a normal series; "refinement", "proper" and "equivalent" are used as defined there.
  - id: grp.series.composition-series
    reason: Part 2 of the theorem on the structure of chief factors refines a chief series to a composition series, and several false statements compare the two kinds of series.
  - id: grp.series.composition-iff-unrefinable
    reason: The opening paragraph and Exercise 6(c) use that the composition series are the subnormal series without repeated terms that have no proper subnormal refinement.
  - id: grp.cosets.lagrange
    reason: The pair, Exercise 1(e) and the false statements use that a step of prime index has no subgroup strictly inside it.
  - id: grp.products.internal-product-of-many
    reason: Part 2 of the proof of the structure theorem uses the defining condition of an internal direct product of several subgroups, that the product of the first j - 1 factors meets the j-th only in e.
  - id: grp.series.jordan-holder
    reason: Part 3 of the theorem on the structure of chief factors reads the composition factors of G off one composition series; the chief form of the theorem is its analogue.
  - id: grp.series.composition-factors
    reason: Part 3 of the structure theorem and Exercise 17 use the composition length l(G) and the composition factors counted with multiplicity.
  - id: grp.series.butterfly-grid
    reason: Proof B of the chief Jordan–Hölder theorem uses the refinement grid of two series and the perspectivities of its part 3.
  - id: grp.series.refinement-of-normal-series
    reason: Proof B uses that every term of the refinement grid of two normal series is normal in G.
  - id: grp.series.perspective-factors
    reason: Proof B shows that the isomorphism between perspective quotients of normal subgroups commutes with conjugation.
  - id: grp.series.operator-group
    reason: A G-isomorphism of chief factors is a W-isomorphism for W = G acting by conjugation; Proof A uses this language.
  - id: grp.series.operator-composition-series
    reason: Proof A reads a chief series as a W-composition series.
  - id: grp.series.operator-jordan-holder
    reason: Proof A quotes its parts 3 and 4 for W = G acting by conjugation.
  - id: grp.series.special-cases-of-operators
    reason: Its part 2 says that the W-composition series for W = G acting by conjugation are the normal series without repeated terms into which no normal subgroup can be inserted; it also introduced the words chief series and chief factor.
  - id: grp.series.order-from-factors
    reason: The length bound in the existence theorem and the argument that 18 is a least order multiply the orders of the factors of a series.
  - id: grp.series.minimal-normal-subgroup
    reason: Part 2 of the structure theorem uses that a finite minimal normal subgroup is an internal direct product of simple groups.
  - id: grp.series.minimal-normal-subgroup-exists
    reason: The inductive proof of existence chooses a minimal normal subgroup of G inside a given normal subgroup.
  - id: grp.series.minimal-normal-subgroups-commute
    reason: Proof C uses that two different minimal normal subgroups meet only in e and commute elementwise; Exercise 18 uses it throughout.
  - id: grp.series.abelian-or-centreless-minimal-normal
    reason: Part 1 of the structure theorem is that dichotomy applied to the minimal normal subgroup H/K of G/K.
  - id: grp.homs.correspondence
    reason: The characterisation of chief series passes between normal subgroups of G containing K and normal subgroups of G/K.
  - id: grp.homs.first-isomorphism
    reason: The theorem on centralisers of chief factors gets the embedding of G/C_G(H/K) into Aut(H/K) from the homomorphism of G into Aut(H/K).
  - id: grp.homs.second-isomorphism
    reason: Proofs B and C and Exercises 9 and 13 use the isomorphism from A/(A ∩ B) to AB/B.
  - id: grp.homs.third-isomorphism
    reason: Proof C and part 2 of the structure theorem identify a factor of a series of G/M with the corresponding factor of the series of G.
  - id: grp.homs.automorphism-group
    reason: Conjugation by g induces an automorphism of H/K, and the centraliser of a chief factor is the kernel of the resulting homomorphism into Aut(H/K).
  - id: grp.homs.centre-characteristic
    reason: Part 2 of the theorem on centralisers uses that the centre of H/K is a characteristic subgroup.
  - id: grp.homs.characteristic-in-normal
    reason: The same part uses that a characteristic subgroup of the normal subgroup H/K of G/K is normal in G/K.
  - id: grp.homs.simple-abelian
    reason: Part 3 of the theorem on centralisers uses that a non-trivial group without proper non-trivial subgroups is cyclic of prime order.
  - id: grp.cosets.normal-subgroup
    reason: Every term of a normal series is a normal subgroup of G.
  - id: grp.cosets.normal-intersection-and-product
    reason: Products and intersections of normal subgroups are normal; used for MN in Proof C and in Exercises 9, 15, 16 and 18.
  - id: grp.cosets.centraliser
    reason: The centraliser of a chief factor K/1 is the ordinary centraliser of K, used in the examples for S_4, S_3 and A_4.
  - id: grp.cosets.dedekind-law
    reason: Exercise 9 intersects the product KN with H.
  - id: grp.cosets.index-two-normal
    reason: The examples use that a subgroup of index 2 is normal.
  - id: grp.cosets.disjoint-normals-commute
    reason: Several solutions use that two normal subgroups meeting only in e commute elementwise.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The chief series of C_12 are read off the subgroups of a cyclic group; Exercise 8 uses that subgroups of cyclic groups are cyclic.
  - id: grp.products.centre-of-product
    reason: The examples and Exercises 3 and 10 use the centre and the derived subgroup of a direct product.
  - id: grp.zoo.a4
    reason: The pair and several witnesses use V_4 inside A_4 with the conjugation of a, b, c by (1 2 3).
  - id: grp.zoo.a4-normal-subgroups
    reason: The pair uses that the normal subgroups of A_4 are 1, V_4 and A_4.
  - id: grp.zoo.s4-normal-series
    reason: The example on S_4 uses that its normal subgroups are 1, V_4, A_4 and S_4.
  - id: grp.zoo.d4
    reason: The pair and the first false statement use D_4.
  - id: grp.zoo.dn-normal-subgroups
    reason: The chief series of D_4, D_5 and D_6 are read off the list of normal subgroups of D_n.
  - id: grp.zoo.q8-subgroup-lattice
    reason: The chief series of Q_8 are read off its six subgroups.
  - id: grp.zoo.a5-normal-subgroups
    reason: The examples S_5 and A_5 × C_2 use that A_5 is simple.
  - id: grp.zoo.s5-normal-subgroups-and-subgroups
    reason: The example S_5 uses that its normal subgroups are 1, A_5 and S_5.
  - id: grp.zoo.z-subgroups
    reason: The example of a group with no chief series uses that the subgroups of Z are the nZ.
  - id: grp.zoo.cn-automorphisms
    reason: Exercise 5 and the argument that 18 is a least order use that Aut(C_p) has order p - 1.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Exercise 5 uses that the group of units modulo a prime is cyclic.
  - id: grp.zoo.elementary-abelian-subgroup-count
    reason: Exercise 10 counts the subgroups of order p of C_p × C_p and the lines and planes of C_2^3.
  - id: grp.pgroups.minimal-normal-order-p
    reason: Exercise 7 and the argument that 18 is a least order use that a minimal normal subgroup of a finite p-group is a subgroup of order p of the centre.
  - id: grp.pgroups.order-p-squared
    reason: The argument that 8 is a least order uses that groups of order p^2 are abelian.
  - id: grp.classification.order-6
    reason: The same argument uses that a group of order 6 is cyclic or isomorphic to S_3.
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 16 counts the fixed points of a p-group acting on a chief factor of p-power order.
  - id: grp.nilpotent.central-series-definition
    reason: Exercise 15 exhibits a central series of the intersection of the centralisers of the chief factors.
  - id: grp.nilpotent.nilpotent-group
    reason: Exercise 15 concludes that this intersection is nilpotent.
  - id: grp.zoo.f20
    reason: Exercise 4 computes the chief factors of the Frobenius group of order 20 and their centralisers.
techniques: [tech.carry-over-by-analogy, tech.lift-from-a-quotient, tech.work-in-a-quotient, tech.take-a-minimal-normal-subgroup, tech.induct-on-the-order, tech.slide-across-the-diamond, tech.choose-an-extremal-object, tech.act-on-normal-subgroup-by-automorphisms, tech.pass-through-a-characteristic-subgroup, tech.transport-structure-along-an-isomorphism, tech.apply-dedekind-modular-law, tech.trap-a-commutator-in-two-normal-subgroups, tech.count-fixed-points-mod-p, tech.use-the-smallest-prime-divisor, tech.count-by-successive-choices, tech.do-linear-algebra-over-fp, tech.restrict-and-project-a-series, tech.project-onto-a-factor, tech.build-a-semidirect-product, tech.search-the-small-groups-first, tech.drop-a-hypothesis]
connections:
  - from: grp.series.chief-jordan-holder
    rel: specialises
    to: grp.series.operator-jordan-holder
    reason: A chief series is a W-composition series for W = G acting on itself by conjugation, and W-isomorphism of factors is isomorphism commuting with conjugation (Proof A).
  - from: grp.series.chief-jordan-holder
    rel: same-idea-as
    to: grp.series.jordan-holder
    reason: Proof C is the diamond induction for composition series turned upside down, with two minimal normal subgroups M, N and their product MN in place of two maximal normal subgroups and their intersection.
  - from: grp.series.chief-iff-minimal-normal-factors
    rel: uses
    to: grp.homs.correspondence
    reason: A normal subgroup of G strictly between K and H is a normal subgroup of G/K strictly inside H/K.
  - from: grp.series.chief-factor-structure
    rel: uses
    to: grp.series.abelian-or-centreless-minimal-normal
    reason: A chief factor H/K is a minimal normal subgroup of G/K, so the dichotomy for finite minimal normal subgroups describes it.
  - from: grp.series.chief-series
    rel: contrasts-with
    to: grp.series.composition-series
    reason: Both are series that cannot be refined, but a chief series may only be refined by normal subgroups of G; its factors need not be simple and its length can be smaller (A_4 has chief length 2 and composition length 3).
  - from: grp.solvable.chief-factors-elementary-abelian
    rel: specialises
    to: grp.series.chief-factor-structure
    reason: In a finite solvable group only case (A) of the structure theorem occurs, since a non-abelian simple group is not solvable.
  - from: grp.solvable.supersolvable-chief-factors
    rel: uses
    to: grp.series.chief-jordan-holder
    reason: Step (c) to (d) of its Proof B (refine and compare) quotes the chief Jordan–Hölder theorem, to pass from one chief series with factors of prime order to every chief series.
  - from: grp.nilpotent.chief-factors-central
    rel: uses
    to: grp.series.centraliser-of-a-chief-factor
    reason: A finite group is nilpotent exactly when the centraliser of every chief factor is the whole group.
  - from: grp.series.chief-series-exists
    rel: uses
    to: grp.series.minimal-normal-subgroup-exists
    reason: The inductive proof takes a minimal normal subgroup inside the last non-trivial term of the given normal series.
checks:
  scripts: [checks/chief_series.py]
  attack: {date: "2026-12-10", objections: 2, open: 0, note: "Mathematical review with SageMath."}
---

# Chief series and chief factors

Throughout, $G$ is a group with identity $e$, and $1$ denotes the trivial subgroup $\lbrace e \rbrace$. Series are written from the top, $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$, and a *normal series* is one in which every term is normal in $G$ ([[grp.series.subnormal-subgroup]]). For $g \in G$, $c_g$ is conjugation by $g$, the automorphism $x \mapsto g x g^{-1}$ of $G$. Inside $A_4$ and $S_4$, $V_4 = \lbrace e, a, b, c \rbrace$ with $a = (1\,2)(3\,4)$, $b = (1\,3)(2\,4)$, $c = (1\,4)(2\,3)$. $D_n$ is the dihedral group of order $2n$, generated by a rotation $r$ of order $n$ and a reflection $s$ with $s r s^{-1} = r^{-1}$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$.

A composition series is a subnormal series that cannot be refined ([[grp.series.composition-iff-unrefinable]]). This lesson asks the same of a *normal* series, where only normal subgroups of the whole group may be inserted. The answer is a coarser series, with factors that need not be simple, but that carry one more piece of structure: the whole group acts on each of them by conjugation.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-a4-and-d4 check=attacked,script -->
**Two normal series into which no normal subgroup fits.**

*Case 1: $A_4 > V_4 > 1$.* The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$ ([[grp.zoo.a4-normal-subgroups]]). So this is a normal series, and there is no normal subgroup of $A_4$ left to insert. Its factors are $A_4 / V_4$, of order $3$, and $V_4$, of order $4$. The second factor is not simple. As a subnormal series it can be refined: $\langle a \rangle$ is normal in the abelian group $V_4$, so

$$A_4 > V_4 > \langle a \rangle > 1$$

is a subnormal series, with factors of orders $3$, $2$, $2$. But $\langle a \rangle$ is not normal in $A_4$: with $t = (1\,2\,3)$, $t a t^{-1} = (2\,3)(1\,4) = c$. Conjugation by $t$ sends $a \mapsto c \mapsto b \mapsto a$, so it moves each of the three subgroups of order $2$ of $V_4$ to another one.

*Case 2: $D_4 > \langle r \rangle > \langle r^2 \rangle > 1$.* The normal subgroups of $D_4$ are $1$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ and $D_4$ ([[grp.zoo.dn-normal-subgroups]] with $n = 4$), of orders $1, 2, 4, 4, 4, 8$. Each step of the series has index $2$, so no subgroup at all lies strictly between two consecutive terms, by Lagrange's theorem. The three factors have order $2$ and are simple. Here nothing can be inserted, normal or not.

**Prompt.** Both series are normal series that cannot be made finer by inserting normal subgroups of the whole group. In which of them can a subgroup be inserted if it only has to be normal in the term above it? What are the factors, and how does the whole group act by conjugation on each factor: does it move its elements, and does it leave any proper non-trivial subgroup of the factor in place?

<details>
<summary>What the two cases share</summary>

Each is a *chief series*: a normal series without repeated terms that has no proper refinement by normal subgroups ([[grp.series.chief-series]]). The series of $D_4$ is also a composition series; the series of $A_4$ is not, because $V_4$ is not simple.

In both cases each factor $H/K$ has no proper non-trivial subgroup that conjugation by the whole group carries to itself. For the factors of order $2$ and $3$ that is because they have no proper non-trivial subgroups at all. For $V_4$ in $A_4$ there are three such subgroups, and conjugation by $t$ permutes them in a cycle. This is the general shape: a factor $H/K$ of a chief series is a minimal normal subgroup of $G/K$ ([[grp.series.chief-iff-minimal-normal-factors]]), so in a finite group it is a direct product of copies of one simple group ([[grp.series.chief-factor-structure]]).

The cases differ in how the group acts. $D_4$ acts as the identity on each of its three factors, since a group of order $2$ has only the identity automorphism. $A_4$ acts as the identity on $A_4 / V_4$, because that quotient is abelian, but it acts on $V_4$ by a permutation of order $3$ of $a, b, c$. The set of elements acting as the identity on a factor is its centraliser ([[grp.series.centraliser-of-a-chief-factor]]): all of $D_4$ in each case there, all of $A_4$ for $A_4/V_4$, and $V_4$ for the factor $V_4$.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.chief-series check=attacked -->
**Definition (chief series, chief factors, $G$-isomorphism).**

- A *chief series* of $G$ is a normal series $G = G_0 > G_1 > \cdots > G_n = 1$ without repeated terms that has no proper refinement that is a normal series ([[grp.series.refinement]]). Its factors $G_i / G_{i+1}$ are the *chief factors of the series*, and $n$ is its length. The trivial group has exactly one chief series, of length $0$.
- A *chief factor* of $G$ is a pair of normal subgroups $K < H$ of $G$ such that no normal subgroup $X$ of $G$ satisfies $K < X < H$. It is written $H/K$, and the quotient group $H/K$ is meant when a chief factor is treated as a group. This agrees with part 2 of [[grp.series.special-cases-of-operators]].
- Let $K \le H$ be normal subgroups of $G$. Then $G$ *acts on $H/K$ by conjugation*: for $g \in G$ and $h \in H$,

$$g \cdot (hK) = (g h g^{-1}) K .$$

  This is well defined, because $g (hk) g^{-1} = (g h g^{-1})(g k g^{-1})$ and $g k g^{-1} \in K$ for $k \in K$; and for each $g$ the map $hK \mapsto g \cdot (hK)$ is an automorphism of the group $H/K$, with inverse given by $g^{-1}$.
- Let $K \le H$ and $K' \le H'$ be normal subgroups of $G$. A *$G$-isomorphism* from $H/K$ to $H'/K'$ is an isomorphism of groups $\varphi : H/K \to H'/K'$ with $\varphi(g \cdot x) = g \cdot \varphi(x)$ for all $g \in G$ and $x \in H/K$. If one exists we write $H/K \cong_G H'/K'$. This is a $W$-isomorphism in the sense of [[grp.series.operator-group]] for $W = G$ acting by conjugation, so $\cong_G$ is an equivalence relation: inverses and composites of $G$-isomorphisms are $G$-isomorphisms.
- Two normal series of $G$ of the same length $n$ are *$G$-equivalent* if there is a bijection $\sigma$ of $\lbrace 0, \dots, n - 1 \rbrace$ with $G_i / G_{i+1} \cong_G H_{\sigma(i)} / H_{\sigma(i)+1}$ for every $i$.
- If $G$ has a chief series, its *chief length* is the length of any chief series of $G$; by [[grp.series.chief-jordan-holder]] all have the same length.

Three things in the definition are easy to lose. The subgroups that may be inserted must be normal in $G$, not only in the term above. A chief factor is a pair $K < H$, and remembers the action of $G$; two chief factors can be isomorphic as groups without being $G$-isomorphic ([[grp.series.false-isomorphic-chief-factors-are-g-isomorphic]]). And the minimal normal subgroups of $G$ are exactly the chief factors $N/1$.

<!-- unit: kind=theorem id=grp.series.chief-iff-minimal-normal-factors check=attacked -->
**Theorem (chief series by their factors).** Let $G$ be any group.

1. Let $K < H$ be normal subgroups of $G$. Then $H/K$ is a chief factor of $G$ if and only if $H/K$ is a minimal normal subgroup of $G/K$ ([[grp.series.minimal-normal-subgroup]]).
2. Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a normal series without repeated terms. The following are equivalent.
   - (i) The series is a chief series.
   - (ii) For each $i < n$, no normal subgroup $X$ of $G$ satisfies $G_{i+1} < X < G_i$; that is, each $G_i/G_{i+1}$ is a chief factor of $G$.
   - (iii) For each $i < n$, $G_i / G_{i+1}$ is a minimal normal subgroup of $G / G_{i+1}$.
   - (iv) The series is a $W$-composition series of $G$ for $W = G$ acting on itself by conjugation ([[grp.series.operator-composition-series]]).

No finiteness is assumed. The hypothesis "without repeated terms" is part of the definition of a chief series and of a $W$-composition series; a series with a repeated term is neither, although (ii) read literally would not notice a repetition.

<!-- unit: kind=theorem id=grp.series.chief-series-exists check=attacked -->
**Theorem (existence for finite groups).** Let $G$ be a finite group.

1. A normal series of $G$ without repeated terms has length at most $\log_2 |G|$.
2. Every normal series of $G$ without repeated terms has a refinement that is a chief series. In particular $G$ has a chief series.
3. Every normal subgroup of $G$ is a term of some chief series of $G$, and every chief factor $H/K$ of $G$ is a factor of some chief series of $G$.

Finiteness cannot be dropped: $\mathbb{Z}$ has normal series and no chief series ([[grp.series.eg-integers-have-no-chief-series]]). It is not necessary either: an infinite simple group $S$ has the chief series $S > 1$. For a group that is only assumed to have a chief series, parts 2 and 3 still hold, and the bound in part 1 is replaced by the chief length (part 2 of [[grp.series.chief-jordan-holder]]).

<!-- unit: kind=theorem id=grp.series.chief-jordan-holder check=attacked -->
**Theorem (Jordan–Hölder for chief series).** Let $G$ be a group that has a chief series, finite or not.

1. Any two chief series

$$G = G_0 > G_1 > \cdots > G_n = 1 \qquad \text{and} \qquad G = H_0 > H_1 > \cdots > H_m = 1$$

   of $G$ are $G$-equivalent: $n = m$, and there is a bijection $\sigma$ of $\lbrace 0, \dots, n - 1 \rbrace$ with $G_i / G_{i+1} \cong_G H_{\sigma(i)} / H_{\sigma(i)+1}$ for every $i$.
2. Let $n$ be the chief length of $G$. Every normal series of $G$ without repeated terms has length at most $n$ and has a refinement that is a chief series. Consequently every normal subgroup of $G$ is a term of a chief series, and every chief factor of $G$ is $G$-isomorphic to a factor of any given chief series of $G$.

Part 1 says more than the Jordan–Hölder theorem for composition series ([[grp.series.jordan-holder]]) would say for these series: the matched factors are isomorphic by isomorphisms that commute with conjugation by $G$. So a chief series determines, up to order, not only the groups $G_i/G_{i+1}$ but the way $G$ acts on each of them. Proof A below proves both parts for every group with a chief series; Proof B proves part 1 in the same generality; Proof C proves part 1 for finite groups.

<!-- unit: kind=theorem id=grp.series.chief-factor-structure check=attacked -->
**Theorem (the structure of chief factors).**

1. Let $H/K$ be a chief factor of a group $G$, and suppose that the group $H/K$ is finite. Then exactly one of the following holds.
   - (A) $H/K$ is abelian. Then it is an elementary abelian $p$-group of order $p^k$ for a prime $p$ and some $k \ge 1$. Written additively it is a vector space over $\mathbb{F}_p$ on which each $g \in G$ acts as an invertible linear map, and the only subspaces carried into themselves by every $g \in G$ are $0$ and $H/K$.
   - (B) $H/K$ is not abelian. Then it is the internal direct product of non-abelian simple subgroups $T_1, \dots, T_k$, $k \ge 1$, isomorphic to one another; these are all the minimal normal subgroups of the group $H/K$; and the action of $G$ permutes them transitively.

   In both cases $H/K \cong S \times \cdots \times S$ ($k$ factors) for a simple group $S$.
2. Let $G$ be finite and let $G = G_0 > G_1 > \cdots > G_n = 1$ be a chief series. For each $i < n$ write the factor $G_i / G_{i+1}$ as an internal direct product of $k_i \ge 1$ simple subgroups, all isomorphic to one simple group $S_i$; this is possible by part 1. Then the series has a refinement that is a composition series of $G$, in which the $k_i$ factors between $G_i$ and $G_{i+1}$ are all isomorphic to $S_i$.
3. Consequently the composition factors of a finite group $G$ are the simple groups $S_i$, with $S_i$ counted $k_i$ times for each $i$; and the composition length is $l(G) = k_0 + k_1 + \cdots + k_{n-1} \ge n$. In particular $S_i$ and $k_i$ do not depend on how the factor was written as a product: applied to the group $G_i/G_{i+1}$ alone, the Jordan–Hölder theorem says that its composition factors are $k_i$ copies of $S_i$.

Part 1 needs only that the one factor $H/K$ is finite; without that it fails (see the remark on $\mathbb{Q}$ after [[grp.series.minimal-normal-subgroup]]). In a finite solvable group only case (A) occurs ([[grp.solvable.chief-factors-elementary-abelian]]).

<!-- unit: kind=definition id=grp.series.centraliser-of-a-chief-factor check=attacked -->
**Definition (the centraliser of a chief factor; central chief factors).** Let $K \le H$ be normal subgroups of $G$. The *centraliser of $H/K$ in $G$* is

$$C_G(H/K) = \lbrace g \in G : g h g^{-1} h^{-1} \in K \text{ for all } h \in H \rbrace ,$$

the set of elements of $G$ that act as the identity on $H/K$ by conjugation. (Since $K$ is normal, $xK = yK$ exactly when $x y^{-1} \in K$; so $g \cdot (hK) = hK$ exactly when $g h g^{-1} h^{-1} \in K$.) For $K = 1$ it is the ordinary centraliser $C_G(H)$ ([[grp.cosets.centraliser]]).

A chief factor $H/K$ of $G$ is *central* if $C_G(H/K) = G$, that is, if $H/K \le Z(G/K)$. This is the notion used in [[grp.nilpotent.chief-factors-central]].

<!-- unit: kind=theorem id=grp.series.chief-factor-centraliser-properties check=attacked -->
**Theorem (centralisers of chief factors).** Let $K \le H$ be normal subgroups of a group $G$, and write $C = C_G(H/K)$.

1. $C$ is a normal subgroup of $G$ containing $K$, and $C/K = C_{G/K}(H/K)$. The map sending $g$ to the automorphism $hK \mapsto g \cdot (hK)$ is a homomorphism $G \to \operatorname{Aut}(H/K)$ with kernel $C$, so $G/C$ is isomorphic to a subgroup of $\operatorname{Aut}(H/K)$.
2. Let $H/K$ be a chief factor. If $H/K$ is abelian then $H \le C$. If $H/K$ is not abelian then $H \cap C = K$.
3. Let $H/K$ be a central chief factor. Then $H/K$ has prime order.
4. If $K' \le H'$ are normal subgroups of $G$ with $H/K \cong_G H'/K'$, then $C_G(H/K) = C_G(H'/K')$.

The converse of part 3 fails: $A_3/1$ is a chief factor of $S_3$ of order $3$ that is not central. The converse of part 4 fails even for chief factors that are isomorphic as groups ([[grp.series.false-equal-centralisers-means-g-isomorphic]]). By part 4 and the chief Jordan–Hölder theorem, the multiset of centralisers of the factors of a chief series does not depend on the chief series chosen.

## Proofs

<!-- unit: kind=proof id=grp.series.chief-iff-minimal-normal-factors.proof-correspondence-of-normal-subgroups of=grp.series.chief-iff-minimal-normal-factors check=attacked -->
**Proof of the theorem on chief series by their factors.**

*Idea.* A normal subgroup of $G$ strictly between $K$ and $H$ is the same thing as a normal subgroup of $G/K$ strictly inside $H/K$; and a proper refinement by normal subgroups is the same thing as one normal subgroup strictly between two consecutive terms.

*Part 1.* By the correspondence theorem ([[grp.homs.correspondence]]), $X \mapsto X/K$ is a bijection from the subgroups of $G$ containing $K$ to the subgroups of $G/K$; it preserves strict inclusion, and $X \trianglelefteq G$ exactly when $X/K \trianglelefteq G/K$. In particular $H/K$ is a normal subgroup of $G/K$, and it is not trivial because $K < H$. The normal subgroups of $G/K$ contained in $H/K$ are the $X/K$ with $X \trianglelefteq G$ and $K \le X \le H$. So the only such subgroups are $K/K$ and $H/K$ exactly when the only normal subgroups $X$ of $G$ with $K \le X \le H$ are $K$ and $H$. The first statement says that $H/K$ is a minimal normal subgroup of $G/K$, the second that $H/K$ is a chief factor.

*Part 2, (i) $\Leftrightarrow$ (ii).* Suppose (ii) fails: $G_{i+1} < X < G_i$ for some $i$ and some $X \trianglelefteq G$. Inserting $X$ between $G_i$ and $G_{i+1}$ gives a normal series that refines the given one, and the refinement is proper because $X$ is not a term of the given series: the terms are strictly decreasing, so the only terms $Y$ with $G_{i+1} \le Y \le G_i$ are $G_{i+1}$ and $G_i$. So (i) fails. Conversely suppose (i) fails, and take a proper refinement that is a normal series. It has a term $X$ that is not a term of the given series. In the refinement, $X$ stands between the places matched to two consecutive terms $G_i$ and $G_{i+1}$ of the given series, so $G_{i+1} \le X \le G_i$; and $X$ equals neither. As $X \trianglelefteq G$, (ii) fails.

*(ii) $\Leftrightarrow$ (iii).* This is part 1 applied to $K = G_{i+1} < H = G_i$ for each $i$.

*(ii) $\Leftrightarrow$ (iv).* By part 2 of [[grp.series.special-cases-of-operators]], for $W = G$ acting by conjugation the $W$-subgroups are the normal subgroups of $G$, and the $W$-composition series of $G$ are the normal series without repeated terms into which no normal subgroup of $G$ can be inserted. That is (ii). $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.series.refinement]], [[grp.series.special-cases-of-operators]].
*Packaging.* Direct; each equivalence is proved through the contrapositive of both directions or by unwinding definitions. The move in part 1 is [[tech.lift-from-a-quotient]].

<!-- unit: kind=proof id=grp.series.chief-series-exists.proof-refine-until-the-length-bound of=grp.series.chief-series-exists check=attacked -->
**Proof A of existence: refine until the length bound stops you.**

*Idea.* Each strict step of a series at least doubles the order, so a series without repeated terms cannot be long. A normal refinement of greatest length cannot be refined further.

*Part 1.* Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a normal series without repeated terms. Each index $[G_i : G_{i+1}]$ is at least $2$, and $|G|$ is the product of these $n$ indices (part 2 of [[grp.series.order-from-factors]]). So $|G| \ge 2^n$, that is, $n \le \log_2 |G|$.

*Part 2.* Let $\mathcal{S}$ be a normal series of $G$ without repeated terms. Consider all normal series of $G$ without repeated terms that refine $\mathcal{S}$. There is at least one, $\mathcal{S}$ itself, and by part 1 their lengths are bounded; choose one, $\mathcal{T}$, of greatest length. Suppose $\mathcal{T}$ had a proper refinement $\mathcal{T}'$ that is a normal series. Delete from $\mathcal{T}'$ every term equal to the term before it. The result $\mathcal{T}''$ is a normal series without repeated terms; every term of $\mathcal{T}$ is still a term of it, so it refines $\mathcal{T}$ and hence $\mathcal{S}$; and it has a term that is not a term of $\mathcal{T}$, so it is longer than $\mathcal{T}$. That contradicts the choice of $\mathcal{T}$. So $\mathcal{T}$ has no proper refinement that is a normal series: it is a chief series refining $\mathcal{S}$. For the last sentence, apply this to the series $G > 1$ if $G \ne 1$, and to the series of length $0$ if $G = 1$.

*Part 3.* Let $N \trianglelefteq G$. Delete the repeated terms from $G \ge N \ge 1$ and refine the result to a chief series by part 2; $N$ is a term of it. Let $H/K$ be a chief factor. Delete the repeated terms from $G \ge H > K \ge 1$ and refine to a chief series. Its terms are normal in $G$, and none lies strictly between $K$ and $H$; so $H$ and $K$ are consecutive terms and $H/K$ is a factor of it. $\blacksquare$

*Uses.* [[grp.series.order-from-factors]], [[grp.series.refinement]].
*Packaging.* Direct for part 1; part 2 chooses an extremal object ([[tech.choose-an-extremal-object]]) and argues by contradiction.

<!-- unit: kind=proof id=grp.series.chief-series-exists.proof-minimal-normal-subgroup-and-induction of=grp.series.chief-series-exists check=attacked -->
**Proof B of existence (part 2): a minimal normal subgroup at the bottom, and induction.**

*Idea.* Put a minimal normal subgroup $N$ of $G$ under the last non-trivial term, refine the image of the series in the smaller group $G/N$ by induction, and pull back.

We prove part 2 by strong induction on $|G|$; parts 1 and 3 are as in Proof A (part 3 uses only part 2). If $|G| = 1$ the only series without repeated terms has length $0$ and is a chief series. Let $|G| > 1$ and let $G = G_0 > G_1 > \cdots > G_n = 1$ be a normal series without repeated terms, so $n \ge 1$ and $G_{n-1} \ne 1$. By part 1 of [[grp.series.minimal-normal-subgroup-exists]] there is a minimal normal subgroup $N$ of $G$ with $N \le G_{n-1}$. Then

$$G/N = G_0/N > G_1/N > \cdots > G_{n-1}/N \ge N/N = 1$$

is a normal series of $G/N$ ([[grp.homs.correspondence]]); the last two terms are equal exactly when $G_{n-1} = N$, and in that case delete the last one. The result is a normal series of $G/N$ without repeated terms. As $|G/N| < |G|$, the induction hypothesis gives a chief series of $G/N$ refining it. By the correspondence theorem its terms are $X_j / N$ for normal subgroups $G = X_0 > X_1 > \cdots > X_k = N$ of $G$, every $G_i$ with $i \le n - 1$ is among the $X_j$, and no normal subgroup of $G$ lies strictly between $X_{j+1}$ and $X_j$, because none of $G/N$ lies strictly between $X_{j+1}/N$ and $X_j/N$. Finally no normal subgroup of $G$ lies strictly between $1$ and $N$, by minimality of $N$. So

$$G = X_0 > X_1 > \cdots > X_k = N > 1$$

satisfies (ii) of [[grp.series.chief-iff-minimal-normal-factors]] and is a chief series; it contains every $G_i$, so it refines the given series. $\blacksquare$

*Uses.* [[grp.series.minimal-normal-subgroup-exists]], [[grp.homs.correspondence]], [[grp.series.chief-iff-minimal-normal-factors]].
*Packaging.* Strong induction on the order of $G$ ([[tech.induct-on-the-order]], through [[tech.take-a-minimal-normal-subgroup]]).

**The two proofs of existence compared.** Proof A works from the given series and never looks inside the group: it needs only a bound on the length of normal series without repeated terms, so it works word for word in any group where such a bound is known, and with the chief length as the bound it gives part 2 of the chief Jordan–Hölder theorem. Proof B builds the series from the bottom, one minimal normal subgroup at a time, and shows what a chief series *is*: a tower of minimal normal subgroups of successive quotients. It needs induction on the order, so it is tied to finite groups, but it is the form in which chief series are used, for instance when a property is proved for $G/N$ first and then for $G$.

<!-- unit: kind=proof id=grp.series.chief-jordan-holder.proof-operator-groups-under-conjugation of=grp.series.chief-jordan-holder check=attacked -->
**Proof A of the chief Jordan–Hölder theorem: operators.**

*Idea.* Let $G$ act on itself by conjugation. Then the admissible subgroups are the normal subgroups, a chief series is a composition series for this operator structure, and the theorem is the Jordan–Hölder theorem for groups with operators.

Let $W = G$, with $g \in W$ acting on $G$ as $c_g$. By (iv) of [[grp.series.chief-iff-minimal-normal-factors]], the chief series of $G$ are its $W$-composition series.

*Part 1.* By part 3 of [[grp.series.operator-jordan-holder]], any two $W$-composition series of $G$ are $W$-equivalent: they have the same length, and there is a bijection $\sigma$ of the factors with $G_i/G_{i+1} \cong_W H_{\sigma(i)}/H_{\sigma(i)+1}$. The operator $g$ acts on a factor $G_i / G_{i+1}$ by $x G_{i+1} \mapsto c_g(x) G_{i+1} = (g x g^{-1}) G_{i+1}$ ([[grp.series.operator-composition-series]]), which is the action by conjugation of the definition. So a $W$-isomorphism of factors is a $G$-isomorphism, and the two chief series are $G$-equivalent.

*Part 2.* A normal series of $G$ is a $W$-series. By part 4 of [[grp.series.operator-jordan-holder]], a $W$-series of $G$ has at most $n$ non-trivial factors, where $n$ is the length of a $W$-composition series, that is, the chief length. A normal series without repeated terms has only non-trivial factors, so its length is at most $n$. Now the argument of part 2 of Proof A of [[grp.series.chief-series-exists]] applies with the bound $n$ in place of $\log_2 |G|$: among the normal series without repeated terms that refine a given one, one of greatest length is a chief series. The two consequences follow as in part 3 of that proof: a normal subgroup $N$ is a term of a chief series refining $G \ge N \ge 1$ (with repeated terms deleted); a chief factor $H/K$ is a factor of a chief series refining $G \ge H > K \ge 1$, and by part 1 it is $G$-isomorphic to a factor of any other chief series. $\blacksquare$

*Uses.* [[grp.series.operator-jordan-holder]], [[grp.series.operator-composition-series]], [[grp.series.chief-iff-minimal-normal-factors]], the argument of [[grp.series.chief-series-exists.proof-refine-until-the-length-bound]].
*Packaging.* Direct: a special case of a theorem already proved. The move is [[tech.carry-over-by-analogy]], carried out once and for all in [[grp.series.operator-jordan-holder]].

<!-- unit: kind=proof id=grp.series.chief-jordan-holder.proof-refinement-of-normal-series of=grp.series.chief-jordan-holder check=attacked -->
**Proof B of part 1: the refinement grid of two normal series.**

*Idea.* Refine each chief series by the other, as in Schreier's theorem. All subgroups in the grid are normal in $G$, so the refinements are normal series and the isomorphisms between matched factors commute with conjugation. A chief series cannot be properly refined, so each refinement is the series it came from, with repetitions.

*Step 1: perspective quotients of normal subgroups are $G$-isomorphic.* Let $A, B, C, D$ be normal subgroups of $G$ with $B \le A$, $D \le C \le A$, $A = BC$ and $D = B \cap C$; so $A/B$ and $C/D$ are perspective ([[grp.series.perspective-factors]]). The isomorphism between them is $\varphi : C/D \to A/B$, $cD \mapsto cB$ ([[grp.homs.second-isomorphism]]). For $g \in G$ and $c \in C$,

$$\varphi\big(g \cdot (cD)\big) = \varphi\big((g c g^{-1}) D\big) = (g c g^{-1}) B = g \cdot (cB) = g \cdot \varphi(cD) .$$

So $\varphi$ is a $G$-isomorphism.

*Step 2: the grid.* If $G = 1$ both series have length $0$. Otherwise $n, m \ge 1$. Write $\mathcal{G}$ and $\mathcal{H}$ for the two chief series and form the refinement grid of [[grp.series.butterfly-grid]]:

$$G_{i,j} = G_{i+1} (G_i \cap H_j) \quad (0 \le i < n,\ 0 \le j \le m), \qquad H_{j,i} = H_{j+1} (H_j \cap G_i) \quad (0 \le j < m,\ 0 \le i \le n) .$$

Each $G_{i,j}$ and $H_{j,i}$ is normal in $G$, being built from normal subgroups by intersections and products ([[grp.series.refinement-of-normal-series]]). By part 1 of the grid theorem, $G_i = G_{i,0} \ge G_{i,1} \ge \cdots \ge G_{i,m} = G_{i+1}$. By part 3, for $i < n$ and $j < m$ the quotients $G_{i,j}/G_{i,j+1}$ and $H_{j,i}/H_{j,i+1}$ are both perspective to $X_{i,j}/Y_{i,j}$, where $X_{i,j} = G_i \cap H_j$ and $Y_{i,j} = (G_{i+1} \cap H_j)(G_i \cap H_{j+1})$ are again normal in $G$. In each of the two perspectivities Step 1 gives a $G$-isomorphism, whichever of the two cases of the definition applies, since the inverse of a $G$-isomorphism is a $G$-isomorphism. Composing the two,

$$G_{i,j}/G_{i,j+1} \ \cong_G\ H_{j,i}/H_{j,i+1} \qquad (i < n,\ j < m). \qquad (\ast)$$

*Step 3: use that the series are chief.* Fix $i < n$. Each $G_{i,j}$ is a normal subgroup of $G$ with $G_{i+1} \le G_{i,j} \le G_i$, so by (ii) of [[grp.series.chief-iff-minimal-normal-factors]] it equals $G_i$ or $G_{i+1}$. The chain $G_{i,0} \ge \cdots \ge G_{i,m}$ starts at $G_i$ and ends at $G_{i+1} \ne G_i$, so there is exactly one index $j = \tau(i) < m$ with $G_{i,j} = G_i$ and $G_{i,j+1} = G_{i+1}$. For this $j$ the quotient $G_{i,j}/G_{i,j+1}$ is $G_i/G_{i+1}$, and for every other $j < m$ it is trivial. In the same way, for each $j < m$ there is exactly one $i = \rho(j) < n$ with $H_{j,i}/H_{j,i+1}$ non-trivial, and that quotient is $H_j/H_{j+1}$.

By $(\ast)$, $G_{i,j}/G_{i,j+1}$ is trivial exactly when $H_{j,i}/H_{j,i+1}$ is. The first is non-trivial exactly when $j = \tau(i)$, the second exactly when $i = \rho(j)$. So $j = \tau(i)$ if and only if $i = \rho(j)$: the maps $\tau$ and $\rho$ are inverse bijections between $\lbrace 0, \dots, n-1 \rbrace$ and $\lbrace 0, \dots, m-1 \rbrace$. Hence $n = m$, and $(\ast)$ with $j = \tau(i)$ reads $G_i/G_{i+1} \cong_G H_{\tau(i)}/H_{\tau(i)+1}$. $\blacksquare$

*Uses.* [[grp.series.butterfly-grid]], [[grp.series.refinement-of-normal-series]], [[grp.series.perspective-factors]], [[grp.homs.second-isomorphism]], [[grp.series.chief-iff-minimal-normal-factors]].
*Packaging.* Direct. Step 1 is [[tech.slide-across-the-diamond]] with the action of $G$ carried along.

<!-- unit: kind=proof id=grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups of=grp.series.chief-jordan-holder check=attacked -->
**Proof C of part 1, for finite groups: two minimal normal subgroups.**

*Idea.* Induct on the order. Two chief series with the same bottom term $M$ are compared in $G/M$. If the bottom terms $M \ne N$ differ, build two further chief series that agree above $MN$ and end $MN > M > 1$ and $MN > N > 1$; their last two factors are the same up to a swap, because $MN/M \cong_G N$ and $MN/N \cong_G M$.

Let $G$ be finite. We prove by strong induction on $|G|$ that any two chief series of $G$ are $G$-equivalent. If $|G| = 1$ there is only the series of length $0$. Let $|G| > 1$, and let $\mathcal{G} : G = G_0 > \cdots > G_n = 1$ and $\mathcal{H} : G = H_0 > \cdots > H_m = 1$ be chief series; $n, m \ge 1$. Put $M = G_{n-1}$ and $N = H_{m-1}$. By (iii) of [[grp.series.chief-iff-minimal-normal-factors]] both are minimal normal subgroups of $G$.

*Step 1: passing to $G/M$.* Let $K \le H$ and $K' \le H'$ be normal subgroups of $G$ that contain $M$. The third isomorphism theorem gives an isomorphism $\theta : (H/M)/(K/M) \to H/K$, $(hM)(K/M) \mapsto hK$ ([[grp.homs.third-isomorphism]]). The group $G/M$ acts on the left side by conjugation, and $\theta$ carries the action of $gM$ to the action of $g$: the coset $(hM)(K/M)$ is sent by $gM$ to $(g h g^{-1} M)(K/M)$, whose image under $\theta$ is $(g h g^{-1})K = g \cdot (hK)$. So if $(H/M)/(K/M)$ and $(H'/M)/(K'/M)$ are $(G/M)$-isomorphic by $\psi$, then $H/K \cong_G H'/K'$ by $\theta' \psi \theta^{-1}$.

*Step 2: two chief series with the same bottom term are $G$-equivalent.* Suppose $M = N$. By the correspondence theorem and (ii) of [[grp.series.chief-iff-minimal-normal-factors]], $G/M = G_0/M > \cdots > G_{n-1}/M = 1$ and $G/M = H_0/M > \cdots > H_{m-1}/M = 1$ are chief series of $G/M$. As $|G/M| < |G|$, they are $(G/M)$-equivalent by the induction hypothesis: $n - 1 = m - 1$, and there is a bijection $\sigma$ of $\lbrace 0, \dots, n-2 \rbrace$ matching $(G/M)$-isomorphic factors. By Step 1, $G_i/G_{i+1} \cong_G H_{\sigma(i)}/H_{\sigma(i)+1}$ for $i \le n - 2$. Extend $\sigma$ by $\sigma(n-1) = n-1$; the last factors of the two series are both $M/1$. So $\mathcal{G}$ and $\mathcal{H}$ are $G$-equivalent.

*Step 3: different bottom terms.* Suppose $M \ne N$. By part 2 of [[grp.series.minimal-normal-subgroups-commute]], $M \cap N = 1$, and $MN$ is a normal subgroup of $G$. By [[x.grp.series.minimal-normal-subgroups.04]], applied to the minimal normal subgroup $M$ and the normal subgroup $N$, which does not contain $M$: $MN/N$ is a minimal normal subgroup of $G/N$, and $m \mapsto mN$ is an isomorphism $M \to MN/N$ that commutes with conjugation by $G$. So $MN/N$ is a chief factor of $G$ (part 1 of [[grp.series.chief-iff-minimal-normal-factors]]) and $MN/N \cong_G M/1$. Exchanging the roles of $M$ and $N$: $MN/M$ is a chief factor of $G$ and $MN/M \cong_G N/1$.

The finite group $G/MN$ has a chief series ([[grp.series.chief-series-exists]]). Its terms are $L_j/MN$ for normal subgroups $G = L_0 > L_1 > \cdots > L_k = MN$ of $G$, with no normal subgroup of $G$ strictly between consecutive terms ([[grp.homs.correspondence]]). Therefore

$$\mathcal{T}_M : G = L_0 > \cdots > L_k = MN > M > 1 \qquad \text{and} \qquad \mathcal{T}_N : G = L_0 > \cdots > L_k = MN > N > 1$$

are chief series of $G$, by (ii) of [[grp.series.chief-iff-minimal-normal-factors]]. They have the same length $k + 2$ and the same factors $L_j/L_{j+1}$ for $j < k$; the last two factors of $\mathcal{T}_M$ are $MN/M \cong_G N$ and $M$, and those of $\mathcal{T}_N$ are $MN/N \cong_G M$ and $N$. Matching each $L_j / L_{j+1}$ with itself and exchanging the last two places shows that $\mathcal{T}_M$ and $\mathcal{T}_N$ are $G$-equivalent.

Now $\mathcal{G}$ and $\mathcal{T}_M$ have the same bottom term $M$, so they are $G$-equivalent by Step 2; likewise $\mathcal{H}$ and $\mathcal{T}_N$. $G$-equivalence of series is transitive, since bijections and $G$-isomorphisms can be composed. So $\mathcal{G}$, $\mathcal{T}_M$, $\mathcal{T}_N$, $\mathcal{H}$ are all $G$-equivalent. $\blacksquare$

*Uses.* [[grp.series.chief-iff-minimal-normal-factors]], [[grp.series.minimal-normal-subgroups-commute]], [[x.grp.series.minimal-normal-subgroups.04]], [[grp.series.chief-series-exists]], [[grp.homs.correspondence]], [[grp.homs.third-isomorphism]].
*Packaging.* Strong induction on the order of $G$ ([[tech.induct-on-the-order]], [[tech.take-a-minimal-normal-subgroup]]); the comparison through $MN$ is [[tech.slide-across-the-diamond]].

**The three proofs compared.** Proofs A and B are one idea, Schreier's refinement of each series by the other; Proof A quotes it in the generality of groups with operators, and Proof B carries it out for normal series, where the only new point is Step 1: the isomorphism of the second isomorphism theorem commutes with conjugation when all four subgroups are normal. Both work for every group that has a chief series, and Proof A also gives part 2. Proof C is a different idea. It never refines anything; it compares two series only at their bottom ends and lets induction do the rest, so it needs finiteness (or at least induction on something), and it proves only part 1. What it shows that the others hide is where the reordering of factors comes from: a single exchange $MN > M > 1$ against $MN > N > 1$ inside the direct product $M \times N$. It is the proof for composition series by two maximal normal subgroups ([[grp.series.two-maximal-normal-subgroups]]) turned upside down, with minimal normal subgroups for maximal ones and the product $MN$ for the intersection. Proof A generalises furthest, to any set of operators.

<!-- unit: kind=proof id=grp.series.chief-factor-structure.proof-minimal-normal-subgroup-of-a-quotient of=grp.series.chief-factor-structure check=attacked -->
**Proof of the theorem on the structure of chief factors.**

*Idea.* A chief factor $H/K$ is a minimal normal subgroup of $G/K$, so everything known about finite minimal normal subgroups applies to it. A direct product of $k$ simple groups has a chain of $k$ normal subgroups with those simple groups as factors.

*Part 1.* By part 1 of [[grp.series.chief-iff-minimal-normal-factors]], $N = H/K$ is a minimal normal subgroup of $\bar G = G/K$, and it is finite. Apply [[grp.series.abelian-or-centreless-minimal-normal]] to $N$ in $\bar G$. Conjugation by $gK$ on $N$ is the action of $g$ on $H/K$, so "normal in $\bar G$", "carried into itself by every conjugation" and "conjugate in $\bar G$" translate into the statements about the action of $G$. Cases (A) and (B) of that theorem are (A) and (B) here. In case (A), an elementary abelian group of order $p^k$ is isomorphic to $C_p \times \cdots \times C_p$ with $k$ factors.

*Part 2.* Such a decomposition exists in both cases of part 1: in case (B) it is given there, and in case (A) an elementary abelian group of order $p^k$ is the internal direct product of $k$ subgroups of order $p$ (a basis of the vector space); both are covered by part 2 of [[grp.series.minimal-normal-subgroup]], applied to the finite minimal normal subgroup $G_i/G_{i+1}$ of $G/G_{i+1}$. Fix $i < n$, write $N = G_i/G_{i+1}$ and $k = k_i$, and let $N$ be the internal direct product of the simple subgroups $T_1, \dots, T_k$, each isomorphic to $S_i$. Put $P_j = T_1 T_2 \cdots T_j$ for $0 \le j \le k$, so $P_0 = 1$ and $P_k = N$. Each $T_l$ is normal in $N$, so each $P_j$ is a normal subgroup of $N$ ([[grp.cosets.normal-intersection-and-product]]), and $P_{j-1} \le P_j = P_{j-1} T_j$. By the definition of an internal direct product of several subgroups ([[grp.products.internal-product-of-many]]), $P_{j-1} \cap T_j = 1$. So by the second isomorphism theorem

$$P_j / P_{j-1} = P_{j-1} T_j / P_{j-1} \cong T_j / (T_j \cap P_{j-1}) = T_j \cong S_i .$$

Let $X_{i,j}$ be the subgroup of $G_i$ containing $G_{i+1}$ with $X_{i,j}/G_{i+1} = P_j$. Then

$$G_i = X_{i,k} > X_{i,k-1} > \cdots > X_{i,0} = G_{i+1},$$

each $X_{i,j-1}$ is normal in $X_{i,j}$ (it is even normal in $G_i$, by the correspondence theorem in $G_i$), and $X_{i,j}/X_{i,j-1} \cong P_j/P_{j-1} \cong S_i$ by the relative form of the third isomorphism theorem (part 4 of [[grp.homs.third-isomorphism]]). Inserting the subgroups $X_{i,j}$, $0 < j < k_i$, for every $i$ gives a subnormal series of $G$ that refines the chief series and whose factors are simple: a composition series ([[grp.series.composition-series]]), with $k_i$ factors isomorphic to $S_i$ between $G_i$ and $G_{i+1}$.

*Part 3.* By [[grp.series.jordan-holder]] the composition factors of $G$ are the factors of any one composition series, so they are those of the series just built. Its length is $k_0 + \cdots + k_{n-1}$, and each $k_i \ge 1$. For the last sentence: the chain $N = P_k > P_{k-1} > \cdots > P_0 = 1$ of part 2 is a composition series of the group $N = G_i/G_{i+1}$ with $k_i$ factors isomorphic to $S_i$, and by the Jordan–Hölder theorem every composition series of $N$ has these factors. $\blacksquare$

*Uses.* [[grp.series.chief-iff-minimal-normal-factors]], [[grp.series.abelian-or-centreless-minimal-normal]], [[grp.series.minimal-normal-subgroup]], [[grp.products.internal-product-of-many]], [[grp.cosets.normal-intersection-and-product]], [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]], [[grp.series.jordan-holder]].
*Packaging.* Direct. The move in part 1 is [[tech.work-in-a-quotient]]. No second proof with a different idea was found for part 1: every route passes through the structure of minimal normal subgroups, which has three proofs of its own in [[grp.series.minimal-normal-subgroup]]. For part 2 there is a second packaging: a finite group has a composition series through any subnormal series without repeated terms ([[grp.series.composition-series-through-a-normal-subgroup]]), and the factors between $G_i$ and $G_{i+1}$ are the composition factors of $S_i^{k_i}$, which are $k_i$ copies of $S_i$ by [[grp.series.composition-factors-of-products]].

<!-- unit: kind=proof id=grp.series.chief-factor-centraliser-properties.proof-kernel-of-the-action-on-the-factor of=grp.series.chief-factor-centraliser-properties check=attacked -->
**Proof of the theorem on centralisers of chief factors.**

*Idea.* $C_G(H/K)$ is the kernel of the action of $G$ on $H/K$. The centre of $H/K$ is a subgroup that the action cannot move, so for a chief factor it is everything or nothing; and when the action is trivial, no subgroup of $H/K$ can be moved.

*Part 1.* For $g \in G$ let $\theta_g$ be the map $hK \mapsto g \cdot (hK)$, an automorphism of $H/K$ by the definition in [[grp.series.chief-series]]. For $g, g' \in G$, $\theta_{g g'}(hK) = (g g' h g'^{-1} g^{-1})K = \theta_g(\theta_{g'}(hK))$, so $g \mapsto \theta_g$ is a homomorphism $\theta : G \to \operatorname{Aut}(H/K)$ ([[grp.homs.automorphism-group]]). Its kernel is the set of $g$ with $g \cdot (hK) = hK$ for all $h \in H$, which is $C$ by the remark in the definition. So $C \trianglelefteq G$, and $G/C$ is isomorphic to the image of $\theta$ ([[grp.homs.first-isomorphism]]). If $g \in K$ then $g h g^{-1} h^{-1} = g (h g^{-1} h^{-1}) \in K$ because $K \trianglelefteq G$; so $K \le C$. Finally $gK$ commutes with $hK$ in $G/K$ exactly when $g h g^{-1} h^{-1} \in K$; so $gK \in C_{G/K}(H/K)$ exactly when $g \in C$, that is, $C/K = C_{G/K}(H/K)$.

*Part 2.* For $h \in H$, the coset $hK$ lies in the centre of $H/K$ exactly when $h x h^{-1} x^{-1} \in K$ for all $x \in H$, that is, when $h \in C$. So $Z(H/K) = (H \cap C)/K$. The centre $Z(H/K)$ is characteristic in $H/K$ ([[grp.homs.centre-characteristic]]), and $H/K \trianglelefteq G/K$, so $Z(H/K) \trianglelefteq G/K$ ([[grp.homs.characteristic-in-normal]]). As $H/K$ is a minimal normal subgroup of $G/K$ (part 1 of [[grp.series.chief-iff-minimal-normal-factors]]), $Z(H/K)$ is $H/K$ or trivial. In the first case $H/K$ is abelian and $H \cap C = H$, that is, $H \le C$. In the second case $H/K$ is not abelian, since it is not trivial, and $H \cap C = K$.

*Part 3.* Let $C = G$. Then every $g \in G$ fixes every element of $H/K$, so every subgroup $Y$ of $H/K$ satisfies $g \cdot Y = Y$, which says that $Y$ is normal in $G/K$. By minimality of $H/K$ in $G/K$, the only subgroups of $H/K$ are $1$ and $H/K$, and $H/K \ne 1$. By part 1 of [[grp.homs.simple-abelian]], $H/K$ is cyclic of prime order.

*Part 4.* Let $\varphi : H/K \to H'/K'$ be a $G$-isomorphism, and write $\theta_g$, $\theta'_g$ for the automorphisms of $H/K$ and $H'/K'$ given by $g$. The condition on $\varphi$ is $\varphi \theta_g = \theta'_g \varphi$, that is, $\theta'_g = \varphi \theta_g \varphi^{-1}$. So $\theta'_g$ is the identity exactly when $\theta_g$ is: $C_G(H'/K') = C_G(H/K)$. $\blacksquare$

*Uses.* [[grp.homs.automorphism-group]], [[grp.homs.first-isomorphism]], [[grp.homs.centre-characteristic]], [[grp.homs.characteristic-in-normal]], [[grp.series.chief-iff-minimal-normal-factors]], [[grp.homs.simple-abelian]].
*Packaging.* Direct. Part 1 is [[tech.act-on-normal-subgroup-by-automorphisms]] applied to the normal subgroup $H/K$ of $G/K$; part 2 is [[tech.pass-through-a-characteristic-subgroup]]; part 4 is [[tech.transport-structure-along-an-isomorphism]]. One idea; no second proof is given.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-chief-series-of-standard-groups check=attacked,script -->
**Example (the chief series of eight standard groups).** In each case the chief series are the chains of normal subgroups from $G$ to $1$ that cannot be made longer, so they are read off the list of normal subgroups.

- **$C_{12} = \langle x \rangle$.** Every subgroup is normal, and there is one subgroup of each order $1, 2, 3, 4, 6, 12$, the subgroup of order $d$ containing the subgroup of order $d'$ exactly when $d'$ divides $d$ ([[grp.foundations.subgroups-of-cyclic]]). A chain cannot be made longer exactly when each step has prime index. The chains are given by their orders: $12 > 6 > 3 > 1$, $12 > 6 > 2 > 1$ and $12 > 4 > 2 > 1$. So there are **three** chief series, with factors, from the top, $C_2, C_2, C_3$; then $C_2, C_3, C_2$; then $C_3, C_2, C_2$. In an abelian group the chief series are the composition series.
- **$D_4$.** The normal subgroups are $1$, $\langle r^2 \rangle$, the three subgroups $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ of order $4$, and $D_4$; each subgroup of order $4$ contains $r^2$. So there are **three** chief series $D_4 > X > \langle r^2 \rangle > 1$, one for each $X$ of order $4$, and every chief factor has order $2$.
- **$Q_8$.** The subgroups are $1$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$, all normal ([[grp.zoo.q8-subgroup-lattice]]). Again **three** chief series $Q_8 > X > \lbrace \pm 1 \rbrace > 1$, with all factors of order $2$.
- **$A_4$.** **One** chief series, $A_4 > V_4 > 1$ (the pair), with factors $C_3$ and $C_2 \times C_2$.
- **$S_4$.** The normal subgroups are $1 < V_4 < A_4 < S_4$ ([[grp.zoo.s4-normal-series]]), a single chain. **One** chief series, $S_4 > A_4 > V_4 > 1$, with factors $C_2$, $C_3$, $C_2 \times C_2$ ([[grp.series.eg-chief-series-of-s4]]).
- **$D_6$.** By [[grp.zoo.dn-normal-subgroups]] with $n = 6$ the normal subgroups are $1$, $\langle r^3 \rangle$ of order $2$, $\langle r^2 \rangle$ of order $3$, the three subgroups $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, sr \rangle$ of order $6$, and $D_6$. All three subgroups of order $6$ contain $\langle r^2 \rangle$. Only $\langle r \rangle$ contains $r^3$: a subgroup containing $r^2$ and $r^3$ contains $r$, and $\langle r \rangle$ has order $6$ already. So there are **four** chief series: $D_6 > \langle r \rangle > \langle r^3 \rangle > 1$, with factors $C_2, C_3, C_2$, and $D_6 > X > \langle r^2 \rangle > 1$ for the three $X$ of order $6$, with factors $C_2, C_2, C_3$.
- **$S_5$.** The normal subgroups are $1$, $A_5$, $S_5$ ([[grp.zoo.s5-normal-subgroups-and-subgroups]]). **One** chief series, $S_5 > A_5 > 1$, with factors $C_2$ and $A_5$. It is also the only composition series.
- **$A_5 \times C_2$.** Write $A = A_5 \times 1$ and $Z = 1 \times C_2$. Let $N \trianglelefteq A_5 \times C_2$. Then $N \cap A$ is a normal subgroup of $A$, so it is $1$ or $A$ because $A_5$ is simple ([[grp.zoo.a5-normal-subgroups]]). If $N \cap A = A$ then $N$ is $A$ or the whole group, as $A$ has index $2$. If $N \cap A = 1$ then $N$ and $A$ are normal subgroups meeting only in $e$, so they commute elementwise ([[grp.cosets.disjoint-normals-commute]]), and $N$ lies in the centraliser of $A$, which is $Z(A_5) \times C_2 = Z$ (part 1 of [[grp.products.centre-of-product]], and $Z(A_5) = 1$). So the normal subgroups are $1$, $Z$, $A$ and the whole group, and there are **two** chief series: $A_5 \times C_2 > A > 1$ with factors $C_2, A_5$, and $A_5 \times C_2 > Z > 1$ with factors $A_5, C_2$.

In every case with more than one chief series, the series have the same length and the same factors in a different order, as [[grp.series.chief-jordan-holder]] says.

<!-- unit: kind=example id=grp.series.eg-chief-factors-of-s4 check=attacked,script -->
**Example (the three chief factors of $S_4$ and how $S_4$ acts on them).** The chief series is $S_4 > A_4 > V_4 > 1$. Let $t = (1\,2\,3)$ and $u = (1\,2)$.

- *$S_4/A_4$, of order $2$.* A group of order $2$ has only the identity automorphism, so every element acts as the identity: $C_{S_4}(S_4/A_4) = S_4$, and the factor is central.
- *$A_4/V_4$, of order $3$, generated by $tV_4$.* Elements of $A_4$ act as the identity, because $A_4/V_4$ is abelian: for $g, h \in A_4$, $g h g^{-1} h^{-1} \in V_4$. The transposition $u$ does not: $u t u^{-1} = (2\,1\,3) = t^{-1}$, so $u \cdot (tV_4) = t^{-1}V_4 \ne tV_4$. Hence $C_{S_4}(A_4/V_4)$ contains $A_4$ and is not $S_4$, so it is $A_4$. The quotient $S_4/A_4$ of order $2$ acts on $C_3$ by inversion: this factor is not central.
- *$V_4/1$, of order $4$.* The centraliser is $C_{S_4}(V_4) = V_4$ (shown in [[x.grp.series.minimal-normal-subgroups.02]]), so $S_4/V_4$, of order $6$, acts faithfully on $V_4$. Conjugation by $t$ permutes $a, b, c$ cyclically ($a \mapsto c \mapsto b \mapsto a$) and conjugation by $u$ fixes $a$ and exchanges $b$ and $c$, so all six permutations of $a, b, c$ occur. No subgroup of order $2$ of $V_4$ is kept by all of them.

The three centralisers are $S_4$, $A_4$ and $V_4$. This is the picture of the structure theorem: two factors of prime order, on which the group acts through a cyclic group (of orders $1$ and $2$), and one factor $C_2 \times C_2$, a plane over $\mathbb{F}_2$ on which the group acts with no invariant line.

*Refining to a composition series.* $V_4 = \langle a \rangle \times \langle b \rangle$, so inserting $\langle a \rangle$ gives $S_4 > A_4 > V_4 > \langle a \rangle > 1$, a composition series with factors $C_2, C_3, C_2, C_2$: the chief factor $C_2 \times C_2$ has split into its two simple factors (part 2 of [[grp.series.chief-factor-structure]]). The inserted term is normal in $V_4$ and not in $S_4$. So $S_4$ has chief length $3$ and composition length $4$.

<!-- unit: kind=example id=grp.series.eg-central-and-non-central-chief-factors check=attacked,script -->
**Example (central and non-central chief factors).**

- *$D_4$ and $Q_8$: all central.* Every chief factor has order $2$, and a group of order $2$ has no automorphism besides the identity.
- *$S_3 > A_3 > 1$.* The top factor $S_3/A_3$ has order $2$ and is central. The bottom factor $A_3 = \langle (1\,2\,3) \rangle$ is not: $(1\,2)(1\,2\,3)(1\,2)^{-1} = (1\,3\,2)$. Its centraliser is $C_{S_3}(A_3) = A_3$.
- *$A_4 > V_4 > 1$.* The top factor $A_4/V_4$ is central: it is the whole of the abelian group $A_4/V_4$. The bottom factor $V_4$ is not central, since $t = (1\,2\,3)$ moves $a$; its centraliser $C_{A_4}(V_4)$ contains $V_4$ and not $t$, and a subgroup of $A_4$ containing $V_4$ has order $4$ or $12$, so it is $V_4$.

In general the top factor $G/G_1$ of a chief series is central exactly when $G/G_1$ is abelian, and then it has prime order (part 3 of [[grp.series.chief-factor-centraliser-properties]]). A finite group all of whose chief factors are central is nilpotent, and conversely ([[grp.nilpotent.chief-factors-central]]).

<!-- unit: kind=example id=grp.series.eg-integers-have-no-chief-series check=attacked -->
**Non-example (the integers have normal series and no chief series).** $\mathbb{Z}$ is abelian, so every series is a normal series. Its subgroups are the $n\mathbb{Z}$ ([[grp.zoo.z-subgroups]]). Let $\mathbb{Z} = G_0 > G_1 > \cdots > G_k = 0$ be a series without repeated terms; $k \ge 1$, and the last non-zero term is $G_{k-1} = n\mathbb{Z}$ with $n \ge 1$. Then $2n\mathbb{Z}$ is a subgroup with $0 < 2n\mathbb{Z} < n\mathbb{Z}$, and inserting it gives a proper refinement that is a normal series. So no series of $\mathbb{Z}$ is a chief series. Put differently: $\mathbb{Z}$ has no minimal normal subgroup to stand at the bottom ([[grp.series.eg-groups-without-minimal-normal-subgroups]]). For abelian groups, chief series are composition series, and an abelian group has one only if it is finite ([[grp.series.abelian-composition-series]]).

An infinite group can have a chief series: an infinite simple group $S$ ([[grp.series.eg-infinite-simple-group]]) has $S > 1$.

<!-- unit: kind=false-statement id=grp.series.false-every-composition-series-is-a-chief-series check=attacked,script -->
**False: "a composition series of a finite group is a chief series."**

*Why it is tempting.* Both are described as series that cannot be refined, and a composition series is the finer of the two.

*Witness.* In $D_4$,

$$D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$$

is a composition series: each step has index $2$, so each term is normal in the one before and each factor has order $2$. It is not a chief series, because it is not a normal series: $r s r^{-1} = r^2 s \notin \langle s \rangle$.

*Where the argument fails.* "Cannot be refined" means two different things. In a composition series the inserted subgroup would only have to be normal in the term above it; in a chief series it, and every term, must be normal in $G$. A composition series passes the stronger test of having nothing to insert, but its own terms need not qualify as terms of a chief series. What is true: a composition series all of whose terms are normal in $G$ is a chief series, and a chief series all of whose factors are simple is a composition series (Exercise 17).

*$8$ is the least order of a witness.* In an abelian group every subgroup is normal, so a composition series is a normal series without repeated terms; a normal subgroup strictly between two consecutive terms $G_{i+1} < X < G_i$ would give the proper non-trivial normal subgroup $X/G_{i+1}$ of the simple group $G_i/G_{i+1}$; so it is a chief series. A group of order less than $8$ is abelian or isomorphic to $S_3$: orders $1, 2, 3, 5, 7$ give cyclic groups, groups of order $4$ are abelian ([[grp.pgroups.order-p-squared]]), and a group of order $6$ is cyclic or isomorphic to $S_3$ ([[grp.classification.order-6]]). In $S_3$ the term after $S_3$ in a composition series is a normal subgroup with simple quotient, so it is $A_3$; hence the only composition series is $S_3 > A_3 > 1$, which is a chief series.

<!-- unit: kind=false-statement id=grp.series.false-chief-factors-are-simple check=attacked,script -->
**False: "the chief factors of a finite group are simple groups."**

*Why it is tempting.* The factors of a composition series are simple, and a chief factor $H/K$ has "nothing normal in between". The tempting argument: a normal subgroup of $H/K$ is $X/K$ with $K \le X \le H$, so $X$ is $K$ or $H$.

*Witness.* $A_4 > V_4 > 1$: the chief factor $V_4/1$ is not simple.

*Where the argument fails.* At "so $X$ is $K$ or $H$". A normal subgroup of the group $H/K$ is $X/K$ with $X$ normal in $H$; the definition of a chief factor excludes only those $X$ that are normal in $G$. Here $X = \langle a \rangle$ is normal in $V_4$ and not in $A_4$. What is true is [[grp.series.chief-factor-structure]]: a finite chief factor is a direct product of copies of one simple group.

*$12$ is the least order of a witness.* If $H/K$ is a chief factor of $G$ that is not simple, then $H/K$ is a minimal normal subgroup of $G/K$ that is not simple, and such a group has order at least $12$ ([[grp.series.false-minimal-normal-subgroup-is-simple]]). So $|G| \ge |G/K| \ge 12$.

<!-- unit: kind=false-statement id=grp.series.false-isomorphic-chief-factors-are-g-isomorphic check=attacked,script -->
**False: "two chief factors of $G$ that are isomorphic as groups are $G$-isomorphic."**

*Why it is tempting.* The Jordan–Hölder theorem for composition series speaks of isomorphic factors, and a chief factor is a group.

*Witness.* $G = S_3 \times C_3$, with $x = ((1\,2\,3), e)$, $w = ((1\,2), e)$ and $y = (e, z)$ for a generator $z$ of $C_3$. The subgroups $M_1 = \langle x \rangle = A_3 \times 1$ and $M_2 = \langle y \rangle = 1 \times C_3$ are normal of order $3$, hence minimal normal, so $M_1/1$ and $M_2/1$ are chief factors, both cyclic of order $3$. But $w x w^{-1} = x^{-1}$, so $M_1$ is not central, while $M_2 \le Z(G)$ is central. A $G$-isomorphism $\varphi : M_1 \to M_2$ would give $\varphi(x^{-1}) = \varphi(w \cdot x) = w \cdot \varphi(x) = \varphi(x)$, so $\varphi(x)^2 = e$ and $\varphi(x) = e$, which is impossible. (Equally: their centralisers differ, $\langle x, y \rangle$ of order $9$ against $G$, contradicting part 4 of [[grp.series.chief-factor-centraliser-properties]].) The two chief series $G > \langle x, y \rangle > M_1 > 1$ and $G > \langle x, y \rangle > M_2 > 1$ both have factors $C_2, C_3, C_3$; the chief Jordan–Hölder theorem matches the bottom factor $M_1$ of the first with the *middle* factor $\langle x, y \rangle / M_2$ of the second, which is also inverted by $w$.

*Where the argument fails.* A chief factor carries the action of $G$, and the theorem for chief series asserts that this finer information is an invariant. Isomorphism as groups forgets it.

*$18$ is the least order of a witness.* Let $X$ and $Y$ be chief factors of a finite group $G$ that are isomorphic as groups and not $G$-isomorphic. Fix a chief series of $G$. By part 2 of [[grp.series.chief-jordan-holder]], $X$ is $G$-isomorphic to one of its factors and $Y$ to another one (not the same, as $X \not\cong_G Y$). The order of $G$ is the product of the orders of the factors of the series ([[grp.series.order-from-factors]]), so $|X|^2 = |X| \cdot |Y|$ divides $|G|$. Next, $X$ and $Y$ are not both central: if they were, both would have prime order (part 3 of [[grp.series.chief-factor-centraliser-properties]]), $G$ would fix every element of each, and every isomorphism of groups $X \to Y$ would be a $G$-isomorphism. Say $X$ is not central. Then $G/C_G(X)$ is a non-trivial group isomorphic to a subgroup of $\operatorname{Aut}(X)$, so $|X| \ge 3$, and $|G/C_G(X)|$ divides $|G|$. If $|X| = 3$, then $|\operatorname{Aut}(X)| = 2$ ([[grp.zoo.cn-automorphisms]]), so $2$ divides $|G|$ as well as $9$, and $|G| \ge 18$. If $|X| = 4$, then $16$ divides $|G|$; and $|G| = 16$ is impossible, because every chief factor of a group of order $16$ has order $2$ ([[grp.pgroups.minimal-normal-order-p]], applied to $G/K$); so $|G| \ge 32$. If $|X| \ge 5$, then $|G| \ge 25$.

<!-- unit: kind=false-statement id=grp.series.false-chief-length-equals-composition-length check=attacked,script -->
**False: "the chief length of a finite group equals its composition length."**

*Why it is tempting.* Both count the steps of a series that cannot be refined, and for abelian groups, $p$-groups, $S_3$ and $S_5$ the two numbers agree.

*Witness.* $A_4$: the chief series $A_4 > V_4 > 1$ has length $2$; the composition series $A_4 > V_4 > \langle a \rangle > 1$ has length $3$. This is a witness of least order, since the two lengths differ only when some chief factor is not simple (part 3 of [[grp.series.chief-factor-structure]]), and that needs order at least $12$ ([[grp.series.false-chief-factors-are-simple]]).

*Where the argument fails.* A chief factor $S^k$ counts once in the chief length and $k$ times in the composition length. What is true: the chief length is at most the composition length, with equality exactly when every chief factor is simple (Exercise 17).

<!-- unit: kind=false-statement id=grp.series.false-characteristically-simple-factors-make-a-chief-series check=attacked,script -->
**False: "a normal series without repeated terms whose factors are all characteristically simple is a chief series."**

*Why it is tempting.* A chief factor of a finite group is a product of copies of one simple group, which is exactly a finite characteristically simple group ([[grp.series.characteristically-simple-group]]); so the property of the factors seems to characterise chief series, as simplicity of the factors characterises composition series.

*Witness.* $G = V_4$ and the series $V_4 > 1$. Its one factor $V_4 \cong C_2 \times C_2$ is characteristically simple. The series is not a chief series: $\langle a \rangle$ is normal in the abelian group $V_4$ and can be inserted. The chief series of $V_4$ are the three series $V_4 > \langle x \rangle > 1$ with $x \in \lbrace a, b, c \rbrace$.

*Where the argument fails.* Whether $H/K$ is a chief factor depends on how $G$ acts on it, not only on the group $H/K$. The same group $C_2 \times C_2$ is a chief factor of $A_4$, where conjugation leaves no subgroup of order $2$ in place, and is not a chief factor of $V_4$, where conjugation does nothing.

<!-- unit: kind=false-statement id=grp.series.false-equal-centralisers-means-g-isomorphic check=attacked,script -->
**False: "two chief factors of $G$ that are isomorphic as groups and have the same centraliser in $G$ are $G$-isomorphic."**

*Why it is tempting.* It is the converse of part 4 of [[grp.series.chief-factor-centraliser-properties]], and in the witness $S_3 \times C_3$ above the centralisers did tell the two factors apart.

*Witness.* Let $G$ be the group of the $100$ maps of $\mathbb{F}_5 \times \mathbb{F}_5$ to itself of the form

$$f_{k,u,v} : (x, y) \mapsto (2^k x + u,\ 3^k y + v), \qquad k \in \lbrace 0, 1, 2, 3 \rbrace,\ u, v \in \mathbb{F}_5 .$$

(They are closed under composition: $f_{k',u',v'} \circ f_{k,u,v} = f_{k+k',\ 2^{k'}u + u',\ 3^{k'}v + v'}$, with $k + k'$ taken modulo $4$, which is harmless because $2^4 = 3^4 = 1$ in $\mathbb{F}_5$.) Let $M = \lbrace f_{0,u,0} \rbrace$ and $N = \lbrace f_{0,0,v} \rbrace$, both of order $5$. Conjugating $f_{0,u,0}$ by $f_{k,u',v'}$ gives $f_{0,2^k u,0}$, and conjugating $f_{0,0,v}$ gives $f_{0,0,3^k v}$. So $M$ and $N$ are normal, and being of prime order they are minimal normal: $M/1$ and $N/1$ are chief factors, both cyclic of order $5$. An element $f_{k,u',v'}$ centralises $M$ exactly when $2^k = 1$ in $\mathbb{F}_5$, that is $k = 0$; and it centralises $N$ exactly when $3^k = 1$, again $k = 0$. So $C_G(M) = C_G(N) = MN$, the $25$ translations. But they are not $G$-isomorphic: an isomorphism $\varphi : M \to N$ has the form $f_{0,u,0} \mapsto f_{0,0,\lambda u}$ with $\lambda \ne 0$, and commuting with conjugation by $g = f_{1,0,0}$ would require $\lambda \cdot 2u = 3 \cdot \lambda u$ for all $u$, that is $\lambda u = 0$.

*Where the argument fails.* The centraliser records only which elements act as the identity, that is, the kernel of $G \to \operatorname{Aut}(H/K)$. Two actions with the same kernel can still differ: here $g$ acts on $M$ as multiplication by $2$ and on $N$ as multiplication by $3$, two different generators of the same group $\mathbb{F}_5^\times$.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.chief-series.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Which of the following are chief series of the group at the top? For each one that is not, name the condition of the definition that fails.

(a) $D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$. (b) $S_4 > A_4 > V_4 > 1$. (c) $S_4 > V_4 > 1$. (d) $C_{12} > C_4 > 1$, where $C_4$ is the subgroup of order $4$. (e) $D_6 > \langle r \rangle > \langle r^3 \rangle > 1$. (f) $Q_8 \ge \langle i \rangle \ge \langle i \rangle \ge \lbrace \pm 1 \rbrace \ge 1$.

<details>
<summary>Solution</summary>

(a) Not a chief series: it is not a normal series, since $r s r^{-1} = r^2 s \notin \langle s \rangle$.

(b) A chief series: the normal subgroups of $S_4$ are $1$, $V_4$, $A_4$, $S_4$ ([[grp.zoo.s4-normal-series]]), all four are terms, so there is nothing to insert.

(c) A normal series without repeated terms, but not a chief series: the normal subgroup $A_4$ lies strictly between $V_4$ and $S_4$, so $S_4 > A_4 > V_4 > 1$ is a proper refinement that is a normal series.

(d) Not a chief series: the subgroup of order $2$ is normal (the group is abelian) and lies strictly between $1$ and $C_4$.

(e) A chief series. The terms are normal: they are subgroups of the rotation subgroup ([[grp.zoo.dn-normal-subgroups]]). The indices are $2$, $3$, $2$, all prime, so by Lagrange's theorem no subgroup at all lies strictly between consecutive terms.

(f) Not a chief series: the term $\langle i \rangle$ is repeated. With the repetition deleted it is one, $Q_8 > \langle i \rangle > \lbrace \pm 1 \rbrace > 1$.

**Techniques.** None from the registry. Each part reads the definition against a known list of normal subgroups.

**Where else.** [[grp.series.eg-chief-series-of-standard-groups]]; [[grp.series.false-every-composition-series-is-a-chief-series]] for (a); the same test for composition series is in [[grp.series.composition-iff-unrefinable]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Find all chief series of $Q_8$ and of $D_6$, with the orders of their factors from the top.

<details>
<summary>Solution</summary>

*$Q_8$.* The subgroups are $1$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, $Q_8$, all normal, and each subgroup of order $4$ contains $-1$ ([[grp.zoo.q8-subgroup-lattice]]). A chain from $Q_8$ to $1$ that cannot be lengthened passes through one subgroup of order $4$ and then $\lbrace \pm 1 \rbrace$. So there are three chief series,

$$Q_8 > \langle i \rangle > \lbrace \pm 1 \rbrace > 1, \qquad Q_8 > \langle j \rangle > \lbrace \pm 1 \rbrace > 1, \qquad Q_8 > \langle k \rangle > \lbrace \pm 1 \rbrace > 1,$$

each with factors of orders $2, 2, 2$.

*$D_6$.* The normal subgroups are $1$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, sr \rangle$ and $D_6$, of orders $1, 2, 3, 6, 6, 6, 12$ ([[grp.zoo.dn-normal-subgroups]]). Every normal subgroup of order $2$ or $3$ lies in $\langle r \rangle$, of order $6$, so a chain of normal subgroups from $D_6$ to $1$ that cannot be lengthened has the form $D_6 > X > Y > 1$ with $|X| = 6$ and $|Y| \in \lbrace 2, 3 \rbrace$; and every such chain is a chief series, because its indices are prime. If $Y = \langle r^3 \rangle$, then $X \ni r^3$. The subgroups $\langle r^2, s \rangle$ and $\langle r^2, sr \rangle$ do not contain $r^3$, since a subgroup containing $r^2$ and $r^3$ contains $r = r^3 (r^2)^{-1}$, and then it contains $\langle r \rangle$, of order $6$, so it is $\langle r \rangle$. So $X = \langle r \rangle$. If $Y = \langle r^2 \rangle$, all three subgroups of order $6$ contain it. So there are four chief series:

$$D_6 > \langle r \rangle > \langle r^3 \rangle > 1 \quad (\text{orders } 2, 3, 2), \qquad D_6 > X > \langle r^2 \rangle > 1 \quad (\text{orders } 2, 2, 3)$$

for $X = \langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, sr \rangle$.

**Techniques.** None from the registry. The chief series are the longest chains in a known list of normal subgroups.

**Where else.** [[grp.series.eg-chief-series-of-standard-groups]]; the count of composition series of the same groups is in [[grp.series.counting-composition-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Find all normal subgroups and all chief series of (a) $A_4 \times C_2$ and (b) $S_3 \times C_3$. Give the factors of each chief series from the top.

<details>
<summary>Solution</summary>

(a) Let $G = A_4 \times C_2$, $A = A_4 \times 1$, $V = V_4 \times 1$ and $Z = 1 \times C_2$, generated by $z$. Let $N \trianglelefteq G$. Then $N \cap A$ is a normal subgroup of $G$ inside $A$, so a normal subgroup of $A$: it is $1$, $V$ or $A$ ([[grp.zoo.a4-normal-subgroups]]).

- If $N \cap A = 1$: $N$ and $A$ are normal subgroups meeting only in $e$, so they commute elementwise ([[grp.cosets.disjoint-normals-commute]]). So $N \le C_G(A) = Z(A_4) \times C_2 = Z$ ([[grp.products.centre-of-product]]; $Z(A_4) = 1$). Hence $N = 1$ or $N = Z$.
- If $N \cap A = A$: $A \le N$ and $[G : A] = 2$, so $N = A$ or $N = G$.
- If $N \cap A = V$: then $N/V$ is a subgroup of $G/V$ meeting $A/V$ only in the identity. $G/V = (A/V) \times (VZ/V)$ is abelian of order $6$, hence cyclic, with one subgroup of each order $1, 2, 3, 6$; the subgroup of order $3$ is $A/V$ and the subgroup of order $2$ is $VZ/V$. A subgroup meeting $A/V$ only in the identity has order $1$ or $2$. So $N = V$ or $N = VZ = V_4 \times C_2$.

All six are normal: they are products of normal subgroups of the two direct factors. So the normal subgroups are $1$, $Z$, $V$, $VZ$, $A$, $G$, of orders $1, 2, 4, 8, 12, 24$. The inclusions among them are: $Z < VZ < G$, $V < VZ$, $V < A < G$, and $1$ below all. ($Z \not\le A$ and $VZ \not\le A$ because $z \notin A$; $A \not\le VZ$ by orders.) The longest chains are

$$G > A > V > 1, \qquad G > VZ > V > 1, \qquad G > VZ > Z > 1 .$$

In each, no normal subgroup lies strictly between consecutive terms: check against the list of six. So there are three chief series, with factors $C_2, C_3, C_2 \times C_2$; then $C_3, C_2, C_2 \times C_2$; then $C_3, C_2 \times C_2, C_2$. (Here $VZ/Z \cong V \cong C_2 \times C_2$, $G/VZ$ has order $3$ and $VZ/V$ order $2$.)

(b) Let $G = S_3 \times C_3$, $S = S_3 \times 1$, $x = ((1\,2\,3), e)$, and $Y = 1 \times C_3 = \langle y \rangle$. Let $N \trianglelefteq G$; $N \cap S$ is a normal subgroup of $S$, so it is $1$, $\langle x \rangle$ or $S$.

- If $N \cap S = 1$: as in (a), $N \le C_G(S) = Z(S_3) \times C_3 = Y$, so $N = 1$ or $N = Y$.
- If $N \cap S = S$: $[G:S] = 3$ is prime, so $N = S$ or $N = G$.
- If $N \cap S = \langle x \rangle$: $G/\langle x \rangle$ is abelian of order $6$ (it is $(S/\langle x \rangle) \times (\langle x, y \rangle / \langle x \rangle)$), hence cyclic; $N/\langle x \rangle$ meets its subgroup $S/\langle x \rangle$ of order $2$ only in the identity, so it has order $1$ or $3$: $N = \langle x \rangle$ or $N = \langle x, y \rangle = A_3 \times C_3$.

So the normal subgroups are $1$, $\langle x \rangle$, $Y$, $\langle x, y \rangle$, $S$, $G$, of orders $1, 3, 3, 9, 6, 18$, and the chief series are

$$G > \langle x, y \rangle > \langle x \rangle > 1, \qquad G > \langle x, y \rangle > Y > 1, \qquad G > S > \langle x \rangle > 1,$$

with factors $C_2, C_3, C_3$; then $C_2, C_3, C_3$; then $C_3, C_2, C_3$. ($Y \not\le S$, so there is no fourth chain.)

**Techniques.** [[tech.project-onto-a-factor]], in the form of studying $N$ through its intersection with one direct factor; [[tech.trap-a-commutator-in-two-normal-subgroups]] to push a normal subgroup meeting that factor only in $e$ into its centraliser; [[tech.lift-from-a-quotient]] in the third case.

**Where else.** [[x.grp.series.minimal-normal-subgroups.02]] finds the minimal normal subgroups of $S_3 \times S_3$ the same way; [[grp.series.eg-chief-series-of-standard-groups]] for $A_5 \times C_2$; [[grp.series.false-isomorphic-chief-factors-are-g-isomorphic]] uses (b).

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** For each factor $H/K$ of the given chief series, find $C_G(H/K)$ and say whether the factor is central.

(a) $D_5 > \langle r \rangle > 1$.

(b) $F_{20} > \langle t, m^2 \rangle > \langle t \rangle > 1$, where $F_{20}$ is the group of maps $x \mapsto cx + k$ of $\mathbb{F}_5$ with $c \ne 0$, $t$ is $x \mapsto x + 1$ and $m$ is $x \mapsto 2x$.

(c) $S_3 \times C_3 > \langle x, y \rangle > \langle x \rangle > 1$, with $x = ((1\,2\,3), e)$ and $y$ a generator of $1 \times C_3$.

<details>
<summary>Solution</summary>

Two facts are used throughout. A factor of order $2$ is central, since a group of order $2$ has only the identity automorphism. And if $G/K$ is abelian then $G$ acts as the identity on every $H/K$, because $g h g^{-1} h^{-1} \in K$ for all $g, h \in G$.

(a) $D_5/\langle r \rangle$ has order $2$: central, with centraliser $D_5$. For $\langle r \rangle / 1$ the centraliser is $C_{D_5}(r)$. It contains $\langle r \rangle$; and a reflection $r^i s$ satisfies $(r^i s) r (r^i s)^{-1} = r^{-1} \ne r$. So $C_{D_5}(\langle r \rangle) = \langle r \rangle$, and the factor is not central. $D_5/\langle r \rangle \cong C_2$ acts on $C_5$ by inversion.

(b) First, $m t m^{-1}$ is the map $x \mapsto 2(2^{-1}x + 1) = x + 2$, so $m t m^{-1} = t^2$; hence $\langle t \rangle \trianglelefteq F_{20}$, and $F_{20}/\langle t \rangle$ is cyclic of order $4$, generated by the coset of $m$. The subgroup $\langle t, m^2 \rangle$ is the preimage of its subgroup of order $2$, so it is normal of order $10$, and the series is a normal series with factors of orders $2, 2, 5$, all prime; it is a chief series.

The top two factors $F_{20}/\langle t, m^2 \rangle$ and $\langle t, m^2 \rangle / \langle t \rangle$ have order $2$: both central, with centraliser $F_{20}$. For $\langle t \rangle/1$: an element $t^j m^i$ conjugates $t$ to $t^{2^i}$, which equals $t$ only when $2^i = 1$ in $\mathbb{F}_5$, that is, when $4$ divides $i$. So $C_{F_{20}}(\langle t \rangle) = \langle t \rangle$; the factor is not central, and $F_{20}/\langle t \rangle \cong C_4$ acts on $C_5$ faithfully, as the whole of $\operatorname{Aut}(C_5)$.

(c) $G/\langle x, y \rangle$ has order $2$: central. The factor $\langle x, y \rangle / \langle x \rangle$ has order $3$ and is generated by the coset of $y$; as $y \in Z(G)$, every $g$ fixes that coset, so the factor is central, with centraliser $G$. For $\langle x \rangle / 1$: $y$ and $x$ centralise $x$, and $w = ((1\,2), e)$ does not ($w x w^{-1} = x^{-1}$). So the centraliser contains $\langle x, y \rangle$, of index $2$, and is not $G$: it is $\langle x, y \rangle$, and the factor is not central.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]: each centraliser is the kernel of the action of $G$ on the factor, and the automorphism group of the factor limits the quotient $G/C$.

**Where else.** [[grp.series.eg-chief-factors-of-s4]]; [[grp.homs.n-over-c]]; [[grp.zoo.f20-data-sheet]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $H/K$ be a chief factor of a group $G$ of prime order $p$, and let $C = C_G(H/K)$.

(a) Show that $G/C$ is cyclic and that its order divides $p - 1$.
(b) Deduce that a chief factor of order $2$ is central.
(c) Let $G$ be finite and let $p$ be the smallest prime dividing $|G|$. Show that every chief factor of $G$ of order $p$ is central.
(d) Give a chief factor of prime order that is not central.

<details>
<summary>Solution</summary>

(a) By part 1 of [[grp.series.chief-factor-centraliser-properties]], $G/C$ is isomorphic to a subgroup of $\operatorname{Aut}(H/K)$. The group $H/K$ is cyclic of order $p$, and $\operatorname{Aut}(C_p)$ is isomorphic to the group of units modulo $p$ ([[grp.zoo.cn-automorphisms]]), which is cyclic of order $p - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]). A subgroup of a cyclic group of order $p - 1$ is cyclic of order dividing $p - 1$.

(b) For $p = 2$, $|G/C|$ divides $1$, so $C = G$.

(c) $|G/C|$ divides $|G|$ and divides $p - 1$. If $|G/C| > 1$, it has a prime factor $q$; then $q$ divides $|G|$ and $q \le p - 1 < p$, contradicting the choice of $p$. So $C = G$.

(d) $A_3/1$ in $S_3$: here $p = 3$, and $(1\,2)$ inverts $A_3$. In agreement with (c), $3$ is not the smallest prime dividing $6$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]; [[tech.use-the-smallest-prime-divisor]] in (c).

**Where else.** [[grp.pgroups.normal-of-order-p-central]]; the proof that the derived subgroup of a supersolvable group is nilpotent, [[grp.solvable.supersolvable-derived-subgroup]], rests on (a); Exercise 4 gives $G/C$ of orders $2$ and $4$.

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness.

(a) If $N$ is a term of a chief series of a finite group $G$, then the terms of that series from $N$ downwards form a chief series of $N$.
(b) In a finite group, every normal subgroup is a term of some chief series.
(c) In a finite abelian group, the chief series are exactly the composition series.
(d) If every chief factor of a finite group $G$ is a simple group, then every composition series of $G$ is a chief series.
(e) If $H/K$ and $H'/K'$ are $G$-isomorphic chief factors of $G$, then $H = H'$ and $K = K'$.

<details>
<summary>Solution</summary>

(a) **False.** $G = A_4$, $N = V_4$: the chief series $A_4 > V_4 > 1$ gives $V_4 > 1$, which is not a chief series of $V_4$, since $\langle a \rangle$ is a normal subgroup of $V_4$ strictly between. The terms below $N$ are normal in $G$ and so in $N$, and form a normal series of $N$ without repeated terms; but $N$ has more normal subgroups than those that are normal in $G$.

(b) **True.** Part 3 of [[grp.series.chief-series-exists]].

(c) **True.** In an abelian group every subgroup is normal, so the subnormal series and the normal series are the same series, and a refinement of one that is a subnormal series is a normal series. So "no proper refinement that is a subnormal series" and "no proper refinement that is a normal series" are the same condition; the first describes the composition series among the series without repeated terms ([[grp.series.composition-iff-unrefinable]]), the second the chief series.

(d) **False.** $D_4$: every chief factor has order $2$, and $D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$ is a composition series that is not a normal series.

(e) **False.** $G = V_4$: the chief factors $\langle a \rangle / 1$ and $V_4 / \langle b \rangle$ both have order $2$ and $G$ acts as the identity on both, so the only isomorphism between them is a $G$-isomorphism. A chief factor is a pair of subgroups; $G$-isomorphism compares the groups with their actions, not the positions.

**Techniques.** [[tech.search-the-small-groups-first]]: the witnesses are $A_4$, $D_4$ and $V_4$.

**Where else.** [[grp.series.false-every-composition-series-is-a-chief-series]]; [[grp.series.false-subgroups-inherit-composition-series]]; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $G$ be a group of order $p^n$, $p$ prime. Show that every chief factor of $G$ is central of order $p$, that every chief series of $G$ has length $n$ and is a composition series, and that $G$ has a normal subgroup of order $p^i$ for every $0 \le i \le n$.

<details>
<summary>Solution</summary>

Let $H/K$ be a chief factor of $G$. Then $G/K$ is a non-trivial finite $p$-group and $H/K$ is a minimal normal subgroup of it (part 1 of [[grp.series.chief-iff-minimal-normal-factors]]). By part 1 of [[grp.pgroups.minimal-normal-order-p]], the minimal normal subgroups of a non-trivial finite $p$-group are the subgroups of order $p$ of its centre. So $|H/K| = p$ and $H/K \le Z(G/K)$: the factor is central of order $p$.

Let $G = G_0 > G_1 > \cdots > G_m = 1$ be a chief series; one exists by [[grp.series.chief-series-exists]]. Each factor has order $p$, so $p^n = |G| = p^m$ ([[grp.series.order-from-factors]]) and $m = n$. Each factor is simple, being of prime order, and each term is normal in the one above, so the series is a composition series. Finally $|G_i| = p^{n-i}$, and $G_i \trianglelefteq G$; as $i$ runs from $0$ to $n$ these are normal subgroups of every order $p^0, \dots, p^n$.

**Techniques.** [[tech.work-in-a-quotient]]: a statement about the factor $H/K$ becomes a statement about a minimal normal subgroup of the $p$-group $G/K$.

**Where else.** [[grp.nilpotent.chief-factors-central]] proves the same for nilpotent groups; [[grp.solvable.p-groups-supersolvable]]; [[grp.pgroups.subgroups-of-every-order]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $G$ be a finite group. Show that the following are equivalent: (i) $G$ has a normal series all of whose factors are cyclic; (ii) some chief series of $G$ has all its factors of prime order; (iii) every chief series of $G$ has all its factors of prime order.

<details>
<summary>Solution</summary>

(iii) $\Rightarrow$ (ii): $G$ has a chief series ([[grp.series.chief-series-exists]]). (ii) $\Rightarrow$ (i): a chief series is a normal series, and groups of prime order are cyclic.

(ii) $\Rightarrow$ (iii): by part 1 of [[grp.series.chief-jordan-holder]] any two chief series have isomorphic factors, up to order.

(i) $\Rightarrow$ (ii). Let $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$ be a normal series with cyclic factors. Delete repeated terms; the factors that remain are still cyclic. By part 2 of [[grp.series.chief-series-exists]] the series has a refinement that is a chief series. Let $H/K$ be a factor of it. Since the chief series refines the given one, there is $i$ with $G_{i+1} \le K < H \le G_i$.

*$H/K$ is cyclic.* $H/G_{i+1}$ is a subgroup of the cyclic group $G_i/G_{i+1}$, so it is cyclic ([[grp.foundations.subgroups-of-cyclic]]), generated by some $hG_{i+1}$. By the third isomorphism theorem $H/K$ is a quotient of $H/G_{i+1}$, so it is generated by $hK$.

*$H/K$ has prime order.* $H/K$ is a finite cyclic group and a minimal normal subgroup of $G/K$. Let $Y$ be a subgroup of $H/K$. A finite cyclic group has only one subgroup of each order, so every automorphism of $H/K$ maps $Y$ onto itself: $Y$ is characteristic in $H/K$ ([[grp.homs.centre-characteristic]], part 2), hence normal in $G/K$ ([[grp.homs.characteristic-in-normal]]). By minimality $Y$ is $1$ or $H/K$. So the non-trivial group $H/K$ has no subgroups besides $1$ and itself, and it has prime order ([[grp.homs.simple-abelian]]).

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], for the subgroups of the cyclic normal subgroup $H/K$ of $G/K$.

**Where else.** A group satisfying (i) is called supersolvable; this equivalence is [[grp.solvable.supersolvable-chief-factors]], proved there in two ways. [[grp.cosets.subgroup-of-normal-cyclic]] is the same step.

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $H/K$ be a chief factor of a group $G$ and let $N$ be a normal subgroup of $G$.

(a) Show that exactly one of the following holds: $HN = KN$, or $H \cap N = K \cap N$.
(b) Show that in the second case $HN/KN$ is a chief factor of $G$ and $HN/KN \cong_G H/K$.

<details>
<summary>Solution</summary>

(a) Put $D = K(H \cap N)$. It is a product of two normal subgroups of $G$, so $D \trianglelefteq G$, and $K \le D \le H$. As $H/K$ is a chief factor, $D = H$ or $D = K$.

If $D = H$: $H = K(H \cap N) \subseteq KN$, so $HN \subseteq KN$; and $KN \subseteq HN$ since $K \le H$. So $HN = KN$.

If $D = K$: $H \cap N \le K$, so $H \cap N \le K \cap N$; and $K \cap N \le H \cap N$. So $H \cap N = K \cap N$.

Both cannot hold. Dedekind's law ([[grp.cosets.dedekind-law]]), for the subgroups $K \le H$ and $N$, gives $K(N \cap H) = KN \cap H$. If $HN = KN$ and $H \cap N = K \cap N$, then

$$H = HN \cap H = KN \cap H = K(N \cap H) = K (K \cap N) = K ,$$

contradicting $K < H$.

(b) Suppose $H \cap N = K \cap N$. The subgroups $HN$ and $KN$ are normal in $G$. Consider $\varphi : H \to HN/KN$, $h \mapsto h\,KN$. It is a homomorphism. It is surjective: for $h \in H$ and $n \in N$, $hn\,KN = h\,KN$ because $n \in KN$. Its kernel is $H \cap KN = K(H \cap N)$ by Dedekind's law, and $K(H \cap N) = K(K \cap N) = K$. So $\varphi$ induces an isomorphism $\bar\varphi : H/K \to HN/KN$, $hK \mapsto h\,KN$ ([[grp.homs.first-isomorphism]]); in particular $KN \ne HN$. It commutes with conjugation: $\bar\varphi(g \cdot hK) = (g h g^{-1})KN = g \cdot \bar\varphi(hK)$. So $HN/KN \cong_G H/K$.

It remains to see that no normal subgroup of $G$ lies strictly between $KN$ and $HN$. Let $X \trianglelefteq G$ with $KN \le X \le HN$. As $N \le X$, Dedekind's law gives $X = X \cap NH = N(X \cap H)$. Now $X \cap H$ is a normal subgroup of $G$ with $K \le X \cap H \le H$, so it is $K$ or $H$, and $X$ is $NK$ or $NH$.

**Techniques.** [[tech.apply-dedekind-modular-law]], three times; [[tech.slide-across-the-diamond]] for the isomorphism $H/(H \cap KN) \cong HN/KN$.

**Where else.** [[x.grp.series.minimal-normal-subgroups.04]] is the case $K = 1$; Step 3 of Proof C of [[grp.series.chief-jordan-holder]]; [[grp.series.butterfly-grid]]. In the first case of (a) one says that $N$ *covers* $H/K$, and in the second that it *avoids* it.

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.10 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 10.** How many chief series has (a) $C_p \times C_p$, for a prime $p$; (b) $D_4 \times C_2$?

<details>
<summary>Solution</summary>

(a) **$p + 1$.** The group is abelian of order $p^2$, so a chief series is a chain $G > L > 1$ with $|L| = p$ (Exercise 7, or directly: every subgroup is normal and the steps must have prime index). There are $p + 1$ subgroups of order $p$ ([[grp.zoo.elementary-abelian-subgroup-count]]).

(b) **$27$.** Let $G = D_4 \times C_2$, of order $16$, with $r, s$ in the first factor and $z$ the generator of the second. By Exercise 7 a chief series is a chain $G > C > B > A > 1$ of normal subgroups of orders $8, 4, 2$, and every such chain is a chief series, the indices being prime. We use $Z(G) = \langle r^2 \rangle \times \langle z \rangle$, of order $4$, and $G' = \langle r^2 \rangle \times 1$ ([[grp.products.centre-of-product]], with $Z(D_4) = D_4' = \langle r^2 \rangle$). Write $R = \langle r^2 \rangle$.

*Normal subgroups of order $2$.* A normal subgroup $\lbrace e, x \rbrace$ has $g x g^{-1} = x$ for all $g$, so it lies in $Z(G)$; conversely subgroups of the centre are normal. $Z(G) \cong C_2 \times C_2$ has three subgroups of order $2$: $R$, $\langle z \rangle$ and $\langle r^2 z \rangle$.

*Normal subgroups of order $4$ contain $r^2$.* Let $B \trianglelefteq G$ with $|B| = 4$ and suppose $r^2 \notin B$, so $B \cap G' = 1$. For $x \in B$ and $g \in G$ the commutator $x g x^{-1} g^{-1}$ lies in $B$ (as $B$ is normal) and in $G'$, so it is $e$. Hence $B \le Z(G)$, and by orders $B = Z(G)$, which contains $r^2$: a contradiction.

*Subgroups containing $R$.* $G/R \cong (D_4/R) \times C_2 \cong C_2 \times C_2 \times C_2$, in which every subgroup is normal. So the normal subgroups of $G$ of orders $4$ and $8$ containing $R$ correspond to the subgroups of orders $2$ and $4$ of $C_2^3$: seven of each ([[grp.zoo.elementary-abelian-subgroup-count]]). A subgroup of index $2$ is normal with abelian quotient, so it contains $G' = R$; hence these are all the normal subgroups of orders $4$ and $8$.

*Counting chains.* If $A = R$: the pair $B/R < C/R$ is a subgroup of order $2$ inside a subgroup of order $4$ of $C_2^3$. There are $7$ choices for $B/R$, and the subgroups of order $4$ containing it correspond to the $3$ subgroups of order $2$ of the quotient $C_2^3/(B/R) \cong C_2^2$. That gives $7 \cdot 3 = 21$ chains. If $A = \langle z \rangle$ or $A = \langle r^2 z \rangle$: $B$ contains $A$ and $r^2$, so $B \supseteq \langle A, r^2 \rangle = Z(G)$, and $B = Z(G)$ by orders. Then $C$ is one of the $3$ subgroups of order $8$ containing $Z(G)$ (again subgroups of order $2$ of $G/Z(G) \cong C_2^2$). That gives $3 + 3 = 6$ chains. In total $21 + 6 = 27$.

**Techniques.** [[tech.count-by-successive-choices]]; [[tech.trap-a-commutator-in-two-normal-subgroups]] to force a normal subgroup that misses $G'$ into the centre; [[tech.do-linear-algebra-over-fp]] for the count of lines inside planes in $C_2^3$; [[tech.lift-from-a-quotient]].

**Where else.** [[grp.series.counting-composition-series]] counts composition series in the same way; [[grp.series.eg-flags-in-c2-cubed]]; [[grp.pgroups.counting-normal-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find a finite group with (a) a chief factor isomorphic to $C_2 \times C_2 \times C_2$; (b) a chief factor that is neither abelian nor simple. In each case say why it is a chief factor.

<details>
<summary>Solution</summary>

(a) Let $V = \mathbb{F}_2^3$ with basis $e_1, e_2, e_3$, and let $T$ be the linear map with $T e_1 = e_2$, $T e_2 = e_3$, $T e_3 = e_1 + e_2$. Following $e_1$:

$$e_1 \mapsto e_2 \mapsto e_3 \mapsto e_1 + e_2 \mapsto e_2 + e_3 \mapsto e_1 + e_2 + e_3 \mapsto e_1 + e_3 \mapsto e_1 .$$

These are seven different vectors, so $T$ permutes the seven non-zero vectors of $V$ in one cycle; in particular $T$ is invertible of order $7$. Let $G$ be the group of the $56$ maps $v \mapsto T^i v + w$ of $V$ ($0 \le i < 7$, $w \in V$), and $N$ the subgroup of the $8$ translations $\tau_w : v \mapsto v + w$, isomorphic to $C_2^3$. Conjugating $\tau_w$ by $v \mapsto T^i v + w'$ gives $\tau_{T^i w}$, so $N \trianglelefteq G$. Let $1 \ne X \le N$ be normal in $G$, and $\tau_w \in X$ with $w \ne 0$. Then $X$ contains $\tau_{T^i w}$ for all $i$, that is, every $\tau_u$ with $u \ne 0$; so $X = N$. Hence $N$ is a minimal normal subgroup of $G$, and $N/1 \cong C_2^3$ is a chief factor. The chief series is $G > N > 1$.

(b) By part 1 of [[grp.series.chief-factor-structure]] such a factor is $S^k$ with $S$ non-abelian simple and $k \ge 2$, with the group permuting the $k$ factors transitively. Take the group $W$ of order $7200$ of [[grp.series.pair-v4-in-a4-and-a5-squared-with-the-swap]]: $W = B \cup \tau B$, where $B = A \times A^\ast$ is the product of the alternating groups on $\lbrace 1, \dots, 5 \rbrace$ and on $\lbrace 6, \dots, 10 \rbrace$ and $\tau = (1\,6)(2\,7)(3\,8)(4\,9)(5\,10)$. It is shown there that no normal subgroup of $W$ lies strictly between $1$ and $B$. So $B/1 \cong A_5 \times A_5$ is a chief factor of $W$: not abelian, and not simple because $A \trianglelefteq B$. The chief series is $W > B > 1$.

**Techniques.** [[tech.build-a-semidirect-product]] in (a): a vector space extended by a linear map that leaves no proper subspace in place; [[tech.do-linear-algebra-over-fp]].

**Where else.** [[x.grp.series.minimal-normal-subgroups.07]] shows that $56$ is the least order of a group with a minimal normal subgroup $C_2^3$; [[grp.solvable.minimal-normal-irreducible-action]]; [[grp.zoo.affine-group-of-fp]]. Any witness for (b) has a chief factor of order at least $60^2$.

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.12 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 12.** Write $c(G)$ for the chief length of a finite group $G$. The following argument claims to prove that $c(G) = c(N) + c(G/N)$ for every normal subgroup $N$ of $G$. Exactly one step is wrong. Which, and why? Is the claim true?

1. Let $N = N_0 > N_1 > \cdots > N_k = 1$ be a chief series of $N$, so $k = c(N)$.
2. Let $G/N = Q_0 > \cdots > Q_m = 1$ be a chief series of $G/N$, so $m = c(G/N)$, and let $M_i$ be the preimage of $Q_i$ in $G$. By the correspondence theorem each $M_i$ is normal in $G$, and no normal subgroup of $G$ lies strictly between $M_{i+1}$ and $M_i$.
3. So $G = M_0 > \cdots > M_m = N = N_0 > N_1 > \cdots > N_k = 1$ is a normal series of $G$ without repeated terms.
4. No normal subgroup of $G$ lies strictly between $N_{j+1}$ and $N_j$: it would be a normal subgroup of $N$ strictly between them, and the series in step 1 is a chief series of $N$.
5. By steps 2, 3 and 4 the series in step 3 is a chief series of $G$, of length $m + k$. So $c(G) = m + k$.

<details>
<summary>Solution</summary>

**Step 3 is wrong.** The $N_j$ are normal in $N$; nothing makes them normal in $G$, so the series need not be a normal series of $G$. (Step 4 is correct: a normal subgroup of $G$ contained in $N$ is normal in $N$. Step 5 follows from 2, 3 and 4.)

The claim is false. For $G = A_4$ and $N = V_4$: $c(V_4) = 2$ (a chief series is $V_4 > \langle a \rangle > 1$), $c(A_4/V_4) = 1$, and $c(A_4) = 2$.

*What is true.* Take a chief series of $G$ with $N$ as a term (part 3 of [[grp.series.chief-series-exists]]), say $N = G_j$. Its terms above $N$ give a chief series of $G/N$, by the correspondence theorem, so $j = c(G/N)$. Its terms from $N$ down form a normal series of $N$ without repeated terms, since they are normal in $G$ and so in $N$; by part 2 of [[grp.series.chief-jordan-holder]] applied to $N$, its length $c(G) - j$ is at most $c(N)$. So

$$c(G) = c(G/N) + (\text{number of chief factors of } G \text{ below } N) \le c(G/N) + c(N) .$$

**Techniques.** [[tech.restrict-and-project-a-series]] for the correct statement: a chief series through $N$ is cut into a series of $G/N$ and a series of $N$.

**Where else.** The same splice is valid for composition series, where only subnormality is needed: [[grp.series.splicing-series]], [[grp.series.length-additive]]. The failing step is the false statement [[grp.zoo.false-normal-in-normal-is-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.13 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 13.** In Proof C of the chief Jordan–Hölder theorem, $M \ne N$ are minimal normal subgroups of $G$, so that $M \cap N = 1$, and the proof uses that $MN/N \cong_G M$. Supply this step: write down a map $M \to MN/N$ and show that it is an isomorphism of groups that commutes with conjugation by $G$. Where is $M \cap N = 1$ used?

<details>
<summary>Solution</summary>

Let $\varphi : M \to MN/N$, $\varphi(m) = mN$. It is the restriction to $M$ of the quotient map $G \to G/N$, so it is a homomorphism. It is surjective: an element of $MN/N$ is $mnN = mN$ with $m \in M$, $n \in N$. Its kernel is $\lbrace m \in M : m \in N \rbrace = M \cap N = 1$; this is the only place where $M \cap N = 1$ is used. So $\varphi$ is an isomorphism. For $g \in G$ and $m \in M$,

$$\varphi(g \cdot m) = \varphi(g m g^{-1}) = (g m g^{-1})N = g \cdot (mN) = g \cdot \varphi(m) ,$$

where the action on $M = M/1$ is conjugation and the action on $MN/N$ is the one of the definition. So $\varphi$ is a $G$-isomorphism.

**Techniques.** [[tech.slide-across-the-diamond]]: $M/(M \cap N) \cong MN/N$, with $M \cap N = 1$.

**Where else.** [[grp.homs.second-isomorphism]]; Step 1 of Proof B of [[grp.series.chief-jordan-holder]]; Exercise 9(b).

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.14 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 14.** Let $H/K$ be a chief factor of a group $G$ and write $C = C_G(H/K)$. The lines below, put in the right order, prove that either $H \le C$ or $H \cap C = K$. Two lines do not belong to the proof. Give the order and the two lines.

- **P.** $H/K$ is a minimal normal subgroup of $G/K$, and $Y$ is a normal subgroup of $G/K$ contained in it; so $Y$ is either $H/K$ or trivial.
- **Q.** $H/K$ is a simple group, and $Y$ is a normal subgroup of it; so $Y$ is either $H/K$ or trivial.
- **R.** Put $Y = (H \cap C)/K$, a subgroup of $H/K$. For $h \in H$, the coset $hK$ is central in $H/K$ exactly when $h x h^{-1} x^{-1} \in K$ for every $x \in H$, that is, when $h \in C$. So $Y$ is the centre of $H/K$.
- **S.** If $Y$ is trivial, then $H \cap C = K$.
- **T.** The centre of a group is a characteristic subgroup of it, and $H/K$ is normal in $G/K$; so $Y$ is a normal subgroup of $G/K$.
- **U.** Since $H$ and $C$ are normal in $G$, $HC/C \cong H/(H \cap C)$.
- **V.** If $Y = H/K$, then $H \cap C = H$, that is, $H \le C$.

<details>
<summary>Solution</summary>

**R, T, P, V, S** (the last two in either order). Lines **Q** and **U** do not belong.

R comes first, because it introduces $Y$ and shows that $Y$ is the centre of $H/K$. T uses that to show that $Y$ is normal in $G/K$; P applies minimality, and needs the conclusion of T. V and S translate the two cases of P back, in either order. So the accepted answers are R, T, P, V, S and R, T, P, S, V.

Line Q would do the work of T and P together, but its first clause is false in general: a chief factor need not be simple ([[grp.series.false-chief-factors-are-simple]]). Line U is a true statement that the proof does not use.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]: the centre of $H/K$ is defined without choices, so it is normal in $G/K$ although an arbitrary normal subgroup of $H/K$ need not be.

**Where else.** Part 2 of [[grp.series.chief-factor-centraliser-properties]]; the dichotomy [[grp.series.abelian-or-centreless-minimal-normal]]; [[grp.solvable.abelian-minimal-normal-prime-exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ be a finite group with a chief series $G = G_0 > G_1 > \cdots > G_n = 1$, and put

$$F = \bigcap_{i=0}^{n-1} C_G(G_i/G_{i+1}) .$$

(a) Show that $F$ is a normal subgroup of $G$ and does not depend on the chief series chosen.
(b) Show that $F$ is nilpotent.
(c) Find $F$ for $S_3$, $A_4$ and $S_4$.

<details>
<summary>Solution</summary>

(a) Each $C_G(G_i/G_{i+1})$ is normal in $G$ (part 1 of [[grp.series.chief-factor-centraliser-properties]]), and an intersection of normal subgroups is normal. Let $G = H_0 > \cdots > H_m = 1$ be another chief series. By part 1 of [[grp.series.chief-jordan-holder]], $m = n$ and there is a bijection $\sigma$ with $G_i/G_{i+1} \cong_G H_{\sigma(i)}/H_{\sigma(i)+1}$; by part 4 of the theorem on centralisers, $C_G(G_i/G_{i+1}) = C_G(H_{\sigma(i)}/H_{\sigma(i)+1})$. So the two series give the same collection of centralisers and the same intersection.

(b) Put $F_i = F \cap G_i$. Then $F = F_0 \ge F_1 \ge \cdots \ge F_n = 1$ is a chain of subgroups of $F$. Let $x \in F_i$ and $f \in F$. Since $f \in C_G(G_i/G_{i+1})$ and $x \in G_i$, the commutator $f x f^{-1} x^{-1}$ lies in $G_{i+1}$; it also lies in $F$. So $f x f^{-1} x^{-1} \in F_{i+1}$ for all $f \in F$ and $x \in F_i$, which is the condition $[F_i, F] \le F_{i+1}$. Read from the bottom, $1 = F_n \le F_{n-1} \le \cdots \le F_0 = F$ is therefore a central series of $F$ ([[grp.nilpotent.central-series-definition]]; repeated terms are allowed there). A group with a central series is nilpotent ([[grp.nilpotent.nilpotent-group]]).

(c) Use the centralisers found in the examples.

- $S_3 > A_3 > 1$: the centralisers are $S_3$ and $A_3$, so $F = A_3$.
- $A_4 > V_4 > 1$: the centralisers are $A_4$ and $V_4$, so $F = V_4$.
- $S_4 > A_4 > V_4 > 1$: the centralisers are $S_4$, $A_4$ and $V_4$, so $F = V_4$.

**Techniques.** [[tech.restrict-and-project-a-series]]: the chief series of $G$ is intersected with $F$, and the factors of the resulting series of $F$ are central in $F$ because $F$ acts as the identity on the factors of the original.

**Where else.** $F$ is the largest nilpotent normal subgroup of $G$, the Fitting subgroup; that it equals this intersection is [[grp.nilpotent.fitting-centralises-chief-factors]], and Exercise 16 is a step towards it. [[grp.nilpotent.chief-factors-central]] is the case $F = G$. The same intersection of a series with a subgroup gives [[grp.series.series-on-subgroups-and-quotients]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $G$ be a finite group, $p$ a prime, and $P$ a normal subgroup of $G$ whose order is a power of $p$. Show that $P \le C_G(H/K)$ for every chief factor $H/K$ of $G$.

<details>
<summary>Solution</summary>

Let $H/K$ be a chief factor. The subgroup $D = K(H \cap P)$ is normal in $G$ and $K \le D \le H$, so $D = K$ or $D = H$.

*Case $D = K$.* Then $H \cap P \le K$. For $x \in P$ and $h \in H$, the commutator $x h x^{-1} h^{-1}$ lies in $P$, because $h x^{-1} h^{-1} \in P$, and in $H$, because $x h x^{-1} \in H$. So it lies in $H \cap P \le K$, and $x \in C_G(H/K)$.

*Case $D = H$.* Then $H/K = K(H \cap P)/K \cong (H \cap P)/(K \cap P)$ by the second isomorphism theorem, so $|H/K|$ divides $|P|$ and is a power of $p$, and it is greater than $1$. Let $P$ act on the set $H/K$ by conjugation, and let $Y$ be the set of fixed points: the cosets $hK$ with $x \cdot hK = hK$ for all $x \in P$. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), $|Y| \equiv |H/K| \equiv 0 \pmod p$. The identity coset is fixed, so $|Y| \ge 1$, hence $|Y| \ge p$ and $Y \ne 1$.

$Y$ is a subgroup of $H/K$, because each $x \in P$ acts as an automorphism: if $x$ fixes $u$ and $v$ it fixes $uv^{-1}$. And $Y$ is carried to itself by every $g \in G$: for $u \in Y$ and $x \in P$,

$$x \cdot (g \cdot u) = g \cdot \big( (g^{-1} x g) \cdot u \big) = g \cdot u ,$$

since $g^{-1} x g \in P$. So $Y$ is a normal subgroup of $G/K$ contained in $H/K$ and not trivial. By minimality of $H/K$ ([[grp.series.chief-iff-minimal-normal-factors]]), $Y = H/K$: every element of $P$ fixes every element of $H/K$, that is, $P \le C_G(H/K)$.

**Techniques.** [[tech.count-fixed-points-mod-p]] in the second case; [[tech.trap-a-commutator-in-two-normal-subgroups]] in the first.

**Where else.** [[grp.pgroups.normal-meets-centre]] is the same count for a $p$-group acting on a normal subgroup; with Exercise 15 this shows that every normal $p$-subgroup lies in $F$; [[grp.nilpotent.fitting-centralises-chief-factors]].

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.17 form=prove marking=judged level=2 check=attacked -->
**Exercise 17.** Let $G$ be a finite group with chief length $c$ and composition length $l$. Show that $c \le l$, and that the following are equivalent: (i) $c = l$; (ii) every chief factor of $G$ is a simple group; (iii) $G$ has a composition series all of whose terms are normal in $G$.

<details>
<summary>Solution</summary>

Fix a chief series $G = G_0 > \cdots > G_c = 1$. By parts 1 and 3 of [[grp.series.chief-factor-structure]], $G_i/G_{i+1}$ is a direct product of $k_i \ge 1$ copies of a simple group, and $l = k_0 + \cdots + k_{c-1}$. So $l \ge c$, with equality exactly when every $k_i = 1$, that is, when every factor of this chief series is simple. (A direct product of $k \ge 2$ non-trivial groups is not simple: its first factor is a proper non-trivial normal subgroup.)

(i) $\Leftrightarrow$ (ii). By the last paragraph, (i) holds exactly when every factor of the fixed chief series is simple. Every chief factor of $G$ is isomorphic to a factor of the fixed series (part 2 of [[grp.series.chief-jordan-holder]]), so that is the same as (ii).

(ii) $\Rightarrow$ (iii). The fixed chief series is a normal series with simple factors, so it is a composition series with all terms normal.

(iii) $\Rightarrow$ (i). Let $G = L_0 > \cdots > L_l = 1$ be a composition series with every $L_j \trianglelefteq G$; its length is $l$ ([[grp.series.composition-factors]]). It is a normal series without repeated terms. If $X \trianglelefteq G$ with $L_{j+1} < X < L_j$, then $X/L_{j+1}$ would be a proper non-trivial normal subgroup of the simple group $L_j/L_{j+1}$. So there is no such $X$, the series is a chief series by (ii) of [[grp.series.chief-iff-minimal-normal-factors]], and $c = l$.

**Techniques.** None from the registry. The solution reads the two lengths off one chief series by the structure theorem.

**Where else.** [[grp.series.false-chief-length-equals-composition-length]]; Exercise 7 (for $p$-groups (iii) always holds); [[grp.solvable.supersolvable-group]], where (iii) holds with factors of prime order.

</details>

<!-- unit: kind=exercise id=x.grp.series.chief-series.18 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 18.** Let $M \ne N$ be minimal normal subgroups of a group $G$, so that $MN = M \times N$.

(a) Find all minimal normal subgroups of $G$ contained in $MN$ when $G = V_4$ with $M = \langle a \rangle$, $N = \langle b \rangle$; when $G = S_3 \times C_3$ with $M = A_3 \times 1$, $N = 1 \times C_3$; and when $G = C_6$ with $M$, $N$ its subgroups of orders $2$ and $3$.
(b) Guess, in terms of $M$ and $N$ as groups acted on by $G$, when $MN$ contains a minimal normal subgroup of $G$ other than $M$ and $N$.
(c) Prove your guess, and show that when there is a third one, $M$ and $N$ are abelian.
(d) How many minimal normal subgroups of $G$ does $MN$ contain?

<details>
<summary>Solution</summary>

(a) *$V_4$.* $MN = V_4$, every subgroup is normal, and the minimal ones are $\langle a \rangle$, $\langle b \rangle$ and $\langle c \rangle$: three. *$S_3 \times C_3$.* $MN = A_3 \times C_3$ has four subgroups of order $3$; a minimal normal subgroup of $G$ inside $MN$ has order $3$ or $9$, and $MN$ itself is not minimal, so the candidates are these four. By Exercise 3(b) the only normal subgroups of $G$ of order $3$ are $M$ and $N$: two. *$C_6$.* $MN = C_6$, and the minimal subgroups are $M$ and $N$: two.

(b) In $V_4$ the two subgroups are both central of order $2$, so $M \cong_G N$. In $S_3 \times C_3$ they are isomorphic as groups and not $G$-isomorphic ([[grp.series.false-isomorphic-chief-factors-are-g-isomorphic]]); in $C_6$ they are not isomorphic at all. Guess: **there is a third minimal normal subgroup in $MN$ exactly when $M \cong_G N$.**

(c) and (d). By [[grp.series.minimal-normal-subgroups-commute]], $M \cap N = 1$ and elements of $M$ commute with elements of $N$; every element of $MN$ is $mn$ for exactly one pair $m \in M$, $n \in N$. Call a homomorphism $\psi : M \to N$ a *$G$-homomorphism* if $\psi(g m g^{-1}) = g \psi(m) g^{-1}$ for all $g \in G$, $m \in M$. For such $\psi$ put

$$D_\psi = \lbrace m\,\psi(m) : m \in M \rbrace .$$

*Claim 1: $D_\psi$ is a minimal normal subgroup of $G$, and $D_\psi \ne N$.* It is a subgroup: $(m \psi(m))(m' \psi(m')) = m m' \psi(m)\psi(m') = (mm')\psi(mm')$, using that $\psi(m) \in N$ commutes with $m' \in M$; and $(m\psi(m))^{-1} = \psi(m)^{-1} m^{-1} = m^{-1}\psi(m^{-1})$. It is normal: $g\, m\psi(m)\, g^{-1} = (g m g^{-1})\,\psi(g m g^{-1})$. The map $\pi : D_\psi \to M$, $m\psi(m) \mapsto m$, is a bijective homomorphism commuting with conjugation. If $X \trianglelefteq G$ and $1 \ne X \le D_\psi$, then $\pi(X)$ is a non-trivial normal subgroup of $G$ inside $M$, so $\pi(X) = M = \pi(D_\psi)$ and $X = D_\psi$. Finally $D_\psi \cap N = 1$, because $m\psi(m) \in N$ forces $m \in M \cap N = 1$; so $D_\psi \ne N$.

*Claim 2: every minimal normal subgroup $D \ne N$ of $G$ inside $MN$ is $D_\psi$ for exactly one $G$-homomorphism $\psi$.* By [[grp.series.minimal-normal-subgroups-commute]], $D \cap N = 1$. Let $\pi_M : MN \to M$ and $\pi_N : MN \to N$ be the maps $mn \mapsto m$ and $mn \mapsto n$. They are homomorphisms, because $M$ and $N$ commute elementwise, and they commute with conjugation, because $g\,mn\,g^{-1} = (g m g^{-1})(g n g^{-1})$ with the first factor in $M$ and the second in $N$. The restriction of $\pi_M$ to $D$ has kernel $D \cap N = 1$, and its image is a non-trivial normal subgroup of $G$ inside $M$, so it is $M$. So for each $m \in M$ there is exactly one $n = \psi(m) \in N$ with $mn \in D$, and $\psi = \pi_N \circ (\pi_M|_D)^{-1}$ is a $G$-homomorphism with $D = D_\psi$. Different $\psi$ give different sets $D_\psi$, since $D_\psi$ determines $\psi(m)$ as the only $n$ with $mn \in D_\psi$.

*Answer to (d).* By the two claims, the minimal normal subgroups of $G$ inside $MN$ are $N$ and the $D_\psi$, one for each $G$-homomorphism $\psi : M \to N$. So their number is

$$1 + \big|\lbrace G\text{-homomorphisms } M \to N \rbrace\big| .$$

The trivial homomorphism gives $D_\psi = M$.

*Answer to (c).* A third minimal normal subgroup is a $D_\psi$ with $\psi$ not trivial. The kernel of a $G$-homomorphism $\psi$ is a normal subgroup of $G$ inside $M$ and its image is a normal subgroup of $G$ inside $N$ (both are carried to themselves by conjugation, because $\psi$ commutes with it). If $\psi$ is not trivial, the kernel is not $M$, so it is $1$, and the image is not $1$, so it is $N$: $\psi$ is a $G$-isomorphism. Conversely a $G$-isomorphism is a non-trivial $G$-homomorphism. So a third minimal normal subgroup exists exactly when $M \cong_G N$.

Suppose $\psi : M \to N$ is a $G$-isomorphism. For $n \in N$ and $m \in M$, $n m n^{-1} = m$, so $\psi(m) = \psi(n m n^{-1}) = n \psi(m) n^{-1}$. As $\psi$ is surjective, every element of $N$ commutes with every $n \in N$: $N$ is abelian, and so is $M \cong N$.

*Checks against (a).* $V_4$: the $G$-homomorphisms $\langle a \rangle \to \langle b \rangle$ are the two homomorphisms, giving $1 + 2 = 3$. $S_3 \times C_3$ and $C_6$: only the trivial one, giving $2$. For $G = C_p \times C_p$ with $M$, $N$ the two factors, all $p$ homomorphisms $C_p \to C_p$ are $G$-homomorphisms, giving the $p + 1$ subgroups of order $p$.

*What else a reader might find.* In a finite group the $G$-homomorphisms $M \to M$ of an abelian minimal normal subgroup form a finite field under pointwise multiplication and composition (this is not proved here), so when $M \cong_G N$ the count in (d) is $1 + q$ for a power $q$ of the prime $p$ with $|M| = p^k$.

**Techniques.** [[tech.project-onto-a-factor]]: a normal subgroup of $M \times N$ meeting $N$ only in $e$ is the graph of a map from its projection to $M$ into $N$.

**Where else.** [[x.grp.series.minimal-normal-subgroups.15]] and [[x.grp.series.minimal-normal-subgroups.16]]; subgroups of a direct product described by their projections and intersections, [[grp.products.goursat]]; the non-uniqueness of direct decompositions in [[grp.series.krull-remak-schmidt]] comes from the same graphs.

</details>

## Techniques in this lesson

**[[tech.carry-over-by-analogy]]: replace "subgroup" by "normal subgroup of $G$" throughout.** A chief series is to normal subgroups what a composition series is to subnormal ones, and each theorem of this lesson is the analogue of one for composition series: existence, the characterisation by factors, Jordan–Hölder. Proof A of [[grp.series.chief-jordan-holder]] makes the replacement once and for all by letting $G$ act on itself as a set of operators. Where the analogy breaks is recorded in the false statements: the factors are not simple, and the lengths differ. Where else: [[grp.series.operator-jordan-holder]]; [[grp.series.dimension-from-jordan-holder]], the same replacement with scalars as operators.

**[[tech.lift-from-a-quotient]] and [[tech.work-in-a-quotient]].** A chief factor $H/K$ of $G$ is a minimal normal subgroup of $G/K$: used in [[grp.series.chief-iff-minimal-normal-factors]], to obtain the structure of chief factors from that of minimal normal subgroups ([[grp.series.chief-factor-structure]]), and in Exercises 3, 7 and 10. Chief series of $G/N$ are pulled back to $G$ in Proof B of existence and in Proof C. Where else: [[grp.homs.correspondence]]; [[grp.solvable.chief-factors-elementary-abelian]].

**[[tech.take-a-minimal-normal-subgroup]] and [[tech.induct-on-the-order]].** Proof B of [[grp.series.chief-series-exists]] and Proof C of [[grp.series.chief-jordan-holder]] put a minimal normal subgroup at the bottom and apply induction to the quotient. Where else: [[grp.solvable.maximal-subgroup-prime-power-index]]; [[grp.series.composition-series-exists]], which inducts from the top through a maximal normal subgroup.

**[[tech.slide-across-the-diamond]].** $M \cong_G MN/N$ for two minimal normal subgroups (Proof C, Exercise 13); the $G$-isomorphism of perspective quotients (Step 1 of Proof B); $H/K \cong_G HN/KN$ when $N$ avoids $H/K$ (Exercise 9). In each case the new point is that the isomorphism of the second isomorphism theorem commutes with conjugation when the subgroups are normal in $G$. Where else: [[grp.homs.second-isomorphism]]; [[grp.series.two-maximal-normal-subgroups]]; [[grp.series.butterfly-grid]].

**[[tech.choose-an-extremal-object]].** A normal refinement of greatest length is a chief series (Proof A of existence, and part 2 of the chief Jordan–Hölder theorem). Where else: [[grp.series.minimal-normal-subgroup-exists]]; [[grp.series.composition-series-exists]].

**[[tech.act-on-normal-subgroup-by-automorphisms]].** $G \to \operatorname{Aut}(H/K)$ with kernel $C_G(H/K)$: part 1 of [[grp.series.chief-factor-centraliser-properties]], the examples for $S_4$, $S_3$ and $A_4$, Exercises 4 and 5, and the argument that $18$ is a least order. Where else: [[grp.homs.n-over-c]]; [[grp.solvable.minimal-normal-irreducible-action]].

**[[tech.pass-through-a-characteristic-subgroup]].** The centre of a chief factor is normal in $G/K$, so it is everything or trivial (part 2 of the theorem on centralisers, Exercise 14); every subgroup of a cyclic chief factor is normal in $G/K$ (Exercise 8). Where else: [[grp.series.minimal-normal-is-characteristically-simple]]; [[grp.homs.characteristic-in-normal]].

**[[tech.transport-structure-along-an-isomorphism]].** A $G$-isomorphism carries the action on one factor to the action on the other, so $G$-isomorphic factors have the same centraliser (part 4). Where else: [[grp.cosets.conjugation-preserves-structure]].

**[[tech.apply-dedekind-modular-law]].** Exercise 9: $H \cap KN = K(H \cap N)$ and $X = N(X \cap H)$. Where else: [[grp.cosets.dedekind-law]]; [[x.grp.series.minimal-normal-subgroups.04]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]].** A normal subgroup meeting a direct factor, or the derived subgroup, only in $e$ is pushed into a centraliser: the example $A_5 \times C_2$, Exercises 3 and 10, and the first case of Exercise 16. Where else: [[grp.cosets.disjoint-normals-commute]]; [[grp.series.minimal-normal-subgroups-commute]].

**[[tech.count-fixed-points-mod-p]].** Exercise 16: a normal $p$-subgroup acting on a chief factor of $p$-power order fixes a non-trivial subgroup, which is then everything. Where else: [[grp.pgroups.centre-nontrivial]]; [[grp.pgroups.normal-meets-centre]].

**[[tech.use-the-smallest-prime-divisor]].** Exercise 5(c). Where else: [[grp.pgroups.normal-of-order-p-central]].

**[[tech.count-by-successive-choices]] and [[tech.do-linear-algebra-over-fp]].** Exercise 10 counts chains of normal subgroups of $D_4 \times C_2$ as lines inside planes of $C_2^3$; Exercise 11 uses a linear map of $\mathbb{F}_2^3$ with no invariant subspace. Where else: [[grp.zoo.elementary-abelian-subgroup-count]]; [[grp.series.counting-composition-series]].

**[[tech.restrict-and-project-a-series]].** Exercise 15 intersects a chief series with $F$; Exercise 12 cuts a chief series through $N$ into a series of $N$ and a series of $G/N$. Where else: [[grp.series.series-on-subgroups-and-quotients]]; [[grp.solvable.supersolvable-closure]].

**[[tech.project-onto-a-factor]].** Exercise 3, and Exercise 18, where a minimal normal subgroup of $M \times N$ is the graph of a map $M \to N$. Where else: [[x.grp.series.minimal-normal-subgroups.15]]; [[grp.products.goursat]].

**[[tech.build-a-semidirect-product]].** Exercise 11(a), and the group of order $100$ in [[grp.series.false-equal-centralisers-means-g-isomorphic]]. Where else: [[grp.zoo.affine-group-of-fp]]; [[grp.zoo.f20]].

**[[tech.search-the-small-groups-first]] and [[tech.drop-a-hypothesis]].** The witnesses are $D_4$, $A_4$, $V_4$, $S_3 \times C_3$ and $\mathbb{Z}$; the non-example $\mathbb{Z}$ drops finiteness from the existence theorem. Where else: [[grp.zoo.counterexamples]]; [[grp.series.false-every-group-has-a-minimal-normal-subgroup]].

Exercises 1, 2 and 17 use no registry technique.

## Connections

- **What the results use.** The characterisation of chief series is the correspondence theorem ([[grp.homs.correspondence]]). Everything about the shape of a chief factor is inherited from the lesson before this one: a chief factor is a minimal normal subgroup of a quotient, so [[grp.series.minimal-normal-subgroup]] and [[grp.series.abelian-or-centreless-minimal-normal]] describe it. The chief Jordan–Hölder theorem is a special case of the theorem for groups with operators ([[grp.series.operator-jordan-holder]]), and can also be read off the refinement grid of two normal series ([[grp.series.butterfly-grid]], [[grp.series.refinement-of-normal-series]]).
- **Against composition series.** A chief series is coarser than a composition series and refines to one ([[grp.series.chief-factor-structure]]); the composition factors are the simple factors of the chief factors. The two kinds of series coincide for abelian groups, and a finite group has a series that is both exactly when its chief factors are simple (Exercise 17). Proof C is the diamond argument of [[grp.series.jordan-holder]] turned upside down ([[grp.series.two-maximal-normal-subgroups]]).
- **What uses them.** Three classes of finite groups are read off the chief factors. $G$ is solvable exactly when every chief factor is abelian ([[grp.solvable.chief-factors-elementary-abelian]]); supersolvable exactly when every chief factor has prime order ([[grp.solvable.supersolvable-chief-factors]], and Exercise 8); nilpotent exactly when every chief factor is central ([[grp.nilpotent.chief-factors-central]]). The intersection of the centralisers of the chief factors is the Fitting subgroup ([[grp.nilpotent.fitting-centralises-chief-factors]]; Exercises 15 and 16 prove the part of this that needs no theory of nilpotent groups).
- **Which groups have a chief series.** Finite groups do; $\mathbb{Z}$ does not. The general answer is in terms of the chain conditions on normal subgroups ([[grp.series.chain-conditions]]); this lesson proves only that a bound on the length of normal series is enough.
- **Easily confused.** A composition series with all terms normal in $G$ is a chief series. A chief series can have nonsimple factors, and a composition series with a term that is not normal in $G$ is not a chief series ([[grp.series.false-every-composition-series-is-a-chief-series]]); a chief factor is not simple in general; two chief factors can be isomorphic without being $G$-isomorphic, and can have the same centraliser without being $G$-isomorphic; the chief factors of a normal subgroup $N$ as a group are not the chief factors of $G$ below $N$ (Exercises 6(a) and 12).
- **Looked for and not found.** No second idea was found for the structure of chief factors beyond passing to the quotient $G/K$.

## Check record

Written 9 December 2026. **Mathematics review, 10 December 2026.** Re-derived the arguments and checked finite examples with SageMath/GAP in `lessons/audit/cas/sage/chief_series.py`. Corrected the order dependence of the centralisers and the relation between chief series and composition series with normal terms.

**Script.** `checks/chief_series.py` is plain Python with its own permutation arithmetic (products composed right to left, as in the lesson). It finds all normal subgroups of a permutation group as joins of normal closures of single elements, the chief factors as the pairs $K < H$ of normal subgroups with none strictly between, and the chief series as the longest chains. It tests $G$-isomorphism by searching for a bijective homomorphism between the two factor groups that commutes with conjugation by the generators of $G$. It asserts:

- for the pair: the normal subgroups of $A_4$ and $D_4$ by order, the one chief series of $A_4$, that no subgroup of order $2$ of $V_4$ is normal in $A_4$, and the factors of the two series;
- for the examples: the number of chief series and the factors of each, for all eight groups of the first example, with the orders of the normal subgroups of $C_{12}$, $Q_8$, $S_4$, $D_6$, $S_5$, $A_5 \times C_2$; the three centralisers in $S_4$ and the conjugations by $(1\,2\,3)$ and $(1\,2)$; that all chief factors of $D_4$, $Q_8$ and $D_4 \times C_2$ are central; the centralisers in $S_3$ and $A_4$;
- for the false statements: the witness in $D_4$; that $V_4$ is a chief factor of $A_4$; in $S_3 \times C_3$ the two minimal normal subgroups, that they are not $G$-isomorphic, their centralisers and the three chief series; that in $S_3$, $D_5$, $A_4$, $D_6$, the dicyclic group of order $12$ and $D_7$ any two chief factors that are isomorphic as groups are $G$-isomorphic; the chief lengths of $A_4$ and $S_4$; the three chief series of $V_4$; in the group of order $100$, the order, the two minimal normal subgroups, their common centraliser of order $25$, and that they are not $G$-isomorphic;
- for the theorems, on instances only: that all chief series of each of ten groups are $G$-equivalent; parts 1 to 3 of the theorem on centralisers, and the divisibility of Exercise 5(a), for every chief factor of seventeen groups;
- for the exercises: every verdict of Exercise 1; the series of Exercise 2; the normal subgroups, chief series and factors of Exercise 3; the centralisers of Exercise 4; the witnesses of Exercise 6, including the $G$-isomorphism in 6(e); the counts $p + 1$ for $p = 2, 3, 5$ and $27$ in Exercise 10, with the split $21 + 3 + 3$ and the orders of all normal subgroups of $D_4 \times C_2$; in Exercise 11 the order of $T$, its single cycle on the non-zero vectors, the order $56$, the normal subgroups of the group of order $56$ and of $W$; the lengths used in Exercise 12; in Exercise 15 the subgroup $F$ for $S_3$, $A_4$, $S_4$, that it is the same for every chief series of eleven groups, and the central series of $F$; in Exercise 18 the three answers of part (a), the equivalence and the count $1 + |\lbrace G\text{-homomorphisms} \rbrace|$ for every pair of minimal normal subgroups of ten groups.

**Tested on instances, and not marked `script`.** Exercises 7, 9, 16 and 17 are general proofs with no concrete claim of their own, so they carry no `script` check. The script nevertheless tests their statements: Exercise 7 on $D_4$, $Q_8$ and $D_4 \times C_2$; the alternative of Exercise 9(a) for every chief factor and every normal subgroup of six groups; Exercise 16 for every normal subgroup of prime power order and every chief factor of ten groups; Exercise 17 for thirteen solvable groups. Exercises 15 and 18 keep the mark for their computed parts (c) and (a); their general parts are tested on instances only.

**What the script does not check.** No proof is checked by it. The general theorems are tested only on the groups listed, all of order at most $7200$. The "least order" claims ($8$, $12$, $18$) are proofs in the text; the script checks $18$ only on six of the groups of smaller order and does not check that these are all the non-nilpotent ones. The statements about $\mathbb{Z}$ and about infinite simple groups are argued in the text only. Exercises 5, 8, 13 and 14 have no concrete claims and are not touched by the script, apart from the divisibility in 5(a).

**Departures from the plan.**

- The plan's example "central and non-central chief factors in $A_4$ (neither factor)" is wrong as stated: the top factor $A_4/V_4$ is central, because $A_4/V_4$ is abelian. The example says so, and only the factor $V_4$ is non-central.
- The plan gives [[grp.series.centraliser-of-a-chief-factor]] as a definition that also carries a claim (a central chief factor has prime order). The definition is kept under that id, and the claims are in a new theorem unit, [[grp.series.chief-factor-centraliser-properties]], with its own proof.
- The plan's first two proofs of the chief Jordan–Hölder theorem are presented as one idea (Schreier refinement) in two packagings; the third proof is said to cover finite groups and part 1 only.
- The theorem [[grp.series.chief-jordan-holder]] has a second part (bound on the length of normal series, refinement to a chief series) that the plan places only in the existence theorem for finite groups; it is stated for every group with a chief series.
- Part 1 of [[grp.series.chief-factor-structure]] is stated for a finite chief factor of any group, not only for finite groups.
- Added false statements: [[grp.series.false-characteristically-simple-factors-make-a-chief-series]] and [[grp.series.false-equal-centralisers-means-g-isomorphic]]. Added examples of exercises beyond the plan's themes: cover and avoid (Exercise 9), normal $p$-subgroups centralise every chief factor (Exercise 16), a third minimal normal subgroup (Exercise 18).
- The exercise theme "prove the chief Jordan–Hölder theorem in two ways for a group with two minimal normal subgroups" is not set as such; Exercises 13 and 18 cover the two-minimal-normal-subgroups step and what happens inside $MN$. The theme "prove: a normal series is chief iff each factor is minimal normal in the quotient" is proved as a theorem in the lesson and not set again. The theme on the intersection of the centralisers asks for "every chief factor below it is central"; Exercise 15 proves instead that the intersection is nilpotent, which is the same fact in the language of central series.
- The plan's exercise theme lists $D_n$ and $S_3 \times C_2$ among the groups whose chief series are to be found; only $D_4$, $D_5$ and $D_6 \cong S_3 \times C_2$ are done.
- The plan assumes `grp.series.subnormal-series`, which is not a unit; the lesson cites [[grp.series.subnormal-subgroup]], where series are defined.
- The plan's five technique ids are not in the registry. Registry ids are used in their place and no technique is proposed.
