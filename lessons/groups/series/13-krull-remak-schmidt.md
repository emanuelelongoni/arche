---
id: lesson.grp.series.krull-remak-schmidt
title: The Krull–Remak–Schmidt theorem
cluster: grp.series
state: draft
assumes:
  - id: grp.series.indecomposable-group
    reason: The theorem compares Remak decompositions, which are lists of indecomposable normal subgroups; the exchange step uses that an indecomposable group has no direct factor other than 1 and itself.
  - id: grp.series.direct-decomposition-exists
    reason: The proof of cancellation and several exercises start from a Remak decomposition, which exists under Max-n or Min-n.
  - id: grp.series.direct-factors-compose
    reason: The induction in the exchange theorem replaces one member of a decomposition and needs that a decomposition of G = H x K is assembled from decompositions of H and of K.
  - id: grp.series.direct-factors-and-idempotents
    reason: The projections belonging to a direct decomposition are normal idempotent endomorphisms; every proof that uses a projection quotes this.
  - id: grp.series.normal-endomorphism
    reason: The maps f_j of the exchange theorem are normal endomorphisms of an indecomposable factor, and a central endomorphism is shown to be normal.
  - id: grp.series.normal-endomorphism-properties
    reason: The exchange theorem uses that a composite of normal endomorphisms is normal and that a normal endomorphism maps normal subgroups to normal subgroups.
  - id: grp.series.fitting-lemma
    reason: Part 4 of the theorem on central automorphisms uses it to show that an injective normal endomorphism of a group with Max-n and Min-n is surjective.
  - id: grp.series.indecomposable-normal-endomorphisms
    reason: The lemma on sums of several endomorphisms uses the dichotomy - a normal endomorphism of an indecomposable group with both chain conditions is nilpotent or an automorphism.
  - id: grp.series.sum-of-endomorphisms
    reason: The projections of a decomposition add up to the identity; the lemma on several summands and the automorphism of the theorem on central automorphisms are sums in the sense of this theorem.
  - id: grp.series.sum-of-nilpotent-normal-endomorphisms
    reason: The lemma on several summands applies it to two summands at a time; this is the one place where the main theorem rests on the previous lesson's hardest result.
  - id: grp.series.indecomposable-cyclic-groups
    reason: Proof A of the theorem for finite abelian groups uses that a cyclic group of prime power order is indecomposable; Exercise 12 uses that a cyclic group has one Remak decomposition.
  - id: grp.series.chain-conditions
    reason: Every main theorem assumes Max-n and Min-n.
  - id: grp.series.chain-conditions-closure
    reason: The proof of cancellation uses that a product of two groups with Max-n and Min-n has both, and that a quotient of a group with both has both.
  - id: grp.series.decomposition-of-dihedral-groups
    reason: The example on D_6 and Exercises 2 and 7 use its two decompositions and the isomorphism of D_6 with S_3 x C_2.
  - id: grp.series.chief-jordan-holder
    reason: Exercise 10 bounds the number of indecomposable factors by the chief length, using that a normal series is no longer than a chief series.
  - id: grp.products.internal-product-of-many
    reason: A decomposition into several factors is recognised by its one-sided criterion, and every element is a product of components in exactly one way.
  - id: grp.products.internal-direct-product
    reason: The exchange theorem and Proof B of the uniqueness theorem end by recognising a direct product from two normal subgroups with product G and intersection 1.
  - id: grp.products.direct-factor-quotient
    reason: A normal subgroup of a direct factor is normal in the whole group, so a direct factor of a group with Max-n and Min-n has both; and G/H is isomorphic to K when G = H x K (Exercise 6).
  - id: grp.products.centre-of-product
    reason: The examples and Exercises 2, 11 and 19 compute the centre of a product as the product of the centres.
  - id: grp.products.cancellation
    reason: Proof B of cancellation is the proof by counting homomorphisms given there for finite groups; this lesson cites it and does not repeat it.
  - id: grp.products.hom-counts-determine-group
    reason: Proof B of cancellation and Exercise 8 rest on it.
  - id: grp.products.homs-out-of-product
    reason: Exercises 5 and 8 count homomorphisms out of a product into an abelian group as pairs.
  - id: grp.products.crt
    reason: Exercises 7, 12 and 17 split a cyclic group of composite order into cyclic groups of prime power order.
  - id: grp.cosets.centre
    reason: A central automorphism moves each element by an element of the centre.
  - id: grp.cosets.dedekind-law
    reason: Proof B of the uniqueness theorem and Exercise 13 cut a factorisation G = KM down to a subgroup containing K.
  - id: grp.homs.homomorphism
    reason: Projections, their restrictions and the maps z from G to its centre are homomorphisms.
  - id: grp.homs.inner-automorphisms
    reason: A central automorphism is one that commutes with every inner automorphism; Exercise 4 uses that the inner automorphisms form a normal subgroup of Aut(G).
  - id: grp.actions.orbit-stabiliser
    reason: The number of Remak decompositions of a finite group is counted as an orbit of the group of central automorphisms.
  - id: grp.abelian.size-of-killed-subgroup
    reason: Proof B of the theorem for finite abelian groups quotes its formula for the number of solutions of x^(p^k) = e in a product of cyclic groups.
  - id: grp.abelian.finite-structure
    reason: Exercise 12 uses the existence of a decomposition of a finite abelian group into cyclic groups of prime power order.
  - id: grp.solvable.derived-subgroup
    reason: A homomorphism into the centre has abelian image and so kills the derived subgroup; the examples and Exercises 5, 16 and 19 use this.
  - id: grp.zoo.d4
    reason: The centre and the derived subgroup of D_4 are used in the examples, in a false statement and in Exercise 5.
  - id: grp.zoo.q8
    reason: The centre and the element orders of Q_8 are used in the examples and in Exercises 5, 7 and 8.
  - id: grp.zoo.v4
    reason: The pair and three false statements use the three subgroups of order 2 of V_4.
  - id: grp.zoo.infinite-dihedral
    reason: The example of a centreless group without Min-n is a product of two infinite dihedral groups.
  - id: grp.series.indecomposability-criteria
    reason: The infinite dihedral group is shown to be indecomposable by its part 1 - any two non-trivial normal subgroups meet non-trivially.
  - id: grp.permutations.a5-simple
    reason: The example A_5 x A_5 uses that A_5 is simple, hence indecomposable and without abelian quotients.
  - id: grp.homs.first-isomorphism
    reason: Part 5 of the theorem on central automorphisms identifies the image of a homomorphism to the centre with a quotient of G.
  - id: grp.nilpotent.upper-central-series
    reason: Exercise 4 identifies the inner automorphisms that are central with the second term of the upper central series.
techniques: [tech.exchange-one-factor-at-a-time, tech.sum-to-the-identity-forces-an-automorphism, tech.homomorphisms-to-the-centre, tech.project-onto-a-factor, tech.recognise-a-product-from-inside, tech.apply-dedekind-modular-law, tech.compute-order-by-orbit-and-stabiliser, tech.abelianise, tech.do-linear-algebra-over-fp, tech.distinguish-by-an-invariant, tech.count-elements-by-order, tech.strengthen-the-statement-to-induct, tech.ask-what-the-proof-used, tech.drop-a-hypothesis, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.identify-a-quotient-by-a-surjection, tech.transport-structure-along-an-isomorphism, tech.work-in-a-quotient, tech.argue-one-prime-at-a-time]
connections:
  - from: grp.series.krull-remak-schmidt
    rel: uses
    to: grp.series.sum-of-nilpotent-normal-endomorphisms
    reason: The projections of one decomposition, restricted to an indecomposable factor of the other and projected back, are normal endomorphisms whose sum is the identity; that theorem, with the dichotomy, makes one of them an automorphism.
  - from: grp.series.krull-remak-schmidt
    rel: uses
    to: grp.series.direct-decomposition-exists
    reason: The existence theorem provides the decompositions that this theorem compares; existence needs one chain condition and uniqueness is proved here with both.
  - from: grp.series.krull-remak-schmidt
    rel: generalises
    to: grp.abelian.finite-structure
    reason: The uniqueness of the orders in a decomposition of a finite abelian group into cyclic groups of prime power order is the theorem for a finite abelian group, whose indecomposable direct factors are those cyclic groups.
  - from: grp.series.krull-remak-schmidt
    rel: same-idea-as
    to: grp.series.jordan-holder
    reason: Both say that two ways of breaking a group into pieces that cannot be broken further give the same pieces up to isomorphism and order; here the pieces are direct factors and the proof replaces one factor at a time, there the pieces are factors of a series and the proof replaces one term at a time.
  - from: grp.series.cancellation-and-roots
    rel: generalises
    to: grp.products.cancellation
    reason: Cancellation and roots for finite groups are the case of finite groups, which satisfy Max-n and Min-n; the proof here by comparing Remak decompositions works for all groups with both chain conditions.
  - from: grp.series.central-automorphism
    rel: generalises
    to: grp.products.central-automorphisms-of-product
    reason: The automorphism (g, h) -> (g f(h), h) of G x H given by a homomorphism f from H to Z(G) is the central automorphism id + z with z(g, h) = (f(h), e).
  - from: grp.series.unique-decomposition-without-central-automorphisms
    rel: specialises
    to: grp.series.remak-decompositions-and-central-automorphisms
    reason: Two Remak decompositions differ by a central automorphism, and when the only homomorphism from G to its centre is the trivial one the only central automorphism is the identity.
  - from: grp.products.aut-of-power
    rel: uses
    to: grp.series.unique-decomposition-without-central-automorphisms
    reason: Part 3 of that theorem, on the automorphisms of a direct power of a centreless indecomposable finite group, is deduced from the uniqueness of the factors as subgroups.
  - from: grp.series.false-semidirect-decompositions-are-unique
    rel: contrasts-with
    to: grp.series.krull-remak-schmidt
    reason: For decompositions as a semidirect product the normal factor is not determined up to isomorphism, as D_4 shows with C_4 and V_4.
checks:
  scripts: [checks/krull_remak_schmidt.py]
  attack: {date: "2026-12-10", objections: 4, open: 0, note: "Mathematical review with SageMath."}
---

# The Krull–Remak–Schmidt theorem

A group with a chain condition on normal subgroups is a direct product of finitely many indecomposable groups ([[grp.series.direct-decomposition-exists]]). This lesson asks how many such decompositions there are and what they have in common. The answer, for a group with both chain conditions: the factors are determined up to isomorphism and order, any factor of one decomposition can be put in the place of a suitable factor of another, and two decompositions differ by an automorphism that moves every element by an element of the centre.

Throughout, Max-n and Min-n are the ascending and descending chain conditions on normal subgroups ([[grp.series.chain-conditions]]); every finite group satisfies both. A *Remak decomposition* of a group $G \ne 1$ is a finite list of indecomposable normal subgroups of which $G$ is the internal direct product ([[grp.series.indecomposable-group]]). When two Remak decompositions are compared "as sets of subgroups", the order of the list is ignored.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-decompositions-of-v4-and-of-s3-times-s3 check=attacked,script -->
**Two groups that split into two indecomposable factors: $V_4$ and $S_3 \times S_3$.**

*Case 1: the Klein four-group.* Let $V_4 = \lbrace e, a, b, ab \rbrace$ ([[grp.zoo.v4]]). Its subgroups of order $2$ are $\langle a \rangle$, $\langle b \rangle$ and $\langle ab \rangle$. Any two of them meet only in $e$ and their product has four elements, so $V_4$ is the internal direct product of any two of them:

$$V_4 = \langle a \rangle \times \langle b \rangle = \langle a \rangle \times \langle ab \rangle = \langle b \rangle \times \langle ab \rangle .$$

A group of order $2$ is indecomposable. So $V_4$ has three Remak decompositions. They use different subgroups; each has two factors, and every factor is a cyclic group of order $2$.

*Case 2: $S_3 \times S_3$.* Let $G = S_3 \times S_3$, with $A = S_3 \times 1$ and $B = 1 \times S_3$, so that $G = A \times B$ and both factors are indecomposable ([[grp.series.decomposition-of-dihedral-groups]], part 3). To find every decomposition $G = N \times M$ with $N \ne 1$ and $M \ne 1$ one needs two normal subgroups whose orders multiply to $36$ and which meet only in $e$. The normal subgroups of $G$ are the nine products $N_1 \times N_2$ with $N_1, N_2 \in \lbrace 1, A_3, S_3 \rbrace$ and the subgroup of pairs $(\sigma, \tau)$ of equal sign; their orders are

$$1, \quad 3, \quad 3, \quad 6, \quad 6, \quad 9, \quad 18, \quad 18, \quad 18, \quad 36$$

(the script lists them). The only two of these orders other than $1$ and $36$ that multiply to $36$ are $6$ and $6$, and the two normal subgroups of order $6$ are $A$ and $B$. So $G = A \times B$ is the only way to write $G$ as a direct product of two normal subgroups other than $1$, and it is the only Remak decomposition of $G$.

**Prompt.** In both groups, every Remak decomposition has two factors. What do the decompositions of $V_4$ have in common with each other, although they use different subgroups? What more is true in $S_3 \times S_3$? The centre of $V_4$ is $V_4$ and the centre of $S_3 \times S_3$ is $1$: could that be the reason for the difference?

<details>
<summary>What the cases share</summary>

In both groups the number of factors and the isomorphism types of the factors do not depend on the decomposition: two factors, both $C_2$, for $V_4$; two factors, both $S_3$, for $S_3 \times S_3$. That is the Krull–Remak–Schmidt theorem ([[grp.series.krull-remak-schmidt]]), and it holds for every group with Max-n and Min-n.

In $S_3 \times S_3$ more is true: the factors are determined as subgroups. In $V_4$ they are not, and the three decompositions are carried to one another by automorphisms of $V_4$: for instance $a \mapsto a$, $b \mapsto ab$ carries $\langle a \rangle \times \langle b \rangle$ to $\langle a \rangle \times \langle ab \rangle$. This automorphism multiplies each element by an element of the centre. The lesson shows that two Remak decompositions always differ by an automorphism of that kind ([[grp.series.remak-decompositions-and-central-automorphisms]]), and that a group with trivial centre has no such automorphism except the identity; that is why the factors of $S_3 \times S_3$ are unique as subgroups ([[grp.series.unique-decomposition-without-central-automorphisms]]).

</details>

## Statements

**Projections.** Let a group $G$ be the internal direct product of normal subgroups $A_1, \dots, A_r$ ($r \ge 1$), so that every $x \in G$ is $x = a_1 a_2 \cdots a_r$ with uniquely determined $a_i \in A_i$, the *components* of $x$ ([[grp.products.internal-product-of-many]]). The *projection onto $A_i$ belonging to the decomposition* is the map $\varepsilon_i : G \to G$, $x \mapsto a_i$. Since $G = A_i \times B_i$, where $B_i$ is the product of the $A_k$ with $k \ne i$, the map $\varepsilon_i$ is the projection $ab \mapsto a$ of that decomposition into two factors. So by part 1 of [[grp.series.direct-factors-and-idempotents]] it is a normal idempotent endomorphism of $G$ with image $A_i$ and kernel $B_i$. It depends on $A_i$ and its complement $B_i$. Refining the decomposition of $B_i$ does not change $\varepsilon_i$. For every $x \in G$

$$x = \varepsilon_1(x)\, \varepsilon_2(x) \cdots \varepsilon_r(x) ,$$

and $\varepsilon_i(a) = a$ for $a \in A_i$, while $\varepsilon_i(a) = e$ for $a \in A_k$ with $k \ne i$.

<!-- unit: kind=theorem id=grp.series.sum-of-several-normal-endomorphisms check=attacked -->
**Lemma (a sum of several endomorphisms; when it is an automorphism).** Let $H$ be a group and let $f_1, \dots, f_s$ ($s \ge 1$) be endomorphisms of $H$ such that, for all $j \ne k$, every element of $\operatorname{im} f_j$ commutes with every element of $\operatorname{im} f_k$.

1. The map $x \mapsto f_1(x)\, f_2(x) \cdots f_s(x)$ is an endomorphism of $H$, and it does not depend on the order in which the factors are written. It is written $f_1 + \dots + f_s$. If every $f_j$ is normal, then so is $f_1 + \dots + f_s$.
2. Suppose in addition that $H$ is indecomposable and satisfies Max-n and Min-n, that every $f_j$ is normal, and that $f_1 + \dots + f_s$ is an automorphism of $H$. Then at least one $f_j$ is an automorphism of $H$.

For $s = 2$, part 1 is [[grp.series.sum-of-endomorphisms]] and part 2 is [[grp.series.sum-of-nilpotent-normal-endomorphisms]] read through the dichotomy of [[grp.series.indecomposable-normal-endomorphisms]]. Part 1 uses no hypothesis on $H$. In part 2 the hypothesis that $H$ is indecomposable cannot be dropped: the two projections of $V_4 = \langle a \rangle \times \langle b \rangle$ are normal, their sum is the identity, and neither is an automorphism. More than one $f_j$ may be an automorphism: on $C_3$ the identity is the sum of $x \mapsto x^2$ and $x \mapsto x^2$.

<!-- unit: kind=theorem id=grp.series.exchange-property check=attacked -->
**Theorem (the exchange property).**

*Part 1: one factor.* Let $G$ be a group with two direct decompositions

$$G = H \times L, \qquad G = K_1 \times K_2 \times \cdots \times K_s \quad (s \ge 1) .$$

Let $\pi$ be the projection onto $H$ belonging to the first (its kernel is $L$) and $p_j$ the projection onto $K_j$ belonging to the second. For $j = 1, \dots, s$ let $f_j : H \to H$ be the map $f_j(h) = \pi(p_j(h))$.

- (a) Each $f_j$ is a normal endomorphism of $H$; for $j \ne k$ every element of $\operatorname{im} f_j$ commutes with every element of $\operatorname{im} f_k$; and $f_1 + \dots + f_s = \mathrm{id}_H$.
- (b) If $H$ is indecomposable and satisfies Max-n and Min-n, then at least one $f_j$ is an automorphism of $H$.
- (c) Let $j$ be an index such that $f_j$ is an automorphism of $H$, and suppose that $H \ne 1$ and that $K_j$ is indecomposable. Then the restriction of $p_j$ to $H$ is an isomorphism $H \to K_j$, the restriction of $\pi$ to $K_j$ is an isomorphism $K_j \to H$, and

$$G = K_j \times L .$$

  In particular $K_j \cap L = 1$, so $K_j$ is not contained in $L$.

*Part 2: all factors in turn.* Let $G$ be a group that satisfies Max-n and Min-n, and let

$$G = H_1 \times \cdots \times H_r = K_1 \times \cdots \times K_s \qquad (r, s \ge 1)$$

be two Remak decompositions of $G$, with $p_j$ the projection onto $K_j$ belonging to the second. Then $r = s$, and the $K_j$ can be numbered so that, for every $i$ with $0 \le i \le r$,

$$G = K_1 \times \cdots \times K_i \times H_{i+1} \times \cdots \times H_r ,$$

and so that for every $i$ with $1 \le i \le r$ the restriction of $p_i$ to $H_i$ is an isomorphism $H_i \to K_i$.

Where the hypotheses enter in part 1: (a) needs nothing. (b) needs that $H$ is indecomposable with both chain conditions, and nothing about the $K_j$. (c) needs that $K_j$ is indecomposable and $H \ne 1$, and no chain condition. In (c) the conclusion is about the particular $K_j$ singled out by the automorphism $f_j$: another factor isomorphic to $H$ need not do ([[grp.series.false-any-isomorphic-factor-can-be-exchanged]]).

In part 2 the decomposition in the display is the first decomposition for $i = 0$ and the second for $i = r$; each step replaces one $H_i$ by one $K_i$ and keeps the product direct.

<!-- unit: kind=theorem id=grp.series.krull-remak-schmidt check=attacked -->
**Theorem (Krull–Remak–Schmidt).** Let $G \ne 1$ be a group that satisfies Max-n and Min-n. Then $G$ has a Remak decomposition, and if

$$G = H_1 \times \cdots \times H_r = K_1 \times \cdots \times K_s$$

are two Remak decompositions of $G$, then $r = s$ and there is a permutation $\sigma$ of $\lbrace 1, \dots, r \rbrace$ with $H_i \cong K_{\sigma(i)}$ for every $i$.

So the number of factors of a Remak decomposition and the isomorphism types of the factors, counted with multiplicity, depend only on $G$. In particular this holds for every non-trivial finite group and for every non-trivial group with a chief series ([[grp.series.composition-series-iff-chain-conditions]]).

What the theorem does not say:

- It does not say that $H_i = K_{\sigma(i)}$ as subgroups ([[grp.series.false-factors-are-unique-as-subgroups]]). When that is true is the subject of [[grp.series.unique-decomposition-without-central-automorphisms]].
- It does not say that every direct factor of $G$ is a product of some of the $H_i$ ([[grp.series.false-direct-factor-is-a-product-of-given-factors]]); a direct factor is only isomorphic to such a product (Exercise 18).
- It says nothing without the chain conditions. A group with neither may have no Remak decomposition at all ([[grp.series.eg-infinite-direct-sum-has-no-remak-decomposition]]), and the consequences drawn from the theorem below fail for such groups ([[grp.series.false-cancellation-in-all-groups]]).

Where the hypotheses are used. Existence needs one chain condition ([[grp.series.direct-decomposition-exists]]). In the comparison, both chain conditions are used for one purpose only: each $H_i$ inherits them, so that [[grp.series.sum-of-several-normal-endomorphisms]] applies to the normal endomorphisms of $H_i$. Normality of the subgroups is what makes the projections normal endomorphisms; for decompositions as a semidirect product there is no such theorem ([[grp.series.false-semidirect-decompositions-are-unique]]).

<!-- unit: kind=theorem id=grp.series.central-automorphism check=attacked -->
**Definition and theorem (central endomorphisms and central automorphisms).** Let $G$ be a group. An endomorphism $f$ of $G$ is *central* if $x^{-1} f(x) \in Z(G)$ for every $x \in G$. A *central automorphism* is an automorphism that is central. The set of central automorphisms of $G$ is written $\operatorname{Aut}_c(G)$.

1. *Central endomorphisms are the maps $\mathrm{id} + z$.* For every homomorphism $z : G \to Z(G)$ the map $\mathrm{id} + z : x \mapsto x\, z(x)$ is a central endomorphism of $G$. Every central endomorphism $f$ is of this form for exactly one $z$, namely $z(x) = x^{-1} f(x)$. Every central endomorphism is a normal endomorphism ([[grp.series.normal-endomorphism]]).
2. *Three descriptions of a central automorphism.* For an automorphism $\alpha$ of $G$ the following are equivalent:
   - (a) $\alpha$ is central;
   - (b) $\alpha$ commutes with every inner automorphism of $G$, that is, $\alpha$ is a normal endomorphism;
   - (c) $\alpha(x) Z(G) = x Z(G)$ for every $x \in G$: $\alpha$ maps every coset of the centre to itself.
3. *They form a group.* $\operatorname{Aut}_c(G)$ is the centraliser of $\operatorname{Inn}(G)$ in $\operatorname{Aut}(G)$; it is a normal subgroup of $\operatorname{Aut}(G)$.
4. *Which $\mathrm{id} + z$ are automorphisms.* The kernel of $\mathrm{id} + z$ is $\lbrace c \in Z(G) : z(c) = c^{-1} \rbrace$. So $\mathrm{id} + z$ is injective if and only if $z(c) \ne c^{-1}$ for every $c \in Z(G)$ other than $e$. If $G$ satisfies Max-n and Min-n, in particular if $G$ is finite, then $\mathrm{id} + z$ is an automorphism if and only if it is injective.
5. *When there are none.* If $Z(G) = 1$, or if $G$ has no abelian quotient other than the trivial one (that is, $G$ equals its derived subgroup; [[grp.solvable.derived-subgroup]]), then the only homomorphism $G \to Z(G)$ is the trivial one, and the only central endomorphism of $G$ is the identity.

The correspondence in part 1 is between homomorphisms and central *endomorphisms*. A central endomorphism need not be an automorphism ([[grp.series.false-every-central-endomorphism-is-an-automorphism]]), and the composite of $\mathrm{id} + z$ and $\mathrm{id} + w$ is $\mathrm{id} + z + w + z \circ w$, which is $\mathrm{id} + (z + w)$ only when $z \circ w$ is trivial. So $\operatorname{Aut}_c(G)$ is in general neither in bijection with $\operatorname{Hom}(G, Z(G))$ nor isomorphic to it; Exercise 16 gives a case in which it is both. In an abelian group every automorphism is central. The equivalence of (a), (b) and (c) was Exercise 4 of the previous lesson ([[x.grp.series.fitting-lemma.04]]); for a direct product the automorphisms of [[grp.products.central-automorphisms-of-product]] are central automorphisms.

Without a chain condition the last sentence of part 4 fails: on $\mathbb{Z}$, with $z$ the identity, $\mathrm{id} + z$ is $x \mapsto 2x$, which is injective and not surjective.

<!-- unit: kind=theorem id=grp.series.remak-decompositions-and-central-automorphisms check=attacked -->
**Theorem (two Remak decompositions differ by a central automorphism).** Let $G \ne 1$ be a group that satisfies Max-n and Min-n.

1. Let $G = H_1 \times \cdots \times H_r = K_1 \times \cdots \times K_r$ be two Remak decompositions, with projections $\pi_i$ onto $H_i$ and $p_i$ onto $K_i$, and with the $K_i$ numbered as in part 2 of [[grp.series.exchange-property]]. Then

$$\theta = p_1 \circ \pi_1 + p_2 \circ \pi_2 + \dots + p_r \circ \pi_r$$

   is defined and is a central automorphism of $G$. It is given by $\theta(h_1 h_2 \cdots h_r) = p_1(h_1)\, p_2(h_2) \cdots p_r(h_r)$ for $h_i \in H_i$, and $\theta(H_i) = K_i$ for every $i$.
2. If $\alpha$ is any automorphism of $G$ and $H_1, \dots, H_r$ is a Remak decomposition of $G$, then $\alpha(H_1), \dots, \alpha(H_r)$ is a Remak decomposition of $G$. So $\operatorname{Aut}_c(G)$ acts on the set $\mathcal{R}(G)$ of Remak decompositions of $G$, taken as sets of subgroups, and by part 1 this action is transitive.
3. If $G$ is finite and $H_1, \dots, H_r$ is one Remak decomposition of $G$, then the number of Remak decompositions of $G$, as sets of subgroups, is

$$|\mathcal{R}(G)| = \frac{|\operatorname{Aut}_c(G)|}{|S|} ,$$

   where $S$ is the set of central automorphisms $\alpha$ with $\lbrace \alpha(H_1), \dots, \alpha(H_r) \rbrace = \lbrace H_1, \dots, H_r \rbrace$.

The first sentence of part 2 holds for every group. Part 1 is where the chain conditions are used, through the exchange property, and the transitivity in part 2 and the count in part 3 rest on part 1.

<!-- unit: kind=theorem id=grp.series.unique-decomposition-without-central-automorphisms check=attacked -->
**Theorem (when the factors are unique as subgroups).**

1. *Trivial centre; no chain condition.* Let $G$ be a group with $Z(G) = 1$, and let $G = A \times B$ and $G = K \times M$ be two decompositions of $G$ into two factors. Then

$$K = (K \cap A) \times (K \cap B) .$$

   Consequently, if $G$ has a Remak decomposition $G = H_1 \times \cdots \times H_r$, then every indecomposable direct factor of $G$ is one of the $H_i$, and $G$ has no other Remak decomposition.
2. *No homomorphism to the centre; both chain conditions.* Let $G \ne 1$ be a group that satisfies Max-n and Min-n, and suppose that the only homomorphism $G \to Z(G)$ is the trivial one. This holds if $Z(G) = 1$, and it holds if $G$ has no abelian quotient other than the trivial one. Then $G$ has exactly one Remak decomposition, and every indecomposable direct factor of $G$ is one of its members.

"Exactly one" and "no other" are meant for decompositions taken as sets of subgroups. Part 1 covers groups that part 2 does not reach, since it assumes no chain condition ([[grp.series.eg-centreless-group-without-chain-conditions]]); part 2 covers groups with non-trivial centre, provided they are equal to their derived subgroup. The hypothesis of part 2 is sufficient and not necessary: $C_4$ has four homomorphisms to its centre and one Remak decomposition. Exercise 11 gives a condition that is necessary and sufficient.

<!-- unit: kind=theorem id=grp.series.cancellation-and-roots check=attacked -->
**Theorem (cancellation and roots under both chain conditions).** Let $G$, $H$ and $K$ be groups, each of which satisfies Max-n and Min-n.

1. If $G \times H \cong G \times K$, then $H \cong K$.
2. If $n \ge 1$ and the direct powers $G^n$ and $H^n$ are isomorphic, then $G \cong H$.

The hypotheses can be stated on the products. A product of two groups with Max-n and Min-n has both, and a quotient of a group with both has both ([[grp.series.chain-conditions-closure]], part 2). So in part 1 it is enough that $G \times H$ satisfies Max-n and Min-n, and in part 2 that $G^n$ does. For finite groups the theorem is [[grp.products.cancellation]]. In the internal form: if a group $W$ with Max-n and Min-n is $W = G_1 \times H_1 = G_2 \times K_1$ with $G_1 \cong G_2$, then $H_1 \cong K_1$, since $G_1 \times H_1 \cong W \cong G_2 \times K_1 \cong G_1 \times K_1$ as external products.

Without chain conditions part 1 fails ([[grp.series.false-cancellation-in-all-groups]]).

<!-- unit: kind=theorem id=grp.series.krull-remak-schmidt-for-finite-abelian-groups check=attacked -->
**Theorem (products of cyclic groups of prime power order).** Let $q_1, \dots, q_a$ and $q'_1, \dots, q'_b$ be prime powers greater than $1$ ($a, b \ge 0$). Then

$$C_{q_1} \times \cdots \times C_{q_a} \;\cong\; C_{q'_1} \times \cdots \times C_{q'_b}$$

if and only if $a = b$ and the list $q'_1, \dots, q'_b$ is a rearrangement of the list $q_1, \dots, q_a$.

This is the uniqueness half of the classification of finite abelian groups, part 2 of [[grp.abelian.finite-structure]], where it is proved by counting. Here it is also the Krull–Remak–Schmidt theorem for a finite abelian group. The prime powers must be greater than $1$ because factors of order $1$ can be added or removed freely, and they must be prime powers because $C_6 \cong C_2 \times C_3$.

## Proofs

<!-- unit: kind=proof id=grp.series.sum-of-several-normal-endomorphisms.proof-add-one-summand-at-a-time of=grp.series.sum-of-several-normal-endomorphisms check=attacked -->
**Proof of the lemma on a sum of several endomorphisms.**

*Idea.* Add the summands one at a time. Each partial sum is an endomorphism whose image still commutes with the image of the next summand, so the theorems of the previous lesson on two summands apply at every step.

*Part 1.* Induction on $s$. For $s = 1$ there is nothing to prove. Let $s \ge 2$ and put $g(x) = f_1(x) \cdots f_{s-1}(x)$. By the induction hypothesis $g$ is an endomorphism of $H$, and it is normal if $f_1, \dots, f_{s-1}$ are. Every element of $\operatorname{im} g$ is a product $y_1 \cdots y_{s-1}$ with $y_j \in \operatorname{im} f_j$. Each $y_j$ commutes with every element of $\operatorname{im} f_s$ by hypothesis, hence so does the product. So by part 1 of [[grp.series.sum-of-endomorphisms]] the sum $g + f_s$ is defined: the map $x \mapsto g(x) f_s(x) = f_1(x) \cdots f_s(x)$ is an endomorphism. By part 2 of the same theorem it is normal if $g$ and $f_s$ are. The order of the factors does not matter because, for a fixed $x$, the elements $f_1(x), \dots, f_s(x)$ commute with one another: $f_j(x) \in \operatorname{im} f_j$ and $f_k(x) \in \operatorname{im} f_k$.

*Part 2.* Induction on $s$. For $s = 1$ the sum is $f_1$. Let $s \ge 2$ and let $g = f_1 + \dots + f_{s-1}$ as in part 1; it is a normal endomorphism of $H$, the sum $g + f_s$ is defined, and $g + f_s = f_1 + \dots + f_s$ is an automorphism of $H$.

Suppose that neither $g$ nor $f_s$ is an automorphism. By [[grp.series.indecomposable-normal-endomorphisms]], a normal endomorphism of $H$ that is not an automorphism is nilpotent; so $g$ and $f_s$ are nilpotent. By [[grp.series.sum-of-nilpotent-normal-endomorphisms]] their sum $g + f_s$ is nilpotent. But a nilpotent endomorphism of a group other than $1$ is not injective (if $u^m$ sends everything to $e$ then $u^m$ is not injective, so $u$ is not), and $H \ne 1$ because $H$ is indecomposable. This contradicts that $g + f_s$ is an automorphism.

So $f_s$ is an automorphism, or $g$ is. In the second case the induction hypothesis applies to $f_1, \dots, f_{s-1}$: they are normal, their images commute elementwise in pairs, and their sum $g$ is an automorphism. So one of them is an automorphism. $\blacksquare$

*Uses.* [[grp.series.sum-of-endomorphisms]], [[grp.series.indecomposable-normal-endomorphisms]], [[grp.series.sum-of-nilpotent-normal-endomorphisms]].
*Packaging.* Induction on the number of summands, twice; inside part 2, a contradiction.

<!-- unit: kind=proof id=grp.series.exchange-property.proof-composite-of-projections-is-an-automorphism of=grp.series.exchange-property check=attacked -->
**Proof of the exchange property.**

*Idea.* Send $H$ into $K_j$ by one projection and back by the other. These round trips are normal endomorphisms of $H$ which add up to the identity, so one of them is an automorphism. For that $j$, the way out $H \to K_j$ is injective and its image is a direct factor of $K_j$; since $K_j$ is indecomposable the image is all of $K_j$. Then $K_j$ can stand where $H$ stood.

*Part 1 (a).* The composite $\pi \circ p_j$ is a normal endomorphism of $G$, because $\pi$ and $p_j$ are ([[grp.series.direct-factors-and-idempotents]], part 1) and a composite of normal endomorphisms is normal ([[grp.series.normal-endomorphism-properties]], part 1). Its image lies in $\operatorname{im} \pi = H$. So $f_j$, its restriction to $H$, is an endomorphism of $H$. It is a normal endomorphism of $H$: for $g, x \in H$,

$$f_j(g x g^{-1}) = (\pi \circ p_j)(g x g^{-1}) = g\, (\pi \circ p_j)(x)\, g^{-1} = g\, f_j(x)\, g^{-1} .$$

Let $j \ne k$ and $x, y \in H$. The elements $p_j(x) \in K_j$ and $p_k(y) \in K_k$ commute, because different members of an internal direct product commute elementwise ([[grp.products.internal-product-of-many]]). Applying the homomorphism $\pi$ shows that $f_j(x)$ and $f_k(y)$ commute. So by part 1 of [[grp.series.sum-of-several-normal-endomorphisms]] the sum $f_1 + \dots + f_s$ is defined. To compute it, let $h \in H$. In the second decomposition $h = p_1(h)\, p_2(h) \cdots p_s(h)$. Apply $\pi$, which is a homomorphism and fixes $h$ because $h \in H$:

$$h = \pi(h) = \pi(p_1(h))\, \pi(p_2(h)) \cdots \pi(p_s(h)) = f_1(h)\, f_2(h) \cdots f_s(h) .$$

So $f_1 + \dots + f_s = \mathrm{id}_H$.

*Part 1 (b).* The identity of $H$ is an automorphism. By (a) and part 2 of [[grp.series.sum-of-several-normal-endomorphisms]], which applies because $H$ is indecomposable with Max-n and Min-n, some $f_j$ is an automorphism of $H$.

*Part 1 (c).* Let $\alpha : H \to K_j$ be the restriction of $p_j$ to $H$ and $\beta : K_j \to H$ the restriction of $\pi$ to $K_j$. Both are homomorphisms, and $\beta \circ \alpha = f_j$, which is an automorphism of $H$ by hypothesis.

*Step 1.* $\alpha$ is injective and $\beta$ is surjective, because $\beta \circ \alpha$ is injective and surjective.

*Step 2: two normal subgroups of $K_j$.* The subgroup $\alpha(H) = p_j(H)$ is normal in $G$: it is the image of the normal subgroup $H$ under the normal endomorphism $p_j$ ([[grp.series.normal-endomorphism-properties]], part 2). The subgroup $\ker \beta = K_j \cap \ker \pi = K_j \cap L$ is normal in $G$, as an intersection of two normal subgroups. Both lie in $K_j$, so both are normal subgroups of $K_j$.

*Step 3: $K_j = \alpha(H)\, \ker \beta$.* Let $k \in K_j$ and put $h = f_j^{-1}(\beta(k)) \in H$. Then $\beta(\alpha(h)) = f_j(h) = \beta(k)$, so $\alpha(h)^{-1} k \in \ker \beta$, and $k = \alpha(h) \cdot \alpha(h)^{-1} k$.

*Step 4: $\alpha(H) \cap \ker \beta = 1$.* If $\alpha(h) \in \ker \beta$ then $f_j(h) = \beta(\alpha(h)) = e$, so $h = e$ because $f_j$ is injective.

*Step 5: $\alpha$ and $\beta$ are isomorphisms.* By Steps 2, 3 and 4 and [[grp.products.internal-direct-product]], $K_j = \alpha(H) \times \ker \beta$. Now $\alpha(H) \cong H \ne 1$ since $\alpha$ is injective, and $K_j$ is indecomposable, so its only direct factors are $1$ and $K_j$. Hence $\ker \beta = 1$ and $\alpha(H) = K_j$. So $\alpha$ is injective and surjective, and $\beta$ is surjective (Step 1) and injective.

*Step 6: $G = K_j \times L$.* First, $K_j \cap L = \ker \beta = 1$. Next let $g \in G$. Since $\beta$ is surjective there is $k \in K_j$ with $\pi(k) = \pi(g)$. Then $\pi(k^{-1} g) = e$, so $k^{-1} g \in \ker \pi = L$ and $g = k \cdot k^{-1} g \in K_j L$. So $G = K_j L$. Both subgroups are normal in $G$, so $G = K_j \times L$ by [[grp.products.internal-direct-product]]. Finally $K_j \ne 1$, as $K_j \cong H$, and $K_j \cap L = 1$, so $K_j$ is not contained in $L$.

*Part 2.* For $0 \le i \le r$ let $P(i)$ be the statement: $i \le s$, and after renumbering $K_1, \dots, K_s$,

$$G = K_1 \times \cdots \times K_i \times H_{i+1} \times \cdots \times H_r ,$$

and the restriction of $p_k$ to $H_k$ is an isomorphism $H_k \to K_k$ for every $k \le i$. (The projection $p_k$ is renumbered together with $K_k$.) $P(0)$ is the first decomposition. We show that $P(i)$ implies $P(i+1)$ for $i < r$, by a renumbering that moves only indices greater than $i$.

Assume $P(i)$ with $i < r$. Put $H = H_{i+1}$, and let $L$ be the product of the other members $K_1, \dots, K_i, H_{i+2}, \dots, H_r$ of the decomposition in $P(i)$; if there are no other members, $L = 1$. Then $L$ is a normal subgroup of $G$, as a product of normal subgroups, and it is the join of the other members. By the definition of an internal direct product of a family ([[grp.products.independent-family]]), the members are independent, which says that each member meets the join of the others only in $e$, and together they generate $G$. So $H \cap L = 1$ and $HL = G$, that is, $G = H \times L$. The other members are normal subgroups of $L$ that generate $L$, and each of them meets the join of the remaining ones only in $e$, because that join lies inside the join of all members but itself; so $L$ is the internal direct product of the other members.

The group $H$ is indecomposable. It satisfies Max-n and Min-n: every normal subgroup of $H$ is normal in $G$ because $H$ is a direct factor of $G$ ([[grp.products.direct-factor-quotient]], part 2), so an ascending or descending sequence of normal subgroups of $H$ is one of normal subgroups of $G$, and is eventually constant.

Apply part 1 to $G = H \times L$ and $G = K_1 \times \cdots \times K_s$. By (b) there is $j$ such that $f_j$ is an automorphism of $H$. By (c), which applies because $K_j$ is indecomposable and $H \ne 1$, the restriction of $p_j$ to $H_{i+1}$ is an isomorphism onto $K_j$, and $G = K_j \times L$, and $K_j$ is not contained in $L$. Since $K_1, \dots, K_i$ are contained in $L$, this shows $j > i$; in particular $s \ge i + 1$. Exchange the names of $K_j$ and $K_{i+1}$. Then $G = K_{i+1} \times L$, and $L$ is the internal direct product of $K_1, \dots, K_i, H_{i+2}, \dots, H_r$, so $G$ is the internal direct product of $K_1, \dots, K_{i+1}, H_{i+2}, \dots, H_r$ (part 2 of [[grp.series.direct-factors-compose]]; if $L = 1$ there is nothing to assemble). That is $P(i+1)$.

So $P(r)$ holds: $r \le s$, and $G = K_1 \times \cdots \times K_r$. If $s > r$, then $K_{r+1}$ is contained in $G = K_1 \cdots K_r$, while $(K_1 \cdots K_r) \cap K_{r+1} = 1$ by the criterion for the second decomposition ([[grp.products.internal-product-of-many]], condition (iii)). So $K_{r+1} = 1$, which contradicts that $K_{r+1}$ is indecomposable. Hence $s = r$, and the numbering reached in $P(r)$ is the one claimed. $\blacksquare$

*Uses.* [[grp.series.sum-of-several-normal-endomorphisms]], [[grp.series.direct-factors-and-idempotents]], [[grp.series.normal-endomorphism-properties]], [[grp.series.indecomposable-group]], [[grp.series.direct-factors-compose]], [[grp.products.internal-direct-product]], [[grp.products.internal-product-of-many]], [[grp.products.independent-family]], [[grp.products.direct-factor-quotient]].
*Packaging.* Part 1 is direct. Part 2 is an induction on the number of factors already exchanged, with a short contradiction at the end to get $s = r$.

**A second way to finish Step 6, for finite groups only.** Once $K_j \cap L = 1$ and $K_j \cong H$ are known, the product set $K_j L$ has $|K_j|\,|L| = |H|\,|L| = |G|$ elements, so $K_j L = G$. This is the same step with counting in place of the surjectivity of $\beta$; it is not a second idea, and it does not reach infinite groups.

<!-- unit: kind=proof id=grp.series.krull-remak-schmidt.proof-exchange-one-factor-at-a-time of=grp.series.krull-remak-schmidt check=attacked -->
**Proof of the Krull–Remak–Schmidt theorem.**

*Idea.* Replace the factors of the first decomposition by factors of the second, one at a time, keeping the product direct. Each replacement pairs an $H_i$ with a $K_j$ isomorphic to it. When all the $H_i$ have been replaced, the $K_j$ that were used already give all of $G$, so none is left over.

A Remak decomposition exists by [[grp.series.direct-decomposition-exists]], since $G \ne 1$ satisfies Max-n. Let two Remak decompositions be given as in the statement. By part 2 of [[grp.series.exchange-property]], $r = s$, and the $K_j$ can be renumbered so that $H_i \cong K_i$ for every $i$. Writing $\sigma(i)$ for the original index of the factor that is called $K_i$ after the renumbering, $\sigma$ is a permutation of $\lbrace 1, \dots, r \rbrace$ and $H_i \cong K_{\sigma(i)}$. $\blacksquare$

*Uses.* [[grp.series.exchange-property]], [[grp.series.direct-decomposition-exists]].
*Packaging.* Direct; the work is in the exchange property.

**On a second proof.** The writer knows no proof of the theorem for all groups with Max-n and Min-n that avoids the exchange of one factor at a time. For special classes there are proofs with other ideas, and the lesson gives two: for finite abelian groups, by counting solutions of $x^{p^k} = e$ (Proof B of [[grp.series.krull-remak-schmidt-for-finite-abelian-groups]]); and for groups with trivial centre, by centralisers, where no chain condition is needed and the factors are even unique as subgroups (Proof B of [[grp.series.unique-decomposition-without-central-automorphisms]]).

<!-- unit: kind=proof id=grp.series.central-automorphism.proof-apply-the-automorphism-to-a-conjugate of=grp.series.central-automorphism check=attacked -->
**Proof of the theorem on central endomorphisms and automorphisms.**

*Idea.* Apply the map to a conjugate $g x g^{-1}$ in two ways: as a homomorphism, and as a map that commutes with conjugation. The two answers agree exactly when $g^{-1} \alpha(g)$ commutes with every value of the map; for a surjective map that means it is central.

*Part 1.* Let $z : G \to Z(G)$ be a homomorphism. Every element of $\operatorname{im} z$ is central, so it commutes with every element of $\operatorname{im} \mathrm{id} = G$, and by part 1 of [[grp.series.sum-of-endomorphisms]] the map $f = \mathrm{id} + z$, $f(x) = x z(x)$, is an endomorphism. It is central, since $x^{-1} f(x) = z(x) \in Z(G)$.

Conversely let $f$ be a central endomorphism and put $z(x) = x^{-1} f(x) \in Z(G)$. For $x, y \in G$,

$$z(xy) = y^{-1} x^{-1} f(x)\, f(y) = y^{-1}\, z(x)\, f(y) = z(x)\, y^{-1} f(y) = z(x)\, z(y) ,$$

where the third step moves the central element $z(x)$ past $y^{-1}$. So $z$ is a homomorphism $G \to Z(G)$ and $f = \mathrm{id} + z$. If $\mathrm{id} + z = \mathrm{id} + z'$ then $x z(x) = x z'(x)$ for all $x$, so $z = z'$.

A central endomorphism $f = \mathrm{id} + z$ is normal: for $g, x \in G$,

$$f(g x g^{-1}) = g x g^{-1}\, z(g x g^{-1}) = g x g^{-1}\, z(x) = g\, x z(x)\, g^{-1} = g\, f(x)\, g^{-1} .$$

The second step uses $z(g x g^{-1}) = z(g) z(x) z(g)^{-1} = z(x)$, as $Z(G)$ is abelian; the third moves the central element $z(x)$ past $g^{-1}$.

*Part 2.* (a) implies (b) by part 1. For (b) implies (a), let $\alpha$ be an automorphism that commutes with every inner automorphism, and let $g, x \in G$. Because $\alpha$ is a homomorphism and because it commutes with conjugation by $g$,

$$\alpha(g)\, \alpha(x)\, \alpha(g)^{-1} = \alpha(g x g^{-1}) = g\, \alpha(x)\, g^{-1} .$$

Multiplying on the left by $g^{-1}$ and on the right by $\alpha(g)$ gives $g^{-1}\alpha(g)\, \alpha(x) = \alpha(x)\, g^{-1} \alpha(g)$. So $g^{-1}\alpha(g)$ commutes with $\alpha(x)$ for every $x$, and $\alpha$ is surjective, so $g^{-1}\alpha(g) \in Z(G)$. Finally (a) and (c) say the same thing: $x^{-1}\alpha(x) \in Z(G)$ if and only if $\alpha(x) \in x Z(G)$, if and only if the cosets $\alpha(x) Z(G)$ and $x Z(G)$ are equal.

*Part 3.* By (b), $\operatorname{Aut}_c(G)$ is the set of elements of the group $\operatorname{Aut}(G)$ that commute with every element of $\operatorname{Inn}(G)$, which is the centraliser of $\operatorname{Inn}(G)$ and so a subgroup. For normality, write $c_g$ for conjugation by $g$ and let $\alpha \in \operatorname{Aut}_c(G)$ and $\beta \in \operatorname{Aut}(G)$. For $g, x \in G$,

$$(\beta^{-1} \circ c_g \circ \beta)(x) = \beta^{-1}\big(g\, \beta(x)\, g^{-1}\big) = \beta^{-1}(g)\, x\, \beta^{-1}(g)^{-1} ,$$

so $\beta^{-1} c_g \beta = c_{\beta^{-1}(g)}$ is inner, and $\alpha$ commutes with it. Therefore

$$(\beta \alpha \beta^{-1})\, c_g = \beta\, \alpha\, (\beta^{-1} c_g \beta)\, \beta^{-1} = \beta\, (\beta^{-1} c_g \beta)\, \alpha\, \beta^{-1} = c_g\, (\beta \alpha \beta^{-1}) ,$$

and $\beta\alpha\beta^{-1} \in \operatorname{Aut}_c(G)$.

*Part 4.* $x\, z(x) = e$ if and only if $z(x) = x^{-1}$. If this holds, then $x = z(x)^{-1} \in Z(G)$. So the kernel of $\mathrm{id} + z$ is the set of $c \in Z(G)$ with $z(c) = c^{-1}$, and $\mathrm{id} + z$ is injective exactly when no $c \ne e$ in $Z(G)$ has $z(c) = c^{-1}$.

Now let $G$ satisfy Max-n and Min-n and let $f = \mathrm{id} + z$ be injective. By part 1, $f$ is a normal endomorphism, so Fitting's lemma applies ([[grp.series.fitting-lemma]]): there is $n \ge 1$ with $G = \operatorname{im} f^n \times \ker f^n$. As $f$ is injective, so is $f^n$, and $\ker f^n = 1$. Hence $\operatorname{im} f^n = G$, and $\operatorname{im} f \supseteq \operatorname{im} f^n = G$. So $f$ is surjective, and an automorphism.

*Part 5.* Let $z : G \to Z(G)$ be a homomorphism. If $Z(G) = 1$ then $z$ is trivial. In general $G/\ker z \cong \operatorname{im} z$, a subgroup of the abelian group $Z(G)$; so $G / \ker z$ is an abelian quotient of $G$, and if $G$ has none but the trivial one then $\ker z = G$. In both cases the only central endomorphism is $\mathrm{id} + z = \mathrm{id}$, by part 1. $\blacksquare$

*Uses.* [[grp.series.sum-of-endomorphisms]], [[grp.series.fitting-lemma]], [[grp.homs.inner-automorphisms]], [[grp.homs.first-isomorphism]], [[grp.cosets.centre]].
*Packaging.* Direct.

Part 2 could also be read off from part 3 of [[grp.series.normal-endomorphism-properties]], which says that an endomorphism $f$ is normal exactly when every $g^{-1} f(g)$ centralises $\operatorname{im} f$; the computation above is that argument for a surjective $f$.

<!-- unit: kind=proof id=grp.series.remak-decompositions-and-central-automorphisms.proof-assemble-the-exchange-isomorphisms of=grp.series.remak-decompositions-and-central-automorphisms check=attacked -->
**Proof of the theorem that two Remak decompositions differ by a central automorphism.**

*Idea.* The exchange property provides isomorphisms $H_i \to K_i$ that are restrictions of the projections $p_i$. Put them together factor by factor. The result is a sum of composites of projections, hence a normal endomorphism; it is bijective because it is an isomorphism on each factor; and a normal automorphism is central.

*Part 1.* Each $p_i \circ \pi_i$ is a normal endomorphism of $G$ ([[grp.series.normal-endomorphism-properties]], part 1), with image inside $K_i$. For $i \ne k$ the elements of $K_i$ commute with those of $K_k$. So by part 1 of [[grp.series.sum-of-several-normal-endomorphisms]] the sum $\theta$ is defined and is a normal endomorphism of $G$, with $\theta(x) = p_1(\pi_1(x)) \cdots p_r(\pi_r(x))$. For $x = h_1 \cdots h_r$ with $h_i \in H_i$ we have $\pi_i(x) = h_i$, which gives the formula $\theta(x) = p_1(h_1) \cdots p_r(h_r)$. In particular $\theta(h) = p_i(h)$ for $h \in H_i$, so $\theta(H_i) = p_i(H_i) = K_i$ by part 2 of [[grp.series.exchange-property]].

$\theta$ is surjective: its image is a subgroup containing every $K_i$, hence containing $K_1 \cdots K_r = G$. $\theta$ is injective: if $p_1(h_1) \cdots p_r(h_r) = e$ with $p_i(h_i) \in K_i$, then every $p_i(h_i) = e$ because components in the decomposition $K_1 \times \cdots \times K_r$ are unique, and then every $h_i = e$ because $p_i$ is injective on $H_i$. So $\theta$ is an automorphism of $G$ that is a normal endomorphism, and by part 2 of [[grp.series.central-automorphism]] it is central.

*Part 2.* Let $\alpha$ be an automorphism of $G$. Each $\alpha(H_i)$ is a normal subgroup of $G$, because $g\, \alpha(h)\, g^{-1} = \alpha(\alpha^{-1}(g)\, h\, \alpha^{-1}(g)^{-1})$; it is isomorphic to $H_i$ and so indecomposable. Applying $\alpha$ to $G = H_1 \cdots H_r$ gives $G = \alpha(H_1) \cdots \alpha(H_r)$, and since $\alpha$ is injective,

$$\big(\alpha(H_1) \cdots \alpha(H_{k-1})\big) \cap \alpha(H_k) = \alpha\big((H_1 \cdots H_{k-1}) \cap H_k\big) = 1$$

for $k = 2, \dots, r$. By [[grp.products.internal-product-of-many]] the $\alpha(H_i)$ form a Remak decomposition. So every automorphism, and in particular every central one, maps $\mathcal{R}(G)$ to itself, and $\operatorname{Aut}_c(G)$ acts on $\mathcal{R}(G)$. Given two members of $\mathcal{R}(G)$, list them as $H_1, \dots, H_r$ and $K_1, \dots, K_r$ with the numbering of part 1; the automorphism $\theta$ carries the first set to the second. So the action is transitive.

*Part 3.* $\mathcal{R}(G)$ is one orbit of the finite group $\operatorname{Aut}_c(G)$, and $S$ is the stabiliser of the point $\lbrace H_1, \dots, H_r \rbrace$. By [[grp.actions.orbit-stabiliser]] the orbit has $|\operatorname{Aut}_c(G)| / |S|$ points. $\blacksquare$

*Uses.* [[grp.series.exchange-property]], [[grp.series.sum-of-several-normal-endomorphisms]], [[grp.series.central-automorphism]], [[grp.series.normal-endomorphism-properties]], [[grp.products.internal-product-of-many]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.unique-decomposition-without-central-automorphisms.proof-no-homomorphisms-to-the-centre of=grp.series.unique-decomposition-without-central-automorphisms check=attacked -->
**Proof A of the uniqueness theorem (part 2): there is no central automorphism to move the factors.**

*Idea.* Two Remak decompositions differ by a central automorphism, and a central automorphism is $x \mapsto x z(x)$ for a homomorphism $z$ into the centre. If there is no such $z$ except the trivial one, the two decompositions are the same.

Let $G \ne 1$ satisfy Max-n and Min-n and let the only homomorphism $G \to Z(G)$ be trivial. By part 5 of [[grp.series.central-automorphism]] this hypothesis holds when $Z(G) = 1$ and when $G$ has no abelian quotient other than the trivial one.

$G$ has a Remak decomposition ([[grp.series.direct-decomposition-exists]]). Let $H_1, \dots, H_r$ and $K_1, \dots, K_s$ be two. By part 2 of [[grp.series.exchange-property]], $r = s$, and with the numbering given there part 1 of [[grp.series.remak-decompositions-and-central-automorphisms]] provides a central automorphism $\theta$ with $\theta(H_i) = K_i$ for all $i$. By part 1 of [[grp.series.central-automorphism]], $\theta = \mathrm{id} + z$ for a homomorphism $z : G \to Z(G)$; by hypothesis $z$ is trivial, so $\theta = \mathrm{id}$ and $K_i = H_i$ for all $i$. So there is exactly one Remak decomposition.

Let $K$ be an indecomposable direct factor of $G$, say $G = K \times M$. If $M = 1$ then $G = K$ is indecomposable and its one Remak decomposition has the single member $K$. If $M \ne 1$, then $M$ satisfies Max-n and Min-n, because its normal subgroups are normal in $G$ ([[grp.products.direct-factor-quotient]], part 2); so $M$ has a Remak decomposition $M_1, \dots, M_t$, and $K, M_1, \dots, M_t$ is a Remak decomposition of $G$ ([[grp.series.direct-factors-compose]], part 2). It is the only one, so $K$ is one of its members. $\blacksquare$

*Uses.* [[grp.series.exchange-property]], [[grp.series.remak-decompositions-and-central-automorphisms]], [[grp.series.central-automorphism]], [[grp.series.direct-decomposition-exists]], [[grp.series.direct-factors-compose]], [[grp.products.direct-factor-quotient]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.unique-decomposition-without-central-automorphisms.proof-centralisers-of-complementary-factors of=grp.series.unique-decomposition-without-central-automorphisms check=attacked -->
**Proof B of the uniqueness theorem (part 1): each factor is the centraliser of its complement.**

*Idea.* In a group with trivial centre, a direct factor $K$ is recovered from its complement $M$ as the centraliser $C_G(M)$. The components of an element of $K$ in any other decomposition $A \times B$ still commute with $M$, so they lie in $K$. Hence $K$ splits along $A \times B$, and an indecomposable $K$ falls entirely into $A$ or into $B$.

Let $Z(G) = 1$, $G = A \times B$ and $G = K \times M$, and let $\pi_A$, $\pi_B$ be the projections onto $A$ and $B$ belonging to the first decomposition.

*Step 1: $C_G(M) = K$.* Elements of $K$ commute with elements of $M$, so $K \le C_G(M)$. Conversely let $g = km$ ($k \in K$, $m \in M$) commute with every element of $M$. Since $k$ does, so does $m = k^{-1} g$. So $m$ commutes with every element of $M$ and, being in $M$, with every element of $K$. Hence $m$ commutes with every element of $KM = G$, that is, $m \in Z(G) = 1$. So $g = k \in K$.

*Step 2: the components of an element of $K$ lie in $K$.* Let $k \in K$ and $m \in M$, and write $m = \pi_A(m)\, \pi_B(m)$. The element $\pi_A(k)$ commutes with $\pi_A(m)$, because $k$ commutes with $m$ and $\pi_A$ is a homomorphism. It commutes with $\pi_B(m)$, because $\pi_A(k) \in A$ and $\pi_B(m) \in B$. So $\pi_A(k)$ commutes with $m$. As $m \in M$ was arbitrary, $\pi_A(k) \in C_G(M) = K$ by Step 1. So $\pi_A(k) \in K \cap A$, and in the same way $\pi_B(k) \in K \cap B$.

*Step 3: $K = (K \cap A) \times (K \cap B)$.* By Step 2 every $k \in K$ is $k = \pi_A(k)\, \pi_B(k) \in (K \cap A)(K \cap B)$. The subgroups $K \cap A$ and $K \cap B$ are normal in $G$, hence in $K$, and their intersection lies in $A \cap B = 1$. So $K$ is their internal direct product ([[grp.products.internal-direct-product]]).

*The consequence.* Let $G = H_1 \times \cdots \times H_r$ be a Remak decomposition and let $K$ be an indecomposable direct factor of $G$, say $G = K \times M$. For each $i$ let $B_i$ be the product of the $H_k$ with $k \ne i$, so that $G = H_i \times B_i$ (for $r = 1$, $B_1 = 1$). By Step 3, $K = (K \cap H_i) \times (K \cap B_i)$, and $K$ is indecomposable, so one of the two factors is $1$ and the other is $K$: for each $i$, either $K \le H_i$ or $K \le B_i$.

Suppose $K \le B_i$ for every $i$. An element of $B_i$ has component $e$ in $H_i$. So every $x \in K$ has all its components equal to $e$, and $x = e$. This contradicts $K \ne 1$. So $K \le H_i$ for some $i$.

For that $i$, [[grp.cosets.dedekind-law]] applied to $K \le H_i \le G = KM$ gives $H_i = K (H_i \cap M)$. Both $K$ and $H_i \cap M$ are normal in $G$ and $K \cap (H_i \cap M) \le K \cap M = 1$, so $H_i = K \times (H_i \cap M)$. As $H_i$ is indecomposable and $K \ne 1$, we get $H_i = K$.

So every indecomposable direct factor of $G$ is one of the $H_i$. If $K_1, \dots, K_s$ is a second Remak decomposition, each $K_j$ is an indecomposable direct factor of $G$, so $\lbrace K_1, \dots, K_s \rbrace \subseteq \lbrace H_1, \dots, H_r \rbrace$; exchanging the roles of the two decompositions gives the other inclusion. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], [[grp.products.internal-product-of-many]], [[grp.cosets.dedekind-law]], [[grp.series.indecomposable-group]].
*Packaging.* Direct, with one short contradiction.

**Comparing the two.** Proof A rests on the whole chain of this lesson and the last: Fitting's lemma, the theorem on sums, the exchange property and the central automorphism. It needs both chain conditions, and it covers every group with no non-trivial homomorphism to its centre, including groups with non-trivial centre that are equal to their derived subgroup. Proof B uses nothing but commuting elements and Dedekind's law. It needs no chain condition and no endomorphisms, and it shows more for the groups it reaches: in a group with trivial centre *every* direct factor $K$, indecomposable or not, splits as $(K \cap A) \times (K \cap B)$ along any decomposition $A \times B$. It does not reach a group with non-trivial centre, because Step 1 fails there: in $V_4 = \langle a \rangle \times \langle b \rangle$ the centraliser of $\langle b \rangle$ is $V_4$ and not $\langle a \rangle$. Proof B also gives the Krull–Remak–Schmidt theorem itself for groups with trivial centre that have a Remak decomposition, without Fitting's lemma. Proof A is the one that generalises, since it explains the failure of uniqueness in every other group by naming what moves the factors.

<!-- unit: kind=proof id=grp.series.cancellation-and-roots.proof-compare-remak-decompositions of=grp.series.cancellation-and-roots check=attacked -->
**Proof A of cancellation and roots: count the factors of each type.**

*Idea.* By the Krull–Remak–Schmidt theorem a group with both chain conditions has, for each indecomposable group $T$, a well-defined number of factors isomorphic to $T$. These numbers add when a product is formed, and they determine the group up to isomorphism. Cancellation is then subtraction of whole numbers, and taking roots is division.

*The count.* Let $X$ be a group with Max-n and Min-n. If $X \ne 1$, choose a Remak decomposition $X = X_1 \times \cdots \times X_r$ ([[grp.series.direct-decomposition-exists]]); if $X = 1$, take the empty list, $r = 0$. For a group $T$ let $m_T(X)$ be the number of indices $i$ with $X_i \cong T$. By [[grp.series.krull-remak-schmidt]] this number does not depend on the chosen decomposition. Three facts:

- (i) If $X \cong Y$ then $m_T(X) = m_T(Y)$ for every $T$. An isomorphism $X \to Y$ carries a Remak decomposition of $X$ to one of $Y$ with isomorphic members, as in part 2 of [[grp.series.remak-decompositions-and-central-automorphisms]].
- (ii) $m_T(X \times Y) = m_T(X) + m_T(Y)$ for every $T$, when $X$ and $Y$ satisfy Max-n and Min-n. First, $X \times Y$ satisfies both conditions ([[grp.series.chain-conditions-closure]], part 2, applied to the normal subgroup $X \times 1$ with quotient isomorphic to $Y$). If $X = X_1 \times \cdots \times X_r$ and $Y = Y_1 \times \cdots \times Y_t$ are Remak decompositions, then the subgroups $X_i \times 1$ and $1 \times Y_k$ form a Remak decomposition of $X \times Y$ ([[grp.series.direct-factors-compose]], part 2, applied to $X \times Y = (X \times 1) \times (1 \times Y)$), and $X_i \times 1 \cong X_i$, $1 \times Y_k \cong Y_k$. If $X$ or $Y$ is trivial the claim follows from (i).
- (iii) If $m_T(X) = m_T(Y)$ for every $T$, then $X \cong Y$. Let $X_1, \dots, X_r$ and $Y_1, \dots, Y_t$ be the chosen lists. For each isomorphism type the two lists have equally many members of that type, so $r = t$ and there is a bijection $\sigma$ of the indices with $X_i \cong Y_{\sigma(i)}$. Then $X \cong X_1 \times \cdots \times X_r \cong Y_{\sigma(1)} \times \cdots \times Y_{\sigma(r)} \cong Y$, where the outer isomorphisms are those of an internal direct product with the external product of its members ([[grp.products.internal-product-of-many]]), taken in any order.

*Part 1.* For every $T$, by (i) and (ii), $m_T(G) + m_T(H) = m_T(G \times H) = m_T(G \times K) = m_T(G) + m_T(K)$. These are whole numbers, so $m_T(H) = m_T(K)$, and $H \cong K$ by (iii).

*Part 2.* For every $T$, by (i) and (ii) applied $n - 1$ times, $n\, m_T(G) = m_T(G^n) = m_T(H^n) = n\, m_T(H)$. So $m_T(G) = m_T(H)$, and $G \cong H$ by (iii). $\blacksquare$

*Uses.* [[grp.series.krull-remak-schmidt]], [[grp.series.direct-decomposition-exists]], [[grp.series.direct-factors-compose]], [[grp.series.chain-conditions-closure]], [[grp.products.internal-product-of-many]].
*Packaging.* Direct, from the main theorem.

<!-- unit: kind=proof id=grp.series.cancellation-and-roots.proof-count-homomorphisms of=grp.series.cancellation-and-roots check=attacked -->
**Proof B of cancellation and roots, for finite groups only: count homomorphisms.**

*Idea.* For a finite test group $T$, the number of homomorphisms from $T$ into a product is the product of the numbers for the factors. So these numbers can be divided, where Proof A subtracted. A finite group is determined by the numbers of homomorphisms it receives.

This is Proof A of [[grp.products.cancellation]], which is written out there ([[grp.products.cancellation.proof-divide-the-hom-counts]]) and does not use the present lesson; only its outline is repeated. Let $G$, $H$, $K$ be finite and write $\hom(T, X)$ for the number of homomorphisms $T \to X$. A homomorphism into a product is a pair of homomorphisms into the factors, so $\hom(T, G \times H) = \hom(T, G)\, \hom(T, H)$. If $G \times H \cong G \times K$, then $\hom(T, G)\, \hom(T, H) = \hom(T, G)\, \hom(T, K)$ for every finite $T$, and $\hom(T, G) \ge 1$ because the trivial map is a homomorphism; dividing, $\hom(T, H) = \hom(T, K)$ for every finite $T$, and then $H \cong K$ by [[grp.products.hom-counts-determine-group]]. If $G^n \cong H^n$, then $\hom(T, G)^n = \hom(T, H)^n$, so $\hom(T, G) = \hom(T, H)$ for every finite $T$, and $G \cong H$ by the same theorem. $\blacksquare$

*Uses.* [[grp.products.cancellation]], [[grp.products.hom-counts-determine-group]].
*Packaging.* Direct; a citation of a proof given in the cluster on products.

**Comparing the two.** Proof A needs the Krull–Remak–Schmidt theorem and gives more than the conclusion: it names the factors that $H$ and $K$ share. It works for infinite groups with both chain conditions. Proof B never looks inside the groups and needs none of this lesson, but it counts, so the groups $H$ and $K$ must be finite; it does reach some cases outside Proof A, in which the cancelled group is infinite and receives only finitely many homomorphisms from each finite group, as explained under [[grp.products.cancellation]]. Proof A subtracts multiplicities and Proof B divides counts; the two ideas are different, and each is the same in both parts of the theorem.

<!-- unit: kind=proof id=grp.series.krull-remak-schmidt-for-finite-abelian-groups.proof-specialise-the-general-theorem of=grp.series.krull-remak-schmidt-for-finite-abelian-groups check=attacked -->
**Proof A of the theorem on products of cyclic groups: apply the general theorem.**

*Idea.* A cyclic group of prime power order is indecomposable, so each side is a Remak decomposition of the same finite group, and the general theorem matches the factors.

If $a = b$ and the second list is a rearrangement of the first, the two products are isomorphic by reordering the factors. Conversely let $\varphi$ be an isomorphism from the first product $P$ to the second product $P'$. If $a = 0$ then $P = 1$, so $P' = 1$, and $b = 0$ because every $q'_k > 1$; likewise if $b = 0$. Let $a, b \ge 1$. The coordinate subgroups of $P'$ are normal and $P'$ is their internal direct product ([[grp.products.internal-product-of-many]], part 2); each is cyclic of order $q'_k$, a prime power greater than $1$, and so indecomposable ([[grp.series.indecomposable-cyclic-groups]], part 1). So they form a Remak decomposition of $P'$. In the same way the coordinate subgroups of $P$ form a Remak decomposition of $P$, and their images under $\varphi$ form a second Remak decomposition of $P'$, with members cyclic of orders $q_1, \dots, q_a$. The group $P'$ is finite, so [[grp.series.krull-remak-schmidt]] applies: $a = b$, and the members of the two decompositions are isomorphic in pairs after renumbering. Isomorphic groups have the same order, so the list of the $q'_k$ is a rearrangement of the list of the $q_i$. $\blacksquare$

*Uses.* [[grp.series.krull-remak-schmidt]], [[grp.series.indecomposable-cyclic-groups]], [[grp.products.internal-product-of-many]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.krull-remak-schmidt-for-finite-abelian-groups.proof-count-elements-killed-by-prime-powers of=grp.series.krull-remak-schmidt-for-finite-abelian-groups check=attacked -->
**Proof B of the theorem on products of cyclic groups: count the solutions of $x^{p^k} = e$.**

*Idea.* The number of elements $x$ with $x^{p^k} = e$ is the same in isomorphic groups, and in a product of cyclic groups it can be read off from the orders of the factors. Comparing the counts for $p^k$ and $p^{k-1}$ gives the number of factors whose order is divisible by $p^k$.

Only the direction from an isomorphism to the equality of the lists needs proof. For a finite abelian group $A$ and $m \ge 1$ write $A[m]$ for the set of $x \in A$ with $x^m = e$. Let $P = C_{q_1} \times \cdots \times C_{q_a}$. An element of $P$ lies in $P[m]$ exactly when each of its entries does, and a cyclic group of order $q$ has $\gcd(m, q)$ elements $x$ with $x^m = e$; so $|P[m]| = \prod_i \gcd(m, q_i)$ ([[grp.abelian.size-of-killed-subgroup]]). Let $p$ be a prime and $k \ge 1$. For a prime power $q$,

$$\frac{\gcd(p^k, q)}{\gcd(p^{k-1}, q)} = \begin{cases} p & \text{if } p^k \text{ divides } q, \\ 1 & \text{otherwise,} \end{cases}$$

because if $q$ is a power of another prime both greatest common divisors are $1$, and if $q = p^c$ they are $p^{\min(k, c)}$ and $p^{\min(k-1, c)}$. Hence

$$\frac{|P[p^k]|}{|P[p^{k-1}]|} = p^{\,n(p, k)}, \qquad n(p, k) = \#\lbrace i : p^k \text{ divides } q_i \rbrace .$$

An isomorphism $P \to P'$ maps $P[m]$ bijectively onto $P'[m]$ for every $m$. So the numbers $n(p, k)$ are the same for the two lists, for every prime $p$ and every $k \ge 1$. The number of $i$ with $q_i = p^k$ exactly is $n(p, k) - n(p, k+1)$, so each prime power greater than $1$ occurs equally often in the two lists. $\blacksquare$

*Uses.* [[grp.abelian.size-of-killed-subgroup]].
*Packaging.* Direct; a count of an invariant.

**Comparing the two.** Proof A is a three-line consequence of a deep theorem; Proof B is elementary and self-contained, and is the proof given in the cluster on abelian groups ([[grp.abelian.type-of-p-group-unique]]). Proof B shows something Proof A hides: the list of orders can be computed from the group, by counting elements. Proof A shows what Proof B hides: nothing about commutativity is needed for the factors to be determined. Proof B does not generalise to non-abelian groups, where indecomposable factors can be non-cyclic and counting elements of each order does not determine the group: $C_4 \times C_4$ and $C_2 \times Q_8$ both have one element of order $1$, three of order $2$ and twelve of order $4$, and they are not isomorphic, since only the first is abelian.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-exchange-in-c2-times-c4 check=attacked,script -->
**Example (the exchange, step by step, in $C_2 \times C_4$).** Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 2$ and $|b| = 4$. Besides this decomposition $G$ has the Remak decomposition

$$G = K_1 \times K_2, \qquad K_1 = \langle a b^2 \rangle, \quad K_2 = \langle ab \rangle = \lbrace e,\ ab,\ b^2,\ ab^3 \rbrace ,$$

since $ab^2 \notin K_2$. Take $H_1 = \langle b \rangle$ and $H_2 = \langle a \rangle$, and run part 1 of the exchange property for $H = H_1$, $L = \langle a \rangle$.

The components of $b$ in $K_1 \times K_2$ are found from $b = (ab^2)(ab^3)$: so $p_1(b) = ab^2$ and $p_2(b) = ab^3$. The projection $\pi$ onto $\langle b \rangle$ along $\langle a \rangle$ deletes the letter $a$. So

$$f_1(b) = \pi(ab^2) = b^2, \qquad f_2(b) = \pi(ab^3) = b^3 .$$

On $H = \langle b \rangle$ the map $f_1$ is $x \mapsto x^2$, which is nilpotent ($f_1^2$ sends $b$ to $b^4 = e$), and $f_2$ is $x \mapsto x^3 = x^{-1}$, an automorphism. Their sum is $x \mapsto x^2 x^3 = x^5 = x$, the identity, as part (a) says. Part (b) promised an automorphism among $f_1, f_2$; it is $f_2$. Part (c) then says that $p_2$ maps $\langle b \rangle$ isomorphically onto $K_2$ (indeed $b \mapsto ab^3$, a generator of $K_2$) and that $G = K_2 \times \langle a \rangle$, which is true because $a \notin K_2$.

The other factor could not have been used: $K_1$ has order $2$ and $H$ has order $4$. So the numbering of part 2 pairs $H_1 = \langle b \rangle$ with $K_2$ and then $H_2 = \langle a \rangle$ with $K_1$. For the second step, $a = (ab^2)(b^2)$ gives $p_1(a) = ab^2$. The automorphism of [[grp.series.remak-decompositions-and-central-automorphisms]] is therefore

$$\theta : \quad b \mapsto ab^3, \qquad a \mapsto ab^2 ,$$

which carries $\langle b \rangle$ to $K_2$ and $\langle a \rangle$ to $K_1$.

The example shows why the theorem on sums is needed: the round trips $f_j$ are not all zero or bijective, and one must know that they cannot all be nilpotent.

<!-- unit: kind=example id=grp.series.eg-remak-decompositions-of-three-abelian-groups check=attacked,script -->
**Example (all Remak decompositions of $V_4$, $C_2 \times C_4$ and $C_6 \times C_2$).**

- $V_4$ has three: the three pairs of subgroups of order $2$ (the pair of this lesson).
- $C_2 \times C_4 = \langle a \rangle \times \langle b \rangle$ has four: $\lbrace U, W \rbrace$ with $U \in \lbrace \langle a \rangle, \langle ab^2 \rangle \rbrace$ and $W \in \lbrace \langle b \rangle, \langle ab \rangle \rbrace$ (Exercise 1).
- $C_6 \times C_2 = \langle c \rangle \times \langle d \rangle$ has three: $\langle c^2 \rangle$, of order $3$, together with any two of the three subgroups $\langle c^3 \rangle$, $\langle d \rangle$, $\langle c^3 d \rangle$ of order $2$ (Exercise 1).

In each group the decompositions have the same types of factors: $C_2, C_2$; then $C_2, C_4$; then $C_2, C_2, C_3$. These groups are abelian, so every automorphism is central, and by [[grp.series.remak-decompositions-and-central-automorphisms]] the decompositions of each group form one orbit under its automorphism group. The counts agree with part 3 of that theorem:

- $|\operatorname{Aut}(V_4)| = 6$, and the automorphisms keeping the set $\lbrace \langle a \rangle, \langle b \rangle \rbrace$ are the identity and the exchange of $a$ and $b$: $6/2 = 3$.
- $|\operatorname{Aut}(C_2 \times C_4)| = 8$ ([[grp.products.eg-aut-of-c4-times-c2]]), and the automorphisms keeping $\langle a \rangle$ and $\langle b \rangle$ are $a \mapsto a$, $b \mapsto b^{\pm 1}$: $8/2 = 4$.
- $|\operatorname{Aut}(C_6 \times C_2)| = 12$, and four automorphisms keep the set $\lbrace \langle c^2 \rangle, \langle c^3 \rangle, \langle d \rangle \rbrace$ (they may exchange $c^3$ and $d$, and may invert $c^2$): $12/4 = 3$.

<!-- unit: kind=example id=grp.series.eg-two-decompositions-of-d6 check=attacked,script -->
**Example ($D_6 \cong S_3 \times C_2$: two choices of the factor $S_3$, one of the centre).** Let $D_6 = \langle r, s \rangle$ be the dihedral group of order $12$, with $r^6 = s^2 = e$ and $s r s^{-1} = r^{-1}$. By part 2 of [[grp.series.decomposition-of-dihedral-groups]] it has exactly two decompositions into two factors,

$$D_6 = \langle r^2, s \rangle \times \langle r^3 \rangle = \langle r^2, sr \rangle \times \langle r^3 \rangle ,$$

with first factor isomorphic to $S_3$ and second factor the centre $Z = \langle r^3 \rangle$. Both are Remak decompositions, and by the Krull–Remak–Schmidt theorem every Remak decomposition of $D_6$ has two factors; so these are all.

The central automorphism that carries one to the other can be written down. A homomorphism $z : D_6 \to Z$ kills $r^2$, since $r^2 = s^{-1} r^{-1} s r$ is a commutator and $Z$ is abelian; so $z$ factors through $D_6 / \langle r^2 \rangle$, a group of order $4$ in which the cosets of $r$ and $s$ have order $2$ and commute, that is, a Klein four-group with those two cosets as generators. A homomorphism from it to $Z \cong C_2$ may send the two generators anywhere. So $z$ is determined by $z(r), z(s) \in \lbrace e, r^3 \rbrace$, and all four choices occur. By part 4 of [[grp.series.central-automorphism]], $\mathrm{id} + z$ is an automorphism exactly when $z(r^3) \ne r^{-3} = r^3$. Since $z(r^3) = z(r)^3 = z(r)$, this means $z(r) = e$. So $D_6$ has four homomorphisms to its centre and two central automorphisms: the identity, and

$$\theta : \quad r \mapsto r, \qquad s \mapsto s r^3 .$$

$\theta$ fixes $Z$ and carries $\langle r^2, s \rangle$ to $\langle r^2, s r^3 \rangle = \langle r^2, sr \rangle$, because $s r^3 = (sr) r^2$. Part 3 of [[grp.series.remak-decompositions-and-central-automorphisms]] gives the count $2 / 1 = 2$: only the identity keeps the first decomposition.

<!-- unit: kind=example id=grp.series.eg-central-automorphisms-of-small-groups check=attacked,script -->
**Example (homomorphisms to the centre, and central automorphisms, of some small groups).** For each group the table gives the order of the centre, the number of homomorphisms $z : G \to Z(G)$, and the number of those for which $\mathrm{id} + z$ is an automorphism, which is $|\operatorname{Aut}_c(G)|$.

| $G$ | order of $Z(G)$ | homomorphisms to $Z(G)$ | central automorphisms |
|---|---|---|---|
| $C_2$ | $2$ | $2$ | $1$ |
| $C_4$ | $4$ | $4$ | $2$ |
| $V_4$ | $4$ | $16$ | $6$ |
| $C_2 \times C_4$ | $8$ | $32$ | $8$ |
| $S_3$ | $1$ | $1$ | $1$ |
| $D_4$ | $2$ | $4$ | $4$ |
| $Q_8$ | $2$ | $4$ | $4$ |
| $S_3 \times C_2 \cong D_6$ | $2$ | $4$ | $2$ |

For the abelian groups the last column is the order of the automorphism group. For $D_4$ and $Q_8$ every $\mathrm{id} + z$ is an automorphism, because the centre lies in the derived subgroup and $z$ kills the derived subgroup (Exercise 16); the four central automorphisms are $r \mapsto r^{\pm 1}$, $s \mapsto s$ or $s r^2$ in $D_4$, and $i \mapsto \pm i$, $j \mapsto \pm j$ in $Q_8$. In both groups they are exactly the inner automorphisms. For $S_3 \times C_2$ the count was made in [[grp.series.eg-two-decompositions-of-d6]]. Exercise 5 asks for the derivations.

The number of Remak decompositions is not the number of central automorphisms: $D_4$ is indecomposable and has four central automorphisms, each of which maps $D_4$ to itself.

<!-- unit: kind=example id=grp.series.eg-decompositions-unique-as-subgroups check=attacked -->
**Example ($S_3 \times S_3$, $S_3 \times A_4$ and $A_5 \times A_5$: unique as subgroups).** Each of these groups has trivial centre, since the centre of a product is the product of the centres ([[grp.products.centre-of-product]]) and $S_3$, $A_4$, $A_5$ have trivial centre. Each is finite. The factors shown are indecomposable: $S_3$ and $A_4$ by part 3 of [[grp.series.decomposition-of-dihedral-groups]], and $A_5$ because it is simple ([[grp.permutations.a5-simple]]). So by [[grp.series.unique-decomposition-without-central-automorphisms]] the two coordinate subgroups are the only indecomposable direct factors, and the decomposition shown is the only Remak decomposition. For $A_5 \times A_5$ the second hypothesis of part 2 holds as well: a simple non-abelian group has no abelian quotient other than $1$, and neither has a product of two such groups, since in an abelian quotient of $A_5 \times A_5$ the image of each coordinate subgroup is an abelian quotient of $A_5$, hence trivial, and the two coordinate subgroups generate the group.

The script confirms the statement for $S_3 \times S_3$ and $S_3 \times A_4$ by listing normal subgroups; it does not treat $A_5 \times A_5$, of order $3600$.

A consequence used in the cluster on products: an automorphism of such a group must permute the members of its one Remak decomposition (part 2 of [[grp.series.remak-decompositions-and-central-automorphisms]]), which is how [[grp.products.aut-of-power]] finds the automorphisms of $S_3^n$.

<!-- unit: kind=example id=grp.series.eg-centreless-group-without-chain-conditions check=attacked -->
**Example (a group without Min-n whose factors are unique: $D_\infty \times D_\infty$).** Let $D_\infty = \langle r, s \rangle$ be the infinite dihedral group ([[grp.zoo.infinite-dihedral]]): $r$ has infinite order, $s^2 = e$ and $s r s^{-1} = r^{-1}$. Its elements are the rotations $r^k$ and the reflections $s r^k$.

- *$D_\infty$ is indecomposable.* Let $N \ne 1$ be a normal subgroup. If $N$ contains a reflection $x = s r^k$, it contains $r x r^{-1} = s r^{k-2}$ and so $x \cdot r x r^{-1} = s r^k s r^{k-2} = r^{-2}$. So $N$ contains a rotation $r^m$ with $m \ne 0$ in every case. Two normal subgroups other than $1$, containing $r^m$ and $r^n$ with $m, n \ne 0$, both contain $r^{mn} \ne e$. By part 1 of [[grp.series.indecomposability-criteria]], $D_\infty$ is indecomposable.
- *Its centre is trivial.* A rotation $r^k$ with $k \ne 0$ does not commute with $s$, since $s r^k s^{-1} = r^{-k} \ne r^k$; a reflection $s r^k$ does not commute with $r$, since $r (s r^k) r^{-1} = s r^{k-2}$.
- *It does not satisfy Min-n.* The subgroups $\langle r^{2^k} \rangle$, $k \ge 0$, are normal and strictly decreasing.

So $G = D_\infty \times D_\infty$ has trivial centre and does not satisfy Min-n (its quotient $D_\infty$ does not, and Min-n passes to quotients). Part 2 of the uniqueness theorem and the Krull–Remak–Schmidt theorem do not apply to $G$. Part 1 of [[grp.series.unique-decomposition-without-central-automorphisms]] does: the two coordinate subgroups form the only Remak decomposition of $G$.

<!-- unit: kind=example id=grp.series.eg-cancellation-used check=attacked,script -->
**Example (cancellation used to identify a group).** Let $G$ be a finite group with $G \times C_2 \cong D_6$. Then $G \cong S_3$: by [[grp.series.eg-two-decompositions-of-d6]], $D_6 \cong S_3 \times C_2$, so $G \times C_2 \cong S_3 \times C_2$, and part 1 of [[grp.series.cancellation-and-roots]] cancels $C_2$. Without the theorem one would argue that $G$ has order $6$ and is not abelian, and then use that $S_3$ is the only non-abelian group of order $6$; cancellation needs no classification.

<!-- unit: kind=example id=grp.series.eg-cancellation-identifies-a-complement check=attacked,script -->
**Example (the eight Remak decompositions of $D_4 \times C_2$).** Let $G = D_4 \times \langle t \rangle$ with $D_4 = \langle r, s \rangle$ ([[grp.zoo.d4]]) and $t^2 = e$. Its centre is $\lbrace e, r^2, t, r^2 t \rbrace$ and its derived subgroup is $\langle r^2 \rangle$.

By the Krull–Remak–Schmidt theorem every Remak decomposition of $G$ is $G = N \times C$ with $N \cong D_4$ and $C \cong C_2$. In such a decomposition $C = \langle c \rangle$ with $c$ central of order $2$, and $N$ has index $2$ and does not contain $c$. Conversely, let $c$ be a central element of order $2$ and $N$ a subgroup of index $2$ with $c \notin N$. Then $N$ and $\langle c \rangle$ are normal, meet only in $e$, and their product has $16$ elements; so $G = N \times \langle c \rangle$. Is this a Remak decomposition, that is, is $N$ indecomposable? Yes, and cancellation shows it without looking at $N$: $N \times C_2 \cong G \cong D_4 \times C_2$, so $N \cong D_4$ by [[grp.series.cancellation-and-roots]].

Now count. A subgroup of index $2$ is the kernel of a homomorphism onto $C_2$, which kills the derived subgroup; so every subgroup of index $2$ contains $r^2$, and $c$ is $t$ or $r^2 t$. A homomorphism $\varphi : G \to C_2$ is determined by the values at $r$, $s$, $t$, which may be chosen freely, and $\varphi(r^2 t) = \varphi(t)$. For either choice of $c$, the condition $c \notin \ker \varphi$ is that $\varphi(t)$ is not the identity, which leaves $4$ homomorphisms. The condition is the same for both choices of $c$, so there are four subgroups $N$, each of which can be used with $\langle t \rangle$ and with $\langle r^2 t \rangle$. So $G$ has $4 \cdot 2 = 8$ Remak decompositions.

<!-- unit: kind=false-statement id=grp.series.false-factors-are-unique-as-subgroups check=attacked,script -->
**False: "the indecomposable factors of a finite group are unique as subgroups."**

*Why it is tempting.* The theorem says that the factors are unique up to isomorphism and order, and for many familiar groups ($C_n$, $S_3 \times S_3$) they are unique as subgroups.

*Witness.* $V_4 = \langle a \rangle \times \langle b \rangle = \langle a \rangle \times \langle ab \rangle$, and $\langle b \rangle \ne \langle ab \rangle$. Order $4$ is least: a group of order $1$, $2$ or $3$ is trivial or of prime order, so it has no decomposition or only itself, and $C_4$ is indecomposable.

*Where the tempting argument fails.* The exchange property gives $G = K_j \times L$ and an isomorphism $H \to K_j$; it does not give $H = K_j$. The isomorphism is the restriction of a projection, which moves each element of $H$ by an element of the centre, and in $V_4$ the centre is everything. If the only homomorphism $G \to Z(G)$ is trivial, this argument forces equality. Exercise 11 gives a necessary and sufficient condition for uniqueness of the decomposition under the chain conditions.

<!-- unit: kind=false-statement id=grp.series.false-direct-factor-is-a-product-of-given-factors check=attacked,script -->
**False: "if $G = H_1 \times \cdots \times H_r$ with indecomposable factors, then every direct factor of $G$ is the product of some of the $H_i$."**

*Why it is tempting.* It is true for the direct factors one sees first, and it is true up to isomorphism (Exercise 18). It is also true as stated when $Z(G) = 1$, by part 1 of [[grp.series.unique-decomposition-without-central-automorphisms]].

*Witness.* In $V_4 = \langle a \rangle \times \langle b \rangle$ the subgroup $\langle ab \rangle$ is a direct factor, with complement $\langle b \rangle$, and it is none of $1$, $\langle a \rangle$, $\langle b \rangle$, $V_4$. Order $4$ is least, for the reason given under [[grp.series.false-factors-are-unique-as-subgroups]].

*Where the tempting argument fails.* The argument "decompose the direct factor $A$ and its complement, and compare with $H_1, \dots, H_r$" produces a second Remak decomposition, and the theorem then matches its members with the $H_i$ only up to isomorphism.

<!-- unit: kind=false-statement id=grp.series.false-two-decompositions-share-a-factor check=attacked,script -->
**False: "any two Remak decompositions of a finite group have a subgroup in common."**

*Why it is tempting.* The exchange property replaces the factors one at a time, so two decompositions seem to be joined by a path along which neighbours share all but one factor; and in $V_4$ any two of the three decompositions do share a subgroup, because they are pairs taken from only three subgroups.

*Witness.* In $C_2 \times C_4 = \langle a \rangle \times \langle b \rangle$ the decompositions $\lbrace \langle a \rangle, \langle b \rangle \rbrace$ and $\lbrace \langle ab^2 \rangle, \langle ab \rangle \rbrace$ have no subgroup in common ([[grp.series.eg-exchange-in-c2-times-c4]]). Order $8$ is least: a group of order less than $8$ with more than one Remak decomposition is decomposable and is neither of prime order nor cyclic nor $S_3$, which leaves only $V_4$.

*Where the tempting argument fails.* Neighbours on the path share all but one factor, but the two ends need not share any: in the witness the path is $\lbrace \langle a \rangle, \langle b \rangle \rbrace$, $\lbrace \langle a \rangle, \langle ab \rangle \rbrace$, $\lbrace \langle ab^2 \rangle, \langle ab \rangle \rbrace$.

<!-- unit: kind=false-statement id=grp.series.false-any-isomorphic-factor-can-be-exchanged check=attacked -->
**False: "in the exchange property, any $K_j$ that is isomorphic to $H$ can take the place of $H$: if $G = H \times L = K_1 \times \cdots \times K_s$ with all of $H, K_1, \dots, K_s$ indecomposable and $K_j \cong H$, then $G = K_j \times L$."**

*Why it is tempting.* The theorem ends with an isomorphism $H \cong K_j$, and it is easy to remember it as "isomorphic factors are interchangeable".

*Witness.* $G = V_4$, $H = \langle a \rangle$, $L = \langle b \rangle$, and the second decomposition $K_1 = \langle b \rangle$, $K_2 = \langle a \rangle$. Then $K_1 \cong H$, but $K_1 L = \langle b \rangle$ is not $G$.

*Where the tempting argument fails.* Part (c) of the exchange property starts from an index $j$ for which the round trip $f_j = \pi \circ p_j$ is an automorphism of $H$, and an abstract isomorphism $K_j \cong H$ does not provide that. In the witness $p_1(a) = e$, so $f_1$ is the trivial map.

<!-- unit: kind=false-statement id=grp.series.false-every-central-endomorphism-is-an-automorphism check=attacked -->
**False: "for every homomorphism $z : G \to Z(G)$ the map $x \mapsto x\, z(x)$ is an automorphism of $G$; so the central automorphisms of $G$ correspond to the elements of $\operatorname{Hom}(G, Z(G))$."**

*Why it is tempting.* The map is always an endomorphism, it differs from the identity only by central elements, and for groups such as $D_4$ and $Q_8$ the statement is true.

*Witness.* $G = C_2$ and $z = \mathrm{id}$: then $x\, z(x) = x^2 = e$ for both elements. Order $2$ is least, since the trivial group has only one map. A witness that is injective and still not an automorphism needs an infinite group: on $\mathbb{Z}$, with $z = \mathrm{id}$, the map is $x \mapsto 2x$.

*Where the tempting argument fails.* The proposed inverse is $x \mapsto x\, z(x)^{-1}$. Composing gives $x \mapsto x\, z(x)^{-1} z(x)\, z(z(x))^{-1} = x\, z(z(x))^{-1}$, which is $x$ only if $z \circ z$ is trivial. That holds when $z$ kills the centre, for example when $Z(G)$ lies in the derived subgroup, and it fails in the witness, where $z \circ z = \mathrm{id}$.

<!-- unit: kind=false-statement id=grp.series.false-cancellation-in-all-groups check=attacked -->
**False: "if $G \times H \cong G \times K$ then $H \cong K$, for all groups."**

*Why it is tempting.* It is true for finite groups and for all groups with Max-n and Min-n ([[grp.series.cancellation-and-roots]]), and it looks like a law of arithmetic.

*Witness.* Let $G$ be the direct sum of countably many copies of $\mathbb{Z}$: the sequences $(k_1, k_2, \dots)$ of integers with only finitely many non-zero entries. Then $(m, (k_1, k_2, \dots)) \mapsto (m, k_1, k_2, \dots)$ is an isomorphism $\mathbb{Z} \times G \to G$. So $G \times \mathbb{Z} \cong G \cong G \times 1$, while $\mathbb{Z} \not\cong 1$. The same witness is worked out in [[grp.products.false-cancellation-for-infinite-groups]].

*Where the tempting argument fails.* Proof A of cancellation uses the numbers $m_T$, which are defined only for groups with both chain conditions, and $G$ satisfies neither: the subgroups of sequences vanishing in the first $m$ places decrease strictly, and the subgroups of sequences vanishing beyond the first $m$ places increase strictly. No such numbers can exist for $G$: additivity would give $m_{\mathbb{Z}}(G) + 1 = m_{\mathbb{Z}}(G)$. Proof B needs finite groups. Both chain conditions fail in this witness at once; the lesson gives no witness in which only one of them fails.

<!-- unit: kind=false-statement id=grp.series.false-semidirect-decompositions-are-unique check=attacked,script -->
**False: "the factors of a decomposition of a finite group as a semidirect product are unique up to isomorphism."**

*Why it is tempting.* A semidirect product is the next thing after a direct product, and for composition series the factors are unique whether or not anything splits ([[grp.series.jordan-holder]]).

*Witness.* In $D_4 = \langle r, s \rangle$,

$$D_4 = \langle r \rangle \rtimes \langle s \rangle = \langle s, r^2 \rangle \rtimes \langle rs \rangle .$$

In the first, the normal subgroup is cyclic of order $4$; in the second it is $\lbrace e, s, r^2, s r^2 \rbrace \cong V_4$, and $rs$ is an element of order $2$ outside it. The complements are both of order $2$, and the normal factors $C_4$ and $V_4$ are not isomorphic.

*Where the tempting argument fails.* The proof of the theorem uses the projections onto both factors as normal endomorphisms. For $G = N \rtimes Q$ with $Q$ not normal, the map $nq \mapsto q$ is an endomorphism whose image $Q$ is not normal, so it is not a normal endomorphism; and $nq \mapsto n$ is in general not a homomorphism at all. The theorem on sums has nothing to apply to. What survives for a semidirect product is much weaker: the composition factors of $N$ and of $Q$ together are those of $G$.

**Dropping the hypotheses of the main theorem, in turn.** *Indecomposable:* without it the statement is empty, since $C_6$ is the product of the single factor $C_6$ and also of the two factors $C_2$ and $C_3$. *Normal subgroups:* [[grp.series.false-semidirect-decompositions-are-unique]]. *The chain conditions:* the consequence on cancellation fails ([[grp.series.false-cancellation-in-all-groups]]). The lesson has no witness of a group with two decompositions into finitely many indecomposable factors of different types. The writer believes that such groups exist, among finitely generated groups that satisfy Max-n and not Min-n, but none is constructed or checked here.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List all Remak decompositions, as sets of subgroups, of each of the groups

$$V_4 = \lbrace e, a, b, ab \rbrace, \qquad C_2 \times C_4 = \langle a \rangle \times \langle b \rangle, \qquad C_6 \times C_2 = \langle c \rangle \times \langle d \rangle ,$$

where in the second group $|a| = 2$ and $|b| = 4$, and in the third $|c| = 6$ and $|d| = 2$.

<details>
<summary>Solution</summary>

**Answer.** Three, four and three:

- $V_4$: $\lbrace \langle a \rangle, \langle b \rangle \rbrace$, $\lbrace \langle a \rangle, \langle ab \rangle \rbrace$, $\lbrace \langle b \rangle, \langle ab \rangle \rbrace$.
- $C_2 \times C_4$: $\lbrace \langle a \rangle, \langle b \rangle \rbrace$, $\lbrace \langle a \rangle, \langle ab \rangle \rbrace$, $\lbrace \langle ab^2 \rangle, \langle b \rangle \rbrace$, $\lbrace \langle ab^2 \rangle, \langle ab \rangle \rbrace$.
- $C_6 \times C_2$: $\lbrace \langle c^2 \rangle, \langle c^3 \rangle, \langle d \rangle \rbrace$, $\lbrace \langle c^2 \rangle, \langle c^3 \rangle, \langle c^3 d \rangle \rbrace$, $\lbrace \langle c^2 \rangle, \langle d \rangle, \langle c^3 d \rangle \rbrace$.

All three groups are finite, so by [[grp.series.krull-remak-schmidt]] every Remak decomposition of one of them has the same number of factors, of the same isomorphism types, as the one decomposition we know.

*$V_4$.* The known decomposition has two factors of order $2$. $V_4$ has three subgroups of order $2$; any two of them meet only in $e$ and have a product of order $4$. So the decompositions are the three pairs.

*$C_2 \times C_4$.* The known decomposition has types $C_2$ and $C_4$. The elements of order $4$ are $b, b^3, ab, ab^3$, so the cyclic subgroups of order $4$ are $\langle b \rangle = \lbrace e, b, b^2, b^3 \rbrace$ and $\langle ab \rangle = \lbrace e, ab, b^2, ab^3 \rbrace$. The elements of order $2$ are $a$, $b^2$, $ab^2$. A subgroup $U$ of order $2$ and a cyclic subgroup $W$ of order $4$ give a decomposition exactly when $U \cap W = 1$, since then $|UW| = 8$. Both choices of $W$ contain $b^2$ and neither contains $a$ or $ab^2$. So $U$ is $\langle a \rangle$ or $\langle ab^2 \rangle$, $W$ is $\langle b \rangle$ or $\langle ab \rangle$, and all four combinations occur.

*$C_6 \times C_2$.* Since $C_6 = \langle c^3 \rangle \times \langle c^2 \rangle \cong C_2 \times C_3$, the group has the Remak decomposition $\langle c^3 \rangle \times \langle c^2 \rangle \times \langle d \rangle$, of types $C_2, C_3, C_2$. The elements of order $3$ are $c^2$ and $c^4$, so the factor of order $3$ is always $\langle c^2 \rangle$. The elements $x$ with $x^2 = e$ form the subgroup $V = \lbrace e, c^3, d, c^3 d \rbrace$. The two factors of order $2$ lie in $V$ and their product has order $4$, so it is $V$; they are two of the three subgroups of order $2$ of $V$. Conversely any two of those have product $V$, and $V \cap \langle c^2 \rangle = 1$ with $|V|\,|\langle c^2 \rangle| = 12$, so each of the three choices gives a decomposition.

**Techniques.** None from the registry. The solution reads off the possible factors from the element orders, after the main theorem has fixed their types.

**Where else.** [[grp.series.eg-remak-decompositions-of-small-groups]]; [[grp.series.eg-decomposable-in-more-than-one-way]]; [[grp.products.eg-aut-of-c4-times-c2]], where the same elements of order $4$ and $2$ are listed to find the automorphisms.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** How many Remak decompositions, as sets of subgroups, has $D_6$? How many has $S_3 \times C_2 \times C_2$?

<details>
<summary>Solution</summary>

**Answer.** $2$ and $12$.

*$D_6$.* By part 2 of [[grp.series.decomposition-of-dihedral-groups]], $D_6$ has exactly two decompositions into two factors other than $1$, both with factors isomorphic to $S_3$ and $C_2$, which are indecomposable. By [[grp.series.krull-remak-schmidt]] every Remak decomposition of $D_6$ has two factors. So there are two.

*$G = S \times \langle t \rangle \times \langle u \rangle$ with $S \cong S_3$ and $t, u$ of order $2$.* By the theorem every Remak decomposition is $\lbrace N, C, C' \rbrace$ with $N \cong S_3$ and $C \cong C' \cong C_2$.

The factors of order $2$. A normal subgroup of order $2$ is central, because a conjugate of its non-trivial element is again its non-trivial element. The centre of $G$ is $Z = \langle t, u \rangle \cong V_4$, since $Z(S_3) = 1$ ([[grp.products.centre-of-product]]). So $C, C' \le Z$, and $CC'$ has order $4$, so $CC' = Z$ and $G = N \times Z$. The pair $\lbrace C, C' \rbrace$ is one of the three pairs of subgroups of order $2$ of $Z$, and each such pair has product $Z$.

The factor $N$. It is a normal subgroup with $G = N \times Z$. Let $w : S \to Z$ be the map sending $x \in S$ to the inverse of the component of $x$ in $Z$ for the decomposition $N \times Z$. It is a homomorphism, as the composite of a projection with inversion in the abelian group $Z$, and $x\, w(x)$ is the component of $x$ in $N$. So $N$ contains $N_w = \lbrace x\, w(x) : x \in S \rbrace$, which has $6$ elements because different $x$ lie in different cosets of $Z$. As $|N| = 6$, $N = N_w$. Conversely, for every homomorphism $w : S \to Z$ let $z = w \circ \pi_S$, where $\pi_S$ is the projection of $G$ onto $S$ along $Z$. It is a homomorphism $G \to Z(G)$ that kills $Z$, so by part 4 of [[grp.series.central-automorphism]] $\mathrm{id} + z$ is a central automorphism of the finite group $G$. It fixes $Z$ elementwise and maps $S$ onto $N_w$; hence $G = N_w \times Z$. Different $w$ give different $N_w$, since $N_w$ meets the coset $xZ$ only in $x\, w(x)$. A homomorphism $S_3 \to V_4$ has abelian image and so kills $A_3$; it is determined by the image of a transposition, which can be any of the four elements of $V_4$. So there are $4$ subgroups $N$.

Every choice of $N$ and of $\lbrace C, C' \rbrace$ gives a decomposition: $G = N \times Z$ and $Z = C \times C'$, so $G = N \times C \times C'$ ([[grp.series.direct-factors-compose]], part 2). The total is $4 \cdot 3 = 12$.

**Techniques.** [[tech.homomorphisms-to-the-centre]]: the complements of the centre are the images of $S$ under the central automorphisms $\mathrm{id} + z$, one for each homomorphism $S \to Z$. [[tech.abelianise]]: a homomorphism from $S_3$ to an abelian group is determined on $S_3 / A_3$.

**Where else.** [[grp.series.eg-two-decompositions-of-d6]] is the case of one central factor; Exercise 19 is the general count; [[grp.products.central-automorphisms-of-product]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $G = H \times L$, let $\pi : G \to H$ be the projection $hl \mapsto h$, and let $K$ be a subgroup of $G$ with $\pi(K) = H$. The following argument shows that $G = KL$. Supply the missing step.

1. Let $g \in G$.
2. *(missing)*
3. Then $\pi(k^{-1} g) = \pi(k)^{-1} \pi(g) = e$, so $k^{-1} g \in \ker \pi = L$.
4. So $g = k \cdot k^{-1} g \in KL$.

<details>
<summary>Solution</summary>

**Step 2.** Since $\pi(g) \in H = \pi(K)$, there is $k \in K$ with $\pi(k) = \pi(g)$.

This is Step 6 in the proof of part 1 (c) of [[grp.series.exchange-property]]. The hypothesis $\pi(K) = H$ is what the surjectivity of $\beta$ says there; without it the conclusion fails, for instance for $K = 1$.

**Techniques.** None from the registry. The step chooses an element of $K$ with the same image as $g$ and uses that the kernel of $\pi$ is $L$.

**Where else.** [[grp.cosets.dedekind-law]] and [[grp.homs.correspondence]] rest on the same step: two elements with the same image differ by an element of the kernel.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $G$ be a group and, for $g \in G$, let $c_g$ be the inner automorphism $x \mapsto g x g^{-1}$. Prove that $c_g$ is a central automorphism of $G$ if and only if the coset $gZ(G)$ lies in the centre of $G/Z(G)$. Deduce that every inner automorphism of $G$ is central if and only if $G/Z(G)$ is abelian, and that in a group with trivial centre no inner automorphism except the identity is central.

<details>
<summary>Solution</summary>

Write $Z = Z(G)$. By definition $c_g$ is central if and only if $x^{-1} c_g(x) = x^{-1} g x g^{-1} \in Z$ for every $x \in G$. In the quotient $G/Z$ this says that

$$(xZ)^{-1} (gZ) (xZ) (gZ)^{-1} = Z \qquad \text{for every } x \in G ,$$

that is, $(gZ)(xZ) = (xZ)(gZ)$ for every $x$: the coset $gZ$ commutes with every element of $G/Z$.

So every $c_g$ is central exactly when every coset $gZ$ is central in $G/Z$, that is, when $G/Z$ is abelian. If $Z = 1$, then $G/Z \cong G$ has trivial centre, so $c_g$ is central only when $gZ = Z$, that is $g = e$, and then $c_g = \mathrm{id}$.

The cosets $gZ$ that are central in $G/Z$ form the second term of the upper central series of $G$ modulo the first ([[grp.nilpotent.upper-central-series]]). So $\operatorname{Inn}(G) \cap \operatorname{Aut}_c(G)$ is the image of that second term under $g \mapsto c_g$.

**Techniques.** [[tech.work-in-a-quotient]]: the condition "lies in $Z(G)$" becomes an equation in $G/Z(G)$.

**Where else.** [[grp.nilpotent.upper-central-series]]; [[grp.series.eg-central-automorphisms-of-small-groups]], where for $D_4$ and $Q_8$ the quotient by the centre is abelian and all inner automorphisms are central; [[grp.homs.inner-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** For each of the groups $D_4$, $Q_8$, $S_3 \times C_2$ and $C_2 \times C_4$, find the number of homomorphisms from the group to its centre and the number of central automorphisms.

<details>
<summary>Solution</summary>

**Answer.** $D_4$: $4$ and $4$. $Q_8$: $4$ and $4$. $S_3 \times C_2$: $4$ and $2$. $C_2 \times C_4$: $32$ and $8$.

By parts 1 and 4 of [[grp.series.central-automorphism]], the central automorphisms of a finite group $G$ are the maps $\mathrm{id} + z$ with $z : G \to Z(G)$ a homomorphism such that $z(c) \ne c^{-1}$ for every $c \ne e$ in $Z(G)$; different $z$ give different maps.

*$D_4 = \langle r, s \rangle$.* The centre is $Z = \langle r^2 \rangle$, of order $2$ ([[grp.zoo.d4]]). A homomorphism $z : D_4 \to Z$ has abelian image, so it kills the commutator $r s r^{-1} s^{-1} = r^2$ and factors through $D_4 / \langle r^2 \rangle$, a Klein four-group generated by the cosets of $r$ and $s$. So $z$ is determined by $z(r), z(s) \in Z$ and all $4$ choices occur. For each of them $z(r^2) = e \ne r^{-2}$, so all $4$ maps $\mathrm{id} + z$ are automorphisms.

*$Q_8$.* The centre is $\lbrace 1, -1 \rbrace$ and $-1 = i j i^{-1} j^{-1}$ is a commutator ([[grp.zoo.q8]]). As for $D_4$: $z$ factors through $Q_8 / \lbrace \pm 1 \rbrace$, a Klein four-group generated by the cosets of $i$ and $j$, so there are $4$ homomorphisms, each kills $-1$, and all $4$ give automorphisms.

*$G = S \times \langle t \rangle$ with $S \cong S_3$.* The centre is $\langle t \rangle$ ([[grp.products.centre-of-product]]). A homomorphism from a product to an abelian group is a pair of homomorphisms from the factors ([[grp.products.homs-out-of-product]]). There are $2$ homomorphisms $S_3 \to C_2$ (trivial and sign) and $2$ homomorphisms $\langle t \rangle \to \langle t \rangle$ (trivial and identity), so $4$ in all. The condition $z(t) \ne t^{-1} = t$ excludes the two with $z(t) = t$. So there are $2$ central automorphisms: the identity, and the map fixing $t$ that multiplies every element of $S$ outside $A_3$ by $t$.

*$C_2 \times C_4 = \langle a \rangle \times \langle b \rangle$.* The group is abelian, so its centre is the whole group and every automorphism is central. A homomorphism to the group itself is a pair: the image of $a$ can be any of the $4$ elements $x$ with $x^2 = e$, and the image of $b$ any of the $8$ elements; that makes $32$. Such a map is an automorphism exactly when the image $b'$ of $b$ has order $4$ ($4$ choices) and the image $a'$ of $a$ has order $2$ and is not in $\langle b' \rangle$, that is $a' \ne b^2$ ($2$ choices), since then $\langle a' \rangle \times \langle b' \rangle$ is the whole group. So there are $8$ automorphisms.

**Techniques.** [[tech.homomorphisms-to-the-centre]]: central automorphisms are listed as $\mathrm{id} + z$. [[tech.abelianise]]: homomorphisms into the abelian group $Z(G)$ are counted on the quotient by the derived subgroup.

**Where else.** [[grp.series.eg-central-automorphisms-of-small-groups]]; [[grp.products.eg-aut-of-c4-times-c2]]; [[x.grp.series.fitting-lemma.05]], where the normal endomorphisms of $D_4$ and $Q_8$ are found to be the maps $z$ and $\mathrm{id} + z$.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.06 form=prove marking=judged level=1 check=attacked -->
**Exercise 6.** Let $G$ be any group, with no chain condition assumed, and suppose that $G = H \times K$ and $G = H \times L$ with the same subgroup $H$. Prove that $K \cong L$. Show by an example that $K$ and $L$ need not be equal. Why does this not prove that $G = H \times K = H' \times L$ with $H \cong H'$ implies $K \cong L$?

<details>
<summary>Solution</summary>

By part 1 of [[grp.products.direct-factor-quotient]], $G/H \cong K$ from the first decomposition and $G/H \cong L$ from the second. So $K \cong L$. (Explicitly: the restriction to $L$ of the projection of $G$ onto $K$ along $H$ is a homomorphism $L \to K$ with kernel $L \cap H = 1$, and it is surjective because $G = HL$.)

Example: $V_4 = \langle a \rangle \times \langle b \rangle = \langle a \rangle \times \langle ab \rangle$, with $H = \langle a \rangle$, $K = \langle b \rangle$ and $L = \langle ab \rangle$.

If $H$ and $H'$ are only isomorphic, the quotients $G/H$ and $G/H'$ are quotients by different subgroups, and nothing identifies them. The statement is then cancellation in its internal form. It is true when $G$ satisfies Max-n and Min-n ([[grp.series.cancellation-and-roots]]), by a much longer route, and false in general: the witness of [[grp.series.false-cancellation-in-all-groups]] can be put in this form ([[grp.products.cancellation-forms-equivalent]]).

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]]: both complements are identified with the one quotient $G/H$.

**Where else.** [[grp.products.direct-factor-quotient]]; [[grp.products.complements-are-isomorphic]], for complements of a normal subgroup in general; [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.07 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 7.** True or false?

- (a) $C_2 \times D_4 \cong C_2 \times Q_8$.
- (b) $D_6 \times C_3 \cong S_3 \times C_6$.

<details>
<summary>Solution</summary>

**(a) False.** Both groups are finite. If they were isomorphic, part 1 of [[grp.series.cancellation-and-roots]] would give $D_4 \cong Q_8$. But $D_4$ has five elements of order $2$ and $Q_8$ has one ([[grp.zoo.d4]], [[grp.zoo.q8]]).

**(b) True.** $D_6 \cong S_3 \times C_2$ ([[grp.series.decomposition-of-dihedral-groups]], part 2) and $C_6 \cong C_2 \times C_3$ ([[grp.products.crt]]). So both groups are isomorphic to $S_3 \times C_2 \times C_3$, after reordering the factors.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (a), after cancellation has reduced the question to $D_4$ against $Q_8$: the number of elements of order $2$.

**Where else.** [[grp.series.eg-cancellation-used]]; Exercise 8 separates the two groups of (a) without cancelling; [[grp.products.cancellation]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** For $T = C_2$, $T = C_4$ and $T = V_4$, find the number of homomorphisms from $T$ to $C_2 \times D_4$ and from $T$ to $C_2 \times Q_8$. Which of the three test groups tell the two groups apart?

<details>
<summary>Solution</summary>

**Answer.**

| $T$ | homomorphisms to $C_2 \times D_4$ | homomorphisms to $C_2 \times Q_8$ |
|---|---|---|
| $C_2$ | $12$ | $4$ |
| $C_4$ | $16$ | $16$ |
| $V_4$ | $112$ | $16$ |

$C_2$ and $V_4$ tell them apart; $C_4$ does not.

A homomorphism from $C_2$ to a group $X$ is given by the image of the generator, which can be any $x$ with $x^2 = e$. A homomorphism from $C_4$ is given by any $x$ with $x^4 = e$. A homomorphism from $V_4 = \langle a \rangle \times \langle b \rangle$ is given by the images of $a$ and $b$: any ordered pair $(x, y)$ with $x^2 = y^2 = e$ and $xy = yx$ ([[grp.products.homs-out-of-product]]). A homomorphism into a product is a pair of homomorphisms into the factors, so the counts multiply.

Counts for the three factors:

- $C_2$: $2$ elements with $x^2 = e$; $2$ with $x^4 = e$; $4$ commuting pairs.
- $D_4$: the elements with $x^2 = e$ are $e$, $r^2$ and the four reflections, so $6$; all $8$ elements have $x^4 = e$. For the pairs: $e$ and $r^2$ are central and commute with all $6$; a reflection $s r^k$ commutes, among the six, with $e$, $r^2$, itself and $s r^{k+2}$, so with $4$. Total $6 + 6 + 4 \cdot 4 = 28$.
- $Q_8$: the elements with $x^2 = e$ are $\pm 1$, so $2$; all $8$ have $x^4 = e$; the pairs are the $4$ pairs from $\lbrace 1, -1 \rbrace$.

Products: for $C_2 \times D_4$, $2 \cdot 6 = 12$, $2 \cdot 8 = 16$ and $4 \cdot 28 = 112$; for $C_2 \times Q_8$, $2 \cdot 2 = 4$, $2 \cdot 8 = 16$ and $4 \cdot 4 = 16$.

By [[grp.products.hom-counts-determine-group]], two finite groups that are not isomorphic are told apart by some test group; here the smallest one already does.

**Techniques.** [[tech.count-elements-by-order]]: homomorphisms from a cyclic group are counted as solutions of $x^d = e$. [[tech.distinguish-by-an-invariant]]: the number of homomorphisms from a fixed group is preserved by isomorphism.

**Where else.** [[grp.products.cancellation.proof-divide-the-hom-counts]]; [[grp.products.eg-hom-counts-of-cyclic-products]]; Proof B of [[grp.series.cancellation-and-roots]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.09 form=true-false marking=rule level=2 check=attacked -->
**Exercise 9.** True or false? Give a proof or a witness.

- (a) A finite group has only finitely many Remak decompositions.
- (b) Any two Remak decompositions of a finite group have at least one subgroup in common.
- (c) If $G$ and $H$ are finite groups and $G \times G \times G \cong H \times H \times H$, then $G \cong H$.
- (d) A central automorphism of a group $G$ fixes every commutator $x y x^{-1} y^{-1}$.
- (e) Let $G$ be finite, $G = H \times L$ with $H$ indecomposable, and let $K$ be an indecomposable direct factor of $G$ with $K \cong H$. Then $G = K \times L$.
- (f) If $G$ is a finite group with trivial centre, then every automorphism of $G$ permutes the members of a Remak decomposition of $G$.

<details>
<summary>Solution</summary>

**(a) True.** A finite group has finitely many subgroups, hence finitely many sets of subgroups.

**(b) False.** In $C_2 \times C_4 = \langle a \rangle \times \langle b \rangle$ the decompositions $\lbrace \langle a \rangle, \langle b \rangle \rbrace$ and $\lbrace \langle ab^2 \rangle, \langle ab \rangle \rbrace$ have no subgroup in common ([[grp.series.false-two-decompositions-share-a-factor]]). In $V_4$ the statement happens to be true.

**(c) True.** Part 2 of [[grp.series.cancellation-and-roots]] with $n = 3$.

**(d) True.** Let $\alpha = \mathrm{id} + z$ with $z : G \to Z(G)$ a homomorphism ([[grp.series.central-automorphism]], part 1). Then

$$\alpha(x y x^{-1} y^{-1}) = x z(x)\; y z(y)\; z(x)^{-1} x^{-1}\; z(y)^{-1} y^{-1} = x y x^{-1} y^{-1} ,$$

because the central elements $z(x), z(y)$ can be moved together and cancel. (Equivalently: $z$ kills commutators, since its image is abelian.)

**(e) False.** $G = V_4$, $H = \langle a \rangle$, $L = \langle b \rangle$, $K = \langle b \rangle$: then $KL = \langle b \rangle \ne G$ ([[grp.series.false-any-isomorphic-factor-can-be-exchanged]]).

**(f) True.** Let $H_1, \dots, H_r$ be a Remak decomposition and $\alpha$ an automorphism. Then $\alpha(H_1), \dots, \alpha(H_r)$ is a Remak decomposition (part 2 of [[grp.series.remak-decompositions-and-central-automorphisms]]). A group with trivial centre has only one ([[grp.series.unique-decomposition-without-central-automorphisms]]). So the sets $\lbrace \alpha(H_i) \rbrace$ and $\lbrace H_i \rbrace$ are equal, and $\alpha$ permutes the $H_i$. (For $G = 1$ there is nothing to permute.)

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses in (b) and (e): $V_4$ and $C_2 \times C_4$ are the first groups with more than one decomposition. [[tech.transport-structure-along-an-isomorphism]] in (f): an automorphism carries a decomposition to a decomposition.

**Where else.** [[grp.products.aut-of-power]], part 3, is (f) applied to a direct power; [[grp.products.false-automorphisms-preserve-factors]] is what happens to (f) when the centre is not trivial; [[grp.solvable.derived-subgroup]] for (d).

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $G \ne 1$ be a finite group with a Remak decomposition $G = H_1 \times \cdots \times H_r$.

- (a) Prove that $r$ is at most the length of a chief series of $G$.
- (b) Prove that equality holds if and only if every $H_i$ is a simple group.

<details>
<summary>Solution</summary>

Let $n$ be the chief length of $G$, the common length of all chief series of $G$ ([[grp.series.chief-jordan-holder]]).

**(a)** Put $N_i = H_1 H_2 \cdots H_i$ for $0 \le i \le r$, with $N_0 = 1$. Each $N_i$ is normal in $G$, as a product of normal subgroups, and

$$1 = N_0 < N_1 < \cdots < N_r = G .$$

The inclusions are strict: $N_{i-1} \cap H_i = 1$ ([[grp.products.internal-product-of-many]], condition (iii)) and $H_i \ne 1$, so $H_i$ is not contained in $N_{i-1}$. This is a normal series of $G$ without repeated terms, of length $r$. By part 2 of [[grp.series.chief-jordan-holder]], every normal series without repeated terms has length at most $n$. So $r \le n$.

**(b)** By the same part 2, the series above can be refined to a chief series, and a proper refinement is longer. So $r = n$ if and only if the series $N_0 < \cdots < N_r$ is itself a chief series, that is, if and only if for each $i$ there is no normal subgroup $M$ of $G$ with $N_{i-1} < M < N_i$.

Fix $i$. Since $N_i = N_{i-1} \times H_i$, the subgroups $M$ of $G$ with $N_{i-1} \le M \le N_i$ are the subgroups $N_{i-1} (M \cap H_i)$ ([[grp.cosets.dedekind-law]]), and $M \mapsto M \cap H_i$ is a bijection from them to the subgroups of $H_i$, with inverse $U \mapsto N_{i-1} U$. If $M$ is normal in $G$ then $M \cap H_i$ is normal in $G$, hence in $H_i$. If $U$ is normal in $H_i$ then $U$ is normal in $G$, because $H_i$ is a direct factor of $G$ ([[grp.products.direct-factor-quotient]], part 2), and so $N_{i-1} U$ is normal in $G$. Hence there is a normal subgroup of $G$ strictly between $N_{i-1}$ and $N_i$ if and only if $H_i$ has a normal subgroup other than $1$ and $H_i$, that is, if and only if $H_i$ is not simple.

So $r = n$ exactly when every $H_i$ is simple.

**Techniques.** [[tech.apply-dedekind-modular-law]]: the subgroups between $N_{i-1}$ and $N_{i-1} \times H_i$ are read off inside $H_i$.

**Where else.** [[grp.series.chief-series]]; [[grp.series.completely-reducible-groups]], the groups of part (b); [[grp.series.composition-factors-of-products]], where a series is built through the factors of a product in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $G \ne 1$ be a group that satisfies Max-n and Min-n, with a Remak decomposition $G = H_1 \times \cdots \times H_r$. Prove that the following are equivalent.

- (i) $G$ has no other Remak decomposition (as a set of subgroups).
- (ii) For all $i \ne j$, the only homomorphism from $H_i$ to $Z(H_j)$ is the trivial one.

Which of the two implications holds without the chain conditions?

<details>
<summary>Solution</summary>

Write $\pi_i$ for the projection onto $H_i$. The centre of $G$ is $Z(G) = Z(H_1) \times \cdots \times Z(H_r)$ ([[grp.products.centre-of-product]]); in particular $Z(H_j) \le Z(G)$, and $\pi_j$ maps $Z(G)$ into $Z(H_j)$.

**(ii) implies (i).** Let $K_1, \dots, K_s$ be a Remak decomposition. By [[grp.series.remak-decompositions-and-central-automorphisms]], $s = r$ and, after renumbering, there is a central automorphism $\theta$ with $\theta(H_i) = K_i$ for all $i$. Write $\theta = \mathrm{id} + z$ with $z : G \to Z(G)$ a homomorphism ([[grp.series.central-automorphism]], part 1). Fix $i$. For $j \ne i$ the map $h \mapsto \pi_j(z(h))$ is a homomorphism $H_i \to Z(H_j)$, so it is trivial by (ii). Hence for $h \in H_i$ the central element $z(h)$ has component $e$ in every $H_j$ with $j \ne i$, that is, $z(h) \in H_i$. So $\theta(h) = h\, z(h) \in H_i$, and $K_i = \theta(H_i) \le H_i$.

This holds for every $i$. Now let $h \in H_i$ and write $h = k_1 \cdots k_r$ with $k_l \in K_l \le H_l$. This is also the expression of $h$ by components in $H_1 \times \cdots \times H_r$, and those components are $e$ except in place $i$. So $h = k_i \in K_i$. Hence $K_i = H_i$ for all $i$.

**(i) implies (ii), by contraposition.** Let $w : H_i \to Z(H_j)$ be a non-trivial homomorphism with $i \ne j$, and put $z = w \circ \pi_i : G \to Z(H_j) \le Z(G)$. Let $\theta = \mathrm{id} + z$, a central endomorphism of $G$. Since $z(G) \le H_j \le \ker \pi_i$, we have $z \circ z$ trivial. Let $\theta'(x) = x\, z(x)^{-1}$; it is the central endomorphism $\mathrm{id} + z'$ with $z'(x) = z(x)^{-1}$, a homomorphism because $Z(G)$ is abelian. Then

$$\theta(\theta'(x)) = x\, z(x)^{-1}\; z\big(x\, z(x)^{-1}\big) = x\, z(x)^{-1}\, z(x)\, z(z(x))^{-1} = x ,$$

and in the same way $\theta'(\theta(x)) = x$. So $\theta$ is an automorphism. By part 2 of [[grp.series.remak-decompositions-and-central-automorphisms]], $\theta(H_1), \dots, \theta(H_r)$ is a Remak decomposition. For $l \ne i$, $z$ is trivial on $H_l$ and $\theta(H_l) = H_l$. But $\theta(H_i) \ne H_i$: choose $h \in H_i$ with $w(h) \ne e$; then $\theta(h) = h\, w(h)$, and if this were in $H_i$ then $w(h) \in H_i \cap H_j = 1$. And $\theta(H_i) \ne H_l = \theta(H_l)$ for $l \ne i$ because $\theta$ is injective. So $\theta(H_i)$ is a member of the new decomposition that is not a member of the old one, and the two decompositions are different sets.

**Without chain conditions.** The second implication used none: the automorphism $\theta$ was written down with its inverse. The first used the theorem that two decompositions differ by a central automorphism, which is proved under both chain conditions.

**Techniques.** [[tech.homomorphisms-to-the-centre]]: a central automorphism is studied through its homomorphism $z$, and a new one is built from a homomorphism of one factor into the centre of another. [[tech.project-onto-a-factor]]: $z$ is examined through its components $\pi_j \circ z$.

**Where else.** [[grp.products.central-automorphisms-of-product]] is the construction of the second half for two factors; [[grp.products.false-automorphisms-preserve-factors]]; Exercise 12 applies the criterion to abelian groups.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.12 form=explore marking=judged level=3 check=attacked -->
**Exercise 12.** This exercise is about finite abelian groups.

- (a) Count the Remak decompositions of $C_p \times C_p$ for $p = 2$, $3$ and $5$.
- (b) State a formula for every prime $p$ and prove it.
- (c) Which finite abelian groups have exactly one Remak decomposition? State a conjecture, test it on $C_{12}$, $C_2 \times C_4$ and $C_4 \times C_4$, and prove it.

<details>
<summary>Solution</summary>

**(a), (b).** The answer is $\binom{p+1}{2} = \tfrac{1}{2} p (p+1)$: that is $3$, $6$ and $15$ for $p = 2, 3, 5$.

$C_p \times C_p$ has the Remak decomposition into its two coordinate subgroups, so by [[grp.series.krull-remak-schmidt]] every Remak decomposition consists of two subgroups of order $p$. Every element other than $e$ has order $p$ and lies in exactly one subgroup of order $p$, which contains $p - 1$ such elements; so there are $(p^2 - 1)/(p - 1) = p + 1$ subgroups of order $p$. Two different ones meet only in $e$, so their product has $p^2$ elements and they form a decomposition. So the decompositions are the unordered pairs of different subgroups of order $p$, and there are $\binom{p+1}{2}$ of them.

**(c)** *Conjecture.* A finite abelian group $G \ne 1$ has exactly one Remak decomposition if and only if it is cyclic.

*Tests.* $C_{12}$ has one, with factors of orders $4$ and $3$ ([[grp.series.indecomposable-cyclic-groups]], part 2). $C_2 \times C_4$ has four (Exercise 1). $C_4 \times C_4 = \langle x \rangle \times \langle y \rangle$ has at least two, since it is also $\langle xy \rangle \times \langle y \rangle$. The script counts twelve.

*Proof.* If $G$ is cyclic it has exactly one Remak decomposition, by part 2 of [[grp.series.indecomposable-cyclic-groups]].

Let $G$ be finite abelian and not cyclic. By part 1 of [[grp.abelian.finite-structure]], $G$ is the internal direct product of cyclic subgroups of prime power orders greater than $1$; these are indecomposable ([[grp.series.indecomposable-cyclic-groups]], part 1), so this is a Remak decomposition. If the orders were powers of pairwise different primes, they would be pairwise coprime and $G$ would be cyclic ([[grp.products.crt]]). So two of the members, $\langle x \rangle$ and $\langle y \rangle$, have orders $p^c \ge p^d$ that are powers of the same prime. Let $R$ be the product of all members other than $\langle x \rangle$; it contains $y$, and $G = \langle x \rangle \times R$.

We claim that $G = \langle xy \rangle \times R$. First, $\langle xy \rangle R$ contains $xy \cdot y^{-1} = x$ and $R$, so it is $G$. Second, if $(xy)^k \in R$ then $x^k = (xy)^k y^{-k} \in R \cap \langle x \rangle = 1$, so $p^c$ divides $k$, so $p^d$ divides $k$ and $y^k = e$; hence $(xy)^k = e$. So $\langle xy \rangle \cap R = 1$. By Exercise 6, $\langle xy \rangle \cong \langle x \rangle$, which is indecomposable. So replacing $\langle x \rangle$ by $\langle xy \rangle$ gives a Remak decomposition.

It is a different one. $\langle xy \rangle \ne \langle x \rangle$, since otherwise $y = x^{-1} (xy) \in \langle x \rangle \cap R = 1$. And $\langle xy \rangle$ is not one of the other members, which lie in $R$, since $xy \notin R$ (otherwise $x \in R$). So $G$ has at least two Remak decompositions.

*What else one might find.* The criterion of Exercise 11 gives (c) at once: there is a non-trivial homomorphism $C_{p^c} \to C_{q^d}$ exactly when $p = q$. For an elementary abelian group $C_p^n$ the same orbit count as in the lesson's examples gives $|GL_n(\mathbb{F}_p)| / \big((p-1)^n\, n!\big)$ decompositions, which is $28$ for $C_2^3$; the script confirms that value.

**Techniques.** [[tech.tabulate-and-guess]] for the formula and the conjecture. [[tech.recognise-a-product-from-inside]]: the new decomposition $\langle xy \rangle \times R$ is verified by product and intersection.

**Where else.** [[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]]; [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]], where a complement is likewise far from unique; [[grp.products.aut-of-elementary-abelian]] for the count over $GL_n(\mathbb{F}_p)$.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.13 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 13.** The following argument claims to prove that the two members of a Remak decomposition of a finite group are unique as subgroups. Exactly one step is wrong. Which, and why?

*Claim.* Let $G$ be a finite group with Remak decompositions $G = H_1 \times H_2 = K_1 \times K_2$. Then $\lbrace H_1, H_2 \rbrace = \lbrace K_1, K_2 \rbrace$.

1. Let $\pi_i$ be the projection onto $H_i$ belonging to the first decomposition and $p_j$ the projection onto $K_j$ belonging to the second. Each is a normal idempotent endomorphism of $G$.
2. Since $\pi_i$ and $p_j$ are both normal endomorphisms, $\pi_i \circ p_j = p_j \circ \pi_i$.
3. Hence $\varepsilon = \pi_i \circ p_j$ is idempotent, because $\varepsilon \circ \varepsilon = \pi_i \circ \pi_i \circ p_j \circ p_j = \varepsilon$ by step 2; and it is normal, as a composite of normal endomorphisms.
4. The image of $\varepsilon$ is $H_i \cap K_j$: it lies in $\operatorname{im} \pi_i = H_i$ and, by step 2, in $\operatorname{im} p_j = K_j$; and $\varepsilon$ fixes every element of $H_i \cap K_j$.
5. By the theorem on normal idempotent endomorphisms, $G = \operatorname{im} \varepsilon \times \ker \varepsilon$. By Dedekind's law, $H_i = (H_i \cap K_j) \times (H_i \cap \ker \varepsilon)$ and $K_j = (H_i \cap K_j) \times (K_j \cap \ker \varepsilon)$. As $H_i$ and $K_j$ are indecomposable, either $H_i \cap K_j = 1$ or $H_i = H_i \cap K_j = K_j$.
6. If $H_1 \cap K_1 = 1$ and $H_1 \cap K_2 = 1$, then $\pi_1 \circ p_1$ and $\pi_1 \circ p_2$ are trivial by step 4, so $\pi_1(x) = \pi_1(p_1(x))\, \pi_1(p_2(x)) = e$ for all $x$, which is impossible as $H_1 \ne 1$. So $H_1$ is $K_1$ or $K_2$; likewise each $H_i$ is some $K_j$ and each $K_j$ is some $H_i$.

<details>
<summary>Solution</summary>

**Step 2 is wrong.** A normal endomorphism commutes with every *inner automorphism*; nothing makes two normal endomorphisms commute with each other. In $V_4 = \langle a \rangle \times \langle b \rangle = \langle a \rangle \times \langle ab \rangle$ let $\pi_1$ be the projection onto $\langle a \rangle$ along $\langle b \rangle$ and $p_1$ the projection onto $\langle a \rangle$ along $\langle ab \rangle$. Since $b = a \cdot ab$, we get $p_1(b) = a$ and $\pi_1(p_1(b)) = a$, while $\pi_1(b) = e$ and $p_1(\pi_1(b)) = e$.

Every other step is correct once step 2 is granted. Step 3: $\pi_i p_j \pi_i p_j = \pi_i \pi_i p_j p_j$ by commuting the middle two. Step 4: $\varepsilon(G) = \pi_i(p_j(G)) \subseteq H_i$ and $\varepsilon(G) = p_j(\pi_i(G)) \subseteq K_j$, and both projections fix an element of $H_i \cap K_j$. Step 5: [[grp.series.direct-factors-and-idempotents]], part 1, and [[grp.cosets.dedekind-law]] applied to $\operatorname{im} \varepsilon \le H_i \le G = (\operatorname{im} \varepsilon)(\ker \varepsilon)$; the two factors of $H_i$ are normal in $G$ and meet only in $e$. Step 6: $x = p_1(x) p_2(x)$.

The claim itself is false, with the same witness. What is true is that the projections of two decompositions commute when $Z(G) = 1$, because then the decompositions are equal. In general the composite $\pi_i \circ p_j$, restricted to $H_i$, is only a normal endomorphism of $H_i$, and the proof of the theorem has to work with that.

**Techniques.** [[tech.ask-what-the-proof-used]]: the argument never used a property that $V_4$ lacks, although the claim fails for $V_4$; the step that cannot be justified is the one that makes two projections commute.

**Where else.** [[grp.series.false-factors-are-unique-as-subgroups]]; [[grp.series.eg-exchange-in-c2-times-c4]], where $\pi \circ p_1$ is not idempotent on $\langle b \rangle$ but nilpotent; [[x.grp.series.fitting-lemma.07]], a flawed proof found in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find, or show that none exists:

- (a) a finite group with exactly two Remak decompositions (as sets of subgroups);
- (b) a finite group with two Remak decompositions that have no subgroup in common;
- (c) a finite non-abelian group that is decomposable, has non-trivial centre, and has exactly one Remak decomposition.

<details>
<summary>Solution</summary>

**(a)** $D_6$, which has exactly the two decompositions $\langle r^2, s \rangle \times \langle r^3 \rangle$ and $\langle r^2, sr \rangle \times \langle r^3 \rangle$ (Exercise 2).

**(b)** $C_2 \times C_4 = \langle a \rangle \times \langle b \rangle$ with $\lbrace \langle a \rangle, \langle b \rangle \rbrace$ and $\lbrace \langle ab^2 \rangle, \langle ab \rangle \rbrace$ (Exercise 1). Another: $C_3 \times C_3$ has four subgroups of order $3$ and so two disjoint pairs of them.

**(c)** $G = S_3 \times C_3$. It is not abelian, it is decomposable, and its centre is $1 \times C_3$. To see that it has only one Remak decomposition, use that the Remak decompositions form one orbit under the central automorphisms ([[grp.series.remak-decompositions-and-central-automorphisms]]). A homomorphism $z : G \to Z(G) \cong C_3$ is trivial on $S_3 \times 1$, because $S_3$ has no normal subgroup of index $3$; so it is $z(x, c) = (e, c^k)$ with $k \in \lbrace 0, 1, 2 \rbrace$. Then $\mathrm{id} + z$ fixes $S_3 \times 1$ elementwise and maps $1 \times C_3$ into itself. For $k = 2$ it is not injective; for $k = 0$ and $k = 1$ it is a central automorphism that maps each of the two coordinate subgroups onto itself. So the orbit of the decomposition $\lbrace S_3 \times 1, 1 \times C_3 \rbrace$ is a single point.

**Techniques.** [[tech.search-the-small-groups-first]]: the witnesses are the first groups in which the phenomena occur. [[tech.homomorphisms-to-the-centre]] in (c).

**Where else.** [[grp.series.eg-two-decompositions-of-d6]]; Exercise 11, whose criterion gives (c) from the fact that there is no non-trivial homomorphism $S_3 \to C_3$ and none $C_3 \to Z(S_3) = 1$; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.15 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 15.** Let $H \ne 1$ and $K$ be groups with $K$ indecomposable, and let $\alpha : H \to K$ and $\beta : K \to H$ be homomorphisms such that $\beta \circ \alpha$ is an automorphism of $H$ and $\alpha(H)$ is a normal subgroup of $K$. The lines below, put in the right order, prove that $\alpha$ and $\beta$ are isomorphisms. Two of the lines do not belong to the proof. Give the order of the other five.

- (A) Hence $k = \alpha(h) \cdot \alpha(h)^{-1} k$ lies in $\alpha(H) \ker \beta$; so $K = \alpha(H) \ker \beta$.
- (B) Since $\alpha$ is surjective, every $k \in K$ is $\alpha(h)$ for some $h \in H$.
- (C) Let $k \in K$ and put $h = (\beta \circ \alpha)^{-1}(\beta(k))$.
- (D) Because $\beta \circ \alpha$ is bijective, $\alpha$ is injective and $\beta$ is surjective; in particular $\alpha(H) \cong H \ne 1$. Since $K$ is indecomposable, the decomposition in (F) forces $\ker \beta = 1$ and $\alpha(H) = K$. So $\beta$ is also injective and $\alpha$ is also surjective.
- (E) Then $\beta(\alpha(h)) = \beta(k)$, so $\alpha(h)^{-1} k \in \ker \beta$.
- (F) If $\alpha(h) \in \ker \beta$ then $(\beta \circ \alpha)(h) = e$, so $h = e$; hence $\alpha(H) \cap \ker \beta = 1$, and as both subgroups are normal in $K$, the product in (A) is direct: $K = \alpha(H) \times \ker \beta$.
- (G) Since $\beta$ is injective, $\ker \beta = 1$.

<details>
<summary>Solution</summary>

**Order.** C, E, A, F, D. Lines B and G do not belong: each assumes a part of the conclusion, which is reached only in D.

The order is forced. E uses the element $h$ introduced in C, and A uses the membership found in E. F refers to the product found in A, and D to the decomposition found in F.

This is Steps 1 to 5 of the proof of part 1 (c) of [[grp.series.exchange-property]], with $\alpha$ the restriction of $p_j$ to $H$ and $\beta$ the restriction of $\pi$ to $K_j$. In general terms: if $\beta \circ \alpha$ is an automorphism, then $\alpha \circ (\beta\circ\alpha)^{-1} \circ \beta$ is an idempotent endomorphism of $K$ with image $\alpha(H)$ and kernel $\ker \beta$.

**Techniques.** [[tech.recognise-a-product-from-inside]]: $K$ is shown to be the direct product of $\alpha(H)$ and $\ker \beta$ by product, intersection and normality.

**Where else.** [[grp.series.direct-factors-and-idempotents]], part 2; [[grp.products.split-iff-section]], where a one-sided inverse of a homomorphism splits a group in the same way; [[grp.series.fitting-lemma.proof-stabilise-then-split]], whose splitting step has the same shape.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $G$ be a group whose centre is contained in its derived subgroup $G'$. No chain condition is assumed.

- (a) Prove that $\mathrm{id} + z$ is an automorphism of $G$ for every homomorphism $z : G \to Z(G)$.
- (b) Prove that $z \mapsto \mathrm{id} + z$ is an isomorphism from the group $\operatorname{Hom}(G, Z(G))$, with the product $(z w)(x) = z(x) w(x)$, onto $\operatorname{Aut}_c(G)$.
- (c) Deduce that $\operatorname{Aut}_c(D_4)$ and $\operatorname{Aut}_c(Q_8)$ are Klein four-groups.

<details>
<summary>Solution</summary>

Let $z : G \to Z(G)$ be a homomorphism. Its image is abelian, so $z$ sends every commutator to $e$ and $G' \le \ker z$ ([[grp.solvable.derived-subgroup]]). By hypothesis $Z(G) \le G'$. So $z$ is trivial on $Z(G)$; in particular $z(w(x)) = e$ for every homomorphism $w : G \to Z(G)$ and every $x$.

**(a), (b)** For homomorphisms $z, w : G \to Z(G)$ and $x \in G$,

$$(\mathrm{id} + z)\big((\mathrm{id} + w)(x)\big) = x\, w(x)\; z\big(x\, w(x)\big) = x\, w(x)\, z(x)\, z(w(x)) = x\, z(x)\, w(x) .$$

So $(\mathrm{id} + z) \circ (\mathrm{id} + w) = \mathrm{id} + zw$, where $zw$ is the pointwise product, a homomorphism $G \to Z(G)$ because $Z(G)$ is abelian. Taking $w(x) = z(x)^{-1}$, also a homomorphism into $Z(G)$, gives $(\mathrm{id} + z) \circ (\mathrm{id} + w) = \mathrm{id}$, and in the same way $(\mathrm{id} + w) \circ (\mathrm{id} + z) = \mathrm{id}$. So every $\mathrm{id} + z$ is bijective, which is (a).

The set $\operatorname{Hom}(G, Z(G))$ is an abelian group under the pointwise product, with the trivial homomorphism as identity. By the displayed formula $z \mapsto \mathrm{id} + z$ is a homomorphism into $\operatorname{Aut}(G)$. Its image is $\operatorname{Aut}_c(G)$ and it is injective, by part 1 of [[grp.series.central-automorphism]]: every central automorphism is $\mathrm{id} + z$ for exactly one $z$, and by (a) every $\mathrm{id} + z$ is a central automorphism.

**(c)** In $D_4$ the centre $\langle r^2 \rangle$ is the derived subgroup, and in $Q_8$ the centre $\lbrace \pm 1 \rbrace$ is the derived subgroup ([[grp.zoo.d4]], [[grp.zoo.q8]]). In both, $G/G'$ is a Klein four-group and $Z(G) \cong C_2$. A homomorphism $G \to Z(G)$ is the same as a homomorphism $G/G' \to C_2$, and $\operatorname{Hom}(V_4, C_2)$ has $4$ elements, each of which has square the trivial homomorphism. So $\operatorname{Aut}_c(G) \cong \operatorname{Hom}(G, Z(G))$ is a group of order $4$ in which every element has order at most $2$: a Klein four-group.

**Techniques.** [[tech.abelianise]]: a homomorphism into the centre is trivial on $G'$, and this is what makes it trivial on the centre here. [[tech.homomorphisms-to-the-centre]].

**Where else.** [[grp.series.false-every-central-endomorphism-is-an-automorphism]], where $z \circ z$ is not trivial; [[grp.pgroups.extraspecial-group]], a family of groups whose centre is the derived subgroup; [[x.grp.series.fitting-lemma.15]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.17 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 17.** Sort the four groups

$$C_4 \times C_6, \qquad C_2 \times C_{12}, \qquad C_{24}, \qquad C_2 \times C_2 \times C_6$$

into classes of isomorphic groups.

<details>
<summary>Solution</summary>

**Answer.** $C_4 \times C_6 \cong C_2 \times C_{12}$; the other two are isomorphic neither to these nor to each other.

Split each cyclic factor into cyclic groups of prime power order ([[grp.products.crt]]): $C_6 \cong C_2 \times C_3$, $C_{12} \cong C_4 \times C_3$, $C_{24} \cong C_8 \times C_3$. The four groups are then products of cyclic groups of orders

$$4, 2, 3; \qquad 2, 4, 3; \qquad 8, 3; \qquad 2, 2, 2, 3 .$$

By [[grp.series.krull-remak-schmidt-for-finite-abelian-groups]] two such products are isomorphic exactly when the lists agree after rearrangement. The first two lists agree; the three lists $\lbrace 4, 2, 3 \rbrace$, $\lbrace 8, 3 \rbrace$, $\lbrace 2, 2, 2, 3 \rbrace$ are different.

**Techniques.** [[tech.argue-one-prime-at-a-time]]: each cyclic factor is split into its parts of prime power order before the lists are compared.

**Where else.** [[grp.abelian.elementary-divisors]]; [[grp.abelian.isomorphism-criterion]]; [[grp.products.cyclic-coprime-splitting]].

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.18 form=prove marking=judged level=2 check=attacked -->
**Exercise 18.** Let $G \ne 1$ be a group that satisfies Max-n and Min-n, with a Remak decomposition $G = H_1 \times \cdots \times H_r$.

- (a) Prove that every direct factor $A$ of $G$ is isomorphic to the direct product of the $H_i$ with $i$ in some subset $I$ of $\lbrace 1, \dots, r \rbrace$. (For $I$ empty the product is the trivial group.)
- (b) Deduce that $G$ has at most $2^r$ direct factors up to isomorphism.
- (c) Show by an example that the bound in (b) is attained, and by another that it need not be.

<details>
<summary>Solution</summary>

**(a)** Let $G = A \times B$. If $A = 1$ take $I$ empty, and if $B = 1$ take $I = \lbrace 1, \dots, r \rbrace$. Otherwise $A$ and $B$ satisfy Max-n and Min-n, because their normal subgroups are normal in $G$ ([[grp.products.direct-factor-quotient]], part 2). So they have Remak decompositions $A = A_1 \times \cdots \times A_a$ and $B = B_1 \times \cdots \times B_b$ ([[grp.series.direct-decomposition-exists]]), and together these form a Remak decomposition of $G$ ([[grp.series.direct-factors-compose]], part 2). By [[grp.series.krull-remak-schmidt]], $a + b = r$ and there is a bijection from the list $A_1, \dots, A_a, B_1, \dots, B_b$ to the list $H_1, \dots, H_r$ under which corresponding groups are isomorphic. Let $I$ be the set of indices $i$ for which $H_i$ corresponds to one of the $A_k$. Then $A \cong A_1 \times \cdots \times A_a \cong \prod_{i \in I} H_i$.

**(b)** There are $2^r$ subsets $I$, and by (a) every direct factor is isomorphic to the product belonging to one of them.

**(c)** Attained: $G = C_2 \times C_3 \times C_5 \cong C_{30}$ has $r = 3$, and the products over the $8$ subsets have the $8$ different orders $1, 2, 3, 5, 6, 10, 15, 30$; each occurs as a direct factor of $G$, namely the subgroup of that order. Not attained: $V_4 = C_2 \times C_2$ has $r = 2$ and three direct factors up to isomorphism, $1$, $C_2$ and $V_4$, because the subsets $\lbrace 1 \rbrace$ and $\lbrace 2 \rbrace$ give isomorphic products.

**Techniques.** None from the registry. The solution applies the main theorem to a decomposition of $G$ assembled from decompositions of $A$ and of $B$.

**Where else.** [[grp.series.false-direct-factor-is-a-product-of-given-factors]], which shows that "isomorphic to" cannot be replaced by "equal to"; [[grp.series.eg-cancellation-identifies-a-complement]]; Proof A of [[grp.series.cancellation-and-roots]], which counts factors in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.series.krull-remak-schmidt.19 form=compute marking=rule level=4 check=attacked -->
**Exercise 19.** Let $a, b \ge 0$ with $a + b \ge 1$, and let $G = S_3^{\,a} \times C_2^{\,b}$ be the direct product of $a$ copies of $S_3$ and $b$ copies of $C_2$. Find the number of central automorphisms of $G$ and the number of Remak decompositions of $G$ (as sets of subgroups), as formulas in $a$ and $b$.

<details>
<summary>Solution</summary>

**Answer.** With $\gamma_b = |GL_b(\mathbb{F}_2)| = \prod_{i=0}^{b-1} (2^b - 2^i)$ (and $\gamma_0 = 1$),

$$|\operatorname{Aut}_c(G)| = 2^{ab}\, \gamma_b, \qquad |\mathcal{R}(G)| = \frac{2^{ab}\, \gamma_b}{b!} .$$

For $(a, b) = (1, 1)$ this is $2$, for $(1, 2)$ it is $4 \cdot 6 / 2 = 12$ (Exercise 2), for $(0, 2)$ it is $6/2 = 3$, for $(0, 3)$ it is $168/6 = 28$, and for $b = 0$ it is $1$.

*Notation.* Let $S_1, \dots, S_a$ be the coordinate subgroups isomorphic to $S_3$ and $T_1 = \langle t_1 \rangle, \dots, T_b = \langle t_b \rangle$ those of order $2$. They form a Remak decomposition $D_0$ of $G$. The centre is $Z = T_1 \times \cdots \times T_b$, since $Z(S_3) = 1$ ([[grp.products.centre-of-product]]); it is elementary abelian of order $2^b$, a vector space over $\mathbb{F}_2$ with basis $t_1, \dots, t_b$.

*Central automorphisms.* A homomorphism $z : G \to Z$ is determined by its restrictions to the $a + b$ coordinate subgroups, which can be chosen freely because $Z$ is abelian ([[grp.products.homs-out-of-product]]). On each $S_i$ it kills $A_3$ and is given by the image of a transposition, any element of $Z$: $2^b$ choices for each $i$, so $2^{ab}$ in all. On $Z$ it is a linear map $N : Z \to Z$. By part 4 of [[grp.series.central-automorphism]], $\mathrm{id} + z$ is an automorphism exactly when no $c \ne e$ in $Z$ has $z(c) = c^{-1} = c$, that is, when $N$ fixes no non-zero vector, that is, when $I + N$ is invertible (over $\mathbb{F}_2$, $N c = c$ means $(I + N) c = 0$). As $N \mapsto I + N$ is a bijection of the set of all linear maps, there are $\gamma_b$ such $N$. So $|\operatorname{Aut}_c(G)| = 2^{ab} \gamma_b$. Note that $I + N$ is the restriction of $\mathrm{id} + z$ to $Z$.

*The stabiliser of $D_0$.* Let $\theta = \mathrm{id} + z$ be a central automorphism that maps the set $D_0$ to itself. Then $\theta(S_i)$ is a member of $D_0$ isomorphic to $S_3$, so it is some $S_k$. Now $\theta$ fixes the elements of $A_3 \le S_i$, which are commutators and are killed by $z$; so $S_k \cap S_i \ne 1$ and $k = i$. And $\theta(S_i) = S_i$ means $x\, z(x) \in S_i$, that is, $z(x) \in S_i \cap Z = 1$, for all $x \in S_i$. So $z$ is trivial on every $S_i$. Further $\theta$ permutes $T_1, \dots, T_b$, which says that $I + N$ permutes the basis $t_1, \dots, t_b$. Conversely, if $z$ is trivial on every $S_i$ and $I + N$ is a permutation matrix, then $I + N$ is invertible, so $\theta$ is a central automorphism, and it maps $D_0$ to itself. There are $b!$ permutation matrices, so the stabiliser has order $b!$.

*The count.* $G$ is finite, so by part 3 of [[grp.series.remak-decompositions-and-central-automorphisms]], $|\mathcal{R}(G)| = 2^{ab} \gamma_b / b!$.

The script confirms both formulas for $(a, b) = (1, 0), (2, 0), (1, 1), (1, 2), (2, 1), (0, 2), (0, 3)$, by listing all decompositions and all central automorphisms.

**Techniques.** [[tech.compute-order-by-orbit-and-stabiliser]], read for an orbit: the decompositions are one orbit of $\operatorname{Aut}_c(G)$, counted as the order of the group over the order of a stabiliser. [[tech.do-linear-algebra-over-fp]]: the centre is a vector space over $\mathbb{F}_2$ and the condition for an automorphism is that a matrix is invertible. [[tech.homomorphisms-to-the-centre]].

**Where else.** [[grp.products.aut-of-elementary-abelian]]; [[grp.products.eg-aut-of-s3-times-c2]], the case $a = b = 1$; [[grp.series.eg-remak-decompositions-of-three-abelian-groups]], the same count for abelian groups.

</details>

## Techniques in this lesson

**[[tech.exchange-one-factor-at-a-time]] (proposed): to compare two decompositions, replace the members of one by members of the other, one at a time, keeping a decomposition at every step.** Part 2 of [[grp.series.exchange-property]] is this move, and the main theorem is read off at the end of it. The move needs a lemma that says a replacement is always possible; here that is part 1 of the same theorem. Where else: the proof that two bases of a vector space have the same number of elements replaces the vectors of one basis by vectors of the other in the same way; [[grp.series.jordan-holder]], whose proofs compare two composition series by changing one term at a time; [[grp.series.dimension-from-jordan-holder]].

**[[tech.sum-to-the-identity-forces-an-automorphism]] (proposed): when normal endomorphisms of an indecomposable group with both chain conditions add up to the identity, one of them is an automorphism.** Part 1 (b) of [[grp.series.exchange-property]], through [[grp.series.sum-of-several-normal-endomorphisms]]. The cue is a decomposition of the identity into pieces, such as the projections of a direct decomposition, restricted to something indecomposable. Where else: [[grp.series.sum-of-nilpotent-normal-endomorphisms]] is the theorem behind it; [[x.grp.series.fitting-lemma.13]] is the variant with one summand known to be an automorphism; [[grp.series.eg-exchange-in-c2-times-c4]] shows the move at work with one nilpotent and one bijective summand.

**[[tech.homomorphisms-to-the-centre]] (proposed): describe the automorphisms that move each element by a central element as $x \mapsto x\,z(x)$, and count or exclude them by counting the homomorphisms $z : G \to Z(G)$.** [[grp.series.central-automorphism]]; Proof A of [[grp.series.unique-decomposition-without-central-automorphisms]]; the examples on $D_6$ and on small groups; Exercises 2, 5, 11, 14, 16 and 19. Where else: [[grp.products.central-automorphisms-of-product]]; [[grp.series.eg-central-homomorphism-added-to-the-identity]]; [[grp.products.complements-and-crossed-homomorphisms]], where the complements of an abelian normal subgroup are described by maps into it in the same way.

**[[tech.project-onto-a-factor]]: study a subgroup or a map through its components in a direct decomposition.** The maps $f_j = \pi \circ p_j$ of the exchange theorem are components of components; Step 2 of Proof B of the uniqueness theorem shows that the components of an element of $K$ lie in $K$; Exercise 11 examines $z$ through $\pi_j \circ z$. Where else: [[grp.products.goursat]]; [[grp.series.false-normal-subgroup-of-a-product-is-a-product]].

**[[tech.recognise-a-product-from-inside]]: two normal subgroups with product the whole group and intersection $1$.** Steps 2 to 6 of the proof of part 1 (c) of the exchange property, Step 3 of Proof B of the uniqueness theorem, Exercises 12 and 15. Where else: [[grp.products.internal-direct-product]]; [[grp.series.fitting-lemma]].

**[[tech.apply-dedekind-modular-law]]: cut a factorisation $G = KM$ down to a subgroup containing $K$.** The last step of Proof B of the uniqueness theorem ($H_i = K(H_i \cap M)$); Exercises 10 and 13. Where else: [[grp.cosets.dedekind-law]]; [[grp.series.chain-conditions-closure]].

**[[tech.compute-order-by-orbit-and-stabiliser]]: count a set as one orbit.** Part 3 of [[grp.series.remak-decompositions-and-central-automorphisms]] counts the Remak decompositions as an orbit of $\operatorname{Aut}_c(G)$; the example on three abelian groups and Exercise 19 use it. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.products.aut-of-elementary-abelian]].

**[[tech.abelianise]] and [[tech.do-linear-algebra-over-fp]].** A homomorphism into the centre factors through the quotient by the derived subgroup (Exercises 2, 5, 16), and when that quotient and the centre are elementary abelian the homomorphisms are matrices (Exercise 19). Where else: [[grp.solvable.derived-subgroup]]; [[grp.products.endomorphisms-as-matrices]].

**[[tech.distinguish-by-an-invariant]] and [[tech.count-elements-by-order]].** Proof B of the theorem on products of cyclic groups counts the solutions of $x^{p^k} = e$; Exercises 7 and 8 count elements of order $2$ and homomorphisms from small groups. The cluster on products proposes a technique of its own for counting homomorphisms from test groups, used in [[grp.products.cancellation.proof-divide-the-hom-counts]]. Where else: [[grp.abelian.type-of-p-group-unique]]; [[grp.products.hom-counts-determine-group]].

**[[tech.strengthen-the-statement-to-induct]].** The statement $P(i)$ in part 2 of the exchange property carries the whole intermediate decomposition, and not only the isomorphisms $H_k \cong K_k$, because the next step needs a decomposition to project along. Where else: [[grp.series.schreier-refinement]]; [[grp.series.direct-decomposition-exists]].

**[[tech.ask-what-the-proof-used]], [[tech.drop-a-hypothesis]], [[tech.search-the-small-groups-first]] and [[tech.test-against-infinite-groups]].** The list of hypotheses under part 1 of the exchange property; Exercise 13; the false statements, with witnesses $V_4$, $C_2 \times C_4$, $C_2$, $D_4$ and, for the chain conditions, a direct sum of copies of $\mathbb{Z}$ and the infinite dihedral group. Where else: [[grp.zoo.counterexamples]]; [[grp.series.false-fitting-without-chain-conditions]].

**[[tech.tabulate-and-guess]]** (Exercise 12), **[[tech.identify-a-quotient-by-a-surjection]]** (Exercise 6), **[[tech.work-in-a-quotient]]** (Exercise 4), **[[tech.argue-one-prime-at-a-time]]** (Exercise 17) and **[[tech.transport-structure-along-an-isomorphism]]** (part 2 of the theorem on central automorphisms and decompositions; Exercise 9 (f)) are each used as named in the solutions. Where else: [[grp.abelian.primary-decomposition]]; [[grp.homs.first-isomorphism]]; [[grp.products.aut-of-power]].

Exercises 1, 3 and 18 use no registry technique.

## Connections

- **What the lesson uses.** Everything rests on the previous lesson. The exchange step restricts the projections of one decomposition to an indecomposable factor of the other and projects back; the resulting normal endomorphisms add up to the identity, and [[grp.series.sum-of-nilpotent-normal-endomorphisms]] with the dichotomy of [[grp.series.indecomposable-normal-endomorphisms]] makes one of them an automorphism. Those two theorems rest on Fitting's lemma ([[grp.series.fitting-lemma]]). The decompositions themselves come from [[grp.series.direct-decomposition-exists]], and projections are the normal idempotent endomorphisms of [[grp.series.direct-factors-and-idempotents]].
- **The same shape as Jordan–Hölder.** [[grp.series.jordan-holder]] says that the simple factors of a composition series are determined up to isomorphism and order; this lesson says the same for the indecomposable factors of a direct decomposition. Both are proved by changing one piece at a time. The two lists of pieces are different in general: $C_4$ has one indecomposable factor and two composition factors. They coincide exactly for direct products of simple groups ([[grp.series.completely-reducible-groups]]; Exercise 10).
- **Abelian groups.** For a finite abelian group the theorem is the uniqueness of the orders in a decomposition into cyclic groups of prime power order ([[grp.abelian.finite-structure]], part 2), which the cluster on abelian groups proves by counting ([[grp.abelian.type-of-p-group-unique]]). That a finite abelian group has many such decompositions as subgroups is [[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]]; Exercise 12 shows that only cyclic groups have one.
- **Cancellation.** [[grp.series.cancellation-and-roots]] extends [[grp.products.cancellation]] from finite groups to groups with both chain conditions. The cluster on products gives the proof by counting homomorphisms and quotes this lesson for its second proof; the witness for infinite groups is shared ([[grp.products.false-cancellation-for-infinite-groups]]).
- **Automorphisms.** The central automorphisms of [[grp.series.central-automorphism]] are the normal automorphisms of the previous lesson, and for a product they include the automorphisms of [[grp.products.central-automorphisms-of-product]]. The uniqueness of the factors as subgroups, when there is no central automorphism, is what [[grp.products.aut-of-power]] uses to find the automorphisms of a direct power of a centreless indecomposable group. That a complete normal subgroup is a direct factor with only one complement ([[grp.series.complete-normal-subgroup-is-a-direct-factor]]) is a relative of part 1 of the uniqueness theorem: both recover a factor as a centraliser.
- **Easily confused.** Unique up to isomorphism is not unique as subgroups. A factor isomorphic to $H$ is not always exchangeable for $H$. A central endomorphism is not always an automorphism, and $\operatorname{Aut}_c(G)$ is not $\operatorname{Hom}(G, Z(G))$ in general. The theorem is about direct decompositions; for semidirect decompositions it is false.
- **Looked for and not found.** A proof of the main theorem with a second idea, valid for all groups with both chain conditions. A witness in which exactly one chain condition fails and the conclusion of the main theorem fails. A use of the operator form: the theorem holds for groups with operators with the same proof, which gives for instance the uniqueness of the decomposition of a finite-dimensional space with a linear map into indecomposable invariant subspaces, but this lesson does not state or prove it.

## Check record

Written 9 December 2026. **Mathematics review, 10 December 2026.** Re-derived the exchange and uniqueness arguments. SageMath/GAP independently enumerates finite Remak decompositions and central automorphisms in `lessons/audit/cas/sage/krull_remak_schmidt.py`, including the decomposition of $A_5 \times A_5$. Corrected the dependence of projections on complements, the scope of the non-trivial-group statements, and two overstatements about uniqueness and non-cyclic factors.

**Script.** `checks/krull_remak_schmidt.py` is plain Python with its own permutation arithmetic. It finds all normal subgroups of a finite group as joins of normal closures of elements, all Remak decompositions by splitting recursively into complementary normal subgroups, and all homomorphisms by trying every assignment of images to a generating set. It asserts:

- for the pair: the three decompositions of $V_4$; the orders of the ten normal subgroups of $S_3 \times S_3$, that only one pair of them is complementary, and that the centre is trivial;
- for the examples with `check=script`: every element, component and map named in the exchange in $C_2 \times C_4$; the lists of decompositions of $V_4$, $C_2 \times C_4$, $C_6 \times C_2$ with the orders of the automorphism groups and stabilisers; the two decompositions of $D_6$, the automorphism $\theta$ and the count of homomorphisms to the centre; every row of the table of central automorphisms, and that in $D_4$ and $Q_8$ the central automorphisms are the inner ones; that $S_3 \times C_2 \cong D_6$ while $C_6 \times C_2 \not\cong D_6$; in $D_4 \times C_2$, the seven subgroups of index $2$, the two admissible central elements, the four subgroups $N$ and the eight decompositions, each with a factor isomorphic to $D_4$;
- for the false statements with `check=script`: the witnesses in $V_4$, $C_2 \times C_4$ and $D_4$, and that in the groups $C_2$, $C_3$, $C_4$, $V_4$, $C_5$, $C_6$, $S_3$, $C_7$ any two Remak decompositions share a subgroup;
- for Exercises 1, 2, 5, 7, 8, 13, 14 and 17: the answers and witnesses given.

**Tested on instances, and not marked `script`.** The script runs through $24$ finite groups of orders up to $72$ ($V_4$, $C_2 \times C_4$, $C_6 \times C_2$, $D_6$, $S_3 \times C_2$, $S_3 \times C_2 \times C_2$, $S_3 \times S_3$, $D_4$, $Q_8$, $D_4 \times C_2$, $Q_8 \times C_2$, $C_2^3$, $C_3 \times C_3$, $S_3 \times C_3$, $A_4 \times C_2$, $C_4 \times C_4$, $C_2 \times C_2 \times C_4$, $S_3$, $C_{12}$, $C_6$, $C_4$, $C_2$, $C_{30}$, $S_3 \times A_4$) and, for every ordered pair of Remak decompositions of each ($3594$ pairs in all), runs the exchange of the lesson and tests:

- part 1 (a) of [[grp.series.exchange-property]]: the maps $f_j$ are normal endomorphisms of $H$ whose product is the identity; part (b): at least one is bijective; part (c), for *every* $j$ with $f_j$ bijective: $p_j$ maps $H$ bijectively onto $K_j$, $\pi$ maps $K_j$ onto $H$, $G = K_j \times L$, and $K_j$ has not been used before; part 2: the numbering exists;
- [[grp.series.krull-remak-schmidt]]: equal numbers of factors, and equal orders and element-order statistics of paired factors;
- [[grp.series.remak-decompositions-and-central-automorphisms]]: $\theta$ is a bijective homomorphism, moves every element by a central element and carries $H_i$ to $K_i$; the central automorphisms act transitively on the decompositions; the orbit count of part 3;
- Exercise 11: the criterion, in each of the $24$ groups;
- [[grp.series.central-automorphism]], parts 1, 2 and 4, in twelve groups; Exercise 4 in six groups; Exercise 9 (d) in five; Exercise 12 (a) for $p = 2, 3, 5$ and the value $28$ for $C_2^3$; Exercise 16 for $D_4$ and $Q_8$; Exercise 19 for seven pairs $(a, b)$; the counting formula of Proof B for abelian groups on eight lists of orders, and the remark on $C_4 \times C_4$ and $C_2 \times Q_8$.

Nothing about an infinite group is tested: the examples on $D_\infty \times D_\infty$ and on the direct sum of copies of $\mathbb{Z}$, and the remark on $\mathbb{Z}$ under the theorem on central automorphisms, are argued in the text only. The original Python script does not test $A_5 \times A_5$; the SageMath script does.

**Departures from the plan.**

- The plan's exercise theme "two Remak decompositions always share a factor as a subgroup (false: $V_4$ with three)" has a wrong witness: any two of the three decompositions of $V_4$ share a subgroup. The statement is false, with witness $C_2 \times C_4$; it is the unit [[grp.series.false-two-decompositions-share-a-factor]] and Exercise 9 (b).
- The plan's gist of [[grp.series.central-automorphism]] can be read as a correspondence between central automorphisms and homomorphisms $G \to Z(G)$. The correspondence is with central *endomorphisms*; part 4 says which of them are automorphisms, and [[grp.series.false-every-central-endomorphism-is-an-automorphism]] is added.
- The plan's idea for the exchange property ends at the statement that $K_j$ meets $H_2 \times \cdots \times H_r$ only in the identity. That is half of what is needed; Step 6 of the proof also shows $G = K_j L$, from the surjectivity of $\pi$ on $K_j$.
- [[grp.series.exchange-property]] is stated in two parts: the exchange of one factor, with the hypotheses of each clause separated, and the plan's statement on the numbering. Its proof carries the plan's proof id. The proof of the main theorem, under the plan's id, is then a short deduction.
- The lemma [[grp.series.sum-of-several-normal-endomorphisms]] is added, because the previous lesson proves the theorem on sums for two summands only and the exchange needs $s$ of them.
- [[grp.series.unique-decomposition-without-central-automorphisms]] has a part 1 that the plan does not have: for a group with trivial centre no chain condition is needed. A second proof with its own idea (centralisers) is added, with the example $D_\infty \times D_\infty$.
- [[grp.series.remak-decompositions-and-central-automorphisms]] has two added parts: transitivity of the action and the orbit count for finite groups.
- [[grp.series.cancellation-and-roots]]: the plan's proof by counting homomorphisms is the proof given in the cluster on products for finite groups; it is cited and outlined, not written out again. Proof B of the theorem for finite abelian groups likewise quotes the formula of [[grp.abelian.size-of-killed-subgroup]].
- The plan's non-example "the direct sum of infinitely many copies of $\mathbb{Z}$" is not a unit of its own; it is the witness of [[grp.series.false-cancellation-in-all-groups]].
- Units added beyond those named: the examples on the exchange in $C_2 \times C_4$, on $D_4 \times C_2$ and on $D_\infty \times D_\infty$; the false statements [[grp.series.false-any-isomorphic-factor-can-be-exchanged]], [[grp.series.false-two-decompositions-share-a-factor]] and [[grp.series.false-every-central-endomorphism-is-an-automorphism]].
- Exercise themes of the plan that are theorems or proofs of the lesson are not set again: "an automorphism is central iff it commutes with every inner automorphism" (part 2 of the theorem on central automorphisms; Exercise 4 asks which inner automorphisms are central), "prove the theorem for two factors in full" (the proof; Exercises 3, 13 and 15 work on its steps), "uniqueness as subgroups for trivial centre" (Proof B; Exercise 9 (f) and Exercise 11 extend it), "$G \times G \cong H \times H$ in two ways" (the two proofs of cancellation; Exercise 9 (c)), "deduce the uniqueness part of the classification of finite abelian groups" (the last theorem; Exercise 17 applies it). Exercises 11, 16, 18 and 19 are not in the plan.
- Of the plan's six technique ids none is in the registry. Three are proposed in `proposals.yaml` (`tech.exchange-one-factor-at-a-time`, `tech.sum-to-the-identity-forces-an-automorphism`, `tech.homomorphisms-to-the-centre`). For "count homomorphisms" and "count solutions of a power equation" registry techniques are used, and the technique that the cluster on products proposes for counting homomorphisms is mentioned in words.
