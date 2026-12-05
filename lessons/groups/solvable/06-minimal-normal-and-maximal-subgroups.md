---
id: lesson.grp.solvable.minimal-normal-and-maximal-subgroups
title: Minimal normal subgroups and maximal subgroups of solvable groups
cluster: grp.solvable
state: draft
assumes:
  - id: grp.solvable.solvable-group
    reason: Every main statement is about solvable groups; the proofs use the definition through an abelian series (the chief factor theorem) and through the derived series (a non-trivial solvable group N has N' strictly smaller than N).
  - id: grp.solvable.closure-properties
    reason: Proof A of the anchor uses that a minimal normal subgroup of a solvable group is solvable, as a subgroup; the theorems on maximal normal subgroups, chief factors and the index of maximal subgroups use that quotients of solvable groups are solvable.
  - id: grp.solvable.solvable-simple-is-prime-order
    reason: The theorem on maximal normal subgroups and Proof B of the anchor use that a simple solvable group is cyclic of prime order.
  - id: grp.solvable.derived-series-functorial
    reason: Proof A of the anchor and the theorem on normal p-subgroups use that each term of the derived series is a characteristic subgroup.
  - id: grp.homs.characteristic-subgroup
    reason: Proof A of the theorem on abelian minimal normal subgroups, Proof A of the anchor and the theorem on normal p-subgroups use that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.homs.correspondence
    reason: The theorems on maximal normal subgroups and on the index of maximal subgroups pass between subgroups of G/N and subgroups of G containing N, with maximality and normality preserved.
  - id: grp.homs.n-over-c
    reason: The theorem on the action on a minimal normal subgroup and Exercise 5 use that conjugation gives a homomorphism into Aut(N) with kernel the centraliser.
  - id: grp.homs.simple-group
    reason: The theorem on maximal normal subgroups identifies a maximal normal subgroup M by the simplicity of G/M.
  - id: grp.cosets.product-formula
    reason: The complement theorem computes [G:M] = |N| from |MN| = |M||N|/|M cap N|.
  - id: grp.cosets.product-is-subgroup
    reason: The complement theorem uses that MN is a subgroup because N is normal.
  - id: grp.cosets.core
    reason: Proof B of the index theorem passes to the quotient by the core of a maximal subgroup, the largest normal subgroup inside it; Exercise 9 assumes a core-free maximal subgroup, and Exercise 15 shows that the stabiliser of a point of a faithful action is core-free.
  - id: grp.actions.cauchy
    reason: Exercise 16 uses an element of order 2 in a subgroup of even order.
  - id: grp.pgroups.elementary-abelian
    reason: The theorem on the action on a minimal normal subgroup regards an elementary abelian p-group as a vector space over F_p, with subgroups as subspaces and automorphisms as invertible linear maps.
  - id: grp.products.complement
    reason: The complement theorem says that a maximal subgroup not containing an abelian minimal normal subgroup is a complement of it.
  - id: grp.series.minimal-normal-subgroup
    reason: Proof B of the anchor starts from the structure of minimal normal subgroups as direct products of isomorphic simple groups.
  - id: grp.series.chief-series
    reason: The chief factor theorem is about chief series; Proof B of the index theorem identifies the index with the order of a chief factor.
techniques: [tech.take-a-minimal-normal-subgroup, tech.pass-through-a-characteristic-subgroup, tech.do-linear-algebra-over-fp, tech.supplement-a-maximal-subgroup, tech.multiply-by-a-normal-subgroup, tech.act-on-normal-subgroup-by-automorphisms, tech.work-in-a-quotient, tech.induct-on-the-order, tech.lift-from-a-quotient, tech.take-a-maximal-normal-subgroup, tech.choose-an-extremal-object, tech.apply-dedekind-modular-law, tech.trap-a-commutator-in-two-normal-subgroups, tech.count-fixed-points-mod-p, tech.use-the-smallest-prime-divisor, tech.count-elements-by-order, tech.realise-inside-a-concrete-group, tech.build-a-semidirect-product, tech.tabulate-and-guess, tech.drop-a-hypothesis, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.bound-the-index-of-an-intersection]
connections:
  - from: grp.solvable.minimal-normal-elementary-abelian
    rel: specialises
    to: grp.series.abelian-or-centreless-minimal-normal
    reason: A minimal normal subgroup of a finite group is elementary abelian or a product of non-abelian simple groups; in a solvable group the second alternative is excluded because a subgroup of a solvable group is solvable.
  - from: grp.solvable.minimal-normal-elementary-abelian
    rel: uses
    to: grp.solvable.abelian-minimal-normal-prime-exponent
    reason: Proof A shows that N' is trivial and then applies the theorem on abelian minimal normal subgroups to N.
  - from: grp.solvable.maximal-subgroup-prime-power-index
    rel: uses
    to: grp.solvable.maximal-subgroup-complements-minimal-normal
    reason: Both proofs of the index theorem reach a minimal normal subgroup N not inside M and read off [G:M] = |N| from the complement theorem.
  - from: grp.solvable.maximal-normal-prime-index
    rel: same-idea-as
    to: grp.solvable.minimal-normal-elementary-abelian
    reason: Both take an extremal normal subgroup (largest proper, or smallest non-trivial), observe that solvability forces the relevant factor to be abelian, and read off a prime; the first is the top of a chief series and the second the bottom.
  - from: grp.solvable.maximal-subgroup-prime-power-index
    rel: contrasts-with
    to: grp.solvable.supersolvable-maximal-subgroups-prime-index
    reason: Solvable gives prime power index and supersolvable gives prime index; S_4, with maximal subgroups of index 4, is solvable and not supersolvable.
  - from: grp.solvable.chief-factors-elementary-abelian
    rel: generalises
    to: grp.solvable.supersolvable-chief-factors
    reason: Solvable means every chief factor is elementary abelian; supersolvable means every chief factor has prime order, the case of dimension one.
  - from: grp.solvable.minimal-normal-irreducible-action
    rel: uses
    to: grp.homs.n-over-c
    reason: The conjugation action of G on N has kernel C_G(N), so G/C_G(N) is a group of invertible linear maps of N.
checks:
  scripts: [checks/minimal_normal_and_maximal_subgroups.py]
  attack: {date: 2026-12-05, objections: 8, open: 0, note: "two rounds, both on 5 December by fresh attackers given only this file. Round 1 read the whole lesson, every unit, and recomputed its concrete claims by brute force; it raised 7 objections (2 errors, 0 gaps, 1 unclear, 4 nits), all accepted and fixed. Neither error was in a theorem, proof or solution: one was a wrong cross-reference in a false statement, the other a false remark (D_4) in the Connections section. Round 2 examined the 3 units whose text changed in round 1 (including the unit of the first error), the changed passages outside units, and recomputed every permutation product the lesson relies on under the stated convention; it raised 1 objection (0 errors, 0 gaps, 0 unclear, 1 nit), accepted and fixed. Over both rounds: 8 objections, all accepted, none rejected or disputed, none open. The round-2 fix changed one sentence of the Techniques section and no unit; it has not been re-examined"}
---

# Minimal normal subgroups and maximal subgroups of solvable groups

Throughout, $G$ is a group with identity $e$, the trivial subgroup is written $1$, the commutator of $x, y \in G$ is $[x,y] = xyx^{-1}y^{-1}$ ([[grp.solvable.commutator]]), $G' = [G,G]$, and $G^{(i)}$ is the $i$-th term of the derived series ([[grp.solvable.derived-series]]). Conjugation is written out as $gxg^{-1}$ and $gHg^{-1}$. Permutations are composed as functions, right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. So for permutations $g$ and $x$, $gxg^{-1}$ is $x$ with every point $i$ relabelled $g(i)$: if $x$ sends $i$ to $j$, then $gxg^{-1}$ sends $g(i)$ to $g(j)$.

The words this lesson is about:

- A **minimal normal subgroup** of $G$ is a normal subgroup $N \ne 1$ such that the only normal subgroups of $G$ contained in $N$ are $1$ and $N$ ([[grp.series.minimal-normal-subgroup]]). It is minimal among the non-trivial *normal* subgroups of $G$; it may well have smaller subgroups that are not normal in $G$. A non-trivial finite group has one: among its non-trivial normal subgroups (there is at least $G$) take one of least order.
- A **maximal subgroup** of $G$ is a subgroup $M \ne G$ such that no subgroup lies strictly between $M$ and $G$. In a finite group every proper subgroup lies in one: among the proper subgroups containing it take one of largest order.
- A **maximal normal subgroup** is a normal subgroup $M \ne G$ such that no normal subgroup lies strictly between $M$ and $G$. By the correspondence theorem ([[grp.homs.correspondence]]) this says exactly that $G/M$ is simple ([[grp.homs.simple-group]]). A maximal normal subgroup need not be a maximal subgroup ([[grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup]]).
- An **elementary abelian $p$-group**, for a prime $p$, is an abelian group in which $x^p = e$ for every $x$. A finite one is a vector space over the field $\mathbb{F}_p$ of $p$ elements ([[grp.pgroups.elementary-abelian]]): the sum of two vectors $x, y$ is the product $xy$, and the multiple $k \cdot x$ for $k \in \mathbb{F}_p$ is the power $x^k$, which depends only on $k$ modulo $p$. Its subgroups are exactly its subspaces (a subgroup is closed under products and powers), its group automorphisms are exactly the invertible linear maps, and its order is $p^d$ where $d$ is its dimension.
- A subgroup $C$ of a group $N$ is **characteristic** if $\alpha(C) = C$ for every automorphism $\alpha$ of $N$. If $N \trianglelefteq G$ and $C$ is characteristic in $N$, then $C \trianglelefteq G$, because conjugation by $g \in G$ restricts to an automorphism of $N$ ([[grp.homs.characteristic-subgroup]]).
- The **core** of a subgroup $M$ is $\bigcap_{g \in G} gMg^{-1}$, the largest normal subgroup of $G$ contained in $M$ ([[grp.cosets.core]]). $M$ is *core-free* if its core is $1$.
- A **complement** of a normal subgroup $N$ is a subgroup $H$ with $NH = G$ and $N \cap H = 1$ ([[grp.products.complement]]).

Three facts from the earlier lessons of the cluster are used throughout. Subgroups and quotients of solvable groups are solvable ([[grp.solvable.closure-properties]]). A simple solvable group is cyclic of prime order ([[grp.solvable.solvable-simple-is-prime-order]]). A non-trivial solvable group $N$ has $N' \ne N$: if $N' = N$ then every term of the derived series is $N$, and none is trivial.

## Two cases first

<!-- unit: kind=pair id=grp.solvable.pair-v4-in-s4-and-c7-in-affine-group check=attacked,script -->
**A minimal normal subgroup and a maximal subgroup that misses it, twice.**

*Case 1: $V_4$ in $S_4$.* Let

$$V_4 = \lbrace e,\ u,\ v,\ w \rbrace, \qquad u = (1\,2)(3\,4),\quad v = (1\,3)(2\,4),\quad w = (1\,4)(2\,3).$$

It is a normal subgroup of $S_4$: conjugating a product of two disjoint transpositions relabels its points and gives another product of two disjoint transpositions, and these three are all there are. It is a *minimal* normal subgroup. Its subgroups of order $2$ are $\lbrace e, u \rbrace$, $\lbrace e, v \rbrace$ and $\lbrace e, w \rbrace$, and none is normal: $(1\,3)\,u\,(1\,3)^{-1}$ is $u$ with the labels $1$ and $3$ exchanged, which is $(3\,2)(1\,4) = w$. In the same way every one of $u, v, w$ is conjugate to every other: conjugation by $(1\,3)$ swaps $u$ and $w$, and conjugation by $(1\,2)$ swaps $v$ and $w$.

Every element of $V_4$ squares to $e$, and $V_4$ is abelian: $uv = w = vu$, $vw = u = wv$, $uw = v = wu$. So $V_4$ is a vector space of dimension $2$ over $\mathbb{F}_2$, with $u + v = w$. Its three lines (subspaces of dimension $1$) are the three subgroups of order $2$. Conjugation by any $g \in S_4$ is an automorphism of $V_4$, so a linear map of this plane, and the computation above says that no line is carried into itself by all of these maps.

Now take the maximal subgroup $S_3 = \lbrace g \in S_4 : g(4) = 4 \rbrace$, of order $6$. It is maximal: a subgroup strictly containing it has order $12$ or $24$; the only subgroup of order $12$ is $A_4$ ([[grp.solvable.eg-maximal-subgroups-of-s4]]), which does not contain the transposition $(1\,2)$. It does not contain $V_4$, and it meets $V_4$ only in $e$, because each of $u, v, w$ moves every point, in particular $4$. So $|S_3 V_4| = 6 \cdot 4 / 1 = 24$ by the product formula ([[grp.cosets.product-formula]]): $S_3 V_4 = S_4$, and $S_3$ is a complement of $V_4$. Its index is $[S_4 : S_3] = 4 = |V_4| = 2^2$, which is not a prime.

*Case 2: the translations in the affine group of $\mathbb{F}_7$.* Let $\mathbb{F}_7$ be the integers modulo $7$, and let $G$ be the group of maps $x \mapsto ax + b$ of $\mathbb{F}_7$ with $a \ne 0$, under composition; it has $6 \cdot 7 = 42$ elements. Write $t_b$ for the translation $x \mapsto x + b$ and $m_a$ for $x \mapsto ax$. The map $G \to \mathbb{F}_7^\times$ sending $x \mapsto ax + b$ to $a$ is a homomorphism (the composite of $x \mapsto cx + d$ and then $x \mapsto ax + b$ is $x \mapsto acx + (ad + b)$), and its kernel is the group $T = \lbrace t_b \rbrace$ of the seven translations, cyclic of order $7$. So $T \trianglelefteq G$, and $T$ is a minimal normal subgroup because a group of prime order has no subgroups other than $1$ and itself. It is a vector space of dimension $1$ over $\mathbb{F}_7$, and conjugation acts on it by multiplication:

$$(x \mapsto ax + b) \circ t_c \circ (x \mapsto ax + b)^{-1} \;=\; t_{ac},$$

since the left side sends $x$ to $a\big(a^{-1}(x - b) + c\big) + b = x + ac$.

Take the stabiliser of the point $0$, $G_0 = \lbrace m_a : a \in \mathbb{F}_7^\times \rbrace$, of order $6$. It is cyclic, generated by $m_3$, because $3$ has order $6$ modulo $7$ (its powers are $3, 2, 6, 4, 5, 1$). It is maximal because its index $7$ is prime ([[grp.cosets.prime-index-maximal]]). It meets $T$ only in the identity, since $t_b(0) = b$, so $|G_0 T| = 6 \cdot 7 = 42$ and $G_0$ is a complement of $T$. Its index is $[G : G_0] = 7 = |T|$. The same holds for each of the seven point stabilisers $G_c$, $c \in \mathbb{F}_7$; they are distinct, because a map $x \mapsto ax + b$ that fixes two points $c \ne d$ has $a(c - d) = c - d$, so $a = 1$ and then $b = 0$; so $G_c \cap G_d = 1$, while $|G_c| = 6$.

**Prompt.** In each case, what kind of group is the minimal normal subgroup, how does the whole group act on it by conjugation, and how is the index of the maximal subgroup related to the minimal normal subgroup? Would you expect the index of a maximal subgroup to be a prime in general?

<details>
<summary>What the two cases share</summary>

In both cases the minimal normal subgroup $N$ is abelian and all its non-identity elements have the same prime order: $2$ for $V_4$, $7$ for $T$. So $N$ is a vector space over $\mathbb{F}_p$, of dimension $2$ and of dimension $1$. The whole group acts on $N$ by conjugation through linear maps, and no subspace other than $0$ and $N$ is carried into itself: in Case 1 because the three lines are permuted transitively, in Case 2 because a line has no subspaces other than $0$ and itself. The invariant subspaces are exactly the subgroups of $N$ that are normal in the whole group, so this is minimality in the language of linear algebra.

In both cases a maximal subgroup $M$ that does not contain $N$ meets it only in the identity and fills out the group with it: $MN = G$ and $M \cap N = 1$. So $[G:M] = |N|$, a power of a prime. In Case 1 that power is $4$, not a prime: so a maximal subgroup of a solvable group need not have prime index, but, as this lesson proves, it always has prime power index. The three theorems are [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.minimal-normal-irreducible-action]] and [[grp.solvable.maximal-subgroup-prime-power-index]], and the step $M \cap N = 1$ is [[grp.solvable.maximal-subgroup-complements-minimal-normal]].

</details>

## Statements

<!-- unit: kind=theorem id=grp.solvable.abelian-minimal-normal-prime-exponent check=attacked -->
**Theorem (abelian minimal normal subgroups).** Let $G$ be a group and let $A$ be a minimal normal subgroup of $G$ that is abelian and finite; for instance, $G$ finite and $A$ abelian. Then there is a prime $p$ with $a^p = e$ for every $a \in A$. So every non-identity element of $A$ has order $p$, $A$ is an elementary abelian $p$-group, and $|A| = p^d$ for some $d \ge 1$.

No solvability is assumed: $G$ is arbitrary, and only $A$ is required to be abelian. Finiteness of $A$ is used, to find an element of prime order; without it the statement is false ([[grp.solvable.false-infinite-abelian-minimal-normal-is-elementary]]).

<!-- unit: kind=theorem id=grp.solvable.minimal-normal-elementary-abelian check=attacked -->
**Theorem (minimal normal subgroups of solvable groups).** Let $G$ be a finite solvable group and $N$ a minimal normal subgroup of $G$. Then $N$ is an elementary abelian $p$-group for some prime $p$: $N$ is abelian, every non-identity element of $N$ has order $p$, and $|N| = p^d$ with $d \ge 1$.

Solvability is used only to know that $N$ is solvable; Proof A below shows that the conclusion holds for any minimal normal subgroup that is finite and solvable, in any group.

<!-- unit: kind=theorem id=grp.solvable.nontrivial-normal-p-subgroup check=attacked -->
**Theorem (normal $p$-subgroups and abelian characteristic subgroups).** Let $G$ be a non-trivial finite solvable group.

1. For some prime $p$, $G$ has a non-trivial normal $p$-subgroup; indeed every minimal normal subgroup of $G$ is one, and is elementary abelian.
2. If $n$ is the derived length of $G$, then $G^{(n-1)}$ is a non-trivial abelian characteristic subgroup of $G$.
3. $G$ has a non-trivial characteristic subgroup that is an elementary abelian $p$-group for some prime $p$.

A normal Sylow subgroup need not exist ([[grp.solvable.false-solvable-has-normal-sylow-subgroup]]).

<!-- unit: kind=theorem id=grp.solvable.minimal-normal-irreducible-action check=attacked -->
**Theorem (the action on a minimal normal subgroup).** Let $G$ be a group and $N \trianglelefteq G$ a finite elementary abelian $p$-group, regarded as a vector space over $\mathbb{F}_p$. For $g \in G$ let $c_g : N \to N$ be $x \mapsto gxg^{-1}$.

1. Each $c_g$ is an invertible $\mathbb{F}_p$-linear map of $N$, and $g \mapsto c_g$ is a homomorphism $G \to GL(N)$ with kernel the centraliser $C_G(N)$. Since $N$ is abelian, $N \le C_G(N)$; so $G/N$ acts on $N$, and $G/C_G(N)$ is isomorphic to a subgroup of $GL(N) \cong GL_d(\mathbb{F}_p)$, where $p^d = |N|$.
2. A subgroup of $N$ is normal in $G$ if and only if it is a subspace carried into itself by every $c_g$ (a $G$-invariant subspace).
3. Hence $N$ is a minimal normal subgroup of $G$ if and only if $N \ne 1$ and the only $G$-invariant subspaces of $N$ are $0$ and $N$; that is, $G$ acts *irreducibly* on $N$.

By [[grp.solvable.minimal-normal-elementary-abelian]], this applies to every minimal normal subgroup of a finite solvable group.

<!-- unit: kind=theorem id=grp.solvable.chief-factors-elementary-abelian check=attacked -->
**Theorem (chief factors).** For a finite group $G$ the following are equivalent.

1. $G$ is solvable.
2. Every chief factor of every chief series of $G$ is an elementary abelian $p$-group, for a prime $p$ that may depend on the factor.
3. Some chief series of $G$ has all its factors abelian.

Here a chief series is a series $G = G_0 > G_1 > \dots > G_n = 1$ of normal subgroups of $G$ that cannot be refined by inserting further normal subgroups of $G$, and its chief factors are the groups $G_i/G_{i+1}$ ([[grp.series.chief-series]]). By the previous theorem applied to $G/G_{i+1}$, $G$ acts irreducibly by conjugation on each chief factor of a solvable group.

<!-- unit: kind=theorem id=grp.solvable.maximal-normal-prime-index check=attacked -->
**Theorem (maximal normal subgroups).**

1. Let $G$ be a solvable group, not necessarily finite. Every maximal normal subgroup of $G$ has prime index.
2. A non-trivial finite solvable group has a normal subgroup of prime index.

Part 2 needs finiteness: the additive group $\mathbb{Q}$ is abelian and has no subgroup of prime index ([[grp.solvable.false-solvable-group-has-normal-subgroup-of-prime-index]]).

<!-- unit: kind=theorem id=grp.solvable.maximal-subgroup-complements-minimal-normal check=attacked -->
**Theorem (a maximal subgroup that misses an abelian minimal normal subgroup).** Let $G$ be a group, $N$ a minimal normal subgroup of $G$ that is abelian, and $M$ a maximal subgroup of $G$ that does not contain $N$. Then $G = MN$ and $M \cap N = 1$: $M$ is a complement of $N$. If $G$ is finite, $[G:M] = |N|$.

No finiteness and no solvability are assumed. "Abelian" cannot be dropped ([[grp.solvable.false-complement-theorem-without-abelian]]).

<!-- unit: kind=theorem id=grp.solvable.maximal-subgroup-prime-power-index check=attacked -->
**Theorem (maximal subgroups of solvable groups).** Let $G$ be a finite solvable group and $M$ a maximal subgroup of $G$. Then $[G:M] = p^k$ for some prime $p$ and some $k \ge 1$. More precisely, $[G:M]$ is the order of a chief factor of $G$: if $K$ is the core of $M$, then every minimal normal subgroup of $G/K$ has order $[G:M]$.

The index need not be prime ([[grp.solvable.false-maximal-subgroup-has-prime-index]]), and the converse fails: a finite group all of whose maximal subgroups have prime power index need not be solvable ([[grp.solvable.false-prime-power-indices-imply-solvable]]).

## Proofs

<!-- unit: kind=proof id=grp.solvable.abelian-minimal-normal-prime-exponent.proof-elements-of-order-dividing-p of=grp.solvable.abelian-minimal-normal-prime-exponent check=attacked -->
**Proof A of the theorem on abelian minimal normal subgroups: the elements of order dividing $p$.**

*Idea.* In an abelian group the elements with $x^p = e$ form a subgroup, and every automorphism keeps it. Inside a minimal normal subgroup such a subgroup, once it is not trivial, must be everything.

*Proof.* $A \ne 1$ because a minimal normal subgroup is non-trivial by definition. Choose $a \in A$ with $a \ne e$; its order $m$ is finite because $A$ is finite, and $m > 1$. Choose a prime $p$ dividing $m$. Then $b = a^{m/p}$ has order exactly $p$: $b^p = a^m = e$, and $b \ne e$ because $m/p < m$.

Let $\Omega = \lbrace x \in A : x^p = e \rbrace$. It is a subgroup of $A$: $e^p = e$; if $x^p = y^p = e$ then $(xy)^p = x^p y^p = e$, where rearranging the product $xyxy\cdots xy$ into $x^p y^p$ is allowed because $A$ is abelian; and $(x^{-1})^p = (x^p)^{-1} = e$. It is not trivial, since $b \in \Omega$.

$\Omega$ is characteristic in $A$: if $\alpha$ is an automorphism of $A$ and $x \in \Omega$, then $\alpha(x)^p = \alpha(x^p) = \alpha(e) = e$, so $\alpha(\Omega) \subseteq \Omega$; applying this to $\alpha^{-1}$ as well gives $\alpha(\Omega) = \Omega$. Since $A \trianglelefteq G$, a characteristic subgroup of $A$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]): conjugation by $g \in G$ restricts to an automorphism of $A$. So $\Omega$ is a normal subgroup of $G$ with $1 \ne \Omega \le A$. By the minimality of $A$, $\Omega = A$. That is, $x^p = e$ for every $x \in A$.

Then every non-identity element of $A$ has order dividing $p$ and not $1$, so order $p$. An abelian group in which every element satisfies $x^p = e$ is elementary abelian, and a finite one is a vector space over $\mathbb{F}_p$ of some dimension $d$, of order $p^d$ ([[grp.pgroups.elementary-abelian]]); $d \ge 1$ because $A \ne 1$. $\blacksquare$

*Uses.* [[grp.homs.characteristic-subgroup]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.solvable.abelian-minimal-normal-prime-exponent.proof-pth-powers-form-a-proper-subgroup of=grp.solvable.abelian-minimal-normal-prime-exponent check=attacked -->
**Proof B of the theorem on abelian minimal normal subgroups: the $p$-th powers.**

*Idea.* Raising to the $p$-th power is a homomorphism of the abelian group $A$ with a non-trivial kernel, so its image is a proper subgroup. The image is normal in $G$, so it is trivial.

*Proof.* As in Proof A, $A \ne 1$ and there is a prime $p$ and an element $b \in A$ of order $p$. The map $\pi : A \to A$, $x \mapsto x^p$, is a homomorphism because $A$ is abelian: $(xy)^p = x^p y^p$. Its kernel contains $b \ne e$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), its image $A^p = \lbrace x^p : x \in A \rbrace$ is a subgroup of order $|A| / |\ker \pi| < |A|$, so $A^p \ne A$.

$A^p$ is normal in $G$: for $g \in G$ and $x \in A$, $g x^p g^{-1} = (gxg^{-1})^p$, and $gxg^{-1} \in A$ because $A \trianglelefteq G$. So $A^p$ is a normal subgroup of $G$ contained in $A$ and different from $A$. By the minimality of $A$, $A^p = 1$: $x^p = e$ for every $x \in A$. The rest is as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct.

*Comparing the two proofs.* Both look at the same map, $x \mapsto x^p$, which is an endomorphism of $A$ that commutes with conjugation by every $g \in G$; for such a map both the kernel and the image are normal in $G$. Proof A uses the kernel and Proof B the image, so they are one idea in two packagings. They use finiteness differently. Proof A needs only one element of prime order in $A$: it shows that an abelian minimal normal subgroup containing an element of prime order $p$ has exponent $p$, finite or not. Proof B needs, in addition, that a homomorphism of $A$ with non-trivial kernel is not onto, which is a counting argument and fails for infinite groups: on $\mathbb{Q}/\mathbb{Z}$ the map $x \mapsto 2x$ has kernel of order $2$ and is onto. The same shape of argument, "a map that commutes with the action has invariant kernel and image", is Schur's lemma in the theory of representations.

<!-- unit: kind=proof id=grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal of=grp.solvable.minimal-normal-elementary-abelian check=attacked -->
**Proof A of the anchor: characteristic subgroups of $N$.**

*Idea.* The derived subgroup $N'$ is characteristic in $N$, so normal in $G$, and it is strictly smaller than $N$ because $N$ is solvable. Minimality makes it trivial, so $N$ is abelian, and the previous theorem finishes.

*Proof.* $N$ is a subgroup of the solvable group $G$, so $N$ is solvable ([[grp.solvable.closure-properties]]), and $N \ne 1$. A non-trivial solvable group has $N' \ne N$, since otherwise every term of its derived series would be $N$. The derived subgroup $N'$ is characteristic in $N$ ([[grp.solvable.derived-series-functorial]], part 3): an automorphism carries commutators to commutators. As $N \trianglelefteq G$, $N'$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]). So $N'$ is a normal subgroup of $G$ contained in $N$ and different from $N$; by minimality $N' = 1$, and $N$ is abelian. $N$ is finite because $G$ is. By [[grp.solvable.abelian-minimal-normal-prime-exponent]], $N$ is an elementary abelian $p$-group for some prime $p$. $\blacksquare$

*Uses.* [[grp.solvable.closure-properties]], [[grp.solvable.derived-series-functorial]], [[grp.homs.characteristic-subgroup]], [[grp.solvable.abelian-minimal-normal-prime-exponent]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.solvable.minimal-normal-elementary-abelian.proof-product-of-simple-groups of=grp.solvable.minimal-normal-elementary-abelian check=attacked -->
**Proof B of the anchor: a minimal normal subgroup is a product of simple groups.**

*Idea.* A minimal normal subgroup of a finite group is a direct product of copies of one simple group. In a solvable group that simple group is solvable, so it has prime order.

*Proof.* By [[grp.series.minimal-normal-subgroup]], $N$ is isomorphic to a direct product $S \times S \times \dots \times S$ of $k \ge 1$ copies of a simple group $S$. The first factor $S \times 1 \times \dots \times 1$ corresponds to a subgroup of $N$, hence of $G$, so $S$ is solvable ([[grp.solvable.closure-properties]]). A simple solvable group is cyclic of prime order ([[grp.solvable.solvable-simple-is-prime-order]]); so $S \cong C_p$ for a prime $p$, and $N \cong C_p \times \dots \times C_p$. This group is abelian, and each of its elements $(x_1, \dots, x_k)$ satisfies $(x_1, \dots, x_k)^p = (x_1^p, \dots, x_k^p) = e$. Its order is $p^k$. $\blacksquare$

*Uses.* [[grp.series.minimal-normal-subgroup]], [[grp.solvable.closure-properties]], [[grp.solvable.solvable-simple-is-prime-order]].
*Packaging.* Direct, from a structure theorem.

*Comparing the two proofs.* Proof A uses two light facts: a characteristic subgroup of a normal subgroup is normal, and the theorem on abelian minimal normal subgroups. Proof B rests on the structure theorem for minimal normal subgroups, a deeper result whose proof needs a careful argument with conjugates of a simple subgroup, and it gives more: in any finite group a minimal normal subgroup is either elementary abelian or a product of non-abelian simple groups ([[grp.series.abelian-or-centreless-minimal-normal]]), and solvability only rules out the second case. Proof A shows something Proof B hides: $G$ itself need not be solvable or finite; what is used is that $N$ is finite and solvable. Proof A is also the one that adapts to other settings, since it needs only one characteristic subgroup that solvability forces to be proper; Proof B needs the full structure theorem.

<!-- unit: kind=proof id=grp.solvable.nontrivial-normal-p-subgroup.proof-smallest-normal-subgroup-and-last-derived-term of=grp.solvable.nontrivial-normal-p-subgroup check=attacked -->
**Proof of the theorem on normal $p$-subgroups: the smallest normal subgroup and the last derived term.**

*Idea.* A non-trivial normal subgroup of least order is minimal normal, hence elementary abelian. The last non-trivial term of the derived series is abelian, and its elements of order dividing $p$ form a characteristic subgroup.

*Proof.* (1) The non-trivial normal subgroups of $G$ form a non-empty finite set, since $G \ne 1$ is one. Let $N$ be one of least order. A normal subgroup of $G$ inside $N$ is either $1$ or non-trivial of order at most $|N|$, hence of order exactly $|N|$ and equal to $N$. So $N$ is a minimal normal subgroup, and by [[grp.solvable.minimal-normal-elementary-abelian]] it is an elementary abelian $p$-group for some prime $p$, in particular a non-trivial normal $p$-subgroup. The same theorem applies to every minimal normal subgroup.

(2) Since $G$ is solvable and non-trivial, its derived length $n$ is at least $1$, and by the definition of $n$ as the least index with $G^{(n)} = 1$, $G^{(n-1)} \ne 1$. Its derived subgroup is $G^{(n)} = 1$, so it is abelian. It is characteristic in $G$ by [[grp.solvable.derived-series-functorial]], part 3.

(3) Let $A = G^{(n-1)}$. As in Proof A of [[grp.solvable.abelian-minimal-normal-prime-exponent]], choose a prime $p$ and $b \in A$ of order $p$, and let $\Omega = \lbrace x \in A : x^p = e \rbrace$; it is a non-trivial subgroup, elementary abelian, and characteristic in $A$. It is characteristic in $G$: an automorphism $\alpha$ of $G$ satisfies $\alpha(A) = A$ by (2), so $\alpha$ restricts to an automorphism of $A$, which carries $\Omega$ onto itself. $\blacksquare$

*Uses.* [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.derived-series-functorial]], [[grp.solvable.abelian-minimal-normal-prime-exponent]].
*Packaging.* Direct; (1) chooses an extremal object.

<!-- unit: kind=proof id=grp.solvable.minimal-normal-irreducible-action.proof-invariant-subspaces-are-normal-subgroups of=grp.solvable.minimal-normal-irreducible-action check=attacked -->
**Proof of the theorem on the action: invariant subspaces are normal subgroups.**

*Idea.* Conjugation is an automorphism of $N$, and automorphisms of an elementary abelian group are linear. A subgroup of $N$ is a subspace, and it is normal in $G$ exactly when every conjugation keeps it.

*Proof.* (1) Since $N \trianglelefteq G$, $c_g$ maps $N$ to $N$; it is a homomorphism, $c_g(xy) = gxyg^{-1} = gxg^{-1}\,gyg^{-1}$, with inverse $c_{g^{-1}}$. A group automorphism of $N$ is $\mathbb{F}_p$-linear: it respects sums, which are products, and multiples, which are powers, since $c_g(x^k) = c_g(x)^k$. Also $c_{gh} = c_g \circ c_h$, because $ghx(gh)^{-1} = g(hxh^{-1})g^{-1}$. So $g \mapsto c_g$ is a homomorphism $G \to GL(N)$. Its kernel is the set of $g$ with $gxg^{-1} = x$ for all $x \in N$, which is $C_G(N)$; this is [[grp.homs.n-over-c]] with $H = N$ and $N_G(N) = G$. Since $N$ is abelian, every element of $N$ commutes with every element of $N$, so $N \le C_G(N)$, and the action factors through $G/N$. By the first isomorphism theorem, $G/C_G(N)$ is isomorphic to the image, a subgroup of $GL(N)$; choosing a basis of $N$ identifies $GL(N)$ with $GL_d(\mathbb{F}_p)$, where $d$ is the dimension and $p^d = |N|$.

(2) A subgroup $K$ of $N$ is closed under products and powers, so it is a subspace; conversely a subspace is closed under sums and negatives, which are products and inverses, so it is a subgroup. $K$ is normal in $G$ when $gKg^{-1} \subseteq K$ for every $g$, that is, when $c_g(K) \subseteq K$ for every $g$: exactly when $K$ is $G$-invariant.

(3) By (2), the normal subgroups of $G$ inside $N$ are the $G$-invariant subspaces of $N$. So "the only normal subgroups of $G$ inside $N$ are $1$ and $N$" says "the only $G$-invariant subspaces are $0$ and $N$". $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], [[grp.homs.first-isomorphism]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct; a translation of definitions.

<!-- unit: kind=proof id=grp.solvable.chief-factors-elementary-abelian.proof-chief-factors-are-minimal-normal of=grp.solvable.chief-factors-elementary-abelian check=attacked -->
**Proof of the theorem on chief factors: chief factors are minimal normal subgroups of quotients.**

*Idea.* A chief factor $G_i/G_{i+1}$ is a minimal normal subgroup of $G/G_{i+1}$, a solvable group when $G$ is; the anchor applies to it. Conversely a chief series with abelian factors is an abelian series.

*Proof.* (1 implies 2.) Let $G = G_0 > G_1 > \dots > G_n = 1$ be a chief series and fix $i$. By the correspondence theorem ([[grp.homs.correspondence]]), the normal subgroups of $G/G_{i+1}$ inside $G_i/G_{i+1}$ are the groups $L/G_{i+1}$ with $L \trianglelefteq G$ and $G_{i+1} \le L \le G_i$. Since the series cannot be refined, $L$ is $G_{i+1}$ or $G_i$. So $G_i/G_{i+1}$ is a minimal normal subgroup of $G/G_{i+1}$ ([[grp.series.chief-iff-minimal-normal-factors]]). The group $G/G_{i+1}$ is finite and solvable, as a quotient of $G$ ([[grp.solvable.closure-properties]]). By [[grp.solvable.minimal-normal-elementary-abelian]], $G_i/G_{i+1}$ is an elementary abelian $p$-group for some prime $p$.

(2 implies 3.) A finite group has a chief series ([[grp.series.chief-series-exists]]): start from $G > 1$ and insert normal subgroups of $G$ while that is possible; it stops because each insertion lengthens a chain of subgroups of the finite group $G$. By (2) its factors are elementary abelian, in particular abelian.

(3 implies 1.) Each term of a chief series is normal in $G$, so it is normal in the term before it. A chief series with abelian factors is therefore an abelian series, and $G$ is solvable ([[grp.solvable.solvable-group]]). $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.series.chief-iff-minimal-normal-factors]], [[grp.series.chief-series-exists]], [[grp.solvable.closure-properties]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.solvable-group]].
*Packaging.* A cycle of three implications.

<!-- unit: kind=proof id=grp.solvable.maximal-normal-prime-index.proof-simple-solvable-quotient of=grp.solvable.maximal-normal-prime-index check=attacked -->
**Proof of the theorem on maximal normal subgroups: the quotient is simple and solvable.**

*Idea.* $G/M$ is simple because $M$ is maximal normal, and solvable because $G$ is; a simple solvable group has prime order.

*Proof.* (1) $G/M$ is not trivial because $M \ne G$. By the correspondence theorem, the normal subgroups of $G/M$ are the groups $L/M$ with $L \trianglelefteq G$ and $M \le L$; by the maximality of $M$, $L$ is $M$ or $G$. So $G/M$ is simple. It is solvable as a quotient of $G$ ([[grp.solvable.closure-properties]]). By [[grp.solvable.solvable-simple-is-prime-order]], $G/M$ is cyclic of prime order $p$, and $[G:M] = |G/M| = p$.

(2) The proper normal subgroups of $G$ form a non-empty finite set, since $1 \ne G$ is one. Let $M$ be one of largest order. If $L \trianglelefteq G$ and $M \le L \ne G$, then $|L| \le |M|$, so $L = M$. So $M$ is a maximal normal subgroup, and by (1) its index is prime. $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.homs.simple-group]], [[grp.solvable.closure-properties]], [[grp.solvable.solvable-simple-is-prime-order]].
*Packaging.* Direct; (2) chooses an extremal object.

A second route to part 2: $G/G'$ is a non-trivial finite abelian group, since $G' \ne G$; it has a subgroup of prime index (take a quotient of prime order of a cyclic factor), and the preimage in $G$ is normal of the same index. That route needs the structure of finite abelian groups, or at least the existence of a subgroup of prime index in one; the proof above needs nothing beyond the earlier lessons of the cluster.

<!-- unit: kind=proof id=grp.solvable.maximal-subgroup-complements-minimal-normal.proof-intersection-is-normal of=grp.solvable.maximal-subgroup-complements-minimal-normal check=attacked -->
**Proof of the complement theorem: $M \cap N$ is normal in $G$.**

*Idea.* Maximality gives $MN = G$. The intersection $M \cap N$ is normalised by $M$, because $M$ normalises both $M$ and $N$, and by $N$, because $N$ is abelian. So it is normalised by $MN = G$, and minimality makes it trivial.

*Proof.* Since $N \trianglelefteq G$, the product $MN = \lbrace mn : m \in M,\ n \in N \rbrace$ is a subgroup of $G$ ([[grp.cosets.product-is-subgroup]]). It contains $M$, and it contains $N$, which is not inside $M$; so $MN \ne M$. By the maximality of $M$, $MN = G$.

Let $D = M \cap N$. For $m \in M$: $mMm^{-1} = M$ and $mNm^{-1} = N$, so $mDm^{-1} \subseteq M \cap N = D$. For $n \in N$ and $x \in D$: $x \in N$ and $N$ is abelian, so $nxn^{-1} = x$; hence $nDn^{-1} = D$. Every $g \in G$ is a product $g = mn$ with $m \in M$ and $n \in N$, since $G = MN$; so $gDg^{-1} = m(nDn^{-1})m^{-1} = mDm^{-1} \subseteq D$. So $D \trianglelefteq G$. Also $D \le N$, and $D \ne N$ because $N \not\le M$. By the minimality of $N$, $D = 1$. So $M$ is a complement of $N$.

If $G$ is finite, the product formula ([[grp.cosets.product-formula]]) gives $|G| = |MN| = |M||N| / |M \cap N| = |M||N|$, so $[G:M] = |N|$. $\blacksquare$

*Uses.* [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]].
*Packaging.* Direct.

The step to watch is "$N$ normalises $D$". It holds because $N$ is abelian, so that conjugation by elements of $N$ fixes $D$ pointwise. A subgroup of $N$ need not be normalised by $N$ when $N$ is not abelian, and then the conclusion fails ([[grp.solvable.false-complement-theorem-without-abelian]]).

<!-- unit: kind=proof id=grp.solvable.maximal-subgroup-prime-power-index.proof-induct-through-a-minimal-normal-subgroup of=grp.solvable.maximal-subgroup-prime-power-index check=attacked -->
**Proof A of the index theorem: induction through a minimal normal subgroup.**

*Idea.* Take a minimal normal subgroup $N$. If $N$ lies in $M$, pass to $G/N$, which is smaller. If it does not, $M$ is a complement of $N$ and the index is $|N|$, a prime power.

*Proof.* By strong induction on $|G|$; suppose the first sentence of the theorem holds for every solvable group of order less than $|G|$. Since $M \ne G$, $G \ne 1$, so $G$ has a minimal normal subgroup $N$, and $N$ is an elementary abelian $p$-group of order $p^d$, $d \ge 1$ ([[grp.solvable.minimal-normal-elementary-abelian]]).

*Case $N \le M$.* By the correspondence theorem ([[grp.homs.correspondence]]), the subgroups of $G/N$ are the groups $L/N$ with $N \le L \le G$, with inclusions preserved. A subgroup strictly between $M/N$ and $G/N$ would come from a subgroup strictly between $M$ and $G$; there is none, and $M/N \ne G/N$, so $M/N$ is a maximal subgroup of $G/N$. The group $G/N$ is solvable ([[grp.solvable.closure-properties]]) and of order $|G|/p^d < |G|$. By the induction hypothesis, $[G/N : M/N]$ is a power of a prime, with exponent at least $1$, and $[G/N : M/N] = (|G|/|N|) / (|M|/|N|) = [G:M]$.

*Case $N \not\le M$.* By [[grp.solvable.maximal-subgroup-complements-minimal-normal]], $[G:M] = |N| = p^d$. $\blacksquare$

*Uses.* [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.maximal-subgroup-complements-minimal-normal]], [[grp.homs.correspondence]], [[grp.solvable.closure-properties]].
*Packaging.* Strong induction on the order of $G$. Written as a minimal counterexample (a solvable group of least order with a maximal subgroup of non-prime-power index; its minimal normal subgroups cannot lie in $M$, by minimality, so one of them is complemented), it is the same idea.

<!-- unit: kind=proof id=grp.solvable.maximal-subgroup-prime-power-index.proof-pass-to-the-core of=grp.solvable.maximal-subgroup-prime-power-index check=attacked -->
**Proof B of the index theorem: pass to the quotient by the core.**

*Idea.* Divide out the core $K$ of $M$ in one step. In $G/K$ the image of $M$ contains no non-trivial normal subgroup, so every minimal normal subgroup of $G/K$ escapes it and is complemented by it.

*Proof.* Let $K = \bigcap_{g \in G} gMg^{-1}$ be the core of $M$; it is normal in $G$ and contained in $M$ ([[grp.cosets.core]]). Write $\bar G = G/K$ and $\bar M = M/K$. As in Proof A, $\bar M$ is a maximal subgroup of $\bar G$, the group $\bar G$ is finite and solvable, and $[\bar G : \bar M] = [G:M]$.

$\bar M$ is core-free in $\bar G$: a normal subgroup of $\bar G$ inside $\bar M$ is $L/K$ for some $L \trianglelefteq G$ with $K \le L \le M$ (correspondence), and the core $K$ is the largest normal subgroup of $G$ inside $M$, so $L = K$.

$\bar G \ne 1$ because $\bar M \ne \bar G$. Let $\bar N$ be any minimal normal subgroup of $\bar G$. It is elementary abelian of order $p^d$ for some prime $p$ and $d \ge 1$ ([[grp.solvable.minimal-normal-elementary-abelian]]). It is not contained in $\bar M$, since $\bar M$ contains no non-trivial normal subgroup of $\bar G$. By [[grp.solvable.maximal-subgroup-complements-minimal-normal]], $[\bar G : \bar M] = |\bar N| = p^d$. So $[G:M] = p^d$.

For the last sentence of the theorem: $\bar N = N/K$ with $N \trianglelefteq G$, and $N/K$ is a minimal normal subgroup of $G/K$; so $K < N$ with no normal subgroup of $G$ strictly between, and the normal series $G \ge N > K \ge 1$ refines to a chief series of $G$ in which $N/K$ is a chief factor ([[grp.series.chief-series-exists]]). $\blacksquare$

*Uses.* [[grp.cosets.core]], [[grp.homs.correspondence]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.maximal-subgroup-complements-minimal-normal]], [[grp.series.chief-series-exists]].
*Packaging.* Direct; no induction.

*Comparing the two proofs.* The key step is the same in both: a maximal subgroup that misses an abelian minimal normal subgroup is a complement of it, so the index is the order of that subgroup. They differ in how they reach a minimal normal subgroup that $M$ misses. Proof A peels off minimal normal subgroups one at a time, passing to smaller quotients, until one escapes $M$; Proof B divides out everything that can be peeled off, the core, at once. So they are one idea in two packagings: induction against a single quotient. Proof B shows more: the index is the order of a chief factor, and every minimal normal subgroup of $G/K$ has that same order (Exercise 9 shows there is only one). Proof A is the shape to copy when the statement to be proved is not visibly about the core; it is the standard use of [[tech.take-a-minimal-normal-subgroup]]. Both break when the minimal normal subgroup reached is not abelian, which is why $A_5$, with maximal subgroups of index $6$ and $10$, is no counterexample to anything proved here.

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4 check=attacked,script -->
**Example: the minimal normal subgroups of $S_4$ and $A_4$, and the action on $V_4$.**

*$A_4$.* Let $N$ be a normal subgroup of $A_4$. The three non-identity elements $u, v, w$ of $V_4$ are conjugate in $A_4$: conjugation by $(1\,2\,3)$ relabels the points by $1 \mapsto 2 \mapsto 3 \mapsto 1$, $4 \mapsto 4$, and so sends $u = (1\,2)(3\,4)$ to $(2\,3)(1\,4) = w$, $w = (1\,4)(2\,3)$ to $(2\,4)(3\,1) = v$, and $v = (1\,3)(2\,4)$ to $(2\,1)(3\,4) = u$. So $N \cap V_4$, a normal subgroup of $A_4$ inside $V_4$, is $1$ or $V_4$.

If $N$ contains an element of order $3$, it is a $3$-cycle, say fixing the point $i$; conjugating it by the elements of $V_4$ gives $3$-cycles fixing $v(i)$ for each $v \in V_4$, and $V_4$ moves $i$ to all four points. So $N$ contains at least four $3$-cycles and $e$, $|N| \ge 5$, and $|N|$ divides $12$; $|N|$ is $6$ or $12$. $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), so $N = A_4$. If $N$ contains no element of order $3$, then its elements other than $e$ have order $2$ (the elements of $A_4$ have orders $1, 2, 3$), and the elements of order $2$ of $A_4$ are $u, v, w$; so $N \le V_4$, and $N$ is $1$ or $V_4$. So the normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, and $V_4$ is the only minimal normal subgroup.

*$S_4$.* Let $N \trianglelefteq S_4$. Then $N \cap A_4$ is normal in $A_4$, so it is $1$, $V_4$ or $A_4$, and $[N : N \cap A_4] \le 2$, since $N/(N \cap A_4) \cong NA_4/A_4$ lies in $S_4/A_4$. If $N \cap A_4 = 1$, then $|N| \le 2$; a normal subgroup of order $2$ is central, because its non-identity element is fixed by every conjugation, and $Z(S_4) = 1$; so $N = 1$. If $N \cap A_4 = V_4$, then $N = V_4$ or $|N| = 8$; a normal subgroup of order $8$ would be a normal Sylow $2$-subgroup, hence the only one, but $S_4$ has three Sylow $2$-subgroups ([[grp.solvable.eg-maximal-subgroups-of-s4]]). If $N \cap A_4 = A_4$, then $N$ is $A_4$ or $S_4$. So the normal subgroups of $S_4$ are $1$, $V_4$, $A_4$ and $S_4$, and $V_4$ is again the only minimal normal subgroup.

*The action.* $C_{S_4}(V_4)$ is a normal subgroup containing $V_4$ (it is the kernel of the conjugation action on $V_4$), so it is $V_4$, $A_4$ or $S_4$; it is not $A_4$, since $(1\,2\,3)$ does not commute with $u$. So $C_{S_4}(V_4) = V_4$, and $S_4/V_4$, of order $6$, acts faithfully on the plane $V_4$ over $\mathbb{F}_2$ ([[grp.solvable.minimal-normal-irreducible-action]]). It is a subgroup of order $6$ of $GL_2(\mathbb{F}_2)$, which has order $(4-1)(4-2) = 6$, so it is all of $GL_2(\mathbb{F}_2)$: every permutation of the three non-zero vectors $u, v, w$ occurs. For $A_4$ the image is the subgroup of order $3$ of $GL_2(\mathbb{F}_2)$, permuting $u, v, w$ cyclically; it fixes no line, since each line contains exactly one of $u, v, w$, and the action is still irreducible.

<!-- unit: kind=example id=grp.solvable.eg-maximal-subgroups-of-s4 check=attacked,script -->
**Example: the maximal subgroups of $S_4$.** They are $A_4$, the three Sylow $2$-subgroups (copies of $D_4$, of order $8$), and the four point stabilisers (copies of $S_3$); the indices are $2$, $3$ and $4$, all prime powers, and $4$ is not a prime.

*Each is maximal.* $A_4$ has index $2$ and each $D_4$ has index $3$; a subgroup of prime index is maximal ([[grp.cosets.prime-index-maximal]]). A point stabiliser $S_3$ has index $4$; a subgroup strictly containing it has order $12$ or $24$, and the only subgroup of order $12$ is $A_4$ (a subgroup $H$ of order $12$ has index $2$, so it is normal and contains the square of every element; squares of $3$-cycles are all the $3$-cycles, eight of them, and with $e$ and the three products of two transpositions, which are squares of $4$-cycles, that is already $12$ elements of $A_4$), which contains no transposition.

*There are no others.* $S_4$ has $30$ subgroups. A subgroup of order $6$ contains a normal subgroup of order $3$ generated by a $3$-cycle fixing a point $i$; the four subgroups of order $3$ are conjugate, so each has a normaliser of order $24/4 = 6$, and the stabiliser of $i$ normalises it; so every subgroup of order $6$ is a point stabiliser. A subgroup of order $8$ is a Sylow $2$-subgroup; there are three, the symmetries of the three squares with corners $1, 2, 3, 4$ in the orders $1234$, $1243$, $1324$. Every subgroup of order $2$, $3$ or $4$ lies in a point stabiliser or a Sylow $2$-subgroup: a transposition or a $3$-cycle fixes a point; a product of two transpositions lies in $V_4$, which lies in every Sylow $2$-subgroup; and each subgroup of order $4$ ($V_4$, the three cyclic groups generated by $4$-cycles, and the three groups such as $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$) lies in a $D_4$. The script lists all $30$ subgroups and confirms the eight maximal ones.

*Against the theorems.* The minimal normal subgroup $V_4$ lies in $A_4$ and in each $D_4$, and the four copies of $S_3$ are exactly the maximal subgroups that miss it; their index is $|V_4| = 4$, as [[grp.solvable.maximal-subgroup-complements-minimal-normal]] says. The indices $2, 3, 4$ are the orders of the three chief factors $S_4/A_4$, $A_4/V_4$ and $V_4$.

<!-- unit: kind=example id=grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42 check=attacked,script -->
**Example: the maximal subgroups of the affine group of $\mathbb{F}_7$.** Let $G$, $T$, $t_b$ and $m_a$ be as in Case 2 of the pair. $G$ has nine maximal subgroups: one of index $2$ and one of index $3$, both normal and containing $T$, and the seven point stabilisers $G_c$, of index $7$.

*Those containing $T$.* By the correspondence theorem they correspond to the maximal subgroups of $G/T \cong \mathbb{F}_7^\times$, which is cyclic of order $6$. Its maximal subgroups are the subgroups of order $3$ and of order $2$, one each. Their preimages are $\lbrace x \mapsto ax + b : a \in \lbrace 1, 2, 4 \rbrace \rbrace$, of order $21$ and index $2$, and $\lbrace x \mapsto \pm x + b \rbrace$, of order $14$ and index $3$. Both are normal in $G$, as preimages of subgroups of an abelian quotient.

*Those not containing $T$.* $T$ is an abelian minimal normal subgroup, so a maximal subgroup $M$ with $T \not\le M$ is a complement of $T$ ([[grp.solvable.maximal-subgroup-complements-minimal-normal]]): $|M| = 42/7 = 6$, and $M \cong G/T$ is cyclic. Let $g : x \mapsto ax + b$ generate $M$. Its image $a$ generates $\mathbb{F}_7^\times$, so $a \ne 1$, and $g$ fixes the point $c = b(1-a)^{-1}$: $ac + b = c$ is equivalent to $c(1 - a) = b$. So $M = \langle g \rangle \le G_c$, and as both have order $6$, $M = G_c$. Conversely each $G_c$ has prime index $7$, so it is maximal.

All indices are primes here. That fits lesson 9: $G$ is supersolvable, having the normal series $G > G_{21} > T > 1$ (with $G_{21}$ the subgroup of order $21$) whose factors are cyclic, and in a finite supersolvable group every maximal subgroup has prime index ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]).

<!-- unit: kind=example id=grp.solvable.eg-maximal-subgroups-of-a5 check=attacked,script -->
**Example: the maximal subgroups of $A_5$.** $A_5$ has $59$ subgroups and $21$ maximal ones, in three conjugacy classes:

- the five point stabilisers, each isomorphic to $A_4$, of index $5$;
- the six normalisers of the subgroups of order $5$, each of order $10$, of index $6$;
- the ten stabilisers of a pair $\lbrace i, j \rbrace$ of points, each of order $6$ (the even permutations that preserve $\lbrace i, j \rbrace$), of index $10$.

The indices $6 = 2 \cdot 3$ and $10 = 2 \cdot 5$ are not prime powers. This is consistent with the index theorem, because $A_5$ is not solvable ([[grp.solvable.sn-not-solvable]]); it also shows where the proofs stop. The only minimal normal subgroup of $A_5$ is $A_5$ itself, which is not abelian, and for a maximal subgroup $M$ the intersection $M \cap A_5 = M$ is far from trivial. The script lists all subgroups and checks the three families.

<!-- unit: kind=false-statement id=grp.solvable.false-minimal-normal-subgroup-is-cyclic check=attacked,script -->
**False: "a minimal normal subgroup of a finite solvable group has prime order."**

*Why it is tempting.* A minimal normal subgroup is elementary abelian, and in an abelian group every minimal normal subgroup has prime order (Exercise 3). In the first examples one meets ($C_n$, $S_3$, $D_n$, the affine groups) the minimal normal subgroups are cyclic of prime order.

*Witness.* $V_4$ in $A_4$, of order $4$. $A_4$ is solvable ($A_4 > V_4 > 1$ has abelian factors), $V_4$ is its only minimal normal subgroup ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]), and $V_4$ is not cyclic. It is a smallest witness. Let $N$ be a minimal normal subgroup of a solvable group $G$ with $|N|$ not prime. $N$ is abelian by [[grp.solvable.minimal-normal-elementary-abelian]], so $N = G$ would make $G$ abelian; then every subgroup of $N$ would be normal in $G$, and $N$ would have prime order. So $N \ne G$ and $|G| \ge 2|N|$. If $|N| \ge 8$ then $|G| \ge 16$. If $|N| = 4$, then $G$ acts on the plane $N$ over $\mathbb{F}_2$ with no invariant line ([[grp.solvable.minimal-normal-irreducible-action]]); the subgroups of $GL_2(\mathbb{F}_2)$ that fix none of the three non-zero vectors have order $3$ or $6$, so $3$ divides $[G : C_G(N)]$ and $4$ divides $|C_G(N)|$, and $12$ divides $|G|$.

*Where the argument fails.* The proof that $N$ is elementary abelian says nothing about its dimension. Prime order would need every subgroup of $N$ to be normal in $G$, which holds when every element of $G$ acts on $N$ as the identity, that is when $N$ is central. In general $G$ may act irreducibly on a space of any dimension. Groups in which every minimal normal subgroup of every quotient has prime order are the supersolvable groups of lesson 9 ([[grp.solvable.supersolvable-chief-factors]]).

<!-- unit: kind=false-statement id=grp.solvable.false-minimal-normal-subgroup-is-abelian check=attacked,script -->
**False: "a minimal normal subgroup of a finite group is abelian."**

*Why it is tempting.* Drop "solvable" from the anchor. In every group of order below $60$ the minimal normal subgroups are abelian, because every such group is solvable ([[grp.solvable.order-below-60-solvable]]).

*Witness.* $S_5$ and $N = A_5$. The normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$ (a normal subgroup $N$ meets $A_5$ in a normal subgroup of the simple group $A_5$ ([[grp.permutations.an-simple]]); if $N \cap A_5 = A_5$ then $N$ is $A_5$ or $S_5$; if $N \cap A_5 = 1$ then $|N| \le 2$, and a normal subgroup of order $2$ would be central, while $Z(S_5) = 1$). So $A_5$ is a minimal normal subgroup, and it is not abelian. The group $A_5$ itself, with $N = A_5$, is a witness of order $60$, and that is the least order: a non-abelian minimal normal subgroup is a product of non-abelian simple groups ([[grp.series.minimal-normal-subgroup]]), and a non-abelian simple group has order at least $60$ ([[grp.solvable.smallest-nonsolvable-group]]).

*Where the argument fails.* Proof A of the anchor needs $N' \ne N$, which comes from the solvability of $N$. Here $A_5' = A_5$ ([[grp.solvable.an-perfect]]), so the characteristic subgroup $N'$ is all of $N$ and minimality says nothing.

<!-- unit: kind=false-statement id=grp.solvable.false-maximal-subgroup-has-prime-index check=attacked,script -->
**False: "a maximal subgroup of a finite solvable group has prime index."**

*Why it is tempting.* A maximal normal subgroup of a solvable group has prime index ([[grp.solvable.maximal-normal-prime-index]]), and in abelian groups, $p$-groups and dihedral groups every maximal subgroup has prime index.

*Witness.* $S_3 = \lbrace g \in S_4 : g(4) = 4 \rbrace$ in $S_4$, of index $4$ ([[grp.solvable.eg-maximal-subgroups-of-s4]]). A smaller one is $\langle (1\,2\,3) \rangle$ in $A_4$, also of index $4$: a subgroup strictly between it and $A_4$ would have order $6$, and $A_4$ has none ([[grp.permutations.a4-no-subgroup-of-order-6]]). The maximal subgroups of $A_4$ are $V_4$, of index $3$, and the four subgroups of order $3$, of index $4$. $A_4$ is a smallest witness: the index of a maximal subgroup $M$ of a solvable group is the order of a minimal normal subgroup of $G/K$, $K$ the core of $M$ ([[grp.solvable.maximal-subgroup-prime-power-index]]), so a non-prime index forces a minimal normal subgroup of non-prime order in $G/K$, and by the smallest-witness argument of [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]], applied to the solvable group $G/K$, $|G| \ge |G/K| \ge 12$.

*Where the argument fails.* The proofs give $[G:M] = |N|$ for an elementary abelian $N$ of order $p^d$, and nothing forces $d = 1$. Here $N = V_4$ (in $A_4$ and in $S_4$) has $d = 2$.

<!-- unit: kind=false-statement id=grp.solvable.false-prime-power-indices-imply-solvable check=attacked,script -->
**False: "a finite group all of whose maximal subgroups have prime power index is solvable."**

*Why it is tempting.* It is the converse of the index theorem, and $A_5$, the first non-solvable group, does have maximal subgroups of index $6$ and $10$.

*Witness.* $G = GL_3(\mathbb{F}_2)$, the invertible $3 \times 3$ matrices over $\mathbb{F}_2$, of order $(8-1)(8-2)(8-4) = 168$; it is the simple group of order $168$ ([[grp.zoo.psl2-f7]]). It acts faithfully on the seven non-zero vectors of $\mathbb{F}_2^3$ (a matrix that fixes $e_1, e_2, e_3$ is the identity). Its maximal subgroups are twenty-two, in three conjugacy classes:

- the seven stabilisers of a non-zero vector, of order $24$ and index $7$;
- the seven stabilisers of a plane (a subspace of dimension $2$), of order $24$ and index $7$;
- the eight normalisers of the subgroups of order $7$, of order $21$ and index $8$.

The indices $7$ and $8 = 2^3$ are prime powers. $G$ is simple: the script checks that its only normal subgroups are $1$ and $G$, and that $G' = G$, so $G$ is not solvable. Every maximal subgroup is solvable. The order $168$ is not divisible by $5$, so $G$ has no subgroup isomorphic to $A_5$.

The orbit-stabiliser theorem gives the orders: $GL_3(\mathbb{F}_2)$ is transitive on the seven non-zero vectors and on the seven planes, so each stabiliser has order $168/7 = 24$; and it has eight subgroups of order $7$, so each normaliser has order $168/8 = 21$. That these are all the maximal subgroups is checked by the script, which lists all $179$ subgroups of $G$.

*Where the argument fails.* The index theorem goes from solvable to prime power index through an abelian minimal normal subgroup. In the converse direction there is no such subgroup to start from: a simple group's only minimal normal subgroup is itself. Prime power indices are compatible with simplicity; the solvability of a group is not determined by the indices of its maximal subgroups alone.

<!-- unit: kind=false-statement id=grp.solvable.false-complement-theorem-without-abelian check=attacked,script -->
**False: "if $N$ is a minimal normal subgroup of a finite group $G$ and $M$ is a maximal subgroup not containing $N$, then $M \cap N = 1$ and $[G:M] = |N|$."**

*Why it is tempting.* It is the complement theorem without the word "abelian", and its proof seems to use only that $N$ is minimal normal and $M$ maximal.

*Witness.* $G = S_5$, $N = A_5$ (a minimal normal subgroup, by the false statement above), and $M = S_4 = \lbrace g : g(5) = 5 \rbrace$, maximal of index $5$. $M \not\supseteq N$, and $MN = S_5$, but $M \cap N = A_4$, of order $12$, and $[G:M] = 5 \ne 60 = |N|$.

*Where the argument fails.* At "$N$ normalises $M \cap N$". With $N$ abelian, conjugation by an element of $N$ fixes $M \cap N$ pointwise. Here $M \cap N = A_4$ is not normal in $A_5$, which is simple: conjugation by $(1\,2\,3\,4\,5) \in N$ carries $A_4$, the stabiliser of $5$ in $A_5$, to the stabiliser of $1$. So $M \cap N$ is not normal in $G$, and minimality cannot be applied.

<!-- unit: kind=false-statement id=grp.solvable.false-infinite-abelian-minimal-normal-is-elementary check=attacked -->
**False: "an abelian minimal normal subgroup of any group, finite or not, is elementary abelian."**

*Why it is tempting.* Neither proof of [[grp.solvable.abelian-minimal-normal-prime-exponent]] mentions the order of $G$.

*Witness.* The group $G$ of affine maps $x \mapsto ax + b$ of $\mathbb{Q}$, with $a \in \mathbb{Q}$, $a \ne 0$, and $b \in \mathbb{Q}$, and its subgroup $T$ of translations $t_b : x \mapsto x + b$, which is isomorphic to the additive group $\mathbb{Q}$. As in Case 2 of the pair, $T$ is the kernel of the homomorphism to $\mathbb{Q}^\times$ that reads off $a$, and conjugation by $x \mapsto ax + b$ sends $t_c$ to $t_{ac}$. So a normal subgroup of $G$ inside $T$ that contains some $t_c$ with $c \ne 0$ contains $t_{ac}$ for every $a \ne 0$, which is every non-identity translation. So $T$ is a minimal normal subgroup, and it is abelian. But $t_b^n = t_{nb} \ne t_0$ for $b \ne 0$ and $n \ge 1$: no non-identity element of $T$ has finite order. $G$ is even solvable: $G/T \cong \mathbb{Q}^\times$ is abelian.

*Where the argument fails.* Proof A starts by choosing a non-identity element of finite order, and there is none. Proof B needs the $p$-th power map to have a non-trivial kernel; here $x \mapsto px$ is a bijection of $\mathbb{Q}$, so its image is all of $T$.

<!-- unit: kind=false-statement id=grp.solvable.false-solvable-has-normal-sylow-subgroup check=attacked,script -->
**False: "a non-trivial finite solvable group has a normal Sylow subgroup."**

*Why it is tempting.* [[grp.solvable.nontrivial-normal-p-subgroup]] gives a non-trivial normal $p$-subgroup, and every group of order $pq$ or $p^2 q$ has a normal Sylow subgroup ([[grp.sylow.order-p2q]]).

*Witness.* $S_4$. It has three Sylow $2$-subgroups and four Sylow $3$-subgroups, so neither kind is normal ([[grp.sylow.normal-iff-unique]]). Its normal $2$-subgroup $V_4$ is not a Sylow subgroup. No smaller group is a witness: every order below $24$ is $1$, a prime power, or of the form $pq$ or $p^2 q$ for primes $p \ne q$ ($6, 10, 12, 14, 15, 18, 20, 21, 22$), and groups of these orders have a normal Sylow subgroup ([[grp.sylow.order-pq]], [[grp.sylow.order-p2q]]).

*Where the argument fails.* A minimal normal subgroup is a $p$-group, but it can be smaller than a Sylow $p$-subgroup, and the quotient need not have a normal Sylow $p$-subgroup to lift: $S_4/V_4 \cong S_3$ has a normal Sylow $3$-subgroup, whose preimage $A_4$ is not a $p$-group.

<!-- unit: kind=false-statement id=grp.solvable.false-solvable-group-has-normal-subgroup-of-prime-index check=attacked -->
**False: "every non-trivial solvable group has a normal subgroup of prime index."**

*Why it is tempting.* It is part 2 of [[grp.solvable.maximal-normal-prime-index]] without "finite"; part 1 needs no finiteness.

*Witness.* The additive group $\mathbb{Q}$, which is abelian. If $M$ were a subgroup of prime index $p$, then $\mathbb{Q}/M$ would have order $p$, so $px \in M$ for every $x \in \mathbb{Q}$ (Lagrange in the quotient); but every $y \in \mathbb{Q}$ is $p \cdot (y/p)$, so $M = \mathbb{Q}$, which has index $1$.

*Where the argument fails.* Part 2 chooses a proper normal subgroup of largest order, and that choice needs finiteness. In $\mathbb{Q}$ there is no maximal normal subgroup at all, so part 1 has nothing to apply to. The integers show that infiniteness alone is not the issue: $\mathbb{Z}$ has the subgroup $p\mathbb{Z}$ of index $p$ for every prime $p$.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find every minimal normal subgroup of each of the groups $D_4$ (order $8$), $Q_8$, $C_6$ and $D_6$ (order $12$). For each, give its order and the prime $p$ for which it is a vector space over $\mathbb{F}_p$.

<details>
<summary>Solution</summary>

**Answer.** $D_4$: only its centre $\langle r^2 \rangle$, of order $2$. $Q_8$: only $\lbrace \pm 1 \rbrace$, of order $2$. $C_6 = \lbrace 0, 1, \dots, 5 \rbrace$ under addition modulo $6$: $\lbrace 0, 3 \rbrace$ ($p = 2$) and $\lbrace 0, 2, 4 \rbrace$ ($p = 3$). $D_6 = \langle r, s : r^6 = s^2 = e,\ srs^{-1} = r^{-1} \rangle$: $\langle r^3 \rangle$ ($p = 2$) and $\langle r^2 \rangle$ ($p = 3$). Each is a space of dimension $1$.

*$D_4$ and $Q_8$.* Both are $2$-groups. A non-trivial normal subgroup $N$ of a finite $p$-group meets the centre in a non-trivial subgroup ([[grp.pgroups.normal-meets-centre]]). The centres are $\langle r^2 \rangle$ and $\lbrace \pm 1 \rbrace$, of order $2$. So $N \cap Z$ is a non-trivial subgroup of the group $Z$ of order $2$, so $N \cap Z = Z$ and $Z \le N$. A minimal normal subgroup $N$ contains the normal subgroup $Z \ne 1$, so $N = Z$.

*$C_6$.* In an abelian group every subgroup is normal, so the minimal normal subgroups are the subgroups with no subgroups other than $1$ and themselves, namely those of prime order: one of order $2$ and one of order $3$.

*$D_6$.* By [[grp.solvable.minimal-normal-elementary-abelian]] a minimal normal subgroup has order $2$, $3$ or $4$. The rotation $r^k$ has order $6/\gcd(k,6)$ and the reflections $r^k s$ have order $2$. *Order $3$:* the elements of order $3$ are $r^2$ and $r^4$, and $\langle r^2 \rangle$ is normal because $s r^2 s^{-1} = r^{-2} = r^4$ and $r$ commutes with it. *Order $2$:* a normal subgroup $\lbrace e, z \rbrace$ has $gzg^{-1} = z$ for all $g$, so $z$ is central; the centre of $D_6$ is $\lbrace e, r^3 \rbrace$ ($r^3 = r^{-3}$ commutes with $s$, and no other non-identity element commutes with both $r$ and $s$). *Order $4$:* such an $N$ would be a Klein four-group. If $r^3 \in N$, then $\lbrace e, r^3 \rbrace$ is a smaller non-trivial normal subgroup and $N$ is not minimal. Otherwise its three involutions are reflections; being normal, $N$ contains with a reflection its whole conjugacy class, $\lbrace s, r^2 s, r^4 s \rbrace$ or $\lbrace rs, r^3 s, r^5 s \rbrace$; but the product of two reflections, $r^i s\, r^j s = r^{i-j}$, is a non-identity rotation, not in $N$. So there is no minimal normal subgroup of order $4$.

**Techniques.** None from the registry. The solution reads minimal normal subgroups off the centre of a $p$-group and the conjugacy classes of $D_6$.

**Where else.** [[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]; [[grp.pgroups.normal-meets-centre]]; Exercise 17 shows that in every finite $p$-group the minimal normal subgroups are central of order $p$.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** List the maximal subgroups of $D_5$ (order $10$) and of $D_6$ (order $12$), with their indices.

<details>
<summary>Solution</summary>

**Answer.** $D_5$: $\langle r \rangle$ (index $2$) and the five subgroups $\langle r^i s \rangle$, $i = 0, \dots, 4$ (index $5$); six in all. $D_6$: $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ (index $2$), and the three Klein four-groups $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$, $i = 0, 1, 2$ (index $3$); six in all.

*$D_5$.* By Lagrange a subgroup has order $1$, $2$, $5$ or $10$. The only subgroup of order $5$ is $\langle r \rangle$ (the five elements of order $5$ are $r, \dots, r^4$, and with $e$ they fill it). The subgroups of order $2$ are generated by the five reflections, the only involutions. All of these have prime index, $2$ or $5$, so they are maximal ([[grp.cosets.prime-index-maximal]]), and every proper subgroup is among them or trivial.

*$D_6$.* The six listed subgroups have prime index $2$ or $3$, so they are maximal. Every proper subgroup $H$ lies in one of them. If $H \le \langle r \rangle$, done. Otherwise $H$ contains a reflection $r^i s$, and $H \cap \langle r \rangle = \langle r^k \rangle$ with $k \in \lbrace 1, 2, 3, 6 \rbrace$. The subgroup $H \cap \langle r \rangle$ has index $2$ in $H$: it is the kernel of the homomorphism $H \to D_6/\langle r \rangle$, a group of order $2$, and $r^i s$ is not in it. So $H = (H \cap \langle r \rangle) \cup (H \cap \langle r \rangle)\, r^i s = \langle r^k \rangle \cup \langle r^k \rangle\, r^i s$. If $k = 1$, $H = D_6$. If $k = 2$, $H = \langle r^2, r^i s \rangle$, which is $\langle r^2, s \rangle$ or $\langle r^2, rs \rangle$ according to the parity of $i$. If $k \in \lbrace 3, 6 \rbrace$, then $\langle r^k \rangle \le \lbrace e, r^3 \rbrace$ and $H \subseteq \lbrace e, r^3, r^i s, r^{i+3} s \rbrace = \langle r^3, r^i s \rangle$, one of the Klein four-groups (this set is a subgroup: $(r^i s)^2 = e$, $r^3$ is central, and $r^3 \cdot r^i s = r^{i+3} s$).

All indices are primes; the dihedral groups are supersolvable ([[grp.solvable.eg-dihedral-groups-supersolvable]]).

**Techniques.** None from the registry. The solution lists subgroups by order and uses that a subgroup of prime index is maximal.

**Where else.** [[grp.solvable.eg-maximal-subgroups-of-s4]]; [[grp.cosets.prime-index-maximal]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false?

(a) Every minimal normal subgroup of a finite abelian group has prime order.
(b) Any two minimal normal subgroups of a finite solvable group have orders that are powers of the same prime.
(c) A non-trivial finite solvable group has a non-trivial centre.
(d) A non-trivial finite solvable group has a non-trivial abelian normal subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) In an abelian group every subgroup is normal. A minimal normal subgroup $N$ contains an element $x$ of some prime order $p$ (take a non-identity element of order $m$ and raise it to the power $m/p$); $\langle x \rangle$ is a non-trivial normal subgroup inside $N$, so $N = \langle x \rangle$, of order $p$.

(b) $C_6$ has the minimal normal subgroups $\lbrace 0, 3 \rbrace$ and $\lbrace 0, 2, 4 \rbrace$, of orders $2$ and $3$ (Exercise 1).

(c) $S_3$ is solvable ($S_3 > A_3 > 1$) and its centre is trivial: a transposition does not commute with a $3$-cycle, nor with the other transpositions.

(d) A minimal normal subgroup is one ([[grp.solvable.nontrivial-normal-p-subgroup]]); so is the last non-trivial term of the derived series.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]]; [[grp.solvable.false-solvable-has-normal-sylow-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.04 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 4.** (a) Let $G$ be a finite group and $A$ an abelian normal subgroup of $G$ with $A \ne 1$, such that the only normal subgroups of $G$ contained in $A$ are $1$ and $A$. Prove that there is a prime $p$ such that every non-identity element of $A$ has order $p$. (For a suitable prime $p$, look at the set of $a \in A$ with $a^p = e$.)

(b) Which property of the maps $a \mapsto gag^{-1}$ did your proof use? Let $A$ be a finite abelian group and $\Gamma$ a set of automorphisms of $A$ such that the only subgroups $B$ of $A$ with $\gamma(B) = B$ for all $\gamma \in \Gamma$ are $1$ and $A$. Prove that all non-identity elements of $A$ have the same prime order.

(c) Show that in (a) the word "abelian" cannot be removed: find a finite group $G$ and a minimal normal subgroup $A$ of $G$ whose non-identity elements do not all have the same order.

<details>
<summary>Solution</summary>

(a) Since $A \ne 1$, choose $a \ne e$ in $A$, of order $m > 1$ ($m$ is finite since $A$ is), and a prime $p$ dividing $m$. Then $b = a^{m/p}$ has order $p$.

Let $\Omega = \lbrace x \in A : x^p = e \rbrace$. It contains $e$ and $b$. If $x, y \in \Omega$ then $(xy)^p = x^p y^p = e$, because $A$ is abelian and the factors of $(xy)^p$ may be rearranged; and $(x^{-1})^p = (x^p)^{-1} = e$. So $\Omega$ is a non-trivial subgroup of $A$.

$\Omega$ is normal in $G$. Let $g \in G$ and $x \in \Omega$. Then $gxg^{-1} \in A$ because $A$ is normal, and $(gxg^{-1})^p = g x^p g^{-1} = e$. So $gxg^{-1} \in \Omega$.

So $\Omega$ is a normal subgroup of $G$ with $1 \ne \Omega \le A$, and by hypothesis $\Omega = A$. Every $x \in A$ satisfies $x^p = e$, so every non-identity element has order dividing $p$ and greater than $1$, that is, order $p$.

(b) The proof used of conjugation by $g$ only that it is a homomorphism $A \to A$ that maps $A$ onto itself; the identity $(gxg^{-1})^p = gx^pg^{-1}$ is $\gamma(x)^p = \gamma(x^p)$ for $\gamma = $ conjugation by $g$. In the general setting: choose $p$ and $b$ as before and let $\Omega = \lbrace x \in A : x^p = e \rbrace$, a non-trivial subgroup as before. For $\gamma \in \Gamma$ and $x \in \Omega$, $\gamma(x)^p = \gamma(x^p) = \gamma(e) = e$, so $\gamma(\Omega) \subseteq \Omega$; since $\gamma$ is injective and $\Omega$ is finite, $\gamma(\Omega) = \Omega$. By hypothesis $\Omega = A$, and the conclusion follows as in (a). Part (a) is the case where $\Gamma$ is the set of conjugations by elements of $G$, restricted to $A$: the subgroups of $A$ kept by all of them are exactly the subgroups of $A$ normal in $G$.

(c) $G = A = A_5$, which is simple ([[grp.permutations.an-simple]]), so $A_5$ is a minimal normal subgroup of itself. It contains $(1\,2)(3\,4)$, $(1\,2\,3)$ and $(1\,2\,3\,4\,5)$, of orders $2$, $3$ and $5$. The step of (a) that fails is "$\Omega$ is a subgroup": for $p = 2$, the elements $(1\,2)(3\,4)$ and $(2\,3)(4\,5)$ satisfy $x^2 = e$, but their product $(1\,2)(3\,4)(2\,3)(4\,5) = (1\,2\,4\,5\,3)$ has order $5$. For $G = S_5$ and $A = A_5$ the same holds.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]. The set $\Omega$ is defined without choices, so every automorphism of $A$ keeps it, and normality in $G$ follows.

**Where else.** [[grp.solvable.abelian-minimal-normal-prime-exponent]], which is part (a) for an abelian minimal normal subgroup; [[grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal]]; part 3 of [[grp.solvable.nontrivial-normal-p-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be a finite group, $p$ the smallest prime dividing $|G|$, and $N$ a normal subgroup of $G$ of order $p$. Prove that $N \le Z(G)$. Show by an example that the hypothesis on $p$ cannot be dropped.

<details>
<summary>Solution</summary>

$N$ is cyclic of order $p$. Conjugation gives a homomorphism $G \to \operatorname{Aut}(N)$, $g \mapsto (x \mapsto gxg^{-1})$, with kernel $C_G(N)$, so $G/C_G(N)$ is isomorphic to a subgroup of $\operatorname{Aut}(N)$ ([[grp.homs.n-over-c]]). The automorphism group of a cyclic group of order $p$ is isomorphic to the unit group of $\mathbb{Z}/p$ ([[grp.homs.aut-of-cyclic]]), of order $p - 1$.

So $|G/C_G(N)|$ divides both $|G|$ and $p - 1$. Every prime factor of $|G|$ is at least $p$, and every prime factor of $p - 1$ is less than $p$. So the two numbers have no common prime factor, and $|G/C_G(N)| = 1$: $C_G(N) = G$, which says that every element of $N$ commutes with every element of $G$, $N \le Z(G)$.

*The hypothesis is needed.* In $S_3$ the subgroup $A_3$ has order $3$ and is normal, but $Z(S_3) = 1$. Here $3$ is not the smallest prime dividing $6$, and $S_3/C_{S_3}(A_3) = S_3/A_3$ has order $2$, which divides $3 - 1$.

*Remark.* For a minimal normal subgroup of order $p$ of a solvable group, this says: when $p$ is the smallest prime dividing $|G|$, every element of the group acts on the line $N$ as the identity.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.use-the-smallest-prime-divisor]].

**Where else.** [[grp.solvable.minimal-normal-irreducible-action]]; [[grp.homs.n-over-c]]; a subgroup of index $p$, for $p$ the smallest prime, is normal ([[grp.actions.n-factorial]]).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** Here is a "proof" of a false claim. Find the one wrong step and say why it is wrong.

*Claim.* Let $G$ be a finite group, $N$ a minimal normal subgroup of $G$ and $M$ a maximal subgroup of $G$ with $N \not\le M$. Then $[G:M] = |N|$.

1. $MN$ is a subgroup because $N$ is normal, and it contains $M$ and $N$; since $N \not\le M$, $MN \ne M$, so $MN = G$ by the maximality of $M$.
2. $M \cap N$ is normalised by $M$, since $M$ normalises both $M$ and $N$.
3. $M \cap N$ is normalised by $N$, since $M \cap N$ is a subgroup of $N$, and a group normalises each of its subgroups.
4. Every element of $G = MN$ is a product $mn$, so by steps 2 and 3, $M \cap N$ is normal in $G$.
5. $M \cap N$ is contained in $N$ and is not $N$, because $N \not\le M$; by the minimality of $N$, $M \cap N = 1$.
6. By the product formula, $|G| = |M||N| / |M \cap N| = |M||N|$, so $[G:M] = |N|$.

<details>
<summary>Solution</summary>

**Answer.** Step 3.

A group does not in general normalise each of its subgroups: $N$ normalises a subgroup $D \le N$ exactly when $D$ is normal in $N$. The step is right when $N$ is abelian, since then conjugation by elements of $N$ fixes every element of $N$; that is the hypothesis of the true theorem [[grp.solvable.maximal-subgroup-complements-minimal-normal]].

The claim is false: take $G = S_5$, $N = A_5$ (a minimal normal subgroup of $S_5$) and $M = S_4$, the stabiliser of the point $5$, maximal of index $5$. Then $M \cap N = A_4$, which is not normal in $A_5$, and $[G:M] = 5 \ne 60 = |N|$. The other steps are correct for any finite group: steps 1, 2 and 6 use no property of $N$ beyond normality, and steps 4 and 5 are correct consequences of the steps before them.

**Techniques.** [[tech.drop-a-hypothesis]]. Running the proof of the complement theorem without "abelian" locates the one step that used it.

**Where else.** [[grp.solvable.false-complement-theorem-without-abelian]]; [[grp.solvable.false-minimal-normal-subgroup-is-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Put the lines in order to prove: *a non-trivial finite solvable group $G$ has a normal subgroup of prime index.* Two lines do not belong.

- A. The simple group $G/M$ is a quotient of the solvable group $G$, so it is a simple solvable group.
- B. Since $G$ is non-trivial and finite, among the proper normal subgroups of $G$ (of which $1$ is one) choose one, $M$, of largest order.
- C. A simple solvable group is cyclic of prime order, so $[G:M] = |G/M|$ is a prime.
- D. Since $G$ is solvable, $G' \ne G$, and so $G'$ is a maximal normal subgroup of $G$.
- E. So $G/M$, which is non-trivial because $M \ne G$, has no normal subgroups other than the trivial one and itself: $G/M$ is simple.
- F. By the correspondence theorem a normal subgroup of $G/M$ other than the trivial one and $G/M$ would be $L/M$ with $L \trianglelefteq G$ and $M < L < G$, a proper normal subgroup of $G$ of order larger than $|M|$; there is none.
- G. By Cauchy's theorem $G$ has an element of prime order $p$, and the subgroup it generates has index $|G|/p$.

<details>
<summary>Solution</summary>

**Answer.** B, F, E, A, C. Lines D and G do not belong.

The order is forced. B introduces $M$, which every other line uses, so it comes first. F uses that $M$ has largest order among proper normal subgroups, which is B. E begins "So" and draws its conclusion from F. A starts from "the simple group $G/M$", which is E's conclusion. C starts from a simple solvable group, which is A's conclusion, and finishes the proof.

D is false: $G'$ need not be a maximal normal subgroup. In $C_6$, $G' = 1$ lies inside the normal subgroup $\lbrace 0, 2, 4 \rbrace$. G is true, but a cyclic subgroup of prime order has index $|G|/p$, which need not be prime and need not belong to a normal subgroup; it plays no part in the proof.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]], [[tech.choose-an-extremal-object]].

**Where else.** [[grp.solvable.maximal-normal-prime-index]]; [[grp.solvable.solvable-radical]], where a largest object of a kind is chosen in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** In this proof that a maximal subgroup $M$ of a finite solvable group $G$ has prime power index, one step is missing. Supply it, with its reason.

*By strong induction on $|G|$. Let $N$ be a minimal normal subgroup of $G$; it is an elementary abelian $p$-group.*

*If $N \not\le M$, then $M$ is a complement of $N$, and $[G:M] = |N|$ is a power of $p$.*

*If $N \le M$, then* [missing step]. *As $G/N$ is solvable and $|G/N| < |G|$, the induction hypothesis says that $[G/N : M/N]$ is a prime power. Finally $[G:M] = [G/N : M/N]$.*

<details>
<summary>Solution</summary>

**Missing step.** "$M/N$ is a maximal subgroup of $G/N$."

**Reason.** By the correspondence theorem ([[grp.homs.correspondence]]), the subgroups of $G/N$ are the groups $L/N$ with $N \le L \le G$, and $L_1/N \le L_2/N$ exactly when $L_1 \le L_2$. A subgroup strictly between $M/N$ and $G/N$ would be $L/N$ with $M < L < G$, contradicting the maximality of $M$; and $M/N \ne G/N$ because $M \ne G$. Without this step the induction hypothesis, which is about maximal subgroups, cannot be applied to $M/N$.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.induct-on-the-order]].

**Where else.** [[grp.solvable.maximal-subgroup-prime-power-index.proof-induct-through-a-minimal-normal-subgroup]]; [[grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series]], which lifts a series from $G/N$ in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.09 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 9.** Let $G$ be a finite solvable group and $M$ a maximal subgroup of $G$ that contains no non-trivial normal subgroup of $G$. Prove:

(a) $G$ has a minimal normal subgroup $N$ with $G = MN$ and $M \cap N = 1$;
(b) $C_G(N) = N$;
(c) $N$ is the only minimal normal subgroup of $G$.

Check (a)–(c) for $S_4$ with $M$ a point stabiliser.

<details>
<summary>Solution</summary>

(a) $M \ne G$, so $G \ne 1$ and $G$ has a minimal normal subgroup $N$, elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]]). $N \not\le M$, since $N$ is a non-trivial normal subgroup of $G$. By [[grp.solvable.maximal-subgroup-complements-minimal-normal]], $G = MN$ and $M \cap N = 1$.

(b) Let $C = C_G(N)$. It is normal in $G$: $gCg^{-1}$ is the centraliser of $gNg^{-1} = N$. Since $N$ is abelian, $N \le C$. Dedekind's law ([[grp.cosets.dedekind-law]]) with $N \le C$ and $G = NM$ gives

$$C = C \cap NM = N(C \cap M).$$

The subgroup $C \cap M$ is normalised by $M$, because $M$ normalises $C$ (which is normal) and $M$. It is normalised by $N$, because each $x \in C \cap M$ commutes with every $n \in N$, so $nxn^{-1} = x$. So it is normalised by $NM = G$: it is a normal subgroup of $G$ inside $M$, hence trivial by hypothesis. So $C = N \cdot 1 = N$.

(c) Let $N_2$ be a minimal normal subgroup with $N_2 \ne N$. Then $N \cap N_2$ is a normal subgroup of $G$ inside $N$; if it were $N$, then $N \le N_2$ and minimality of $N_2$ would give $N = N_2$. So $N \cap N_2 = 1$. For $x \in N$ and $y \in N_2$, $[x,y] = (xyx^{-1})y^{-1} \in N_2$ and $[x,y] = x(yx^{-1}y^{-1}) \in N$, so $[x,y] \in N \cap N_2 = 1$: $x$ and $y$ commute. So $N_2 \le C_G(N) = N$, and $N_2$, a non-trivial normal subgroup inside $N$, equals $N$. This contradicts $N_2 \ne N$.

*In $S_4$.* The point stabiliser $S_3$ has core $1$: its conjugates are the four point stabilisers, and only $e$ fixes every point. Then $N = V_4$, $S_3 \cap V_4 = 1$ and $S_3 V_4 = S_4$ (the pair at the start of this lesson), $C_{S_4}(V_4) = V_4$ and $V_4$ is the only minimal normal subgroup ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]). The same holds for the affine group of order $42$ with $M = G_0$ and $N = T$.

**Techniques.** [[tech.supplement-a-maximal-subgroup]], [[tech.apply-dedekind-modular-law]], [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** [[grp.solvable.maximal-subgroup-prime-power-index.proof-pass-to-the-core]]; Exercise 15; [[grp.nilpotent.fitting-subgroup]], which in a finite solvable group contains its own centraliser.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** (a) A finite solvable group $G$ acts transitively and primitively on a finite set $X$ with $|X| \ge 2$. Prove that $|X|$ is a power of a prime.

(b) Deduce that $S_6$ and $A_6$ are not solvable, without using the simplicity of any alternating group.

(c) Why does the same argument say nothing about $S_5$?

<details>
<summary>Solution</summary>

(a) Fix $x \in X$. Since the action is transitive and $|X| \ge 2$, some element moves $x$, so the stabiliser $G_x$ is a proper subgroup. A transitive action is primitive exactly when the point stabilisers are maximal subgroups ([[grp.permutations.primitive-iff-stabiliser-maximal]]), so $G_x$ is maximal. By the orbit-stabiliser theorem ([[grp.actions.orbit-stabiliser]]), $|X| = [G : G_x]$, which is a prime power by [[grp.solvable.maximal-subgroup-prime-power-index]].

(b) $S_6$ and $A_6$ act on $\lbrace 1, \dots, 6 \rbrace$ $2$-transitively: $S_6$ can send any ordered pair of distinct points to any other, and so can $A_6$, since if $\sigma \in S_6$ does it and is odd, then $\sigma \circ (a\,b)$, with $a, b$ two points outside the first pair, does it and is even. A $2$-transitive action is primitive ([[grp.permutations.two-transitive-is-primitive]]). The degree $6 = 2 \cdot 3$ is not a prime power, so by (a) neither group is solvable. The same argument works for $S_n$ and $A_n$ whenever $n \ge 4$ is not a prime power ($n = 6, 10, 12, 14, 15, \dots$).

(c) $5$ is a prime, so (a) gives no contradiction. Indeed there is a solvable group acting primitively on $5$ points: the affine group $x \mapsto ax + b$ of $\mathbb{F}_5$, of order $20$, transitive of prime degree. The degree alone cannot decide the solvability of $S_5$; that needs the simplicity of $A_5$ or the commutator argument of [[grp.solvable.sn-not-solvable]].

**Techniques.** None from the registry. Part (a) combines two statements directly: primitive means stabilisers are maximal, and the index of a stabiliser is the size of the orbit.

**Where else.** [[grp.solvable.sn-not-solvable]], which proves the non-solvability of $S_n$ for all $n \ge 5$; Exercise 15, which finds the structure of a solvable primitive group.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find a finite solvable group with a minimal normal subgroup of order $8$.

<details>
<summary>Solution</summary>

**Answer.** Let $V = \mathbb{F}_2^3$ with basis $e_1, e_2, e_3$, and let $C$ be the linear map with $C e_1 = e_2$, $C e_2 = e_3$, $C e_3 = e_1 + e_2$. Let $G$ be the group of maps $v \mapsto C^k v + b$ of $V$, with $0 \le k \le 6$ and $b \in V$, of order $56$; the minimal normal subgroup is the group $T$ of translations $v \mapsto v + b$, of order $8$.

*$C$ permutes the seven non-zero vectors in a single cycle:*

$$e_1 \mapsto e_2 \mapsto e_3 \mapsto e_1 + e_2 \mapsto e_2 + e_3 \mapsto e_1 + e_2 + e_3 \mapsto e_1 + e_3 \mapsto e_1 .$$

(Each arrow applies $C$ linearly; for instance $C(e_1 + e_2 + e_3) = e_2 + e_3 + e_1 + e_2 = e_1 + e_3$.) So $C$ is invertible, $C^7 = I$, and $C^k \ne I$ for $0 < k < 7$.

*$G$ is a group.* The composite of $v \mapsto C^j v + c$ and then $v \mapsto C^k v + b$ is $v \mapsto C^{k+j} v + (C^k c + b)$, and the inverse of $v \mapsto C^k v + b$ is $v \mapsto C^{-k} v - C^{-k} b$. The map sending $v \mapsto C^k v + b$ to $C^k$ is a homomorphism onto the cyclic group $\langle C \rangle$ of order $7$, with kernel $T$. So $|G| = 7 \cdot 8 = 56$, $T \trianglelefteq G$, and $G$ is solvable: $T$ is abelian and $G/T \cong C_7$.

*$T$ is minimal normal.* Conjugating the translation by $c$ by the map $v \mapsto C^k v + b$ gives the translation by $C^k c$, as in Case 2 of the pair. So a normal subgroup of $G$ inside $T$ is a set of translations $\lbrace v \mapsto v + c : c \in W \rbrace$ with $W$ a subgroup of $V$ and $C W = W$ ([[grp.solvable.minimal-normal-irreducible-action]]). The non-zero vectors of $W$ form a set that $C$ maps to itself, so a union of cycles of $C$ on non-zero vectors; there is only one cycle, of length $7$. So $W$ is $0$ or $V$.

Any group of invertible linear maps of $\mathbb{F}_2^3$ with no invariant subspace other than $0$ and $\mathbb{F}_2^3$ can replace $\langle C \rangle$ and still make $T$ minimal normal; with all of $GL_3(\mathbb{F}_2)$ the result has order $8 \cdot 168$ and is not solvable, since it has $GL_3(\mathbb{F}_2)$ as a quotient.

**Techniques.** [[tech.realise-inside-a-concrete-group]], [[tech.build-a-semidirect-product]], [[tech.do-linear-algebra-over-fp]].

**Where else.** The pair of this lesson, Case 2 (dimension $1$ over $\mathbb{F}_7$); [[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]] (dimension $2$ over $\mathbb{F}_2$); [[grp.solvable.false-prime-power-indices-imply-solvable]], where $GL_3(\mathbb{F}_2)$ acts on the same space.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** Find all chief series, and the chief factors, of (a) $S_4$, (b) the affine group $G$ of $\mathbb{F}_7$ (order $42$), (c) $SL_2(\mathbb{F}_3)$ (order $24$).

<details>
<summary>Solution</summary>

**Answer.** (a) One chief series, $S_4 > A_4 > V_4 > 1$; factors $C_2$, $C_3$, $C_2 \times C_2$. (b) Two, $G > G_{21} > T > 1$ and $G > G_{14} > T > 1$, where $G_{21}$ and $G_{14}$ are the normal subgroups of orders $21$ and $14$; factors $C_2, C_3, C_7$ in either order at the top. (c) One, $SL_2(\mathbb{F}_3) > Q_8 > \lbrace \pm I \rbrace > 1$; factors $C_3$, $C_2 \times C_2$, $C_2$. Every factor is elementary abelian, as [[grp.solvable.chief-factors-elementary-abelian]] requires.

A chief series is a maximal chain in the set of normal subgroups ordered by inclusion, so it is enough to list the normal subgroups.

(a) The normal subgroups of $S_4$ are $1, V_4, A_4, S_4$ ([[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]), a chain. $A_4/V_4$ has order $3$, and $S_4/A_4$ order $2$.

(b) Let $N \trianglelefteq G$. $N \cap T$ is normal in $G$ and inside $T$, of prime order, so it is $1$ or $T$. If $N \cap T = 1$, then for $x \in N$ and $t \in T$ the commutator $[x,t]$ lies in $N$ and in $T$, both normal, so it is trivial: $N \le C_G(T)$. An element $x \mapsto ax + b$ commutes with $t_1$ only if $a = 1$ (conjugation sends $t_1$ to $t_a$), so $C_G(T) = T$, and $N \le T$, $N = 1$. If $T \le N$, then $N$ corresponds to a subgroup of $G/T \cong C_6$, of order $1, 2, 3$ or $6$, so $|N| \in \lbrace 7, 14, 21, 42 \rbrace$, one of each. So the normal subgroups are $1, T, G_{14}, G_{21}, G$, ordered as two chains from $T$ up to $G$.

(c) Write $Z = \lbrace \pm I \rbrace$. In $SL_2(\mathbb{F}_3)$ there is one element of order $2$, namely $-I$, eight of order $3$, six of order $4$ and eight of order $6$ (the script counts them; Exercise 16 explains the involution). The elements of order $1, 2, 4$ form the unique Sylow $2$-subgroup, a copy of $Q_8$, normal with quotient of order $3$ ([[grp.solvable.eg-sl2-f3-from-q8-and-c3]]). Let $N \trianglelefteq SL_2(\mathbb{F}_3)$. If $N$ has no element of order $3$, then $|N|$ is a power of $2$ and $N \le Q_8$; the subgroups of $Q_8$ are $1$, $Z$, three cyclic groups of order $4$ and $Q_8$, and a cyclic group of order $4$ is not normal: with $i = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and $c = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $c\,i\,c^{-1} = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, which is not $\pm I$ or $\pm i$. If $N$ has an element of order $3$, then $NQ_8$ strictly contains $Q_8$, which has prime index $3$, so $NQ_8 = SL_2(\mathbb{F}_3)$ and $|N| = 3\,|N \cap Q_8|$; $N \cap Q_8$ is normal, so it is $1$, $Z$ or $Q_8$. In the first two cases $N$ has order $3$ or $6$; in both, its subgroup of order $3$ is unique in $N$, hence characteristic in $N$, hence normal in $SL_2(\mathbb{F}_3)$ ([[grp.homs.characteristic-subgroup]]), and then it would be the only subgroup of order $3$, while there are eight elements of order $3$, forming four subgroups. So $N \cap Q_8 = Q_8$ and $N = SL_2(\mathbb{F}_3)$. The normal subgroups are $1 < Z < Q_8 < SL_2(\mathbb{F}_3)$, a chain. $Q_8/Z$ has order $4$ and every element squares into $Z$ ($i^2 = -I$, and so on), so it is $C_2 \times C_2$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]], [[tech.lift-from-a-quotient]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** [[grp.series.chief-series]]; [[grp.solvable.chief-factors-elementary-abelian]]; Exercise 16, on the same group.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.13 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 13.** Let $G$ be a finite solvable group. True or false?

(a) A maximal subgroup of $G$ that is normal has prime index.
(b) A maximal subgroup of $G$ of prime index is normal.
(c) If $M$ is a maximal subgroup with $[G:M] = p^k$, then $M$ contains a Sylow $q$-subgroup of $G$ for every prime $q \ne p$.
(d) If $M_1$ and $M_2$ are maximal subgroups whose indices are coprime, then $G = M_1 M_2$.
(e) Every maximal subgroup of $G$ contains $G'$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True. (e) False.

(a) If $M$ is normal and maximal, then by the correspondence theorem $G/M$ has no subgroups other than the trivial one and itself. Take $x \in G/M$ not the identity: $\langle x \rangle$ is all of $G/M$, so $G/M$ is cyclic, of some order $n > 1$; a cyclic group of order $n$ has a subgroup of each order dividing $n$, so $n$ has no divisors other than $1$ and $n$, and $n$ is prime. This needs neither solvability nor finiteness of $G$ (an infinite cyclic group has the proper subgroup generated by the square of a generator).

(b) $S_3$ and $M = \langle (1\,2) \rangle$, of index $3$, maximal because $3$ is prime; it is not normal, since $(1\,3)(1\,2)(1\,3)^{-1} = (3\,2)$.

(c) $|M| = |G|/p^k$, so the power of $q$ dividing $|M|$ is the same as the power of $q$ dividing $|G|$. A Sylow $q$-subgroup of $M$ therefore has the order of a Sylow $q$-subgroup of $G$, and it is one.

(d) Let $a = [G:M_1]$ and $b = [G:M_2]$, coprime. The index $[G : M_1 \cap M_2] = [G:M_1][M_1 : M_1 \cap M_2]$ is divisible by $a$, and likewise by $b$, so by $ab$. By the product formula,

$$|M_1 M_2| = \frac{|M_1||M_2|}{|M_1 \cap M_2|} = \frac{(|G|/a)(|G|/b)}{|G|/[G:M_1 \cap M_2]} = |G| \cdot \frac{[G : M_1 \cap M_2]}{ab} \ \ge\ |G| .$$

So the set $M_1 M_2$ is all of $G$. Solvability is not used. In $S_4$: $A_4 \cdot S_3 = S_4$ (indices $2$ and $4$ are not coprime, but it holds anyway) and $D_4 \cdot S_3 = S_4$ (indices $3$ and $4$).

(e) $S_4' = A_4$, and the point stabiliser $S_3$, of order $6$, does not contain $A_4$, of order $12$. In general a maximal subgroup $M$ contains $G'$ exactly when it is normal: if $G' \le M$ then $M$ is normal, since every subgroup containing $G'$ is ([[grp.solvable.abelian-quotient-criterion]]); conversely if $M$ is normal, $G/M$ has prime order by (a), so it is abelian and $G' \le M$.

**Techniques.** [[tech.search-the-small-groups-first]] for (b) and (e); [[tech.bound-the-index-of-an-intersection]] for (d).

**Where else.** [[grp.cosets.prime-index-maximal]]; [[grp.solvable.hall-existence]], where (c) and (d) reappear: a maximal subgroup of index $p^k$ contains a Hall $p'$-subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** For a prime $p$, let $G_p$ be the group of affine maps $x \mapsto ax + b$ of $\mathbb{F}_p$ (with $a \ne 0$), of order $p(p-1)$. Find all maximal subgroups of $G_p$ for $p = 3, 5, 7$, tabulate their number and indices, state a conjecture for every odd prime $p$, and prove it.

<details>
<summary>Solution</summary>

*Data.* Writing $T$ for the translations:

| $p$ | maximal subgroups containing $T$ (indices) | not containing $T$ | total |
|---|---|---|---|
| $3$ | one of index $2$ | three of index $3$ | $4$ |
| $5$ | one of index $2$ | five of index $5$ | $6$ |
| $7$ | one of index $2$, one of index $3$ | seven of index $7$ | $9$ |

*Conjecture.* For an odd prime $p$, the maximal subgroups of $G_p$ are: the $p$ point stabilisers $G_c = \lbrace x \mapsto a(x - c) + c \rbrace$, each cyclic of order $p - 1$ and index $p$; and, for each prime $q$ dividing $p - 1$, one normal subgroup $\lbrace x \mapsto ax + b : a^{(p-1)/q} = 1 \rbrace$ of index $q$. So there are $p + \omega(p-1)$ of them, where $\omega(n)$ is the number of distinct prime factors of $n$. Every index is a prime.

*Proof.* $T$ is normal (the kernel of $x \mapsto ax + b \;\mapsto\; a$), of prime order $p$, so it is an abelian minimal normal subgroup.

*Containing $T$.* By the correspondence theorem these maximal subgroups correspond to the maximal subgroups of $G_p/T \cong \mathbb{F}_p^\times$, a cyclic group of order $p - 1$ ([[grp.foundations.primitive-root-mod-p]]). In a cyclic group of order $n$ there is one subgroup of each order dividing $n$, and the maximal ones are those of order $n/q$ for the primes $q$ dividing $n$. Their preimages are the subgroups described, normal because they contain $T$ and $G_p/T$ is abelian, of index $q$.

*Not containing $T$.* By [[grp.solvable.maximal-subgroup-complements-minimal-normal]] such an $M$ is a complement of $T$, so $M \cong G_p/T$ is cyclic of order $p - 1$. A generator $g : x \mapsto ax + b$ of $M$ has $a$ of order $p - 1 > 1$, so $a \ne 1$, and $g$ fixes $c = b(1 - a)^{-1}$; so $M \le G_c$, and $M = G_c$ since both have order $p - 1$. Conversely each $G_c$ has prime index $p$ and is maximal. The $G_c$ are distinct: a map fixing two points $c \ne d$ has $a(c - d) = c - d$, so $a = 1$ and then $b = 0$; so $G_c \cap G_d = 1$, while $|G_c| = p - 1 \ge 2$.

*What else a reader might find.* All the indices are primes. That is consistent with lesson 9: $G_p > T > 1$ is a series of normal subgroups with cyclic factors, so $G_p$ is supersolvable, and maximal subgroups of finite supersolvable groups have prime index ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]). The point stabilisers are all conjugate, by translations. For $p = 2$ the conjecture fails as stated: $G_2 = T$ has order $2$, its two point stabilisers coincide (both trivial), and it has one maximal subgroup, not $2 + 0$. The script checks the count for $p = 3, 5, 7, 11, 13$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.supplement-a-maximal-subgroup]], [[tech.lift-from-a-quotient]].

**Where else.** [[grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42]]; [[grp.solvable.eg-hall-subgroups-of-affine-group-of-order-42]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a finite solvable group acting faithfully and primitively on a finite set $X$ with $|X| \ge 2$. Fix $x \in X$ and let $M = G_x$.

(a) Prove that $G$ has a unique minimal normal subgroup $N$, that $N$ is an elementary abelian $p$-group, and that $N$ acts regularly on $X$ (transitively, with every stabiliser $N \cap G_y$ trivial).
(b) Identify $X$ with $N$ by $n \mapsto n \cdot x$. Show that under this identification each element of $G$ acts by a map $v \mapsto c(v) + b$, where $c$ is an invertible $\mathbb{F}_p$-linear map of $N$ and $b \in N$ (sums written in $N$ regarded as a vector space). So $G$ is isomorphic to a group of affine maps of $\mathbb{F}_p^d$ containing all translations, whose stabiliser of $0$ acts on $\mathbb{F}_p^d$ with no invariant subspace other than $0$ and the whole space.
(c) Conversely, let $V$ be a finite vector space over $\mathbb{F}_p$, $V \ne 0$, and $H$ a group of invertible linear maps of $V$ with no invariant subspace other than $0$ and $V$. Prove that the group of maps $v \mapsto h(v) + b$ ($h \in H$, $b \in V$) acts primitively on $V$.

<details>
<summary>Solution</summary>

(a) The kernel of the action is the intersection of the point stabilisers, $\bigcap_{g} G_{g \cdot x} = \bigcap_g gMg^{-1}$, the core of $M$ ([[grp.actions.kernel-is-intersection-of-stabilisers]]); the action is faithful, so the core is $1$. The action is transitive with $|X| \ge 2$ and primitive, so $M$ is a maximal subgroup ([[grp.permutations.primitive-iff-stabiliser-maximal]]). By Exercise 9, $G$ has a unique minimal normal subgroup $N$, elementary abelian, with $G = MN$, $M \cap N = 1$ and $C_G(N) = N$. For $y = g \cdot x$, $N \cap G_y = N \cap gMg^{-1} = g(N \cap M)g^{-1} = 1$, using $gNg^{-1} = N$. So $N$ acts with trivial stabilisers, its orbit through $x$ has $|N|$ points, and $|N| = [G:M] = |X|$ (complement theorem and orbit-stabiliser). So $N$ is transitive, and the action of $N$ is regular.

(b) Let $\phi : N \to X$, $\phi(n) = n \cdot x$; it is a bijection because $N$ acts regularly. Write the group $N$ additively, as a vector space over $\mathbb{F}_p$. For $n' \in N$: $n' \cdot \phi(n) = (n'n) \cdot x = \phi(n'n)$, so $n'$ acts as the translation $v \mapsto v + n'$. For $m \in M$: $m \cdot \phi(n) = (mn) \cdot x = (mnm^{-1}) \cdot (m \cdot x) = (mnm^{-1}) \cdot x = \phi(c_m(n))$, where $c_m(n) = mnm^{-1}$ is linear ([[grp.solvable.minimal-normal-irreducible-action]]). Every $g \in G$ is $g = n'm$ with $n' \in N$, $m \in M$, so $g$ acts as $v \mapsto c_m(v) + n'$. The map from $G$ to the affine maps of $N$ is a homomorphism (it comes from the action) and is injective (the action is faithful); its image contains every translation. The stabiliser of $0 = \phi(e)$ corresponds to $M$, acting by the maps $c_m$. A subspace kept by all $c_m$, $m \in M$, is kept by all $c_g$, $g \in G$, since $c_{n'm} = c_{n'} \circ c_m = c_m$ ($N$ is abelian); so it is $0$ or $N$, by the minimality of $N$.

(c) Let $A$ be the group of maps $v \mapsto h(v) + b$ and $T \le A$ its translations; $T$ is normal in $A$, and $A = TH$ with $T \cap H = 1$. $A$ is transitive on $V$, through $T$. The stabiliser of $0$ is $H$, since $h(0) + b = 0$ forces $b = 0$. Let $L$ be a subgroup with $H \le L \le A$. By Dedekind's law ([[grp.cosets.dedekind-law]]), $L = L \cap TH = (L \cap T)H$. Let $W = \lbrace b \in V : (v \mapsto v + b) \in L \rbrace$, so $L \cap T$ is the group of translations by elements of $W$; $W$ is a subgroup of $V$, so a subspace. For $h \in H$ and $b \in W$, the conjugate $h \circ (v \mapsto v + b) \circ h^{-1}$ is $v \mapsto v + h(b)$ (it sends $v$ to $h(h^{-1}(v) + b) = v + h(b)$) and lies in $L$; so $h(W) \subseteq W$. By hypothesis $W$ is $0$ or $V$, so $L$ is $H$ or $TH = A$. Hence $H$ is a maximal subgroup, and the transitive action of $A$ is primitive ([[grp.permutations.primitive-iff-stabiliser-maximal]]).

*Examples.* $S_4$ on $4$ points is $\mathbb{F}_2^2$ extended by $GL_2(\mathbb{F}_2)$; $A_4$ is $\mathbb{F}_2^2$ extended by the subgroup of order $3$; the affine groups of $\mathbb{F}_p$ are $\mathbb{F}_p$ extended by a subgroup of $\mathbb{F}_p^\times$, which is irreducible because a line has no other subspaces.

**Techniques.** [[tech.apply-dedekind-modular-law]], [[tech.do-linear-algebra-over-fp]], [[tech.supplement-a-maximal-subgroup]].

**Where else.** Exercise 9; [[grp.solvable.minimal-normal-irreducible-action]]; [[grp.permutations.normal-subgroup-of-primitive-group]], which says that a non-trivial normal subgroup of a primitive group is transitive.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.16 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 16.** Find all maximal subgroups of $SL_2(\mathbb{F}_3)$, with their indices.

<details>
<summary>Solution</summary>

**Answer.** The subgroup $Q_8$ of elements of order dividing $4$ (index $3$, normal) and the four cyclic subgroups $\langle -g \rangle$ of order $6$, one for each subgroup $\langle g \rangle$ of order $3$ (index $4$). Five in all.

*One involution.* If $A \in SL_2(\mathbb{F}_3)$ has $A^2 = I$ and $A \ne \pm I$, then $A$ is diagonalisable with eigenvalues $1$ and $-1$ (its minimal polynomial divides $t^2 - 1 = (t-1)(t+1)$ and is neither factor alone), so $\det A = -1$, a contradiction. So $-I$ is the only element of order $2$. Sorting all $24$ elements by order gives one of order $1$, one of order $2$, eight of order $3$, six of order $4$ and eight of order $6$ (if $g$ has order $3$, then $-g$ has order $6$, since $-I$ is central).

*$Z = \lbrace \pm I \rbrace$ lies in every maximal subgroup.* By [[grp.solvable.minimal-normal-elementary-abelian]] a minimal normal subgroup of the solvable group $SL_2(\mathbb{F}_3)$ is elementary abelian. A $2$-group of that kind consists of $I$ and elements of order $2$, so it is $Z$. A $3$-group of that kind would be a normal subgroup of order $3$ or $9$; $9$ does not divide $24$, and a normal subgroup of order $3$ would be a normal Sylow $3$-subgroup, hence the only one, while there are four ([[grp.sylow.normal-iff-unique]]). So $Z$ is the only minimal normal subgroup. A maximal subgroup $M$ not containing $Z$ would be a complement of $Z$ ([[grp.solvable.maximal-subgroup-complements-minimal-normal]]), of order $12$, with $M \cap Z = 1$; but $|M|$ is even, so $M$ contains an element of order $2$ ([[grp.actions.cauchy]]), which is $-I \in Z$. So every maximal subgroup contains $Z$.

*There is no subgroup of order $12$.* Such an $H$ has index $2$, so it is normal, $SL_2(\mathbb{F}_3)/H$ has order $2$, and $H$ contains $g^2$ for every $g$. Every element $g$ of order $3$ is a square, $g = (g^2)^2$, so $H$ contains the eight elements of order $3$. It contains $-I = i^2$, where $i$ is any element of order $4$. So it contains the eight products $-g$ with $g$ of order $3$, which have order $6$. With $I$ that is $1 + 1 + 8 + 8 = 18 > 12$ elements, a contradiction.

*The list.* A maximal subgroup contains $Z$ and has order $2$, $4$, $6$, $8$ or $12$; order $12$ is impossible. $Q_8$, the unique Sylow $2$-subgroup, has prime index $3$ and is maximal. A subgroup of order $6$ containing $Z$ contains an element $g$ of order $3$ and $-I$, so it is $\langle -g \rangle$, cyclic; its only possible overgroups have order $12$ or $24$, so it is maximal; there are four, one for each of the four subgroups of order $3$. Subgroups of order $2$ or $4$ lie in $Q_8$, which contains every element of order $1$, $2$ or $4$.

*Comparison.* Modulo $Z$ the list becomes the maximal subgroups of $SL_2(\mathbb{F}_3)/Z$, a group of order $12$: one of index $3$ and four of index $4$, exactly as for $A_4$ ([[grp.solvable.false-maximal-subgroup-has-prime-index]]). The indices $3$ and $4$ are the orders of the chief factors $SL_2(\mathbb{F}_3)/Q_8$ and $Q_8/Z$; the chief factor $Z$ of order $2$ is the index of no maximal subgroup, because $Z$ lies in all of them.

**Techniques.** [[tech.count-elements-by-order]], [[tech.supplement-a-maximal-subgroup]], [[tech.lift-from-a-quotient]].

**Where else.** Exercise 12, part (c); Exercise 18; [[grp.solvable.eg-sl2-f3-from-q8-and-c3]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $G$ be a finite group and $N$ a minimal normal subgroup of $G$ that is an elementary abelian $p$-group.

(a) Let $P$ be a normal $p$-subgroup of $G$. Prove that every element of $P$ commutes with every element of $N$.
(b) Deduce that every minimal normal subgroup of a finite $p$-group has order $p$ and lies in the centre.
(c) Deduce that if $|N| \ge p^2$, then $[G : C_G(N)]$ is divisible by some prime other than $p$.

<details>
<summary>Solution</summary>

(a) $P$ acts on the set $N$ by conjugation, $y \mapsto gyg^{-1}$ for $g \in P$, since $N$ is normal. Let $F = \lbrace y \in N : gyg^{-1} = y \text{ for all } g \in P \rbrace$, the set of fixed points. $P$ is a $p$-group, so every orbit that is not a single point has size divisible by $p$, and $|F| \equiv |N| \equiv 0 \pmod p$ ([[grp.actions.fixed-point-congruence]]). As $e \in F$, $|F| \ge p$, so $F \ne 1$. $F$ is a subgroup of $N$ (if $y, z$ are fixed by conjugation by $g$, so are $yz$ and $y^{-1}$). $F$ is normal in $G$: for $h \in G$, $y \in F$ and $g \in P$, write $g = h g' h^{-1}$ with $g' = h^{-1} g h \in P$ ($P$ is normal); then $g (hyh^{-1}) g^{-1} = h g' y g'^{-1} h^{-1} = hyh^{-1}$. So $hFh^{-1} \subseteq F$. By the minimality of $N$, $F = N$: every element of $P$ commutes with every element of $N$.

(b) Let $G$ be a finite $p$-group and $N$ a minimal normal subgroup. $G$ is solvable ([[grp.solvable.p-groups-solvable]]), so $N$ is elementary abelian, and it is a $p$-group. Apply (a) with $P = G$: $G$ centralises $N$, so $N \le Z(G)$. Then every subgroup of $N$ is normal in $G$ (conjugation fixes it pointwise), so $N$ has no subgroups other than $1$ and $N$, and $|N| = p$.

(c) Suppose $[G : C_G(N)]$ is a power of $p$. The argument of (a) applies with the $p$-group $\bar G = G/C_G(N)$ acting on $N$ by $gC_G(N) \cdot y = gyg^{-1}$ (well defined, since each element of $C_G(N)$ acts as the identity): the fixed points form a non-trivial subgroup of $N$, normal in $G$ (now every element of $G$ fixes it pointwise), so it is $N$. So every element of $G$ acts on $N$ as the identity, $N \le Z(G)$, every subgroup of $N$ is normal in $G$, and $|N| = p$, contradicting $|N| \ge p^2$.

*Example.* In $A_4$, $N = V_4$ has order $4$ and $[A_4 : C_{A_4}(V_4)] = [A_4 : V_4] = 3$.

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.actions.fixed-vector]]; [[grp.pgroups.normal-meets-centre]], the same fixed-point count applied to conjugation on a normal subgroup of a $p$-group; [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]], whose smallest-witness argument this exercise sharpens.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.minimal-normal-and-maximal-subgroups.18 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 18.** Let $N$ be a minimal normal subgroup of a finite solvable group $G$. Prove that exactly one of the following holds: $N$ lies in every maximal subgroup of $G$; or $N$ has a complement in $G$, which can be chosen to be a maximal subgroup. Decide which holds for $N = \lbrace \pm 1 \rbrace$ in $Q_8$ and for $N = V_4$ in $S_4$.

<details>
<summary>Solution</summary>

*At least one.* If some maximal subgroup $M$ does not contain $N$, then $M$ is a complement of $N$ by [[grp.solvable.maximal-subgroup-complements-minimal-normal]], since $N$ is abelian ([[grp.solvable.minimal-normal-elementary-abelian]]). Otherwise $N$ lies in every maximal subgroup.

*Not both.* Suppose $N$ lies in every maximal subgroup and $H$ is a complement of $N$. Then $H \ne G$, since $H \cap N = 1 \ne N$. In the finite group $G$ the proper subgroup $H$ lies in some maximal subgroup $M$; then $N \le M$ and $H \le M$, so $G = NH \le M$, a contradiction.

*$Q_8$.* $N = \lbrace \pm 1 \rbrace$ is the only minimal normal subgroup (Exercise 1). The maximal subgroups are $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, of index $2$, and each contains $i^2 = j^2 = k^2 = -1$. So the first alternative holds, and $N$ has no complement; directly, a complement would have order $4$, but every non-trivial subgroup of $Q_8$ contains $-1$, the only element of order $2$.

*$S_4$.* $V_4$ does not lie in the point stabiliser $S_3$, which is a maximal complement of $V_4$ (the pair at the start of this lesson). So the second alternative holds.

**Techniques.** [[tech.supplement-a-maximal-subgroup]].

**Where else.** [[grp.nilpotent.frattini-subgroup]], the intersection of all maximal subgroups, which is where the first alternative puts $N$; [[grp.solvable.false-normal-subgroup-has-complement]].

</details>

## Techniques in this lesson

**[[tech.take-a-minimal-normal-subgroup]]: choose a minimal normal subgroup $N$; in a finite solvable group it is elementary abelian; induct on $G/N$ and handle $N$ by hand.** This lesson proves the parenthesis. Used in Proof A of the index theorem, in the theorem on normal $p$-subgroups, and in Exercises 9, 12 and 16. Where else: [[grp.solvable.hall-existence]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup of a normal subgroup defined without choices is normal in the whole group.** Used in Proof A of the theorem on abelian minimal normal subgroups ($\Omega$), in Proof A of the anchor ($N'$), in part 3 of the theorem on normal $p$-subgroups, and in Exercises 4 and 12. Where else: [[grp.solvable.closure-properties]] (the example of $S_4$); [[grp.sylow.frattini-argument]].

**[[tech.do-linear-algebra-over-fp]]: an elementary abelian $p$-group is a vector space over $\mathbb{F}_p$.** Used in the theorem on the action (subgroups are subspaces, conjugations are linear maps), in the pair, in the example of $S_4$ and $A_4$ ($GL_2(\mathbb{F}_2)$), and in Exercises 11 and 15. Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.elementary-abelian-automorphisms]].

**[[tech.supplement-a-maximal-subgroup]]: a maximal subgroup $M$ and a normal subgroup $N \not\le M$ give $G = MN$.** The first line of the complement theorem, and through it of both proofs of the index theorem; also the examples of $S_4$ and the affine group, and Exercises 9, 14, 15, 16 and 18. Where else: [[grp.solvable.supersolvable-maximal-subgroups-prime-index]]; [[grp.nilpotent.frattini-subgroup]].

**[[tech.multiply-by-a-normal-subgroup]]: $MN$ is a subgroup when $N$ is normal, of order $|M||N|/|M \cap N|$.** Used in the complement theorem and in Exercise 12, part (c) ($NQ_8$). Where else: [[grp.solvable.products-of-solvable-groups]]; [[grp.cosets.product-formula]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation on a normal subgroup $N$ gives $G/C_G(N) \hookrightarrow \operatorname{Aut}(N)$.** Used in the theorem on the action, in the example of $S_4$ and $A_4$, and in Exercises 5 and 17. Where else: [[grp.homs.n-over-c]]; [[grp.sylow.order-pq]].

**[[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]]: pass to $G/N$ and back by the correspondence theorem.** Used in the theorem on maximal normal subgroups, in both proofs of the index theorem (maximal subgroups of $G/N$ and of $G/K$), in the example of the affine group, and in Exercises 8, 12, 14 and 16. Where else: [[grp.solvable.closure-properties]]; [[grp.homs.correspondence]].

**[[tech.induct-on-the-order]]: strong induction on $|G|$ through a proper quotient.** Proof A of the index theorem and Exercise 8. Where else: [[grp.solvable.hall-existence]]; [[grp.actions.cauchy]].

**[[tech.take-a-maximal-normal-subgroup]] and [[tech.choose-an-extremal-object]]: a proper normal subgroup of largest order has simple quotient; a non-trivial normal subgroup of least order is minimal normal.** The theorem on maximal normal subgroups, the theorem on normal $p$-subgroups, and Exercise 7. Where else: [[grp.solvable.solvable-radical]]; [[grp.series.composition-series]].

**[[tech.drop-a-hypothesis]], [[tech.search-the-small-groups-first]] and [[tech.test-against-infinite-groups]].** Every false statement of this lesson drops a hypothesis of a theorem, reverses one of its implications, or strengthens its conclusion. Five drop or reverse something: solvability ($A_5$ in $S_5$), "abelian" in the complement theorem ($S_5$), finiteness ($\mathbb{Q}$ and the affine group of $\mathbb{Q}$), and the direction of an implication ($GL_3(\mathbb{F}_2)$). Three strengthen a conclusion: prime order in place of elementary abelian ($V_4$ in $A_4$), prime index in place of prime power index ($A_4$ and $S_4$), and a normal Sylow subgroup in place of a normal $p$-subgroup ($S_4$). Exercises 3, 6 and 13 do the same. Where else: the false statements of every lesson.

**Moves from other clusters.** [[tech.apply-dedekind-modular-law]] ($C = N(C \cap M)$; $L = (L \cap T)H$): Exercises 9 and 15; elsewhere [[grp.cosets.dedekind-law]]. [[tech.trap-a-commutator-in-two-normal-subgroups]] (two minimal normal subgroups commute; a normal subgroup meeting $T$ only in the identity centralises it): Exercises 9 and 12; elsewhere [[grp.series.minimal-normal-subgroups-commute]]. [[tech.count-fixed-points-mod-p]] (a $p$-group acting on an elementary abelian $p$-group fixes a non-trivial element): Exercise 17; elsewhere [[grp.pgroups.centre-nontrivial]]. [[tech.use-the-smallest-prime-divisor]]: Exercise 5; elsewhere [[grp.actions.n-factorial]]. [[tech.count-elements-by-order]]: Exercise 16; elsewhere [[grp.sylow.counting]]. [[tech.realise-inside-a-concrete-group]] and [[tech.build-a-semidirect-product]] (affine maps of $\mathbb{F}_2^3$): Exercise 11; elsewhere [[grp.solvable.eg-affine-group-f20]]. [[tech.tabulate-and-guess]]: Exercise 14. [[tech.bound-the-index-of-an-intersection]]: Exercise 13 (d); elsewhere [[grp.cosets.product-formula]].

Exercises 1, 2 and 10 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson's results use.** The anchor uses the closure of solvability under subgroups and the fact that terms of the derived series are characteristic ([[grp.solvable.closure-properties]], [[grp.solvable.derived-series-functorial]]), or, by its second proof, the structure of minimal normal subgroups ([[grp.series.minimal-normal-subgroup]]). The theorem on maximal normal subgroups uses that simple solvable groups have prime order ([[grp.solvable.solvable-simple-is-prime-order]]). The index theorem uses the complement theorem, whose only tools are the product formula and the normality of $MN$.
- **What uses them.** Every later lesson of the cluster that inducts on the order: Hall's theorem ([[grp.solvable.hall-existence]]) and the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) start from an elementary abelian minimal normal subgroup. The statement that a finite solvable group has a subgroup of every order dividing its order is false ([[grp.solvable.false-solvable-has-subgroup-of-every-order]]); the index theorem is a true statement nearby, about the orders of the largest proper subgroups.
- **What they specialise.** The anchor specialises the dichotomy for minimal normal subgroups of finite groups, elementary abelian or a product of non-abelian simple groups ([[grp.series.abelian-or-centreless-minimal-normal]]), to the solvable case, where the second branch cannot occur.
- **What they generalise, and what is generalised.** Supersolvable groups (lesson 9) sharpen each statement: chief factors of prime order instead of elementary abelian ([[grp.solvable.supersolvable-chief-factors]]), maximal subgroups of prime index instead of prime power index ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]). $S_4$ separates the two classes.
- **What they are easily confused with.** Minimal normal (smallest non-trivial normal subgroup) against minimal subgroup (prime order); maximal normal (simple quotient) against maximal (no subgroup in between): a maximal subgroup need not be normal, already in $S_3$ ($\langle (1\,2) \rangle$, Exercise 13 (b)), while a maximal normal subgroup that is not a maximal subgroup needs a non-abelian simple quotient, so a group that is not solvable, such as $A_5$ with its trivial subgroup ([[grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup]]); in a solvable group a maximal normal subgroup has prime index and so is maximal; prime power index against prime index. The converse of the index theorem is false ($GL_3(\mathbb{F}_2)$), and the complement theorem needs "abelian" ($S_5$).
- **Outside group theory.** The theorem on the action translates minimal normal subgroups into irreducible representations over $\mathbb{F}_p$, and Proofs A and B of the theorem on abelian minimal normal subgroups are a case of Schur's lemma: a map commuting with an action has invariant kernel and image. No other connection outside group theory was looked for.

## Check record

**Attack, round 1.** On 5 December 2026 a fresh attacker, given only this file, examined the whole lesson: the pair, the eight theorems, every proof, the four examples, the eight false statements, the eighteen exercises, the front matter, the techniques section and the connections. It re-derived every proof and solution by hand, and recomputed the concrete claims by brute force in its own code (subgroup lattices of $S_4$, $A_5$, $GL_3(\mathbb{F}_2)$, $SL_2(\mathbb{F}_3)$, $D_4$, $D_5$, $D_6$ and the affine groups of $\mathbb{F}_p$ for $p = 3, 5, 7, 11, 13$, with permutations composed right to left), and checked the three smallest-witness arguments line by line. Every recomputed claim agreed with the lesson. It raised 7 objections: 2 errors, 0 gaps, 1 unclear, 4 nits. All 7 were accepted and fixed; none was rejected, none is open, and no unit is disputed. Neither error is in a theorem, a proof or a solution.

1. [[grp.solvable.false-maximal-subgroup-has-prime-index]], error (wrong citation). The smallest-witness argument for $A_4$ ended "by the previous false statement $|G/K| \ge 12$", but the false statement just before it is the one on non-abelian minimal normal subgroups; the bound $12$ comes from [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]]. Accepted: the sentence now cites that unit's smallest-witness argument, applied to the solvable group $G/K$, and concludes $|G| \ge |G/K| \ge 12$.
2. Connections section, error. It said that maximal normal and maximal subgroups "differ already in $D_4$". That is false: in the $2$-group $D_4$ every maximal subgroup is normal of index $2$, and a maximal normal subgroup has a simple quotient of $2$-power order, so of order $2$; the two notions pick out the same three subgroups. Accepted: the sentence now says that a maximal subgroup need not be normal ($\langle (1\,2) \rangle$ in $S_3$), that a maximal normal subgroup which is not maximal needs a non-abelian simple quotient, as for the trivial subgroup of $A_5$ (the witness the blueprint gives for [[grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup]]), and that in a solvable group a maximal normal subgroup has prime index and so is maximal.
3. Techniques section, paragraph on [[tech.drop-a-hypothesis]], unclear. It said that every false statement drops a hypothesis; three of them strengthen a conclusion instead (prime order for elementary abelian, prime index for prime power index, a normal Sylow subgroup for a normal $p$-subgroup). Accepted: the paragraph now sorts the eight false statements into the five that drop or reverse something and the three that strengthen a conclusion.
4. [[x.grp.solvable.minimal-normal-and-maximal-subgroups.02]], nit. In the case $k \in \lbrace 3, 6 \rbrace$ the solution showed that the Klein four-group is closed but not that $H$ lies in it. Accepted: the solution now first shows that $H \cap \langle r \rangle$ has index $2$ in $H$ (the kernel of $H \to D_6/\langle r \rangle$), so $H = \langle r^k \rangle \cup \langle r^k \rangle\, r^i s$, which settles the cases $k = 2$ and $k \in \lbrace 3, 6 \rbrace$.
5. [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]], nit. The step from "$G$ not abelian" to "$N \ne G$" used, without saying so, that $N$ is abelian. Accepted: the sentence now cites the anchor for "$N$ is abelian" and argues that $N = G$ would make $G$ abelian.
6. The whole lesson, nit. The order of composition of permutations was never stated, though Exercise 4 (c), the pair, the example on $A_4$, the false statement on the complement theorem and Exercise 10 (b) rely on it. Accepted: the opening paragraph now says that permutations compose right to left, so that $gxg^{-1}$ is $x$ with each point $i$ relabelled $g(i)$, as the cluster's conventions fix.
7. Front matter, the `assumes` entry [[grp.cosets.core]], nit. Its reason said that Exercises 9 and 15 pass to the quotient by the core; neither does. Accepted: the reason now says that Proof B of the index theorem passes to that quotient, that Exercise 9 assumes a core-free maximal subgroup, and that Exercise 15 shows that a point stabiliser of a faithful action is core-free.

**Changed after round 1.** The text of three units changed: [[grp.solvable.false-maximal-subgroup-has-prime-index]], [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]] and [[x.grp.solvable.minimal-normal-and-maximal-subgroups.02]]. Outside the units, the opening paragraph (objection 6), the techniques section (objection 3), the Connections section (objection 2) and the front matter (objection 7 and `checks.attack`) changed. No concrete claim of a unit changed, so the script is unchanged. Since round 1 examined every unit, every unit is marked `attacked`, together with `script` where the script asserts its concrete claims. Round 2 (below) examined the three changed units, the changed passages outside units, and the units of objections 1 and 2 (the only ones with an error; the error of objection 2 lies outside any unit); round 1 found no gap.

**Attack, round 2.** On 5 December 2026 a second fresh attacker, given only this file, examined what round 1 changed: the units [[grp.solvable.false-maximal-subgroup-has-prime-index]] (also the unit of objection 1, an error), [[grp.solvable.false-minimal-normal-subgroup-is-cyclic]] and [[x.grp.solvable.minimal-normal-and-maximal-subgroups.02]], and, outside the units, the opening paragraph, the paragraph of the techniques section on [[tech.drop-a-hypothesis]], the Connections bullet on what the notions are confused with (the place of objection 2, an error), and the front matter (the reason for [[grp.cosets.core]] and `checks.attack`). To test the new composition convention against the text that relies on it, it recomputed every permutation product and conjugation named in objection 6 (the pair, the example on $A_4$, the false statement on the complement theorem, Exercise 4 (c), Exercise 10 (b), Exercise 13 (b)), and it checked the targets of the new citations. It re-derived the two smallest-witness arguments and the case analysis for $D_6$ in Exercise 2, and found them correct and complete. It raised 1 objection: 0 errors, 0 gaps, 0 unclear, 1 nit. It was accepted and fixed; none was rejected, none is open, and no unit is disputed.

8. Techniques section, paragraph on [[tech.drop-a-hypothesis]], nit. The fix of objection 3 sorted the false statements correctly but kept the opening sentence, which said that each false statement drops a hypothesis or strengthens a conclusion; the false statement on $GL_3(\mathbb{F}_2)$ is the converse of the index theorem, so it reverses an implication and does neither. Accepted: the sentence now says that each false statement drops a hypothesis of a theorem, reverses one of its implications, or strengthens its conclusion, which matches the sorting that follows.

**Changed after round 2.** No unit's text changed, and no concrete claim, so the script is unchanged and every `check` attribute stays as it was. Outside the units, the first sentence of the paragraph on [[tech.drop-a-hypothesis]] changed (objection 8), and the front matter `checks.attack` and this record were updated. This was the last round: the round-2 change has not been re-examined by an attacker.

**Script.** `checks/minimal_normal_and_maximal_subgroups.py` asserts the concrete claims of the units marked `script`, by brute force over multiplication tables, listing every subgroup of each group by closing under one more generator. For the pair: that $V_4$ is normal and minimal normal in $S_4$, the conjugation $(1\,3)\,u\,(1\,3)^{-1} = w$, that the three involutions are conjugate, the products $uv = w$ and so on, that the stabiliser of $4$ complements $V_4$ and is maximal of index $4$; for the affine group of $\mathbb{F}_7$, its order, that $T$ is normal and the only minimal normal subgroup, that $G_0$ is cyclic of order $6$ ($3$ has order $6$ modulo $7$), complements $T$, is maximal of index $7$, and that the seven point stabilisers are distinct. For the examples: the normal subgroups of $S_4$ and $A_4$, $C_{S_4}(V_4) = V_4$, that $S_4$ induces all six permutations of $u, v, w$ and $A_4$ the three cyclic ones, $|GL_2(\mathbb{F}_2)| = 6$; the $30$ subgroups and eight maximal subgroups of $S_4$, with the subgroups of order $6$ the point stabilisers and the only subgroup of order $12$ equal to $A_4$; the nine maximal subgroups of the affine group of order $42$ and the subgroups containing $T$; the $21$ maximal subgroups of $A_5$ as point stabilisers, normalisers of subgroups of order $5$ and stabilisers of pairs. For the false statements: $V_4$ in $A_4$ and the orders of the subgroups of $GL_2(\mathbb{F}_2)$ fixing no non-zero vector; the normal subgroups of $S_5$ and $A_5$; the maximal subgroups of $A_4$ and that $A_4$ has no subgroup of order $6$; for $GL_3(\mathbb{F}_2)$, its order $168$, its simplicity, $G' = G$, its $22$ maximal subgroups with indices $7$ (fourteen, the stabilisers of non-zero vectors and of planes, two conjugacy classes) and $8$ (eight, the normalisers of the subgroups of order $7$), and that every maximal subgroup is solvable; $S_4 \cap A_5 = A_4$ in $S_5$ and that it is not normalised by $A_5$; the Sylow counts of $S_4$. For the exercises: the minimal normal subgroups of $D_4$, $Q_8$, $C_6$ and $D_6$ (Exercise 1); the maximal subgroups of $D_5$ and $D_6$ (Exercise 2); $C_6$ and $Z(S_3)$ (Exercise 3); the element orders of $A_5$ (Exercise 4); $A_3$ in $S_3$ (Exercise 5); the witness of Exercise 6; the core-free examples of Exercise 9; the group of order $56$, the $7$-cycle of $C$ and the minimality of $T$ (Exercise 11); the chief series of $S_4$, the affine group of order $42$ and $SL_2(\mathbb{F}_3)$ (Exercise 12); the witnesses of Exercise 13; the count $p + \omega(p-1)$ of maximal subgroups of the affine groups for $p = 3, 5, 7, 11, 13$ and the case $p = 2$ (Exercise 14); the element orders, the minimal normal subgroup and the five maximal subgroups of $SL_2(\mathbb{F}_3)$ (Exercise 16); the maximal subgroups of $Q_8$ (Exercise 18). The theorems and proofs are general arguments with no concrete claim to compute and are marked `attacked` only, as are Exercises 7, 8, 10, 15 and 17, and the two false statements whose witnesses are infinite.
