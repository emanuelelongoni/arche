---
id: lesson.grp.products.internal-direct-product
title: Recognising a direct product inside a group
cluster: grp.products
state: draft
assumes:
  - id: grp.products.direct-product
    reason: Every recognition theorem here compares a group with an external direct product H × K, whose multiplication is componentwise; the maps μ of Proof A and ψ of Proof B are homomorphisms into or out of such products.
  - id: grp.products.factors-in-product
    reason: Part 2 of the recognition theorem, and part 2 of the theorem on n factors, use that the coordinate subgroups of an external product are normal, meet only in $e$ and generate.
  - id: grp.products.product-commutative-associative
    reason: Proof A of the theorem on n factors identifies H_1 × ... × H_n with (H_1 × ... × H_(n-1)) × H_n, and Proof B of the two-factor theorem swaps the factors of K × H.
  - id: grp.cosets.normal-subgroup
    reason: Normality is a hypothesis of every recognition theorem, and the proof that normal subgroups with trivial intersection commute uses that a conjugate of an element of a normal subgroup stays in it.
  - id: grp.cosets.normal-intersection-and-product
    reason: Proof A of the theorem on n factors uses that a product of normal subgroups is a normal subgroup, so that H_1 ... H_(n-1) is a normal subgroup; Exercise 10 uses that the join of two normal subgroups is their product set.
  - id: grp.cosets.product-formula
    reason: The proof of the coprime criterion computes |HK| = |H||K| / |H ∩ K| to show HK = G.
  - id: grp.cosets.product-is-subgroup
    reason: The definition of elementwise commuting is compared with the weaker condition HK = KH, which is the criterion for HK to be a subgroup.
  - id: grp.cosets.lagrange
    reason: The proof of the coprime criterion bounds the order of H ∩ K by Lagrange's theorem applied in H and in K.
  - id: grp.foundations.join-of-subgroups
    reason: Independence of a family is defined by intersecting each member with the join of the others, which need not be the product set when the members are not normal.
  - id: grp.homs.first-isomorphism
    reason: The proofs that G/H ≅ K and G/(N_1 N_2) ≅ H_1/N_1 × H_2/N_2 build a surjective homomorphism and read off its kernel.
  - id: grp.homs.second-isomorphism
    reason: Proof B of the recognition theorem identifies G/H = HK/H with K/(H ∩ K) = K, and G/K with H.
techniques: [tech.trap-a-commutator-in-two-normal-subgroups, tech.count-elements-by-order, tech.compare-sizes-to-force-equality, tech.squeeze-by-coprime-divisibility, tech.map-into-a-product-by-components, tech.identify-a-quotient-by-a-surjection, tech.recognise-a-product-from-inside, tech.bezout-on-exponents, tech.apply-dedekind-modular-law, tech.drop-a-hypothesis, tech.search-the-small-groups-first]
connections:
  - from: grp.products.internal-direct-product
    rel: specialises
    to: grp.products.internal-semidirect-product
    reason: An internal semidirect product N H with N normal, NH = G and N ∩ H = 1 is an internal direct product exactly when H is normal as well; then the conjugation action of H on N is trivial.
  - from: grp.products.normal-trivial-intersection-commute
    rel: equivalent-to
    to: grp.cosets.disjoint-normals-commute
    reason: The two units state the same fact, that normal subgroups with trivial intersection commute elementwise; it is planned in both clusters.
  - from: grp.products.normal-trivial-intersection-commute
    rel: same-idea-as
    to: grp.solvable.commutator
    reason: The proof shows that the commutator h k h^-1 k^-1 lies in H ∩ K, which is the inclusion [H, K] ≤ H ∩ K for normal subgroups H and K.
  - from: grp.products.unique-representation-iff-trivial-intersection
    rel: specialises
    to: grp.cosets.product-fibres
    reason: Every element of HK is a product hk in exactly |H ∩ K| ways; unique representation is the case where that number is 1.
  - from: grp.products.unique-representation
    rel: contrasts-with
    to: grp.cosets.false-permuting-means-commuting
    reason: HK = KH as sets does not make H and K commute elementwise; A_3 and a subgroup of order 2 in S_3 permute without commuting.
  - from: grp.products.internal-direct-product.proof-two-quotients
    rel: uses
    to: grp.homs.second-isomorphism
    reason: The proof identifies G/H = HK/H with K/(H ∩ K) = K.
  - from: grp.products.coprime-normal-subgroups
    rel: uses
    to: grp.cosets.coprime-orders-meet-trivially
    reason: The proof starts from the fact that subgroups of coprime orders meet only in e.
  - from: grp.products.direct-factor-quotient
    rel: contrasts-with
    to: grp.cosets.false-normality-transitive
    reason: A normal subgroup of a direct factor is normal in the whole group, though a normal subgroup of a normal subgroup need not be; D_4 shows the second, and Exercise 15 sets the two side by side.
  - from: grp.nilpotent.direct-product-of-sylows
    rel: uses
    to: grp.products.internal-product-of-many
    reason: A finite group whose Sylow subgroups are all normal is their internal direct product by the criterion for n factors, with the orders of the factors pairwise coprime; Exercise 18 proves it.
  - from: grp.products.internal-direct-sum
    rel: generalises
    to: grp.products.internal-product-of-many
    reason: The same criterion (normal, independent, generating) for a family of any size gives the internal direct sum, isomorphic to the restricted product.
  - from: grp.products.eg-gl-and-scalars
    rel: same-idea-as
    to: grp.linear.false-gl-is-sl-times-scalars
    reason: Both decide whether GL_n(F) is SL_n(F) times the scalar matrices by asking whether λ -> λ^n is a bijection of F^*; over R with n odd it is, over F_3 with n = 2 it is not.
checks:
  scripts: [checks/internal_direct_product.py]
  attack: {date: 2026-12-04, objections: 0, open: 0, note: "not yet attacked"}
---

# Recognising a direct product inside a group

Throughout, $G$ is a group with identity $e$, and $H$, $K$ are subgroups of $G$. For subgroups $H$ and $K$ the *product set* is $HK = \lbrace hk : h \in H,\ k \in K \rbrace$; it need not be a subgroup. The external direct product $H \times K$ is the set of pairs with componentwise multiplication ([[grp.products.direct-product]]). The question of this lesson is the reverse of the previous one: given a group, when is it a direct product of two of its own subgroups, and how can one tell from inside?

There are three things one could ask of $H$ and $K$, and the lesson is about how they fit together: that every element of $G$ is a product $hk$; that it is such a product in only one way; and that every element of $H$ commutes with every element of $K$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-c6-and-s3 check=script -->
**Two groups of order $6$, each cut into a piece of order $2$ and a piece of order $3$.**

*Case 1: the cyclic group of order $6$.* Let $C_6 = \langle c \rangle$ with $c^6 = e$. Take $H = \langle c^3 \rangle = \lbrace e, c^3 \rbrace$ and $K = \langle c^2 \rangle = \lbrace e, c^2, c^4 \rbrace$. The six products $hk$ are

$$e,\quad c^2,\quad c^4,\quad c^3,\quad c^3 c^2 = c^5,\quad c^3 c^4 = c^7 = c,$$

which are the six elements of $C_6$, each once. So $HK = C_6$ and $H \cap K = \lbrace e \rbrace$. Every element of $H$ commutes with every element of $K$, because $C_6$ is abelian. The map $H \times K \to C_6$, $(h, k) \mapsto hk$, is a bijection, and it respects products: $(hk)(h'k') = (hh')(kk')$ because $k$ and $h'$ commute. So it is an isomorphism, and $C_6 \cong C_2 \times C_3$.

*Case 2: the symmetric group $S_3$.* Permutations compose right to left. Take $H = \langle (1\,2) \rangle = \lbrace e, (1\,2) \rbrace$ and $K = A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. The six products $hk$ are

$$e,\quad (1\,2\,3),\quad (1\,3\,2),\quad (1\,2),\quad (1\,2)(1\,2\,3) = (2\,3),\quad (1\,2)(1\,3\,2) = (1\,3),$$

which are the six elements of $S_3$, each once. So again $HK = S_3$ and $H \cap K = \lbrace e \rbrace$, and $(h, k) \mapsto hk$ is again a bijection $H \times K \to S_3$. But it is not a homomorphism. In $H \times K$ the pairs $((1\,2), e)$ and $(e, (1\,2\,3))$ commute, while their images do not:

$$(1\,2)(1\,2\,3) = (2\,3), \qquad (1\,2\,3)(1\,2) = (1\,3).$$

Indeed $S_3$ is not isomorphic to $C_2 \times C_3$ at all, since one is abelian and the other is not. The subgroup $K$ is normal in $S_3$ (it has index $2$), but $H$ is not: $(1\,2\,3)(1\,2)(1\,2\,3)^{-1} = (2\,3)$, which is not in $H$.

**Prompt.** In both cases every element of the group is a product $hk$ in exactly one way. What further property do $H$ and $K$ have in Case 1 and lack in Case 2? Is it a property of $H$ alone, of $K$ alone, or of the pair?

<details>
<summary>What the two cases share</summary>

Both cases have $HK = G$ and $H \cap K = \lbrace e \rbrace$, and in both the multiplication map $H \times K \to G$ is a bijection of sets. The difference is that in Case 1 the elements of $H$ commute with those of $K$, which makes the bijection a homomorphism, and in Case 2 they do not. Commuting elementwise is a property of the pair. In Case 1 both subgroups are normal; in Case 2 only $K$ is.

The lesson shows that the three wishes (every element is $hk$, in one way only, with $h$ and $k$ commuting) are exactly what it takes for $G$ to be isomorphic to $H \times K$ through $(h, k) \mapsto hk$, and that they are equivalent to three conditions that are easy to test: $H$ and $K$ are both normal, $HK = G$, and $H \cap K = \lbrace e \rbrace$. Case 2 fails only the first, and only for one of the two subgroups; that is the false statement [[grp.products.false-one-normal-suffices]].

</details>

## Statements

<!-- unit: kind=definition id=grp.products.unique-representation check=script -->
**Definition (unique representation; commuting elementwise).** Let $H$ and $K$ be subgroups of $G$.

1. The product set $HK$ has *unique representation* if whenever $hk = h'k'$ with $h, h' \in H$ and $k, k' \in K$, then $h = h'$ and $k = k'$.
2. $H$ and $K$ *commute elementwise* if $hk = kh$ for every $h \in H$ and every $k \in K$.

Commuting elementwise is much stronger than the equality of sets $HK = KH$, which only says that each product $hk$ can be written as $k'h'$ for some $k' \in K$, $h' \in H$ ([[grp.cosets.product-is-subgroup]]). In $S_3$ the subgroups $A_3$ and $\langle (1\,2) \rangle$ satisfy $A_3 \langle (1\,2) \rangle = \langle (1\,2) \rangle A_3 = S_3$, yet $(1\,2)$ commutes with neither $3$-cycle.

<!-- unit: kind=theorem id=grp.products.commuting-subgroups-product check=none -->
**Proposition (commuting subgroups multiply to their join).** If $H$ and $K$ commute elementwise, then the product set $HK$ is a subgroup of $G$, and it is the join $\langle H \cup K \rangle$. In particular, if $H$ and $K$ commute elementwise and together generate $G$, then $G = HK$.

<!-- unit: kind=theorem id=grp.products.unique-representation-iff-trivial-intersection check=none -->
**Proposition (unique representation means trivial intersection).** For any subgroups $H$ and $K$ of any group $G$, the product set $HK$ has unique representation if and only if $H \cap K = \lbrace e \rbrace$. No normality is assumed.

<!-- unit: kind=definition id=grp.products.direct-factor check=none -->
**Definition (internal direct product of two subgroups; direct factor).** $G$ is the *internal direct product* of its subgroups $H$ and $K$ if

1. $H \trianglelefteq G$ and $K \trianglelefteq G$,
2. $HK = G$, and
3. $H \cap K = \lbrace e \rbrace$.

One then writes $G = H \times K$ and says *internally* where the reading could be in doubt. $H$ and $K$ are *direct factors* of $G$, and each is a *direct complement* of the other. A subgroup $H$ is a direct factor of $G$ if some $K$ makes $G$ the internal direct product of $H$ and $K$. When the group is abelian and written additively, one writes $G = H \oplus K$, calls $G$ the *direct sum* of $H$ and $K$ and calls $H$ and $K$ *direct summands*.

<!-- unit: kind=theorem id=grp.products.normal-trivial-intersection-commute check=none -->
**Lemma (normal subgroups that meet only in $e$ commute).** If $H \trianglelefteq G$, $K \trianglelefteq G$ and $H \cap K = \lbrace e \rbrace$, then $hk = kh$ for every $h \in H$ and every $k \in K$.

<!-- unit: kind=theorem id=grp.products.internal-direct-product check=none -->
**Theorem (recognising a direct product).**

1. If $G$ is the internal direct product of $H$ and $K$, then the *multiplication map*

$$\mu : H \times K \to G, \qquad \mu(h, k) = hk,$$

is an isomorphism from the external direct product $H \times K$ onto $G$.

2. Conversely, let $A$ and $B$ be groups and $\theta : A \times B \to G$ an isomorphism. Then $G$ is the internal direct product of $H = \theta(A \times \lbrace e \rbrace)$ and $K = \theta(\lbrace e \rbrace \times B)$, with $H \cong A$ and $K \cong B$. Taking $\theta$ to be the identity: every external direct product $A \times B$ is the internal direct product of $A \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times B$.

So "is isomorphic to a direct product of two groups" and "is the internal direct product of two of its subgroups" say the same thing. If the hypothesis $HK = G$ is dropped from part 1, what remains is that $HK$ is a subgroup and is the internal direct product of $H$ and $K$.

<!-- unit: kind=theorem id=grp.products.internal-direct-product-equivalents check=none -->
**Theorem (three descriptions of the same situation).** For subgroups $H$ and $K$ of $G$ the following are equivalent.

- (a) $H \trianglelefteq G$, $K \trianglelefteq G$, $HK = G$ and $H \cap K = \lbrace e \rbrace$.
- (b) $H$ and $K$ commute elementwise, and every element of $G$ is a product $hk$ with $h \in H$, $k \in K$, in exactly one way.
- (c) The multiplication map $\mu : H \times K \to G$, $(h, k) \mapsto hk$, is an isomorphism.

In (b), "in exactly one way" packs together $G = HK$ and unique representation.

<!-- unit: kind=definition id=grp.products.independent-family check=none -->
**Definition (families of subgroups).** Let $(H_i)_{i \in I}$ be a family of subgroups of $G$, indexed by any set $I$. For $i \in I$ write $\widehat{H}_i = \langle H_j : j \ne i \rangle$ for the join of all the members other than $H_i$ ([[grp.foundations.join-of-subgroups]]).

1. The family *commutes elementwise* if $H_i$ and $H_j$ commute elementwise whenever $i \ne j$.
2. It is a *normal family* if every $H_i$ is normal in $G$.
3. It is *independent* if $H_i \cap \widehat{H}_i = \lbrace e \rbrace$ for every $i \in I$.
4. $G$ is the *internal direct product* of the family if it is a normal family, it is independent, and $\bigcup_i H_i$ generates $G$. For a finite family $H_1, \dots, H_n$ one writes $G = H_1 \times \dots \times H_n$. For an infinite family the same three conditions describe the internal direct sum ([[grp.products.internal-direct-sum]]).

The join is used in 3, not the product set, because the product of members that are not normal need not be a subgroup. An independent family has trivial pairwise intersections, since $H_i \cap H_j \subseteq H_i \cap \widehat{H}_i$ for $j \ne i$. The converse fails: [[grp.products.false-pairwise-trivial-suffices]]. For two subgroups, $\widehat{H}_1 = H_2$ and $\widehat{H}_2 = H_1$, so independence is $H_1 \cap H_2 = \lbrace e \rbrace$ and the definition agrees with the one for two subgroups.

<!-- unit: kind=theorem id=grp.products.independent-products-nontrivial check=none -->
**Proposition (in an independent family, non-trivial pieces never cancel).** Let $(H_i)_{i \in I}$ be an independent family of subgroups of $G$ (not necessarily normal). Let $i_1, \dots, i_m$ be distinct indices, $m \ge 1$, and let $h_t \in H_{i_t}$ with $h_t \ne e$ for each $t$. Then $h_1 h_2 \cdots h_m \ne e$.

<!-- unit: kind=theorem id=grp.products.internal-product-of-many check=none -->
**Theorem (recognising a product of $n$ factors).** Let $H_1, \dots, H_n$ be normal subgroups of $G$, $n \ge 1$.

1. The following are equivalent.
   - (i) $G$ is the internal direct product of $H_1, \dots, H_n$: they are independent and generate $G$.
   - (ii) The multiplication map $\mu : H_1 \times \dots \times H_n \to G$, $(h_1, \dots, h_n) \mapsto h_1 h_2 \cdots h_n$, is an isomorphism.
   - (iii) $G = H_1 H_2 \cdots H_n$, and $(H_1 \cdots H_{k-1}) \cap H_k = \lbrace e \rbrace$ for each $k = 2, \dots, n$.
2. Conversely, an external product $G_1 \times \dots \times G_n$ is the internal direct product of its coordinate subgroups $N_i$, where $N_i$ is the set of tuples whose entries other than the $i$-th are $e$.

Condition (iii) is one-sided: it compares each factor only with the ones before it, which is what an induction needs.

<!-- unit: kind=theorem id=grp.products.direct-factor-quotient check=none -->
**Proposition (quotient by a direct factor; normal subgroups of a factor).** Let $G$ be the internal direct product of $H$ and $K$.

1. The map $\pi_K : G \to K$, $hk \mapsto k$, is a surjective homomorphism with kernel $H$. So $G/H \cong K$, and likewise $G/K \cong H$.
2. Every normal subgroup of $H$ is normal in $G$, and likewise for $K$.

<!-- unit: kind=theorem id=grp.products.quotient-of-internal-product check=none -->
**Proposition (quotients factor by factor).** Let $G$ be the internal direct product of $H_1$ and $H_2$, and let $N_1 \trianglelefteq H_1$ and $N_2 \trianglelefteq H_2$. Then $N_1 N_2$ is a normal subgroup of $G$, and

$$G / (N_1 N_2) \cong H_1/N_1 \times H_2/N_2 \quad \text{by} \quad h_1 h_2 N_1 N_2 \mapsto (h_1 N_1,\ h_2 N_2) .$$

With $N_1 = \lbrace e \rbrace$ and $N_2 = H_2$ this gives $G/H_2 \cong H_1$ again.

<!-- unit: kind=theorem id=grp.products.coprime-normal-subgroups check=none -->
**Proposition (the coprime criterion).** Let $G$ be finite and let $H$ and $K$ be normal subgroups of $G$ whose orders are coprime and satisfy $|H| \cdot |K| = |G|$. Then $G$ is the internal direct product of $H$ and $K$.

## Proofs

<!-- unit: kind=proof id=grp.products.commuting-subgroups-product.proof-check-closure of=grp.products.commuting-subgroups-product check=none -->
**Proof that commuting subgroups multiply to their join.**

*Idea.* Commuting lets the factors of a product of two products be sorted, so $HK$ is closed under products and inverses.

The set $HK$ contains $e = ee$. Let $h, h' \in H$ and $k, k' \in K$. Since $k$ and $h'$ commute, $(hk)(h'k') = h(kh')k' = h(h'k)k' = (hh')(kk')$, which lies in $HK$. Since $k^{-1}$ and $h^{-1}$ commute, $(hk)^{-1} = k^{-1} h^{-1} = h^{-1} k^{-1}$, which lies in $HK$. So $HK$ is a subgroup. It contains $H$ (take $k = e$) and $K$ (take $h = e$), so it contains the join $\langle H \cup K \rangle$. Conversely, every subgroup containing $H$ and $K$ contains every product $hk$, so $HK \subseteq \langle H \cup K \rangle$. Hence $HK = \langle H \cup K \rangle$. If $H$ and $K$ generate $G$, the join is $G$, so $G = HK$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]], [[grp.foundations.join-of-subgroups]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.unique-representation-iff-trivial-intersection.proof-move-to-one-side of=grp.products.unique-representation-iff-trivial-intersection check=none -->
**Proof that unique representation means trivial intersection.**

*Idea.* An equation $hk = h'k'$ rearranges to $h'^{-1} h = k' k^{-1}$, whose left side is in $H$ and whose right side is in $K$.

*If $H \cap K = \lbrace e \rbrace$ then $HK$ has unique representation.* Suppose $hk = h'k'$ with $h, h' \in H$ and $k, k' \in K$. Multiply on the left by $h'^{-1}$ and on the right by $k^{-1}$: $h'^{-1} h = k' k^{-1}$. The left side lies in $H$, because $H$ is a subgroup, and the right side lies in $K$, because $K$ is a subgroup. So this element lies in $H \cap K = \lbrace e \rbrace$. Hence $h'^{-1} h = e$, so $h = h'$, and $k' k^{-1} = e$, so $k = k'$.

*If $HK$ has unique representation then $H \cap K = \lbrace e \rbrace$.* Let $x \in H \cap K$. Then $x \cdot e = e \cdot x$, where on the left $x$ is taken as the element of $H$ and $e$ as the element of $K$, and on the right $e$ is taken as the element of $H$ and $x$ as the element of $K$. Unique representation gives $x = e$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]].
*Packaging.* Direct, in each direction.

<!-- unit: kind=proof id=grp.products.normal-trivial-intersection-commute.proof-commutator-in-both of=grp.products.normal-trivial-intersection-commute check=none -->
**Proof that normal subgroups meeting only in $e$ commute.**

*Idea.* The commutator $h k h^{-1} k^{-1}$ can be bracketed in two ways, one showing that it lies in $H$ and the other that it lies in $K$.

Let $h \in H$, $k \in K$, and put $c = h k h^{-1} k^{-1}$.

Bracket it as $c = h \cdot (k h^{-1} k^{-1})$. The element $k h^{-1} k^{-1}$ is a conjugate of $h^{-1} \in H$, and $H$ is normal, so $k h^{-1} k^{-1} \in H$. So $c$ is a product of two elements of $H$, and $c \in H$.

Bracket it as $c = (h k h^{-1}) \cdot k^{-1}$. The element $h k h^{-1}$ is a conjugate of $k \in K$, and $K$ is normal, so $h k h^{-1} \in K$. So $c$ is a product of two elements of $K$, and $c \in K$.

Hence $c \in H \cap K = \lbrace e \rbrace$, so $h k h^{-1} k^{-1} = e$; multiplying on the right by $k h$ gives $hk = kh$. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.internal-direct-product.proof-multiplication-map of=grp.products.internal-direct-product check=none -->
**Proof A of the recognition theorem: the multiplication map.**

*Idea.* Because $H$ and $K$ commute elementwise, $(h, k) \mapsto hk$ is a homomorphism; its kernel is a copy of $H \cap K$ and its image is $HK$.

*Part 1.* By the lemma [[grp.products.normal-trivial-intersection-commute]], every element of $H$ commutes with every element of $K$.

*$\mu$ is a homomorphism.* For $(h, k), (h', k') \in H \times K$, the product in $H \times K$ is $(hh', kk')$, so $\mu$ of it is $hh'kk'$. On the other side, $\mu(h, k)\mu(h', k') = hkh'k'$. These agree because $kh' = h'k$.

*Its kernel.* $\mu(h, k) = e$ means $hk = e$, that is $h = k^{-1}$. Then $h$ lies in $H$ and, being the inverse of an element of $K$, in $K$. So the kernel is $\lbrace (x, x^{-1}) : x \in H \cap K \rbrace$, which here is $\lbrace (e, e) \rbrace$, and $\mu$ is injective.

*Its image* is the set of products $hk$, which is $HK = G$. So $\mu$ is surjective, hence an isomorphism.

*Part 2.* By [[grp.products.factors-in-product]], in $A \times B$ the subgroups $A \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times B$ are normal, their product set is $A \times B$ (since $(a, b) = (a, e)(e, b)$), and they meet in $\lbrace (e, e) \rbrace$. An isomorphism $\theta$ carries normal subgroups to normal subgroups (if $N \trianglelefteq A \times B$ then $g\, \theta(N)\, g^{-1} = \theta(x N x^{-1}) = \theta(N)$ for $g = \theta(x)$), carries the product set of two subsets to the product set of their images, and carries intersections to intersections because it is a bijection. So $H = \theta(A \times \lbrace e \rbrace)$ and $K = \theta(\lbrace e \rbrace \times B)$ are normal in $G$, $HK = \theta(A \times B) = G$, and $H \cap K = \theta(\lbrace (e, e) \rbrace) = \lbrace e \rbrace$. Finally $a \mapsto \theta(a, e)$ is an isomorphism $A \to H$, and $b \mapsto \theta(e, b)$ one $B \to K$. $\blacksquare$

*Uses.* [[grp.products.normal-trivial-intersection-commute]], [[grp.products.direct-product]], [[grp.products.factors-in-product]], [[grp.homs.homomorphism]].
*Packaging.* Direct: an explicit map, checked to be a homomorphism, injective and surjective.

<!-- unit: kind=proof id=grp.products.internal-direct-product.proof-two-quotients of=grp.products.internal-direct-product check=none -->
**Proof B of part 1: map $G$ into the product of its two quotients.**

*Idea.* Send $g$ to the pair of cosets $(gH, gK)$. This is a homomorphism for any normal $H$ and $K$; its kernel is $H \cap K$, it is onto because $HK = G$, and the second isomorphism theorem identifies the two quotients with $K$ and $H$.

Since $H$ and $K$ are normal, $G/H$ and $G/K$ are groups. Let $\psi : G \to G/H \times G/K$, $\psi(g) = (gH, gK)$. Each component is a quotient map, which is a homomorphism, so $\psi$ is a homomorphism into the direct product.

*Kernel.* $\psi(g)$ is the identity exactly when $gH = H$ and $gK = K$, that is $g \in H \cap K = \lbrace e \rbrace$. So $\psi$ is injective.

*Image.* Let $(aH, bK)$ be any element of $G/H \times G/K$. Since $G = HK$, write $a = h_1 k_1$ and $b = h_2 k_2$ with $h_i \in H$, $k_i \in K$, and put $g = h_2 k_1$. Then $a^{-1} g = k_1^{-1} (h_1^{-1} h_2) k_1$ is a conjugate of an element of $H$, so it lies in $H$ and $gH = aH$. And $b^{-1} g = k_2^{-1} h_2^{-1} h_2 k_1 = k_2^{-1} k_1 \in K$, so $gK = bK$. So $\psi$ is surjective, and $\psi$ is an isomorphism.

*The two quotients.* By [[grp.homs.second-isomorphism]], applied to the subgroup $K$ and the normal subgroup $H$, the map $\alpha : K \to HK/H = G/H$, $k \mapsto kH$, is surjective with kernel $H \cap K = \lbrace e \rbrace$, so it is an isomorphism. Likewise $\beta : H \to G/K$, $h \mapsto hK$, is an isomorphism.

*Recovering $\mu$.* For $g = hk$ we have $gH = hkH = h H k = kH$ (using $Hk = kH$, as $H$ is normal) and $gK = hK$. So $\alpha^{-1}(gH) = k$ and $\beta^{-1}(gK) = h$. Composing $\psi$ with $\beta^{-1}$ on the second component and $\alpha^{-1}$ on the first, and swapping the two components ([[grp.products.product-commutative-associative]]), gives an isomorphism $G \to H \times K$ that sends $hk$ to $(h, k)$. This is the inverse of $\mu$, so $\mu$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.homs.second-isomorphism]], [[grp.products.direct-product]], [[grp.products.product-commutative-associative]], [[grp.cosets.normal-subgroup]]. It does not use [[grp.products.normal-trivial-intersection-commute]].
*Packaging.* Direct: an explicit injective and surjective homomorphism, followed by identifications.

**Comparing the two proofs.** The ideas differ. Proof A needs elementwise commuting first, from the lemma, and then everything is a calculation with the map $\mu$; its kernel computation, $\lbrace (x, x^{-1}) : x \in H \cap K \rbrace$, works whenever $H$ and $K$ commute, and shows exactly what $H \cap K$ costs. Proof B never mentions commuting: it maps $G$ to two quotients and uses only normality, $HK = G$ and $H \cap K = \lbrace e \rbrace$. Since $\mu$ comes out an isomorphism of groups, Proof B proves the lemma again as a corollary: $h$ and $k$ commute because $(h, e)$ and $(e, k)$ do. Proof B generalises in a different direction from Proof A. Drop $H \cap K = \lbrace e \rbrace$ and it gives $G/(H \cap K) \cong G/H \times G/K$ whenever $HK = G$ (Exercise 16). Drop $HK = G$ and it gives an embedding of $G/(H \cap K)$ in $G/H \times G/K$, which is the Chinese remainder theorem's argument ([[grp.products.crt]]). Proof A generalises to $n$ factors directly (Proof B of the next theorem).

<!-- unit: kind=proof id=grp.products.internal-direct-product-equivalents.proof-cycle-of-implications of=grp.products.internal-direct-product-equivalents check=none -->
**Proof of the three descriptions.**

*Idea.* Go round the cycle (a) ⇒ (b) ⇒ (c) ⇒ (a). The step back to (a) recovers normality from commuting: conjugating by $hk$ moves an element of $H$ only by $h$.

*(a) ⇒ (b).* $H$ and $K$ commute elementwise by [[grp.products.normal-trivial-intersection-commute]]. Every element of $G = HK$ is some product $hk$, and in one way only by [[grp.products.unique-representation-iff-trivial-intersection]], since $H \cap K = \lbrace e \rbrace$.

*(b) ⇒ (c).* The map $\mu$ is a homomorphism because $H$ and $K$ commute, by the computation in Proof A of [[grp.products.internal-direct-product]]: $\mu(h, k)\mu(h', k') = hkh'k' = hh'kk' = \mu(hh', kk')$. "Every element is $hk$" says that $\mu$ is surjective, and "in exactly one way" says it is injective.

*(c) ⇒ (a).* $\mu$ is surjective, so $HK = G$. If $x \in H \cap K$ then $\mu(x, e) = x = \mu(e, x)$, so $(x, e) = (e, x)$ by injectivity, and $x = e$. For normality of $H$: let $g \in G$ and $h_0 \in H$; write $g = hk$. Since $\mu$ is a homomorphism and $(e, k)(h_0, e) = (h_0, e)(e, k)$ in $H \times K$, we get $k h_0 = h_0 k$. So $g h_0 g^{-1} = h k h_0 k^{-1} h^{-1} = h h_0 h^{-1}$, which lies in $H$. The same argument with the roles exchanged shows that $K$ is normal. $\blacksquare$

The step (c) ⇒ (a) used only that $H$ and $K$ commute elementwise and that $G = HK$ to get normality, and only unique representation to get $H \cap K = \lbrace e \rbrace$. So: if $G = HK$, the subgroups $H$ and $K$ commute elementwise, and $HK$ has unique representation, then $H$ and $K$ are normal and meet only in $e$.

*Uses.* [[grp.products.normal-trivial-intersection-commute]], [[grp.products.unique-representation-iff-trivial-intersection]], [[grp.products.internal-direct-product]].
*Packaging.* A cycle of three direct implications.

<!-- unit: kind=proof id=grp.products.independent-products-nontrivial.proof-isolate-one-factor of=grp.products.independent-products-nontrivial check=none -->
**Proof that non-trivial pieces never cancel.**

*Idea.* If the product were $e$, the first factor would equal the inverse of the rest, which lies in the join of the other members.

Suppose $h_1 h_2 \cdots h_m = e$. If $m = 1$ this says $h_1 = e$, which is excluded. If $m \ge 2$, then $h_1 = (h_2 \cdots h_m)^{-1}$. Each $h_t$ with $t \ge 2$ lies in $H_{i_t}$ with $i_t \ne i_1$, so it lies in the join $\widehat{H}_{i_1}$ of the members other than $H_{i_1}$; that join is a subgroup, so it contains $h_2 \cdots h_m$ and its inverse. Hence $h_1 \in H_{i_1} \cap \widehat{H}_{i_1}$, which is $\lbrace e \rbrace$ by independence. This contradicts $h_1 \ne e$. $\blacksquare$

*Uses.* [[grp.products.independent-family]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.products.internal-product-of-many.proof-induction-on-factors of=grp.products.internal-product-of-many check=none -->
**Proof A of the theorem on $n$ factors: induction on the number of factors.**

*Idea.* $M = H_1 \cdots H_{n-1}$ is a normal subgroup which, by induction, is the internal product of the first $n - 1$ factors; then apply the two-factor theorem to $M$ and $H_n$.

Throughout, a product of normal subgroups is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]); so every partial product $H_1 \cdots H_k$ is a normal subgroup of $G$, and it is the join of $H_1, \dots, H_k$, since a subgroup containing all of them contains all their products.

*(i) ⇒ (iii).* The $H_i$ generate $G$, so their join $H_1 \cdots H_n$ is $G$. For $k \ge 2$, $H_1 \cdots H_{k-1} \subseteq \widehat{H}_k$, so $(H_1 \cdots H_{k-1}) \cap H_k \subseteq \widehat{H}_k \cap H_k = \lbrace e \rbrace$.

*(iii) ⇒ (ii), by induction on $n$.* For $n = 1$, (iii) says $G = H_1$ and $\mu$ is the identity map. Let $n \ge 2$ and suppose the implication holds for $n - 1$ normal subgroups of any group. Put $M = H_1 \cdots H_{n-1}$, a normal subgroup of $G$. Inside $M$ the subgroups $H_1, \dots, H_{n-1}$ are normal (normal in $G$, so in $M$), their product is $M$, and they satisfy the intersection condition of (iii) for $k \le n - 1$. By the induction hypothesis, $\mu' : H_1 \times \dots \times H_{n-1} \to M$, $(h_1, \dots, h_{n-1}) \mapsto h_1 \cdots h_{n-1}$, is an isomorphism. Next, $M$ and $H_n$ are normal in $G$, $M H_n = G$, and $M \cap H_n = \lbrace e \rbrace$ by (iii) with $k = n$. By [[grp.products.internal-direct-product]], $\nu : M \times H_n \to G$, $(x, h) \mapsto xh$, is an isomorphism. Identify $H_1 \times \dots \times H_n$ with $(H_1 \times \dots \times H_{n-1}) \times H_n$ ([[grp.products.product-commutative-associative]]). Then $\mu(h_1, \dots, h_n) = \nu(\mu'(h_1, \dots, h_{n-1}), h_n)$, so $\mu$ is the composite of the isomorphism $\mu' \times \mathrm{id}$ and the isomorphism $\nu$, and is an isomorphism.

*(ii) ⇒ (i).* $\mu$ is surjective, so every element of $G$ is a product $h_1 \cdots h_n$ and the $H_i$ generate $G$. Fix $i$. Let $P_i$ be the set of tuples in $H_1 \times \dots \times H_n$ whose $i$-th entry is $e$, a subgroup. Its image $\mu(P_i)$ is a subgroup of $G$, it contains every $H_j$ with $j \ne i$, and it consists of products of elements of those $H_j$; so $\mu(P_i) = \widehat{H}_i$. Let $x \in H_i \cap \widehat{H}_i$. Then $x = \mu(t)$ for the tuple $t$ with $x$ in place $i$ and $e$ elsewhere, and $x = \mu(p)$ for some $p \in P_i$. By injectivity $t = p$, so the $i$-th entry of $t$ is $e$, that is $x = e$. So the family is independent.

*Part 2.* The coordinate subgroups $N_i$ are normal: $N_i$ is the kernel of the homomorphism that replaces the $i$-th entry by $e$ and keeps the others ([[grp.products.factors-in-product]] for two factors; the same map works for $n$). The multiplication map $N_1 \times \dots \times N_n \to G_1 \times \dots \times G_n$ sends the tuple whose $i$-th member has entry $g_i$ in place $i$ to $(g_1, \dots, g_n)$: it is a bijection, and a homomorphism because multiplication in both groups is entry by entry. By (ii) ⇒ (i), the external product is the internal direct product of the $N_i$. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], [[grp.cosets.normal-intersection-and-product]], [[grp.products.product-commutative-associative]], [[grp.products.factors-in-product]].
*Packaging.* A cycle of implications; the middle one by induction on the number $n$ of factors.

<!-- unit: kind=proof id=grp.products.internal-product-of-many.proof-kernel-by-independence of=grp.products.internal-product-of-many check=none -->
**Proof B of (i) ⇒ (ii): the multiplication map, all at once.**

*Idea.* Independence makes the $H_i$ commute in pairs, so $\mu$ is a homomorphism, and it says exactly that the kernel of $\mu$ is trivial.

Assume (i). For $i \ne j$, $H_i \cap H_j \subseteq H_i \cap \widehat{H}_i = \lbrace e \rbrace$, and both are normal, so $H_i$ and $H_j$ commute elementwise by [[grp.products.normal-trivial-intersection-commute]].

*$\mu$ is a homomorphism.* In $\mu(h_1, \dots, h_n)\,\mu(h'_1, \dots, h'_n) = h_1 \cdots h_n h'_1 \cdots h'_n$, move $h'_1$ leftwards past $h_n, \dots, h_2$, which it commutes with, to stand next to $h_1$; then move $h'_2$ past $h_n, \dots, h_3$; and so on. The result is $(h_1 h'_1)(h_2 h'_2) \cdots (h_n h'_n) = \mu(h_1 h'_1, \dots, h_n h'_n)$.

*Kernel.* Suppose $h_1 \cdots h_n = e$. Delete the factors equal to $e$; the rest is a product of non-identity elements from distinct members of the family, and it equals $e$. By [[grp.products.independent-products-nontrivial]] no such product with at least one factor equals $e$, so there are no factors left: every $h_i = e$.

*Image.* The image of $\mu$ is a subgroup containing every $H_i$, so it contains the subgroup they generate, which is $G$. So $\mu$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.products.normal-trivial-intersection-commute]], [[grp.products.independent-products-nontrivial]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A reduces $n$ factors to two and so inherits whichever proof of the two-factor theorem one prefers; it needs condition (iii), which looks at each factor only against those before it, and it proves the whole cycle of equivalences. Proof B uses the full independence condition and the proposition that non-trivial pieces never cancel; it does not induct, and it is the proof that survives for infinite families, where there is no last factor to split off but every element still involves only finitely many members ([[grp.products.internal-direct-sum]]). Proof B shows why independence is the right condition: it is exactly the statement that the kernel of $\mu$ is trivial.

<!-- unit: kind=proof id=grp.products.direct-factor-quotient.proof-projection-kernel of=grp.products.direct-factor-quotient check=none -->
**Proof of the proposition on quotients and normal subgroups of a factor.**

*Idea.* Projection onto $K$ is $\mu^{-1}$ followed by the second coordinate; conjugating by $hk$ moves an element of $H$ only by $h$.

*Part 1.* By [[grp.products.internal-direct-product]], $\mu : H \times K \to G$ is an isomorphism, and $\pi_K$ is $\mu^{-1}$ followed by the projection $(h, k) \mapsto k$; both are homomorphisms, so $\pi_K$ is one. It is well defined because each element of $G$ is $hk$ in one way only. It is surjective since $\pi_K(k) = k$. Its kernel is $\lbrace hk : k = e \rbrace = H$. By [[grp.homs.first-isomorphism]], $G/H \cong K$. Exchanging the roles of $H$ and $K$ gives $G/K \cong H$.

*Part 2.* Let $N \trianglelefteq H$, $n \in N$ and $g \in G$; write $g = hk$. By [[grp.products.normal-trivial-intersection-commute]], $k$ commutes with $n \in H$, so $k n k^{-1} = n$. So $g n g^{-1} = h (k n k^{-1}) h^{-1} = h n h^{-1}$, which lies in $N$ because $N$ is normal in $H$. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], [[grp.products.normal-trivial-intersection-commute]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.quotient-of-internal-product.proof-componentwise-surjection of=grp.products.quotient-of-internal-product check=none -->
**Proof that quotients go factor by factor.**

*Idea.* Do not build a map on the cosets of $N_1 N_2$; build a surjective homomorphism out of $G$ and find that its kernel is $N_1 N_2$.

Let $\varphi : G \to H_1/N_1 \times H_2/N_2$ be $\mu^{-1} : G \to H_1 \times H_2$ (an isomorphism by [[grp.products.internal-direct-product]]) followed by $(h_1, h_2) \mapsto (h_1 N_1, h_2 N_2)$, which is a homomorphism because each component is a quotient map. So $\varphi(h_1 h_2) = (h_1 N_1, h_2 N_2)$ and $\varphi$ is a homomorphism. It is surjective, since each pair of cosets $(h_1 N_1, h_2 N_2)$ is $\varphi(h_1 h_2)$. Its kernel is the set of $h_1 h_2$ with $h_1 \in N_1$ and $h_2 \in N_2$, which is the product set $N_1 N_2$. A kernel is a normal subgroup, so $N_1 N_2 \trianglelefteq G$, and [[grp.homs.first-isomorphism]] gives an isomorphism $G/(N_1 N_2) \to H_1/N_1 \times H_2/N_2$ sending $h_1 h_2 N_1 N_2$ to $\varphi(h_1 h_2) = (h_1 N_1, h_2 N_2)$. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.coprime-normal-subgroups.proof-lagrange-on-intersection of=grp.products.coprime-normal-subgroups check=none -->
**Proof of the coprime criterion.**

*Idea.* The order of $H \cap K$ divides two coprime numbers, so the intersection is trivial; then a count shows that $HK$ fills $G$.

$H \cap K$ is a subgroup of $H$ and of $K$, so by [[grp.cosets.lagrange]] its order divides $|H|$ and $|K|$. These are coprime, so $|H \cap K| = 1$. By the product formula [[grp.cosets.product-formula]], $|HK| = |H| \cdot |K| / |H \cap K| = |G|$. The set $HK$ is contained in the finite set $G$ and has the same size, so $HK = G$. With $H$ and $K$ normal by hypothesis, $G$ is the internal direct product of $H$ and $K$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.product-formula]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-cyclic-coprime-factors check=script -->
**Example (cyclic groups of order $mn$ with $m, n$ coprime).** Let $C_{mn} = \langle c \rangle$ with $\gcd(m, n) = 1$. The subgroups $H = \langle c^n \rangle$ and $K = \langle c^m \rangle$ have orders $m$ and $n$. They are normal because $C_{mn}$ is abelian. Their orders are coprime and multiply to $mn$, so by [[grp.products.coprime-normal-subgroups]] $C_{mn}$ is their internal direct product, and $C_{mn} \cong C_m \times C_n$. For instance $C_6 = \langle c^3 \rangle \times \langle c^2 \rangle$ (orders $2$ and $3$), and $C_{12} = \langle c^4 \rangle \times \langle c^3 \rangle$ (orders $3$ and $4$). In the additive group $\mathbb{Z}/12$ the second reads $\mathbb{Z}/12 = \langle 4 \rangle \oplus \langle 3 \rangle$: every residue is $4a + 3b$ for exactly one $a \in \lbrace 0, 1, 2 \rbrace$ and $b \in \lbrace 0, 1, 2, 3 \rbrace$. This is the Chinese remainder theorem seen from inside ([[grp.products.crt]]).

<!-- unit: kind=example id=grp.products.eg-d6-centre-times-s3 check=script -->
**Example ($D_6$ splits, $D_4$ does not).** Let $D_6 = \langle r, s \rangle$ be the group of the $12$ symmetries of a regular hexagon, with $r$ of order $6$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$. Its elements are $r^i$ and $r^i s$ for $0 \le i \le 5$.

- $H = \langle r^3 \rangle = \lbrace e, r^3 \rbrace$ is the centre of $D_6$: $r^3$ commutes with $r$, and $s r^3 s^{-1} = r^{-3} = r^3$. A central subgroup is normal.
- $K = \langle r^2, s \rangle = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$ has $6$ elements, so index $2$, so it is normal. It is non-abelian, since $s r^2 = r^{-2} s = r^4 s \ne r^2 s$; it is a copy of $S_3$ (the symmetries of the triangle formed by alternate vertices).
- $r^3 \notin K$, so $H \cap K = \lbrace e \rbrace$, and $|H| \cdot |K| = 12$, so $HK = D_6$ by the product formula.

So $D_6$ is the internal direct product of its centre and a copy of $S_3$, and $D_6 \cong C_2 \times S_3$.

The same attempt fails in $D_4 = \langle r, s \rangle$, of order $8$. A decomposition into two proper subgroups needs orders $2$ and $4$, since $|H| \cdot |K| = 8$. The subgroups of order $4$ are $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, and each contains $r^2$. The factor of order $2$ must be normal, and a normal subgroup $\lbrace e, x \rbrace$ of order $2$ is central, because every conjugate of $x$ is an element of order $2$ in it, so is $x$. The centre of $D_4$ is $\lbrace e, r^2 \rbrace$ (a reflection $r^i s$ does not commute with $r$, since $r (r^i s) r^{-1} = r^{i+2} s$). So the factor of order $2$ would be $\lbrace e, r^2 \rbrace$, which meets every subgroup of order $4$. So $D_4$ is not the internal direct product of two proper subgroups. The general pattern is [[grp.products.dihedral-direct-decomposition]] and Exercise 17.

<!-- unit: kind=example id=grp.products.eg-units-mod-8-and-15 check=script -->
**Example (unit groups).** The units modulo $8$ are $1, 3, 5, 7$, and each squares to $1$. The group is abelian, so all its subgroups are normal. With $H = \lbrace 1, 3 \rbrace$ and $K = \lbrace 1, 5 \rbrace$: $H \cap K = \lbrace 1 \rbrace$ and the products are $1, 5, 3, 15 \equiv 7$, all four units. So the unit group modulo $8$ is $H \times K \cong C_2 \times C_2$, and in particular it is not cyclic.

The units modulo $15$ are $1, 2, 4, 7, 8, 11, 13, 14$. Since $11^2 = 121 \equiv 1$, $H = \langle 11 \rangle = \lbrace 1, 11 \rbrace$. Since $7^2 = 49 \equiv 4$, $7^3 \equiv 28 \equiv 13$ and $7^4 \equiv 91 \equiv 1$, $K = \langle 7 \rangle = \lbrace 1, 7, 4, 13 \rbrace$. Then $11 \notin K$, so $H \cap K = \lbrace 1 \rbrace$, and the products $1, 7, 4, 13, 11, 77 \equiv 2, 44 \equiv 14, 143 \equiv 8$ are all eight units. So the unit group modulo $15$ is $\langle 11 \rangle \times \langle 7 \rangle \cong C_2 \times C_4$.

<!-- unit: kind=example id=grp.products.eg-gl-and-scalars check=none -->
**Example (invertible real matrices).** In $G = GL_n(\mathbb{R})$ let $Z$ be the group of scalar matrices $\lambda I$ with $\lambda \ne 0$, and $S = SL_n(\mathbb{R})$, the matrices of determinant $1$. Both are normal: $S$ is the kernel of the determinant, and $Z$ consists of central elements. Since $\det(\lambda I) = \lambda^n$:

- $Z \cap S$ is the set of $\lambda I$ with $\lambda^n = 1$, that is $\lbrace I \rbrace$ when $n$ is odd and $\lbrace I, -I \rbrace$ when $n$ is even.
- A matrix $g$ lies in $ZS$ exactly when $g = \lambda s$ with $\det s = 1$, that is when $\det g = \lambda^n$ for some real $\lambda \ne 0$ (then $s = \lambda^{-1} g$). When $n$ is odd every non-zero real number is an $n$-th power, so $ZS = G$. When $n$ is even, $\lambda^n > 0$, so $ZS$ is the subgroup of matrices with positive determinant, of index $2$.

So for odd $n$, $GL_n(\mathbb{R})$ is the internal direct product of $Z \cong \mathbb{R}^\ast$ and $SL_n(\mathbb{R})$. For even $n$ both conditions fail for this pair. Exercise 19 asks the same question over other fields.

<!-- unit: kind=example id=grp.products.eg-q8-no-pair check=script -->
**Non-example ($Q_8$).** In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ every subgroup is normal ([[grp.cosets.dedekind-group]]), so normality is never the obstacle. But every subgroup other than $\lbrace 1 \rbrace$ contains $-1$: such a subgroup contains some $x \ne 1$, and either $x = -1$ or $x$ is one of $\pm i, \pm j, \pm k$, whose square is $-1$. So no two non-trivial subgroups meet only in $e$, and $Q_8$ is not the internal direct product of two proper subgroups ([[grp.products.q8-is-no-product]]).

<!-- unit: kind=example id=grp.products.eg-integers-indecomposable check=none -->
**Non-example ($\mathbb{Z}$ and $\mathbb{Q}$).** The non-zero subgroups of $\mathbb{Z}$ are $m\mathbb{Z}$ with $m \ge 1$ ([[grp.zoo.z]]), and any two of them, $m\mathbb{Z}$ and $n\mathbb{Z}$, both contain $mn \ne 0$. So $\mathbb{Z}$ is not a direct sum of two non-zero subgroups. The same holds in $\mathbb{Q}$: if $a/b$ and $c/d$ are non-zero elements of two subgroups, written with integers $a, b, c, d$ all non-zero, then $bc \cdot (a/b) = ac = ad \cdot (c/d)$ is a non-zero element of both.

<!-- unit: kind=false-statement id=grp.products.false-one-normal-suffices check=script -->
**False: "if $H \trianglelefteq G$, $HK = G$ and $H \cap K = \lbrace e \rbrace$, then $G \cong H \times K$."** (The hypothesis that $K$ is normal, dropped.)

*Why it is tempting.* The count works: every element is $hk$ in exactly one way, by [[grp.products.unique-representation-iff-trivial-intersection]], which needs no normality at all. So $G$ and $H \times K$ are in bijection, and the bijection looks as if it ought to be an isomorphism.

*Witness.* $G = S_3$, $H = A_3$ and $K = \langle (1\,2) \rangle$, as in the second case of the pair. $S_3$ is not abelian and $C_3 \times C_2$ is, so they are not isomorphic. No smaller witness exists: in an abelian group every subgroup is normal and the recognition theorem applies, so a witness is non-abelian, and the smallest non-abelian group has order $6$.

*Where the argument fails.* In the proof [[grp.products.normal-trivial-intersection-commute.proof-commutator-in-both]], the bracketing $c = (h k h^{-1}) k^{-1}$ needs $h k h^{-1} \in K$, which is normality of $K$. With only $H$ normal, the commutator is known to lie in $H$ and nothing more, so $H$ and $K$ need not commute, and the multiplication map is a bijection but not a homomorphism. What does survive is that $G$ is a semidirect product of $H$ by $K$ ([[grp.products.internal-semidirect-product]]).

<!-- unit: kind=false-statement id=grp.products.false-normal-and-product-suffice check=script -->
**False: "if $H$ and $K$ are normal and $HK = G$, then $(h, k) \mapsto hk$ is an isomorphism $H \times K \to G$."** (The hypothesis $H \cap K = \lbrace e \rbrace$, dropped.)

*Why it is tempting.* Normality is often the hard condition to check, and once it holds it is easy to forget the intersection.

*Witness.* $Q_8$ with $H = \langle i \rangle$ and $K = \langle j \rangle$. Both have index $2$, so both are normal; $|HK| = 4 \cdot 4 / 2 = 8$, so $HK = Q_8$; but $H \cap K = \lbrace \pm 1 \rbrace$. The map is not injective ($H \times K$ has $16$ elements), and it is not even a homomorphism, since $ij = k$ and $ji = -k$. With proper subgroups, order $8$ is the least order of a witness: in each group of order less than $8$ (the cyclic groups, $C_2 \times C_2$ and $S_3$), two proper normal subgroups with product the whole group meet only in $e$.

*Where the argument fails.* Proof A computes the kernel of $\mu$, when $H$ and $K$ commute, as $\lbrace (x, x^{-1}) : x \in H \cap K \rbrace$; here that is not trivial. Worse, the lemma [[grp.products.normal-trivial-intersection-commute]] only puts the commutator in $H \cap K$, and $ij(i^{-1})(j^{-1}) = -1$ is a non-trivial element of it. What survives is Exercise 16: $G/(H \cap K) \cong G/H \times G/K$.

<!-- unit: kind=false-statement id=grp.products.false-pairwise-trivial-suffices check=script -->
**False: "if normal subgroups $H_1, H_2, H_3$ generate $G$ and pairwise meet only in $e$, then $G = H_1 \times H_2 \times H_3$."**

*Why it is tempting.* For two subgroups, trivial intersection is exactly the condition needed, and "pairwise" looks like the natural way to extend it.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ with $H_1 = \langle a \rangle$, $H_2 = \langle b \rangle$, $H_3 = \langle ab \rangle$. All are normal ($V_4$ is abelian), they generate $V_4$, and any two meet in $\lbrace e \rbrace$. But $H_1 \times H_2 \times H_3$ has $8$ elements and $V_4$ has $4$. The family is not independent: $H_3 \subseteq H_1 H_2$, and indeed $a \cdot b \cdot ab = e$ is a product of non-identity elements from distinct members, which [[grp.products.independent-products-nontrivial]] forbids in an independent family.

*Where the argument fails.* Independence asks each member to meet the join of all the others only in $e$, not each other member. It implies pairwise trivial intersections, but not conversely; the induction in [[grp.products.internal-product-of-many.proof-induction-on-factors]] needs $(H_1 H_2) \cap H_3 = \lbrace e \rbrace$, which fails here.

<!-- unit: kind=false-statement id=grp.products.false-quotient-recovers-product check=script -->
**False: "if $H \trianglelefteq G$ and $G/H \cong K$, then $G \cong H \times K$."**

*Why it is tempting.* It is the converse of [[grp.products.direct-factor-quotient]], part 1, and orders match: $|G| = |H| \cdot |K|$.

*Witness.* $G = C_4 = \langle c \rangle$, $H = \langle c^2 \rangle \cong C_2$ and $K = C_2$. Then $G/H \cong C_2 = K$, but $C_4$ is cyclic and $C_2 \times C_2$ is not. Order $4$ is the least possible: in a group of order at most $3$, $H$ is $\lbrace e \rbrace$ or $G$, and then $G \cong H \times K$ does hold.

*Where the argument fails.* To get $G \cong H \times K$ one needs a subgroup of $G$, isomorphic to $G/H$, that is normal and meets $H$ only in $e$. The quotient $G/H$ is a group of cosets, not a subgroup, and $C_4$ has only one subgroup of order $2$, which is $H$ itself. Such a quotient need not even lift to a subgroup meeting $H$ only in $e$; that is the question of complements ([[grp.products.complement]]).

<!-- unit: kind=false-statement id=grp.products.false-mutual-quotients check=script -->
**False: "if $H, K \trianglelefteq G$ with $G/H \cong K$ and $G/K \cong H$, then $G \cong H \times K$."**

*Why it is tempting.* It is the conclusion of [[grp.products.direct-factor-quotient]] in both directions at once, which seems to pin the structure down.

*Witness.* $C_4 = \langle c \rangle$ with $H = K = \langle c^2 \rangle$: both quotients are $C_2$, but $C_4 \not\cong C_2 \times C_2$. With $H \ne K$: $C_8 = \langle c \rangle$, $H = \langle c^2 \rangle \cong C_4$ and $K = \langle c^4 \rangle \cong C_2$. Then $G/H \cong C_2 \cong K$ and $G/K \cong C_4 \cong H$, but $C_8$ has an element of order $8$ and $C_4 \times C_2$ does not ([[grp.products.order-in-product]]).

*Where the argument fails.* Isomorphisms between quotients and subgroups say nothing about how $H$ and $K$ sit relative to each other: in both witnesses $K \subseteq H$, so $H \cap K \ne \lbrace e \rbrace$.

<!-- unit: kind=false-statement id=grp.products.false-swapping-denominators check=script -->
**False: "if $N_1$ and $N_2$ are each normal in both $H_1$ and $H_2$, then $H_1/N_1 \times H_2/N_2 \cong H_1/N_2 \times H_2/N_1$."**

*Why it is tempting.* By [[grp.products.quotient-of-internal-product]], $H_1/N_1 \times H_2/N_2$ is the quotient of $H_1 H_2$ by $N_1 N_2$, and $N_1 N_2 = N_2 N_1$; so the two denominators look interchangeable.

*Witness.* Inside $C_4 = \langle c \rangle$, take $H_1 = C_4$, $H_2 = N_2 = \langle c^2 \rangle$ and $N_1 = \lbrace e \rbrace$. Every subgroup of the abelian group $H_1$ is normal in it, $N_1$ is normal in everything, and $N_2$ is normal in $H_2 = N_2$. Then

$$H_1/N_1 \times H_2/N_2 \cong C_4 \times \lbrace e \rbrace \cong C_4, \qquad H_1/N_2 \times H_2/N_1 \cong C_2 \times C_2 ,$$

and these are not isomorphic. No witness has smaller groups on the two sides: whenever the groups are finite, both sides have order $|H_1| \cdot |H_2| / (|N_1| \cdot |N_2|)$, and $4$ is the least order with two non-isomorphic groups.

*Where the argument fails.* [[grp.products.quotient-of-internal-product]] assumes that $G$ is the internal direct product of $H_1$ and $H_2$ and that $N_i \trianglelefteq H_i$. If $N_1$ were also a subgroup of $H_2$ it would lie in $H_1 \cap H_2 = \lbrace e \rbrace$; so in the internal setting the hypothesis of the false statement forces $N_1 = N_2 = \lbrace e \rbrace$, and the swap holds for an empty reason (Exercise 8). Outside that setting nothing ties $H_1/N_2$ to either factor of the other side: in the witness it is $C_4/\langle c^2 \rangle \cong C_2$, while $H_1/N_1$ is $C_4$.

<!-- unit: kind=false-statement id=grp.products.false-orders-multiply-without-coprime check=script -->
**False: "if $H$ and $K$ are normal subgroups of a finite group $G$ with $|H| \cdot |K| = |G|$, then $G$ is the internal direct product of $H$ and $K$."** (The hypothesis that the orders are coprime, dropped from [[grp.products.coprime-normal-subgroups]].)

*Why it is tempting.* The orders are right, and in many first examples ($C_6$, $C_2 \times C_2$ with two different subgroups of order $2$) the conclusion holds.

*Witness.* $C_4 = \langle c \rangle$ with $H = K = \langle c^2 \rangle$: $2 \cdot 2 = 4$, but $HK = H$. With $H \ne K$: $C_8 = \langle c \rangle$ with $H = \langle c^2 \rangle$ of order $4$ and $K = \langle c^4 \rangle$ of order $2$; $4 \cdot 2 = 8$, but $K \subseteq H$ and $HK = H$. Order $4$ is the least possible, by the same reasoning as for [[grp.products.false-quotient-recovers-product]]: in a group of order at most $3$ the only subgroups are $\lbrace e \rbrace$ and $G$, and the conclusion holds.

*Where the argument fails.* The proof [[grp.products.coprime-normal-subgroups.proof-lagrange-on-intersection]] gets $H \cap K = \lbrace e \rbrace$ from coprimality; without it the intersection can be large, and the product formula then gives $|HK| < |G|$.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.01 form=true-false marking=rule level=1 check=script -->
**Exercise 1.** True or false: $G$ is the internal direct product of $H$ and $K$? Give the reason in each case. Here $C_{12} = \langle c \rangle$, and $D_n = \langle r, s \rangle$ has order $2n$ with $s r s^{-1} = r^{-1}$.

(a) $G = C_{12}$, $H = \langle c^4 \rangle$, $K = \langle c^3 \rangle$.
(b) $G = C_{12}$, $H = \langle c^2 \rangle$, $K = \langle c^3 \rangle$.
(c) $G = D_6$, $H = \langle r^3 \rangle$, $K = \langle r^2, rs \rangle$.
(d) $G = D_4$, $H = \langle r \rangle$, $K = \langle s \rangle$.
(e) $G = Q_8$, $H = \langle i \rangle$, $K = \langle j \rangle$.
(f) $G = S_3 \times C_2$ with $C_2 = \langle a \rangle$, $H = S_3 \times \lbrace e \rbrace$, $K = \langle (e, a) \rangle$.
(g) $G = S_3 \times C_2$, $H = A_3 \times C_2$, $K = \langle ((1\,2), a) \rangle$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) False. (f) True. (g) False.

(a) $H$ has order $3$ and $K$ order $4$; the group is abelian, so both are normal, and the orders are coprime with product $12$. True by [[grp.products.coprime-normal-subgroups]].

(b) $H = \lbrace e, c^2, \dots, c^{10} \rbrace$ has order $6$ and $K = \lbrace e, c^3, c^6, c^9 \rbrace$ order $4$; both contain $c^6$. False: $H \cap K = \langle c^6 \rangle$.

(c) $K = \lbrace e, r^2, r^4, rs, r^3 s, r^5 s \rbrace$: the products $r^{2i} \cdot rs = r^{2i+1} s$ give the three reflections $r^{\text{odd}} s$, and $(rs)^2 = e$. So $|K| = 6$, index $2$, normal. $H = \lbrace e, r^3 \rbrace$ is the centre, normal. $r^3 \notin K$, and $2 \cdot 6 = 12$. True.

(d) $K = \lbrace e, s \rbrace$ is not normal: $r s r^{-1} = r^2 s \notin K$. False. (Here $HK = D_4$ and $H \cap K = \lbrace e \rbrace$, so $D_4$ is a semidirect product of $H$ by $K$.)

(e) $H \cap K = \lbrace \pm 1 \rbrace$. False.

(f) These are the coordinate subgroups of the external product. True by [[grp.products.internal-direct-product]], part 2.

(g) $H$ has index $2$, so it is normal, and $((1\,2), a) \notin H$, so $H \cap K$ is trivial and $HK = G$ by counting. But $K$ is not normal: conjugating $((1\,2), a)$ by $((1\,3), e)$ gives $((1\,3)(1\,2)(1\,3), a) = ((2\,3), a) \notin K$. False.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The same three tests (both normal, product all of $G$, trivial intersection) decide semidirect products when only one subgroup is required to be normal ([[grp.products.internal-semidirect-product]]), and they are run on every group of small order in [[grp.classification.order-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.02 form=compute marking=rule level=1 check=script -->
**Exercise 2.** List all ordered pairs $(H, K)$ of subgroups of the additive group $\mathbb{Z}/12$ such that $\mathbb{Z}/12 = H \oplus K$ internally.

<details>
<summary>Solution</summary>

**Answer.** Four pairs: $(0, \mathbb{Z}/12)$, $(\mathbb{Z}/12, 0)$, $(\langle 4 \rangle, \langle 3 \rangle)$ and $(\langle 3 \rangle, \langle 4 \rangle)$.

$\mathbb{Z}/12$ is cyclic, so it has exactly one subgroup of each order dividing $12$: $\langle 12/d \rangle$ of order $d$ ([[grp.foundations.subgroups-of-cyclic]]). All are normal. For $H \oplus K = \mathbb{Z}/12$ we need $H \cap K = 0$ and then $|H| \cdot |K| = 12$ by the product formula. The possible orders are $(1, 12)$, $(2, 6)$, $(3, 4)$ and their reverses. Orders $1$ and $12$ give the trivial pairs. Orders $2$ and $6$ give $\langle 6 \rangle$ and $\langle 2 \rangle$, and $6 \in \langle 2 \rangle$, so they share the non-zero element $6$. Orders $3$ and $4$ give $\langle 4 \rangle$ and $\langle 3 \rangle$, which meet only in $0$ because the order of the intersection divides $\gcd(3, 4) = 1$.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The orders $(2, 6)$ fail because the subgroups of a cyclic group form a chain under divisibility; in a cyclic group of prime power order every two non-trivial subgroups meet, which is used in Exercise 20. The general count is [[grp.products.crt-prime-powers]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.03 form=compute marking=rule level=2 check=script -->
**Exercise 3.** How many ordered pairs $(H, K)$ of subgroups of $G = C_3 \times C_3$ satisfy $G = H \times K$ internally? Given one subgroup $H$ of order $3$, how many $K$ make $G = H \times K$? Then answer the first question for $C_p \times C_p$, $p$ prime.

<details>
<summary>Solution</summary>

**Answer.** $14$ pairs. Given $H$ of order $3$, there are $3$ choices of $K$. For $C_p \times C_p$: $p(p + 1) + 2$ pairs.

*The subgroups.* By Lagrange's theorem a subgroup has order $1$, $3$ or $9$. Every non-identity element of $C_3 \times C_3$ has order $3$ (its order is the lcm of orders dividing $3$). A subgroup of order $3$ is cyclic, and contains exactly $2$ non-identity elements, each generating it; two different subgroups of order $3$ share no non-identity element. So the $8$ non-identity elements fall into $8/2 = 4$ subgroups of order $3$.

*The pairs.* The group is abelian, so all subgroups are normal. A pair needs $|H| \cdot |K| = 9$ and $H \cap K$ trivial: either one of them is trivial and the other is $G$ (2 pairs), or both have order $3$ and are distinct, since two distinct subgroups of prime order meet only in $e$. There are $4 \cdot 3 = 12$ ordered pairs of distinct subgroups of order $3$. Total $14$. For a fixed $H$ of order $3$, any of the other $3$ subgroups of order $3$ is a complement.

*For $C_p \times C_p$.* The same argument gives $(p^2 - 1)/(p - 1) = p + 1$ subgroups of order $p$, hence $(p + 1)p$ ordered pairs of distinct ones, plus the $2$ trivial pairs.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The count of subgroups of order $p$ is [[grp.products.subgroups-of-cp-squared]]. That a direct factor has many direct complements is [[grp.products.false-factor-unique-as-subgroup]]; the complements are all isomorphic, which is [[grp.products.complements-are-isomorphic]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.04 form=fill-step marking=rule level=1 check=none -->
**Exercise 4.** Supply the missing step, with its reason.

> Let $H$ and $K$ be normal subgroups of $G$ with $H \cap K = \lbrace e \rbrace$, let $h \in H$ and $k \in K$, and put $c = h k h^{-1} k^{-1}$.
> (1) $c = h \cdot (k h^{-1} k^{-1})$, and $k h^{-1} k^{-1} \in H$ because $H$ is normal; so $c \in H$.
> (2) $\underline{\qquad\qquad}$
> (3) So $c \in H \cap K = \lbrace e \rbrace$, and $hk = kh$.

<details>
<summary>Solution</summary>

**Answer.** (2) $c = (h k h^{-1}) \cdot k^{-1}$, and $h k h^{-1} \in K$ because $K$ is normal and $k \in K$; so $c$ is a product of two elements of $K$, and $c \in K$.

Step (3) needs $c$ in both subgroups. Step (1) gave $H$; the missing step brackets the same four letters the other way to get $K$. The last clause of (3) multiplies $c = e$ on the right by $kh$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** The same bracketing proves $[H, K] \le H \cap K$ for any normal $H$ and $K$ ([[grp.solvable.commutator]]), and in [[grp.nilpotent.coprime-orders-commute]] it shows that normal subgroups of coprime orders commute.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.05 form=find-flaw marking=rule level=2 check=script -->
**Exercise 5.** The following argument claims to show that $S_3 \cong C_3 \times C_2$. Exactly one step is wrong. Which, and why?

> Let $H = A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $K = \lbrace e, (1\,2) \rbrace$.
> (1) $H$ is normal in $S_3$, since it has index $2$.
> (2) $H \cap K = \lbrace e \rbrace$, since $(1\,2) \notin A_3$.
> (3) $|HK| = |H| \cdot |K| / |H \cap K| = 6$, so $HK = S_3$.
> (4) So every element of $S_3$ is $hk$ in exactly one way.
> (5) For $h, h' \in H$ and $k, k' \in K$: $(hk)(h'k') = (hh')(kk')$, since $k$ and $h'$ commute.
> (6) So $(h, k) \mapsto hk$ is a bijective homomorphism $H \times K \to S_3$, and $S_3 \cong C_3 \times C_2$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Steps (1) to (4) are correct: (4) is [[grp.products.unique-representation-iff-trivial-intersection]], which needs no normality. Step (5) says that elements of $K$ commute with elements of $H$, which would follow from [[grp.products.normal-trivial-intersection-commute]] if both subgroups were normal; but $K$ is not normal. It is false: $(1\,2)(1\,2\,3) = (2\,3)$ while $(1\,2\,3)(1\,2) = (1\,3)$. Step (6) would be correct if (5) were. The conclusion is false, as $S_3$ is not abelian.

**Techniques.** None from the registry. Each step is tested against the hypotheses that the cited result needs.

**Where else.** The same unjustified swap is the flaw in [[grp.products.false-one-normal-suffices]]; with only one subgroup normal, the correct conclusion is a semidirect product, [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.06 form=order-lines marking=rule level=2 check=none -->
**Exercise 6.** Let $H_1, \dots, H_n$ be normal subgroups of $G$ with $G = H_1 \cdots H_n$ and $(H_1 \cdots H_{k-1}) \cap H_k = \lbrace e \rbrace$ for $k = 2, \dots, n$. The lines below, put in the right order, prove that $\mu : H_1 \times \dots \times H_n \to G$, $(h_1, \dots, h_n) \mapsto h_1 \cdots h_n$, is an isomorphism. One line does not belong. Give the order and name that line.

- **A.** Let $M = H_1 \cdots H_{n-1}$. As a product of normal subgroups, $M$ is a normal subgroup of $G$.
- **B.** For $n = 1$ we have $G = H_1$, and $\mu$ is the identity map.
- **C.** Inside $M$ the subgroups $H_1, \dots, H_{n-1}$ are normal, their product is $M$, and they meet the intersection condition; so by the induction hypothesis $\mu' : H_1 \times \dots \times H_{n-1} \to M$, $(h_1, \dots, h_{n-1}) \mapsto h_1 \cdots h_{n-1}$, is an isomorphism.
- **D.** $M$ and $H_n$ are normal in $G$, $M H_n = G$ and $M \cap H_n = \lbrace e \rbrace$, so the multiplication map $\nu : M \times H_n \to G$ is an isomorphism, and $\nu(\mu'(h_1, \dots, h_{n-1}), h_n) = h_1 \cdots h_n$.
- **E.** So $\mu$ is the composite of $\mu' \times \mathrm{id}$ and $\nu$, both isomorphisms, and is an isomorphism.
- **F.** Since the $H_i$ pairwise meet only in $e$, they are independent.
- **G.** Now let $n \ge 2$ and suppose the statement holds for $n - 1$ normal subgroups of any group.

<details>
<summary>Solution</summary>

**Answer.** B, G, A, C, D, E. Line F does not belong.

B is the base case and G the inductive hypothesis, which begins "now" and so follows B. A needs $n \ge 2$, from G, to define $M$. C uses $M$; D uses $\mu'$, which C defines; E uses $\nu$ from D. Line F is not used, and it is false in general: [[grp.products.false-pairwise-trivial-suffices]].

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** This is [[grp.products.internal-product-of-many.proof-induction-on-factors]]. The same reduction, one factor at a time, builds an iterated semidirect product in [[grp.products.semidirect-iterated]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.07 form=example-hunt marking=rule level=2 check=script -->
**Exercise 7.** (a) Find a group $G$ and subgroups $H$, $K$ with $H \cap K = \lbrace e \rbrace$ such that some element of $H$ does not commute with some element of $K$. What is the least possible order of $G$? (b) Find such an example in which $H$ is normal.

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$ with $H = \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$; the least order is $6$. (b) $S_3$ with $H = A_3$ and $K = \langle (1\,2) \rangle$.

(a) $H \cap K = \lbrace e \rbrace$, and $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$. If two elements do not commute the group is not abelian, and every group of order less than $6$ is abelian (orders $1, 2, 3, 5$ give cyclic groups, and a group of order $4$ is $C_4$ or $C_2 \times C_2$, Exercise 11). So $6$ is least.

(b) $A_3$ has index $2$, so it is normal; $A_3 \cap K = \lbrace e \rbrace$; and $(1\,2)(1\,2\,3) = (2\,3) \ne (1\,3) = (1\,2\,3)(1\,2)$. So one normal subgroup is not enough: the lemma [[grp.products.normal-trivial-intersection-commute]] needs both.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** $S_3$ is the smallest witness for [[grp.products.false-one-normal-suffices]] and for [[grp.cosets.false-permuting-means-commuting]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.08 form=true-false marking=rule level=2 check=none -->
**Exercise 8.** Let $H_1, H_2, N_1, N_2$ be subgroups of a group, with $N_1$ and $N_2$ each normal in both $H_1$ and $H_2$. True or false: $H_1/N_1 \times H_2/N_2 \cong H_1/N_2 \times H_2/N_1$,

(a) when the ambient group is the internal direct product of $H_1$ and $H_2$;
(b) when $H_1 = H_2$;
(c) when $N_1 = N_2$;
(d) when $H_1$ and $H_2$ are finite and $|H_1| \cdot |H_2| < 4 |N_1| \cdot |N_2|$;
(e) when $N_1 \le N_2$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) True. (e) False.

(a) $N_1$ is a subgroup of $H_1$ and of $H_2$, so $N_1 \subseteq H_1 \cap H_2 = \lbrace e \rbrace$; likewise $N_2 = \lbrace e \rbrace$. Both sides are $H_1 \times H_2$, up to the isomorphisms $H_i \cong H_i/\lbrace e \rbrace$. The statement is true and says nothing.

(b) With $H = H_1 = H_2$ the two sides are $H/N_1 \times H/N_2$ and $H/N_2 \times H/N_1$, which are isomorphic by swapping the factors ([[grp.products.product-commutative-associative]]).

(c) With $N_1 = N_2$ the two sides are the same group.

(d) Each side has order $|H_1/N_1| \cdot |H_2/N_2| = |H_1| \cdot |H_2| / (|N_1| \cdot |N_2|)$, by Lagrange's theorem, and the same holds for the other side. So both sides have the same order, here $1$, $2$ or $3$. Up to isomorphism there is only one group of each of these orders (a group of prime order is cyclic, [[grp.cosets.prime-order-cyclic]]), so the sides are isomorphic.

(e) The witness of [[grp.products.false-swapping-denominators]] has $N_1 = \lbrace e \rbrace \le N_2$: inside $C_4 = \langle c \rangle$, $H_1 = C_4$, $H_2 = N_2 = \langle c^2 \rangle$, and the two sides are $C_4$ and $C_2 \times C_2$.

**Techniques.** [[tech.drop-a-hypothesis]].

**Where else.** Part (a) is the setting of [[grp.products.quotient-of-internal-product]], where the true statement has $N_i \trianglelefteq H_i$ only; part (d) is the reason the witness in [[grp.products.false-swapping-denominators]] is the smallest one.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.09 form=prove marking=judged level=2 check=none -->
**Exercise 9.** Let $G_1$, $G_2$ be groups and $H_i \trianglelefteq G_i$ for $i = 1, 2$. Prove that $H_1 \times H_2$ is a normal subgroup of $G_1 \times G_2$ and that $(G_1 \times G_2)/(H_1 \times H_2) \cong G_1/H_1 \times G_2/H_2$.

<details>
<summary>Solution</summary>

Define $\varphi : G_1 \times G_2 \to G_1/H_1 \times G_2/H_2$ by $\varphi(g_1, g_2) = (g_1 H_1, g_2 H_2)$. Each component is a quotient map followed by a projection, so $\varphi$ is a homomorphism: $\varphi((g_1, g_2)(g'_1, g'_2)) = (g_1 g'_1 H_1, g_2 g'_2 H_2) = \varphi(g_1, g_2)\varphi(g'_1, g'_2)$. It is surjective: $(g_1 H_1, g_2 H_2) = \varphi(g_1, g_2)$. Its kernel is the set of $(g_1, g_2)$ with $g_1 H_1 = H_1$ and $g_2 H_2 = H_2$, that is $g_1 \in H_1$ and $g_2 \in H_2$; so the kernel is $H_1 \times H_2$. A kernel is normal, and [[grp.homs.first-isomorphism]] gives the isomorphism. $\blacksquare$

Inside $G = G_1 \times G_2$, which is the internal direct product of $G_1 \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times G_2$, this is [[grp.products.quotient-of-internal-product]] with $N_1 = H_1 \times \lbrace e \rbrace$ and $N_2 = \lbrace e \rbrace \times H_2$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** The same pattern identifies $(G \times H)/(G \times \lbrace e \rbrace)$ with $H$ in [[grp.products.factors-in-product]], and the quotient of a semidirect product by a normal subgroup of the normal factor in [[grp.products.semidirect-intermediate-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.10 form=prove marking=judged level=2 check=none -->
**Exercise 10.** Let $H$, $K$, $L$ be normal subgroups of $G$ with $H \cap K = \lbrace e \rbrace$ and $\langle H, K \rangle \cap L = \lbrace e \rbrace$. Prove that the family $H, K, L$ is independent.

<details>
<summary>Solution</summary>

Normal subgroups multiply to normal subgroups, so the join of any two of $H$, $K$, $L$ is their product set ([[grp.cosets.normal-intersection-and-product]]), and the product sets permute: $HK = KH$ and so on. We need three intersections to be trivial.

*$L \cap HK$.* This is the hypothesis.

*$H \cap KL$.* Let $h = kl$ with $h \in H$, $k \in K$, $l \in L$. Then $l = k^{-1} h \in KH = HK$, so $l \in HK \cap L = \lbrace e \rbrace$. So $h = k \in H \cap K = \lbrace e \rbrace$.

*$K \cap HL$.* Let $k = hl$. Then $l = h^{-1} k \in HK$, so again $l = e$, and $k = h \in H \cap K = \lbrace e \rbrace$. $\blacksquare$

So the product $HKL$ is the internal direct product of $H$, $K$ and $L$, by [[grp.products.internal-product-of-many]]; the hypotheses are condition (iii) of that theorem, and the exercise shows directly that (iii) gives independence for three factors.

**Techniques.** None from the registry. Each intersection is reduced to the hypotheses by solving the equation for the element of $L$.

**Where else.** The same "solve for one factor" move proves [[grp.products.unique-representation-iff-trivial-intersection]], and the general form is (iii) ⇒ (i) in [[grp.products.internal-product-of-many]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.11 form=prove marking=judged level=2 check=none -->
**Exercise 11.** (a) Prove that a group of order $4$ is isomorphic to $C_4$ or to $C_2 \times C_2$. (b) Let $p$ be a prime and $G$ an abelian group of order $p^2$ with two different subgroups of order $p$. Prove that $G \cong C_p \times C_p$.

<details>
<summary>Solution</summary>

(a) Let $|G| = 4$. By Lagrange's theorem the order of each element divides $4$. If some element has order $4$, it generates $G$ and $G \cong C_4$. Otherwise every element other than $e$ has order $2$, so $x^2 = e$ for all $x$, and $G$ is abelian ([[grp.foundations.exponent-two-abelian]]). Choose distinct non-identity elements $a$ and $b$, and let $H = \langle a \rangle = \lbrace e, a \rbrace$ and $K = \langle b \rangle = \lbrace e, b \rbrace$. They are normal, as $G$ is abelian, and $H \cap K = \lbrace e \rbrace$ as $a \ne b$. By the product formula $|HK| = 4$, so $HK = G$. So $G$ is the internal direct product of $H$ and $K$, and $G \cong C_2 \times C_2$ by [[grp.products.internal-direct-product]].

(b) Let $H \ne K$ have order $p$. $H \cap K$ is a subgroup of $H$, so its order is $1$ or $p$; it is not $p$, since then $H = H \cap K = K$. So $H \cap K = \lbrace e \rbrace$, $|HK| = p^2$ and $HK = G$. $H$ and $K$ are normal, as $G$ is abelian. So $G \cong H \times K$, and each factor is cyclic of order $p$ ([[grp.cosets.prime-order-cyclic]]). $\blacksquare$

The two hypotheses of (b) cost nothing: every group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), and if it is not cyclic, each of its $p^2 - 1$ non-identity elements has order $p$, so it has $(p^2 - 1)/(p - 1) = p + 1 \ge 3$ subgroups of order $p$.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same count settles groups of order $p^2$ in [[grp.pgroups.order-p-squared-classification]], and $C_2 \times C_2$ is the data sheet [[grp.zoo.v4]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.12 form=prove marking=judged level=2 check=script -->
**Exercise 12.** Let $p \ne q$ be primes and let $G$ be a group of order $pq$ with a normal subgroup $P$ of order $p$ and a normal subgroup $Q$ of order $q$. Prove that $G$ is cyclic. For which of the orders $15$, $35$ and $77$ is the hypothesis automatic?

<details>
<summary>Solution</summary>

$|P| = p$ and $|Q| = q$ are coprime with product $|G|$, and both subgroups are normal, so $G$ is the internal direct product of $P$ and $Q$ by [[grp.products.coprime-normal-subgroups]]. Let $x$ generate $P$ and $y$ generate $Q$ (groups of prime order are cyclic). By [[grp.products.normal-trivial-intersection-commute]], $xy = yx$. Commuting elements of coprime orders $p$ and $q$ have product of order $pq$ ([[grp.foundations.commuting-coprime-orders]]). So $xy$ generates $G$, which is cyclic. $\blacksquare$

The hypothesis is automatic for all three. For $p < q$, the number of subgroups of order $q$ divides $p$ and is $1$ modulo $q$, so it is $1$; the number of subgroups of order $p$ divides $q$ and is $1$ modulo $p$, so it is $1$ unless $q \equiv 1 \pmod p$. Here $5 \not\equiv 1 \pmod 3$, $7 \not\equiv 1 \pmod 5$ and $11 \not\equiv 1 \pmod 7$. A subgroup that is the only one of its order is normal. So every group of order $15$, $35$ or $77$ is cyclic.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The counting of subgroups of prime order is [[grp.sylow.counting]]; the full statement for groups of order $pq$ is [[grp.sylow.order-pq]], and the case $q \equiv 1 \pmod p$ gives a non-abelian group, built in [[grp.products.nonabelian-group-of-order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.13 form=prove marking=judged level=2 check=none -->
**Exercise 13.** Let $G$ be the internal direct product of $H$ and $K$.

(a) Prove that $Z(G)$ is the internal direct product of $Z(H)$ and $Z(K)$.
(b) Prove that every subgroup $L$ with $H \le L \le G$ is the internal direct product of $H$ and $L \cap K$.

<details>
<summary>Solution</summary>

Recall that elements of $H$ commute with elements of $K$ ([[grp.products.normal-trivial-intersection-commute]]) and that each $g \in G$ is $hk$ in exactly one way.

(a) *$Z(G) \subseteq Z(H) Z(K)$.* Let $z = hk \in Z(G)$. For $h' \in H$, $z h' = h' z$ reads $h k h' = h' h k$; since $k h' = h' k$, the left side is $h h' k$, and cancelling $k$ gives $h h' = h' h$. So $h \in Z(H)$. In the same way $k \in Z(K)$.

*$Z(H) Z(K) \subseteq Z(G)$.* Let $h_0 \in Z(H)$ and $g = hk \in G$. Then $h_0 h k = h h_0 k = h k h_0$, using $h_0 \in Z(H)$ and then that $h_0$ commutes with $k$. So $h_0 \in Z(G)$; likewise $Z(K) \subseteq Z(G)$, and $Z(G)$, being a subgroup, contains their products.

So $Z(G) = Z(H) Z(K)$. Both factors are normal in the abelian group $Z(G)$, and $Z(H) \cap Z(K) \subseteq H \cap K = \lbrace e \rbrace$.

(b) *$L = H(L \cap K)$.* Let $l \in L$ and write $l = hk$. Then $k = h^{-1} l$, and $h^{-1} \in H \subseteq L$, so $k \in L \cap K$. The reverse inclusion holds because $H$ and $L \cap K$ lie in $L$.

*The other conditions.* $H$ is normal in $G$, hence in $L$. $L \cap K$ is normal in $L$: for $l \in L$, $l (L \cap K) l^{-1} \subseteq L \cap l K l^{-1} = L \cap K$. And $H \cap (L \cap K) \subseteq H \cap K = \lbrace e \rbrace$. $\blacksquare$

**Techniques.** [[tech.apply-dedekind-modular-law]].

**Where else.** Part (b) is the modular law [[grp.cosets.dedekind-law]] for $H \le L$; the same move gives [[grp.products.semidirect-intermediate-subgroups]]. Part (a) for external products is [[grp.products.centre-of-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.14 form=prove marking=judged level=2 check=none -->
**Exercise 14.** Let $A$ be an abelian group, written additively, and let $m, n \ge 1$ be coprime integers such that $mn \cdot a = 0$ for every $a \in A$. Let $A[m] = \lbrace a \in A : m a = 0 \rbrace$ and $A[n] = \lbrace a \in A : n a = 0 \rbrace$. Prove that $A = A[m] \oplus A[n]$ internally.

<details>
<summary>Solution</summary>

$A[m]$ is a subgroup: it contains $0$, and if $ma = mb = 0$ then $m(a - b) = 0$. Likewise $A[n]$. Both are normal, as $A$ is abelian.

Since $\gcd(m, n) = 1$ there are integers $u$, $v$ with $um + vn = 1$. Let $a \in A$. Then

$$a = um \cdot a + vn \cdot a .$$

The element $um \cdot a$ lies in $A[n]$, because $n \cdot (um \cdot a) = u \cdot (mn \cdot a) = 0$; and $vn \cdot a$ lies in $A[m]$, because $m \cdot (vn \cdot a) = v \cdot (mn \cdot a) = 0$. So $A = A[m] + A[n]$.

If $a \in A[m] \cap A[n]$, then $a = u \cdot (m a) + v \cdot (n a) = 0$. So the intersection is $0$, and $A = A[m] \oplus A[n]$. $\blacksquare$

For $A = \mathbb{Z}/12$ with $m = 3$, $n = 4$ this gives $A[3] = \langle 4 \rangle$ and $A[4] = \langle 3 \rangle$, the decomposition of [[grp.products.eg-cyclic-coprime-factors]].

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** Repeating the split one prime at a time gives [[grp.abelian.primary-decomposition]]; the same identity $1 = um + vn$ splits an element of order $mn$ into commuting parts of orders $m$ and $n$ in [[grp.foundations.coprime-factorisation]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.15 form=prove marking=judged level=2 check=script -->
**Exercise 15.** (a) Let $G$ be the internal direct product of $H$ and $K$, and let $H$ be the internal direct product of $A$ and $B$. Prove that $G$ is the internal direct product of $A$ and $BK$. So a direct factor of a direct factor of $G$ is a direct factor of $G$.
(b) In $D_4 = \langle r, s \rangle$ (order $8$, $s r s^{-1} = r^{-1}$), let $V = \lbrace e, r^2, s, r^2 s \rbrace$ and $T = \lbrace e, s \rbrace$. Show that $T \trianglelefteq V \trianglelefteq D_4$ but $T$ is not normal in $D_4$. Why does this not contradict (a), or [[grp.products.direct-factor-quotient]]?

<details>
<summary>Solution</summary>

(a) $A$ and $B$ are normal in $H$, so by [[grp.products.direct-factor-quotient]], part 2, they are normal in $G$. $K$ is normal in $G$, so $BK$ is a normal subgroup of $G$ ([[grp.cosets.normal-intersection-and-product]]). Next, $A(BK) = (AB)K = HK = G$. Finally let $x \in A \cap BK$, say $x = a = bk$. Then $b^{-1} a = k$ lies in $H \cap K = \lbrace e \rbrace$, so $k = e$ and $a = b \in A \cap B = \lbrace e \rbrace$. So $G$ is the internal direct product of $A$ and $BK$. $\blacksquare$

(b) $V$ has index $2$ in $D_4$, so it is normal. $V$ is abelian ($r^2$ is central, and $s \cdot r^2 s = r^{-2} = r^2 = r^2 s \cdot s$), so $T \trianglelefteq V$. But $r s r^{-1} = r \cdot r s = r^2 s \notin T$, so $T$ is not normal in $D_4$. There is no contradiction, because $V$ is normal but not a direct factor of $D_4$: by [[grp.products.eg-d6-centre-times-s3]], $D_4$ is not the internal direct product of two proper subgroups. Normality passes down through direct factors, not through normal subgroups in general ([[grp.cosets.false-normality-transitive]]).

**Techniques.** None from the registry. Part (a) checks the three conditions of the definition, and part (b) computes one conjugate.

**Where else.** The same passage of normality through a factor gives [[grp.products.quotient-of-internal-product]]; for semidirect products the analogue is [[grp.products.semidirect-iterated]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.16 form=example-hunt marking=rule level=3 check=script -->
**Exercise 16.** (a) Find an abelian group $G$ with proper subgroups $H$ and $K$ such that $HK = G$ and $H \cap K \ne \lbrace e \rbrace$. For your example, find $G/(H \cap K)$ up to isomorphism.
(b) Prove that whenever $H$ and $K$ are normal subgroups of a group $G$ with $HK = G$,

$$G/(H \cap K) \cong G/H \times G/K \cong H/(H \cap K) \times K/(H \cap K) .$$

<details>
<summary>Solution</summary>

**Answer to (a).** One example: $G = \mathbb{Z}/12$, $H = \langle 2 \rangle$ (order $6$), $K = \langle 3 \rangle$ (order $4$). Then $H + K$ contains $3 - 2 = 1$, so $H + K = G$, and $H \cap K = \langle 6 \rangle$, of order $2$. The quotient $G/\langle 6 \rangle$ has order $6$ and is generated by the coset of $1$, so it is $C_6$. As (b) predicts, $G/H \cong C_2$ and $G/K \cong C_3$, and $C_2 \times C_3 \cong C_6$.

(b) Let $\psi : G \to G/H \times G/K$, $\psi(g) = (gH, gK)$, a homomorphism because each component is a quotient map. Its kernel is the set of $g$ with $g \in H$ and $g \in K$, that is $H \cap K$. It is surjective: given $(aH, bK)$, write $a = h_1 k_1$ and $b = h_2 k_2$ using $G = HK$, and let $g = h_2 k_1$. Then $a^{-1} g = k_1^{-1} (h_1^{-1} h_2) k_1 \in H$, because $H$ is normal, and $b^{-1} g = k_2^{-1} k_1 \in K$. So $gH = aH$ and $gK = bK$. By [[grp.homs.first-isomorphism]], $G/(H \cap K) \cong G/H \times G/K$. For the second isomorphism, $G/H = HK/H \cong K/(H \cap K)$ and $G/K = KH/K \cong H/(H \cap K)$ by [[grp.homs.second-isomorphism]], and the factors can be swapped. $\blacksquare$

When $H \cap K = \lbrace e \rbrace$ this is Proof B of the recognition theorem.

**Techniques.** [[tech.map-into-a-product-by-components]].

**Where else.** With $G = \mathbb{Z}$, $H = m\mathbb{Z}$ and $K = n\mathbb{Z}$ for coprime $m, n$, this is the Chinese remainder theorem [[grp.products.crt]]; without the hypothesis $HK = G$ the map is still injective on $G/(H \cap K)$, which is how [[grp.cosets.poincare]] bounds an index.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.17 form=prove marking=judged level=2 check=none -->
**Exercise 17.** Let $m \ge 3$ be odd, $n = 2m$, and $D_n = \langle r, s \rangle$ with $r$ of order $n$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$. Prove that $D_n$ is the internal direct product of $\langle r^m \rangle$ and $\langle r^2, s \rangle$, and deduce that $D_n \cong C_2 \times D_m$.

<details>
<summary>Solution</summary>

Let $Z = \langle r^m \rangle = \lbrace e, r^m \rbrace$ and $K = \langle r^2, s \rangle$.

*$Z$ is normal.* $r^m$ commutes with $r$, and $s r^m s^{-1} = r^{-m} = r^m$ because $r^{2m} = e$. So $r^m$ commutes with both generators, hence with everything, and a central subgroup is normal.

*$K$ and its order.* Put $\rho = r^2$, of order $n / \gcd(n, 2) = m$, and note $s \rho s^{-1} = r^{-2} = \rho^{-1}$. Every element of $K$ is a word in $\rho$ and $s$, and the relation $s \rho = \rho^{-1} s$ moves each $s$ to the right; so $K = \lbrace \rho^i, \rho^i s : 0 \le i < m \rbrace$. These $2m$ elements are distinct, since the $r^{2i}$ are distinct rotations and the $r^{2i} s$ distinct reflections. So $|K| = 2m = n$, half of $|D_n| = 2n$, and $K$ is normal, having index $2$. It is generated by $\rho$ of order $m$ and $s$ of order $2$ with $s \rho s^{-1} = \rho^{-1}$, and has order $2m$, so $K \cong D_m$ ([[grp.zoo.dn]]).

*Intersection.* The rotations in $K$ form $\langle r^2 \rangle$, of odd order $m$. The element $r^m$ has order $2$, which does not divide $m$, so $r^m \notin \langle r^2 \rangle$ by Lagrange's theorem; and $r^m$ is not a reflection. So $Z \cap K = \lbrace e \rbrace$.

*Product.* $|Z| \cdot |K| = 2 \cdot 2m = 2n = |D_n|$, so $ZK = D_n$. By [[grp.products.internal-direct-product]], $D_n \cong Z \times K \cong C_2 \times D_m$. $\blacksquare$

When $m$ is even, $r^m = (r^2)^{m/2}$ lies in $K$ and this decomposition fails; that no decomposition then exists is [[grp.products.dihedral-direct-decomposition]].

**Techniques.** [[tech.recognise-a-product-from-inside]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The case $m = 3$ is [[grp.products.eg-d6-centre-times-s3]]. The same recognition, with only one factor normal, writes $D_n$ as a semidirect product in [[grp.products.dihedral-as-semidirect]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.18 form=prove marking=judged level=3 check=none -->
**Exercise 18.** Let $G$ be a finite group of order $p_1^{a_1} \cdots p_r^{a_r}$, with $p_1, \dots, p_r$ distinct primes and each $a_i \ge 1$. Suppose that for each $i$ the group $G$ has a normal subgroup $P_i$ of order $p_i^{a_i}$. Prove that $G \cong P_1 \times \dots \times P_r$.

<details>
<summary>Solution</summary>

We check condition (iii) of [[grp.products.internal-product-of-many]] for the normal subgroups $P_1, \dots, P_r$, proving by induction on $k$ that the normal subgroup $M_k = P_1 \cdots P_k$ has order $p_1^{a_1} \cdots p_k^{a_k}$ and that $M_{k-1} \cap P_k = \lbrace e \rbrace$ for $k \ge 2$.

For $k = 1$, $M_1 = P_1$. Let $k \ge 2$ and suppose $|M_{k-1}| = p_1^{a_1} \cdots p_{k-1}^{a_{k-1}}$. This number is coprime to $|P_k| = p_k^{a_k}$, since $p_k$ is none of $p_1, \dots, p_{k-1}$. The order of $M_{k-1} \cap P_k$ divides both, by Lagrange's theorem, so it is $1$. The product formula then gives $|M_k| = |M_{k-1}| \cdot |P_k| = p_1^{a_1} \cdots p_k^{a_k}$. $M_k$ is a subgroup, being a product of normal subgroups.

For $k = r$, $|M_r| = |G|$, so $M_r = P_1 \cdots P_r = G$. With the intersections trivial, (iii) holds, and $\mu : P_1 \times \dots \times P_r \to G$ is an isomorphism. $\blacksquare$

The subgroups $P_i$ are the Sylow subgroups of $G$. A Sylow subgroup is normal exactly when it is the only one ([[grp.sylow.normal-iff-unique]]), so the exercise says: a finite group in which every Sylow subgroup is normal is the direct product of its Sylow subgroups.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], [[tech.compare-sizes-to-force-equality]].

**Where else.** This is one half of [[grp.nilpotent.direct-product-of-sylows]] and of the characterisation [[grp.nilpotent.finite-characterisation]]; for abelian groups it is [[grp.abelian.primary-decomposition]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.19 form=explore marking=judged level=3 check=none -->
**Exercise 19.** Let $F$ be a field, $n \ge 1$, $Z$ the group of non-zero scalar $n \times n$ matrices, and $S = SL_n(F)$.

(a) Show that $Z$ and $S$ are normal in $GL_n(F)$.
(b) Describe $Z \cap S$ and $ZS$ in terms of the map $p_n : F^\ast \to F^\ast$, $\lambda \mapsto \lambda^n$.
(c) Decide whether $GL_n(F)$ is the internal direct product of $Z$ and $S$ when $F$ is $\mathbb{C}$, $\mathbb{Q}$ and a finite field $\mathbb{F}_q$. State a criterion for a general field, and prove it.

<details>
<summary>Solution</summary>

(a) $S$ is the kernel of the homomorphism $\det : GL_n(F) \to F^\ast$, so it is normal. A scalar matrix commutes with every matrix, so $Z$ lies in the centre, and a central subgroup is normal.

(b) $\det(\lambda I) = \lambda^n$. So $Z \cap S = \lbrace \lambda I : \lambda^n = 1 \rbrace$, which corresponds to the kernel of $p_n$. A matrix $g$ is $\lambda s$ with $s \in S$ exactly when $\det g = \lambda^n$ (if so, $s = \lambda^{-1} g$ has determinant $1$). So $ZS = \lbrace g : \det g \in p_n(F^\ast) \rbrace$, and $ZS = GL_n(F)$ exactly when $p_n$ is surjective, since $\det$ takes every value in $F^\ast$ (on diagonal matrices).

*Criterion.* $GL_n(F)$ is the internal direct product of $Z$ and $SL_n(F)$ if and only if $\lambda \mapsto \lambda^n$ is a bijection of $F^\ast$. This follows from (a) and (b) and the definition. When $n = 1$ it always holds, with $S$ trivial.

(c) Let $n \ge 2$.

- $\mathbb{C}$: $p_n$ is surjective (every complex number has an $n$-th root), so $ZS = GL_n(\mathbb{C})$, but its kernel is the $n$ complex $n$-th roots of $1$. Not a direct product.
- $\mathbb{Q}$: $2$ is not the $n$-th power of a rational for $n \ge 2$, so $p_n$ is not surjective and $ZS$ is a proper subgroup. Not a direct product, for any $n \ge 2$ (for even $n$ the intersection is also $\lbrace \pm I \rbrace$).
- $\mathbb{F}_q$: $\mathbb{F}_q^\ast$ is cyclic of order $q - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]), and the $n$-th power map on a cyclic group of order $q - 1$ is a bijection exactly when $\gcd(n, q - 1) = 1$ ([[grp.foundations.order-of-power]]). So $GL_n(\mathbb{F}_q) = Z \times SL_n(\mathbb{F}_q)$ exactly when $\gcd(n, q - 1) = 1$: for example $GL_2(\mathbb{F}_4)$ and $GL_3(\mathbb{F}_5)$, but not $GL_2(\mathbb{F}_3)$, where $-I \in SL_2(\mathbb{F}_3)$.
- $\mathbb{R}$, from the example: exactly when $n$ is odd.

*What else a reader might find.* Even when $Z \cap S$ is non-trivial and $ZS \ne GL_n(F)$, the group $GL_n(F)$ might be a direct product of some other pair of subgroups; the criterion is about this pair only. Over $\mathbb{F}_q$ one has $|ZS| = |GL_n(\mathbb{F}_q)| / \gcd(n, q - 1)$.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The false statement [[grp.linear.false-gl-is-sl-times-scalars]] is this exercise's negative case; the quotient $ZS/Z$ appears as a subgroup of the projective group in [[grp.linear.psl-inside-pgl]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-direct-product.20 form=explore marking=judged level=4 check=none -->
**Exercise 20.** For which $n \ge 1$ is the group of units modulo $n$ the internal direct product of two proper subgroups? Compute small cases, conjecture, and prove your conjecture. You may use which unit groups modulo $n$ are cyclic.

<details>
<summary>Solution</summary>

**Answer.** Exactly when $n$ is not $1$, $2$ or $4$, and not $p$ or $2p$ for a prime $p$ of the form $2^j + 1$ (the Fermat primes $3, 5, 17, 257, 65537$ and any others).

*Small cases.* Write $U(n)$ for the group. $U(1)$ and $U(2)$ are trivial; $U(3) \cong U(4) \cong U(6) \cong C_2$; $U(5) \cong U(10) \cong C_4$; these are not products of proper subgroups. $U(7) \cong C_6 = C_2 \times C_3$, $U(8) \cong C_2 \times C_2$, $U(9) \cong C_6$, $U(12) \cong C_2 \times C_2$, $U(15) \cong C_2 \times C_4$ are. The failures have $U(n)$ trivial or cyclic of prime-power order.

*Step 1: a finite abelian group $A$ is the internal direct product of two proper subgroups if and only if $A$ is neither trivial nor cyclic of prime-power order.* If both factors are proper, both are non-trivial (if one were trivial, the other would be $A$). In a cyclic group of order $p^k$ the subgroups form a chain, so two non-trivial subgroups both contain the subgroup of order $p$ and do not meet only in $e$; and the trivial group has no proper subgroups at all. Conversely, if $|A|$ has two distinct prime factors, write $|A| = p^a m$ with $p \nmid m$, $m > 1$; then $A = A[p^a] \oplus A[m]$ by Exercise 14, and both summands are non-trivial, since by Cauchy's theorem ([[grp.actions.cauchy]]) $A$ has an element of order $p$, which lies in $A[p^a]$ and not in $A[m]$, and likewise an element of order $q$ for a prime $q$ dividing $m$. If $|A| = p^k$ and $A$ is not cyclic, then $A$ is a product of at least two non-trivial cyclic groups ([[grp.abelian.finite-structure]]); group them as $C \times D$ with $C$ the first factor.

*Step 2: when is $U(n)$ trivial or cyclic of prime-power order?* It is trivial exactly for $n = 1, 2$. It is cyclic exactly for $n = 1, 2, 4, p^k, 2p^k$ with $p$ an odd prime (taken as known; [[grp.zoo.units-mod-n]]), and its order is $\varphi(n)$. $\varphi(4) = 2$. For odd $p$, $\varphi(p^k) = \varphi(2p^k) = p^{k-1}(p - 1)$. If $k \ge 2$ this has the two coprime factors $p$ and $p - 1 \ge 2$, so it is not a prime power. If $k = 1$ it is $p - 1$, an even number, which is a prime power exactly when $p - 1 = 2^j$.

Combining the steps gives the answer. $\blacksquare$

*What else a reader might find.* For $n = 2^k$ with $k \ge 3$ the group $U(2^k) \cong C_2 \times C_{2^{k-2}}$ splits although it is a $2$-group; that is the non-cyclic case of Step 1. Whether there are Fermat primes beyond $65537$ is not known, so the list of exceptions is known only up to that question.

**Techniques.** [[tech.bezout-on-exponents]], [[tech.search-the-small-groups-first]].

**Where else.** The structure of $U(n)$ comes from [[grp.products.crt-units]] and the cyclicity of $U(p)$; that $U(n)$ need not be cyclic is [[grp.products.false-units-cyclic]].

</details>

## Techniques in this lesson

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: bracket $h k h^{-1} k^{-1}$ two ways.** Used in the lemma [[grp.products.normal-trivial-intersection-commute]] and so behind Proof A, the cycle of equivalences and Proof B of the theorem on $n$ factors; set as Exercise 4. Where else: $[H, K] \le H \cap K$ for normal subgroups ([[grp.solvable.commutator]]); normal subgroups of coprime orders commute ([[grp.nilpotent.coprime-orders-commute]]); [[grp.cosets.disjoint-normals-commute]].

**[[tech.recognise-a-product-from-inside]]: find the two subgroups and test the three conditions.** Used in Exercises 1, 6, 12, 17 and 19, and in the examples of $D_6$, the unit groups and $GL_n(\mathbb{R})$. Where else: [[grp.products.internal-semidirect-product]], where one subgroup need not be normal; [[grp.products.dihedral-direct-decomposition]].

**[[tech.squeeze-by-coprime-divisibility]]: an order dividing two coprime numbers is $1$.** Used in the proof of [[grp.products.coprime-normal-subgroups]] and in Exercises 2, 17 and 18. Where else: the proof that subgroups of coprime orders meet only in $e$, in the cluster on cosets; [[grp.products.crt]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion, let the count give equality.** Used in the proof of [[grp.products.coprime-normal-subgroups]] ($HK \subseteq G$ with $|HK| = |G|$) and in Exercises 11 and 18. Where else: [[grp.products.crt]]; [[grp.sylow.order-pq]].

**[[tech.map-into-a-product-by-components]]: send $g$ to $(gH, gK)$.** Used in Proof B of the recognition theorem and in Exercise 16. Where else: [[grp.products.crt]]; [[grp.cosets.poincare]].

**[[tech.identify-a-quotient-by-a-surjection]]: build a surjection and find its kernel.** Used in the proofs of [[grp.products.direct-factor-quotient]] and [[grp.products.quotient-of-internal-product]], and in Exercise 9. Where else: [[grp.homs.first-isomorphism]]; [[grp.products.factors-in-product]].

**[[tech.bezout-on-exponents]]: write $1 = um + vn$ and apply it to an element.** Used in Exercise 14, and through it in Exercise 20. Where else: [[grp.foundations.coprime-factorisation]]; [[grp.abelian.primary-decomposition]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup containing one factor.** Used in Exercise 13(b). Where else: [[grp.cosets.dedekind-law]]; [[grp.products.semidirect-intermediate-subgroups]].

**[[tech.count-elements-by-order]]: sort the elements by order.** Used in Exercise 3, where the eight elements of order $3$ in $C_3 \times C_3$ fall two to a subgroup. Where else: [[grp.products.subgroups-of-cp-squared]]; [[grp.pgroups.counting-subgroups]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used in the false statements [[grp.products.false-one-normal-suffices]] (normality of $K$), [[grp.products.false-normal-and-product-suffice]] (trivial intersection), [[grp.products.false-pairwise-trivial-suffices]] (independence weakened) and in Exercise 8. Where else: [[grp.products.false-trivial-intersection-not-needed]]; [[grp.cosets.false-coprime-index-without-normal]].

**[[tech.search-the-small-groups-first]]: try $S_3$, $V_4$, $C_4$, $D_4$, $Q_8$.** Used in Exercises 7 and 20 and for every witness above. Where else: [[grp.cosets.false-converse-of-lagrange]]; [[grp.products.false-product-of-cyclic-is-cyclic]].

One move of this lesson is not in the registry: when $H$ and $K$ commute elementwise, the multiplication map $(h, k) \mapsto hk$ is a homomorphism from $H \times K$, whose kernel $\lbrace (x, x^{-1}) : x \in H \cap K \rbrace$ and image $HK$ can be read off. It is used in Proof A of the recognition theorem, in the step (b) ⇒ (c) of the three descriptions and in Proof B of the theorem on $n$ factors; the blueprint names it `tech.multiplication-map-is-a-homomorphism`.

Exercises 5, 10 and 15 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** Normal subgroups, the product formula and the first and second isomorphism theorems ([[grp.cosets.normal-subgroup]], [[grp.cosets.product-formula]], [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]]); the external product and its coordinate subgroups from the previous lesson ([[grp.products.direct-product]], [[grp.products.factors-in-product]]).
- **The same fact in another cluster.** The lemma [[grp.products.normal-trivial-intersection-commute]] is [[grp.cosets.disjoint-normals-commute]]; its proof is the inclusion $[H, K] \le H \cap K$ ([[grp.solvable.commutator]]). Unique representation is the case $|H \cap K| = 1$ of the count [[grp.cosets.product-fibres]].
- **What it specialises.** An internal direct product is an internal semidirect product in which the complement is normal too ([[grp.products.internal-semidirect-product]]). The finite case generalises to arbitrary families as the internal direct sum ([[grp.products.internal-direct-sum]]), where Proof B of the theorem on $n$ factors still works.
- **What uses it.** The Chinese remainder theorem seen from inside ([[grp.products.crt]]); a finite group with all Sylow subgroups normal is their product ([[grp.nilpotent.direct-product-of-sylows]], Exercise 18); the decomposition of dihedral groups ([[grp.products.dihedral-direct-decomposition]]); the classification of small groups, which tests the recognition theorem on each candidate.
- **What it is easily confused with.** $HK = KH$ is not elementwise commuting ([[grp.cosets.false-permuting-means-commuting]]). One normal subgroup is not enough ([[grp.products.false-one-normal-suffices]]). Pairwise trivial intersections are not independence ([[grp.products.false-pairwise-trivial-suffices]]). A quotient isomorphic to $K$ does not make $K$ a direct factor ([[grp.products.false-quotient-recovers-product]], [[grp.products.false-mutual-quotients]]). Normality passes down through direct factors though not through normal subgroups in general ([[grp.cosets.false-normality-transitive]], Exercise 15).
- **The question over fields.** Whether $GL_n(F)$ is $SL_n(F)$ times the scalars is decided by the map $\lambda \mapsto \lambda^n$ on $F^\ast$ ([[grp.products.eg-gl-and-scalars]], Exercise 19, [[grp.linear.false-gl-is-sl-times-scalars]]).

## Check record

**Attack.** No attacker has yet read this lesson. Every unit is marked `none` or `script`, and the front matter records no attack.

**Script.** `checks/internal_direct_product.py` builds the small groups concerned as permutations, residues, quaternions and pairs, and asserts the concrete claims of the units marked `script`: the products, intersections and the failure of the homomorphism property in the pair; the example of $A_3$ and $\langle (1\,2) \rangle$ in the definition of unique representation; the decompositions of $C_6$, $C_{12}$ and $\mathbb{Z}/12$ and the general coprime case for $mn \le 30$; $D_6$ split as its centre times a copy of $S_3$, the subgroups of order $4$ of $D_4$ and a search of all pairs of subgroups of $D_4$ showing that none splits it; the unit groups modulo $8$ and $15$; the subgroups of $Q_8$ and the absence of a splitting pair; the witnesses of the seven false statements, with the minimality claims checked against the groups of order less than $6$ or less than $8$ (cyclic groups, $C_2 \times C_2$, $S_3$); and the answers to Exercises 1, 2, 3 (also $p = 2, 5$), 5, 7, 12 (the three congruences), 15(b) and 16(a). It also checks instances only, which do not earn the mark `script`: Exercise 9 for one pair of groups, Exercise 13 for $D_6$, Exercise 14 for $\mathbb{Z}/12$, Exercise 17 for $m = 3, 5, 7$, Exercise 19 by brute force in $GL_2(\mathbb{F}_3)$, $GL_2(\mathbb{F}_4)$ and $GL_2(\mathbb{F}_5)$ and by the gcd criterion for small $n$ and $q$, and Exercise 20 by a search over all subgroups of $U(n)$ for $n \le 120$.
