---
id: lesson.grp.cosets.dedekind-law
title: Dedekind's modular law
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.subgroup
    reason: Proof A of Dedekind's law uses that L is closed under products and inverses, to move h^{-1} and x of L into the product h^{-1}x.
  - id: grp.foundations.intersection-of-subgroups
    reason: Every statement is about K ∩ L and H ∩ K, which are subgroups by this result; the proof of the modular identity uses that HK ∩ L is a subgroup when HK is one.
  - id: grp.foundations.join-of-subgroups
    reason: The modular identity and the false statement about joins are stated with the join of two subgroups, the smallest subgroup containing both.
  - id: grp.cosets.eg-lcm-and-gcd-in-z
    reason: Case 1 of the pair, the example of the law in Z and the solution of Exercise 1 compute sums and intersections of subgroups of Z by mZ + nZ = gcd(m, n)Z and mZ ∩ nZ = lcm(m, n)Z.
  - id: grp.cosets.product-set
    reason: The products of subsets HK and H(K ∩ L), and the rules (ST)^{-1} = T^{-1} S^{-1} and HH = H, are used in every proof.
  - id: grp.cosets.coset
    reason: Proof B of Dedekind's law splits HK ∩ L into right cosets of H, which partition G.
  - id: grp.cosets.coset-equality
    reason: Proof B of Dedekind's law counts right cosets with the criterion Hk = Hk' if and only if k' k^{-1} lies in H.
  - id: grp.cosets.index
    reason: Proof B of Dedekind's law counts right cosets and uses that their number is the index, which counts left cosets.
  - id: grp.cosets.index-multiplicative
    reason: Proof B of the index formula applies the tower law to two towers from H ∩ K to L, and the comparison after it to H ≤ HK ∩ L ≤ L; the solution of Exercise 10 applies it to H ≤ NH ≤ G.
  - id: grp.cosets.product-is-subgroup
    reason: The proof of the modular identity uses that HK is the join of H and K when HK = KH.
  - id: grp.cosets.product-formula
    reason: Proof B of the cancellation theorem and both proofs of the index formula count |HK| and the cosets of K in HK; so do the example restricting a factorisation of S_4 (|VT| = 24) and the solutions of Exercises 7, 9, 10, 11 and 13.
  - id: grp.cosets.lagrange
    reason: Proof A of the index formula turns orders into indices, as do the solutions of Exercises 7 and 12; the solutions of Exercises 9, 10 and 11 bound orders of subgroups by divisibility, and the solution of Exercise 14 does the same for the subgroups of D_4 and of A_4, among them the join of two subgroups of A_4.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The solution of Exercise 3 (c) cites it beside a direct check; the solution of Exercise 14 uses it in (a) for the maximal chain through a subgroup of order 3, and in (b) to show that the join of subgroups of orders 2 and 3 in A_4 is A_4.
techniques: [tech.apply-dedekind-modular-law, tech.compare-sizes-to-force-equality, tech.squeeze-by-coprime-divisibility, tech.turn-coset-equality-into-membership, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.look-at-the-smallest-case, tech.tabulate-and-guess, tech.strengthen-the-statement-to-induct, tech.ask-what-the-proof-used, tech.ask-for-the-converse]
connections:
  - from: grp.cosets.modular-identity-for-permuting-subgroups
    rel: uses
    to: grp.cosets.product-is-subgroup
    reason: Its proof needs HK to be a subgroup, and the join of H and K, exactly when HK = KH.
  - from: grp.cosets.normal-lattice-modular
    rel: uses
    to: grp.cosets.modular-identity-for-permuting-subgroups
    reason: Normal subgroups permute with every subgroup, so the modular identity holds for every triple of normal subgroups, which is what modularity of their lattice means.
  - from: grp.cosets.modular-identity-for-permuting-subgroups
    rel: specialises
    to: grp.order.modular-lattice
    reason: For a family of subgroups that permute in pairs and is closed under products and intersections, the identity is the modular law of lattice theory for that family.
  - from: grp.cosets.dedekind-law
    rel: contrasts-with
    to: grp.cosets.false-modular-law-for-joins
    reason: The law is an identity of sets with the product set HK; replacing HK by the join of H and K, as lattice theory would, breaks it in D_4.
  - from: grp.cosets.dedekind-law
    rel: illuminates
    to: grp.cosets.eg-gcd-lcm-law-in-z
    reason: For subgroups of Z the law is the identity gcd(a, lcm(b, c)) = lcm(gcd(a, b), c) for c dividing a.
  - from: grp.products.complement
    rel: uses
    to: grp.cosets.dedekind-intermediate
    reason: If K is a complement of H in G and H ≤ L, then L ∩ K is a complement of H in L, by the intermediate form of the law (Exercise 9).
  - from: grp.homs.butterfly
    rel: uses
    to: grp.cosets.dedekind-law
    reason: The butterfly lemma rewrites products of the form A(B ∩ C), with A inside C, as AB ∩ C at each wing.
  - from: grp.cosets.index-splits-across-a-subgroup
    rel: uses
    to: grp.cosets.product-formula
    reason: Proof A divides the product formula for L and K by the one for H and K; Proof B uses its count of the cosets of K in HK.
checks:
  scripts: [checks/dedekind_law.py]
  attack: {date: 2026-12-05, objections: 25, open: 0, note: "two rounds: round 1 read the whole lesson (13 objections: 2 error, 4 unclear, 7 nit); round 2 the units changed in round 1 (the law and the comparison after its proofs, the corollary and cancellation theorem with their proofs and comparison, the index formula and the comparison after its proofs, the false statement without containment, Exercises 1, 2, 5, 6, 11 and 14), the front matter and the comparison paragraphs (12 objections: 1 gap, 3 unclear, 8 nit); all 25 fixed; nothing disputed"}
---

# Dedekind's modular law

Throughout, $G$ is a group with identity $e$, and $H$, $K$, $L$ are subgroups of $G$; when a statement allows subsets, it says so. For subsets $S$ and $T$ of $G$, $ST$ is the set of products $st$ with $s \in S$ and $t \in T$ ([[grp.cosets.product-set]]). The product set $HK$ of two subgroups need not be a subgroup ([[grp.cosets.false-product-is-subgroup]]); the join $\langle H, K \rangle$ is the smallest subgroup containing both ([[grp.foundations.join-of-subgroups]]), and $HK \subseteq \langle H, K \rangle$. Subgroups of $\mathbb{Z}$ are written additively, so that $HK$ becomes $H + K$; recall from [[grp.cosets.eg-lcm-and-gcd-in-z]] that $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ and $m\mathbb{Z} \cap n\mathbb{Z} = \mathrm{lcm}(m, n)\mathbb{Z}$. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The question of the lesson: given $H \le L$, how does the product set $HK$ meet $L$?

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-multiples-and-dihedral-in-s4 check=attacked,script -->
**Products cut down by a subgroup that contains the first factor.**

*Case 1: in $\mathbb{Z}$, with $H = 24\mathbb{Z}$, $L = 4\mathbb{Z}$ and $K = 18\mathbb{Z}$.* Since $4$ divides $24$, $H \le L$. Compute two sets.

- First intersect, then add: $K \cap L = \mathrm{lcm}(18, 4)\mathbb{Z} = 36\mathbb{Z}$, and $H + (K \cap L) = 24\mathbb{Z} + 36\mathbb{Z} = 12\mathbb{Z}$.
- First add, then intersect: $H + K = 24\mathbb{Z} + 18\mathbb{Z} = 6\mathbb{Z}$, and $(H + K) \cap L = 6\mathbb{Z} \cap 4\mathbb{Z} = 12\mathbb{Z}$.

Both are $12\mathbb{Z}$, which lies strictly between $H$ and $L$. Look at an element $24x + 18y$ of $H + K$. Since $24x$ is a multiple of $4$, the sum is a multiple of $4$ exactly when $18y$ is, that is, exactly when $y$ is even.

*Case 2: in $S_4$, with $L$ the symmetry group of the square with vertices $1, 2, 3, 4$ in order, $H = \lbrace e, (1\,3) \rbrace$ and $K$ the set of permutations fixing $1$.* Here

$$L = \lbrace e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2),\ (2\,4),\ (1\,3),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \rbrace ,$$

which contains $H$, and $K$ is a copy of $S_3$ on the points $2, 3, 4$. An element of $HK$ is $hk$ with $k(1) = 1$, so it sends $1$ to $h(1)$, which is $1$ or $3$. Conversely, a permutation $x$ with $x(1) = 1$ lies in $K$, and one with $x(1) = 3$ is $(1\,3) \cdot (1\,3)x$ with $(1\,3)x$ fixing $1$. So

$$HK = \lbrace x \in S_4 : x(1) \in \lbrace 1, 3 \rbrace \rbrace ,$$

a set of $12$ elements, which is not a subgroup: $(1\,3\,2) = (1\,3)(2\,3)$ and $(1\,3)$ lie in $HK$, but their product $(1\,3\,2)(1\,3) = (1\,2)$ sends $1$ to $2$. Now compute the same two sets.

- $K \cap L$: the elements of $L$ that fix $1$ are $e$ and $(2\,4)$. Then $H(K \cap L) = \lbrace e, (1\,3), (2\,4), (1\,3)(2\,4) \rbrace$.
- $HK \cap L$: the elements of $L$ that send $1$ to $1$ or to $3$. Reading down the list, these are $e$, $(1\,3)(2\,4)$, $(2\,4)$ and $(1\,3)$.

Again the two sets agree, and again they lie strictly between $H$ and $L$; this time they are a subgroup of $L$, although $HK$ is not a subgroup of $S_4$.

**Prompt.** In both cases, intersecting first and multiplying first gave the same set. In each case, take an element $hk$ of $HK$ with $h \in H$, $k \in K$: what decides whether it lies in $L$? What would go wrong if $H$ were not inside $L$?

<details>
<summary>What the two cases share</summary>

In both cases the first factor $h$ already lies in $L$, so it neither helps nor hinders: $hk$ lies in $L$ exactly when $k$ does. In $\mathbb{Z}$, $24x + 18y \in 4\mathbb{Z}$ exactly when $18y \in 4\mathbb{Z}$; in $S_4$, an element of $HK$ lies in $L$ exactly when it is $h$ times an element of $K$ that lies in $L$. So the products $hk$ that land in $L$ are exactly the products with $k \in K \cap L$, which says $HK \cap L = H(K \cap L)$.

If $H$ were not inside $L$, a product $hk$ could land in $L$ with neither factor in $L$, and a product with $k \in L$ could leave $L$. Taking $K = \lbrace e \rbrace$ shows the second failure at once: then $H(K \cap L) = H$ while $HK \cap L = H \cap L$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.cosets.dedekind-law check=attacked -->
**Theorem (Dedekind's modular law).** Let $H$, $K$, $L$ be subgroups of $G$ with $H \le L$. Then

$$H(K \cap L) = HK \cap L \qquad\text{and}\qquad (K \cap L)H = KH \cap L .$$

These are equalities of sets; neither side need be a subgroup. The first equality can also be written $H(K \cap L) = L \cap HK$; with letters $A \le B$ and $C$ it reads $A(B \cap C) = B \cap AC$ after renaming. Only $L$ needs to be a subgroup: $H$ may be any subset of $L$ and $K$ any subset of $G$ (Exercise 8 for the first equality; the second follows by the mirror argument of Exercise 2, which also uses only that $L$ is a subgroup containing $H$).

<!-- unit: kind=theorem id=grp.cosets.dedekind-intermediate check=attacked -->
**Corollary (a factorisation passes to an intermediate subgroup).** If $H \le L$ and $L \subseteq HK$, then $L = H(K \cap L)$. In particular, if $G = HK$, then every subgroup $L$ that contains $H$ satisfies $L = H(K \cap L)$, and if moreover $H \cap K = \lbrace e \rbrace$ then $H \cap (K \cap L) = \lbrace e \rbrace$.

Here $K$ may be any subset of $G$ (Exercise 8): the proof below uses only the first equality of the law.

<!-- unit: kind=theorem id=grp.cosets.dedekind-cancellation check=attacked -->
**Theorem (cancellation).** Let $H \le L$ and let $K$ be any subgroup. If $H \cap K = L \cap K$ and $HK = LK$, then $H = L$.

In words: a subgroup is determined, among the subgroups containing it, by its intersection with $K$ and its product with $K$. All three hypotheses are needed ([[grp.cosets.false-cancellation-without-containment]]). By Proof A below, $K$ may be any subset of $G$ containing $e$: that proof uses $e \in K$ to get $L \subseteq LK$ and to get $H \subseteq H(K \cap H)$, and otherwise only the subset form of the corollary.

<!-- unit: kind=theorem id=grp.cosets.modular-identity-for-permuting-subgroups check=attacked -->
**Theorem (the modular identity for permuting subgroups).** Let $H \le L$, and suppose that $HK = KH$. Then $H(K \cap L)$ is a subgroup, $H$ and $K \cap L$ permute, and

$$\langle H, K \cap L \rangle = \langle H, K \rangle \cap L .$$

Without $HK = KH$ the identity between joins can fail ([[grp.cosets.false-modular-law-for-joins]]).

<!-- unit: kind=theorem id=grp.cosets.index-splits-across-a-subgroup check=attacked -->
**Theorem (the index of $H$ in $L$ measured across $K$).** Let $H \le L$ and $K$ be subgroups, and suppose $[L : H \cap K]$ is finite. For a subset $X$ of $G$ that is a union of left cosets of $K$, write $\lvert X/K \rvert$ for the number of left cosets of $K$ contained in $X$. Then

$$[L:H] \cdot \lvert HK/K \rvert = \lvert LK/K \rvert \cdot [L \cap K : H \cap K] .$$

If $L$ and $K$ are finite (then so is $H$, as $H \le L$) this reads

$$[L:H] = \frac{\lvert LK \rvert}{\lvert HK \rvert}\, [L \cap K : H \cap K] .$$

So the index of $H$ in $L$ splits into two parts: what $L$ adds to the product with $K$, and what $L$ adds to the intersection with $K$. When $[L : H \cap K]$ is finite, the cancellation theorem is the case where both parts are $1$.

## Proofs

<!-- unit: kind=proof id=grp.cosets.dedekind-law.proof-chase-an-element of=grp.cosets.dedekind-law check=attacked -->
**Proof A of Dedekind's law: follow one element.**

*Idea.* If $x = hk$ lies in $L$, then $k = h^{-1}x$ lies in $L$ as well, because $h$ does.

*The inclusion $H(K \cap L) \subseteq HK \cap L$.* Let $x = hk$ with $h \in H$ and $k \in K \cap L$. Then $x \in HK$ because $k \in K$. Also $h \in L$, because $H \le L$, and $k \in L$; since $L$ is closed under products ([[grp.foundations.subgroup]]), $x \in L$.

*The inclusion $HK \cap L \subseteq H(K \cap L)$.* Let $x \in HK \cap L$, and write $x = hk$ with $h \in H$ and $k \in K$. Then $k = h^{-1}x$. Here $h^{-1} \in L$, because $h \in H \subseteq L$ and $L$ is closed under inverses, and $x \in L$; so $k \in L$, because $L$ is closed under products. Hence $k \in K \cap L$ and $x = hk \in H(K \cap L)$.

*The second equality.* Take inverses of all elements in the first. The inverse of a product set is the product of the inverses in the opposite order, $(ST)^{-1} = T^{-1}S^{-1}$ ([[grp.cosets.product-set]]); inversion is a bijection of $G$, so it carries an intersection of two sets to the intersection of their images; and a subgroup is its own inverse. So the inverse of $H(K \cap L)$ is $(K \cap L)H$ and the inverse of $HK \cap L$ is $KH \cap L$, and these are equal because the sets they invert are equal. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]], [[grp.cosets.product-set]].
*Packaging.* Direct: two inclusions, then a symmetry.

<!-- unit: kind=proof id=grp.cosets.dedekind-law.proof-unions-of-right-cosets of=grp.cosets.dedekind-law check=attacked -->
**Proof B of Dedekind's law: both sides are unions of right cosets of $H$.**

*Idea.* Multiplying on the left by an element of $H$ moves nothing into or out of $HK$, or into or out of $L$. So $HK \cap L$ is a union of right cosets $Hx$, and it is enough to see which right cosets of $H$ it contains.

*$HK \cap L$ is a union of right cosets of $H$.* Let $x \in HK \cap L$ and $h' \in H$. If $x = hk$ then $h'x = (h'h)k \in HK$; and $h'x \in L$ because $h' \in L$ and $x \in L$. So the whole right coset $Hx$ lies in $HK \cap L$. Since every element $x$ lies in its own right coset $Hx$ ([[grp.cosets.coset]]), $HK \cap L$ is the union of the right cosets $Hx$ with $x \in HK \cap L$.

*Which right cosets.* If $x = hk \in HK$, then $Hx = Hhk = Hk$, because $Hh = H$. So every right coset of $H$ inside $HK$ is $Hk$ for some $k \in K$. Such a coset lies in $L$ exactly when $k \in L$: if $Hk \subseteq L$ then $k = ek \in L$, and if $k \in L$ then $Hk \subseteq LL = L$. Therefore

$$HK \cap L = \bigcup_{k \in K,\ Hk \subseteq L} Hk = \bigcup_{k \in K \cap L} Hk = H(K \cap L) .$$

The second equality follows from the first by taking inverses, as in Proof A. $\blacksquare$

*A count that comes with it.* For $k, k' \in K \cap L$, $Hk = Hk'$ if and only if $k' k^{-1} \in H$ ([[grp.cosets.coset-equality]]); since $k'k^{-1}$ already lies in $K \cap L$, this says $k'k^{-1} \in H \cap K \cap L = H \cap K$, the last step because $H \subseteq L$. So the right cosets of $H$ contained in $HK \cap L$ correspond to the right cosets of $H \cap K$ in $K \cap L$, and there are $[K \cap L : H \cap K]$ of them (right and left cosets are equally many, [[grp.cosets.index]]). When $H$ and $K$ are finite, $\lvert HK \cap L \rvert = \lvert H \rvert \cdot [K \cap L : H \cap K]$.

*Uses.* [[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.cosets.index]], [[grp.cosets.product-set]].
*Packaging.* Direct: describe both sides as unions of the same pieces.

**Comparing the two proofs.** They rest on one fact, that multiplying by an element of $H \subseteq L$ does not move an element into or out of $L$, so they are one idea in two packagings. Proof A applies the fact to the one factor $h$ of one element and is the shortest route; its two inclusions use nothing about $H$ and $K$ beyond $H \subseteq L$, which is why the first equality holds for subsets (Exercise 8). Its passage to the second equality by inversion does use $H^{-1} = H$ and $K^{-1} = K$; for subsets the second equality is proved directly instead, as in Exercise 2. Proof B applies it to whole right cosets of $H$, and in return it shows the shape of $HK \cap L$: a union of $[K \cap L : H \cap K]$ right cosets of $H$. The same index $[K \cap L : H \cap K]$ is the second factor of the index formula, and when $HK \cap L$ is a subgroup it equals $[HK \cap L : H]$. The count gives the size of $HK \cap L$ without knowing whether it is a subgroup. No proof avoids the fact: when $H \not\subseteq L$ the law fails ([[grp.cosets.false-dedekind-without-containment]]).

<!-- unit: kind=proof id=grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation of=grp.cosets.dedekind-intermediate check=attacked -->
**Proof of the corollary on intermediate subgroups.**

*Idea.* Intersect $HK$ with $L$: since $L$ lies inside $HK$, the intersection is $L$, and Dedekind's law rewrites it.

By [[grp.cosets.dedekind-law]], $HK \cap L = H(K \cap L)$. Since $L \subseteq HK$, the left side is $L$. If $G = HK$ then every $L$ satisfies $L \subseteq HK$. Finally, under the last hypothesis, $H \cap (K \cap L) \subseteq H \cap K = \lbrace e \rbrace$, and $e$ lies in $H$, $K$ and $L$ (in $K$ because $H \cap K = \lbrace e \rbrace$), so $H \cap (K \cap L) = \lbrace e \rbrace$. $\blacksquare$

*Uses.* [[grp.cosets.dedekind-law]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.dedekind-cancellation.proof-apply-the-law of=grp.cosets.dedekind-cancellation check=attacked -->
**Proof A of cancellation: apply the law.**

*Idea.* $L$ lies inside $LK = HK$, so the corollary on intermediate subgroups writes $L$ as $H(K \cap L)$; and $K \cap L$ is $K \cap H$, which $H$ absorbs.

Since $L = Le \subseteq LK = HK$, and $H \le L$, [[grp.cosets.dedekind-intermediate]] gives $L = H(K \cap L)$. By hypothesis $K \cap L = K \cap H$, which is a subgroup of $H$ containing $e$. So $H(K \cap L) = H(K \cap H)$ is contained in $HH = H$ and contains $He = H$; it equals $H$. Hence $L = H$. $\blacksquare$

*Uses.* [[grp.cosets.dedekind-intermediate]], [[grp.cosets.product-set]].
*Packaging.* Direct: a chain of equalities $L = HK \cap L = H(K \cap L) = H(K \cap H) = H$.

<!-- unit: kind=proof id=grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula of=grp.cosets.dedekind-cancellation check=attacked -->
**Proof B of cancellation, for finite $L$ and $K$: count.**

*Idea.* The product formula computes $\lvert L \rvert$ from $\lvert LK \rvert$, $\lvert K \rvert$ and $\lvert L \cap K \rvert$, and the hypotheses say that these agree with the numbers for $H$.

Suppose $L$ and $K$ are finite; then so is $H$. By the product formula ([[grp.cosets.product-formula]]), $\lvert L \rvert = \lvert LK \rvert \cdot \lvert L \cap K \rvert / \lvert K \rvert$ and $\lvert H \rvert = \lvert HK \rvert \cdot \lvert H \cap K \rvert / \lvert K \rvert$. The hypotheses $LK = HK$ and $L \cap K = H \cap K$ make the right sides equal, so $\lvert H \rvert = \lvert L \rvert$. A subset of a finite set with as many elements as the set is the whole set; since $H \subseteq L$, $H = L$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]].
*Packaging.* Direct: a count, then an inclusion between sets of the same size.

**Comparing the two proofs.** Proof A works in every group and uses $H \le L$ once, to apply the law; the absorption $H(K \cap H) = H$ at the end holds for any two subgroups. Proof B needs $L$ and $K$ finite, and uses $H \le L$ only to make $H$ finite and, in its last sentence, to turn $\lvert H \rvert = \lvert L \rvert$ into $H = L$. That shows something Proof A hides: when $H$, $K$ and $L$ are all finite, the hypotheses force $\lvert H \rvert = \lvert L \rvert$ even without containment, since the two product formulas in Proof B hold for any finite subgroups; so any finite witness to [[grp.cosets.false-cancellation-without-containment]] must consist of two different subgroups $H$, $L$ of the same order. Proof B is the special case of the index formula in which both factors on its right side are $1$; Proof A is an instance of the move [[tech.apply-dedekind-modular-law]].

<!-- unit: kind=proof id=grp.cosets.modular-identity-for-permuting-subgroups.proof-products-are-joins of=grp.cosets.modular-identity-for-permuting-subgroups check=attacked -->
**Proof of the modular identity for permuting subgroups.**

*Idea.* When $HK = KH$ the product set is the join, so $HK \cap L$ is an intersection of two subgroups; the law says it is $H(K \cap L)$, which is therefore a subgroup, and a subgroup that is a product of two subgroups is their join.

Since $HK = KH$, the set $HK$ is a subgroup and equals $\langle H, K \rangle$ ([[grp.cosets.product-is-subgroup]]). So $HK \cap L = \langle H, K \rangle \cap L$ is an intersection of two subgroups, hence a subgroup ([[grp.foundations.intersection-of-subgroups]]). By [[grp.cosets.dedekind-law]],

$$H(K \cap L) = HK \cap L = KH \cap L = (K \cap L)H ,$$

so $H(K \cap L)$ is a subgroup and $H$ and $K \cap L$ permute. A subgroup that contains $H$ and $K \cap L$ contains every product of an element of $H$ and an element of $K \cap L$, so it contains $H(K \cap L)$; and $H(K \cap L)$ is itself a subgroup containing $H = He$ and $K \cap L = e(K \cap L)$. So $H(K \cap L)$ is the smallest such subgroup, $\langle H, K \cap L \rangle$. Putting the pieces together,

$$\langle H, K \cap L \rangle = H(K \cap L) = HK \cap L = \langle H, K \rangle \cap L . \qquad \blacksquare$$

*Uses.* [[grp.cosets.dedekind-law]], [[grp.cosets.product-is-subgroup]], [[grp.foundations.intersection-of-subgroups]], [[grp.foundations.join-of-subgroups]].
*Packaging.* Direct.

Only one proof is given. The identity for joins is a statement about the lattice of subgroups, and the only route to it here goes through product sets; the hypothesis $HK = KH$ is exactly what lets a product set stand for a join.

<!-- unit: kind=proof id=grp.cosets.index-splits-across-a-subgroup.proof-product-formula-twice of=grp.cosets.index-splits-across-a-subgroup check=attacked -->
**Proof A of the index formula, for finite $L$ and $K$: divide two product formulas.**

*Idea.* Write $\lvert LK \rvert$ and $\lvert HK \rvert$ by the product formula and divide.

By [[grp.cosets.product-formula]], $\lvert LK \rvert = \lvert L \rvert \lvert K \rvert / \lvert L \cap K \rvert$ and $\lvert HK \rvert = \lvert H \rvert \lvert K \rvert / \lvert H \cap K \rvert$. Dividing,

$$\frac{\lvert LK \rvert}{\lvert HK \rvert} = \frac{\lvert L \rvert}{\lvert H \rvert} \cdot \frac{\lvert H \cap K \rvert}{\lvert L \cap K \rvert} = \frac{[L:H]}{[L \cap K : H \cap K]} ,$$

where the last step uses Lagrange's theorem ([[grp.cosets.lagrange]]) for $H \le L$ and for $H \cap K \le L \cap K$. Multiplying by $[L \cap K : H \cap K]$ gives the formula. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct computation.

<!-- unit: kind=proof id=grp.cosets.index-splits-across-a-subgroup.proof-two-towers of=grp.cosets.index-splits-across-a-subgroup check=attacked -->
**Proof B of the index formula: two towers from $H \cap K$ up to $L$.**

*Idea.* Climb from $H \cap K$ to $L$ in two ways, through $H$ and through $L \cap K$, and compare the tower laws; then read the two indices of the form $[X : X \cap K]$ as numbers of cosets of $K$ in $XK$.

Both $H \cap K \le H \le L$ and $H \cap K \le L \cap K \le L$ are towers of subgroups, and $[L : H \cap K]$ is finite by hypothesis. By the tower law ([[grp.cosets.index-multiplicative]]), all the indices below are finite and

$$[L:H]\,[H : H \cap K] = [L : H \cap K] = [L : L \cap K]\,[L \cap K : H \cap K] .$$

By the first part of [[grp.cosets.product-formula]], $HK$ is the union of exactly $[H : H \cap K]$ left cosets of $K$, so $[H : H \cap K] = \lvert HK/K \rvert$; in the same way $[L : L \cap K] = \lvert LK/K \rvert$. Substituting gives the general formula. If $K$ is finite, each left coset of $K$ has $\lvert K \rvert$ elements, so $\lvert HK/K \rvert = \lvert HK \rvert / \lvert K \rvert$ and $\lvert LK/K \rvert = \lvert LK \rvert / \lvert K \rvert$, which gives the formula for finite subgroups. $\blacksquare$

*Uses.* [[grp.cosets.index-multiplicative]], [[grp.cosets.product-formula]].
*Packaging.* Direct: one number computed in two ways.

**Comparing the two proofs.** Proof A works with orders and so needs $L$ and $K$ finite ($H$ then is). Proof B works with indices and needs only $[L : H \cap K]$ finite, so it holds, for instance, for non-zero subgroups $H$, $K$ of $\mathbb{Z}$, where every non-zero subgroup is infinite. Proof B also shows where each factor comes from: the factor $\lvert HK/K \rvert$ is the step $[H : H \cap K]$ of the tower through $H$, and $\lvert LK/K \rvert$ is the step $[L : L \cap K]$ of the tower through $L \cap K$, each read as a number of left cosets of $K$. Neither proof uses Dedekind's law; the law enters only when $HK \cap L$ is a subgroup (for instance when $HK$ is), where the count in Proof B of the law identifies $[HK \cap L : H]$ with $[K \cap L : H \cap K]$. Then the tower law for $H \le HK \cap L \le L$ gives $[L : HK \cap L] = \lvert LK/K \rvert / \lvert HK/K \rvert$, so the two factors of the formula are the indices in the chain $H \le HK \cap L \le L$. In Case 2 of the pair, $HK$ is not a subgroup, yet $HK \cap L$ is one, with $[HK \cap L : H] = 2 = [K \cap L : H \cap K]$ and $[L : HK \cap L] = 2 = \lvert LK \rvert / \lvert HK \rvert = 24/12$ (here $LK = S_4$, because $L$ moves $1$ to every point).

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-gcd-lcm-law-in-z check=attacked,script -->
**Example (the law in $\mathbb{Z}$ is an identity of whole numbers).** Let $a, b, c$ be positive integers and put $H = a\mathbb{Z}$, $K = b\mathbb{Z}$, $L = c\mathbb{Z}$. Then $H \le L$ exactly when $c$ divides $a$. In that case $K \cap L = \mathrm{lcm}(b, c)\mathbb{Z}$ and $H + K = \gcd(a, b)\mathbb{Z}$, so Dedekind's law says

$$\gcd\bigl(a, \mathrm{lcm}(b, c)\bigr) = \mathrm{lcm}\bigl(\gcd(a, b), c\bigr) \qquad\text{whenever } c \text{ divides } a .$$

For $a = 24$, $b = 18$, $c = 4$ both sides are $12$ (the first case of the pair). Without the condition the identity fails: for $a = 2$, $b = 1$, $c = 3$ the left side is $\gcd(2, 3) = 1$ and the right side is $\mathrm{lcm}(1, 3) = 3$. The identity can also be seen prime by prime: for one prime $p$, with $\alpha$, $\beta$, $\gamma$ the exponents of $p$ in $a$, $b$, $c$ and $\gamma \le \alpha$, it says $\min(\alpha, \max(\beta, \gamma)) = \max(\min(\alpha, \beta), \gamma)$, which holds by checking the three cases $\beta \le \gamma$, $\gamma < \beta \le \alpha$, $\alpha < \beta$.

<!-- unit: kind=example id=grp.cosets.eg-pentagon-in-d4 check=attacked,script -->
**Example (five subgroups of $D_4$ in the shape of a pentagon).** Let $D_4$ act on the vertices $1, 2, 3, 4$ of a square, with $r = (1\,2\,3\,4)$ and $s = (2\,4)$. Then $r^2 = (1\,3)(2\,4)$, $sr = (1\,4)(2\,3)$ and $sr^2 = (1\,3)$. Take

$$H = \langle s \rangle = \lbrace e, (2\,4) \rbrace, \quad L = \lbrace e, r^2, s, sr^2 \rbrace = \lbrace e, (1\,3)(2\,4), (2\,4), (1\,3) \rbrace, \quad K = \langle sr \rangle = \lbrace e, (1\,4)(2\,3) \rbrace .$$

Then $\lbrace e \rbrace < H < L < D_4$, and $K$ is comparable with none of $H$, $L$: it meets both in $\lbrace e \rbrace$, and its join with either is $D_4$, because $s \cdot sr = r$ and $r$ and $s$ generate $D_4$. Drawn by inclusion, the five subgroups $\lbrace e \rbrace, H, L, K, D_4$ form a pentagon: two chains from $\lbrace e \rbrace$ to $D_4$, one of length $3$ through $H$ and $L$, one of length $2$ through $K$.

Dedekind's law holds here, as it must: $K \cap L = \lbrace e \rbrace$, so $H(K \cap L) = H$; and $HK = \lbrace e, s, sr, r \rbrace$ meets $L$ in $\lbrace e, s \rbrace = H$. But $HK$ is not a subgroup (it contains $r$ and not $r^2$), and $KH = \lbrace e, sr, s, r^3 \rbrace$ differs from it: $(sr)s = r^{-1} = r^3$. So $H$ and $K$ do not permute, and the identity for joins fails ([[grp.cosets.false-modular-law-for-joins]]).

<!-- unit: kind=example id=grp.cosets.eg-restrict-a-factorisation-of-s4 check=attacked,script -->
**Example (restricting a factorisation of $S_4$).** Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and let $T$ be the set of permutations fixing $4$, a copy of $S_3$. Then $V \cap T = \lbrace e \rbrace$ (the non-identity elements of $V$ move every point), so $\lvert VT \rvert = 4 \cdot 6 = 24$ by the product formula and $S_4 = VT$. By [[grp.cosets.dedekind-intermediate]], every subgroup containing $V$ inherits a factorisation:

- $L = A_4$: $A_4 \cap T = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, the even permutations fixing $4$, and $A_4 = V \cdot \langle (1\,2\,3) \rangle$.
- $L = \langle (1\,2\,3\,4), (1\,3) \rangle$, the symmetry group of the square: it contains $V$, its only elements fixing $4$ are $e$ and $(1\,3)$, and $L = V \cdot \lbrace e, (1\,3) \rbrace$.

In both cases the intersection with $V$ is still trivial, so each factorisation is exact.

<!-- unit: kind=false-statement id=grp.cosets.false-dedekind-without-containment check=attacked,script -->
**False statement.** *For all subgroups $H$, $K$, $L$ of $G$, $H(K \cap L) = HK \cap L$.*

*Why it is tempting.* The law is often quoted without its hypothesis, and part of one inclusion survives without it: $H(K \cap L) \subseteq HK$ for all subgroups.

*Witness.* The hypothesis cannot be dropped for any $K$: since $e \in K \cap L$, the left side contains $H = He$, and the right side lies in $L$, so the two sides agree only when $H \subseteq L$. So they differ for every $K$ whenever $H \not\subseteq L$. For instance, take $K = \lbrace e \rbrace$: then the left side is $H$ and the right side is $H \cap L$; in $S_3$, with $H = \lbrace e, (1\,2) \rbrace$ and $L = \lbrace e, (1\,3) \rbrace$, the left side is $H$ and the right side is $\lbrace e \rbrace$. The other inclusion fails too: in $V_4 = \lbrace e, a, b, c \rbrace$, with $c = ab$ and each of $a, b, c$ of order $2$, take $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle c \rangle$. Then $HK = V_4$, so $HK \cap L = L$, while $K \cap L = \lbrace e \rbrace$ and $H(K \cap L) = H$. So without $H \subseteq L$ neither inclusion survives.

*Where the argument fails.* In Proof A, the step "$k = h^{-1}x$ lies in $L$" needs $h^{-1} \in L$; and the inclusion $H(K \cap L) \subseteq L$ needs $h \in L$.

<!-- unit: kind=false-statement id=grp.cosets.false-distributive-law-for-products check=attacked,script -->
**False statement.** *For all subgroups, $H(K \cap L) = HK \cap HL$.*

*Why it is tempting.* It looks like the distributive law of multiplication over intersection, and one inclusion always holds: an element $hk$ with $k \in K \cap L$ lies in $HK$ and in $HL$.

*Witness.* In $V_4$ as above, with $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle c \rangle$: $K \cap L = \lbrace e \rbrace$, so the left side is $H$, which has $2$ elements; $HK = V_4 = HL$, so the right side is $V_4$.

*Where the argument fails.* An element of $HK \cap HL$ is $hk = h'l$ with $h, h' \in H$, $k \in K$, $l \in L$. To put it in $H(K \cap L)$ one would need $h = h'$, so that $k = l$; nothing forces the two factorisations to share their first factor. In the witness, $b = e \cdot b = a \cdot c$ lies in $HK \cap HL$ with first factors $e$ and $a$, and no factorisation of $b$ has its second factor in $K \cap L = \lbrace e \rbrace$ and its first in $H$.

<!-- unit: kind=false-statement id=grp.cosets.false-cancellation-without-containment check=attacked,script -->
**False statement.** *If $H \cap K = L \cap K$ and $HK = LK$, then $H = L$.*

*Why it is tempting.* It reads like cancelling $K$ from both operations, and by Proof B of [[grp.cosets.dedekind-cancellation]] it does force $\lvert H \rvert = \lvert L \rvert$ for finite groups.

*Witness.* In $V_4$ as above, take $H = \langle a \rangle$, $L = \langle b \rangle$, $K = \langle c \rangle$. Then $H \cap K = \lbrace e \rbrace = L \cap K$ and $HK = V_4 = LK$, but $H \ne L$.

*Where the argument fails.* Proof A applies Dedekind's law to $H \le L$, which is false here.

*The other two hypotheses are needed as well,* even with $H \le L$. Let $C_2 = \lbrace e, a \rbrace$. With $H = \lbrace e \rbrace$ and $K = L = C_2$: $HK = C_2 = LK$, but $H \cap K = \lbrace e \rbrace \ne C_2 = L \cap K$. With $H = K = \lbrace e \rbrace$ and $L = C_2$: $H \cap K = \lbrace e \rbrace = L \cap K$, but $HK = \lbrace e \rbrace \ne C_2 = LK$.

<!-- unit: kind=false-statement id=grp.cosets.false-modular-law-for-joins check=attacked,script -->
**False statement.** *If $H \le L$ then $\langle H, K \cap L \rangle = \langle H, K \rangle \cap L$ for every subgroup $K$.*

*Why it is tempting.* It is Dedekind's law with each product set replaced by the subgroup it generates, and it holds whenever $HK = KH$, in particular in every abelian group.

*Witness.* In [[grp.cosets.eg-pentagon-in-d4]]: $K \cap L = \lbrace e \rbrace$, so the left side is $\langle H \rangle = H$, with $2$ elements. $\langle H, K \rangle = D_4$, so the right side is $L$, with $4$ elements. No group of order less than $8$ has a witness (Exercise 12), so $D_4$ is a smallest one.

*Where the argument fails.* The proof of [[grp.cosets.modular-identity-for-permuting-subgroups]] replaces $\langle H, K \rangle$ by $HK$, which needs $HK = KH$. Here $HK = \lbrace e, s, sr, r \rbrace$ is strictly smaller than $\langle H, K \rangle$: the law correctly gives $HK \cap L = H$, and the extra elements $r^2$ and $sr^2$ of $L$ lie in the join but not in $HK$.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\mathbb{Z}$, let $H = 60\mathbb{Z}$, $L = 6\mathbb{Z}$ and $K = 45\mathbb{Z}$.

(a) Find $K \cap L$, $H + (K \cap L)$, $H + K$ and $(H + K) \cap L$, each in the form $m\mathbb{Z}$.
(b) Do the same with $L' = 9\mathbb{Z}$ in place of $L$, and compare $H + (K \cap L')$ with $(H + K) \cap L'$.

<details>
<summary>Solution</summary>

**Answer.** (a) $K \cap L = 90\mathbb{Z}$, $H + (K \cap L) = 30\mathbb{Z}$, $H + K = 15\mathbb{Z}$, $(H + K) \cap L = 30\mathbb{Z}$. (b) $K \cap L' = 45\mathbb{Z}$, $H + (K \cap L') = 15\mathbb{Z}$, $H + K = 15\mathbb{Z}$, $(H + K) \cap L' = 45\mathbb{Z}$; the two sides differ.

(a) $K \cap L = \mathrm{lcm}(45, 6)\mathbb{Z} = 90\mathbb{Z}$ and $H + 90\mathbb{Z} = \gcd(60, 90)\mathbb{Z} = 30\mathbb{Z}$. $H + K = \gcd(60, 45)\mathbb{Z} = 15\mathbb{Z}$ and $15\mathbb{Z} \cap 6\mathbb{Z} = \mathrm{lcm}(15, 6)\mathbb{Z} = 30\mathbb{Z}$. The two sides agree, as Dedekind's law requires, because $6$ divides $60$, so $H \le L$.

(b) $K \cap L' = \mathrm{lcm}(45, 9)\mathbb{Z} = 45\mathbb{Z}$, which is $K$, and $H + K = 15\mathbb{Z}$; then $(H + K) \cap L' = \mathrm{lcm}(15, 9)\mathbb{Z} = 45\mathbb{Z}$. Here $9$ does not divide $60$, so $H \not\le L'$ and the law does not apply; indeed $15\mathbb{Z} \ne 45\mathbb{Z}$.

**Techniques.** None from the registry. The solution reads sums and intersections of subgroups of $\mathbb{Z}$ as greatest common divisors and least common multiples.

**Where else.** [[grp.cosets.eg-gcd-lcm-law-in-z]]; [[grp.cosets.eg-lcm-and-gcd-in-z]]; [[grp.cosets.false-dedekind-without-containment]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** The proof below of $(K \cap L)H = KH \cap L$, for subgroups $H \le L$ and $K$, has one step missing. Supply it.

> (1) Let $x = kh$ with $k \in K \cap L$ and $h \in H$. Then $x \in KH$, and $x \in L$ because $k$ and $h$ lie in the subgroup $L$. So $(K \cap L)H \subseteq KH \cap L$.
> (2) Conversely, let $x \in KH \cap L$, and write $x = kh$ with $k \in K$ and $h \in H$.
> (3) ...
> (4) So $k \in K \cap L$, and $x = kh \in (K \cap L)H$. Hence $KH \cap L \subseteq (K \cap L)H$, and the two sets are equal.

<details>
<summary>Solution</summary>

**Answer.** (3) Then $k = xh^{-1}$. Since $h \in H \subseteq L$ and $L$ is a subgroup, $h^{-1} \in L$; since also $x \in L$, the product $xh^{-1}$ lies in $L$. So $k \in L$.

The hypothesis $H \le L$ is used here, to get $h^{-1} \in L$, and in step (1), to get $h \in L$. The step mirrors Proof A of [[grp.cosets.dedekind-law]], with the factor from $H$ on the right, so it is removed by multiplying on the right by $h^{-1}$.

**Techniques.** None from the registry. The missing step solves $x = kh$ for $k$ and checks membership of $L$ factor by factor.

**Where else.** [[grp.cosets.dedekind-law.proof-chase-an-element]]; the mirror rearrangement $k = h^{-1}x$ (Proof A) appears in [[grp.cosets.product-fibres]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In $S_4$ let $L = A_4$, $H = \lbrace e, (1\,2)(3\,4) \rbrace$, and let $K$ be the set of permutations fixing $4$.

(a) List $K \cap L$ and $H(K \cap L)$.
(b) Describe $HK$ by where its elements send $4$, and list $HK \cap L$ directly from that description.
(c) Is $HK \cap L$ a subgroup?

<details>
<summary>Solution</summary>

**Answer.** (a) $K \cap L = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $H(K \cap L) = \lbrace e, (1\,2\,3), (1\,3\,2), (1\,2)(3\,4), (2\,4\,3), (1\,4\,3) \rbrace$. (b) $HK$ is the set of the $12$ permutations sending $4$ to $3$ or to $4$; $HK \cap L$ is the same six-element set as in (a). (c) No.

(a) The even permutations fixing $4$ are $e$ and the two $3$-cycles on $1, 2, 3$. Multiplying by $(1\,2)(3\,4)$ on the left, right to left: $(1\,2)(3\,4)(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 4$, $3 \mapsto 1 \mapsto 2$, $4 \mapsto 4 \mapsto 3$, which is $(2\,4\,3)$; and $(1\,2)(3\,4)(1\,3\,2)$ sends $1 \mapsto 3 \mapsto 4$, $4 \mapsto 4 \mapsto 3$, $3 \mapsto 2 \mapsto 1$, $2 \mapsto 1 \mapsto 2$, which is $(1\,4\,3)$.

(b) An element $hk$ with $k(4) = 4$ sends $4$ to $h(4)$, which is $4$ or $3$. Conversely, a permutation $x$ with $x(4) = 4$ lies in $K$, and one with $x(4) = 3$ is $(1\,2)(3\,4) \cdot (1\,2)(3\,4)x$, where $(1\,2)(3\,4)x$ fixes $4$. So $HK = \lbrace x : x(4) \in \lbrace 3, 4 \rbrace \rbrace$, with $6 + 6 = 12$ elements. The even ones fixing $4$ are $e$, $(1\,2\,3)$, $(1\,3\,2)$; the even ones sending $4$ to $3$ are $(1\,2)(3\,4)$, $(2\,4\,3)$ and $(1\,4\,3)$ (the other even permutations send $4$ to $1$ or $2$). This is the set of (a), as Dedekind's law says it must be, since $H \le A_4$.

(c) A subgroup of $A_4$ with $6$ elements does not exist ([[grp.permutations.a4-no-subgroup-of-order-6]]). Directly: $(1\,2\,3)(2\,4\,3) = (1\,2\,4)$, which is not in the set. So the law can produce a set that is not a subgroup; $HK$ is not a subgroup either: $(1\,3)$ and $(3\,4)$ lie in $HK$, but $(1\,3)(3\,4)$ sends $4$ to $1$.

**Techniques.** None from the registry. The solution describes a product set by a property of its elements and then lists the elements with that property.

**Where else.** The same description of $HK$ by the image of one point is used in [[grp.cosets.pair-multiples-and-dihedral-in-s4]] and [[grp.cosets.eg-products-in-s3]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? $H$, $K$, $L$ are subgroups of a group $G$.

(a) If $H \le L$ then $(K \cap L)H = KH \cap L$.
(b) $H(K \cap L) = HK \cap L$, whether or not $H \le L$.
(c) $H(K \cap L) = HK \cap HL$.
(d) $H(K \cap L) \subseteq HK \cap HL$.
(e) If $H \le L$ then $H(K \cap L)$ is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) False.

(a) This is the second half of [[grp.cosets.dedekind-law]]: take inverses of $H(K \cap L) = HK \cap L$, or run Exercise 2.

(b) With $K = \lbrace e \rbrace$ the two sides are $H$ and $H \cap L$; in $S_3$ take $H = \langle (1\,2) \rangle$ and $L = \langle (1\,3) \rangle$ ([[grp.cosets.false-dedekind-without-containment]]).

(c) In $V_4 = \lbrace e, a, b, c \rbrace$ with $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle c \rangle$, the left side is $H$ and the right side is $V_4$ ([[grp.cosets.false-distributive-law-for-products]]).

(d) If $x = hk$ with $h \in H$ and $k \in K \cap L$, then $x \in HK$ because $k \in K$, and $x \in HL$ because $k \in L$.

(e) Take $L = G = D_4$, $H = \langle s \rangle$, $K = \langle sr \rangle$ as in [[grp.cosets.eg-pentagon-in-d4]]. Then $H(K \cap L) = HK = \lbrace e, s, sr, r \rbrace$, which contains $r$ but not $r^2$.

**Techniques.** [[tech.drop-a-hypothesis]], in (b); [[tech.search-the-small-groups-first]], for the witnesses in $S_3$, $V_4$ and $D_4$.

**Where else.** [[grp.cosets.false-product-is-subgroup]], which (e) extends; [[grp.order.lattice-inequalities]], where (d) appears as the distributive inequality for lattices.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.05 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 5.** The lines below, put in the right order, prove: if $H \le L$, $H \cap K = L \cap K$ and $HK = LK$, then $H = L$. Two lines do not belong to the proof. Give the order and name the lines that do not belong.

- **A.** Hence the right side of the equation in line B is $H(K \cap H)$, which is contained in $HH = H$.
- **B.** Since $H \le L$, $HK \cap L = H(K \cap L)$.
- **C.** Also $H = He \subseteq H(K \cap H)$, since $e \in K \cap H$; so the right side of the equation in line B is $H$.
- **D.** By hypothesis $LK = HK$, and $L = Le \subseteq LK$. So $L \subseteq HK$, the left side of the equation in line B is $L$, and therefore $L = H$.
- **E.** To rewrite the right side of the equation in line B, recall the hypothesis $K \cap L = K \cap H$.
- **F.** Multiplying $HK = LK$ on the right by $K^{-1} = K$ gives $HKK = LKK$, that is $H = L$.
- **G.** $HK \cap L = HK \cap LK = (H \cap L)K = HK$.

<details>
<summary>Solution</summary>

**Answer.** B, E, A, C, D. Lines F and G do not belong.

B states the equation that the rest rewrites, and every other line refers to it, so it comes first. A starts "Hence" from the hypothesis recalled in E, so E comes just before A. C begins "Also" and completes the inclusion begun in A. D ends the proof: it needs the left side, and the conclusion of C that the right side is $H$.

Line F is wrong: $HKK = HK$, not $H$, because $KK = K$; product sets cannot be cancelled. Line G is wrong at its first equality. It replaces $L$ by $LK$, but $L \subseteq LK$ is in general strict. Since $LK = HK$, that step already asserts $HK \cap L = HK$, that is $HK \subseteq L$, and with D it would give $L = HK$, false whenever $HK$ is larger than $L$. The second equality, $HK \cap LK = (H \cap L)K$, is the mirror image of the false distributive law ([[grp.cosets.false-distributive-law-for-products]]) and is not valid in general, although here both sides equal $HK$: $LK = HK$, and $H \cap L = H$ because $H \le L$.

**Techniques.** [[tech.apply-dedekind-modular-law]]: the factorisation $LK = HK$ is intersected with $L$, which contains $H$.

**Where else.** This is Proof A of [[grp.cosets.dedekind-cancellation]]; the same move gives [[grp.cosets.dedekind-intermediate]] and Exercise 9.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The argument below claims that for all subgroups $H \le L$ and $K$, $\langle H, K \cap L \rangle = \langle H, K \rangle \cap L$. Exactly one step is wrong. Which, and why?

> (1) The join $\langle H, K \rangle$ contains every product $hk$ with $h \in H$, $k \in K$; so $HK \subseteq \langle H, K \rangle$.
> (2) Every element of $\langle H, K \rangle$ is a product of an element of $H$ and an element of $K$, so $\langle H, K \rangle = HK$.
> (3) Hence $\langle H, K \rangle \cap L = HK \cap L$, which is $H(K \cap L)$ by Dedekind's law, since $H \le L$.
> (4) Every element of $H(K \cap L)$ is a product of an element of $H$ and an element of $K \cap L$, so $H(K \cap L) \subseteq \langle H, K \cap L \rangle$.
> (5) $H$ and $K \cap L$ both lie in the subgroups $\langle H, K \rangle$ and $L$, hence in their intersection, which is a subgroup; so $\langle H, K \cap L \rangle \subseteq \langle H, K \rangle \cap L$.
> (6) By (3), (4) and (5), $\langle H, K \rangle \cap L \subseteq \langle H, K \cap L \rangle \subseteq \langle H, K \rangle \cap L$, so the two are equal.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

The join is the set of all finite products of elements of $H$ and of $K$ in any order, such as $k h$ or $h k h' k'$, and these need not reduce to a single product $hk$. Step (2) holds exactly when $HK$ is a subgroup, that is, when $HK = KH$ ([[grp.cosets.product-is-subgroup]]); with that hypothesis added, the argument is the proof of [[grp.cosets.modular-identity-for-permuting-subgroups]]. The other steps are sound. Step (2) is false in [[grp.cosets.eg-pentagon-in-d4]]: there $\langle H, K \rangle = D_4$ has $8$ elements and $HK = \lbrace e, s, sr, r \rbrace$ has $4$. So is the conclusion: $\langle H, K \cap L \rangle = H$ has $2$ elements, while $\langle H, K \rangle \cap L = L$ has $4$.

**Techniques.** None from the registry. Each step is tested against the definitions, and the failing step is confirmed by a witness.

**Where else.** The same confusion of the join with the product set is [[grp.foundations.false-join-is-product-set]]; compare [[grp.cosets.false-product-is-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** In $S_4$ let $C = \langle (1\,2\,3\,4) \rangle$ and $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. For each pair below compute $\lvert LC \rvert$, $\lvert HC \rvert$ and $[L \cap C : H \cap C]$, and check that $[L:H] = (\lvert LC \rvert / \lvert HC \rvert) \cdot [L \cap C : H \cap C]$.

(a) $H = V$, $L = A_4$.
(b) $H = A_4$, $L = S_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lvert LC \rvert = 24$, $\lvert HC \rvert = 8$, $[L \cap C : H \cap C] = 1$; $3 = 3 \cdot 1$. (b) $\lvert LC \rvert = 24$, $\lvert HC \rvert = 24$, $[L \cap C : H \cap C] = 2$; $2 = 1 \cdot 2$.

The elements of $C$ are $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$, $(1\,4\,3\,2)$; the two $4$-cycles are odd and $(1\,3)(2\,4)$ is even and lies in $V$.

(a) $A_4 \cap C = V \cap C = \lbrace e, (1\,3)(2\,4) \rbrace$, so the index of one in the other is $1$. By the product formula ([[grp.cosets.product-formula]]), $\lvert A_4 C \rvert = 12 \cdot 4 / 2 = 24$ and $\lvert VC \rvert = 4 \cdot 4 / 2 = 8$. So $(24/8) \cdot 1 = 3 = [A_4 : V]$.

(b) $S_4 \cap C = C$ has $4$ elements and $A_4 \cap C$ has $2$, so the index is $2$. $\lvert S_4 C \rvert = 24$ and $\lvert A_4 C \rvert = 12 \cdot 4/2 = 24$. So $(24/24) \cdot 2 = 2 = [S_4 : A_4]$.

In (a) the whole index comes from the products and none from the intersections; in (b) the reverse.

**Techniques.** None from the registry. The solution applies the product formula to each product set and Lagrange's theorem to each intersection.

**Where else.** [[grp.cosets.index-splits-across-a-subgroup]]; the cancellation theorem [[grp.cosets.dedekind-cancellation]] is the case where both factors are $1$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $L$ be a subgroup of $G$, $H$ any subset of $L$, and $K$ any subset of $G$.

(a) Prove that $HK \cap L = H(K \cap L)$.
(b) Show by an example that the equality can fail if $L$ is only a subset of $G$ containing $H$.

<details>
<summary>Solution</summary>

(a) Let $x = hk$ with $h \in H$ and $k \in K \cap L$. Then $x \in HK$, and $x \in L$ because $h, k \in L$ and $L$ is closed under products. Conversely, let $x \in HK \cap L$ and write $x = hk$ with $h \in H$, $k \in K$. Since $h \in L$ and $L$ is a subgroup, $h^{-1} \in L$; so $k = h^{-1}x \in L$, and $x \in H(K \cap L)$. $\blacksquare$

The proof uses about $L$ that it is closed under products and inverses, about $H$ only that it lies in $L$, and about $K$ nothing at all.

(b) In $\mathbb{Z}$ take $L = \lbrace 0, 1 \rbrace$, $H = \lbrace 1 \rbrace$, $K = \lbrace -1, 0 \rbrace$. Then $H + K = \lbrace 0, 1 \rbrace$, so $(H + K) \cap L = \lbrace 0, 1 \rbrace$; but $K \cap L = \lbrace 0 \rbrace$ and $H + (K \cap L) = \lbrace 1 \rbrace$. The element $0 = 1 + (-1)$ lies in $L$, while $-1 = 0 - 1$ does not: $L$ is not closed under subtracting its element $1$.

**Techniques.** [[tech.ask-what-the-proof-used]]: Proof A of the law is reread to find which hypothesis each step uses.

**Where else.** [[grp.cosets.dedekind-law.proof-chase-an-element]]; [[grp.cosets.product-fibres]], where the same rearrangement is used for subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.09 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 9.** Suppose $G = HK$ with $H \cap K = \lbrace e \rbrace$, and let $L$ be a subgroup with $H \le L$.

(a) Prove that $L = H(L \cap K)$ with $H \cap (L \cap K) = \lbrace e \rbrace$.
(b) In $S_4$ let $C = \langle (1\,2\,3) \rangle$ and $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, the symmetry group of a square, of order $8$. Show that $S_4 = CD$ with $C \cap D = \lbrace e \rbrace$, and find $L \cap D$ for $L = A_4$ and for $L$ the set of permutations fixing $4$.

<details>
<summary>Solution</summary>

(a) Since $L \subseteq G = HK$ and $H \le L$, [[grp.cosets.dedekind-intermediate]] gives $L = H(K \cap L)$. And $H \cap (L \cap K) \subseteq H \cap K = \lbrace e \rbrace$; since $e$ lies in the subgroups $H$, $L$ and $K$, $H \cap (L \cap K) = \lbrace e \rbrace$. $\blacksquare$

(b) $C \cap D$ is a subgroup of $C$ and of $D$, so its order divides $3$ and $8$ by Lagrange's theorem, and it is $\lbrace e \rbrace$. By the product formula $\lvert CD \rvert = 3 \cdot 8 = 24$, so $CD = S_4$.

- $L = A_4$: the even elements of $D$ are $e$, $(1\,3)(2\,4)$, $(1\,2)(3\,4)$, $(1\,4)(2\,3)$ (the $4$-cycles and the transpositions $(1\,3)$, $(2\,4)$ are odd). So $A_4 \cap D = V_4$ and $A_4 = C V_4$, with $\lvert C \rvert \lvert V_4 \rvert = 12$.
- $L$ the stabiliser of $4$: the elements of $D$ fixing $4$ are $e$ and $(1\,3)$. So $L = C \cdot \lbrace e, (1\,3) \rbrace$, with $3 \cdot 2 = 6$.

**Techniques.** [[tech.apply-dedekind-modular-law]] in (a); [[tech.squeeze-by-coprime-divisibility]] for $C \cap D$ in (b).

**Where else.** [[grp.products.complement]], where (a) says that a complement of $H$ in $G$ meets each subgroup containing $H$ in a complement of $H$ there; [[grp.solvable.schur-zassenhaus]]; [[grp.cosets.eg-restrict-a-factorisation-of-s4]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $N$ and $H$ be subgroups of $G$ such that $NH$ is a subgroup, $N$ is finite, $[G:H]$ is finite, and $\gcd([G:H], \lvert N \rvert) = 1$.

(a) Prove that $N \le H$.
(b) Show that the hypothesis that $NH$ is a subgroup cannot be left out.

<details>
<summary>Solution</summary>

(a) $NH$ is a subgroup containing $H$. By the first part of [[grp.cosets.product-formula]], applied to the pair $N, H$, the set $NH$ is the union of exactly $[N : N \cap H]$ left cosets of $H$; so $[NH : H] = [N : N \cap H]$. By Lagrange's theorem in $N$, $\lvert N \rvert = \lvert N \cap H \rvert \cdot [N : N \cap H]$, so $[NH : H]$ divides $\lvert N \rvert$. By the tower law for $H \le NH \le G$ ([[grp.cosets.index-multiplicative]]), $[G:H] = [G : NH]\,[NH : H]$, so $[NH : H]$ divides $[G:H]$. A common divisor of two coprime numbers is $1$, so $[NH : H] = 1$, that is $NH = H$, and $N = Ne \subseteq NH = H$. $\blacksquare$

(b) In $S_3$ let $H = \langle (1\,2) \rangle$, of index $3$, and $N = \langle (1\,3) \rangle$, of order $2$, coprime to $3$. Then $N \not\le H$. Here $NH = \lbrace e, (1\,2), (1\,3), (1\,3)(1\,2) \rbrace$ with $(1\,3)(1\,2) = (1\,2\,3)$; it has $4$ elements, which does not divide $6$, so it is not a subgroup.

When $N$ is normal, $NH$ is always a subgroup ([[grp.cosets.subgroup-times-normal]]); then (a) says that a normal subgroup whose order is coprime to the index of $H$ lies in $H$.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]]: $[NH : H]$ divides both $\lvert N \rvert$ and $[G:H]$.

**Where else.** [[grp.cosets.coprime-indices]]; [[grp.sylow.order-pq]]; Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.11 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 11.** Let $H$, $K$ and $N$ be finite subgroups of $G$. True or false?

(a) If $\lvert N \rvert$ is coprime to $\lvert H \rvert$ and to $\lvert K \rvert$, $HK$ is a subgroup and $HN = KN$, then $H = K$.
(b) If $\lvert N \rvert$ is coprime to $\lvert H \rvert$ and to $\lvert K \rvert$ and $HN = KN$, then $H = K$.
(c) If $HK$ is a subgroup, $HN = KN$, and $\lvert N \rvert$ is coprime to $\lvert H \rvert$ (but perhaps not to $\lvert K \rvert$), then $H = K$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) Put $M = HK$, a subgroup containing $H$ and $K$. By the product formula $\lvert M \rvert \cdot \lvert H \cap K \rvert = \lvert H \rvert \lvert K \rvert$, so $\lvert M \rvert$ divides $\lvert H \rvert \lvert K \rvert$, which is coprime to $\lvert N \rvert$. The subgroup $N \cap M$ has order dividing $\lvert N \rvert$ and dividing $\lvert M \rvert$ (Lagrange's theorem in each), so $N \cap M = \lbrace e \rbrace$.

Apply Dedekind's law to the subgroups $K \le M$ and $N$: $KN \cap M = K(N \cap M) = K$. Now $H = He \subseteq HN = KN$, and $H \subseteq M$; so $H \subseteq KN \cap M = K$. The same argument with $H$ and $K$ exchanged, using Dedekind's law for $H \le M$, gives $K \subseteq HN \cap M = H(N \cap M) = H$. So $H = K$. $\blacksquare$

The proof used $HN = KN$ only through $H \subseteq KN$ and $K \subseteq HN$, and it nowhere needed $N$ to be normal or $G$ to be finite. Once $H \subseteq K$ is known, a count also finishes: $H \cap N$ and $K \cap N$ are trivial by coprimality, so $\lvert H \rvert \lvert N \rvert = \lvert HN \rvert = \lvert KN \rvert = \lvert K \rvert \lvert N \rvert$, and $H = K$.

(b) In $S_3$ take $H = \langle (1\,2) \rangle$, $K = \langle (1\,3) \rangle$ and $N = \langle (1\,2\,3) \rangle$, of order $3$, coprime to $2$. Each of $HN$ and $KN$ has $2 \cdot 3 = 6$ elements, so $HN = S_3 = KN$; but $H \ne K$. Here $HK$ has $4$ elements and is not a subgroup, and the step that fails is $N \cap HK = \lbrace e \rbrace$, which used that $HK$ is a subgroup: $HK = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$ meets $N$ in $\lbrace e, (1\,3\,2) \rbrace$.

(c) Take $G = N = K$ of order $2$ and $H = \lbrace e \rbrace$. Then $HK = G$ is a subgroup, $\lvert N \rvert = 2$ is coprime to $\lvert H \rvert = 1$, and $HN = G = KN$; but $H \ne K$.

A search by the check script over all triples of subgroups of $S_3$, $C_6$, $D_4$, $Q_8$, $C_4 \times C_2$, $C_2^3$, $A_4$, $D_6$, $C_3 \times S_3$ and $S_4$ finds no case of (a) failing, as the proof requires, and finds cases of (b) failing in $S_3$, $A_4$, $D_6$, $C_3 \times S_3$ and $S_4$.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], for $N \cap HK = \lbrace e \rbrace$; [[tech.apply-dedekind-modular-law]], to intersect the product $KN$ with the subgroup $HK$ that contains $K$; [[tech.drop-a-hypothesis]], in (b) and (c).

**Where else.** [[grp.solvable.schur-zassenhaus]], where coprimality and Dedekind's law meet again; [[grp.sylow.order-pq]]; Exercise 10.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.12 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 12.** Find a group of the smallest possible order containing subgroups $H \le L$ and $K$ with $\langle H, K \cap L \rangle \ne \langle H, K \rangle \cap L$, and prove that no group of smaller order has such subgroups.

<details>
<summary>Solution</summary>

**Answer.** The order is $8$: $D_4$, with the subgroups of [[grp.cosets.eg-pentagon-in-d4]].

*$D_4$ works.* There $K \cap L = \lbrace e \rbrace$, so the left side is $H$, of order $2$, while $\langle H, K \rangle = D_4$ and the right side is $L$, of order $4$.

*No smaller group works.* Let $H \le L$ and $K$ be subgroups of any group $G$. In three cases the two sides are equal.

- If $H = L$: the left side is $\langle H, K \cap H \rangle = H$, since $K \cap H \subseteq H$; the right side is $\langle H, K \rangle \cap H = H$, since $H \subseteq \langle H, K \rangle$.
- If $L = G$: both sides are $\langle H, K \rangle$.
- If $H = \lbrace e \rbrace$: both sides are $K \cap L$.

So a witness needs $\lbrace e \rbrace < H < L < G$. By Lagrange's theorem $\lvert G \rvert = [G : L]\,[L : H]\,\lvert H \rvert$, a product of three whole numbers each at least $2$; so $\lvert G \rvert \ge 8$.

**Techniques.** [[tech.look-at-the-smallest-case]] and [[tech.search-the-small-groups-first]]: the degenerate cases are cleared first, and the first group with room for a chain of three proper inclusions is tried.

**Where else.** [[grp.cosets.false-modular-law-for-joins]]; [[grp.order.modular-lattice]]; [[grp.zoo.d4]], the smallest witness to several other false statements.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** Say that a group has *permuting subgroups* if $HK = KH$ for every two subgroups $H$, $K$.

(a) Which of the five groups of order $8$, namely $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$, have permuting subgroups?
(b) Show that in a group with permuting subgroups the identity $\langle H, K \cap L \rangle = \langle H, K \rangle \cap L$ holds for all subgroups $H \le L$ and $K$.
(c) Is the converse of (b) true? Test $S_3$.

<details>
<summary>Solution</summary>

(a) $C_8$, $C_4 \times C_2$, $C_2^3$ and $Q_8$ do; $D_4$ does not.

In an abelian group $hk = kh$ for all elements, so $HK = KH$ for all subgroups. In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ the subgroups are $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$, since every element other than $\pm 1$ has order $4$ and generates one of the three cyclic subgroups of order $4$, and two elements from different ones generate $Q_8$. If one of two subgroups contains the other, both products equal the larger one. Otherwise they are two of $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, which meet in $\lbrace \pm 1 \rbrace$; by the product formula their product set has $4 \cdot 4 / 2 = 8$ elements in either order, so both products are $Q_8$. In $D_4$, with the notation of [[grp.cosets.eg-pentagon-in-d4]], $\langle s \rangle \langle sr \rangle = \lbrace e, s, sr, r \rbrace$ and $\langle sr \rangle \langle s \rangle = \lbrace e, sr, s, r^3 \rbrace$.

(b) This is [[grp.cosets.modular-identity-for-permuting-subgroups]], whose only extra hypothesis, $HK = KH$, now holds for every pair.

(c) No. In $S_3$, $\langle (1\,2) \rangle \langle (1\,3) \rangle$ contains $(1\,2)(1\,3) = (1\,3\,2)$ but not $(1\,2\,3)$, while $\langle (1\,3) \rangle \langle (1\,2) \rangle$ contains $(1\,3)(1\,2) = (1\,2\,3)$; so $S_3$ does not have permuting subgroups. Yet the identity holds for every triple in $S_3$: by the solution of Exercise 12 a failure needs $\lbrace e \rbrace < H < L < G$, which needs $\lvert G \rvert \ge 8$.

*What else a reader might find.* Among the groups of order $8$, the two properties (permuting subgroups, and the identity for all triples) pick out the same four groups; the check script confirms this. A group in which every subgroup is normal has permuting subgroups ([[grp.cosets.dedekind-group]]); $Q_8$ is the smallest non-abelian one. There are also groups with permuting subgroups in which not every subgroup is normal, such as the non-abelian groups of order $p^3$ and exponent $p^2$ for odd primes $p$, which a reader might test for $p = 3$.

**Techniques.** [[tech.search-the-small-groups-first]]; [[tech.ask-for-the-converse]], in (c).

**Where else.** [[grp.cosets.permutable-subgroups]]; [[grp.cosets.normal-lattice-modular]], where normal subgroups supply the permuting pairs; [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.dedekind-law.14 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 14.** A *maximal chain* of subgroups from $X$ to $Y$, where $X \le Y$, is a sequence $X = X_0 < X_1 < \dots < X_n = Y$ of subgroups in which no subgroup lies strictly between $X_{i-1}$ and $X_i$; its *length* is $n$. Say that $G$ is *modular* if $\langle H, K \cap L \rangle = \langle H, K \rangle \cap L$ for all subgroups $H \le L$ and $K$ of $G$.

(a) For $\mathbb{Z}/12$, $Q_8$, $D_4$ and $A_4$, find the lengths of all maximal chains from $\lbrace e \rbrace$ to the group.
(b) State a conjecture linking modularity with the lengths of maximal chains, and say what $D_4$ shows about its converse.
(c) Prove the conjecture for finite groups.

<details>
<summary>Solution</summary>

(a) $\mathbb{Z}/12$: every maximal chain has length $3$ (the subgroups correspond to the divisors of $12$, and each step multiplies the order by a prime, for instance $1, 2, 4, 12$ or $1, 3, 6, 12$). $Q_8$: length $3$, as $\lbrace 1 \rbrace < \lbrace \pm 1 \rbrace < \langle i \rangle < Q_8$, and every subgroup of order $4$ contains $\lbrace \pm 1 \rbrace$. $D_4$: length $3$, since every subgroup of order $2$ lies in one of order $4$. $A_4$: lengths $2$ and $3$, as in $\lbrace e \rbrace < \langle (1\,2\,3) \rangle < A_4$ (a subgroup strictly between would have order $6$ by Lagrange's theorem, and $A_4$ has none, [[grp.permutations.a4-no-subgroup-of-order-6]]) and $\lbrace e \rbrace < \langle (1\,2)(3\,4) \rangle < V_4 < A_4$.

(b) *Conjecture:* in a finite modular group, all maximal chains from $\lbrace e \rbrace$ to $G$ have the same length. $A_4$ is consistent with it: it is not modular, since $H = \langle (1\,2)(3\,4) \rangle \le L = V_4$ and $K = \langle (1\,2\,3) \rangle$ give $\langle H, K \cap L \rangle = H$, since $K \cap L = \lbrace e \rbrace$, but $\langle H, K \rangle \cap L = A_4 \cap V_4 = V_4$. Here $\langle H, K \rangle = A_4$: the join lies in $A_4$ and contains elements of orders $2$ and $3$, so by Lagrange's theorem its order is a multiple of $6$ dividing $12$, that is $6$ or $12$, and $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). $D_4$ shows the converse is false: all its maximal chains have length $3$, yet it is not modular ([[grp.cosets.false-modular-law-for-joins]]).

(c) Let $G$ be finite and modular. Write $A \lessdot C$ when $A < C$ and no subgroup lies strictly between them.

*Lemma.* If $A \lessdot C$, $B \lessdot C$ and $A \ne B$, then $A \cap B \lessdot A$.

*Proof of the lemma.* $A \not\subseteq B$: otherwise $A < B < C$, since $A \ne B$, against $A \lessdot C$. Let $A \cap B \le X \le A$. By modularity, with $X \le A$ in the roles of $H \le L$ and $B$ as $K$,

$$\langle X, B \rangle \cap A = \langle X, B \cap A \rangle = X ,$$

the last step because $B \cap A \subseteq X$. Now $B \le \langle X, B \rangle \le C$, so $\langle X, B \rangle$ is $B$ or $C$. If it is $B$, then $X \le B \cap A$, so $X = A \cap B$. If it is $C$, then $X = C \cap A = A$. So nothing lies strictly between $A \cap B$ and $A$; and $A \cap B \ne A$ because $A \not\subseteq B$. $\square$

*The theorem, in a stronger form.* For subgroups $X \le Y$, every two maximal chains from $X$ to $Y$ have the same length. Proving it for every pair $X \le Y$ rather than only for $\lbrace e \rbrace \le G$ is what lets the induction pass to smaller intervals. Argue by strong induction on $m$, the least length of a maximal chain from $X$ to $Y$ (maximal chains exist because $G$ is finite): assume the statement for every interval whose least length is less than $m$. If $m = 0$ then $X = Y$ and the only chain has length $0$. If $m = 1$ then $X \lessdot Y$, and a maximal chain $X = B_0 < \dots < B_n = Y$ has $B_1$ with $X < B_1 \le Y$, so $B_1 = Y$ and $n = 1$.

Let $m \ge 2$, let $X = A_0 \lessdot A_1 \lessdot \dots \lessdot A_m = Y$ be a shortest maximal chain and $X = B_0 \lessdot \dots \lessdot B_n = Y$ any maximal chain; put $A = A_{m-1}$ and $B = B_{n-1}$. The chain $A_0, \dots, A_{m-1}$ is a maximal chain from $X$ to $A$ of length $m - 1$, so the least length for $[X, A]$ is at most $m - 1 < m$, and by the induction hypothesis every maximal chain from $X$ to $A$ has the length of $A_0, \dots, A_{m-1}$, namely $m - 1$.

If $A = B$, then $B_0, \dots, B_{n-1}$ is a maximal chain from $X$ to $A$, so $n - 1 = m - 1$.

If $A \ne B$, put $D = A \cap B$, which contains $X$. By the lemma, $D \lessdot A$ and $D \lessdot B$. Take any maximal chain from $X$ to $D$, of length $d$. Followed by $A$, it is a maximal chain from $X$ to $A$, so $d + 1 = m - 1$. Followed by $B$, it is a maximal chain from $X$ to $B$ of length $d + 1 = m - 1 < m$, so the induction hypothesis applies to $[X, B]$, and every maximal chain from $X$ to $B$ has length $m - 1$; in particular $n - 1 = m - 1$. In both cases $n = m$. $\blacksquare$

*What else a reader might find.* The proof used modularity only in the lemma, and only for the lattice of subgroups, so it proves the same for any finite lattice satisfying the identity; this is the Jordan–Dedekind chain condition of lattice theory. Applied to normal subgroups, whose lattice is modular ([[grp.cosets.normal-lattice-modular]]), it shows that all chief series of a finite group have the same length, the length part of the Jordan–Hölder theorem for chief series ([[grp.series.jordan-holder]]). A reader might also ask whether, in a modular group, the common length is always the number of prime factors of $\lvert G \rvert$ counted with multiplicity; it is in $\mathbb{Z}/12$ and $Q_8$, and in $S_3$, where every maximal chain has length $2$.

**Techniques.** [[tech.tabulate-and-guess]], in (a) and (b); [[tech.strengthen-the-statement-to-induct]], in (c), where the statement is proved for every interval $[X, Y]$.

**Where else.** [[grp.series.jordan-holder]]; [[grp.order.modular-lattice]]; [[grp.series.schreier-refinement]].

</details>

## Techniques in this lesson

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup that contains one factor.** The move in this lesson's name. Used in the proof of [[grp.cosets.dedekind-intermediate]], in Proof A of [[grp.cosets.dedekind-cancellation]], in [[grp.cosets.eg-restrict-a-factorisation-of-s4]], and in Exercises 5, 9 and 11 (where the product $KN$ is intersected with the subgroup $HK$). Where else: [[grp.products.complement]]; [[grp.solvable.schur-zassenhaus]]; [[grp.homs.butterfly]].

**[[tech.compare-sizes-to-force-equality]]: an inclusion between finite sets of the same size is an equality.** Proof B of [[grp.cosets.dedekind-cancellation]] shows $\lvert H \rvert = \lvert L \rvert$ and concludes from $H \subseteq L$; the second finish in Exercise 11(a) does the same. Where else: [[grp.cosets.index-of-intersection-equality]]; [[grp.products.internal-direct-product]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Used for $[NH : H]$ in Exercise 10, for $\lvert N \cap HK \rvert$ in Exercise 11, and for $C \cap D$ in Exercise 9. Where else: [[grp.cosets.coprime-indices]]; [[grp.products.crt]]; [[grp.sylow.order-pq]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $Hk = Hk'$ as $k'k^{-1} \in H$.** Used in the count that comes with Proof B of [[grp.cosets.dedekind-law]], which identifies the right cosets of $H$ in $HK \cap L$ with those of $H \cap K$ in $K \cap L$. Where else: [[grp.cosets.coset]]; [[grp.cosets.index-of-intersection]].

**[[tech.drop-a-hypothesis]] and [[tech.search-the-small-groups-first]].** Each hypothesis of the law and of the cancellation theorem was dropped in turn, and $S_3$, $V_4$, $C_2$ and $D_4$ supplied the witnesses ([[grp.cosets.false-dedekind-without-containment]], [[grp.cosets.false-cancellation-without-containment]], [[grp.cosets.false-modular-law-for-joins]]). Used in Exercises 4, 11, 12 and 13. Where else: [[grp.cosets.false-product-is-subgroup]]; [[grp.cosets.false-left-coset-is-right-coset]].

**[[tech.look-at-the-smallest-case]] and [[tech.ask-for-the-converse]].** Exercise 12 clears the degenerate cases and finds the first group with room for a witness; Exercise 13(c) asks whether modularity forces permuting subgroups, and $S_3$ says no. Where else: [[grp.pgroups.order-p-squared]]; [[grp.cosets.dedekind-group]].

**[[tech.tabulate-and-guess]] and [[tech.strengthen-the-statement-to-induct]].** Exercise 14 tabulates chain lengths in four groups, guesses the chain condition, and proves it for every interval $[X, Y]$ so that the induction can pass to smaller intervals. Where else: [[grp.solvable.hall-existence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.ask-what-the-proof-used]].** Exercise 8 rereads Proof A of the law and finds that only $L$ must be a subgroup. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.sylow.frattini-argument]].

Exercises 1, 2, 3, 6 and 7 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** Only the closure of $L$ under products and inverses, for the law itself; the product formula and the tower law ([[grp.cosets.product-formula]], [[grp.cosets.index-multiplicative]]) for the cancellation theorem by counting and for the index formula; and the criterion for $HK$ to be a subgroup ([[grp.cosets.product-is-subgroup]]) for the identity between joins.
- **What uses them.** The intermediate form of the law passes factorisations to subgroups, which is how complements are restricted ([[grp.products.complement]], Exercise 9) and how the Schur–Zassenhaus theorem reduces to smaller groups ([[grp.solvable.schur-zassenhaus]]). The butterfly lemma ([[grp.homs.butterfly]]) and Schreier's refinement theorem ([[grp.series.schreier-refinement]]) rewrite products such as $A(B \cap C)$ with the law. The Frattini argument ([[grp.sylow.frattini-argument]]) produces a factorisation $G = N\,N_G(P)$ that is then intersected with subgroups in the same way.
- **What they specialise and generalise.** For subgroups of $\mathbb{Z}$ the law is an identity between $\gcd$ and $\mathrm{lcm}$ ([[grp.cosets.eg-gcd-lcm-law-in-z]]). For subgroups that permute in pairs the law becomes the modular law of lattice theory ([[grp.order.modular-lattice]]); normal subgroups permute with all subgroups, so their lattice is modular ([[grp.cosets.normal-lattice-modular]]). The chain condition of Exercise 14, applied to the lattice of normal subgroups, gives the length part of the Jordan–Hölder theorem for chief series ([[grp.series.jordan-holder]]).
- **What they are easily confused with.** Dedekind's law is about the product *set* $HK$, and it holds for every triple with $H \le L$. The modular identity is about the *join* $\langle H, K \rangle$, and it can fail ([[grp.cosets.false-modular-law-for-joins]]). Neither is the distributive law $H(K \cap L) = HK \cap HL$, which fails even in $V_4$ ([[grp.cosets.false-distributive-law-for-products]]); one inclusion of it always holds, as does the modular inequality $\langle H, K \cap L \rangle \le \langle H, K \rangle \cap L$ ([[grp.order.lattice-inequalities]]).
- No connection was looked for outside group theory, beyond the arithmetic of $\gcd$ and $\mathrm{lcm}$.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the lesson text, read the whole lesson, re-derived every unit, and recomputed every concrete claim with its own scripts (both cases of the pair, the pentagon in $D_4$, the factorisations of $S_4$, every witness, Exercises 1, 3, 7, 9, 10(b) and 11(b), the searches of Exercises 11, 13 and 14, and the count of 7626 triples); all were confirmed. Every unit is now marked `attacked`. It raised thirteen objections: 2 errors, 4 unclear points and 7 nits. All are fixed; none is open.

1. *Error*, grp.cosets.false-dedekind-without-containment. "Why it is tempting" said that in $\mathbb{Z}$ with $K$ large the two sides can agree by accident; they never can, in any group, since $e \in K \cap L$ puts $H$ inside the left side and the right side lies in $L$. Fixed: "Why it is tempting" now says only that the law is quoted without its hypothesis and that $H(K \cap L) \subseteq HK$ always holds; the witness now opens with the argument that the sides agree only when $H \subseteq L$, for every $K$, and then gives $K = \lbrace e \rbrace$ as an instance. The script asserts, on all triples of subgroups of $S_3$, $D_4$, $Q_8$, $A_4$ and $S_4$, that $H \subseteq H(K \cap L)$, $HK \cap L \subseteq L$, and that the sides differ whenever $H \not\subseteq L$.
2. *Error*, x.grp.cosets.dedekind-law.05. The answer (F and G do not belong) was right but the reason given for G was wrong: it blamed $HK \cap LK = (H \cap L)K$, which is true under the exercise's hypotheses. Fixed: the solution now locates the error at the first equality of G, which replaces $L$ by the generally larger $LK$ and so asserts $HK \subseteq L$; it says the second equality is the mirror of the false distributive law and invalid in general, though here both sides are $HK$.
3. *Unclear*, grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula and the comparison after the cancellation proofs. The comparison said Proof A uses $H \le L$ twice (the absorption $H(K \cap H) = H$ holds for any subgroups) and that Proof B uses it only in its last sentence (its first sentence uses it to make $H$ finite). Fixed as proposed; the comparison now says that for finite $H$, $K$, $L$ the hypotheses force $\lvert H \rvert = \lvert L \rvert$ without containment, which was re-derived: the two product formulas of Proof B hold for any finite subgroups.
4. *Unclear*, x.grp.cosets.dedekind-law.11. The preamble made $\lvert N \rvert$ coprime to $\lvert H \rvert$ and $\lvert K \rvert$ for all parts, which part (c) and its witness contradict. Fixed: the preamble now only says $H$, $K$, $N$ are finite subgroups; (a) and (b) each state both coprimality conditions, and (b) no longer mentions $HK$. (c) is unchanged.
5. *Unclear*, x.grp.cosets.dedekind-law.01. Part (b) said "compare the two results of (b)" without saying which. Fixed: "compare $H + (K \cap L')$ with $(H + K) \cap L'$".
6. *Unclear*, grp.cosets.index-splits-across-a-subgroup (comparison after its proofs). It said the law enters only when $HK$ is a subgroup; the index $[HK \cap L : H]$ needs only $HK \cap L$ to be a subgroup, as in Case 2 of the pair. Fixed: "only when $HK \cap L$ is a subgroup (for instance when $HK$ is)", with Case 2 as the instance ($[HK \cap L : H] = 2 = [K \cap L : H \cap K]$, asserted by the script).
7. *Nit*, x.grp.cosets.dedekind-law.06. "The conclusion is false" was followed by a count showing that step (2) fails. Fixed: the solution now says step (2) fails there ($8$ against $4$ elements) and so does the conclusion ($\langle H, K \cap L \rangle = H$ with $2$ elements, $\langle H, K \rangle \cap L = L$ with $4$); both counts are asserted by the script.
8. *Nit*, grp.cosets.dedekind-law. "Since $H \le L$ the same statement can be written ..." used only commutativity of $\cap$; and the remark on subsets cited Exercise 8, which proves only the first equality, while the inversion in Proof A needs $H^{-1} = H$, $K^{-1} = K$. Fixed: "The first equality can also be written ..."; the subset remark now says Exercise 8 gives the first equality and the mirror argument of Exercise 2 the second. That argument was checked to use only that $L$ is a subgroup containing $H$; the script asserts the second equality for all subsets $H \subseteq L$ and $K$ in $S_3$. The comparison after the proofs of the law now says the same.
9. *Nit*, grp.cosets.dedekind-intermediate and grp.cosets.dedekind-cancellation. The hypotheses were not the weakest. Fixed: after the corollary, "Here $K$ may be any subset of $G$ (Exercise 8)"; after the cancellation theorem, that by Proof A $K$ may be any subset containing $e$, with where $e \in K$ is used. Both were re-derived, and the script asserts both for all subsets $K$ of $S_3$ and subgroups $H \le L$.
10. *Nit*, grp.cosets.index-splits-across-a-subgroup. The cancellation theorem is a case of the formula only under its finiteness hypothesis. Fixed: "Under this finiteness hypothesis, the cancellation theorem is the case where both parts are $1$."
11. *Nit*, x.grp.cosets.dedekind-law.14. (i) Part (c) applied the hypothesis to intervals whose least length is only known to be at most $m - 1$. Fixed: "strong induction on $m$", with the hypothesis stated. (ii) "it is in every example above" also covered $A_4$, which is not modular and has chains of length $2 < 3$. Fixed: "it is in $\mathbb{Z}/12$ and $Q_8$, and in $S_3$, where every maximal chain has length $2$"; the script now asserts the chain lengths of $S_3$.
12. *Nit*, x.grp.cosets.dedekind-law.02. "Where else" called $k = h^{-1}x$ the same rearrangement as this exercise's $k = xh^{-1}$. Fixed: "the mirror rearrangement $k = h^{-1}x$ (Proof A)".
13. *Nit*, front matter. (a) `techniques` lacked [[tech.ask-for-the-converse]]: added. (b) `assumes` lacked [[grp.cosets.eg-lcm-and-gcd-in-z]], used in Case 1, the example in $\mathbb{Z}$ and Exercise 1: added with that reason (the id resolves to a unit in the lesson on Poincaré's theorem). (c) The reason for [[grp.cosets.lagrange]] named Proof B of the cancellation theorem, which uses no Lagrange. Fixed: it now names Proof A of the index formula and the solutions of Exercises 7 and 12 (orders into indices) and of Exercises 9, 10 and 11 (divisibility). (d) The reason for [[grp.cosets.product-formula]] listed Exercise 3, whose solution counts $HK$ directly. Fixed: Exercise 3 replaced by [[grp.cosets.eg-restrict-a-factorisation-of-s4]] ($\lvert VT \rvert = 24$), and Exercise 13, whose solution counts a product in $Q_8$ by the formula, added.

Units changed in substance in round 1, for a second attack: grp.cosets.false-dedekind-without-containment; x.grp.cosets.dedekind-law.05, .11; grp.cosets.dedekind-intermediate and grp.cosets.dedekind-cancellation (the subset remarks); grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula (the comparison paragraph); grp.cosets.index-splits-across-a-subgroup.proof-two-towers (the comparison paragraph). Changed in wording only: grp.cosets.dedekind-law (and the comparison after its proofs); grp.cosets.index-splits-across-a-subgroup; x.grp.cosets.dedekind-law.01, .02, .06, .14; the front matter `techniques` and `assumes`.

**Attack, round 2 (5 December 2026).** A second agent reread the units changed in round 1, the front matter and the comparison paragraphs, and raised twelve objections: 1 gap, 3 unclear points and 8 nits. Each was re-derived before it was accepted. All are fixed; none is open.

14. *Unclear*, x.grp.cosets.dedekind-law.02. The solution said $H \le L$ is used "exactly" in step (3), but step (1) also uses it, to get $h \in L$. Fixed: "used here, to get $h^{-1} \in L$, and in step (1), to get $h \in L$."
15. *Gap*, x.grp.cosets.dedekind-law.14. Part (b) took $\langle (1\,2)(3\,4), (1\,2\,3) \rangle = A_4$ without proof, and part (a) said "no subgroup of order $6$ exists" without a citation. Fixed: (b) now says that the join lies in $A_4$ and contains elements of orders $2$ and $3$, so its order is $6$ or $12$ by Lagrange's theorem, and cites [[grp.permutations.a4-no-subgroup-of-order-6]] to exclude $6$; it also says why $K \cap L = \lbrace e \rbrace$. (a) now says a subgroup strictly between $\langle (1\,2\,3) \rangle$ and $A_4$ would have order $6$, and cites the same unit. The script now asserts $K \cap L = \lbrace e \rbrace$, that the join is $A_4$, and that nothing lies strictly between $\langle (1\,2\,3) \rangle$ and $A_4$.
16. *Nit*, front matter `assumes`. [[grp.permutations.a4-no-subgroup-of-order-6]] was used in Exercises 3 and 14 but not listed, and the reason for [[grp.cosets.lagrange]] did not mention Exercise 14. Fixed: the first is added with a reason naming Exercise 3 (c) and Exercise 14 (a), (b); the reason for Lagrange's theorem now names Exercise 14 (the subgroups of $D_4$ and $A_4$, and the join in $A_4$). The reason for [[grp.cosets.index-multiplicative]] also names the comparison after the index formula, which now uses the tower law (objection 21).
17. *Nit*, x.grp.cosets.dedekind-law.14. In the lemma's proof the sentence "$A < \langle A, B \rangle \le C$, and $\langle A, B \rangle = C$" was never used: the case split needs only $B \le \langle X, B \rangle \le C$. Fixed: the sentence is deleted. Instead of keeping $B \not\subseteq A$ and deriving $A \not\subseteq B$ "by the same argument", the proof now states the one fact it uses, $A \not\subseteq B$ (otherwise $A < B < C$, against $A \lessdot C$), and uses it at the end for $A \cap B \ne A$.
18. *Nit*, x.grp.cosets.dedekind-law.14. The induction step argued the long way that every maximal chain from $X$ to $A$ has length $m - 1$. Fixed: $A_0, \dots, A_{m-1}$ is itself such a chain, so by the induction hypothesis every maximal chain from $X$ to $A$ has its length, $m - 1$.
19. *Nit*, x.grp.cosets.dedekind-law.14 ("What else") and the Connections section. "The lattice-theoretic core of the Jordan–Hölder theorem" was loose: that theorem is usually stated for composition series, which are not chains in the lattice of normal subgroups of $G$. Fixed: applied to normal subgroups, the chain condition shows that all chief series of a finite group have the same length, the length part of the Jordan–Hölder theorem for chief series. The id [[grp.series.jordan-holder]] resolves (it is planned in the blueprint). The sentence in Connections is changed to match.
20. *Unclear*, the comparison after the proofs of the law (it sits in the unit grp.cosets.dedekind-law.proof-unions-of-right-cosets). "That count is what the index formula refines" clashed with "Neither proof uses Dedekind's law" after the index formula. Fixed: "The same index $[K \cap L : H \cap K]$ is the second factor of the index formula, and when $HK \cap L$ is a subgroup it equals $[HK \cap L : H]$."
21. *Unclear*, grp.cosets.index-splits-across-a-subgroup.proof-two-towers (the comparison after it). (i) "The ratio of the two ways of reaching $L$ through $K$-cosets" had no clear meaning. Fixed: $\lvert HK/K \rvert$ is the step $[H : H \cap K]$ of the tower through $H$, and $\lvert LK/K \rvert$ the step $[L : L \cap K]$ of the tower through $L \cap K$, each read as a number of left cosets of $K$; this was checked against the two towers in Proof B. (ii) The consequence of the law was left implicit. Fixed: when $HK \cap L$ is a subgroup, the tower law for $H \le HK \cap L \le L$ and the formula give $[L : HK \cap L] = \lvert LK/K \rvert / \lvert HK/K \rvert$, while $[HK \cap L : H] = [K \cap L : H \cap K]$, so the two factors are the indices in that chain. Re-derived: the first factor is $[L : HK \cap L]$ and the second $[HK \cap L : H]$. Case 2 of the pair now also gives $[L : HK \cap L] = 2 = 24/12$, with $LK = S_4$; the script asserts these, and $[L : H] = 4 = 2 \cdot 2$.
22. *Nit*, the same comparison and grp.cosets.index-splits-across-a-subgroup. Proof A needs only $L$ and $K$ finite, since $H \le L$; and "it holds for subgroups of $\mathbb{Z}$" was too broad, since $[L : H \cap K]$ is infinite when $H$ or $K$ is $0$ and $L$ is not. Fixed: the theorem's finite form, the heading of Proof A and the comparison now say "$L$ and $K$ finite", and the example is "non-zero subgroups $H$, $K$ of $\mathbb{Z}$".
23. *Nit*, grp.cosets.index-splits-across-a-subgroup. "Under this finiteness hypothesis" followed the display for finite groups, so "this" was ambiguous. Fixed: "When $[L : H \cap K]$ is finite, the cancellation theorem is the case where both parts are $1$." Re-derived: under the cancellation hypotheses $\lvert HK/K \rvert = \lvert LK/K \rvert$, finite because it is at most $[L : H \cap K]$, and $[L \cap K : H \cap K] = 1$, so $[L : H] = 1$.
24. *Nit*, grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula (the comparison after the cancellation proofs). The remark on witnesses was argued only for finite groups but stated without that qualification, and "Proof A is the special case of the move" read oddly. Fixed: "any finite witness ... must consist of two different subgroups $H$, $L$ of the same order"; "Proof A is an instance of the move [[tech.apply-dedekind-modular-law]]".
25. *Nit*, grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation. "$H \cap (K \cap L) \subseteq H \cap K$, which is $\lbrace e \rbrace$" proved only an inclusion. Fixed: it now adds that $e$ lies in $H$, $K$ and $L$ ($e \in K$ because $H \cap K = \lbrace e \rbrace$, which matters since $K$ may be a subset), so equality holds. The same gap in the solution of Exercise 9 (a) is closed in the same way.

Units changed in substance in round 2: x.grp.cosets.dedekind-law.14 (part (b) now proves that the join is $A_4$); grp.cosets.index-splits-across-a-subgroup (finite form now for finite $L$ and $K$); grp.cosets.index-splits-across-a-subgroup.proof-two-towers (the comparison paragraph: the meaning of the factors, the chain $H \le HK \cap L \le L$, and $[L : HK \cap L]$ in Case 2); the front matter `assumes`. Changed in wording only: x.grp.cosets.dedekind-law.02 and .09; the lemma, the induction step and "What else" of x.grp.cosets.dedekind-law.14; grp.cosets.dedekind-law.proof-unions-of-right-cosets (the comparison paragraph); grp.cosets.index-splits-across-a-subgroup.proof-product-formula-twice (its heading); grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula (the comparison paragraph); grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation; the Connections section.

**Script.** `checks/dedekind_law.py` (plain Python, permutations composed right to left) asserts the concrete claims of: the pair (both cases: the subgroups of $\mathbb{Z}$, the rule for $24x + 18y$ on a range, the eight elements of the symmetry group of the square and where each sends $1$, the description and size of $HK$ in $S_4$, and both sides of the law); the example in $\mathbb{Z}$ (the $\gcd$–$\mathrm{lcm}$ identity for all $a, b, c \le 60$ with $c$ dividing $a$, and the failure for $2, 1, 3$); the pentagon in $D_4$ (every product and intersection quoted, and the inclusions among the five subgroups); the factorisations of $S_4$; the witnesses to the four false statements, including that the groups of orders $1$ to $7$ have no witness to the failure of the identity for joins, and (after round 1) that the two sides of the law differ whenever $H \not\subseteq L$, on all triples of subgroups of $S_3$, $D_4$, $Q_8$, $A_4$ and $S_4$; and the answers to Exercises 1, 3, 4, 6, 7, 8 (the witness in $\mathbb{Z}$, and the law for all subsets $H \subseteq L$ and $K$ in $S_3$), 9, 10 (the witness, and the statement on all pairs of subgroups of the test groups), 11 (a search of all triples of subgroups of ten groups of order at most $24$, and the witnesses for (b) and (c)), 12, 13 (the five groups of order $8$ and $S_3$) and 14 (the chain lengths and modularity of $\mathbb{Z}/12$, $Q_8$, $D_4$, $A_4$ and $S_3$). After round 2 it also asserts, for the pair, $[L : HK \cap L] = 2 = \lvert LK \rvert / \lvert HK \rvert$ with $LK = S_4$, and, for Exercise 14, that the join of $\langle (1\,2)(3\,4) \rangle$ and $\langle (1\,2\,3) \rangle$ is $A_4$ and that nothing lies strictly between $\langle (1\,2\,3) \rangle$ and $A_4$. After round 1 it also asserts, as instances only, the second equality of the law for all subsets $H \subseteq L$ and $K$ in $S_3$, the corollary for every subset $K$ and the cancellation theorem for every subset $K$ containing $e$, with $H \le L$ subgroups of $S_3$. The script also tests, without earning the mark `script` for any unit, the five theorems of the Statements section and the count in Proof B of the law on all 7626 triples $H \le L$, $K$ of subgroups of $S_3$, $D_4$, $Q_8$, $C_4 \times C_2$, $C_2^3$, $A_4$, $D_6$ and $S_4$.

**Not checked by script.** The proofs; Exercises 2 and 5, which have no concrete claim; the proofs in the solutions of Exercises 8 to 14.

**Independent mathematics review, 10 December 2026.** Re-derived both modular-law proofs, the cancellation and index formulas, and the equal-length maximal-chain argument. SageMath independently checked the subgroup product and index identities through $S_4$ and the maximal-chain lengths in the four named groups. The lesson's computation script passed.
