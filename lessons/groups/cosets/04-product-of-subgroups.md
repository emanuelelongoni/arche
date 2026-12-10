---
id: lesson.grp.cosets.product-of-subgroups
title: The product set HK, its size, and when it is a subgroup
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.group
    reason: "The proof of the rules for products of subsets uses associativity in G and the inverse of a product, (st)^{-1} = t^{-1} s^{-1}."
  - id: grp.foundations.subgroup
    reason: "Proof B that HK is a subgroup when HK = KH, and Proof A of the theorem on permuting families, apply the one-step subgroup test."
  - id: grp.foundations.finite-subgroup-test
    reason: "The solution of Exercise 8 uses that a non-empty subset of a finite group closed under products is a subgroup, to accept step (6) and to say what the repaired argument proves."
  - id: grp.classification.order-up-to-7
    reason: "The solutions of Exercises 2 and 7 and the false statement on divisibility of |HK| use that every group of order at most 5 is abelian, and that S_3 is the only non-abelian group of order at most 7."
  - id: grp.foundations.intersection-of-subgroups
    reason: "Every count in the lesson is made with the subgroup H ∩ K, and the proofs use that it is a subgroup of H and of K."
  - id: grp.foundations.generated-subgroup
    reason: "Proof B of the theorem on pairwise permuting families, and the solution of Exercise 16, describe a join as the set of finite products of elements of the generating subgroups."
  - id: grp.foundations.join-of-subgroups
    reason: "The theorem on when HK is a subgroup identifies HK with the join of H and K, and the theorem on permuting families describes the join of a family."
  - id: grp.cosets.coset
    reason: "Proof B of the product formula uses that distinct left cosets of K are disjoint and that every element lies in the coset it names."
  - id: grp.cosets.coset-equality
    reason: "Proof B of the product formula and the solution of Exercise 9 turn hK = h'K into the condition that h^{-1}h' lies in K."
  - id: grp.cosets.cosets-same-size
    reason: "Proof B of the product formula uses that each left coset of K has |K| elements."
  - id: grp.cosets.lagrange
    reason: "Proof B of the product formula writes [H : H ∩ K] as |H|/|H ∩ K|; the example of order 20 and the solutions of Exercises 12 and 13 bound the order of an intersection by divisibility."
  - id: grp.cosets.index
    reason: "The first part of the product formula counts the cosets of K in HK by the index [H : H ∩ K], which may be infinite."
  - id: grp.cosets.order-of-element-divides
    reason: "The solution of Exercise 6 uses that the order of an element of a finite group divides the order of the group."
  - id: grp.cosets.index-multiplicative
    reason: "The solution of Exercise 17 uses the tower law [G : H ∩ K] = [G:H][H : H ∩ K]."
techniques: [tech.count-two-ways, tech.partition-and-compare-sizes, tech.fibres-are-cosets, tech.turn-coset-equality-into-membership, tech.compare-sizes-to-force-equality, tech.induct-on-word-length, tech.define-the-smallest-such-object, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.cosets.product-formula
    rel: specialises
    to: grp.actions.orbit-stabiliser
    reason: "For finite subgroups H and K the group H × K acts on G by (h, k)·g = h g k^{-1}; the orbit of e is HK and the stabiliser of e is the set of pairs (x, x) with x in H ∩ K, so the orbit–stabiliser count reads |H||K| = |HK||H ∩ K|."
  - from: grp.cosets.join-of-permuting-family
    rel: generalises
    to: grp.foundations.generated-by-commuting
    reason: "Elements that commute in pairs generate cyclic subgroups that permute in pairs, and the theorem then says that every element of the join is a product of elements of distinct cyclic subgroups, that is a product of powers of distinct generators."
  - from: grp.cosets.product-is-subgroup
    rel: contrasts-with
    to: grp.foundations.false-join-is-product-set
    reason: "The join of H and K always contains HK, and the theorem says the two are equal exactly when HK = KH; the false statement is the case where this condition is forgotten."
  - from: grp.cosets.subgroup-times-normal
    rel: uses
    to: grp.cosets.product-is-subgroup
    reason: "For N normal and H any subgroup, hN = Nh for every h gives HN = NH, and the theorem then makes HN a subgroup."
  - from: grp.cosets.modular-identity-for-permuting-subgroups
    rel: uses
    to: grp.cosets.product-is-subgroup
    reason: "Its proof needs HK to be the join of H and K when H and K permute."
  - from: grp.cosets.index-of-intersection
    rel: same-idea-as
    to: grp.cosets.product-formula
    reason: "Both rest on the map h(H ∩ K) -> hK from cosets in H to cosets of K; Proof B here shows it is a bijection onto the cosets inside HK, and the Poincaré lesson reads the same injection into all cosets of K as an inequality."
checks:
  scripts: [checks/product_of_subgroups.py]
  attack: {date: 2026-12-04, objections: 15, open: 0, note: "Round 1: 2 errors, 1 gap, 1 unclear, 7 nits; all fixed. Every unit attacked. A second attack ran on the changed units and those with error or gap objections: 4 nits, all fixed; nothing disputed."}
---

# The product set HK, its size, and when it is a subgroup

Throughout, $G$ is a group with identity $e$, and $H$, $K$, $L$ are subgroups of $G$. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. The dihedral group $D_n$ has order $2n$; it is generated by a rotation $r$ of order $n$ and a reflection $s$ with $s r s^{-1} = r^{-1}$, so $r^a s = s r^{-a}$ for every integer $a$.

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-two-products-in-s3 check=attacked,script -->
**Two products of subgroups of $S_3$.**

*Case 1.* Let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. Multiply each element of $H$ on the right by each element of $K$. Three of the four products are $e$, $(1\,2)$ and $(1\,3)$. For the fourth, $(1\,2)(1\,3)$, apply $(1\,3)$ first: $1 \mapsto 3 \mapsto 3$, $3 \mapsto 1 \mapsto 2$ and $2 \mapsto 2 \mapsto 1$, so $(1\,2)(1\,3) = (1\,3\,2)$. The set of products is

$$HK = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,3\,2) \rbrace .$$

Multiplying in the other order gives $(1\,3)(1\,2) = (1\,2\,3)$ in place of $(1\,3\,2)$, so $KH = \lbrace e, (1\,2), (1\,3), (1\,2\,3) \rbrace$. The set $HK$ has $4$ elements, and $4$ does not divide $6$, so $HK$ is not a subgroup of $S_3$. Directly: $(1\,3\,2)^2 = (1\,2\,3)$ is not in $HK$.

*Case 2.* Let $H = \lbrace e, (1\,2) \rbrace$ again and $K = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. The products $hk$ are $e$, $(1\,2\,3)$, $(1\,3\,2)$, $(1\,2)$, and

$$(1\,2)(1\,2\,3) = (2\,3), \qquad (1\,2)(1\,3\,2) = (1\,3) .$$

So $HK$ has $6$ elements: it is all of $S_3$. Then $KH$ is all of $S_3$ too (it also has six elements, as the next section shows), and $HK = KH$ is a subgroup.

**Prompt.** In each case compare $|HK|$ with $|H| \cdot |K|$, and compare $HK$ with $KH$. What do the two cases share, and what separates them?

<details>
<summary>What the two cases share</summary>

In both cases $H \cap K = \lbrace e \rbrace$, and $|HK| = |H| \cdot |K|$: four products, all distinct, in Case 1, and six in Case 2. So the size of the product set does not depend on whether it is a subgroup. What separates the cases is the order of the factors: in Case 1, $HK \ne KH$ and $HK$ is not a subgroup; in Case 2, $HK = KH$ and $HK$ is a subgroup. The lesson proves that both observations hold in general: $|HK| = |H||K| / |H \cap K|$ always, and $HK$ is a subgroup exactly when $HK = KH$.

</details>

## Statements

<!-- unit: kind=definition id=grp.cosets.product-set check=attacked -->
**Definition and proposition (products of subsets).** For subsets $S$ and $T$ of $G$, their *product* is the set $ST = \lbrace st : s \in S,\ t \in T \rbrace$, and the *inverse* of $S$ is $S^{-1} = \lbrace s^{-1} : s \in S \rbrace$. For $g \in G$ write $gS$ for $\lbrace g \rbrace S$ and $Sg$ for $S \lbrace g \rbrace$. Then, for all subsets $S$, $T$, $U$ of $G$ and every subgroup $H$:

1. $(ST)U = S(TU)$, so a product of several subsets needs no brackets;
2. $(ST)^{-1} = T^{-1} S^{-1}$;
3. $HH = H$ and $H^{-1} = H$.

For subgroups $H$ and $K$, the set $HK$ contains $H = He$ and $K = eK$. Say that $H$ and $K$ *permute* if $HK = KH$; this is an equality of sets and does not ask that $hk = kh$ for each $h \in H$ and $k \in K$. If $G = HK$, call this a *factorisation* of $G$; it is *exact* if moreover $H \cap K = \lbrace e \rbrace$ (some texts write $G = H \cdot K$ for an exact factorisation).

<!-- unit: kind=theorem id=grp.cosets.product-fibres check=attacked -->
**Lemma (when two products agree).** Let $h, h' \in H$ and $k, k' \in K$. Then $hk = h'k'$ if and only if there is an $x \in H \cap K$ with $h' = hx$ and $k' = x^{-1} k$. Consequently every element of $HK$ is a product $hk$ with $h \in H$ and $k \in K$ in exactly $|H \cap K|$ ways, a cardinal that may be infinite.

<!-- unit: kind=theorem id=grp.cosets.product-formula check=attacked -->
**Theorem (the product formula).**

1. For any subgroups $H$ and $K$ of any group, $HK$ is the union of the left cosets $hK$ with $h \in H$, and the rule $h(H \cap K) \mapsto hK$ is a bijection from the left cosets of $H \cap K$ in $H$ to the left cosets of $K$ contained in $HK$. So $HK$ is a union of exactly $[H : H \cap K]$ left cosets of $K$.
2. If $H$ and $K$ are finite, then
$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} ,$$
whether or not $HK$ is a subgroup. In particular, if $H \cap K = \lbrace e \rbrace$ then $|HK| = |H| \cdot |K|$.

The group $G$ itself need not be finite in part 2.

<!-- unit: kind=theorem id=grp.cosets.product-is-subgroup check=attacked -->
**Theorem (when the product is a subgroup).** For subgroups $H$ and $K$ of $G$ the following are equivalent:

- (a) $HK$ is a subgroup of $G$;
- (b) $KH \subseteq HK$;
- (c) $HK \subseteq KH$;
- (d) $KH$ is a subgroup of $G$;
- (e) $HK = KH$.

When they hold, $HK$ is the join $\langle H, K \rangle$ of $H$ and $K$, the smallest subgroup of $G$ containing both.

<!-- unit: kind=theorem id=grp.cosets.intersection-lower-bound check=attacked -->
**Corollary (large subgroups meet).** If $G$ is finite, then $|H \cap K| \ge |H| \cdot |K| / |G|$. In particular, if $|H| \cdot |K| > |G|$ then $H \cap K \ne \lbrace e \rbrace$.

<!-- unit: kind=theorem id=grp.cosets.factorisation-criterion check=attacked -->
**Corollary (recognising a factorisation).** For any group $G$, $G = HK$ if and only if $G = KH$. If $G$ is finite, these hold if and only if $|H| \cdot |K| = |G| \cdot |H \cap K|$.

<!-- unit: kind=theorem id=grp.cosets.join-of-permuting-family check=attacked -->
**Theorem (joins of subgroups that permute in pairs).** Let $(H_i)_{i \in I}$ be a non-empty family of subgroups of $G$ with $H_i H_j = H_j H_i$ for all $i, j \in I$. For a non-empty finite set $F = \lbrace i_1, \dots, i_n \rbrace$ of distinct indices, put $H_F = H_{i_1} H_{i_2} \cdots H_{i_n}$.

1. $H_F$ does not depend on the order in which the members of $F$ are listed.
2. $H_F$ is a subgroup of $G$, and it is the join of the subgroups $H_i$ with $i \in F$.
3. The join of the whole family, the subgroup generated by the union of all the $H_i$, is the set of all products $y_1 y_2 \cdots y_n$ with $n \ge 1$, $y_k \in H_{i_k}$, and $i_1, \dots, i_n$ distinct.

For a finite family $H_1, \dots, H_m$ this says that the join is $H_1 H_2 \cdots H_m$.

## Proofs

<!-- unit: kind=proof id=grp.cosets.product-set.proof-unwind-the-definitions of=grp.cosets.product-set check=attacked -->
**Proof of the rules for products of subsets.**

*Idea.* Each rule is the corresponding rule for elements, applied to every choice of elements at once.

1. An element of $(ST)U$ is $(st)u$ with $s \in S$, $t \in T$, $u \in U$, and an element of $S(TU)$ is $s(tu)$. These are equal by associativity in $G$, so both sets are $\lbrace stu : s \in S,\ t \in T,\ u \in U \rbrace$.
2. The inverse of $st$ is $t^{-1} s^{-1}$, because $(st)(t^{-1} s^{-1}) = e$. As $s$ runs over $S$ and $t$ over $T$, the element $t^{-1} s^{-1}$ runs over $T^{-1} S^{-1}$. So $(ST)^{-1} = T^{-1} S^{-1}$.
3. $HH \subseteq H$ because $H$ is closed under products, and $H = He \subseteq HH$ because $e \in H$. $H^{-1} \subseteq H$ because $H$ is closed under inverses, and every $h \in H$ is $(h^{-1})^{-1}$ with $h^{-1} \in H$, so $H \subseteq H^{-1}$. $\blacksquare$

*Uses.* [[grp.foundations.group]], [[grp.foundations.subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.product-fibres.proof-solve-for-the-overlap of=grp.cosets.product-fibres check=attacked -->
**Proof of the lemma.**

*Idea.* From $hk = h'k'$, the element $h^{-1} h' = k k'^{-1}$ is written once with letters from $H$ and once with letters from $K$, so it lies in both.

Suppose $hk = h'k'$, and let $x = h^{-1} h'$. Then $x \in H$, because $h$ and $h'$ do. Multiplying $hk = h'k'$ on the left by $h^{-1}$ and on the right by $k'^{-1}$ gives $k k'^{-1} = h^{-1} h' = x$, so $x \in K$ as well. Hence $x \in H \cap K$. By the definition of $x$, $h' = hx$. And $k' = h'^{-1} h k = (hx)^{-1} h k = x^{-1} h^{-1} h k = x^{-1} k$.

Conversely, if $h' = hx$ and $k' = x^{-1} k$ with $x \in H \cap K$, then $h' \in H$ and $k' \in K$ (since $x \in H$ and $x^{-1} \in K$), and $h'k' = h x x^{-1} k = hk$.

For the count, fix $g = hk$ in $HK$. By what was just shown, the pairs $(h', k') \in H \times K$ with $h'k' = g$ are exactly the pairs $(hx, x^{-1} k)$ with $x \in H \cap K$. Distinct $x$ give distinct pairs, because $hx = hx'$ forces $x = x'$. So $g$ has exactly $|H \cap K|$ such expressions. $\blacksquare$

*Uses.* [[grp.foundations.intersection-of-subgroups]].
*Packaging.* Direct; two inclusions, then a bijection with $H \cap K$.

<!-- unit: kind=proof id=grp.cosets.product-formula.proof-fibres-of-multiplication of=grp.cosets.product-formula check=attacked -->
**Proof A of part 2: count the pairs.**

*Idea.* Count the set $H \times K$ of pairs in two ways: there are $|H| \cdot |K|$ of them, and they fall into one pile for each element of $HK$, each pile with $|H \cap K|$ pairs.

Let $H$ and $K$ be finite, and let $\mu : H \times K \to HK$ be the map $\mu(h, k) = hk$. It is onto $HK$ by the definition of $HK$. For each $g \in HK$ the set $\mu^{-1}(g)$ of pairs with product $g$ is non-empty, and by the lemma [[grp.cosets.product-fibres]] it has exactly $|H \cap K|$ elements. These sets, one for each $g \in HK$, are disjoint and cover $H \times K$, since each pair has exactly one product. So

$$|H| \cdot |K| = |H \times K| = \sum_{g \in HK} |\mu^{-1}(g)| = |HK| \cdot |H \cap K| ,$$

and dividing by $|H \cap K|$, which is at least $1$, gives the formula. $\blacksquare$

*Uses.* [[grp.cosets.product-fibres]].
*Packaging.* Direct: one finite set counted twice.

<!-- unit: kind=proof id=grp.cosets.product-formula.proof-count-cosets-of-k-in-hk of=grp.cosets.product-formula check=attacked -->
**Proof B of both parts: count the cosets of $K$ inside $HK$.**

*Idea.* $HK$ is made of whole left cosets $hK$, and two elements of $H$ name the same coset of $K$ exactly when they lie in the same coset of $H \cap K$.

*Part 1.* For $h \in H$ the coset $hK$ lies in $HK$, since each of its elements $hk$ does. Every element $hk$ of $HK$ lies in $hK$. So $HK$ is the union of the cosets $hK$ with $h \in H$, and a left coset of $K$ is contained in $HK$ exactly when it is one of these: if a coset $C$ of $K$ lies in $HK$, it contains some $hk$, and the left coset of $K$ containing $hk$ is $hK$ ([[grp.cosets.coset]]), so $C = hK$.

For $h, h' \in H$,

$$hK = h'K \iff h^{-1} h' \in K \iff h^{-1} h' \in H \cap K \iff h(H \cap K) = h'(H \cap K) .$$

The first and last steps are the criterion for equality of left cosets ([[grp.cosets.coset-equality]]), applied to $K$ in $G$ and to $H \cap K$ in $H$. The middle step holds because $h^{-1} h'$ lies in $H$ in any case. Read from right to left, the chain says that the rule $\varphi(h(H \cap K)) = hK$ does not depend on the element $h$ chosen to name the coset, so $\varphi$ is well defined; read from left to right, it says $\varphi$ is injective. It is onto the cosets of $K$ inside $HK$ by the first paragraph. So $\varphi$ is a bijection, and the number of left cosets of $K$ in $HK$ is the number of left cosets of $H \cap K$ in $H$, which is $[H : H \cap K]$ by definition ([[grp.cosets.index]]).

*Part 2.* Let $H$ and $K$ be finite. The $[H : H \cap K]$ cosets of $K$ in $HK$ are disjoint ([[grp.cosets.coset]]) and each has $|K|$ elements ([[grp.cosets.cosets-same-size]]). By Lagrange's theorem applied to the subgroup $H \cap K$ of the finite group $H$ ([[grp.cosets.lagrange]]), $[H : H \cap K] = |H| / |H \cap K|$. So $|HK| = |K| \cdot |H| / |H \cap K|$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.cosets.cosets-same-size]], [[grp.cosets.index]], and for part 2 [[grp.cosets.lagrange]].
*Packaging.* Direct: an explicit bijection, then a count of equal blocks.

**Comparing the two proofs.** Proof A sorts the pairs $(h, k)$ by their product; Proof B sorts the elements of $H$ by the coset of $K$ they name. They are different ideas. Proof A gives only the count, and only for finite $H$ and $K$; its single tool is the lemma on when two products agree, and it never mentions a coset. Proof B needs the facts about cosets, but it proves more: part 1 holds in every group, finite or not, and it shows how $HK$ is built from cosets of $K$. The same argument with right cosets shows that $HK$ is also the union of $[K : H \cap K]$ right cosets $Hk$ of $H$. Proof B generalises in a second direction too: the map $h(H \cap K) \mapsto hK$ is injective into the set of all left cosets of $K$, which gives $[H : H \cap K] \le [G : K]$ ([[grp.cosets.index-of-intersection]]). Proof A is the orbit–stabiliser count for an action of $H \times K$, as the Connections section explains.

<!-- unit: kind=proof id=grp.cosets.product-is-subgroup.proof-inversion-swaps-the-factors of=grp.cosets.product-is-subgroup check=attacked -->
**Proof A of the theorem on when $HK$ is a subgroup: invert the set.**

*Idea.* Inverting the set $HK$ reverses the factors: $(HK)^{-1} = K^{-1} H^{-1} = KH$. A subgroup equals its own inverse, so a subgroup $HK$ must equal $KH$; and if $HK = KH$, the rules for products of subsets show at once that $HK$ is closed.

By the rules for products of subsets ([[grp.cosets.product-set]]),

$$(HK)^{-1} = K^{-1} H^{-1} = KH . \qquad (\ast)$$

*(a) implies (e).* A subgroup $X$ satisfies $X^{-1} = X$, by rule 3. So if $HK$ is a subgroup, $HK = (HK)^{-1} = KH$ by $(\ast)$.

*(e) implies (a).* Suppose $HK = KH$. The set $HK$ contains $e = ee$. It is closed under products, because, using rules 1 and 3,

$$(HK)(HK) = H(KH)K = H(HK)K = (HH)(KK) = HK .$$

It is closed under inverses, because $(HK)^{-1} = KH = HK$ by $(\ast)$. So $HK$ is a subgroup.

*(b) implies (e), and (c) implies (e).* Taking inverses of all elements preserves inclusions between sets. If $KH \subseteq HK$, then $(KH)^{-1} \subseteq (HK)^{-1}$, which by $(\ast)$ and the same rule with $H$ and $K$ exchanged says $HK \subseteq KH$; so $HK = KH$. The case (c) is the same with the roles of $H$ and $K$ exchanged.

*(e) implies (b), (c) and (d).* (b) and (c) are halves of (e). For (d): (e) is symmetric in $H$ and $K$, so the step "(e) implies (a)" with $H$ and $K$ exchanged shows that $KH$ is a subgroup.

*(d) implies (e).* This is "(a) implies (e)" with $H$ and $K$ exchanged.

*The join.* Suppose $HK$ is a subgroup. It contains $H$ and $K$. Any subgroup containing $H$ and $K$ contains every product $hk$, so it contains $HK$. So $HK$ is the smallest subgroup containing both, which is the join ([[grp.foundations.join-of-subgroups]]). $\blacksquare$

*Uses.* [[grp.cosets.product-set]], [[grp.foundations.join-of-subgroups]].
*Packaging.* A cycle of implications, each direct.

<!-- unit: kind=proof id=grp.cosets.product-is-subgroup.proof-one-step-test of=grp.cosets.product-is-subgroup check=attacked -->
**Proof B: suppose it is a subgroup, see what is forced, and check that this is enough.**

*Idea.* If $HK$ is a subgroup, then it contains each $kh$, because $kh$ is the inverse of $h^{-1} k^{-1} \in HK$; so $KH \subseteq HK$ is necessary. The one-step subgroup test shows that this necessary condition is also sufficient.

First a claim about any two subgroups $A$ and $B$ of $G$: *if $BA \subseteq AB$, then $AB$ is a subgroup and $AB \subseteq BA$.*

To prove the claim, suppose $BA \subseteq AB$. The set $AB$ contains $e = ee$. Let $x = ab$ and $y = a'b'$ be elements of $AB$, with $a, a' \in A$ and $b, b' \in B$. Then

$$x y^{-1} = a b b'^{-1} a'^{-1} = a \,(b b'^{-1} a'^{-1}) .$$

The element $b b'^{-1} a'^{-1}$ is a product of the element $b b'^{-1}$ of $B$ and the element $a'^{-1}$ of $A$, so it lies in $BA$, hence in $AB$: it equals $a'' b''$ for some $a'' \in A$ and $b'' \in B$. So $x y^{-1} = (a a'') b''$ lies in $AB$. By the one-step subgroup test ([[grp.foundations.subgroup]]), $AB$ is a subgroup. Finally, if $x \in AB$ then $x^{-1} \in AB$ because $AB$ is a subgroup, say $x^{-1} = ab$; then $x = b^{-1} a^{-1}$ lies in $BA$. So $AB \subseteq BA$, which proves the claim.

Now the theorem.

- *(a) implies (b).* Let $k \in K$ and $h \in H$. The element $h^{-1} k^{-1}$ lies in $HK$, and $HK$ is a subgroup, so its inverse $kh$ lies in $HK$. So $KH \subseteq HK$.
- *(b) implies (a) and (e).* The claim with $A = H$ and $B = K$ gives that $HK$ is a subgroup and $HK \subseteq KH$; with (b), $HK = KH$.
- *(c) implies (d) and (e).* The claim with $A = K$ and $B = H$ gives that $KH$ is a subgroup and $KH \subseteq HK$; with (c), $HK = KH$.
- *(d) implies (c).* This is "(a) implies (b)" with $H$ and $K$ exchanged.
- *(e) implies (b) and (c).* Each is half of (e).

These implications connect all five statements: (a) and (b) imply each other and imply (e); (c) and (d) imply each other and imply (e); and (e) implies (b) and (c). The statement about the join is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]].
*Packaging.* Direct, through a claim about any two subgroups; the claim is found by assuming the conclusion and asking what it forces.

**Comparing the two proofs.** Proof A works with whole sets and turns the question into algebra of subsets: one identity, $(HK)^{-1} = KH$, does nearly all the work. Proof B works with elements and shows how the condition $HK = KH$ is found rather than guessed: assume $HK$ is a subgroup, see that $KH \subseteq HK$ is forced, then check that this condition suffices. Proof B also shows that one inclusion is enough, which Proof A gets only by inverting. The two use different tools (rules for products of subsets against the one-step subgroup test), so they count as two ideas, though both rest on the fact that inverting a product reverses its factors. Proof B's method of finding the condition (assume, derive a necessary condition, test whether it is sufficient) is the one to reach for when asked "when is this set a subgroup?"

<!-- unit: kind=proof id=grp.cosets.intersection-lower-bound.proof-product-set-fits-in-g of=grp.cosets.intersection-lower-bound check=attacked -->
**Proof that large subgroups meet.**

*Idea.* The product set $HK$ is a subset of $G$, and the product formula says how large it is.

Let $G$ be finite. $HK \subseteq G$, so $|HK| \le |G|$. By the product formula [[grp.cosets.product-formula]], $|H| \cdot |K| / |H \cap K| \le |G|$, that is, $|H \cap K| \ge |H| \cdot |K| / |G|$. If $|H| \cdot |K| > |G|$, the right side is greater than $1$, so $H \cap K$ has more than one element. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]].
*Packaging.* Direct.

No second proof with a different idea is given. The natural alternative, the injection $h(H \cap K) \mapsto hK$ of [[grp.cosets.index-of-intersection]], gives $|H| / |H \cap K| \le |G| / |K|$; that is the argument of Proof B of the product formula, read as an inequality.

<!-- unit: kind=proof id=grp.cosets.factorisation-criterion.proof-count-and-invert of=grp.cosets.factorisation-criterion check=attacked -->
**Proof of the criterion for a factorisation.**

*Idea.* Inverting the set $HK$ gives $KH$, and inverting $G$ gives $G$. For finite $G$, the subset $HK$ is all of $G$ exactly when it has $|G|$ elements.

By rule 2 and rule 3 of [[grp.cosets.product-set]], $(HK)^{-1} = KH$, and $G^{-1} = G$. So if $G = HK$, then $G = G^{-1} = (HK)^{-1} = KH$; and the converse is the same argument with $H$ and $K$ exchanged.

Now let $G$ be finite. $HK$ is a subset of $G$, so $HK = G$ if and only if $|HK| = |G|$. By the product formula [[grp.cosets.product-formula]], this holds if and only if $|H| \cdot |K| / |H \cap K| = |G|$, that is $|H| \cdot |K| = |G| \cdot |H \cap K|$. $\blacksquare$

*Uses.* [[grp.cosets.product-set]], [[grp.cosets.product-formula]].
*Packaging.* Direct.

In particular a factorisation $G = HK$ has $HK = KH$, so by [[grp.cosets.product-is-subgroup]] the two factors always permute.

<!-- unit: kind=proof id=grp.cosets.join-of-permuting-family.proof-build-up-from-pairs of=grp.cosets.join-of-permuting-family check=attacked -->
**Proof A of the theorem on permuting families: build the join up two subgroups at a time.**

*Idea.* Adjacent factors of a product of subgroups that permute can be swapped. So a product of finitely many of them is a product of two subgroups that permute, and the theorem for two subgroups applies; induct on the number of factors.

*Statement 1.* Let $i, j \in I$ and let $X$ and $Y$ be subsets of $G$ (possibly $\lbrace e \rbrace$). By the associativity of products of subsets ([[grp.cosets.product-set]]),

$$X H_i H_j Y = X (H_i H_j) Y = X (H_j H_i) Y = X H_j H_i Y .$$

So swapping two adjacent factors of $H_{i_1} \cdots H_{i_n}$ does not change the set. Every rearrangement of a finite list can be reached by swapping adjacent entries one pair at a time, so $H_F$ does not depend on the order of the list.

*Statement 2, by induction on the number $n$ of elements of $F$.* If $n = 1$, $H_F$ is one of the subgroups $H_i$. Let $n \ge 2$, suppose statement 2 holds for sets of $n - 1$ indices, choose $i \in F$ and put $F' = F \setminus \lbrace i \rbrace$. By statement 1, listing $i$ first and then listing it last,

$$H_i H_{F'} = H_F = H_{F'} H_i .$$

By the induction hypothesis $H_{F'}$ is a subgroup. So $H_i$ and $H_{F'}$ are two subgroups that permute, and by [[grp.cosets.product-is-subgroup]] their product $H_F$ is a subgroup. It contains each $H_j$ with $j \in F$: take the factor from $H_j$ and the identity from every other factor. Any subgroup containing all these $H_j$ contains every product of their elements, so it contains $H_F$. Hence $H_F$ is the smallest subgroup containing all $H_j$ with $j \in F$, which is their join.

*Statement 3.* Let $U$ be the union of the sets $H_F$ over all non-empty finite $F \subseteq I$. If $F \subseteq F''$, then $H_F \subseteq H_{F''}$: list the members of $F$ first, as statement 1 allows, and take the identity from each later factor. $U$ is a subgroup: it is not empty, and if $x \in H_F$ and $y \in H_{F'}$, then $x$ and $y$ both lie in $H_{F \cup F'}$, which is a subgroup by statement 2, so $x y^{-1} \in H_{F \cup F'} \subseteq U$; the one-step subgroup test ([[grp.foundations.subgroup]]) applies. $U$ contains every $H_i$, and any subgroup containing every $H_i$ contains every $H_F$ and so contains $U$. So $U$ is the join of the family. Finally, a product $y_1 \cdots y_n$ with $y_k \in H_{i_k}$ and $i_1, \dots, i_n$ distinct is an element of $H_F$ for $F = \lbrace i_1, \dots, i_n \rbrace$, listed in that order; and every element of $H_F$ is such a product. So $U$ is the set of these products. $\blacksquare$

*Uses.* [[grp.cosets.product-set]], [[grp.cosets.product-is-subgroup]], [[grp.foundations.subgroup]], [[grp.foundations.join-of-subgroups]].
*Packaging.* Induction on the number of factors.

<!-- unit: kind=proof id=grp.cosets.join-of-permuting-family.proof-shorten-words of=grp.cosets.join-of-permuting-family check=attacked -->
**Proof B: start from all words and shorten them.**

*Idea.* The join consists of all finite products of elements of the $H_i$, with repetitions allowed. A repeated subgroup can be moved next to its earlier occurrence and absorbed, because $H_i H_i = H_i$. So every product shortens to one with factors from distinct members.

Statement 1 is proved as in Proof A. By [[grp.foundations.generated-subgroup]], the join $J$ of the family is the set of all finite products of elements of the union of the $H_i$ and their inverses. Each $H_i$ contains the inverses of its elements and contains $e$, so $J$ is the set of all products $y_1 \cdots y_n$ with $n \ge 1$ and each $y_k$ in some $H_{i_k}$, the indices $i_k$ not necessarily distinct.

*Claim.* Such a product lies in $H_F$, where $F$ is the set of indices $i_1, \dots, i_n$ with repetitions removed. The proof is by induction on $n$. For $n = 1$ there is nothing to prove. Let $n \ge 2$, and let $F'$ be the set of indices $i_2, \dots, i_n$. By the induction hypothesis $y_2 \cdots y_n \in H_{F'}$.

- If $i_1 \notin F'$, then $y_1 y_2 \cdots y_n \in H_{i_1} H_{F'} = H_F$, listing $i_1$ first.
- If $i_1 \in F'$, then $F = F'$. If $F' = \lbrace i_1 \rbrace$ then $H_{F'} = H_{i_1}$; otherwise, by statement 1, $H_{F'} = H_{i_1} H_{F' \setminus \lbrace i_1 \rbrace}$. Either way, since $H_{i_1} H_{i_1} = H_{i_1}$ ([[grp.cosets.product-set]]), $y_1 y_2 \cdots y_n \in H_{i_1} H_{F'} = H_{F'} = H_F$.

This proves the claim. So $J$ is contained in the union of the sets $H_F$. Conversely every $H_F$ lies in $J$, since $J$ contains each $H_i$ and is closed under products. So $J$ is the union of the $H_F$, and, as at the end of Proof A, this is the set of products with factors from distinct members: statement 3.

For statement 2, apply statement 3 to the family $(H_j)_{j \in F}$, which also permutes in pairs: its join is the union of the sets $H_{F''}$ over non-empty $F'' \subseteq F$. Each such $H_{F''}$ lies in $H_F$ (list $F''$ first and take the identity from the remaining factors). So the join of $(H_j)_{j \in F}$ is $H_F$, which is therefore a subgroup. $\blacksquare$

*Uses.* [[grp.cosets.product-set]], [[grp.foundations.generated-subgroup]].
*Packaging.* Induction on the length of a word.

**Comparing the two proofs.** Both start from statement 1, the swapping of adjacent factors. From there they run in opposite directions. Proof A works from below: it builds the subgroups $H_F$ by the theorem for two subgroups and shows that their union is a subgroup big enough to be the join. Proof B works from above: it starts from the description of the join as all words and shows that the words collapse. Proof B does not use the theorem for two subgroups at all, and with the family $\lbrace H, K \rbrace$ it gives a third proof that $HK$ is a subgroup when $HK = KH$. Proof A uses less about joins: only that a join is the smallest subgroup containing the family, not its description by words.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-products-in-s3 check=attacked,script -->
**Example (every product of two subgroups of $S_3$).** $S_3$ has six subgroups: $\lbrace e \rbrace$, the three subgroups of order $2$, namely $T_1 = \lbrace e, (2\,3) \rbrace$, $T_2 = \lbrace e, (1\,3) \rbrace$, $T_3 = \lbrace e, (1\,2) \rbrace$, the subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and $S_3$. A product with $\lbrace e \rbrace$ or with $S_3$ as one factor is the other factor or $S_3$. A subgroup times itself is itself: $XX = X$ for every subgroup $X$ (rule 3 of [[grp.cosets.product-set]]), so $A_3 A_3 = A_3$ and $T_i T_i = T_i$. For $i \ne j$, $T_i \cap T_j = \lbrace e \rbrace$, so $|T_i T_j| = 4$ by the product formula, and $T_i T_j$ is not a subgroup, since $4$ does not divide $6$ ([[grp.cosets.lagrange]]); so $T_i T_j \ne T_j T_i$ by [[grp.cosets.product-is-subgroup]]. $T_i \cap A_3 = \lbrace e \rbrace$, so $|T_i A_3| = 6$, and $T_i A_3 = A_3 T_i = S_3$. So two subgroups of $S_3$ fail to permute exactly when they are two different subgroups of order $2$.

<!-- unit: kind=example id=grp.cosets.eg-factorisations-of-s4 check=attacked,script -->
**Example (three factorisations of $S_4$).** Each is found by the criterion [[grp.cosets.factorisation-criterion]]: check that $|H| \cdot |K| = 24 \cdot |H \cap K|$.

- Let $D$ be the subgroup generated by $(1\,2\,3\,4)$ and $(1\,3)$, the symmetries of a square with corners $1, 2, 3, 4$ in order; it has $8$ elements: $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$, $(1\,4\,3\,2)$, $(1\,3)$, $(2\,4)$, $(1\,2)(3\,4)$, $(1\,4)(2\,3)$. Let $S$ be the subgroup of the six permutations fixing $4$. The only elements of $D$ fixing $4$ are $e$ and $(1\,3)$, so $|D \cap S| = 2$ and $8 \cdot 6 = 24 \cdot 2$. So $S_4 = DS$.
- $A_4$, of order $12$, contains no transposition, so $A_4 \cap \lbrace e, (1\,2) \rbrace = \lbrace e \rbrace$ and $12 \cdot 2 = 24$. So $S_4 = A_4 \lbrace e, (1\,2) \rbrace$.
- $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$: each of its non-identity elements moves $4$, so $V_4 \cap S = \lbrace e \rbrace$ and $4 \cdot 6 = 24$. So $S_4 = V_4 S$, an exact factorisation.

<!-- unit: kind=example id=grp.cosets.eg-order-twenty check=attacked -->
**Example (a group of order $20$ has at most one subgroup of order $5$).** Let $G$ have order $20$ and let $P$ and $Q$ be subgroups of order $5$ with $P \ne Q$. Their intersection is a subgroup of $P$, so its order divides $5$ ([[grp.cosets.lagrange]]); it is not $5$, since then $P \cap Q = P$ would give $P \subseteq Q$ and so $P = Q$, the two having the same order. So $P \cap Q = \lbrace e \rbrace$ and $|PQ| = 25$ by the product formula. But $PQ$ is a subset of $G$, which has $20$ elements. So $P = Q$. Nothing here says that such a subgroup exists; that needs Cauchy's theorem ([[grp.actions.cauchy]]).

<!-- unit: kind=example id=grp.cosets.eg-a5-as-a-product check=attacked,script -->
**Example ($A_5$ as a product).** In $A_5$, of order $60$, let $A$ be the subgroup of even permutations fixing $5$, a copy of $A_4$ of order $12$, and let $C$ be the subgroup generated by the $5$-cycle $c = (1\,2\,3\,4\,5)$, of order $5$. A power $c^k$ with $1 \le k \le 4$ sends $5$ to $k$, so it does not fix $5$; hence $A \cap C = \lbrace e \rbrace$. Since $12 \cdot 5 = 60$, $A_5 = AC = CA$, an exact factorisation.

<!-- unit: kind=false-statement id=grp.cosets.false-product-is-subgroup check=attacked,script -->
**False: "the product $HK$ of two subgroups is a subgroup."**

*Why it is tempting.* $HK$ contains $e$, $H$ and $K$, and in every abelian group it is a subgroup, by [[grp.cosets.product-is-subgroup]], since there $HK = KH$.

*Witness.* $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$, as in the pair: $HK = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$ has $4$ elements, and $4$ does not divide $6$. Concretely, $(1\,3)$ and $(1\,2)$ both lie in $HK$, but their product $(1\,3)(1\,2) = (1\,2\,3)$ does not.

*Where the argument fails.* To show $(hk)(h'k') \in HK$ one must rewrite the middle $kh'$ as some $h''k''$, that is, one needs $KH \subseteq HK$. Here $(1\,3)(1\,2) = (1\,2\,3)$ lies in $KH$ and not in $HK$.

<!-- unit: kind=false-statement id=grp.cosets.false-product-size-divides-means-subgroup check=attacked,script -->
**False: "if $|HK|$ divides $|G|$, then $HK$ is a subgroup."**

*Why it is tempting.* It is the converse of a true statement: if $HK$ is a subgroup then $|HK|$ divides $|G|$, by Lagrange's theorem. And in $S_3$, the only group of order less than $8$ in which products of two subgroups fail to be subgroups, every failure has $|HK| = 4$, which does not divide $6$.

*Witness.* $D_4$ with $H = \lbrace e, s \rbrace$ and $K = \lbrace e, sr \rbrace$. Since $s \cdot sr = r$, $HK = \lbrace e, s, sr, r \rbrace$, which has $4$ elements, and $4$ divides $8$. But $r^2 = r \cdot r$ is not in $HK$, so $HK$ is not a subgroup. No group of order less than $8$ is a witness: every group of order at most $7$ other than $S_3$ is abelian ([[grp.classification.order-up-to-7]]), where every $HK$ is a subgroup, and $S_3$ was just described.

*Where the argument fails.* Divisibility is a consequence of being a subgroup, not a test for it. The test is $HK = KH$, and here $KH = \lbrace e, s, sr, r^3 \rbrace$, since $sr \cdot s = s s r^{-1} = r^3$.

<!-- unit: kind=false-statement id=grp.cosets.false-permuting-means-commuting check=attacked,script -->
**False: "$HK = KH$ means that $hk = kh$ for all $h \in H$ and $k \in K$."**

*Why it is tempting.* The words "$H$ and $K$ permute" sound like "their elements commute", and commuting elements do give $HK = KH$.

*Witness.* In $S_3$ let $H = A_3$ and $K = \lbrace e, (1\,2) \rbrace$. Then $HK = KH = S_3$, by Case 2 of the pair. But $(1\,2)(1\,2\,3) = (2\,3)$ while $(1\,2\,3)(1\,2) = (1\,3)$.

*Where the argument fails.* $HK = KH$ is an equality of sets: each product $kh$ equals some $h'k'$, with $h'$ and $k'$ allowed to differ from $h$ and $k$. Here $(1\,2)(1\,2\,3) = (2\,3)$, and $(2\,3)$ is also $(1\,3\,2)(1\,2)$: the element of $A_3$ changes when the factors change places.

<!-- unit: kind=false-statement id=grp.cosets.false-factorisation-needs-normal-factor check=attacked,script -->
**False: "if $G = HK$, then $H$ or $K$ is normal in $G$."**

*Why it is tempting.* The factorisations met first, $\mathbb{Z} = 2\mathbb{Z} + 3\mathbb{Z}$, internal direct products and semidirect products, all have a normal factor, and a normal factor makes $HK$ a subgroup for free.

*Witness.* $S_4 = DS$ from the example of three factorisations, with $D$ the symmetries of a square and $S$ the permutations fixing $4$. Neither is normal. Conjugating $S$ by $(3\,4)$ gives the permutations fixing $3$, a different subgroup. Conjugating $(1\,3) \in D$ by $(1\,2)$ gives $(1\,2)(1\,3)(1\,2)^{-1} = (2\,3)$, which is not in $D$.

*Where the argument fails.* There is no argument: normality is one way to make two subgroups permute, but the only thing a factorisation forces is $HK = KH$ ([[grp.cosets.factorisation-criterion]]).

<!-- unit: kind=false-statement id=grp.cosets.false-order-of-product-divides check=attacked,script -->
**False: "if $h$ and $k$ have finite order, then the order of $hk$ divides $|h| \cdot |k|$."**

*Why it is tempting.* When $\langle h \rangle \langle k \rangle$ is a finite subgroup the statement is true (Exercise 6), and it holds for commuting elements.

*Witness.* In $S_3$, $(1\,2)$ and $(1\,3)$ have order $2$, and their product $(1\,3\,2)$ has order $3$, which does not divide $4$.

*Where the argument fails.* The true version puts $hk$ inside the subgroup $\langle h \rangle \langle k \rangle$, of order dividing $|h| \cdot |k|$. Here $\langle h \rangle \langle k \rangle$ is the four-element set of the pair, which is not a subgroup, and the subgroup generated by $h$ and $k$ is $S_3$, of order $6$.

<!-- unit: kind=false-statement id=grp.cosets.false-product-formula-for-subsets check=attacked,script -->
**False: "$|ST| \cdot |S \cap T| = |S| \cdot |T|$ for finite subsets $S$ and $T$" (the hypothesis that $S$ and $T$ are subgroups, dropped).**

The formula is written without division so that it makes sense when $S \cap T$ is empty; for disjoint non-empty subsets it fails at once, since the left side is $0$. The witness below has $S \cap T$ non-empty, so it refutes the form with division too.

*Why it is tempting.* The product formula mentions nothing but sizes and an intersection, all of which make sense for subsets.

*Witness.* In the cyclic group $C_3 = \lbrace e, a, a^2 \rbrace$ let $S = T = \lbrace e, a \rbrace$. Then $ST = \lbrace e, a, a^2 \rbrace$ has $3$ elements and $S \cap T = S$ has $2$, so $|ST| \cdot |S \cap T| = 6$, but $|S| \cdot |T| = 4$.

*Where the argument fails.* At the lemma [[grp.cosets.product-fibres]], which uses that $h^{-1} h'$ lies in $H$ and $k k'^{-1}$ lies in $K$. For subsets the number of ways to write an element is not constant: $e = e \cdot e$ in one way, $a = e \cdot a = a \cdot e$ in two, and $a^2 = a \cdot a$ in one.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $D_4$, with $r$ the quarter turn and $s$ a reflection, list the sets $HK$ and $KH$ for each pair below, and say whether $HK$ is a subgroup.

(a) $H = \lbrace e, s \rbrace$ and $K = \lbrace e, sr^2 \rbrace$.
(b) $H = \lbrace e, s \rbrace$ and $K = \lbrace e, sr \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $HK = KH = \lbrace e, s, sr^2, r^2 \rbrace$, a subgroup. (b) $HK = \lbrace e, s, sr, r \rbrace$ and $KH = \lbrace e, s, sr, r^3 \rbrace$; $HK$ is not a subgroup.

Use $s^2 = e$ and $r^a s = s r^{-a}$.

(a) The products are $e$, $sr^2$, $s$ and $s \cdot sr^2 = r^2$. In the other order, $sr^2 \cdot s = s (r^2 s) = s s r^{-2} = r^{2}$, since $r^{-2} = r^2$. So $HK = KH$, and by [[grp.cosets.product-is-subgroup]] $HK$ is a subgroup; it is the four-group $\lbrace e, r^2, s, sr^2 \rbrace$.

(b) The products are $e$, $sr$, $s$ and $s \cdot sr = r$. In the other order, $sr \cdot s = s (rs) = s s r^{-1} = r^3$. So $HK \ne KH$, and $HK$ is not a subgroup; for instance $r \in HK$ but $r^2 \notin HK$.

**Techniques.** None from the registry. The products are computed from the relations of $D_4$ and the theorem on when $HK$ is a subgroup is applied to them.

**Where else.** Exercise 18 does the same computation in every $D_n$ and finds the rule. The structure of $D_n$ is collected in [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.02 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 2.** Find a group $G$ of the smallest possible order with two subgroups $H$ and $K$ such that $HK$ is not a subgroup. Say why no group of smaller order will do.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $6$: in $S_3$ take $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$.

*The example.* $HK = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$ has $4$ elements, and a subgroup of $S_3$ has order dividing $6$.

*No smaller group.* In an abelian group $hk = kh$ for all $h$ and $k$, so $HK = KH$, and $HK$ is a subgroup by [[grp.cosets.product-is-subgroup]]. Every group of order at most $5$ is abelian ([[grp.classification.order-up-to-7]]).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same search finds the smallest witnesses in [[grp.cosets.false-product-size-divides-means-subgroup]] (order $8$) and in Exercise 7. The standard list of small counterexamples is [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing reason in this proof that $HK$ is a subgroup when $HK = KH$.

> Suppose $HK = KH$. The set $HK$ contains $e = ee$. It is closed under products, since $(HK)(HK) = H(KH)K = H(HK)K = (HH)(KK) = HK$. It is closed under inverses, since $\underline{\qquad\qquad}$. So $HK$ is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** $(HK)^{-1} = K^{-1} H^{-1} = KH = HK$.

In words: the inverse of an element $hk$ is $k^{-1} h^{-1}$, which lies in $KH$ because $k^{-1} \in K$ and $h^{-1} \in H$; and $KH = HK$ by hypothesis. The first equality is rule 2 of [[grp.cosets.product-set]] and the second is rule 3, applied to $H$ and to $K$.

**Techniques.** None from the registry. The step is the rule for inverting a product of subsets.

**Where else.** The same identity $(HK)^{-1} = KH$ proves [[grp.cosets.factorisation-criterion]], and the rule $(gH)^{-1} = H g^{-1}$ behind the bijection of [[grp.cosets.left-right-bijection]] is the same inversion rule with one factor a single element.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** In the group $\mathbb{Z}$ under addition, the product set of two subgroups is written $H + K = \lbrace h + k : h \in H,\ k \in K \rbrace$ and its cosets $a + K$.

(a) For $H = 4\mathbb{Z}$ and $K = 6\mathbb{Z}$, find $H + K$, the number of cosets of $K$ contained in $H + K$, and $[H : H \cap K]$.
(b) The same for $H = 4\mathbb{Z}$ and $K = 10\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $H + K = 2\mathbb{Z}$; three cosets; $[4\mathbb{Z} : 12\mathbb{Z}] = 3$. (b) $H + K = 2\mathbb{Z}$; five cosets; $[4\mathbb{Z} : 20\mathbb{Z}] = 5$.

(a) Every element of $4\mathbb{Z} + 6\mathbb{Z}$ is even, and $2 = 4 \cdot (-1) + 6 \cdot 1$, so every even number $2m = 4(-m) + 6m$ lies in it: $H + K = 2\mathbb{Z}$. The cosets of $6\mathbb{Z}$ in $2\mathbb{Z}$ are $6\mathbb{Z}$, $2 + 6\mathbb{Z}$ and $4 + 6\mathbb{Z}$: three. And $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$, the multiples of the least common multiple, whose cosets in $4\mathbb{Z}$ are $12\mathbb{Z}$, $4 + 12\mathbb{Z}$, $8 + 12\mathbb{Z}$: three.

(b) Again $2 = 4 \cdot 3 + 10 \cdot (-1)$, so $H + K = 2\mathbb{Z}$. The cosets of $10\mathbb{Z}$ in $2\mathbb{Z}$ are $2j + 10\mathbb{Z}$ for $j = 0, \dots, 4$: five. $4\mathbb{Z} \cap 10\mathbb{Z} = 20\mathbb{Z}$, with cosets $4j + 20\mathbb{Z}$ for $j = 0, \dots, 4$ in $4\mathbb{Z}$: five.

The subgroups $H$ and $K$ are infinite, so part 2 of [[grp.cosets.product-formula]] does not apply, but part 1 does, and the two counts agree as it says.

**Techniques.** None from the registry. The sets are computed from the arithmetic of $\mathbb{Z}$ and the counts compared with part 1 of the product formula.

**Where else.** The intersection $m\mathbb{Z} \cap n\mathbb{Z}$ and the sum $m\mathbb{Z} + n\mathbb{Z}$ are described by the least common multiple and the greatest common divisor in [[grp.foundations.lattice-of-z]]; the same counts reappear as indices in [[grp.cosets.index-of-intersection]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** In $S_4$ let $H$ be the subgroup of permutations fixing $4$ and $K$ the subgroup of permutations fixing $1$. Find $|HK|$, decide whether $HK$ is a subgroup, and describe $HK$ and $KH$ by a condition on the permutations they contain.

<details>
<summary>Solution</summary>

**Answer.** $|HK| = 18$; $HK$ is not a subgroup. $HK$ is the set of $\sigma \in S_4$ with $\sigma(1) \ne 4$, and $KH$ the set of $\sigma$ with $\sigma(4) \ne 1$.

$|H| = |K| = 6$, and $H \cap K$ consists of the permutations fixing both $1$ and $4$, namely $e$ and $(2\,3)$. By [[grp.cosets.product-formula]], $|HK| = 36 / 2 = 18$, which does not divide $24$; so $HK$ is not a subgroup.

*Description of $HK$.* For $h \in H$ and $k \in K$, $(hk)(1) = h(k(1)) = h(1)$, and $h(1) \ne 4$ because $h$ fixes $4$ and is injective. So every element of $HK$ sends $1$ somewhere other than $4$. There are $24 - 6 = 18$ permutations with $\sigma(1) \ne 4$, since exactly $6$ send $1$ to $4$. The set $HK$ is contained in this set and has the same size, so the two are equal.

*Description of $KH$.* By the same argument, $(kh)(4) = k(4) \ne 1$ for $k \in K$, $h \in H$, and there are $18$ permutations with $\sigma(4) \ne 1$; so $KH$ is that set.

The two sets differ: $(1\,2\,4)$ sends $1$ to $2$ and $4$ to $1$, so it lies in $HK$ and not in $KH$. This confirms by [[grp.cosets.product-is-subgroup]] that $HK$ is not a subgroup.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same comparison (one inclusion, then equal sizes) proves the factorisations of Exercise 14 and the internal direct product criterion [[grp.products.internal-direct-product]]. The description generalises: if a group acts on a set and $H$, $K$ are the stabilisers of points $x$ and $y$, then $HK$ is the set of elements $g$ with $g \cdot y$ in the orbit $H \cdot y$, by [[grp.actions.transporter-is-coset]]. Here $y = 1$ and $H \cdot 1$ is the set with elements $1, 2, 3$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness for each.

(a) If $H$ and $K$ are finite subgroups of $G$ and $HK$ is a subgroup, then for all $h \in H$ and $k \in K$ the order of $hk$ divides $|H| \cdot |K|$.
(b) If $h, k \in G$ have finite order, then the order of $hk$ divides $|h| \cdot |k|$.
(c) If $h, k \in G$ and the set $\langle h \rangle \langle k \rangle$ is a finite subgroup, then the order of $hk$ divides $|h| \cdot |k|$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) The subgroup $HK$ is finite, since it has $|H||K| / |H \cap K|$ elements by [[grp.cosets.product-formula]], and it contains $hk$. The order of an element of a finite group divides the order of the group ([[grp.cosets.order-of-element-divides]]), so the order of $hk$ divides $|HK|$. And $|HK| \cdot |H \cap K| = |H| \cdot |K|$, so $|HK|$ divides $|H| \cdot |K|$.

(b) In $S_3$, $(1\,2)$ and $(1\,3)$ have order $2$ and $(1\,2)(1\,3) = (1\,3\,2)$ has order $3$, which does not divide $4$.

(c) The subgroups $\langle h \rangle$ and $\langle k \rangle$ are finite, because each is contained in the finite set $\langle h \rangle \langle k \rangle$. Apply (a) with $H = \langle h \rangle$ and $K = \langle k \rangle$, using $|\langle h \rangle| = |h|$ and $|\langle k \rangle| = |k|$.

**Techniques.** None from the registry. Part (a) combines the product formula with the fact that element orders divide the group order; (b) is settled by the first witness in $S_3$.

**Where else.** For commuting elements of coprime orders the order of the product is exactly $|h| \cdot |k|$ ([[grp.foundations.commuting-coprime-orders]]). The witness in (b) is [[grp.cosets.false-order-of-product-divides]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.07 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 7.** True or false? Give a proof or a witness for each.

(a) If $G = HK$ for subgroups $H$ and $K$, then $H$ and $K$ permute.
(b) If $G = HKL$ for subgroups $H$, $K$ and $L$, then each two of $H$, $K$, $L$ permute.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) This is [[grp.cosets.factorisation-criterion]]: $KH = (HK)^{-1} = G^{-1} = G = HK$.

(b) In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$, $K = \lbrace e, (1\,3) \rbrace$ and $L = \lbrace e, (2\,3) \rbrace$. The eight products $hkl$ are

$$e,\ (2\,3),\ (1\,3),\ (1\,3)(2\,3) = (1\,3\,2),\ (1\,2),\ (1\,2)(2\,3) = (1\,2\,3),\ (1\,2)(1\,3) = (1\,3\,2),\ (1\,2)(1\,3)(2\,3) = (1\,3),$$

which between them give all six elements of $S_3$. So $S_3 = HKL$. But no two of $H$, $K$, $L$ permute: they are distinct subgroups of order $2$, and by [[grp.cosets.eg-products-in-s3]] the product of two of them has $4$ elements and is not a subgroup. A more degenerate witness: $L = G$ and $H$, $K$ any two subgroups that do not permute. $S_3$ is the smallest group with a witness: in an abelian group any two subgroups permute, and every group of order at most $5$ is abelian ([[grp.classification.order-up-to-7]]).

So the argument of (a) does not extend. Inverting $G = HKL$ gives only $G = LKH$, which says nothing about a pair.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Products of three or more subgroups behave well when the subgroups permute in pairs: [[grp.cosets.join-of-permuting-family]]. Exercise 19 asks whether $|HKL|$ has a formula.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims that in a finite group the product of two subgroups is always a subgroup. Exactly one step is wrong. Which, and why?

> Let $H$ and $K$ be subgroups of a finite group $G$.
> (1) $HK$ is not empty, since $e = ee \in HK$.
> (2) Let $x = hk$ and $y = h'k'$ be elements of $HK$, with $h, h' \in H$ and $k, k' \in K$.
> (3) By associativity, $xy = h(kh')k'$.
> (4) Since $kh' = h'k$, this equals $h(h'k)k'$.
> (5) By associativity again, this is $(hh')(kk')$, which lies in $HK$ because $hh' \in H$ and $kk' \in K$.
> (6) So $HK$ is a non-empty subset of the finite group $G$ that is closed under products, and such a subset is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

Step (4) assumes that $k$ and $h'$ commute, and nothing in the hypotheses says so. The other steps are sound: (6) is the subgroup test for finite subsets ([[grp.foundations.finite-subgroup-test]]). The claim is false: in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$, take $x = e (1\,3)$ and $y = (1\,2) e$; then $xy = (1\,3)(1\,2) = (1\,2\,3)$, which is not in $HK = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$.

What step (4) needs is weaker than commuting: that $kh'$ can be written as $h''k''$ for some $h'' \in H$ and $k'' \in K$, that is, $KH \subseteq HK$. With that in place of (4), step (5) becomes $xy = h(h''k'')k' = (hh'')(k''k') \in HK$, and the argument proves that $KH \subseteq HK$ makes $HK$ a subgroup when $G$ is finite, which is (b) implies (a) of [[grp.cosets.product-is-subgroup]] for finite groups. Proof B of that theorem proves the same in every group by testing $xy^{-1}$ in place of $xy$, so that it needs no finiteness; Proof A first inverts $KH \subseteq HK$ to get $HK = KH$, then computes $(HK)(HK) = H(KH)K = HK$, which is the repaired steps (3) to (5) done for whole sets.

**Techniques.** None from the registry. Each step is tested against the hypotheses, and the failing step is confirmed by a witness.

**Where else.** The same unjustified swap is the flaw to look for in any claim that a set of products is closed; compare [[grp.cosets.false-permuting-means-commuting]], and the product of cosets in [[grp.cosets.coset-multiplication-well-defined]], where the swap is exactly what normality supplies.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** The lines below, put in the right order, prove that for any subgroups $H$ and $K$ of any group, the left cosets of $H \cap K$ in $H$ are in one-to-one correspondence with the set $X$ of left cosets of $K$ contained in $HK$. Two lines do not belong to the proof. Give the order and name the lines that do not belong.

- **A.** To compare two values of $\varphi$, let $h, h' \in H$. Then $hK = h'K$ if and only if $h^{-1} h' \in K$.
- **B.** Since $h^{-1} h'$ lies in $H$ in any case, the condition of the line before holds if and only if $h^{-1} h' \in H \cap K$, that is, if and only if $h(H \cap K) = h'(H \cap K)$.
- **C.** Read from right to left, the equivalence just obtained says that $\varphi$ is well defined; read from left to right, it says that $\varphi$ is injective.
- **D.** Define $\varphi$ on the left cosets of $H \cap K$ in $H$ by the rule $\varphi(h(H \cap K)) = hK$. For $h \in H$ the coset $hK$ lies in $HK$, because each of its elements $hk$ does; so every value the rule gives lies in $X$.
- **E.** Finally, let $C \in X$. It contains some element $hk$ of $HK$, and the left coset of $K$ containing $hk$ is $hK$, so $C = \varphi(h(H \cap K))$. So $\varphi$, already shown to be injective, is onto $X$.
- **F.** Since $HK$ is a subgroup containing $K$, the left cosets of $K$ in $HK$ partition it.
- **G.** $hK = h'K$ if and only if $h h'^{-1} \in K$.

<details>
<summary>Solution</summary>

**Answer.** D, A, B, C, E. Lines F and G do not belong.

D comes first, because it defines $\varphi$, which the statement does not name and which A, C and E use. A starts the comparison of two values and needs $\varphi$; B starts from the condition A reaches; C reads off the equivalence of B; E says "already shown to be injective", so it follows C. Line F assumes that $HK$ is a subgroup, which is false in general and not needed: the cosets of $K$ partition all of $G$, so those inside $HK$ are disjoint anyway. Line G is wrong: $hh'^{-1} \in K$ is the criterion for the right cosets $Kh$ and $Kh'$ to be equal, not the left cosets ([[grp.cosets.coset-equality]]).

**Techniques.** [[tech.fibres-are-cosets]], [[tech.turn-coset-equality-into-membership]].

**Where else.** The bijection is Proof B of [[grp.cosets.product-formula]]. Read as an injection into all left cosets of $K$, the same map proves [[grp.cosets.index-of-intersection]]. In the language of actions, $H$ acts on the left cosets of $K$, the orbit of $K$ is $X$ and its stabiliser is $H \cap K$ ([[grp.actions.orbit-stabiliser]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Say that the product $HK$ has *unique factorisation* if every element of $HK$ is $hk$ for exactly one pair $(h, k) \in H \times K$.

(a) Prove that $HK$ has unique factorisation if and only if $H \cap K = \lbrace e \rbrace$.
(b) Prove that, when $H$ and $K$ are finite, $HK$ has unique factorisation if and only if $|HK| = |H| \cdot |K|$.

<details>
<summary>Solution</summary>

(a) Suppose $H \cap K = \lbrace e \rbrace$ and $hk = h'k'$ with $h, h' \in H$, $k, k' \in K$. Multiplying on the left by $h'^{-1}$ and on the right by $k^{-1}$ gives $h'^{-1} h = k' k^{-1}$. The left side lies in $H$ and the right side in $K$, so both lie in $H \cap K = \lbrace e \rbrace$. Hence $h = h'$ and $k = k'$.

Conversely, suppose $x \in H \cap K$ with $x \ne e$. Then $e = e \cdot e$ and $e = x \cdot x^{-1}$, with $x \in H$ and $x^{-1} \in K$, are two different factorisations of $e$, since their first factors $e$ and $x$ differ. So the factorisation is not unique.

(b) The map $(h, k) \mapsto hk$ from $H \times K$ to $HK$ is onto. Unique factorisation says it is injective, so it holds exactly when the map is a bijection. For finite sets, an onto map is a bijection exactly when the two sets have the same size, here when $|HK| = |H \times K| = |H| \cdot |K|$. $\blacksquare$

Both parts can also be read off [[grp.cosets.product-fibres]]: each element of $HK$ has exactly $|H \cap K|$ factorisations.

**Techniques.** None from the registry. Part (a) moves the two factorisations to one side, and part (b) compares the sizes of the two ends of an onto map.

**Where else.** Unique factorisation with $G = HK$ is the "exact factorisation" of [[grp.cosets.product-set]]; with both factors normal it is the internal direct product [[grp.products.internal-direct-product]], and with one factor normal the internal semidirect product [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** Let $G$ be a finite group and $S$, $T$ subsets of $G$.

(a) Prove that if $|S| + |T| > |G|$ then $ST = G$.
(b) Show that the inequality cannot be weakened to $|S| + |T| \ge |G|$.

<details>
<summary>Solution</summary>

(a) Let $g \in G$; we find $s \in S$ and $t \in T$ with $g = st$. Consider the set $g T^{-1} = \lbrace g t^{-1} : t \in T \rbrace$. The map $t \mapsto g t^{-1}$ is injective, because $g t^{-1} = g u^{-1}$ gives $t^{-1} = u^{-1}$ and so $t = u$; hence $|g T^{-1}| = |T|$. Now $S$ and $g T^{-1}$ are subsets of $G$ with $|S| + |gT^{-1}| > |G|$. If they were disjoint, their union would have $|S| + |T| > |G|$ elements, which is impossible. So some $s \in S$ equals $g t^{-1}$ for some $t \in T$, and then $g = st$. $\blacksquare$

(b) In $S_3$ take $S = T = A_3$, of order $3$. Then $|S| + |T| = 6 = |S_3|$, but $ST = A_3 A_3 = A_3 \ne S_3$. In general any subgroup $H$ of index $2$ gives $|H| + |H| = |G|$ and $HH = H \ne G$.

**Techniques.** None from the registry. The proof translates $T$ so that two large subsets of $G$ must overlap, a pigeonhole count.

**Where else.** For subgroups the hypothesis is very strong: if $|H| + |K| > |G|$ then one of them has more than $|G|/2$ elements, and a subgroup with more than half the elements is the whole group by [[grp.cosets.lagrange]]. The useful forms for subgroups are [[grp.cosets.intersection-lower-bound]] and [[grp.cosets.factorisation-criterion]], which compare $|H| \cdot |K|$, not $|H| + |K|$, with $|G|$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** (a) A group $G$ of order $36$ has subgroups $H$ of order $12$ and $K$ of order $18$. Find $|H \cap K|$ and $|HK|$.
(b) A group of order $24$ has subgroups $H$ of order $8$ and $K$ of order $12$. Find $|H \cap K|$ and $|HK|$, and identify $H \cap K$ when the group is $S_4$ and $K = A_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $|H \cap K| = 6$ and $HK = G$, of order $36$. (b) $|H \cap K| = 4$ and $HK = G$, of order $24$; in $S_4$, $H \cap A_4 = V_4$.

(a) By [[grp.cosets.intersection-lower-bound]], $|H \cap K| \ge 12 \cdot 18 / 36 = 6$. The intersection is a subgroup of $H$ and of $K$, so by Lagrange's theorem its order divides $12$ and $18$, hence divides $6$. A divisor of $6$ that is at least $6$ is $6$. Then $|HK| = 12 \cdot 18 / 6 = 36$, so $HK = G$.

(b) In the same way $|H \cap K| \ge 8 \cdot 12 / 24 = 4$ and $|H \cap K|$ divides the greatest common divisor of $8$ and $12$, which is $4$. So $|H \cap K| = 4$ and $|HK| = 8 \cdot 12 / 4 = 24$. In $S_4$, $H \cap A_4$ is a subgroup of $A_4$ of order $4$ consisting of even permutations in $H$; the only elements of $A_4$ of order $1$ or $2$ are $e$ and the three products of two disjoint transpositions, and a subgroup of order $4$ of $A_4$ has no element of order $3$, so it consists of these four elements: $V_4$.

Neither part needs to know whether such a group exists; both do, for instance the cyclic group of order $36$ and $S_4$ with a subgroup of order $8$.

**Techniques.** None from the registry. A lower bound from the product formula meets an upper bound from divisibility, and the two force the order.

**Where else.** Bounds of this kind are the first step in counting Sylow subgroups, as in [[grp.sylow.counting]]; and [[grp.cosets.coprime-indices]] is the case where the indices are coprime.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.13 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 13.** Let $p$ be a prime.

(a) Let $G$ have order $pm$ with $m < p$. Prove that $G$ has at most one subgroup of order $p$.
(b) Let $G$ have order $p^2$ and let $P$ and $Q$ be distinct subgroups of order $p$. Prove that $G = PQ$.
(c) Is the hypothesis $m < p$ needed in (a)? Prove your answer.

<details>
<summary>Solution</summary>

First, two distinct subgroups $P$ and $Q$ of order $p$ meet only in $e$. Their intersection is a subgroup of $P$, so its order divides $p$, and so is $1$ or $p$. If it were $p$ then $P \cap Q = P$, so $P \subseteq Q$, and since both have $p$ elements, $P = Q$. So $P \cap Q = \lbrace e \rbrace$, and by [[grp.cosets.product-formula]], $|PQ| = p^2$.

(a) If $G$ had two distinct subgroups of order $p$, their product set would have $p^2$ elements. But $p^2 > pm = |G|$ because $m < p$, and the product set is a subset of $G$. So $G$ has at most one.

(b) Here $|PQ| = p^2 = |G|$, so the subset $PQ$ is all of $G$.

(c) Yes. $S_3$ has order $6 = 2 \cdot 3$, so with $p = 2$ it has the form $pm$ with $m = 3 > p$, and it has three subgroups of order $2$, generated by the three transpositions. So the conclusion of (a) fails once $m < p$ is dropped.

**Techniques.** [[tech.drop-a-hypothesis]], in (c). Parts (a) and (b) use no registered technique: they bound the size of a product set by the size of the group.

**Where else.** The group of order $20$ in [[grp.cosets.eg-order-twenty]] is (a) with $p = 5$. By (a), a subgroup of order $p$ in a group of order $pm$ with $m < p$ is unique if it exists, hence normal ([[grp.cosets.unique-subgroup-of-its-order-normal]]); Cauchy's theorem says that it exists. This is the first step of [[grp.sylow.order-pq]]. Part (b) is a step towards [[grp.pgroups.order-p-squared]]: a group of order $p^2$ that is not cyclic is the product of two of its subgroups of order $p$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $n \ge 2$, let $S$ be the subgroup of $S_n$ of permutations fixing $n$, and let $C$ be the subgroup generated by the $n$-cycle $c = (1\,2\,\cdots\,n)$. Prove that $S_n = SC = CS$, and that every permutation in $S_n$ is $\tau c^k$ for exactly one $\tau \in S$ and one $k$ with $0 \le k \le n - 1$.

<details>
<summary>Solution</summary>

$S$ is a copy of $S_{n-1}$ and has $(n-1)!$ elements. The cycle $c$ sends $i$ to $i + 1$ for $i < n$ and sends $n$ to $1$, so $c^k(n) = k$ for $1 \le k \le n - 1$, and $c^n = e$. Hence $c$ has order $n$, $C = \lbrace e, c, \dots, c^{n-1} \rbrace$ has $n$ elements, and no $c^k$ with $1 \le k \le n - 1$ fixes $n$. So $S \cap C = \lbrace e \rbrace$.

By [[grp.cosets.product-formula]], $|SC| = (n-1)! \cdot n = n!$. The set $SC$ is contained in $S_n$, which has $n!$ elements, so $SC = S_n$. By [[grp.cosets.factorisation-criterion]], also $CS = S_n$. Since $S \cap C = \lbrace e \rbrace$, each element of $SC$ is $\tau c^k$ for exactly one pair ([[grp.cosets.product-fibres]]), and the $n$ elements of $C$ are $c^0, \dots, c^{n-1}$. $\blacksquare$

The factors of a given $\sigma$ can be found directly: $\tau = \sigma c^{-k}$ must fix $n$, that is $c^{-k}(n) = \sigma^{-1}(n)$. The points $c^{-k}(n)$ for $k = 0, \dots, n-1$ are the $n$ points in some order, so exactly one $k$ satisfies this.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same count gives $A_5 = A_4 C_5$ in [[grp.cosets.eg-a5-as-a-product]], and exact factorisations of this kind are the complements of [[grp.products.complement]] when one factor is normal. Here $S$ is not normal when $n \ge 3$, since conjugating it by $(n-1\ n)$ gives the permutations fixing $n - 1$. For $n = 3$ the factor $C$ is $A_3$, which is normal in $S_3$, so $S_3 = SC$ is a semidirect product; for $n \ge 4$ neither factor is normal.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.15 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 15.** (a) Show that every two subgroups of the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ permute.
(b) List all pairs of distinct subgroups of $D_4$ that do not permute.

<details>
<summary>Solution</summary>

**Answer.** (a) In $Q_8$ every pair permutes. (b) Four pairs: $\lbrace e, sr^a \rbrace$ and $\lbrace e, sr^{a+1} \rbrace$ for $a = 0, 1, 2, 3$ (exponents modulo $4$).

(a) The subgroups of $Q_8$ are $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ (each of order $4$) and $Q_8$. A pair with one member $\lbrace 1 \rbrace$ or $Q_8$ permutes, and so does a pair of equal subgroups. The element $-1$ commutes with everything, so $\lbrace \pm 1 \rbrace X = X \lbrace \pm 1 \rbrace$ for every subset $X$. Each subgroup of order $4$ contains $-1$, since $i^2 = j^2 = k^2 = -1$. Two different subgroups of order $4$ meet in a proper subgroup of each that contains $\pm 1$, of order $2$ by Lagrange's theorem, so they meet exactly in $\lbrace \pm 1 \rbrace$; by [[grp.cosets.product-formula]] their product set has $4 \cdot 4 / 2 = 8$ elements, in either order, so both products are $Q_8$.

(b) $D_4$ has ten subgroups: $\lbrace e \rbrace$, $\lbrace e, r^2 \rbrace$, the four $\lbrace e, sr^a \rbrace$, the rotations $\langle r \rangle$, the two four-groups $\lbrace e, r^2, s, sr^2 \rbrace$ and $\lbrace e, r^2, sr, sr^3 \rbrace$, and $D_4$. A pair involving $\lbrace e \rbrace$ or $D_4$ permutes. $r^2$ commutes with every element, so $\lbrace e, r^2 \rbrace$ permutes with everything. If $|H| = 4$ and $K$ is not contained in $H$, then $|H \cap K| < |K|$, so $|HK| = 4|K| / |H \cap K| \ge 8$ and $HK = KH = D_4$; if $K \subseteq H$, then $HK = KH = H$. So a subgroup of order $4$ permutes with everything. That leaves pairs of reflection subgroups $\lbrace e, sr^a \rbrace$ and $\lbrace e, sr^b \rbrace$: their products are $\lbrace e, sr^a, sr^b, r^{b-a} \rbrace$ and $\lbrace e, sr^a, sr^b, r^{a-b} \rbrace$, equal exactly when $r^{2(b-a)} = e$, that is when $b - a$ is even. So the pairs that do not permute are those with $b - a$ odd: the four listed.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** In $Q_8$ every subgroup is in fact normal, which makes it the smallest Hamiltonian group ([[grp.cosets.dedekind-group]]). Groups in which all subgroups permute are studied with [[grp.cosets.permutable-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $H$, $K$ and $L$ be subgroups of $G$ with $HK = KH$ and $HL = LH$. Let $J$ be the join of $K$ and $L$. Prove that $HJ = JH$.

<details>
<summary>Solution</summary>

Every element of $J$ is a finite product $x_1 x_2 \cdots x_r$ with each $x_t$ in $K$ or in $L$ ([[grp.foundations.generated-subgroup]]; $K$ and $L$ contain the inverses of their elements, and $e$ is the empty product, or $e \in K$).

*Claim.* For every $r \ge 0$, every $h \in H$, and all $x_1, \dots, x_r$ in $K \cup L$, the element $h x_1 \cdots x_r$ lies in $JH$.

By induction on $r$. For $r = 0$: $h = e h \in JH$. Let $r \ge 1$. The element $h x_1$ lies in $HK$ or in $HL$, which equal $KH$ and $LH$, so $h x_1 = x_1' h'$ with $x_1' \in K \cup L$ and $h' \in H$. By the induction hypothesis applied to $h'$ and $x_2, \dots, x_r$, the element $h' x_2 \cdots x_r$ is $j h''$ with $j \in J$ and $h'' \in H$. So

$$h x_1 x_2 \cdots x_r = x_1' (h' x_2 \cdots x_r) = (x_1' j) h'' ,$$

and $x_1' j \in J$. This proves the claim, and the claim says $HJ \subseteq JH$.

For the other inclusion, take inverses: by the rules of [[grp.cosets.product-set]], $(HJ)^{-1} = JH$ and $(JH)^{-1} = HJ$, so $HJ \subseteq JH$ gives $JH \subseteq HJ$. Hence $HJ = JH$. $\blacksquare$

So the subgroups that permute with a fixed $H$ are closed under joins of two subgroups. The same induction, with each $x_t$ taken from any member of a family of subgroups that each permute with $H$, shows that they are closed under joins of any family, because every element of a join is a finite word.

**Techniques.** [[tech.induct-on-word-length]].

**Where else.** The same induction is Proof B of [[grp.cosets.join-of-permuting-family]]. A subgroup that permutes with every subgroup is studied in [[grp.cosets.permutable-subgroups]]. To check that $H$ permutes with every subgroup it is enough to check the cyclic subgroups: if it permutes with each, then for any $K$ and $k \in K$, $Hk \subseteq H \langle k \rangle = \langle k \rangle H \subseteq KH$, so $HK \subseteq KH$, and inverting gives equality.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $G$ be a finite group with subgroups $H$ and $K$ whose indices $m = [G:H]$ and $n = [G:K]$ have no common factor greater than $1$. Prove that $[G : H \cap K] = mn$ and $G = HK$.

<details>
<summary>Solution</summary>

By the tower law ([[grp.cosets.index-multiplicative]]) for $H \cap K \le H \le G$,

$$[G : H \cap K] = [G : H] \cdot [H : H \cap K] = m \cdot [H : H \cap K] ,$$

so $m$ divides $[G : H \cap K]$. In the same way, using $H \cap K \le K \le G$, $n$ divides it. Since $m$ and $n$ are coprime, $mn$ divides $[G : H \cap K]$; in particular $[G : H \cap K] \ge mn$.

For the bound the other way, $|HK| \le |G|$, and by [[grp.cosets.product-formula]]

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} = \frac{(|G|/m)(|G|/n)}{|G| / [G : H \cap K]} = |G| \cdot \frac{[G : H \cap K]}{mn} .$$

So $[G : H \cap K] \le mn$. With the first bound, $[G : H \cap K] = mn$, and then $|HK| = |G|$, so $HK = G$. $\blacksquare$

**Techniques.** None from the registry. A divisibility bound from below and a size bound from above force the index.

**Where else.** The statement holds in every group whose indices $m$ and $n$ are finite ([[grp.cosets.coprime-indices]]), with a proof that injects the cosets of $H \cap K$ into pairs of cosets ([[grp.cosets.poincare]]). In $S_4$, a subgroup of order $8$ (index $3$) and $A_4$ (index $2$) are an instance: they meet in $V_4$, of index $6$, as in Exercise 12.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** Let $n \ge 3$. In $D_n$ the elements $s r^a$, for $a = 0, \dots, n-1$, are the $n$ reflections. For $a \ne b$ put $H = \lbrace e, s r^a \rbrace$ and $K = \lbrace e, s r^b \rbrace$.

(a) Compute $HK$ and $KH$.
(b) For which $n$ and which pairs $a \ne b$ is $HK$ a subgroup? Prove your answer.
(c) Describe your answer to (b) geometrically, for $D_n$ as the symmetries of a regular $n$-gon.

<details>
<summary>Solution</summary>

(a) Using $r^a s = s r^{-a}$, the product $s r^a \cdot s r^b = s (r^a s) r^b = s s r^{-a} r^b = r^{b-a}$. So

$$HK = \lbrace e,\ s r^a,\ s r^b,\ r^{b-a} \rbrace, \qquad KH = \lbrace e,\ s r^a,\ s r^b,\ r^{a-b} \rbrace .$$

(b) *Answer.* $HK$ is a subgroup if and only if $n$ is even and $b - a \equiv n/2 \pmod n$.

*Finding it.* By [[grp.cosets.product-is-subgroup]], $HK$ is a subgroup exactly when $HK = KH$, that is, when $r^{b-a} = r^{a-b}$. A table of small cases suggests the rule. For $n = 3$ and $n = 5$ no pair works. For $n = 4$ the pairs with $b - a \equiv 2$ work (two pairs: $\lbrace 0, 2 \rbrace$ and $\lbrace 1, 3 \rbrace$). For $n = 6$ the pairs with $b - a \equiv 3$ work (three pairs). So the guess is the rule stated in the answer.

*Proof.* $r^{b-a} = r^{a-b}$ holds if and only if $r^{2(b-a)} = e$, that is, since $r$ has order $n$, if and only if $n$ divides $2(b - a)$. Since $a \ne b$ we may take $0 < b - a < n$ after reducing modulo $n$, so $0 < 2(b - a) < 2n$, and $n$ divides $2(b-a)$ exactly when $2(b - a) = n$. That needs $n$ even and $b - a = n/2$. When it holds, $HK = \lbrace e, r^{n/2}, s r^a, s r^{a + n/2} \rbrace$, a four-group. $\blacksquare$

(c) Take $r$ to be the rotation by $2\pi/n$. The reflection $s r^a$ is the reflection in a line through the centre, and the directed angle from the mirror of $s r^b$ to that of $s r^a$ is $(b - a)\pi / n$ modulo $\pi$. (If $r$ is instead the rotation by $2\pi k/n$ with $k$ prime to $n$, the angle is $k(b - a)\pi/n$; when $n$ is even, $k$ is odd, so the angle for $b - a = n/2$ is still a right angle modulo $\pi$, and the description below does not depend on the choice.) The rule says: two reflection subgroups permute exactly when their mirror lines are perpendicular. Then the product of the two reflections is the half turn, which commutes with both.

*What else a reader might find.* The join of $H$ and $K$ is generated by $s r^a$ and $r^{b-a}$, so it is a dihedral group of order $2n / d$, where $d$ is the greatest common divisor of $n$ and $b - a$. The product set $HK$ has $4$ elements, so it equals the join only when $2n/d = 4$, which is the rule again.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Exercise 15 is the case $n = 4$. The subgroup generated by two reflections is described in [[grp.zoo.dn]], and for reflections of the line generating an infinite group in [[grp.zoo.infinite-dihedral]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.product-of-subgroups.19 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 19.** Is there a formula for $|HKL|$, for finite subgroups $H$, $K$, $L$, like the formula for $|HK|$?

(a) Compute $|HKL|$ for three distinct subgroups of order $2$ in each of $V_4$, $S_3$, and $C_2 \times C_2 \times C_2$ (in the last, take the subgroups generated by three elements no one of which is the product of the other two).
(b) Decide whether $|HKL|$ can be expressed in terms of $|H|$, $|K|$, $|L|$ and the orders of $H \cap K$, $H \cap L$, $K \cap L$ and $H \cap K \cap L$.
(c) Find a formula when $H$, $K$ and $L$ permute in pairs.

<details>
<summary>Solution</summary>

(a) In each case all three subgroups have order $2$ and every intersection of two or three of them is $\lbrace e \rbrace$.

- $V_4 = \lbrace e, a, b, ab \rbrace$ with $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle ab \rangle$: $HK = V_4$ already, and $HKL = V_4$, so $|HKL| = 4$.
- $S_3$ with the three subgroups generated by transpositions: $HKL = S_3$ by Exercise 7, so $|HKL| = 6$.
- $C_2 \times C_2 \times C_2$ with $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle c \rangle$, where $a$, $b$, $c$ are the three standard generators: the eight products $a^x b^y c^z$ with $x, y, z \in \lbrace 0, 1 \rbrace$ are distinct, so $|HKL| = 8$.

(b) No such expression exists. The three examples have the same data (all orders $2$, all intersections trivial) and three different values of $|HKL|$. The candidate that copies inclusion and exclusion, $|H||K||L| \cdot |H \cap K \cap L| / (|H \cap K||H \cap L||K \cap L|)$, gives $8$ in all three and is right only in the last.

(c) If the three permute in pairs, then $HK$ is a subgroup and it permutes with $L$, because $HKL = HLK = LHK$ by swapping adjacent factors ([[grp.cosets.join-of-permuting-family]]). So the product formula applies twice:

$$|HKL| = \frac{|HK| \cdot |L|}{|HK \cap L|} = \frac{|H| \cdot |K| \cdot |L|}{|H \cap K| \cdot |HK \cap L|} .$$

The term $HK \cap L$ cannot be replaced by data about pairwise intersections: in $V_4$, $HK \cap L = L$ although $H \cap L = K \cap L = \lbrace e \rbrace$. So even for permuting subgroups the formula needs the intersection of $L$ with the join of the other two.

*What else a reader might find.* For two subgroups the formula holds because each element of $HK$ has the same number of factorisations. For three it fails because the number of ways to write an element as $hkl$ varies: in $S_3$ above, $(1\,3\,2)$ arises twice and $(1\,2)$ once.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The intersection $HK \cap L$ is computed by Dedekind's law [[grp.cosets.dedekind-law]] when $H \le L$. Products of several subgroups with unique factorisation are the subject of [[grp.products.internal-product-of-many]].

</details>

## Techniques in this lesson

**[[tech.count-two-ways]]: count one finite set in two ways.** Used in Proof A of the product formula, where the set $H \times K$ is counted at once and again sorted by the product $hk$. Where else: [[grp.actions.orbit-stabiliser]] (Proof B there), [[grp.actions.orbit-counting]], [[grp.sylow.existence]].

**[[tech.partition-and-compare-sizes]]: split a set into pieces of equal size.** Used in both proofs of the product formula: the fibres of multiplication in Proof A, and the cosets $hK$ inside $HK$ in Proof B. Where else: [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]].

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** Used in Proof B of the product formula and in Exercise 9: the elements of $H$ that send the coset $K$ to the coset $hK$ form the coset $h(H \cap K)$. Where else: [[grp.actions.orbit-stabiliser]], [[grp.homs.first-isomorphism]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $aH = bH$ as $a^{-1} b \in H$.** Used in Proof B of the product formula and in Exercise 9. Where else: [[grp.cosets.coset]], [[grp.cosets.quotient-group]], [[grp.actions.coset-action]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let the count give equality.** Used in Exercises 5 (the description of $HK$ in $S_4$), 14 ($S_n = SC$) and 15 ($Q_8$ and the subgroups of order $4$ of $D_4$), and in the criterion for a factorisation. Where else: [[grp.products.internal-direct-product]], [[grp.sylow.order-pq]].

**[[tech.induct-on-word-length]]: write an element as a word and induct on its length.** Used in Proof B of the theorem on permuting families and in Exercise 16. Where else: [[grp.free.presentation]], [[grp.foundations.generated-subgroup]].

**[[tech.define-the-smallest-such-object]]: define by "smallest containing", then describe from inside.** The theorem on permuting families takes the join, defined as the smallest subgroup containing the family, and describes it from inside as a set of products; the theorem on two subgroups does the same for $\langle H, K \rangle = HK$. Where else: [[grp.foundations.generated-subgroup]], [[grp.cosets.normal-closure]], [[grp.cosets.core]].

**[[tech.search-the-small-groups-first]]: test on the standard small groups.** Used in Exercises 2, 7 and 19. Where else: [[grp.zoo.counterexamples]], [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Used in Exercise 18. Where else: [[grp.foundations.totient-sum]], [[grp.pgroups.counting-subgroups]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in [[grp.cosets.false-product-formula-for-subsets]] (the hypothesis that the factors are subgroups) and in Exercise 13(c) (the hypothesis $m < p$). Where else: [[grp.cosets.lagrange]], [[grp.zoo.counterexamples]].

**A move that is not yet in the registry.** Several arguments here bound the size of a product set by the size of the group: two subgroups whose orders multiply to more than $|G|$ must meet ([[grp.cosets.intersection-lower-bound]], Exercise 12), and two distinct subgroups of prime order $p$ cannot both lie in a group of order less than $p^2$ ([[grp.cosets.eg-order-twenty]], Exercise 13). The orchestrating session is asked to record it; until then these solutions say that they use no registered technique.

Exercises 1, 3, 4, 6, 8, 10, 11, 12 and 17 use none of the registered techniques, and Exercise 13 uses one only in part (c); each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** Only cosets and Lagrange's theorem: the criterion for two left cosets to be equal, the fact that cosets have equal size, and the index ([[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.cosets.index]], [[grp.cosets.lagrange]]), with the subgroup tests and the description of a generated subgroup from [[grp.foundations.generated-subgroup]].
- **What it specialises.** The product formula is the orbit–stabiliser count for one action ([[grp.actions.orbit-stabiliser]]): let $H \times K$ act on $G$ by $(h, k) \cdot g = h g k^{-1}$. The orbit of $e$ is $HK$, and $(h, k)$ fixes $e$ exactly when $h = k$, an element of $H \cap K$; so $|H| \cdot |K| = |HK| \cdot |H \cap K|$. Proof A is this count without the word "action". The other orbits of the same action are the double cosets $HgK$.
- **What it generalises.** The theorem on permuting families extends the description of the subgroup generated by commuting elements ([[grp.foundations.generated-by-commuting]]): elements that commute in pairs generate cyclic subgroups that permute in pairs, and every element of the join is a product of powers of distinct generators.
- **What uses it.** A subgroup times a normal subgroup is a subgroup because the two permute ([[grp.cosets.subgroup-times-normal]]), and the second isomorphism theorem counts that product ([[grp.homs.second-isomorphism]]). Dedekind's law in its subgroup form needs $HK$ to be the join ([[grp.cosets.modular-identity-for-permuting-subgroups]]). Internal direct and semidirect products are exact factorisations with normal factors ([[grp.products.internal-direct-product]], [[grp.products.internal-semidirect-product]]). The bound on intersections is used to count Sylow subgroups ([[grp.sylow.counting]], [[grp.sylow.order-pqr]]).
- **What it is the same idea as.** The map $h(H \cap K) \mapsto hK$ of Proof B is the injection that proves [[grp.cosets.index-of-intersection]] and, through it, the bound of [[grp.cosets.poincare]].
- **What it is easily confused with.** The product set is not the join unless the factors permute ([[grp.foundations.false-join-is-product-set]]); permuting is not commuting; and divisibility of $|HK|$ is not a test for being a subgroup. Each is a false statement above with a witness.

## Check record

**Attack, round 1 (4 December 2026).** A second agent, given only the lesson text, re-derived every unit, recomputed the permutation products, both examples in $S_3$ and $S_4$, $A_5 = AC = CA$, and the answers to Exercises 5, 7, 15(b) and 18 (for $n = 3, \dots, 8$) with its own scripts, and found the other units sound. Every unit is now marked `attacked`. It raised eleven objections: 2 errors, 1 gap, 1 unclear point and 7 nits. All are fixed; none is open.

1. *Error*, x.grp.cosets.product-of-subgroups.14. The solution said that neither factor of $S_n = SC$ is normal when $n \ge 3$; for $n = 3$, $C = A_3$ is normal in $S_3$. Fixed: the solution now says that $S$ is never normal for $n \ge 3$ (conjugating by $(n-1\ n)$ moves it), that for $n = 3$ the factor $C = A_3$ is normal and $S_3 = SC$ is a semidirect product, and that for $n \ge 4$ neither factor is normal. The script asserts these for $n = 3, 4, 5$.
2. *Error*, x.grp.cosets.product-of-subgroups.09. The statement defined $\varphi$ itself, so line D was not needed first and the order A, B, C, D, E was also a valid proof, while the answer key accepted only D, A, B, C, E. Fixed: the statement no longer names $\varphi$ (it asks for a one-to-one correspondence), and line D now defines $\varphi$; since A, C and E use $\varphi$, and A, B, C, E are chained by "the line before", "the equivalence just obtained" and "already shown to be injective", the order D, A, B, C, E is the only one.
3. *Gap*, x.grp.cosets.product-of-subgroups.07. "$S_3$ is the smallest group with a witness" needed that every group of order at most $5$ is abelian. Fixed: the solution now says so, citing [[grp.classification.order-up-to-7]], as Exercise 2 does.
4. *Unclear*, x.grp.cosets.product-of-subgroups.08. The repaired argument was said to "become Proof B" of the theorem on when $HK$ is a subgroup, but it tests $xy$ and uses the finite-subset test, so it proves (b) implies (a) only for finite $G$. Fixed: the solution now says exactly that, and how Proof B (testing $xy^{-1}$) and Proof A (the computation $(HK)(HK) = H(KH)K$) relate to it.
5. *Nit*, x.grp.cosets.product-of-subgroups.13 and x.grp.cosets.product-of-subgroups.18. The statements described the move of the technique the solution tags: 13(c) asked for an example showing that (a) fails without $m < p$, and 18 asked to tabulate cases and conjecture a rule. Fixed: 13(c) now asks "Is the hypothesis $m < p$ needed in (a)? Prove your answer", and Exercise 18 now asks for which $n$ and which pairs $HK$ is a subgroup, with a proof, and for a geometric description; parts (b)-(d) became (b)-(c), and the solution still finds the rule from a table of small cases.
6. *Nit*, front matter `assumes` (affecting x.grp.cosets.product-of-subgroups.02, x.grp.cosets.product-of-subgroups.07, x.grp.cosets.product-of-subgroups.08, grp.cosets.false-product-size-divides-means-subgroup and grp.cosets.product-set.proof-unwind-the-definitions). The ids [[grp.foundations.finite-subgroup-test]], [[grp.classification.order-up-to-7]] and [[grp.foundations.group]] were cited but not assumed. Fixed: all three are added to `assumes`, each with the place it is used.
7. *Nit*, x.grp.cosets.product-of-subgroups.04. "The groups are infinite, so part 2 does not apply": part 2 asks that $H$ and $K$ be finite. Fixed: "The subgroups $H$ and $K$ are infinite".
8. *Nit*, grp.cosets.false-product-formula-for-subsets. The false formula divided by $|S \cap T|$, which is $0$ for disjoint subsets. Fixed: the statement is now $|ST| \cdot |S \cap T| = |S| \cdot |T|$, with a sentence on the disjoint case and on why the witness ($S \cap T$ non-empty) refutes the form with division too. The script asserts the new numbers.
9. *Nit*, grp.cosets.false-product-size-divides-means-subgroup. "The only small group" was vague. Fixed: "the only group of order less than $8$ in which products of two subgroups fail to be subgroups", matching the witness paragraph.
10. *Nit*, x.grp.cosets.product-of-subgroups.16. The closing line claimed closure under joins, while only joins of two subgroups were proved. Fixed: the line now says joins of two subgroups, and explains why the same induction gives joins of any family (every element of a join is a finite word).
11. *Nit*, grp.cosets.eg-products-in-s3. The case analysis omitted $A_3 A_3$. Fixed: it now says $XX = X$ for every subgroup $X$, by rule 3 of [[grp.cosets.product-set]]; the script asserts this for all six subgroups.

**Attack, round 2 (4 December 2026).** A second attack, given only the lesson text, examined the units with error or gap objections in round 1 (x.grp.cosets.product-of-subgroups.14, x.grp.cosets.product-of-subgroups.09, x.grp.cosets.product-of-subgroups.07) and the units changed in substance (also x.grp.cosets.product-of-subgroups.08, .13, .18, .04, .16, grp.cosets.false-product-formula-for-subsets, grp.cosets.false-product-size-divides-means-subgroup and grp.cosets.eg-products-in-s3). It recomputed the products of Exercise 7(b), the product in Exercise 8, the non-permuting pairs of $S_3$, Exercise 14 for $n = 2, \dots, 6$, the rule of Exercise 18 for $n = 3, \dots, 8$, and the data of Exercises 1 and 4, and found the fixes of round 1 correct. It found .14, .09, .07, .04, .16 and the two false statements sound, and raised four nits on the others. All are fixed; none is open.

12. *Nit*, x.grp.cosets.product-of-subgroups.18. Part (c) gave the angle between the mirror lines of $s r^a$ and $s r^b$ as $(b - a)\pi/n$, which holds only when $r$ is the rotation by $2\pi/n$; the opening paragraph says only that $r$ has order $n$. Fixed: (c) now takes $r$ to be the rotation by $2\pi/n$, and adds that for the rotation by $2\pi k/n$ with $k$ prime to $n$ the angle is $k(b - a)\pi/n$, and that the perpendicularity description does not change, since $k$ is odd when $n$ is even.
13. *Nit*, grp.cosets.eg-products-in-s3. "$T_i T_j$ is not a subgroup" had no reason, and the closing sentence used [[grp.cosets.product-is-subgroup]] without saying so. Fixed: it now says $T_i T_j$ is not a subgroup since $4$ does not divide $6$ ([[grp.cosets.lagrange]]), so $T_i T_j \ne T_j T_i$ by [[grp.cosets.product-is-subgroup]]. The script now also asserts that these products are not subgroups and that $4$ does not divide $6$.
14. *Nit*, x.grp.cosets.product-of-subgroups.13. The "Where else" note credited the uniqueness of a subgroup of order $p$ to Cauchy's theorem together with (a); uniqueness comes from (a) alone, and Cauchy's theorem gives existence. Fixed: the note now says so.
15. *Nit*, x.grp.cosets.product-of-subgroups.08. The solution said Proof A reaches (b) implies (a) through $(HK)(HK) = H(KH)K \subseteq HK$; Proof A as written first inverts $KH \subseteq HK$ to get $HK = KH$ and then computes with equalities. Fixed: the sentence now describes Proof A that way.

**Script.** `checks/product_of_subgroups.py` is plain Python with its own right-to-left composition of permutations, and recomputes every permutation product in the lesson. It asserts the concrete claims of the pair (both product sets, their inverses, the four products computed by hand, and the square of $(1\,3\,2)$); of the examples (the six subgroups of $S_3$ and which pairs permute; the three factorisations of $S_4$ with the elements of $D$; $A_5 = A_4 C$); of the witnesses to all six false statements; and the answers to Exercises 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 15 and 19. After the attack it also asserts that $S$ is not normal in $S_n$ and that $C$ is normal only for $n = 3$, for $n = 3, 4, 5$ (Exercise 14). It also asserts instances only, which do not earn the mark `script`: the lemma on products, both parts of the product formula, the five equivalent conditions and the join, the bound on intersections and the factorisation criterion, for all $900$ ordered pairs of subgroups of $S_4$; statement 1 of the theorem on permuting families for every pairwise permuting triple of subgroups of $S_4$; part (a) of Exercise 6 for all pairs in $S_4$ whose product is a subgroup; Exercise 11 for all pairs of subsets of $S_3$; Exercise 14 for $n = 3, 4, 5$; Exercises 16 and 17 for all relevant subgroups of $S_4$; and the rule of Exercise 18, with the order of the join, for $n = 3, \dots, 12$.

**Settled by script.** The question whether $G = HKL$ forces $H$, $K$, $L$ to permute in pairs was settled by searching all triples of subgroups of $S_3$ and $S_4$; the three subgroups of order $2$ of $S_3$ are the witness given in Exercise 7.


**Independent mathematics review, 10 December 2026.** Re-derived the product and factorisation arguments. SageMath independently checked the multiplication fibres and permutability through $S_4$, the two products in $S_4$, the exact factorisation of $A_5$, the cycle–stabiliser factorisation through $S_7$, and the reflection pairs through $D_{20}$. The lesson's computation script passed.
