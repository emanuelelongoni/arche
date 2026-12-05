---
id: lesson.grp.order.sets-families-multisets
title: Sets, maps, families, multisets and relations
cluster: grp.order
state: draft
assumes:
  - id: grp.foundations.group
    reason: One statement uses a group, the theorem on multisets as tuples up to reordering, which is stated as an action of S_n on X^n and whose proofs use inverses in S_n. The examples of left translation and of element orders, and the solutions of Exercises 11 and 21, use the group axioms.
  - id: grp.actions.action
    reason: The theorem on multisets as tuples up to reordering is stated for the action of S_n on X^n by moving entries between positions, and checks that this rule is a left action. Exercise 18(d) uses the natural action of S_4 on {1, 2, 3, 4}.
  - id: grp.actions.stabiliser
    reason: Exercise 18(d) takes for H the stabiliser of the point 4 in S_4, which is a subgroup, so that the product formula for |HK| applies.
  - id: grp.actions.orbit
    reason: Statements 1 and 2 of the theorem on multisets as tuples up to reordering are about the orbits of S_n on X^n, and Proof B picks one tuple in each orbit.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Case 2 of the pair uses that C_12 has exactly one subgroup of each order dividing 12, to list the chains of subgroups of prime index.
  - id: grp.zoo.q-and-q-mod-z
    reason: The witness of the false statement about injective self-maps uses the Prüfer p-group and its description by fractions a / p^k modulo 1.
  - id: grp.cosets.coset
    reason: The solution of Exercise 5 writes f^{-1}(f(H)) as the union of the cosets h ker f over h in H.
  - id: grp.cosets.quotient-group
    reason: The remark after the solution of Exercise 21 uses the quotient groups G/M, G/N and G/(M ∩ N) by normal subgroups M and N.
  - id: grp.homs.first-isomorphism
    reason: The remark after the solution of Exercise 21 deduces that G/(M ∩ N) is isomorphic to a subgroup of G/M x G/N from the kernel of the map by components.
  - id: grp.foundations.order-of-element
    reason: The example of element orders in C_4 and V_4, and Exercise 20, record the order of each element of a group.
  - id: grp.permutations.cycle-decomposition
    reason: The pair, the example of cycle types in S_4, the false statement about sets of cycle lengths and Exercises 7, 12 and 13 write a permutation as a product of disjoint cycles, fixed points included as cycles of length 1.
  - id: grp.permutations.sign
    reason: The example of images and preimages under the sign map S_3 -> {1, -1}, the example of a preimage of an image, and Exercise 1 use the sign homomorphism. The false statement about sets of cycle lengths uses that conjugate permutations have the same sign, since the sign is a homomorphism to an abelian group.
  - id: grp.homs.homomorphism
    reason: The example of a preimage of an image, and the solutions of Exercises 5, 11(b) and 21(b), use homomorphisms and their kernels.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The false statement about sets of cycle lengths and the solutions of Exercises 12 and 13 use that two permutations are conjugate in S_n exactly when they have the same cycle type.
  - id: grp.permutations.count-by-cycle-type
    reason: The example of cycle types in S_4 and the solution of Exercise 7 give the number of permutations of each cycle type.
  - id: grp.cosets.product-formula
    reason: The solution of Exercise 18(d) uses |HK| = |H||K| / |H ∩ K| for finite subgroups H and K.
  - id: grp.classification.order-8
    reason: The solution of Exercise 20(b) uses that every group of order 8 is isomorphic to one of C_8, C_4 x C_2, C_2 x C_2 x C_2, D_4 and Q_8.
  - id: grp.products.direct-product
    reason: The false statement about unions of products, Exercise 20 (the groups C_4 x C_2, C_2 x C_2 x C_2, C_4 x C_4, C_2 x Q_8 and C_8 x C_2, and the order of an element of a direct product), and Exercise 21(b) use the direct product of groups with componentwise multiplication.
techniques: [tech.fibres-are-cosets, tech.count-by-successive-choices, tech.compare-sizes-to-force-equality, tech.test-against-infinite-groups, tech.evaluate-a-product-two-ways, tech.count-two-ways, tech.distinguish-by-an-invariant, tech.map-into-a-product-by-components]
connections:
  - from: grp.order.multiset-as-orbit
    rel: same-idea-as
    to: grp.permutations.conjugacy-is-cycle-type
    reason: Both decide whether two objects lie in one orbit of a symmetric group by comparing a multiset (the multiplicities of the values of a tuple; the lengths of the cycles of a permutation), and both build the permutation that carries one to the other piece by piece (fibre by fibre; cycle by cycle).
  - from: grp.order.equivalence-relation
    rel: specialises
    to: grp.order.binary-relation
    reason: An equivalence relation on X is a relation on X that is reflexive, symmetric and transitive, three of the properties defined in grp.order.binary-relation.
  - from: grp.order.one-sided-inverses
    rel: uses
    to: grp.order.axiom-of-choice
    reason: The right-inverse half of the proof chooses one point in each fibre of a surjection; when there are infinitely many fibres that choice is an instance of the axiom of choice.
  - from: grp.foundations.finite-cancellative-semigroup
    rel: uses
    to: grp.order.finite-injective-iff-surjective
    reason: In a finite cancellative semigroup left and right multiplication by a fixed element are injective maps of a finite set to itself, hence surjective, which supplies an identity and inverses (Exercise 11).
  - from: grp.order.maps-induced-on-subgroups
    rel: uses
    to: grp.order.image-and-preimage
    reason: That a homomorphism induces order-preserving maps between subgroup lattices rests on f(A) ⊆ B exactly when A ⊆ f^{-1}(B), the equivalence used in Proof B of grp.order.image-and-preimage.
  - from: grp.order.multiset
    rel: illuminates
    to: grp.series.jordan-holder
    reason: The Jordan–Hölder theorem says that the composition factors of a finite group form a well-defined multiset of isomorphism types; the pair of this lesson shows the multiset of their orders for C_12.
checks:
  scripts: [checks/sets_families_multisets.py]
  attack: {date: 2026-12-05, objections: 41, open: 0, note: "three rounds: round 1 (2026-12-04) read the whole lesson and raised 24 (3 errors, 4 gaps, 6 unclear, 11 nits), all resolved; round 2 (2026-12-05) examined 28 units, the 21 changed or re-marked after round 1 and 7 they rest on, and raised 8 (1 error, 1 unclear, 6 nits), 7 accepted and 1 answered without change; round 3 (2026-12-05) examined the 10 units changed in round 2 and the units using the new definition of a family, and raised 9 (1 unclear, 8 nits), all accepted; the round-3 changes, in 9 units and the Techniques section, are wording apart from a check of the empty index set in Exercise 21(b), and have not been attacked again"}
---

# Sets, maps, families, multisets and relations

This lesson fixes the language of sets that the rest of group theory speaks: maps and their inverses on one side, images and preimages of subsets, indexed families and products, multisets, and relations. A map $f$ from a set $X$ to a set $Y$ is written $f \colon X \to Y$; $X$ is its domain and $Y$ its codomain. Composition is written $g \circ f$ and means "first $f$, then $g$". The identity map of $X$ is $\mathrm{id}_X$. For a whole number $n \ge 0$ write $[n]$ for the set with elements $1, \dots, n$, so that $[0]$ is empty.

## Two cases first

<!-- unit: kind=pair id=grp.order.pair-cycle-type-and-composition-factors check=attacked,script -->
**Two lists in which order does not matter and repetition does.**

*Case 1: the cycle lengths of a permutation.* In $S_5$ let $\tau = (1\,2)(3\,4)$. Written as a product of disjoint cycles with its fixed point shown, it is $(1\,2)(3\,4)(5)$, and its cycle lengths are $2, 2, 1$. The same permutation can be written $(3\,4)(5)(1\,2)$, with lengths listed as $2, 1, 2$: disjoint cycles commute, so the order of listing carries no information. Now compare $\tau$ with $\sigma = (1\,2)$, written $(1\,2)(3)(4)(5)$, with lengths $2, 1, 1, 1$. Both have the lengths $1$ and $2$ and no others, and both have order $2$. But $\tau$ has two cycles of length $2$ and $\sigma$ has one.

*Case 2: the factors along a chain of subgroups of $C_{12}$.* In the cyclic group $C_{12}$ there is exactly one subgroup of each order dividing $12$ ([[grp.foundations.subgroups-of-cyclic]]). Go down from $C_{12}$ to the trivial subgroup through subgroups, each of prime index in the one before. There are three ways, recorded here by the orders of the subgroups:

$$12 \to 6 \to 3 \to 1, \qquad 12 \to 6 \to 2 \to 1, \qquad 12 \to 4 \to 2 \to 1 .$$

The indices at the steps are $2, 2, 3$, then $2, 3, 2$, then $3, 2, 2$. The order in which the primes appear depends on the chain. What does not depend on it: the prime $2$ appears twice and the prime $3$ once. Recording only the set of primes, $2$ and $3$, would not tell $C_{12}$ from $C_6$, whose two chains have indices $2, 3$ and $3, 2$.

**Prompt.** In each case a finite list of numbers is attached to an object, and the list can be written in several orders. Which information about the list belongs to the object, and which belongs only to the way it was written down? What is lost if the list is replaced by the set of its entries?

<details>
<summary>What the two cases share</summary>

In both cases what belongs to the object is how many times each number occurs: for $\tau$, the length $2$ twice and the length $1$ once; for $C_{12}$, the index $2$ twice and the index $3$ once. The order of listing belongs to the description (the order in which the cycles were written, the chain chosen). Such a record, "each value with the number of times it occurs", is a *multiset*. Here they are $\lbrace\!\lbrace 2, 2, 1 \rbrace\!\rbrace$ and $\lbrace\!\lbrace 2, 2, 3 \rbrace\!\rbrace$.

Replacing the list by its set of entries loses the repetitions, and with them real information: $\sigma$ and $\tau$ have the same set of cycle lengths and are not conjugate in $S_5$ ([[grp.order.false-set-of-cycle-lengths]]), and $C_{12}$ and $C_6$ have the same set of prime indices and different orders. The precise statement that "a list up to reordering" and "a multiset" are the same thing is [[grp.order.multiset-as-orbit]]. That the multiset of factors along a chain like those of Case 2 does not depend on the chain is a case of the Jordan–Hölder theorem ([[grp.series.jordan-holder]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.order.family check=attacked -->
**Definition (indexed family).** Let $I$ be a set. A *family indexed by $I$* is a set $x$ of ordered pairs ([[grp.order.cartesian-product]]) such that every pair in $x$ has its first entry in $I$ and every $i \in I$ is the first entry of exactly one pair in $x$. That pair is $(i, x_i)$: $x_i$ is the *value* of the family at $i$, and the family is written $(x_i)_{i \in I}$. For a set $X$, it is a *family of elements of $X$* if every value lies in $X$, that is, if $x \subseteq I \times X$; then $x$ is a total, single-valued relation from $I$ to $X$, the graph of exactly one map $I \to X$ ([[grp.order.binary-relation]]), and the family is often spoken of as that map. A family carries no codomain: a family of elements of $X$ is also a family of elements of every set that contains $X$. The set $I$ is the *index set*, and the *members* of the family are its values, the elements of the set $\lbrace x_i : i \in I \rbrace$. When $I = [n]$ a family is a *finite sequence* or *$n$-tuple* $(x_1, \dots, x_n)$; when $I$ is the set of positive whole numbers it is a *sequence*.

A *family of sets* $(X_i)_{i \in I}$ is a family whose members are sets; a *family of subsets* of $X$ is a family $(A_i)_{i \in I}$ with every $A_i \subseteq X$, that is, a family of elements of the power set of $X$.

A family is not the set of its members. Two families are equal when they are equal as sets of pairs, that is, exactly when they have the same index set and the same value at every index. So the order of the indices matters and repetitions are allowed: $A_i = A_j$ with $i \ne j$ is possible. Forgetting the indices but keeping the repetitions turns a family with finitely many indices into the multiset of its members, on any set that contains its members ([[grp.order.multiset]]): the multiplicity of $A$ is the number of indices $i$ with $A_i = A$, and is $0$ off the members. In the formulation of a multiset as pairs over its support it is the same whatever that set is. Forgetting the repetitions as well leaves the set of members.

<!-- unit: kind=definition id=grp.order.cartesian-product check=attacked -->
**Definition (Cartesian product).** Let $(X_i)_{i \in I}$ be a family of sets. Its *Cartesian product* is the set of families $(x_i)_{i \in I}$ with $x_i \in X_i$ for every $i$:

$$\prod_{i \in I} X_i = \Bigl\lbrace\, x \subseteq I \times \bigcup_{i \in I} X_i \ :\ x \text{ is a family indexed by } I \text{ and } x_i \in X_i \text{ for every } i \in I \,\Bigr\rbrace .$$

The condition $x \subseteq I \times \bigcup_i X_i$ only makes the product a subset of a set already known; every family indexed by $I$ with $x_i \in X_i$ for every $i$ satisfies it.

An element of the product picks one element from each $X_i$, and is also called a *choice function* for the family. For each $j \in I$ the *projection* $\pi_j \colon \prod_{i} X_i \to X_j$ sends $x$ to $x_j$.

Ordered pairs are taken as known, with $(s_1, s_2) = (t_1, t_2)$ exactly when $s_1 = t_1$ and $s_2 = t_2$, and $X_1 \times X_2$ is the set of pairs $(s_1, s_2)$ with $s_1 \in X_1$ and $s_2 \in X_2$. Families, relations and maps are built from pairs, so pairs cannot be defined as families without going in a circle. Sending $(s_1, s_2)$ to the family $\lbrace (1, s_1), (2, s_2) \rbrace$ is a bijection from $X_1 \times X_2$ to $\prod_{i \in [2]} X_i$, and the two are identified through it. That identification is only a bijection used for notation: wherever an object is built from pairs (a family $x \subseteq I \times X$, a relation $R \subseteq X \times Y$, the graph of a map), $\times$ means the set of ordered pairs, never the set of families indexed by $[2]$.

Special cases. For $I = [n]$ the product is written $X_1 \times \dots \times X_n$ and its elements are the $n$-tuples $(x_1, \dots, x_n)$ with $x_i \in X_i$. When every $X_i$ is the same set $X$, the condition "$x_i \in X$ for every $i$" says exactly that $x$ is a family of elements of $X$, so the product is the set $X^I$ of all families of elements of $X$ indexed by $I$; for $I$ empty it is $\lbrace \varnothing \rbrace$. Each such family is the graph of exactly one map $I \to X$, and each map $I \to X$ has one graph, so $X^I$ is also called the set of maps $I \to X$. And $X^n$ means $X^{[n]}$. For $I$ the set of positive whole numbers the product is the set of sequences whose $i$-th term lies in $X_i$.

<!-- unit: kind=theorem id=grp.order.product-empty-cases check=attacked -->
**Proposition (empty and finite products).** Let $(X_i)_{i \in I}$ be a family of sets.

1. If $I$ is empty, the product has exactly one element, the empty family.
2. If some $X_j$ is empty, the product is empty.
3. If $I$ is finite and every $X_i$ is finite, the product has $\prod_{i \in I} |X_i|$ elements. In particular $|Y^X| = |Y|^{|X|}$ for finite sets $X$ and $Y$.

The general statement that every product of non-empty sets is non-empty is not provable in Zermelo–Fraenkel set theory without the axiom of choice (ZF), if ZF is consistent; it is one form of the axiom of choice ([[grp.order.axiom-of-choice]], [[grp.order.choice-formulations]]).

<!-- unit: kind=definition id=grp.order.multiset check=attacked -->
**Definition (multiset).** A *multiset* on a set $X$ is a map $m \colon X \to \mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$, its *multiplicity function*; $m(x)$ is the number of times $x$ occurs. Its *support* is the set of $x$ with $m(x) > 0$. If the support is finite, the multiset is *finite* and its *size* is $\sum_{x \in X} m(x)$.

Equivalent formulation: a multiset on $X$ is a set of pairs $(s, m_s)$ with $s \in X$, in which the first entries are distinct and each $m_s$ is a positive whole number, the multiplicity of $s$. The pairs are the points of the graph of $m$ over its support. Either way, two multisets are equal exactly when they have the same support and the same multiplicity at each point of it: $\lbrace\!\lbrace 2, 2, 3 \rbrace\!\rbrace$ and $\lbrace\!\lbrace 2, 3 \rbrace\!\rbrace$ are different multisets with the same support.

Notation. $\lbrace\!\lbrace a_1, \dots, a_n \rbrace\!\rbrace$ is the multiset of an $n$-tuple $a = (a_1, \dots, a_n)$ of elements of $X$, with multiplicity function

$$\mu_a(x) = \bigl|\lbrace i \in [n] : a_i = x \rbrace\bigr| .$$

It is a finite multiset of size $n$. Here $\mu_a$ is taken on the ambient set $X$; on any set $V$ with the values of $a$ in $V \subseteq X$ it has the same support and the same multiplicities, and is $0$ on $X \setminus V$, so two such multiplicity functions agree on $X$ exactly when they agree on $V$. For multisets $m, m'$ on $X$: the *sum* $m + m'$ adds multiplicities, the *union* $m \vee m'$ takes the larger, $x \mapsto \max(m(x), m'(x))$, and the *intersection* $m \wedge m'$ takes the smaller. A set $A \subseteq X$ is the multiset with multiplicity $1$ on $A$ and $0$ elsewhere.

<!-- unit: kind=theorem id=grp.order.multiset-as-orbit check=attacked -->
**Theorem (multisets are tuples up to reordering).** Let $X$ be a set and $n \ge 0$. The group $S_n$ acts on $X^n$ by moving entries between positions:

$$\sigma \cdot (a_1, \dots, a_n) = (a_{\sigma^{-1}(1)}, \dots, a_{\sigma^{-1}(n)}) ,$$

so that the entry in position $i$ moves to position $\sigma(i)$.

1. Two $n$-tuples $a, b \in X^n$ lie in the same orbit if and only if $\mu_a = \mu_b$.
2. So $a \mapsto \mu_a$ induces a bijection from the set of orbits of $S_n$ on $X^n$ to the set of multisets on $X$ of size $n$.
3. If $X$ has $k \ge 1$ elements, the number of multisets on $X$ of size $n$ is $\binom{n + k - 1}{n}$.

The rule is a left action: $(\sigma \cdot (\rho \cdot a))_i = (\rho \cdot a)_{\sigma^{-1}(i)} = a_{\rho^{-1}\sigma^{-1}(i)} = ((\sigma\rho) \cdot a)_i$.

<!-- unit: kind=definition id=grp.order.binary-relation check=attacked -->
**Definition (relation).** A *relation from $X$ to $Y$* is a subset $R \subseteq X \times Y$; write $x \mathrel{R} y$ for $(x, y) \in R$. A relation *on* $S$ is a relation from $S$ to $S$.

- The *converse* of $R$ is $R^{-1} = \lbrace (y, x) : (x, y) \in R \rbrace$, a relation from $Y$ to $X$.
- For $R$ from $X$ to $Y$ and $Q$ from $Y$ to $Z$, the *composite* is $Q \circ R = \lbrace (x, z) : x \mathrel{R} y \text{ and } y \mathrel{Q} z \text{ for some } y \in Y \rbrace$, a relation from $X$ to $Z$. As with maps, $R$ is applied first.
- The *identity relation* on $S$ is $\Delta_S = \lbrace (s, s) : s \in S \rbrace$.

A relation $R$ on $S$ is
- *reflexive* if $a \mathrel{R} a$ for every $a \in S$, and *irreflexive* if $a \mathrel{R} a$ for no $a \in S$;
- *symmetric* if $a \mathrel{R} b$ implies $b \mathrel{R} a$;
- *antisymmetric* if $a \mathrel{R} b$ and $b \mathrel{R} a$ imply $a = b$, and *asymmetric* if $a \mathrel{R} b$ implies that $b \mathrel{R} a$ fails;
- *transitive* if $a \mathrel{R} b$ and $b \mathrel{R} c$ imply $a \mathrel{R} c$.

A relation $R$ from $X$ to $Y$ is *total* if every $x \in X$ has at least one $y$ with $x \mathrel{R} y$, and *single-valued* if it has at most one. A map $f \colon X \to Y$ is a total, single-valued relation from $X$ to $Y$, called its *graph*, together with the codomain $Y$; $f(x)$ is the one $y$ with $x \mathrel{f} y$. Two maps are equal when they have the same graph and the same codomain. The graph alone, with no codomain, is a family indexed by $X$ ([[grp.order.family]]). For maps, the composite of graphs is the graph of the composite.

<!-- unit: kind=theorem id=grp.order.image-and-preimage check=attacked -->
**Theorem (images and preimages).** Let $f \colon X \to Y$ be a map. For $A \subseteq X$ the *image* is $f(A) = \lbrace f(a) : a \in A \rbrace$, and for $B \subseteq Y$ the *preimage* is $f^{-1}(B) = \lbrace x \in X : f(x) \in B \rbrace$. The preimage is defined for every map, invertible or not. Let $(B_i)_{i \in I}$ be a family of subsets of $Y$ and $(A_i)_{i \in I}$ a family of subsets of $X$, with $I$ not empty.

1. Preimage commutes with every Boolean operation: for every $B \subseteq Y$,

$$f^{-1}\Bigl(\bigcup_{i} B_i\Bigr) = \bigcup_{i} f^{-1}(B_i), \qquad f^{-1}\Bigl(\bigcap_{i} B_i\Bigr) = \bigcap_{i} f^{-1}(B_i), \qquad f^{-1}(Y \setminus B) = X \setminus f^{-1}(B) .$$

2. Image commutes with unions, and only half of the law for intersections holds in general:

$$f\Bigl(\bigcup_{i} A_i\Bigr) = \bigcup_{i} f(A_i), \qquad f\Bigl(\bigcap_{i} A_i\Bigr) \subseteq \bigcap_{i} f(A_i) .$$

3. $f(A \cap A') = f(A) \cap f(A')$ for all $A, A' \subseteq X$ if and only if $f$ is injective.

<!-- unit: kind=theorem id=grp.order.one-sided-inverses check=attacked -->
**Theorem (one-sided inverses).** Let $f \colon X \to Y$ be a map.

1. If $X$ is not empty, $f$ has a *left inverse*, a map $g \colon Y \to X$ with $g \circ f = \mathrm{id}_X$, if and only if $f$ is injective.
2. $f$ has a *right inverse*, a map $h \colon Y \to X$ with $f \circ h = \mathrm{id}_Y$, if and only if $f$ is surjective.
3. If $f$ has a left inverse $g$ and a right inverse $h$, then $g = h$. So $f$ has a *two-sided inverse* if and only if $f$ is bijective, and the two-sided inverse, written $f^{-1}$, is unique.

The hypothesis that $X$ is not empty is used only in statement 1, and only for "injective implies a left inverse exists" ([[grp.order.false-injective-has-left-inverse]]).

<!-- unit: kind=theorem id=grp.order.finite-injective-iff-surjective check=attacked -->
**Theorem (injective and surjective agree on finite sets of one size).** Let $X$ and $Y$ be finite sets with the same number of elements, and let $f \colon X \to Y$. Then $f$ is injective if and only if it is surjective, and so if and only if it is bijective.

Both hypotheses are needed: see [[grp.order.false-injective-self-map-is-onto]] for infinite sets, and the inclusion of a one-element set in a two-element set for sets of different sizes.

## Proofs

<!-- unit: kind=proof id=grp.order.product-empty-cases.proof-count-the-choice-functions of=grp.order.product-empty-cases check=attacked -->
**Proof of the proposition on empty and finite products.**

*Idea.* An element of the product is a family indexed by $I$ with a constraint at each index; count such families.

*Statement 1.* If $I$ is empty, an element of the product is a subset of $\varnothing \times \bigcup_i X_i = \varnothing$. The only such subset is $\varnothing$ itself, and it is a family indexed by $\varnothing$: it has no pairs, and there is no index that would need exactly one ([[grp.order.family]]). The condition "$x_i \in X_i$ for every $i \in I$" holds for the same reason. So the product has exactly one element.

*Statement 2.* An element $x$ of the product would have $x_j \in X_j = \varnothing$, which is impossible.

*Statement 3.* By induction on the number $n$ of indices. For $n = 0$ statement 1 gives one element, and the empty product of numbers is $1$. Let $n \ge 1$, pick $j \in I$ and put $J = I \setminus \lbrace j \rbrace$. Sending $x$ to the pair (restriction of $x$ to $J$, $x_j$) is a bijection from $\prod_{i \in I} X_i$ to $\bigl(\prod_{i \in J} X_i\bigr) \times X_j$. Here the restriction is the set of pairs of $x$ whose first entry lies in $J$: a family indexed by $J$ with $x_i \in X_i$ for every $i \in J$, so an element of $\prod_{i \in J} X_i$ ([[grp.order.family]]). The inverse sends a pair $(x', s)$ to $x' \cup \lbrace (j, s) \rbrace$, which rebuilds $x$ from its restriction and $x_j$. For finite sets $|P \times Q| = |P| \cdot |Q|$, since $P \times Q$ is the disjoint union of the sets $P \times \lbrace q \rbrace$ over $q \in Q$, each of size $|P|$. With the induction hypothesis for $J$ this gives $\prod_{i \in I} |X_i|$. For $Y^X$ take every factor equal to $Y$ and $I = X$. $\blacksquare$

*Uses.* [[grp.order.family]], [[grp.order.cartesian-product]].
*Packaging.* Statements 1 and 2 direct; statement 3 by induction on the number of indices.

<!-- unit: kind=proof id=grp.order.multiset-as-orbit.proof-match-the-fibres of=grp.order.multiset-as-orbit check=attacked -->
**Proof A of the theorem on multisets: match the fibres.**

*Idea.* $\mu_a(x)$ is the size of the set of positions at which $a$ has the entry $x$. Two tuples with equal multiplicities have position sets of equal sizes over each value, and a bijection chosen value by value is the reordering.

For $a \in X^n$ and $x \in X$ put $F_x(a) = \lbrace i \in [n] : a_i = x \rbrace$, the fibre of $a$, viewed as a map $[n] \to X$, over $x$. So $\mu_a(x) = |F_x(a)|$, and the non-empty fibres partition $[n]$.

*Same orbit implies same multiset.* Let $b = \sigma \cdot a$. Then $b_j = x$ if and only if $a_{\sigma^{-1}(j)} = x$, if and only if $\sigma^{-1}(j) \in F_x(a)$, if and only if $j \in \sigma(F_x(a))$. So $F_x(b) = \sigma(F_x(a))$, and since $\sigma$ is injective the two fibres have the same size: $\mu_b = \mu_a$.

*Same multiset implies same orbit.* Suppose $\mu_a = \mu_b$. For each $x$ that occurs in $a$, the fibres $F_x(a)$ and $F_x(b)$ have the same finite size, so there is a bijection $\beta_x \colon F_x(a) \to F_x(b)$. Only finitely many $x$ occur, and the fibres of $a$ over them partition $[n]$, as do the fibres of $b$, because $b$ takes exactly the same values. Define $\sigma \colon [n] \to [n]$ by $\sigma(i) = \beta_{a_i}(i)$. It is a bijection, because it carries each block of the first partition bijectively onto the matching block of the second. For $i \in F_x(a)$ we have $b_{\sigma(i)} = x = a_i$, that is, $b_j = a_{\sigma^{-1}(j)}$ for every $j$, which says $b = \sigma \cdot a$.

*Statement 2.* By statement 1 the rule (orbit of $a$) $\mapsto \mu_a$ is well defined and injective. It is onto the multisets of size $n$: given $m$ with finite support $\lbrace x_1, \dots, x_r \rbrace$ and $\sum_{j=1}^{r} m(x_j) = n$, the tuple that lists $x_1$ exactly $m(x_1)$ times, then $x_2$ exactly $m(x_2)$ times, and so on up to $x_r$, has $n$ entries and $\mu = m$.

*Statement 3.* Write $X = \lbrace x_1, \dots, x_k \rbrace$. A multiset of size $n$ is a $k$-tuple $(m_1, \dots, m_k)$ of whole numbers $m_j \ge 0$ with $m_1 + \dots + m_k = n$. Send it to the row of $n + k - 1$ symbols consisting of $m_1$ stars, a bar, $m_2$ stars, a bar, and so on, ending with $m_k$ stars: $n$ stars and $k - 1$ bars. The tuple is read back from the row by counting the stars between consecutive bars, so this is a bijection onto the rows of $n$ stars and $k - 1$ bars, and a row is fixed by choosing which $n$ of its $n + k - 1$ places hold stars. That gives $\binom{n+k-1}{n}$. $\blacksquare$

*Uses.* [[grp.order.multiset]], [[grp.order.family]]; the count of $n$-element subsets of a finite set.
*Packaging.* Direct; an explicit permutation, then an explicit bijection for the count.

<!-- unit: kind=proof id=grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form of=grp.order.multiset-as-orbit check=attacked -->
**Proof B of the theorem on multisets: sort to a canonical form.**

*Idea.* Order the values. Each orbit contains exactly one tuple whose entries never decrease, and that sorted tuple is written down from the multiplicities alone.

Throughout, $V$ is a finite set listed as $v_1, \dots, v_r$, with $v_s < v_t$ when $s < t$. Call a tuple in $V^n$ *sorted* if its entries never decrease from left to right. Which finite set $V$ is used, and which order on it, is said at each statement below; the first two paragraphs hold for any choice.

*Each orbit meets the sorted tuples.* Given $c \in V^n$, choose the positions holding $v_1$, in increasing order, then those holding $v_2$, and so on; this lists $[n]$ in a new order $i_1, \dots, i_n$. The permutation $\sigma$ with $\sigma(i_j) = j$ moves the entry in position $i_j$ to position $j$, so $\sigma \cdot c$ is sorted. Call it $\operatorname{sort}(c)$.

*A sorted tuple is fixed by its multiplicities.* A sorted tuple $d$ consists of $\mu_d(v_1)$ copies of $v_1$, then $\mu_d(v_2)$ copies of $v_2$, and so on, because the entries equal to $v_1$ come first, then those equal to $v_2$, and so on. Moving entries between positions does not change how many entries equal $v_s$, so $\mu_{\operatorname{sort}(c)} = \mu_c$. Hence $\operatorname{sort}(c)$ is the tuple with $\mu_c(v_1)$ copies of $v_1$, then $\mu_c(v_2)$ copies of $v_2$, and so on.

*Statement 1.* Let $a, b \in X^n$, and take for $V$ the finite set of values occurring in $a$ or $b$, in any order; then $a, b \in V^n$. If $\mu_a = \mu_b$ then $\operatorname{sort}(a) = \operatorname{sort}(b)$, by the last paragraph, and $a$, $\operatorname{sort}(a) = \operatorname{sort}(b)$ and $b$ lie in one orbit. Conversely, if $b = \rho \cdot a$, then $\mu_b = \mu_a$ because moving entries between positions does not change how many entries equal each value.

*Statement 2.* By statement 1 the rule (orbit of $a$) $\mapsto \mu_a$ is well defined and injective. It is onto the multisets of size $n$: given such a multiset $m$, take for $V$ its support, which is finite, in any order, and let $d$ be the tuple with $m(v_1)$ copies of $v_1$, then $m(v_2)$ copies of $v_2$, and so on. It has $n$ entries, it is sorted, and $\mu_d = m$. One more consequence, for any finite ordered $V$: each orbit of $S_n$ on $V^n$ contains exactly one sorted tuple, since it contains $\operatorname{sort}(c)$ for each of its members $c$, and two sorted tuples in one orbit have the same multiplicities by statement 1 and so are equal by the paragraph before it.

*Statement 3.* Let $X = \lbrace x_1, \dots, x_k \rbrace$, and take $V = X$, ordered by index. By statement 2 and its consequence, multisets of size $n$ correspond to orbits of $S_n$ on $X^n$, and orbits to sorted tuples, which are the sequences $1 \le c_1 \le c_2 \le \dots \le c_n \le k$ of indices. Put $d_j = c_j + j - 1$. Then $1 \le d_1 < d_2 < \dots < d_n \le n + k - 1$, since $d_{j+1} - d_j = c_{j+1} - c_j + 1 \ge 1$, and $c_j = d_j - j + 1$ recovers the $c$'s from any strictly increasing sequence in $[n + k - 1]$, with $1 \le c_1$, $c_n \le k$, and $c_{j+1} - c_j = d_{j+1} - d_j - 1 \ge 0$, so that the $c$'s never decrease. So sorted tuples correspond to $n$-element subsets of $[n+k-1]$, and there are $\binom{n+k-1}{n}$ of them. $\blacksquare$

*Uses.* [[grp.order.multiset]]; the count of $n$-element subsets of a finite set.
*Packaging.* Direct; a normal form for each orbit, then a shift bijection for the count.

**Comparing the two proofs.** The easy half (reordering keeps the multiplicities) is the same in both. For the other half they differ in idea. Proof A builds the reordering directly, value by value, and needs no order on $X$; its count goes through multiplicity functions, by stars and bars. Proof B never builds a permutation from $a$ to $b$: it carries both to one representative, and so needs an order on the values; its count goes through sorted tuples, by a shift. Proof B gives more: an algorithm (sort both and compare) and a canonical name for each orbit. That is how cycle types are named: the cycle lengths written in decreasing order, which is the sorted form for the reverse of the usual order on whole numbers, a partition of $n$. Proof A generalises further: for any sets $I$ and $X$, two maps $I \to X$ lie in one orbit of the group of bijections of $I$ exactly when their fibres over each value have the same cardinality, with no order on $X$ needed (choosing one bijection between the fibres for each value; with infinitely many values this uses the axiom of choice, [[grp.order.axiom-of-choice]]).

<!-- unit: kind=proof id=grp.order.image-and-preimage.proof-chase-one-element of=grp.order.image-and-preimage check=attacked -->
**Proof A of the theorem on images and preimages: chase one element.**

*Idea.* $x \in f^{-1}(B)$ says exactly $f(x) \in B$, so a Boolean statement about subsets of $Y$, evaluated at $f(x)$, becomes the same statement about their preimages, evaluated at $x$. For images there is an existential quantifier, "$y = f(a)$ for some $a$", which commutes with "or" and not with "and".

*Statement 1.* For $x \in X$:

$$x \in f^{-1}\Bigl(\bigcup_i B_i\Bigr) \iff f(x) \in \bigcup_i B_i \iff f(x) \in B_i \text{ for some } i \iff x \in f^{-1}(B_i) \text{ for some } i \iff x \in \bigcup_i f^{-1}(B_i) .$$

Replacing "for some $i$" by "for every $i$" throughout gives the law for intersections. For complements: $x \in f^{-1}(Y \setminus B)$ iff $f(x) \notin B$ iff $x \notin f^{-1}(B)$ iff $x \in X \setminus f^{-1}(B)$. Each step is the definition of preimage, union, intersection or complement.

*Statement 2.* $y \in f(\bigcup_i A_i)$ iff $y = f(a)$ for some $a$ that lies in some $A_i$, iff for some $i$ there is $a \in A_i$ with $y = f(a)$, iff $y \in \bigcup_i f(A_i)$; two existential quantifiers can be exchanged. For intersections: if $y = f(a)$ with $a$ in every $A_i$, then $y \in f(A_i)$ for every $i$. The converse would need one $a$ that works for every $i$, and the hypothesis $y \in f(A_i)$ gives an $a_i$ for each $i$ separately: the existential quantifier does not commute with "for every".

*Statement 3.* Suppose $f$ is injective and $y \in f(A) \cap f(A')$, say $y = f(a) = f(a')$ with $a \in A$, $a' \in A'$. Injectivity gives $a = a'$, which lies in $A \cap A'$, so $y \in f(A \cap A')$; with statement 2 this gives equality. Conversely suppose $f$ is not injective, say $f(x) = f(x')$ with $x \ne x'$. With $A = \lbrace x \rbrace$ and $A' = \lbrace x' \rbrace$, the set $f(A \cap A') = f(\varnothing)$ is empty and $f(A) \cap f(A')$ contains $f(x)$. $\blacksquare$

*Uses.* [[grp.order.binary-relation]] only for the notion of map.
*Packaging.* Direct: chains of equivalences, and a witness for the converse in statement 3.

<!-- unit: kind=proof id=grp.order.image-and-preimage.proof-indicators-and-adjunction of=grp.order.image-and-preimage check=attacked -->
**Proof B: preimage as composition, image as its partner.**

*Idea.* A subset $B$ of $Y$ is the same thing as its indicator map $\chi_B \colon Y \to \lbrace 0, 1 \rbrace$, and the preimage is composition: $\chi_{f^{-1}(B)} = \chi_B \circ f$. Union, intersection and complement are computed one point at a time, and composing with $f$ only changes the point. For images use one equivalence, $f(A) \subseteq C \iff A \subseteq f^{-1}(C)$, and read the image laws off it.

*Statement 1.* For $B \subseteq Y$ let $\chi_B(y) = 1$ if $y \in B$ and $0$ otherwise; a subset is determined by its indicator. For each $x$, $\chi_B(f(x)) = 1$ iff $f(x) \in B$ iff $x \in f^{-1}(B)$, so $\chi_{f^{-1}(B)} = \chi_B \circ f$. The indicator of a union is the pointwise supremum, $\chi_{\bigcup B_i}(y) = \sup_i \chi_{B_i}(y)$; of an intersection the pointwise infimum; of a complement $1 - \chi_B$. Composing with $f$ commutes with any operation done one point at a time: $(\sup_i \chi_{B_i}) \circ f$ and $\sup_i (\chi_{B_i} \circ f)$ both take the value $\sup_i \chi_{B_i}(f(x))$ at $x$; the same for infimum and for $1 - \chi$. Translating back from indicators gives the three laws.

*The equivalence.* $f(A) \subseteq C$ says that $f(a) \in C$ for every $a \in A$, which says that every $a \in A$ lies in $f^{-1}(C)$. So $f(A) \subseteq C \iff A \subseteq f^{-1}(C)$. Two consequences: taking $C = f(A)$ gives $A \subseteq f^{-1}(f(A))$; and $A \subseteq A'$ implies $f(A) \subseteq f(A')$.

*Statement 2.* For any $C \subseteq Y$, using in turn the equivalence, the fact that a union is contained in a set exactly when each of its members is (the definition of union), the equivalence for each $A_i$, and the same fact about unions again:

$$f\Bigl(\bigcup_i A_i\Bigr) \subseteq C \iff \bigcup_i A_i \subseteq f^{-1}(C) \iff A_i \subseteq f^{-1}(C) \text{ for all } i \iff f(A_i) \subseteq C \text{ for all } i \iff \bigcup_i f(A_i) \subseteq C .$$

Two subsets of $Y$ contained in exactly the same sets $C$ are equal (take $C$ to be each of them). For intersections, $\bigcap_k A_k \subseteq A_i$ gives $f(\bigcap_k A_k) \subseteq f(A_i)$ for each $i$.

*Statement 3.* Two facts first. If $f$ is injective then $f^{-1}(f(A)) = A$: if $f(x) = f(a)$ with $a \in A$ then $x = a$. And if $C \subseteq f(X)$ then $f(f^{-1}(C)) = C$: each $c \in C$ is $f(x)$ for some $x$, and that $x$ lies in $f^{-1}(C)$; the other inclusion is $f^{-1}(C) \subseteq f^{-1}(C)$ read through the equivalence. Now let $f$ be injective and put $C = f(A) \cap f(A')$, a subset of $f(X)$. By statement 1 and the first fact, $f^{-1}(C) = f^{-1}(f(A)) \cap f^{-1}(f(A')) = A \cap A'$, so by the second fact $C = f(f^{-1}(C)) = f(A \cap A')$. The converse uses the same witness as Proof A: two points with one image, as singletons. $\blacksquare$

*Uses.* [[grp.order.binary-relation]] for the notion of map; the indicator of a subset.
*Packaging.* Direct. Statement 2 by showing that two sets lie in the same sets $C$.

**Comparing the two proofs.** Proof A works one element at a time and makes visible where the image laws break: an existential quantifier commutes with "or" and with "there exists", not with "and". Proof B uses elements only to set up its basic facts: for statement 1 the indicator calculus (a subset is determined by its indicator; $\chi_{f^{-1}(B)} = \chi_B \circ f$; the indicators of a union, an intersection and a complement are the pointwise supremum, the pointwise infimum and $1 - \chi$; composing with $f$ commutes with operations done one point at a time); for statement 2 the equivalence $f(A) \subseteq C \iff A \subseteq f^{-1}(C)$, with the definition of union; and for statement 3 the facts $f^{-1}(f(A)) = A$ for injective $f$ and $f(f^{-1}(C)) = C$ for $C \subseteq f(X)$. Otherwise it argues with inclusions and the preimage laws. Proof B generalises: any pair of order-preserving maps related by such an equivalence has one map preserving all unions (more generally, all suprema) and the other all intersections, which is the theory of Galois connections ([[grp.order.galois-connection]]); the same equivalence, for a homomorphism and subgroups, is behind [[grp.order.maps-induced-on-subgroups]]. For statement 3 both proofs need the same witness, two points with one image.

<!-- unit: kind=proof id=grp.order.one-sided-inverses.proof-send-each-value-back of=grp.order.one-sided-inverses check=attacked -->
**Proof of the theorem on one-sided inverses: send each value back.**

*Idea.* A left inverse must send $f(x)$ back to $x$, which is possible exactly when no value comes from two points; values not hit can go anywhere, so somewhere must exist. A right inverse must pick, for each $y$, a point that $f$ sends to $y$, which is possible exactly when every fibre is non-empty.

*Statement 1.* Suppose $g \circ f = \mathrm{id}_X$. If $f(x) = f(x')$ then $x = g(f(x)) = g(f(x')) = x'$, so $f$ is injective. Conversely suppose $f$ is injective and $X$ is not empty; fix $x_0 \in X$. For $y \in f(X)$ there is exactly one $x$ with $f(x) = y$, by injectivity; put $g(y) = x$. For $y \notin f(X)$ put $g(y) = x_0$. Then $g(f(x)) = x$ for every $x$.

*Statement 2.* Suppose $f \circ h = \mathrm{id}_Y$. Each $y$ equals $f(h(y))$, so $f$ is surjective. Conversely suppose $f$ is surjective. Each fibre $f^{-1}(\lbrace y \rbrace)$ is non-empty; choose one element $h(y)$ of it, for each $y$. Then $f(h(y)) = y$. The graph of $h$ is an element of the product of the family of fibres, $\prod_{y \in Y} f^{-1}(\lbrace y \rbrace)$. When $Y$ is finite the choices are finitely many and need nothing beyond induction on $|Y|$; in general they are an application of the axiom of choice ([[grp.order.axiom-of-choice]]).

*Statement 3.* If $g \circ f = \mathrm{id}_X$ and $f \circ h = \mathrm{id}_Y$, then, composition being associative,

$$g = g \circ \mathrm{id}_Y = g \circ (f \circ h) = (g \circ f) \circ h = \mathrm{id}_X \circ h = h .$$

So a map with a left and a right inverse has a two-sided one, and any two two-sided inverses $k, k'$ are equal, since $k$ is a left inverse and $k'$ a right inverse. If $f$ is bijective, the map $g$ sending each $y$ to the unique $x$ with $f(x) = y$ satisfies $g \circ f = \mathrm{id}_X$ and $f \circ g = \mathrm{id}_Y$ (no choice and no non-emptiness is needed). Conversely a two-sided inverse is a left and a right inverse, so $f$ is injective by the first half of statement 1, which needs no non-emptiness, and surjective by statement 2. $\blacksquare$

*Uses.* [[grp.order.binary-relation]], [[grp.order.cartesian-product]], and in general [[grp.order.axiom-of-choice]].
*Packaging.* Direct, in each direction.

No proof of this theorem by a different idea is known to the writer of this lesson. What changes from one presentation to another is only how the choice in statement 2 is justified.

<!-- unit: kind=proof id=grp.order.finite-injective-iff-surjective.proof-add-up-the-fibres of=grp.order.finite-injective-iff-surjective check=attacked -->
**Proof A of the theorem on finite sets: add up the fibres.**

*Idea.* The fibres of $f$ over the $n$ points of $Y$ partition $X$, so $n$ whole numbers add up to $n$. They are all at most $1$ exactly when they are all equal to $1$, exactly when none is $0$.

Let $n = |X| = |Y|$. Every $x \in X$ lies in exactly one fibre $f^{-1}(\lbrace y \rbrace)$, namely the one with $y = f(x)$, so

$$n = |X| = \sum_{y \in Y} \bigl|f^{-1}(\lbrace y \rbrace)\bigr| ,$$

a sum of $n$ terms $k_y = |f^{-1}(\lbrace y \rbrace)| \ge 0$. The map $f$ is injective iff every $k_y \le 1$, and surjective iff every $k_y \ge 1$.

If every $k_y \le 1$ and some $k_{y_0} = 0$, the sum is at most $n - 1$, a contradiction; so every $k_y = 1$ and $f$ is surjective. If every $k_y \ge 1$ and some $k_{y_0} \ge 2$, the sum is at least $n + 1$, a contradiction; so every $k_y = 1$ and $f$ is injective. $\blacksquare$

*Uses.* That a finite set is the disjoint union of the fibres of a map out of it, so its size is the sum of theirs.
*Packaging.* Direct count; each direction by contradiction on one term of the sum.

<!-- unit: kind=proof id=grp.order.finite-injective-iff-surjective.proof-induct-on-the-size of=grp.order.finite-injective-iff-surjective check=attacked -->
**Proof B: induct on the size, then pass to a right inverse.**

*Idea.* For injective maps, remove one point and its image and use the induction hypothesis on what remains. For surjective maps, take a right inverse: it is injective, so by the first part it is a bijection, and then so is $f$.

*Injective implies surjective,* by induction on $n = |X| = |Y|$. For $n = 0$ both sets are empty and the empty map is surjective. Let $n \ge 1$ and let $f$ be injective. Pick $x_0 \in X$ and put $y_0 = f(x_0)$. For $x \ne x_0$ we have $f(x) \ne y_0$ by injectivity, so $f$ restricts to a map $f' \colon X \setminus \lbrace x_0 \rbrace \to Y \setminus \lbrace y_0 \rbrace$, between sets of $n - 1$ elements. It is injective because $f$ is. By the induction hypothesis $f'$ is surjective, so every $y \ne y_0$ is a value of $f$, and $y_0 = f(x_0)$ is one too.

*Surjective implies injective.* Let $f$ be surjective. By [[grp.order.one-sided-inverses]] it has a right inverse $h \colon Y \to X$, with $f \circ h = \mathrm{id}_Y$; as $Y$ is finite, building $h$ makes finitely many choices. Then $f$ is a left inverse of $h$, so $h$ is injective, by the same theorem. By the first part, applied to $h$ between sets of size $n$, $h$ is surjective, hence bijective. Then $f = f \circ (h \circ h^{-1}) = (f \circ h) \circ h^{-1} = h^{-1}$, which is a bijection, so $f$ is injective. $\blacksquare$

*Uses.* [[grp.order.one-sided-inverses]].
*Packaging.* The first part by induction on the size of the sets; the second part direct, by reduction to the first.

**Comparing the two proofs.** Proof A is one count and treats both directions alike; its only input is that sizes add over a partition, and it shows more: for any map between finite sets of sizes $m$ and $n$, the fibre sizes are $n$ whole numbers adding to $m$, which is where the pigeonhole principle comes from. Proof B never adds anything up. Its first part uses only removing one point, so it is the proof that carries over to settings without counting, and its second part reduces "surjective" to "injective" through a right inverse, the same reduction that turns statements about surjections into statements about their sections elsewhere in the library. Both fail on infinite sets at the first step that uses finiteness: in Proof A the sum has infinitely many terms, and in Proof B there is no induction ([[grp.order.false-injective-self-map-is-onto]]).

## Examples and false neighbours

<!-- unit: kind=example id=grp.order.eg-family-against-set check=attacked,script -->
**Example (a family against the set of its members).** In $S_3$ let $g = (1\,2)$. The family $(g, g)$, indexed by $[2]$, has two entries and one member: as a set, $\lbrace g, g \rbrace = \lbrace g \rbrace$. Both generate the subgroup $\lbrace e, g \rbrace$ of order $2$. A group is often said to be generated by a family $(g_1, \dots, g_k)$, and the family may repeat an element or list it in any order; a statement such as "$G$ needs $k$ generators" counts the entries of the shortest generating family, and that count must not be confused with the number of distinct members of some longer family. At the other extreme, the family indexed by the empty set has no entries, and the product of the empty family of sets has exactly one element, the empty family ([[grp.order.product-empty-cases]]). This is why the empty product of numbers is $1$ and why the direct product of no groups is the trivial group.

<!-- unit: kind=example id=grp.order.eg-cycle-types-of-s4 check=attacked,script -->
**Example (cycle types are multisets).** The *cycle type* of a permutation in $S_n$ is the multiset of the lengths of its cycles, fixed points counted as cycles of length $1$. Its entries, counted with multiplicity, add up to $n$, because the cycles partition $[n]$; its size is the number of cycles. So a cycle type is a finite multiset of positive whole numbers whose entries add up to $n$: a *partition* of $n$. Written in decreasing order it is in the sorted form of [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]] for the reverse of the usual order on whole numbers. In $S_4$ there are five, one for each partition of $4$, and the number of permutations of each type ([[grp.permutations.count-by-cycle-type]]) is:

- $\lbrace\!\lbrace 1, 1, 1, 1 \rbrace\!\rbrace$: the identity, $1$ permutation;
- $\lbrace\!\lbrace 2, 1, 1 \rbrace\!\rbrace$: the transpositions, $6$;
- $\lbrace\!\lbrace 2, 2 \rbrace\!\rbrace$: the products of two disjoint transpositions, $3$;
- $\lbrace\!\lbrace 3, 1 \rbrace\!\rbrace$: the $3$-cycles, $8$;
- $\lbrace\!\lbrace 4 \rbrace\!\rbrace$: the $4$-cycles, $6$.

The counts add up to $24 = |S_4|$, because every permutation has exactly one cycle type.

<!-- unit: kind=example id=grp.order.eg-element-orders-c4-v4 check=attacked,script -->
**Example (the multiset of element orders).** For a finite group, record the order of each element and keep the repetitions. In $C_4 = \langle r \rangle$ the orders of $e, r, r^2, r^3$ are $1, 4, 2, 4$, giving $\lbrace\!\lbrace 1, 2, 4, 4 \rbrace\!\rbrace$. In $V_4$ every element other than $e$ has order $2$, giving $\lbrace\!\lbrace 1, 2, 2, 2 \rbrace\!\rbrace$. An isomorphism preserves the order of each element, so it preserves this multiset; the two multisets differ, so $C_4$ and $V_4$ are not isomorphic. Here the sets of orders differ too, but in Exercise 20 the sets agree and only the multiplicities tell groups apart, and there are non-isomorphic groups whose multisets agree as well.

<!-- unit: kind=example id=grp.order.eg-images-under-squaring-and-sign check=attacked,script -->
**Example (images and preimages under two maps).**

*Squaring in $\mathbb{Z}/12$.* Let $s \colon \mathbb{Z}/12 \to \mathbb{Z}/12$ be $s(x) = x^2$, with multiplication of residues. The values at $0, 1, \dots, 11$ are $0, 1, 4, 9, 4, 1, 0, 1, 4, 9, 4, 1$. So the image is $\lbrace 0, 1, 4, 9 \rbrace$ and the fibres are

$$s^{-1}(\lbrace 0 \rbrace) = \lbrace 0, 6 \rbrace, \quad s^{-1}(\lbrace 1 \rbrace) = \lbrace 1, 5, 7, 11 \rbrace, \quad s^{-1}(\lbrace 4 \rbrace) = \lbrace 2, 4, 8, 10 \rbrace, \quad s^{-1}(\lbrace 9 \rbrace) = \lbrace 3, 9 \rbrace .$$

The fibre over $1$ is the set of residues prime to $12$, the group of units of $\mathbb{Z}/12$. The fibres have sizes $2, 4, 4, 2$: the map is not a homomorphism of the additive group, and its fibres are not cosets of one subgroup. With $A = \lbrace 1, 2 \rbrace$ and $A' = \lbrace 4, 5 \rbrace$, $s(A \cap A') = \varnothing$ while $s(A) \cap s(A') = \lbrace 1, 4 \rbrace$.

*The sign map.* Let $\operatorname{sgn} \colon S_3 \to \lbrace 1, -1 \rbrace$ ([[grp.permutations.sign]]). The preimage of $\lbrace 1 \rbrace$ is the subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and the preimage of $\lbrace -1 \rbrace$ is the set of the three transpositions, a coset of $A_3$ and not a subgroup. The image of the set $\lbrace (1\,2), (1\,2\,3) \rbrace$, which is not a subgroup, is $\lbrace 1, -1 \rbrace$, which is.

<!-- unit: kind=example id=grp.order.eg-preimage-of-image-for-sign check=attacked,script -->
**Example (preimage of an image is not the identity).** Take $f = \operatorname{sgn} \colon S_3 \to \lbrace 1, -1 \rbrace$ and $H = \lbrace e, (1\,2) \rbrace$. Then $f(H) = \lbrace 1, -1 \rbrace$ and $f^{-1}(f(H)) = S_3$, much larger than $H$. In fact $S_3 = H A_3$, the set of products $hk$ with $h \in H$ and $k$ in the kernel $A_3$. For $H = A_3$ itself, $f^{-1}(f(A_3)) = f^{-1}(\lbrace 1 \rbrace) = A_3$. Exercise 5 shows that $f^{-1}(f(H)) = H \ker f$ for every homomorphism $f$ and subgroup $H$, so the preimage of the image returns $H$ exactly when $H$ contains the kernel.

<!-- unit: kind=example id=grp.order.eg-left-translation check=attacked,script -->
**Example (left translation).** Let $G$ be a group and $a \in G$, and let $\lambda_a \colon G \to G$ be $\lambda_a(x) = ax$. Then $\lambda_{a^{-1}} \circ \lambda_a = \mathrm{id}_G = \lambda_a \circ \lambda_{a^{-1}}$, since $a^{-1}(ax) = x = a(a^{-1}x)$ by associativity. So $\lambda_a$ is a bijection with two-sided inverse $\lambda_{a^{-1}}$ ([[grp.order.one-sided-inverses]]). It is a homomorphism only for $a = e$: a homomorphism sends $e$ to $e$, and $\lambda_a(e) = a$. In $S_3$ this was checked for all six translations.

<!-- unit: kind=example id=grp.order.eg-conjugacy-on-s3-not-a-map check=attacked,script -->
**Non-example (a relation that is not a map).** On $S_3$ let $x \mathrel{R} y$ mean that $y = gxg^{-1}$ for some $g \in S_3$. This relation is total, since $x = exe^{-1}$, but not single-valued: $(1\,2)$ is related to $(1\,2)$, $(1\,3)$ and $(2\,3)$. So $R$ is not the graph of a map from $S_3$ to $S_3$. It is reflexive, symmetric and transitive: an equivalence relation, whose classes are the conjugacy classes ([[grp.order.equivalence-relation]]).

<!-- unit: kind=example id=grp.order.eg-relation-monoid check=attacked,script -->
**Example (the monoid of relations).** Let $X$ be a set and $\mathrm{Rel}(X)$ the set of relations on $X$. Composition of relations is associative: $(P \circ Q) \circ R$ and $P \circ (Q \circ R)$ both consist of the pairs $(x, w)$ for which there are $y, z$ with $x \mathrel{R} y$, $y \mathrel{Q} z$ and $z \mathrel{P} w$. The identity relation $\Delta_X$ satisfies $\Delta_X \circ R = R = R \circ \Delta_X$. So $\mathrm{Rel}(X)$ is a monoid. Its invertible elements are exactly the graphs of the bijections of $X$, so its group of units is isomorphic to the symmetric group on $X$, through the map sending a bijection to its graph.

Why. The graph of a bijection $f$ has inverse the graph of $f^{-1}$, which is the converse relation. Conversely suppose $Q \circ R = \Delta_X = R \circ Q$. For each $x$, $(x, x) \in Q \circ R$ gives some $y$ with $x \mathrel{R} y$, so $R$ is total. Now let $x \mathrel{R} y$ and $x \mathrel{R} y'$. From $(y, y) \in R \circ Q$ there is $z$ with $y \mathrel{Q} z$ and $z \mathrel{R} y$. Then $x \mathrel{R} y$ and $y \mathrel{Q} z$ put $(x, z)$ in $Q \circ R = \Delta_X$, so $z = x$ and $y \mathrel{Q} x$. Then $y \mathrel{Q} x$ and $x \mathrel{R} y'$ put $(y, y')$ in $R \circ Q = \Delta_X$, so $y = y'$. So $R$ is single-valued, the graph of a map $f$. The same argument with $R$ and $Q$ exchanged makes $Q$ the graph of a map $g$, and then $g \circ f = \mathrm{id}_X = f \circ g$, so $f$ is a bijection. On a set of two elements there are $2^4 = 16$ relations and $2$ of them are invertible; on a set of three elements, $512$ and $6$.

<!-- unit: kind=false-statement id=grp.order.false-image-of-intersection check=attacked,script -->
**False: "$f(A \cap A') = f(A) \cap f(A')$ for every map $f$ and all subsets $A, A'$."**

*Why it is tempting.* The preimage commutes with intersections, and the image commutes with unions, so the remaining law looks as though it should hold too.

*Witness.* The constant map $f \colon \lbrace 1, 2 \rbrace \to \lbrace 0 \rbrace$ with $A = \lbrace 1 \rbrace$ and $A' = \lbrace 2 \rbrace$: $f(A \cap A') = f(\varnothing) = \varnothing$ while $f(A) \cap f(A') = \lbrace 0 \rbrace$. No witness has a smaller domain or a smaller codomain. The law fails only for a map that is not injective ([[grp.order.image-and-preimage]], statement 3), a map whose domain has at most one point (the empty domain included) is injective, and a map from a non-empty domain needs a non-empty codomain.

*Where the argument fails.* From $y \in f(A)$ and $y \in f(A')$ one gets $y = f(a)$ and $y = f(a')$ with two possibly different points $a \in A$ and $a' \in A'$. To conclude $y \in f(A \cap A')$ one needs $a = a'$, which is injectivity ([[grp.order.image-and-preimage]], statement 3).

<!-- unit: kind=false-statement id=grp.order.false-injective-self-map-is-onto check=attacked -->
**False: "an injective map from a set to itself is surjective, and a surjective one is injective."**

*Why it is tempting.* It is true for finite sets ([[grp.order.finite-injective-iff-surjective]]), and both proofs of that theorem look as if they use only that the domain and codomain are "the same size".

*Witness.* On $\mathbb{Z}$ the map $n \mapsto 2n$ is injective, and it is even an injective homomorphism of the additive group, but $1$ is not a value. For the other half, let $p$ be a prime and let $P$ be the Prüfer $p$-group, the set of fractions $a / p^k$ ($a, k$ whole numbers, $k \ge 0$) taken modulo $1$, under addition ([[grp.zoo.q-and-q-mod-z]]). The map $x \mapsto px$ is a homomorphism. It is surjective, since $a / p^k = p \cdot (a / p^{k+1})$, and it is not injective: its kernel consists of the $p$ elements $0, 1/p, \dots, (p-1)/p$.

*Where the argument fails.* In Proof A of the finite theorem, at the sum $\sum_y |f^{-1}(\lbrace y \rbrace)| = |X|$: with infinitely many terms, "at most one in each term and the total equals the number of terms" forces nothing. In Proof B, at the induction on the size, which has no starting point for an infinite set. Dropping the other hypothesis, equal sizes, also breaks the theorem: the inclusion of $\lbrace 1 \rbrace$ in $\lbrace 1, 2 \rbrace$ is injective and not surjective.

<!-- unit: kind=false-statement id=grp.order.false-injective-has-left-inverse check=attacked -->
**False: "every injective map has a left inverse" (the hypothesis that the domain is non-empty, dropped).**

*Why it is tempting.* The proof of [[grp.order.one-sided-inverses]] seems to use only injectivity.

*Witness.* The empty map $\varnothing \to \lbrace 1 \rbrace$ is injective (there are no two points to compare). A left inverse would be a map $\lbrace 1 \rbrace \to \varnothing$, and there is none, since $1$ would need a value.

*Where the argument fails.* At the choice of a point $x_0 \in X$ to which the values outside the image are sent. Here there is a value outside the image and nowhere to send it.

<!-- unit: kind=false-statement id=grp.order.false-left-inverse-unique check=attacked,script -->
**False: "a left inverse of an injective map is unique."**

*Why it is tempting.* A two-sided inverse is unique, and the proof of that ([[grp.order.one-sided-inverses]], statement 3) looks as if it used only one side.

*Witness.* The inclusion $f \colon \lbrace 1, 2 \rbrace \to \lbrace 1, 2, 3 \rbrace$. A left inverse $g$ must send $1 \mapsto 1$ and $2 \mapsto 2$, and may send $3$ to $1$ or to $2$: two left inverses. No witness has a smaller domain or a smaller codomain. If the domain is empty, a map into it exists only from the empty set, so there is at most one. If the domain has one point, there is only one map into it. A codomain with fewer than three points is finite, so an injective map into it has a finite domain. If the domain is finite with at least two points, an injective map needs at least as many points in the codomain; with exactly as many, the map is a bijection ([[grp.order.finite-injective-iff-surjective]]) and its only left inverse is its inverse, since $g = g \circ (f \circ f^{-1}) = (g \circ f) \circ f^{-1} = f^{-1}$. In general an injective map from a set of $m \ge 1$ elements to a set of $n$ elements has exactly $m^{n-m}$ left inverses (Exercise 8).

*Where the argument fails.* The proof that $g = h$ uses both $g \circ f = \mathrm{id}$ and $f \circ h = \mathrm{id}$. Two left inverses $g, g'$ satisfy only $g \circ f = g' \circ f$, which says they agree on the image of $f$ and nothing about the points outside it.

<!-- unit: kind=false-statement id=grp.order.false-set-of-cycle-lengths check=attacked,script -->
**False: "two permutations in $S_n$ with the same set of cycle lengths are conjugate."**

*Why it is tempting.* Conjugacy in $S_n$ is decided by the cycle lengths ([[grp.permutations.conjugacy-is-cycle-type]]), and in $S_3$ and $S_4$ the set of cycle lengths does decide it.

*Witness.* In $S_5$, $\sigma = (1\,2)$ has cycle lengths $2, 1, 1, 1$ and $\tau = (1\,2)(3\,4)$ has $2, 2, 1$: the same set $\lbrace 1, 2 \rbrace$ and different multisets. They are not conjugate; for instance $\sigma$ is odd and $\tau$ is even, and conjugate permutations have the same sign. No smaller $n$ works: for $n \le 4$ different partitions of $n$ use different sets of parts (for $n = 4$: $\lbrace 4 \rbrace$, $\lbrace 3, 1 \rbrace$, $\lbrace 2 \rbrace$, $\lbrace 2, 1 \rbrace$, $\lbrace 1 \rbrace$), as Exercise 12 shows.

*Where the argument fails.* The conjugating permutation is built by matching the cycles of one with the cycles of the other, one to one and of equal lengths. That needs the same number of cycles of each length, which is the multiset, not the set (Exercise 13).

<!-- unit: kind=false-statement id=grp.order.false-union-of-products check=attacked,script -->
**False: "$(A \times B) \cup (C \times D) = (A \cup C) \times (B \cup D)$."**

*Why it is tempting.* The analogous law with intersections holds: $(A \times B) \cap (C \times D) = (A \cap C) \times (B \cap D)$, because a pair lies in both products iff each coordinate lies in both sets.

*Witness.* $A = B = \lbrace 1 \rbrace$ and $C = D = \lbrace 2 \rbrace$: the left side has the two pairs $(1, 1)$ and $(2, 2)$, the right side has four. In group theory: in a direct product $H \times K$ of non-trivial groups ([[grp.products.direct-product]]), the union of the subgroups $H \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times K$ is not $H \times K$; for $H = K = C_2$ it has $3$ of the $4$ elements, and the subgroup they generate is all of $H \times K$.

*Where the argument fails.* A pair in the right side has its first coordinate in $A$ or in $C$, and its second in $B$ or in $D$, and the two "or"s may be answered differently: the pair $(1, 2)$ has its first coordinate from the first product and its second from the second. The inclusion $\subseteq$ does hold.

<!-- unit: kind=false-statement id=grp.order.false-composite-bijective check=attacked,script -->
**False: "if $g \circ f$ is bijective, then $f$ and $g$ are bijective."**

*Why it is tempting.* A composite of bijections is a bijection, and the converse sounds like the same fact read backwards.

*Witness.* $f \colon \lbrace 1 \rbrace \to \lbrace 1, 2 \rbrace$ the inclusion and $g \colon \lbrace 1, 2 \rbrace \to \lbrace 1 \rbrace$ the constant map. Then $g \circ f = \mathrm{id}_{\lbrace 1 \rbrace}$ is bijective, while $f$ is not surjective and $g$ is not injective.

*Where the argument fails.* What does follow is that $f$ is injective (if $f(x) = f(x')$ then $g(f(x)) = g(f(x'))$, so $x = x'$) and that $g$ is surjective (every $z$ is $g(f(x))$ for some $x$). To get more one would need the middle set $Y$ to be no larger than needed, which nothing forces. If $Y$ is finite and the same size as $X$, then $f$ is a bijection by [[grp.order.finite-injective-iff-surjective]], and then so is $g = (g \circ f) \circ f^{-1}$.

## Exercises

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $t \colon \mathbb{Z}/12 \to \mathbb{Z}/12$ be $t(x) = 3x$ (addition modulo $12$).

(a) Find $t(\mathbb{Z}/12)$, $t^{-1}(\lbrace 0 \rbrace)$, $t^{-1}(\lbrace 3 \rbrace)$ and $t^{-1}(\lbrace 1 \rbrace)$.
(b) Find the image of the subgroup $\lbrace 0, 2, 4, 6, 8, 10 \rbrace$ and the preimage of the subgroup $\lbrace 0, 6 \rbrace$.
(c) For the sign map $S_3 \to \lbrace 1, -1 \rbrace$, find the image of $A_3$, the preimage of $\lbrace -1 \rbrace$, and the image of $\lbrace e, (1\,2) \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace 0, 3, 6, 9 \rbrace$; $\lbrace 0, 4, 8 \rbrace$; $\lbrace 1, 5, 9 \rbrace$; $\varnothing$. (b) $\lbrace 0, 6 \rbrace$; $\lbrace 0, 2, 4, 6, 8, 10 \rbrace$. (c) $\lbrace 1 \rbrace$; the three transpositions; $\lbrace 1, -1 \rbrace$.

(a) The values of $t$ at $0, 1, \dots, 11$ are $0, 3, 6, 9, 0, 3, 6, 9, 0, 3, 6, 9$. So the image is $\lbrace 0, 3, 6, 9 \rbrace$, the fibre over $0$ is $\lbrace 0, 4, 8 \rbrace$ and the fibre over $3$ is $\lbrace 1, 5, 9 \rbrace = 1 + \lbrace 0, 4, 8 \rbrace$. No value is $1$, so its preimage is empty: a preimage needs no inverse and may be empty.

(b) $3 \cdot 2k = 6k$, which is $0$ or $6$ modulo $12$, so the image is $\lbrace 0, 6 \rbrace$. The preimage of $\lbrace 0, 6 \rbrace$ is the union of the fibres over $0$ and over $6$, namely $\lbrace 0, 4, 8 \rbrace \cup \lbrace 2, 6, 10 \rbrace$.

(c) Every element of $A_3$ is even, so the image of $A_3$ is $\lbrace 1 \rbrace$. The odd permutations of $S_3$ are $(1\,2)$, $(1\,3)$ and $(2\,3)$. The identity is even and $(1\,2)$ is odd, so the image of $\lbrace e, (1\,2) \rbrace$ is $\lbrace 1, -1 \rbrace$.

**Techniques.** None from the registry. Each set is read off from the definition of image or preimage and a list of values.

**Where else.** The fibres of $t$ in (a) are cosets of the kernel $\lbrace 0, 4, 8 \rbrace$, as for every homomorphism ([[grp.homs.first-isomorphism]]); compare the squaring map of [[grp.order.eg-images-under-squaring-and-sign]], whose fibres are not.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $s(x) = x^2$ on $\mathbb{Z}/12$ (multiplication of residues). Compute

(a) $s^{-1}(s(\lbrace 2 \rbrace))$ and $s^{-1}(s(\lbrace 1, 2, 3 \rbrace))$;
(b) $s^{-1}(\lbrace 0, 1, 2, 3 \rbrace)$ and $s(s^{-1}(\lbrace 0, 1, 2, 3 \rbrace))$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace 2, 4, 8, 10 \rbrace$; every residue except $0$ and $6$. (b) $\lbrace 0, 1, 5, 6, 7, 11 \rbrace$; $\lbrace 0, 1 \rbrace$.

Use the fibres listed in [[grp.order.eg-images-under-squaring-and-sign]]: over $0$, $\lbrace 0, 6 \rbrace$; over $1$, $\lbrace 1, 5, 7, 11 \rbrace$; over $4$, $\lbrace 2, 4, 8, 10 \rbrace$; over $9$, $\lbrace 3, 9 \rbrace$.

(a) $s(\lbrace 2 \rbrace) = \lbrace 4 \rbrace$, whose preimage is the whole fibre $\lbrace 2, 4, 8, 10 \rbrace$. And $s(\lbrace 1, 2, 3 \rbrace) = \lbrace 1, 4, 9 \rbrace$, whose preimage is the union of three fibres, everything except the fibre $\lbrace 0, 6 \rbrace$ over $0$.

(b) Of $0, 1, 2, 3$ only $0$ and $1$ are values, so the preimage is the union of the fibres over $0$ and $1$. Its image is $\lbrace 0, 1 \rbrace$, which is $\lbrace 0, 1, 2, 3 \rbrace \cap s(\mathbb{Z}/12)$.

In each case $A \subseteq s^{-1}(s(A))$ and $s(s^{-1}(B)) \subseteq B$, with equality failing because $s$ is neither injective nor surjective; Exercise 4 proves this in general.

**Techniques.** None from the registry. The answers are unions of fibres, read from the table of values.

**Where else.** $s^{-1}(s(A))$ is the union of the fibres that meet $A$; for a homomorphism and a subgroup this union is computed in Exercise 5. The set $s(s^{-1}(B)) = B \cap \operatorname{im} s$ reappears in [[grp.order.maps-induced-on-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing condition, with its reason, in this proof that preimage commutes with complement, for $f \colon X \to Y$ and $B \subseteq Y$.

> For $x \in X$: $x \in f^{-1}(Y \setminus B) \iff f(x) \in Y \setminus B \iff \underline{\qquad} \iff x \notin f^{-1}(B) \iff x \in X \setminus f^{-1}(B)$.

<details>
<summary>Solution</summary>

**Answer.** $f(x) \notin B$.

The step before it is the definition of the complement $Y \setminus B$, applied to the element $f(x)$ of $Y$. The step after it is the definition of $f^{-1}(B)$, negated: $x \in f^{-1}(B)$ means $f(x) \in B$, so $x \notin f^{-1}(B)$ means $f(x) \notin B$. The last step is the definition of the complement in $X$.

Note that the argument needs $f(x)$ to be defined for every $x$, and to be one element of $Y$. For a relation that is not total, or not single-valued, "the preimage" can be defined in more than one way and this law can fail.

**Techniques.** None from the registry. Each step unpacks one definition at the single element $x$; the lesson calls this move "chase one element" and proposes it as a technique.

**Where else.** The same one-element chain proves the other two preimage laws in [[grp.order.image-and-preimage.proof-chase-one-element]], and the criterion for a relation to be a map in Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $f \colon X \to Y$.

(a) Show that $A \subseteq f^{-1}(f(A))$ for every $A \subseteq X$, with equality for every $A$ if and only if $f$ is injective.
(b) Show that $f(f^{-1}(B)) = B \cap f(X)$ for every $B \subseteq Y$, and deduce that $f(f^{-1}(B)) = B$ for every $B$ if and only if $f$ is surjective.
(c) Show that $f(X \setminus A) = Y \setminus f(A)$ for every $A \subseteq X$ if and only if $f$ is bijective.

<details>
<summary>Solution</summary>

(a) If $a \in A$ then $f(a) \in f(A)$, so $a \in f^{-1}(f(A))$. Suppose $f$ is injective and $x \in f^{-1}(f(A))$: then $f(x) = f(a)$ for some $a \in A$, so $x = a \in A$. Suppose $f$ is not injective, $f(x) = f(x')$ with $x \ne x'$: for $A = \lbrace x \rbrace$, the set $f^{-1}(f(A))$ contains $x'$, which is not in $A$.

(b) If $y \in f(f^{-1}(B))$ then $y = f(x)$ with $f(x) \in B$, so $y \in B \cap f(X)$. If $y \in B \cap f(X)$, say $y = f(x)$, then $x \in f^{-1}(B)$ because $f(x) = y \in B$, so $y \in f(f^{-1}(B))$. If $f$ is surjective, $B \cap f(X) = B$. If not, pick $y \notin f(X)$; for $B = \lbrace y \rbrace$, $f(f^{-1}(B)) = \varnothing \ne B$.

(c) Suppose $f$ is bijective. If $y \in f(X \setminus A)$, say $y = f(x)$ with $x \notin A$, then $y \notin f(A)$: otherwise $y = f(a)$ with $a \in A$, and injectivity would give $x = a \in A$. If $y \notin f(A)$, then by surjectivity $y = f(x)$ for some $x$, and $x \notin A$ since $y \notin f(A)$; so $y \in f(X \setminus A)$.

Conversely suppose the law holds for every $A$. With $A = \varnothing$ it reads $f(X) = Y$, so $f$ is surjective. With $A = \lbrace x \rbrace$ it reads $f(X \setminus \lbrace x \rbrace) = Y \setminus \lbrace f(x) \rbrace$, so no $x' \ne x$ has $f(x') = f(x)$; as $x$ was arbitrary, $f$ is injective. $\blacksquare$

**Techniques.** None from the registry. Each inclusion is proved by following one element through the definitions, and each converse by a test set with at most one element.

**Where else.** The test sets $\varnothing$ and singletons also settle statement 3 of [[grp.order.image-and-preimage]]. Part (a) for a homomorphism is Exercise 5, where the union of fibres meeting $H$ is $H \ker f$.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $f \colon G \to K$ be a homomorphism of groups and $H$ a subgroup of $G$.

(a) Show that $f^{-1}(f(H)) = H \ker f$, the set of products $hk$ with $h \in H$ and $k \in \ker f$.
(b) Deduce that $f^{-1}(f(H)) = H$ if and only if $\ker f \subseteq H$.
(c) For a subgroup $L$ of $K$, show that $f(f^{-1}(L)) = L \cap f(G)$.

<details>
<summary>Solution</summary>

(a) Let $g \in G$. Then $g \in f^{-1}(f(H))$ iff $f(g) = f(h)$ for some $h \in H$. For fixed $h$, $f(g) = f(h)$ iff $f(h)^{-1} f(g) = e$ iff $f(h^{-1} g) = e$ (as $f$ is a homomorphism, $f(h)^{-1} = f(h^{-1})$ and $f(h^{-1})f(g) = f(h^{-1}g)$) iff $h^{-1} g \in \ker f$ iff $g \in h \ker f$. So $f^{-1}(f(H))$ is the union of the cosets $h \ker f$ over $h \in H$, which is $H \ker f$.

(b) If $\ker f \subseteq H$ then $hk \in H$ for $h \in H$, $k \in \ker f$, because $H$ is closed under products; so $H \ker f \subseteq H$, and $H = He \subseteq H \ker f$. Conversely, if $H \ker f = H$ then $\ker f = e \ker f \subseteq H \ker f = H$.

(c) This is Exercise 4(b) with $B = L$; nothing about groups is needed. $\blacksquare$

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** That the fibres of a homomorphism are the cosets of its kernel is the heart of [[grp.homs.first-isomorphism]]. Part (b) is the step that makes the correspondence theorem a bijection between subgroups of $G$ containing $\ker f$ and subgroups of the image ([[grp.homs.correspondence]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $X$ have $3$ elements and $Y$ have $4$.

(a) How many maps $X \to Y$ are there, how many are injective, and how many are bijective?
(b) How many maps $Y \to X$ are there, and how many are surjective?
(c) For a set $S$ with $n$ elements, how many relations on $S$ are there? How many are reflexive, how many symmetric, how many both, and how many antisymmetric? Give the numbers for $n = 3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $64$, $24$, $0$. (b) $81$, $36$. (c) $2^{n^2}$, $2^{n^2 - n}$, $2^{n(n+1)/2}$, $2^{n(n-1)/2}$, $2^n \cdot 3^{n(n-1)/2}$; for $n = 3$: $512$, $64$, $64$, $8$, $216$.

(a) A map is fixed by its three values, each chosen from $4$: $4^3 = 64$. For an injective map the first value has $4$ choices, the second $3$ (not the first), the third $2$: $24$. No map from $3$ points onto $4$ points exists, so none is bijective.

(b) $3^4 = 81$ maps. Count those missing a given point of $X$: $2^4 = 16$, and those missing two given points: $1$. By inclusion and exclusion over the three points of $X$, the maps missing at least one point number $3 \cdot 16 - 3 \cdot 1 + 0 = 45$, so $81 - 45 = 36$ are surjective. Check: a surjection from $4$ points onto $3$ has fibre sizes $2, 1, 1$; choose the point with fibre of size $2$ ($3$ ways), the two points in it ($6$ ways), and match the other two points to the other two values ($2$ ways): $36$.

(c) A relation is any subset of the $n^2$ pairs. Reflexive: the $n$ diagonal pairs are forced in, the other $n^2 - n$ are free. Symmetric: the pairs $(a, b)$ and $(b, a)$ with $a \ne b$ must be taken together, so the free choices are the $n$ diagonal pairs and the $n(n-1)/2$ unordered pairs $\lbrace a, b \rbrace$: $n + n(n-1)/2 = n(n+1)/2$. Both: only the $n(n-1)/2$ unordered pairs are free. Antisymmetric: each diagonal pair is free ($2^n$), and for each unordered pair $\lbrace a, b \rbrace$ with $a \ne b$ there are $3$ allowed options: neither pair, $(a, b)$ only, $(b, a)$ only.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** The count of injections from a set of $k$ points to a set of $n$ points, $n(n-1)\cdots(n-k+1)$, is the count of ordered $k$-tuples of distinct points, and its case $k = n$ gives $|S_n| = n!$ ([[grp.permutations.order-of-sn]]), and the same successive choices give [[grp.linear.order-of-gl]]. Counting the equivalence relations, which are not a product of independent choices, needs [[grp.order.equivalence-and-partition]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.07 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 7.** (a) List the multisets of size $3$ on a set with two elements $a, b$.
(b) How many multisets of size $4$ are there on a set with three elements?
(c) List the cycle types of the elements of $S_5$, as multisets, with the number of permutations of each type.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace\!\lbrace a, a, a \rbrace\!\rbrace$, $\lbrace\!\lbrace a, a, b \rbrace\!\rbrace$, $\lbrace\!\lbrace a, b, b \rbrace\!\rbrace$, $\lbrace\!\lbrace b, b, b \rbrace\!\rbrace$. (b) $15$. (c) $\lbrace\!\lbrace 1,1,1,1,1 \rbrace\!\rbrace$: $1$; $\lbrace\!\lbrace 2,1,1,1 \rbrace\!\rbrace$: $10$; $\lbrace\!\lbrace 2,2,1 \rbrace\!\rbrace$: $15$; $\lbrace\!\lbrace 3,1,1 \rbrace\!\rbrace$: $20$; $\lbrace\!\lbrace 3,2 \rbrace\!\rbrace$: $20$; $\lbrace\!\lbrace 4,1 \rbrace\!\rbrace$: $30$; $\lbrace\!\lbrace 5 \rbrace\!\rbrace$: $24$.

(a) A multiset of size $3$ on $\lbrace a, b \rbrace$ is fixed by the multiplicity of $a$, which is $3$, $2$, $1$ or $0$. That gives four, as $\binom{3 + 2 - 1}{3} = 4$ predicts.

(b) $\binom{4 + 3 - 1}{4} = \binom{6}{4} = 15$, by [[grp.order.multiset-as-orbit]].

(c) The cycle types are the partitions of $5$, seven in all. The counts: a transposition is fixed by its two points, $\binom{5}{2} = 10$. A product of two disjoint transpositions: choose the fixed point ($5$ ways) and split the other four into two pairs ($3$ ways), $15$. A $3$-cycle: choose its three points ($10$ ways) and one of the $2$ cyclic orders, $20$; a $3$-cycle times a disjoint transposition is fixed by its $3$-cycle, $20$. A $4$-cycle: choose the fixed point ($5$) and one of the $3! = 6$ cyclic orders of the other four, $30$. A $5$-cycle: $4! = 24$ cyclic orders. These agree with $n!$ divided by $\prod_i i^{m_i} m_i!$ ([[grp.permutations.count-by-cycle-type]]), and they add up to $120$.

**Techniques.** [[tech.count-by-successive-choices]], for the counts in (c).

**Where else.** The class sizes in (c) are the conjugacy classes of $S_5$ ([[grp.permutations.conjugacy-is-cycle-type]]), and adding them as here is the class equation of $S_5$ ([[grp.actions.class-equation]]). Each multiset in (a), written with all its $a$'s before all its $b$'s, is in the sorted form of [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]] for the order $a < b$.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** (a) Let $f \colon \lbrace 1, 2 \rbrace \to \lbrace a, b, c \rbrace$ send $1 \mapsto a$, $2 \mapsto b$. List its left inverses and its right inverses.
(b) Let $g \colon \lbrace 1, 2, 3, 4 \rbrace \to \lbrace a, b \rbrace$ send $1, 2, 3 \mapsto a$ and $4 \mapsto b$. List its left inverses and its right inverses.
(c) In general, how many left inverses has an injective map from a set of $m \ge 1$ elements to a set of $n$ elements? How many right inverses has a surjective map between finite sets?

<details>
<summary>Solution</summary>

**Answer.** (a) Two left inverses, $a \mapsto 1, b \mapsto 2$ and $c \mapsto 1$ or $c \mapsto 2$; no right inverse. (b) No left inverse; three right inverses, $a \mapsto 1, 2$ or $3$ and $b \mapsto 4$. (c) $m^{n-m}$; the product of the sizes of the fibres.

(a) A left inverse $k$ must satisfy $k(a) = 1$ and $k(b) = 2$, and $k(c)$ is free in $\lbrace 1, 2 \rbrace$. A right inverse would make $f$ surjective, and $c$ is not a value.

(b) A left inverse would make $g$ injective, and $g(1) = g(2)$. A right inverse $h$ must send $a$ into the fibre $\lbrace 1, 2, 3 \rbrace$ and $b$ into the fibre $\lbrace 4 \rbrace$: $3 \cdot 1 = 3$ choices.

(c) For injective $f \colon X \to Y$, a left inverse is forced on the $m$ points of $f(X)$ and free on the other $n - m$ points, each sent to any of $m$ points: $m^{n - m}$. For surjective $f$, a right inverse sends each $y$ into its fibre, independently: $\prod_{y} |f^{-1}(\lbrace y \rbrace)|$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** A right inverse of the projection onto a quotient set picks one element in each class, that is a transversal ([[grp.order.transversal]]); for the cosets of a subgroup these are the transversals of [[grp.cosets.transversal]]. Counting them as a product of class sizes gives $|H|^{[G:H]}$ transversals for a subgroup $H$ of finite index in a finite group.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $f \colon X \to Y$.

(a) Show that $f$ is injective if and only if, for every set $W$ and all maps $u, v \colon W \to X$, $f \circ u = f \circ v$ implies $u = v$.
(b) Show that $f$ is surjective if and only if, for every set $Z$ and all maps $u, v \colon Y \to Z$, $u \circ f = v \circ f$ implies $u = v$.

<details>
<summary>Solution</summary>

(a) Suppose $f$ is injective and $f \circ u = f \circ v$. For each $w \in W$, $f(u(w)) = f(v(w))$, so $u(w) = v(w)$. Conversely suppose the cancellation holds and $f(x) = f(x')$. Let $W$ have one point $w$, and let $u(w) = x$, $v(w) = x'$. Then $f \circ u = f \circ v$, so $u = v$, that is $x = x'$.

(b) Suppose $f$ is surjective and $u \circ f = v \circ f$. Each $y \in Y$ is $f(x)$ for some $x$, so $u(y) = u(f(x)) = v(f(x)) = v(y)$. Conversely suppose $f$ is not surjective, and $y_0 \in Y$ is not a value. Let $Z = \lbrace 0, 1 \rbrace$, let $u$ be constant with value $0$, and let $v(y) = 1$ if $y = y_0$ and $0$ otherwise. Then $u(f(x)) = 0 = v(f(x))$ for every $x$, since $f(x) \ne y_0$, but $u(y_0) \ne v(y_0)$. So the cancellation fails. $\blacksquare$

The test objects are as small as possible: a one-point set in (a), a two-point set in (b).

**Techniques.** None from the registry. Each direction applies the definition at one element; each converse is a test with the smallest possible auxiliary set.

**Where else.** If $f$ has a left inverse $g$, cancellation in (a) is immediate, $u = g \circ f \circ u = g \circ f \circ v = v$, and dually in (b) with a right inverse: this is the route through [[grp.order.one-sided-inverses]]. For homomorphisms of groups the analogous cancellation properties also characterise injective and surjective homomorphisms, but for surjectivity the test objects must be groups, and the proof is harder.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.10 form=true-false marking=rule level=2 check=attacked -->
**Exercise 10.** Let $f \colon X \to Y$ and $g \colon Y \to Z$. True or false? Give a proof or a witness.

(a) If $g \circ f$ is injective then $f$ is injective.
(b) If $g \circ f$ is injective then $g$ is injective.
(c) If $g \circ f$ is surjective then $g$ is surjective.
(d) If $g \circ f$ is surjective then $f$ is surjective.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) If $f(x) = f(x')$ then $g(f(x)) = g(f(x'))$, and injectivity of $g \circ f$ gives $x = x'$.

(c) Each $z \in Z$ is $g(f(x))$ for some $x$, so it is $g(y)$ with $y = f(x)$.

(b) and (d): one witness serves both. Let $f \colon \lbrace 1 \rbrace \to \lbrace 1, 2 \rbrace$ be the inclusion and $g \colon \lbrace 1, 2 \rbrace \to \lbrace 1 \rbrace$ the constant map. Then $g \circ f$ is the identity of $\lbrace 1 \rbrace$, injective and surjective, while $g$ is not injective and $f$ is not surjective.

So: the first map of an injective composite is injective, and the last map of a surjective composite is surjective; nothing more follows.

For finite sets, a witness to (b) needs $|Y| > |X|$ and a witness to (d) needs $|Y| > |Z|$, so one witness for both needs both. For (b): $f$ is injective by (a), so $|X| \le |Y|$; if $|X| = |Y|$ then $f$ is a bijection ([[grp.order.finite-injective-iff-surjective]]) and $g = (g \circ f) \circ f^{-1}$ is injective. For (d): $g$ is surjective by (c), so $|Y| \ge |Z|$; if $|Y| = |Z|$ then $g$ is a bijection and $f = g^{-1} \circ (g \circ f)$ is surjective. For infinite sets no size condition is needed: on the set $\mathbb{N}$ of whole numbers $n \ge 0$, let $f(n) = n + 1$, and let $g(0) = 0$ and $g(n) = n - 1$ for $n \ge 1$. Then $g(f(n)) = n$ for every $n$, so $g \circ f$ is the identity, while $0$ is not a value of $f$ and $g(0) = g(1)$.

**Techniques.** [[tech.compare-sizes-to-force-equality]], in the remark on sizes: between finite sets of one size an injective map, or a surjective one, is a bijection. Otherwise (a) and (c) apply the definitions to one element, and (b) and (d) are settled by a witness.

**Where else.** This is [[grp.order.false-composite-bijective]] taken apart. For homomorphisms: if $\psi \circ \varphi$ is an isomorphism of groups, then $\varphi$ is injective and $\psi$ is surjective, and the image of $\varphi$ is a complement to the normal subgroup $\ker \psi$, which is the subject of [[grp.products.split-iff-section]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** (a) Let $S$ be a finite non-empty set with an associative operation such that $ab = ac$ implies $b = c$ and $ba = ca$ implies $b = c$, for all $a, b, c \in S$. Prove that $S$ is a group.
(b) Prove that an injective homomorphism from a finite group to itself is an automorphism.
(c) Does each statement still hold when the word "finite" is removed? Justify your answer, and if a statement fails, say at which step of your proof it fails.

<details>
<summary>Solution</summary>

(a) For $a \in S$ let $\lambda_a(x) = ax$ and $\rho_a(x) = xa$. By the cancellation laws both are injective maps from the finite set $S$ to itself, so both are surjective ([[grp.order.finite-injective-iff-surjective]]).

*An identity.* Fix $a \in S$. As $\lambda_a$ is onto, there is $e$ with $ae = a$. For any $b$, as $\rho_a$ is onto, $b = ya$ for some $y$, and then $be = yae = ya = b$. So $e$ is a right identity. In particular $ee = e$. For any $b$, $e(eb) = (ee)b = eb$, and cancelling $e$ on the left of $e(eb) = e b$ gives $eb = b$. So $e$ is a two-sided identity.

*Inverses.* For $b \in S$, as $\lambda_b$ is onto there is $b'$ with $bb' = e$, and as $\rho_b$ is onto there is $b''$ with $b''b = e$. Then $b'' = b''e = b''(bb') = (b''b)b' = eb' = b'$, so $b'$ is a two-sided inverse. With associativity, $S$ is a group.

(b) Let $f \colon G \to G$ be an injective homomorphism of a finite group. By [[grp.order.finite-injective-iff-surjective]] it is a bijection. Its inverse is a homomorphism: for $x, y \in G$, $f(f^{-1}(x) f^{-1}(y)) = x y = f(f^{-1}(xy))$, and $f$ is injective, so $f^{-1}(x) f^{-1}(y) = f^{-1}(xy)$. So $f$ is an automorphism.

(c) Neither statement holds without finiteness. For (a): the positive whole numbers under addition satisfy both cancellation laws and have no identity. The map $\lambda_1(x) = 1 + x$ is injective and misses $1$, so the step "$\lambda_a$ is injective, hence onto" fails, and with it the existence of $e$ with $1 + e = 1$. For (b): $n \mapsto 2n$ on $\mathbb{Z}$ is an injective homomorphism and not onto; the step "injective, hence a bijection" fails. In both examples the only step that uses finiteness is the passage from injective to surjective, and it is exactly the step that breaks.

**Techniques.** [[tech.compare-sizes-to-force-equality]], [[tech.test-against-infinite-groups]].

**Where else.** Part (a) is [[grp.foundations.finite-cancellative-semigroup]], and (c) is [[grp.foundations.false-cancellative-semigroup-is-group]]. The same passage from injective to surjective proves that a finite integral domain is a field, and in [[grp.foundations.finite-subgroup-test]] it shows that a non-empty finite subset closed under products is a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** Find the least $n$ for which $S_n$ contains two permutations that have the same set of cycle lengths but are not conjugate, and give such a pair. Show that no smaller $n$ works.

<details>
<summary>Solution</summary>

**Answer.** $n = 5$. A pair is correct exactly when one permutation has cycle type $\lbrace\!\lbrace 2, 1, 1, 1 \rbrace\!\rbrace$ and the other $\lbrace\!\lbrace 2, 2, 1 \rbrace\!\rbrace$, for instance $(1\,2)$ and $(1\,2)(3\,4)$: these are the only two cycle types in $S_5$ with the same set of parts.

Two permutations of $S_n$ are conjugate exactly when they have the same cycle type, the multiset of their cycle lengths ([[grp.permutations.conjugacy-is-cycle-type]]). So the question asks for the least $n$ with two different partitions of $n$ that use the same set of parts.

*No $n \le 4$.* List the partitions with their sets of parts. $n = 1$: $1$ ($\lbrace 1 \rbrace$). $n = 2$: $2$; $1 + 1$. $n = 3$: $3$; $2 + 1$; $1 + 1 + 1$. $n = 4$: $4$; $3 + 1$; $2 + 2$; $2 + 1 + 1$; $1 + 1 + 1 + 1$, with sets $\lbrace 4 \rbrace$, $\lbrace 1, 3 \rbrace$, $\lbrace 2 \rbrace$, $\lbrace 1, 2 \rbrace$, $\lbrace 1 \rbrace$. In each case the sets are pairwise different.

*$n = 5$.* The seven partitions $5$; $4 + 1$; $3 + 2$; $3 + 1 + 1$; $2 + 2 + 1$; $2 + 1 + 1 + 1$; $1 + 1 + 1 + 1 + 1$ have the sets of parts $\lbrace 5 \rbrace$, $\lbrace 1, 4 \rbrace$, $\lbrace 2, 3 \rbrace$, $\lbrace 1, 3 \rbrace$, $\lbrace 1, 2 \rbrace$, $\lbrace 1, 2 \rbrace$, $\lbrace 1 \rbrace$. Only $2 + 2 + 1$ and $2 + 1 + 1 + 1$ share their set, $\lbrace 1, 2 \rbrace$. Any permutation of the one type and any of the other have the same set of cycle lengths and different cycle types, so they are not conjugate; $(1\,2)$ and $(1\,2)(3\,4)$ are one such pair.

**Techniques.** None from the registry. The search is a direct listing of partitions, after the question has been translated by the theorem on conjugacy in $S_n$.

**Where else.** This is the witness of [[grp.order.false-set-of-cycle-lengths]]. The same pair generates two subgroups of order $2$ that are isomorphic and not conjugate in $S_5$ ([[grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.13 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 13.** The following argument claims that two permutations $\sigma, \tau \in S_n$ with the same set of cycle lengths are conjugate. Exactly one step is wrong. Which, and why?

> (1) Write $\sigma$ and $\tau$ as products of disjoint cycles, fixed points included as cycles of length $1$; the cycles of each partition $[n]$.
> (2) For any $\rho \in S_n$ and any cycle, $\rho\,(a_1\,a_2\,\dots\,a_k)\,\rho^{-1} = (\rho(a_1)\,\rho(a_2)\,\dots\,\rho(a_k))$.
> (3) Since $\sigma$ and $\tau$ have the same set of cycle lengths, the cycles of $\sigma$ can be paired one to one with the cycles of $\tau$ so that paired cycles have the same length.
> (4) Define $\rho$ by sending the entries of each cycle of $\sigma$, in order, to the entries of the paired cycle of $\tau$.
> (5) Since the cycles of $\sigma$ partition $[n]$ and so do the cycles of $\tau$, $\rho$ is a bijection of $[n]$.
> (6) By (2), applied to each cycle, $\rho \sigma \rho^{-1} = \tau$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

A one-to-one pairing of the cycles that respects lengths exists exactly when, for each length, $\sigma$ and $\tau$ have the same number of cycles of that length: when their multisets of cycle lengths agree. Equal sets of lengths do not give that. For $\sigma = (1\,2)$ and $\tau = (1\,2)(3\,4)$ in $S_5$ the sets are both $\lbrace 1, 2 \rbrace$, but $\sigma$ has one cycle of length $2$ and three of length $1$, and $\tau$ has two of length $2$ and one of length $1$; no pairing exists, and indeed the two are not conjugate.

The other steps are sound. With "same set" replaced by "same multiset" in (3), the argument is a correct proof of the direction "same cycle type implies conjugate" of [[grp.permutations.conjugacy-is-cycle-type]]; step (2) is the computation that makes it work.

**Techniques.** None from the registry. Each step is tested against what its hypothesis supplies; step (3) asks for a multiset and is given a set.

**Where else.** The pairing in step (3), done correctly, is the construction in [[grp.order.multiset-as-orbit.proof-match-the-fibres]]: equal multiplicities give a bijection block by block. The same slip, replacing a multiset by its support, is [[grp.order.false-set-of-cycle-lengths]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.14 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 14.** Let $f \colon X \to Y$ have a left inverse $g$ and a right inverse $h$. Some of the lines below, put in the right order, form one chain of equalities from $g$ to $h$ proving $g = h$, in which each line starts with the expression that the line before it ends with. Two lines do not belong. Give the order and name the lines that do not belong.

- **A.** $(g \circ f) \circ h = \mathrm{id}_X \circ h$, since $g$ is a left inverse of $f$.
- **B.** $g = g \circ \mathrm{id}_Y$, since composing with an identity map changes nothing.
- **C.** $g \circ (f \circ h) = (g \circ f) \circ h$, since composition of maps is associative.
- **D.** $f \circ g = \mathrm{id}_Y$, since $g$ is a left inverse of $f$.
- **E.** $\mathrm{id}_X \circ h = h$. So $g = h$.
- **F.** $g \circ \mathrm{id}_Y = g \circ (f \circ h)$, since $h$ is a right inverse of $f$.
- **G.** Since $f$ is injective, its left inverse is unique, so $g$ is determined by $f$.

<details>
<summary>Solution</summary>

**Answer.** B, F, C, A, E. Lines D and G do not belong.

The chain is $g = g \circ \mathrm{id}_Y = g \circ (f \circ h) = (g \circ f) \circ h = \mathrm{id}_X \circ h = h$. B starts from $g$; each of F, C, A and E starts from the expression the line before it ends with, so the order is forced.

Lines D and G do not belong because their stated reasons do not justify them. D's reason, that $g$ is a left inverse, gives $g \circ f = \mathrm{id}_X$ and not $f \circ g = \mathrm{id}_Y$: for the inclusion $f$ of $\lbrace 1, 2 \rbrace$ in $\lbrace 1, 2, 3 \rbrace$, which has left inverses and no right inverse, no map $g$ makes $f \circ g$ the identity, since $f \circ g$ never takes the value $3$. G's reason, that $f$ is injective, does not make a left inverse unique ([[grp.order.false-left-inverse-unique]]). Under this exercise's hypotheses both conclusions do hold, but not for the reason each line gives: D needs both hypotheses, and the uniqueness in G needs only the right inverse, that is, surjectivity, and not injectivity. For D: $f \circ g = (f \circ g) \circ (f \circ h) = f \circ (g \circ f) \circ h = f \circ h = \mathrm{id}_Y$. For G: $f$ has the right inverse $h$, so it is surjective, and two left inverses $g, g'$ satisfy $g \circ f = \mathrm{id}_X = g' \circ f$, so $g = g'$ by Exercise 9(b); the left inverse $g$ is used only to know that there is one. The chain needs neither line; it uses one hypothesis on each side of $f$.

**Techniques.** [[tech.evaluate-a-product-two-ways]].

**Where else.** The same chain, with group elements in place of maps, shows that a left inverse and a right inverse of an element of a monoid are equal, and hence that inverses in a group are unique ([[grp.foundations.inverse-in-monoid-unique]]). A shorter chain of the same kind, $e = e e' = e'$ for identities $e$ and $e'$, proves that an identity element is unique ([[grp.foundations.identity-unique]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.15 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 15.** Let $R$ and $Q$ be relations on a set $S$.

(a) Is $(Q \circ R)^{-1} = R^{-1} \circ Q^{-1}$ for all relations $R, Q$ on every set $S$? Is $(Q \circ R)^{-1} = Q^{-1} \circ R^{-1}$?
(b) For each of the properties reflexive, symmetric, antisymmetric and transitive, decide whether it passes, whenever $R$ and $Q$ have it, to $R^{-1}$, to $R \cap Q$, to $R \cup Q$ and to $Q \circ R$. Give a proof for each "yes" and a witness for each "no".

<details>
<summary>Solution</summary>

**Answer.** (a) The first always holds; the second does not. (b) Converse and intersection: all four pass. Union: reflexive and symmetric pass, antisymmetric and transitive do not. Composite: reflexive passes, symmetric, antisymmetric and transitive do not.

(a) $(z, x) \in (Q \circ R)^{-1}$ iff $(x, z) \in Q \circ R$ iff there is $y$ with $x \mathrel{R} y$ and $y \mathrel{Q} z$ iff there is $y$ with $z \mathrel{Q^{-1}} y$ and $y \mathrel{R^{-1}} x$ iff $(z, x) \in R^{-1} \circ Q^{-1}$. The second equation fails: on $S = \lbrace 1, 2, 3 \rbrace$ let $R = \lbrace (1, 2) \rbrace$ and $Q = \lbrace (2, 3) \rbrace$. Then $Q \circ R = \lbrace (1, 3) \rbrace$ and $(Q \circ R)^{-1} = \lbrace (3, 1) \rbrace$, while $Q^{-1} \circ R^{-1}$, which applies $R^{-1} = \lbrace (2, 1) \rbrace$ first and then $Q^{-1} = \lbrace (3, 2) \rbrace$, is empty, because no pair of $Q^{-1}$ starts at $1$.

(b) *Converse.* Each property is a condition that reads the same when every pair is reversed: reflexivity concerns the pairs $(a, a)$, which reversal fixes; "$a \mathrel{R} b$ implies $b \mathrel{R} a$" and "both imply $a = b$" are unchanged by exchanging the roles of $a$ and $b$; and $c \mathrel{R^{-1}} b$, $b \mathrel{R^{-1}} a$ means $a \mathrel{R} b \mathrel{R} c$, which gives $a \mathrel{R} c$, that is $c \mathrel{R^{-1}} a$.

*Intersection.* Reflexive and symmetric: each condition holds in $R$ and in $Q$, so in both. Antisymmetric: a subset of an antisymmetric relation is antisymmetric, and $R \cap Q \subseteq R$. Transitive: if $a \mathrel{(R \cap Q)} b$ and $b \mathrel{(R \cap Q)} c$, transitivity of each gives $a \mathrel{R} c$ and $a \mathrel{Q} c$.

*Union.* Reflexive: $\Delta_S \subseteq R \subseteq R \cup Q$. Symmetric: a pair in $R \cup Q$ lies in one of them, and so does its reverse. Antisymmetric fails: on $\lbrace 1, 2 \rbrace$, $R = \lbrace (1,2) \rbrace$ and $Q = \lbrace (2,1) \rbrace$ are antisymmetric and their union is not. Transitive fails: $R = \lbrace (1,2) \rbrace$ and $Q = \lbrace (2,3) \rbrace$ are transitive (there are no two pairs to chain) and their union lacks $(1, 3)$.

*Composite.* Reflexive: $a \mathrel{R} a \mathrel{Q} a$. Symmetric fails: $R = \lbrace (1,2), (2,1) \rbrace$ and $Q = \lbrace (2,3), (3,2) \rbrace$ are symmetric, and $Q \circ R = \lbrace (1, 3) \rbrace$ is not. Antisymmetric fails: $R = \lbrace (1,3), (2,4) \rbrace$ and $Q = \lbrace (3,2), (4,1) \rbrace$ are antisymmetric, and $Q \circ R = \lbrace (1, 2), (2, 1) \rbrace$ is not. Transitive fails: $R = \lbrace (1,2), (3,4) \rbrace$ and $Q = \lbrace (2,3), (4,5) \rbrace$ are transitive, and $Q \circ R = \lbrace (1,3), (3,5) \rbrace$ lacks $(1, 5)$.

**Techniques.** None from the registry. Each "yes" is checked on one or two pairs at a time; each "no" is a witness with at most five points.

**Where else.** Because transitivity does not pass to unions, the equivalence relation generated by a relation is built from below by chains, not by a union ([[grp.order.generated-equivalence]]). The argument for intersections works unchanged for the intersection of any non-empty family of relations, and that is why the equivalence relations containing a given relation (a non-empty family, as $S \times S$ is one of them) have a least member, their intersection, as in [[grp.order.intersection-structure]]. For subgroups $H, K$ of a group, the composite of the relations "$x^{-1}y \in H$" and "$x^{-1}y \in K$" is "$x^{-1}y \in HK$", which is an equivalence relation exactly when $HK$ is a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $R$ be a relation from $X$ to $Y$. Prove that $R$ is the graph of a map $X \to Y$ if and only if $\Delta_X \subseteq R^{-1} \circ R$ and $R \circ R^{-1} \subseteq \Delta_Y$.

<details>
<summary>Solution</summary>

Both conditions are statements about pairs, and each matches one half of the definition of a map.

*The first condition is totality.* $R^{-1} \circ R$ is a relation on $X$: $(x, x') \in R^{-1} \circ R$ iff there is $y$ with $x \mathrel{R} y$ and $y \mathrel{R^{-1}} x'$, that is $x' \mathrel{R} y$. So $(x, x) \in R^{-1} \circ R$ iff there is $y$ with $x \mathrel{R} y$. Hence $\Delta_X \subseteq R^{-1} \circ R$ iff every $x$ is related to at least one $y$: $R$ is total.

*The second condition is single-valuedness.* $R \circ R^{-1}$ is a relation on $Y$: $(y, y') \in R \circ R^{-1}$ iff there is $x$ with $y \mathrel{R^{-1}} x$ and $x \mathrel{R} y'$, that is $x \mathrel{R} y$ and $x \mathrel{R} y'$. So $R \circ R^{-1} \subseteq \Delta_Y$ iff, whenever one $x$ is related to $y$ and to $y'$, $y = y'$: $R$ is single-valued.

A total single-valued relation is the graph of a map ([[grp.order.binary-relation]]). $\blacksquare$

The two conditions read: "$R$ followed by its converse gets back at least to where it started" and "the converse followed by $R$ gets back at most to where it started". For a map $f$, $R^{-1} \circ R$ is the relation "same value under $f$" on $X$, and $R \circ R^{-1}$ is the identity relation on the image $f(X)$.

**Techniques.** None from the registry. Each condition is unpacked at one pair of points; the lesson calls this move "chase one element" and proposes it as a technique.

**Where else.** The relation $R^{-1} \circ R$ for the graph of a map is its kernel, the equivalence relation "same value" ([[grp.order.kernel-of-a-map]]). A relation from a group $G$ to a group $K$ that is a subgroup of $G \times K$ and satisfies the two conditions is the graph of a homomorphism, since $(x, f(x))(y, f(y)) = (xy, f(x)f(y))$ must lie in it; the subgroups of $G \times K$ in general are described by [[grp.products.goursat]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.17 form=prove marking=judged level=2 check=attacked -->
**Exercise 17.** Let $X$ be a set and $\mathcal{P}(X)$ its power set. For $A, B \subseteq X$ let $A \mathbin{\triangle} B = (A \setminus B) \cup (B \setminus A)$.

(a) If $X$ has $n$ elements, show that $\mathcal{P}(X)$ has $2^n$.
(b) Show that $\mathcal{P}(X)$ is an abelian group under $\triangle$ in which every element is its own inverse.
(c) Show that no map $X \to \mathcal{P}(X)$ is surjective.

<details>
<summary>Solution</summary>

(a) Send $A$ to its indicator map $\chi_A \colon X \to \lbrace 0, 1 \rbrace$, with $\chi_A(x) = 1$ iff $x \in A$. A subset is determined by its indicator, and every map $X \to \lbrace 0, 1 \rbrace$ is the indicator of the set of points where it takes the value $1$. So $\mathcal{P}(X)$ is in bijection with $\lbrace 0, 1 \rbrace^X$, which has $2^n$ elements: each of the $n$ points is in or out.

(b) A point lies in $A \mathbin{\triangle} B$ iff it lies in exactly one of $A$ and $B$, so $\chi_{A \triangle B} = \chi_A + \chi_B$ with addition modulo $2$, computed at each point. The maps $X \to \mathbb{Z}/2$ under pointwise addition form an abelian group, with identity the zero map and each element its own inverse, because $\mathbb{Z}/2$ is such a group and the axioms are checked one point at a time. The bijection $A \mapsto \chi_A$ carries $\triangle$ to this addition, so $\mathcal{P}(X)$ is an abelian group under $\triangle$ with identity $\varnothing$, and $A \mathbin{\triangle} A = \varnothing$.

(c) Let $\varphi \colon X \to \mathcal{P}(X)$ and put $D = \lbrace x \in X : x \notin \varphi(x) \rbrace$. If $D = \varphi(d)$ for some $d \in X$, then $d \in D$ iff $d \notin \varphi(d) = D$, a contradiction. So $D$ is not a value of $\varphi$. $\blacksquare$

Part (c) holds for every set, finite or not; for finite $X$ it also follows from $2^n > n$.

**Techniques.** [[tech.count-by-successive-choices]], in (a).

**Where else.** The group in (b) is the elementary abelian $2$-group of rank $n$ when $|X| = n$ ([[grp.zoo.elementary-abelian]]), and its subgroup of finite subsets is the group used in [[grp.order.every-set-a-group]]. The indicator maps of (a) are the device of [[grp.order.image-and-preimage.proof-indicators-and-adjunction]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.18 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 18.** (a) For finite sets $A$, $B$ and $C$, express $|A \cup B|$ and $|A \cup B \cup C|$ through the sizes of the sets and of their intersections.
(b) In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. Find $|H \cup K|$ and the number of elements of $HK = \lbrace hk : h \in H, k \in K \rbrace$.
(c) Compute, from (a), the number of elements of the union of the three subgroups of order $2$ of $V_4$. What does the number show?
(d) In $S_4$ let $H$ be the stabiliser of the point $4$ and $K = \langle (1\,2\,3\,4) \rangle$. Find $|H \cup K|$ and $|HK|$, and deduce that every element of $S_4$ is a product $hk$ with $h \in H$, $k \in K$.

<details>
<summary>Solution</summary>

**Answer.** (a) $|A \cup B| = |A| + |B| - |A \cap B|$ and $|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|$. (b) $3$ and $4$. (c) $4$, so $V_4$ is the union of its three subgroups of order $2$. (d) $9$ and $24$.

(a) Count, for each point $x$ of the union, how much it contributes to the right side. If $x$ lies in exactly $j$ of the sets, it is counted $j$ times in the single terms, $\binom{j}{2}$ times in the pairwise intersections and $\binom{j}{3}$ times in the triple one. For $j = 1, 2, 3$ the contribution $j - \binom{j}{2} + \binom{j}{3}$ is $1$, $2 - 1 = 1$ and $3 - 3 + 1 = 1$. So the right side counts each point of the union once. The formula for two sets is the same count with $j \le 2$.

(b) $H \cap K = \lbrace e \rbrace$, so $|H \cup K| = 2 + 2 - 1 = 3$. The products are $e$, $(1\,3)$, $(1\,2)$ and $(1\,2)(1\,3) = (1\,3\,2)$, four in all, which is $|H||K| / |H \cap K|$ ([[grp.cosets.product-formula]]). The union counts the two sets with their overlap removed; $HK$ multiplies them and divides by the overlap.

(c) The three subgroups of order $2$ meet pairwise and all three together in $\lbrace e \rbrace$. By (a) their union has $2 + 2 + 2 - 1 - 1 - 1 + 1 = 4$ elements, which is all of $V_4$.

(d) $H \cong S_3$ has $6$ elements and $K = \lbrace e, (1\,2\,3\,4), (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$ has $4$; every element of $K$ other than $e$ moves $4$, so $H \cap K = \lbrace e \rbrace$. Hence $|H \cup K| = 6 + 4 - 1 = 9$ and $|HK| = 6 \cdot 4 / 1 = 24 = |S_4|$, so $HK = S_4$.

**Techniques.** [[tech.count-two-ways]], in (a): the right side is a count of pairs (point, set containing it) with signs, regrouped by point.

**Where else.** Part (c) is the smallest case of a group that is the union of three proper subgroups, and no group is the union of two ([[grp.foundations.union-of-two-subgroups]]). Part (d) is a factorisation $S_4 = HK$ with $H \cap K$ trivial, the kind of factorisation studied in [[grp.cosets.factorisation-criterion]].

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.19 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 19.** Write a positive whole number as the multiset of its prime factors, so that $360$ is $\lbrace\!\lbrace 2, 2, 2, 3, 3, 5 \rbrace\!\rbrace$.

(a) Write $84$ in this way. Compute the sum, the union and the intersection of the multisets of $360$ and $84$ (as defined in [[grp.order.multiset]]), and say which numbers they belong to.
(b) Explain why $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = ab$ for all positive whole numbers $a, b$.

<details>
<summary>Solution</summary>

**Answer.** (a) $84$ is $\lbrace\!\lbrace 2, 2, 3, 7 \rbrace\!\rbrace$. Sum: $\lbrace\!\lbrace 2,2,2,2,2,3,3,3,5,7 \rbrace\!\rbrace$, the number $30240 = 360 \cdot 84$. Union: $\lbrace\!\lbrace 2,2,2,3,3,5,7 \rbrace\!\rbrace$, the number $2520 = \operatorname{lcm}(360, 84)$. Intersection: $\lbrace\!\lbrace 2,2,3 \rbrace\!\rbrace$, the number $12 = \gcd(360, 84)$.

(a) $84 = 2^2 \cdot 3 \cdot 7$. Multiplicities of $2, 3, 5, 7$: in $360$, $3, 2, 1, 0$; in $84$, $2, 1, 0, 1$. Adding gives $5, 3, 1, 1$; the larger gives $3, 2, 1, 1$; the smaller gives $2, 1, 0, 0$. By uniqueness of prime factorisation, multiplying numbers adds their multisets, $d$ divides $a$ iff the multiset of $d$ lies below that of $a$ at every prime, so the greatest common divisor has the intersection and the least common multiple the union.

(b) At each prime $p$, $\min(m, m') + \max(m, m') = m + m'$, where $m$ and $m'$ are the multiplicities of $p$ in $a$ and $b$. So the intersection plus the union is the sum, and translating back to numbers, $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = ab$.

**Techniques.** None from the registry. The answers are read off multiplicity by multiplicity; the lesson calls this move "keep the multiplicities" and proposes it as a technique.

**Where else.** The orders of the factors along any chain of subgroups of $C_{360}$, each of prime index in the one before, form the multiset of prime factors of $360$, as in [[grp.order.pair-cycle-type-and-composition-factors]]. The lattice of divisors of $n$ under gcd and lcm is the lattice of subgroups of $C_n$ ([[grp.order.subgroups-of-cyclic-as-divisors]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.20 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 20.** For a finite group $G$, let $\omega(G)$ be the multiset of the orders of its elements.

(a) Compute $\omega(G)$ for $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$.
(b) Does $\omega$ tell apart any two non-isomorphic groups of order $8$? Would the set of element orders do as well?
(c) Find two non-isomorphic groups of order $16$ with the same $\omega$.
(d) What else can be said?

<details>
<summary>Solution</summary>

(a) Writing multiplicities as exponents:

- $C_8$: $\lbrace\!\lbrace 1, 2, 4^2, 8^4 \rbrace\!\rbrace$: in a cyclic group of order $8$ there are $\varphi(d)$ elements of order $d$ for each $d$ dividing $8$.
- $C_4 \times C_2$: $\lbrace\!\lbrace 1, 2^3, 4^4 \rbrace\!\rbrace$: the order of a pair is the larger of the orders of its entries, and the pairs with both entries of order at most $2$ are the $2 \cdot 2 = 4$ pairs from $\lbrace 0, 2 \rbrace \times C_2$.
- $C_2 \times C_2 \times C_2$: $\lbrace\!\lbrace 1, 2^7 \rbrace\!\rbrace$.
- $D_4$: $\lbrace\!\lbrace 1, 2^5, 4^2 \rbrace\!\rbrace$: the quarter turns have order $4$; the half turn and the four reflections have order $2$.
- $Q_8$: $\lbrace\!\lbrace 1, 2, 4^6 \rbrace\!\rbrace$: $-1$ has order $2$, and $\pm i, \pm j, \pm k$ have order $4$.

(b) The five multisets are different. An isomorphism preserves the order of each element, so isomorphic groups have the same $\omega$; hence no two of these five groups are isomorphic. Every group of order $8$ is isomorphic to one of them ([[grp.classification.order-8]]), so among groups of order $8$, $\omega$ determines the group. The set of element orders does not: $C_4 \times C_2$, $D_4$ and $Q_8$ all have the set $\lbrace 1, 2, 4 \rbrace$.

(c) $C_4 \times C_4$ and $C_2 \times Q_8$. In $C_4 \times C_4$ the elements of order at most $2$ are the $4$ pairs with entries in $\lbrace 0, 2 \rbrace$, and the other $12$ have order $4$: $\omega = \lbrace\!\lbrace 1, 2^3, 4^{12} \rbrace\!\rbrace$. In $C_2 \times Q_8$ the order of $(a, q)$ is the least common multiple of the orders of $a$ and $q$, so it is at most $2$ exactly when $q = \pm 1$: $4$ elements, and the other $12$ have order $4$. The same $\omega$. The first group is abelian and the second is not ($ij \ne ji$ in $Q_8$), so they are not isomorphic.

(d) *A conjecture to test.* For abelian groups the multiset is enough: two finite abelian groups with the same $\omega$ are isomorphic. This is true, and the proof uses the structure theorem: the number of elements of order dividing $p^k$, for each prime power, determines the invariants ([[grp.abelian.finite-structure]]). *Other pairs.* $C_8 \times C_2$ and the modular group of order $16$, $\langle a, b : a^8 = b^2 = e,\ bab^{-1} = a^5 \rangle$, also share $\omega$. *A sharper invariant.* Counting, for each $d$, the solutions of $x^d = e$ is the same information as $\omega$; a finer invariant is needed to separate the groups in (c) from each other, such as the centre (all of $C_4 \times C_4$, of order $4$ in $C_2 \times Q_8$).

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Counting elements of each order is the method of [[grp.classification.order-8]] and of [[grp.foundations.order-invariants]]. The multiset of class sizes plays the same role for conjugacy ([[grp.actions.class-equation]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.sets-families-multisets.21 form=prove marking=judged level=2 check=attacked -->
**Exercise 21.** Let $(X_i)_{i \in I}$ be a family of sets, $P = \prod_{i \in I} X_i$ with projections $\pi_i$, and $Z$ a set.

(a) Show that $\varphi \mapsto (\pi_i \circ \varphi)_{i \in I}$ is a bijection from the set of maps $Z \to P$ to the set of families $(\varphi_i)_{i \in I}$ of maps $\varphi_i \colon Z \to X_i$.
(b) Now let each $X_i$ be a group $G_i$, make $P$ a group by multiplying entry by entry, and let $Z$ be a group $K$. Show that $\varphi \colon K \to P$ is a homomorphism if and only if every $\pi_i \circ \varphi$ is, and that then $\ker \varphi = \bigcap_{i} \ker(\pi_i \circ \varphi)$, the intersection taken inside $K$, so equal to $K$ when $I$ is empty.

<details>
<summary>Solution</summary>

(a) *Injective.* If $\pi_i \circ \varphi = \pi_i \circ \psi$ for every $i$, then for each $z$ the families $\varphi(z)$ and $\psi(z)$ have the same entry at every index, so they are equal; hence $\varphi = \psi$. *Surjective.* Given $(\varphi_i)$, define $\varphi(z)$ to be the family $(\varphi_i(z))_{i \in I}$. Its entry at $i$ lies in $X_i$, so $\varphi(z) \in P$, and $\pi_i \circ \varphi = \varphi_i$.

(b) The product $\varphi(k)\varphi(k')$ is computed entry by entry, so $\varphi(kk') = \varphi(k)\varphi(k')$ holds iff it holds at every entry, that is iff $(\pi_i \circ \varphi)(kk') = (\pi_i \circ \varphi)(k)\,(\pi_i \circ \varphi)(k')$ for every $i$. The identity of $P$ is the family of identities, so $\varphi(k) = e$ iff $(\pi_i \circ \varphi)(k) = e$ for every $i$, which says $\ker \varphi = \bigcap_i \ker(\pi_i \circ \varphi)$, the set of $k \in K$ that lie in every $\ker(\pi_i \circ \varphi)$. When $I$ is empty, $P$ has one element, the empty family ([[grp.order.product-empty-cases]]), so $\ker \varphi = K$, and the condition on $k$ is empty, so the intersection taken inside $K$ is $K$ too. $\blacksquare$

In particular, for normal subgroups $M$ and $N$ of a group $G$, the map $G \to G/M \times G/N$ by components has kernel $M \cap N$, so $G / (M \cap N)$ is isomorphic to a subgroup of $G/M \times G/N$.

**Techniques.** [[tech.map-into-a-product-by-components]].

**Where else.** Part (b) is the universal property of the direct product ([[grp.products.product-universal-property-family]]). The embedding of $G/(M \cap N)$ gives the Chinese remainder theorem for $\mathbb{Z}/mn$ when $m$ and $n$ are coprime ([[grp.products.crt]]).

</details>

## Techniques in this lesson

Five moves in this lesson are planned for the cluster and are not yet in the registry, so they appear here by name without a reference: they are recorded as proposals.

- *Chase one element* (proposed `tech.chase-one-element`). To prove two sets equal, or a law about images and preimages, follow one element through the definitions, step by step, and write the chain of equivalences. Used here in [[grp.order.image-and-preimage.proof-chase-one-element]] and in Exercises 3, 4, 9, 15(a) and 16. Where else: every equality of subgroups proved by double inclusion, such as [[grp.cosets.coset]].
- *Count by fibres* (proposed `tech.count-by-fibres`). The size of the domain of a map between finite sets is the sum of the sizes of its fibres. Used in [[grp.order.finite-injective-iff-surjective.proof-add-up-the-fibres]], in the count of surjections in Exercise 6 and in the count of right inverses in Exercise 8. Where else: [[grp.order.counting-by-classes]], and when the fibres are cosets, [[tech.fibres-are-cosets]].
- *Injective iff surjective on finite sets* (proposed `tech.injective-iff-surjective-on-finite-sets`). Between finite sets of the same size, prove only one of injective and surjective. Used in Exercise 11, in the remark on sizes in the solution of Exercise 10, in the minimality argument of [[grp.order.false-left-inverse-unique]], and in [[grp.order.false-composite-bijective]]. This move is the registered [[tech.compare-sizes-to-force-equality]], restricted to maps, and the proposal is to record it there rather than as a new technique.
- *Sort to a canonical form* (proposed `tech.sort-to-a-canonical-form`). Decide whether two objects are equivalent by bringing each to a unique representative and comparing. Used in [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], for cycle types in [[grp.order.eg-cycle-types-of-s4]], and in Exercise 7(a). Where else: [[grp.permutations.cycle-type]]; reduced words in a free group ([[grp.free.reduced-words]]).
- *Keep the multiplicities* (proposed `tech.keep-the-multiplicities`). When a list is attached to an object up to reordering, record the multiset, not the set. Used in the pair, in [[grp.order.false-set-of-cycle-lengths]], and in Exercises 12, 13, 19 and 20. Where else: [[grp.series.jordan-holder]], [[grp.permutations.conjugacy-is-cycle-type]].

Registered techniques used:

**[[tech.count-by-successive-choices]]: build the object one piece at a time and multiply the options.** Used in the proof of [[grp.order.product-empty-cases]] (statement 3), and in Exercises 6, 7(c), 8 and 17(a). Where else: [[grp.linear.order-of-gl]], [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.compare-sizes-to-force-equality]]: prove one direction and let the count give the other.** Used in Exercise 11, where left and right multiplication are only shown injective, in the remark on sizes in the solution of Exercise 10, and in the minimality argument of [[grp.order.false-left-inverse-unique]], where an injective map between finite sets of one size is a bijection. Where else: [[grp.foundations.subgroup]] (the finite subgroup test), [[grp.products.internal-direct-product]].

**[[tech.test-against-infinite-groups]]: check a counting argument in $\mathbb{Z}$ or a Prüfer group.** Used in [[grp.order.false-injective-self-map-is-onto]] and Exercise 11(c). Where else: [[grp.foundations.false-cancellative-semigroup-is-group]], [[grp.foundations.q-no-maximal-subgroup]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are cosets of its kernel.** Used in Exercise 5. Where else: [[grp.homs.first-isomorphism]], [[grp.actions.orbit-stabiliser]].

**[[tech.evaluate-a-product-two-ways]]: evaluate one composite with two groupings.** Used in statement 3 of [[grp.order.one-sided-inverses]] and in Exercise 14. Where else: [[grp.foundations.group]] (uniqueness of identity and inverses).

**[[tech.count-two-ways]]: count one set in two ways.** Used in Exercise 18(a), where a signed count of pairs (point, set) is regrouped by point. Where else: [[grp.cosets.product-formula]], [[grp.actions.orbit-counting]].

**[[tech.distinguish-by-an-invariant]]: compute an isomorphism invariant and find a difference.** Used in [[grp.order.eg-element-orders-c4-v4]] and Exercise 20. Where else: [[grp.classification.order-8]], [[grp.foundations.order-invariants]].

**[[tech.map-into-a-product-by-components]]: give a map into a product by its components.** Used in Exercise 21. Where else: [[grp.products.crt]], [[grp.products.subdirect-product]].

Exercises 1, 2, 3, 4, 9, 12, 13, 15, 16 and 19 use none of the registered techniques; each says so in its solution, with what it uses instead.

## Connections

- **What this lesson's results use.** One statement uses group theory: [[grp.order.multiset-as-orbit]] is stated for the action of $S_n$ on $X^n$ and is about its orbits ([[grp.actions.action]], [[grp.actions.orbit]]). The other statements are about sets and maps, and the rest of the group-theoretic material appears only in examples and exercises. The right-inverse half of [[grp.order.one-sided-inverses]] uses the axiom of choice when infinitely many choices are made ([[grp.order.axiom-of-choice]]); the remark after [[grp.order.product-empty-cases]] records that the non-emptiness of every product of non-empty sets is one form of that axiom ([[grp.order.choice-formulations]]).
- **What uses them.** Images and preimages under a homomorphism, and the equivalence $f(A) \subseteq B \iff A \subseteq f^{-1}(B)$ of Proof B, give the maps between subgroup lattices of [[grp.order.maps-induced-on-subgroups]] and the correspondence theorem ([[grp.homs.correspondence]]). Relations lead to equivalence relations and partitions ([[grp.order.equivalence-relation]], [[grp.order.equivalence-and-partition]]) and to partial orders ([[grp.order.poset]]). The finite theorem on injective and surjective maps gives [[grp.foundations.finite-cancellative-semigroup]] (Exercise 11). Products of families are the underlying sets of direct products ([[grp.products.infinite-direct-product]]).
- **What is the same idea.** [[grp.order.multiset-as-orbit]] and [[grp.permutations.conjugacy-is-cycle-type]] both decide membership of an orbit of a symmetric group by a multiset, and both build the required permutation piece by piece, fibre by fibre or cycle by cycle (Exercise 13 shows the slip of using the set instead).
- **What specialises what.** Equivalence relations and partial orders are relations with extra properties, so [[grp.order.equivalence-relation]] specialises [[grp.order.binary-relation]]. A map is a relation that is total and single-valued (Exercise 16).
- **What illuminates what.** Jordan–Hölder ([[grp.series.jordan-holder]]) is a statement that a multiset is well defined, as the pair shows for $C_{12}$; the multiset of element orders (Exercise 20) is an invariant that a set would not be.
- **What is easily confused.** A family and the set of its members; a multiset and its support; a left inverse and a two-sided one; "image of an intersection" and "intersection of images". Each has a false statement above with a witness. No connection outside group theory and set theory was looked for.

## Check record

**Attack, round 1.** On 4 December 2026 one attacker, given only this file, re-derived every proof and every solution and recomputed every concrete claim with its own scripts. Every number and list in the lesson agreed with them. It examined every unit: those named in the objections below, and all the others, which it listed as examined and found sound. It raised 24 objections: 3 errors, 4 gaps, 6 unclear, 11 nits. All three errors were in commentary or in statements about the lesson itself (a size, the front matter, a techniques line); no stated answer was wrong. Twenty-three objections were accepted in full and one (11) in part, with the rest of it answered. None is open and no unit is disputed.

**The objections of round 1, and what was done about each.**

1. [[grp.order.eg-cycle-types-of-s4]], error. "Its size is $n$" contradicts the lesson's own definition of size, which counts entries with multiplicity: $\lbrace\!\lbrace 4 \rbrace\!\rbrace$ has size $1$. Accepted. The unit now says that the entries, counted with multiplicity, add up to $n$ because the cycles partition $[n]$, and that the size is the number of cycles. The script asserts both for $S_4$.
2. Front matter (the `assumes` entry for [[grp.foundations.group]]) and Connections, error. Both said no statement of the lesson needs a group, but [[grp.order.multiset-as-orbit]] is stated for the action of $S_n$ on $X^n$. Accepted. The reason now names that theorem; [[grp.actions.action]] and [[grp.actions.orbit]] are added to `assumes`, each with its reason; Connections says which statement uses group theory.
3. [[x.grp.order.sets-families-multisets.10]], error. The techniques line said (b) and (d) need a witness in which $Y$ is larger than $X$ and $Z$, which is false for infinite sets and too strong for each part alone. Accepted. The solution now proves that for finite sets a witness to (b) needs $|Y| > |X|$ and one to (d) needs $|Y| > |Z|$, and gives the shift on $\mathbb{N}$, with $g(0) = 0$ and $g(n) = n - 1$ otherwise, as a witness to both with no size condition. The script asserts the finite conditions for all sets of at most three points and the shift on a window; both are instances, so the unit is now marked `attacked` and not `script`.
4. [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], gap. Surjectivity onto the multisets of size $n$ was not shown, and the order on the values changed silently between statements. Accepted. The proof now fixes at each statement which finite set $V$ is ordered (the values of $a$ and $b$ for statement 1, the support of the given multiset for statement 2, $X$ for statement 3), proves surjectivity by listing each point of the support $m(x)$ times, and derives "each orbit in $V^n$ has exactly one sorted tuple" as a separate consequence.
5. [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], gap. The chain for statement 2 was labelled "the equivalence, statement 1, and the equivalence again", but its middle and last steps are the defining property of a union. Accepted. The steps are now labelled one by one, and the Idea says the image laws are read off the equivalence, not off the preimage laws.
6. Front matter, `assumes`, gap. Five things were used that no entry supplied. Accepted. Added [[grp.foundations.subgroups-of-cyclic]] (Case 2 of the pair), [[grp.zoo.q-and-q-mod-z]] (the Prüfer witness), [[grp.cosets.coset]] (Exercise 5), [[grp.cosets.quotient-group]] and [[grp.homs.first-isomorphism]] (the remark after Exercise 21), each with its reason; the reason for [[grp.permutations.sign]] now names the false statement about sets of cycle lengths, which uses that conjugate permutations have the same sign.
7. [[grp.order.cartesian-product]], gap. Defining an ordered pair as a map on $[2]$ is circular, since maps are defined as sets of pairs. Accepted. Ordered pairs are now taken as known, $X_1 \times X_2$ is the set of pairs, and it is identified with $\prod_{i \in [2]} X_i$ through the bijection $(s_1, s_2) \mapsto (1 \mapsto s_1, 2 \mapsto s_2)$; the unit says why the other way round would be circular.
8. [[x.grp.order.sets-families-multisets.14]], unclear. The solution called lines D and G false, but under the exercise's hypotheses both conclusions are true. Accepted. The solution now says that D and G do not belong because their stated reasons do not justify them, that their conclusions hold here only as consequences of $g = h$, and that using them would assume what is being proved. The counterexample for D is now said to lie outside the hypotheses.
9. [[x.grp.order.sets-families-multisets.14]], unclear. Every line is an equation, so other orders also give valid proofs. Accepted. The statement now asks for one chain of equalities from $g$ to $h$ in which each line starts with the expression the line before it ends with; under that reading B, F, C, A, E is the only order.
10. [[x.grp.order.sets-families-multisets.12]], unclear. The rule read as if one pair were the only correct answer. Accepted. The answer now accepts any permutation of type $\lbrace\!\lbrace 2, 1, 1, 1 \rbrace\!\rbrace$ with any of type $\lbrace\!\lbrace 2, 2, 1 \rbrace\!\rbrace$, and the solution lists the seven partitions of $5$ with their sets of parts to show these are the only two types that share a set. The script asserts this, and that every element of the first type is conjugate to $(1\,2)$ and none of the second is.
11. Marks `script` on [[grp.order.false-injective-self-map-is-onto]], [[grp.order.eg-relation-monoid]] and [[grp.order.eg-left-translation]], unclear. The script checks finite windows and instances of claims about infinite sets and about every set or group. Accepted for the false statement: its decisive claims (that $x \mapsto px$ is onto the whole Prüfer group, that $1$ is not a value of $n \mapsto 2n$ on $\mathbb{Z}$) are about infinite sets, and the script checks only finite shadows, so the unit is now marked `attacked` and not `script`; the same standard was applied to Exercise 10 (objection 3). Answered for the two examples, which keep `script`: section 8 of the format asks the script to assert every concrete claim, an order, a count or a list, and every such claim in them is asserted (the counts $16$ and $2$, $512$ and $6$, and the six translations of $S_3$). Their general halves, associativity of composition of relations and the units of $\mathrm{Rel}(X)$ for every $X$, and $\lambda_a$ for every group, are proved in the units, the attacker re-derived them and found them sound, and the paragraph below now says that the script checks them on instances only.
12. [[grp.order.eg-cycle-types-of-s4]], the comparison after [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], and [[x.grp.order.sets-families-multisets.07]], unclear. Proof B's sorted tuples never decrease, so "decreasing order" is not its sorted form, and Exercise 7 confused the order of a list of multisets with the sorted form of each. Accepted. The first two now say that decreasing order is the sorted form for the reverse of the usual order on whole numbers; Exercise 7 now says that each multiset in (a), written with its $a$'s before its $b$'s, is sorted for the order $a < b$.
13. [[grp.order.family]], [[grp.order.cartesian-product]] and [[grp.order.product-empty-cases.proof-count-the-choice-functions]], unclear. A map carries its codomain, yet families were compared by values, $X^I$ was identified with a product whose elements have codomain $\bigcup_i X_i$, and a restriction was placed in a product with another codomain. Accepted. The definition of a family now says that families, and so elements of products, are compared by their values alone; the definition of the product says why $X^I$ is the same set either way, the empty index set included; the proof says that the restriction is compared with the elements of $\prod_{i \in J} X_i$ by its values.
14. [[x.grp.order.sets-families-multisets.11]], nit. "Show by an infinite example" told the reader the method. Accepted. Part (c) now asks whether each statement still holds when "finite" is removed, and the solution opens with the verdict.
15. [[x.grp.order.sets-families-multisets.15]] and [[x.grp.order.sets-families-multisets.18]], nit. Both are rule-marked and contained parts that asked for a proof. Accepted. Exercise 15(a) now asks whether $(Q \circ R)^{-1}$ equals $R^{-1} \circ Q^{-1}$ and whether it equals $Q^{-1} \circ R^{-1}$, a verdict with a proof for the first and a witness against the second; the script asserts the witness. Exercise 18(a) now asks for the formulas, and (c) for the size of the union and what it shows; the solutions keep their proofs. The script now proves the formulas of 18(a) by checking them as identities in the sizes of the Venn regions, with sympy.
16. [[grp.order.multiset-as-orbit.proof-match-the-fibres]], nit. Statement 2 used $k$ for the size of the support while the theorem uses $k = |X|$. Accepted: the support is now $\lbrace x_1, \dots, x_r \rbrace$.
17. [[grp.order.multiset]], nit. The pairs of the equivalent formulation did not say where $s$ lies. Accepted: "with $s \in X$".
18. [[grp.order.image-and-preimage]], nit. $B$ was not introduced in statement 1. Accepted: "for every $B \subseteq Y$".
19. [[grp.order.product-empty-cases]], nit. "Not provable from the other axioms of set theory" was imprecise. Accepted: the remark now says that the general statement is not provable in ZF, if ZF is consistent.
20. [[grp.order.false-left-inverse-unique]] and [[grp.order.false-image-of-intersection]], nit. The minimality arguments skipped the empty domain and did not say in what sense the witness is smallest. Accepted. Each now says that no witness has a smaller domain or a smaller codomain, and covers the empty domain. The script asserts instances of both arguments.
21. [[x.grp.order.sets-families-multisets.15]], "Where else", nit. The least equivalence relation containing a relation needs intersections of arbitrary families. Accepted: the remark now says the argument works for any non-empty family, and why the family in question is non-empty.
22. [[x.grp.order.sets-families-multisets.06]], "Where else", nit. $k$ was undefined. Accepted: the count of injections from $k$ points to $n$ points is now written out, with the case $k = n$ giving $|S_n|$.
23. [[x.grp.order.sets-families-multisets.14]], "Where else", nit. Uniqueness of an identity is a shorter chain, not the same one. Accepted: the chain $e = ee' = e'$ is now written out.
24. Connections, nit. No result of the lesson asserts that a product of non-empty sets is non-empty. Accepted: Connections now says that the remark after [[grp.order.product-empty-cases]] records this as a form of the axiom of choice.

**Changed after round 1.** The text of twenty units changed: [[grp.order.family]], [[grp.order.cartesian-product]], [[grp.order.product-empty-cases]], [[grp.order.multiset]], [[grp.order.image-and-preimage]], [[grp.order.product-empty-cases.proof-count-the-choice-functions]], [[grp.order.multiset-as-orbit.proof-match-the-fibres]], [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]] (with the comparison after it), [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], [[grp.order.eg-cycle-types-of-s4]], [[grp.order.false-image-of-intersection]], [[grp.order.false-left-inverse-unique]], and Exercises 6, 7, 10, 11, 12, 14, 15 and 18. The marker of [[grp.order.false-injective-self-map-is-onto]] changed from `script` to `attacked`, and its text did not. So did the front matter, the section Connections and this record. Round 2 examined these changes.

**Attack, round 2.** On 5 December 2026 a second attacker, given only this file, examined 28 units: the 21 units changed or re-marked after round 1, and 7 units they rest on ([[grp.order.multiset-as-orbit]], [[grp.order.binary-relation]], [[grp.order.one-sided-inverses]] with [[grp.order.one-sided-inverses.proof-send-each-value-back]], and [[grp.order.finite-injective-iff-surjective]] with its two proofs), together with the front matter `assumes` and the section Connections. It recomputed by brute force and confirmed every number and verdict it looked at (the theorem on multisets for $n, k \le 4$; the class sizes of $S_4$ and $S_5$; Exercises 6, 10, 15(b) and 18(b) to (d); the minimality of the two witnesses), and found the other round-1 fixes correct. It raised 8 objections: 1 error, 1 unclear, 6 nits. Seven were accepted and one (28) was answered without a change. None is open and no unit is disputed.

**The objections of round 2, and what was done about each.**

25. [[x.grp.order.sets-families-multisets.14]], error (in commentary; the stated answer is unaffected). The round-1 fix said that, under the hypotheses, the conclusions of lines D and G hold "only as consequences of $g = h$" and that using either line "would assume what is being proved". Both are false. Accepted, after re-deriving both. For D, $f \circ g = (f \circ g) \circ (f \circ h) = f \circ (g \circ f) \circ h = f \circ h = \mathrm{id}_Y$ uses the two hypotheses and not $g = h$. For G, $f$ has a right inverse, so it is surjective, and Exercise 9(b), which says that a surjective $f$ can be cancelled on the right, gives $g = g'$ from $g \circ f = g' \circ f$. The solution keeps "their stated reasons do not justify them" and now gives both derivations, says that each needs both hypotheses, and says that the chain needs neither line. The script asserts both conclusions for every map between sets of at most three points that has a left and a right inverse (instances only).
26. [[grp.order.family]] and [[grp.order.cartesian-product]], the round-1 fix for objection 13, unclear. A family was a map, and a map is a graph together with a codomain, so two maps with one graph and different codomains are different; equality of sets cannot be redefined by convention, and for $I = \varnothing$ the product and $X^I$ remained different sets. Accepted. A family indexed by $I$ is now a set of pairs in which each $i \in I$ is the first entry of exactly one pair and no other first entry occurs: in effect the graph of a map out of $I$, with no codomain. "Of elements of $X$" means its values lie in $X$, so a family of elements of $X$ is also one of every larger set; two families are equal as sets of pairs, which is the same as having the same index set and the same values, with no convention needed. The product is the set of families $x \subseteq I \times \bigcup_i X_i$ with $x_i \in X_i$; with every factor $X$, the condition says exactly that $x$ is a family of elements of $X$, so the product is $X^I$ by definition, and for $I$ empty both are $\lbrace \varnothing \rbrace$. Every place that relied on families being maps was checked and changed where needed: statement 1 of [[grp.order.product-empty-cases.proof-count-the-choice-functions]] now argues from the definition of a family; statement 3 restricts the set of pairs to $J$, which is then literally an element of $\prod_{i \in J} X_i$, and rebuilds $x$ by adding the pair $(j, x_j)$; [[grp.order.binary-relation]] now says that two maps are equal when they have the same graph and codomain and that the graph alone is a family; [[grp.order.one-sided-inverses.proof-send-each-value-back]] now says that the graph of the right inverse $h$ is an element of the product of the fibres. Elsewhere a family of elements of $X$ is spoken of as a map $I \to X$, which the definition now licenses, as the two determine each other. The script now models families as sets of pairs and asserts, for index sets of at most three points and $X$ of at most two, the empty set included, that the product with every factor $X$ equals $X^I$ (instances only).
27. [[x.grp.order.sets-families-multisets.10]] and the section Techniques in this lesson, nit. The remark on sizes added in round 1 uses the move "injective iff surjective between finite sets of one size", which the lesson identifies with [[tech.compare-sizes-to-force-equality]], yet Exercise 10 said "None from the registry" and stood in the closing list of exercises that use no registered technique. Accepted. Exercise 10 is now tagged with that technique, for the remark on sizes; it is removed from the closing list, and the entry for the technique names it.
28. [[x.grp.order.sets-families-multisets.15]](b) and [[x.grp.order.sets-families-multisets.10]], nit. Round-1 objection 15 held that a rule-marked exercise must not ask for a proof, but only 15(a) was changed; 15(b) asks for a proof for each "yes" and a witness for each "no", and Exercise 10 for a proof or a witness. Answered, with no change. Section 5 of the format defines the form `true-false` as "a statement to settle, with a proof or a witness", and says that the verdict is what the rule marks and that the reason is in the solution. Both exercises are of that form, ask for exactly that, and give their verdicts in a bold answer line that a rule can mark, so they conform and stay `marking=rule`. Round-1 objection 15 was right for Exercise 18, of the form `compute`, and its change to 15(a) (verdicts asked directly, with the proof and the witness in the solution) also conforms; the two phrasings differ only in whether the reason is asked for, which the format allows either way.
29. [[grp.order.false-left-inverse-unique]], minimality, nit. "If the domain has at least two points, an injective map needs at least as many points in the codomain" fails for infinite domains ($n \mapsto 2n$ on $\mathbb{Z}$). Accepted. The argument now notes that a codomain of fewer than three points is finite, so an injective map into it has a finite domain, and then speaks of a finite domain with at least two points.
30. [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], statement 3, nit. The inverse of the shift checked $1 \le c_1$ and $c_n \le k$ but not that the recovered $c_j$ never decrease. Accepted: it now adds $c_{j+1} - c_j = d_{j+1} - d_j - 1 \ge 0$.
31. The comparison after [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], nit. It said Proof B uses elements only to set up two facts, but statement 3 of Proof B proves two more element by element. Accepted. The comparison now names four facts: the two used for statements 1 and 2, and $f^{-1}(f(A)) = A$ for injective $f$ and $f(f^{-1}(C)) = C$ for $C \subseteq f(X)$, used for statement 3.
32. Front matter `assumes`, nit. Exercise 18(d) uses a point stabiliser and the action of $S_4$ on four points, and Exercise 20 uses direct products, and no reason named them. Accepted. The reason for [[grp.actions.action]] now names Exercise 18(d); [[grp.actions.stabiliser]] is added, with Exercise 18(d) as its reason; the reason for [[grp.products.direct-product]] now names Exercise 20 and the groups it uses.

**Changed after round 2.** The text of ten units changed: [[grp.order.family]], [[grp.order.cartesian-product]], [[grp.order.binary-relation]], [[grp.order.product-empty-cases.proof-count-the-choice-functions]] and [[grp.order.one-sided-inverses.proof-send-each-value-back]] (objection 26); [[x.grp.order.sets-families-multisets.14]] (objection 25); [[x.grp.order.sets-families-multisets.10]] (objection 27); [[grp.order.false-left-inverse-unique]] (29); [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]] (30); and [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], in the comparison after it (31). So did the front matter, the section Techniques in this lesson, the script and this record. Round 3 examined these changes.

**Attack, round 3.** On 5 December 2026 a third attacker, given only this file, examined the 10 units changed after round 2 ([[x.grp.order.sets-families-multisets.14]], [[grp.order.family]], [[grp.order.cartesian-product]], [[grp.order.binary-relation]], [[grp.order.product-empty-cases.proof-count-the-choice-functions]], [[grp.order.one-sided-inverses.proof-send-each-value-back]], [[x.grp.order.sets-families-multisets.10]], [[grp.order.false-left-inverse-unique]], [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]] and [[grp.order.image-and-preimage.proof-indicators-and-adjunction]]), and read for consistency with the new definition of a family [[grp.order.product-empty-cases]], [[grp.order.multiset]], [[grp.order.multiset-as-orbit]] with its Proof A, [[grp.order.image-and-preimage]], [[grp.order.eg-family-against-set]], [[grp.order.eg-relation-monoid]], Exercises 8, 17 and 21, and the section Techniques in this lesson. It found no error and no gap. By brute force over sets of at most three points it confirmed the minimality argument and the count $m^{n-m}$ of left inverses, the size conditions of Exercise 10, and that a surjective map has at most one left inverse. It judged round-2 objections 25, 26, 27, 29 and 30 resolved and 31 only partly resolved (objection 35 below). It raised 9 objections: 1 unclear, 8 nits. All nine were accepted, after each was re-derived. None is open and no unit is disputed.

**The objections of round 3, and what was done about each.**

33. [[grp.order.product-empty-cases.proof-count-the-choice-functions]], nit. The Idea still called an element of the product a map out of $I$, which since round 2 it is not: a family has no codomain. Accepted: the Idea now says "a family indexed by $I$ with a constraint at each index; count such families".
34. [[x.grp.order.sets-families-multisets.14]], solution, nit. "Proving them needs both hypotheses" is false for line G: if $f$ is surjective then $g \circ f = g' \circ f$ forces $g = g'$, so uniqueness of a left inverse needs only the right inverse $h$, and $g$ only supplies one left inverse to be unique. Accepted, after re-deriving it. The solution now says that D needs both hypotheses and that the uniqueness in G needs only the right inverse, that is, surjectivity, and not injectivity. The script now also asserts, for every map between sets of at most three points, that a surjective map has at most one left inverse (instances only).
35. The comparison after [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], nit; round-2 objection 31 partly resolved. The "four facts" left out element-wise facts that statement 1 of Proof B uses. Accepted. The count is dropped; the comparison now names, for statement 1, the indicator calculus: a subset is determined by its indicator, $\chi_{f^{-1}(B)} = \chi_B \circ f$, the indicators of union, intersection and complement are the pointwise supremum, infimum and $1 - \chi$, and composing with $f$ commutes with pointwise operations; for statement 2 the equivalence with the definition of union; and for statement 3 the two facts named before.
36. [[grp.order.cartesian-product]], unclear. Identifying $X_1 \times X_2$ with $\prod_{i \in [2]} X_i$, and writing the product over $[n]$ as $X_1 \times \dots \times X_n$, gave $\times$ a second meaning, while the definitions of a family ($x \subseteq I \times X$) and of a relation ($R \subseteq X \times Y$) need $\times$ to be the set of ordered pairs. Accepted. The unit now says that the identification is only a bijection used for notation, and that wherever an object is built from pairs (a family, a relation, the graph of a map) $\times$ means the set of ordered pairs.
37. [[grp.order.family]], last paragraph, with [[grp.order.multiset]], nit. A family has no codomain, so "the multiset of its members" did not say on which set the multiplicity function is defined; $\mu_a$ depends on the chosen $X$, and Proof B uses it both on $V$ and on $X \supseteq V$. Accepted. The family unit now says "the multiset of its members, on any set that contains its members", with multiplicity $0$ off the members, and that as pairs over the support it is the same whatever that set is. The multiset unit now says once that $\mu_a$ is taken on the ambient $X$, and that on any $V \subseteq X$ containing the values of $a$ it has the same support and multiplicities, so two such functions agree on $X$ exactly when they agree on $V$, which is what Proof B uses.
38. [[x.grp.order.sets-families-multisets.21]](b), nit. For $I$ empty, $\ker \varphi = \bigcap_i \ker(\pi_i \circ \varphi)$ is an intersection over an empty family, which the lesson avoids elsewhere ([[grp.order.image-and-preimage]] assumes $I$ non-empty). Accepted. The statement now takes the intersection inside $K$, equal to $K$ when $I$ is empty, and the solution checks that case: $P$ is then the one-element group of the empty family, so $\ker \varphi = K$.
39. [[grp.order.eg-relation-monoid]], nit. A map is now a graph together with a codomain, so the units of $\mathrm{Rel}(X)$, which are graphs, are not literally the symmetric group on $X$. Accepted: the group of units is now said to be isomorphic to the symmetric group on $X$, through the map sending a bijection to its graph.
40. The comparison after [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], nit. The generalisation of Proof A to any sets $I$ and $X$ picks one bijection between fibres for each value, which uses the axiom of choice when there are infinitely many values; the lesson flags such uses elsewhere. Accepted: the sentence now says so, with a reference to [[grp.order.axiom-of-choice]].
41. The section Techniques in this lesson, the proposed `tech.injective-iff-surjective-on-finite-sets`, nit. It placed the remark on sizes "after" the solution of Exercise 10, where it is inside it, and it did not list [[grp.order.false-left-inverse-unique]], whose minimality argument makes the same move. Accepted: the entry now says "in the solution of Exercise 10" and lists the false statement; so does the entry for the registered [[tech.compare-sizes-to-force-equality]]. The cluster's `proposals.yaml` is not this fixer's to change; the orchestrating session may add the false statement to the instances recorded there.

**Changed after round 3.** The text of nine units changed: [[grp.order.product-empty-cases.proof-count-the-choice-functions]] (33), [[x.grp.order.sets-families-multisets.14]] (34), [[grp.order.image-and-preimage.proof-indicators-and-adjunction]], in the comparison after it (35), [[grp.order.cartesian-product]] (36), [[grp.order.family]] and [[grp.order.multiset]] (37), [[x.grp.order.sets-families-multisets.21]] (38), [[grp.order.eg-relation-monoid]] (39), [[grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form]], in the comparison after it (40); and the section Techniques in this lesson changed (41). No answer or verdict changed; the changes are wording, except for the two-sentence check of the empty index set added to the solution of Exercise 21(b). So did the front matter, the script and this record. These changes have not been examined by a further attacker.

**Marks.** Every unit was examined by the round-1 attacker and is marked `attacked`; the units whose every concrete claim the script asserts are also marked `script`.

**Script.** `checks/sets_families_multisets.py` asserts every concrete claim of the units marked `script`: the pair (cycle types of $(1\,2)(3\,4)$ and $(1\,2)$ in $S_5$, the three chains of prime index in $C_{12}$ and their index multisets, and the two chains of $C_6$); the examples of families, cycle types in $S_4$ (class sizes, sums of entries, sizes as numbers of cycles), element orders of $C_4$ and $V_4$, images and preimages under squaring on $\mathbb{Z}/12$ and under the sign map, the preimage of an image for the sign map, left translation in $S_3$, conjugacy on $S_3$, and the monoid of relations (the units on $2$- and $3$-sets); the witnesses of the false statements about images of intersections, left inverses, sets of cycle lengths, unions of products and composites; and the answers to Exercises 1, 2, 6, 7, 8, 12 (including that only two cycle types of $S_5$ share a set of parts), 15 (the "yes" verdicts by brute force over all relations on a $3$-set, and each witness, including the new one in (a)), 18 (the formulas of (a) as identities in the sizes of the Venn regions, and the numbers of (b) to (d)), 19 and 20 (the five groups of order $8$; $C_4 \times C_4$ against $C_2 \times Q_8$; $C_8 \times C_2$ against the modular group of order $16$; the centre of $C_2 \times Q_8$). It also checks instances only, which do not earn the mark `script` for the units concerned: the proposition on empty and finite products; the theorem on multisets for $n \le 4$ and $k \le 4$ (orbits, one multiplicity function and exactly one sorted tuple per orbit, and the count $\binom{n+k-1}{n}$); the general halves of the examples of left translation (all of $S_3$) and of the monoid of relations (associativity on a $2$-set by brute force); the minimality of the witnesses about images of intersections and about left inverses, for small sets; the Prüfer groups modelled by fractions with denominator $p^k$ for $p = 2, 3, 5$ and $k \le 3$, and $n \mapsto 2n$ on a window of $\mathbb{Z}$; the size conditions of Exercise 10 for sets of at most three points and its shift on a window of $\mathbb{N}$; the criterion of Exercise 16 for all relations from a $2$-set to a $2$- or $3$-set; the group of Exercise 17 for $n \le 3$; the conclusions of lines D and G of Exercise 14, and that a surjective map has at most one left inverse, for maps between sets of at most three points; and, with families modelled as sets of pairs, that a product with every factor $X$ is $X^I$, for index sets of at most three points, the empty one included. The statements and proofs, the witness to the false statement about the empty map, and the remark in Exercise 20(d) about abelian groups are not checked by the script.
