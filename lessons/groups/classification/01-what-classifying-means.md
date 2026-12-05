---
id: lesson.grp.classification.what-classifying-means
title: What it means to classify, and how invariants tell groups apart
cluster: grp.classification
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: An isomorphism is a bijective homomorphism. The proof of the five standard invariants uses that its inverse is again a homomorphism, and Proof B for cyclic groups uses the kernel of a homomorphism out of the integers.
  - id: grp.foundations.order-of-element
    reason: Proof A that the order is complete on cyclic groups uses that g^k = g^l exactly when the order of g divides k - l (or k = l, for an element of infinite order). The proof that an isomorphism preserves the order of each element uses the definition of the order as the least positive k with g^k = e.
  - id: grp.foundations.subgroup
    reason: Part 4 of the five standard invariants checks that the image of a subgroup under an isomorphism is a subgroup.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solutions of Exercises 1, 13 and 16 count the elements of each order in a cyclic group through its unique subgroup of each order.
  - id: grp.homs.first-isomorphism
    reason: Proof B that the order is complete on cyclic groups identifies a cyclic group with a quotient of the integers.
  - id: grp.cosets.centre
    reason: The order of the centre is one of the five standard invariants, and its proof shows that an isomorphism carries the centre onto the centre.
  - id: grp.cosets.lagrange
    reason: Proof B that A_4 has no subgroup of order 6 bounds |H ∩ V| and |P ∩ Q| by Lagrange's theorem, and Proof A and Exercise 4(ii) use it to get index 2 from the orders. The remark on groups of prime order uses it, and so do the solutions of Exercises 8, 11 and 15, where an element of a group of order 9 cannot have order 2 and an element of a group of order p^2 has order 1, p or p^2.
  - id: grp.cosets.index-two-normal
    reason: Proof A that A_4 has no subgroup of order 6 uses that a subgroup of index 2 is normal, so that the quotient by it is a group of order 2. The solution of Exercise 4(ii) uses the same fact for subgroups of order 6 of S_3 x C_2, and that of Exercise 5 uses it to see that the copy of S_3 in D_6 is normal.
  - id: grp.cosets.product-formula
    reason: Proof B that A_4 has no subgroup of order 6 counts the set HV, and the same proof counts PQ for two subgroups of order 3. The solutions of Exercises 5 and 15 count a product of two subgroups meeting in e to see that it is the whole group.
  - id: grp.products.direct-product
    reason: The groups C_2 x C_3, C_4 x C_2, S_3 x C_2, C_4 x C_4 and C_2 x Q_8 are external direct products, and their element orders are computed componentwise.
  - id: grp.zoo.a4
    reason: The elements of A_4 and their orders, used in the example separating A_4 from D_6 and in Exercise 4.
  - id: grp.zoo.dn
    reason: The rotations and reflections of D_6, used in the example separating A_4 from D_6 and in Exercises 5 and 8.
  - id: grp.zoo.d4
    reason: The element orders, subgroups and centre of D_4, used in the table of invariants, the false statements and Exercise 2.
  - id: grp.zoo.q8
    reason: The element orders and centre of Q_8, used in the false statements and in Exercises 2 and 12.
  - id: grp.zoo.s3
    reason: The element orders, subgroups and centre of S_3, used in the table of invariants and in Exercises 4, 5 and 8.
  - id: grp.zoo.v4
    reason: The Klein four-group, used in the opening pair, the false statement on groups of the same order and Exercise 14.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 5 recognises D_6 as an internal direct product, and the solution of Exercise 15 recognises a group of order p^2 without elements of order p^2 as one.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 15 starts from the fact that a group of order p^2 is abelian.
  - id: grp.abelian.finite-structure
    reason: The solution of Exercise 13 starts from the decomposition of a finite abelian group into cyclic groups of prime power order.
  - id: grp.zoo.dic3
    reason: The order statistics of the dicyclic group of order 12, used in Exercise 16(d).
  - id: grp.homs.automorphism-group
    reason: Exercise 14 treats Aut(G), the automorphisms of G under composition, as a group, and compares Aut(C_4) and Aut(V_4) as groups.
  - id: grp.permutations.sign
    reason: The solution of Exercise 4(ii) builds a subgroup of order 6 of S_3 x C_2 as the kernel of a homomorphism made from the sign map on S_3, which needs the sign map to be a homomorphism.
techniques: [tech.distinguish-by-an-invariant, tech.transport-structure-along-an-isomorphism, tech.count-elements-by-order, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.separate-existence-completeness-distinctness, tech.recognise-a-product-from-inside, tech.pin-down-a-map-by-generator-images, tech.argue-one-prime-at-a-time, tech.tabulate-and-guess, tech.check-well-definedness, tech.identify-a-quotient-by-a-surjection, tech.work-in-a-quotient]
connections:
  - from: grp.classification.order-complete-on-cyclic
    rel: equivalent-to
    to: grp.foundations.cyclic-classification
    reason: The statement that every cyclic group of order n is isomorphic to Z/n (or to Z if infinite) is equivalent to the statement that the order is complete on cyclic groups and takes every value; the theorem here is the second form, a fact about an invariant.
  - from: grp.classification.order-complete-on-cyclic
    rel: same-idea-as
    to: grp.free.rank
    reason: Both say that one cardinal number is a complete invariant on a family of groups, the order on cyclic groups and the rank on free groups, and in both the direction "equal numbers give isomorphic groups" is proved by an isomorphism built from a map on generators.
  - from: grp.classification.order-8
    rel: uses
    to: grp.classification.standard-invariants
    reason: The five groups of order 8 are shown to be pairwise non-isomorphic by counting their elements of each order and their centres.
  - from: grp.abelian.finite-structure
    rel: illuminates
    to: grp.classification.classification-problem
    reason: The structure theorem solves the classification problem for finite abelian groups. Its existence part gives the list, products of cyclic groups of prime power order, and its uniqueness part gives the complete invariant, the multiset of those prime powers.
  - from: grp.classification.false-order-statistics-complete
    rel: contrasts-with
    to: grp.abelian.finite-structure
    reason: The number of elements of each order is a complete invariant on finite abelian groups (Exercise 13, which uses the structure theorem) but not on finite groups in general (C_4 x C_4 and C_2 x Q_8).
  - from: grp.classification.order-up-to-7
    rel: illuminates
    to: grp.classification.false-agreeing-invariants-isomorphic
    reason: Forward reference. The list of the groups of order at most 7 has S_3 as its only non-abelian group, which is why the statement holds below order 8 and why order 8 is the smallest order of a witness.
  - from: grp.classification.order-8
    rel: illuminates
    to: grp.classification.false-involutions-complete-on-order-8
    reason: Forward reference. The list of the five groups of order 8 is what makes the count of elements of order 2 settle every pair of groups of order 8 except those with value 1, and it is the list run through in Exercise 11 and in the remark after Exercise 16(b).
  - from: grp.classification.order-up-to-15
    rel: illuminates
    to: grp.classification.false-order-statistics-complete
    reason: Forward reference. The list of the 28 groups of order at most 15 shows that the order statistics separate any two groups of the same order below 16, so that no witness is smaller than C_4 x C_4 and C_2 x Q_8.
  - from: grp.classification.order-up-to-15
    rel: illuminates
    to: grp.classification.eg-a4-not-d6
    reason: Forward reference. Running through the list of the 28 groups of order at most 15 shows that A_4 is the only one without a subgroup of some order dividing its order, so it is the smallest witness that the converse of Lagrange's theorem fails.
checks:
  scripts: [checks/invariants.py]
  attack: {date: 2026-12-04, objections: 17, open: 0}
---

# What it means to classify, and how invariants tell groups apart

Throughout, groups are written multiplicatively with identity $e$, except that $\mathbb{Z}$, $\mathbb{Q}$ and the integers modulo $n$, written $\mathbb{Z}/n$, are written additively. $C_n$ is the cyclic group of order $n$, $D_n$ the dihedral group of order $2n$, and $G \cong H$ means that $G$ and $H$ are isomorphic: there is a bijective homomorphism from $G$ to $H$ ([[grp.homs.homomorphism]]).

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-same-and-different check=attacked,script -->
**Two questions of the form "are these the same group?", settled in opposite directions.**

*Case 1: $C_6$ and $C_2 \times C_3$.* Write $C_6$ as $\mathbb{Z}/6$ and $C_2 \times C_3$ as the set of pairs $(a, b)$ with $a \in \mathbb{Z}/2$ and $b \in \mathbb{Z}/3$, added componentwise. Define $f(k) = (k \bmod 2,\ k \bmod 3)$. Reducing a sum modulo $2$ gives the sum of the reductions, and the same holds modulo $3$, so $f(k + l) = f(k) + f(l)$: $f$ is a homomorphism. Its values are

$$f(0) = (0, 0),\quad f(1) = (1, 1),\quad f(2) = (0, 2),\quad f(3) = (1, 0),\quad f(4) = (0, 1),\quad f(5) = (1, 2).$$

These are six different pairs, and there are only six pairs, so $f$ is a bijection. Hence $C_6 \cong C_2 \times C_3$, although the two were written down quite differently.

*Case 2: $C_4$ and $V_4$.* Both have four elements. Count the solutions of $x^2 = e$, which in additive notation reads $2x = 0$. In $\mathbb{Z}/4$ they are $0$ and $2$: two solutions. In $V_4 = C_2 \times C_2$ every element satisfies $2x = 0$: four solutions. Suppose $\varphi : C_4 \to V_4$ were an isomorphism. If $x^2 = e$ then $\varphi(x)^2 = \varphi(x^2) = \varphi(e) = e$, so $\varphi$ would carry the solutions in $C_4$ injectively into the solutions in $V_4$; applying the same argument to the inverse isomorphism, it would carry them onto. Two solutions cannot be carried bijectively onto four. So $C_4 \not\cong V_4$.

**Prompt.** What kind of evidence settled Case 1, and what kind settled Case 2? Could the kind of evidence used in one case have settled the other?

<details>
<summary>What the two cases share, and where they differ</summary>

Both cases ask whether an isomorphism exists, and both are settled by a fact about all the elements at once. But the evidence is of opposite kinds.

In Case 1 the evidence is a *construction*: one map, checked to be a bijective homomorphism. A single map suffices to prove that the groups are the same.

In Case 2 the evidence is an *obstruction*: a number (the count of solutions of $x^2 = e$) that every isomorphism would have to preserve, and which differs. It rules out every map at once, without examining any of them.

Neither kind can do the other's work. Agreement of a number like this proves nothing: $C_6$ and $C_2 \times C_3$ agree on it, but so do $C_9$ and $C_3 \times C_3$ (no solutions other than $e$ in either), and those two are not isomorphic, since $C_9$ has an element of order $9$ and $C_3 \times C_3$ has none. And a map that fails to be an isomorphism proves nothing about the other maps. The lesson is about the second kind of evidence, and about when it can be made strong enough to do the work of the first.

</details>

## Statements

<!-- unit: kind=definition id=grp.classification.isomorphism-invariant check=attacked -->
**Definition (isomorphism invariant; complete invariant).** Let $\mathcal{F}$ be a family of groups. An *isomorphism invariant* on $\mathcal{F}$, or simply an *invariant*, is a rule $I$ that assigns to each group $G$ in $\mathcal{F}$ a value $I(G)$ (a number, a yes or no, a table, a function, another group up to isomorphism) such that

$$G \cong H \implies I(G) = I(H) \qquad \text{for all } G, H \in \mathcal{F} .$$

The invariant is *complete* on $\mathcal{F}$ if the converse also holds: $I(G) = I(H)$ implies $G \cong H$. So a complete invariant takes one value on each isomorphism class and different values on different classes.

Two consequences are built into the definition. *Different values prove that two groups are not isomorphic*: that is the contrapositive of the implication displayed. *Equal values prove nothing*, unless the invariant is known to be complete on a family containing both groups. To prove that two groups are isomorphic one needs either an isomorphism or a complete invariant.

<!-- unit: kind=definition id=grp.classification.classification-problem check=attacked -->
**Definition (the classification problem).** To *classify* a family $\mathcal{F}$ of groups is to give

1. a list of groups in $\mathcal{F}$ such that every group in $\mathcal{F}$ is isomorphic to exactly one group on the list, and
2. a method that, given a group in $\mathcal{F}$ (by a multiplication table, by permutations, by matrices, by generators and relations), decides which group on the list it is isomorphic to.

Equivalently: a complete invariant on $\mathcal{F}$, together with the set of values it takes, a group realising each value, and a way to compute the value of a given group. Item 1 alone splits into three claims: each group on the list lies in $\mathcal{F}$, every group of $\mathcal{F}$ is isomorphic to one on the list, and no two on the list are isomorphic.

The problem is solved for some families and open for others. It is solved for cyclic groups (the theorem below), for finite abelian groups ([[grp.abelian.finite-structure]]), for groups of order $p$, $p^2$ and $pq$ with $p, q$ primes ([[grp.sylow.order-pq]]), and for each small order taken one at a time, which is what this cluster does. For finite groups in general no usable list is known, and the census below shows why none is expected: the number of groups of order $2^n$ grows far faster than anything a list could describe one by one. For groups given by finitely many generators and relations it is a theorem, proved by Adian and by Rabin in the 1950s, that there is no general method even to decide whether such a group is trivial; that statement is reported here and not proved in this library.

*History, as reported and not checked here.* In 1854 Cayley, in the paper that first defined a group abstractly, found the groups of order at most $6$. Determining the groups of each order became a long project; the groups of every order up to $100$ were known by about 1980. Some orders cost nothing: a group of order $1$ is trivial, and a group of prime order $p$ is cyclic, because any element other than $e$ generates a subgroup whose order divides $p$ by [[grp.cosets.lagrange]] and is not $1$. That settles the orders $1, 2, 3, 5, 7, 11, 13$ among those up to $15$. Other orders take real work: there are exactly five groups of order $12$ ([[grp.classification.order-12]]), and proving that there are no others occupies two lessons of this cluster.

<!-- unit: kind=theorem id=grp.classification.order-complete-on-cyclic check=attacked -->
**Theorem (the order is complete on cyclic groups).** On the family of all groups, the order $|G|$, taking values in $\lbrace 1, 2, 3, \dots \rbrace \cup \lbrace \infty \rbrace$, is an isomorphism invariant. On the family of cyclic groups it is complete, and every value occurs: two cyclic groups of the same order are isomorphic, $\mathbb{Z}/n$ is a cyclic group of order $n$ for each $n \ge 1$, and $\mathbb{Z}$ is a cyclic group of infinite order. On the family of all groups the order is not complete.

<!-- unit: kind=theorem id=grp.classification.standard-invariants check=attacked -->
**Theorem (five standard invariants).** Let $\varphi : G \to H$ be an isomorphism. Then:

1. $|G| = |H|$;
2. $G$ is abelian if and only if $H$ is abelian;
3. $|\varphi(g)| = |g|$ for every $g \in G$, and so, for each $d \in \lbrace 1, 2, 3, \dots \rbrace \cup \lbrace \infty \rbrace$, $G$ and $H$ have the same number of elements of order $d$;
4. for each positive integer $n$, $G$ and $H$ have the same number of subgroups of order $n$;
5. $\varphi(Z(G)) = Z(H)$, so the centres have the same order.

Here "the same number" means that there is a bijection between the two sets, so it holds for infinite sets too. In particular, each of the following is an isomorphism invariant on the family of all groups: the order; being abelian; the function $d \mapsto$ (number of elements of order $d$), which we call the *order statistics* of the group; the function $n \mapsto$ (number of subgroups of order $n$); and the order of the centre.

## Proofs

<!-- unit: kind=proof id=grp.classification.order-complete-on-cyclic.proof-map-the-generator of=grp.classification.order-complete-on-cyclic check=attacked -->
**Proof A: send a generator to a generator.**

*Idea.* In a cyclic group $\langle g \rangle$, whether two powers $g^k$ and $g^l$ are equal depends only on the order of $g$. So if $\langle h \rangle$ has the same order, the rule $g^k \mapsto h^k$ makes sense and is an isomorphism.

*The order is an invariant.* An isomorphism is a bijection, and sets in bijection have the same number of elements.

*Completeness.* Let $G = \langle g \rangle$ and $H = \langle h \rangle$ be cyclic with $|G| = |H|$. The order of a generator is the order of the group it generates, so $|g| = |h|$; call it $n$. For integers $k$ and $l$,

$$g^k = g^l \iff g^{k - l} = e \iff h^{k-l} = e \iff h^k = h^l .$$

The middle step holds by [[grp.foundations.order-of-element]]: if $n$ is finite, $g^{k-l} = e$ exactly when $n$ divides $k - l$, and the same holds for $h$, whose order is also $n$; if $n$ is infinite, $g^{k-l} = e$ exactly when $k = l$, and again the same holds for $h$. Define $\varphi : G \to H$ by $\varphi(g^k) = h^k$. Every element of $G$ is a power of $g$, possibly in many ways; by the forward direction of the chain, two ways of writing one element give the same value, so $\varphi$ is well defined. By the backward direction, $\varphi$ is injective. Every element of $H$ is some $h^k = \varphi(g^k)$, so $\varphi$ is surjective. Finally $\varphi(g^k g^l) = \varphi(g^{k+l}) = h^{k+l} = h^k h^l = \varphi(g^k)\varphi(g^l)$, so $\varphi$ is a homomorphism. Hence $G \cong H$.

*Every value occurs.* $\mathbb{Z}/n$ is generated by $1$ and has $n$ elements; $\mathbb{Z}$ is generated by $1$ and is infinite.

*Not complete on all groups.* $C_4$ and $V_4$ both have order $4$ and are not isomorphic, by Case 2 of the opening pair. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.homs.homomorphism]], [[grp.classification.pair-same-and-different]].
*Packaging.* Direct: an explicit isomorphism.

<!-- unit: kind=proof id=grp.classification.order-complete-on-cyclic.proof-quotient-of-the-integers of=grp.classification.order-complete-on-cyclic check=attacked -->
**Proof B of completeness: every cyclic group is a quotient of $\mathbb{Z}$.**

*Idea.* Compare each cyclic group with one standard group, $\mathbb{Z}/n$ or $\mathbb{Z}$, instead of with each other.

Let $G = \langle g \rangle$ have order $n \in \lbrace 1, 2, \dots \rbrace \cup \lbrace \infty \rbrace$. The map $\varepsilon : \mathbb{Z} \to G$, $\varepsilon(k) = g^k$, is a homomorphism by the law of exponents $g^{k + l} = g^k g^l$, and it is surjective because $G$ is generated by $g$. Its kernel is the set of $k$ with $g^k = e$, which by [[grp.foundations.order-of-element]] is $n\mathbb{Z}$ if $n$ is finite and $\lbrace 0 \rbrace$ if $n$ is infinite. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $G \cong \mathbb{Z}/n$ in the first case and $G \cong \mathbb{Z}$ in the second. So any two cyclic groups of order $n$ are isomorphic to the same standard group, and so to each other, because a composite of isomorphisms and the inverse of an isomorphism are isomorphisms. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct: reduction to a standard model.

**Comparing the two proofs.** Both rest on one fact: the exponents $k$ with $g^k = e$ are the multiples of the order of $g$. Proof A uses it to build the isomorphism between two given groups; Proof B uses it to identify each group with a quotient of $\mathbb{Z}$, so it also produces the list of the classification ($\mathbb{Z}/n$ for each $n \ge 1$, and $\mathbb{Z}$) at the same stroke. Proof B is the pattern that generalises: every group is a quotient of a free group ([[grp.free.every-group-a-quotient]]), and that is where presentations come from. Proof A is the pattern of a map defined on generators, which reappears whenever two presentations are compared ([[grp.free.von-dyck]]). By the standard of this library they are one idea in two packagings.

<!-- unit: kind=proof id=grp.classification.standard-invariants.proof-carry-across of=grp.classification.standard-invariants check=attacked -->
**Proof of the five standard invariants: carry each property across.**

*Idea.* An isomorphism renames the elements and keeps the multiplication. Anything defined from the multiplication alone is renamed with them.

First, the inverse $\varphi^{-1} : H \to G$ is also an isomorphism. It is a bijection; for $x, y \in H$, applying $\varphi$ to $\varphi^{-1}(x)\varphi^{-1}(y)$ gives $xy$, because $\varphi$ is a homomorphism, and applying $\varphi$ to $\varphi^{-1}(xy)$ also gives $xy$; since $\varphi$ is injective, $\varphi^{-1}(xy) = \varphi^{-1}(x)\varphi^{-1}(y)$. So in each part it is enough to prove one direction, or one inclusion, and then apply it to $\varphi^{-1}$.

Also $\varphi(e) = e$: from $\varphi(e) = \varphi(ee) = \varphi(e)\varphi(e)$, multiply by $\varphi(e)^{-1}$. And $\varphi(g^k) = \varphi(g)^k$ for $k \ge 1$, by induction on $k$ from $\varphi(g^{k}) = \varphi(g^{k-1})\varphi(g)$.

1. $\varphi$ is a bijection from $G$ to $H$.

2. Let $G$ be abelian and $x, y \in H$. Since $\varphi$ is surjective, $x = \varphi(a)$ and $y = \varphi(b)$ for some $a, b \in G$, and $xy = \varphi(ab) = \varphi(ba) = yx$. So $H$ is abelian. The converse is the same argument for $\varphi^{-1}$.

3. Let $g \in G$ and $k \ge 1$. Then $g^k = e$ if and only if $\varphi(g^k) = \varphi(e)$, because $\varphi$ is injective; that is, if and only if $\varphi(g)^k = e$. So the positive integers $k$ with $g^k = e$ are exactly those with $\varphi(g)^k = e$. The order of an element is the least such $k$, or $\infty$ if there is none ([[grp.foundations.order-of-element]]), so $|\varphi(g)| = |g|$. Hence $\varphi$ maps the set of elements of order $d$ in $G$ into the set of elements of order $d$ in $H$, injectively, and $\varphi^{-1}$ maps the second set into the first. These two maps are inverse to each other, so the sets are in bijection.

4. Let $K \le G$. Then $\varphi(K)$ is a subgroup of $H$: it contains $\varphi(e) = e$, and for $a, b \in K$ we have $\varphi(a)\varphi(b)^{-1} = \varphi(ab^{-1}) \in \varphi(K)$, using $\varphi(b^{-1}) = \varphi(b)^{-1}$, which holds because $\varphi(b)\varphi(b^{-1}) = \varphi(e) = e$. Since $\varphi$ is injective, $|\varphi(K)| = |K|$. So $K \mapsto \varphi(K)$ sends subgroups of order $n$ of $G$ to subgroups of order $n$ of $H$, and $L \mapsto \varphi^{-1}(L)$ goes back; the two are inverse to each other.

5. Let $z \in Z(G)$ and $h \in H$. Since $\varphi$ is surjective, $h = \varphi(g)$ for some $g \in G$. Then $\varphi(z) h = \varphi(zg) = \varphi(gz) = h \varphi(z)$, so $\varphi(z) \in Z(H)$ ([[grp.cosets.centre]]). This shows $\varphi(Z(G)) \subseteq Z(H)$. The same argument for $\varphi^{-1}$ gives $\varphi^{-1}(Z(H)) \subseteq Z(G)$, and applying $\varphi$ to both sides gives $Z(H) \subseteq \varphi(Z(G))$. So $\varphi(Z(G)) = Z(H)$, and since $\varphi$ is injective the centres have the same order. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.foundations.order-of-element]], [[grp.foundations.subgroup]], [[grp.cosets.centre]].
*Packaging.* Direct, five times over.

The five parts are one idea applied five times, so no second proof by a different idea is offered. The same idea proves that any property or quantity defined from the multiplication alone is an invariant: the number of conjugacy classes, the number of homomorphisms to $C_2$, the smallest size of a generating set, the isomorphism class of the automorphism group. Exercises 3 and 14 take up some of these.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-invariant-table check=attacked,script -->
**Example (the five invariants on two pairs).** Take $C_6$ against $S_3$, and $C_4 \times C_2$ against $D_4$, where $D_4 = \langle r, s \rangle$ is the group of the eight symmetries of a square, $r$ a quarter turn and $s$ a reflection. The values are:

| | $C_6$ | $S_3$ | $C_4 \times C_2$ | $D_4$ |
|---|---|---|---|---|
| order | 6 | 6 | 8 | 8 |
| abelian | yes | no | yes | no |
| elements of order 1 | 1 | 1 | 1 | 1 |
| elements of order 2 | 1 | 3 | 3 | 5 |
| elements of order 3 | 2 | 2 | 0 | 0 |
| elements of order 4 | 0 | 0 | 4 | 2 |
| elements of order 6 | 2 | 0 | 0 | 0 |
| subgroups of order 2 | 1 | 3 | 3 | 5 |
| subgroups of order 3 | 1 | 1 | 0 | 0 |
| subgroups of order 4 | 0 | 0 | 3 | 3 |
| order of the centre | 6 | 1 | 8 | 2 |

Each group also has exactly one subgroup of order $1$ and one equal to itself. The entries come from the elements: in $S_3$ the three transpositions have order $2$ and the two $3$-cycles order $3$, and only the identity commutes with everything; in $D_4$ the four reflections and the half turn $r^2$ have order $2$, $r$ and $r^3$ have order $4$, and the centre is $\lbrace e, r^2 \rbrace$; in $C_4 \times C_2$ an element $(a, b)$ has order the least common multiple of the orders of $a$ and $b$. A subgroup of order $2$ is $\lbrace e, t \rbrace$ for an element $t$ of order $2$, so the two rows on order $2$ agree in every group, and a subgroup of order $3$ holds exactly two elements of order $3$.

In both pairs the first row to differ is "abelian", and the order statistics and the centre separate them as well. One row agrees where the groups differ: $C_4 \times C_2$ and $D_4$ each have three subgroups of order $4$. The kinds differ (two cyclic and one not in $C_4 \times C_2$; one cyclic and two not in $D_4$), but the count alone does not see that.

<!-- unit: kind=example id=grp.classification.eg-a4-not-d6 check=attacked,script -->
**Example ($A_4$ is not $D_6$).** $A_4$ is the group of even permutations of $1, 2, 3, 4$; its twelve elements are the identity, the three products of two disjoint transpositions (order $2$) and the eight $3$-cycles (order $3$) ([[grp.zoo.a4]]). $D_6$ is the group of the twelve symmetries of a regular hexagon: six rotations $e, r, \dots, r^5$, with $r$ a sixth of a turn, and six reflections ([[grp.zoo.dn]]). Both have order $12$ and neither is abelian. They are not isomorphic, because the number of subgroups of order $6$ separates them.

*$D_6$ has a subgroup of order $6$.* The rotations form the cyclic subgroup $\langle r \rangle$ of order $6$. (There are two more: $\lbrace e, r^2, r^4 \rbrace$ together with either set of three alternate reflections.)

*$A_4$ has no subgroup of order $6$.* Two proofs, with different ideas. Suppose $H \le A_4$ with $|H| = 6$.

*Proof A: squares fall into a subgroup of index $2$.* $H$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $A_4 / H$ is a group of order $2$. In a group of order $2$ every square is the identity, so for every $g \in A_4$ we have $(gH)^2 = H$, that is $g^2 \in H$. Now let $c$ be a $3$-cycle. Then $c^3 = e$, so $c = c^4 = (c^2)^2$ is the square of the element $c^2$, and so $c \in H$. Thus $H$ contains all eight $3$-cycles and $e$: nine elements, more than $6$. This is a contradiction.

*Proof B: count elements of each order inside $H$.* Let $V$ be the set consisting of $e$ and the three products of two disjoint transpositions. It is a subgroup of order $4$: the product of any two different elements of order $2$ in $V$ is the third, and each squares to $e$. The set $HV = \lbrace hv : h \in H,\ v \in V \rbrace$ lies in $A_4$, so by [[grp.cosets.product-formula]]

$$12 \ge |HV| = \frac{|H| \cdot |V|}{|H \cap V|} = \frac{24}{|H \cap V|},$$

so $|H \cap V| \ge 2$. But $H \cap V$ is a subgroup of both $H$ and $V$, so its order divides $6$ and $4$ by [[grp.cosets.lagrange]], hence divides $2$. So $|H \cap V| = 2$. Every element of order $2$ in $A_4$ lies in $V$, so $H$ contains exactly one element of order $2$. Elements of $A_4$ have order $1$, $2$ or $3$, so the other four elements of $H$ have order $3$. If $x \in H$ has order $3$, then $\langle x \rangle = \lbrace e, x, x^2 \rbrace$ lies in $H$, because $H$ is closed under multiplication, and $x^2 = x^{-1}$ also has order $3$; so each element of order $3$ in $H$ lies, together with its inverse, in a subgroup of order $3$ contained in $H$. Each subgroup of order $3$ contains exactly two elements of order $3$, and two different subgroups of order $3$ meet only in $e$ (their intersection has order dividing $3$ and less than $3$). So the four elements of order $3$ in $H$ fall into two pairs $\lbrace x, x^{-1} \rbrace$, each pair making up with $e$ a subgroup of order $3$ inside $H$; call these two subgroups $P$ and $Q$. Then by [[grp.cosets.product-formula]] the set $PQ \subseteq H$ has $3 \cdot 3 / 1 = 9$ elements, more than $6$. This is a contradiction.

So $D_6 \not\cong A_4$ by [[grp.classification.standard-invariants]], part 4. Other invariants separate them too: $D_6$ has elements of order $6$ ($r$ and $r^5$) and $A_4$ has none, and $Z(D_6) = \lbrace e, r^3 \rbrace$ has order $2$ while $Z(A_4)$ is trivial.

*Comparing the two proofs.* Proof A uses only that a subgroup of index $2$ contains every square, so it shows more: a finite group in which the squares make up more than half the elements has no subgroup of index $2$. Proof B uses the orders of the elements and the size of a product of subgroups; it is the pattern of counting elements until no room is left, which returns when Sylow subgroups are counted. Neither uses the other's fact. The statement is [[grp.permutations.a4-no-subgroup-of-order-6]], and it shows that the converse of Lagrange's theorem fails. *Forward reference:* that $A_4$ is the smallest such witness rests on the list of the groups of order at most $15$, proved later in this cluster ([[grp.classification.order-up-to-15]]); it is not used here.

<!-- unit: kind=false-statement id=grp.classification.false-same-order-isomorphic check=attacked,script -->
**False: "two groups of the same order are isomorphic."**

*Why it is tempting.* It holds for every order up to $3$, for every prime order, and for cyclic groups (this is [[grp.classification.order-complete-on-cyclic]]).

*Witness.* $C_4$ and $V_4$, both of order $4$. $C_4$ has an element of order $4$ and $V_4$ has none. This is the smallest witness, because each of the orders $1$, $2$ and $3$ has only one group, the trivial group and the groups of prime order being cyclic.

*Where the argument fails.* The theorem on cyclic groups uses its hypothesis in the first step of Proof A: a generator of each group is needed to define the map $g^k \mapsto h^k$. $V_4$ has no generator. This is the hypothesis "cyclic" dropped, and the witness shows it is needed.

<!-- unit: kind=false-statement id=grp.classification.false-agreeing-invariants-isomorphic check=attacked,script -->
**False: "two non-abelian groups of the same order whose centres have the same order are isomorphic."**

*Why it is tempting.* Three invariants agreeing at once feels like a lot of evidence. And below order $8$ the statement is true: two non-abelian groups of order less than $8$ both have order $6$ and are both isomorphic to $S_3$. *Forward reference:* that $S_3$ is, up to isomorphism, the only non-abelian group of order less than $8$ is proved later in this cluster ([[grp.classification.order-up-to-7]]); nothing in this lesson depends on it.

*Witness.* $D_4$ and $Q_8$ ([[grp.zoo.d4]], [[grp.zoo.q8]]). Both have order $8$, neither is abelian, and both centres have order $2$: $Z(D_4) = \lbrace e, r^2 \rbrace$ and $Z(Q_8) = \lbrace 1, -1 \rbrace$. But $D_4$ has five elements of order $2$ and $Q_8$ has one. By the forward reference above, order $8$ is the smallest possible order of a witness.

*Where the argument fails.* There is no argument: agreement of three invariants is not a proof of anything, unless together they form an invariant known to be complete on a family containing both groups. Exercise 8 is a proof that makes this step.

<!-- unit: kind=false-statement id=grp.classification.false-involutions-complete-on-order-8 check=attacked,script -->
**False: "among groups of order 8, the number of elements of order 2 is a complete invariant."**

*Why it is tempting.* The five groups $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$ have $1$, $3$, $7$, $5$ and $1$ elements of order $2$. Four of the five values are different. *Forward reference:* that these five are, up to isomorphism, all the groups of order $8$ is proved later in this cluster ([[grp.classification.order-8]]); the witness below does not depend on it.

*Witness.* $C_8$ and $Q_8$ each have exactly one element of order $2$. They are not isomorphic: $C_8$ is abelian and $Q_8$ is not.

*Where the argument fails.* Four different values among five groups leave one value shared. Equal values prove isomorphism only for values that no two classes share, and only once the list of the family is known: given the list of the groups of order $8$, two groups of order $8$ with $3$, $5$ or $7$ elements of order $2$ are isomorphic. For a pair with the shared value $1$, another invariant is needed. Here the number of elements of order $4$ (two in $C_8$, six in $Q_8$) separates them.

<!-- unit: kind=false-statement id=grp.classification.false-order-statistics-complete check=attacked,script -->
**False: "two finite groups with the same number of elements of each order are isomorphic."**

*Why it is tempting.* On finite abelian groups the order statistics form a complete invariant (Exercise 13), and they separate the groups of each order up to $15$ (a forward reference; see below).

*Witness.* $C_4 \times C_4$ and $C_2 \times Q_8$, both of order $16$. In each, one element has order $1$, three have order $2$ and twelve have order $4$ (Exercise 12 does the count). The first is abelian and the second is not, since $Q_8$ is not, so they are not isomorphic. *Forward reference:* no smaller witness exists. This rests on the list of the $28$ groups of order at most $15$, proved later in this cluster ([[grp.classification.order-up-to-15]]): running through it, any two groups of the same order have different order statistics. Nothing in this lesson depends on it.

*Where the argument fails.* The order statistics record which elements have which order, but nothing about how elements multiply with one another; whether two elements commute is invisible to them. The proof of completeness on abelian groups in Exercise 13 uses the structure theorem for finite abelian groups, and that is the step that has no analogue here.

<!-- unit: kind=example id=grp.classification.eg-census-of-small-groups check=attacked -->
**Example (how many groups there are: a census).** Write the number of groups of order $n$, counted up to isomorphism, in a table. The row labelled $10a$ and the column labelled $+b$ hold the number for $n = 10a + b$.

| | +0 | +1 | +2 | +3 | +4 | +5 | +6 | +7 | +8 | +9 |
|---|---|---|---|---|---|---|---|---|---|---|
| **0** | – | 1 | 1 | 1 | 2 | 1 | 2 | 1 | 5 | 2 |
| **10** | 2 | 1 | 5 | 1 | 2 | 1 | 14 | 1 | 5 | 1 |
| **20** | 5 | 2 | 2 | 1 | 15 | 2 | 2 | 5 | 4 | 1 |
| **30** | 4 | 1 | 51 | 1 | 2 | 1 | 14 | 1 | 2 | 2 |
| **40** | 14 | 1 | 6 | 1 | 4 | 2 | 2 | 1 | 52 | 2 |

So there are $28$ groups of order at most $15$ and $93$ of order at most $31$.

*Where the numbers come from.* These values are reported from the Small Groups Library of Besche, Eick and O'Brien, not derived here; that is why this unit is not marked `script`. Several of them are theorems of this library or of this cluster, and the table agrees with each: a group of prime order is cyclic, so $1$ at every prime; there are $2$ groups of order $p^2$ for each prime $p$ (Exercise 15), at $4, 9, 25, 49$; for primes $p < q$ there is $1$ group of order $pq$ if $p$ does not divide $q - 1$ and $2$ if it does ([[grp.sylow.order-pq]]), at $15, 33, 35$ and at $6, 10, 14, 21, 22, 26, 34, 38, 39, 46$; there are $5$ groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]), at $8$ and $27$; and there are $5$ groups of order $12$ ([[grp.classification.order-12]]). The two largest entries, $51$ at $32$ and $52$ at $48$, are at the only orders in the table divisible by $16$ apart from $16$ itself, where there are $14$. The lesson on orders 16 to 31 takes the counting further.

*Far beyond the table.* The Small Groups Library, completed around 2000 to 2002, holds every group of order at most $2000$, except that the groups of order $1024$ were counted but are too many to store. As published with the library, there are $49{,}910{,}529{,}484$ groups of order at most $2000$, and $49{,}487{,}365{,}422$ of them have order $1024$. A recount by Burrell (2021) corrected the number of order $1024$ to $49{,}487{,}367{,}289$, which raises the total to $49{,}910{,}531{,}351$; the two figures move by the same $1{,}867$. On either count more than $99$ per cent of the groups of order at most $2000$ have order exactly $1024$ (about $99.2$ per cent), and all the other orders together contribute $423{,}164{,}062$ groups. When the library was built, $2048$ was the first order whose groups were left uncounted. These figures are reported, not checked by this library; the check script asserts only the arithmetic relating them.

The census is why the classification problem is open for finite groups in general and closed order by order: the groups of a small order can be listed with proof, and that is the work of the rest of this cluster, but a list of the groups of order $1024$ is not something a person can read.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of $C_4 \times C_4$, $C_2 \times C_8$ and $C_{16}$, count the elements of each order. Are any two of the three groups isomorphic?

<details>
<summary>Solution</summary>

**Answer.** $C_4 \times C_4$: one element of order $1$, three of order $2$, twelve of order $4$. $C_2 \times C_8$: one of order $1$, three of order $2$, four of order $4$, eight of order $8$. $C_{16}$: one of order $1$, one of order $2$, two of order $4$, four of order $8$, eight of order $16$. No two are isomorphic.

Write each group additively. In a cyclic group $\mathbb{Z}/m$, the elements of order $d$, for $d$ dividing $m$, are the generators of its unique subgroup of order $d$, and there are $\varphi(d)$ of them, where $\varphi$ is Euler's function ([[grp.foundations.subgroups-of-cyclic]]). That gives the row for $C_{16}$: $\varphi(1), \varphi(2), \varphi(4), \varphi(8), \varphi(16) = 1, 1, 2, 4, 8$.

In a direct product, $(a, b)$ has order the least common multiple of the orders of $a$ and $b$. In $C_4 \times C_4$, $2(a, b) = 0$ exactly when $2a = 0$ and $2b = 0$, which leaves $2 \times 2 = 4$ elements of order at most $2$; so three have order $2$, and the remaining twelve have order $4$, since every element satisfies $4(a, b) = 0$. In $C_2 \times C_8$, the elements killed by $2$ are the $2 \times 2 = 4$ pairs with $b \in \lbrace 0, 4 \rbrace$, those killed by $4$ are the $2 \times 4 = 8$ pairs with $b$ even, and all $16$ are killed by $8$; so the counts of orders $1, 2, 4, 8$ are $1$, $4 - 1 = 3$, $8 - 4 = 4$ and $16 - 8 = 8$.

The three rows differ (only $C_{16}$ has an element of order $16$, and only $C_2 \times C_8$ has elements of order $8$ but none of order $16$), so by [[grp.classification.standard-invariants]] no two of the groups are isomorphic.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same count, made for every product of cyclic groups of prime power order, shows that the order statistics are complete on finite abelian groups (Exercise 13). The groups of order $8$ are told apart the same way in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.02 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 2.** Decide whether $D_4$ and $Q_8$ are isomorphic, and prove your answer.

<details>
<summary>Solution</summary>

**Answer.** They are not isomorphic.

Write $D_4 = \langle r, s \rangle$ with $r$ a quarter turn of a square and $s$ a reflection, and $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$ and $ij = k$.

In $D_4$ the elements of order $2$ are the half turn $r^2$ and the four reflections $s, rs, r^2 s, r^3 s$: five of them. In $Q_8$ the element $-1$ has order $2$, and each of $\pm i, \pm j, \pm k$ squares to $-1 \ne 1$, so has order $4$; the element $1$ has order $1$. So $Q_8$ has exactly one element of order $2$.

An isomorphism preserves the number of elements of order $2$ ([[grp.classification.standard-invariants]], part 3), and five is not one. So $D_4 \not\cong Q_8$. $\blacksquare$

A second invariant gives the same verdict: $Q_8$ has three cyclic subgroups of order $4$ ($\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$), and $D_4$ has one ($\langle r \rangle$), because $r$ and $r^3$ are its only elements of order $4$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The same two groups are the witness for [[grp.classification.false-agreeing-invariants-isomorphic]]; the order, the centre and being non-abelian all agree, so a finer invariant is needed. All five groups of order $8$ are separated this way in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** For each rule below, say whether it is an isomorphism invariant on the family of all groups (in (d), on the family of subgroups of $S_4$). Give a proof or a witness.

(a) $G \mapsto$ the order of $Z(G)$.
(b) $G \mapsto$ the number of elements in a generating set of $G$.
(c) $G \mapsto$ the smallest number of elements that generate $G$.
(d) $G \mapsto$ yes if the permutation $(1\,2)$ lies in $G$, no if not.
(e) $G \mapsto$ the number of homomorphisms from $G$ to $C_2$.
(f) $G \mapsto$ the number of cyclic subgroups of $G$.

<details>
<summary>Solution</summary>

**Answer.** (a) Yes. (b) No. (c) Yes. (d) No. (e) Yes. (f) Yes.

Throughout, $\varphi : G \to H$ is an isomorphism; $\varphi^{-1}$ is one too.

(a) This is [[grp.classification.standard-invariants]], part 5.

(b) This is not even a rule that gives one value to each group, since a group has many generating sets. $\mathbb{Z}/6$ is generated by $\lbrace 1 \rbrace$ and also by $\lbrace 2, 3 \rbrace$, because $3 - 2 = 1$. So the "value" depends on a choice, and the same group gets $1$ and $2$.

(c) If $S$ generates $G$ then $\varphi(S)$ generates $H$: the subgroup generated by $\varphi(S)$ contains $\varphi$ of every product of elements of $S$ and their inverses, and those products make up $G$, so it contains $\varphi(G) = H$. And $\varphi(S)$ has as many elements as $S$, since $\varphi$ is injective. So the smallest size for $H$ is at most that for $G$, and applying the same to $\varphi^{-1}$ gives equality.

(d) The subgroups $\langle (1\,2) \rangle$ and $\langle (3\,4) \rangle$ of $S_4$ both have order $2$, so both are cyclic of order $2$ and are isomorphic ([[grp.classification.order-complete-on-cyclic]]). The first contains $(1\,2)$ and the second does not. The rule depends on how the group sits inside $S_4$, not on the group.

(e) The rule $\psi \mapsto \psi \circ \varphi$ sends a homomorphism $\psi : H \to C_2$ to a homomorphism $G \to C_2$, and $\chi \mapsto \chi \circ \varphi^{-1}$ sends them back. The two rules are inverse to each other, so the two sets of homomorphisms are in bijection. (This invariant separates $C_4$, with two such homomorphisms, from $V_4$, with four.)

(f) A subgroup $K$ is cyclic exactly when $K = \langle g \rangle$ for some $g$, and then $\varphi(K) = \langle \varphi(g) \rangle$ is cyclic. The bijection $K \mapsto \varphi(K)$ between the subgroups of $G$ and of $H$, from the proof of [[grp.classification.standard-invariants]], part 4, therefore restricts to a bijection between the cyclic subgroups, its inverse $L \mapsto \varphi^{-1}(L)$ also preserving cyclicity.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (c), (e) and (f). Parts (b) and (d) are settled by witnesses, found by asking whether the rule refers to anything other than the multiplication.

**Where else.** Transporting a property along an isomorphism is the proof of [[grp.classification.standard-invariants]] and of [[grp.homs.characteristic-subgroup]]. The invariant in (f) returns in Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** The groups $S_3 \times C_2$ and $A_4$ both have order $12$ and neither is abelian. For each group compute (i) the order of the centre, (ii) the number of subgroups of order $6$, and (iii) the number of elements of order $6$. Which of the three invariants separate the two groups?

<details>
<summary>Solution</summary>

**Answer.** (i) $2$ and $1$. (ii) Three and none. (iii) $2$ and $0$. All three separate them.

(i) In a direct product, $(a, b)$ commutes with everything exactly when $a$ commutes with everything in $S_3$ and $b$ with everything in $C_2$, so $Z(S_3 \times C_2) = Z(S_3) \times C_2$. Only the identity of $S_3$ commutes with every element (a transposition fails to commute with a $3$-cycle, and two different transpositions do not commute), so the centre is $\lbrace e \rbrace \times C_2$, of order $2$. In $A_4$, conjugation by $c = (1\,2\,3)$ sends a permutation that swaps $i$ and $j$ to one that swaps $c(i)$ and $c(j)$, so it sends $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$, then $(1\,4)(2\,3)$ to $(2\,4)(3\,1) = (1\,3)(2\,4)$, then $(1\,3)(2\,4)$ to $(2\,1)(3\,4) = (1\,2)(3\,4)$: it permutes the three products of two disjoint transpositions cyclically and fixes none of them. So none of them commutes with $c$, and none is central. Now let $c'$ be any $3$-cycle; it fixes exactly one point $i$. Every product $t$ of two disjoint transpositions moves every point, so $t(i) \ne i$. If $c'$ commuted with $t$, then $c'(t(i)) = t(c'(i)) = t(i)$, so $c'$ would fix $t(i)$ as well as $i$, which a $3$-cycle does not. So no $3$-cycle is central either, and $Z(A_4) = \lbrace e \rbrace$.

(ii) Write $C_2 = \lbrace e, z \rbrace$ and $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. A subgroup of order $6$ of $S_3 \times C_2$ has index $2$, so it contains every square, as in Proof A of [[grp.classification.eg-a4-not-d6]], and the squares are the elements $(a, e)$ with $a \in A_3$; so it contains $A_3 \times \lbrace e \rbrace$, and it is that subgroup together with one coset of it. The cosets other than $A_3 \times \lbrace e \rbrace$ itself are $A_3 \times \lbrace z \rbrace$, $(S_3 \setminus A_3) \times \lbrace e \rbrace$ and $(S_3 \setminus A_3) \times \lbrace z \rbrace$, and each gives a subgroup: $A_3 \times C_2$, $S_3 \times \lbrace e \rbrace$, and the set of $(a, e)$ with $a$ even together with $(a, z)$ with $a$ odd, which is the kernel of the homomorphism to $\lbrace 1, -1 \rbrace$ sending $(a, e)$ to the sign of $a$ and $(a, z)$ to minus the sign of $a$. So there are three. $A_4$ has none: this is shown in [[grp.classification.eg-a4-not-d6]].

(iii) The element $(c, z)$, with $c$ a $3$-cycle, has order the least common multiple of $3$ and $2$, which is $6$; there are two such elements, and no other element has order $6$, because that needs an element of order $3$ in the first coordinate (only the $3$-cycles) and of order $2$ in the second (only $z$). In $A_4$ the orders are $1$, $2$ and $3$ only.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** $S_3 \times C_2$ is isomorphic to $D_6$ (Exercise 5), so this exercise separates $A_4$ from $D_6$ again, as in [[grp.classification.eg-a4-not-d6]]. The five groups of order $12$ are told apart in this way in the lessons on order $12$; the anchor is [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Prove that $S_3 \times C_2 \cong D_6$.

<details>
<summary>Solution</summary>

Write $D_6 = \lbrace r^i, r^i s : 0 \le i \le 5 \rbrace$, with $r$ a rotation of order $6$, $s$ a reflection, and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Look inside $D_6$ for the two factors.

*A copy of $C_2$.* Let $K = \lbrace e, r^3 \rbrace$. Since $s r^3 s^{-1} = r^{-3} = r^3$, and $r^3$ commutes with every power of $r$, the element $r^3$ commutes with the generators $r$ and $s$, hence with everything. So $K$ is central, and in particular normal.

*A copy of $S_3$.* Let $a = r^2$, of order $3$, and let $H = \lbrace a^i s^j : 0 \le i \le 2,\ 0 \le j \le 1 \rbrace = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$. From $s a s^{-1} = a^{-1}$ we get $s a^k = a^{-k} s$, so the product of two such elements is

$$a^i s^j \cdot a^k s^l = a^{i + (-1)^j k} s^{j + l},$$

with the exponent of $a$ read modulo $3$ and that of $s$ modulo $2$; hence $H$ is closed under multiplication and is a subgroup. In $S_3$ put $x = (1\,2\,3)$ and $y = (1\,2)$. Then $x^3 = y^2 = e$ and $y x y^{-1} = (2\,1\,3) = x^{-1}$, so the same rule $x^i y^j \cdot x^k y^l = x^{i + (-1)^j k} y^{j+l}$ holds, and the six products $x^i y^j$ are the six elements of $S_3$ ([[grp.zoo.s3]]). The bijection $x^i y^j \mapsto a^i s^j$ therefore respects the multiplication, so $H \cong S_3$. Also $H$ has index $2$ in $D_6$, so it is normal ([[grp.cosets.index-two-normal]]).

*They fill $D_6$ and meet only in $e$.* $H \cap K = \lbrace e \rbrace$, because $r^3$ is not among $e, r^2, r^4$ and is not a reflection. Then $|HK| = 6 \cdot 2 / 1 = 12$ by [[grp.cosets.product-formula]], so $HK = D_6$.

A group with two normal subgroups $H$ and $K$ that meet in $e$ and whose product is the whole group is their internal direct product ([[grp.products.internal-direct-product]]). Hence $D_6 \cong H \times K \cong S_3 \times C_2$. $\blacksquare$

The map can be written out: $(\sigma, z^j) \mapsto \sigma' r^{3j}$, where $\sigma \mapsto \sigma'$ is an isomorphism $S_3 \to H$ and $z$ generates $C_2$.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The same recognition gives $D_{2m} \cong D_m \times C_2$ for every odd $m$, and it is how some of the groups of order $30$ are split ([[grp.classification.order-30]]). Exercise 8 is a wrong proof of the same fact.

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.06 form=true-false marking=rule level=1 check=attacked -->
**Exercise 6.** True or false: the additive groups $\mathbb{Z}$ and $\mathbb{Q}$ are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** False.

Being cyclic is an isomorphism invariant. Let $G = \langle g \rangle$ and let $\varphi : G \to H$ be an isomorphism. First, $\varphi(g^k) = \varphi(g)^k$ for every integer $k$: for $k \ge 1$ this is in the proof of [[grp.classification.standard-invariants]]; for $k = 0$ both sides are $e$, since $\varphi(e) = e$; and for $k = -m$ with $m \ge 1$, $\varphi(g^{-1}) = \varphi(g)^{-1}$ because $\varphi(g)\varphi(g^{-1}) = \varphi(e) = e$, so $\varphi(g^{-m}) = \varphi((g^{-1})^m) = \varphi(g^{-1})^m = \varphi(g)^{-m}$. Since $\varphi$ is surjective, every element of $H$ is $\varphi(g^k) = \varphi(g)^k$ for some integer $k$, so $H = \langle \varphi(g) \rangle$. $\mathbb{Z}$ is cyclic, generated by $1$. $\mathbb{Q}$ is not: suppose $\mathbb{Q}$ were generated by one element $x$. Then $x \ne 0$, since $\mathbb{Q} \ne \lbrace 0 \rbrace$, and $x/2$ would be an integer multiple $mx$ of $x$, so $m = 1/2$, which is not an integer. So $\mathbb{Z} \not\cong \mathbb{Q}$.

A second invariant: in $\mathbb{Q}$ every element is twice some element ($y = 2 \cdot (y/2)$), while in $\mathbb{Z}$ the element $1$ is not. The property "every element is a square", in multiplicative language, is defined from the operation alone, so it is carried across by an isomorphism.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Both groups are infinite, abelian, and have every non-zero element of infinite order, so the counting invariants of [[grp.classification.standard-invariants]] do not see the difference; Exercise 7 pushes this further. The group $\mathbb{Q}$ is in [[grp.zoo.q-and-q-mod-z]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.07 form=prove marking=judged level=3 check=attacked -->
**Exercise 7.** Consider the additive groups $\mathbb{Q}$ and $\mathbb{Q} \times \mathbb{Q}$.

(a) Show that they agree on all five invariants of [[grp.classification.standard-invariants]].
(b) Show that they are not isomorphic.

<details>
<summary>Solution</summary>

(a) *Order.* Both are countably infinite: $\mathbb{Q}$ is countable, and so is the set of pairs of elements of a countable set. *Abelian.* Both are. *Order statistics.* In each, $0$ has order $1$; if $n x = 0$ with $n \ge 1$ then $x = 0$, because this holds in $\mathbb{Q}$ and so in each coordinate; so every other element has infinite order. So each group has one element of order $1$, countably many of order $\infty$, and none of any other order. *Subgroups of order $n$.* A finite subgroup consists of elements of finite order, so the only finite subgroup is $\lbrace 0 \rbrace$: one subgroup of order $1$ and none of any other finite order. *Centre.* Each group is abelian, so its centre is the whole group, countably infinite.

(b) Call a group *locally cyclic* if any two of its elements lie in a common cyclic subgroup. This is an isomorphism invariant: if $\varphi : G \to H$ is an isomorphism and $x, y \in H$, write $x = \varphi(a)$ and $y = \varphi(b)$; if $a, b \in \langle g \rangle$ then $x, y \in \langle \varphi(g) \rangle$. The converse uses $\varphi^{-1}$.

$\mathbb{Q}$ is locally cyclic: two elements $a/n$ and $b/n$, written over a common denominator $n \ge 1$, are both multiples of $1/n$.

$\mathbb{Q} \times \mathbb{Q}$ is not: suppose $(1, 0)$ and $(0, 1)$ both lay in $\langle (a, b) \rangle$, say $(1, 0) = m(a, b)$ and $(0, 1) = k(a, b)$ with integers $m, k$. From the first, $m \ne 0$ and $mb = 0$, so $b = 0$; from the second, $k \ne 0$ and $ka = 0$, so $a = 0$. Then $(1, 0) = m(0, 0) = (0, 0)$, which is false.

So $\mathbb{Q} \not\cong \mathbb{Q} \times \mathbb{Q}$. $\blacksquare$

The moral: the counting invariants are designed for finite groups, and on infinite groups they can all agree on groups that differ. An invariant built from how elements sit together, as here, is needed. Another proof: any homomorphism between these groups commutes with multiplication by rationals, so it is a linear map of vector spaces over $\mathbb{Q}$, and the spaces have dimensions $1$ and $2$.

**Techniques.** [[tech.test-against-infinite-groups]], [[tech.distinguish-by-an-invariant]].

**Where else.** Testing statements on $\mathbb{Z}$, $\mathbb{Q}$ and their relatives is how the hypothesis "finite" is shown to be needed in [[grp.products.cancellation]]; the groups are in [[grp.zoo.q-and-q-mod-z]]. Locally cyclic groups reappear among the subgroups of $\mathbb{Q}/\mathbb{Z}$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims to prove that $S_3 \times C_2 \cong D_6$. Exactly one step is wrong. Which, and why? Is the conclusion true?

> (1) Both groups have order $12$.
> (2) Neither is abelian: in $S_3 \times C_2$ the elements $((1\,2), e)$ and $((1\,2\,3), e)$ do not commute, and in $D_6$ a rotation $r$ of order $6$ and a reflection $s$ satisfy $sr = r^{-1}s \ne rs$.
> (3) Both centres have order $2$: $Z(S_3 \times C_2) = \lbrace e \rbrace \times C_2$ and $Z(D_6) = \lbrace e, r^3 \rbrace$.
> (4) Both have exactly seven elements of order $2$: in $S_3 \times C_2$ these are $(t, e)$ and $(t, z)$ for the three transpositions $t$, and $(e, z)$, where $z$ generates $C_2$; in $D_6$ they are the six reflections and $r^3$.
> (5) Two groups that agree on the order, on being abelian, on the order of the centre and on the number of elements of order $2$ are isomorphic. Hence $S_3 \times C_2 \cong D_6$.

<details>
<summary>Solution</summary>

**Answer.** Step (5) is wrong. The conclusion is true.

Steps (1) to (4) are correct computations. Step (5) asserts that four invariants together form a complete invariant, and they do not. Witness: $C_9$ and $C_3 \times C_3$ both have order $9$, are abelian (so their centres are the whole group, of order $9$) and have no elements of order $2$ (an element of order $2$ would generate a subgroup of order $2$, and $2$ does not divide $9$). They are not isomorphic, since $C_9$ has an element of order $9$ and in $C_3 \times C_3$ every element $x$ satisfies $x^3 = e$.

Agreement of invariants never proves isomorphism without a theorem saying that those invariants are complete on a family containing both groups. The conclusion here is true, but it needs a proof of the other kind: an isomorphism, as in Exercise 5.

**Techniques.** None from the registry. Each step is tested against what it claims; step (5) is refuted by a witness.

**Where else.** The same mistake is the subject of [[grp.classification.false-agreeing-invariants-isomorphic]] and [[grp.classification.false-involutions-complete-on-order-8]]. The cure, proving existence, completeness and distinctness separately, is the shape of [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** The lines below, put in the right order, prove that an isomorphism $\varphi : G \to H$ preserves the order of every element. Two lines do not belong. Give the order and name the two lines.

- **A.** That equation, $\varphi(g^k) = \varphi(e)$, holds if and only if $\varphi(g)^k = \varphi(e)$, because $\varphi(g^k) = \varphi(g)^k$ by repeated use of $\varphi(xy) = \varphi(x)\varphi(y)$.
- **B.** So $g^k = e$ if and only if $\varphi(g)^k = e$, for every positive integer $k$.
- **C.** Let $g \in G$ and let $k$ be a positive integer.
- **D.** Since $|G| = |H|$, the orders of $g$ and of $\varphi(g)$ divide the same number, so they are equal.
- **E.** That equation, $\varphi(g)^k = \varphi(e)$, holds if and only if $\varphi(g)^k = e$, because $\varphi(e) = e$: from $\varphi(e) = \varphi(e)\varphi(e)$, multiply by $\varphi(e)^{-1}$.
- **F.** The order of an element is the least positive integer $k$ for which its $k$-th power is $e$, or $\infty$ if there is none. By the line before, the same integers $k$ qualify for $g$ and for $\varphi(g)$, so $|\varphi(g)| = |g|$.
- **G.** The equation $g^k = e$ holds if and only if $\varphi(g^k) = \varphi(e)$: forwards because $\varphi$ is a map, backwards because $\varphi$ is injective.
- **H.** Also $\varphi(g^{-1}) = \varphi(g)$ for every $g$.

<details>
<summary>Solution</summary>

**Answer.** C, G, A, E, B, F. Lines D and H do not belong.

C introduces $g$ and $k$. G comes next: it turns $g^k = e$ into $\varphi(g^k) = \varphi(e)$. A starts from the equation G ends with, and E from the one A ends with, so they can follow only in that order. B collects the chain, and F reads off the conclusion from B.

Line D is a non-sequitur: two numbers that divide the same number need not be equal ($2$ and $4$ both divide $8$). Line H is false: $\varphi(g^{-1}) = \varphi(g)^{-1}$, which differs from $\varphi(g)$ whenever $\varphi(g)$ has order greater than $2$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** This is part 3 of [[grp.classification.standard-invariants.proof-carry-across]]. The same chain, with a homomorphism that is not injective, shows only that $|\varphi(g)|$ divides $|g|$; that weaker fact bounds homomorphisms in [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.10 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 10.** Supply the missing sentence in this proof that an isomorphism $\varphi : G \to H$ carries the centre of $G$ into the centre of $H$.

> Let $z \in Z(G)$ and let $h \in H$. $\underline{\qquad\qquad}$ Then $\varphi(z) h = \varphi(z)\varphi(g) = \varphi(zg) = \varphi(gz) = \varphi(g)\varphi(z) = h \varphi(z)$. Since $h$ was arbitrary, $\varphi(z) \in Z(H)$.

<details>
<summary>Solution</summary>

**Answer.** "Since $\varphi$ is surjective, there is $g \in G$ with $\varphi(g) = h$."

The next line uses an element $g$ with $\varphi(g) = h$, and nothing so far provides one. The middle equality $\varphi(zg) = \varphi(gz)$ uses $z \in Z(G)$, and the two outer pairs use that $\varphi$ is a homomorphism. Surjectivity is the only property of $\varphi$ beyond being a homomorphism that the argument uses: for a homomorphism that is not surjective the conclusion can fail. The inclusion of $C_2$ into $S_3$ as $\lbrace e, (1\,2) \rbrace$ sends the centre of $C_2$, which is all of $C_2$, to a set that is not inside $Z(S_3) = \lbrace e \rbrace$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** This is part 5 of [[grp.classification.standard-invariants.proof-carry-across]]. The same step, choosing a preimage because the map is onto, is used to show that the image of a normal subgroup under a surjective homomorphism is normal ([[grp.homs.correspondence]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find two groups of the same order, not isomorphic, with the same number of elements of order $2$ and with centres of the same order. Make the order as small as you can. If you know the lists of the groups of order at most $8$, say why no smaller order works.

<details>
<summary>Solution</summary>

**Answer.** $C_9$ and $C_3 \times C_3$, of order $9$. No smaller order works.

*The example.* Both groups have order $9$ and are abelian, so each centre is the whole group, of order $9$. Neither has an element of order $2$, since $2$ does not divide $9$ ([[grp.cosets.lagrange]]). They are not isomorphic: $C_9$ has an element of order $9$, and every element $x$ of $C_3 \times C_3$ has $x^3 = e$.

*Nothing smaller.* This part is a forward reference: it uses the lists of the groups of order at most $8$, which are proved later in this cluster ([[grp.classification.order-up-to-7]], [[grp.classification.order-8]]) and are not on this lesson's route. Orders $1, 2, 3, 5, 7$ have one group each, so offer no pair. Order $4$: $C_4$ has one element of order $2$ and $V_4$ three. Order $6$: $C_6$ has one and $S_3$ three. Order $8$: the numbers are $1$ for $C_8$, $3$ for $C_4 \times C_2$, $7$ for $C_2 \times C_2 \times C_2$, $5$ for $D_4$ and $1$ for $Q_8$; the only pair that agrees is $C_8$ and $Q_8$, and their centres have orders $8$ and $2$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The search through a short list of small groups is the method of [[grp.zoo.counterexamples]]. Requiring more invariants to agree pushes the smallest order up: with all element orders, and the centres as well, it is $16$. The pair of Exercise 12 has centres of orders $16$ and $4$, but $C_2 \times Q_8$ and $C_4 \rtimes C_4$ (also in Exercise 12) have the same order statistics and centres of order $4$ both; that nothing smaller works is again a forward reference to [[grp.classification.order-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.12 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 12.** Find two finite groups that are not isomorphic but have, for every $d$, the same number of elements of order $d$.

<details>
<summary>Solution</summary>

**Answer.** For example $C_4 \times C_4$ and $C_2 \times Q_8$, of order $16$. The answer is not unique.

*Marking rule.* Accept any pair of finite groups for which the answer (i) computes, for every $d$, the number of elements of order $d$ in each group and finds the two counts equal, and (ii) names an isomorphism invariant, such as being abelian, the order of the centre or the number of subgroups of order $8$, and computes its value for each group, the two values being different. Among the groups of order $16$ the pairs that work are exactly the pairs taken from one of three classes, each class sharing one set of counts:

- $C_4 \times C_4$, $C_2 \times Q_8$ and $C_4 \rtimes C_4 = \langle a, b \mid a^4 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$, with one element of order $1$, three of order $2$ and twelve of order $4$;
- $C_8 \times C_2$ and the modular group $\langle a, b \mid a^8 = b^2 = e,\ b a b^{-1} = a^5 \rangle$, with $1$, $3$, $4$, $8$ elements of orders $1$, $2$, $4$, $8$;
- $C_4 \times C_2 \times C_2$, the semidirect product $(C_2 \times C_2) \rtimes C_4$ in which a generator of $C_4$ swaps two generators of $C_2 \times C_2$, and the group generated by the $2 \times 2$ Pauli matrices, with $1$, $7$, $8$ elements of orders $1$, $2$, $4$.

That makes seven pairs. In each class the first group is abelian and the others are not. That no other pair of order $16$ works rests on the count of $14$ groups of order $16$ reported in [[grp.classification.eg-census-of-small-groups]]: the check script builds fourteen groups of order $16$, shows that no two of them are isomorphic, so that on the reported count they are all the groups of order $16$, and computes their counts.

*$C_4 \times C_4$.* Written additively, the elements with $2x = 0$ are the pairs with both coordinates in $\lbrace 0, 2 \rbrace$: four of them, so three of order $2$. Every element has $4x = 0$, so the remaining twelve have order $4$.

*$C_2 \times Q_8$.* Write $C_2 = \lbrace e, z \rbrace$. The element $(a, q)$ has order the least common multiple of $|a|$ and $|q|$. In $Q_8$ one element ($1$) has order $1$, one ($-1$) has order $2$, and six ($\pm i, \pm j, \pm k$) have order $4$. So $(a, q)$ has order $1$ only for $(e, 1)$; order $2$ for $(z, 1)$, $(e, -1)$, $(z, -1)$; and order $4$ for the $2 \times 6 = 12$ pairs with $q \in \lbrace \pm i, \pm j, \pm k \rbrace$.

So both groups have one element of order $1$, three of order $2$ and twelve of order $4$. But $C_4 \times C_4$ is abelian and $C_2 \times Q_8$ is not, since $(e, i)$ and $(e, j)$ do not commute. By [[grp.classification.standard-invariants]], part 2, they are not isomorphic.

*How to find it.* For abelian groups the search is hopeless (Exercise 13 shows the counts determine a finite abelian group), so one of the two must be non-abelian. A non-abelian group with many elements of order $4$ and few of order $2$ suggests $Q_8$; multiplying by $C_2$ doubles the order and adds two elements of order $2$, giving the counts $1, 3, 12$, which match those of the abelian group $C_4 \times C_4$.

*Smallest.* A forward reference: no pair of smaller order exists, because the $28$ groups of order at most $15$, listed later in this cluster ([[grp.classification.order-up-to-15]]), have pairwise different order statistics within each order. The check script verifies this on the list.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.count-elements-by-order]].

**Where else.** This pair is the witness for [[grp.classification.false-order-statistics-complete]]. The third group with the same counts, $C_4 \rtimes C_4$, is non-abelian like $C_2 \times Q_8$, with a centre of order $4$ like it, and the number of subgroups of order $8$ (seven in $C_2 \times Q_8$, three in $C_4 \rtimes C_4$) is one invariant that separates those two. The groups of order $16$ are listed in the lesson on orders 16 to 31.

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.13 form=true-false marking=rule level=3 check=attacked -->
**Exercise 13.** True or false? Give a proof or a witness.

(a) Two finite abelian groups with the same number of elements of each order are isomorphic.
(b) Two finite groups with the same number of elements of each order are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(b) Exercise 12 gives the witness: $C_4 \times C_4$ and $C_2 \times Q_8$.

(a) Let $G$ and $H$ be finite abelian groups with the same order statistics. For a prime $p$ and an integer $k \ge 0$ let $N_{p^k}(G)$ be the number of $x \in G$ with $x^{p^k} = e$. These are the elements whose order divides $p^k$, so $N_{p^k}(G)$ is the sum of the counts of the elements of order $1, p, p^2, \dots, p^k$, and therefore $N_{p^k}(G) = N_{p^k}(H)$.

By [[grp.abelian.finite-structure]], $G$ is a direct product of cyclic groups of prime power order. Fix $p$ and let $p^{a_1}, \dots, p^{a_r}$ be the factors that are powers of $p$. Count the solutions of $x^{p^k} = e$ one factor at a time, since in a direct product $x^{p^k} = e$ holds exactly when it holds in each coordinate. In a factor $C_{q^b}$ with $q \ne p$ prime only the identity is a solution, since its order divides both $q^b$ and $p^k$. In a factor $C_{p^a}$ the solutions form the unique subgroup of order $p^{\min(a, k)}$ ([[grp.foundations.subgroups-of-cyclic]]). So

$$N_{p^k}(G) = p^{s_k}, \qquad s_k = \sum_{i=1}^{r} \min(a_i, k) .$$

Each term $\min(a_i, k) - \min(a_i, k-1)$ is $1$ if $a_i \ge k$ and $0$ otherwise, so $s_k - s_{k-1}$ is the number of $i$ with $a_i \ge k$. The number of $i$ with $a_i = k$ is then $(s_k - s_{k-1}) - (s_{k+1} - s_k)$. So the numbers $N_{p^k}(G)$, for $k = 0, 1, 2, \dots$, determine how many factors $C_{p^k}$ occur in the decomposition, for every $k \ge 1$.

The same holds for $H$, and the numbers $N_{p^k}$ agree for every prime $p$ and every $k$. So $G$ and $H$ are products of the same cyclic groups of prime power order, the same number of times each, and therefore isomorphic. $\blacksquare$

For example, the five abelian groups of order $16$, $C_{16}$, $C_8 \times C_2$, $C_4 \times C_4$, $C_4 \times C_2 \times C_2$, $C_2^4$, have $N_2 = 2, 4, 4, 8, 16$ and $N_4 = 4, 8, 16, 16, 16$, and the pairs $(N_2, N_4)$ already tell them apart.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.count-elements-by-order]].

**Where else.** Reading the exponents of a finite abelian $p$-group off the counts $N_{p^k}$ is the uniqueness half of [[grp.abelian.finite-structure]]; splitting into primes first is [[grp.abelian.primary-decomposition]]. Counting solutions of $x^d = e$ also characterises cyclic groups ([[grp.foundations.cyclic-by-counting]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.14 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 14.** (a) Show that if $G \cong H$ then $\mathrm{Aut}(G) \cong \mathrm{Aut}(H)$, so that the isomorphism class of the automorphism group is an isomorphism invariant.
(b) Use it to show again that $C_4 \not\cong V_4$.

<details>
<summary>Solution</summary>

(a) Let $\varphi : G \to H$ be an isomorphism. For $\alpha \in \mathrm{Aut}(G)$ put $\Phi(\alpha) = \varphi \circ \alpha \circ \varphi^{-1}$. It is a composite of isomorphisms $H \to G \to G \to H$, so it lies in $\mathrm{Aut}(H)$. $\Phi(\alpha \circ \beta) = \varphi \alpha \varphi^{-1} \varphi \beta \varphi^{-1} = \Phi(\alpha) \circ \Phi(\beta)$, so $\Phi$ is a homomorphism, and $\beta \mapsto \varphi^{-1} \circ \beta \circ \varphi$ is an inverse to it. So $\Phi$ is an isomorphism.

(b) *$\mathrm{Aut}(C_4)$ has order $2$.* Let $C_4 = \langle g \rangle$. An automorphism is determined by the image of $g$, which must have order $4$ by [[grp.classification.standard-invariants]], so it is $g$ or $g^3$. Both work: the identity, and $x \mapsto x^3 = x^{-1}$, which is a homomorphism because $C_4$ is abelian and is its own inverse. So $|\mathrm{Aut}(C_4)| = 2$.

*$\mathrm{Aut}(V_4)$ has order $6$.* Let the non-identity elements of $V_4$ be $a, b, c$. The multiplication is: $e$ is the identity, each of $a, b, c$ squares to $e$, and the product of two different ones among $a, b, c$ is the third. That description does not change when $a, b, c$ are permuted, so each of the $6$ permutations of $a, b, c$, with $e$ fixed, is an automorphism. Every automorphism fixes $e$ and permutes $a, b, c$, so there are no others.

The automorphism groups have orders $2$ and $6$, so they are not isomorphic, and by (a) neither are $C_4$ and $V_4$. $\blacksquare$

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.distinguish-by-an-invariant]].

**Where else.** The general formula for $\mathrm{Aut}(C_n)$ is [[grp.homs.aut-of-cyclic]]. Bounding a set of homomorphisms by the possible images of generators also counts the automorphisms of the groups of order $8$ in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.15 form=prove marking=judged level=2 check=attacked -->
**Exercise 15.** Fix a prime $p$. Find an invariant with exactly two values that is complete on the family of groups of order $p^2$, and prove that it is complete.

<details>
<summary>Solution</summary>

**Answer.** $G \mapsto$ yes if $G$ has an element of order $p^2$, no if not. Yes corresponds to $C_{p^2}$, no to $C_p \times C_p$.

The rule is an invariant by [[grp.classification.standard-invariants]], part 3. To show it is complete, it is enough to show that each value is taken by exactly one isomorphism class.

*Value yes.* If $G$ has an element $g$ of order $p^2$, then $\langle g \rangle$ has $p^2$ elements, so $G = \langle g \rangle$ is cyclic of order $p^2$, and all such groups are isomorphic by [[grp.classification.order-complete-on-cyclic]].

*Value no.* Let $G$ have no element of order $p^2$. By [[grp.pgroups.order-p-squared]], $G$ is abelian. Every element other than $e$ has order dividing $p^2$ by Lagrange's theorem, not $1$ and not $p^2$, so it has order $p$. Choose $a \ne e$ and then $b \notin \langle a \rangle$; this is possible since $\langle a \rangle$ has only $p$ elements. Then $\langle a \rangle \cap \langle b \rangle$ is a subgroup of $\langle b \rangle$ of order less than $p$ (it does not contain $b$), so it is $\lbrace e \rbrace$. Both subgroups are normal because $G$ is abelian, and their product has $p \cdot p / 1 = p^2$ elements, so it is $G$. By [[grp.products.internal-direct-product]], $G \cong \langle a \rangle \times \langle b \rangle \cong C_p \times C_p$.

*Both values occur, on different classes.* $C_{p^2}$ has an element of order $p^2$; in $C_p \times C_p$ every element $x$ has $x^p = e$. So the classification of groups of order $p^2$ is: exactly two groups, $C_{p^2}$ and $C_p \times C_p$, told apart by this invariant. $\blacksquare$

**Techniques.** [[tech.separate-existence-completeness-distinctness]].

**Where else.** The same three claims, made for each order in turn, are the shape of [[grp.classification.order-8]] and [[grp.classification.order-12]]. Being cyclic is the complete invariant here; on groups of order $p^3$ it no longer is ([[grp.pgroups.order-p-cubed]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.what-classifying-means.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** For a finite group $G$ let $c(G)$ be the number of cyclic subgroups of $G$.

(a) Compute $c(C_n)$ for $n \le 12$. Is $c$ a complete invariant on finite cyclic groups?
(b) Compute $c$ for the groups $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$, each of order $8$. Does $c$ separate these groups?
(c) Find a formula for $c(G)$ in terms of the order statistics of $G$, and prove it.
(d) Is $c$, together with the order, as strong an invariant as the order statistics? Find out on $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$, the dicyclic group of order $12$.

<details>
<summary>Solution</summary>

(a) A cyclic group of order $n$ has exactly one subgroup of each order dividing $n$, and all of them are cyclic ([[grp.foundations.subgroups-of-cyclic]]). So $c(C_n)$ is the number of divisors of $n$: for $n = 1, \dots, 12$ it is $1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6$. It is not complete on cyclic groups: $c(C_2) = c(C_3) = 2$.

(b) $c(C_8) = 4$ (divisors $1, 2, 4, 8$). For the others, count subgroups $\langle x \rangle$ by the order of $x$, using (c) below or directly: $C_4 \times C_2$ has $1 + 3 + 2 = 6$ (the trivial subgroup, three of order $2$, two of order $4$); $C_2 \times C_2 \times C_2$ has $1 + 7 = 8$; $D_4$ has $1 + 5 + 1 = 7$; $Q_8$ has $1 + 1 + 3 = 5$. The five values $4, 6, 8, 7, 5$ are different, so $c$ separates these five groups. A remark beyond the question, and a forward reference: these five are all the groups of order $8$ up to isomorphism, which is proved later in this cluster ([[grp.classification.order-8]]), and given that, $c$ is complete on the groups of order $8$.

(c) *Claim.* $c(G) = \sum_d N_d / \varphi(d)$, where $N_d$ is the number of elements of order $d$ and $\varphi$ is Euler's function.

*Proof.* Sort the elements of $G$ by the cyclic subgroup they generate. Each element $x$ generates exactly one cyclic subgroup, $\langle x \rangle$, of order $|x|$. A cyclic subgroup of order $d$ is generated by exactly $\varphi(d)$ of its elements ([[grp.foundations.subgroups-of-cyclic]]). So the $N_d$ elements of order $d$ fall into groups of $\varphi(d)$, one group for each cyclic subgroup of order $d$, and there are $N_d / \varphi(d)$ cyclic subgroups of order $d$. Summing over $d$ gives the formula. $\blacksquare$

So $c$ is determined by the order statistics, and two groups with the same order statistics have the same $c$.

(d) No. On these five groups of order $12$, by (c): $C_{12}$ has $c = 6$; $C_6 \times C_2$ has $1 + 3 + 1 + 3 = 8$ (orders $1, 2, 3, 6$, with $1, 3, 2, 6$ elements); $A_4$ has $1 + 3 + 4 = 8$ (orders $1, 2, 3$, with $1, 3, 8$ elements); $D_6$ has $1 + 7 + 1 + 1 = 10$; and $\mathrm{Dic}_3$, the dicyclic group of order $12$ ([[grp.zoo.dic3]]), with $1, 1, 2, 6, 2$ elements of orders $1, 2, 3, 4, 6$, has $1 + 1 + 1 + 3 + 1 = 7$. So $C_6 \times C_2$ and $A_4$ share $c = 8$ while their order statistics differ: $c$ is strictly weaker than the order statistics. (That these five are all the groups of order $12$ is proved later in this cluster, [[grp.classification.order-12]]; the answer does not need it, since the one pair $C_6 \times C_2$, $A_4$ settles (d).)

*What else a reader might find.* (c) explains (b): on a family where the order statistics separate the groups, $c$ may or may not, depending on whether the sums $\sum N_d/\varphi(d)$ happen to collide. A reader might also compare $c$ with the total number of subgroups, which is not determined by the order statistics.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-elements-by-order]].

**Where else.** Sorting elements by the cyclic subgroup they generate is the proof of [[grp.foundations.totient-sum]] and of [[grp.foundations.cyclic-by-counting]]. Tabulating an invariant over the groups of one order is how the groups are recognised from partial data in [[grp.classification.order-up-to-15]].

</details>

## Techniques in this lesson

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves, and find a difference.** This is the method of the lesson. Used in the opening pair (Case 2), in [[grp.classification.eg-invariant-table]] and [[grp.classification.eg-a4-not-d6]], and in Exercises 1, 2, 4, 6, 7 and 14. Where else: [[grp.classification.order-8]], [[grp.products.crt]], [[grp.free.rank]].

**[[tech.transport-structure-along-an-isomorphism]]: whatever is defined from the multiplication alone is carried across.** Used in [[grp.classification.standard-invariants.proof-carry-across]], which is the source of every invariant used here, and in Exercises 3, 9 and 10. Where else: [[grp.actions.stabilisers-conjugate]], [[grp.homs.characteristic-subgroup]], [[grp.sylow.conjugacy]].

**[[tech.count-elements-by-order]]: sort the elements by their order.** Used in Exercises 1, 12, 13 and 16, where the counts are made through the cyclic subgroups and the solutions of $x^d = e$. Where else: [[grp.foundations.totient-sum]], [[grp.foundations.cyclic-by-counting]], [[grp.abelian.finite-subgroup-of-field-cyclic]].

**[[tech.search-the-small-groups-first]]: test a statement on the standard small groups in turn.** Used in Exercises 11 and 12, and behind the smallest witnesses of the four false statements. Where else: [[grp.zoo.counterexamples]], [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.test-against-infinite-groups]]: check whether a statement proved by counting survives in infinite groups.** Used in Exercise 7, where every counting invariant agrees on $\mathbb{Q}$ and $\mathbb{Q} \times \mathbb{Q}$. Where else: [[grp.zoo.q-and-q-mod-z]], [[grp.products.cancellation]].

**[[tech.separate-existence-completeness-distinctness]]: split a classification into three claims.** Named in [[grp.classification.classification-problem]] and used in Exercise 15. Where else: [[grp.classification.order-8]], [[grp.classification.order-12]], [[grp.sylow.order-pq]].

**[[tech.recognise-a-product-from-inside]]: find two subgroups that make up the group.** Used in Exercise 5. Where else: [[grp.products.internal-direct-product]], [[grp.classification.order-30]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators.** Used in Exercise 14 to count the automorphisms of $C_4$. Where else: [[grp.homs.aut-of-cyclic]], [[grp.classification.order-8]].

**[[tech.argue-one-prime-at-a-time]]: split a finite abelian group into its primary parts.** Used in Exercise 13. Where else: [[grp.abelian.primary-decomposition]], [[grp.abelian.finite-structure]].

**[[tech.tabulate-and-guess]]: compute for a run of cases, then look for the pattern.** Used in Exercise 16. Where else: [[grp.foundations.totient-sum]], [[grp.classification.order-up-to-15]].

**[[tech.check-well-definedness]]: two names for one element must give one value.** Used in [[grp.classification.order-complete-on-cyclic.proof-map-the-generator]], where $g^k \mapsto h^k$ is defined on powers that can be written in many ways. Where else: [[grp.cosets.quotient-group]], [[grp.homs.first-isomorphism]].

**[[tech.identify-a-quotient-by-a-surjection]]: build a surjection and find its kernel.** Used in [[grp.classification.order-complete-on-cyclic.proof-quotient-of-the-integers]]. Where else: [[grp.homs.first-isomorphism]], [[grp.homs.inner-automorphisms]].

**[[tech.work-in-a-quotient]]: pass to $G/N$ so that what lies in $N$ disappears.** Used in Proof A of [[grp.classification.eg-a4-not-d6]], where every square becomes the identity in a group of order $2$. Where else: [[grp.cosets.quotient-by-centre-cyclic]], [[grp.homs.correspondence]].

Exercise 8 uses none of these techniques; its solution says so and says what it uses instead.

## Connections

- **What the lesson's results use.** The definition of an isomorphism ([[grp.homs.homomorphism]]), the order of an element ([[grp.foundations.order-of-element]]), subgroups ([[grp.foundations.subgroup]], in part 4 of the five standard invariants) and the centre ([[grp.cosets.centre]]); Proof B for cyclic groups also uses the first isomorphism theorem ([[grp.homs.first-isomorphism]]). The example separating $A_4$ from $D_6$ also uses Lagrange's theorem, the normality of subgroups of index $2$ and the product formula.
- **What it is equivalent to.** The completeness of the order on cyclic groups is [[grp.foundations.cyclic-classification]] restated as a fact about an invariant, and Proof B is the usual proof of that theorem.
- **What it is the same idea as.** The rank of a free group is a complete invariant on free groups ([[grp.free.rank]]), as the order is on cyclic groups; in both cases one number determines the group.
- **What uses it.** Every classification in this cluster proves distinctness with the invariants of [[grp.classification.standard-invariants]]: the five groups of order $8$ ([[grp.classification.order-8]]), the five of order $12$ ([[grp.classification.order-12]]), the full list up to order $15$ ([[grp.classification.order-up-to-15]]) and the four of order $30$ ([[grp.classification.order-30]]).
- **What illuminates the classification problem.** The structure theorem for finite abelian groups ([[grp.abelian.finite-structure]]) solves it for finite abelian groups, with the multiset of prime power orders of the cyclic factors as complete invariant; Exercise 13 shows that the order statistics are an equivalent complete invariant there.
- **Forward references.** This is the first lesson of the route, so the lists of small groups come later. The remarks that a witness is the smallest possible rest on them and are marked in the text as forward references; no result or required answer depends on them. They appear conditionally in the optional "nothing smaller" paragraph of Exercise 11, in the remark after Exercise 16(b) and in the "Smallest" paragraph of Exercise 12. The list of the groups of order at most $7$ ([[grp.classification.order-up-to-7]]) shows that order $8$ is the smallest order for [[grp.classification.false-agreeing-invariants-isomorphic]]; the list of order $8$ ([[grp.classification.order-8]]) is the family of [[grp.classification.false-involutions-complete-on-order-8]] and is run through in Exercise 11 and the remark after Exercise 16(b); the list up to order $15$ ([[grp.classification.order-up-to-15]]) shows that order $16$ is the smallest order for [[grp.classification.false-order-statistics-complete]] and that $A_4$ is the smallest group without a subgroup of some order dividing its order.
- **What it is easily confused with.** "Equal invariants" and "isomorphic". Each of the four false statements is a version of that confusion, and the last one, [[grp.classification.false-order-statistics-complete]], contrasts with Exercise 13: the order statistics are complete on finite abelian groups and not on finite groups.

## Check record

**Attack, round 1 (2026-12-04).** A second agent examined every unit, recomputed every concrete claim (all correct, including the census table and the figures of the Small Groups Library) and raised eight objections: one error, two gaps, one unclear point and four nits. All eight were accepted after re-deriving the mathematics, and all are resolved; every unit is now marked `attacked`.

1. [[grp.classification.false-involutions-complete-on-order-8]], *error.* "A count that is almost complete on a family proves isomorphism for no pair" is false: once the list of the groups of order $8$ is known, two groups of order $8$ with $3$, $5$ or $7$ elements of order $2$ are isomorphic. *Fixed:* the sentence now says that equal values prove isomorphism only for values no two classes share, and only once the list of the family is known, and gives the values $3$, $5$, $7$ as the case where they do.
2. Front matter `assumes`; [[grp.classification.false-agreeing-invariants-isomorphic]], [[grp.classification.false-involutions-complete-on-order-8]], Exercises 11 and 16, *gap.* Exercise 11 and two false statements cite [[grp.classification.order-up-to-7]] and [[grp.classification.order-8]], which were not assumed; the reason given for assuming [[grp.classification.order-up-to-15]] did not match the solution of Exercise 11; Exercise 16(d) uses [[grp.zoo.dic3]], not assumed; and the assumed classification lessons themselves use [[grp.classification.standard-invariants]], a prerequisite cycle. *Fixed* by the second remedy offered: since this is the first lesson of the route, every remark that a witness is the smallest possible, and every claim that a list of groups of one order is complete, is now marked in the text as a forward reference that the lesson does not use, and recorded as an `illuminates` connection from the later lesson to the unit concerned. [[grp.classification.order-up-to-15]] is removed from `assumes`, and [[grp.zoo.dic3]] is added. Exercise 11 now asks for the minimality argument only from a reader who knows the lists of the groups of order at most $8$; Exercise 16(b) says that completeness on order $8$ needs the list; Exercise 16(d) notes that its answer needs only one pair. The same treatment is given to the remark that $A_4$ is the smallest witness against the converse of Lagrange's theorem in [[grp.classification.eg-a4-not-d6]], and the Connections section has a new item on forward references.
3. [[grp.classification.false-agreeing-invariants-isomorphic]], *nit.* "Below order $8$ it holds vacuously" is wrong, since pairs of non-abelian groups of order $6$ exist. *Fixed:* below order $8$ the statement holds because any two non-abelian groups of order less than $8$ have order $6$ and are both isomorphic to $S_3$ (a forward reference).
4. [[x.grp.classification.what-classifying-means.06]], *gap.* The proof that being cyclic is an invariant uses $\varphi(g^k) = \varphi(g)^k$ for all integers $k$, but the proof of the standard invariants gives it only for $k \ge 1$. *Fixed:* the solution now proves the cases $k = 0$ and $k < 0$ from $\varphi(e) = e$ and $\varphi(g^{-1}) = \varphi(g)^{-1}$.
5. [[grp.classification.eg-a4-not-d6]], Proof B, *nit.* "The four elements of order $3$ in $H$ form two subgroups" needs that each lies in $H$ with its inverse. *Fixed:* the proof now says that an element $x$ of order $3$ in $H$ gives $\langle x \rangle = \lbrace e, x, x^{-1} \rbrace \subseteq H$, so the four elements fall into two inverse pairs, each making a subgroup of order $3$ inside $H$.
6. [[x.grp.classification.what-classifying-means.04]], part (i), *nit.* "By relabelling" is vague. *Fixed:* the solution shows that conjugation by $(1\,2\,3)$ permutes the three products of two disjoint transpositions cyclically, and that a $3$-cycle commuting with such a product $t$ would fix $t(i)$ as well as its fixed point $i$. The script asserts both facts.
7. [[x.grp.classification.what-classifying-means.12]], *unclear.* The exercise is marked by rule but its answer is not unique. *Fixed:* the solution states the marking rule (accept any pair shown to have equal order statistics and shown not to be isomorphic) and lists the three classes of groups of order $16$ with equal order statistics, seven pairs in all. The script builds fourteen pairwise non-isomorphic groups of order $16$ and asserts these classes.
8. Check record against front matter, *nit.* *Fixed* by this update: `checks.attack` records eight objections, none open, and the unit markers say `attacked`.

**Attack, round 2 (2026-12-04).** A further agent confirmed that all eight objections of round 1 are resolved, rebuilt all fourteen groups of order $16$ and confirmed the three classes in Exercise 12, and raised nine new objections: one error (in the front matter), one gap, one unclear point and six nits. All nine were accepted after re-deriving the mathematics and are resolved. Over both rounds seventeen objections were raised and none is open.

9. [[x.grp.classification.what-classifying-means.16]], statement, *gap.* Part (b) said "the five groups of order $8$" and part (d) "the groups of order $12$", treating lists proved later as given. *Fixed:* (b) names $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$ without saying they are all the groups of order $8$ and asks whether $c$ separates them; (d) names $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$. Completeness on order $8$ is now a remark after the solution of (b), marked as a forward reference.
10. Front matter, `assumes` [[grp.cosets.lagrange]], *error (metadata).* The reason said that both proofs that $A_4$ has no subgroup of order $6$ bound an intersection by Lagrange's theorem; Proof A does not. It also left out Exercises 8, 11 and 15. *Fixed:* the reason now says that Proof B bounds $|H \cap V|$ and $|P \cap Q|$, that Proof A and Exercise 4(ii) use the theorem only to get index $2$ from the orders, and that the solutions of Exercises 8, 11 and 15 use it.
11. Front matter, `assumes`, *nit.* [[grp.cosets.product-formula]] is also used in Exercises 5 and 15, and [[grp.cosets.index-two-normal]] in Exercises 4(ii) and 5; Exercise 14 uses $\mathrm{Aut}(G)$ as a group; Exercise 4(ii) uses that the sign map on $S_3$ is a homomorphism. *Fixed:* the two reasons are extended, and [[grp.homs.automorphism-group]] and [[grp.permutations.sign]] are added with reasons.
12. Front matter, connection from [[grp.classification.order-up-to-15]] to [[grp.classification.false-order-statistics-complete]], *nit.* Its reason also claimed that $A_4$ is the smallest group lacking a subgroup of some order dividing its order, which belongs to another unit. *Fixed:* that claim is now its own `illuminates` connection from [[grp.classification.order-up-to-15]] to [[grp.classification.eg-a4-not-d6]].
13. Front matter, connection `equivalent-to` [[grp.foundations.cyclic-classification]], *unclear.* The biconditional in the reason was garbled. *Fixed:* the reason now says that the statement "every cyclic group of order $n$ is isomorphic to $\mathbb{Z}/n$, or to $\mathbb{Z}$ if infinite" is equivalent to the statement that the order is complete on cyclic groups and takes every value.
14. Connections section, first item, *nit.* It said the results use "only" isomorphisms, element orders and the centre, but part 4 of the standard invariants uses [[grp.foundations.subgroup]] and Proof B uses [[grp.homs.first-isomorphism]]. *Fixed:* both are listed, and "only" is dropped.
15. Connections section, forward references, *nit.* "No proof or solution on this lesson's route uses them" overstated, since Exercise 11 and Exercise 16(b) used the later lists conditionally. *Fixed:* the item now says that no result or required answer depends on them, and names the three places where they appear conditionally.
16. [[x.grp.classification.what-classifying-means.11]], "Where else", *nit.* "With all element orders, it is $16$" dropped the centre condition of Exercise 11, and the pair of Exercise 12 has centres of different orders. *Fixed:* the sentence now says that with all element orders and the centres as well the smallest order is still $16$, witnessed by $C_2 \times Q_8$ and $C_4 \rtimes C_4$, both with centre of order $4$. The script asserts this pair in the block for Exercise 11.
17. [[x.grp.classification.what-classifying-means.12]], marking rule, *nit.* "Shows not to be isomorphic" needed judgement in a rule-marked exercise. *Fixed:* the rule now requires the answer to name an isomorphism invariant (being abelian, the order of the centre, the number of subgroups of order $8$, for instance) and to compute its two values, which must differ.

**Script.** `checks/invariants.py` builds each group it needs as a multiplication table (cyclic groups, direct products, dihedral and dicyclic groups by their normal forms, $S_3$, $S_4$ and $A_4$ as permutations, $C_4 \rtimes C_4$), checks that each table is a group, and computes every invariant from the table. It asserts: the map and the counts of the opening pair; that $V_4$ is not cyclic; every entry of the table of invariants, and the kinds of the subgroups of order $4$; for $A_4$ and $D_6$ the order statistics, the subgroups of order $6$ (none in $A_4$, three in $D_6$, the rotations among them), the facts used in both proofs that $A_4$ has none, the centres, and that $A_4$ is the only group of order at most $15$ lacking a subgroup of some order dividing its order; the witnesses of the four false statements, including that the order statistics separate any two of the $28$ groups of order at most $15$ that have the same order; the answers to Exercises 1, 2, 3 (the witnesses in (b) and (d) and the counts in (e)), 4 (with the conjugation by $(1\,2\,3)$ and the failure of every $3$-cycle to commute with every product of two disjoint transpositions), 5 (by an explicit search for an isomorphism, and the subgroups $H$ and $K$), 8 (the counts in steps (3) and (4), and the witness $C_9$, $C_3 \times C_3$), 11 (over every order up to $15$), 12 (with the centres and the subgroups of order $8$ of $C_2 \times Q_8$ and $C_4 \rtimes C_4$, and, for the marking rule, fourteen pairwise non-isomorphic groups of order $16$, built as products, as metacyclic groups by normal forms, as $(C_2 \times C_2) \rtimes C_4$ and as the Pauli matrices, with their three classes of equal order statistics and the one abelian group in each), 14 and 16. It asserts instances only, which do not earn the mark `script`: Exercise 13 for the five abelian groups of order $16$, Exercise 15 for $p = 2, 3$. For the census it asserts that the table in this file equals the list it holds, that the list agrees with each theorem named in the unit (prime orders, $p^2$, $pq$, $p^3$, $2p$), the totals $28$ and $93$, and the arithmetic relating the published and corrected counts of the Small Groups Library (the difference $1{,}867$ and the share above $99$ per cent on both counts). The values themselves are reported from the library and not checked, so the census unit is not marked `script`.
