---
id: lesson.grp.abelian.primary-decomposition
title: The primary decomposition of a finite abelian group
cluster: grp.abelian
state: draft
assumes:
  - id: grp.products.internal-product-of-many
    reason: Every statement of the lesson says that a group is the internal direct product (or, for an infinite torsion group, the internal direct sum) of a family of subgroups; the working form used is that the multiplication map from the external product is bijective.
  - id: grp.products.internal-direct-product
    reason: The theorem on coprime splitting is stated with two factors, and its Proof B checks the two conditions of the criterion (trivial intersection, product is the whole group).
  - id: grp.homs.first-isomorphism
    reason: The proposition on powers and torsion identifies G/G[n] with G^n through the n-th power map. Through it, Proof B of coprime splitting, Step 1 of Proof B of the decomposition, and the size statement for primary components count a group as kernel times image.
  - id: grp.foundations.order-of-element
    reason: Used in nearly every proof in the form g^k = e if and only if the order of g divides k.
  - id: grp.foundations.order-of-power
    reason: The example of a cyclic group finds the order of a power of a generator.
  - id: grp.foundations.commuting-coprime-orders
    reason: Step 2 of Proof B of the decomposition shows the multiplication map is injective because commuting elements of coprime orders have a product whose order is the product of their orders.
  - id: grp.cosets.lagrange
    reason: Proof A of the decomposition uses that a^{|A|} = e. The size statement for primary components uses that the order of an element divides the order of the group. Proof A of uniqueness uses that the elements of a group of order a power of r have order a power of r.
  - id: grp.zoo.s3
    reason: The witnesses for the false statements without commutativity, and Exercises 6 and 14, are computed in S_3.
techniques: [tech.bezout-on-exponents, tech.squeeze-by-coprime-divisibility, tech.compare-sizes-to-force-equality,
             tech.recognise-a-product-from-inside, tech.identify-a-quotient-by-a-surjection,
             tech.argue-one-prime-at-a-time, tech.compute-order-as-lcm, tech.drop-a-hypothesis,
             tech.test-against-infinite-groups, tech.search-the-small-groups-first,
             tech.study-the-nth-power-map, tech.cover-by-a-product-of-cyclics]
connections:
  - from: grp.abelian.primary-decomposition
    rel: uses
    to: grp.abelian.coprime-splitting
    reason: Proof C splits off the part of one prime with the coprime splitting theorem and inducts on the number of primes dividing the order.
  - from: grp.abelian.finite-structure
    rel: uses
    to: grp.abelian.primary-decomposition
    reason: The structure theorem is reduced to abelian p-groups by the primary decomposition; the cyclic factors of prime power order for p are found inside A_p.
  - from: grp.abelian.primary-decomposition
    rel: generalises
    to: grp.products.crt
    reason: For a cyclic group of order n the primary components are cyclic of the prime power orders dividing n exactly, so the decomposition reads C_n = C_{p_1^{e_1}} x ... x C_{p_m^{e_m}}, which is the Chinese remainder theorem for cyclic groups (example grp.abelian.eg-cyclic-primary-parts).
  - from: grp.abelian.primary-decomposition-unique
    rel: contrasts-with
    to: grp.abelian.finite-structure
    reason: The primary components are determined as subgroups, while a decomposition into cyclic subgroups of prime power order is determined only up to the multiset of their orders; V_4 has three different such decompositions (grp.abelian.false-cyclic-decomposition-unique).
  - from: grp.abelian.primary-decomposition
    rel: specialises
    to: grp.nilpotent.finite-characterisation
    reason: A finite nilpotent group is the direct product of its Sylow subgroups; a finite abelian group is nilpotent, its Sylow p-subgroup is A_p, and that description becomes the primary decomposition.
  - from: grp.abelian.primary-component
    rel: illuminates
    to: grp.sylow.normal-iff-unique
    reason: In a finite abelian group of order p^e m with p not dividing m, A_p has order p^e and contains every subgroup of p-power order, so it is the one and only Sylow p-subgroup, and it is normal.
checks:
  scripts: [checks/primary_decomposition.py]
  attack: {date: 2026-12-04, objections: 17, open: 0, note: "two rounds, both with the attacker on the session's own model: round 1, 12 objections (4 gap, 1 error, 2 unclear, 5 nit); round 2 on the changed units, 5 (2 gap, 3 nit); all fixed; re-examined: the case m = 0, the uniqueness of cyclic decompositions when every A_p is cyclic, the uniqueness step of Proof C, and where Proof A counts"}
---

# The primary decomposition of a finite abelian group

Throughout, $A$ is an abelian group written multiplicatively, with identity $e$; $G$ is a group that need not be abelian. Some groups are written additively, and each time the text says so: the integers $\mathbb{Z}$, the integers modulo $n$ under addition, $\mathbb{Z}/n$, the group $\mathbb{Q}/\mathbb{Z}$, and products of these. The cyclic group of order $n$ written multiplicatively is $C_n$.

*Internal direct products.* Let $H_1, \dots, H_k$ be subgroups of $A$. The multiplication map

$$\mu : H_1 \times \cdots \times H_k \to A, \qquad (h_1, \dots, h_k) \mapsto h_1 h_2 \cdots h_k$$

is a homomorphism, because $A$ is abelian: $(h_1 h_1') \cdots (h_k h_k') = (h_1 \cdots h_k)(h_1' \cdots h_k')$ after reordering the factors. Here $A$ is the *internal direct product* of $H_1, \dots, H_k$ when $\mu$ is bijective, that is, when every element of $A$ is $h_1 \cdots h_k$ with $h_i \in H_i$ in exactly one way. Since $\mu$ is a homomorphism, it is injective exactly when $h_1 \cdots h_k = e$ with $h_i \in H_i$ forces every $h_i = e$. This is equivalent to the definition in [[grp.products.internal-product-of-many]]. For an infinite family $(H_j)$ the same words, with every element a product of finitely many $h_j \ne e$ from distinct $H_j$ in exactly one way, define an *internal direct sum*.

## Two cases first

<!-- unit: kind=pair id=grp.abelian.pair-z12-and-units-mod-21 check=attacked,script -->
**Two groups of order $12$, split the same way.**

*Case 1: the integers modulo $12$ under addition.* In this case only, the group is written additively, with identity $0$. The classes $x$ with $3x = 0$ are $0, 4, 8$; the classes with $4x = 0$ are $0, 3, 6, 9$. Add each of the first three to each of the last four:

| $+$ | $0$ | $3$ | $6$ | $9$ |
|---|---|---|---|---|
| $0$ | $0$ | $3$ | $6$ | $9$ |
| $4$ | $4$ | $7$ | $10$ | $1$ |
| $8$ | $8$ | $11$ | $2$ | $5$ |

Each of the twelve classes appears exactly once. For instance $7 = 4 + 3$ and $1 = 4 + 9$, and in no other way.

*Case 2: the units modulo $21$ under multiplication.* The classes modulo $21$ prime to $21$ are $1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20$, a group of order $12$ under multiplication. The ones with $x^4 = 1$ are $1, 8, 13, 20$; the ones with $x^3 = 1$ are $1, 4, 16$. Multiply each of the first four by each of the last three:

| $\times$ | $1$ | $4$ | $16$ |
|---|---|---|---|
| $1$ | $1$ | $4$ | $16$ |
| $8$ | $8$ | $11$ | $2$ |
| $13$ | $13$ | $10$ | $19$ |
| $20$ | $20$ | $17$ | $5$ |

Each of the twelve units appears exactly once. For instance $2 = 8 \cdot 16$.

**Prompt.** In each case the group has order $12 = 4 \cdot 3$. What are the two sets that were combined, described without listing them, and what does each table show? Are the two groups isomorphic? In Case 1, can you find a rule that takes $x$ to its two pieces; for instance, which multiples of $7$ are $4$ and $3$? Is there a matching rule in Case 2?

<details>
<summary>What the two cases share</summary>

In both cases one set is the elements whose order divides $4$ and the other is the elements whose order divides $3$. Each set is a subgroup, of order $4$ and $3$ respectively, the two meet only in the identity, and each table shows that every element of the group is, in exactly one way, an element of the first subgroup combined with an element of the second. So each group is the internal direct product of its elements of $2$-power order and its elements of $3$-power order.

The groups are not isomorphic. In Case 1 the class $3$ has order $4$, so the first subgroup is cyclic and the whole group is cyclic. In Case 2 every one of $1, 8, 13, 20$ squares to $1$, so there is no element of order $4$ at all. The split is the same; the pieces differ.

There is a rule. In Case 1, $4x$ is the piece of order dividing $3$ and $9x$ is the piece of order dividing $4$: $4 \cdot 7 = 28 \equiv 4$ and $9 \cdot 7 = 63 \equiv 3$, and $4x + 9x = 13x \equiv x$. In Case 2 the same exponents work multiplicatively: $x^4$ is the piece of order dividing $3$ and $x^9$ is the piece of order dividing $4$, since $x^4 x^9 = x^{13} = x$ because $x^{12} = 1$. For $x = 2$: $2^4 = 16$ and $2^9 = 512 \equiv 8$. The numbers $4$ and $9$ are a multiple of $4$ and a multiple of $3$ with $4 + 9 \equiv 1 \pmod{12}$; Proof A below explains why such a rule always exists.

</details>

## Statements

<!-- unit: kind=theorem id=grp.abelian.power-and-torsion-subgroups check=attacked -->
**Definition and proposition ($n$-th powers and $n$-torsion).** Let $G$ be an abelian group and $n$ a positive integer. Put

$$G[n] = \lbrace g \in G : g^n = e \rbrace, \qquad G^n = \lbrace g^n : g \in G \rbrace .$$

1. The $n$-th power map $\pi_n : G \to G$, $g \mapsto g^n$, is a homomorphism with kernel $G[n]$ and image $G^n$. So $G[n]$ and $G^n$ are subgroups of $G$.
2. $G / G[n] \cong G^n$.
3. If $G$ is finite, then $|G| = |G[n]| \cdot |G^n|$; equivalently $|G[n]| = [G : G^n]$.

Commutativity is used only to make $\pi_n$ a homomorphism. Without it, both sets can fail to be subgroups ([[grp.abelian.false-power-map-homomorphism-nonabelian]]).

<!-- unit: kind=definition id=grp.abelian.primary-component check=attacked -->
**Definition and proposition (primary component).** Let $A$ be an abelian group and $p$ a prime. An element has *$p$-power order* if its order is finite and equal to $p^k$ for some $k \ge 0$; the identity counts, with $k = 0$. The *$p$-primary component* of $A$ is

$$A_p = \lbrace a \in A : a \text{ has } p\text{-power order} \rbrace .$$

1. $A_p$ is a subgroup of $A$. It is the union of the increasing chain $A[p] \le A[p^2] \le A[p^3] \le \cdots$.
2. If $A$ is finite and $|A| = p^e m$ with $p$ not dividing $m$, then $A_p = A[p^e]$, and $|A_p|$ is a power of $p$.
3. In particular a finite abelian group $A$ has order a power of $p$ (it is a *$p$-group*) exactly when $A = A_p$.

<!-- unit: kind=theorem id=grp.abelian.coprime-splitting check=attacked -->
**Theorem (coprime splitting).** Let $A$ be an abelian group and let $m, n$ be coprime positive integers such that $a^{mn} = e$ for every $a \in A$. Write $1 = um + vn$ with integers $u, v$.

1. $A$ is the internal direct product of $A[m]$ and $A[n]$. The component of $a$ in $A[m]$ is $a^{vn}$, and its component in $A[n]$ is $a^{um}$.
2. $A[m] = A^n$ and $A[n] = A^m$.
3. If $A$ is finite of order $mn$, then $|A[m]| = m$ and $|A[n]| = n$.

<!-- unit: kind=theorem id=grp.abelian.primary-decomposition check=attacked -->
**Theorem (primary decomposition).** Let $A$ be a finite abelian group of order $n = p_1^{e_1} p_2^{e_2} \cdots p_m^{e_m}$, where $p_1, \dots, p_m$ are distinct primes and every $e_i \ge 1$. Put $q_i = n / p_i^{e_i}$.

1. $A$ is the internal direct product of $A_{p_1}, \dots, A_{p_m}$: every $a \in A$ is $a = a_1 a_2 \cdots a_m$ with $a_i \in A_{p_i}$, in exactly one way.
2. $|A_{p_i}| = p_i^{e_i}$ for each $i$.
3. $A_{p_i} = A[p_i^{e_i}] = A^{q_i}$. The integers $q_1, \dots, q_m$ have greatest common divisor $1$, and for any integers $c_1, \dots, c_m$ with $c_1 q_1 + \cdots + c_m q_m = 1$, the component $a_i$ of $a$ in part 1 is $a^{c_i q_i}$.
4. *(Torsion groups.)* Let $A$ be any abelian group, possibly infinite, in which every element has finite order. Then $A$ is the internal direct sum of its primary components $A_p$, $p$ running over all primes: every element of $A$ is a product of finitely many elements of $p$-power order for distinct primes $p$, and the factors other than $e$ are determined by the element.

When $A$ is trivial, $m = 0$: part 1 holds with the empty product, which is the trivial group; part 2 is vacuous, there being no $i$; and part 3, which speaks of integers $q_1, \dots, q_m$ with greatest common divisor $1$, is meant only for $m \ge 1$.

<!-- unit: kind=theorem id=grp.abelian.primary-decomposition-unique check=attacked -->
**Theorem (uniqueness of the primary decomposition).** Let $A$ be a finite abelian group, and suppose $A$ is the internal direct product of subgroups $B_1, \dots, B_k$, where $r_1, \dots, r_k$ are distinct primes, each $B_j$ is non-trivial, and $|B_j|$ is a power of $r_j$. Then $r_1, \dots, r_k$ are exactly the primes dividing $|A|$, and $B_j = A_{r_j}$ for every $j$.

The same holds for an abelian group $A$ in which every element has finite order, if $A$ is the internal direct sum of non-trivial subgroups $B_j$, every element of $B_j$ having $r_j$-power order for distinct primes $r_j$: then the $r_j$ are exactly the primes $p$ with $A_p \ne \lbrace e \rbrace$, and $B_j = A_{r_j}$.

So the primary decomposition is unique as a decomposition into subgroups, not merely up to isomorphism. This is special to grouping by primes. A decomposition of $A$ into cyclic subgroups of prime power order exists ([[grp.abelian.finite-structure]]) but need not be unique as a set of subgroups (it is unique, with non-trivial factors, when every $A_p$ is cyclic; see the next paragraph); only the list of their orders, counted with multiplicity, is determined by $A$, which is proved in [[grp.abelian.finite-structure]]. The smallest witness is [[grp.abelian.false-cyclic-decomposition-unique]].

*The cyclic case.* Suppose every $A_p$ is cyclic and $A$ is the internal direct product of non-trivial cyclic subgroups $Z_1, \dots, Z_s$, each of prime power order. For each prime $p$ that occurs, let $P_p$ be the product of the $Z_l$ of $p$-power order. Uniqueness of expressions in $A$ gives two things: $A$ is the internal direct product of the subgroups $P_p$ (an element of $A$ is uniquely a product of elements of the $Z_l$, and grouping the factors by prime writes it as a product of elements of the $P_p$; two such expressions, each expanded into elements of the $Z_l$, are expressions in the $Z_l$, so they agree), and each $P_p$ is the internal direct product of its own $Z_l$, so $|P_p|$ is the product of their orders, a power of $p$. Each $P_p$ is non-trivial, so the theorem just stated gives $P_p = A_p$. Now a non-trivial subgroup $H$ of the cyclic $p$-group $A_p$ contains an element $h$ of order $p^k$ with $k \ge 1$, hence the element $h^{p^{k-1}}$ of order $p$, hence the subgroup it generates, which is the one subgroup of order $p$ that a cyclic group has. So any two non-trivial subgroups of $A_p$ share that subgroup and do not meet only in $e$. If $P_p$ had two or more factors $Z_l$, it would be the internal direct product of one of them and the product of the rest, two non-trivial subgroups meeting only in $e$; so $P_p$ has exactly one factor, and that factor is $A_p$. The decomposition is therefore the primary decomposition itself.

## Proofs

<!-- unit: kind=proof id=grp.abelian.power-and-torsion-subgroups.proof-power-map of=grp.abelian.power-and-torsion-subgroups check=attacked -->
**Proof of the proposition on powers and torsion.**

*Idea.* In an abelian group the $n$-th power map respects products. Its kernel and image are then subgroups, and the first isomorphism theorem relates them.

For $g, h \in G$, $(gh)^n = g^n h^n$, because the $2n$ factors of $(gh)(gh) \cdots (gh)$ may be reordered when $G$ is abelian. So $\pi_n$ is a homomorphism. Its kernel is $\lbrace g : g^n = e \rbrace = G[n]$ and its image is $\lbrace g^n : g \in G \rbrace = G^n$, by the definitions. The kernel and the image of a homomorphism are subgroups, which proves 1. The first isomorphism theorem ([[grp.homs.first-isomorphism]]) applied to $\pi_n$ gives $G / \ker \pi_n \cong \operatorname{im} \pi_n$, which is 2. If $G$ is finite, then by Lagrange's theorem ([[grp.cosets.lagrange]]) $|G / G[n]| = |G| / |G[n]|$, and by 2 this equals $|G^n|$, which is 3. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.abelian.primary-component.proof-union-and-surjection of=grp.abelian.primary-component check=attacked -->
**Proof of the proposition on primary components.**

*Idea.* An element has $p$-power order exactly when some $p^k$-th power of it is $e$. For the size, map a product of cyclic $p$-groups onto $A_p$.

*1.* By [[grp.foundations.order-of-element]], $a^{p^k} = e$ exactly when the order of $a$ is finite and divides $p^k$, and the divisors of $p^k$ are $1, p, \dots, p^k$ by unique factorisation. So $a$ has $p$-power order exactly when $a \in A[p^k]$ for some $k$, that is, $A_p$ is the union of the sets $A[p^k]$. Each $A[p^k]$ is a subgroup by [[grp.abelian.power-and-torsion-subgroups]], and $A[p^k] \subseteq A[p^{k+1}]$ because $a^{p^k} = e$ gives $a^{p^{k+1}} = (a^{p^k})^p = e$. Two elements of the union lie in a common member of the chain, the larger of the two members containing them, and so do their product and their inverses. So the union contains $e$ and is closed under products and inverses: it is a subgroup.

*2.* Let $A$ be finite with $|A| = p^e m$ and $p \nmid m$. If $a \in A_p$, its order $p^k$ divides $|A|$ by Lagrange's theorem ([[grp.cosets.lagrange]]) applied to the subgroup generated by $a$. As $p^k$ is prime to $m$ and divides $p^e m$, it divides $p^e$; so $a^{p^e} = e$ and $a \in A[p^e]$. The reverse inclusion $A[p^e] \subseteq A_p$ is part 1. So $A_p = A[p^e]$.

For the size, list the elements of $A_p$ as $a_1, \dots, a_s$, and let $\langle a_i \rangle$ be the cyclic subgroup each generates. The map

$$\varphi : \langle a_1 \rangle \times \cdots \times \langle a_s \rangle \to A_p, \qquad (x_1, \dots, x_s) \mapsto x_1 \cdots x_s$$

is a homomorphism because $A$ is abelian, and it is onto, because $a_i$ is the image of the tuple with $a_i$ in place $i$ and $e$ elsewhere. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) and Lagrange's theorem, $|A_p|$ times $|\ker \varphi|$ is the order of the domain, which is the product of the orders of the $a_i$, a power of $p$. So $|A_p|$ divides a power of $p$ and is itself a power of $p$.

The same argument, with $A_p$ replaced by any finite abelian group $B$ in which every element has order dividing a positive integer $k$, shows: $|B|$ divides a power of $k$, so every prime dividing $|B|$ divides $k$. $\quad (\ast)$

This is the argument of the lesson on generators of abelian groups ([[tech.cover-by-a-product-of-cyclics]]); there it gives [[grp.abelian.order-divides-power-of-exponent]], which contains $(\ast)$. Cauchy's theorem for abelian groups ([[grp.abelian.cauchy-abelian]]) gives $(\ast)$ too: a prime $r$ dividing $|B|$ would give an element of order $r$ in $B$, and then $r$ divides $k$. That route is not circular. The two proofs of [[grp.abelian.cauchy-abelian]], in the lesson on the converse of Lagrange's theorem, are an induction through the quotient by a cyclic subgroup and the present argument with the group mapped onto from a product of cyclic groups; they use Lagrange's theorem, quotient groups, the first isomorphism theorem and orders of powers, and neither uses this lesson. What does use this lesson is Proof B of the converse of Lagrange's theorem ([[grp.abelian.converse-of-lagrange]]), which is why that theorem is never cited here as a source of $(\ast)$. This lesson's default route takes $(\ast)$ from the argument above and needs neither.

*3.* If $|A| = p^e$ then $A = A[p^e] = A_p$ by 2, with $m = 1$, since every element of $A$ satisfies $a^{|A|} = e$. Conversely if $A = A_p$ then $|A| = |A_p|$ is a power of $p$ by 2. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.abelian.power-and-torsion-subgroups]], [[grp.cosets.lagrange]], [[grp.homs.first-isomorphism]]; optionally, for $(\ast)$ only, [[grp.abelian.cauchy-abelian]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.abelian.coprime-splitting.proof-bezout of=grp.abelian.coprime-splitting check=attacked -->
**Proof A of coprime splitting: Bezout on the exponent.**

*Idea.* $a = a^{1} = a^{um + vn} = a^{um} a^{vn}$, and each factor is killed by the right power.

*1.* Let $a \in A$. Since $um + vn = 1$, $a = a^{um} a^{vn}$. Now $(a^{vn})^m = (a^{mn})^v = e$, so $a^{vn} \in A[m]$, and $(a^{um})^n = (a^{mn})^u = e$, so $a^{um} \in A[n]$. Hence $A = A[m] A[n]$. If $a \in A[m] \cap A[n]$, then $a^{um} = (a^m)^u = e$ and $a^{vn} = (a^n)^v = e$, so $a = a^{um} a^{vn} = e$. Both subgroups are normal because $A$ is abelian, so $A$ is their internal direct product by [[grp.products.internal-direct-product]]. Given $a = bc$ with $b \in A[m]$, $c \in A[n]$, uniqueness of the expression and the expression $a = a^{vn} \cdot a^{um}$ found above give $b = a^{vn}$ and $c = a^{um}$.

*2.* If $a \in A$ then $(a^n)^m = e$, so $A^n \subseteq A[m]$. If $a \in A[m]$ then $a = a^{um} a^{vn} = a^{vn} = (a^v)^n \in A^n$. So $A[m] = A^n$, and by the symmetric argument $A[n] = A^m$.

*3.* Let $A$ be finite of order $mn$. By 1, $\mu$ is a bijection from $A[m] \times A[n]$ to $A$, so $|A[m]| \cdot |A[n]| = mn$. Every element of $A[m]$ has order dividing $m$, so by $(\ast)$ in [[grp.abelian.primary-component.proof-union-and-surjection]] every prime dividing $|A[m]|$ divides $m$; such a prime does not divide $n$. So $|A[m]|$ is prime to $n$; it divides $mn$, hence divides $m$. In the same way $|A[n]|$ divides $n$. Their product is $mn$, so $|A[m]| = m$ and $|A[n]| = n$. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], $(\ast)$ of [[grp.abelian.primary-component.proof-union-and-surjection]] for part 3.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.abelian.coprime-splitting.proof-count-kernel-and-image of=grp.abelian.coprime-splitting check=attacked -->
**Proof B of coprime splitting, for finite $A$: count a kernel and an image.**

*Idea.* The $m$-th power map has kernel $A[m]$ and lands in $A[n]$. The first isomorphism theorem then makes $A[m] \cdot A[n]$ at least as large as $A$. No Bezout identity is used.

Let $A$ be finite. If $a \in A[m] \cap A[n]$, the order of $a$ divides both $m$ and $n$, hence divides $\gcd(m, n) = 1$, so $a = e$. Since the intersection is trivial, the map $A[m] \times A[n] \to A[m] A[n]$, $(b, c) \mapsto bc$, is injective (if $bc = b'c'$ then $b'^{-1} b = c' c^{-1}$ lies in both subgroups, so is $e$), and it is onto by the definition of $A[m] A[n]$, which is a subgroup because $A$ is abelian. So

$$|A[m] A[n]| = |A[m]| \cdot |A[n]| .$$

The $m$-th power map $\pi_m$ has kernel $A[m]$ and image $A^m$ by [[grp.abelian.power-and-torsion-subgroups]], and $A^m \subseteq A[n]$ because $(a^m)^n = a^{mn} = e$. By part 3 of that proposition,

$$|A| = |A[m]| \cdot |A^m| \le |A[m]| \cdot |A[n]| = |A[m] A[n]| \le |A| .$$

So equality holds throughout: $A[m] A[n] = A$, which with the trivial intersection gives part 1 by [[grp.products.internal-direct-product]]; and $|A^m| = |A[n]|$, which with $A^m \subseteq A[n]$ gives $A^m = A[n]$. Exchanging $m$ and $n$ gives $A^n = A[m]$, which is part 2. Part 3 is proved from part 1 as in Proof A. $\blacksquare$

*Uses.* [[grp.abelian.power-and-torsion-subgroups]], [[grp.products.internal-direct-product]].
*Packaging.* Direct: an inequality squeezed into an equality.

<!-- unit: kind=proof id=grp.abelian.primary-decomposition.proof-bezout-idempotents of=grp.abelian.primary-decomposition check=attacked -->
**Proof A of the primary decomposition: one Bezout identity for all the primes.**

*Idea.* The numbers $q_i = n / p_i^{e_i}$ have no common prime factor, so $1 = \sum_i c_i q_i$. Raising $a$ to both sides splits $a$ into the pieces $a^{c_i q_i}$, and the $q_i$-th powers then separate the pieces.

If $m = 0$, $A$ is trivial: part 1 holds with the empty product and part 2 is vacuous. Assume from now on that $m \ge 1$.

*The $q_i$ are coprime.* A prime dividing every $q_i$ divides $n$, so it is some $p_j$; but $p_j$ does not divide $q_j$. So the $q_i$ have greatest common divisor $1$. The integer combinations of $q_1, \dots, q_m$ form a subgroup of $\mathbb{Z}$, which is $d \mathbb{Z}$ for its least positive element $d$; $d$ divides each $q_i$, so $d = 1$. Hence there are integers $c_i$ with $c_1 q_1 + \cdots + c_m q_m = 1$.

*Every element is a product of pieces.* Let $a \in A$. Powers of $a$ commute, so

$$a = a^{c_1 q_1 + \cdots + c_m q_m} = a^{c_1 q_1} a^{c_2 q_2} \cdots a^{c_m q_m} .$$

By Lagrange's theorem the order of $a$ divides $n$, so $a^n = e$ ([[grp.foundations.order-of-element]]). Hence

$$\left(a^{c_i q_i}\right)^{p_i^{e_i}} = a^{c_i n} = (a^n)^{c_i} = e ,$$

so the order of $a^{c_i q_i}$ divides $p_i^{e_i}$, and $a^{c_i q_i} \in A_{p_i}$. So the multiplication map $\mu$ from $A_{p_1} \times \cdots \times A_{p_m}$ to $A$ is onto.

*The pieces are unique.* Suppose $a_1 a_2 \cdots a_m = e$ with $a_i \in A_{p_i}$, and fix $j$. For $i \ne j$ the order of $a_i$ is a power of $p_i$ that divides $n$, so it divides $p_i^{e_i}$, which divides $q_j$; so $a_i^{q_j} = e$. Raise $a_1 \cdots a_m = e$ to the power $q_j$; as $A$ is abelian, $a_1^{q_j} \cdots a_m^{q_j} = e$, and every factor except $a_j^{q_j}$ is $e$. So $a_j^{q_j} = e$, and the order of $a_j$ divides $q_j$. It is also a power of $p_j$, and $p_j$ does not divide $q_j$; so the order is $1$ and $a_j = e$. So $\mu$ is injective, which proves part 1.

*Part 3.* $A_{p_i} = A[p_i^{e_i}]$ by [[grp.abelian.primary-component]]. Every $q_i$-th power lies in $A[p_i^{e_i}]$, since $(a^{q_i})^{p_i^{e_i}} = a^n = e$. Conversely, if $a \in A_{p_i}$, then $a$ written as in part 1 has $a$ in place $i$ and $e$ elsewhere; the pieces found above are another such expression, so by uniqueness $a = a^{c_i q_i} = (a^{c_i})^{q_i} \in A^{q_i}$. So $A_{p_i} = A^{q_i}$, and the same uniqueness shows that the component of any $a$ in $A_{p_i}$ is $a^{c_i q_i}$.

*Part 2.* By part 1, $\mu$ is a bijection, so $n = |A_{p_1}| \cdots |A_{p_m}|$. Each $|A_{p_i}|$ is a power of $p_i$ by part 2 of [[grp.abelian.primary-component]]. By unique factorisation of $n$, $|A_{p_i}| = p_i^{e_i}$.

*Part 4.* Let $A$ be abelian with every element of finite order, and let $a \in A$ have order $k = r_1^{f_1} \cdots r_s^{f_s}$, with distinct primes $r_j$ and $f_j \ge 1$. The computation above, with $k$ in place of $n$ and $k_j = k / r_j^{f_j}$ in place of $q_j$, uses only $a^k = e$; it writes $a = a^{d_1 k_1} \cdots a^{d_s k_s}$ with $\sum_j d_j k_j = 1$ and $a^{d_j k_j} \in A_{r_j}$. For uniqueness, suppose $b_1 \cdots b_t = e$ with $b_j \in A_{s_j}$ for distinct primes $s_j$. Put $N = |b_1| \cdots |b_t|$ and $N_j = N / |b_j|$. For $i \ne j$, $|b_i|$ divides $N_j$, so the argument above gives $b_j^{N_j} = e$; the order of $b_j$ is a power of $s_j$ and is prime to $N_j$, so $b_j = e$. Now if an element has two such expressions, $\prod_p a_p = \prod_p a_p'$, with only finitely many factors different from $e$, then $\prod_p a_p a_p'^{-1} = e$ with $a_p a_p'^{-1} \in A_p$, a subgroup; by what was just shown every $a_p a_p'^{-1} = e$, so $a_p = a_p'$ for every $p$. This is part 4. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.foundations.order-of-element]], [[grp.abelian.primary-component]]; for part 2 also unique factorisation of integers.
*Packaging.* Direct; existence and uniqueness separately.

<!-- unit: kind=proof id=grp.abelian.primary-decomposition.proof-coprime-orders-and-count of=grp.abelian.primary-decomposition check=attacked -->
**Proof B of parts 1 to 3: find the sizes first, then count.**

*Idea.* First show $|A_{p}| = p^e$ for each prime separately, by counting the kernel and image of a power map. Then the multiplication map is injective because a product of commuting elements of coprime orders has order the product of their orders, and a map between finite sets of the same size that is injective is a bijection. No Bezout identity is used for parts 1 and 2; part 3 is about integers $c_i$ with $\sum_i c_i q_i = 1$, and their existence is proved below by the argument of Proof A.

*Step 1: $|A_{p_i}| = p_i^{e_i}$.* Fix $i$, write $p = p_i$, $e = e_i$, $q = q_i$. By [[grp.abelian.primary-component]], $A_p = A[p^e]$, which is the kernel of the $p^e$-th power map; its image $A^{p^e}$ lies in $A[q]$, because $(a^{p^e})^q = a^n = e$. Every element of $A[q]$ has order dividing $q$, so by $(\ast)$ in [[grp.abelian.primary-component.proof-union-and-surjection]] no prime outside those dividing $q$ divides $|A[q]|$; in particular $p \nmid |A[q]|$. As $A^{p^e} \le A[q]$, Lagrange's theorem gives that $|A^{p^e}|$ divides $|A[q]|$, so $p \nmid |A^{p^e}|$. By [[grp.abelian.power-and-torsion-subgroups]], $n = |A_p| \cdot |A^{p^e}|$. Here $|A_p|$ is a power of $p$ by [[grp.abelian.primary-component]] and $|A^{p^e}|$ is prime to $p$, so $|A_p|$ is the exact power of $p$ dividing $n$: $|A_p| = p^e$. This is part 2.

*Step 2: $\mu$ is injective.* Let $a_i \in A_{p_i}$ with $a_1 \cdots a_m = e$. The $a_i$ commute and their orders are powers of distinct primes, hence pairwise coprime. By [[grp.foundations.commuting-coprime-orders]], $a_1 a_2$ has order $|a_1| |a_2|$; this is prime to $|a_3|$ and $a_1 a_2$ commutes with $a_3$, so $a_1 a_2 a_3$ has order $|a_1||a_2||a_3|$; continuing, the order of $a_1 \cdots a_m$ is $|a_1| \cdots |a_m|$. That order is $1$, so every $|a_i| = 1$.

*Step 3: count.* The domain of $\mu$ has $p_1^{e_1} \cdots p_m^{e_m} = n = |A|$ elements by Step 1. An injective map between finite sets of the same size is a bijection, so $\mu$ is bijective. This is part 1.

*Part 3.* $A_{p_i} = A[p_i^{e_i}]$ by [[grp.abelian.primary-component]], and $A^{q_i} \subseteq A[p_i^{e_i}]$ as in Proof A. The restriction of the $q_i$-th power map to $A_{p_i}$ has trivial kernel, since an element of $A_{p_i}$ with $a^{q_i} = e$ has order dividing both $p_i^{e_i}$ and $q_i$; so the $q_i$-th powers of the elements of $A_{p_i}$ are $p_i^{e_i}$ distinct elements of $A^{q_i}$. So $|A^{q_i}| \ge |A_{p_i}|$, and with the inclusion, $A^{q_i} = A_{p_i}$. The $q_i$ have greatest common divisor $1$: a prime dividing every $q_i$ divides $n$, so it is some $p_j$, but $p_j$ does not divide $q_j$. So integers $c_i$ with $\sum_i c_i q_i = 1$ exist: the integer combinations of the $q_i$ form a subgroup $d\mathbb{Z}$ of $\mathbb{Z}$, with $d$ its least positive element, and $d$ divides every $q_i$, so $d = 1$. Given such $c_i$, the element $a^{c_i q_i}$ lies in $A^{q_i} = A_{p_i}$ and $\prod_i a^{c_i q_i} = a$, so by part 1 it is the component of $a$. $\blacksquare$

*Uses.* [[grp.abelian.primary-component]] and $(\ast)$ in its proof, [[grp.abelian.power-and-torsion-subgroups]], [[grp.cosets.lagrange]], [[grp.foundations.commuting-coprime-orders]].
*Packaging.* Direct: sizes first, then an injection between sets of equal size.

<!-- unit: kind=proof id=grp.abelian.primary-decomposition.proof-split-off-one-prime of=grp.abelian.primary-decomposition check=attacked -->
**Proof C of parts 1 and 2: split off one prime at a time.**

*Idea.* Coprime splitting, applied to the coprime pair of exponents $p_1^{e_1}$ and $q_1$, separates the $p_1$-part from the rest, which is a smaller group with one prime fewer.

Induction on the number $m$ of distinct primes dividing $|A|$. If $m = 0$, $A$ is trivial and there is nothing to prove. If $m = 1$, every element of $A$ has order dividing $n = p_1^{e_1}$ by Lagrange's theorem, so $A = A_{p_1}$, of order $p_1^{e_1}$.

Let $m \ge 2$ and write $p = p_1$, $e = e_1$, $q = q_1$. Every element satisfies $a^{p^e q} = a^n = e$, and $p^e$, $q$ are coprime. By [[grp.abelian.coprime-splitting]], applied with $p^e$ and $q$ in place of the two coprime integers named $m$ and $n$ in that theorem (here $m$ and $n$ keep their meaning in the present theorem), $A$ is the internal direct product of $A[p^e]$ and $B = A[q]$, of orders $p^e$ and $q$. Here $A[p^e] = A_p$ by [[grp.abelian.primary-component]].

$B$ is abelian of order $q = p_2^{e_2} \cdots p_m^{e_m}$, with $m - 1$ distinct primes, so by the induction hypothesis $B$ is the internal direct product of $B_{p_2}, \dots, B_{p_m}$ with $|B_{p_i}| = p_i^{e_i}$. Now $B_{p_i} = A_{p_i}$ for $i \ge 2$: the inclusion $B_{p_i} \subseteq A_{p_i}$ holds because $B \subseteq A$, and if $a \in A_{p_i}$ then its order is a power of $p_i$ dividing $n$, so it divides $p_i^{e_i}$, which divides $q$; so $a \in A[q] = B$ and $a \in B_{p_i}$.

Every $a \in A$ is uniquely $a_1 b$ with $a_1 \in A_{p_1}$ and $b \in B$, and every $b \in B$ is uniquely $a_2 \cdots a_m$ with $a_i \in B_{p_i} = A_{p_i}$. So every $a$ is $a_1 a_2 \cdots a_m$ with $a_i \in A_{p_i}$. For uniqueness, let $a_1 a_2 \cdots a_m = a_1' a_2' \cdots a_m'$ with $a_i, a_i' \in A_{p_i}$. For $i \ge 2$, $A_{p_i} = B_{p_i}$ lies in $B$, so $a_2 \cdots a_m$ and $a_2' \cdots a_m'$ both lie in $B$. Uniqueness of the expression $a_1 b$ gives $a_1 = a_1'$ and $a_2 \cdots a_m = a_2' \cdots a_m'$, and uniqueness in $B$ then gives $a_i = a_i'$ for every $i \ge 2$. This is part 1; part 2 was found along the way. $\blacksquare$

*Uses.* [[grp.abelian.coprime-splitting]], [[grp.abelian.primary-component]], [[grp.cosets.lagrange]].
*Packaging.* Induction on the number of distinct primes dividing $|A|$.

**Comparing the three proofs.**

- **Proof A** is one identity applied elementwise: $a = \prod_i a^{c_i q_i}$. It produces the projections $a \mapsto a^{c_i q_i}$ explicitly (these are the maps $x \mapsto 4x$ and $x \mapsto 9x$ of Case 1), and it counts very little. Parts 1 and 3 count only through Lagrange's theorem, a count of cosets, used to know that $n$ kills every element (and, in part 3, to know that $A_{p_i} = A[p_i^{e_i}]$); part 4 does not count at all, since the integer that kills $a$ is the order of $a$; and part 2 reads the sizes off the bijection $\mu$, $|A| = |A_{p_1}| \cdots |A_{p_m}|$. That part 4 needs no count is why it **generalises**: for part 4 the same identity is used with the order of the single element $a$ in place of $|A|$, so it works in any abelian group in which every element has finite order, however large, and gives a direct sum (for example $\mathbb{Q}/\mathbb{Z}$, in [[grp.abelian.eg-q-mod-z-primary]]). The sizes in part 2 are not visible in it; they need $(\ast)$, or Cauchy's theorem for abelian groups ([[grp.abelian.cauchy-abelian]], whose proofs do not depend on this lesson).
- **Proof B** never writes a Bezout identity. It uses the order of a product of commuting elements, and counting, and it finds the sizes first. Counting needs $A$ finite, so it says nothing about part 4.
- **Proof C** is an induction built on coprime splitting. If coprime splitting is proved by Proof A of that theorem, Proof C is Proof A taken one prime at a time: the same idea in other packaging. If coprime splitting is proved by its Proof B, which compares a kernel and an image, then Proof C uses no Bezout identity either, and its idea is that of Proof B of coprime splitting ([[tech.study-the-nth-power-map]]): for a positive integer $k$, the $k$-th power map of a finite abelian group $A$ is $|A[k]|$-to-one, so its image has $|A| / |A[k]|$ elements.

So there are two ideas: Bezout on exponents (Proof A, and Proof C with Bezout inside), and counting (Proof B, and Proof C with counting inside). Both need the fact $(\ast)$ for the sizes. Only the first reaches infinite torsion groups.

<!-- unit: kind=proof id=grp.abelian.primary-decomposition-unique.proof-compare-sizes of=grp.abelian.primary-decomposition-unique check=attacked -->
**Proof A of uniqueness, for finite $A$: an inclusion and a count.**

*Idea.* Each $B_j$ sits inside $A_{r_j}$, and the two have the same size.

Every element of $B_j$ has order dividing $|B_j|$ by Lagrange's theorem, and $|B_j|$ is a power of $r_j$, so $B_j \subseteq A_{r_j}$. Since $\mu : B_1 \times \cdots \times B_k \to A$ is a bijection, $|A| = |B_1| \cdots |B_k|$. Each $|B_j|$ is a power $r_j^{f_j}$ with $f_j \ge 1$, because $B_j$ is non-trivial. So by unique factorisation the primes dividing $|A|$ are exactly $r_1, \dots, r_k$, and $r_j^{f_j}$ is the exact power of $r_j$ dividing $|A|$. By part 2 of [[grp.abelian.primary-decomposition]], $|A_{r_j}| = r_j^{f_j} = |B_j|$. A subset of a finite set with the same number of elements is the whole set, so $B_j = A_{r_j}$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.abelian.primary-decomposition]] (part 2).
*Packaging.* Direct: an inclusion, then equal sizes.

<!-- unit: kind=proof id=grp.abelian.primary-decomposition-unique.proof-components-of-a-power of=grp.abelian.primary-decomposition-unique check=attacked -->
**Proof B of uniqueness: the components of a power.**

*Idea.* Take $a$ of $r$-power order and write it as a product of elements of the $B_j$. Killing $a$ by a power of $r$ kills each factor, and a factor whose order is a power of a different prime is then $e$.

The inclusion $B_j \subseteq A_{r_j}$ holds as in Proof A when $A$ is finite, and by hypothesis in the torsion form. For the reverse inclusion let $r$ be a prime and $a \in A_r$, of order $r^t$. Write $a = b_1 \cdots b_k$ with $b_j \in B_j$ (in the torsion form, all but finitely many $b_j$ are $e$, and the argument runs over those that are not). Raising to the power $r^t$ and using that $A$ is abelian,

$$e = a^{r^t} = b_1^{r^t} \cdots b_k^{r^t}, \qquad b_j^{r^t} \in B_j .$$

The identity is also $e \cdot e \cdots e$, and expressions are unique, so $b_j^{r^t} = e$ for every $j$. For $j$ with $r_j \ne r$, the order of $b_j$ divides $r^t$ and is a power of $r_j$, so it is $1$ and $b_j = e$. Hence if $r = r_j$ for some $j$ then $a = b_j \in B_j$, and if $r$ is none of the $r_j$ then $a = e$. So $A_{r_j} \subseteq B_j$, hence $B_j = A_{r_j}$; and $A_r = \lbrace e \rbrace$ for every prime $r$ outside $r_1, \dots, r_k$, while each $A_{r_j} = B_j$ is non-trivial. So the $r_j$ are exactly the primes $p$ with $A_p \ne \lbrace e \rbrace$. For finite $A$ these are exactly the primes dividing $|A|$. If $p$ divides $|A|$, part 2 of [[grp.abelian.primary-decomposition]] gives $|A_p| = p^f$, where $p^f$ is the exact power of $p$ dividing $|A|$ and $f \ge 1$, so $A_p \ne \lbrace e \rbrace$. If $p$ does not divide $|A|$, an element of $A_p$ has order $p^t$ dividing $|A|$ by Lagrange's theorem, so $t = 0$ and $A_p = \lbrace e \rbrace$ (this is part 2 of [[grp.abelian.primary-component]] with exponent $0$). This identifies the primes. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]] for the first inclusion and for the primes not dividing $|A|$; for the primes of a finite group, [[grp.abelian.primary-decomposition]] (part 2).
*Packaging.* Direct, elementwise.

Proof A rests on the size statement and so on finiteness. Proof B uses only uniqueness of expressions, which is why it also covers torsion groups that are infinite. Both use the fact that $A_r$ is defined by a property of single elements; that is what fails for decompositions into cyclic subgroups ([[grp.abelian.false-cyclic-decomposition-unique]]).

## Examples and false neighbours

<!-- unit: kind=example id=grp.abelian.eg-units-mod-21 check=attacked,script -->
**Example (the units modulo $21$).** Let $A$ be the group of units modulo $21$ under multiplication, of order $12 = 2^2 \cdot 3$. Here $q_2 = 3$ and $q_3 = 4$, and $1 = 3 \cdot 3 + 4 \cdot (-2)$. By part 3 of [[grp.abelian.primary-decomposition]], the component of $x$ in $A_2$ is $x^{9}$, and its component in $A_3$ is $x^{-8}$, which equals $x^{4}$ because $x^{12} = 1$.

| $x$ | order of $x$ | $x^9$, in $A_2$ | $x^4$, in $A_3$ |
|---|---|---|---|
| $1$ | $1$ | $1$ | $1$ |
| $2$ | $6$ | $8$ | $16$ |
| $4$ | $3$ | $1$ | $4$ |
| $5$ | $6$ | $20$ | $16$ |
| $8$ | $2$ | $8$ | $1$ |
| $10$ | $6$ | $13$ | $4$ |
| $11$ | $6$ | $8$ | $4$ |
| $13$ | $2$ | $13$ | $1$ |
| $16$ | $3$ | $1$ | $16$ |
| $17$ | $6$ | $20$ | $4$ |
| $19$ | $6$ | $13$ | $16$ |
| $20$ | $2$ | $20$ | $1$ |

So $A_2 = \lbrace 1, 8, 13, 20 \rbrace$, of order $4$, and $A_3 = \lbrace 1, 4, 16 \rbrace$, of order $3$, as part 2 requires. Every element of $A_2$ squares to $1$, so $A_2$ is not cyclic; it is a Klein four-group ([[grp.zoo.v4]]). By part 1 of [[grp.abelian.primary-decomposition]], $A$ is the internal direct product of $A_2$ and $A_3$, so $A \cong A_2 \times A_3 \cong C_2 \times C_2 \times C_3$. In particular $A$ is not cyclic: no element in the table has order $12$. This agrees with the ring isomorphism of the Chinese remainder theorem, $x \mapsto (x \bmod 3, x \bmod 7)$, which carries $A$ isomorphically onto the product of the unit groups modulo $3$ and modulo $7$, of orders $2$ and $6$; both of those are cyclic, and their product $C_2 \times C_6$ has $2$-part $C_2 \times C_2$. More unit groups are in [[grp.zoo.units-mod-n]].

<!-- unit: kind=example id=grp.abelian.eg-cyclic-primary-parts check=attacked,script -->
**Example (a cyclic group).** Let $A = \langle g \rangle$ be cyclic of order $n = p_1^{e_1} \cdots p_m^{e_m}$. By part 3 of [[grp.abelian.primary-decomposition]], $A_{p_i} = A^{q_i}$, the set of $q_i$-th powers of elements $g^k$, which is $\langle g^{q_i} \rangle$. By [[grp.foundations.order-of-power]] the order of $g^{q_i}$ is $n / \gcd(n, q_i) = n / q_i = p_i^{e_i}$. So each primary component of a cyclic group is cyclic, and

$$C_n \cong C_{p_1^{e_1}} \times C_{p_2^{e_2}} \times \cdots \times C_{p_m^{e_m}} ,$$

which is the Chinese remainder theorem for cyclic groups ([[grp.products.crt]]) applied repeatedly. For $n = 360 = 2^3 \cdot 3^2 \cdot 5$ the components are $\langle g^{45} \rangle$, $\langle g^{40} \rangle$ and $\langle g^{72} \rangle$, of orders $8$, $9$ and $5$.

<!-- unit: kind=example id=grp.abelian.eg-q-mod-z-primary check=attacked,script -->
**Example (an infinite torsion group: $\mathbb{Q}/\mathbb{Z}$).** In this example the group is written additively. Every element $x + \mathbb{Z}$ of $\mathbb{Q}/\mathbb{Z}$ has finite order: if $x = a/b$ in lowest terms with $b \ge 1$, the order is $b$. So part 4 of [[grp.abelian.primary-decomposition]] applies, and $(\mathbb{Q}/\mathbb{Z})_p$ is the set of classes of fractions whose denominator in lowest terms is a power of $p$.

The recipe of Proof A works element by element. The class of $\tfrac{1}{6}$ has order $6 = 2 \cdot 3$; with $k_2 = 3$, $k_3 = 2$ and $1 = 1 \cdot 3 + (-1) \cdot 2$, its components are $3 \cdot \tfrac16 = \tfrac12$ and $-2 \cdot \tfrac16 = -\tfrac13 \equiv \tfrac23$, and indeed $\tfrac12 + \tfrac23 = \tfrac76 \equiv \tfrac16$. The class of $\tfrac{7}{12}$ has order $12$; with $1 = 3 \cdot 3 + (-2) \cdot 4$ its components are $9 \cdot \tfrac{7}{12} = \tfrac{21}{4} \equiv \tfrac14$ and $-8 \cdot \tfrac{7}{12} = -\tfrac{14}{3} \equiv \tfrac13$, and $\tfrac14 + \tfrac13 = \tfrac{7}{12}$. No single integer $n$ kills every element, so the global version of Proof A, with $n = |A|$, is not available; the elementwise version is. Each $(\mathbb{Q}/\mathbb{Z})_p$ is a Prüfer group ([[grp.zoo.q-and-q-mod-z]]), and $\mathbb{Q}/\mathbb{Z}$ is their direct sum.

<!-- unit: kind=false-statement id=grp.abelian.false-primary-parts-nonabelian check=attacked,script -->
**False: "in a finite group the elements of $p$-power order form a subgroup, and the group is the product of these subgroups" (the hypothesis *abelian*, dropped).**

*Why it is tempting.* Nothing in the definition of $A_p$ mentions commutativity, and for abelian groups the statement is the theorem of this lesson.

*Witness.* $S_3$ ([[grp.zoo.s3]]) with $p = 2$. The elements of $2$-power order are $e$, $(1\,2)$, $(1\,3)$, $(2\,3)$: four elements, and $4$ does not divide $6$, so they do not form a subgroup. Directly: $(1\,2)(1\,3) = (1\,3\,2)$ has order $3$. The elements of $3$-power order, $e$, $(1\,2\,3)$, $(1\,3\,2)$, do form a subgroup. The $4 \times 3 = 12$ products of an element of the first set with an element of the second cannot all be different in a group of order $6$. $S_3$ is the smallest witness, because every group of order less than $6$ is abelian.

*Where the argument fails.* In proving that $A_p$ is closed under products, an abelian group gives $(ab)^{p^k} = a^{p^k} b^{p^k}$, so $a^{p^k} = b^{p^k} = e$ forces $(ab)^{p^k} = e$. In $S_3$, $((1\,2)(1\,3))^2 = (1\,2\,3) \ne e$ although both factors square to $e$. Exercise 15 shows that the statement holds for a finite group as soon as each of these sets is a subgroup.

<!-- unit: kind=false-statement id=grp.abelian.false-power-map-homomorphism-nonabelian check=attacked,script -->
**False: "in any group, $G[n]$ and $G^n$ are subgroups" (again without *abelian*).**

*Why it is tempting.* In an abelian group they are the kernel and the image of a homomorphism, and in many small non-abelian groups some of them still happen to be subgroups.

*Witness.* $S_3$. For $n = 2$: $G[2]$ is the set of four elements $e$, $(1\,2)$, $(1\,3)$, $(2\,3)$, not a subgroup, while $G^2 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is a subgroup. For $n = 3$: $G[3] = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is a subgroup, while $G^3$ is the set of four elements $e$, $(1\,2)$, $(1\,3)$, $(2\,3)$, since a transposition is its own cube and a $3$-cycle cubes to $e$. So each of the two sets fails for some $n$.

*Where the argument fails.* The squaring map of $S_3$ is not a homomorphism: the square of $(1\,2)(1\,3) = (1\,3\,2)$ is $(1\,2\,3)$, but the product of the squares of $(1\,2)$ and $(1\,3)$ is $e$. Without a homomorphism, $G[n]$ is not a kernel and $G^n$ is not an image. Exercise 14 explores when the relation of [[grp.abelian.power-and-torsion-subgroups]] survives in non-abelian groups.

<!-- unit: kind=false-statement id=grp.abelian.false-primary-decomposition-not-torsion check=attacked -->
**False: "every abelian group is the direct sum of its primary components" (the hypothesis that every element has finite order, dropped).**

*Why it is tempting.* Part 4 of the theorem drops finiteness, and $A_p$ is defined in every abelian group.

*Witness.* In this unit groups are written additively. In $\mathbb{Z}$ every primary component is $\lbrace 0 \rbrace$, since no non-zero integer has finite order, but $\mathbb{Z} \ne \lbrace 0 \rbrace$. A less blunt witness: the full product $P = \prod_p \mathbb{Z}/p$ over all primes. Its $p$-primary component is the copy of $\mathbb{Z}/p$ in the $p$-th place, since an element killed by $p^k$ has zero coordinate at every other prime $q$ ($p^k$ is a unit modulo $q$). The sum of these components is the set of sequences with finitely many non-zero entries, which misses the element with every entry $1$; that element has infinite order, as $k \cdot 1 = 0$ in $\mathbb{Z}/p$ for every prime $p$ only when $k = 0$.

*Where the argument fails.* Proof A begins with an integer that kills the element, $|A|$ or the order of $a$; for an element of infinite order there is none, so there is nothing to write as $\sum c_i q_i$. The torsion elements of any abelian group do form a subgroup, and part 4 applies to it; that subgroup is [[grp.abelian.torsion-subgroup]].

<!-- unit: kind=false-statement id=grp.abelian.false-pairwise-trivial-intersections check=attacked,script -->
**False: "if $H_1, \dots, H_k$ are subgroups of an abelian group $A$ with $H_1 H_2 \cdots H_k = A$ and $H_i \cap H_j = \lbrace e \rbrace$ for all $i \ne j$, then $A$ is their internal direct product."**

*Why it is tempting.* For two subgroups it is the criterion of [[grp.products.internal-direct-product]], and the proofs above check injectivity one prime at a time.

*Witness.* $A = C_2 \times C_2 = \lbrace e, x, y, xy \rbrace$, with $H_1 = \langle x \rangle$, $H_2 = \langle y \rangle$, $H_3 = \langle xy \rangle$. Any two meet only in $e$ and $H_1 H_2 = A$ already. But $x \cdot y \cdot xy = e$ with no factor equal to $e$, so the product map from $H_1 \times H_2 \times H_3$, which has $8$ elements, onto $A$, which has $4$, is not injective.

*Where the argument fails.* Injectivity needs each $H_j$ to meet the product of all the others only in $e$; meeting each of the others separately only in $e$ is not enough. In the primary decomposition this holds because the product of the $A_{p_i}$ with $i \ne j$ consists of elements of order prime to $p_j$; the uniqueness step of Proof A of the primary decomposition (the paragraph "The pieces are unique" of [[grp.abelian.primary-decomposition.proof-bezout-idempotents]]) raises everything to the power $q_j$ for exactly this reason. Exercise 5 asks for that argument.

<!-- unit: kind=false-statement id=grp.abelian.false-cyclic-decomposition-unique check=attacked,script -->
**False: "a decomposition of a finite abelian group into cyclic subgroups of prime power order is unique as a set of subgroups" (the hypothesis *distinct primes* of the uniqueness theorem, dropped).**

*Why it is tempting.* The primary decomposition is unique as a set of subgroups ([[grp.abelian.primary-decomposition-unique]]), and the cyclic decomposition refines it.

*Witness.* $C_2 \times C_2 = \lbrace e, x, y, xy \rbrace$ is the internal direct product of any two of its three subgroups of order $2$: of $\langle x \rangle$ and $\langle y \rangle$, of $\langle x \rangle$ and $\langle xy \rangle$, and of $\langle y \rangle$ and $\langle xy \rangle$. So it has three different decompositions into cyclic subgroups of prime power order. A witness with factors of different orders: $C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$ with $|x| = 4$, $|y| = 2$. Its cyclic subgroups of order $4$ are $\langle x \rangle$ and $\langle xy \rangle$, both containing $x^2$, and its subgroups of order $2$ are $\langle x^2 \rangle$, $\langle y \rangle$, $\langle x^2 y \rangle$. Each subgroup of order $4$ together with either of the two subgroups of order $2$ other than $\langle x^2 \rangle$ gives a decomposition: four in all, for instance $\langle x \rangle \times \langle y \rangle = \langle x \rangle \times \langle x^2 y \rangle$.

*What is true.* The orders of the factors, $2, 2$ and $4, 2$ here, are the same in every such decomposition; that is the uniqueness part of [[grp.abelian.finite-structure]].

*Where the argument fails.* Both proofs of uniqueness compare each $B_j$ with $A_{r_j}$, a subgroup defined by a property of single elements, which the decomposition cannot change. With two factors for the same prime there is no such subgroup to compare with: $A_2$ is the whole group, and in $C_2 \times C_2$ nothing distinguishes one element of order $2$ from another.

## Exercises

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $A = C_{12} \times C_{18} = \langle x \rangle \times \langle y \rangle$, with $|x| = 12$ and $|y| = 18$. Find $|A_2|$ and $|A_3|$, and write each of $A_2$ and $A_3$ as an internal direct product of cyclic subgroups, giving generators.

<details>
<summary>Solution</summary>

**Answer.** $|A_2| = 8$ and $A_2 = \langle x^3 \rangle \times \langle y^9 \rangle \cong C_4 \times C_2$. $|A_3| = 27$ and $A_3 = \langle x^4 \rangle \times \langle y^2 \rangle \cong C_3 \times C_9$.

$|A| = 216 = 2^3 \cdot 3^3$, so $A_2 = A[8]$ and $A_3 = A[27]$ by [[grp.abelian.primary-component]]. An element $x^i y^j$ satisfies $(x^i y^j)^8 = e$ exactly when $x^{8i} = e$ and $y^{8j} = e$, that is, $12 \mid 8i$ and $18 \mid 8j$, that is, $3 \mid i$ and $9 \mid j$. So $A_2$ consists of the $x^i y^j$ with $i \in \lbrace 0, 3, 6, 9 \rbrace$ and $j \in \lbrace 0, 9 \rbrace$: it is $\langle x^3 \rangle \times \langle y^9 \rangle$, with $|x^3| = 4$ and $|y^9| = 2$. Likewise $(x^i y^j)^{27} = e$ exactly when $12 \mid 27 i$ and $18 \mid 27 j$, that is, $4 \mid i$ and $2 \mid j$; so $A_3 = \langle x^4 \rangle \times \langle y^2 \rangle$, with $|x^4| = 3$ and $|y^2| = 9$. In each case the two cyclic subgroups lie in different factors of $A$, so they meet only in $e$ and every element of the set is uniquely a product. Check: $8 \cdot 27 = 216$.

Although $8$ divides $|A|$, $A$ has no element of order $8$: the largest order in $A_2$ is $4$.

**Techniques.** None from the registry. The solution reads $A_2$ and $A_3$ off from part 2 of [[grp.abelian.primary-component]] and solves divisibility conditions on exponents.

**Where else.** The same computation for any product of cyclic groups shows that the primary components of a product are the products of the primary components; this is how [[grp.abelian.finite-structure]] reads elementary divisors off a product of cyclic groups. The absence of an element of order $8$ is the kind of fact counted in [[grp.abelian.exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Let $A$ be the group of units modulo $35$ under multiplication.

(a) List the elements of $A_2$ and of $A_3$.
(b) Write $2$ as $a b$ with $a \in A_2$ and $b \in A_3$, and give the orders of $a$ and $b$.

<details>
<summary>Solution</summary>

**Answer.** (a) $A_2 = \lbrace 1, 6, 8, 13, 22, 27, 29, 34 \rbrace$ and $A_3 = \lbrace 1, 11, 16 \rbrace$. (b) $2 = 22 \cdot 16$, with $22$ of order $4$ and $16$ of order $3$.

$|A| = 24 = 2^3 \cdot 3$, so $A_2 = A[8]$ and $A_3 = A[3]$ ([[grp.abelian.primary-component]]). A class $x$ prime to $35$ satisfies $x^k \equiv 1 \pmod{35}$ exactly when $x^k \equiv 1$ modulo $5$ and modulo $7$. Modulo $5$ every unit has $x^4 \equiv 1$, and modulo $7$ every unit has $x^6 \equiv 1$.

(a) *$A[8]$.* Modulo $5$, $x^8 = (x^4)^2 \equiv 1$ always. Modulo $7$, $x^8 = x^6 x^2 \equiv x^2$, which is $1$ exactly when $x \equiv \pm 1$. The units modulo $35$ that are $\equiv 1 \pmod 7$ are $1, 8, 22, 29$ (the class $15$ is not a unit), and those that are $\equiv 6 \pmod 7$ are $6, 13, 27, 34$ (the class $20$ is not a unit). That is eight elements, as part 2 of [[grp.abelian.primary-decomposition]] requires.

*$A[3]$.* Modulo $5$, $x^3 \equiv 1$ together with $x^4 \equiv 1$ gives $x = x^4 (x^3)^{-1} \equiv 1$. Modulo $7$, the solutions of $x^3 \equiv 1$ are $1, 2, 4$. The classes modulo $35$ that are $1$ modulo $5$ and $1, 2, 4$ modulo $7$ are $1, 16, 11$.

(b) $q_2 = 3$, $q_3 = 8$ and $1 = 3 \cdot 3 + 8 \cdot (-1)$, so by part 3 of [[grp.abelian.primary-decomposition]] the components of $2$ are $2^9$ and $2^{-8}$. Now $2^9 = 512 \equiv 22$, and $2^{12} = 4096 \equiv 1$, so $2^{-8} = 2^4 = 16$. Check: $22 \cdot 16 = 352 \equiv 2$. The orders: $22^2 \equiv 29$ and $29^2 = 841 \equiv 1$, so $22$ has order $4$; $16^3 = 4096 \equiv 1$ and $16 \ne 1$, so $16$ has order $3$. Their product $2$ has order $12$.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** The split modulo $5$ and modulo $7$ is the Chinese remainder theorem for rings, the same tool as in [[grp.abelian.eg-units-mod-21]]; the unit groups modulo $n$ are surveyed in [[grp.zoo.units-mod-n]]. Splitting an element into commuting parts of coprime orders is also the key step of [[grp.abelian.exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Here $A$ is a finite abelian group. Give a proof or a witness for each.

(a) If $|A| = 2m$ with $m$ odd, then $A$ has exactly one element of order $2$.
(b) If $|A| = 4m$ with $m$ odd, then $A$ has exactly one element of order $2$.
(c) If $9$ divides $|A|$, then $A_3$ has at least $9$ elements.
(d) If $9$ divides $|A|$, then $A$ has an element of order $9$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) Every element of order $2$ lies in $A_2$, and $|A_2| = 2$ by part 2 of [[grp.abelian.primary-decomposition]]. A group of order $2$ is $\lbrace e, t \rbrace$ with $t$ of order $2$, so $t$ is the only element of order $2$ in $A$.

(b) $C_2 \times C_2 = \lbrace e, x, y, xy \rbrace$, of order $4 = 4 \cdot 1$, has three elements of order $2$. The theorem gives $|A_2| = 4$ and says nothing about which group of order $4$ it is.

(c) $|A_3|$ is the exact power of $3$ dividing $|A|$, which is at least $9$.

(d) $C_3 \times C_3$ has order $9$ and every element $g$ satisfies $g^3 = e$, so no element has order $9$.

**Techniques.** None from the registry. Parts (a) and (c) apply part 2 of [[grp.abelian.primary-decomposition]] directly; (b) and (d) are settled by a witness.

**Where else.** Part (a) is used for the product of all the elements of a finite abelian group ([[grp.abelian.product-of-all-elements]]) and in the count of abelian groups of order $2m$ in [[grp.abelian.invariant-factors]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** In the following argument, $A$ is a finite abelian group of order $n = p_1^{e_1} \cdots p_m^{e_m}$, $q_i = n / p_i^{e_i}$, and $c_1, \dots, c_m$ are integers with $\sum_i c_i q_i = 1$. Supply the missing step.

> Let $a \in A$. Since $\sum_i c_i q_i = 1$, we have $a = a^{c_1 q_1} a^{c_2 q_2} \cdots a^{c_m q_m}$. $\quad \underline{\qquad\qquad}\quad$ Hence $a^{c_i q_i} \in A_{p_i}$ for each $i$, and every element of $A$ is a product of elements of $A_{p_1}, \dots, A_{p_m}$.

<details>
<summary>Solution</summary>

**Answer.** For each $i$, $\left(a^{c_i q_i}\right)^{p_i^{e_i}} = a^{c_i q_i p_i^{e_i}} = a^{c_i n} = (a^n)^{c_i} = e$, because $a^n = e$: the order of $a$ divides $n$ by Lagrange's theorem ([[grp.cosets.lagrange]]). So the order of $a^{c_i q_i}$ divides $p_i^{e_i}$ ([[grp.foundations.order-of-element]]), and the divisors of $p_i^{e_i}$ are powers of $p_i$.

The missing step needs both facts: that $q_i p_i^{e_i} = n$, which is why the $q_i$ were chosen as they were, and that $n$ kills every element.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** The same step, with the order of a single element in place of $n$, proves part 4 of [[grp.abelian.primary-decomposition]] for infinite torsion groups, and it splits an element into parts of coprime orders in [[grp.abelian.exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.05 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 5.** Let $A$ be a finite abelian group of order $n = p_1^{e_1} \cdots p_m^{e_m}$ with distinct primes $p_i$, and let $a_i \in A_{p_i}$ for each $i$ with $a_1 a_2 \cdots a_m = e$. Put some of the lines below in order to prove that every $a_i = e$. Two lines do not belong.

- **A.** Fix $j$, and put $q_j = n / p_j^{e_j}$.
- **B.** In that product every factor $a_i^{q_j}$ with $i \ne j$ equals $e$, because the order of $a_i$ is a power of $p_i$ dividing $n$, hence divides $p_i^{e_i}$, which divides $q_j$.
- **C.** Raising both sides of $a_1 a_2 \cdots a_m = e$ to the power $q_j$ and using that $A$ is abelian gives $a_1^{q_j} a_2^{q_j} \cdots a_m^{q_j} = e$.
- **D.** What is left of the product is $a_j^{q_j} = e$, so the order of $a_j$ divides $q_j$.
- **E.** The order of $a_j$ is a power of $p_j$, and $p_j$ does not divide $q_j$, so the order of $a_j$ is $1$ and $a_j = e$. As $j$ was arbitrary, every $a_i$ is $e$.
- **F.** The order of $a_j$ divides $n$, so $a_j^n = e$, and therefore $a_j = e$.
- **G.** The subgroups $A_{p_i}$ meet pairwise only in $e$, so $a_j = e$.

<details>
<summary>Solution</summary>

**Answer.** A, C, B, D, E. Lines F and G do not belong.

A introduces $q_j$, which every other line uses. C produces the product that B calls "that product". B removes every factor but one, and D names the one left. E finishes.

F is wrong: $a_j^n = e$ holds for every element of $A$, and says nothing about $a_j$ being $e$. G is wrong: subgroups that pairwise meet only in $e$ need not be independent, as [[grp.abelian.false-pairwise-trivial-intersections]] shows in $C_2 \times C_2$; what is needed is that $a_j$ is not a product of elements from the other components, and that is what the lines A to E prove.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The same squeeze shows that $A[m] \cap A[n]$ is trivial in [[grp.abelian.coprime-splitting.proof-count-kernel-and-image]], and that a subgroup of order prime to $p$ meets a $p$-subgroup only in $e$ in [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The following proof is wrong. Find the first step that fails, and say why.

> *Claim.* Let $G$ be a finite group and $m, n$ coprime positive integers with $g^{mn} = e$ for every $g \in G$. Then $G \cong G[m] \times G[n]$, where $G[k] = \lbrace g \in G : g^k = e \rbrace$.
>
> 1. Choose integers $u, v$ with $um + vn = 1$.
> 2. For $g \in G$, $g = g^{um + vn} = g^{um} g^{vn}$, since powers of one element commute.
> 3. $(g^{vn})^m = (g^{mn})^v = e$, so $g^{vn} \in G[m]$; likewise $g^{um} \in G[n]$.
> 4. If $g \in G[m] \cap G[n]$, the order of $g$ divides $\gcd(m, n) = 1$, so $g = e$.
> 5. So every element of $G$ is a product of an element of $G[n]$ and an element of $G[m]$, and $G[m] \cap G[n] = \lbrace e \rbrace$. Hence $G$ is the internal direct product of $G[m]$ and $G[n]$, and $G \cong G[m] \times G[n]$.

<details>
<summary>Solution</summary>

**Answer.** Step 5. Steps 1 to 4 are correct in every group, but the criterion for an internal direct product applies to two normal subgroups, and $G[m]$ and $G[n]$ need not be subgroups at all.

*Witness.* $G = S_3$, $m = 2$, $n = 3$; every element of $S_3$ has order $1$, $2$ or $3$, so $g^6 = e$ for all $g$. With $u = -1$, $v = 1$, steps 2 and 3 write each $g$ as $g^{-2} \cdot g^{3}$ with $g^{-2} \in G[3]$ and $g^{3} \in G[2]$. But $G[2] = \lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$ is not a subgroup ([[grp.abelian.false-power-map-homomorphism-nonabelian]]). The expression is not unique either: of the $4 \cdot 3 = 12$ products $ab$ with $a \in G[2]$, $b \in G[3]$, each $3$-cycle and the identity arise once and each transposition arises three times. And $S_3$ is not isomorphic to a product of a group of order $2$ with a group of order $3$, which would be abelian.

The step from "trivial intersection" to "unique expression" uses closure: from $bc = b'c'$ one wants $b'^{-1} b = c' c^{-1}$ to lie in both sets, which needs both to be subgroups. The theorem [[grp.abelian.coprime-splitting]] is the correct statement, for abelian groups.

**Techniques.** [[tech.drop-a-hypothesis]], [[tech.search-the-small-groups-first]].

**Where else.** The statement becomes true for a finite group in which each set $G_p$ of elements of $p$-power order is a subgroup, by Exercise 15 and one more step. Exercise 15 makes $G$ the internal direct product of the $G_p$, with elements of different $G_p$ commuting. Write $g = \prod_p g_p$ with $g_p \in G_p$; then $g^m = \prod_p g_p^m$ with $g_p^m \in G_p$, so by uniqueness $g^m = e$ exactly when every $g_p^m = e$. For $p$ dividing $m$ this always holds, since the order of $g_p$ is a power of $p$ dividing $mn$ and $p \nmid n$; for $p$ not dividing $m$ it holds only when $g_p = e$. So $G[m]$ is the product of the $G_p$ with $p \mid m$, and likewise $G[n]$ is the product of the $G_p$ with $p \mid n$ (every $G_p$ with $p \nmid mn$ is trivial). These are normal subgroups meeting only in $e$ whose product is $G$, so $G \cong G[m] \times G[n]$. Such groups are the finite nilpotent groups ([[grp.nilpotent.finite-characterisation]]). The same failure of closure is the false statement [[grp.abelian.false-primary-parts-nonabelian]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** How many elements of order $6$ does $C_2 \times C_4 \times C_3 \times C_9$ have? How many of order $36$?

<details>
<summary>Solution</summary>

**Answer.** $24$ of order $6$ and $72$ of order $36$.

Let $A = C_2 \times C_4 \times C_3 \times C_9$, of order $216 = 2^3 \cdot 3^3$. The elements of the first two factors have $2$-power order and those of the last two have $3$-power order, so the subgroups $P = C_2 \times C_4$ (with the last two coordinates trivial) and $Q = C_3 \times C_9$ lie in $A_2$ and $A_3$; they have orders $8$ and $27$, so $P = A_2$ and $Q = A_3$ by part 2 of [[grp.abelian.primary-decomposition]]. Every $a \in A$ is uniquely $a = bc$ with $b \in P$, $c \in Q$. As $b$ and $c$ commute and have coprime orders, $|a| = |b| \cdot |c|$ ([[grp.foundations.commuting-coprime-orders]]). So $|a| = 6$ exactly when $|b| = 2$ and $|c| = 3$, and $|a| = 36$ exactly when $|b| = 4$ and $|c| = 9$.

*In $P = C_2 \times C_4$.* The elements with $b^2 = e$ are those whose coordinates have order dividing $2$: $2 \cdot 2 = 4$ of them, so $3$ of order $2$. The elements with $b^4 = e$ are all $8$, so $8 - 4 = 4$ have order $4$.

*In $Q = C_3 \times C_9$.* The elements with $c^3 = e$: $3 \cdot 3 = 9$, so $8$ of order $3$. All $27$ satisfy $c^9 = e$, so $27 - 9 = 18$ have order $9$.

So there are $3 \cdot 8 = 24$ elements of order $6$ and $4 \cdot 18 = 72$ of order $36$.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.compute-order-as-lcm]].

**Where else.** Counting elements of each order one prime at a time is how the isomorphism type of a finite abelian group is recovered from its order statistics in [[grp.abelian.finite-structure]]; counting solutions of $x^d = e$ is the move behind [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** True or false? Give a proof or a witness for each.

(a) If $H$ is a subgroup of a finite abelian group $A$, then $H$ is the internal direct product of the subgroups $H \cap A_p$, $p$ running over the primes dividing $|A|$.
(b) Every subgroup of $C_2 \times C_2$ is of the form $H_1 \times H_2$, with $H_1$ a subgroup of the first factor and $H_2$ a subgroup of the second.
(c) Every subgroup of $C_4 \times C_3$ is of the form $H_1 \times H_2$, with $H_1$ a subgroup of the first factor and $H_2$ a subgroup of the second.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) $H$ is a finite abelian group, and its elements of $p$-power order are the elements of $A$ of $p$-power order that lie in $H$: $H_p = H \cap A_p$. By [[grp.abelian.primary-decomposition]] applied to $H$, $H$ is the internal direct product of the $H_p$ for the primes $p$ dividing $|H|$. For a prime $p$ dividing $|A|$ but not $|H|$, $H \cap A_p$ is trivial (its elements have $p$-power order dividing $|H|$, so order $1$), and adding a trivial factor changes nothing.

(b) Write $C_2 \times C_2 = \langle x \rangle \times \langle y \rangle$. The subgroup $\lbrace e, xy \rbrace$ is not of that form: the subgroups of the form $H_1 \times H_2$ are $\lbrace e \rbrace$, $\langle x \rangle$, $\langle y \rangle$ and the whole group, and none of these is $\lbrace e, xy \rbrace$.

(c) Write $C_4 \times C_3 = \langle x \rangle \times \langle y \rangle$ with $|x| = 4$, $|y| = 3$. Its $2$-component is $\langle x \rangle$ and its $3$-component is $\langle y \rangle$, since these have orders $4$ and $3$ and consist of elements of $2$-power and $3$-power order. By (a), every subgroup $H$ is $(H \cap \langle x \rangle) \times (H \cap \langle y \rangle)$.

In (b) both factors are $2$-groups, so the decomposition into factors is not a primary decomposition, and (a) gives nothing.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** The subgroups of an arbitrary direct product, such as the diagonal in (b), are described by [[grp.products.goursat]]. Part (a) reduces counting the subgroups of a finite abelian group to $p$-groups (Exercise 12), and [[grp.pgroups.counting-subgroups]] counts them there.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.09 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 9.** Find an abelian group $A$ and an integer $n \ge 2$ such that

(a) $A[n] = \lbrace e \rbrace$ but $A^n \ne A$;
(b) $A[n] \ne \lbrace e \rbrace$ but $A^n = A$.

(c) Show that no finite abelian group has either property.

<details>
<summary>Solution</summary>

**Answer.** (a) The integers under addition, with $n = 2$. (b) The non-zero complex numbers under multiplication, with $n = 2$. (c) For finite $A$, $A[n]$ is trivial exactly when $A^n = A$.

(a) Written additively, $A[2]$ is the set of integers $k$ with $2k = 0$, which is $\lbrace 0 \rbrace$, and $A^2$ is the set of even integers, which is not all of $\mathbb{Z}$.

(b) In the group of non-zero complex numbers, $-1 \ne 1$ and $(-1)^2 = 1$, so $A[2] \ne \lbrace 1 \rbrace$. Every non-zero complex number $r e^{i\theta}$ is the square of $\sqrt{r}\, e^{i\theta/2}$, so $A^2 = A$. (The group $\mathbb{Q}/\mathbb{Z}$, written additively, also works: $\tfrac12 + \mathbb{Z}$ has order $2$, and $x + \mathbb{Z} = 2\,(\tfrac{x}{2} + \mathbb{Z})$.)

(c) By part 3 of [[grp.abelian.power-and-torsion-subgroups]], $|A[n]| = [A : A^n]$ for finite $A$. So $A[n]$ is trivial exactly when $A^n$ has index $1$, that is, when $A^n = A$. Each of (a) and (b) asks for one of these without the other.

The example in (a) also shows that $A[n]$ and $A / A^n$ need not be isomorphic: in $\mathbb{Z}$ with $n = 2$ the first is trivial and the second has order $2$. For finite abelian groups they always have the same order, by (c), and in fact they are isomorphic, which follows from [[grp.abelian.finite-structure]].

**Techniques.** [[tech.test-against-infinite-groups]], [[tech.study-the-nth-power-map]].

**Where else.** A group with $A^n = A$ for every $n \ge 1$ is divisible ([[grp.abelian.divisible-group]]); the complex numbers and $\mathbb{Q}/\mathbb{Z}$ are the standard examples ([[grp.zoo.q-and-q-mod-z]]). The equality in (c) is used again in [[grp.abelian.dual-group]] to compare subgroups with quotients.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $f : A \to B$ be a homomorphism of abelian groups and $p$ a prime.

(a) Show that $f(A_p) \subseteq B_p$.
(b) Show that if $f$ is an isomorphism then $f(A_p) = B_p$.
(c) Let $A$ and $B$ be finite. Show that $A \cong B$ if and only if $A_p \cong B_p$ for every prime $p$.

<details>
<summary>Solution</summary>

(a) Let $a \in A_p$, of order $p^k$. Then $f(a)^{p^k} = f(a^{p^k}) = f(e) = e$, so the order of $f(a)$ divides $p^k$ ([[grp.foundations.order-of-element]]) and is a power of $p$. So $f(a) \in B_p$.

(b) By (a), $f(A_p) \subseteq B_p$ and $f^{-1}(B_p) \subseteq A_p$, since $f^{-1}$ is also a homomorphism. Applying $f$ to the second inclusion gives $B_p \subseteq f(A_p)$.

(c) If $f : A \to B$ is an isomorphism, then by (b) its restriction is an isomorphism from $A_p$ onto $B_p$, for every $p$.

Conversely, suppose that for every prime $p$ there is an isomorphism $\varphi_p : A_p \to B_p$. Let $p_1, \dots, p_m$ be the primes dividing $|A| \cdot |B|$; for every other prime both components are trivial. By [[grp.abelian.primary-decomposition]], $A$ is the internal direct product of $A_{p_1}, \dots, A_{p_m}$ (a component that is trivial may be included without changing anything), and so is $B$ of the $B_{p_i}$. Define $\varphi : A \to B$ by

$$\varphi(a_1 \cdots a_m) = \varphi_{p_1}(a_1) \cdots \varphi_{p_m}(a_m), \qquad a_i \in A_{p_i} .$$

This is well defined because each $a$ has exactly one such expression. It is a homomorphism: if $a = \prod a_i$ and $a' = \prod a_i'$, then $a a' = \prod (a_i a_i')$ with $a_i a_i' \in A_{p_i}$, as $A$ is abelian, so this is the expression of $aa'$, and $\varphi(aa') = \prod \varphi_{p_i}(a_i) \varphi_{p_i}(a_i') = \varphi(a) \varphi(a')$, as $B$ is abelian. The same construction with the inverses $\varphi_{p_i}^{-1}$ gives a map $B \to A$ inverse to $\varphi$. So $\varphi$ is an isomorphism. $\blacksquare$

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** Part (c) reduces the classification of finite abelian groups to $p$-groups, which is the first step of [[grp.abelian.finite-structure]]. Part (b) says each $A_p$ is a characteristic subgroup ([[grp.homs.characteristic-subgroup]]). Exercise 13 applies (b) to automorphisms.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Prove that a finite abelian group is cyclic if and only if each of its primary components is cyclic. Deduce that the group of units modulo $21$ is not cyclic.

<details>
<summary>Solution</summary>

Let $A$ have order $n = p_1^{e_1} \cdots p_m^{e_m}$.

*If $A$ is cyclic.* Every subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]), so each $A_{p_i}$ is cyclic.

*If each $A_{p_i}$ is cyclic.* By part 2 of [[grp.abelian.primary-decomposition]], $|A_{p_i}| = p_i^{e_i}$, so $A_{p_i}$ has a generator $g_i$ of order $p_i^{e_i}$. Put $g = g_1 g_2 \cdots g_m$. The $g_i$ commute and have pairwise coprime orders, so by [[grp.foundations.commuting-coprime-orders]], applied $m - 1$ times as in Step 2 of [[grp.abelian.primary-decomposition.proof-coprime-orders-and-count]], the order of $g$ is $p_1^{e_1} \cdots p_m^{e_m} = n$. An element of order $|A|$ generates $A$, so $A$ is cyclic. $\blacksquare$

*Units modulo $21$.* By [[grp.abelian.eg-units-mod-21]], the $2$-component is $\lbrace 1, 8, 13, 20 \rbrace$, in which every element squares to $1$; a group of order $4$ with no element of order $4$ is not cyclic. So the units modulo $21$ do not form a cyclic group.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.compute-order-as-lcm]].

**Where else.** The statement for $A = C_m \times C_n$ is [[grp.products.crt]]. It is also a step in one proof that a finite subgroup of the multiplicative group of a field is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]): there each $A_p$ has at most $p$ solutions of $x^p = e$, hence is cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** How many subgroups does $C_6 \times C_2$ have? How many does $C_6 \times C_{10}$ have?

<details>
<summary>Solution</summary>

**Answer.** $10$ and $20$.

*Reduction to the components.* Let $A$ be finite abelian. By Exercise 8(a), each subgroup $H$ is the internal direct product of the $H \cap A_p$. Conversely, given a subgroup $K_p \le A_p$ for each $p$ dividing $|A|$, the product $K = \prod_p K_p$ is a subgroup (a product of subgroups of an abelian group), and $K \cap A_p = K_p$: an element of $K$ is uniquely $\prod_p k_p$ with $k_p \in K_p \subseteq A_p$, and it lies in $A_p$ exactly when all the other $k_{p'}$ are $e$, by uniqueness in $A$. So $H \mapsto (H \cap A_p)_p$ is a bijection from the subgroups of $A$ to the families of subgroups of the components, and the number of subgroups of $A$ is the product over $p$ of the number of subgroups of $A_p$.

*$C_6 \times C_2 = \langle x \rangle \times \langle y \rangle$*, with $|x| = 6$, $|y| = 2$, order $12$. Then $A_2 = A[4] = \langle x^3 \rangle \times \langle y \rangle$, a Klein four-group, and $A_3 = \langle x^2 \rangle$, cyclic of order $3$. The Klein four-group has $5$ subgroups: the trivial one, the whole group, and $\lbrace e, t \rbrace$ for each of its three elements $t$ of order $2$; by Lagrange's theorem there are no others. A group of prime order has $2$. So $5 \cdot 2 = 10$.

*$C_6 \times C_{10} = \langle x \rangle \times \langle z \rangle$*, with $|x| = 6$, $|z| = 10$, order $60 = 2^2 \cdot 3 \cdot 5$. Then $A_2 = \langle x^3 \rangle \times \langle z^5 \rangle$, a Klein four-group, $A_3 = \langle x^2 \rangle$ of order $3$ and $A_5 = \langle z^2 \rangle$ of order $5$. So $5 \cdot 2 \cdot 2 = 20$.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** The same reduction counts subgroups of every finite nilpotent group; the counts for abelian $p$-groups are in [[grp.pgroups.counting-subgroups]] and [[grp.pgroups.elementary-abelian]] (the subgroups of an elementary abelian group are subspaces).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $A$ be a finite abelian group, and let $p_1, \dots, p_m$ be the primes dividing $|A|$.

(a) Prove that the automorphism group of $A$ is isomorphic to the direct product of the automorphism groups of $A_{p_1}, \dots, A_{p_m}$.
(b) Find the number of automorphisms of $C_2 \times C_6$, and of $C_{12}$.

<details>
<summary>Solution</summary>

(a) Let $\sigma$ be an automorphism of $A$. By Exercise 10(b), $\sigma(A_{p_i}) = A_{p_i}$, so the restriction $\sigma_i$ of $\sigma$ to $A_{p_i}$ is an automorphism of $A_{p_i}$. Define

$$\Phi(\sigma) = (\sigma_1, \dots, \sigma_m) .$$

*$\Phi$ is a homomorphism.* The restriction of $\sigma \tau$ to $A_{p_i}$ is the composite of the restrictions, because $\tau$ maps $A_{p_i}$ into $A_{p_i}$.

*$\Phi$ is injective.* If every $\sigma_i$ is the identity, then for $a = a_1 \cdots a_m$ with $a_i \in A_{p_i}$, $\sigma(a) = \sigma(a_1) \cdots \sigma(a_m) = a_1 \cdots a_m = a$.

*$\Phi$ is onto.* Given automorphisms $\tau_i$ of $A_{p_i}$, define $\tau(a_1 \cdots a_m) = \tau_1(a_1) \cdots \tau_m(a_m)$. As in Exercise 10(c) this is well defined, a homomorphism, and bijective with inverse built from the $\tau_i^{-1}$; and its restriction to $A_{p_i}$ is $\tau_i$. $\blacksquare$

(b) **Answer.** $12$ and $4$.

*$C_2 \times C_6$.* Its $2$-component is a Klein four-group $\lbrace e, s, t, st \rbrace$ and its $3$-component is cyclic of order $3$ (as in Exercise 12 with the factors exchanged). An automorphism of the Klein four-group fixes $e$ and permutes the three elements of order $2$. Every one of the $6$ permutations $\sigma$ of them, extended by $\sigma(e) = e$, is an automorphism. To check $\sigma(ab) = \sigma(a) \sigma(b)$: if $a$ or $b$ is $e$ there is nothing to check; if $a = b \ne e$, both sides are $e$, since every element squares to $e$; if $a, b$ are distinct and not $e$, then $ab$ is the third element $c$ of order $2$, and $\sigma(a) \sigma(b)$ is the product of two distinct elements of order $2$, so it is the third one, which is $\sigma(c)$ because $\sigma$ permutes the three. A cyclic group of order $3$ has $2$ automorphisms, one for each generator the chosen generator can be sent to ([[grp.homs.aut-of-cyclic]]). So there are $6 \cdot 2 = 12$.

*$C_{12}$.* Its components are cyclic of orders $4$ and $3$, with $2$ automorphisms each ([[grp.homs.aut-of-cyclic]]), so there are $2 \cdot 2 = 4$. This agrees with the count of units modulo $12$: $1, 5, 7, 11$.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** The automorphism group of a finite nilpotent group splits over its Sylow subgroups in the same way. The automorphism group of an elementary abelian group of order $p^k$ is a general linear group ([[grp.pgroups.elementary-abelian]]), which is where the $6$ for the Klein four-group comes from.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** For a group $G$ (not assumed abelian) and an integer $n \ge 1$, let $G[n]$ be the set of $g$ with $g^n = e$ and $G^n$ the set of $n$-th powers.

(a) For $G = S_3$ and $n = 2$, and for $G = S_3$ and $n = 3$, decide which of $G[n]$ and $G^n$ are subgroups.
(b) For which $n \ge 1$ is $g \mapsto g^n$ a homomorphism from $S_3$ to itself?
(c) Find a non-abelian group $G$ and an $n$ for which $G[n]$ and $G^n$ are both subgroups, but $|G| \ne |G[n]| \cdot |G^n|$.
(d) State and prove a condition on $G$ and $n$, weaker than "$G$ is abelian", under which $G[n]$ and $G^n$ are subgroups and $G / G[n] \cong G^n$.

<details>
<summary>Solution</summary>

(a) **Answer.** For $n = 2$: $G[2]$ is not a subgroup and $G^2$ is. For $n = 3$: $G[3]$ is a subgroup and $G^3$ is not. The elements of $S_3$ are $e$, three transpositions (order $2$) and two $3$-cycles (order $3$). So $G[2] = \lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$, which has $4$ elements and $4 \nmid 6$; $G^2$ is $\lbrace e \rbrace$ together with the squares of the $3$-cycles, which are the $3$-cycles, so $G^2 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, a subgroup. $G[3] = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is the same subgroup; $G^3$ consists of $e$ and the three transpositions (each is its own cube), not a subgroup.

(b) **Answer.** Exactly when $n \equiv 0$ or $1 \pmod 6$. Every element of $S_3$ satisfies $g^6 = e$, so $g^n$ depends only on $n$ modulo $6$. For $n \equiv 0$ the map is constant at $e$ and for $n \equiv 1$ it is the identity; both are homomorphisms. For the other residues compare the two sides of $f(ab) = f(a) f(b)$ at $a = (1\,2)$, $b = (1\,3)$, where $ab = (1\,3\,2)$ is a $3$-cycle. For $n \equiv 2, 4$: $n$ is even, so $f(a) = f(b) = e$, while $3 \nmid n$, so $f(ab) \ne e$. For $n \equiv 3$: $f(a) f(b) = ab \ne e$, while $f(ab) = e$. For $n \equiv 5$: $f(g) = g^{-1}$, and $f(ab) = b^{-1} a^{-1} = ba \ne ab = f(a) f(b)$.

(c) **Answer.** The quaternion group $Q_8$ ([[grp.zoo.q8]]) with $n = 2$. Its elements are $\pm 1, \pm i, \pm j, \pm k$; $1$ has order $1$, $-1$ has order $2$, and the other six have order $4$ and square to $-1$. So $G[2] = \lbrace 1, -1 \rbrace$ and $G^2 = \lbrace 1, -1 \rbrace$, both subgroups, but $2 \cdot 2 = 4 \ne 8$.

(d) *Conjecture and proof.* If the map $\pi_n : g \mapsto g^n$ is a homomorphism of $G$, then $G[n] = \ker \pi_n$ is a normal subgroup, $G^n = \operatorname{im} \pi_n$ is a subgroup, and $G / G[n] \cong G^n$ by [[grp.homs.first-isomorphism]]; for finite $G$, $|G| = |G[n]| \cdot |G^n|$. This is the proof of [[grp.abelian.power-and-torsion-subgroups]], which used commutativity only to make $\pi_n$ a homomorphism. In (c), $\pi_2$ is not a homomorphism of $Q_8$: $(ij)^2 = k^2 = -1$ but $i^2 j^2 = 1$.

*What else a reader might find.* The squaring map of a group $G$ is a homomorphism only if $G$ is abelian: $abab = aabb$ gives $ba = ab$ on cancelling $a$ on the left and $b$ on the right. The same holds for $g \mapsto g^{-1}$. For larger $n$ there are non-abelian groups whose $n$-th power map is a homomorphism without being the identity or the constant map; such groups are studied under the name $n$-abelian. In $S_3$ and $Q_8$ only the two trivial cases occur: for $Q_8$, exactly $n \equiv 0, 1 \pmod 4$.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.identify-a-quotient-by-a-surjection]], [[tech.study-the-nth-power-map]].

**Where else.** The witnesses in (a) are [[grp.abelian.false-power-map-homomorphism-nonabelian]]. The isomorphism in (d) is the first isomorphism theorem used as in [[grp.homs.first-isomorphism]]; $G / G[n] \cong G^n$ for abelian $G$ is used again in [[grp.abelian.dual-group]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.primary-decomposition.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a finite group, not assumed abelian, such that for every prime $p$ the set $G_p$ of elements of $p$-power order is a subgroup. Prove that $G$ is isomorphic to the direct product of the $G_p$, $p$ running over the primes dividing $|G|$.

<details>
<summary>Solution</summary>

Let $p_1, \dots, p_m$ be the primes dividing $|G|$.

*Each $G_p$ is normal.* Conjugation preserves the order of an element, so $g G_p g^{-1} \subseteq G_p$ for every $g \in G$.

*Elements of different $G_p$ commute.* Let $p \ne r$, $x \in G_p$ and $y \in G_r$. An element of $G_p \cap G_r$ has order a power of $p$ and a power of $r$, so it is $e$. The commutator $x y x^{-1} y^{-1}$ equals $(x y x^{-1}) y^{-1}$, a product of two elements of the normal subgroup $G_r$, and equals $x (y x^{-1} y^{-1})$, a product of two elements of the normal subgroup $G_p$. So it lies in $G_p \cap G_r = \lbrace e \rbrace$, and $xy = yx$.

*The multiplication map is a homomorphism.* Let $\mu : G_{p_1} \times \cdots \times G_{p_m} \to G$, $(g_1, \dots, g_m) \mapsto g_1 \cdots g_m$. Since elements of different factors commute, $(g_1 \cdots g_m)(h_1 \cdots h_m) = (g_1 h_1) \cdots (g_m h_m)$, so $\mu$ is a homomorphism.

*$\mu$ is injective.* If $g_1 \cdots g_m = e$ with $g_i \in G_{p_i}$, the $g_i$ commute and have pairwise coprime orders, so the order of their product is $|g_1| \cdots |g_m|$ ([[grp.foundations.commuting-coprime-orders]], applied $m - 1$ times). That order is $1$, so every $g_i = e$.

*$\mu$ is onto.* Let $g \in G$, of order $k = r_1^{f_1} \cdots r_s^{f_s}$. The cyclic group $\langle g \rangle$ is abelian and every element of it has order dividing $k$, so the computation of [[grp.abelian.primary-decomposition.proof-bezout-idempotents]] (part 4) applies inside it: with $k_j = k / r_j^{f_j}$ and $\sum_j d_j k_j = 1$, $g = g^{d_1 k_1} \cdots g^{d_s k_s}$ with $g^{d_j k_j}$ of $r_j$-power order. Each $r_j$ divides $k$, which divides $|G|$, so each $r_j$ is some $p_i$ and $g^{d_j k_j} \in G_{p_i}$. Reordering commuting factors, $g$ is in the image of $\mu$.

So $\mu$ is an isomorphism. $\blacksquare$

The hypothesis is needed: in $S_3$ the elements of $2$-power order do not form a subgroup ([[grp.abelian.false-primary-parts-nonabelian]]), and $S_3$ is not such a product. Groups satisfying the hypothesis are exactly the finite nilpotent groups, and each $G_p$ is then the unique Sylow $p$-subgroup.

**Techniques.** [[tech.bezout-on-exponents]], [[tech.compute-order-as-lcm]], [[tech.recognise-a-product-from-inside]].

**Where else.** The characterisation of finite nilpotent groups is [[grp.nilpotent.finite-characterisation]], and a Sylow subgroup that is normal is unique by [[grp.sylow.normal-iff-unique]]. That two normal subgroups meeting only in $e$ commute elementwise is also the key step of [[grp.products.internal-direct-product]].

</details>

## Techniques in this lesson

**[[tech.bezout-on-exponents]]: write $1$ as an integer combination of coprime numbers and raise an element to both sides.** Used in Proof A of [[grp.abelian.coprime-splitting]], in Proof A of [[grp.abelian.primary-decomposition]] (all primes at once, and elementwise for part 4), in the rule of the opening pair ($x = 4x + 9x$ modulo $12$), and in Exercises 2, 4 and 15. Where else: splitting an element into commuting parts of coprime orders in [[grp.abelian.exponent]]; the Chinese remainder theorem [[grp.products.crt]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Used for the trivial intersection $A[m] \cap A[n]$ in Proof B of coprime splitting, for uniqueness of the pieces in Proof A of the decomposition (the order of $a_j$ divides $q_j$ and is a power of $p_j$), for the kernel of the $q_i$-th power map on $A_{p_i}$ in Proof B, in Proof B of uniqueness, and in Exercise 5. Where else: [[grp.sylow.counting]]; [[grp.products.crt]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion, or injectivity, and let the count give the rest.** Used in Proof B of coprime splitting (an inequality squeezed into an equality), in Steps 1 and 3 and part 3 of Proof B of the decomposition, and in Proof A of uniqueness. Where else: [[grp.cosets.product-formula]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.recognise-a-product-from-inside]]: two normal subgroups meeting only in $e$ whose product is the group.** Used in both proofs of coprime splitting, and in Exercise 15 where the subgroups $G_p$ are shown to be normal and to commute. Where else: [[grp.products.internal-direct-product]]; [[grp.abelian.finite-structure]].

**[[tech.identify-a-quotient-by-a-surjection]]: realise a quotient as the image of a surjective homomorphism.** Used in the proof of [[grp.abelian.power-and-torsion-subgroups]] ($G / G[n] \cong G^n$ through the $n$-th power map) and in Exercise 14(d). Where else: [[grp.homs.first-isomorphism]]; [[grp.abelian.dual-group]].

**[[tech.argue-one-prime-at-a-time]]: split into primary components, work in each, reassemble.** This lesson proves the theorem that makes the move possible for finite abelian groups. Used in Exercises 7, 8, 10, 11, 12 and 13. Where else: [[grp.abelian.finite-structure]]; [[grp.abelian.converse-of-lagrange]]; [[grp.nilpotent.finite-characterisation]].

**[[tech.compute-order-as-lcm]]: the order of a product of commuting elements.** Used in Step 2 of Proof B of the decomposition and in Exercises 7, 11 and 15. Where else: [[grp.abelian.exponent]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.drop-a-hypothesis]].** The false statements drop in turn *abelian* ([[grp.abelian.false-primary-parts-nonabelian]], [[grp.abelian.false-power-map-homomorphism-nonabelian]]), *every element of finite order* ([[grp.abelian.false-primary-decomposition-not-torsion]]) and *distinct primes* in the uniqueness theorem ([[grp.abelian.false-cyclic-decomposition-unique]]); Exercise 6 drops *abelian* from coprime splitting. Where else: [[grp.abelian.converse-of-lagrange]].

**[[tech.test-against-infinite-groups]].** Used in [[grp.abelian.false-primary-decomposition-not-torsion]] ($\mathbb{Z}$ and a product over all primes), [[grp.abelian.eg-q-mod-z-primary]], and Exercise 9. Where else: [[grp.abelian.divisible-group]]; [[grp.abelian.exponent]].

**[[tech.search-the-small-groups-first]].** $S_3$, $C_2 \times C_2$ and $Q_8$ supply every witness in this lesson; used in Exercises 6 and 14. Where else: [[grp.abelian.clt-groups]].

**[[tech.study-the-nth-power-map]]: on an abelian group, $g \mapsto g^n$ is a homomorphism; look at its kernel $G[n]$ and its image $G^n$, whose sizes multiply to $|G|$ when $G$ is finite.** Proposed by this cluster and not yet in the registry. Used here in [[grp.abelian.power-and-torsion-subgroups]], Proof B of coprime splitting, Step 1 of Proof B of the decomposition, and Exercises 9 and 14. Where else: Proof B of the converse of Lagrange's theorem in [[grp.abelian.converse-of-lagrange]], which pulls subgroups back along the $p$-th power map; [[grp.abelian.dual-group]].

**[[tech.cover-by-a-product-of-cyclics]]: map a product of cyclic groups onto an abelian group, so that its order divides the product of their orders.** Proposed by this cluster and not yet in the registry. Used here for the size statement of [[grp.abelian.primary-component]] and for $(\ast)$ in its proof. Where else: Proof B of [[grp.abelian.cauchy-abelian]]; [[grp.abelian.order-divides-power-of-exponent]], which is $(\ast)$ for a group with $n$ generators.

Exercises 1 and 3 use none of these techniques; each says so in its solution.

## Connections

- **What the lesson uses.** Lagrange's theorem ([[grp.cosets.lagrange]]), the first isomorphism theorem ([[grp.homs.first-isomorphism]]), the order of a product of commuting elements of coprime orders ([[grp.foundations.commuting-coprime-orders]]), and the description of internal direct products by the multiplication map ([[grp.products.internal-direct-product]], [[grp.products.internal-product-of-many]]). For the sizes of the components it needs the fact $(\ast)$ that a finite abelian group whose elements all have order dividing $k$ has no prime factor outside those of $k$; this is proved here by mapping a product of cyclic groups onto the group, which is the method of the lesson on generators ([[grp.abelian.order-divides-power-of-exponent]]). It also follows from Cauchy's theorem for abelian groups ([[grp.abelian.cauchy-abelian]]), whose two proofs do not use this lesson. The converse of Lagrange's theorem ([[grp.abelian.converse-of-lagrange]]) is not a source for it: its Proof B uses the primary decomposition, so citing it here would be circular.
- **What uses it.** The structure theorem ([[grp.abelian.finite-structure]]) works one prime at a time inside each $A_p$, and Exercise 10 reduces the isomorphism problem to $p$-groups. Counting subgroups and automorphisms reduces to the components (Exercises 12 and 13). [[grp.abelian.invariant-factors]] recombines the components into cyclic factors of the invariant factor form.
- **What it generalises.** The Chinese remainder theorem for cyclic groups ([[grp.products.crt]]) is the primary decomposition of a cyclic group ([[grp.abelian.eg-cyclic-primary-parts]]).
- **What generalises it.** The description of a finite nilpotent group as the direct product of its Sylow subgroups ([[grp.nilpotent.finite-characterisation]]); Exercise 15 proves the direction needed here. In a finite abelian group $A_p$ is the unique Sylow $p$-subgroup ([[grp.sylow.normal-iff-unique]]). Part 4 extends the decomposition to infinite torsion groups, such as $\mathbb{Q}/\mathbb{Z}$, which is the direct sum of the Prüfer groups ([[grp.abelian.divisible-structure]]).
- **What it is easily confused with.** The decomposition into cyclic factors of prime power order, which is unique only in the orders of the factors ([[grp.abelian.false-cyclic-decomposition-unique]], [[grp.abelian.finite-structure]]). Subgroups that pairwise meet only in $e$, which need not be independent ([[grp.abelian.false-pairwise-trivial-intersections]]). And the non-abelian case, where neither the components nor $G[n]$ and $G^n$ need be subgroups.

## Check record

**Attack, round 1 (4 December 2026).** A second agent, given only the text, re-derived every proof and solution and recomputed every concrete claim by brute force. A stronger model was unavailable, so the attacker ran on the same model as the writing session; this attack is therefore weaker evidence than an attack by a different model would be. It examined every unit, so every unit is marked `attacked`. It raised twelve objections; all were answered by changes to the text.

1. `grp.abelian.primary-component.proof-union-and-surjection` (also the comparison of proofs and Connections), gap. Cauchy's theorem was offered as a second source of $(\ast)$ by citing [[grp.abelian.converse-of-lagrange]], which this lesson says relies on the primary decomposition; the route could be circular. Answer: fixed. Lesson 03 proves Cauchy's theorem for abelian groups as its own unit, [[grp.abelian.cauchy-abelian]], by two proofs (induction through the quotient by a cyclic subgroup; a product of cyclic groups mapped onto the group), neither of which uses the primary decomposition; only Proof B of the converse of Lagrange's theorem does. The text now cites [[grp.abelian.cauchy-abelian]], says why that is not circular, says that the converse is never used as a source, and notes that the default route takes $(\ast)$ from its own argument.
2. `grp.abelian.primary-decomposition.proof-coprime-orders-and-count`, gap. Part 3 claims the $q_i$ have greatest common divisor $1$, but Proof B never proved it, nor that the $c_i$ exist. Answer: fixed. Part 3 of Proof B now proves both (a prime dividing every $q_i$ is some $p_j$, which does not divide $q_j$; the integer combinations form $d\mathbb{Z}$ with $d = 1$), and the Idea says that no Bezout identity is used for parts 1 and 2 only.
3. `grp.abelian.primary-decomposition.proof-split-off-one-prime` (the comparison paragraph), error. "The $m$-th power map loses exactly $|A[m]|$ elements" is false: in $\mathbb{Z}/12$ with $m = 2$ the image has $6$ elements, so $6$ are lost, not $2$. Answer: fixed. It now says the $k$-th power map is $|A[k]|$-to-one, so its image has $|A| / |A[k]|$ elements.
4. `grp.abelian.primary-decomposition.proof-split-off-one-prime`, unclear. The letters $m$ and $n$ were used both as in the theorem (number of primes, $|A|$) and as the coprime pair of coprime splitting. Answer: fixed. The Idea speaks of the coprime pair $p_1^{e_1}$, $q_1$, the proof says which integers replace the $m$, $n$ of coprime splitting, and the comparison uses $k$.
5. `grp.abelian.false-pairwise-trivial-intersections`, unclear. "The proof of uniqueness in Proof A" could mean Proof A of the uniqueness theorem, which raises nothing to the power $q_j$. Answer: fixed. It now names the paragraph "The pieces are unique" of [[grp.abelian.primary-decomposition.proof-bezout-idempotents]].
6. `grp.abelian.primary-decomposition-unique.proof-components-of-a-power`, gap. Part 2 of the decomposition says nothing about primes not dividing $|A|$, yet was cited for "$A_p \ne \lbrace e \rbrace$ exactly when $p$ divides $|A|$". Answer: fixed. Both directions are now proved: part 2 for primes dividing $|A|$, Lagrange's theorem for the others.
7. `x.grp.abelian.primary-decomposition.06`, gap. Exercise 15 gives $G \cong \prod_p G_p$, not $G \cong G[m] \times G[n]$, so the "Where else" needed one more step. Answer: fixed. The step is now written out: $G[m]$ is the product of the $G_p$ with $p \mid m$, and $G[n]$ of those with $p \mid n$.
8. `grp.abelian.primary-decomposition-unique`, nit. "Is not unique as a set of subgroups" is false when every $A_p$ is cyclic. Answer: fixed. Now "need not be unique", with the cyclic case explained.
9. `grp.abelian.primary-decomposition.proof-split-off-one-prime` (the comparison paragraph), nit. "Proof A never counts" is inaccurate, since part 2 counts. Answer: fixed. Now "parts 1, 3 and 4 involve no counting; only part 2 counts".
10. `grp.abelian.eg-units-mod-21`, nit. The isomorphism $A \cong C_2 \times C_2 \times C_3$ was presented as following from non-cyclicity. Answer: fixed. It is now derived from part 1 of the theorem, with non-cyclicity as a consequence.
11. `grp.abelian.primary-decomposition`, nit. For trivial $A$, part 3 does not hold "with an empty product" (no empty combination equals $1$). Answer: fixed. Parts 1 and 2 hold with an empty product; part 3 is stated for $m \ge 1$.
12. Opening conventions paragraph (before the first unit), nit. The list of additively written groups omitted $\mathbb{Z}$ and products such as $\prod_p \mathbb{Z}/p$. Answer: fixed. The list now includes them.

Also changed at the orchestrator's request in this round: the two techniques proposed by this cluster, [[tech.study-the-nth-power-map]] and [[tech.cover-by-a-product-of-cyclics]], are now cited by id (front matter, Techniques section, Exercises 9 and 14), and Exercise 3 now points to [[grp.abelian.product-of-all-elements]] for the product of all the elements of a finite abelian group.

**Attack, round 2 (4 December 2026).** A second attack, again by an agent on the same model as the writing session, aimed at the units changed after round 1 (the proposition on primary components and its proof, the decomposition theorem with its remark on $m = 0$, Proofs B and C and the comparison of proofs, the uniqueness theorem and its Proof B, the example of the units modulo $21$, Exercise 6), and read the rest of the file for context. It recomputed the tables, the $S_3$ products and several exercise answers by script, found them in agreement with the text, and found no circularity in the use of $(\ast)$. It raised five objections; all were answered by changes to the text.

1. `grp.abelian.primary-decomposition.proof-bezout-idempotents`, gap. The statement covers $m = 0$, but Proof A does not: for $m = 0$ there are no $c_i$ with $\sum_i c_i q_i = 1$, since the empty combination is $0$. Answer: fixed. Proof A now opens by treating $m = 0$ (trivial $A$; part 1 with the empty product, part 2 vacuous) and assumes $m \ge 1$ thereafter.
2. `grp.abelian.primary-decomposition` (the remark on $m = 0$), nit. Part 2 does not hold "with an empty product"; it is vacuous. Answer: fixed. The remark now says part 1 holds with the empty product, part 2 is vacuous, and part 3 is meant only for $m \ge 1$.
3. `grp.abelian.primary-decomposition-unique` (the cyclic case), gap. Applying the uniqueness theorem to the products $P_p$ of the cyclic factors of $p$-power order needs that $A$ is the internal direct product of the $P_p$ and that each $|P_p|$ is a power of $p$; and the last step needs that two non-trivial subgroups of a cyclic $p$-group meet in more than $e$. Answer: fixed. The parenthetical now points to a new paragraph, "The cyclic case", inside the same unit, which proves both facts about the $P_p$ from uniqueness of expressions, shows that every non-trivial subgroup of a cyclic $p$-group contains its one subgroup of order $p$, and concludes that each $P_p$ is a single factor equal to $A_p$.
4. `grp.abelian.primary-decomposition.proof-split-off-one-prime`, nit. "So every $a$ is uniquely $a_1 a_2 \cdots a_m$" left the uniqueness half implicit; it needs $a_2 \cdots a_m$ to lie in $B$. Answer: fixed. Existence and uniqueness are now written separately, the latter using $A_{p_i} = B_{p_i} \subseteq B$ for $i \ge 2$, then uniqueness of $a_1 b$, then uniqueness in $B$.
5. `grp.abelian.primary-decomposition.proof-split-off-one-prime` (the comparison of proofs, Proof A bullet), nit. "Parts 1, 3 and 4 involve no counting" overstates: parts 1 and 3 use Lagrange's theorem, a count of cosets, to get $a^n = e$ (and $A_{p_i} = A[p_i^{e_i}]$). Answer: fixed. The bullet now says that parts 1 and 3 count only through Lagrange's theorem, part 4 not at all, and part 2 reads the sizes off the bijection; the generalisation is attributed to part 4 needing no count.

None of these changes alters a concrete claim, so the script was not changed in this round.

**Script.** `checks/primary_decomposition.py` models every group directly (products of cyclic groups as tuples of residues, unit groups modulo $n$ as residues, $S_3$ as permutations of three points, $Q_8$ as quaternions) and finds every answer by brute force. It asserts the concrete claims of the pair (both tables, the subsets, the rules $x \mapsto 4x, 9x$ and $x \mapsto x^4, x^9$); of the examples of the units modulo $21$ (the table of orders and components, the isomorphism onto the units modulo $3$ and modulo $7$), the cyclic group of order $360$ and $\mathbb{Q}/\mathbb{Z}$ (the two decompositions computed with fractions); of the witnesses for the false statements about $S_3$, $C_2 \times C_2$ and $C_4 \times C_2$ (including the count of four cyclic decompositions of $C_4 \times C_2$); and the answers to Exercises 1, 2, 3, 6, 7, 8, 12, 13 and 14. These units are marked `script`. It also checks, without earning a mark, instances of the general statements: that $G[n]$ and $G^n$ are subgroups with $|G| = |G[n]| \cdot |G^n|$, that the $n$-th power map is $|G[n]|$-to-one (added in round 1, with the instance $\mathbb{Z}/12$, $n = 2$, of objection 3), and that the primary components have the predicted sizes and give an internal direct product, for seven products of cyclic groups; Exercise 8(a) for every subgroup of $C_4 \times C_3$ and $C_2 \times C_6$; and Exercise 9(c) for four groups. The witness $\prod_p \mathbb{Z}/p$ and Exercises 4, 5, 9, 10, 11 and 15 have no script check.
