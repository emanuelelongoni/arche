---
id: lesson.grp.nilpotent.finite-characterisation
title: Finite nilpotent groups, seven ways
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.nilpotent.nilpotent-group
    reason: Condition (a) of the main theorem is the definition; Proof B of the theorem on coprime orders reads the class off the definition and inducts on it.
  - id: grp.nilpotent.subgroups-subnormal
    reason: Step 1 of Proof A of the main theorem, (a) implies (c), is this theorem.
  - id: grp.nilpotent.normaliser-condition
    reason: Proof B of the main theorem enters condition (b) through this theorem, (a) implies (b).
  - id: grp.nilpotent.maximal-subgroups-normal
    reason: The solution of Exercise 8 uses that every maximal subgroup of a nilpotent group is normal of prime index to list the maximal subgroups of C_3 x D_4.
  - id: grp.nilpotent.p-groups-nilpotent
    reason: Step 6 of Proof A, (f) implies (a), uses that each Sylow subgroup, a finite p-group, is nilpotent.
  - id: grp.nilpotent.closure-properties
    reason: Step 6 of Proof A uses that a finite direct product of nilpotent groups is nilpotent, of class the largest class of the factors; part 4 of the splitting theorem and Exercises 6, 12 and 16(d) use the same, and Exercises 6 and 12 also that subgroups of nilpotent groups are nilpotent.
  - id: grp.nilpotent.central-quotient-criterion
    reason: Proof B of the theorem on coprime orders uses that G/Z(G) has class c - 1 when G has class c >= 1.
  - id: grp.nilpotent.series-of-products
    reason: Part 4 of the splitting theorem reads the upper and lower central series of P_1 x ... x P_k off those of the factors.
  - id: grp.nilpotent.dihedral-nilpotent
    reason: Exercise 15 uses that D_8, of order 16, has class 3 with gamma_2 = <r^2> and gamma_3 = <r^4>.
  - id: grp.sylow.sylow-subgroup
    reason: Conditions (e) and (f) are about Sylow subgroups, which this library defines as maximal p-subgroups; they are the subgroups of order |G|_p.
  - id: grp.sylow.existence
    reason: Step 8 of Proof A chooses one Sylow subgroup for each prime dividing |G|.
  - id: grp.sylow.first-facts
    reason: Proofs A and B of the main theorem and the converse half of the theorem on normal subgroups of every order use that a subgroup of order |G|_p is a Sylow p-subgroup, and that a Sylow p-subgroup of G lying in H is a Sylow p-subgroup of H.
  - id: grp.sylow.conjugacy
    reason: The lemma inside Proof A, and the Frattini argument of Proof B, conjugate one Sylow subgroup of a subgroup H onto another inside H; the non-example on S_3, A_4, D_6 and S_4 uses that the Sylow p-subgroups form one conjugacy class.
  - id: grp.actions.orbit-stabiliser
    reason: The non-example on S_3, A_4, D_6 and S_4 reads the index of N_G(P) as n_p, and the index of the normaliser of T in S_4 as 4, off the conjugation action, whose stabilisers are normalisers, to show that five subgroups are self-normalising.
  - id: grp.sylow.counting
    reason: The solution of Exercise 19 uses that the number of Sylow 3-subgroups of SL_2(F_3) divides 8 and is 1 modulo 3.
  - id: grp.sylow.normal-iff-unique
    reason: Condition (e) is read as "exactly one Sylow p-subgroup for each p"; the proof of the theorem on p'-elements turns uniqueness into normality.
  - id: grp.sylow.normaliser-self-normalising
    reason: Proof A of the main theorem uses that a subgroup containing N_G(P) is its own normaliser, and proves it again inline; the comparison after Proof B uses N_G(N_G(P)) = N_G(P).
  - id: grp.sylow.frattini-argument
    reason: Proof B of the main theorem, and Exercise 10, use G = M N_G(P) for M normal in G and P a Sylow subgroup of M.
  - id: grp.sylow.product-with-normal-p-subgroup
    reason: The comparison after Proof B shows N_G(N_G(P)) = N_G(P) with it, without conjugacy.
  - id: grp.products.internal-product-of-many
    reason: Condition (f) and the theorem on normal Sylow subgroups are stated with internal direct products of several factors.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 12 uses that two normal subgroups meeting in e multiply to a subgroup isomorphic to their direct product.
  - id: grp.products.normal-trivial-intersection-commute
    reason: The proof of the theorem on normal Sylow subgroups and Step 7 of Proof A use that normal subgroups meeting in e commute elementwise.
  - id: grp.products.commuting-subgroups-product
    reason: Step 8 of Proof A multiplies subgroups that commute elementwise and uses that the product set is a subgroup.
  - id: grp.products.order-in-product
    reason: Step 7 of Proof A and part 1 of the splitting theorem use that the order of a tuple is the least common multiple of the orders of its entries.
  - id: grp.cosets.product-formula
    reason: The proof of the theorem on normal Sylow subgroups and Step 8 of Proof A count |HK| = |H||K| / |H cap K|.
  - id: grp.cosets.normal-intersection-and-product
    reason: The proof of the theorem on normal Sylow subgroups uses that a product of normal subgroups is a normal subgroup.
  - id: grp.cosets.lagrange
    reason: Every proof here uses that the order of a subgroup, or of an element, divides the order of the group, to make intersections of subgroups of coprime orders trivial.
  - id: grp.series.subnormal-subgroup
    reason: Condition (c) is stated with subnormal subgroups.
  - id: grp.foundations.maximal-subgroup
    reason: Condition (d) is stated with maximal subgroups; in a finite group every proper subgroup lies in one.
  - id: grp.pgroups.subgroups-of-every-order
    reason: The proof of the theorem on normal subgroups of every order takes in each Sylow subgroup a normal subgroup of each order dividing its order.
  - id: grp.actions.cauchy
    reason: The proof of the theorem on p'-elements uses that a group whose order is divisible by a prime q has an element of order q.
  - id: grp.homs.first-isomorphism
    reason: Part 3 of the splitting theorem identifies a quotient G/N with a product of quotients of the factors through a surjective homomorphism with kernel N; Exercise 12(b) uses it for G/(N cap M).
  - id: grp.foundations.order-of-element
    reason: Proof B of the theorem on coprime orders uses that g^j = e exactly when |g| divides j.
  - id: grp.foundations.commuting-coprime-orders
    reason: The solution of Exercise 4 uses that commuting elements of coprime orders m and n have product of order mn.
  - id: grp.sylow.sylow-of-normal-subgroup
    reason: The solution of Exercise 7 uses that a Sylow subgroup of a group meets a normal subgroup in a Sylow subgroup of it.
  - id: grp.sylow.sylow-of-quotient
    reason: The solution of Exercise 13 uses that the image of a Sylow subgroup in a quotient is a Sylow subgroup of the quotient.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 13(a) uses that the full preimage in G of a normal subgroup of G/Z(G) is a normal subgroup of G.
  - id: grp.homs.third-isomorphism
    reason: The solution of Exercise 13(b) identifies (G/Z_{i-1})/(Z_i/Z_{i-1}) with G/Z_i.
  - id: grp.cosets.poincare
    reason: The solution of Exercise 17 bounds the index of an intersection of subgroups by the product of their indices.
  - id: grp.zoo.infinite-dihedral
    reason: The false statement on infinite groups uses the infinite dihedral group as its witness.
techniques: [tech.choose-an-extremal-object, tech.frattini-argument, tech.trap-a-commutator-in-two-normal-subgroups, tech.squeeze-by-coprime-divisibility, tech.compare-sizes-to-force-equality, tech.recognise-a-product-from-inside, tech.bezout-on-exponents, tech.compute-order-as-lcm, tech.argue-one-prime-at-a-time, tech.show-normal-by-uniqueness, tech.follow-a-sylow-into-subgroup-or-quotient, tech.pass-through-a-characteristic-subgroup, tech.pass-to-quotient-by-centre, tech.commutator-map-is-a-homomorphism, tech.map-into-a-product-by-components, tech.bound-the-index-of-an-intersection, tech.count-elements-by-order, tech.lift-from-a-quotient, tech.search-the-small-groups-first, tech.tabulate-and-guess]
connections:
  - from: grp.nilpotent.finite-characterisation
    rel: uses
    to: grp.sylow.frattini-argument
    reason: Proof B obtains (e) from (d) by applying G = M N_G(P) to a normal maximal subgroup M containing N_G(P).
  - from: grp.nilpotent.finite-characterisation
    rel: uses
    to: grp.nilpotent.subgroups-subnormal
    reason: Step 1 of Proof A, from (a) to (c), is that theorem; the rest of the cycle brings (c) back to (a) for finite groups.
  - from: grp.nilpotent.finite-characterisation
    rel: generalises
    to: grp.abelian.primary-decomposition
    reason: A finite abelian group satisfies (e), since every subgroup is normal, and condition (f) for it is the decomposition into p-primary parts.
  - from: grp.nilpotent.converse-of-lagrange
    rel: generalises
    to: grp.abelian.converse-of-lagrange
    reason: A finite abelian group is nilpotent and all its subgroups are normal, so part 1 gives a subgroup of every order dividing |G|.
  - from: grp.nilpotent.direct-product-of-sylows
    rel: equivalent-to
    to: grp.sylow.all-sylow-normal
    reason: The two units state the same theorem, planned in two clusters; the Sylow cluster plans only this direction and points here.
  - from: grp.nilpotent.coprime-orders-commute
    rel: contrasts-with
    to: grp.foundations.false-coprime-orders-without-commuting
    reason: In S_3 the elements (1 2) and (1 2 3), of coprime orders, do not commute and their product has order 2, not 6; by the theorem, a finite group has such a pair exactly when it is not nilpotent.
  - from: grp.nilpotent.subgroups-split-over-primes
    rel: same-idea-as
    to: grp.products.aut-of-coprime-product
    reason: Both rest on the components of an element of P x Q being powers of it when |P| and |Q| are coprime, so that subgroups and automorphisms respect the factors.
checks:
  scripts: [checks/finite_characterisation.py]
  attack: {date: 2026-12-05, objections: 24, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 13 changed units and those with an error or gap"}
---

# Finite nilpotent groups, seven ways

Throughout, $G$ is a **finite** group with identity $e$. For a prime $p$, write $|G|_p$ for the largest power of $p$ dividing $|G|$, $\mathrm{Syl}_p(G)$ for the set of Sylow $p$-subgroups and $n_p(G)$ for their number. A Sylow $p$-subgroup is a maximal $p$-subgroup, and the Sylow $p$-subgroups are exactly the subgroups of order $|G|_p$ ([[grp.sylow.sylow-subgroup]]). An element is a *$p$-element* if its order is a power of $p$, and a *$p'$-element* if its order is prime to $p$. Commutators are $[x, y] = x^{-1} y^{-1} x y$. $D_n$ is the dihedral group of order $2n$, and permutations compose from right to left.

Lesson [[lesson.grp.nilpotent.normaliser-condition]] proved, for every nilpotent group, that proper subgroups grow under the normaliser, that every subgroup is subnormal and that maximal subgroups are normal. This lesson shows that for finite groups each of these is equivalent to nilpotency, and that so are four conditions on Sylow subgroups and on elements of coprime orders.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-c3-x-d4-and-s4 check=attacked,script -->
**Two groups of order 24.**

*Case 1: $G = C_3 \times D_4$.* Let $C_3 = \langle c \rangle$, and let $D_4$ be the symmetries of a square with corners $1, 2, 3, 4$, generated by the quarter turn $r = (1\,2\,3\,4)$ and the reflection $s = (2\,4)$. The order of a pair $(c^i, d)$ is the least common multiple of $|c^i|$ and $|d|$ ([[grp.products.order-in-product]]). In $D_4$ there are $1$ element of order $1$, $5$ of order $2$ (the four reflections and $r^2$) and $2$ of order $4$; in $C_3$ there are $1$ of order $1$ and $2$ of order $3$. So $G$ has

| order | 1 | 2 | 3 | 4 | 6 | 12 |
|---|---|---|---|---|---|---|
| number of elements | 1 | 5 | 2 | 2 | 10 | 4 |

The order of $(c^i, d)$ is a power of $2$ exactly when $c^i = e$, so the $2$-elements of $G$ are the $8$ pairs $(e, d)$, which form the subgroup $\lbrace e \rbrace \times D_4$. A Sylow $2$-subgroup has order $8$ and consists of $2$-elements, so $\lbrace e \rbrace \times D_4$ is the only Sylow $2$-subgroup. In the same way $C_3 \times \lbrace e \rbrace$, the set of the $3$ elements of order $1$ or $3$, is the only Sylow $3$-subgroup. The two subgroups commute elementwise, since $(c^i, e)(e, d) = (c^i, d) = (e, d)(c^i, e)$, and $G$ is their direct product.

*Case 2: $G = S_4$.* The group $S_4$ has three Sylow $2$-subgroups, the three dihedral subgroups of order $8$ such as $\langle (1\,2\,3\,4), (1\,3) \rangle$, and four Sylow $3$-subgroups, one for each $3$-cycle up to inverse, such as $\langle (1\,2\,3) \rangle$. Its elements of $2$-power order are $e$, the $9$ elements of order $2$ (six transpositions and three products of two disjoint transpositions) and the $6$ four-cycles: $16$ elements, which cannot form a subgroup because $16$ does not divide $24$. The element $t = (1\,2)(3\,4)$ of order $2$ and the element $u = (1\,2\,3)$ of order $3$ do not commute:

$$t u = (2\,4\,3), \qquad u t = (1\,3\,4) .$$

**Prompt.** For each group: is each Sylow subgroup normal? Do any two elements of coprime orders commute? Is the set of $2$-elements a subgroup? Which of the two groups is nilpotent?

<details>
<summary>What the two cases share, and where they part</summary>

They share the order, and even the Sylow subgroups up to isomorphism: in both, a Sylow $3$-subgroup is cyclic of order $3$, and a Sylow $2$-subgroup is a copy of $D_4$. Indeed $\langle (1\,2\,3\,4), (1\,3) \rangle$ is the very group $D_4 = \langle r, s \rangle$ of Case 1, since $(1\,3) = r^2 s$, and the other two Sylow $2$-subgroups of $S_4$ are conjugate to it. They differ in how these subgroups sit inside the group. In $C_3 \times D_4$ every answer is yes: each Sylow subgroup is the only one of its prime and so is normal; an element of order $2$ or $4$ lies in $\lbrace e \rbrace \times D_4$ and one of order $3$ in $C_3 \times \lbrace e \rbrace$, and these commute (the general form of this is Step 7 of Proof A below); the $2$-elements form a subgroup. The group is nilpotent, as a direct product of a $3$-group and a $2$-group, each nilpotent. In $S_4$ every answer is no, and $S_4$ is not nilpotent: its centre is trivial ([[grp.nilpotent.eg-s3-a4-s4-three-ways]]).

The theorem of this lesson says this is no accident: for a finite group, normal Sylow subgroups, commuting of elements of coprime orders, the $p$-elements forming a subgroup for every prime $p$, and nilpotency all come together or not at all. The condition is needed for every prime, not just for $2$: in $SL_2(\mathbb{F}_3)$, also of order $24$, the $2$-elements form a subgroup of order $8$, a copy of $Q_8$, and the group is not nilpotent (Exercise 19, and [[grp.nilpotent.p-nilpotent-for-all-p]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.nilpotent.finite-characterisation check=attacked -->
**Theorem (finite nilpotent groups, seven ways).** Let $G$ be a finite group and let $p_1, \dots, p_k$ be the distinct primes dividing $|G|$ (so $k = 0$ when $G$ is trivial). The following are equivalent.

- (a) $G$ is nilpotent.
- (b) $G$ satisfies the normaliser condition: every proper subgroup $H$ of $G$ is a proper subgroup of $N_G(H)$.
- (c) Every subgroup of $G$ is subnormal in $G$.
- (d) Every maximal subgroup of $G$ is normal in $G$.
- (e) Every Sylow subgroup of $G$ is normal in $G$; that is, $n_p(G) = 1$ for every prime $p$.
- (f) There are Sylow subgroups $P_i \in \mathrm{Syl}_{p_i}(G)$, one for each $i$, such that $G$ is the internal direct product $P_1 \times \cdots \times P_k$.
- (g) Any two elements of $G$ whose orders are coprime commute.

When they hold, the $P_i$ of (f) are the only Sylow subgroups of $G$, and the multiplication map $P_1 \times \cdots \times P_k \to G$, $(x_1, \dots, x_k) \mapsto x_1 \cdots x_k$, is an isomorphism.

Finiteness is used. The implications from (a) to (b), (c) and (d) hold in every group ([[lesson.grp.nilpotent.normaliser-condition]]), and (a) implies (g) for elements of finite order in every group ([[grp.nilpotent.coprime-orders-commute]]). None of these converses holds for infinite groups. For (b), (d) and (g) this library gives witnesses: [[grp.nilpotent.false-normaliser-condition-implies-nilpotent]] gives a non-nilpotent group satisfying (b) and (d), and [[grp.nilpotent.false-coprime-commuting-in-infinite-groups]] one satisfying (g). For (c) the witness is a deeper construction, which is cited here and not proved in this library: Heineken and Mohamed (1968) built an infinite group with trivial centre, hence not nilpotent, in which every subgroup is subnormal. Since (c) $\Rightarrow$ (b) $\Rightarrow$ (d) in every group (Steps 2 and 3 of Proof A below use no finiteness), that group is a witness for (b) and (d) as well. The library's witness for (b) and (d), the locally dihedral $2$-group, does not serve for (c). It is $G = A \rtimes \langle t \rangle$, with $A = \mathbb{Z}[\tfrac12]/\mathbb{Z}$ written multiplicatively and $t$ of order $2$ acting by $t a t^{-1} = a^{-1}$, and in it the subgroup $\langle t \rangle = \lbrace e, t \rbrace$ is not subnormal. Suppose $\langle t \rangle = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_n = G$. For $x \in H_i$ with $i \ge 1$, the commutator $[x, t] = (x^{-1} t^{-1} x) \, t$ lies in $H_{i-1}$, because $t \in H_{i-1}$ and $H_{i-1}$ is normal in $H_i$. So, starting from any element of $G$ and taking the commutator with $t$ $n$ times, one lands in $\langle t \rangle$. But for $a \in A$, $[a, t] = a^{-1} (t a t) = a^{-2}$, so $n$ such commutators turn $a$ into $a^{(-2)^n}$; if $a$ has order $2^{n+1}$, this element has order $2$ and lies in $A$, so it is neither $e$ nor $t$. Conditions (e) and (f) need Sylow subgroups of the full order, which an infinite group need not have.

<!-- unit: kind=theorem id=grp.nilpotent.direct-product-of-sylows check=attacked -->
**Theorem (normal Sylow subgroups multiply directly).** Let $G$ be a finite group, $p_1, \dots, p_k$ the distinct primes dividing $|G|$, and suppose that for each $i$ the group $G$ has a normal Sylow $p_i$-subgroup $P_i$. Then:

1. for $i \ne j$, every element of $P_i$ commutes with every element of $P_j$;
2. the multiplication map $\mu : P_1 \times \cdots \times P_k \to G$, $\mu(x_1, \dots, x_k) = x_1 \cdots x_k$, is an isomorphism of groups;
3. so $G$ is the internal direct product of $P_1, \dots, P_k$ ([[grp.products.internal-product-of-many]]): each $P_i$ is normal, $G = P_1 P_2 \cdots P_k$, and $(P_1 \cdots P_{i-1}) \cap P_i = \lbrace e \rbrace$ for $2 \le i \le k$.

Normality of every Sylow subgroup is needed: [[grp.nilpotent.false-one-normal-sylow]].

<!-- unit: kind=theorem id=grp.nilpotent.coprime-orders-commute check=attacked -->
**Theorem (elements of coprime orders).**

1. In a nilpotent group $G$, finite or infinite, any two elements of finite coprime orders commute.
2. A finite group in which any two elements of coprime orders commute is nilpotent.

So a finite group is nilpotent if and only if any two of its elements of coprime orders commute. Part 2 fails for infinite groups ([[grp.nilpotent.false-coprime-commuting-in-infinite-groups]]), and it fails if commuting is asked only for elements of two particular primes ([[grp.nilpotent.false-commuting-for-one-pair-of-primes]]).

<!-- unit: kind=theorem id=grp.nilpotent.subgroups-split-over-primes check=attacked -->
**Theorem (everything splits over the primes).** Let $G$ be a finite nilpotent group, $p_1, \dots, p_k$ the distinct primes dividing $|G|$ and $P_i$ the Sylow $p_i$-subgroup, so that $G = P_1 \times \cdots \times P_k$ by [[grp.nilpotent.finite-characterisation]].

1. *Elements.* Every $x \in G$ is in exactly one way a product $x = x_1 x_2 \cdots x_k$ with $x_i \in P_i$. The factors commute with one another, each $x_i$ is a power of $x$, and $|x| = |x_1| \, |x_2| \cdots |x_k|$. Call $x_i$ the *$p_i$-component* of $x$.
2. *Subgroups.* Every subgroup $H$ of $G$ is the internal direct product of the subgroups $H \cap P_i$, and $H \cap P_i$ is the only Sylow $p_i$-subgroup of $H$. The rule $H \mapsto (H \cap P_1, \dots, H \cap P_k)$ is a bijection from the subgroups of $G$ to the $k$-tuples $(H_1, \dots, H_k)$ with $H_i \le P_i$; its inverse is $(H_1, \dots, H_k) \mapsto H_1 H_2 \cdots H_k$, both preserve inclusion, and $H$ is normal in $G$ if and only if each $H \cap P_i$ is normal in $P_i$.
3. *Quotients.* For every normal subgroup $N$ of $G$,
$$G/N \cong P_1/(N \cap P_1) \times \cdots \times P_k/(N \cap P_k) .$$
4. *Series.* $Z(G) = Z(P_1) \times \cdots \times Z(P_k)$ and $G' = P_1' \times \cdots \times P_k'$; more generally $\gamma_j(G) = \gamma_j(P_1) \times \cdots \times \gamma_j(P_k)$ and $Z_j(G) = Z_j(P_1) \times \cdots \times Z_j(P_k)$ for every $j$, and the class of $G$ is the largest of the classes of the $P_i$.

Coprimality of the factors is what makes part 2 work; for a product of two groups whose orders are not coprime it fails ([[grp.nilpotent.false-subgroup-of-product-is-product]]).

<!-- unit: kind=theorem id=grp.nilpotent.converse-of-lagrange check=attacked -->
**Theorem (normal subgroups of every order).** Let $G$ be a finite group.

1. If $G$ is nilpotent, then for every positive divisor $d$ of $|G|$ there is a normal subgroup of $G$ of order $d$.
2. Conversely, if for every prime $p$ dividing $|G|$ there is a normal subgroup of $G$ of order $|G|_p$, then $G$ is nilpotent. In particular a finite group with a normal subgroup of every order dividing $|G|$ is nilpotent.

In part 2 the word "normal" cannot be dropped ([[grp.nilpotent.false-converse-of-lagrange-implies-nilpotent]]); in part 1 nilpotency cannot be dropped, even to get subgroups that are not normal ([[grp.nilpotent.eg-a4-has-no-subgroup-of-order-6]]).

<!-- unit: kind=theorem id=grp.nilpotent.p-nilpotent-for-all-p check=attacked -->
**Theorem (the $p'$-elements, one prime at a time).** Let $G$ be a finite group. For a prime $p$ let $G_p$ be the set of $p$-elements of $G$ and $G_{p'}$ the set of $p'$-elements. The following are equivalent.

- (i) $G$ is nilpotent.
- (ii) For every prime $p$, the set $G_{p'}$ is a subgroup of $G$.
- (iii) For every prime $p$, the set $G_p$ is a subgroup of $G$.

When they hold, for every prime $p$ the subgroup $G_p$ is the only Sylow $p$-subgroup of $G$, $G_{p'}$ is the product of the other Sylow subgroups, and $G = G_p \times G_{p'}$.

For one prime the condition says less: in $S_3$ the $2'$-elements form the subgroup $\langle (1\,2\,3) \rangle$, and $S_3$ is not nilpotent ([[grp.nilpotent.false-one-normal-sylow]]). Example [[grp.nilpotent.eg-p-elements-in-a4-and-s4]] tests the conditions prime by prime.

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.direct-product-of-sylows.proof-normal-subgroups-of-coprime-order-commute of=grp.nilpotent.direct-product-of-sylows check=attacked -->
**Proof that normal Sylow subgroups multiply directly.**

*Idea.* Two normal subgroups that meet only in $e$ commute elementwise, so the multiplication map is a homomorphism. Adding one prime at a time, the partial products meet the next Sylow subgroup only in $e$, because the orders are coprime; so the map is injective, and a count makes it bijective.

*Part 1.* Let $i \ne j$, $x \in P_i$ and $y \in P_j$. The commutator $[x, y] = x^{-1}(y^{-1} x y)$ lies in $P_i$, because $P_i$ is normal and so $y^{-1} x y \in P_i$; and $[x, y] = (x^{-1} y^{-1} x) y$ lies in $P_j$, because $P_j$ is normal. The order of $P_i \cap P_j$ divides $|P_i|$, a power of $p_i$, and $|P_j|$, a power of $p_j$, by Lagrange's theorem ([[grp.cosets.lagrange]]); so $P_i \cap P_j = \lbrace e \rbrace$, hence $[x, y] = e$ and $xy = yx$. This is [[grp.products.normal-trivial-intersection-commute]].

*The partial products.* Put $Q_0 = \lbrace e \rbrace$ and $Q_i = P_1 P_2 \cdots P_i$ for $1 \le i \le k$. We show by induction on $i$ that $Q_i$ is a normal subgroup of $G$ of order $|P_1| \cdots |P_i|$. For $i = 0$ this holds. Let $i \ge 1$. $Q_i = Q_{i-1} P_i$ is the product of two normal subgroups, so it is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]). The order of $Q_{i-1} \cap P_i$ divides $|Q_{i-1}| = |P_1| \cdots |P_{i-1}|$, which is not divisible by $p_i$, and divides $|P_i|$, a power of $p_i$; so $Q_{i-1} \cap P_i = \lbrace e \rbrace$. The product formula ([[grp.cosets.product-formula]]) gives $|Q_i| = |Q_{i-1}| \, |P_i|$.

*Part 2.* Since the $P_i$ commute elementwise (part 1), for tuples $(x_i)$ and $(y_i)$ we can move each $y_i$ to the left past $x_{i+1}, \dots, x_k$:

$$\mu(x_1, \dots, x_k)\, \mu(y_1, \dots, y_k) = x_1 \cdots x_k \, y_1 \cdots y_k = (x_1 y_1)(x_2 y_2) \cdots (x_k y_k) = \mu(x_1 y_1, \dots, x_k y_k) ,$$

so $\mu$ is a homomorphism. It is injective: suppose $x_1 \cdots x_k = e$ with not all $x_i = e$, and let $m$ be the largest index with $x_m \ne e$. Then $x_1 \cdots x_m = e$, so $x_m^{-1} = x_1 \cdots x_{m-1}$ lies in $Q_{m-1} \cap P_m = \lbrace e \rbrace$, a contradiction. The domain of $\mu$ has $|P_1| \cdots |P_k| = |G|_{p_1} \cdots |G|_{p_k} = |G|$ elements, by the factorisation of $|G|$ into prime powers. An injective map between finite sets of the same size is bijective, so $\mu$ is an isomorphism.

*Part 3.* Each $P_i$ is normal by hypothesis. $\mu$ is onto, so $G = P_1 \cdots P_k$. And $(P_1 \cdots P_{i-1}) \cap P_i = Q_{i-1} \cap P_i = \lbrace e \rbrace$ was shown above. These are condition (iii) of [[grp.products.internal-product-of-many]]. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.products.normal-trivial-intersection-commute]], [[grp.cosets.normal-intersection-and-product]], [[grp.cosets.product-formula]], [[grp.products.internal-product-of-many]].
*Packaging.* Direct; an induction on the number of primes, then a count.

<!-- unit: kind=proof id=grp.nilpotent.finite-characterisation.proof-cycle-through-sylow-normalisers of=grp.nilpotent.finite-characterisation check=attacked -->
**Proof A of the seven characterisations: through the normaliser of a Sylow subgroup.**

*Idea.* Go round the cycle (a) $\Rightarrow$ (c) $\Rightarrow$ (b) $\Rightarrow$ (d) $\Rightarrow$ (e) $\Rightarrow$ (f) $\Rightarrow$ (a), and attach (g) by (f) $\Rightarrow$ (g) $\Rightarrow$ (e). The one step with content is (d) $\Rightarrow$ (e): a subgroup that contains the normaliser of a Sylow subgroup is its own normaliser, so it cannot be a normal maximal subgroup; hence the normaliser of a Sylow subgroup lies in no maximal subgroup, and must be all of $G$.

*Step 1: (a) $\Rightarrow$ (c).* This is [[grp.nilpotent.subgroups-subnormal]].

*Step 2: (c) $\Rightarrow$ (b).* Let $H$ be a proper subgroup. By (c) there is a chain $H = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_n = G$. Since $H_n = G \ne H$, there is a least index $j$ with $H_j \ne H$; then $H_{j-1} = H$, so $H \trianglelefteq H_j$, that is, $H_j \le N_G(H)$. So $H < H_j \le N_G(H)$.

*Step 3: (b) $\Rightarrow$ (d).* Let $M$ be a maximal subgroup. By (b), $M < N_G(M) \le G$, and since no subgroup lies strictly between $M$ and $G$, $N_G(M) = G$: $M$ is normal.

*Step 4: (d) $\Rightarrow$ (e).* First a lemma ([[grp.sylow.normaliser-self-normalising]]): *if $P$ is a Sylow $p$-subgroup of $G$ and $N_G(P) \le H \le G$, then $N_G(H) = H$.* Let $g \in N_G(H)$. Then $g P g^{-1} \le g H g^{-1} = H$. Both $P$ and $g P g^{-1}$ lie in $H$ and have order $|G|_p$, which is the largest power of $p$ dividing $|H|$ because $|H|$ divides $|G|$; so both are Sylow $p$-subgroups of $H$ ([[grp.sylow.first-facts]]). By the conjugacy of Sylow subgroups in $H$ ([[grp.sylow.conjugacy]]) there is $h \in H$ with $g P g^{-1} = h P h^{-1}$. Then $(h^{-1} g) P (h^{-1} g)^{-1} = P$, so $h^{-1} g \in N_G(P) \le H$, and $g = h (h^{-1} g) \in H$. So $N_G(H) \le H$, and $H \le N_G(H)$ always.

Now assume (d), let $P$ be a Sylow $p$-subgroup of $G$, and suppose $N_G(P) \ne G$. Among the proper subgroups of $G$ that contain $N_G(P)$ there is one, $M$, of largest order, since $G$ is finite; then $M$ is maximal, for a proper subgroup strictly containing $M$ would also contain $N_G(P)$ and be larger. By (d), $N_G(M) = G$. By the lemma, $N_G(M) = M$. So $M = G$, which contradicts $M \ne G$. Hence $N_G(P) = G$, that is, $P \trianglelefteq G$. Since $P$ was any Sylow subgroup, (e) holds; and by [[grp.sylow.normal-iff-unique]] each $P$ is then the only Sylow subgroup for its prime.

*Step 5: (e) $\Rightarrow$ (f).* Let $P_i$ be the Sylow $p_i$-subgroup. By [[grp.nilpotent.direct-product-of-sylows]], $G = P_1 \times \cdots \times P_k$ and the multiplication map is an isomorphism.

*Step 6: (f) $\Rightarrow$ (a).* Each $P_i$ is normal, being a factor of an internal direct product, so it is the only Sylow $p_i$-subgroup of $G$ ([[grp.sylow.normal-iff-unique]]). The multiplication map $P_1 \times \cdots \times P_k \to G$ is an isomorphism ([[grp.products.internal-product-of-many]]). Each $P_i$ is a finite $p_i$-group, hence nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), and a finite direct product of nilpotent groups is nilpotent ([[grp.nilpotent.closure-properties]], part 3). A group isomorphic to a nilpotent group is nilpotent (part 2 of the same theorem, applied to the isomorphism). So $G$ is nilpotent.

*Step 7: (f) $\Rightarrow$ (g).* Write $G = P_1 \times \cdots \times P_k$ and every element as $x = x_1 \cdots x_k$ with $x_i \in P_i$. Since the multiplication map is an isomorphism, the order of $x$ is the order of the tuple $(x_1, \dots, x_k)$, which is the least common multiple of the $|x_i|$ ([[grp.products.order-in-product]], applied $k - 1$ times); in particular each $|x_i|$ divides $|x|$. Now let $x, y \in G$ with $|x|$ and $|y|$ coprime. For each $i$, $|x_i|$ and $|y_i|$ are powers of $p_i$ dividing $|x|$ and $|y|$ respectively, so at least one of them is $1$: $x_i = e$ or $y_i = e$. Every $x_i$ commutes with every $y_j$: for $i \ne j$ because $P_i$ and $P_j$ are normal and meet in $e$ ([[grp.products.normal-trivial-intersection-commute]]), and for $i = j$ because one of the two is $e$. A product of elements each commuting with each factor of another product commutes with that product, so $xy = yx$.

*Step 8: (g) $\Rightarrow$ (e).* For each $i$ choose a Sylow $p_i$-subgroup $P_i$ ([[grp.sylow.existence]]). For $i \ne j$, an element of $P_i$ has order a power of $p_i$ and an element of $P_j$ has order a power of $p_j$ (Lagrange), and these are coprime; by (g) they commute. Put $Q_i = P_1 \cdots P_i$. We show by induction that $Q_i$ is a subgroup of order $|P_1| \cdots |P_i|$ whose elements commute with every element of $P_{i+1}, \dots, P_k$. For $i = 1$ this was just shown. For the step, every element of $Q_i$ is a product of elements of $P_1, \dots, P_i$, each commuting with every element of $P_{i+1}$; so $Q_i$ and $P_{i+1}$ commute elementwise, and $Q_{i+1} = Q_i P_{i+1}$ is a subgroup ([[grp.products.commuting-subgroups-product]]). Its elements commute with every element of $P_{i+2}, \dots, P_k$ for the same reason. $|Q_i \cap P_{i+1}|$ divides $|Q_i|$, which is prime to $p_{i+1}$, and $|P_{i+1}|$, a power of $p_{i+1}$; so the intersection is $\lbrace e \rbrace$, and $|Q_{i+1}| = |Q_i| \, |P_{i+1}|$ by [[grp.cosets.product-formula]]. So $|Q_k| = |G|$ and $Q_k = G$.

Now fix $i$ and let $g \in G = Q_k$; write $g = x_1 \cdots x_k$ with $x_j \in P_j$. For $j \ne i$, $x_j$ commutes with every element of $P_i$, so $x_j P_i x_j^{-1} = P_i$; and $x_i P_i x_i^{-1} = P_i$ because $x_i \in P_i$. Conjugating by $x_k$, then by $x_{k-1}$, and so on, gives $g P_i g^{-1} = P_i$. So each $P_i$ is normal, and a normal Sylow subgroup is the only one for its prime ([[grp.sylow.normal-iff-unique]]). This is (e).

The cycle of Steps 1 to 6 shows that (a) to (f) are equivalent, and Steps 7 and 8 attach (g). The statement about the $P_i$ was shown in Steps 5 and 6. $\blacksquare$

*Uses.* [[grp.nilpotent.subgroups-subnormal]], [[grp.sylow.normaliser-self-normalising]] (proved again in Step 4), [[grp.sylow.first-facts]], [[grp.sylow.conjugacy]], [[grp.sylow.normal-iff-unique]], [[grp.nilpotent.direct-product-of-sylows]], [[grp.nilpotent.p-groups-nilpotent]], [[grp.nilpotent.closure-properties]], [[grp.products.internal-product-of-many]], [[grp.products.order-in-product]], [[grp.products.normal-trivial-intersection-commute]], [[grp.sylow.existence]], [[grp.products.commuting-subgroups-product]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* A cycle of implications. Step 4 is by contradiction, with an extremal choice: a largest proper subgroup containing $N_G(P)$. Step 8 is an induction on the number of primes.

<!-- unit: kind=proof id=grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup of=grp.nilpotent.finite-characterisation check=attacked -->
**Proof B of the seven characterisations: the Frattini argument on a maximal subgroup.**

*Idea.* Enter (b) from (a) by the normaliser condition, and replace the lemma of Step 4 by the Frattini argument: if $N_G(P) \le M$ with $M$ normal, then $G = M N_G(P) = M$.

*The route.* (a) $\Rightarrow$ (b) is [[grp.nilpotent.normaliser-condition]]. (b) $\Rightarrow$ (d) is Step 3 of Proof A. (d) $\Rightarrow$ (e) is shown next. (e) $\Rightarrow$ (f) $\Rightarrow$ (a) are Steps 5 and 6 of Proof A. Condition (c) is attached by (a) $\Rightarrow$ (c) $\Rightarrow$ (b), Steps 1 and 2 of Proof A, and (g) by Steps 7 and 8.

*(d) $\Rightarrow$ (e).* Let $P$ be a Sylow $p$-subgroup of $G$ and suppose $N_G(P) \ne G$. As in Proof A, a proper subgroup $M$ of largest order containing $N_G(P)$ is a maximal subgroup, and by (d) it is normal in $G$. Since $P \le N_G(P) \le M$ and $|P| = |G|_p$ is the largest power of $p$ dividing $|M|$, $P$ is a Sylow $p$-subgroup of $M$ ([[grp.sylow.first-facts]]). The Frattini argument ([[grp.sylow.frattini-argument]]), for the normal subgroup $M$ of $G$ and its Sylow subgroup $P$, gives $G = M \, N_G(P)$. But $N_G(P) \le M$, so $M N_G(P) = M$, and $G = M$, which contradicts $M \ne G$. Hence $N_G(P) = G$ and $P \trianglelefteq G$. $\blacksquare$

*Uses.* [[grp.nilpotent.normaliser-condition]], [[grp.sylow.first-facts]], [[grp.sylow.frattini-argument]], and the Steps of Proof A named above.
*Packaging.* A cycle of implications; the step (d) $\Rightarrow$ (e) by contradiction, with the same extremal choice as in Proof A.

**Comparing the two proofs.** They differ only in the step from (d) to (e), and there, by the standard of this library, they are **one idea in two packagings**, not two ideas. The Frattini argument for $M \trianglelefteq G$ is proved by the same move as the lemma of Proof A: for $g \in G$, the conjugate $g P g^{-1}$ is again a Sylow subgroup of $M$, so some $m \in M$ conjugates it back, and $m^{-1} g$ normalises $P$. Conversely the lemma is the Frattini argument applied to $H \trianglelefteq N_G(H)$: $N_G(H) = H \, N_{N_G(H)}(P) \le H N_G(P) = H$. Both rest on the conjugacy of Sylow subgroups inside the maximal subgroup.

- *What Proof A shows that B hides.* The lemma needs no normality: every subgroup containing $N_G(P)$ is self-normalising. A self-normalising proper subgroup is not subnormal (the first step of a chain above it would lie in its normaliser), so Proof A also gives (b) $\Rightarrow$ (e) and (c) $\Rightarrow$ (e) at once, with $H = N_G(P)$. For (b) $\Rightarrow$ (e) even conjugacy can be avoided: if $g$ normalises $N = N_G(P)$, then $g P g^{-1} \le N$, and $P \trianglelefteq N$, so $P \cdot g P g^{-1}$ is a $p$-subgroup of $N$ ([[grp.sylow.product-with-normal-p-subgroup]]) containing $P$, hence equal to $P$ by maximality; so $g P g^{-1} = P$ and $g \in N$. Thus $N_G(N_G(P)) = N_G(P)$ uses only that $P$ is the one Sylow $p$-subgroup of its normaliser, and the normaliser condition does the rest. Condition (d) is a priori weaker than (b): it follows from (b) in one line, in every group (Step 3), though for finite groups the two are equivalent by the theorem. The step from (d) is the one place where these proofs use conjugacy.
- *What Proof B shows that A hides.* It gives a factorisation, $G = M N_G(P)$, valid for every normal subgroup $M$ that contains $P$ (so that $P$ is a Sylow subgroup of $M$), whether or not $M$ contains $N_G(P)$; the contradiction is only its extreme case. That factorisation is the form that generalises ([[tech.frattini-argument]]): whenever a normal subgroup acts transitively on a set that $G$ permutes, $G$ is the product of the normal subgroup and a point stabiliser. It is used again in [[grp.nilpotent.frattini-nilpotent]].

No proof of (d) $\Rightarrow$ (e) by a different idea is known to the writer of this lesson. The theorem on coprime orders below does have two proofs with different ideas.

<!-- unit: kind=proof id=grp.nilpotent.coprime-orders-commute.proof-sylow-subgroups-centralise-each-other of=grp.nilpotent.coprime-orders-commute check=attacked -->
**Proof A of the theorem on coprime orders, for finite groups: Sylow subgroups centralise each other.**

*Idea.* If elements of coprime orders commute, then Sylow subgroups for different primes centralise each other, so one Sylow subgroup for each prime multiply to a subgroup of full order in which each of them is normal. Conversely, in a direct product of Sylow subgroups, elements of coprime orders live in different factors.

*Part 2.* Let $G$ be finite with any two elements of coprime orders commuting. Step 8 of [[grp.nilpotent.finite-characterisation.proof-cycle-through-sylow-normalisers]] uses only this hypothesis and shows that every Sylow subgroup of $G$ is normal; Steps 5 and 6, which use only that, show that $G$ is nilpotent.

*Part 1, for finite $G$.* Let $G$ be finite and nilpotent. Steps 1 to 5 of the same proof show $G = P_1 \times \cdots \times P_k$, and Step 7 shows that elements of coprime orders commute. $\blacksquare$

*Uses.* Steps 1, 2, 3, 4, 5, 6, 7 and 8 of [[grp.nilpotent.finite-characterisation.proof-cycle-through-sylow-normalisers]]; none of them uses this theorem.
*Packaging.* Direct, by citation of the steps.

<!-- unit: kind=proof id=grp.nilpotent.coprime-orders-commute.proof-central-commutator-of-coprime-order of=grp.nilpotent.coprime-orders-commute check=attacked -->
**Proof B of part 1, for every nilpotent group: a central commutator of coprime order.**

*Idea.* Induct on the class. Modulo the centre the two elements commute, so their commutator $z$ is central. A central commutator behaves like a product: $z^n$ is the commutator of $x$ with $y^n$, and $z^m$ the commutator of $x^m$ with $y$. So the order of $z$ divides both orders, and is $1$.

Let $G$ be nilpotent of class $c$, and $x, y \in G$ of finite orders $m$ and $n$ with $\gcd(m, n) = 1$. We prove $xy = yx$ by induction on $c$. If $c = 0$ then $G$ is trivial. Let $c \ge 1$ and write $Z = Z(G)$. The quotient $G/Z$ is nilpotent of class $c - 1$ ([[grp.nilpotent.central-quotient-criterion]]). In it, $(xZ)^m = x^m Z = Z$, so the order of $xZ$ divides $m$; likewise the order of $yZ$ divides $n$; so these orders are coprime, and by the induction hypothesis $xZ$ and $yZ$ commute. That is, $z = [x, y] = x^{-1} y^{-1} x y$ lies in $Z$.

From $x^{-1} y^{-1} x y = z$ we get $y^{-1} x y = x z$. We claim $y^{-j} x y^{j} = x z^{j}$ for every $j \ge 0$. It holds for $j = 0$, and if it holds for $j$ then

$$y^{-(j+1)} x y^{j+1} = y^{-1} (x z^{j}) y = (y^{-1} x y) z^{j} = x z^{j+1} ,$$

using that $z$ is central. With $j = n$, since $y^n = e$, this reads $x = x z^n$, so $z^n = e$.

Again from $y^{-1} x y = x z$ with $z$ central, $y^{-1} x^{j} y = (y^{-1} x y)^{j} = (x z)^{j} = x^{j} z^{j}$ for every $j \ge 0$. With $j = m$, since $x^m = e$, this reads $e = z^m$.

So the order of $z$ divides $m$ and $n$, which are coprime; hence $z = e$ and $xy = yx$. $\blacksquare$

*Uses.* [[grp.nilpotent.central-quotient-criterion]], and the order of an element: $g^j = e$ exactly when $|g|$ divides $j$ ([[grp.foundations.order-of-element]]).
*Packaging.* Induction on the nilpotency class.

**Comparing the two proofs.** They are different ideas. Proof A goes through Sylow theory and the decomposition $G = P_1 \times \cdots \times P_k$; it needs $G$ finite, and it proves both directions. Proof B uses only the upper central series and two lines of commutator algebra; it needs no Sylow subgroups, so it works for infinite nilpotent groups and for elements of finite order there, but it gives nothing towards part 2. Proof B shows why commuting happens: the commutator of the two elements is pushed into the centre by the induction, where it has order dividing both orders. Proof A shows why the converse holds: commuting across primes is what lets one Sylow subgroup for each prime multiply up to the whole group.

<!-- unit: kind=proof id=grp.nilpotent.subgroups-split-over-primes.proof-primary-components-of-each-element of=grp.nilpotent.subgroups-split-over-primes check=attacked -->
**Proof that everything splits over the primes.**

*Idea.* Each element is the product of its $p_i$-components, and each component is a power of the element. So a subgroup contains the components of each of its elements, and everything that is defined by elements splits factor by factor.

*Part 1.* By the theorem, the multiplication map $\mu : P_1 \times \cdots \times P_k \to G$ is an isomorphism; so each $x$ is $x_1 \cdots x_k$ for exactly one tuple, and the $x_i$ commute with one another because they lie in different factors ([[grp.nilpotent.direct-product-of-sylows]], part 1). The order of $x$ is the least common multiple of the $|x_i|$ ([[grp.products.order-in-product]]), and these are powers of distinct primes, so it is their product. Write $m_i = |x_i|$ and $m = m_1 \cdots m_k = |x|$. Since $m_i$ and $m / m_i$ are coprime, there are integers $a, b$ with $a m_i + b (m/m_i) = 1$. Put $u = b (m / m_i)$. Then $u = 1 - a m_i$ is $1$ modulo $m_i$, and $u$ is a multiple of $m_j$ for every $j \ne i$. Since the $x_j$ commute,

$$x^{u} = x_1^{u} \cdots x_k^{u} = x_i^{u} = x_i^{1 - a m_i} = x_i ,$$

so $x_i$ is a power of $x$.

*Part 2.* Let $H \le G$. Each $H \cap P_i$ is a subgroup of $H$, so $(H \cap P_1) \cdots (H \cap P_k) \subseteq H$. Conversely, for $x \in H$ each component $x_i$ is a power of $x$ by part 1, so $x_i \in H \cap P_i$, and $x = x_1 \cdots x_k$ lies in the product. So $H = (H \cap P_1) \cdots (H \cap P_k)$. Each $H \cap P_i$ is normal in $H$, since $P_i$ is normal in $G$; and $(H \cap P_1) \cdots (H \cap P_{i-1})$ meets $H \cap P_i$ only in $e$, since $P_1 \cdots P_{i-1}$ meets $P_i$ only in $e$. So $H$ is the internal direct product of the $H \cap P_i$ ([[grp.products.internal-product-of-many]]), and $|H| = \prod_i |H \cap P_i|$. As $|H \cap P_i|$ is a power of $p_i$, it is $|H|_{p_i}$: $H \cap P_i$ is a Sylow $p_i$-subgroup of $H$, and being normal in $H$ it is the only one ([[grp.sylow.normal-iff-unique]]).

For the bijection: given $H_i \le P_i$, the $H_i$ commute elementwise, so $H_1 \cdots H_k$ is a subgroup ([[grp.products.commuting-subgroups-product]], applied $k - 1$ times); and an element $h_1 \cdots h_k$ with $h_j \in H_j$ lies in $P_i$ exactly when $h_j = e$ for $j \ne i$, by uniqueness of components, so $(H_1 \cdots H_k) \cap P_i = H_i$. Together with $H = \prod_i (H \cap P_i)$, this shows that the two rules are inverse to each other; both preserve inclusion by their form. If $H \trianglelefteq G$ then $H \cap P_i \trianglelefteq P_i$. Conversely, if each $H_i \trianglelefteq P_i$ and $g = g_1 \cdots g_k \in G$, then $g H_i g^{-1} = g_i H_i g_i^{-1} = H_i$, because the $g_j$ with $j \ne i$ commute with $H_i \le P_i$; so $G$ normalises each $H_i$, hence their product.

*Part 3.* Let $N \trianglelefteq G$ and $N_i = N \cap P_i$, so $N_i \trianglelefteq P_i$ and $N = N_1 \cdots N_k$ by part 2. The map $\varphi : G \to P_1/N_1 \times \cdots \times P_k/N_k$, $\varphi(x) = (x_1 N_1, \dots, x_k N_k)$, is a homomorphism, because $\mu$ is an isomorphism and so components multiply coordinatewise; it is onto, because $\mu$ is; and its kernel is the set of $x$ with every $x_i \in N_i$, which is $N_1 \cdots N_k = N$. The first isomorphism theorem ([[grp.homs.first-isomorphism]]) gives $G/N \cong \prod_i P_i/N_i$.

*Part 4.* The isomorphism $\mu$ carries the centre, the derived subgroup and every term of the two central series of $P_1 \times \cdots \times P_k$ onto the corresponding subgroup of $G$, since all of them are defined from the multiplication alone. For the external product, $\gamma_j$ and $Z_j$ of a product of two groups are the products of those of the factors ([[grp.nilpotent.series-of-products]]); by induction on $k$ the same holds for $k$ factors. The centre is $Z_1$ and the derived subgroup is $\gamma_2$. The statement on the class is part 3 of [[grp.nilpotent.closure-properties]]. $\blacksquare$

*Uses.* [[grp.nilpotent.direct-product-of-sylows]], [[grp.products.order-in-product]], [[grp.products.internal-product-of-many]], [[grp.products.commuting-subgroups-product]], [[grp.sylow.normal-iff-unique]], [[grp.homs.first-isomorphism]], [[grp.nilpotent.series-of-products]], [[grp.nilpotent.closure-properties]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.nilpotent.converse-of-lagrange.proof-one-prime-at-a-time of=grp.nilpotent.converse-of-lagrange check=attacked -->
**Proof of the theorem on normal subgroups of every order.**

*Idea.* In each Sylow subgroup take a normal subgroup of the required prime-power order and multiply. For the converse, a normal subgroup of order $|G|_p$ is a normal Sylow subgroup.

*Part 1.* Let $G$ be nilpotent, $|G| = p_1^{a_1} \cdots p_k^{a_k}$, and $d = p_1^{b_1} \cdots p_k^{b_k}$ with $0 \le b_i \le a_i$. The Sylow subgroup $P_i$ has order $p_i^{a_i}$, so it has a normal subgroup $N_i$ of order $p_i^{b_i}$ ([[grp.pgroups.subgroups-of-every-order]]). By part 2 of [[grp.nilpotent.subgroups-split-over-primes]], $N = N_1 \cdots N_k$ is a subgroup with $N \cap P_i = N_i$, it is the internal direct product of the $N_i$, so $|N| = p_1^{b_1} \cdots p_k^{b_k} = d$, and it is normal in $G$ because each $N_i$ is normal in $P_i$.

*Part 2.* Let $p$ divide $|G|$ and let $N$ be a normal subgroup of order $|G|_p$. Then $N$ is a Sylow $p$-subgroup of $G$ ([[grp.sylow.first-facts]]), and it is normal. So every Sylow subgroup of $G$ is normal ([[grp.sylow.normal-iff-unique]]), which is condition (e) of [[grp.nilpotent.finite-characterisation]]; hence $G$ is nilpotent. A group with a normal subgroup of every order dividing $|G|$ has in particular one of each order $|G|_p$. $\blacksquare$

*Uses.* [[grp.pgroups.subgroups-of-every-order]], [[grp.nilpotent.subgroups-split-over-primes]], [[grp.sylow.first-facts]], [[grp.sylow.normal-iff-unique]], [[grp.nilpotent.finite-characterisation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.nilpotent.p-nilpotent-for-all-p.proof-intersect-the-complements of=grp.nilpotent.p-nilpotent-for-all-p check=attacked -->
**Proof of the theorem on $p'$-elements.**

*Idea.* The $q$-elements are the elements that are $p'$-elements for every prime $p \ne q$, so if each $G_{p'}$ is a subgroup then so is each $G_q$, as an intersection. A subgroup made of $q$-elements and containing every Sylow $q$-subgroup is the only Sylow $q$-subgroup.

Let $\pi$ be the set of primes dividing $|G|$. For a prime $p \notin \pi$, Lagrange's theorem makes every element a $p'$-element and only $e$ a $p$-element, so $G_{p'} = G$ and $G_p = \lbrace e \rbrace$ are subgroups. Only primes in $\pi$ matter below.

*(i) $\Rightarrow$ (ii) and the last sentence.* Let $G$ be nilpotent, so $G = P_1 \times \cdots \times P_k$ with $P_i$ the Sylow $p_i$-subgroup. By part 1 of [[grp.nilpotent.subgroups-split-over-primes]], $|x| = |x_1| \cdots |x_k|$, so $x$ is a $p_i'$-element exactly when $x_i = e$, that is, when $x \in \prod_{j \ne i} P_j$; and $x$ is a $p_i$-element exactly when $x_j = e$ for all $j \ne i$, that is, when $x \in P_i$. So $G_{p_i'} = \prod_{j \ne i} P_j$ and $G_{p_i} = P_i$ are subgroups, and $G = G_{p_i} \times G_{p_i'}$.

*(ii) $\Rightarrow$ (iii).* Let $q \in \pi$. The order of every element divides $|G|$ (Lagrange), so the primes dividing it lie in $\pi$; hence $x$ is a $q$-element exactly when no $p \in \pi$ with $p \ne q$ divides $|x|$, that is,

$$G_q = \bigcap_{p \in \pi,\ p \ne q} G_{p'} ,$$

which is $G$ when $\pi = \lbrace q \rbrace$. An intersection of subgroups is a subgroup, so $G_q$ is a subgroup.

*(iii) $\Rightarrow$ (i).* Let $q \in \pi$. If a prime $r \ne q$ divided $|G_q|$, then $G_q$ would contain an element of order $r$ ([[grp.actions.cauchy]]), which is not a $q$-element; so $G_q$ is a $q$-group. Every element of a Sylow $q$-subgroup $S$ has order dividing $|S|$, a power of $q$, so $S \subseteq G_q$. Since $S$ is a maximal $q$-subgroup and $G_q$ is a $q$-subgroup containing it, $S = G_q$. So $G_q$ is the only Sylow $q$-subgroup, and it is normal ([[grp.sylow.normal-iff-unique]]). This holds for every $q \in \pi$, which is condition (e) of [[grp.nilpotent.finite-characterisation]]; so $G$ is nilpotent. $\blacksquare$

*Uses.* [[grp.nilpotent.subgroups-split-over-primes]], [[grp.cosets.lagrange]], [[grp.actions.cauchy]], [[grp.sylow.normal-iff-unique]], [[grp.nilpotent.finite-characterisation]].
*Packaging.* A cycle of three implications, each direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-four-nilpotent-groups-split check=attacked,script -->
**Example (four nilpotent groups, split over their primes).** Each group below is a direct product of groups of prime-power orders for distinct primes, so it satisfies (f) and is nilpotent. By part 2 of [[grp.nilpotent.subgroups-split-over-primes]] its subgroups are the products $A \times B$ with $A$ a subgroup of the first factor and $B$ one of the second: the lattice of subgroups is the product of the two lattices, and so is the set of normal subgroups.

| group | Sylow subgroups | subgroups | normal subgroups |
|---|---|---|---|
| $C_3 \times D_4$ | $C_3$ and $D_4$ | $2 \times 10 = 20$ | $2 \times 6 = 12$ |
| $C_5 \times Q_8$ | $C_5$ and $Q_8$ | $2 \times 6 = 12$ | $2 \times 6 = 12$ |
| $C_{15}$ | $C_3$ and $C_5$ | $2 \times 2 = 4$ | $4$ |
| $C_4 \times C_9$ | $C_4$ and $C_9$ | $3 \times 3 = 9$ | $9$ |

The counts for the factors: $D_4$ has $10$ subgroups ($\lbrace e \rbrace$, five of order $2$, three of order $4$, $D_4$), of which six are normal (all but the four generated by a reflection); $Q_8$ has $6$ subgroups ($\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and the two trivial ones), all normal; a cyclic group of order $p^a$ has $a + 1$ subgroups. The last two groups are cyclic: $C_{15}$ by definition, and $C_4 \times C_9$ because the pair of generators has order $\mathrm{lcm}(4, 9) = 36$. A product of groups of orders that are not coprime is not covered: $C_2 \times C_2$ has $5$ subgroups, not $2 \times 2$ ([[grp.nilpotent.false-subgroup-of-product-is-product]]).

<!-- unit: kind=example id=grp.nilpotent.eg-four-groups-against-seven-conditions check=attacked,script -->
**Non-example ($S_3$, $A_4$, $D_6$ and $S_4$ against the seven conditions).** None of the four is nilpotent, so by the theorem each fails every one of (b) to (g). The table gives a witness for each failure. In $D_6$, the symmetries of a hexagon, $r$ is the rotation by a sixth of a turn and $s$ a reflection; in $S_4$, $T$ is the stabiliser of the point $4$, a copy of $S_3$.

| condition | $S_3$ | $A_4$ | $D_6$ | $S_4$ |
|---|---|---|---|---|
| (b): a proper subgroup equal to its normaliser | $\langle (1\,2) \rangle$ | $\langle (1\,2\,3) \rangle$ | $\langle r^3, s \rangle$ | $T$, and each Sylow $2$-subgroup |
| (c): a subgroup that is not subnormal | the same | the same | the same | the same |
| (d): a maximal subgroup that is not normal | the same, of index $3$ | the same, of index $4$ | the same, of index $3$ | the same, of indices $4$ and $3$ |
| (e): number of Sylow subgroups for some prime | $n_2 = 3$ | $n_3 = 4$ | $n_2 = 3$ | $n_2 = 3$, $n_3 = 4$ |
| (f): a prime with no normal Sylow subgroup, so no factor for it | $2$ | $3$ | $2$ | $2$ and $3$ |
| (g): non-commuting elements of coprime orders | $(1\,2)$, $(1\,2\,3)$ | $(1\,2)(3\,4)$, $(1\,2\,3)$ | $s$, $r^2$ | $(1\,2)(3\,4)$, $(1\,2\,3)$ |

The reasons. A proper subgroup $H$ with $N_G(H) = H$ is not subnormal, because the first term above $H$ in a chain of subgroups each normal in the next would lie in $N_G(H)$. Each listed subgroup is maximal. A subgroup of prime index is maximal, by Lagrange's theorem. $\langle (1\,2\,3) \rangle$ has index $4$ in $A_4$, and a subgroup strictly between would have order $6$, which does not exist ([[grp.nilpotent.eg-a4-has-no-subgroup-of-order-6]]). $T$ has index $4$ in $S_4$, and a subgroup strictly between would have order $12$; a subgroup $K$ of order $12$ has index $2$, so it is normal and contains every element of odd order (as in that example), that is, the eight $3$-cycles; then $K \cap A_4$ has at least $9$ elements and its order divides $12$, so $K \cap A_4 = A_4 = K$; and $A_4$ contains no transposition, so it does not contain $T$. The normalisers: a Sylow subgroup $P$ has $[G : N_G(P)] = n_p$, so $\langle (1\,2) \rangle$ in $S_3$ ($n_2 = 3$), $\langle (1\,2\,3) \rangle$ in $A_4$ ($n_3 = 4$), $\langle r^3, s \rangle$ in $D_6$ ($n_2 = 3$) and a Sylow $2$-subgroup of $S_4$ ($n_2 = 3$) are their own normalisers; and $T$ has four conjugates, the stabilisers of the four points, so $[S_4 : N_{S_4}(T)] = 4$ and $N_{S_4}(T) = T$. Condition (f) fails because the factors of an internal direct product are normal, so the $P_i$ of (f) would be normal Sylow subgroups, the only ones for their primes ([[grp.sylow.normal-iff-unique]]); a prime with $n_p > 1$, from the row for (e), has no normal Sylow subgroup to serve as a factor. The non-commuting pairs: $(1\,2)(1\,2\,3) = (2\,3)$ while $(1\,2\,3)(1\,2) = (1\,3)$; the products in $A_4$ and $S_4$ were computed in the pair; and $s r^2 s^{-1} = r^{-2} \ne r^2$.

In $A_4$ and $D_6$ one Sylow subgroup is normal ($V_4$, and $\langle r^2 \rangle$ of order $3$) and the other prime fails; in $S_4$ both primes fail.

<!-- unit: kind=example id=grp.nilpotent.eg-p-elements-in-a4-and-s4 check=attacked,script -->
**Example (the sets $G_p$ and $G_{p'}$ in three groups of orders $12$ and $24$).** The theorem [[grp.nilpotent.p-nilpotent-for-all-p]] asks, for each prime, whether the $p$-elements and the $p'$-elements form subgroups.

- *$A_4$.* The $2$-elements are $e$ and the three products of two disjoint transpositions: they form $V_4$, a subgroup. The $3'$-elements are the same four elements, the same subgroup. The $3$-elements are $e$ and the eight $3$-cycles, $9$ elements, which do not form a subgroup since $9$ does not divide $12$; these are also the $2'$-elements. So at the prime $2$ the $2$-elements form a subgroup and the $2'$-elements do not, and at the prime $3$ it is the other way round: the $3'$-elements form a subgroup and the $3$-elements do not. $A_4$ fails (ii) at the prime $2$ and (iii) at the prime $3$, in line with its normal Sylow $2$-subgroup and its four Sylow $3$-subgroups.
- *$S_4$.* The $2$-elements are the $16$ elements of orders $1$, $2$ and $4$; these are also the $3'$-elements. The $3$-elements are the $9$ elements of orders $1$ and $3$, which are also the $2'$-elements. Neither $16$ nor $9$ divides $24$, so all four sets fail to be subgroups.
- *$C_3 \times D_4$.* The $2$-elements, which are the $3'$-elements, form $\lbrace e \rbrace \times D_4$, and the $3$-elements, which are the $2'$-elements, form $C_3 \times \lbrace e \rbrace$: all four are subgroups, as the theorem requires of a nilpotent group.

<!-- unit: kind=example id=grp.nilpotent.eg-normal-subgroups-of-order-72 check=attacked,script -->
**Example (a nilpotent group of order $72$ and its normal subgroups).** Let $G = C_9 \times D_4$, of order $72 = 2^3 \cdot 3^2$, nilpotent as a product of a $3$-group and a $2$-group. The divisors of $72$ are $1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72$. Following the proof of [[grp.nilpotent.converse-of-lagrange]], take in $C_9$ its subgroups $A$ of orders $1, 3, 9$, all normal since $C_9$ is abelian, and in $D_4 = \langle r, s \rangle$ the normal subgroups $B$ of orders $1, 2, 4, 8$: $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$, $D_4$. The twelve products $A \times B$ are normal in $G$, and their orders $|A| \cdot |B|$ are the twelve divisors of $72$, each once. For instance the normal subgroup of order $12$ is $\langle c^3 \rangle \times \langle r \rangle$, where $c$ generates $C_9$, and it is cyclic of order $12$.

<!-- unit: kind=example id=grp.nilpotent.eg-a4-has-no-subgroup-of-order-6 check=attacked,script -->
**Non-example ($A_4$ has no subgroup of order $6$).** $A_4$ has order $12$ and is not nilpotent ($n_3 = 4$). Suppose $H \le A_4$ had order $6$. It would have index $2$, so it would be normal and $A_4/H$ would have order $2$. For a $3$-cycle $x$, the coset $xH$ has order dividing $3$ (since $x^3 = e$) and dividing $2$ (the order of $A_4/H$), so $xH = H$ and $x \in H$. So $H$ would contain all eight $3$-cycles of $A_4$ and $e$: nine elements, more than six. So no such $H$ exists, and part 1 of [[grp.nilpotent.converse-of-lagrange]] fails for $A_4$ even for subgroups that are not required to be normal. The subgroups of $A_4$ have orders $1, 2, 3, 4$ and $12$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-one-normal-sylow check=attacked,script -->
**False: "a finite group with a normal Sylow subgroup is nilpotent".**

*Why it is tempting.* Normal Sylow subgroups are what (e) asks for, and for groups whose order has two prime factors one might expect one normal Sylow subgroup to force the other.

*Witness.* $S_3$: its Sylow $3$-subgroup $\langle (1\,2\,3) \rangle$ has index $2$ and is normal, but $n_2(S_3) = 3$, and $S_3$ is not nilpotent (its centre is trivial). The same group shows that one prime is not enough in [[grp.nilpotent.p-nilpotent-for-all-p]]: the $2'$-elements of $S_3$ are $e$, $(1\,2\,3)$ and $(1\,3\,2)$, a subgroup.

*Where the argument fails.* The proof of [[grp.nilpotent.direct-product-of-sylows]] uses normality of both factors at the first step: $[x, y] = x^{-1}(y^{-1} x y)$ lies in $P_i$ only because $P_i$ is normal, and $[x, y] = (x^{-1} y^{-1} x) y$ lies in $P_j$ only because $P_j$ is normal. With only the Sylow $3$-subgroup normal, the commutator $[(1\,2), (1\,2\,3)] = (1\,3\,2)$ lies in the normal Sylow $3$-subgroup and is not $e$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-converse-of-lagrange-implies-nilpotent check=attacked,script -->
**False: "a finite group with a subgroup of every order dividing its order is nilpotent".**

*Why it is tempting.* Part 2 of [[grp.nilpotent.converse-of-lagrange]] says exactly this with "normal subgroup" in place of "subgroup", and for abelian groups the two coincide.

*Witness.* $S_3$ has subgroups of orders $1, 2, 3, 6$. So does a larger group: $S_4$ has subgroups of every order dividing $24$, namely $1$, $\langle (1\,2) \rangle$, $\langle (1\,2\,3) \rangle$, $V_4$, the stabiliser of a point (order $6$), a Sylow $2$-subgroup (order $8$), $A_4$ and $S_4$. Neither group is nilpotent.

*Where the argument fails.* The proof of part 2 uses a subgroup of order $|G|_p$ only through its normality: a subgroup of order $|G|_p$ is always a Sylow subgroup, and nilpotency needs it to be the only one. The subgroups of order $2$ in $S_3$ are Sylow subgroups and none is normal.

<!-- unit: kind=false-statement id=grp.nilpotent.false-prime-index-maximal-subgroups check=attacked,script -->
**False: "a finite group in which every maximal subgroup has prime index is nilpotent".**

*Why it is tempting.* In a nilpotent group every maximal subgroup is normal of prime index ([[grp.nilpotent.maximal-subgroups-normal]]), and in a $p$-group a subgroup of index $p$ is normal.

*Witness.* $S_3$. Its maximal subgroups are $\langle (1\,2\,3) \rangle$, of index $2$, and the three subgroups of order $2$, of index $3$. All indices are prime, and only the first subgroup is normal.

*Where the argument fails.* A subgroup of prime index $p$ is normal when $p$ is the smallest prime dividing $|G|$, but not in general: index $3$ in a group of order $6$ gives the action on three cosets, which can be all of $S_3$. Condition (d) asks for normality, and prime index does not supply it. (Finite groups all of whose maximal subgroups have prime index are exactly the supersolvable groups, a theorem of Huppert not proved in this library; see [[grp.solvable.supersolvable-group]].)

<!-- unit: kind=false-statement id=grp.nilpotent.false-subgroup-of-product-is-product check=attacked,script -->
**False: "every subgroup of a direct product $P \times Q$ is of the form $A \times B$ with $A \le P$ and $B \le Q$".**

*Why it is tempting.* Part 2 of [[grp.nilpotent.subgroups-split-over-primes]] says this for a finite nilpotent group written as the product of its Sylow subgroups.

*Witness.* In $C_2 \times C_2$ with $C_2 = \lbrace e, a \rbrace$, the diagonal $\lbrace (e, e), (a, a) \rbrace$ is a subgroup. It meets each factor only in the identity, so if it were $A \times B$ then $A$ and $B$ would be trivial and so would the subgroup. $C_2 \times C_2$ has $5$ subgroups, not $2 \times 2 = 4$.

*Where the argument fails.* The proof shows that the component $x_i$ is a power of $x$, choosing an exponent $u$ that is $1$ modulo $|x_i|$ and $0$ modulo the orders of the other components. That needs the orders of the components to be coprime. For $x = (a, a)$ both components have order $2$; the powers of $x$ are $(e, e)$ and $(a, a)$, and the component $(a, e)$ is not among them. See also [[grp.products.false-subgroups-are-products]].

<!-- unit: kind=false-statement id=grp.nilpotent.false-cyclic-sylows-nilpotent check=attacked,script -->
**False: "a finite group all of whose Sylow subgroups are cyclic, or all abelian, is nilpotent".**

*Why it is tempting.* A finite nilpotent group is the product of its Sylow subgroups, so for nilpotent groups everything is decided by the Sylow subgroups; and a group of prime-power order is nilpotent whatever its structure.

*Witness.* $S_3$: its Sylow subgroups have orders $2$ and $3$, so they are cyclic. For "abelian" without "cyclic", $A_4$: its Sylow subgroups are $V_4$ and the cyclic groups of order $3$, all abelian.

*Where the argument fails.* Nilpotency depends on how the Sylow subgroups sit in $G$ (condition (e)), not on what each is like on its own. The tempting argument applies the description "product of its Sylow subgroups" before having shown that the Sylow subgroups are normal.

<!-- unit: kind=false-statement id=grp.nilpotent.false-commuting-for-one-pair-of-primes check=attacked,script -->
**False: "if, for some pair of distinct primes $p$ and $q$ dividing $|G|$, every element of order $p$ commutes with every element of order $q$, then $G$ is nilpotent".**

*Why it is tempting.* It looks like condition (g) tested on the smallest elements.

*Witness.* $G = S_3 \times C_5$, of order $30$. The elements of order $5$ are the pairs $(e, c)$ with $c \ne e$, which are central; so for the pairs of primes $2, 5$ and $3, 5$ every element of the one order commutes with every element of the other. But $G$ is not nilpotent: $((1\,2), e)$ and $((1\,2\,3), e)$ have orders $2$ and $3$ and do not commute.

*Where the argument fails.* Step 8 of [[grp.nilpotent.finite-characterisation.proof-cycle-through-sylow-normalisers]] needs every Sylow subgroup to commute with every Sylow subgroup for each other prime; here the Sylow $2$- and $3$-subgroups do not. Asking only for elements of prime order is not enough either, even for all pairs of primes: see Exercise 5.

<!-- unit: kind=false-statement id=grp.nilpotent.false-coprime-commuting-in-infinite-groups check=attacked -->
**False: "a group, finite or not, in which any two elements of finite coprime orders commute is nilpotent".**

*Why it is tempting.* Part 1 of [[grp.nilpotent.coprime-orders-commute]] holds for every nilpotent group, and part 2 is its converse for finite groups.

*Witness.* The infinite dihedral group $D_\infty = \langle r, s \rangle$ ([[grp.zoo.infinite-dihedral]]), with $r$ of infinite order, $s^2 = e$ and $s r s^{-1} = r^{-1}$. Its elements are the $r^k$ and the $r^k s$ for $k \in \mathbb{Z}$. Each $r^k$ with $k \ne 0$ has infinite order, and $(r^k s)^2 = r^k (s r^k s^{-1}) = r^k r^{-k} = e$, so each $r^k s$ has order $2$. So the finite orders are $1$ and $2$, and two elements of coprime finite orders include $e$, which commutes with everything: the hypothesis holds. But $D_\infty$ is not nilpotent: $[r^a, s] = r^{-a} s^{-1} r^{a} s = r^{-a} r^{-a} = r^{-2a}$, so if $r^a \in \gamma_i$ then $r^{-2a} \in \gamma_{i+1}$; starting from $r \in \gamma_1$, this gives $r^{(-2)^{i-1}} \in \gamma_i$ for every $i$, and no $\gamma_i$ is trivial.

*Where the argument fails.* Step 8 of Proof A needs a Sylow subgroup for each prime and needs their product to be all of $G$, which comes from counting orders. In $D_\infty$ the elements of finite order do not even form a subgroup: $s$ and $rs$ have order $2$, and their product $s \cdot rs = r^{-1}$ has infinite order.

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Here are five groups of order $12$: $C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$ and $\mathrm{Dic}_3 = \langle a, b : a^3 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$. Which of them are nilpotent? Write each nilpotent one as a direct product of groups of prime-power order.

(b) The same for these five groups of order $20$: $C_{20}$, $C_2 \times C_{10}$, $D_{10}$, $\mathrm{Dic}_5 = \langle a, b : a^5 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$ and $F_{20}$, the group of maps $x \mapsto \alpha x + \beta$ of $\mathbb{Z}/5$ with $\alpha \ne 0$.

<details>
<summary>Solution</summary>

**Answer.** (a) Nilpotent: $C_{12} \cong C_4 \times C_3$ and $C_2 \times C_6 \cong (C_2 \times C_2) \times C_3$. Not nilpotent: $A_4$, $D_6$, $\mathrm{Dic}_3$. (b) Nilpotent: $C_{20} \cong C_4 \times C_5$ and $C_2 \times C_{10} \cong (C_2 \times C_2) \times C_5$. Not nilpotent: $D_{10}$, $\mathrm{Dic}_5$, $F_{20}$.

A marker accepts the two lists of nilpotent and non-nilpotent groups exactly as above, and for each nilpotent group any direct product of groups of prime-power order isomorphic to it: the factors may come in any order, and a factor may be split further or written by another name, so $C_2 \times C_2 \times C_3$, $C_3 \times V_4$ and $C_3 \times C_2 \times C_2$ are all accepted for $C_2 \times C_6$. No reason is asked for in the answer; the paragraphs below give it.

Abelian groups are nilpotent, and a finite abelian group is the product of its Sylow subgroups; for $C_{12}$ these are the cyclic subgroups of orders $4$ and $3$, for $C_2 \times C_6 = C_2 \times C_2 \times C_3$ they are $C_2 \times C_2 \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times \lbrace e \rbrace \times C_3$, and likewise at order $20$.

For each non-abelian group, condition (g) of [[grp.nilpotent.finite-characterisation]] fails, and one pair of non-commuting elements of coprime orders is enough. In $A_4$: $(1\,2)(3\,4)$ and $(1\,2\,3)$, of orders $2$ and $3$ (their two products are computed in the pair). In $D_6 = \langle r, s \rangle$: $s$ of order $2$ and $r^2$ of order $3$, with $s r^2 s^{-1} = r^{-2} \ne r^2$. In $\mathrm{Dic}_3$: $b$ of order $4$ and $a$ of order $3$, with $b a b^{-1} = a^{-1} \ne a$. In $D_{10}$: a reflection $s$ and $r^2$, of orders $2$ and $5$, with $s r^2 s^{-1} = r^{-2} \ne r^2$. In $\mathrm{Dic}_5$: $b$ and $a$, of orders $4$ and $5$. In $F_{20}$: $x \mapsto 2x$, of order $4$ since $2$ has order $4$ modulo $5$, and $x \mapsto x + 1$, of order $5$; composing them in the two orders gives $x \mapsto 2x + 2$ and $x \mapsto 2x + 1$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same test by one non-commuting pair settles the small cases of [[grp.nilpotent.eg-four-groups-against-seven-conditions]]; the groups of order $12$ are classified in [[grp.classification.order-12]], which this exercise does not need.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Count the elements of each order in $C_3 \times D_4$, in $C_5 \times Q_8$ and in $C_9 \times D_4$, starting from the counts in the factors.

<details>
<summary>Solution</summary>

**Answer.**

- $C_3 \times D_4$: order $1$: $1$; $2$: $5$; $3$: $2$; $4$: $2$; $6$: $10$; $12$: $4$.
- $C_5 \times Q_8$: order $1$: $1$; $2$: $1$; $4$: $6$; $5$: $4$; $10$: $4$; $20$: $24$.
- $C_9 \times D_4$: order $1$: $1$; $2$: $5$; $4$: $2$; $3$: $2$; $6$: $10$; $12$: $4$; $9$: $6$; $18$: $30$; $36$: $12$.

The order of $(x, y)$ is $\mathrm{lcm}(|x|, |y|)$, and when $|x|$ and $|y|$ are powers of different primes it is $|x| \cdot |y|$. So the number of elements of order $mn$, with $m$ a power of one prime and $n$ of the other, is the number of order $m$ in the first factor times the number of order $n$ in the second. The factors: $C_3$ has $1, 2$ elements of orders $1, 3$; $C_5$ has $1, 4$ of orders $1, 5$; $C_9$ has $1, 2, 6$ of orders $1, 3, 9$; $D_4$ has $1, 5, 2$ of orders $1, 2, 4$; $Q_8$ has $1, 1, 6$ of orders $1, 2, 4$. For example $C_9 \times D_4$ has $6 \times 5 = 30$ elements of order $18$. Each list sums to the order of the group: $24$, $40$, $72$.

**Techniques.** [[tech.compute-order-as-lcm]], [[tech.count-elements-by-order]].

**Where else.** Part 1 of [[grp.nilpotent.subgroups-split-over-primes]] gives $|x| = |x_1| \cdots |x_k|$ in every finite nilpotent group; the same count of elements by order underlies [[grp.foundations.totient-sum]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false?

(a) A finite group that has exactly one Sylow $p$-subgroup for every prime $p$ dividing its order except one prime is nilpotent.

(b) If a finite group $G$ has exactly one Sylow $p$-subgroup for every prime $p$ dividing $|G|$ other than one prime $q$, then $G = N Q$ with $N$ a normal nilpotent subgroup, $Q$ a Sylow $q$-subgroup and $N \cap Q = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) $S_3$ has one Sylow $3$-subgroup and three Sylow $2$-subgroups, and is not nilpotent. So does $A_4$ with the primes exchanged: one Sylow $2$-subgroup, four Sylow $3$-subgroups.

(b) Let $P_1, \dots, P_m$ be the Sylow subgroups for the primes other than $q$, each normal because it is the only one for its prime ([[grp.sylow.normal-iff-unique]]). The proof of [[grp.nilpotent.direct-product-of-sylows]] used about the $P_i$ only that they are normal and of orders that are powers of distinct primes; so it shows that $N = P_1 \cdots P_m$ is a normal subgroup of order $|P_1| \cdots |P_m| = |G| / |G|_q$ and the internal direct product of the $P_i$. Each $P_i$ is then the Sylow subgroup of $N$ for its prime and is normal in $N$, so $N$ is nilpotent by [[grp.nilpotent.finite-characterisation]]. Let $Q$ be a Sylow $q$-subgroup. $|N \cap Q|$ divides $|N|$, which is prime to $q$, and $|Q|$, a power of $q$; so $N \cap Q = \lbrace e \rbrace$. By the product formula $|NQ| = |N| |Q| = |G|$, so $G = NQ$. In other words $G$ is a semidirect product $N \rtimes Q$ with $N$ nilpotent ([[grp.products.internal-semidirect-product]]); $S_3 = C_3 \rtimes C_2$ shows that it need not be direct.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], [[tech.recognise-a-product-from-inside]].

**Where else.** The same shape, a normal subgroup and a complement found by orders, is [[grp.sylow.order-pq]]; the question when such a product is direct is the question whether $Q$ is normal too, as in [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $x$ and $y$ be elements of a finite group $G$ whose orders $m$ and $n$ are coprime. True or false?

(a) If $G$ is nilpotent, then $|xy| = mn$.

(b) In every finite group, $|xy| = mn$.

(c) If $G$ is nilpotent, then the subgroup $\langle x, y \rangle$ is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) By [[grp.nilpotent.coprime-orders-commute]], $xy = yx$. For commuting elements $(xy)^j = x^j y^j$. If $(xy)^j = e$ then $x^j = y^{-j}$ lies in $\langle x \rangle \cap \langle y \rangle$, whose order divides $m$ and $n$ and so is $1$; hence $x^j = e = y^j$, and $m$ and $n$ both divide $j$, so $mn$ divides $j$. Conversely $(xy)^{mn} = e$. So $|xy| = mn$; this is [[grp.foundations.commuting-coprime-orders]].

(b) In $S_3$, $x = (1\,2)$ and $y = (1\,2\,3)$ have orders $2$ and $3$, and $xy = (2\,3)$ has order $2$, not $6$.

(c) $xy$ has order $mn$ by (a). Since $x$ and $y$ commute, $\langle x, y \rangle = \lbrace x^i y^j \rbrace$ has at most $mn$ elements, and it contains $\langle xy \rangle$, which has $mn$. So $\langle x, y \rangle = \langle xy \rangle$ is cyclic.

**Techniques.** [[tech.compute-order-as-lcm]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The order of a product of commuting elements is the subject of [[grp.foundations.order-of-commuting-product]]; that coprime orders without commuting give nothing is [[grp.foundations.false-coprime-orders-without-commuting]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.05 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 5.** Find a finite group that is not nilpotent and in which any two elements of distinct prime orders commute. A marker accepts any finite group that has both properties, and checks them for the group given; the expected answer is the smallest such group.

<details>
<summary>Solution</summary>

**Answer.** $\mathrm{Dic}_3 = \langle a, b : a^3 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$, of order $12$, or any group isomorphic to it. Any other finite group with both properties is accepted too, once the marker has checked them.

Its elements are $a^i b^j$ with $0 \le i < 3$ and $0 \le j < 4$, and $b a^i = a^{-i} b$. Then $b^2$ commutes with $a$, since $b^2 a b^{-2} = b a^{-1} b^{-1} = a$, so $b^2$ is central. The orders: $(a^i b)^2 = a^i b a^i b = a^i a^{-i} b^2 = b^2$, so the six elements $a^i b$, $a^i b^3$ have order $4$; $(a^i b^2)^2 = a^{2i} b^4 = a^{2i}$, so $b^2$ has order $2$ and $a b^2$, $a^2 b^2$ have order $6$; and $a$, $a^2$ have order $3$. So the only element of order $2$ is $b^2$, which is central, and every element of order $2$ commutes with every element of order $3$. But $b$, of order $4$, and $a$, of order $3$, do not commute; by [[grp.nilpotent.coprime-orders-commute]] the group is not nilpotent.

No smaller group works. The non-nilpotent groups of order less than $12$ are $S_3$ and $D_5$ ([[grp.classification.order-up-to-15]]), and in each a reflection and a non-trivial rotation have distinct prime orders and do not commute. At order $12$ the other non-nilpotent groups are $A_4$ (with $(1\,2)(3\,4)$ and $(1\,2\,3)$) and $D_6$ (with $s$ and $r^2$).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The condition on elements of prime order sees only the bottom of each Sylow subgroup; the same gap between "elements of order $p$" and "$p$-elements" is [[grp.nilpotent.false-commuting-for-one-pair-of-primes]] and [[grp.sylow.false-p-elements-generate-a-p-group]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Prove that a finite group is nilpotent if and only if every subgroup generated by two elements is nilpotent.

<details>
<summary>Solution</summary>

If $G$ is nilpotent, every subgroup is nilpotent ([[grp.nilpotent.closure-properties]], part 1).

Conversely, suppose every two-generator subgroup of the finite group $G$ is nilpotent, and let $x, y \in G$ have coprime orders. The subgroup $\langle x, y \rangle$ is finite and nilpotent, so by part 1 of [[grp.nilpotent.coprime-orders-commute]], applied inside it, $x$ and $y$ commute. So any two elements of $G$ of coprime orders commute, and $G$ is nilpotent by part 2 of the same theorem. $\blacksquare$

**Techniques.** None from the registry. The solution applies the theorem on coprime orders twice, once inside a small subgroup and once in $G$.

**Where else.** This is [[grp.nilpotent.two-generator-criterion]]. The same reduction to a subgroup generated by two elements works for any property that is decided by pairs of elements, such as being abelian.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.07 form=prove marking=judged level=3 check=attacked -->
**Exercise 7.** Let $G$ be a finite group in which every cyclic subgroup is subnormal. Prove that $G$ is nilpotent.

<details>
<summary>Solution</summary>

Fix a prime $p$ and let $x$ be a $p$-element of $G$. By hypothesis there is a chain $\langle x \rangle = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_n = G$.

*Claim: for each $i$, $x$ lies in every Sylow $p$-subgroup of $H_i$.* For $i = 0$, $H_0 = \langle x \rangle$ is a $p$-group, so its only Sylow $p$-subgroup is $H_0$ itself, which contains $x$. Suppose the claim holds for $i$, and let $S$ be a Sylow $p$-subgroup of $H_{i+1}$. Since $H_i \trianglelefteq H_{i+1}$, the intersection $S \cap H_i$ is a Sylow $p$-subgroup of $H_i$ ([[grp.sylow.sylow-of-normal-subgroup]]). By the claim for $i$, $x \in S \cap H_i \subseteq S$.

With $i = n$: every $p$-element of $G$ lies in every Sylow $p$-subgroup of $G$. Now let $S$ and $T$ be Sylow $p$-subgroups of $G$. Every element of $T$ is a $p$-element, so lies in $S$; hence $T \le S$, and $T = S$ since they have the same order. So $n_p(G) = 1$ and the Sylow $p$-subgroup is normal. This holds for every $p$, so $G$ is nilpotent by [[grp.nilpotent.finite-characterisation]]. $\blacksquare$

The hypothesis is weaker than (c) of the theorem, which asks it of every subgroup. Only cyclic subgroups of prime-power order were used.

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], [[tech.show-normal-by-uniqueness]].

**Where else.** The same induction along a subnormal chain shows that a subnormal $p$-subgroup lies in every Sylow $p$-subgroup, so in the $p$-core ([[grp.sylow.p-core]]); and it is the step from subnormal to normal in [[grp.series.subnormal-coprime-is-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $G = C_3 \times D_4$ with $C_3 = \langle c \rangle$ and $D_4 = \langle r, s \rangle$, $r$ of order $4$, $s$ a reflection. Find the orders of: (a) the centre $Z(G)$; (b) the derived subgroup $G'$; (c) the intersection $\Phi(G)$ of all maximal subgroups of $G$; (d) the automorphism group $\mathrm{Aut}(G)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $6$. (b) $2$. (c) $2$. (d) $16$. In fact $Z(G) = C_3 \times \langle r^2 \rangle$ and $G' = \Phi(G) = \lbrace e \rbrace \times \langle r^2 \rangle$.

(a), (b) By part 4 of [[grp.nilpotent.subgroups-split-over-primes]], $Z(G) = Z(C_3) \times Z(D_4) = C_3 \times \langle r^2 \rangle$ and $G' = C_3' \times D_4' = \lbrace e \rbrace \times \langle r^2 \rangle$. In $D_4$, $[r, s] = r^{-1} s^{-1} r s = r^{-1} r^{-1} = r^{-2}$, so $D_4' \supseteq \langle r^2 \rangle$, and $D_4 / \langle r^2 \rangle$ has order $4$ and is abelian, so $D_4' = \langle r^2 \rangle$.

(c) Every maximal subgroup $M$ of $G$ is normal of prime index ([[grp.nilpotent.maximal-subgroups-normal]]), and by part 2 of the splitting theorem $M = A \times B$ with $A \le C_3$ and $B \le D_4$, of index $[C_3 : A][D_4 : B]$. This is prime, so exactly one factor is proper, and it is maximal in its group. So the maximal subgroups are $\lbrace e \rbrace \times D_4$ (index $3$) and $C_3 \times B$ for $B$ one of the three subgroups of order $4$ of $D_4$, namely $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ (index $2$). The three subgroups of order $4$ meet in $\langle r^2 \rangle$, so $\Phi(G) = \lbrace e \rbrace \times \langle r^2 \rangle$.

(d) The subgroup $C_3 \times \lbrace e \rbrace$ is the set of $3$-elements and $\lbrace e \rbrace \times D_4$ the set of $2$-elements, and automorphisms preserve orders, so every automorphism $\alpha$ maps each of the two to itself. So $\alpha$ restricts to automorphisms $\alpha_3$ of $C_3$ and $\alpha_2$ of $D_4$, and $\alpha(c^i, d) = \alpha(c^i, e) \alpha(e, d) = (\alpha_3(c^i), \alpha_2(d))$. The rule $\alpha \mapsto (\alpha_3, \alpha_2)$ is an injective homomorphism $\mathrm{Aut}(G) \to \mathrm{Aut}(C_3) \times \mathrm{Aut}(D_4)$, and it is onto, since for any pair $(\beta, \delta)$ the map $(c^i, d) \mapsto (\beta(c^i), \delta(d))$ is an automorphism. $|\mathrm{Aut}(C_3)| = 2$ ($c \mapsto c$ or $c^2$). An automorphism of $D_4$ sends $r$ to an element of order $4$, that is $r$ or $r^3$, and $s$ to a reflection $r^j s$ (not to $r^2$, which is central while $s$ is not); for each of these $2 \times 4$ choices, $r' = r^{\pm 1}$ and $s' = r^j s$ satisfy $r'^4 = s'^2 = e$ and $s' r' s'^{-1} = r'^{-1}$ and generate $D_4$, so they define an automorphism. So $|\mathrm{Aut}(D_4)| = 8$ and $|\mathrm{Aut}(G)| = 16$.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** $\mathrm{Aut}(P \times Q) = \mathrm{Aut}(P) \times \mathrm{Aut}(Q)$ for coprime orders is [[grp.products.aut-of-coprime-product]]; that $\Phi(G)$ contains $G'$ in a nilpotent group is [[grp.nilpotent.wielandt-derived-in-frattini]], and that $\Phi$ splits over a product is [[grp.nilpotent.frattini-of-product]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The argument below claims that any two normal subgroups of a group commute elementwise. Exactly one step is wrong. Name the step and say what is wrong with it. Then give a group $G$, two normal subgroups $H$ and $K$, and elements $h \in H$, $k \in K$ that do not commute.

> Let $H$ and $K$ be normal subgroups of $G$, let $h \in H$ and $k \in K$, and let $c = h^{-1} k^{-1} h k$.
> (1) $c = h^{-1}(k^{-1} h k)$, and $k^{-1} h k \in H$ because $H$ is normal; so $c \in H$.
> (2) $c = (h^{-1} k^{-1} h) k$, and $h^{-1} k^{-1} h \in K$ because $K$ is normal; so $c \in K$.
> (3) Hence $c \in H \cap K$.
> (4) $H \cap K$ is a normal subgroup contained in both $H$ and $K$, so it is $\lbrace e \rbrace$, and $c = e$.
> (5) Multiplying $h^{-1} k^{-1} h k = e$ on the left by $k h$ gives $h k = k h$.

<details>
<summary>Solution</summary>

**Answer.** Step (4). Two normal subgroups can share far more than $e$; nothing makes $H \cap K$ trivial. The other steps are correct.

A marker accepts step (4) with any reason that says that $H \cap K$ need not be trivial (for instance "$H \cap K$ can be larger than $\lbrace e \rbrace$", or "being normal and lying in both does not make a subgroup trivial"). For the group, a marker accepts any group with normal subgroups $H$, $K$ and elements $h \in H$, $k \in K$ with $hk \ne kh$, and checks that $hk \ne kh$; any non-abelian group with $H = K = G$ will do, for instance $S_3$ with $h = (1\,2)$ and $k = (1\,2\,3)$. The expected answer is the one below.

A group where the conclusion fails: $Q_8$ with $H = \langle i \rangle$ and $K = \langle j \rangle$, each of index $2$ and so normal. Here $H \cap K = \lbrace \pm 1 \rbrace$ and $[i, j] = (-i)(-j) i j = (ij)(ij) = k^2 = -1 \ne 1$.

Steps (1) to (3) and (5) prove a true theorem once (4) is replaced by a hypothesis: if $H \cap K = \lbrace e \rbrace$ then $H$ and $K$ commute elementwise. For Sylow subgroups for different primes the intersection is trivial by Lagrange's theorem, which is how part 1 of [[grp.nilpotent.direct-product-of-sylows]] goes.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** [[grp.products.normal-trivial-intersection-commute]] is the correct statement; the same commutator lands in $H \cap K$ in [[grp.sylow.order-pq]], and in [[grp.nilpotent.commutator-subgroup-basics]] the subgroup $[H, K]$ is shown to lie in $H \cap K$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $G$ be a finite group in which every maximal subgroup is normal. The lines below, put in the right order, prove that every Sylow subgroup of $G$ is normal. One line does not belong. Give the order and name the line that does not belong.

- **A.** Then $m^{-1} g$ normalises $P$, so $m^{-1} g \in N_G(P) \le M$, and $g = m (m^{-1} g) \in M$.
- **B.** Let $P$ be a Sylow $p$-subgroup of $G$, and suppose that $N_G(P) \ne G$.
- **C.** Since $M$ is normal in $G$, $P$ is normal in $M$.
- **D.** By the conjugacy of the Sylow $p$-subgroups of $M$, there is $m \in M$ with $g P g^{-1} = m P m^{-1}$.
- **E.** Since $G$ is finite, there is a maximal subgroup $M$ of $G$ containing $N_G(P)$, and by hypothesis $M$ is normal in $G$.
- **F.** So every element of $G$ lies in $M$, that is $G = M$, which contradicts the choice of $M$; hence $N_G(P) = G$ and $P$ is normal.
- **G.** Since $P \le N_G(P) \le M$ and $|P|$ is the largest power of $p$ dividing $|G|$, $P$ is a Sylow $p$-subgroup of $M$.
- **H.** Let $g \in G$. Since $M$ is normal, $g P g^{-1} \le g M g^{-1} = M$, and $g P g^{-1}$ has the same order as $P$, so by the line before it is a Sylow $p$-subgroup of $M$.

<details>
<summary>Solution</summary>

**Answer.** B, E, G, H, D, A, F. Line C does not belong.

B sets up $P$ and the assumption to be contradicted. E needs that assumption (a maximal subgroup containing $N_G(P)$ exists only because $N_G(P)$ is proper) and introduces $M$. G uses $M$ and the inclusion $N_G(P) \le M$. H uses that $M$ is normal (from E) and the conclusion of G. D conjugates inside $M$, which needs H. A uses the $m$ of D and the inclusion of E. F concludes from A. Line C does not follow from what precedes it: a normal subgroup $M$ need not have its Sylow subgroups normal in it (in $S_4$, the normal subgroup $A_4$ has four Sylow $3$-subgroups). The proof never uses it.

**Techniques.** [[tech.frattini-argument]], [[tech.choose-an-extremal-object]].

**Where else.** Lines G to A are the proof of the Frattini argument, [[grp.sylow.frattini-argument]], and the whole is Proof B, [[grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup]]. The same lines with $M$ replaced by a subgroup containing $N_G(P)$ and $g$ by an element normalising it prove the lemma of Proof A.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.11 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 11.** In $G = C_3 \times D_4$, let $x$ be an element of order $12$, and write $x = yz$ with $y \in C_3 \times \lbrace e \rbrace$ and $z \in \lbrace e \rbrace \times D_4$. Supply the missing integer.

> Since $|x| = \mathrm{lcm}(|y|, |z|) = 12$, $|y| = 3$ and $|z| = 4$. Since $y$ and $z$ commute, $x^u = y^u z^u$ for every integer $u$. Taking $u = \underline{\qquad}$ gives $y^u = e$ and $z^u = z$, so $z = x^u$ is a power of $x$.

<details>
<summary>Solution</summary>

**Answer.** $u = 9$; a marker accepts any integer $u$ with $u \equiv 9$ modulo $12$, and no other.

$u$ must be a multiple of $3 = |y|$, so that $y^u = e$, and must be $1$ modulo $4 = |z|$, so that $z^u = z$. Modulo $12$ the only such residue is $9$: the multiples of $3$ below $12$ are $0, 3, 6, 9$, which are $0, 3, 2, 1$ modulo $4$. With $u = 9$: $y^9 = (y^3)^3 = e$ and $z^9 = (z^4)^2 z = z$. A systematic way to find $u$: $1 = 1 \cdot 4 - 1 \cdot 3$, and $u = -3$ is a multiple of $3$ that is $1$ modulo $4$; $-3 \equiv 9$ modulo $12$.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** Part 1 of [[grp.nilpotent.subgroups-split-over-primes.proof-primary-components-of-each-element]] makes this choice in general; the same exponent splits an element in [[grp.foundations.coprime-factorisation]] and in [[grp.products.crt]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** (a) Let $H$ and $K$ be normal nilpotent subgroups of a finite group $G$ with $\gcd(|H|, |K|) = 1$. Prove that $HK$ is a normal nilpotent subgroup of $G$ isomorphic to $H \times K$.

(b) Let $N$ and $M$ be normal subgroups of a group $G$ (finite or not) such that $G/N$ and $G/M$ are nilpotent. Prove that $G/(N \cap M)$ is nilpotent.

<details>
<summary>Solution</summary>

(a) The order of $H \cap K$ divides $|H|$ and $|K|$, which are coprime, so $H \cap K = \lbrace e \rbrace$. $HK$ is a normal subgroup, as a product of normal subgroups. $H$ and $K$ are normal in $HK$, meet in $e$ and multiply to $HK$, so $HK$ is their internal direct product and the multiplication map $H \times K \to HK$ is an isomorphism ([[grp.products.internal-direct-product]]). A direct product of two nilpotent groups is nilpotent ([[grp.nilpotent.closure-properties]], part 3), so $HK$ is nilpotent.

(b) Let $\varphi : G \to G/N \times G/M$, $\varphi(g) = (gN, gM)$. It is a homomorphism, since each coordinate is, and its kernel is the set of $g$ with $g \in N$ and $g \in M$, that is $N \cap M$. By the first isomorphism theorem, $G/(N \cap M)$ is isomorphic to the image of $\varphi$, a subgroup of $G/N \times G/M$. The product is nilpotent (part 3 of the closure theorem), and so is every subgroup of it (part 1). $\blacksquare$

The coprimality in (a) is not needed for the conclusion that $HK$ is nilpotent ([[grp.nilpotent.fitting-theorem]]), only for $HK \cong H \times K$.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], [[tech.recognise-a-product-from-inside]] in (a); [[tech.map-into-a-product-by-components]] in (b).

**Where else.** Part (a) for Sylow subgroups is [[grp.nilpotent.direct-product-of-sylows]]. Part (b) shows that a finite group has a smallest normal subgroup with nilpotent quotient, the intersection of all of them; the same map into a product is used for solvable quotients in [[grp.solvable.closure-properties]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a finite group. (a) Suppose $G/Z(G)$ is nilpotent. Prove that every Sylow subgroup of $G$ is normal in $G$, and deduce that $G$ is nilpotent. (b) Deduce that if $G/Z_i(G)$ is nilpotent for some $i$, then $G$ is nilpotent.

<details>
<summary>Solution</summary>

(a) Write $Z = Z(G)$ and let $P$ be a Sylow $p$-subgroup of $G$. Its image $PZ/Z$ is a Sylow $p$-subgroup of $G/Z$ ([[grp.sylow.sylow-of-quotient]]), and since $G/Z$ is nilpotent, it is normal in $G/Z$ ([[grp.nilpotent.finite-characterisation]], (a) $\Rightarrow$ (e)). Its full preimage $PZ$ is then normal in $G$ ([[grp.homs.correspondence]]). Now $P$ is normal in $PZ$: an element $xz$ of $PZ$, with $x \in P$ and $z \in Z$, conjugates $P$ by $x$ and then by the central $z$, and both fix $P$. And $P$ is a Sylow $p$-subgroup of $PZ$, being a Sylow $p$-subgroup of $G$ contained in it. So $P$ is the only Sylow $p$-subgroup of $PZ$. For $g \in G$, $g P g^{-1} \le g (PZ) g^{-1} = PZ$ is a Sylow $p$-subgroup of $PZ$, so $g P g^{-1} = P$. So $P \trianglelefteq G$, every Sylow subgroup of $G$ is normal, and $G$ is nilpotent by condition (e).

(b) Induction on $i$. For $i = 0$, $G/Z_0 = G/\lbrace e \rbrace \cong G$. For $i \ge 1$, the group $\bar G = G/Z_{i-1}$ has centre $Z_i/Z_{i-1}$ by the definition of the upper central series, and $\bar G / Z(\bar G) \cong G/Z_i$ by the third isomorphism theorem ([[grp.homs.third-isomorphism]]). This is nilpotent, so $\bar G = G/Z_{i-1}$ is nilpotent by (a), and by the induction hypothesis $G$ is nilpotent. $\blacksquare$

The conclusions that $G$ is nilpotent, in (a) and in (b), hold for infinite groups as well ([[grp.nilpotent.central-quotient-criterion]]), with a proof through the upper central series; part (a) asks for a second proof, through Sylow subgroups, for finite groups. A proof of the last clause of (a) through the lower central series is also short: if $\gamma_{c+1}(G/Z) = 1$ then $\gamma_{c+1}(G) \le Z$, so $\gamma_{c+2}(G) = [\gamma_{c+1}(G), G] \le [Z, G] = \lbrace e \rbrace$; a marker accepts it for that clause, but not for the claim about Sylow subgroups, which it does not prove.

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], [[tech.lift-from-a-quotient]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** The same pattern, normal in a quotient, pulled back, then down to the unique Sylow subgroup of the preimage, proves [[grp.sylow.normal-sylow-of-normal-subgroup]]; with $\Phi(G)$ in place of $Z(G)$ it is the heart of [[grp.nilpotent.nilpotent-modulo-frattini]], where the Frattini argument replaces centrality.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.14 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 14.** True or false?

(a) A finite nilpotent group all of whose Sylow subgroups are cyclic is cyclic.

(b) A finite nilpotent group all of whose Sylow subgroups are abelian is abelian.

(c) A finite group all of whose Sylow subgroups are cyclic is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) $G \cong P_1 \times \cdots \times P_k$ with $P_i$ cyclic of order $p_i^{a_i}$. If $x_i$ generates $P_i$, the element $x = x_1 \cdots x_k$ has order $p_1^{a_1} \cdots p_k^{a_k} = |G|$ by part 1 of [[grp.nilpotent.subgroups-split-over-primes]], so it generates $G$.

(b) Two elements $x = x_1 \cdots x_k$ and $y = y_1 \cdots y_k$ multiply coordinatewise, and $x_i y_i = y_i x_i$ in the abelian $P_i$, so $xy = yx$. (Or: $G' = P_1' \times \cdots \times P_k' = \lbrace e \rbrace$ by part 4.)

(c) $S_3$: its Sylow subgroups have orders $2$ and $3$, so are cyclic, and $S_3$ is not abelian.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** Part (a) is the statement that $C_{n_1} \times \cdots \times C_{n_k}$ is cyclic for pairwise coprime $n_i$ ([[grp.products.product-of-cyclics-cyclic-iff]]); finite groups all of whose Sylow subgroups are cyclic are described in [[grp.extensions.all-sylow-cyclic]], and (c) is the false neighbour [[grp.nilpotent.false-cyclic-sylows-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $G = D_8 \times H$, where $D_8$ is the dihedral group of order $16$ and $H$ is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$, of order $27$. Find the orders of the terms of the lower central series of $G$, its nilpotency class and its derived length.

<details>
<summary>Solution</summary>

**Answer.** $|\gamma_1| = 432$, $|\gamma_2| = 12$, $|\gamma_3| = 2$, $|\gamma_4| = 1$. Class $3$, derived length $2$.

$G$ is the product of its Sylow $2$-subgroup $D_8$ and its Sylow $3$-subgroup $H$, so by part 4 of [[grp.nilpotent.subgroups-split-over-primes]] $\gamma_j(G) = \gamma_j(D_8) \times \gamma_j(H)$. In $D_8 = \langle r, s \rangle$ with $r$ of order $8$, $\gamma_2 = \langle r^2 \rangle$ of order $4$, $\gamma_3 = \langle r^4 \rangle$ of order $2$ and $\gamma_4 = \lbrace e \rbrace$, so $D_8$ has class $3$ ([[grp.nilpotent.dihedral-nilpotent]]). In $H$, the commutator of two unitriangular matrices has zero entries just above the diagonal, so $\gamma_2(H)$ lies in the subgroup of matrices that differ from the identity only in the corner entry, of order $3$; it equals it, since $H$ is not abelian; and that subgroup is central, so $\gamma_3(H) = \lbrace e \rbrace$ and $H$ has class $2$. So $|\gamma_2(G)| = 4 \cdot 3$, $|\gamma_3(G)| = 2 \cdot 1$, $\gamma_4(G) = \lbrace e \rbrace$, and the class is $3 = \max(3, 2)$.

The derived series splits in the same way, since $(A \times B)' = A' \times B'$. $D_8' = \langle r^2 \rangle$ and $H' = \gamma_2(H)$ are abelian and non-trivial, so both factors have derived length $2$, and so does $G$: $G' = \langle r^2 \rangle \times \gamma_2(H)$ is abelian and non-trivial.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** That class and derived length of a finite nilpotent group are the largest among its Sylow subgroups is part 4 of [[grp.nilpotent.subgroups-split-over-primes]] and [[grp.nilpotent.eg-product-of-classes]]; that the two numbers need not agree is [[grp.nilpotent.false-class-equals-derived-length]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** A finite group is *minimal non-nilpotent* if it is not nilpotent but all of its proper subgroups are.

(a) Find minimal non-nilpotent groups among the groups of order at most $24$.

(b) For each one found, record its order, which of its Sylow subgroups are normal, and what the others are.

(c) State a conjecture about the order and the Sylow subgroups of a minimal non-nilpotent group, and test it.

(d) Prove that a minimal non-nilpotent group is not a direct product of two non-trivial groups of coprime orders, and that it has at least one Sylow subgroup that is not normal.

<details>
<summary>Solution</summary>

(a), (b) One line of search: a group that contains $S_3$, or any non-nilpotent proper subgroup, is not minimal; so look at groups whose small subgroups are all nilpotent. Going through the non-nilpotent groups of each order:

| order | group | normal Sylow subgroup | the other Sylow subgroup |
|---|---|---|---|
| $6$ | $S_3$ | $C_3$ | $C_2$, three of them |
| $10$ | $D_5$ | $C_5$ | $C_2$, five of them |
| $12$ | $A_4$ | $V_4$ | $C_3$, four of them |
| $12$ | $\mathrm{Dic}_3$ | $C_3$ | $C_4$, three of them |
| $14$ | $D_7$ | $C_7$ | $C_2$, seven of them |
| $20$ | $\mathrm{Dic}_5$ | $C_5$ | $C_4$, five of them |
| $21$ | $C_7 \rtimes C_3$ | $C_7$ | $C_3$, seven of them |
| $22$ | $D_{11}$ | $C_{11}$ | $C_2$, eleven of them |
| $24$ | $SL_2(\mathbb{F}_3)$ | $Q_8$ | $C_3$, four of them |
| $24$ | $C_3 \rtimes C_8$ | $C_3$ | $C_8$, three of them |

Here $C_7 \rtimes C_3$ is $C_7$ with a generator of $C_3$ acting by $x \mapsto x^2$ (the only other non-trivial action, $x \mapsto x^4$, is the same one for the other generator of $C_3$, so it gives an isomorphic group), and $C_3 \rtimes C_8$ is $C_3$ with a generator of $C_8$ acting by inversion, so that the subgroup of order $4$ of $C_8$ is the kernel of the action (and inversion is the only non-trivial automorphism of $C_3$, so there is only one such group). In each, every proper subgroup is nilpotent; the script checks this for all ten by listing their subgroups. For example in $\mathrm{Dic}_3$ the proper subgroups are $\lbrace e \rbrace$, $\langle b^2 \rangle$, $\langle a \rangle$, the three cyclic groups of order $4$ and $\langle a, b^2 \rangle \cong C_6$. Many non-nilpotent groups are not minimal: $D_6$, $D_9$, $C_3 \times S_3$, $D_{10}$, $F_{20}$, $S_4$, $C_2 \times A_4$ each contain a copy of $S_3$, $D_5$ or $A_4$. Checking that the ten are *all* of them needs the list of groups of each order up to $24$, which this solution takes as known.

(c) *Conjecture.* The order of a minimal non-nilpotent group has exactly two prime divisors; exactly one Sylow subgroup is normal; and the other Sylow subgroup is cyclic. All ten groups fit. This is Schmidt's theorem ([[grp.nilpotent.schmidt-minimal-non-nilpotent]]); its proof uses a minimal counterexample and is beyond this lesson.

(d) If $G = A \times B$ with $A$ and $B$ non-trivial, both are proper subgroups (identified with $A \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times B$), so both are nilpotent, and so is their product ([[grp.nilpotent.closure-properties]]); the coprimality is not even needed. If every Sylow subgroup of $G$ were normal, $G$ would be nilpotent by [[grp.nilpotent.finite-characterisation]]. So at least one Sylow subgroup is not normal. $\blacksquare$

A reader might also find: every proper quotient of a minimal non-nilpotent group is nilpotent or minimal non-nilpotent; and in each of the ten, the non-normal Sylow subgroup $Q$ has its subgroup of index $q$ central (for $\mathrm{Dic}_3$, $\langle b^2 \rangle$; for $C_3 \rtimes C_8$, the subgroup of order $4$).

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.tabulate-and-guess]].

**Where else.** Minimal counterexamples are the tool of [[grp.solvable.burnside-paqb]] and [[grp.solvable.schur-zassenhaus]]; the groups found here are the smallest witnesses for [[grp.nilpotent.false-proper-subgroups-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $G$ be a finite group such that for every prime $p$ dividing $|G|$ there is a normal subgroup $K_p$ of $G$ whose order is prime to $p$ and whose index is a power of $p$. Prove that $G$ is nilpotent. Show also that $K_p$ is then the set of $p'$-elements of $G$.

<details>
<summary>Solution</summary>

Let $\pi$ be the set of primes dividing $|G|$. Since $|K_p|$ is prime to $p$ and $[G : K_p]$ is a power of $p$, $[G : K_p] = |G|_p$ and $|K_p| = |G| / |G|_p$.

Fix $q \in \pi$ and let $I = \bigcap_{p \in \pi,\ p \ne q} K_p$ (with $I = G$ if $\pi = \lbrace q \rbrace$). It is normal, as an intersection of normal subgroups. The index of an intersection of two subgroups is at most the product of their indices ([[grp.cosets.poincare]]); applied repeatedly,

$$[G : I] \le \prod_{p \ne q} [G : K_p] = \prod_{p \ne q} |G|_p = \frac{|G|}{|G|_q}, \qquad \text{so} \qquad |I| \ge |G|_q .$$

For each $p \ne q$ in $\pi$, $|I|$ divides $|K_p|$, which is prime to $p$. So no prime of $\pi$ other than $q$ divides $|I|$; as $|I|$ divides $|G|$, it is a power of $q$ dividing $|G|$, so $|I| \le |G|_q$. Hence $|I| = |G|_q$, and $I$ is a normal Sylow $q$-subgroup. This holds for every $q$, so $G$ is nilpotent by [[grp.nilpotent.finite-characterisation]].

For the last sentence: every element of $K_p$ has order dividing $|K_p|$, so is a $p'$-element. Conversely, if $x$ is a $p'$-element, the order of $x K_p$ in $G/K_p$ divides $|x|$, which is prime to $p$, and divides $|G/K_p|$, a power of $p$; so $x K_p = K_p$ and $x \in K_p$. So $K_p = G_{p'}$, and the first part also follows from [[grp.nilpotent.p-nilpotent-for-all-p]], (ii) $\Rightarrow$ (i). $\blacksquare$

Conversely a finite nilpotent group has such subgroups: $K_p = G_{p'}$, the product of the Sylow subgroups for the other primes. So a finite group is nilpotent exactly when it has, for every prime $p$, a normal $p$-complement, and exactly when it has, for every prime $p$, a normal Sylow $p$-subgroup.

**Techniques.** [[tech.bound-the-index-of-an-intersection]], [[tech.squeeze-by-coprime-divisibility]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The index bound itself is [[grp.cosets.poincare]], and with coprime indices it becomes an equality, as in [[grp.products.crt]]; normal $p$-complements are the subject of [[grp.extensions.burnside-normal-complement]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.18 form=compute marking=rule level=2 check=attacked -->
**Exercise 18.** How many nilpotent groups are there, up to isomorphism, of order $24$, of order $72$, of order $200$ and of order $500$? List those of order $72$.

<details>
<summary>Solution</summary>

**Answer.** $5$, $10$, $10$ and $10$.

*The count.* Let $n = p_1^{a_1} \cdots p_k^{a_k}$. A nilpotent group of order $n$ is isomorphic to $P_1 \times \cdots \times P_k$ with $|P_i| = p_i^{a_i}$, and every such product is nilpotent of order $n$ ([[grp.nilpotent.finite-characterisation]]). Two such products $\prod P_i$ and $\prod P_i'$ are isomorphic exactly when $P_i \cong P_i'$ for every $i$: an isomorphism of the products carries the only Sylow $p_i$-subgroup of one onto the only Sylow $p_i$-subgroup of the other, since it preserves orders of subgroups; and isomorphisms of the factors combine into one of the products. So the number of nilpotent groups of order $n$ is the product, over $i$, of the number of groups of order $p_i^{a_i}$.

For every prime $p$ there is $1$ group of order $p$, there are $2$ of order $p^2$ ($C_{p^2}$ and $C_p \times C_p$, [[grp.pgroups.order-p-squared-classification]]) and $5$ of order $p^3$ (three abelian and two non-abelian, [[grp.pgroups.order-p-cubed]]; for $p = 2$ they are $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$, $Q_8$). So:

- $24 = 2^3 \cdot 3$: $5 \times 1 = 5$;
- $72 = 2^3 \cdot 3^2$: $5 \times 2 = 10$;
- $200 = 2^3 \cdot 5^2$: $5 \times 2 = 10$;
- $500 = 2^2 \cdot 5^3$: $2 \times 5 = 10$.

The ten of order $72$ are $A \times B$ with $A$ one of $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$, $Q_8$ and $B$ one of $C_9$, $C_3 \times C_3$.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** For abelian groups the same reduction to prime powers is [[grp.abelian.primary-decomposition]] followed by [[grp.abelian.finite-structure]]; for the next prime power the count of groups of order $16$ is [[grp.pgroups.order-16-list]], which gives $14 \times 2 = 28$ nilpotent groups of order $144$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.finite-characterisation.19 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 19.** Find a group of order $24$ that has no subgroup of order $12$. A marker accepts any group of order $24$ that has no subgroup of order $12$, and checks this for the group given; the expected answer is a group of $2 \times 2$ matrices.

<details>
<summary>Solution</summary>

**Answer.** $SL_2(\mathbb{F}_3)$, the $2 \times 2$ matrices of determinant $1$ over the field with three elements, or any group isomorphic to it. No proof is asked for; the argument below is what the marker's check amounts to for this group.

It has order $24$: $GL_2(\mathbb{F}_3)$ has $(9 - 1)(9 - 3) = 48$ elements (a first column that is non-zero, then a second column off the line of the first), and the determinant maps it onto the two non-zero elements of $\mathbb{F}_3$ with kernel $SL_2(\mathbb{F}_3)$.

Its elements of order $3$: the matrices $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $v = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ have order $3$ and generate different subgroups of order $3$, which are Sylow $3$-subgroups. Their number is $1$ or $4$ (it divides $8$ and is $1$ modulo $3$), so it is $4$, and there are $4 \times 2 = 8$ elements of order $3$. The matrix $w = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ has $w^2 = -I$.

Suppose $H$ is a subgroup of order $12$. It has index $2$, so it is normal and $G/H$ has order $2$; hence $g^2 \in H$ for every $g$. So $-I = w^2 \in H$. Each element $x$ of order $3$ satisfies $x = (x^2)^2$, so $x \in H$. Then $-x \in H$ too, and $-x$ is not of order $3$, since $(-x)^3 = -x^3 = -I$; and $-x \ne \pm I$. So $H$ contains $I$, $-I$, the $8$ elements of order $3$ and the $8$ elements $-x$: $18$ distinct elements, more than $12$. So there is no such $H$.

A remark, not part of the answer: no nilpotent group of order $24$ would do, since by part 1 of [[grp.nilpotent.converse-of-lagrange]] a nilpotent group of order $24$ has a normal subgroup of order $12$. So $SL_2(\mathbb{F}_3)$ is not nilpotent, although its $2$-elements, $\pm I$ and the six elements of order $4$, form a subgroup isomorphic to $Q_8$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The same squaring argument shows that $A_4$ has no subgroup of order $6$ ([[grp.nilpotent.eg-a4-has-no-subgroup-of-order-6]]); the group itself is [[grp.zoo.sl2-f3]], and it is one of the minimal non-nilpotent groups of Exercise 16.

</details>

## Techniques in this lesson

**[[tech.choose-an-extremal-object]]: take a largest proper subgroup containing $N_G(P)$.** In a finite group, a proper subgroup of largest order among those containing a given proper subgroup is maximal, so a hypothesis about maximal subgroups can be brought to bear. Used here in Step 4 of Proof A, in Proof B and in Exercise 10. Where else: [[x.grp.nilpotent.normaliser-condition.15]]; [[grp.foundations.finitely-generated-has-maximal]], where Zorn's lemma or finiteness supplies the extremal object.

**[[tech.frattini-argument]]: correct an element of $G$ by one of a normal subgroup.** If a normal subgroup $M$ contains a Sylow subgroup $P$, every conjugate of $P$ is already a conjugate under $M$, so $G = M N_G(P)$. Used in Proof B and in Exercise 10; the comparison after Proof B notes that the lemma of Step 4 of Proof A could also be obtained from it, applied to $H \trianglelefteq N_G(H)$, though Step 4 proves the lemma directly by conjugacy. Where else: [[grp.sylow.frattini-argument]]; [[grp.nilpotent.frattini-nilpotent]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: the commutator of elements of two normal subgroups lies in both.** Used in part 1 of the proof of [[grp.nilpotent.direct-product-of-sylows]] (and through it in Step 7 of Proof A) and in Exercise 9, where the trap catches a commutator in $H \cap K$ and the flaw is to forget that the intersection must be trivial. Where else: [[grp.products.normal-trivial-intersection-commute]]; [[grp.sylow.order-pq]].

**[[tech.squeeze-by-coprime-divisibility]]: an intersection whose order divides two coprime numbers is trivial.** Used in the proof of [[grp.nilpotent.direct-product-of-sylows]], in Step 8 of Proof A, and in Exercises 3, 4, 12 and 17. Where else: [[grp.products.crt]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion or an injection, and let the count finish.** Used in the proof of [[grp.nilpotent.direct-product-of-sylows]] (an injective map between sets of the same size), in Step 8 of Proof A ($Q_k$ has order $|G|$) and in Exercise 17 ($|I| \ge |G|_q$ and $|I| \le |G|_q$). Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.recognise-a-product-from-inside]]: find normal subgroups meeting only in $e$ that multiply to the group.** Used in the proof of [[grp.nilpotent.direct-product-of-sylows]] and in Exercises 3 and 12. Where else: [[grp.products.internal-direct-product]]; [[grp.abelian.primary-decomposition]].

**[[tech.bezout-on-exponents]]: a component of coprime order is a power of the element.** Used in part 1 of the proof of [[grp.nilpotent.subgroups-split-over-primes]], on which parts 2 and 3 rest, and in Exercise 11. Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]].

**[[tech.compute-order-as-lcm]]: the order of a product of commuting elements whose powers meet only in $e$ is the least common multiple.** Used in Exercises 2 and 4 (and, through the order of a tuple, in Step 7 of Proof A). Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.permutations.order-from-cycle-type]].

**[[tech.argue-one-prime-at-a-time]]: split a finite nilpotent group into its Sylow subgroups, work in each, reassemble.** Used in the proof of [[grp.nilpotent.converse-of-lagrange]] and in Exercises 8, 14, 15 and 18. Where else: [[grp.abelian.primary-decomposition]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.show-normal-by-uniqueness]]: a Sylow subgroup that is the only one of its order is normal.** Used in the proof of [[grp.nilpotent.p-nilpotent-for-all-p]] and in Exercise 7. Where else: [[grp.sylow.normal-iff-unique]]; [[grp.sylow.order-pq]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]]: intersect a Sylow subgroup with a normal subgroup, or push it into a quotient.** Used in Exercise 7 (down a subnormal chain) and Exercise 13 (into $G/Z(G)$ and back). Where else: [[grp.sylow.frattini-argument]]; [[grp.solvable.hall-existence]].

**[[tech.pass-through-a-characteristic-subgroup]]: the only Sylow $p$-subgroup of a normal subgroup is normal in the whole group.** Used in Exercise 13 ($P$ in $PZ$) and Exercise 8 (automorphisms preserve the set of $p$-elements). Where else: [[grp.homs.characteristic-subgroup]]; [[grp.sylow.normal-sylow-of-normal-subgroup]].

**[[tech.pass-to-quotient-by-centre]] and [[tech.commutator-map-is-a-homomorphism]]: induct through $G/Z(G)$, then compute with a central commutator.** Both are used in Proof B of [[grp.nilpotent.coprime-orders-commute]]: the induction makes $[x, y]$ central, and then $[x, y^j]$ and $[x^j, y]$ are powers of $[x, y]$. Where else: [[grp.nilpotent.central-quotient-criterion]]; [[grp.nilpotent.grun-lemma]].

**[[tech.map-into-a-product-by-components]]: embed $G/(N \cap M)$ in $G/N \times G/M$.** Used in Exercise 12(b) and, with $k$ components, in part 3 of the proof of [[grp.nilpotent.subgroups-split-over-primes]]. Where else: [[grp.products.crt]]; [[grp.solvable.closure-properties]].

**[[tech.bound-the-index-of-an-intersection]].** Used in Exercise 17. Where else: [[grp.cosets.poincare]].

**[[tech.lift-from-a-quotient]].** Used in Exercise 13, where a normal subgroup of $G/Z(G)$ is pulled back to $PZ$. Where else: [[grp.homs.correspondence]].

**[[tech.count-elements-by-order]].** Used in Exercises 2 and 19. Where else: [[grp.foundations.totient-sum]]; [[grp.sylow.order-p2q]].

**[[tech.search-the-small-groups-first]] and [[tech.tabulate-and-guess]].** The first is used in Exercises 1, 5 and 16 and in choosing the witnesses of the false statements; the second in Exercise 16, where a table of the ten groups suggests Schmidt's theorem. Where else: [[grp.zoo.counterexamples]].

Exercise 6 uses none of these techniques, and says so in its solution, with what it uses instead.

## Connections

- **What the theorem uses.** From [[lesson.grp.nilpotent.normaliser-condition]], that nilpotent groups satisfy (b), (c) and (d); from the Sylow cluster, existence, conjugacy and the Frattini argument ([[grp.sylow.existence]], [[grp.sylow.conjugacy]], [[grp.sylow.frattini-argument]]); from [[lesson.grp.nilpotent.p-groups-nilpotent]], that finite $p$-groups are nilpotent; and from the products cluster, recognition of internal direct products ([[grp.products.internal-product-of-many]]).
- **Where these proofs use conjugacy.** Proofs A and B obtain (e) from (d) by the same idea, conjugacy of Sylow subgroups inside a normal maximal subgroup, and this is the only place where they use conjugacy. From (b) or (c) the step can be made with only the fact that $P$ is the unique Sylow subgroup of $N_G(P)$ (the comparison after Proof B). Whether a proof of (d) $\Rightarrow$ (e) without conjugacy exists is not settled in this lesson.
- **What it generalises.** For finite abelian groups, (f) is the primary decomposition ([[grp.abelian.primary-decomposition]]) and part 1 of [[grp.nilpotent.converse-of-lagrange]] is [[grp.abelian.converse-of-lagrange]].
- **The same statement elsewhere.** [[grp.nilpotent.direct-product-of-sylows]] is the theorem [[grp.sylow.all-sylow-normal]] planned in the Sylow cluster. The splitting of subgroups over coprime factors is the idea of [[grp.products.aut-of-coprime-product]].
- **What uses it.** The Frattini subgroup lessons ([[grp.nilpotent.frattini-nilpotent]], [[grp.nilpotent.wielandt-derived-in-frattini]]) and the Fitting subgroup ([[grp.nilpotent.fitting-as-product-of-p-cores]]) reduce to Sylow subgroups through this theorem; Schmidt's theorem on minimal non-nilpotent groups ([[grp.nilpotent.schmidt-minimal-non-nilpotent]]) and the two-generator criterion ([[grp.nilpotent.two-generator-criterion]]) start from (e) and (g).
- **What it is easily confused with.** One normal Sylow subgroup is not enough ([[grp.nilpotent.false-one-normal-sylow]]); subgroups of every order are not enough ([[grp.nilpotent.false-converse-of-lagrange-implies-nilpotent]]); prime index of maximal subgroups is not enough ([[grp.nilpotent.false-prime-index-maximal-subgroups]]); cyclic or abelian Sylow subgroups are not enough ([[grp.nilpotent.false-cyclic-sylows-nilpotent]]); commuting for one pair of primes is not enough ([[grp.nilpotent.false-commuting-for-one-pair-of-primes]]). Elements of coprime orders need not commute in general ([[grp.foundations.false-coprime-orders-without-commuting]]); in a finite group, nilpotency is exactly the condition that they do.
- **What fails for infinite groups.** The converses: [[grp.nilpotent.false-normaliser-condition-implies-nilpotent]] for (b) and (d), and [[grp.nilpotent.false-coprime-commuting-in-infinite-groups]] for (g), both proved in this library; for (c), the group of Heineken and Mohamed (1968), with trivial centre and every subgroup subnormal, which is cited and not proved here. No connection outside group theory was looked for.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the lesson, read the whole of it: all 46 units, the front matter, the preamble, the Techniques and Connections sections and this record. It re-derived every proof and solution and recomputed the finite claims by brute force in its own scripts. It raised 18 objections: 1 error, 1 gap, 6 unclear, 10 nits. All 18 were answered, 17 by a change to the lesson and one (objection 17) by stating the rule it asked for, with no change of mark; none is open, and no unit is disputed. Every unit is now marked `attacked`.

1. `grp.nilpotent.finite-characterisation` and the Connections bullet on infinite groups, gap. "None of the converses holds for infinite groups" was supported for (b), (d) and (g) only; the witness for (b) and (d) does not satisfy (c). *Fixed:* the commentary now says that the library gives witnesses for (b), (d) and (g), and for (c) cites, without proof, the group of Heineken and Mohamed (1968), which has trivial centre and every subgroup subnormal; it says that the witness for (b) and (d) does not serve for (c). The Connections bullet says the same.
2. `grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup`, error. The comparison said that $G = M N_G(P)$ holds for every normal subgroup $M$; it needs $P \le M$ (in $S_3$ with $M = \lbrace e \rbrace$ and $P = \langle (1\,2) \rangle$ it fails). *Fixed:* "for every normal subgroup $M$ that contains $P$ (so that $P$ is a Sylow subgroup of $M$), whether or not $M$ contains $N_G(P)$".
3. `grp.nilpotent.pair-c3-x-d4-and-s4`, unclear. The closing sentence listed "the $2$-elements (and the $p$-elements for every $p$) forming a subgroup" among the equivalent conditions, which reads as if the prime $2$ alone sufficed; in $SL_2(\mathbb{F}_3)$ and $C_2 \times A_4$ the $2$-elements form a subgroup and the group is not nilpotent. *Fixed:* the condition is now "the $p$-elements forming a subgroup for every prime $p$", followed by the $SL_2(\mathbb{F}_3)$ example; the script asserts that its $2$-elements form a non-abelian subgroup of order $8$ with the element orders of $Q_8$, and that it is not nilpotent.
4. `grp.nilpotent.eg-p-elements-in-a4-and-s4`, unclear. "$A_4$ passes at the prime $3$ and fails at the prime $2$" is true for $G_{p'}$ and false for $G_p$. *Fixed:* the bullet now says which of the two sets is a subgroup at each prime, and that $A_4$ fails (ii) at $2$ and (iii) at $3$.
5. `x.grp.nilpotent.finite-characterisation.19`, unclear. A rule-marked exercise made acceptance depend on a proof, and also asked for an explanation about nilpotent groups. *Fixed:* the statement now asks only for the group; a marker accepts any group of order $24$ with no subgroup of order $12$ and checks that property, and the answer is $SL_2(\mathbb{F}_3)$ or any group isomorphic to it. The argument stays in the solution as what the check amounts to, and the nilpotent part became a remark in the solution.
6. `x.grp.nilpotent.finite-characterisation.05`, unclear. "Given with a check of both properties" asked for a verification in a rule-marked exercise. *Fixed:* a marker accepts any finite group with both properties and checks them; the answer line names $\mathrm{Dic}_3$ or any group isomorphic to it.
7. `x.grp.nilpotent.finite-characterisation.09`, unclear. The exercise had many correct groups and an open "why", and did not say what a marker accepts. *Fixed:* the statement asks for the step, what is wrong with it, and a group with normal $H$, $K$ and non-commuting $h \in H$, $k \in K$; the solution says that any reason stating that $H \cap K$ need not be trivial is accepted, and any such group, checked by the marker (for instance any non-abelian group with $H = K = G$, such as $S_3$); the script asserts the $S_3$ instance too.
8. `x.grp.nilpotent.finite-characterisation.13`, nit. The statement prescribed the method. *Fixed:* part (a) now asks to prove that every Sylow subgroup is normal and to deduce nilpotency, which states a conclusion and names no technique; the solution adds the short proof of nilpotency through the lower central series and says that it does not prove the claim about Sylow subgroups.
9. `x.grp.nilpotent.finite-characterisation.11`, nit. A rule-marked fill-step also asked for a reason without saying what is accepted. *Fixed:* the statement now asks only for the integer, whose accepted values the answer states.
10. `x.grp.nilpotent.finite-characterisation.01`, nit. Accepted forms of the decompositions were not stated, and $V_4$ was used. *Fixed:* the answer writes $C_2 \times C_2$ and says that any direct product of groups of prime-power order isomorphic to the group, with factors in any order or split further, is accepted.
11. `grp.nilpotent.pair-c3-x-d4-and-s4`, nit. "An element of order $2$, $4$ or $8$": $C_3 \times D_4$ has no element of order $8$. *Fixed:* "of order $2$ or $4$".
12. `grp.nilpotent.eg-four-groups-against-seven-conditions`, nit. The table claimed a witness for each failure of (b) to (g) and had no row for (f). *Fixed:* a row for (f) names, for each group, a prime with no normal Sylow subgroup, and the text explains why that rules out (f); the script asserts the primes and, by trying every choice of Sylow subgroups, that (f) fails.
13. Techniques section, `tech.frattini-argument`, nit. It said the Frattini argument is used in the lemma of Step 4 of Proof A, which is proved directly. *Fixed:* it now says that the comparison notes the lemma could be obtained from it, though Step 4 proves it by conjugacy.
14. `x.grp.nilpotent.finite-characterisation.17`, nit. "The same index bound proves [[grp.cosets.poincare]] itself" was circular. *Fixed:* "The index bound itself is [[grp.cosets.poincare]]".
15. Front matter, nit. The reason for `grp.nilpotent.closure-properties` named Exercise 15, which does not use it, and not Exercise 16(d), which does. *Fixed:* the reason now names Exercises 6, 12 and 16(d), and only the parts they use.
16. Front matter, nit. Uses not covered by any `assumes` reason: the Sylow counting conditions in Exercise 19, $[G : N_G(P)] = n_p$ in the non-example on four groups, and the third isomorphism theorem and the correspondence of normal subgroups in Exercise 13. *Fixed:* `grp.sylow.counting`, `grp.actions.orbit-stabiliser`, `grp.homs.correspondence` and `grp.homs.third-isomorphism` were added with their uses, the reason for `grp.sylow.conjugacy` was extended, and Exercise 13 now cites the two theorems on quotients where it uses them.
17. This record, unclear. Exercises 3, 4, 9 and 14 were marked `script` although some of their answers are general statements no script can check, while Exercises 5 and 16 were refused the mark for unchecked claims. *Answered, marks unchanged:* the rule is now stated below and applied throughout. A *concrete claim* is a claim about named finite groups or a finite list of them (an order, a count, a list, an element identity, or that a finite list is complete); a general statement proved for all groups of some kind is not a concrete claim and is left to the attack. A unit earns `script` when every concrete claim in it is asserted. The unchecked parts of Exercises 3, 4, 9 and 14 are general statements with proofs, so these units keep the mark; Exercises 5 and 16 each contain a concrete claim that the script does not assert (no group of order below $12$ works; the ten groups are all), resting on the classification of small groups, so they do not earn it.
18. `x.grp.nilpotent.finite-characterisation.16`, nit. $C_7 \rtimes C_3$ and $C_3 \rtimes C_8$ were named without their actions. *Fixed:* the solution gives the actions ($x \mapsto x^2$ on $C_7$; inversion on $C_3$ with kernel the subgroup of order $4$ of $C_8$) and says why each non-trivial action gives one group up to isomorphism.

**Attack, round 2 (5 December 2026).** Another agent, given the lesson and the list of units changed after round 1, examined those 13 units, which include the two that had an error or a gap in round 1: [[grp.nilpotent.pair-c3-x-d4-and-s4]], [[grp.nilpotent.finite-characterisation]], [[grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup]] (with the comparison after it), [[grp.nilpotent.eg-four-groups-against-seven-conditions]], [[grp.nilpotent.eg-p-elements-in-a4-and-s4]], and Exercises 1, 5, 9, 11, 13, 16, 17 and 19. It re-derived them and recomputed their finite claims by brute force. It raised 6 objections: 2 errors, 1 gap, 1 unclear, 2 nits. All 6 were fixed by a change to the lesson or the script; none is open, and no unit is disputed. It found no fault in the four-groups non-example, the $A_4$ bullet of the $p$-elements example, Exercises 5, 9, 11, 16 and 17, or Proof B.

- R2.1. `grp.nilpotent.finite-characterisation`, gap. The sentence "the witness for (b) and (d) does not serve for (c), since (c) asks for more than (b)" gave no valid reason: that (c) is stronger than (b) does not show that this group fails (c). *Fixed:* the commentary now proves it. In the locally dihedral $2$-group $A \rtimes \langle t \rangle$, a chain $\langle t \rangle = H_0 \trianglelefteq \cdots \trianglelefteq H_n = G$ would force $n$ successive commutators with $t$ of any element into $\langle t \rangle$, while for $a \in A$ they give $a^{(-2)^n}$, which for $a$ of order $2^{n+1}$ is the element of order $2$ of $\langle a \rangle$, not in $\langle t \rangle$. It also adds the attacker's remark that the Heineken–Mohamed group, satisfying (c), satisfies (b) and (d) too, since Steps 2 and 3 use no finiteness.
- R2.2. `x.grp.nilpotent.finite-characterisation.01`, error. The mark `script` was false: the statement claimed that the two lists of five groups were all the groups of orders $12$ and $20$, which rests on a classification the script does not check, and the decompositions in the answer were not asserted. *Fixed:* the statement now says "here are five groups of order $12$" and "these five groups of order $20$", with no claim of completeness, and the Where-else line says only that the groups of order $12$ are classified elsewhere and that the exercise does not need it. The script now asserts, for each of the four nilpotent groups, that it is the internal direct product of its unique Sylow $2$-subgroup (cyclic of order $4$, or of order $4$ with three commuting involutions) and its unique Sylow subgroup of order $3$ or $5$, and the non-commuting pairs in $A_4$, $D_6$ and $D_{10}$ with $s r^2 s^{-1} = r^{-2}$. Every concrete claim of the unit is now asserted, so it keeps `script`.
- R2.3. `grp.nilpotent.pair-c3-x-d4-and-s4`, error. "They share only the order" was false: both groups have Sylow $2$-subgroups isomorphic to $D_4$ and Sylow $3$-subgroups of order $3$. *Fixed:* the answer now says that they share the order and the Sylow subgroups up to isomorphism (the Sylow $2$-subgroup $\langle (1\,2\,3\,4), (1\,3) \rangle$ of $S_4$ is the $D_4$ of Case 1, since $(1\,3) = r^2 s$), and differ in how these sit inside the group. The script asserts the equality, $(1\,3) = r^2 s$, that the three Sylow $2$-subgroups of $S_4$ are conjugates of it, and that the Sylow $3$-subgroups are cyclic of order $3$.
- R2.4. `grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup` (the comparison after it), unclear. "Condition (d) is weaker than (b) and is the one place where conjugacy is needed" was false as read (for finite groups (d) and (b) are equivalent) and claimed more than was shown. *Fixed:* it now says that (d) is a priori weaker than (b), following from it in one line in every group, and that the step from (d) is the one place where these proofs use conjugacy. The Connections bullet is retitled "Where these proofs use conjugacy" and says that whether a proof of (d) $\Rightarrow$ (e) without conjugacy exists is not settled here.
- R2.5. `x.grp.nilpotent.finite-characterisation.13`, nit. "Both parts hold for infinite groups as well" included the claim about Sylow subgroups of full order, which an infinite group need not have. *Fixed:* "The conclusions that $G$ is nilpotent, in (a) and in (b), hold for infinite groups as well".
- R2.6. `x.grp.nilpotent.finite-characterisation.19`, nit. The solution's claim $|GL_2(\mathbb{F}_3)| = 48$, and the determinant map onto $\mathbb{F}_3^{\times}$ with kernel $SL_2(\mathbb{F}_3)$, were not asserted, so the mark `script` needed them. *Fixed:* the script now asserts both, and that the matrices of determinant $1$ act on the non-zero vectors as exactly the permutation group it uses for $SL_2(\mathbb{F}_3)$; the list below names them.

**Script.** `checks/finite_characterisation.py` builds the groups as permutation groups and asserts:

- for the pair: the order counts of $C_3 \times D_4$, its unique Sylow $2$- and $3$-subgroups and that these are the sets of $2$- and $3$-elements and commute, and that it is nilpotent; for $S_4$, $n_2 = 3$, $n_3 = 4$, that $\langle (1\,2\,3\,4), (1\,3) \rangle$ is the $D_4$ of Case 1 with $(1\,3) = r^2 s$, that the three Sylow $2$-subgroups are its conjugates and the Sylow $3$-subgroups are cyclic of order $3$, the $16$ elements of $2$-power order, trivial centre, and that $(1\,2)(3\,4)$ and $(1\,2\,3)$ do not commute, with the two products $(2\,4\,3)$ and $(1\,3\,4)$; that the $2$-elements of $SL_2(\mathbb{F}_3)$ form a non-abelian subgroup of order $8$ with the element orders of $Q_8$, and that $SL_2(\mathbb{F}_3)$ is not nilpotent;
- for the four nilpotent groups: the numbers of subgroups and of normal subgroups in the table, that every subgroup is the product of its intersections with the two factors, and that $C_{15}$ and $C_4 \times C_9$ are cyclic;
- for $S_3$, $A_4$, $D_6$ and $S_4$: that each fails (b), (c), (d), (e) and (g), checked over all subgroups and all pairs of elements, that each fails (f), checked over every choice of one Sylow subgroup for each prime, the primes with no normal Sylow subgroup in the row for (f), and every witness named in the table, with the normalisers, maximality, non-subnormality and Sylow counts;
- the sets $G_p$ and $G_{p'}$ in $A_4$, $S_4$ and $C_3 \times D_4$;
- that $C_9 \times D_4$ has a normal subgroup of each of the twelve orders, and that the twelve products named are normal; that $A_4$ has subgroups of orders $1, 2, 3, 4, 12$ only and eight elements of order $3$;
- the witnesses of the false statements on finite groups: $S_3$ ($n_3 = 1$, $n_2 = 3$, the $2'$-elements, the commutator $[(1\,2), (1\,2\,3)] = (1\,3\,2)$, subgroup orders, maximal subgroups and their indices, cyclic Sylow subgroups), $S_4$ (subgroups of every order dividing $24$), $A_4$ (abelian Sylow subgroups), $C_2 \times C_2$ (the diagonal, five subgroups), $S_3 \times C_5$ (commuting for the pairs $2, 5$ and $3, 5$, not for $2, 3$);
- the answers to Exercises 1 (nilpotency of the ten groups of orders $12$ and $20$; for each of the four nilpotent ones, that it is the internal direct product of its unique Sylow $2$-subgroup, cyclic of order $4$ or a product of two subgroups of order $2$, and its unique Sylow subgroup of order $3$ or $5$; and the non-commuting pairs named in $A_4$, $D_6$, $\mathrm{Dic}_3$, $D_{10}$, $\mathrm{Dic}_5$ and $F_{20}$), 2, 3 (the witnesses), 4 (the witness in $S_3$), 8, 9 (the witness in $Q_8$, and the $S_3$ instance named as also accepted), 11 (that $x^9$ is the $D_4$-component of every element $x$ of order $12$, and that $9$ is the only residue modulo $12$ that works), 14 (the witness), 15 and 19 (that $GL_2(\mathbb{F}_3)$ has $(9 - 1)(9 - 3) = 48$ elements, that the determinant is multiplicative and maps it onto $\lbrace 1, 2 \rbrace$ with a kernel of $24$ matrices, which act on the non-zero vectors as exactly the permutation group used for $SL_2(\mathbb{F}_3)$; its element orders, the two Sylow $3$-subgroups, $w^2 = -I$, that it has no subgroup of order $12$, and, for the remark, that its $2$-elements form a subgroup with the element orders of $Q_8$ and that it is not nilpotent).

**The rule for the mark `script`.** A concrete claim is a claim about named finite groups or a finite list of them: an order, a count, a list of subgroups or elements, an identity between elements, or that a finite list is complete. A general statement proved for all groups of some kind (for example 3(b), 4(a) and (c), the location of the flaw in 9, and 14(a) and (b)) is not a concrete claim; no script can check it, and it is left to the attack. A unit is marked `script` when every concrete claim in it is asserted by the script, and not otherwise.

The script also asserts instances that do not earn the mark `script` for their units, because a concrete claim in each is not asserted: in Exercise 5, that $\mathrm{Dic}_3$ has the property and that $S_3$, $D_5$, $A_4$ and $D_6$ do not (the claim that no group of order below $12$ works rests on the classification of small groups, which is not checked); in Exercise 16, that the ten groups listed are minimal non-nilpotent with exactly one normal Sylow subgroup and a cyclic other Sylow subgroup, and that seven other groups ($D_6$, $D_9$, $C_3 \times S_3$, $D_{10}$, $F_{20}$, $S_4$, $C_2 \times A_4$) are not minimal (completeness of the list is not checked). Nothing is asserted for Exercise 18, whose counts rest on the classification of the groups of orders $p^2$ and $p^3$, nor for the false statement on the infinite dihedral group. The theorems and proofs are general and no script checks them.
