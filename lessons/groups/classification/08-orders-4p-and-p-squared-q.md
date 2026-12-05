---
id: lesson.grp.classification.orders-4p-and-p-squared-q
title: "Orders 4p and p squared q: orders 18, 20 and 28 in full"
cluster: grp.classification
state: draft
assumes:
  - id: grp.sylow.existence
    reason: Both proofs of the theorem on order 4p take a Sylow 2-subgroup, of order 4; the scheme for order p^2 q takes a Sylow subgroup for each prime.
  - id: grp.sylow.counting
    reason: For p at least 5 the number of subgroups of order p in a group of order 4p divides 4 and is 1 mod p, so it is 1; the example of order 12 read as 4p, the false statement on the larger prime, the examples of orders 45 and 75, and Exercises 2, 7, 9 (step 1), 11, 12, 15 and 17 make the same count for other orders.
  - id: grp.sylow.conjugacy
    reason: The converse half of part 2 of the scheme conjugates one complement onto another; the theorem on invariants of order 4p uses that all Sylow 2-subgroups have one isomorphism type; Exercise 2(b) uses that the subgroups of order 4 of D_14 are conjugate; Exercise 15 uses that the subgroups of order 3 of GL_2(F_5) are conjugate.
  - id: grp.sylow.normal-iff-unique
    reason: In the converse half of part 2 of the scheme, a normal Sylow subgroup is the only Sylow subgroup for its prime, so an isomorphism must carry it onto the normal Sylow subgroup of the other group.
  - id: grp.sylow.order-p2q
    reason: Part 1 of the scheme starts from the normal Sylow subgroup that this theorem provides.
  - id: grp.actions.cauchy
    reason: The proofs on order 18 take an element of order 2; Proof B on order 4p takes an involution in the centraliser of the subgroup of order p; Exercises 2 and 9 take an element of order 2 in a quotient of order 4, and Exercise 16 an involution in a group of order 2p^2.
  - id: grp.cosets.lagrange
    reason: Every proof that two subgroups of coprime orders meet only in e; the order of the image of G in Aut(P) divides both 4 and p - 1 in Proof B on order 4p.
  - id: grp.cosets.index-two-normal
    reason: In a group of order 18 the subgroup of order 9 has index 2, so it is normal, in both proofs on order 18 and in Exercise 16; Exercise 2 concludes normality from index 2, and Exercise 14 uses that a subgroup of index 2 is normal and so contains every square.
  - id: grp.cosets.product-formula
    reason: Part 1 of the scheme shows NH = G by counting |NH| = |N||H|; Proof B on order 18 counts the product of the fixed and inverted parts.
  - id: grp.cosets.quotient-group
    reason: Exercise 8 works in the quotient of Dic_p by its centre, and Exercises 2, 9 and 14 in the quotient by the subgroup of order p.
  - id: grp.homs.correspondence
    reason: Exercise 2 pulls a subgroup of order 2 of G/P back to a subgroup of order 2p of G, step (2) of the argument in Exercise 9 does the same at order 28, and Exercise 14 matches the subgroups of index 2 of G that contain P with those of G/P.
  - id: grp.homs.aut-of-cyclic
    reason: Aut(C_p) is the group of units mod p, cyclic of order p - 1; it has an element of order 4 exactly when 4 divides p - 1. Aut(C_25) has order 20 in the example of order 75.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The units mod p form a cyclic group, so the solutions of t^4 = 1 mod p number gcd(4, p - 1) and the only one of order 2 is -1; used in the definition of F_4p and in both proofs on order 4p.
  - id: grp.pgroups.order-p-squared
    reason: A Sylow subgroup of order p^2 is C_(p^2) or C_p x C_p; used for the Sylow 2-subgroup of a group of order 4p, the Sylow 3-subgroup of a group of order 18, and in the scheme and its examples.
  - id: grp.pgroups.elementary-abelian
    reason: C_p x C_p is a vector space of dimension 2 over F_p and its automorphism group is GL_2(F_p); used in Proof A on order 18, the example of order 75, and Exercises 10, 15, 16 and 17.
  - id: grp.pgroups.centre-nontrivial
    reason: Exercise 13 uses that a group of order 8 has a centre other than {e}.
  - id: grp.linear.order-of-gl
    reason: The order of GL_2(F_5) is 24 x 20 = 480, used in the example of order 75 and in Exercise 15.
  - id: grp.products.semidirect-product
    reason: The definitions of F_4p and of Dih(C_p x C_p), part 1 of the scheme and Exercise 3 use the external semidirect product N x| H and its product rule.
  - id: grp.products.internal-semidirect-product
    reason: Part 1 of the scheme recognises G as N x| H from a normal subgroup N and a subgroup H with N cap H = {e} and NH = G.
  - id: grp.products.semidirect-isomorphism-criterion
    reason: The direct half of part 2 of the scheme, and Proof B that the two faithful actions give one group.
  - id: grp.products.internal-direct-product
    reason: Proof B on order 4p and both proofs on order 18 split off a direct factor; the example of order 45 and Exercise 7 recognise a direct product of two normal Sylow subgroups.
  - id: grp.products.crt
    reason: C_p x C_4 is C_4p and C_p x C_2 is C_2p, so C_p x V_4 is C_2p x C_2; likewise C_9 x C_2 is C_18 and C_3 x C_2 is C_6.
  - id: grp.foundations.commuting-coprime-orders
    reason: A product of commuting elements of coprime orders has order the product of the orders; used to find elements of order 2p in both proofs on order 4p, of order 14 in the example of order 28, of order 18 in Proof A on order 18, and of order 22 in Exercise 6.
  - id: grp.classification.twist-congruence
    reason: A twist of b of order 4 on a of order p satisfies t^4 = 1 mod p; used throughout.
  - id: grp.classification.twist-determines-the-group
    reason: A group generated by a normal cyclic subgroup and an element meeting it trivially is fixed by its twist; used in the proof of the lemma naming a group of order 4p by its twist (which both proofs on order 4p then cite), in Proof A that the two faithful actions give one group, in the proof of the table of invariants (part 2, for powers in F_4p), and in Exercise 3.
  - id: grp.classification.twist-up-to-generator-change
    reason: Parts 1 and 2, which hold for any orders m and n, are used in Proof A that the two faithful actions give one group, which replaces b by b^3, and in Exercise 3, which replaces b by b^3 and b^5 in C_17 x| C_8.
  - id: grp.classification.split-data-determine-group
    reason: Proof A on order 18 names the group with the inverting action as Dih(C_3 x C_3).
  - id: grp.classification.dihedral-from-inverting-involution
    reason: Names D_2p in both proofs on order 4p, D_9 and S_3 in the proofs on order 18, D_10 in Exercise 5(b), D_7 in Exercise 9, D_p in Exercise 8, D_(p^2) and D_p in Exercise 16, and D_n in the remark ending the definition of Dih(C_p x C_p).
  - id: grp.classification.order-12-normal-sylow
    reason: The example of order 12 read as 4p takes from it that the only group of order 12 without a normal subgroup of order 3 is A_4.
  - id: grp.classification.order-12
    reason: The example of order 12 read as 4p compares the list of this lesson at p = 3 with the five groups of order 12.
  - id: grp.zoo.dn
    reason: The dihedral groups D_9, D_10, D_14 and D_2p, their centres and their element orders.
  - id: grp.zoo.dicn
    reason: The dicyclic group Dic_p of order 4p, given by x^(2p) = e, y^2 = x^p, y x y^-1 = x^-1, with its 4p elements x^k y^f.
  - id: grp.zoo.f20
    reason: F_20 is the case p = 5 of F_4p; its model as the maps x -> ux + v of F_5.
  - id: grp.zoo.a4
    reason: A_4 is the exception at p = 3 and the witness of two false statements and of Exercises 13, 14 and 17.
  - id: grp.zoo.s3
    reason: S_3 is the non-abelian group of order 6 in S_3 x C_3.
  - id: grp.cosets.conjugate
    reason: Exercise 4 counts the conjugacy classes of the three non-abelian groups of order 20.
  - id: grp.sylow.order-pq
    reason: The flawed step of Exercise 9 misapplies the classification of groups of order pq to a subgroup of order 14.
techniques:
  - tech.narrow-the-sylow-count
  - tech.recognise-a-product-from-inside
  - tech.act-on-normal-subgroup-by-automorphisms
  - tech.classify-actions-up-to-equivalence
  - tech.build-a-semidirect-product
  - tech.do-linear-algebra-over-fp
  - tech.classify-matrices-by-canonical-form
  - tech.distinguish-by-an-invariant
  - tech.separate-existence-completeness-distinctness
  - tech.take-an-outside-element-and-find-its-relations
  - tech.realise-inside-a-concrete-group
  - tech.conjugate-by-relabelling
  - tech.count-elements-by-order
  - tech.compute-order-as-lcm
  - tech.transport-structure-along-an-isomorphism
  - tech.lift-from-a-quotient
  - tech.work-in-a-quotient
  - tech.tabulate-and-guess
  - tech.search-the-small-groups-first
  - tech.recognise-a-dihedral-group
  - tech.choose-better-generators
  - tech.eliminate-from-a-complete-list
  - tech.act-by-conjugation-on-elements
connections:
  - from: grp.classification.order-4p
    rel: specialises
    to: grp.classification.order-p-squared-q-scheme
    reason: Order 4p is order p^2 q with the squared prime 2; for p at least 5 only the run with the subgroup of order p normal contributes non-abelian groups, because p divides neither |Aut(C_4)| = 2 nor |Aut(V_4)| = 6.
  - from: grp.classification.order-18
    rel: specialises
    to: grp.classification.order-p-squared-q-scheme
    reason: Order 18 is order p^2 q with p = 3 and q = 2; the subgroup of order 9 is normal because its index is 2, and the classes of actions are the conjugacy classes of elements of order at most 2 in Aut(C_9) and GL_2(F_3).
  - from: grp.classification.order-p-squared-q-scheme
    rel: specialises
    to: grp.products.semidirect-isomorphism-converse
    reason: The "only if" half of part 2 of the scheme is that converse in the case where N and H are Sylow subgroups for different primes, where Sylow's theorem makes the complements conjugate; it is proved here directly.
  - from: grp.classification.faithful-c4-on-cp-unique
    rel: same-idea-as
    to: grp.classification.twist-up-to-generator-change
    reason: Replacing b by b^3 turns the twist i into i^3 = -i; part 2 of that theorem, which holds for any orders m and n, is applied with n = 4 and k = 3, and the same move showed that the non-trivial twists of order pq give one group.
  - from: grp.classification.order-4p
    rel: contrasts-with
    to: grp.classification.order-12
    reason: Order 12 is 4p with p = 3, the only prime with 4 = 1 mod p; there the subgroup of order p need not be normal and A_4 appears, while the faithful group cannot exist because 3 = 3 mod 4.
  - from: grp.classification.eg-order-20
    rel: illuminates
    to: grp.zoo.f20
    reason: F_20 is the one group of order 20 with trivial centre, and the only one in which an element of order 4 acts faithfully on the subgroup of order 5.
  - from: grp.classification.false-order-20-element-of-order-10
    rel: contrasts-with
    to: grp.classification.eg-order-28
    reason: Every group of order 28 has an element of order 14, because no element of order 4 can act faithfully on C_7; at order 20 one can, and F_20 has no element of order 10.
checks:
  scripts: [checks/orders_4p_p2q.py]
  attack: {date: 2026-12-05, objections: 38, open: 0, note: "two rounds: round 1 read the whole lesson (27 objections); round 2 read the units changed or added in round 1, with the front matter and this record (11 objections); all 38 resolved; the changes made in round 2 were not attacked again"}
---

# Orders 4p and p squared q: orders 18, 20 and 28 in full

Throughout, $p$ and $q$ are primes, groups are written multiplicatively with identity $e$, and $D_n$ is the dihedral group of order $2n$, with a rotation $r$ of order $n$ and a reflection $s$, $s r s^{-1} = r^{-1}$. When $\langle a \rangle$ is normal and $b a b^{-1} = a^t$, the integer $t$, read modulo the order of $a$, is the *twist* of $b$ on $a$ ([[lesson.grp.classification.orders-2p-pq-and-p-squared]]). The lessons on order $12$ found five groups by fixing a normal Sylow subgroup and listing the ways a Sylow subgroup for the other prime can act on it. This lesson runs the same scheme for every order $p^2 q$, proves that it lists each group exactly once, and carries it out in full for the orders $4p$ (among them $20$ and $28$) and $18$.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-order-20-and-order-28 check=attacked -->
**An element of order 4 acting on one of order 5, and on one of order 7.**

*Case 1: order 20.* In the field $\mathbb{F}_5$ take the maps $a : x \mapsto x + 1$ and $b : x \mapsto 2x$. The map $a$ has order $5$. The powers of $2$ modulo $5$ are $2, 4, 3, 1$, so $b$ has order $4$. Compute $b a b^{-1}$ at a point $x$: first $b^{-1}$ halves $x$, then $a$ adds $1$, then $b$ doubles, so the result is $2(x/2 + 1) = x + 2$. Hence

$$b a b^{-1} = a^2 , \qquad b^2 a b^{-2} = a^4 = a^{-1}, \qquad b^3 a b^{-3} = a^{8} = a^3 .$$

No power of $b$ other than $e$ commutes with $a$, since $2^j \not\equiv 1 \pmod 5$ for $j = 1, 2, 3$. The maps $x \mapsto ux + c$ with $u \in \lbrace 1, 2, 3, 4 \rbrace$ and $c \in \mathbb{F}_5$ form a group of order $20$ that contains $a$ and $b$; its only element commuting with every element is the identity. For if $f : x \mapsto ux + c$ commutes with $a$, then $u(x + 1) + c = ux + c + 1$ for every $x$, so $u = 1$; and if $f : x \mapsto x + c$ also commutes with $b$, then $2x + c = 2x + 2c$, so $c = 0$.

*Case 2: order 28.* Suppose a group of order $28$ has an element $a$ of order $7$ with $\langle a \rangle$ normal, and an element $b$ of order $4$. Then $b a b^{-1} = a^t$ and, conjugating four times, $t^4 \equiv 1 \pmod 7$ ([[grp.classification.twist-congruence]]). The fourth powers of $1, 2, 3, 4, 5, 6$ modulo $7$ are $1, 2, 4, 4, 2, 1$, so $t \equiv 1$ or $t \equiv 6 \equiv -1$. Either way $t^2 \equiv 1$, so $b^2 a b^{-2} = a^{t^2} = a$: the element $b^2$, which is not $e$, commutes with $a$. In a group of order $28$ an element of order $4$ never moves $a$ by every one of its non-trivial powers.

**Prompt.** In Case 1 every non-trivial power of $b$ moves $a$; in Case 2 the square of $b$ always fixes $a$. What property of the prime $5$, not shared by $7$, makes the difference?

<details>
<summary>What the two cases share</summary>

In both cases the twist $t$ is an element of the group $(\mathbb{Z}/p)^\times$ of units modulo $p$ with $t^4 = 1$, so its order divides $4$. The powers of $b$ that fix $a$ are exactly the $b^j$ with $t^j \equiv 1$, so every non-trivial power of $b$ moves $a$ exactly when $t$ has order $4$ in $(\mathbb{Z}/p)^\times$.

That group is cyclic of order $p - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so it has an element of order $4$ exactly when $4$ divides $p - 1$. For $p = 5$, $p - 1 = 4$ and $2$ is such an element; for $p = 7$, $p - 1 = 6$ and the only elements whose order divides $4$ are $1$ and $-1$. So the deciding property is $p \equiv 1 \pmod 4$. It is why there are five groups of order $20$ and only four of order $28$.

</details>

## Statements

**Notation.** For an odd prime $p$, $D_{2p}$ is the dihedral group of order $4p$, with $r$ of order $2p$. The *dicyclic group* $\mathrm{Dic}_p$ ([[grp.zoo.dicn]]) is the group of order $4p$ given by

$$\mathrm{Dic}_p = \langle x, y \mid x^{2p} = e,\ y^2 = x^p,\ y x y^{-1} = x^{-1} \rangle ,$$

whose $4p$ elements are the products $x^k y^f$ with $0 \le k < 2p$ and $f \in \lbrace 0, 1 \rbrace$, all different. For $p = 3$ it is the group $\mathrm{Dic}_3$ of the lessons on order $12$. The group $V_4$ is $C_2 \times C_2$.

<!-- unit: kind=definition id=grp.classification.f4p check=attacked -->
**Definition (the group $F_{4p}$).** Let $p$ be a prime with $p \equiv 1 \pmod 4$. The group $(\mathbb{Z}/p)^\times$ is cyclic of order $p - 1$, which $4$ divides, so it has elements of order $4$; choose one and call it $i$. Then $i^2$ has order $2$, and the only element of order $2$ in a cyclic group of even order is $-1$, so $i^2 \equiv -1 \pmod p$. Let $C_p = \langle a \rangle$ and $C_4 = \langle b \rangle$. Since $i^4 \equiv 1$, the rule $b^j \mapsto (a^k \mapsto a^{k i^j})$ is a homomorphism from $C_4$ to $\mathrm{Aut}(C_p)$, and

$$F_{4p} = C_p \rtimes C_4$$

is the semidirect product it defines ([[grp.products.semidirect-product]]). Its elements are the $4p$ products $a^k b^j$, $0 \le k < p$, $0 \le j < 4$, and $b a b^{-1} = a^i$: the twist of $b$ on $a$ is $i$, an element of order $4$, so no power of $b$ other than $e$ commutes with $a$. The other element of order $4$ of $(\mathbb{Z}/p)^\times$ is $i^3 = -i$, and by [[grp.classification.faithful-c4-on-cp-unique]] it gives the same group, so $F_{4p}$ does not depend on the choice. For $p = 5$ one may take $i = 2$, and $F_{20}$ is the group of [[grp.zoo.f20]].

<!-- unit: kind=definition id=grp.classification.dih-cp-cp check=attacked -->
**Definition (the group $\mathrm{Dih}(C_p \times C_p)$).** Let $p$ be an odd prime, let $V = C_p \times C_p$, written additively, and let $C_2 = \langle b \rangle$. Inversion $v \mapsto -v$ is an automorphism of $V$, because $V$ is abelian, and its square is the identity, so $b^j \mapsto (v \mapsto (-1)^j v)$ is a homomorphism from $C_2$ to $\mathrm{Aut}(V)$. The group

$$\mathrm{Dih}(C_p \times C_p) = (C_p \times C_p) \rtimes C_2$$

is the semidirect product it defines ([[grp.products.semidirect-product]]). Its $2p^2$ elements are the pairs $(v, b^j)$ with $v \in V$ and $j \in \lbrace 0, 1 \rbrace$, multiplied by $(v, b^j)(w, b^k) = (v + (-1)^j w, b^{j + k})$, so $(0, b)$ is an involution that inverts every element of $V$: $(0, b)(w, e)(0, b)^{-1} = (-w, e)$. As $(v, e)(0, b) = (v, b)$, the pair $(v, b)$ is also written $v b$, with $v$ standing for $(v, e)$ and $b$ for $(0, b)$. For $p = 3$ the group has order $18$. The same construction with $C_n$, $n \ge 3$, in place of $C_p \times C_p$ gives a group of order $2n$ in which the involution $(0, b)$ inverts the element $(1, e)$ of order $n$, so it is the dihedral group $D_n$ ([[grp.classification.dihedral-from-inverting-involution]]).

<!-- unit: kind=theorem id=grp.classification.order-4p-by-twist check=attacked -->
**Lemma (naming a group of order $4p$ by its twist).** Let $p$ be an odd prime and $G$ a group of order $4p$. Suppose $a \in G$ has order $p$ and $\langle a \rangle$ is normal, $b \in G$ has order $4$, and $t$ is the twist of $b$ on $a$. (Then $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$, since the orders $p$ and $4$ are coprime.) Then $G \cong C_{4p}$ if $t \equiv 1$, $G \cong \mathrm{Dic}_p$ if $t \equiv -1 \pmod p$, and, when $p \equiv 1 \pmod 4$, $G \cong F_{4p}$ if $t$ has order $4$ modulo $p$.

<!-- unit: kind=theorem id=grp.classification.order-p-squared-q-scheme check=attacked -->
**Theorem (the scheme for order $p^2 q$).** Let $p$ and $q$ be different primes.

1. Every group $G$ of order $p^2 q$ has a normal Sylow subgroup ([[grp.sylow.order-p2q]]). If $N$ is a normal Sylow subgroup of $G$ and $H$ is a Sylow subgroup for the other prime, then $N \cap H = \lbrace e \rbrace$, $NH = G$, and $G \cong N \rtimes_\varphi H$, where $\varphi(h)$ is the automorphism $n \mapsto h n h^{-1}$ of $N$.
2. Let $N$ and $H$ be finite groups whose orders are powers of two different primes, and let $\varphi, \psi : H \to \mathrm{Aut}(N)$ be homomorphisms. Then $N \rtimes_\varphi H \cong N \rtimes_\psi H$ if and only if there are $\alpha \in \mathrm{Aut}(N)$ and $\beta \in \mathrm{Aut}(H)$ with
$$\psi(\beta(h)) = \alpha \circ \varphi(h) \circ \alpha^{-1} \qquad \text{for every } h \in H . \qquad (\ast)$$
Call $\varphi$ and $\psi$ *equivalent* when $(\ast)$ holds.
3. Consequently the groups of order $p^2 q$ are listed, each exactly once up to isomorphism, as follows. *Run 1:* for $N = C_{p^2}$ and for $N = C_p \times C_p$, and $H = C_q$, take one homomorphism $H \to \mathrm{Aut}(N)$ from each equivalence class. *Run 2:* for $N = C_q$, and $H = C_{p^2}$ and $H = C_p \times C_p$, do the same. Form the semidirect products. The trivial homomorphisms give the two abelian groups $C_{p^2} \times C_q$ and $C_p \times C_p \times C_q$ in both runs; every other group appears once.

Part 2 needs the orders of $N$ and $H$ to be powers of different primes only for the "only if" half, and there the hypothesis cannot be dropped altogether ([[grp.classification.false-inequivalent-actions-differ]]); its "if" half is [[grp.products.semidirect-isomorphism-criterion]] and holds for any $N$ and $H$. (The proof below uses Sylow's theorems, and so needs prime powers. For coprime orders in general the same proof would need two other facts in their place: that a normal subgroup whose order is coprime to its index is the only subgroup of its order ([[grp.cosets.normal-coprime-index-unique]]), and that any two of its complements are conjugate, the conjugacy part of [[grp.solvable.schur-zassenhaus]], whose proof in general rests on the Feit–Thompson theorem that groups of odd order are solvable.)

In part 3 the equivalence classes are what has to be computed, and the two runs ask different questions. In run 1, $H = C_q$ has prime order, and a homomorphism $\varphi : C_q \to \mathrm{Aut}(N)$ is trivial or injective. Two injective ones $\varphi$, $\psi$ are equivalent exactly when their images are conjugate subgroups of $\mathrm{Aut}(N)$: if $\alpha \varphi(C_q) \alpha^{-1} = \psi(C_q)$, then $\beta = \psi^{-1} \circ (\alpha\, \varphi(\cdot)\, \alpha^{-1})$ is an automorphism of $C_q$ satisfying $(\ast)$, and conversely $(\ast)$ makes the images conjugate by $\alpha$. So in run 1 the classes are the subgroups of $\mathrm{Aut}(N)$ of order $1$ or $q$ up to conjugacy; for $q = 2$, the elements of $\mathrm{Aut}(N)$ of order at most $2$ up to conjugacy. In run 2, $N = C_q$ and $\mathrm{Aut}(C_q)$ is abelian, so conjugating by $\alpha$ changes nothing, and the classes are the homomorphisms $H \to \mathrm{Aut}(C_q)$ up to composing with automorphisms of $H$.

<!-- unit: kind=theorem id=grp.classification.faithful-c4-on-cp-unique check=attacked -->
**Theorem (one faithful group).** Let $p \equiv 1 \pmod 4$ and let $i$ and $i' = -i$ be the two elements of order $4$ in $(\mathbb{Z}/p)^\times$. Let $G$ be a group of order $4p$ with an element $a$ of order $p$ generating a normal subgroup and an element $b$ of order $4$ with twist $i$ on $a$, and let $G'$ be a group of order $4p$ with $a'$, $b'$ as before and twist $i'$. Then $G \cong G'$, and both are isomorphic to $F_{4p}$.

<!-- unit: kind=theorem id=grp.classification.order-4p check=attacked -->
**Theorem (groups of order $4p$).** Let $p \ge 5$ be a prime and $G$ a group of order $4p$.

1. $G$ has exactly one subgroup of order $p$, and it is normal.
2. $G$ is isomorphic to one of
$$C_{4p}, \qquad C_{2p} \times C_2, \qquad D_{2p}, \qquad \mathrm{Dic}_p, \qquad \text{and, only when } p \equiv 1 \pmod 4,\ F_{4p} .$$
3. These groups are pairwise non-isomorphic ([[grp.classification.order-4p-distinct]]). So there are exactly $5$ groups of order $4p$ when $p \equiv 1 \pmod 4$ and exactly $4$ when $p \equiv 3 \pmod 4$.

The hypothesis $p \ge 5$ is used once, in part 1. For $p = 3$ part 1 fails: the list of the five groups of order $12$ ([[grp.classification.order-12]]) is the list above for $p = 3$, without $F_{12}$, which does not exist as $3 \not\equiv 1 \pmod 4$, and with $A_4$ added ([[grp.classification.eg-order-12-as-4p]]).

<!-- unit: kind=theorem id=grp.classification.order-4p-distinct check=attacked -->
**Theorem (telling the groups of order $4p$ apart).** Let $p$ be an odd prime. The groups $C_{4p}$, $C_{2p} \times C_2$, $D_{2p}$, $\mathrm{Dic}_p$ and, when $p \equiv 1 \pmod 4$, $F_{4p}$ have the following invariants, and no two of them are isomorphic.

| Group | Abelian | Sylow $2$-subgroup | Order of centre | Involutions | Elements of order $2p$ |
|---|---|---|---|---|---|
| $C_{4p}$ | yes | $C_4$ | $4p$ | $1$ | $p - 1$ |
| $C_{2p} \times C_2$ | yes | $V_4$ | $4p$ | $3$ | $3(p - 1)$ |
| $D_{2p}$ | no | $V_4$ | $2$ | $2p + 1$ | $p - 1$ |
| $\mathrm{Dic}_p$ | no | $C_4$ | $2$ | $1$ | $p - 1$ |
| $F_{4p}$ | no | $C_4$ | $1$ | $p$ | $0$ |

The order of the centre and the type of a Sylow $2$-subgroup already separate all five.

<!-- unit: kind=theorem id=grp.classification.order-18 check=attacked -->
**Theorem (groups of order 18).** Every group of order $18$ is isomorphic to exactly one of

$$C_{18}, \qquad C_6 \times C_3, \qquad D_9, \qquad S_3 \times C_3, \qquad \mathrm{Dih}(C_3 \times C_3) .$$

More precisely, a group $G$ of order $18$ has a normal subgroup $P$ of order $9$, any involution $b$ acts on $P$ by an automorphism whose square is the identity, and the five groups are told apart by these invariants:

| Group | Sylow $3$-subgroup | Order of centre | Involutions | How $b$ acts on $P$ |
|---|---|---|---|---|
| $C_{18}$ | $C_9$ | $18$ | $1$ | as the identity |
| $C_6 \times C_3$ | $C_3 \times C_3$ | $18$ | $1$ | as the identity |
| $D_9$ | $C_9$ | $1$ | $9$ | inverts every element |
| $S_3 \times C_3$ | $C_3 \times C_3$ | $3$ | $3$ | fixes a subgroup of order $3$, inverts another |
| $\mathrm{Dih}(C_3 \times C_3)$ | $C_3 \times C_3$ | $1$ | $9$ | inverts every element |

A classification makes three claims: the listed groups exist, every group of the order is isomorphic to one of them, and no two are isomorphic. In each theorem above the third claim is the table of invariants, the first is a construction, and the second is the work of the proofs.

## Proofs

<!-- unit: kind=proof id=grp.classification.order-p-squared-q-scheme.proof-conjugate-the-complement of=grp.classification.order-p-squared-q-scheme check=attacked -->
**Proof of the scheme: split the group, then conjugate the complement into place.**

*Idea.* A normal Sylow subgroup and a Sylow subgroup for the other prime split the group as a semidirect product. An isomorphism between two such products must carry the normal factor to the normal factor, and after a conjugation also the complement to the complement; reading off what it does on each factor gives $\alpha$ and $\beta$.

*Part 1.* By [[grp.sylow.order-p2q]], $G$ has a normal Sylow subgroup $N$; let $H$ be a Sylow subgroup for the other prime ([[grp.sylow.existence]]). The orders of $N$ and $H$ are coprime, and an element of $N \cap H$ has order dividing both ([[grp.cosets.lagrange]]), so $N \cap H = \lbrace e \rbrace$. By the product formula ([[grp.cosets.product-formula]]) the set $NH$ has $|N||H| = p^2 q$ elements, so $NH = G$. A normal subgroup and a subgroup meeting it only in $e$ whose product is $G$ make $G$ the internal semidirect product, isomorphic to $N \rtimes_\varphi H$ with $\varphi(h)$ conjugation by $h$ on $N$ ([[grp.products.internal-semidirect-product]]).

*Part 2, "if".* If $(\ast)$ holds, then $(n, h) \mapsto (\alpha(n), \beta(h))$ is an isomorphism from $N \rtimes_\varphi H$ to $N \rtimes_\psi H$ ([[grp.products.semidirect-isomorphism-criterion]]).

*Part 2, "only if".* Write $G_\varphi = N \rtimes_\varphi H$ and $G_\psi = N \rtimes_\psi H$. In each, $\bar N = \lbrace (n, e) \rbrace$ is a normal subgroup isomorphic to $N$ and $\bar H = \lbrace (e, h) \rbrace$ a subgroup isomorphic to $H$, and $(e, h)(n, e)(e, h)^{-1} = (\varphi(h)(n), e)$ in $G_\varphi$, with $\psi$ in place of $\varphi$ in $G_\psi$. As $|N|$ and $|H|$ are powers of different primes, $\bar N$ and $\bar H$ are Sylow subgroups. Let $f : G_\varphi \to G_\psi$ be an isomorphism. Then $f(\bar N)$ is a Sylow subgroup of $G_\psi$ for the prime of $|N|$; since $\bar N$ is normal in $G_\psi$ it is the only one ([[grp.sylow.normal-iff-unique]]), so $f(\bar N) = \bar N$. Likewise $f(\bar H)$ is a Sylow subgroup of $G_\psi$ for the other prime, so $g f(\bar H) g^{-1} = \bar H$ for some $g \in G_\psi$ ([[grp.sylow.conjugacy]]). Let $f'(x) = g f(x) g^{-1}$. Then $f'$ is an isomorphism, $f'(\bar N) = g \bar N g^{-1} = \bar N$ and $f'(\bar H) = \bar H$. So there are bijections $\alpha$ of $N$ and $\beta$ of $H$ with $f'(n, e) = (\alpha(n), e)$ and $f'(e, h) = (e, \beta(h))$, and they are automorphisms because $f'$ is a homomorphism. Apply $f'$ to $(e, h)(n, e)(e, h)^{-1} = (\varphi(h)(n), e)$:

$$(\alpha(\varphi(h)(n)), e) = (e, \beta(h))\,(\alpha(n), e)\,(e, \beta(h))^{-1} = (\psi(\beta(h))(\alpha(n)), e) .$$

So $\alpha \circ \varphi(h) = \psi(\beta(h)) \circ \alpha$ for every $h$, which is $(\ast)$.

*Part 3.* Every group of order $p^2 q$ appears. By part 1 it is $N \rtimes_\varphi H$ with $N$ a normal Sylow subgroup, so with $N$ and $H$ as in run 1 or as in run 2 ([[grp.pgroups.order-p-squared]] gives the two groups of order $p^2$). The representative chosen in the class of $\varphi$ gives an isomorphic group, by the "if" half of part 2.

No group appears twice, except as stated. Within one run, two groups built on different groups of order $p^2$ have non-isomorphic Sylow $p$-subgroups, and all Sylow $p$-subgroups of one group are conjugate, hence isomorphic, so the groups differ; two groups built on the same $N$ and $H$ from inequivalent homomorphisms differ by the "only if" half of part 2. Across the runs: suppose a group $G$ of run 1, with non-trivial $\varphi$, were isomorphic to a group of run 2. Then $G$ would have a normal Sylow $q$-subgroup as well as its normal Sylow $p$-subgroup $N$. A normal Sylow subgroup is the only one for its prime, so it would be $H$; then $N$ and $H$ are normal and meet in $e$, so they commute elementwise, and $\varphi$ would be trivial, a contradiction. The same argument with the runs exchanged shows that a group of run 2 with a non-trivial homomorphism is not in run 1. The trivial homomorphisms give direct products, and $N \times C_q \cong C_q \times H$ exactly when $N \cong H$: these are the two abelian groups, each found once in each run. $\blacksquare$

*Uses.* [[grp.sylow.order-p2q]], [[grp.sylow.existence]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.conjugacy]], [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.products.internal-semidirect-product]], [[grp.products.semidirect-isomorphism-criterion]], [[grp.pgroups.order-p-squared]].
*Packaging.* Direct; the "only if" half by an explicit modification of the given isomorphism, the last paragraph by contradiction.

The scheme has one proof here. Its content is the "only if" half of part 2, and that half has one natural idea: an isomorphism must respect the normal factor, and conjugacy of complements fixes the other factor. A second route, through cohomology, proves without Sylow's theorems that two complements of an abelian normal subgroup of coprime order are conjugate, the statement on conjugacy that goes with [[grp.solvable.schur-zassenhaus]]; it is out of reach at this point. Complements are not conjugate in general: [[grp.classification.false-inequivalent-actions-differ]] shows two complements of $D_4$ in $D_4 \times C_2$ that are not.

<!-- unit: kind=proof id=grp.classification.faithful-c4-on-cp-unique.proof-replace-b-by-b-cubed of=grp.classification.faithful-c4-on-cp-unique check=attacked -->
**Proof A of the uniqueness of the faithful group: take $b^3$ in place of $b$.**

*Idea.* The twist belongs to the chosen generator. The element $b^3$ generates the same subgroup as $b$ and has twist $i^3 = -i$.

In $G$, the subgroups $\langle a \rangle$ and $\langle b \rangle$ have coprime orders $p$ and $4$, so they meet only in $e$ ([[grp.cosets.lagrange]]), and $|G| = 4p$; so $G$, $a$, $b$ satisfy the hypotheses of [[grp.classification.twist-determines-the-group]] with $m = p$ and $n = 4$, and so do $G'$, $a'$, $b'$. Since $3$ is coprime to $4$, the element $b^3$ has order $4$, and conjugating by $b$ three times gives $b^3 a b^{-3} = a^{i^3}$: the pair $a$, $b^3$ satisfies the same hypotheses with twist $i^3$ ([[grp.classification.twist-up-to-generator-change]], part 1, which holds for any $m$ and $n$). Now $i^3 = i^2 \cdot i \equiv -i = i' \pmod p$. So $G'$ has twist $i' \equiv i^3$, and by part 2 of [[grp.classification.twist-up-to-generator-change]] (with $n = 4$ and $k = 3$), $G \cong G'$. Explicitly, part 3 of [[grp.classification.twist-determines-the-group]], applied to the pair $a$, $b^3$ in $G$ and the pair $a'$, $b'$ in $G'$, both with twist $i'$, gives the isomorphism $a^k b^{3j} \mapsto a'^k b'^j$.

The group $F_{4p}$ of [[grp.classification.f4p]], with $a$, $b$ as there, satisfies the hypotheses with twist $i$; so $G \cong F_{4p}$ by part 3 of [[grp.classification.twist-determines-the-group]]. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.classification.twist-determines-the-group]], [[grp.classification.twist-up-to-generator-change]], [[grp.classification.f4p]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.classification.faithful-c4-on-cp-unique.proof-isomorphism-criterion of=grp.classification.faithful-c4-on-cp-unique check=attacked -->
**Proof B: the two actions differ by an automorphism of $C_4$.**

*Idea.* The two homomorphisms from $C_4$ to $\mathrm{Aut}(C_p)$ differ by the automorphism $b \mapsto b^{-1}$ of $C_4$, and the isomorphism criterion turns that into an isomorphism of the semidirect products.

By part 1 of [[grp.classification.order-p-squared-q-scheme]] (in the form that needs only a normal subgroup and a complement, [[grp.products.internal-semidirect-product]]), $G \cong C_p \rtimes_\varphi C_4$ where $\varphi(b)$ is $a^k \mapsto a^{ki}$, and $G' \cong C_p \rtimes_\psi C_4$ where $\psi(b)$ is $a^k \mapsto a^{-ki}$. Let $\beta$ be the automorphism $b^j \mapsto b^{-j}$ of $C_4$ and $\alpha$ the identity of $C_p$. Then $\psi(\beta(b)) = \psi(b)^{-1}$ multiplies exponents by $(-i)^{-1} = (-i)^3 = -i^3 = i$, since $i^2 \equiv -1$; so $\psi(\beta(b)) = \varphi(b)$. Both sides of $(\ast)$ are homomorphisms of $h$ that agree on the generator $b$, so they agree on $C_4$. By [[grp.products.semidirect-isomorphism-criterion]], $C_p \rtimes_\varphi C_4 \cong C_p \rtimes_\psi C_4$, so $G \cong G'$. For the last claim: $C_p \rtimes_\varphi C_4$, with $\varphi(b)$ the map $a^k \mapsto a^{ki}$, is by definition the group $F_{4p}$ of [[grp.classification.f4p]], so $G \cong F_{4p}$, and $G' \cong G \cong F_{4p}$. $\blacksquare$

*Uses.* [[grp.classification.order-p-squared-q-scheme]] (part 1), [[grp.products.internal-semidirect-product]], [[grp.products.semidirect-isomorphism-criterion]], [[grp.classification.f4p]].
*Packaging.* Direct.

**Comparing the two proofs.** They are one idea in two forms. Proof A changes the generator inside $G$ and leaves the group alone; Proof B keeps the generator and changes the abstract group $C_4$ by an automorphism. Replacing $b$ by $b^3 = b^{-1}$ and composing the action with $b \mapsto b^{-1}$ are the same operation seen from inside and from outside. Proof A needs only the normal form of [[grp.classification.twist-determines-the-group]], so it stays inside this cluster; Proof B is the form that generalises, to non-cyclic $H$, where "a power of the generator" no longer makes sense but an automorphism of $H$ does.

<!-- unit: kind=proof id=grp.classification.order-4p-by-twist.proof-exhibit-a-pair of=grp.classification.order-4p-by-twist check=attacked -->
**Proof of the lemma on naming by the twist: exhibit a pair in each named group.**

*Idea.* By the theorem that the twist determines the group, it is enough to find, inside each of $C_{4p}$, $\mathrm{Dic}_p$ and $F_{4p}$, one pair of elements with the same orders, the same shape and the right twist.

First, $G$, $a$ and $b$ satisfy the hypotheses of [[grp.classification.twist-determines-the-group]] with $m = p$ and $n = 4$: $|G| = 4p = mn$, $\langle a \rangle$ is normal, and $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$, because an element of the intersection has order dividing both $p$ and $4$ ([[grp.cosets.lagrange]]). By the product formula ([[grp.cosets.product-formula]]) the set $\langle a \rangle \langle b \rangle$ then has $4p$ elements, so it is $G$; part 1 of that theorem writes each element as $a^k b^j$ in one way. Part 3 of the same theorem says that two groups of order $4p$, each with such a pair, are isomorphic when their twists agree modulo $p$. So it suffices to find in each named group an element $a_0$ of order $p$ with $\langle a_0 \rangle$ normal and an element $b_0$ of order $4$ with $\langle a_0 \rangle \cap \langle b_0 \rangle = \lbrace e \rbrace$, whose twist is the one named. In each case below the two subgroups meet only in $e$, because their orders $p$ and $4$ are coprime ([[grp.cosets.lagrange]]).

- *Twist $1$: $C_{4p} = \langle g \rangle$.* The element $a_0 = g^4$ has order $4p / 4 = p$ and $b_0 = g^p$ has order $4p / p = 4$. The group is abelian, so $\langle a_0 \rangle$ is normal and the twist is $1$.
- *Twist $-1$: $\mathrm{Dic}_p$.* Take $a_0 = x^2$, of order $p$ since $x$ has order $2p$, and $b_0 = y$, of order $4$ since $y^2 = x^p \ne e$ and $y^4 = x^{2p} = e$ ([[grp.zoo.dicn]]). From $y x y^{-1} = x^{-1}$, $y x^2 y^{-1} = x^{-2}$, so the twist is $-1$. The subgroup $\langle x^2 \rangle$ is normalised by $x$ and by $y$, which generate the group, so it is normal.
- *Twist $i$ of order $4$: $F_{4p}$, for $p \equiv 1 \pmod 4$.* The elements $a$ and $b$ of [[grp.classification.f4p]] have orders $p$ and $4$, $\langle a \rangle$ is the normal factor of the semidirect product, and the twist is $i$.

So $t \equiv 1$ gives $C_{4p}$, $t \equiv -1$ gives $\mathrm{Dic}_p$ and $t \equiv i$ gives $F_{4p}$. The group $(\mathbb{Z}/p)^\times$ is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so its elements of order $4$ are $i$ and $i^3 = -i$ only; if $t \equiv -i$, then $G \cong F_{4p}$ by [[grp.classification.faithful-c4-on-cp-unique]]. $\blacksquare$

*Uses.* [[grp.classification.twist-determines-the-group]], [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.zoo.dicn]], [[grp.classification.f4p]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.classification.faithful-c4-on-cp-unique]].
*Packaging.* Direct: three constructions, then one cited theorem. The lemma has one proof here; it is a check of three cases, and no second idea offers itself.

<!-- unit: kind=proof id=grp.classification.order-4p.proof-semidirect-cases of=grp.classification.order-4p check=attacked -->
**Proof A of the theorem on order $4p$: split on the Sylow $2$-subgroup and list the actions.**

*Idea.* The subgroup of order $p$ is normal, a Sylow $2$-subgroup is $C_4$ or $V_4$, and the group is a semidirect product. The actions of $C_4$ and of $V_4$ on $C_p$ are homomorphisms into a cyclic group of order $p - 1$, and they are easy to list up to equivalence.

*Step 1: the subgroup of order $p$.* The number $n_p$ of subgroups of order $p$ divides $4$ and is congruent to $1$ modulo $p$ ([[grp.sylow.counting]]). The divisors of $4$ are $1, 2, 4$. Since $p \ge 5$, $2 - 1 = 1$ and $4 - 1 = 3$ are not divisible by $p$, so $n_p = 1$. A Sylow subgroup that is the only one of its order is normal; call it $P = \langle a \rangle$.

*Step 2: the splitting.* Let $Q$ be a Sylow $2$-subgroup, of order $4$; it is $C_4$ or $V_4$ ([[grp.pgroups.order-p-squared]]). By part 1 of [[grp.classification.order-p-squared-q-scheme]], with $N = P$ and $H = Q$, $G \cong C_p \rtimes_\varphi Q$, where $\varphi(h)$ is conjugation by $h$ on $P$. By [[grp.homs.aut-of-cyclic]], $\mathrm{Aut}(C_p)$ is the group $U = (\mathbb{Z}/p)^\times$, acting by $a \mapsto a^u$; it is cyclic of order $p - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]) and abelian, so the $\alpha$ of $(\ast)$ has no effect, and two homomorphisms $Q \to U$ are equivalent exactly when they differ by an automorphism of $Q$.

*Step 3: $Q = C_4 = \langle b \rangle$.* A homomorphism $\varphi : C_4 \to U$ is fixed by $t = \varphi(b)$, the twist of $b$ on $a$, and any $t$ with $t^4 \equiv 1$ gives one. The solutions of $t^4 = 1$ in the cyclic group $U$ form its subgroup of order $\gcd(4, p - 1)$. If $p \equiv 3 \pmod 4$ that order is $2$ and the solutions are $1$ and $-1$. If $p \equiv 1 \pmod 4$ it is $4$ and the solutions are $1, -1, i, -i$ with $i$ of order $4$. The automorphisms of $C_4$ are $b \mapsto b$ and $b \mapsto b^3$, which change $t$ to $t$ and to $t^3$; $1^3 = 1$, $(-1)^3 = -1$ and $i^3 = -i$. So the classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$ and, when $p \equiv 1 \pmod 4$, $\lbrace i, -i \rbrace$. In every case $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$ by the coprime orders $p$ and $4$, so by [[grp.classification.order-4p-by-twist]] twist $1$ gives $C_{4p}$, twist $-1$ gives $\mathrm{Dic}_p$, and twist $\pm i$ gives $F_{4p}$.

*Step 4: $Q = V_4 = \lbrace e, x, y, xy \rbrace$.* Each element of $V_4$ has order at most $2$, so its image in $U$ is a solution of $u^2 = 1$, which in the cyclic group $U$ means $u = \pm 1$. A homomorphism $V_4 \to \lbrace \pm 1 \rbrace$ is given by any choice of signs for $x$ and $y$, since the target is abelian and each sign squares to $1$; there are four. One is trivial. Each of the other three has a kernel of order $2$, which is one of the three subgroups $\langle x \rangle$, $\langle y \rangle$, $\langle xy \rangle$, and different ones have different kernels. Any permutation of the three involutions of $V_4$, with $e$ fixed, is an automorphism, because the product of two different involutions is the third; so automorphisms of $V_4$ carry any of the three kernels to any other, and the three non-trivial homomorphisms are equivalent. Two classes: the trivial one, and one more.

The trivial action gives $C_p \times V_4 \cong C_{2p} \times C_2$, by the Chinese remainder theorem $C_p \times C_2 \cong C_{2p}$ ([[grp.products.crt]]). For a non-trivial action, let $k$ be the involution in the kernel and $s$ another involution of $Q$. Then $k$ commutes with $a$ and $s a s^{-1} = a^{-1}$. The element $\rho = a k$ is a product of commuting elements of orders $p$ and $2$, so it has order $2p$ ([[grp.foundations.commuting-coprime-orders]]), and, since $s$ commutes with $k$ in the abelian group $Q$,

$$s \rho s^{-1} = (s a s^{-1})(s k s^{-1}) = a^{-1} k = (a k)^{-1} = \rho^{-1} .$$

So $G$ has order $2 \cdot 2p$, an element $\rho$ of order $2p \ge 3$ and an involution $s$ inverting it, and $G \cong D_{2p}$ ([[grp.classification.dihedral-from-inverting-involution]]).

*Step 5: the count.* Steps 3 and 4 give four groups, or five when $p \equiv 1 \pmod 4$, and every group of order $4p$ is isomorphic to one of them. The groups $F_{4p}$, $\mathrm{Dic}_p$ and $D_{2p}$ exist as constructed or as data sheets ([[grp.classification.f4p]], [[grp.zoo.dicn]], [[grp.zoo.dn]]), and they are pairwise non-isomorphic by [[grp.classification.order-4p-distinct]]. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.existence]], [[grp.pgroups.order-p-squared]], [[grp.classification.order-p-squared-q-scheme]], [[grp.homs.aut-of-cyclic]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.classification.order-4p-by-twist]], [[grp.products.crt]], [[grp.foundations.commuting-coprime-orders]], [[grp.classification.dihedral-from-inverting-involution]], [[grp.classification.order-4p-distinct]], [[grp.classification.f4p]], [[grp.zoo.dicn]], [[grp.zoo.dn]].
*Packaging.* Direct, by cases on the Sylow $2$-subgroup and then on the class of the action.

<!-- unit: kind=proof id=grp.classification.order-4p.proof-centraliser-of-p of=grp.classification.order-4p check=attacked -->
**Proof B: split on how much of $G$ centralises the subgroup of order $p$.**

*Idea.* Conjugation maps $G$ into $\mathrm{Aut}(P)$, cyclic of order $p - 1$, with kernel the centraliser $C$ of $P$. The image has order $1$, $2$ or $4$. In each case $C$, or a cyclic subgroup of index $2$, and one outside element pin the group down. This proof never lists homomorphisms from $V_4$.

*Step 1.* As in Step 1 of Proof A, $G$ has a normal subgroup $P = \langle a \rangle$ of order $p$. Conjugation gives a homomorphism $\gamma : G \to \mathrm{Aut}(P) \cong (\mathbb{Z}/p)^\times$, whose kernel is the centraliser $C = C_G(P)$. As $P$ is abelian, $P \le C$. The image $\gamma(G) \cong G / C$ has order dividing $[G : P] = 4$ (since $P \le C$) and dividing $p - 1$ ([[grp.cosets.lagrange]]), so $d = [G : C]$ is $1$, $2$ or $4$, and $d = 4$ needs $4 \mid p - 1$.

*Case $d = 1$: $P$ is central.* Let $Q$ be a Sylow $2$-subgroup, of order $4$, so abelian ([[grp.pgroups.order-p-squared]]). Then $PQ = G$ (product formula) and $P \cap Q = \lbrace e \rbrace$. Every element is $zq$ with $z \in P$ central and $q \in Q$, so $zq\,Q\,(zq)^{-1} = q Q q^{-1} = Q$, and $Q$ is normal. So $G \cong P \times Q$ ([[grp.products.internal-direct-product]]), which is $C_p \times C_4 \cong C_{4p}$ or $C_p \times V_4 \cong C_{2p} \times C_2$ ([[grp.products.crt]]).

*Case $d = 2$.* Now $|C| = 2p$. By Cauchy's theorem $C$ has an involution $z$; it commutes with $a$, as $z \in C$, so $c = az$ has order $2p$ and $C = \langle c \rangle$ is cyclic. Being a kernel, $C$ is normal; its only involution is $z = c^p$, so for every $g \in G$ the involution $g z g^{-1}$ of $C$ equals $z$, and $z$ is central. Take $g \notin C$. Then $\gamma(g)$ is the element of order $2$ of the cyclic group $(\mathbb{Z}/p)^\times$, which is $-1$, so $g a g^{-1} = a^{-1}$ and

$$g c g^{-1} = (g a g^{-1})(g z g^{-1}) = a^{-1} z = (a z)^{-1} = c^{-1} .$$

As $[G : C] = 2$, $g^2 \in C$. Also $g^2$ commutes with $g$, and $g$ inverts every element of $C$, so $g^2 = g\, g^2\, g^{-1} = (g^2)^{-1}$; thus $(g^2)^2 = e$ and $g^2 \in \lbrace e, z \rbrace$, the elements of $C$ of order at most $2$.

- If $g^2 = e$: $G$ has order $2 \cdot 2p$, the element $c$ of order $2p$ and the involution $g$ inverting it, so $G \cong D_{2p}$ ([[grp.classification.dihedral-from-inverting-involution]]).
- If $g^2 = z$: then $g$ has order $4$, $g a g^{-1} = a^{-1}$, and $\langle a \rangle \cap \langle g \rangle = \lbrace e \rbrace$ by the orders $p$ and $4$. So $G$, $a$, $g$ satisfy the hypotheses of [[grp.classification.order-4p-by-twist]] with twist $-1$, and $G \cong \mathrm{Dic}_p$.

*Case $d = 4$.* Now $C = P$ and $G / P$ is isomorphic to a subgroup of order $4$ of a cyclic group, so it is cyclic, and $4 \mid p - 1$. A Sylow $2$-subgroup $Q$ meets $P$ in $e$, so $Q \to G/P$, $q \mapsto qP$, is injective, hence an isomorphism: $Q = \langle b \rangle$ is cyclic and $\gamma(b)$ has order $4$. So the twist of $b$ on $a$ has order $4$ in $(\mathbb{Z}/p)^\times$, it is $i$ or $-i$, and $G \cong F_{4p}$ by [[grp.classification.faithful-c4-on-cp-unique]].

The three cases cover every group of order $4p$, and give the list of the theorem; the case $d = 4$ occurs only when $p \equiv 1 \pmod 4$. That the groups exist and differ is as in Step 5 of Proof A. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.existence]], [[grp.homs.aut-of-cyclic]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.pgroups.order-p-squared]], [[grp.products.internal-direct-product]], [[grp.products.crt]], [[grp.actions.cauchy]], [[grp.foundations.commuting-coprime-orders]], [[grp.classification.dihedral-from-inverting-involution]], [[grp.classification.order-4p-by-twist]], [[grp.classification.faithful-c4-on-cp-unique]], [[grp.classification.order-4p-distinct]].
*Packaging.* Direct, by cases on the index of the centraliser.

**Comparing the two proofs.** Proof A sorts the groups by the isomorphism type of a Sylow $2$-subgroup and then by the class of the action: it is the scheme of [[grp.classification.order-p-squared-q-scheme]] run by hand, and it generalises to every order $p^2 q$ and beyond. It needs to know $\mathrm{Aut}(V_4)$ and to compare homomorphisms up to equivalence. Proof B sorts them by the size of the kernel of the action, $1$, $2$ or $4$ in index, and then finds a cyclic subgroup of index $2$ and an outside element, as the classification of order $8$ did. It never mentions $\mathrm{Aut}(V_4)$, and it shows something Proof A hides: the dihedral and the dicyclic group are the two groups in which exactly half of $G$ centralises $P$, and they differ only in whether an outside element squares to $e$ or to the central involution. The ideas are different: Proof A counts actions, Proof B reads the structure off one homomorphism and its kernel.

<!-- unit: kind=proof id=grp.classification.order-4p-distinct.proof-centre-and-sylow-2 of=grp.classification.order-4p-distinct check=attacked -->
**Proof of the table of invariants.**

*Idea.* Compute the order of every element of each group from its normal form, read the involutions, the elements of order $2p$ and the Sylow $2$-subgroup off the result, and find the centres from the twist.

A Sylow $2$-subgroup has order $4$, so it is $C_4$ if the group has an element of order $4$ and $V_4$ if not; all Sylow $2$-subgroups of one group are conjugate ([[grp.sylow.conjugacy]]), so this does not depend on the choice.

*$C_{4p}$ and $C_{2p} \times C_2$.* Both are abelian, so the centre is everything. Write them as $C_p \times C_4$ and $C_p \times V_4$ ([[grp.products.crt]]); an element $(u, v)$ has order the least common multiple of the orders of $u$ and $v$. In $C_p \times C_4$: the involution is $(e, v)$ with $v$ of order $2$, the elements of order $4$ are $(e, v)$ with $v$ of order $4$, and the elements of order $2p$ are $(u, v)$ with $u \ne e$ and $v$ of order $2$, $p - 1$ of them. In $C_p \times V_4$: no element has order $4$; the involutions are the $3$ elements $(e, v)$ with $v \ne e$; the elements of order $2p$ are $(u, v)$ with $u \ne e \ne v$, $3(p - 1)$ of them.

*$D_{2p}$.* The rotations $r^k$ have orders dividing $2p$; exactly $p - 1$ have order $2p$, the $r^k$ with $k$ odd and not divisible by $p$, and one, $r^p$, has order $2$. The $2p$ reflections $r^k s$ are involutions. So there are $2p + 1$ involutions, $p - 1$ elements of order $2p$, and, since $4 \nmid 2p$, no element of order $4$. A rotation $r^k$ is central exactly when $s r^k s^{-1} = r^{-k}$ equals $r^k$, that is when $2k \equiv 0 \pmod{2p}$, so $k \in \lbrace 0, p \rbrace$; no reflection is central, as $s r s^{-1} = r^{-1} \ne r$. The centre is $\lbrace e, r^p \rbrace$.

*$\mathrm{Dic}_p$.* The powers of $x$ behave as the rotations above: one involution $x^p$, $p - 1$ elements of order $2p$. For an element outside, $(x^k y)^2 = x^k (y x^k y^{-1}) y^2 = x^k x^{-k} x^p = x^p \ne e$, so it has order $4$. So there is exactly one involution, $2p$ elements of order $4$, and the centre is $\lbrace e, x^p \rbrace$ by the computation made for $D_{2p}$ (an outside element inverts $x$, so it is not central, and $x^k$ is central exactly when $x^{-k} = x^k$).

*$F_{4p}$.* With $a$, $b$ and $i$ as in [[grp.classification.f4p]], part 2 of [[grp.classification.twist-determines-the-group]] gives $(a^k b^j)^n = a^{k(1 + i^j + i^{2j} + \dots + i^{(n-1)j})} b^{nj}$. Take $k \ne 0$ or $j \ne 0$.

- $j = 0$: the element $a^k$ has order $p$.
- $j = 2$: $(a^k b^2)^2 = a^{k(1 + i^2)} b^4 = a^0 = e$, since $i^2 \equiv -1$. So the $p$ elements $a^k b^2$ are involutions.
- $j$ odd: $(a^k b^j)^2 = a^{k(1 + i^j)} b^{2j}$ and $b^{2j} = b^2 \ne e$, so the order is not $1$ or $2$. The fourth power is $a^{k s}$ with $s = 1 + u + u^2 + u^3$, $u = i^j$; then $(u - 1) s = u^4 - 1 \equiv 0$, and $u - 1$ is invertible modulo $p$ because $u \ne 1$, so $s \equiv 0$ and the order is $4$. There are $2p$ such elements.

So the element orders are $1$, $p$, $2$, $4$ only: $p$ involutions and no element of order $2p$. If $a^k b^j$ is central, it commutes with $a$, so $b^j a b^{-j} = a^{i^j} = a$, which forces $j = 0$; then $a^k$ commutes with $b$, so $a^{ik} = a^k$, $(i - 1) k \equiv 0$, and $k \equiv 0$. The centre is $\lbrace e \rbrace$.

*Non-isomorphism.* An isomorphism preserves being abelian, the order of the centre and the isomorphism type of the Sylow $2$-subgroups. The two abelian groups differ in the Sylow $2$-subgroup. Among the others, $F_{4p}$ alone has centre of order $1$, and $D_{2p}$ and $\mathrm{Dic}_p$ differ in the Sylow $2$-subgroup. $\blacksquare$

*Uses.* [[grp.sylow.conjugacy]], [[grp.products.crt]], [[grp.classification.twist-determines-the-group]], [[grp.classification.f4p]], [[grp.zoo.dn]], [[grp.zoo.dicn]].
*Packaging.* Direct computation, then comparison of invariants.

<!-- unit: kind=proof id=grp.classification.order-18.proof-canonical-forms of=grp.classification.order-18 check=attacked -->
**Proof A of the theorem on order 18: a matrix of order at most 2 has a canonical form.**

*Idea.* The subgroup of order $9$ is normal and an involution acts on it by an automorphism of order at most $2$. For $C_9$ that is a twist with $t^2 \equiv 1 \pmod 9$; for $C_3 \times C_3$ it is a matrix $M$ with $M^2 = I$ over $\mathbb{F}_3$, and such a matrix is diagonal with entries $\pm 1$ in a suitable basis. Each case names a group.

*The splitting.* Let $|G| = 18$. A subgroup $P$ of order $9$ exists ([[grp.sylow.existence]]) and has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). By Cauchy's theorem there is an involution $b$; $P \cap \langle b \rangle = \lbrace e \rbrace$ by the orders, so $G \cong P \rtimes \langle b \rangle$, with $b$ acting by conjugation, by part 1 of [[grp.classification.order-p-squared-q-scheme]] ($p = 3$, $q = 2$). The automorphism $\beta = (v \mapsto b v b^{-1})$ of $P$ satisfies $\beta^2 = \mathrm{id}$, as $b^2 = e$. As $\mathrm{Aut}(C_2)$ is trivial, two actions of $\langle b \rangle$ are equivalent exactly when their automorphisms are conjugate in $\mathrm{Aut}(P)$ (part 2 of the scheme). By [[grp.pgroups.order-p-squared]], $P$ is $C_9$ or $C_3 \times C_3$.

*Case $P = C_9 = \langle a \rangle$.* The twist $t$ of $b$ satisfies $t^2 \equiv 1 \pmod 9$, so $9$ divides $(t - 1)(t + 1)$. The two factors differ by $2$, so $3$ divides at most one of them, and $9$ divides that one: $t \equiv 1$ or $t \equiv -1 \pmod 9$. If $t \equiv 1$, then $a$ and $b$ commute and $ab$ has order $18$ ([[grp.foundations.commuting-coprime-orders]]), so $G \cong C_{18}$. If $t \equiv -1$, then $G$ has an element $a$ of order $9$ and an involution inverting it, so $G \cong D_9$ ([[grp.classification.dihedral-from-inverting-involution]]).

*Case $P = C_3 \times C_3$.* Write $P$ additively as the plane $\mathbb{F}_3^2$; its automorphisms are the invertible matrices, $\mathrm{Aut}(P) = GL_2(\mathbb{F}_3)$ ([[grp.pgroups.elementary-abelian]]), and $\beta$ is a matrix $M$ with $M^2 = I$. Since $2$ is invertible in $\mathbb{F}_3$ (with inverse $2$), every vector splits as

$$v = v_+ + v_-, \qquad v_+ = 2(v + Mv), \qquad v_- = 2(v - Mv),$$

and $M v_+ = 2(Mv + v) = v_+$, $M v_- = 2(Mv - v) = -v_-$, using $M^2 = I$. A vector with $Mv = v$ and $Mv = -v$ has $2v = 0$, so $v = 0$. So $\mathbb{F}_3^2 = E_+ \oplus E_-$, where $E_\pm = \lbrace v : Mv = \pm v \rbrace$. A basis made of a basis of $E_+$ followed by one of $E_-$ makes $M$ diagonal with entries $\pm 1$, so $M$ is conjugate in $GL_2(\mathbb{F}_3)$ to exactly one of

$$I, \qquad \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad -I ,$$

according as $\dim E_+ = 2, 1, 0$; conjugate matrices have eigenspaces of the same dimensions, so no two of the three are conjugate. By part 2 of the scheme, conjugate matrices give isomorphic groups. So $G$ is isomorphic to one of three groups:

- $M = I$: $b$ is central, $G \cong P \times C_2 = C_3 \times C_3 \times C_2 \cong C_6 \times C_3$ ([[grp.products.crt]]).
- $M = \mathrm{diag}(1, -1)$: in the basis, $P = \langle u \rangle \times \langle w \rangle$ with $b$ fixing $u$ and inverting $w$. The subgroup $S = \langle w, b \rangle$ is $\langle w \rangle \langle b \rangle$, a set of $3 \cdot 2 = 6$ elements (it is a subgroup because $b$ normalises $\langle w \rangle$, and the product formula counts it), and it has an involution inverting an element of order $3$, so $S \cong D_3 = S_3$ ([[grp.classification.dihedral-from-inverting-involution]], [[grp.zoo.s3]]). The element $u$ is central (it commutes with $P$ and with $b$), $S$ is normalised by $u$, $w$ and $b$, hence normal, and $\langle u \rangle \cap S = \lbrace e \rbrace$, as the elements of order $3$ of $S$ lie in $\langle w \rangle$. So $G \cong C_3 \times S_3$ ([[grp.products.internal-direct-product]]).
- $M = -I$: $b$ inverts every element of $P$, and $G$ has the same normal subgroup, complement and action as $\mathrm{Dih}(C_3 \times C_3)$, so $G \cong \mathrm{Dih}(C_3 \times C_3)$ ([[grp.classification.split-data-determine-group]]).

*Exactly one.* The five groups are different by the table: $C_{18}$ and $D_9$ have a cyclic Sylow $3$-subgroup and the other three do not; $C_{18}$ is abelian and $D_9$ is not; among the other three the centres have orders $18$, $3$ and $1$. These centres are read off the actions: $b$ commutes with everything when it acts as the identity, and $C_{18}$ and $C_6 \times C_3$ are abelian; $D_9$ has trivial centre, as an element $a^k b$ does not commute with $a$ and $a^k$ commutes with $b$ only when $a^{-k} = a^k$, that is $k \equiv 0 \pmod 9$; for $M = \mathrm{diag}(1, -1)$ an element $v b^j$ is central only if $j = 0$ (as $b$ moves $w$) and $Mv = v$, so the centre is $\langle u \rangle$; for $M = -I$ the only vector with $-v = v$ is $0$, so the centre is $\lbrace e \rbrace$. The counts of involutions in the table follow in the same way: an element $v b$ outside $P$ has square $v \cdot M v$ (written additively, $v + Mv$), which is $0$ for every $v$ when $M = -I$, for the $3$ vectors of $E_-$ when $M = \mathrm{diag}(1, -1)$, and only for $v = 0$ when $M = I$; for $P = C_9$, $(a^k b)^2 = a^{k(1 + t)}$, which is $e$ for all $k$ when $t \equiv -1$ and only for $k = 0$ when $t \equiv 1$. A group of odd order $9$ has no involutions, so these are all of them. $\blacksquare$

*Uses.* [[grp.sylow.existence]], [[grp.cosets.index-two-normal]], [[grp.actions.cauchy]], [[grp.classification.order-p-squared-q-scheme]], [[grp.pgroups.order-p-squared]], [[grp.pgroups.elementary-abelian]], [[grp.foundations.commuting-coprime-orders]], [[grp.classification.dihedral-from-inverting-involution]], [[grp.products.crt]], [[grp.products.internal-direct-product]], [[grp.classification.split-data-determine-group]], [[grp.zoo.s3]].
*Packaging.* Direct, by cases on $P$ and on the canonical form.

<!-- unit: kind=proof id=grp.classification.order-18.proof-fixed-and-inverted-parts of=grp.classification.order-18 check=attacked -->
**Proof B: split $P$ into the part $b$ fixes and the part $b$ inverts.**

*Idea.* For an abelian group $P$ of odd order and an automorphism $\beta$ with $\beta^2 = \mathrm{id}$, $P$ is the direct product of the elements $\beta$ fixes and the elements $\beta$ inverts. The sizes of the two parts, which multiply to $9$, decide the group, for $C_9$ and for $C_3 \times C_3$ at once.

Let $P$, $b$ and $\beta$ be as in Proof A. Let $P_+ = \lbrace v \in P : \beta(v) = v \rbrace$ and $P_- = \lbrace v \in P : \beta(v) = v^{-1} \rbrace$; both are subgroups, since $P$ is abelian and $\beta$ is a homomorphism. For $v \in P$ put $f = v \beta(v)$ and $g = v \beta(v)^{-1}$. Then $\beta(f) = \beta(v) v = f$ and $\beta(g) = \beta(v) v^{-1} = g^{-1}$, using $\beta^2 = \mathrm{id}$ and that $P$ is abelian; so $f \in P_+$, $g \in P_-$, and $fg = v^2$. As $v^9 = e$, $v = v^{10} = (v^2)^5 = f^5 g^5 \in P_+ P_-$. So $P = P_+ P_-$. An element of $P_+ \cap P_-$ has $v = v^{-1}$, so $v^2 = e$ and, $P$ having odd order, $v = e$. Hence $P = P_+ \times P_-$ and $|P_+| \cdot |P_-| = 9$ ([[grp.cosets.product-formula]]).

- $|P_-| = 1$: $b$ fixes $P$, so it is central, and $G = P \times \langle b \rangle$ ([[grp.products.internal-direct-product]]), which is $C_9 \times C_2 \cong C_{18}$ or $C_3 \times C_3 \times C_2 \cong C_6 \times C_3$ ([[grp.products.crt]]).
- $|P_-| = 9$: $b$ inverts every element of $P$. If $P = C_9$, $G \cong D_9$ as in Proof A; if $P = C_3 \times C_3$, $G$ has the same normal subgroup, complement and action as $\mathrm{Dih}(C_3 \times C_3)$, so $G \cong \mathrm{Dih}(C_3 \times C_3)$ ([[grp.classification.split-data-determine-group]]).
- $|P_+| = |P_-| = 3$: then $P$ is not cyclic, since $C_9$ has only one subgroup of order $3$ and $P_+ \cap P_- = \lbrace e \rbrace$. With $P_+ = \langle u \rangle$ and $P_- = \langle w \rangle$, the last part of Proof A's case $M = \mathrm{diag}(1, -1)$ gives $G \cong C_3 \times S_3$.

That the five groups differ is shown as in Proof A. $\blacksquare$

*Uses.* Through the set-up taken from Proof A: [[grp.sylow.existence]], [[grp.cosets.index-two-normal]], [[grp.actions.cauchy]], [[grp.classification.order-p-squared-q-scheme]], [[grp.pgroups.order-p-squared]] (so that $P$ is $C_9$ or $C_3 \times C_3$). In the proof itself: [[grp.cosets.product-formula]], [[grp.products.internal-direct-product]], [[grp.products.crt]], [[grp.classification.dihedral-from-inverting-involution]], [[grp.classification.split-data-determine-group]], [[grp.zoo.s3]].
*Packaging.* Direct, by cases on the sizes of the fixed and the inverted parts.

**Comparing the two proofs.** For $P = C_3 \times C_3$ they are the same idea in two forms: $P_+$ and $P_-$ are the eigenspaces $E_+$ and $E_-$, and $v \mapsto v \beta(v)$ is the projection $v \mapsto v + Mv$ without the factor $2$. Proof A needs the language of matrices and gives the canonical form, which is what generalises to involutions in $GL_n(\mathbb{F}_p)$ and to the count of groups of order $2p^2$ (Exercise 16). Proof B needs no matrices, works for any abelian $P$ of odd order $m$ once the step $v = (v^2)^5$ is replaced by $v = v^{m+1} = (v^2)^{(m+1)/2}$, and treats $C_9$ by the same argument: a cyclic group of prime-power order cannot be the direct product of two non-trivial subgroups, as it has only one subgroup of prime order, so $b$ fixes $C_9$ or inverts it. Proof A reaches the same conclusion for $C_9$ by arithmetic modulo $9$, which is a different idea.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-models-of-order-4p check=attacked -->
**Example (the groups of order $4p$ as twists).** Let $p$ be an odd prime. Each group of the list has an element $a$ of order $p$ generating a normal subgroup, and its Sylow $2$-subgroup acts on $\langle a \rangle$ by conjugation. The five ways it does so:

- $C_{4p} = \langle g \rangle$: $a = g^4$ and $b = g^p$, of orders $p$ and $4$, commute; twist $1$.
- $\mathrm{Dic}_p$: $a = x^2$ and $b = y$, of orders $p$ and $4$, with $y x^2 y^{-1} = x^{-2}$; twist $-1$. The square $b^2 = x^p$ commutes with $a$.
- $F_{4p}$, for $p \equiv 1 \pmod 4$: $a$ and $b$ as in [[grp.classification.f4p]]; twist $i$, of order $4$, so no power of $b$ but $e$ commutes with $a$.
- $C_{2p} \times C_2 \cong C_p \times V_4$: $a$ generates the factor $C_p$, and every element of the Sylow $2$-subgroup $V_4$ commutes with it.
- $D_{2p}$: $a = r^2$ has order $p$; $k = r^p$ is central and $s$ inverts $a$, so the Sylow $2$-subgroup $V_4 = \lbrace e, k, s, ks \rbrace$ acts with $k$ fixing $a$ and $s$, $ks$ inverting it.

The first three are the pairs exhibited in the proof of [[grp.classification.order-4p-by-twist]], which is what makes the twist of an element of order $4$ name the group. The last two show the two ways a Sylow $2$-subgroup $V_4$ can act: with every element fixing $a$, or with a kernel of order $2$; Step 4 of Proof A of [[grp.classification.order-4p]] shows that there are no others up to equivalence. In the first three the centraliser of $\langle a \rangle$ has index $1$, $2$ and $4$ in turn, which is how Proof B of [[grp.classification.order-4p]] sorts the groups; in the last two it has index $1$ and $2$.

<!-- unit: kind=example id=grp.classification.eg-order-20 check=attacked,script -->
**Example (the five groups of order 20).** Here $p = 5 \equiv 1 \pmod 4$, and $i = 2$, as $2^2 = 4 \equiv -1 \pmod 5$. The five groups, with models:

| Group | A model | Twist of $b$ on $a$ | Order of centre | Numbers of elements of orders $1, 2, 4, 5, 10, 20$ |
|---|---|---|---|---|
| $C_{20}$ | integers modulo $20$ | $1$ | $20$ | $1, 1, 2, 4, 4, 8$ |
| $C_{10} \times C_2$ | pairs of integers modulo $10$ and $2$ | $V_4$ fixes $a$ | $20$ | $1, 3, 0, 4, 12, 0$ |
| $D_{10}$ | symmetries of a regular decagon | $V_4$ acts by signs | $2$ | $1, 11, 0, 4, 4, 0$ |
| $\mathrm{Dic}_5$ | $x^{10} = e$, $y^2 = x^5$, $y x y^{-1} = x^{-1}$ | $-1$ | $2$ | $1, 1, 10, 4, 4, 0$ |
| $F_{20}$ | maps $x \mapsto ux + v$ of $\mathbb{F}_5$, $u \ne 0$ | $2$ | $1$ | $1, 5, 10, 4, 0, 0$ |

The rows are the case $p = 5$ of [[grp.classification.order-4p-distinct]]. The group $F_{20}$ is also the subgroup of $S_5$ generated by $(0\,1\,2\,3\,4)$ and $(1\,2\,4\,3)$, acting on $\mathbb{Z}/5$: these are the maps $x \mapsto x + 1$ and $x \mapsto 2x$, since doubling sends $1 \to 2 \to 4 \to 3 \to 1$. In the affine model, $\mu_2 \tau_1 \mu_2^{-1} = \tau_2$, where $\tau_c$ is $x \mapsto x + c$ and $\mu_u$ is $x \mapsto ux$; that is the twist $2$ of the opening pair.

<!-- unit: kind=example id=grp.classification.eg-order-28 check=attacked,script -->
**Example (the four groups of order 28).** Here $p = 7 \equiv 3 \pmod 4$. The orders of $1, 2, 3, 4, 5, 6$ in $(\mathbb{Z}/7)^\times$ are $1, 3, 6, 3, 6, 2$, so no unit has order $4$ and the faithful case is empty. The four groups:

| Group | Twist of $b$ on $a$ | Order of centre | Numbers of elements of orders $1, 2, 4, 7, 14, 28$ |
|---|---|---|---|
| $C_{28}$ | $1$ | $28$ | $1, 1, 2, 6, 6, 12$ |
| $C_{14} \times C_2$ | $V_4$ fixes $a$ | $28$ | $1, 3, 0, 6, 18, 0$ |
| $D_{14}$ | $V_4$ acts by signs | $2$ | $1, 15, 0, 6, 6, 0$ |
| $\mathrm{Dic}_7$ | $-1$ | $2$ | $1, 1, 14, 6, 6, 0$ |

Every group of order $28$ has an element of order $14$. If a Sylow $2$-subgroup is cyclic, its generator can act on $C_7$ only by $\pm 1$, so its square, an involution, commutes with $a$. If it is $V_4$, the homomorphism $V_4 \to \lbrace \pm 1 \rbrace$ given by the action has a kernel of order at least $2$, and an involution in that kernel commutes with $a$. In both cases $a$ times that involution has order $14$.

<!-- unit: kind=example id=grp.classification.eg-order-12-as-4p check=attacked -->
**Example (order 12 read as $4p$: where the proof breaks).** Take $p = 3$. Step 1 of Proof A of [[grp.classification.order-4p]] needs the number $n_3$ of subgroups of order $3$ to be $1$; it divides $4$ and is $1$ modulo $3$, and now both $1$ and $4$ qualify, because $4 \equiv 1 \pmod 3$. This is the only prime for which the step fails: $4 \equiv 1 \pmod p$ means $p \mid 3$.

- If $n_3 = 1$, the rest of the proof runs unchanged and, as $3 \equiv 3 \pmod 4$, gives four groups: $C_{12}$, $C_6 \times C_2$, $D_6$ and $\mathrm{Dic}_3$.
- If $n_3 = 4$, the group is $A_4$ ([[grp.classification.order-12-normal-sylow]]), in which the four subgroups of order $3$ are not normal and the Sylow $2$-subgroup $V_4$ is.

In the language of [[grp.classification.order-p-squared-q-scheme]], with $p = 2$ and $q = 3$, $A_4$ comes from run 1: $C_3$ acting on $N = V_4$ through $\mathrm{Aut}(V_4)$, which has order $6$. For a prime $\ell \ge 5$, the order $4\ell = 2^2 \ell$ is the scheme with $p = 2$ and $q = \ell$, and its run 1, with $H = C_\ell$, gives only abelian groups, because $\ell$ divides neither $|\mathrm{Aut}(C_4)| = 2$ nor $|\mathrm{Aut}(V_4)| = 6$, so every homomorphism from $C_\ell$ to either is trivial. So the five groups of order $12$ ([[grp.classification.order-12]]) are the four of the theorem with $p = 3$, together with $A_4$.

<!-- unit: kind=example id=grp.classification.eg-order-45-and-75 check=attacked -->
**Example (orders 45 and 75).** *Order $45 = 3^2 \cdot 5$.* The number of subgroups of order $5$ divides $9$ and is $1$ modulo $5$: of $1, 3, 9$ only $1$ qualifies. The number of subgroups of order $9$ divides $5$ and is $1$ modulo $3$: of $1, 5$ only $1$. So both Sylow subgroups are normal, they meet in $e$, and $G$ is their direct product ([[grp.products.internal-direct-product]]). A group of order $9$ is $C_9$ or $C_3 \times C_3$, so $G$ is $C_{45}$ or $C_{15} \times C_3$: two groups, both abelian, told apart by an element of order $45$. In the scheme, no non-trivial action exists in either run: $5$ divides neither $|\mathrm{Aut}(C_9)| = 6$ nor $|GL_2(\mathbb{F}_3)| = 48$, and a group of order $9$ has no non-trivial homomorphism to $\mathrm{Aut}(C_5)$, of order $4$.

*Order $75 = 3 \cdot 5^2$.* The number of subgroups of order $25$ divides $3$ and is $1$ modulo $5$, so it is $1$, and every group of order $75$ arises in run 1, with $N$ of order $25$. Run 2 gives only the two abelian groups, as a group of order $25$ has no non-trivial homomorphism to $\mathrm{Aut}(C_3)$, of order $2$. The number of subgroups of order $3$ divides $25$ and is $1$ modulo $3$, so it is $1$ or $25$; both happen. Let $N$ be the normal subgroup of order $25$ and $H = \langle c \rangle$ of order $3$.

- $N = C_{25}$: $\mathrm{Aut}(C_{25})$ has order $20$, the number of units modulo $25$ (the residues not divisible by $5$), which $3$ does not divide, so the action is trivial and $G \cong C_{75}$.
- $N = C_5 \times C_5$: $\mathrm{Aut}(N) = GL_2(\mathbb{F}_5)$ has order $(25 - 1)(25 - 5) = 480 = 2^5 \cdot 3 \cdot 5$ ([[grp.linear.order-of-gl]]). The trivial action gives $C_{15} \times C_5$. The matrix
$$M = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}, \qquad M^2 = \begin{pmatrix} -1 & 1 \\ -1 & 0 \end{pmatrix}, \qquad M^3 = I,$$
has order $3$, so $c \mapsto M$ defines a non-trivial action and a non-abelian group $(C_5 \times C_5) \rtimes C_3$. Since $M \ne I$ and $M^3 - I = (M - I)(M^2 + M + I) = 0$ with $M - I$ invertible (its determinant is $(-1)(-2) - (-1)(1) = 3 \ne 0$ in $\mathbb{F}_5$), $M^2 + M + I = 0$; so for $v \in N$, $(v, c)^3 = (v + Mv + M^2 v, e) = (0, e)$, and likewise $(v, c^2)^3$ is the identity. So all $50$ elements outside $N$ have order $3$, the $24$ elements of $N$ other than $e$ have order $5$, there are $25$ subgroups of order $3$, and the centre is $\lbrace e \rbrace$: a central element $(v, c^j)$ commutes with $(0, c)$, which forces $Mv = v$ and so $v = 0$, as $M - I$ is invertible; and $(0, c^j)$ commutes with every $(w, e)$ only if $M^j w = w$ for all $w$, that is $M^j = I$ and $j = 0$.

Exercise 15 shows that every non-trivial action gives this same group, so there are three groups of order $75$.

<!-- unit: kind=false-statement id=grp.classification.false-4p-normal-sylow-p check=attacked -->
**False: "in a group of order $4p$, with $p$ an odd prime, the subgroup of order $p$ is normal."**

*Why it is tempting.* Step 1 of Proof A of [[grp.classification.order-4p]] proves it from the count $n_p \mid 4$, $n_p \equiv 1 \pmod p$, and the count looks the same for every odd prime.

*Witness.* $A_4$, of order $12 = 4 \cdot 3$, has four subgroups of order $3$, none of them normal ([[grp.zoo.a4]]).

*Where the argument fails.* The divisor $4$ of $4$ is congruent to $1$ modulo $3$. For an odd prime $p$, $4 \equiv 1 \pmod p$ only when $p = 3$, so $A_4$ is the only witness: for $p \ge 5$ the statement is true.

<!-- unit: kind=false-statement id=grp.classification.false-4p-count-constant check=attacked -->
**False: "the number of groups of order $4p$ is the same for all primes $p \ge 5$."**

*Why it is tempting.* Proof A of [[grp.classification.order-4p]] runs the same steps for every $p \ge 5$, and at orders $2p$ and $p^2$ the count does not depend on $p$.

*Witness.* There are five groups of order $20$ ([[grp.classification.eg-order-20]]) and four of order $28$ ([[grp.classification.eg-order-28]]).

*Where the argument fails.* The steps are the same, but Step 3 counts the solutions of $t^4 \equiv 1 \pmod p$ of order $4$, and there are two of them when $4 \mid p - 1$ and none otherwise. The count is $4$ or $5$ according to $p$ modulo $4$.

<!-- unit: kind=false-statement id=grp.classification.false-larger-prime-normal check=attacked -->
**False: "in a group of order $p^2 q$, the Sylow subgroup for the larger of the two primes is normal."**

*Why it is tempting.* At order $pq$ the subgroup of the larger prime is always normal, and at order $p^2 q$ with $p > q$ the subgroup of order $p^2$ is too: its number divides $q$ and is $1$ modulo $p$, and $1 < q < p$.

*Witness.* $A_4$, of order $2^2 \cdot 3$: the larger prime is $3$, and $A_4$ has four subgroups of order $3$, none normal.

*Where the argument fails.* When $q > p$, the number $n_q$ divides $p^2$ and is $1$ modulo $q$, so it is $1$, $p$ or $p^2$. The value $p$ is excluded, as $1 < p < q$. But $p^2 \equiv 1 \pmod q$ means $q \mid (p - 1)(p + 1)$, so $q \mid p + 1$ (as $q > p - 1 \ge 1$), and with $q > p$ that forces $q = p + 1$, so $p = 2$ and $q = 3$. Order $12$ is the only exception, and $A_4$ is the only group that realises it.

<!-- unit: kind=false-statement id=grp.classification.false-order-20-element-of-order-10 check=attacked,script -->
**False: "every group of order $20$ has an element of order $10$."**

*Why it is tempting.* The subgroup $P$ of order $5$ is normal and every group of order $20$ has a subgroup of order $10$ containing it, so it seems that an involution should commute with an element of order $5$, as happens in four of the five groups.

*Witness.* $F_{20}$: its elements have orders $1$, $2$, $4$, $5$ only ([[grp.classification.eg-order-20]]).

*Where the argument fails.* An involution of $F_{20}$ is $a^k b^2$, and it acts on $P$ by $i^2 = -1$: it inverts every element of order $5$ and commutes with none. The subgroup of order $10$ is $\langle a, b^2 \rangle \cong D_5$, not $C_{10}$. An element of order $10$ would be the product of commuting elements of orders $2$ and $5$, and no such pair exists.

<!-- unit: kind=false-statement id=grp.classification.false-order-18-trivial-centre-dihedral check=attacked,script -->
**False: "a group of order $18$ with trivial centre is the dihedral group $D_9$."**

*Why it is tempting.* At order $2p$ the only group with trivial centre is $D_p$, and a group of order $18$ is also a normal subgroup of index $2$ with an involution acting on it.

*Witness.* $\mathrm{Dih}(C_3 \times C_3)$: its centre is $\lbrace e \rbrace$ and it has $9$ involutions, like $D_9$, but its elements have orders $1$, $2$, $3$ only, while $D_9$ has elements of order $9$.

*Where the argument fails.* The argument for $2p$ uses that the normal subgroup is cyclic, so that "acting without fixed points" means "inverting a generator". A group of order $9$ need not be cyclic, and inversion on $C_3 \times C_3$ gives a second group with trivial centre.

<!-- unit: kind=false-statement id=grp.classification.false-inequivalent-actions-differ check=attacked,script -->
**False: "two inequivalent homomorphisms $H \to \mathrm{Aut}(N)$ give non-isomorphic semidirect products"** (part 2 of [[grp.classification.order-p-squared-q-scheme]] without the hypothesis on the orders).

*Why it is tempting.* It is the "only if" half of part 2, and its proof seems to use only that an isomorphism respects the two factors.

*Witness.* $N = D_4$, with rotation $r$ and reflection $s$, and $H = \langle h \rangle \cong C_2$. Let $\varphi$ be trivial and let $\psi(h)$ be conjugation by $s$, $n \mapsto s n s^{-1}$, which is an automorphism of order $2$ (it sends $r$ to $r^{-1}$). They are not equivalent: $\mathrm{Aut}(C_2)$ is trivial, so $(\ast)$ would say $\psi(h) = \alpha \circ \mathrm{id} \circ \alpha^{-1} = \mathrm{id}$, which is false. Yet the map $f(n, h^j) = (n s^j, h^j)$ is an isomorphism from $N \rtimes_\psi H$ to $N \times H$: with $j, k \in \lbrace 0, 1 \rbrace$,
$$f\big((n, h^j)(n', h^k)\big) = f\big(n s^j n' s^{-j},\ h^{j+k}\big) = \big(n s^j n' s^{k},\ h^{j+k}\big) = f(n, h^j)\, f(n', h^k),$$
using $s^{-j} s^{j+k} = s^k$, and $f$ is a bijection with inverse $(m, h^j) \mapsto (m s^{-j}, h^j)$. Both groups are $D_4 \times C_2$.

*Where the argument fails.* The proof needs the image of $\lbrace (e, h^j) \rbrace$ to be conjugate to the complement $\lbrace (e, h^j) \rbrace$ of the other group. Here $|N| = 8$ and $|H| = 2$ are powers of the same prime, the complement is not a Sylow subgroup, and Sylow's theorem gives nothing: $f$ sends the complement to $\lbrace (e, e), (s, h) \rbrace$, which is not conjugate in $D_4 \times C_2$ to $\lbrace (e, e), (e, h) \rbrace$, as $(e, h)$ is central and $(s, h)$ is not.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List the groups of order $44$ and the groups of order $52$ up to isomorphism. For each non-abelian one, give how an element of order $4$, or the subgroup $V_4$, acts on an element $a$ of order $11$ or $13$.

<details>
<summary>Solution</summary>

**Answer.** Order $44 = 4 \cdot 11$, with $11 \equiv 3 \pmod 4$: four groups, $C_{44}$, $C_{22} \times C_2$, $D_{22}$ and $\mathrm{Dic}_{11}$. Order $52 = 4 \cdot 13$, with $13 \equiv 1 \pmod 4$: five groups, $C_{52}$, $C_{26} \times C_2$, $D_{26}$, $\mathrm{Dic}_{13}$ and $F_{52}$.

The actions: in $D_{22}$ and $D_{26}$, $V_4$ acts with one involution in the kernel and the other two inverting $a$. In $\mathrm{Dic}_{11}$ and $\mathrm{Dic}_{13}$, $b$ of order $4$ acts by $b a b^{-1} = a^{-1}$, so $b^2$ fixes $a$. In $F_{52}$, $b$ acts by $b a b^{-1} = a^5$: the elements of order $4$ modulo $13$ are $5$ and $8$, since $5^2 = 25 \equiv -1$ and $8 = -5$. For $11$ there is no element of order $4$: the solutions of $t^4 \equiv 1 \pmod{11}$ are only $1$ and $10$, since the units modulo $11$ form a cyclic group of order $10$ and $\gcd(4, 10) = 2$.

Both primes are at least $5$, so [[grp.classification.order-4p]] applies, and the number of groups is decided by the prime modulo $4$.

**Techniques.** None from the registry. The solution applies the theorem on order $4p$ and finds a square root of $-1$ modulo $13$.

**Where else.** The same reading-off of a classification for a new prime appears in [[x.grp.classification.orders-2p-pq-and-p-squared.01]] for orders $pq$, and in [[grp.classification.order-30]] for orders $2 \cdot 3 \cdot 5$ and its relatives.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) Every group of order $28$ has a normal subgroup of order $7$.
(b) Every group of order $28$ has a normal subgroup of order $4$.
(c) Every group of order $20$ has a normal subgroup of order $10$.
(d) Every group of order $18$ has a normal subgroup of order $9$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

*(a)* The number of subgroups of order $7$ divides $4$ and is $1$ modulo $7$, so it is $1$, and a Sylow subgroup that is the only one of its order is normal.

*(b)* In $D_{14}$, a subgroup of order $4$ is $\lbrace e, r^7, s, r^7 s \rbrace$, and conjugating $s$ by $r$ gives $r s r^{-1} = r \cdot r s = r^2 s$, which is not in it. The subgroups of order $4$ are conjugate, so if one is not normal, none is. ($\mathrm{Dic}_7$ is a second witness: $x y x^{-1} = x^2 y \notin \langle y \rangle$.)

*(c)* The number of subgroups of order $5$ divides $4$ and is $1$ modulo $5$, so it is $1$, and that subgroup $P$ is normal. The quotient $G/P$ has order $4$, so it has an element of order $2$ (Cauchy's theorem), and the subgroup it generates, of order $2$, is the image of a subgroup $H$ of $G$ with $P \le H$ and $|H| = 2 \cdot 5 = 10$ ([[grp.homs.correspondence]]). A subgroup of index $2$ is normal.

*(d)* A subgroup of order $9$ exists by Sylow's theorem and has index $2$, so it is normal.

**Techniques.** [[tech.narrow-the-sylow-count]] in (a); [[tech.lift-from-a-quotient]] in (c).

**Where else.** Lifting subgroups from $G/P$ also counts the subgroups of index $2$ in Exercise 14; counting Sylow subgroups to force normality starts [[grp.sylow.order-pq]] and [[grp.classification.order-30]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** For a residue $t$ with $t^8 \equiv 1 \pmod{17}$, let $G_t$ be the semidirect product $C_{17} \rtimes C_8$ in which a generator $b_t$ of $C_8$ acts on a generator $a_t$ of $C_{17}$ by $b_t a_t b_t^{-1} = a_t^t$. True or false? Give a proof or a reason for each.

(a) $G_2 \cong G_8$.
(b) $G_2 \cong G_4$.
(c) $G_2 \cong G_{15}$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

The powers $2^1, \dots, 2^8$ modulo $17$ are $2, 4, 8, 16, 15, 13, 9, 1$. So $2$ has order $8$, $8 = 2^3$, $15 = 2^5$, and $4 = 2^2$ has order $4$; all four residues satisfy $t^8 \equiv 1$, so the groups exist. In each $G_t$ the subgroup $\langle a_t \rangle$, of order $17$, is the normal factor, $b_t$ has order $8$, the two cyclic subgroups meet only in $e$, and $|G_t| = 136$; so $G_t$, $a_t$, $b_t$ satisfy the hypotheses of [[grp.classification.twist-determines-the-group]] with $m = 17$ and $n = 8$.

*(a)* In $G_2$, conjugating by $b_2$ three times gives $b_2^3 a_2 b_2^{-3} = a_2^{2^3} = a_2^8$, and $b_2^3$ has order $8$, since $3$ is coprime to $8$; so the pair $a_2$, $b_2^3$ satisfies the same hypotheses with twist $8$ (this is part 1 of [[grp.classification.twist-up-to-generator-change]], which holds for any $m$ and $n$). Part 3 of [[grp.classification.twist-determines-the-group]], applied to the pair $a_8$, $b_8$ in $G_8$ and the pair $a_2$, $b_2^3$ in $G_2$, both with twist $8$, gives the isomorphism $a_8^k b_8^j \mapsto a_2^k b_2^{3j}$ from $G_8$ to $G_2$. So $G_2 \cong G_8$.

*(c)* In the same way $b_2^5$ has order $8$ and twist $2^5 \equiv 15 \equiv -2$ on $a_2$, so $a_{15}^k b_{15}^j \mapsto a_2^k b_2^{5j}$ is an isomorphism from $G_{15}$ to $G_2$, and $G_2 \cong G_{15}$.

*(b)* Compare the centres. Write $a = a_t$ and $b = b_t$. As $a$ and $b$ generate $G_t$, an element $a^k b^j$ is central exactly when it commutes with $a$ and with $b$. It commutes with $a$ exactly when $b^j a b^{-j} = a^{t^j}$ equals $a$, that is $t^j \equiv 1 \pmod{17}$; it commutes with $b$ exactly when $b a^k b^{-1} = a^{tk}$ equals $a^k$, that is $(t - 1)k \equiv 0$, which for $t \not\equiv 1$ means $k \equiv 0$. So the centre of $G_t$ is $\lbrace b^j : t^j \equiv 1 \rbrace$, with $0 \le j < 8$. For $t = 2$, of order $8$, it is $\lbrace e \rbrace$; for $t = 4$, of order $4$, it is $\lbrace e, b_4^4 \rbrace$. Isomorphic groups have centres of the same order, so $G_2 \not\cong G_4$.

**Techniques.** [[tech.choose-better-generators]] in (a) and (c); [[tech.distinguish-by-an-invariant]] in (b).

**Where else.** The same swap of $b$ for a power of $b$ is [[grp.classification.faithful-c4-on-cp-unique]] here and part 3 of [[grp.classification.twist-up-to-generator-change]] at order $pq$; the centre separates the groups of order $4p$ in [[grp.classification.order-4p-distinct]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) Find the number of conjugacy classes of each of the three non-abelian groups of order $20$. Does it tell them apart? (b) Find two invariants, neither of which counts the elements of some order, that together tell them apart. (c) For the three non-abelian groups of order $18$, is there a single $d$ such that the number of elements of order $d$ tells them apart? If not, give two invariants that do.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_{10}$, $\mathrm{Dic}_5$, $F_{20}$ have $8$, $8$, $5$ classes, so the number of classes does not tell $D_{10}$ from $\mathrm{Dic}_5$. (b) The order of the centre ($2$, $2$, $1$) and whether a Sylow $2$-subgroup is cyclic (no, yes, yes). (c) No; the order of the centre ($1$, $3$, $1$ for $D_9$, $S_3 \times C_3$, $\mathrm{Dih}(C_3 \times C_3)$) and whether there is an element of order $9$ (yes, no, no) together do.

*(a)* An element of the centre is a class by itself, and two elements in one class have the same order.

- $D_{10}$, with $r$ of order $10$: the centre is $\lbrace e, r^5 \rbrace$, two classes. A rotation $r^k$ is conjugate to $r^{-k}$ and to nothing else, since conjugating by a rotation fixes it and conjugating by any reflection $r^m s$ sends it to $r^{-k}$; so the other eight rotations form the four classes $\lbrace r^k, r^{-k} \rbrace$, $k = 1, 2, 3, 4$. For the reflections, $r (r^k s) r^{-1} = r^{k+2} s$ and $s (r^k s) s^{-1} = r^{-k} s$, so conjugation keeps the parity of $k$ and, through powers of $r$, joins all $k$ of one parity: two classes of five. Total $2 + 4 + 2 = 8$.
- $\mathrm{Dic}_5$: the same count works. The centre $\lbrace e, x^5 \rbrace$ gives two classes, the other powers of $x$ the four classes $\lbrace x^k, x^{-k} \rbrace$ (conjugating by a power of $x$ fixes $x^k$, and by any $x^m y$ sends it to $x^{-k}$), and $x (x^k y) x^{-1} = x^{k+1} \cdot x y = x^{k+2} y$ (as $y x^{-1} = x y$), while $y (x^k y) y^{-1} = x^{-k} y$, so the ten elements $x^k y$ fall into two classes of five, by the parity of $k$. Total $8$.
- $F_{20}$, with $b a b^{-1} = a^2$: conjugating by $b$ sends $a^k$ to $a^{2k}$, and $2$ generates the units modulo $5$, so the four elements $a^k$, $k \ne 0$, are one class. The relation $b^j a^{-1} = a^{-2^j} b^j$ gives $a (a^k b^j) a^{-1} = a^{k + 1 - 2^j} b^j$; for $j = 1, 2, 3$, $1 - 2^j \not\equiv 0 \pmod 5$, so conjugating by powers of $a$ runs through all five $a^k b^j$ with that $j$. Elements with different $j$ are not conjugate, since $G/\langle a \rangle$ is abelian and conjugation keeps the coset $b^j \langle a \rangle$. Classes: $\lbrace e \rbrace$, the four $a^k$, and the three cosets of $\langle a \rangle$ other than $\langle a \rangle$ itself: $5$ classes. As a check, $1 + 4 + 5 + 5 + 5 = 20$.

*(b)* The centre has order $2$ in $D_{10}$ and $\mathrm{Dic}_5$ and $1$ in $F_{20}$ (the proof of [[grp.classification.order-4p-distinct]]), and a Sylow $2$-subgroup is $V_4$ in $D_{10}$, which has no element of order $4$, and cyclic in the other two.

*(c)* The element orders of the three groups are, for orders $1, 2, 3, 6, 9$:

- $D_9$: $1, 9, 2, 0, 6$ (rotations $r^k$ of order $3$ or $9$, nine reflections);
- $S_3 \times C_3$: $1, 3, 8, 6, 0$ (a pair $(\sigma, c)$ has order the least common multiple of the orders);
- $\mathrm{Dih}(C_3 \times C_3)$: $1, 9, 8, 0, 0$ (eight elements of order $3$ in $C_3 \times C_3$, nine involutions outside).

For each $d$ two of the three counts agree: $d = 2$ gives $9, 3, 9$; $d = 3$ gives $2, 8, 8$; $d = 6$ gives $0, 6, 0$; $d = 9$ gives $6, 0, 0$. So no single count separates them, though the whole list does. The centres have orders $1$, $3$, $1$ (proof of [[grp.classification.order-18]]), and an element of order $9$ exists only in $D_9$.

**Techniques.** [[tech.act-by-conjugation-on-elements]] in (a); [[tech.distinguish-by-an-invariant]] and [[tech.count-elements-by-order]] in (b) and (c).

**Where else.** The same comparison of invariants proves [[grp.classification.order-12-five-distinct]] and [[grp.classification.order-statistics-complete-up-to-15]]; conjugacy classes are counted to tell groups apart in [[x.grp.classification.five-groups-of-order-12.05]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Each of the following groups has order $20$. Which of the five groups of order $20$ is each?

(a) The group of units modulo $25$, under multiplication.
(b) The subgroup of $S_7$, acting on $\lbrace 0, \dots, 6 \rbrace$, generated by $g = (0\,1\,2\,3\,4)(5\,6)$ and $h = (1\,4)(2\,3)$.
(c) The subgroup of $S_9$, acting on $\lbrace 0, \dots, 8 \rbrace$, generated by $g = (0\,1\,2\,3\,4)$ and $h = (1\,4)(2\,3)(5\,6\,7\,8)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{20}$. (b) $D_{10}$. (c) $\mathrm{Dic}_5$.

*(a)* The units modulo $25$ are the residues not divisible by $5$, so there are $25 - 5 = 20$ of them. The order of $2$ divides $20$. Now $2^4 = 16 \not\equiv 1$ and $2^{10} = 1024 = 41 \cdot 25 - 1 \equiv -1 \pmod{25}$, so the order of $2$ divides neither $4$ nor $10$; the only divisor of $20$ that divides neither is $20$. So $2$ has order $20$, it generates the group, and the group is $C_{20}$.

*(b)* The element $g$ is a product of disjoint cycles of lengths $5$ and $2$, so it has order $10$; $h$ has order $2$. Conjugating a permutation by $h$ relabels its entries by $h$, so $h g h^{-1} = (0\,4\,3\,2\,1)(5\,6) = g^{-1}$. Hence $\langle g \rangle$ is normalised by $g$ and $h$, so it is normal in $G = \langle g, h \rangle$, and $G = \langle g \rangle \langle h \rangle$. Moreover $h \notin \langle g \rangle$: the powers $g^k$ with $k$ odd move $5$, which $h$ fixes, and those with $k$ even are powers of $(0\,1\,2\,3\,4)$, which either fix every point or fix none of $0, \dots, 4$, while $h$ fixes $0$ and moves $1$. So $|G| = 10 \cdot 2 = 20$, and $G$ has an element of order $10$ and an involution inverting it, so $G \cong D_{10}$ ([[grp.classification.dihedral-from-inverting-involution]]).

*(c)* Conjugating a cycle by $h$ relabels its entries by $h$, so $h g h^{-1} = (h(0)\,h(1)\,h(2)\,h(3)\,h(4)) = (0\,4\,3\,2\,1) = g^{-1}$. The element $h$ has order $4$ (the least common multiple of $2$, $2$, $4$), and $h^2 = (5\,7)(6\,8)$ commutes with $g$, their supports being disjoint; it also commutes with $h$. So $h^2$ is a central element other than $e$, and the group is not $F_{20}$. It contains $h$ of order $4$, so it is not $D_{10}$ or $C_{10} \times C_2$, and it is not abelian since $h g h^{-1} \ne g$, so it is not $C_{20}$. The group has order $20$: $\langle g \rangle$ is normalised by $g$ and $h$, so it is normal in $G = \langle g, h \rangle$, and $G = \langle g \rangle \langle h \rangle$, where $\langle g \rangle \cap \langle h \rangle = \lbrace e \rbrace$ because the powers $h, h^2, h^3$ move the point $5$ and no power of $g$ does. So $G$ has $5 \cdot 4 = 20$ elements, and the only group left is $\mathrm{Dic}_5$.

**Techniques.** [[tech.conjugate-by-relabelling]] in (b) and (c); [[tech.recognise-a-dihedral-group]] in (b); [[tech.eliminate-from-a-complete-list]] in (c).

**Where else.** Groups met as permutations or as units are named from a complete list in [[grp.classification.eg-recognise-from-order-statistics]] and the mixed sheet at the end of this cluster; a group of units modulo $n$ is named in [[x.grp.classification.order-8.01]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** For each part, give an example or prove that none exists.

(a) A group of order $44$ with no element of order $22$.
(b) A group of order $52$ with no element of order $26$.

<details>
<summary>Solution</summary>

**Answer.** (a) None exists. (b) $F_{52}$.

*(a)* Let $|G| = 44$. The subgroup $P = \langle a \rangle$ of order $11$ is normal ([[grp.classification.order-4p]], part 1). Let $Q$ be a Sylow $2$-subgroup, of order $4$. Every element of $Q$ has order dividing $4$, so its twist on $a$ satisfies $t^4 \equiv 1 \pmod{11}$, and the only solutions are $\pm 1$. If $Q = \langle b \rangle$ is cyclic, $b$ has twist $\pm 1$, so $z = b^2$ is an involution with twist $(\pm 1)^2 = 1$, and it commutes with $a$. If $Q \cong V_4$, squaring gives nothing, since every square in $V_4$ is $e$; instead, the twist is a homomorphism from $Q$ to $\lbrace \pm 1 \rbrace$, a group of order $2$, so its kernel has order at least $2$, and an involution $z$ in the kernel has twist $1$ and commutes with $a$. Either way $a$ and $z$ commute and have coprime orders $11$ and $2$, so $az$ has order $22$.

*(b)* In $F_{52}$, every involution is $a^k b^2$ (the proof of [[grp.classification.order-4p-distinct]]) and inverts $a$, since $b^2$ has twist $5^2 \equiv -1 \pmod{13}$. An element of order $26$ would be the product of commuting elements of orders $13$ and $2$, and no involution commutes with an element of order $13$. So $F_{52}$ has elements of orders $1, 2, 4, 13$ only.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.compute-order-as-lcm]].

**Where else.** The same squaring argument is [[grp.classification.pair-order-20-and-order-28]], Case 2; the witness in (b) has the same shape as [[grp.classification.false-order-20-element-of-order-10]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Prove that every group of order $99$ and every group of order $175$ is abelian, and list the groups of each order.

<details>
<summary>Solution</summary>

**Answer.** Order $99$: $C_{99}$ and $C_{33} \times C_3$. Order $175$: $C_{175}$ and $C_{35} \times C_5$.

*Order $99 = 3^2 \cdot 11$.* The number of subgroups of order $11$ divides $9$ and is $1$ modulo $11$; of $1, 3, 9$, only $1$. The number of subgroups of order $9$ divides $11$ and is $1$ modulo $3$; $11 \equiv 2$, so it is $1$. So both Sylow subgroups $P$ (order $9$) and $Q$ (order $11$) are normal. They meet in $e$, by their orders, and $|PQ| = 99$, so $G$ is the internal direct product $P \times Q$ ([[grp.products.internal-direct-product]]). Both factors are abelian (order $p^2$ and order $p$), so $G$ is abelian, and $G \cong C_9 \times C_{11} \cong C_{99}$ or $C_3 \times C_3 \times C_{11} \cong C_{33} \times C_3$.

*Order $175 = 5^2 \cdot 7$.* The number of subgroups of order $7$ divides $25$ and is $1$ modulo $7$; of $1, 5, 25$, only $1$, as $25 = 21 + 4$. The number of subgroups of order $25$ divides $7$ and is $1$ modulo $5$; $7 \equiv 2$, so it is $1$. As before $G$ is the direct product of an abelian group of order $25$ and $C_7$: $C_{175}$ or $C_{35} \times C_5$.

In each order the two groups differ, since only the first has an element of order $99$, or $175$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.recognise-a-product-from-inside]].

**Where else.** The same two counts settle order $45$ in [[grp.classification.eg-order-45-and-75]] and order $15$ in [[grp.classification.eg-order-15]]; the general statement for two primes is [[grp.sylow.order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $p$ be an odd prime and $Z$ the centre of $\mathrm{Dic}_p$. Prove that $\mathrm{Dic}_p / Z$ is isomorphic to $D_p$, but that no subgroup of $\mathrm{Dic}_p$ is isomorphic to $D_p$.

<details>
<summary>Solution</summary>

By the proof of [[grp.classification.order-4p-distinct]], $Z = \lbrace e, z \rbrace$ with $z = x^p$, and $z$ is the only involution of $\mathrm{Dic}_p$. The centre is a normal subgroup. Let $\bar g$ denote the image of $g$ in $\bar G = \mathrm{Dic}_p / Z$, a group of order $4p / 2 = 2p$ ([[grp.cosets.quotient-group]]). Then:

- $\bar x$ has order $p$: $\bar x^k = \bar e$ exactly when $x^k \in Z = \lbrace e, x^p \rbrace$, that is when $p \mid k$.
- $\bar y$ has order $2$: $\bar y^2$ is the image of $y^2 = z$, which is $\bar e$, and $\bar y \ne \bar e$ because $y \notin Z$.
- $\bar y \bar x \bar y^{-1} = \overline{y x y^{-1}} = \overline{x^{-1}} = \bar x^{-1}$.

So $\bar G$ has order $2p$, an element of order $p \ge 3$ and an involution that inverts it, and $\bar G \cong D_p$ by [[grp.classification.dihedral-from-inverting-involution]].

For the second claim: in $D_p$ the $p$ reflections $r^k s$ are involutions, and $p \ge 3$. A subgroup of $\mathrm{Dic}_p$ isomorphic to $D_p$ would contain $p \ge 3$ involutions of $\mathrm{Dic}_p$, which has only one. So there is none. The quotient map does not split: the involution $\bar y$ of the quotient has no involution of $\mathrm{Dic}_p$ above it, since $y$ and $yz = x^p y$ both have order $4$.

**Techniques.** [[tech.work-in-a-quotient]], [[tech.recognise-a-dihedral-group]]. The second claim compares numbers of involutions, a step too short to tag.

**Where else.** The same quotient for $p = 2$ is $Q_8 / \lbrace \pm 1 \rbrace \cong V_4$ in [[grp.classification.order-8]], where $Q_8$ likewise contains no copy of $V_4$; recognising a dihedral group from an inverted element is [[grp.classification.order-2p]] and Proof B of [[grp.classification.order-4p]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims that every group of order $28$ has an element of order $14$. The conclusion is true, but exactly one step of the argument is wrong. Which, and why?

> (1) Let $|G| = 28$. The number of subgroups of order $7$ divides $4$ and is $1$ modulo $7$, so it is $1$; let $P$ be the normal subgroup of order $7$.
> (2) The quotient $G/P$ has order $4$, so it has an element of order $2$, and the preimage of the subgroup it generates is a subgroup $H$ of $G$ of order $14$ containing $P$.
> (3) The order of $H$ is $2 \cdot 7$ with $2 < 7$, and $2 \not\equiv 1 \pmod 7$; so, by the classification of groups of order $pq$, $H$ is cyclic.
> (4) A generator of $H$ is an element of $G$ of order $14$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

For primes $p < q$, a group of order $pq$ is cyclic when $p$ does not divide $q - 1$; when $p \mid q - 1$ there is also a non-abelian group ([[grp.sylow.order-pq]]). Here $p = 2$ and $q = 7$, and $2$ divides $7 - 1 = 6$, so $H$ may be the non-abelian group $D_7$. The congruence the step tests, $2 \not\equiv 1 \pmod 7$, is the wrong one: it shows that the number of subgroups of order $7$ of $H$, which divides $2$, is $1$, which says nothing about whether $H$ is cyclic.

A witness is $G = D_{14}$, with $r$ of order $14$ and $P = \langle r^2 \rangle$. The quotient $G/P$ has order $4$ and three elements of order $2$, the images of $r$, $s$ and $rs$; their preimages are $\langle r \rangle \cong C_{14}$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. In $\langle r^2, s \rangle$, of order $14$, the reflection $s$ inverts $r^2$, of order $7$, so it is $D_7$ ([[grp.classification.dihedral-from-inverting-involution]]), and not cyclic. So a choice made in step (2) can give an $H$ that step (3) wrongly calls cyclic.

Steps (1) and (2) are sound, and (4) is sound given (3). The conclusion is true for another reason ([[grp.classification.eg-order-28]]): an involution of a Sylow $2$-subgroup commutes with an element $a$ of order $7$, because a generator of order $4$ can act on $\langle a \rangle$ only by $\pm 1$, so its square fixes $a$, and $V_4$ acts through a homomorphism to $\lbrace \pm 1 \rbrace$ with a non-trivial kernel. Then $a$ times that involution has order $14$.

**Techniques.** None from the registry. Each step is tested against the groups of order $28$; the flaw tests the condition for the wrong prime.

**Where else.** The same aim at order $20$, where the conclusion is false, is [[grp.classification.false-order-20-element-of-order-10]]; the condition $p \mid q - 1$ for a non-abelian group of order $pq$ is [[grp.classification.twist-congruence]], part 4.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.10 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $V = \mathbb{F}_3^2$ and let $M, M' \in GL_2(\mathbb{F}_3)$ satisfy $M^2 = M'^2 = I$ and $M' = A M A^{-1}$ for some $A \in GL_2(\mathbb{F}_3)$. Let $G$ be the set of pairs $(v, j)$ with $v \in V$ and $j \in \lbrace 0, 1 \rbrace$, with product $(v, j)(w, k) = (v + M^j w, j + k)$, the second entry taken modulo $2$; let $G'$ be the same with $M'$ in place of $M$. Supply the missing equality, with its reason, in the proof that $f(v, j) = (Av, j)$ is an isomorphism from $G$ to $G'$.

> $f$ is a bijection, with inverse $(u, j) \mapsto (A^{-1} u, j)$. For the product,
> $f\big((v, j)(w, k)\big) = f(v + M^j w, j + k) = (Av + A M^j w,\ j + k) = \ \underline{\qquad}\ = (Av, j)(Aw, k) = f(v, j)\, f(w, k)$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $(Av + M'^j A w,\ j + k)$, and the equality $A M^j w = M'^j A w$ holds because $M'^j = A M^j A^{-1}$ for $j = 0, 1$, so $M'^j A = A M^j$.

For $j = 0$ both sides are $A$; for $j = 1$, $M' A = A M A^{-1} A = A M$. The next equality is the product rule of $G'$, $(Av, j)(Aw, k) = (Av + M'^j A w, j + k)$. This is the step in Proof A of [[grp.classification.order-18]] that lets $\mathrm{diag}(1, -1)$ stand for all twelve matrices of its conjugacy class; the other two canonical forms, $I$ and $-I$, are each alone in their class.

**Techniques.** [[tech.classify-actions-up-to-equivalence]], [[tech.transport-structure-along-an-isomorphism]].

**Where else.** This is the "if" half of part 2 of [[grp.classification.order-p-squared-q-scheme]] with $\beta$ the identity, and of [[grp.products.semidirect-isomorphism-criterion]]; the same move with $\alpha$ the identity is Exercise 3.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.11 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 11.** The lines below, put in the right order, prove that a group of order $28$ whose Sylow $2$-subgroups are cyclic is $C_{28}$ or $\mathrm{Dic}_7$. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $G$ be a group of order $28$ whose Sylow $2$-subgroups are cyclic.
- **B.** The number of subgroups of order $7$ in $G$ divides $4$ and is $1$ modulo $7$, so it is $1$; let $a$ generate this subgroup, which is normal.
- **C.** Let $b$ generate a Sylow $2$-subgroup, so that $b$ has order $4$. As $\langle a \rangle$ is normal, $b a b^{-1} = a^t$ with $t^4 \equiv 1 \pmod 7$.
- **D.** The order of $t$ modulo $7$ divides $4$ and divides $6$, so it divides $2$, and $t \equiv \pm 1 \pmod 7$.
- **E.** The orders $7$ and $4$ are coprime, so $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$. If $t \equiv 1$, $G \cong C_{28}$; if $t \equiv -1$, the pair $a, b$ has the orders and the twist of the pair $x^2, y$ of $\mathrm{Dic}_7$, so $G \cong \mathrm{Dic}_7$.
- **X.** Since $7 \equiv 3 \pmod 4$, the congruence $t^4 \equiv 1 \pmod 7$ has four solutions.
- **Y.** The number of Sylow $2$-subgroups divides $7$ and is odd, so it is $1$, and $\langle b \rangle$ is normal.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines X and Y do not belong.

A introduces $G$; B needs $G$ and produces $a$ with $\langle a \rangle$ normal; C needs $a$ and its normality for the twist to exist, and uses the twist congruence ([[grp.classification.twist-congruence]]); D needs $t$ and uses Lagrange's theorem in the group of units modulo $7$, of order $6$; E needs $t \equiv \pm 1$ and finishes with [[grp.classification.order-4p-by-twist]].

X is false: $t^4 \equiv 1 \pmod 7$ has the two solutions $1$ and $6$, because $\gcd(4, 6) = 2$; four solutions would need $4 \mid 7 - 1$. Y is false: the number of Sylow $2$-subgroups divides $7$ and is odd, so it is $1$ or $7$, and in $\mathrm{Dic}_7$ it is $7$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.take-an-outside-element-and-find-its-relations]].

**Where else.** The same lines with $V_4$ in place of $C_4$ give $C_{14} \times C_2$ and $D_{14}$ (Step 4 of Proof A of [[grp.classification.order-4p]]); with $p = 3$ they are Proof A of [[grp.classification.order-12]] once $A_4$ is set aside.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** For each of the five groups of order $20$, find the number of its Sylow $2$-subgroups.

<details>
<summary>Solution</summary>

**Answer.** $C_{20}$: $1$. $C_{10} \times C_2$: $1$. $D_{10}$: $5$. $\mathrm{Dic}_5$: $5$. $F_{20}$: $5$.

The number divides $5$ and is odd, so it is $1$ or $5$. In an abelian group every subgroup is normal, so the Sylow $2$-subgroup is unique. In the other three, count the elements of $2$-power order and divide.

- $D_{10}$ has no element of order $4$, so a Sylow $2$-subgroup is a copy of $V_4$, made of $e$ and three involutions. The involutions are $z = r^5$, which is central, and the ten reflections $r^k s$. A product of two reflections is $r^k s \cdot r^l s = r^{k - l}$, an involution only when $k - l \equiv 5 \pmod{10}$. So every copy of $V_4$ is $\lbrace e, z, r^k s, r^{k+5} s \rbrace$, and the ten reflections fall into five such pairs: five subgroups.
- $\mathrm{Dic}_5$ has ten elements of order $4$, the $x^k y$; a cyclic subgroup of order $4$ contains exactly two of them, so there are five.
- $F_{20}$ has ten elements of order $4$ (the $a^k b$ and $a^k b^3$), and a Sylow $2$-subgroup is cyclic, as $b$ has order $4$; each contains two elements of order $4$, so there are five.

**Techniques.** [[tech.count-elements-by-order]], [[tech.narrow-the-sylow-count]].

**Where else.** Counting Sylow subgroups through their elements is [[tech.count-elements-until-no-room]] turned around, as in [[grp.classification.order-12-normal-sylow]]; the count for $A_4$ is [[grp.classification.eg-order-12-as-4p]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** For which primes $p < 50$ is there a group of order $4p$ whose centre is $\lbrace e \rbrace$?

<details>
<summary>Solution</summary>

**Answer.** $p = 3, 5, 13, 17, 29, 37, 41$.

*$p = 2$.* A group of order $8$ is a $2$-group, and its centre is not $\lbrace e \rbrace$ ([[grp.pgroups.centre-nontrivial]]).

*$p = 3$.* $A_4$ has trivial centre: a $3$-cycle $c$ fixes one point $k$, and a double transposition $d$ moves $k$, so $d c d^{-1}$ fixes $d(k) \ne k$ and differs from $c$; and a double transposition is not central, since $(1\,2\,3)$ conjugates $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$.

*$p \ge 5$.* By [[grp.classification.order-4p]] and the table of [[grp.classification.order-4p-distinct]], the only group of order $4p$ with trivial centre is $F_{4p}$, which exists exactly when $p \equiv 1 \pmod 4$. The primes below $50$ that are $1$ modulo $4$ are $5, 13, 17, 29, 37, 41$.

The answer is the primes $p \equiv 1 \pmod 4$ together with $p = 3$, whose exceptional group $A_4$ is again the one without centre.

**Techniques.** [[tech.eliminate-from-a-complete-list]], [[tech.search-the-small-groups-first]].

**Where else.** The same mixture of a general rule and the exception at $p = 3$ appears in [[grp.classification.false-4p-normal-sylow-p]]; trivial centres are compared across a table in [[grp.classification.eg-table-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $p \ge 5$ be prime and $G$ a group of order $4p$. (a) Prove that the number of subgroups of index $2$ of $G$ is $1$ if a Sylow $2$-subgroup of $G$ is cyclic and $3$ if it is not; in particular there is at least one. (b) Show that some group of order $12$ has no subgroup of index $2$.

<details>
<summary>Solution</summary>

*(a)* Let $P$ be the normal subgroup of order $p$ ([[grp.classification.order-4p]], part 1) and $Q$ a Sylow $2$-subgroup, of order $4$. As $P \cap Q = \lbrace e \rbrace$ by the orders, the map $Q \to G/P$, $q \mapsto qP$, is an injective homomorphism between groups of order $4$, so $G/P \cong Q$.

A subgroup $H$ of index $2$ contains $P$. Indeed $H$ is normal ([[grp.cosets.index-two-normal]]) and $G/H$ has order $2$, so $g^2 \in H$ for every $g \in G$. Every element of $P$ is a square, because $p$ is odd: for $v \in P$, $v = v^{p+1} = (v^{(p+1)/2})^2$. So $P \le H$.

By the correspondence theorem ([[grp.homs.correspondence]]), $H \mapsto H/P$ is a bijection from the subgroups of $G$ containing $P$ to the subgroups of $G/P$, and $[G : H] = [G/P : H/P]$. So the subgroups of index $2$ of $G$ match the subgroups of index $2$, that is of order $2$, of $G/P \cong Q$. If $Q \cong C_4$ there is one, its only subgroup of order $2$; if $Q \cong V_4$ there are three. For the groups of [[grp.classification.order-4p]]: $C_{4p}$, $\mathrm{Dic}_p$ and $F_{4p}$ have one subgroup of index $2$, and $C_{2p} \times C_2$ and $D_{2p}$ have three.

*(b)* $A_4$ has no subgroup of index $2$. Suppose $H \le A_4$ has index $2$. Then, as in (a), $H$ contains the square of every element. Every $3$-cycle $c$ is a square, $c = (c^2)^2$, since $c^3 = e$; so $H$ contains all eight $3$-cycles and the identity, at least $9$ elements, more than $6$. This is a contradiction. The step of (a) that fails for $A_4$ is the first: its subgroup of order $3$ is not normal, so there is no quotient $G/P$ of order $4$.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.work-in-a-quotient]].

**Where else.** Lifting a subgroup of order $2$ from $G/P$ is Exercise 2(c); that $A_4$ has no subgroup of order $6$ is [[grp.permutations.a4-no-subgroup-of-order-6]]; groups of order twice an odd number have a subgroup of index $2$ by [[grp.classification.twice-odd-index-two]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Prove that there is exactly one non-abelian group of order $75$, up to isomorphism.

<details>
<summary>Solution</summary>

Existence is in [[grp.classification.eg-order-45-and-75]]: the matrix $M$ of order $3$ there gives a non-abelian group $(C_5 \times C_5) \rtimes C_3$. Uniqueness follows.

Let $G$ be non-abelian of order $75$. Its subgroup $N$ of order $25$ is normal (the number of them divides $3$ and is $1$ modulo $5$), and with $H = \langle c \rangle$ of order $3$, $G \cong N \rtimes_\varphi H$ ([[grp.classification.order-p-squared-q-scheme]], part 1). As $G$ is not abelian, $\varphi$ is not trivial. If $N$ were $C_{25}$, $\varphi(c)$ would be an element of order $3$ in $\mathrm{Aut}(C_{25})$, which has order $20$; there is none. So $N = C_5 \times C_5$, $\mathrm{Aut}(N) = GL_2(\mathbb{F}_5)$, and $\varphi(H)$ is a subgroup of order $3$ of $GL_2(\mathbb{F}_5)$.

The order of $GL_2(\mathbb{F}_5)$ is $480 = 2^5 \cdot 3 \cdot 5$ ([[grp.linear.order-of-gl]]), so its subgroups of order $3$ are its Sylow $3$-subgroups, and any two are conjugate ([[grp.sylow.conjugacy]]). Let $\psi$ be a second non-trivial homomorphism $H \to GL_2(\mathbb{F}_5)$. Then $\alpha \varphi(H) \alpha^{-1} = \psi(H)$ for some $\alpha \in GL_2(\mathbb{F}_5)$. So $\alpha \varphi(c) \alpha^{-1}$ is a generator of $\psi(H)$: it is $\psi(c)$ or $\psi(c)^2 = \psi(c^2)$. Let $\beta$ be the identity of $H$ in the first case and $c \mapsto c^2$ in the second. Then $\alpha \varphi(c) \alpha^{-1} = \psi(\beta(c))$, and since both sides are homomorphisms of $c$, $\alpha \varphi(h) \alpha^{-1} = \psi(\beta(h))$ for all $h \in H$. By part 2 of [[grp.classification.order-p-squared-q-scheme]], $N \rtimes_\varphi H \cong N \rtimes_\psi H$. So all non-abelian groups of order $75$ are isomorphic.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.classify-actions-up-to-equivalence]], [[tech.build-a-semidirect-product]], [[tech.do-linear-algebra-over-fp]].

**Where else.** The same use of Sylow's theorem inside an automorphism group, to make all subgroups of order $q$ conjugate, is [[grp.products.unique-nontrivial-action-of-prime]]; Sylow subgroups of $GL_n(\mathbb{F}_p)$ are [[grp.sylow.sylow-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let $p$ be an odd prime. (a) Find, for $p = 3, 5, 7$, the number of conjugacy classes of matrices $M$ with $M^2 = I$ in $GL_2(\mathbb{F}_p)$, and the number of solutions of $t^2 \equiv 1 \pmod{p^2}$. (b) Conjecture the number of groups of order $2p^2$, and prove the conjecture.

<details>
<summary>Solution</summary>

*(a)* For each of $p = 3, 5, 7$: three classes, represented by $I$, $-I$ and $\mathrm{diag}(1, -1)$; and two solutions, $t \equiv \pm 1$. With $p = 3$ these are the data of Proof A of [[grp.classification.order-18]], which found five groups of order $18$.

*(b)* **Conjecture:** for every odd prime $p$ there are exactly five groups of order $2p^2$, namely $C_{2p^2}$, $C_{2p} \times C_p$, $D_{p^2}$, $D_p \times C_p$ and $\mathrm{Dih}(C_p \times C_p)$.

*Proof.* Let $|G| = 2p^2$. A subgroup $P$ of order $p^2$ has index $2$, so it is normal; take an involution $b$, so that $G \cong P \rtimes \langle b \rangle$ with $b$ acting by an automorphism $\theta$ of $P$ with $\theta^2 = \mathrm{id}$.

- $P = C_{p^2}$: the twist satisfies $t^2 \equiv 1 \pmod{p^2}$, so $p^2$ divides $(t - 1)(t + 1)$; the factors differ by $2$ and $p$ is odd, so $p^2$ divides one of them, and $t \equiv \pm 1$. This gives $C_{2p^2}$ and $D_{p^2}$.
- $P = C_p \times C_p = \mathbb{F}_p^2$: $\theta$ is a matrix $M$ with $M^2 = I$. As $2$ is invertible modulo $p$, the splitting $v = \tfrac12(v + Mv) + \tfrac12(v - Mv)$ of Proof A of [[grp.classification.order-18]] works verbatim, so $M$ is conjugate to exactly one of $I$, $\mathrm{diag}(1, -1)$, $-I$, which give $C_p \times C_p \times C_2 \cong C_{2p} \times C_p$, $C_p \times D_p$ and $\mathrm{Dih}(C_p \times C_p)$.

Conjugate matrices give isomorphic groups, by the "if" half of part 2 of [[grp.classification.order-p-squared-q-scheme]] with $\alpha$ the conjugating matrix and $\beta$ the identity; Exercise 10 writes out the case $p = 3$. The five are different: the centres have orders $2p^2$, $2p^2$, $1$, $p$, $1$ (in the order listed in the conjecture), the two abelian ones differ in having an element of order $p^2$, and so do $D_{p^2}$ and $\mathrm{Dih}(C_p \times C_p)$.

A reader might go on to notice that order $8 = 2 \cdot 2^2$ also has five groups, though the proof does not apply there. For $p = 2$ it breaks at two steps: there may be no element of order $2$ outside the subgroup of order $4$ ($Q_8$ has none), so the group need not split; and $2$ is not invertible modulo $2$, so a matrix $M$ with $M^2 = I$ over $\mathbb{F}_2$ need not be diagonalisable, as $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ shows. This proof does not explain why the count at $p = 2$ is also five. The count for $2p^2$ is also an instance of the scheme of [[grp.classification.order-p-squared-q-scheme]] with $q = 2$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.classify-matrices-by-canonical-form]], [[tech.do-linear-algebra-over-fp]].

**Where else.** Tabulating and then proving in [[x.grp.classification.orders-2p-pq-and-p-squared.13]]; canonical forms of matrices in [[grp.zoo.gl2-f3]] and Proof A of [[grp.classification.order-18]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-4p-and-p-squared-q.17 form=true-false marking=rule level=3 check=attacked -->
**Exercise 17.** True or false? Let $p \ne q$ be primes and $G$ a group of order $p^2 q$.

(a) $G$ has a normal subgroup of order $p$ or a normal subgroup of order $q$.
(b) $G$ has a normal subgroup $N$ such that both $N$ and $G/N$ are abelian.
(c) If $p > q$, then $G$ has a normal subgroup of order $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

*(a)* $A_4$, of order $2^2 \cdot 3$. Its four subgroups of order $3$ are not normal ([[grp.zoo.a4]]). Its three subgroups of order $2$, generated by the double transpositions, are not normal either: conjugating by $(1\,2\,3)$ carries $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$, which generates a different one.

*(b)* By [[grp.sylow.order-p2q]], $G$ has a normal Sylow subgroup $N$. If $|N| = p^2$, then $N$ is abelian ([[grp.pgroups.order-p-squared]]) and $G/N$ has prime order $q$, so it is cyclic. If $|N| = q$, then $N$ is cyclic and $G/N$ has order $p^2$, so it is abelian.

*(c)* A witness is the non-abelian group $G = N \rtimes \langle c \rangle$ of order $75 = 5^2 \cdot 3$ of [[grp.classification.eg-order-45-and-75]], with $N = \mathbb{F}_5^2$ and $c$ acting by the matrix $M$ there, which satisfies $M^2 + M + I = 0$. Here $p = 5 > q = 3$. The number of subgroups of order $25$ divides $3$ and is $1$ modulo $5$, so $N$ is the only one and is normal. A subgroup $L$ of order $5$ lies in $N$: its image in $G/N$, a group of order $3$, has order dividing $5$ and $3$, so it is trivial. So $L$ is a line $\mathbb{F}_5 v$ with $v \ne 0$. If $L$ were normal, conjugation by $c$ would carry it to itself, so $Mv = \lambda v$ for some $\lambda \in \mathbb{F}_5$, and then $0 = (M^2 + M + I)v = (\lambda^2 + \lambda + 1)v$, so $\lambda^2 + \lambda + 1 = 0$ in $\mathbb{F}_5$. But for $\lambda = 0, 1, 2, 3, 4$ the values of $\lambda^2 + \lambda + 1$ are $1, 3, 7, 13, 21$, that is $1, 3, 2, 3, 1$ modulo $5$, never $0$. So $G$ has no normal subgroup of order $5$. (It has none of order $3$ either, since it has $25$ subgroups of order $3$; so it is a second witness for (a), with $p > q$.)

The tempting argument is that the subgroup of order $p^2$ is normal when $p > q$, as it is here, and that a normal subgroup should contain a normal subgroup of order $p$. That holds when the subgroup of order $p^2$ is cyclic, since its one subgroup of order $p$ is then carried to itself by every conjugation, but not when it is $C_p \times C_p$ and the action of the subgroup of order $q$ leaves no line fixed.

**Techniques.** [[tech.search-the-small-groups-first]] in (a); [[tech.narrow-the-sylow-count]] and [[tech.do-linear-algebra-over-fp]] in (c).

**Where else.** The witness $A_4$ also refutes [[grp.classification.false-larger-prime-normal]]; statement (b) says that groups of order $p^2 q$ are solvable ([[grp.solvable.solvable-group]]); a matrix with no eigenvector over $\mathbb{F}_p$ also gives [[x.grp.classification.orders-4p-and-p-squared-q.15]] its group.

</details>

## Techniques in this lesson

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$.** Used in Step 1 of Proof A of [[grp.classification.order-4p]], in [[grp.classification.eg-order-45-and-75]], in [[grp.classification.false-larger-prime-normal]], and in Exercises 2, 7, 11, 12, 15 and 17. Where else: [[grp.sylow.order-pq]]; [[grp.classification.order-12-normal-sylow]]; [[grp.classification.order-30]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it only in $e$ whose product is the group.** Used in part 1 of [[grp.classification.order-p-squared-q-scheme]], in Proof B of [[grp.classification.order-4p]] (case $d = 1$), in both proofs of [[grp.classification.order-18]] (the factor $C_3 \times S_3$), and in Exercise 7. Where else: [[grp.products.internal-semidirect-product]]; [[grp.classification.order-12]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation maps the group into the automorphism group of a normal subgroup.** The whole of Proof B of [[grp.classification.order-4p]] reads the group off the homomorphism into $\mathrm{Aut}(P)$ and its kernel; also the opening pair and Exercise 6. Where else: [[grp.classification.twist-congruence]]; [[grp.homs.n-over-c]].

**[[tech.classify-actions-up-to-equivalence]]: actions that differ by automorphisms of either factor give one group.** Part 2 of [[grp.classification.order-p-squared-q-scheme]], Steps 3 and 4 of Proof A of [[grp.classification.order-4p]], Proof A of [[grp.classification.order-18]], and Exercises 10 and 15. Where else: [[grp.products.semidirect-isomorphism-criterion]]; [[grp.classification.order-12]].

**[[tech.build-a-semidirect-product]]: choose a non-trivial homomorphism into an automorphism group.** Used to construct $F_{4p}$ ([[grp.classification.f4p]]), $\mathrm{Dih}(C_3 \times C_3)$, and the non-abelian group of order $75$ ([[grp.classification.eg-order-45-and-75]], Exercise 15). Where else: [[grp.classification.eg-affine-model]]; [[grp.products.semidirect-product]].

**[[tech.do-linear-algebra-over-fp]] and [[tech.classify-matrices-by-canonical-form]].** $C_3 \times C_3$ and $C_5 \times C_5$ are planes over $\mathbb{F}_3$ and $\mathbb{F}_5$, and a matrix $M$ with $M^2 = I$ over $\mathbb{F}_p$, $p$ odd, is diagonal with entries $\pm 1$ in a suitable basis: Proof A of [[grp.classification.order-18]], [[grp.classification.eg-order-45-and-75]] (the relation $M^2 + M + I = 0$), and Exercises 15, 16 and 17. Where else: [[grp.zoo.gl2-f3]]; [[grp.linear.order-of-gl]].

**[[tech.distinguish-by-an-invariant]] and [[tech.count-elements-by-order]].** The tables of [[grp.classification.order-4p-distinct]] and [[grp.classification.order-18]], the examples of orders $20$ and $28$, and Exercises 3 (the centre), 4 and 12. Where else: [[grp.classification.order-12-five-distinct]]; [[grp.classification.order-statistics-complete-up-to-15]].

**[[tech.act-by-conjugation-on-elements]]: the orbits of conjugation are the conjugacy classes, and the fixed points are the centre.** Exercise 4(a) counts the classes of $D_{10}$, $\mathrm{Dic}_5$ and $F_{20}$ by following the orbit of each element under conjugation by the generators. Where else: [[grp.actions.class-equation]]; [[x.grp.classification.five-groups-of-order-12.05]].

**[[tech.separate-existence-completeness-distinctness]]: a classification is three claims.** Each theorem on a single order is stated with its three claims, and the proofs of [[grp.classification.order-4p]] take distinctness from [[grp.classification.order-4p-distinct]] and existence from the constructions. Where else: [[grp.classification.order-12]]; [[grp.classification.order-8]].

**[[tech.take-an-outside-element-and-find-its-relations]].** Proof B of [[grp.classification.order-4p]] (case $d = 2$: $g$ inverts $c$, and $g^2$ is $e$ or $z$) and Exercise 11. Where else: [[grp.classification.order-8]]; [[grp.classification.order-2p]].

**[[tech.recognise-a-dihedral-group]] (proposed).** Step 4 of Proof A and case $d = 2$ of Proof B of [[grp.classification.order-4p]] (with $n = 2p$), both proofs of [[grp.classification.order-18]] ($D_9$ and $S_3$), and Exercises 5(b) and 8. Where else: [[grp.classification.dihedral-from-inverting-involution]]; [[grp.classification.order-12]].

**[[tech.choose-better-generators]] (proposed).** Proof A of [[grp.classification.faithful-c4-on-cp-unique]] ($b$ replaced by $b^3$), Proof A of [[grp.classification.order-4p]] ($\rho = ak$ in place of $a$), and Exercise 3. Where else: [[grp.classification.twist-up-to-generator-change]]; [[grp.classification.order-12]].

**[[tech.eliminate-from-a-complete-list]] (proposed).** Exercises 5 and 13: with the list of five groups of order $20$ in hand, one invariant at a time names the group. Where else: [[grp.classification.order-up-to-15]]; [[grp.classification.order-12]].

**[[tech.realise-inside-a-concrete-group]] and [[tech.conjugate-by-relabelling]].** The opening pair and [[grp.classification.eg-order-20]] model $F_{20}$ by affine maps and inside $S_5$; Exercise 5 conjugates by relabelling to identify subgroups of $S_7$ and $S_9$. Where else: [[grp.classification.eg-affine-model]]; [[grp.zoo.f20]].

**[[tech.lift-from-a-quotient]] and [[tech.work-in-a-quotient]].** Exercise 2(c) lifts a subgroup of order $2$ from $G/P$, and Exercise 14 matches the subgroups of index $2$ of $G$ with those of $G/P$; Exercise 8 recognises $D_p$ in the quotient of $\mathrm{Dic}_p$. Where else: [[grp.homs.correspondence]]; [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]].** Exercises 13 and 17 find their witness in $A_4$, as do two of the false statements ([[grp.classification.false-4p-normal-sylow-p]], [[grp.classification.false-larger-prime-normal]]). Where else: [[grp.classification.order-12-normal-sylow]]; [[grp.zoo.counterexamples]].

**[[tech.compute-order-as-lcm]]: commuting elements of coprime orders multiply to an element of the product order.** Used in Step 4 of Proof A of [[grp.classification.order-4p]] ($\rho = ak$ of order $2p$), in [[grp.classification.eg-order-28]], and in Exercise 6. Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.classification.order-2p]].

**[[tech.transport-structure-along-an-isomorphism]].** Exercise 10 carries the product rule across the change of basis $A$, so that conjugate matrices give isomorphic groups. Where else: [[grp.products.semidirect-isomorphism-criterion]]; [[grp.classification.twist-determines-the-group]].

**[[tech.tabulate-and-guess]].** Exercise 16 tabulates the classes of matrices with $M^2 = I$ for $p = 3, 5, 7$ before conjecturing the count for $2p^2$. Where else: [[x.grp.classification.orders-2p-pq-and-p-squared.13]].

Exercises 1 and 9 use none of these; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Sylow's theorems ([[grp.sylow.counting]], [[grp.sylow.conjugacy]], [[grp.sylow.order-p2q]]) to find a normal factor and to conjugate complements; the semidirect product and its isomorphism criterion ([[grp.products.semidirect-product]], [[grp.products.semidirect-isomorphism-criterion]]); the automorphism groups of $C_p$ and of $C_p \times C_p$ ([[grp.homs.aut-of-cyclic]], [[grp.pgroups.elementary-abelian]]); and from this cluster the twist ([[grp.classification.twist-congruence]], [[grp.classification.twist-determines-the-group]]) and the recognition of dihedral groups ([[grp.classification.dihedral-from-inverting-involution]]).
- **What it specialises and generalises.** [[grp.classification.order-4p]] and [[grp.classification.order-18]] are cases of [[grp.classification.order-p-squared-q-scheme]]. The scheme itself is the criterion [[grp.products.semidirect-isomorphism-criterion]] together with its converse for coprime orders ([[grp.products.semidirect-isomorphism-converse]]), specialised to orders $p^2 q$, where [[grp.sylow.order-p2q]] supplies the normal factor. [[grp.classification.faithful-c4-on-cp-unique]] is part 2 of [[grp.classification.twist-up-to-generator-change]], which holds for any orders $m$ and $n$, applied with $n = 4$ and $k = 3$; the lesson on orders $pq$ made the same move with an element of prime order, and Exercise 3 makes it with one of order $8$.
- **What it contrasts with.** Order $12$ is the case $p = 3$ of order $4p$ and the one prime for which the subgroup of order $p$ can fail to be normal ([[grp.classification.eg-order-12-as-4p]], [[grp.classification.false-4p-normal-sylow-p]]); the count of groups of order $4p$ depends on $p$ modulo $4$ ([[grp.classification.false-4p-count-constant]]), while that of order $2p^2$ does not (Exercise 16).
- **What it illuminates.** $F_{20}$ ([[grp.zoo.f20]]) is the only group of order $20$ with trivial centre and the only one without an element of order $10$; the dicyclic groups ([[grp.zoo.dicn]]) appear as the groups of order $4p$ in which half the group centralises the subgroup of order $p$ and an outside element squares to the central involution.
- **What uses it.** The lesson on the orders $16$ to $31$ later in this cluster takes orders $18$, $20$ and $28$ from here; the mixed sheet at the end of the cluster names groups of these orders from the tables.
- **What it is easily confused with.** The Sylow subgroup for the larger prime need not be normal at order $p^2 q$ ([[grp.classification.false-larger-prime-normal]]), but it is, except at order $12$; a normal subgroup of order $10$ in every group of order $20$ does not give an element of order $10$ ([[grp.classification.false-order-20-element-of-order-10]]); and trivial centre does not single out the dihedral group at order $18$ ([[grp.classification.false-order-18-trivial-centre-dihedral]]). No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined the whole lesson: the front matter, every unit from [[grp.classification.pair-order-20-and-order-28]] through the false statements, Exercises 1 to 17, and the sections on techniques, connections and this record. It did not read the script. It recomputed the tables of orders $20$ and $28$ (element orders and centres), the five groups of order $18$, the counts of Exercise 4(c), the group of Exercise 5(c), $F_{20}$ inside $S_5$, the group of order $75$ ($M^2$, $M^3 = I$, $50$ elements of order $3$, $24$ of order $5$, trivial centre), the classes of matrices with $M^2 = I$ in $GL_2(\mathbb{F}_3)$, the twenty elements of order $3$ and ten conjugate subgroups of order $3$ of $GL_2(\mathbb{F}_5)$, the data of Exercise 16 for $p = 3, 5, 7$, the witness on $D_4$, the Sylow $2$-counts of order $20$ and of $\mathrm{Dic}_7$, the elements of order $22$ and $26$ at orders $44$ and $52$, the five groups of order $2p^2$ for $p = 5, 7$, and the Sylow arithmetic at orders $12$, $45$, $75$, $99$ and $175$, and found them all right. It raised 27 objections: 3 errors, 6 unclear points and 18 nits. Each was checked by re-deriving the mathematics, and where a number was in question by the script or by sympy (the subgroups of order $14$ of $D_{14}$, the classes of $D_{10}$, $\mathrm{Dic}_5$ and $F_{20}$, the groups $C_{17} \rtimes C_8$, the subgroups of index $2$ of the groups of order $4p$ for $p = 5, 7, 13$, the normal subgroups of the group of order $75$), before it was answered. All 27 were accepted, wholly or in part, and are resolved; none is open, and no unit is disputed. Every unit the attacker examined is now marked `attacked`. The three units added in this round, [[grp.classification.dih-cp-cp]], [[grp.classification.order-4p-by-twist]] and [[grp.classification.order-4p-by-twist.proof-exhibit-a-pair]], are marked `none`: their content was in the attacked text (the paragraph defining $\mathrm{Dih}(C_p \times C_p)$ and the example on the groups of order $4p$ as twists), but they were not attacked in their new form. The changes made in this round were not attacked again; the script was rerun on them.

1. `x.grp.classification.orders-4p-and-p-squared-q.09`, *Where else*, *error.* It said that step (4) would be right for a subgroup of order $7$, so that the argument proves that every group of order $28$ has an element of order $14$; but $\mathrm{Aut}(C_7)$ has order $6$ and contains inversion, and in $D_{14}$ the reflection $s$ inverts $r^2$ inside $\langle r^2, s \rangle \cong D_7$. *Fixed:* the exercise was rewritten for objection 14 and the sentence is gone. The new exercise is about order $28$ itself: its solution gives the witness $\langle r^2, s \rangle \cong D_7$ in $D_{14}$ and proves the true conclusion by the argument of [[grp.classification.eg-order-28]].
2. `x.grp.classification.orders-4p-and-p-squared-q.06`, part (a), *error.* "If $Q \cong V_4$, every element of $Q$ is its own square" is false: every square in $V_4$ is $e$. The conclusion survived through the bracketed kernel argument. *Fixed:* the solution now treats the two cases apart: for $Q = \langle b \rangle$ cyclic, $b^2$ has twist $(\pm 1)^2 = 1$; for $Q \cong V_4$, it says that squaring gives nothing and uses the kernel of the homomorphism $Q \to \lbrace \pm 1 \rbrace$, of order at least $2$.
3. [[grp.classification.order-p-squared-q-scheme]], remark after part 3, *error.* "The equivalence classes are a question about $\mathrm{Aut}(N)$: its elements of order dividing $|H|$ up to conjugacy" ignores $\beta$ in $(\ast)$ and makes no sense for non-cyclic $H$; in Step 3 of Proof A on $4p$, $i$ and $-i$ are not conjugate in the abelian group $(\mathbb{Z}/p)^\times$ but are equivalent. *Fixed:* the remark now treats the runs apart. In run 1 ($H = C_q$) it proves that two injective homomorphisms are equivalent exactly when their images are conjugate, so that the classes are the subgroups of order $1$ or $q$ of $\mathrm{Aut}(N)$ up to conjugacy, and, for $q = 2$, the elements of order at most $2$ up to conjugacy. In run 2 it says that $\mathrm{Aut}(C_q)$ is abelian, so the classes are the homomorphisms $H \to \mathrm{Aut}(C_q)$ up to automorphisms of $H$.
4. [[grp.classification.order-p-squared-q-scheme.proof-conjugate-the-complement]], closing paragraph, *unclear.* "Cohomology would prove the conjugacy of complements in general", but complements are not conjugate in general, as the lesson's own witness on $D_4 \times C_2$ shows. *Fixed:* it now says that cohomology proves, without Sylow's theorems, that complements of an abelian normal subgroup of coprime order are conjugate (part of [[grp.solvable.schur-zassenhaus]]), and that complements are not conjugate in general, pointing to [[grp.classification.false-inequivalent-actions-differ]].
5. [[grp.classification.order-p-squared-q-scheme]], paragraph after the statement, *nit.* It said that part 2 needs the orders coprime only for the "only if" half, while the hypothesis stated and used is that the orders are powers of different primes. *Fixed:* the paragraph says "powers of different primes", and adds that coprime orders would do but the proof given uses Sylow's theorems.
6. Comparison of the two proofs of [[grp.classification.order-18]] (not a unit), *nit.* "A cyclic group cannot split into two non-trivial factors" is false ($C_6 \cong C_2 \times C_3$). *Fixed:* "a cyclic group of prime-power order cannot be the direct product of two non-trivial subgroups, as it has only one subgroup of prime order".
7. [[grp.classification.faithful-c4-on-cp-unique.proof-isomorphism-criterion]], *unclear.* "Taking $G$ to be $F_{4p}$ itself gives the last claim" yields only $G' \cong F_{4p}$; that $G \cong F_{4p}$ needs that $C_p \rtimes_\varphi C_4$ is $F_{4p}$ by definition, which was not said. *Fixed:* the last sentences now say that $C_p \rtimes_\varphi C_4$ is $F_{4p}$ by the definition, so $G \cong F_{4p}$ and $G' \cong G \cong F_{4p}$; [[grp.classification.f4p]] is added to *Uses*.
8. [[grp.classification.faithful-c4-on-cp-unique.proof-replace-b-by-b-cubed]], *nit.* "By part 2 of the same theorem" was ambiguous between the two theorems just cited. *Fixed:* the step names part 2 of [[grp.classification.twist-up-to-generator-change]] (with $k = 3$) for the isomorphism and part 3 of [[grp.classification.twist-determines-the-group]], applied to $a$, $b^3$ and $a'$, $b'$, for the explicit map.
9. [[grp.classification.eg-order-12-as-4p]], *nit.* It set $p = 2$, $q = 3$ in the scheme's letters, then wrote "for a prime $p \ge 5$, run 1 with $H = C_p$", where run 1 has $H = C_q$. *Fixed:* the sentence uses a new letter: for a prime $\ell \ge 5$, order $4\ell$ is the scheme with $p = 2$ and $q = \ell$, and run 1 with $H = C_\ell$ gives only abelian groups.
10. Notation across the lesson, *nit.* $\varphi$ was both Euler's function and a homomorphism; $P$ both a Sylow subgroup and the matrix of Exercise 10; $I$ both the identity matrix and the inverted subgroup in Proof B on order $18$. *Fixed:* Euler's function is no longer written as a symbol (the proof of the table of invariants says which $r^k$ have order $2p$, and the example of order $75$ counts the units modulo $25$); the matrix of Exercise 10 is $A$, also in the section on techniques; the fixed and inverted parts of Proof B on order $18$ are $P_+$ and $P_-$, also in the comparison of the proofs.
11. `x.grp.classification.orders-4p-and-p-squared-q.03`, *unclear (form).* It was answered word for word by [[grp.classification.faithful-c4-on-cp-unique]] and the definition of $F_{4p}$. *Fixed:* the exercise keeps its id and form and moves to a setting the text does not treat: the groups $G_t = C_{17} \rtimes C_8$ with twists $t = 2, 8, 4, 15$. Two pairs are isomorphic by a change of generator ($8 = 2^3$, $15 = 2^5$) and one is not, as the centres have orders $1$ and $2$. Its level is now $2$, as part (b) needs an invariant. (The attacker's suggested alternative, twists $2$ and $3$ of $C_7 \rtimes C_3$, would not work: $3$ has order $6$ modulo $7$.) The script asserts the powers of $2$ modulo $17$, both isomorphisms and both centres.
12. `x.grp.classification.orders-4p-and-p-squared-q.05`, parts (a) and (b), *unclear.* The column "A model" of [[grp.classification.eg-order-20]] gave both answers, and (b) was solved "by definition". *Fixed:* (a) is now the group of units modulo $25$, shown to be $C_{20}$ because $2$ has order $20$; (b) is now the subgroup of $S_7$ generated by $(0\,1\,2\,3\,4)(5\,6)$ and $(1\,4)(2\,3)$, shown to be $D_{10}$ by an element of order $10$ and an involution inverting it. (c) is unchanged. The techniques lines are changed to match, and the script asserts both new identifications.
13. `x.grp.classification.orders-4p-and-p-squared-q.17`, part (c), *unclear.* Its solution was the "Why it is tempting" sentence of [[grp.classification.false-larger-prime-normal]], and "the subgroup of order $p^2$" presupposed uniqueness. *Fixed:* (c) now asks whether, for $p > q$, a group of order $p^2 q$ has a normal subgroup of order $p$. The answer is false: in the non-abelian group of order $75$ a normal subgroup of order $5$ would be a line fixed by $M$, giving a root of $\lambda^2 + \lambda + 1$ in $\mathbb{F}_5$, and there is none. The solution says why the tempting argument fails. The script asserts the values of $\lambda^2 + \lambda + 1$ and that none of the six subgroups of order $5$, and none of order $3$, is normal.
14. `x.grp.classification.orders-4p-and-p-squared-q.09`, *nit (form).* The flaw was the content of [[grp.classification.false-order-20-element-of-order-10]], with the same witness, so the reader only had to recall it. *Fixed:* the exercise keeps its id, form and level and now gives a flawed argument for a true statement the lesson does not discuss in this form: every group of order $28$ has an element of order $14$, with the wrong step calling a subgroup of order $14$ cyclic by testing $2 \not\equiv 1 \pmod 7$ instead of whether $2$ divides $7 - 1$. The witness is $\langle r^2, s \rangle \cong D_7$ in $D_{14}$. [[grp.sylow.order-pq]] is added to `assumes`. The script asserts the three subgroups of order $14$ of $D_{14}$ above $\langle r^2 \rangle$, that only $\langle r \rangle$ among them is cyclic, and that all four groups of order $28$ have an element of order $14$.
15. `x.grp.classification.orders-4p-and-p-squared-q.08`, *nit.* Its first half, that $\mathrm{Dic}_p$ has exactly one involution, repeated the paragraph on $\mathrm{Dic}_p$ in the proof of [[grp.classification.order-4p-distinct]]. *Fixed:* the exercise now takes the centre from that proof and asks for the quotient by the centre and for a proof that no subgroup of $\mathrm{Dic}_p$ is isomorphic to $D_p$ (a copy would hold $p \ge 3$ involutions). It stays unmarked by the script, being about every odd prime; the script asserts instances for $p = 3, 5, 7$.
16. `x.grp.classification.orders-4p-and-p-squared-q.14`, *nit.* It was Exercise 2(c) with $p$ general, by the same proof. *Fixed:* Exercise 14 now asks for the number of subgroups of index $2$: $1$ if a Sylow $2$-subgroup is cyclic and $3$ if not. Its proof is different: a subgroup of index $2$ contains every square, hence the subgroup $P$ of order $p$, and the correspondence theorem matches such subgroups with those of $G/P \cong Q$. The part on $A_4$ is kept. The script asserts the counts $1, 3, 3, 1, 1$ for $p = 5, 7, 13$.
17. `x.grp.classification.orders-4p-and-p-squared-q.04`, part (a), *nit.* The number of involutions could be read straight off the table of [[grp.classification.eg-order-20]]. *Fixed:* (a) now asks for the number of conjugacy classes of $D_{10}$, $\mathrm{Dic}_5$ and $F_{20}$ and whether it separates them; the answer is $8$, $8$, $5$, so it does not. (b) now excludes every count of elements of one order. [[grp.cosets.conjugate]] is added to `assumes` and [[tech.act-by-conjugation-on-elements]] to the techniques; the script asserts the class numbers and the class sizes of $F_{20}$.
18. `x.grp.classification.orders-4p-and-p-squared-q.16`, *nit (level).* Part (a) was answered by [[grp.classification.order-18]]; part (b) named exactly the computations needed, heavy scaffolding for level $4$; part (c) cited Exercise 10, which is stated only over $\mathbb{F}_3$. *Fixed:* the old (a) is dropped (the solution of the new (a) notes the case $p = 3$); the level is now $3$; and the step "conjugate matrices give isomorphic groups" now cites the "if" half of part 2 of [[grp.classification.order-p-squared-q-scheme]], with Exercise 10 as the case $p = 3$.
19. `x.grp.classification.orders-4p-and-p-squared-q.10`, *nit.* "Lets the three canonical forms stand for all twelve involutions of the largest class" was muddled. *Fixed:* "lets $\mathrm{diag}(1, -1)$ stand for all twelve matrices of its conjugacy class; the other two canonical forms, $I$ and $-I$, are each alone in their class". The script now asserts the isomorphism for every $M$ with $M^2 = I$ and every $A \in GL_2(\mathbb{F}_3)$.
20. `x.grp.classification.orders-4p-and-p-squared-q.02`, part (c), *nit.* "Let $P$ be the normal subgroup of order $5$" gave no reason. *Fixed:* the count $n_5 \mid 4$, $n_5 \equiv 1 \pmod 5$ is given.
21. [[grp.classification.pair-order-20-and-order-28]], *nit.* That the only central element of the affine group is the identity was asserted without reason. *Fixed:* the two-line argument is given (commuting with $x \mapsto x + 1$ forces $u = 1$, then commuting with $x \mapsto 2x$ forces $c = 0$), and the script asserts both steps.
22. The `check` marks, *unclear.* The record said that claims about every prime earn no `script` mark, yet several units marked `script` made such claims: [[grp.classification.false-4p-normal-sylow-p]], [[grp.classification.false-larger-prime-normal]], [[grp.classification.eg-order-12-as-4p]], [[grp.classification.false-4p-count-constant]], and Exercises 14, 16(c) and 17(b). *Fixed:* `script` is removed from those four units and from Exercises 14, 16 and 17, and the rule is restated below and checked against every unit. That check took `script` off four more units, as the rule of [[lesson.grp.classification.list-up-to-15]] (round 2, objection 3) and of [[lesson.grp.classification.five-groups-of-order-12]] requires: the opening pair, whose answer states the criterion $p \equiv 1 \pmod 4$ for every prime, and [[grp.classification.eg-order-45-and-75]] and Exercises 7 and 15, which prove the complete list at orders $45$, $75$, $99$ and $175$ by their own arguments, with no cited list for the script to read. The script still asserts the concrete claims of all eleven units, in blocks headed "instances of".
23. Section on techniques and `x.grp.classification.orders-4p-and-p-squared-q.15`, *nit.* The section credited Exercise 15 with [[tech.narrow-the-sylow-count]], which its own techniques line omitted. *Fixed:* the line now tags it, since the solution counts the subgroups of order $25$. The section and the solutions' lines were checked against each other in both directions after the changes of this round.
24. *Uses* lines, *nit.* [[grp.classification.order-4p.proof-centraliser-of-p]] omitted [[grp.sylow.existence]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.foundations.commuting-coprime-orders]] and [[grp.cosets.index-two-normal]] (the last named in `assumes` for it); [[grp.classification.order-18.proof-fixed-and-inverted-parts]] omitted what it inherits from Proof A and [[grp.classification.split-data-determine-group]]. *Fixed in part:* the first three are added to Proof B on order $4p$; Proof B on order $18$ now lists the set-up it takes from Proof A and names [[grp.classification.split-data-determine-group]] at its step for $\mathrm{Dih}(C_3 \times C_3)$. *Not changed:* Proof B on order $4p$ does not use [[grp.cosets.index-two-normal]] (it gets $g^2 \in C$ from $C$ being a kernel of index $2$), so the reason in `assumes` that said it did is corrected instead.
25. Front matter, `assumes` for [[grp.foundations.commuting-coprime-orders]], *nit.* The reason said it finds elements of order $4p$, but $C_{4p}$ comes from the Chinese remainder theorem. *Fixed:* the reason now names the elements of order $2p$, $14$, $18$ and $22$ it finds, and where.
26. [[grp.classification.eg-models-of-order-4p]], *nit.* An example unit made claims about every odd prime and was cited as a warrant in Proof A and Proof B on order $4p$ and in Exercise 11. *Fixed:* the claim it served is now the lemma [[grp.classification.order-4p-by-twist]], with its own proof [[grp.classification.order-4p-by-twist.proof-exhibit-a-pair]], and the proofs and Exercise 11 cite the lemma. The example keeps its id and now only illustrates the five actions, pointing to the lemma and to the two proofs.
27. Statements section, $\mathrm{Dih}(C_p \times C_p)$, *nit.* It was defined in running text with no unit, but used as a named group in the theorem on order $18$ and in Exercise 16. *Fixed:* it is now the definition unit [[grp.classification.dih-cp-cp]], with its elements and product rule.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the units changed or added in round 1: [[grp.classification.pair-order-20-and-order-28]]; [[grp.classification.dih-cp-cp]]; [[grp.classification.order-4p-by-twist]] and its proof [[grp.classification.order-4p-by-twist.proof-exhibit-a-pair]]; [[grp.classification.order-p-squared-q-scheme]] and [[grp.classification.order-p-squared-q-scheme.proof-conjugate-the-complement]]; both proofs of [[grp.classification.faithful-c4-on-cp-unique]]; both proofs of [[grp.classification.order-4p]]; [[grp.classification.order-4p-distinct.proof-centre-and-sylow-2]]; [[grp.classification.order-18.proof-fixed-and-inverted-parts]] with the comparison of the proofs; [[grp.classification.eg-models-of-order-4p]], [[grp.classification.eg-order-12-as-4p]], [[grp.classification.eg-order-45-and-75]]; [[grp.classification.false-4p-normal-sylow-p]], [[grp.classification.false-4p-count-constant]], [[grp.classification.false-larger-prime-normal]]; Exercises 2 to 11 and 14 to 17; and the front matter and this record. It also re-read [[grp.classification.f4p]] and [[grp.classification.order-18.proof-canonical-forms]] and had no objection to them. It recomputed by brute force the data of Exercises 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16 and 17, the group of order $75$, and the pairs of the new lemma in $C_{4p}$, $\mathrm{Dic}_p$ and $F_{4p}$ for $p = 3, 5, 7, 13$, and found them all right, and it agreed with the two answers of round 1 that changed nothing (objection 24 and the aside to objection 11). It raised 11 objections: no error, 2 unclear points and 9 nits. Each was checked against the text and, where it turned on a cited unit, against that unit in [[lesson.grp.classification.orders-2p-pq-and-p-squared]]. All 11 are resolved; none is open, and no unit is disputed. Every unit it examined is now marked `attacked`, the three units added in round 1 among them. The changes made in this round were not attacked again; the script was rerun on them.

1. [[grp.classification.faithful-c4-on-cp-unique.proof-replace-b-by-b-cubed]] and `x.grp.classification.orders-4p-and-p-squared-q.03`, *unclear.* Both cite parts 1 and 2 of [[grp.classification.twist-up-to-generator-change]] for $b$ of order $4$ and of order $8$, while the lesson described that theorem as the move at order $pq$; and Exercise 3 wrote $a$, $b$ for the generators of every $G_t$. *Fixed in part:* in Exercise 3 the generators of $G_t$ are now $a_t$, $b_t$; both places now say in one line that $b^k$ has order $n$ and $b^k a b^{-k} = a^{t^k}$, and Exercise 3 gets its isomorphisms $a_8^k b_8^j \mapsto a_2^k b_2^{3j}$ and $a_{15}^k b_{15}^j \mapsto a_2^k b_2^{5j}$ from part 3 of [[grp.classification.twist-determines-the-group]]; the connection in the front matter, the Connections section and the reason in `assumes` now say that parts 1 and 2 hold for any $m$ and $n$, and the reason names Exercise 3. *Not changed:* the citations are kept, because parts 1 and 2 of that theorem are stated for any orders $m$ and $n$ and any $k$ coprime to $n$; only its part 3 is about order $pq$. The script now also asserts that $b_2^3$ and $b_2^5$ have order $8$ and twists $8$ and $15$.
2. The `check` marks and `checks.attack`, *unclear.* Units rewritten in round 1 carried `attacked` though no attacker had read their new text, while the three units added in round 1 were `none` for exactly that reason; and three steps marked `attacked` rested on the unattacked lemma [[grp.classification.order-4p-by-twist]]. *Fixed:* this round has now attacked every one of those units, the lemma included, so all are marked `attacked` on one convention: a unit is `attacked` when an attacker has read its present text, apart from the changes answering the latest round, which this record lists. `checks.attack` records both rounds and what each read.
3. `x.grp.classification.orders-4p-and-p-squared-q.11`, *nit.* It is marked `script` but proves by its own argument that a group of order $28$ with cyclic Sylow $2$-subgroups is $C_{28}$ or $\mathrm{Dic}_7$, which the rule seemed to exclude; and the record did not list its claim $n_2(\mathrm{Dic}_7) = 7$. *Fixed:* the script now asserts the conclusion on every group of the list of order $28$ ([[grp.classification.eg-order-28]], from [[grp.classification.order-4p]]): exactly $C_{28}$ and $\mathrm{Dic}_7$ have cyclic Sylow $2$-subgroups. The record now lists that and $n_2(\mathrm{Dic}_7) = 7$, and the rule below says that a claim about all groups of one fixed order is asserted on the cited list even when the unit also proves it by its own argument, as Exercises 6, 9 and 11 do; the exclusion is for complete lists proved with no list cited (orders $45$, $75$, $99$ and $175$). So `script` stays. Round 1's claim that the rule was checked against every unit was wrong in one place: Exercise 11 had been left out of the listing.
4. *Uses* lines, *nit.* Proof A of [[grp.classification.faithful-c4-on-cp-unique]] and the proof of the table of invariants cite [[grp.classification.f4p]]; Step 5 of Proof A on order $4p$ cites [[grp.classification.f4p]], [[grp.zoo.dicn]], [[grp.zoo.dn]]; Proof B of the faithful theorem cites part 1 of the scheme; Proof B on order $18$ needs [[grp.pgroups.order-p-squared]]; none was in the *Uses* line. *Fixed:* all are added.
5. Front matter, reasons in `assumes`, *nit.* The reason for [[grp.classification.twist-determines-the-group]] said it names the groups in both proofs on order $4p$, which now cite the lemma; those for [[grp.sylow.conjugacy]], [[grp.sylow.counting]], [[grp.homs.correspondence]] and [[grp.classification.dihedral-from-inverting-involution]] left out uses. *Fixed:* the first now names the proof of the lemma, Proof A of the faithful theorem, the proof of the table (part 2) and Exercise 3; the others add Exercise 2(b); Exercise 9 step (1), the example of order $12$ read as $4p$ and the false statement on the larger prime; Exercise 9 step (2); and Exercises 5(b), 9 and 16 and the remark on $D_n$ in [[grp.classification.dih-cp-cp]].
6. `x.grp.classification.orders-4p-and-p-squared-q.16`, *nit.* $\beta$ named the automorphism by which $b$ acts on $P$ and then the automorphism of $\langle b \rangle$ in $(\ast)$; and the record spoke of "classes of involutions" in $GL_2(\mathbb{F}_3)$ including the class of $I$, which is not an involution. *Fixed:* the action is now $\theta$; the record, and the section on techniques, now say "conjugacy classes of matrices with $M^2 = I$".
7. [[grp.classification.order-p-squared-q-scheme]], paragraph after the statement, *nit.* It said that the conjugacy of complements of [[grp.solvable.schur-zassenhaus]] would allow coprime orders in general; but for a non-abelian normal subgroup that conjugacy rests on the Feit–Thompson theorem, and the step $f(\bar N) = \bar N$ would need a normal Hall subgroup to be unique, not that a normal Sylow subgroup is. *Fixed:* the paragraph now says that for coprime orders the proof would need two other facts, that a normal subgroup of order coprime to its index is the only subgroup of its order ([[grp.cosets.normal-coprime-index-unique]]) and the conjugacy part of [[grp.solvable.schur-zassenhaus]], whose proof in general rests on the Feit–Thompson theorem. The closing paragraph of the proof already limits the cohomology route to an abelian normal subgroup and is unchanged.
8. [[grp.classification.order-4p-by-twist]] and its proof, *nit.* The hypothesis $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$ follows from the orders; "as $p$ is odd" was not why $g^4$ and $g^p$ have orders $p$ and $4$; the proof did not say how $G$ meets the hypotheses of [[grp.classification.twist-determines-the-group]]; and the unit is of kind `theorem` but headed "Lemma". *Fixed:* the intersection is no longer a hypothesis and the statement says why it holds; "as $p$ is odd" is gone; the proof now opens by checking the hypotheses ($|G| = 4p$, $\langle a \rangle$ normal, the intersection trivial by Lagrange's theorem) and notes that $\langle a \rangle \langle b \rangle = G$ by the product formula, which is added to *Uses*. *Not changed:* the heading, since kind `theorem` covers lemmas (section 1 of the format).
9. [[grp.classification.dih-cp-cp]], *nit.* "The same construction with $C_n$ gives $D_n$" had no reason, and the elements were pairs $(v, b^j)$ while Proof A on order $18$ writes $v b^j$. *Fixed:* the definition now shows that $(0, b)$ inverts $(1, e)$, of order $n$, citing [[grp.classification.dihedral-from-inverting-involution]], and says that $(v, e)(0, b) = (v, b)$ is written $v b$.
10. [[grp.classification.eg-order-45-and-75]], *nit.* "Run 1 is the only run" was loose, since run 2 still runs and gives the two abelian groups. *Fixed:* "every group of order $75$ arises in run 1, with $N$ of order $25$. Run 2 gives only the two abelian groups, as a group of order $25$ has no non-trivial homomorphism to $\mathrm{Aut}(C_3)$, of order $2$."
11. Comparison of the two proofs of [[grp.classification.order-18]], *nit.* It said that Proof B works for any abelian $P$ of odd order, but its step $v = v^{10} = (v^2)^5$ uses $|P| = 9$. *Fixed:* the comparison now says that for odd order $m$ the step becomes $v = v^{m+1} = (v^2)^{(m+1)/2}$.

**Script.** `checks/orders_4p_p2q.py` builds the groups as sets of pairs or triples with an explicit product ($C_m \rtimes C_n$ with a given twist, $C_p \rtimes V_4$ with given signs, $D_n$, $\mathrm{Dic}_n$, $(\mathbb{F}_p)^2 \rtimes C_n$ with a given matrix) and as permutation groups, and it searches for isomorphisms by sending generators to elements of the same orders. It asserts the concrete claims of the units marked `script`:

- the examples of orders $20$ and $28$: every entry of both tables (twists, centres, numbers of elements of each order), the model of $F_{20}$ by affine maps and inside $S_5$, the orders of the units modulo $7$, and that all four groups of order $28$ have an element of order $14$;
- the witnesses of [[grp.classification.false-order-20-element-of-order-10]], [[grp.classification.false-order-18-trivial-centre-dihedral]] and [[grp.classification.false-inequivalent-actions-differ]] (for the last, that $f$ is an isomorphism from $D_4 \rtimes_\psi C_2$ to $D_4 \times C_2$, that $\psi(h)$ is not the identity, and that $(s, h)$ is not central);
- the answers to Exercises 1 to 6 and 9 to 13, and the concrete claims inside their solutions: the actions at orders $44$ and $52$; the normal subgroups of Exercise 2 in all five groups of orders $20$, $28$ and $18$; the powers of $2$ modulo $17$, the orders and twists of $b_2^3$ and $b_2^5$, the isomorphisms $G_8 \to G_2$ and $G_{15} \to G_2$ and the centres of $G_2$ and $G_4$ in Exercise 3; the class numbers $8$, $8$, $5$, the classes of reflections of $D_{10}$ and of the $x^k y$ of $\mathrm{Dic}_5$, and the class sizes of $F_{20}$, the separating invariants, and that no single count of elements of one order separates the three non-abelian groups of order $18$, in Exercise 4; the three groups of Exercise 5, among them the units modulo $25$ and the subgroup of $S_7$; elements of order $22$ in all groups of order $44$ and none of order $26$ in $F_{52}$; the subgroups of order $14$ of $D_{14}$ above $\langle r^2 \rangle$ in Exercise 9; the map $f$ of Exercise 10 for every $M$ with $M^2 = I$ and every $A$; the twists of Exercise 11, that $\mathrm{Dic}_7$ has seven Sylow $2$-subgroups, and that among the four groups of order $28$ exactly $C_{28}$ and $\mathrm{Dic}_7$ have cyclic Sylow $2$-subgroups; the numbers of Sylow $2$-subgroups $1, 1, 5, 5, 5$; and the primes of Exercise 13 and the non-trivial centres of the five groups of order $8$.

**The rule for `script`.** A unit is marked `script` when the script asserts every concrete claim it makes: each order, count, list, centre, twist or matrix of a named group, each claim that two named groups are or are not isomorphic, and each claim about all groups of one fixed order that is read from a cited complete list and asserted on every group of that list, even when the unit also proves it by an argument of its own, as Exercises 6, 9 and 11 do at orders $44$ and $28$, whose lists [[grp.classification.order-4p]] gives. A general fact used as a step, cited by id or argued in a line, is not a concrete claim: the attack checks it and the script asserts its instances. A unit is not marked `script` when its statement or its argument is a claim about every prime, or every pair of primes $p$, $q$, or when it proves the complete list of groups of an order by an argument of its own, with no cited list for the script to read. Under this rule the following units are not marked `script`, and the script checks instances of them, in blocks headed "instances of":

- the opening pair: the powers of $2$ modulo $5$, $b a b^{-1} = a^2$ and $b^2 a b^{-2} = a^{-1}$ in the affine model, that it has order $20$ and trivial centre, with the two steps of the reason, the fourth powers modulo $7$, and that $b^2$ commutes with $a$ for both twists of order $28$;
- the theorems, their proofs, the definitions and [[grp.classification.eg-models-of-order-4p]]: for every prime $5 \le p < 50$, that the named groups of order $4p$ have the element orders and centres of the table of [[grp.classification.order-4p-distinct]] and are pairwise told apart by them, and that there are $5$ or $4$ of them according to $p$ modulo $4$; for $p = 5, 7, 11, 13$, that every homomorphism from $C_4$ or $V_4$ to the units modulo $p$ gives the group that Steps 3 and 4 of Proof A name; for $p = 5, 7, 13$, the centraliser structure used in Proof B; for $p \equiv 1 \pmod 4$ below $50$, that the two elements of order $4$ are $i$ and $-i = i^3$, and, up to $p = 17$, that $a \mapsto a$, $b \mapsto b^3$ is an isomorphism between the two faithful groups; for $p = 3, 5, 7, 13$, the pairs exhibited in the proof of [[grp.classification.order-4p-by-twist]] and that each twist gives the group it names; for $p = 3, 5$, that the generator of $C_2$ inverts every element in $\mathrm{Dih}(C_p \times C_p)$; for order $18$, the solutions of $t^2 \equiv 1 \pmod 9$, the conjugacy classes of matrices with $M^2 = I$ in $GL_2(\mathbb{F}_3)$ (sizes $1$, $1$, $12$), that each action gives the group the proof names, and that the five groups have different invariants; and for the scheme, the Sylow arithmetic at orders $12$, $45$ and $75$, and, for primes below $200$, that the Sylow subgroup of the larger prime of $p^2 q$ is forced to be normal except at $(p, q) = (2, 3)$;
- [[grp.classification.eg-order-12-as-4p]], [[grp.classification.false-4p-normal-sylow-p]], [[grp.classification.false-4p-count-constant]] and [[grp.classification.false-larger-prime-normal]]: their witnesses ($n_3 \in \lbrace 1, 4 \rbrace$, the four subgroups of order $3$ of $A_4$, none normal, and its normal $V_4$; the counts $5$ and $4$ at orders $20$ and $28$), that every action of $C_4$ or $V_4$ on $C_3$ gives one of $C_{12}$, $C_6 \times C_2$, $D_6$, $\mathrm{Dic}_3$ and that $A_4$ is none of them, the orders $2$ and $6$ of $\mathrm{Aut}(C_4)$ and $\mathrm{Aut}(V_4)$, and, for primes below $200$, that $4 \equiv 1 \pmod p$ only for $p = 3$;
- [[grp.classification.eg-order-45-and-75]] and Exercises 7 and 15: the Sylow counts at orders $45$, $75$, $99$ and $175$; the orders $6$, $20$, $48$ and $480$ of $\mathrm{Aut}(C_9)$, $\mathrm{Aut}(C_{25})$, $GL_2(\mathbb{F}_3)$ and $GL_2(\mathbb{F}_5)$; $M^2$ and $\det(M - I) = 3$, that $M$ has order $3$, and that the group it defines has order $75$, $24$ elements of order $5$, $50$ of order $3$, $25$ subgroups of order $3$ and trivial centre; that the groups named at each order differ; and the ten subgroups of order $3$ of $GL_2(\mathbb{F}_5)$, all conjugate, with the two non-trivial actions on one of them giving isomorphic groups;
- Exercises 8, 14, 16 and 17: for $p = 3, 5, 7$, that $\mathrm{Dic}_p$ has one involution, centre $\lbrace e, x^p \rbrace$ and no subgroup isomorphic to $D_p$; for $p = 5, 7, 13$, the numbers $1, 3, 3, 1, 1$ of subgroups of index $2$, and that $A_4$ has no subgroup of order $6$; for $p = 3, 5, 7$, the three conjugacy classes of matrices with $M^2 = I$, the two square roots of $1$ modulo $p^2$, and five pairwise different groups of order $2p^2$ with the centres stated; and the witnesses of Exercise 17, $A_4$ and the group of order $75$ with no normal subgroup of order $5$ or $3$.

The three units added in round 1 were attacked in round 2 and are marked `attacked`; they are not marked `script`, as the definition, the lemma and its proof make claims about every prime. The script asserts their instances, in the block headed "instances of grp.classification.order-4p-by-twist and grp.classification.dih-cp-cp".
