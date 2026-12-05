---
id: lesson.grp.classification.order-30
title: The four groups of order 30, and groups of order twice an odd number
cluster: grp.classification
state: draft
assumes:
  - id: grp.permutations.cayley
    reason: The proof of the theorem on order 2m lets G act on itself by left multiplication and reads an involution as a permutation of the 2m elements; Exercise 9 does the same with an element of order 4.
  - id: grp.permutations.sign
    reason: The same two proofs compose the regular representation with the sign, a homomorphism onto the group with elements 1 and -1, under which a transposition is odd.
  - id: grp.actions.cauchy
    reason: A group of even order has an involution; used in the proof of the theorem on order 2m, in part 3 of the theorem on a cyclic half, in Exercise 4(c) for an involution in a subgroup of order 10, and in Exercise 12.
  - id: grp.cosets.lagrange
    reason: A subgroup of odd order holds only elements of odd order, so an involution lies outside it; subgroups of coprime orders meet only in e.
  - id: grp.cosets.index-two-normal
    reason: The cyclic subgroup of order m in a group of order 2m has index 2, so it is normal; the same for the subgroup of order 15 found by counting, and for the subgroup K of Exercise 3(a).
  - id: grp.sylow.existence
    reason: Proof A on order 30 takes a subgroup of order 3 and one of order 5.
  - id: grp.cosets.quotient-group
    reason: The proofs on order 2m and on a cyclic half work in a quotient of order 2 by a subgroup of index 2; so does Exercise 3(a).
  - id: grp.cosets.product-formula
    reason: Proof A on order 30 counts the product of a subgroup of order 3 and one of order 5 as 15 elements; Exercises 8 and 12 count products the same way, and Exercise 15(a) finds |PL| = 42.
  - id: grp.homs.first-isomorphism
    reason: The kernel of a homomorphism onto a group of order 2 has index 2, in the proof of the theorem on order 2m and in Exercise 9.
  - id: grp.homs.aut-of-cyclic
    reason: Conjugation by an element outside the cyclic subgroup of order m is a power map a -> a^t with t a unit modulo m.
  - id: grp.homs.characteristic-subgroup
    reason: Exercises 4 and 15 pass normality from a normal subgroup to a subgroup defined in it without choices.
  - id: grp.sylow.counting
    reason: Proof A on order 30 and the examples of orders 66 and 70 list the possible numbers of Sylow subgroups; Exercises 6, 14 and 15 do the same.
  - id: grp.sylow.normal-iff-unique
    reason: In Proof A on order 30 and in the examples of orders 66 and 70 a Sylow subgroup that is the only one for its prime is normal.
  - id: grp.sylow.conjugacy
    reason: Exercises 12 and 14 use that the Sylow 2-subgroups, here the subgroups of order 2, are conjugate, so that all involutions are conjugate; Exercise 15 that the Sylow 3-subgroups are.
  - id: grp.sylow.order-pq
    reason: A group of order 15, 33, 35 or 65 is cyclic, since the smaller prime does not divide the larger minus 1.
  - id: grp.products.crt
    reason: The solutions of t^2 = 1 modulo m are put together from their residues modulo the prime powers dividing m, in part 2 of the proof on a cyclic half, in Proof A on order 30 and in Exercise 7.
  - id: grp.products.internal-direct-product
    reason: Exercise 8 recognises D_30 as D_15 x C_2 from a central subgroup of order 2 and a normal subgroup of index 2; Exercise 15 recognises C_2 x H the same way.
  - id: grp.foundations.commuting-coprime-orders
    reason: In C_m1 x D_m2 the element (c, r) has order m1 m2, the components commuting and their orders being coprime; in Exercise 2(b) an involution commuting with an element of order 5 gives one of order 10.
  - id: grp.classification.standard-invariants
    reason: Isomorphic groups have centres of the same order and the same number of elements of each order; used for every claim that two groups differ.
  - id: grp.classification.twist-congruence
    reason: Conjugating b a b^-1 = a^t repeatedly gives b^k a b^-k = a^(t^k), so b^2 in <a> forces t^2 = 1 modulo m.
  - id: grp.classification.twist-determines-the-group
    reason: Part 3 of the theorem on a cyclic half identifies every group with twist t with the model of that twist; its normal form a^i b^j computes the centre and the involutions; Exercise 15(c) applies it with n = 6 to a normal subgroup of order 7 and a cyclic complement of order 6.
  - id: grp.classification.dihedral-from-inverting-involution
    reason: The model C_1 x D_m is D_m, and Exercises 8 and 13 name a dihedral group from an element of order n and an involution inverting it.
  - id: grp.classification.eg-order-15
    reason: The subgroup of order 15 of a group of order 30 is cyclic; Exercise 3(b) uses that every group of order 15 is abelian.
  - id: grp.classification.eg-order-21
    reason: The example of order 42 and Exercise 15 take the two groups of order 21 from it, C_21 and C_7 x| C_3 with twist 2; the false statement on centres and Exercise 3(b) take C_7 x| C_3 as the non-abelian group of order 21.
  - id: grp.classification.twist-up-to-generator-change
    reason: The remark after the proof on a cyclic half contrasts with it; Exercise 15 replaces a generator of order 6 by its fifth power to identify the two faithful twists.
  - id: grp.classification.order-6
    reason: Exercise 15 uses that a group of order 6 is C_6 or S_3.
  - id: grp.classification.order-2p
    reason: Exercise 11 uses that the groups of order 2p are C_2p and D_p; the false statement on centres takes D_3, D_5 and D_7 as the non-abelian groups of orders 6, 10 and 14.
  - id: grp.pgroups.order-p-squared
    reason: Exercise 3(b) uses that a group of order 9 is abelian, in finding the smallest odd order with a non-abelian group.
  - id: grp.actions.class-size
    reason: In Exercise 14(c) the class of an involution has as many elements as the index of its centraliser.
  - id: grp.actions.orbit-stabiliser
    reason: In Exercise 15(a) the seven Sylow 3-subgroups form one orbit under conjugation, so the normaliser of one, its stabiliser, has index 7.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The false statement on order 4m takes A_4, which has no subgroup of order 6, as its witness.
  - id: grp.classification.order-4
    reason: The false statement on order 4m checks that both groups of order 4 have a subgroup of order 2, to show that A_4 is the smallest witness.
  - id: grp.classification.order-12
    reason: The same false statement uses the list of the five groups of order 12 to show that A_4 is the only one of them without a subgroup of order 6.
  - id: grp.classification.order-18
    reason: Exercises 11, 13 and 14 use the five groups of order 18 and their numbers of involutions and centres; the false statement on a cyclic half names two more witnesses from the list.
  - id: grp.zoo.dn
    reason: D_15, D_5, D_3 = S_3 and D_m in general, with r of order m, an involution s and s r s^-1 = r^-1.
  - id: grp.zoo.s3
    reason: S_3 is the factor of C_5 x S_3 and the model in the opening pair.
  - id: grp.zoo.c7-c3
    reason: The non-abelian group of order 21, half of two of the groups of order 42.
  - id: grp.zoo.a4
    reason: A_4 is the witness that a group of order 4m with m odd need not have a subgroup of index 2.
techniques:
  - tech.act-on-itself-by-translation
  - tech.track-a-parity-invariant
  - tech.show-normal-by-uniqueness
  - tech.narrow-the-sylow-count
  - tech.count-elements-until-no-room
  - tech.multiply-by-a-normal-subgroup
  - tech.pass-through-a-characteristic-subgroup
  - tech.take-an-outside-element-and-find-its-relations
  - tech.act-on-normal-subgroup-by-automorphisms
  - tech.classify-actions-up-to-equivalence
  - tech.recognise-a-product-from-inside
  - tech.compute-order-as-lcm
  - tech.distinguish-by-an-invariant
  - tech.separate-existence-completeness-distinctness
  - tech.conjugate-by-relabelling
  - tech.count-elements-by-order
  - tech.transport-structure-along-an-isomorphism
  - tech.evaluate-a-product-two-ways
  - tech.tabulate-and-guess
  - tech.act-by-conjugation-on-elements
  - tech.act-by-conjugation-on-subgroups
  - tech.recognise-a-dihedral-group
  - tech.eliminate-from-a-complete-list
connections:
  - from: grp.classification.order-30
    rel: specialises
    to: grp.classification.twice-odd-with-cyclic-half
    reason: Order 30 is the case m = 15; the subgroup of order 15 is cyclic, and the four solutions of t^2 = 1 modulo 15 give the four groups.
  - from: grp.classification.order-2p
    rel: specialises
    to: grp.classification.twice-odd-with-cyclic-half
    reason: For m = p prime every group of order p is cyclic and t^2 = 1 modulo p has the two solutions 1 and -1, which give C_2p and D_p.
  - from: grp.classification.order-30
    rel: uses
    to: grp.classification.twice-odd-index-two
    reason: Proof B on order 30 takes the subgroup of order 15, and its uniqueness, from it; Proof A finds both by Sylow counting and by squares, and uses the theorem only through part 1 of the theorem on a cyclic half.
  - from: grp.classification.order-30
    rel: contrasts-with
    to: grp.classification.order-18
    reason: Both orders are twice an odd number, but a group of order 9 need not be cyclic, so at order 18 the theorem on a cyclic half lists only two of the five groups.
  - from: grp.classification.order-30.proof-by-counting
    rel: same-idea-as
    to: grp.sylow.order-pqr
    reason: Counting the elements that the Sylow subgroups for two primes would hold if neither were normal is how a group of order pqr is shown to have a normal Sylow subgroup; 30 = 2 x 3 x 5 is the smallest case.
  - from: grp.classification.twice-odd-index-two
    rel: contrasts-with
    to: grp.classification.false-four-times-odd-index-two
    reason: For order 4m with m odd an involution is an even permutation of the group, and A_4 has no subgroup of index 2.
checks:
  scripts: [checks/order_30.py]
  attack: {date: 2026-12-05, objections: 24, open: 0, note: "two rounds: round 1 read the whole lesson, 18 objections; round 2 re-derived the units changed in round 1 (the theorems on order 2m and on a cyclic half with their proofs and remarks, Proof B and the comparison, the table of the four groups, the false statement on order 4m, Exercises 1, 2, 3, 4, 6, 8, 9, 10, 14 and 15, the front matter) and spot-checked the rest, 6 objections; all 24 resolved"}
---

# The four groups of order 30, and groups of order twice an odd number

Throughout, groups are written multiplicatively with identity $e$, an *involution* is an element of order $2$, and $D_n$ is the dihedral group of order $2n$, with a rotation $r$ of order $n$ and a reflection $s$, $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]); $D_3$ is $S_3$. When $\langle a \rangle$ is normal and $b a b^{-1} = a^t$, the residue $t$ modulo the order of $a$ is the *twist* of $b$ on $a$ ([[grp.classification.twist-congruence]]). The lessons so far classified the groups of orders $2p$, $pq$, $12$, $4p$ and $18$. This lesson takes the orders $2m$ with $m$ odd. Such a group always has a subgroup of index $2$; when that subgroup is cyclic, a single congruence $t^2 \equiv 1 \pmod m$ lists the groups. Order $30$, the smallest order with three different prime factors, is the first case with more than two solutions.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-d15-and-c5-times-s3 check=attacked,script -->
**An involution acting on an element of order 15, in two groups of order 30.**

*Case 1: $D_{15}$.* Take the symmetries of a regular $15$-gon. The rotation $r$ by a fifteenth of a turn has order $15$, and a reflection $s$ has order $2$. Reflecting, rotating and reflecting back is the rotation by the same angle in the other direction, so $s r s^{-1} = r^{-1} = r^{14}$. The subgroup $\langle r \rangle$ has $15$ elements and index $2$, and every element outside it is a reflection.

*Case 2: $C_5 \times S_3$.* Let $x$ generate $C_5$, let $\rho = (1\,2\,3)$ and $\sigma = (1\,2)$ in $S_3$, and put $a = (x, \rho)$ and $b = (e, \sigma)$. The components of $a$ commute and have orders $5$ and $3$, so $a$ has order $15$; $b$ has order $2$. Conjugation acts in each component separately:

$$b a b^{-1} = (x,\ \sigma \rho \sigma^{-1}) = (x,\ \rho^{-1}) ,$$

because $\sigma \rho \sigma^{-1} = (2\,1\,3) = (1\,3\,2) = \rho^{-1}$. A power $a^t = (x^t, \rho^t)$ equals $(x, \rho^{-1})$ exactly when $t \equiv 1 \pmod 5$ and $t \equiv -1 \pmod 3$; among $0, 1, \dots, 14$ only $t = 11$ does both. So $b a b^{-1} = a^{11}$. Again $\langle a \rangle$ has index $2$, since $b$ has even order and so is not in $\langle a \rangle$, and $\langle a \rangle \cup \langle a \rangle b$ is all $30$ elements.

**Prompt.** Both groups have an element $a$ of order $15$ (in Case 1, $a = r$) and an involution $b$ outside $\langle a \rangle$ with $b a b^{-1} = a^t$. In Case 1, $t = 14$; in Case 2, $t = 11$. What congruence must $t$ satisfy in any such group, and how many residues modulo $15$ satisfy it? What do the remaining ones do to the parts of order $3$ and $5$ of $a$?

<details>
<summary>What the two cases share</summary>

Conjugating twice by $b$ gives $b^2 a b^{-2} = a^{t^2}$, and $b^2 = e$, so $a^{t^2} = a$, that is $t^2 \equiv 1 \pmod{15}$. Here $14^2 = 196 = 13 \cdot 15 + 1$ and $11^2 = 121 = 8 \cdot 15 + 1$.

A residue $t$ satisfies $t^2 \equiv 1 \pmod{15}$ exactly when $t^2 \equiv 1$ modulo $3$ and modulo $5$, that is, when $t \equiv \pm 1 \pmod 3$ and $t \equiv \pm 1 \pmod 5$, since $3$ and $5$ are prime. That is four choices of signs, and the four residues are $1, 4, 11, 14$. Each sign says what $b$ does to one part of $a$: $a^5$ has order $3$ and $a^3$ has order $5$, and $b$ fixes or inverts each. In $D_{15}$ it inverts both ($t = 14$); in $C_5 \times S_3$ it inverts the part of order $3$ and fixes the part of order $5$ ($t = 11$). The other two choices are $t = 4$ (fix the part of order $3$, invert the part of order $5$: the group $C_3 \times D_5$) and $t = 1$ (fix both: the cyclic group $C_{30}$). The lesson proves that these four are all the groups of order $30$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.classification.twice-odd-index-two check=attacked -->
**Theorem (a group of order twice an odd number has a subgroup of index 2).** Let $G$ be a group of order $2m$ with $m$ odd.

1. $G$ has a normal subgroup $K$ of index $2$, so of order $m$.
2. $K$ is exactly the set of elements of $G$ of odd order. In particular $K$ is the only subgroup of $G$ of order $m$, and every automorphism of $G$ maps $K$ onto itself.
3. Every element of $G$ outside $K$ has even order.

The hypothesis that $m$ is odd is used twice: in part 1, to show that an involution is an odd permutation of the elements of $G$, and in part 2, where the order of every element of $K$ divides the odd number $m$. Without it the theorem fails: $A_4$, of order $12$, has no subgroup of index $2$ ([[grp.classification.false-four-times-odd-index-two]]).

<!-- unit: kind=theorem id=grp.classification.twice-odd-with-cyclic-half check=attacked -->
**Theorem (groups of order $2m$ with a cyclic subgroup of order $m$).** Let $m \ge 3$ be odd and let $k$ be the number of different primes dividing $m$.

1. *The twist.* Let $G$ be a group of order $2m$ with an element $a$ of order $m$. Then $\langle a \rangle$ is normal in $G$, and there is one residue $t$ modulo $m$ such that $b a b^{-1} = a^t$ for every $b \in G$ outside $\langle a \rangle$. It satisfies $t^2 \equiv 1 \pmod m$, and it does not change if $a$ is replaced by another element of order $m$. Call it the *twist of $G$*.
2. *The solutions.* For each residue $t$ with $t^2 \equiv 1 \pmod m$ put $m_1 = \gcd(t - 1, m)$ and $m_2 = \gcd(t + 1, m)$. Then $m_1$ and $m_2$ are coprime and $m_1 m_2 = m$, and $t \mapsto (m_1, m_2)$ is a bijection from the solutions to the ordered pairs of coprime positive integers with product $m$. So there are exactly $2^k$ solutions.
3. *Existence and completeness.* For each solution $t$ there is a group of order $2m$ with twist $t$: the cyclic group $C_{2m}$ when $t \equiv 1$, and $C_{m_1} \times D_{m_2}$ otherwise, where $C_1 \times D_m$ is read as $D_m$. Every group of order $2m$ with twist $t$ is isomorphic to it.
4. *Distinctness.* A group of order $2m$ with twist $t$ has a centre of order $2m$ if $t \equiv 1$ and of order $m_1$ otherwise, and it has exactly $m_2$ involutions. Groups with different twists are not isomorphic.

So there are exactly $2^k$ groups of order $2m$ that have a cyclic subgroup of order $m$, one for each way of sorting the primes dividing $m$ into those whose part $b$ fixes and those whose part $b$ inverts.

Whether every group of order $2m$ is on this list depends only on $m$: by [[grp.classification.twice-odd-index-two]] the group has a subgroup of order $m$, and the list is complete exactly when every group of order $m$ is cyclic. If every group of order $m$ is cyclic, that subgroup is cyclic and the group is on the list. If some group $H$ of order $m$ is not cyclic, then $H \times C_2$ has order $2m$, its elements of odd order are those of $H \times \lbrace e \rbrace$, and by part 2 of [[grp.classification.twice-odd-index-two]] this is its only subgroup of order $m$; so $H \times C_2$ has no cyclic subgroup of order $m$ and is not on the list. For $m = 9$ it is not ([[grp.classification.false-twice-odd-cyclic-half]]).

<!-- unit: kind=theorem id=grp.classification.order-30 check=attacked -->
**Theorem (the groups of order 30).** Every group $G$ of order $30$ has exactly one subgroup of order $15$; it is cyclic and normal. $G$ is isomorphic to exactly one of

$$C_{30}, \qquad D_{15}, \qquad C_5 \times S_3, \qquad C_3 \times D_5 .$$

If $a$ generates the subgroup of order $15$ and $b$ is any involution of $G$, then $b a b^{-1} = a^t$ with $t = 1, 14, 11, 4$ in the four cases, in that order. The centres have orders $30, 1, 5, 3$.

A classification makes three claims: the listed groups exist, every group of the order is isomorphic to one of them, and no two of them are isomorphic. Here the first and the third come from the theorem on a cyclic half with $m = 15$, and the second needs one new fact, that a group of order $30$ has a cyclic subgroup of order $15$. The proofs below obtain that fact in two ways.

## Proofs

<!-- unit: kind=proof id=grp.classification.twice-odd-index-two.proof-regular-representation of=grp.classification.twice-odd-index-two check=attacked -->
**Proof of the theorem on order $2m$: an involution is an odd permutation of the group.**

*Idea.* Let $G$ permute its own elements by left multiplication. An involution moves every element and pairs them off into $m$ swaps, and $m$ is odd, so it is an odd permutation. The elements that act by even permutations then form a subgroup of index $2$.

*Part 1.* For $g \in G$ let $\lambda_g$ be the permutation $x \mapsto gx$ of the set $G$. By Cayley's theorem ([[grp.permutations.cayley]]) the map $g \mapsto \lambda_g$ is a homomorphism from $G$ to the group of permutations of the set $G$. Composing it with the sign ([[grp.permutations.sign]]) gives a homomorphism $\varepsilon$ from $G$ to the group with elements $1$ and $-1$, with $\varepsilon(g)$ the sign of $\lambda_g$.

Since $|G|$ is even, $G$ has an involution $b$ ([[grp.actions.cauchy]]). For every $x \in G$, $\lambda_b(x) = bx \ne x$, because $bx = x$ would give $b = e$; and $\lambda_b(\lambda_b(x)) = b^2 x = x$. So the cycles of $\lambda_b$ are the $m$ pairs $x, bx$: $\lambda_b$ is a product of $m$ disjoint transpositions. A transposition is odd, so $\varepsilon(b) = (-1)^m = -1$, as $m$ is odd. Hence $\varepsilon$ is onto, and its kernel $K$ is a normal subgroup of index $2$ ([[grp.homs.first-isomorphism]]), of order $m$.

*Part 2.* The order of every element of $K$ divides $|K| = m$ ([[grp.cosets.lagrange]]), so it is odd. If $g \notin K$ has order $n$, then $1 = \varepsilon(g^n) = \varepsilon(g)^n = (-1)^n$, so $n$ is even. So $K$ is exactly the set of elements of odd order, and this also proves part 3.

Now let $L$ be any subgroup of order $m$. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and the quotient $G/L$ has order $2$. For $g$ of odd order $n$, the order of the coset $gL$ divides both $n$ and $2$, so it is $1$ and $g \in L$. So $L$ contains the $m$ elements of $K$, and $L = K$. An automorphism of $G$ preserves the order of every element, so it maps the set of elements of odd order onto itself. $\blacksquare$

*Uses.* [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.actions.cauchy]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.cosets.index-two-normal]].
*Packaging.* Direct: a homomorphism onto a group of order $2$, shown to be onto by one element.

The argument of part 1 works whenever $G$ has an element $g$ whose regular permutation $\lambda_g$ is odd. If $g$ has order $2^j$ and $|G| = 2^j m$ with $m$ odd, then $\lambda_g$ is a product of $m$ disjoint cycles of length $2^j$, each odd, so $\lambda_g$ is odd and $G$ again has a normal subgroup of index $2$; Exercise 9 is the case $j = 2$. Only part 1 carries over: for $j \ge 2$ the kernel contains elements of even order, as $C_4$ shows, where it is the subgroup of order $2$. Iterating the argument, in the kernel of order $2^{j-1} m$, which contains $g^2$ of order $2^{j-1}$, and so on down, gives a subgroup of order $m$. An element $x$ of odd order $n$ has $\varepsilon(x)^n = 1$ with $n$ odd, so $\varepsilon(x) = 1$, and the same holds in each kernel; so every element of odd order lies in each successive kernel, the subgroup of order $m$ is the set of elements of odd order, and it is normal in $G$, since conjugation preserves orders. That is the case of the prime $2$ and a cyclic Sylow $2$-subgroup of Burnside's normal complement theorem, and it is no new idea. No second proof by a different idea is given here: the general form of Burnside's theorem, for a Sylow subgroup that lies in the centre of its normaliser, is proved by transfer, belongs to a later cluster, and is longer.

<!-- unit: kind=proof id=grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model of=grp.classification.twice-odd-with-cyclic-half check=attacked -->
**Proof of the theorem on a cyclic half: find the twist, solve for it, build a model of each solution.**

*Idea.* Everything outside the cyclic half acts on it by the same power $a \mapsto a^t$, and $t^2 \equiv 1$. The congruence splits prime by prime into "fix" or "invert". A direct product of a cyclic group (where $b$ fixes) and a dihedral group (where $b$ inverts) realises each choice, and the twist fixes the group by [[grp.classification.twist-determines-the-group]]. When $t \not\equiv 1$ the centre is the part of the cyclic half that $b$ fixes, and its order tells the twists apart.

*Part 1.* $\langle a \rangle$ has $m$ elements and index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and $G = \langle a \rangle \cup \langle a \rangle b$ for any $b$ outside it. Fix such a $b$. Since $\langle a \rangle$ is normal, $b a b^{-1} = a^t$ for some $t$ coprime to $m$ ([[grp.classification.twist-congruence]], part 3). Every other element outside $\langle a \rangle$ is $a^i b$ for some $i$, and since $\langle a \rangle$ is abelian,

$$(a^i b)\, a\, (a^i b)^{-1} = a^i (b a b^{-1}) a^{-i} = a^i a^t a^{-i} = a^t .$$

So every element outside $\langle a \rangle$ has the same twist $t$. The coset $b^2 \langle a \rangle$ is the square of the element $b \langle a \rangle$ of the group $G / \langle a \rangle$ of order $2$, so $b^2 \in \langle a \rangle$, and $b^2$ commutes with $a$. By part 1 of [[grp.classification.twist-congruence]], $a = b^2 a b^{-2} = a^{t^2}$, so $t^2 \equiv 1 \pmod m$. If $a'$ is another element of order $m$, then $\langle a' \rangle = \langle a \rangle$, because $\langle a \rangle$ is the only subgroup of order $m$ ([[grp.classification.twice-odd-index-two]], part 2). So $a' = a^u$ for some $u$, and $b a' b^{-1} = (a^t)^u = (a^u)^t = a'^t$: the twist on $a'$ is again $t$.

*Part 2.* Let $t^2 \equiv 1 \pmod m$. A common divisor of $m_1$ and $m_2$ divides both $t - 1$ and $t + 1$, hence their difference $2$, and it divides the odd number $m$; so it is $1$. Both $m_1$ and $m_2$ divide $m$ and are coprime, so $m_1 m_2$ divides $m$. Conversely, let $p^e$ be the exact power of a prime $p$ dividing $m$; $p$ is odd. Since $p^e$ divides $t^2 - 1 = (t - 1)(t + 1)$ and $p$ cannot divide both factors (it would divide $2$), $p^e$ divides one of them, hence divides $m_1$ or $m_2$. Doing this for every prime gives $m \mid m_1 m_2$, so $m = m_1 m_2$.

The map $t \mapsto (m_1, m_2)$ is injective: $t \equiv 1 \pmod{m_1}$ and $t \equiv -1 \pmod{m_2}$, and by the Chinese remainder theorem ([[grp.products.crt]]) these two congruences fix $t$ modulo $m_1 m_2 = m$. It is onto: given coprime $d_1, d_2$ with $d_1 d_2 = m$, choose $t$ with $t \equiv 1 \pmod{d_1}$ and $t \equiv -1 \pmod{d_2}$. Then $t^2 \equiv 1$ modulo $d_1$ and modulo $d_2$, so modulo $m$; and $\gcd(t - 1, m) = d_1$ because $t - 1 \equiv 0 \pmod{d_1}$ while $t - 1 \equiv -2 \pmod{d_2}$ and $\gcd(2, d_2) = 1$; likewise $\gcd(t + 1, m) = d_2$. An ordered pair of coprime factors with product $m$ is the same as a choice, for each of the $k$ primes dividing $m$, of the factor its full power goes into; there are $2^k$ choices.

*Part 3, completeness.* Let $G$ have twist $t$. It has an involution $b$ ([[grp.actions.cauchy]]), which lies outside $\langle a \rangle$ because $\langle a \rangle$ has odd order ([[grp.cosets.lagrange]]); so $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$ and $b a b^{-1} = a^t$. By [[grp.classification.twist-determines-the-group]], with $n = 2$, $G$ is isomorphic to every group of order $2m$ with an element of order $m$ generating a normal subgroup and an involution with the same twist. So it remains to show that the model has twist $t$.

*Part 3, the model.* If $t \equiv 1$, let $g$ generate $C_{2m}$; then $g^2$ has order $m$ (as $m$ is odd), $g^m$ is an involution, and they commute, so the twist is $1$. Otherwise $m_2 > 1$, so $m_2 \ge 3$. Let $c$ generate $C_{m_1}$, let $r, s$ be the rotation and reflection of $D_{m_2}$, and in $C_{m_1} \times D_{m_2}$ put $\alpha = (c, r)$ and $\beta = (e, s)$. The components of $\alpha$ commute and have the coprime orders $m_1$ and $m_2$, so $\alpha$ has order $m_1 m_2 = m$ ([[grp.foundations.commuting-coprime-orders]]); $\beta$ is an involution; the group has order $m_1 \cdot 2 m_2 = 2m$. Conjugating in each component,

$$\beta \alpha \beta^{-1} = (c,\ s r s^{-1}) = (c,\ r^{-1}) = (c^t,\ r^t) = \alpha^t ,$$

because $t \equiv 1 \pmod{m_1}$ and $t \equiv -1 \pmod{m_2}$. So the model has twist $t$. When $m_1 = 1$ the model is $D_m$ itself.

*Part 4.* By [[grp.classification.twist-determines-the-group]] every element of $G$ is $a^i b^j$ with $0 \le i < m$ and $j \in \lbrace 0, 1 \rbrace$, and $(a^i b^j)(a^k b^l) = a^{i + t^j k} b^{j + l}$. If $t \equiv 1$ the product rule is symmetric and $G$ is abelian, with centre of order $2m$. Let $t \not\equiv 1$.

- *The centre.* An element $a^i b$ does not commute with $a$, because $a^i b \cdot a = a^{i + t} b$ and $a \cdot a^i b = a^{i + 1} b$ differ. An element $a^i$ commutes with every power of $a$, and commutes with $b$ exactly when $b a^i b^{-1} = a^{it}$ equals $a^i$, that is when $m$ divides $i(t - 1)$, that is when $m / m_1$ divides $i$. There are $m_1$ such $i$ in the range $0 \le i < m$. So the centre has order $m_1$.
- *The involutions.* No element of $\langle a \rangle$ is an involution, its order being odd. For $a^i b$, $(a^i b)^2 = a^{i + ti} = a^{i(1 + t)}$, which is $e$ exactly when $m$ divides $i(1 + t)$, that is when $m / m_2$ divides $i$. There are $m_2$ such $i$, and this count holds for $t \equiv 1$ too, where $m_2 = 1$.

If $t \not\equiv t'$ are two twists, the centres have different orders: if one of the twists is $1$, that group has centre of order $2m$ and the other of order at most $m$; if neither is, then $m_1(t) \ne m_1(t')$, since by part 2 the pair $(m_1, m/m_1)$ determines the twist. Isomorphic groups have centres of the same order ([[grp.classification.standard-invariants]]), so groups with different twists are not isomorphic. Parts 1 to 4 together give exactly $2^k$ groups. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.classification.twist-congruence]], [[grp.classification.twice-odd-index-two]], [[grp.products.crt]], [[grp.actions.cauchy]], [[grp.cosets.lagrange]], [[grp.classification.twist-determines-the-group]], [[grp.foundations.commuting-coprime-orders]], [[grp.classification.standard-invariants]].
*Packaging.* Direct, in the three steps of a classification: completeness (part 3, first half), existence (part 3, second half), distinctness (part 4). Part 2 is arithmetic.

In the language of [[tech.classify-actions-up-to-equivalence]]: the actions of $C_2$ on $C_m$ are the residues $t$ with $t^2 \equiv 1$, and no two of them are equivalent, since $\mathrm{Aut}(C_2)$ is trivial and $\mathrm{Aut}(C_m)$ is abelian, so conjugating by it changes no action. That alone does not show that the groups differ: equivalent actions give isomorphic groups, but inequivalent actions can give isomorphic groups too. What separates them here is that the cyclic half is defined without choices, as the set of elements of odd order (part 2 of [[grp.classification.twice-odd-index-two]]), so an isomorphism must carry the cyclic half to the cyclic half and the twist to the twist. Part 4 shows the groups differ by their centres; [[x.grp.classification.order-30.10]] proves it a second way, by carrying the twist across an isomorphism. For order $pq$ several twists do give one group ([[grp.classification.twist-up-to-generator-change]]), because there the generator of the complement can be changed.

<!-- unit: kind=proof id=grp.classification.order-30.proof-by-counting of=grp.classification.order-30 check=attacked -->
**Proof A of the theorem on order 30: count the elements of orders 3 and 5.**

*Idea.* If neither a subgroup of order $3$ nor one of order $5$ were normal, there would be ten of the first and six of the second, holding $20 + 24 = 44$ elements of orders $3$ and $5$ in a group of $30$. So one is normal, and its product with the other is a subgroup of order $15$.

*A subgroup of order 15.* Let $n_3$ and $n_5$ be the numbers of subgroups of orders $3$ and $5$ of $G$. By [[grp.sylow.counting]], $n_3$ divides $10$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 10 \rbrace$; $n_5$ divides $6$ and is $1$ modulo $5$, so $n_5 \in \lbrace 1, 6 \rbrace$. Two different subgroups of prime order $p$ meet in a subgroup of each, which is $\lbrace e \rbrace$ by [[grp.cosets.lagrange]], so each holds $p - 1$ elements of order $p$ that no other holds. If $n_3 = 10$ and $n_5 = 6$, $G$ would have $10 \cdot 2 = 20$ elements of order $3$ and $6 \cdot 4 = 24$ of order $5$, which is $44 > 30$ elements. So $n_3 = 1$ or $n_5 = 1$, and the corresponding subgroup is normal ([[grp.sylow.normal-iff-unique]]). Let $P$ and $Q$ be subgroups of orders $3$ and $5$ ([[grp.sylow.existence]]). One of them is normal, so $PQ$ is a subgroup; $P \cap Q = \lbrace e \rbrace$, so $|PQ| = 3 \cdot 5 = 15$ ([[grp.cosets.product-formula]]). It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and a group of order $15$ is cyclic ([[grp.classification.eg-order-15]]).

*It is the only one.* A subgroup of index $2$ is normal with quotient of order $2$, so it contains the square of every element; an element $g$ of odd order $n$ is $g = (g^2)^{(n+1)/2}$, so it contains every element of odd order. $PQ$ consists of $15$ elements of odd order, so any subgroup of order $15$ contains $PQ$ and equals it.

*The four groups.* Let $a$ generate $PQ$. By [[grp.classification.twice-odd-with-cyclic-half]] with $m = 15$ and $k = 2$, $G$ has a twist $t$ with $t^2 \equiv 1 \pmod{15}$, there are four solutions, and $G$ is isomorphic to exactly one of four groups. The solutions are $t \equiv \pm 1 \pmod 3$ and $t \equiv \pm 1 \pmod 5$ combined ([[grp.products.crt]]), and the table gives the groups:

| $t$ | $m_1 = \gcd(t-1, 15)$ | $m_2 = \gcd(t+1, 15)$ | group | order of centre |
|---|---|---|---|---|
| $1$ | $15$ | $1$ | $C_{30}$ | $30$ |
| $14$ | $1$ | $15$ | $D_{15}$ | $1$ |
| $11$ | $5$ | $3$ | $C_5 \times D_3 = C_5 \times S_3$ | $5$ |
| $4$ | $3$ | $5$ | $C_3 \times D_5$ | $3$ |

Every involution $b$ lies outside $PQ$, so $b a b^{-1} = a^t$ with this $t$. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.cosets.lagrange]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.existence]], [[grp.cosets.product-formula]], [[grp.cosets.index-two-normal]], [[grp.classification.eg-order-15]], [[grp.classification.twice-odd-with-cyclic-half]], [[grp.products.crt]].
*Packaging.* Contradiction for the first step (too many elements), then direct.

<!-- unit: kind=proof id=grp.classification.order-30.proof-through-twice-odd of=grp.classification.order-30 check=attacked -->
**Proof B of the theorem on order 30: the subgroup of index 2.**

*Idea.* $30 = 2 \cdot 15$ with $15$ odd, so the theorem on order $2m$ hands over the subgroup of order $15$ at once.

By [[grp.classification.twice-odd-index-two]], $G$ has a normal subgroup $K$ of order $15$, and it is the only subgroup of order $15$. A group of order $15$ is cyclic ([[grp.classification.eg-order-15]]). The rest is the last paragraph of Proof A: [[grp.classification.twice-odd-with-cyclic-half]] with $m = 15$ gives the four twists and the four groups. $\blacksquare$

*Uses.* [[grp.classification.twice-odd-index-two]], [[grp.classification.eg-order-15]], [[grp.classification.twice-odd-with-cyclic-half]].
*Packaging.* Direct.

**Comparing the two proofs.** They differ only in how the subgroup of order $15$ is found, and the two ways are different ideas.

- Proof A uses the Sylow theorems and the arithmetic of $30$: it needs the lists $\lbrace 1, 10 \rbrace$ and $\lbrace 1, 6 \rbrace$ and the inequality $44 > 30$. It shows more than it needs, namely that a subgroup of order $3$ or one of order $5$ is normal, and it generalises in a different direction: to orders $pqr$, where the same count shows that some Sylow subgroup is normal ([[grp.sylow.order-pqr]]). It says nothing about $2m$ for other odd $m$.
- Proof B finds the subgroup of order $15$ without the Sylow theorems, from Cayley's theorem, the sign and an involution; the Sylow theorems enter only through the cited fact that a group of order $15$ is cyclic. It works for every order $2m$ with $m$ odd, and hands over the uniqueness of the subgroup with it. It hides which Sylow subgroups are normal; that has to be read off afterwards, and Exercise 4 asks for it.

Both proofs then need the same two further facts: that a group of order $15$ is cyclic, which is where the primes $3$ and $5$ matter ($3$ does not divide $5 - 1$), and the theorem on a cyclic half.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-four-groups-of-order-30 check=attacked,script -->
**Example (the four groups of order 30 side by side).** In each group let $a$ generate the subgroup of order $15$ and let $b$ be an involution, so that $b a b^{-1} = a^t$.

| Group | $t$ | Order of centre | Involutions | Conjugacy classes | Elements of order $6$ | Elements of order $10$ | Elements of order $30$ |
|---|---|---|---|---|---|---|---|
| $C_{30}$ | $1$ | $30$ | $1$ | $30$ | $2$ | $4$ | $8$ |
| $D_{15}$ | $14$ | $1$ | $15$ | $9$ | $0$ | $0$ | $0$ |
| $C_5 \times S_3$ | $11$ | $5$ | $3$ | $15$ | $0$ | $12$ | $0$ |
| $C_3 \times D_5$ | $4$ | $3$ | $5$ | $12$ | $10$ | $0$ | $0$ |

Every one of the four has exactly $2$ elements of order $3$, $4$ of order $5$ and $8$ of order $15$: these lie in the cyclic subgroup of order $15$, which has $\varphi(3) = 2$, $\varphi(5) = 4$ and $\varphi(15) = 8$ elements of these orders, and every element of odd order lies in it ([[grp.classification.twice-odd-index-two]]). The remaining elements are the $15$ products $a^i b$. Such an element has order $2$, $6$, $10$ or $30$, according as $(a^i b)^2 = a^{i(1+t)}$ is $e$, of order $3$, of order $5$, or of order $15$.

$C_{30}$ is abelian, so its centre is the whole group. In the three non-abelian groups the centre is the part of $\langle a \rangle$ fixed by $b$: nothing but $e$ for $D_{15}$, the subgroup $\langle a^3 \rangle$ of order $5$ for $C_5 \times S_3$, the subgroup $\langle a^5 \rangle$ of order $3$ for $C_3 \times D_5$. The number of involutions is $15$ divided by the order of the centre in the three non-abelian groups, as part 4 of [[grp.classification.twice-odd-with-cyclic-half]] gives ($m_1 m_2 = 15$). The classes: $D_{15}$ has the identity, seven classes of two rotations $r^{\pm i}$, and one class of $15$ reflections. In a direct product $(g, h)(x, y)(g, h)^{-1} = (g x g^{-1}, h y h^{-1})$, so $(x, y)$ and $(x', y')$ are conjugate exactly when $x$ is conjugate to $x'$ and $y$ to $y'$, and the classes of the product are the products of a class of each factor. So $C_5 \times S_3$ has $5 \cdot 3$ classes ($C_5$, being abelian, has $5$ and $S_3$ has $3$: the identity, the two $3$-cycles, the three transpositions) and $C_3 \times D_5$ has $3 \cdot 4$ ($D_5$ has $4$: the identity, two classes of two rotations, the five reflections).

<!-- unit: kind=example id=grp.classification.eg-orders-66-and-70 check=attacked -->
**Example (orders 66 and 70: four groups each).** The proof for order $30$ runs unchanged for $66 = 2 \cdot 3 \cdot 11$ and $70 = 2 \cdot 5 \cdot 7$, and the Sylow count is even easier.

*Order 66.* The number of subgroups of order $11$ divides $6$ and is $1$ modulo $11$, so it is $1$. So a subgroup $Q$ of order $11$ is normal, and with a subgroup $P$ of order $3$ it gives a subgroup $PQ$ of order $33$. The step that needs care is that $PQ$ is cyclic: in a group of order $33$ the subgroup of order $11$ is normal and an element of order $3$ has a twist $t$ with $t^3 \equiv 1 \pmod{11}$, and since $3$ does not divide $10 = 11 - 1$ the only solution is $t \equiv 1$, so the group is cyclic ([[grp.sylow.order-pq]]). The solutions of $t^2 \equiv 1 \pmod{33}$ are $1, 10, 23, 32$, and the groups are

$$C_{66}\ (t = 1), \qquad C_3 \times D_{11}\ (t = 10), \qquad C_{11} \times S_3\ (t = 23), \qquad D_{33}\ (t = 32),$$

with centres of orders $66, 3, 11, 1$ and with $1, 11, 3, 33$ involutions. For instance $10 \equiv 1 \pmod 3$ and $10 \equiv -1 \pmod{11}$, so an involution with twist $10$ fixes the part of order $3$ and inverts the part of order $11$.

*Order 70.* The number of subgroups of order $7$ divides $10$ and is $1$ modulo $7$, so it is $1$; the number of order $5$ divides $14$ and is $1$ modulo $5$, so it is also $1$. Their product is a subgroup of order $35$, cyclic because $5$ does not divide $6 = 7 - 1$. The solutions of $t^2 \equiv 1 \pmod{35}$ are $1, 6, 29, 34$, and the groups are

$$C_{70}\ (t = 1), \qquad C_5 \times D_7\ (t = 6), \qquad C_7 \times D_5\ (t = 29), \qquad D_{35}\ (t = 34),$$

with centres of orders $70, 5, 7, 1$ and with $1, 7, 5, 35$ involutions.

If $3$ divided $11 - 1$, or $5$ divided $7 - 1$, the subgroup of index $2$ could be a non-abelian group, and the theorem on a cyclic half would not cover every group of the order. That is what happens at order $42$, next.

<!-- unit: kind=example id=grp.classification.eg-order-42-outline check=attacked -->
**Example (order 42: six groups, an outline).** A group $G$ of order $42 = 2 \cdot 21$ has a subgroup $H$ of order $21$ and index $2$ ([[grp.classification.twice-odd-index-two]]), and $H$ is $C_{21}$ or the non-abelian group $C_7 \rtimes C_3$, in which an element of order $3$ has twist $2$ on an element of order $7$ ([[grp.classification.eg-order-21]], [[grp.zoo.c7-c3]]). This is where order $42$ parts from order $30$: $3$ divides $7 - 1$.

*$H$ cyclic.* The theorem on a cyclic half applies with $m = 21$. The solutions of $t^2 \equiv 1 \pmod{21}$ are $1, 8, 13, 20$, giving

$$C_{42}\ (t = 1), \qquad C_7 \times S_3\ (t = 8), \qquad C_3 \times D_7\ (t = 13), \qquad D_{21}\ (t = 20),$$

with centres of orders $42, 7, 3, 1$.

*$H$ non-abelian.* Now $G$ has no element of order $21$, so there is no twist to read off and the theorem on a cyclic half does not apply. There are exactly two such groups: $C_2 \times (C_7 \rtimes C_3)$, with centre of order $2$, and the group $F_{42}$ of maps $x \mapsto ux + v$ of the field $\mathbb{F}_7$ with $u \ne 0$, with trivial centre. That there are no others is [[x.grp.classification.order-30.15]].

The six groups are pairwise non-isomorphic: the centres have orders $42, 7, 3, 1, 2, 1$, and the two with trivial centre differ in their involutions, $21$ in $D_{21}$ against $7$ in $F_{42}$ (the maps $x \mapsto -x + v$). So there are six groups of order $42$, against four of order $30$, $66$ and $70$.

<!-- unit: kind=false-statement id=grp.classification.false-twice-odd-cyclic-half check=attacked -->
**False: "a group of order $2m$ with $m$ odd has a cyclic subgroup of index 2."**

*Why it is tempting.* It holds for every such order below $18$, and for $30$, $66$ and $70$; the subgroup of index $2$ always exists, and in all these cases it was cyclic.

*Witness.* $C_6 \times C_3$, of order $18$. Its elements of odd order form $C_3 \times C_3$, in which every element other than $e$ has order $3$, and by [[grp.classification.twice-odd-index-two]] that is its only subgroup of order $9$. No smaller witness exists: for $2m < 18$ with $m$ odd, $m$ is $1$ or a prime, and a group of prime order is cyclic. Two more of the five groups of order $18$ are witnesses, $S_3 \times C_3$ and $\mathrm{Dih}(C_3 \times C_3)$ ([[grp.classification.order-18]]).

*Where the argument fails.* The subgroup of index $2$ has order $m$, and the step "a group of order $m$ is cyclic" holds for $m = 15, 33, 35$ but not for $m = 9$ or $m = 21$. The orders $m$ for which every group of order $m$ is cyclic are characterised in [[grp.classification.cyclic-orders]].

<!-- unit: kind=false-statement id=grp.classification.false-four-times-odd-index-two check=attacked -->
**False: "a group of order $4m$ with $m$ odd has a subgroup of index 2."**

*Why it is tempting.* The proof for order $2m$ never seems to use more than "the order is even", and many groups of order $12$, $20$ and $28$ do have one.

*Witness.* $A_4$, of order $12 = 4 \cdot 3$, has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.zoo.a4]]). It is the smallest witness: the only order $4m$ with $m$ odd below $12$ is $4$, both groups of order $4$ have a subgroup of order $2$ ([[grp.classification.order-4]]), and the other four groups of order $12$ ([[grp.classification.order-12]]), $C_{12}$, $C_6 \times C_2$, $D_6$ and $\mathrm{Dic}_3$, each have a subgroup of order $6$.

*Where the argument fails.* An involution of a group of order $4m$ moves all $4m$ elements in $2m$ swaps, and $2m$ is even, so the involution is an even permutation. In $A_4$ every element acts by an even permutation, and the sign gives nothing. When the group has an element of order $4$ the argument can be repaired (Exercise 9); $A_4$ has none.

<!-- unit: kind=false-statement id=grp.classification.false-squarefree-cyclic check=attacked -->
**False: "a group of squarefree order is cyclic."**

*Why it is tempting.* All Sylow subgroups of such a group have prime order, so are cyclic, and the groups of order $15$, $33$, $35$ and $65$ are all cyclic.

*Witness.* $S_3$, of order $6 = 2 \cdot 3$. It is the smallest witness, since $1, 2, 3, 5$ are the smaller squarefree orders and groups of order $1$ or a prime are cyclic. Order $30$ has three witnesses: $D_{15}$, $C_5 \times S_3$, $C_3 \times D_5$.

*Where the argument fails.* Cyclic Sylow subgroups need not commute with each other. In $S_3$ the involution inverts the element of order $3$, which is allowed because $2$ divides $3 - 1$; at order $15$ no twist other than $1$ is allowed, because $3$ does not divide $5 - 1$.

<!-- unit: kind=false-statement id=grp.classification.false-nonabelian-order-30-centreless check=attacked,script -->
**False: "a non-abelian group of order 30 has trivial centre."**

*Why it is tempting.* The non-abelian groups of orders $6$, $10$, $14$ and $21$, namely $D_3$, $D_5$, $D_7$ ([[grp.classification.order-2p]]) and $C_7 \rtimes C_3$ ([[grp.classification.eg-order-21]]), have trivial centre, and so does $D_{15}$, the first non-abelian group of order $30$ one meets.

*Witness.* $C_5 \times S_3$, with centre $C_5 \times \lbrace e \rbrace$ of order $5$, and $C_3 \times D_5$, with centre of order $3$.

*Where the argument fails.* For order $pq$ a non-trivial twist moves the whole of the normal cyclic subgroup, so nothing in it is central. For order $30$ the twist acts on the parts of order $3$ and $5$ separately and may fix one of them; the centre is the fixed part, of order $\gcd(t - 1, 15)$.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.order-30.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $S_8$ let $a = (1\,2\,3)(4\,5\,6\,7\,8)$, and let

$$b_1 = (2\,3)(5\,8)(6\,7), \qquad b_2 = (2\,3), \qquad b_3 = (5\,8)(6\,7) .$$

(a) For each $i$, find the residue $t$ modulo $15$ with $b_i a b_i^{-1} = a^t$, and name the group $\langle a, b_i \rangle$ among the four groups of order $30$.
(b) Is there a subgroup of $S_8$ isomorphic to $C_{30}$?

<details>
<summary>Solution</summary>

**Answer.** (a) $b_1$: $t = 14$, $D_{15}$. $b_2$: $t = 11$, $C_5 \times S_3$. $b_3$: $t = 4$, $C_3 \times D_5$. (b) No.

(a) The element $a$ is a product of disjoint cycles of lengths $3$ and $5$, so it has order $15$. To conjugate a cycle by a permutation, apply the permutation to each entry of the cycle.

- $b_1$ fixes $1$ and $4$ and swaps $2 \leftrightarrow 3$, $5 \leftrightarrow 8$, $6 \leftrightarrow 7$. So $b_1 a b_1^{-1} = (1\,3\,2)(4\,8\,7\,6\,5)$, which is $a^{-1}$, because each cycle is reversed. So $t \equiv -1 \equiv 14$.
- $b_2 a b_2^{-1} = (1\,3\,2)(4\,5\,6\,7\,8)$: the $3$-cycle is reversed and the $5$-cycle is unchanged. Write $u = (1\,2\,3)$ and $v = (4\,5\,6\,7\,8)$, commuting, so $a^t = u^t v^t$; this equals $u^{-1} v$ exactly when $t \equiv -1 \pmod 3$ and $t \equiv 1 \pmod 5$, that is $t = 11$.
- $b_3 a b_3^{-1} = (1\,2\,3)(4\,8\,7\,6\,5) = u v^{-1}$, so $t \equiv 1 \pmod 3$ and $t \equiv -1 \pmod 5$, that is $t = 4$.

Each $b_i$ is an involution, which is not a power of $a$ since $a$ has odd order, and $b_i$ normalises $\langle a \rangle$. So $\langle a, b_i \rangle = \langle a \rangle \cup \langle a \rangle b_i$ has order $30$, and $a$ generates its subgroup of order $15$. By [[grp.classification.order-30]] the twist names the group: $14$ for $D_{15}$, $11$ for $C_5 \times S_3$, $4$ for $C_3 \times D_5$. The products can also be seen directly. Since $u$ and $v$ commute and have orders $3$ and $5$, $a^{10} = u^{10} v^{10} = u$ and $a^6 = u^6 v^6 = v$, so $u$ and $v$ lie in every $\langle a, b_i \rangle$. Then $\langle a, b_2 \rangle$ contains $\langle v \rangle$ and $\langle u, (2\,3) \rangle \cong S_3$, which move disjoint sets of points and so commute elementwise and meet in $e$; their product has $5 \cdot 6 = 30$ elements, so $\langle a, b_2 \rangle = \langle v \rangle \times \langle u, (2\,3) \rangle \cong C_5 \times S_3$. In the same way $\langle a, b_3 \rangle = \langle u \rangle \times \langle v, (5\,8)(6\,7) \rangle \cong C_3 \times D_5$, the second factor having order $10$ because $(5\,8)(6\,7)$ inverts $v$.

(b) An element of order $30$ in $S_8$ would be a product of disjoint cycles whose lengths have least common multiple $30$, so each of the primes $2$, $3$ and $5$ divides the length of some cycle. If three different cycles carry the three primes, they need at least $2 + 3 + 5 = 10$ points. If one cycle carries two of them, $p$ and $q$, its length is at least $pq$, and $pq \ge p + q$ because $pq - p - q = (p - 1)(q - 1) - 1 \ge 0$; with a cycle for the third prime, the cycles again need at least $10$ points. If one cycle carries all three, it has length at least $30$. Each case needs more than $8$ points. So $S_8$ has no element of order $30$ and no subgroup isomorphic to $C_{30}$. With the same $a$ the twist $1$ cannot occur: an involution commuting with $a$ would have to preserve each cycle of $a$, and the permutations of the cycle $(1\,2\,3)$ commuting with it are its powers, of odd order, and likewise for the $5$-cycle.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.eliminate-from-a-complete-list]].

**Where else.** Conjugating by relabelling is how the classes of $S_n$ are found ([[grp.permutations.conjugacy-is-cycle-type]]); naming a group by one invariant from a complete list is the method of [[grp.classification.eg-recognise-from-order-statistics]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false? Give a proof or a witness.

(a) Every group of order $50$ has an element of order $25$.
(b) In every group of order $30$, some involution commutes with some element of order $5$.
(c) Every group of order $70$ has exactly $24$ elements of order $35$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) $C_5 \times C_{10}$ has order $50$. For every element $(x, y)$, $(x, y)^{10} = (x^{10}, y^{10}) = (e, e)$, since the orders of $x$ and $y$ divide $5$ and $10$; so no element has order $25$. Its subgroup of index $2$, the set of elements of odd order, is $C_5 \times C_5$, which is not cyclic.

(b) In $D_{15}$, with rotation $r$ of order $15$ and reflection $s$, the elements of order $5$ are the rotations $r^{3i}$ with $i \not\equiv 0 \pmod 5$, and the involutions are the $15$ reflections $r^j s$. Conjugation by a reflection inverts every rotation: $(r^j s)\, r^k\, (r^j s)^{-1} = r^j r^{-k} r^{-j} = r^{-k}$. Since $r^{3i}$ has odd order, $r^{-3i} \ne r^{3i}$. So no involution of $D_{15}$ commutes with an element of order $5$. ($C_3 \times D_5$ is a second witness; in $C_{30}$ and $C_5 \times S_3$ the statement holds.)

A second route reads the answer from the table in [[grp.classification.eg-four-groups-of-order-30]]. In any group, an involution $b$ commutes with an element $x$ of order $5$ exactly when the group has an element of order $10$. If they commute, $bx$ has order $2 \cdot 5 = 10$, the two factors commuting and having coprime orders ([[grp.foundations.commuting-coprime-orders]]). Conversely, if $y$ has order $10$, then $y^5$ is an involution and $y^2$ has order $5$, and both are powers of $y$, so they commute. The table lists no element of order $10$ in $D_{15}$ or in $C_3 \times D_5$, and $4$ and $12$ of them in $C_{30}$ and $C_5 \times S_3$.

(c) By [[grp.classification.twice-odd-index-two]] a group of order $70 = 2 \cdot 35$ has a subgroup $K$ of order $35$, and $K$ is the set of elements of odd order; an element of order $35$ has odd order, so it lies in $K$. A group of order $35$ is cyclic ([[grp.sylow.order-pq]]: $5$ does not divide $7 - 1$). A cyclic group of order $35$ has exactly $\varphi(35) = \varphi(5)\,\varphi(7) = 4 \cdot 6 = 24$ elements of order $35$, the powers $a^i$ with $i$ coprime to $35$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.compute-order-as-lcm]] (the second route of (b)).

**Where else.** The same count of generators gives the rows of [[grp.classification.eg-table-up-to-15]]; it is the start of [[grp.foundations.totient-sum]]. The order of a product of commuting elements of coprime orders is also found in the models of [[grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** Let $G$ be a group of order $2m$ with $m$ odd, and let $K$ be a subgroup of index $2$. True or false? Give a proof or a witness.

(a) If $x$ and $y$ lie outside $K$, then $xy$ lies in $K$.
(b) $K$ is abelian.
(c) Every element of $G$ outside $K$ is an involution.
(d) Every subgroup of $G$ of odd order lies in $K$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) $K$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $G/K$ is a group of order $2$ ([[grp.cosets.quotient-group]]), with $K$ as its identity. The cosets $xK$ and $yK$ are both the other element of $G/K$, whose square is the identity; so $xyK = (xK)(yK) = K$ and $xy \in K$. (This part does not use that $m$ is odd.)

(b) The smallest odd order with a non-abelian group is $21$: every odd $m < 21$ is $1$, a prime, $9 = 3^2$ or $15$, and the groups of these orders are abelian (a group of prime order is cyclic, a group of order $9$ is abelian by [[grp.pgroups.order-p-squared]], and a group of order $15$ is cyclic by [[grp.classification.eg-order-15]]); $C_7 \rtimes C_3$ is non-abelian of order $21$ ([[grp.classification.eg-order-21]]). So take $G = C_2 \times (C_7 \rtimes C_3)$, of order $42$. Its elements of odd order are those of $\lbrace e \rbrace \times (C_7 \rtimes C_3)$, so by part 2 of [[grp.classification.twice-odd-index-two]] this is its only subgroup of order $21$, that is of index $2$; whichever $K$ is taken, it is $C_7 \rtimes C_3$, which is not abelian.

(c) In $C_6 = \langle g \rangle$, $m = 3$ and $K = \langle g^2 \rangle$; the element $g$ is outside $K$ and has order $6$.

(d) Let $L \le G$ have odd order. The order of each element of $L$ divides $|L|$ ([[grp.cosets.lagrange]]), so it is odd. The given $K$ has order $m$, so by part 2 of [[grp.classification.twice-odd-index-two]] it is the only subgroup of order $m$, the subgroup of part 1 of that theorem, and it is the set of elements of $G$ of odd order. So every element of $L$ lies in $K$.

**Techniques.** None from the registry. Part (a) computes in the quotient of order $2$, part (d) applies the theorem directly, and (b) and (c) are settled by the smallest witnesses at hand.

**Where else.** That a group of order $2m$ with $m > 1$ odd is not simple follows from part 1 of [[grp.classification.twice-odd-index-two]], since its subgroup of index $2$ is then neither $\lbrace e \rbrace$ nor $G$, and is [[x.grp.actions.n-factorial.13]]; the order $42$ of (b) is the subject of [[grp.classification.eg-order-42-outline]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.04 form=true-false marking=rule level=2 check=attacked -->
**Exercise 4.** True or false? Give a proof or a witness.

(a) Every group of order $30$ has a normal subgroup of order $3$ and a normal subgroup of order $5$.
(b) Every group of order $30$ has a normal subgroup of order $2$.
(c) Every group of order $30$ has a normal subgroup of order $10$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) Let $K$ be the subgroup of order $15$; it is normal and cyclic ([[grp.classification.order-30]]). A cyclic group has exactly one subgroup of each order dividing its order, so $K$ has one subgroup $P$ of order $3$ and one $Q$ of order $5$. Each is defined in $K$ without choices, so every automorphism of $K$ maps it to itself: $P$ and $Q$ are characteristic in $K$. For $g \in G$, conjugation by $g$ maps the normal subgroup $K$ onto itself and so restricts to an automorphism of $K$; it therefore maps $P$ onto $P$ and $Q$ onto $Q$ ([[grp.homs.characteristic-subgroup]]). So $P$ and $Q$ are normal in $G$. (Equally: every element of order $3$ or $5$ lies in $K$, so $P$ is the only subgroup of order $3$ in $G$ and $Q$ the only one of order $5$.)

(b) A normal subgroup $\lbrace e, z \rbrace$ of order $2$ is central: $g z g^{-1}$ is in it and is not $e$, so it is $z$. The centre of $D_{15}$ is trivial, so $D_{15}$ has no normal subgroup of order $2$. (Only $C_{30}$, of the four groups, has one.)

(c) Suppose $N \trianglelefteq D_{15}$ has order $10$. Then $N$ has an element of order $2$ ([[grp.actions.cauchy]]), which is a reflection $s$ since the rotations have odd order, and as $N$ is normal it contains every conjugate of $s$. All $15$ reflections of $D_{15}$ are conjugate: $r^i s r^{-i} = r^{2i} s$, and $2i$ runs through all residues modulo $15$ as $i$ does. So $N$ would have at least $15$ elements. Hence $D_{15}$ has no normal subgroup of order $10$. ($C_5 \times S_3$ has none either; $C_{30}$ and $C_3 \times D_5$ have one.)

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** The same passage from a normal cyclic subgroup to its subgroups is used for the subgroup of order $7$ in [[x.grp.classification.order-30.15]] and is the reason behind [[grp.homs.characteristic-subgroup]]; a non-example, normality that does not pass down through a subgroup that is merely normal, is in [[grp.cosets.normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.05 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 5.** Here is a proof that every group $G$ of order $30$ has a normal subgroup of order $3$. Exactly one step is wrong. Which, and why? Is the conclusion true?

1. By the Sylow theorems the number $n_3$ of subgroups of order $3$ divides $10$ and is $1$ modulo $3$, so $n_3 = 1$ or $n_3 = 10$.
2. Suppose $n_3 = 10$. Each subgroup of order $3$ has $3$ elements, so together they hold $10 \times 3 = 30$ elements.
3. So these subgroups fill all of $G$, and $G$ has no element of order $2$.
4. But $G$ has even order, so it has an element of order $2$. This contradiction shows $n_3 = 1$.
5. A subgroup that is the only one of its order is normal.

<details>
<summary>Solution</summary>

**Answer.** Step 2. The conclusion is true.

Two different subgroups of order $3$ meet only in $e$, but every one of them contains $e$. So the ten subgroups hold $e$ and $10 \times 2 = 20$ elements of order $3$: $21$ elements, not $30$. That leaves $9$ elements, enough room for elements of orders $2$ and $5$, and step 3 does not follow.

To see that the method is broken and not just this count, run the same argument at order $12$: there $n_3 \in \lbrace 1, 4 \rbrace$, and "$4 \times 3 = 12$ elements fill the group" would prove that every group of order $12$ has one subgroup of order $3$. But $A_4$ has four, holding $1 + 4 \times 2 = 9$ elements, and its three involutions fill the rest.

The conclusion holds for order $30$ for another reason: the subgroup of order $3$ is characteristic in the normal cyclic subgroup of order $15$ ([[x.grp.classification.order-30.04]]). The correct count, $20$ elements of order $3$ together with $24$ of order $5$, only shows that $n_3 = 1$ or $n_5 = 1$ (Proof A of [[grp.classification.order-30]]).

**Techniques.** [[tech.count-elements-until-no-room]].

**Where else.** The correct form of the count is used in [[grp.classification.order-12-normal-sylow]] and [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** (a) List the groups of order $130$, with the order of the centre of each.
(b) How many groups of order $210$ have an element of order $105$? What are the orders of their centres?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{130}$, $C_{13} \times D_5$, $C_5 \times D_{13}$, $D_{65}$, with centres of orders $130, 13, 5, 1$. (b) Eight, with centres of orders $210, 35, 21, 15, 7, 5, 3, 1$.

(a) $130 = 2 \cdot 65$ and $65 = 5 \cdot 13$. By [[grp.classification.twice-odd-index-two]] a group of order $130$ has a subgroup of order $65$. In a group of order $65$ the number of subgroups of order $13$ divides $5$ and is $1$ modulo $13$, so it is $1$, and an element of order $5$ has a twist $t$ on an element of order $13$ with $t^5 \equiv 1 \pmod{13}$; since $5$ does not divide $12$ the only solution is $1$, so the group of order $65$ is cyclic ([[grp.sylow.order-pq]]). So [[grp.classification.twice-odd-with-cyclic-half]] lists all groups of order $130$. The solutions of $t^2 \equiv 1 \pmod{65}$ combine $t \equiv \pm 1 \pmod 5$ with $t \equiv \pm 1 \pmod{13}$:

| $t$ | modulo $5$ | modulo $13$ | group | order of centre |
|---|---|---|---|---|
| $1$ | $1$ | $1$ | $C_{130}$ | $130$ |
| $14$ | $-1$ | $1$ | $C_{13} \times D_5$ | $13$ |
| $51$ | $1$ | $-1$ | $C_5 \times D_{13}$ | $5$ |
| $64$ | $-1$ | $-1$ | $D_{65}$ | $1$ |

(b) A group of order $210 = 2 \cdot 105$ with an element of order $105$ has a cyclic subgroup of order $105$, and $105 = 3 \cdot 5 \cdot 7$ has $k = 3$ prime factors, so there are $2^3 = 8$ such groups. For $t \not\equiv 1$ the centre has order $m_1$, the product of the primes whose part is fixed, any proper divisor of $105$ ($1, 3, 5, 7, 15, 21, 35$); for $t = 1$ it is $210$. Not every group of order $210$ is among them: $3$ divides $7 - 1$, so a group of order $105$ need not be cyclic.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** The same count gives [[grp.classification.eg-orders-66-and-70]]; the non-cyclic groups of order $21$ and $105$ come from [[grp.classification.eg-order-21]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** (a) Solve $t^2 \equiv 1$ modulo $45$ and modulo $63$.
(b) For each solution, name the group of order $90$ or $126$ with a cyclic subgroup of index $2$ and that twist, as a product of a cyclic and a dihedral group.
(c) Give a group of order $90$ that is not on your list.

<details>
<summary>Solution</summary>

**Answer.** (a) Modulo $45$: $1, 19, 26, 44$. Modulo $63$: $1, 8, 55, 62$. (b) $C_{90}$, $C_9 \times D_5$, $C_5 \times D_9$, $D_{45}$; $C_{126}$, $C_7 \times D_9$, $C_9 \times D_7$, $D_{63}$. (c) For instance $C_3 \times C_{30}$.

(a) First modulo $9$: $9$ divides $(t - 1)(t + 1)$, and $3$ cannot divide both factors since it would divide their difference $2$; so $9$ divides $t - 1$ or $t + 1$, and $t \equiv \pm 1 \pmod 9$. Modulo the primes $5$ and $7$ the solutions are $\pm 1$ in the same way. By the Chinese remainder theorem each choice of signs gives one residue:

- modulo $45$: $(+, +) \to 1$; $t \equiv 1 \pmod 9$, $t \equiv -1 \pmod 5$ $\to 19$; $t \equiv -1 \pmod 9$, $t \equiv 1 \pmod 5$ $\to 26$; $(-, -) \to 44$.
- modulo $63$: $(+, +) \to 1$; $t \equiv -1 \pmod 9$, $t \equiv 1 \pmod 7$ $\to 8$; $t \equiv 1 \pmod 9$, $t \equiv -1 \pmod 7$ $\to 55$; $(-, -) \to 62$.

For instance $19 = 2 \cdot 9 + 1$ and $19 = 4 \cdot 5 - 1$.

(b) The cyclic factor collects the prime powers on which $t \equiv 1$, the dihedral factor those on which $t \equiv -1$ (part 3 of [[grp.classification.twice-odd-with-cyclic-half]]): $t = 19 \to C_9 \times D_5$, $t = 26 \to C_5 \times D_9$, $t = 8 \to C_7 \times D_9$, $t = 55 \to C_9 \times D_7$, and $t = 1$, $t = -1$ give the cyclic and the dihedral group.

(c) The groups on the list have an element of order $45$. In $C_3 \times C_{30}$ every element $x$ satisfies $x^{30} = e$, so no element has order $45$. Its subgroup of index $2$ is $C_3 \times C_{15}$, not cyclic.

**Techniques.** None from the registry. The solution solves the congruence one prime power at a time and recombines the residues by the Chinese remainder theorem.

**Where else.** The same splitting of $t^2 \equiv 1$ appears in the opening pair and in Proof A of [[grp.classification.order-30]]; the units modulo $n$ are described in [[grp.homs.aut-of-cyclic]] and [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** True or false? Give a proof, or an invariant that tells the two groups apart.

(a) $C_9 \times D_5 \cong C_3 \times D_{15}$.
(b) $S_3 \times D_5 \cong C_2 \times D_{15}$.
(c) $C_2 \times D_{15} \cong D_{30}$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

Both groups in (a) have order $90$, and both in (b) have order $60$. The centre of a direct product is the product of the centres, since $(x, y)$ commutes with every $(g, h)$ exactly when $x$ commutes with every $g$ and $y$ with every $h$. The centres of $D_3 = S_3$, $D_5$ and $D_{15}$ are trivial: in each, $n$ is odd, a rotation $r^i$ commutes with $s$ only if $r^{-i} = r^i$, that is $r^{2i} = e$, which forces $r^i = e$ as $r$ has odd order, and a reflection $r^i s$ does not commute with $r$, because $(r^i s) r = r^{i-1} s$ and $r (r^i s) = r^{i+1} s$ differ. Isomorphic groups have centres of the same order ([[grp.classification.standard-invariants]]).

(a) The centre of $C_9 \times D_5$ is $C_9 \times \lbrace e \rbrace$, of order $9$; that of $C_3 \times D_{15}$ is $C_3 \times \lbrace e \rbrace$, of order $3$. So they are not isomorphic. (Equally, $C_9 \times D_5$ has an element of order $45$, while in $C_3 \times D_{15}$ an element $(x, y)$ has $y$ a rotation, of order dividing $15$, or a reflection, of order $2$, so its order divides $15$ or $6$.)

(b) The centre of $S_3 \times D_5$ is trivial, as $S_3 = D_3$ and $D_5$ have trivial centres. The centre of $C_2 \times D_{15}$ is $C_2 \times \lbrace e \rbrace$, of order $2$. So they are not isomorphic.

(c) Let $D_{30}$ have rotation $r$ of order $30$ and reflection $s$. The element $z = r^{15}$ satisfies $s z s^{-1} = r^{-15} = r^{15}$, so it commutes with $s$ and with $r$, and $Z = \lbrace e, z \rbrace$ is central. Let $H = \langle r^2, s \rangle$. The element $r^2$ has order $15$ and $s$ inverts it, so $H = \langle r^2 \rangle \cup \langle r^2 \rangle s$ has $30$ elements and is $D_{15}$ ([[grp.classification.dihedral-from-inverting-involution]]). $H$ has index $2$, so it is normal. $z \notin H$, because $z$ is an odd power of $r$ and not a reflection. So $H \cap Z = \lbrace e \rbrace$, $|HZ| = 60$, and $D_{30}$ is the internal direct product $H \times Z \cong D_{15} \times C_2$ ([[grp.products.internal-direct-product]]).

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.recognise-a-product-from-inside]], [[tech.recognise-a-dihedral-group]].

**Where else.** The same splitting $D_{2n} \cong D_n \times C_2$ for odd $n$ is [[x.grp.classification.what-classifying-means.05]] for $n = 3$ and appears in [[grp.classification.order-4p]]; the centre separates groups again in [[grp.classification.order-4p-distinct]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Permutations compose right to left: $(\sigma\tau)(y) = \sigma(\tau(y))$. Six of the eight lines below, put in the right order, prove: *a group $G$ of order $4m$, with $m$ odd, that has an element of order $4$ has a normal subgroup of index $2$.* Give the order, and say which two lines do not belong and why.

- A. Each of these $4$-cycles, $(x\ \ gx\ \ g^2x\ \ g^3x)$, equals the product $(x\ \ g^3x)(x\ \ g^2x)(x\ \ gx)$ of three transpositions, so it is odd.
- B. By Cayley's theorem $x \mapsto \lambda_x$ is a homomorphism; following it by the sign gives a homomorphism $\varepsilon$ from $G$ to the group with elements $1$ and $-1$, and $\varepsilon(g) = -1$ by the line before.
- C. Let $g \in G$ have order $4$, and let $\lambda_g$ be the permutation $x \mapsto gx$ of the set $G$.
- D. Since $\lambda_g$ moves every element and $\lambda_g^2$ is the identity, $\lambda_g$ is a product of $2m$ transpositions.
- E. So $\varepsilon$ is onto, and its kernel is a normal subgroup of index $2$.
- F. For $x \in G$ the elements $x, gx, g^2 x, g^3 x$ are different, as $g^k x = x$ only when $g^k = e$; so $\lambda_g$ is a product of $m$ disjoint $4$-cycles, one for each right coset $\langle g \rangle x$.
- G. Since $4$ divides $|G|$, the subgroup $\langle g \rangle$ is a Sylow $2$-subgroup of $G$.
- H. A product of $m$ odd permutations is odd when $m$ is odd, so $\lambda_g$ is odd.

<details>
<summary>Solution</summary>

**Answer.** C, F, A, H, B, E. Lines D and G do not belong.

C introduces $g$ and $\lambda_g$, which F needs. F produces "these $4$-cycles", which A refers to. H combines A with the count $m$ from F. B needs "the line before" to be the statement that $\lambda_g$ is odd, which is H's conclusion. E concludes from B. Each line refers only to lines placed before it, and these references force the order.

D is false: $\lambda_g^2 = \lambda_{g^2}$ is not the identity, since $g^2 \ne e$. G has a true conclusion, since a Sylow $2$-subgroup of a group of order $4m$ with $m$ odd has order $4$, but a bad reason: that $4$ divides $|G|$ does not make a subgroup of order $4$ a Sylow $2$-subgroup (in a group of order $8$ it would not be); what does is that $8$ does not divide $4m$. And the proof does not use the line at all.

The hypothesis "an element of order $4$" is needed: in $A_4$ there is none, every $\lambda_x$ is even, and there is no subgroup of index $2$. It is not a necessary condition, though: $D_6$ has no element of order $4$ and every $\lambda_x$ is even there, yet the rotations form a subgroup of index $2$.

**Techniques.** [[tech.act-on-itself-by-translation]], [[tech.track-a-parity-invariant]].

**Where else.** The case of an involution is the proof of [[grp.classification.twice-odd-index-two]] and [[x.grp.actions.n-factorial.13]]; the general form, with an element of order $2^j$ generating a Sylow $2$-subgroup, is the remark after that proof.

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.10 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 10.** Here is a second proof that groups of order $2m$ ($m \ge 3$ odd) with different twists are not isomorphic. One step is missing. Supply it.

Let $G$ and $G'$ have elements $a$ and $a'$ of order $m$, and involutions $b \notin \langle a \rangle$ and $b' \notin \langle a' \rangle$, with $b a b^{-1} = a^t$ and $b' a' b'^{-1} = a'^{t'}$. Let $\varphi : G \to G'$ be an isomorphism.

1. $\langle a \rangle$ is the set of elements of odd order of $G$, and $\langle a' \rangle$ that of $G'$. An isomorphism preserves orders, so $\varphi(\langle a \rangle) = \langle a' \rangle$.
2. So $\varphi(a) = a'^u$ for some $u$ coprime to $m$, as $\varphi(a)$ has order $m$.
3. $\varphi(b) \notin \langle a' \rangle$, because $b \notin \langle a \rangle$ and $\varphi$ is a bijection carrying $\langle a \rangle$ onto $\langle a' \rangle$.
4. By part 1 of [[grp.classification.twice-odd-with-cyclic-half]], every element of $G'$ outside $\langle a' \rangle$ conjugates $a'$ to $a'^{t'}$; by step 3 this holds for $\varphi(b)$, and raising to the power $u$ gives $\varphi(b)\, a'^u\, \varphi(b)^{-1} = a'^{ut'}$.
5. *(missing)*
6. So $ut \equiv ut' \pmod m$, as $a'$ has order $m$, and as $u$ is a unit modulo $m$, $t \equiv t'$.

<details>
<summary>Solution</summary>

**Answer.** Step 5: *apply $\varphi$ to the relation $b a b^{-1} = a^t$. Since $\varphi$ is a homomorphism, $\varphi(b)\, \varphi(a)\, \varphi(b)^{-1} = \varphi(a)^t$, that is $\varphi(b)\, a'^u\, \varphi(b)^{-1} = a'^{ut}$ by step 2. By step 4 the left side is also $a'^{ut'}$, so $a'^{ut} = a'^{ut'}$.*

The relation that defines the twist of $b$ is made of the group operation alone, so $\varphi$ carries it to a relation in $G'$ between $\varphi(b)$ and $\varphi(a)$; steps 2 and 4 say what the two sides of that relation are in terms of $a'$, and step 6 compares exponents.

This proof and the one in the Proofs section use different things. That proof computes an invariant of each group, the order of the centre, and compares; it needs the formula $m_1 = \gcd(t - 1, m)$ and the arithmetic of part 2. This proof shows directly that the twist is an invariant, using only that the cyclic half is defined without choices (step 1) and that all elements outside it have the same twist (step 4); it would apply to any family where the half is the set of elements of odd order and its automorphisms commute.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** That the elements of odd order form a subgroup defined without choices is part 2 of [[grp.classification.twice-odd-index-two]]; the same argument with a normal subgroup of order $p$ in place of the cyclic half is the "only if" half of [[grp.classification.order-p-squared-q-scheme]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.11 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 11.** Find two non-isomorphic groups of the same order $2m$, with $m$ odd, that have the same number of involutions and centres of the same order, with $2m$ as small as possible. Show that no smaller order will do.

<details>
<summary>Solution</summary>

**Answer.** Order $18$: $C_{18}$ and $C_6 \times C_3$, each with one involution and centre of order $18$. ($D_9$ and $\mathrm{Dih}(C_3 \times C_3)$, each with nine involutions and trivial centre, are another such pair.)

*The pair.* Both groups are abelian of order $18$, so each is its own centre. $C_{18}$ has exactly one involution, the element of order $2$ in a cyclic group of even order. In $C_6 \times C_3$ an element $(x, y)$ is an involution when $x$ has order $2$ and $y = e$ (as $C_3$ has no involution), and $C_6$ has one involution; so again one. They are not isomorphic: $C_{18}$ has an element of order $18$, and in $C_6 \times C_3$ every element satisfies $x^6 = e$. The second pair is in the table of [[grp.classification.order-18]].

*No smaller order.* The orders $2m < 18$ with $m$ odd are $2$, $6$, $10$ and $14$. Order $2$ has one group. For $m = p$ an odd prime there are exactly two groups, $C_{2p}$ and $D_p$ ([[grp.classification.order-2p]]), with $1$ and $p$ involutions. So no smaller order has two groups agreeing in both numbers.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Pairs of groups agreeing in many invariants are collected in [[grp.classification.false-agreeing-invariants-isomorphic]]; by part 4 of [[grp.classification.twice-odd-with-cyclic-half]], two groups of order $2m$ that both have a cyclic half are told apart by either number alone, so one group of a pair must have a half that is not cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.12 form=compute marking=rule level=3 check=attacked -->
**Exercise 12.** For each of the four groups of order $30$, find the number of subgroups of order $6$ and the number of order $10$, and say which of them are normal.

<details>
<summary>Solution</summary>

**Answer.**

| Group | Subgroups of order $6$ | Normal? | Subgroups of order $10$ | Normal? |
|---|---|---|---|---|
| $C_{30}$ | $1$ | yes | $1$ | yes |
| $D_{15}$ | $5$ | no | $3$ | no |
| $C_5 \times S_3$ | $1$ | yes | $3$ | no |
| $C_3 \times D_5$ | $5$ | no | $1$ | yes |

*Shape of the subgroups.* Let $P$ and $Q$ be the subgroups of orders $3$ and $5$; each is the only subgroup of its order and is normal (Exercise 4). A subgroup $L$ of order $6$ contains a subgroup of order $3$, which is $P$, and an involution $b$ ([[grp.actions.cauchy]]); $P \langle b \rangle$ is a subgroup since $P$ is normal, of order $6$ by [[grp.cosets.product-formula]], so $L = P \langle b \rangle$. Conversely $P\langle b \rangle$ has order $6$ for every involution $b$. The involutions in $P \langle b \rangle = P \cup Pb$ are the elements $cb$ ($c \in P$) with $(cb)^2 = c (b c b^{-1}) = e$. The only automorphisms of $P \cong C_3$ are the identity and inversion, so $b$ either inverts $P$ or centralises it. If $b$ inverts $P$ all three are involutions; if $b$ centralises $P$ only $b$ is, since then $cb$ has order $6$ for $c \ne e$. Each involution $b$ lies in exactly one subgroup of order $6$, since one containing $b$ contains $P\langle b \rangle$ and so equals it. Hence

$$\#\lbrace \text{subgroups of order } 6 \rbrace = \frac{\#\text{involutions}}{3 \text{ or } 1} .$$

The same holds for order $10$ with $Q$, and $5$ or $1$.

*The counts.* With $t$ the twist, $b$ inverts $P$ when $t \equiv -1 \pmod 3$ and $Q$ when $t \equiv -1 \pmod 5$. From the table in [[grp.classification.eg-four-groups-of-order-30]]: $C_{30}$, $1$ involution fixing both: $1$ and $1$. $D_{15}$, $15$ inverting both: $5$ and $3$. $C_5 \times S_3$ ($t = 11$), $3$ involutions inverting $P$ and fixing $Q$: $1$ and $3$. $C_3 \times D_5$ ($t = 4$), $5$ involutions fixing $P$ and inverting $Q$: $5$ and $1$.

*Normality.* A subgroup that is the only one of its order is normal. If there are several, they are all conjugate: the subgroups of order $2$ are the Sylow $2$-subgroups, so any two involutions $b, b'$ are conjugate, $b' = g b g^{-1}$ ([[grp.sylow.conjugacy]]), and then $g (P\langle b \rangle) g^{-1} = P \langle b' \rangle$. So none of several is normal.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The subgroups of $D_n$ are listed in [[grp.zoo.dn]]; a count of subgroups of one order through the elements they contain is also how [[grp.classification.order-12-normal-sylow]] finds the subgroup $V$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ have order $2m$ with $m$ odd, let $K$ be its subgroup of index $2$, and suppose that every element of $G$ outside $K$ has order $2$.

(a) Prove that $K$ is abelian and that every element outside $K$ sends each $h \in K$ to $h^{-1}$ by conjugation.
(b) Which groups of order $30$, and which of order $18$, have this property?

<details>
<summary>Solution</summary>

(a) Fix $b \notin K$. For $h \in K$ the element $hb$ is outside $K$ (as $K$ is a subgroup and $b \notin K$), so $(hb)^2 = e$, that is $h b h b = e$, and since $b = b^{-1}$ this reads $b h b^{-1} = h^{-1}$. So conjugation by $b$, which is an automorphism of the normal subgroup $K$, sends every element to its inverse. For $x, y \in K$, evaluate $b (xy) b^{-1}$ in two ways: as the inverse of $xy$ it is $y^{-1} x^{-1}$; as $(b x b^{-1})(b y b^{-1})$ it is $x^{-1} y^{-1}$. So $y^{-1} x^{-1} = x^{-1} y^{-1}$, and taking inverses $xy = yx$. Every element outside $K$ is $hb$ for some $h \in K$, and conjugation by $hb$ is conjugation by $b$ followed by conjugation by $h$, which does nothing on the abelian group $K$. $\blacksquare$

Conversely, if $K$ is abelian and $b$ inverts it, then $(hb)^2 = h (b h b^{-1}) b^2 = h h^{-1} = e$ for every $h \in K$; so the property holds exactly when $K$ is abelian and inverted by an outside involution.

(b) *Order 30.* $K$ is cyclic of order $15$ and is inverted, so the twist is $-1 \equiv 14$ and $G \cong D_{15}$, by [[grp.classification.order-30]] or directly by [[grp.classification.dihedral-from-inverting-involution]]. Check: all $15$ elements of $D_{15}$ outside the rotations are reflections.

*Order 18.* The property says that $G$ has $9$ involutions, all outside $K$. Of the five groups of order $18$ ([[grp.classification.order-18]]), those with $9$ involutions are $D_9$ ($K = C_9$ inverted) and $\mathrm{Dih}(C_3 \times C_3)$ ($K = C_3 \times C_3$ inverted). The others have $1$, $1$ and $3$ involutions.

**Techniques.** [[tech.evaluate-a-product-two-ways]].

**Where else.** The same two evaluations show that a group in which inversion is a homomorphism is abelian, and that a group of exponent $2$ is abelian ([[grp.foundations.exponent-two-abelian]]); groups of this shape for any abelian $K$ are the generalised dihedral groups, met as $\mathrm{Dih}(C_3 \times C_3)$ in [[lesson.grp.classification.orders-4p-and-p-squared-q]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.14 form=explore marking=judged level=3 check=attacked -->
**Exercise 14.** Involutions in groups of order $2m$ with $m$ odd.

(a) Count the involutions of $D_m$ and of $C_{2m}$ for $m = 3, 5, 7, 9, 15$, of the five groups of order $18$, and of the four groups of order $30$. In how many conjugacy classes do they fall in each case?
(b) State a conjecture about the number of involutions and the number of classes they form.
(c) Prove it.
(d) Does it hold for groups of order $4m$?

<details>
<summary>Solution</summary>

(a) $D_m$: $m$ involutions, the reflections. $C_{2m}$: $1$. Order $18$ ($C_{18}$, $C_6 \times C_3$, $D_9$, $S_3 \times C_3$, $\mathrm{Dih}(C_3 \times C_3)$): $1, 1, 9, 3, 9$. Order $30$ ($C_{30}$, $D_{15}$, $C_5 \times S_3$, $C_3 \times D_5$): $1, 15, 3, 5$. In every case the involutions form a single conjugacy class.

(b) *Conjecture.* In a group of order $2m$ with $m$ odd, all involutions are conjugate, and their number is odd and divides $m$.

(c) *Proof.* $|G| = 2m$ with $m$ odd, so a Sylow $2$-subgroup has order $2$ and is $\lbrace e, b \rbrace$ for an involution $b$; different involutions give different Sylow $2$-subgroups. By [[grp.sylow.conjugacy]] any two Sylow $2$-subgroups are conjugate, so any two involutions are: if $g \lbrace e, b \rbrace g^{-1} = \lbrace e, b' \rbrace$ then $g b g^{-1} = b'$. So the involutions form one conjugacy class, the class of $b$, whose size is the index of the centraliser $C_G(b)$ ([[grp.actions.class-size]]). That index divides $|G| = 2m$, and it is odd because $b \in C_G(b)$ makes $|C_G(b)|$ even while $2m$ has only one factor $2$; so it divides $m$. $\blacksquare$ (Equally: the number of involutions is the number $n_2$ of Sylow $2$-subgroups, which divides $m$ and is odd by [[grp.sylow.counting]].)

(d) No. In $V_4$, of order $4$, the three involutions are central and form three classes. In $D_6$, of order $12$, there are $7$ involutions in three classes: $r^3$, the reflections $s, r^2 s, r^4 s$, and the reflections $rs, r^3 s, r^5 s$. The proof breaks because a Sylow $2$-subgroup now has order $4$ and contains more than one involution.

*What else a reader might find.* For a group with a cyclic half the number of involutions is $m_2$, and $m_2$ times the order of the centre is $m$ when $G$ is not abelian (part 4 of [[grp.classification.twice-odd-with-cyclic-half]]). The centraliser of an involution has order $2m / m_2 = 2 m_1$; in $C_5 \times S_3$ it is $C_5 \times C_2$, of order $10$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.act-by-conjugation-on-elements]].

**Where else.** Counting a conjugacy class as the index of a centraliser is [[grp.actions.class-equation]]; that all elements of order $p$ are conjugate when the Sylow $p$-subgroup has order $p$ is also used in [[grp.sylow.simple-of-order-60]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.order-30.15 form=explore marking=judged level=4 check=attacked -->
**Exercise 15.** The groups of order $42$. By [[grp.classification.eg-order-42-outline]], a group of order $42$ whose subgroup of index $2$ is cyclic is one of four groups. Let $G$ have order $42$ and subgroup of index $2$ isomorphic to the non-abelian group $H$ of order $21$.

(a) Show that $G$ has a normal subgroup $P$ of order $7$ and a subgroup $L$ of order $6$ with $G = PL$ and $P \cap L = \lbrace e \rbrace$.
(b) Show that $L$ is cyclic.
(c) Show that $G$ is $C_2 \times H$ or the group $F_{42}$ of maps $x \mapsto ux + v$ of $\mathbb{F}_7$ ($u \ne 0$), and that these two are not isomorphic.
(d) How many groups of order $42$ are there?

<details>
<summary>Solution</summary>

(a) $H$ has exactly one subgroup $P$ of order $7$ ([[grp.classification.eg-order-21]]), so every automorphism of $H$ maps $P$ to itself. $H$ is normal in $G$ (index $2$), so conjugation by any $g \in G$ restricts to an automorphism of $H$ and maps $P$ onto $P$: $P$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]). The elements of order $3$ have odd order, so they lie in $H$, which, being of order $21$, is the set of elements of odd order of $G$ (part 2 of [[grp.classification.twice-odd-index-two]]); $H$ has $7$ subgroups of order $3$ (the number divides $7$ and is $1$ modulo $3$, and it is not $1$, since otherwise both Sylow subgroups of $H$ would be normal and $H$ would be their direct product, which is abelian), so $G$ has $7$ Sylow $3$-subgroups. These are conjugate in $G$ ([[grp.sylow.conjugacy]]), so the normaliser $L = N_G(C)$ of one of them, $C$, which is its stabiliser under conjugation, has index $7$ and order $6$ ([[grp.actions.orbit-stabiliser]]). $P \cap L = \lbrace e \rbrace$ by orders, and $|PL| = 42$ by [[grp.cosets.product-formula]], so $G = PL$.

(b) Let $a$ generate $P$ and $c$ generate $C$. Since $H$ is not abelian, $c a c^{-1} = a^s$ with $s \not\equiv 1 \pmod 7$; $s$ is $2$ or $4$. Conjugation gives a homomorphism from $L$ to $\mathrm{Aut}(P)$, the units modulo $7$, an abelian group; $c$ is sent to $s \ne 1$. A group of order $6$ is $C_6$ or $S_3$ ([[grp.classification.order-6]]). In $S_3$ the element of order $3$ is a commutator, $(1\,2)(1\,2\,3)(1\,2)^{-1}(1\,2\,3)^{-1} = (1\,3\,2)^2 = (1\,2\,3)$, and a homomorphism to an abelian group sends every commutator to $1$. So if $L \cong S_3$, then $c$ would act on $P$ as the identity; it does not. So $L \cong C_6$.

(c) Let $\ell$ generate $L$, so $\ell^2$ generates $C$ and $\ell^3 = b$ is the involution of $L$. Write $\ell a \ell^{-1} = a^u$. Then $u^2$ is the twist of $\ell^2$, a generator of $C$, so it is $s$ or $s^2$ and has order $3$; hence $u$ has order $3$ or $6$ in the units modulo $7$.

- *$u$ of order $6$* ($u = 3$ or $5$): then $b = \ell^3$ has twist $u^3 \equiv -1$. By [[grp.classification.twist-determines-the-group]] with $n = 6$, $G$ is determined by $u$, and the two choices give one group, since replacing $\ell$ by $\ell^5$, also a generator of $L$, turns $u = 3$ into $3^5 \equiv 5$ ([[grp.classification.twist-up-to-generator-change]]). In $F_{42}$ the maps $\alpha : x \mapsto x + 1$ and $\beta : x \mapsto 3x$ have orders $7$ and $6$, $\langle \alpha \rangle$ is normal, $\langle \alpha \rangle \cap \langle \beta \rangle = \lbrace e \rbrace$, and $\beta \alpha \beta^{-1} : x \mapsto 3(x/3 + 1) = x + 3$ is $\alpha^3$. So $G \cong F_{42}$.
- *$u$ of order $3$*: then $b$ has twist $u^3 \equiv 1$ on $a$, and $b$ commutes with $\ell$, so $b$ commutes with $a$ and $c$, which generate $H$. So $\langle b \rangle$ is central, meets $H$ in $e$, and $G = H \times \langle b \rangle \cong C_2 \times H$ ([[grp.products.internal-direct-product]]).

The centre of $C_2 \times H$ is $C_2 \times Z(H)$, of order $2$, as $H$ has trivial centre. The centre of $F_{42}$ is trivial: a map $x \mapsto ux + v$ commuting with $x \mapsto x + 1$ has $u = 1$, and $x \mapsto x + v$ commuting with $x \mapsto 3x$ has $v = 0$. So the two are not isomorphic.

(d) Six: $C_{42}$, $C_7 \times S_3$, $C_3 \times D_7$, $D_{21}$ with cyclic half, and $C_2 \times (C_7 \rtimes C_3)$, $F_{42}$ with non-abelian half. They are pairwise non-isomorphic by [[grp.classification.eg-order-42-outline]].

*What else a reader might find.* The same scheme, a normal subgroup $C_p$ with a complement acting through $\mathrm{Aut}(C_p)$, lists the groups of order $2pq$ whenever the Sylow $p$-subgroup is normal; and $F_{42}$ is the case $p = 7$ of the groups $x \mapsto ux + v$ of $\mathbb{F}_p$, which have order $p(p - 1)$ and, for $p \ge 3$, trivial centre, like $F_{20}$ ([[grp.zoo.f20]]); for $p = 2$ the group has order $2$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], [[tech.act-by-conjugation-on-subgroups]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.recognise-a-product-from-inside]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same passage of normality through a characteristic subgroup is Exercise 4; the normaliser of a Sylow subgroup as a complement appears in [[grp.classification.order-12-normal-sylow]]; groups of order $2pq$ in general are treated in [[grp.sylow.order-pqr]].

</details>

## Techniques in this lesson

**[[tech.act-on-itself-by-translation]]: let the group permute its own elements by left multiplication.** Used in the proof of [[grp.classification.twice-odd-index-two]], where an involution becomes a product of $m$ transpositions, and in Exercise 9, where an element of order $4$ becomes a product of $m$ four-cycles. Where else: [[grp.permutations.cayley]]; [[x.grp.actions.n-factorial.13]].

**[[tech.track-a-parity-invariant]]: a quantity with two values that some element flips gives a homomorphism onto a group of order 2.** Here the parity is the sign of the permutation $\lambda_g$, and the work is to find one element that flips it; used in the same two places. Where else: [[grp.permutations.sign]]; [[grp.permutations.alternating-group]].

**[[tech.show-normal-by-uniqueness]]: a subgroup that is the only one with a property preserved by automorphisms is characteristic.** Used in part 2 of [[grp.classification.twice-odd-index-two]] (the only subgroup of order $m$) and in Proof A of [[grp.classification.order-30]] (the only subgroup of order $15$). Where else: [[grp.sylow.normal-iff-unique]]; [[grp.homs.characteristic-subgroup]].

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are 1 modulo p.** Used in Proof A of [[grp.classification.order-30]], in [[grp.classification.eg-orders-66-and-70]] and in Exercise 6. Where else: [[grp.sylow.order-pq]]; [[grp.classification.order-4p]].

**[[tech.count-elements-until-no-room]]: count the elements that many Sylow subgroups must hold.** Used in Proof A of [[grp.classification.order-30]]; Exercise 5 is the same count done wrongly. Where else: [[grp.classification.order-12-normal-sylow]]; [[grp.sylow.order-pqr]]; [[grp.sylow.no-simple-below-60]].

**[[tech.multiply-by-a-normal-subgroup]]: the product of a subgroup with a normal subgroup is a subgroup of a new order.** Used in Proof A of [[grp.classification.order-30]] (order $15$ from $3$ and $5$) and in Exercise 12 (subgroups $P\langle b \rangle$). Where else: [[grp.cosets.product-formula]]; [[grp.classification.order-4p]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup defined without choices inside a normal subgroup is normal.** Used in Exercise 4 (the subgroups of orders $3$ and $5$ of $C_{15}$) and in Exercise 15 (the subgroup of order $7$ of $C_7 \rtimes C_3$). Where else: [[grp.homs.characteristic-subgroup]]; [[grp.classification.order-12-normal-sylow]].

**[[tech.take-an-outside-element-and-find-its-relations]]: pick an element outside a normal cyclic subgroup and pin down its power and its twist.** Used in part 1 of the proof of [[grp.classification.twice-odd-with-cyclic-half]] ($b^2 \in \langle a \rangle$ forces $t^2 \equiv 1$); Exercise 10 cites that result in its step 4. Where else: [[grp.classification.order-8]]; [[grp.classification.order-2p]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation maps the group into the automorphisms of a normal subgroup.** Used in the theorem on a cyclic half, where the image lies in the units modulo $m$, and in Exercise 15, where $L$ acts on $C_7$ through an abelian group. Where else: [[grp.homs.n-over-c]]; [[grp.classification.order-4p]].

**[[tech.classify-actions-up-to-equivalence]]: list the actions and identify the equivalent ones.** Used in the remark after the proof of [[grp.classification.twice-odd-with-cyclic-half]]: here no two actions are equivalent, so no two solutions are merged by the move; that the groups really differ comes from part 4 or Exercise 10, since inequivalent actions can still give isomorphic groups. Where else: [[grp.classification.twist-up-to-generator-change]]; [[grp.classification.order-p-squared-q-scheme]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a complement make the group a product.** Used in Exercise 8 ($D_{30} \cong D_{15} \times C_2$) and Exercise 15 ($C_2 \times H$); the models $C_{m_1} \times D_{m_2}$ of the theorem on a cyclic half are recognised through the twist rather than from inside. Where else: [[grp.products.internal-direct-product]]; [[x.grp.classification.what-classifying-means.05]].

**[[tech.compute-order-as-lcm]]: the order of a product of commuting elements of coprime orders.** Used in the model of the theorem on a cyclic half ($(c, r)$ has order $m_1 m_2$) and in the second route of Exercise 2(b) ($bx$ has order $10$). Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Used in part 4 of [[grp.classification.twice-odd-with-cyclic-half]] (the centre), in [[grp.classification.eg-order-42-outline]], and in Exercises 8, 11 and 15. Where else: [[grp.classification.standard-invariants]]; [[grp.classification.order-4p-distinct]].

**[[tech.separate-existence-completeness-distinctness]]: split a classification into its three claims.** The shape of the theorem on a cyclic half and of the statement on order $30$. Where else: [[grp.classification.order-12]]; [[grp.classification.order-4p]].

**[[tech.conjugate-by-relabelling]]: conjugate a cycle by applying the permutation to its entries.** Used in Exercise 1. Where else: [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.eliminate-from-a-complete-list]]: with a complete list in hand, compute invariants until one candidate is left.** Used in Exercise 1, where one invariant, the twist, names a subgroup of $S_8$. Where else: [[x.grp.classification.order-8.01]]; [[grp.classification.eg-recognise-from-order-statistics]].

**[[tech.count-elements-by-order]]: a cyclic subgroup of order d holds phi(d) elements of order d.** Used in Exercise 2 and in [[grp.classification.eg-four-groups-of-order-30]]. Where else: [[grp.foundations.totient-sum]].

**[[tech.transport-structure-along-an-isomorphism]]: what is defined from the operation alone is preserved.** Used in Exercise 10, carrying the relation $b a b^{-1} = a^t$, and with the set of elements of odd order the twist, across an isomorphism. Where else: [[grp.homs.characteristic-subgroup]]; [[grp.sylow.conjugacy]].

**[[tech.evaluate-a-product-two-ways]]: one product, two groupings, two hypotheses.** Used in Exercise 13, on $b(xy)b^{-1}$. Where else: [[grp.foundations.exponent-two-abelian]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Used in Exercise 14. Where else: [[grp.classification.eg-census-of-small-groups]].

**[[tech.act-by-conjugation-on-elements]]: classes are orbits and their sizes are indices of centralisers.** Used in Exercise 14. Where else: [[grp.actions.class-equation]].

**[[tech.act-by-conjugation-on-subgroups]]: a subgroup has as many conjugates as the index of its normaliser.** Used in Exercise 12 (the subgroups $P \langle b \rangle$ are conjugate) and in Exercise 15 (the normaliser of a Sylow $3$-subgroup has order $6$). Where else: [[grp.sylow.counting]].

**[[tech.recognise-a-dihedral-group]]: an element of order n and an involution inverting it.** Used in Exercise 8 for $D_{15}$ inside $D_{30}$, and in part 3 of the theorem on a cyclic half for the model $D_m$. Where else: [[grp.classification.order-4p]]; [[grp.classification.order-18]].

Exercises 3 and 7 use none of these techniques; each says so and says what it does instead. The remark after the proof of [[grp.classification.twice-odd-index-two]] notes that iterating that proof gives a normal complement to a cyclic Sylow $2$-subgroup, which is the move recorded as [[tech.use-the-smallest-prime-divisor]] with the prime $2$; Burnside's normal complement theorem in general is proved by transfer, a different idea, and this lesson does not use it.

## Connections

- **What the results use.** The theorem on order $2m$ uses only Cayley's theorem, the sign of a permutation and an involution ([[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.actions.cauchy]]); the actions cluster sets its first half as [[x.grp.actions.n-factorial.13]]. The theorem on a cyclic half uses the twist ([[grp.classification.twist-congruence]], [[grp.classification.twist-determines-the-group]]) and the Chinese remainder theorem ([[grp.products.crt]]). The theorem on order $30$ uses both, and Proof A uses the Sylow counts ([[grp.sylow.counting]]).
- **What they generalise.** The theorem on a cyclic half has the groups of order $2p$ as its case $m = p$ ([[grp.classification.order-2p]]): two solutions, $C_{2p}$ and $D_p$. Order $30$ is its case $m = 15$, and orders $66$, $70$ and $130$ are further cases.
- **What they contrast with.** At order $18 = 2 \cdot 9$ the subgroup of index $2$ need not be cyclic, and three of the five groups ([[grp.classification.order-18]]) lie outside the theorem on a cyclic half; at order $42$ the subgroup of index $2$ may be non-abelian and two of the six groups lie outside it. At order $4m$ the subgroup of index $2$ need not exist ([[grp.classification.false-four-times-odd-index-two]]). For order $pq$ several twists give one group ([[grp.classification.twist-up-to-generator-change]]); for order $2m$ each twist gives its own group.
- **The same idea elsewhere.** Proof A on order $30$ is the counting argument that every group of order $pqr$ has a normal Sylow subgroup ([[grp.sylow.order-pqr]]). The theorem on order $2m$ is the case of the prime $2$ and a Sylow subgroup of order $2$ of Burnside's normal complement theorem, which this library has not yet written; iterating its proof gives the case of a cyclic Sylow $2$-subgroup, while the general theorem needs transfer.
- **What uses them.** The orders $2m$ with $m$ odd are the first orders removed in the search for simple groups ([[grp.classification.simple-order-filters]], [[grp.classification.simple-up-to-200]]), and the table of orders $16$ to $31$ ([[grp.classification.orders-16-to-31]]) takes order $30$ from here.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined the whole lesson: the front matter, the opening paragraph, the pair, the three theorems and their four proofs, the comparison of the two proofs, the three examples, the four false statements, Exercises 1 to 15, and the sections on techniques and connections and this record. It did not read the script. It recomputed the table of the four groups of order $30$ (centres, involutions, numbers of classes, counts of elements of orders $3$, $5$, $6$, $10$, $15$, $30$), the counts and normality of Exercises 4 and 12, the data at orders $66$, $70$, $42$, $130$, $210$, $90$, $126$ and $18$, Exercise 1 (the twists $14$, $11$, $4$, the largest element order $15$ in $S_8$, no involution commuting with $a$), the subgroups of index $2$ at order $12$ and of $D_6$, the groups of order $42$, and by hand several steps of Exercises 5, 9 and 15, and found them all right. It raised 18 objections: 1 error, 2 gaps, 4 unclear points and 11 nits. Each was checked by re-deriving the mathematics, and where a number was in question by the script or by a direct computation, before it was answered. All 18 were accepted and are resolved by a change; none is open, and no unit is disputed. Every unit is now marked `attacked`. The changes made in this round were not attacked again; the script was rerun on them and asserts the new concrete claims.

1. [[x.grp.classification.order-30.09]], *error (form).* Lines A to F were printed in the order of the proof, and the only other lines, X and Y, were the two that do not belong, so there was nothing to order or pick; and the solution called Y true while its reason ("since $4$ divides $|G|$") does not make $\langle g \rangle$ a Sylow $2$-subgroup. *Fixed:* the eight lines now carry the labels A to H in a shuffled order, and the exercise asks for the order and for the two lines that do not belong, with reasons. The answer is C, F, A, H, B, E, and the solution says why the references between the lines force it. Line G (the old Y) keeps its bad warrant on purpose: the solution says that its conclusion is true, that the reason given is wrong (in a group of order $8$ a subgroup of order $4$ is not a Sylow $2$-subgroup; what makes it one is that $8$ does not divide $4m$), and that the proof does not use it.
2. [[x.grp.classification.order-30.01]], part (b), *gap.* The count "at least $2 + 3 + 5 = 10$ points" missed the case of one cycle whose length carries two of the primes. *Fixed:* the solution now treats three cycles, one cycle carrying two primes $p$ and $q$ (length at least $pq \ge p + q$, since $pq - p - q = (p - 1)(q - 1) - 1 \ge 0$) and one cycle carrying all three. The conclusion was right; the script checks it over all partitions of $8$.
3. Remark after [[grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model]] (not a unit of its own), *unclear (wrong warrant).* It inferred that the groups are pairwise non-isomorphic from the inequivalence of the actions, which does not follow in general. *Fixed:* the remark now says that inequivalent actions can give isomorphic groups, that what separates the groups here is that the cyclic half is the set of elements of odd order and so is carried to itself by every isomorphism, and that part 4 and [[x.grp.classification.order-30.10]] prove the distinctness. The entry for [[tech.classify-actions-up-to-equivalence]] in the section on techniques made the same inference and is changed to match.
4. Remark after [[grp.classification.twice-odd-index-two.proof-regular-representation]], *unclear.* (i) For an element of order $2^j$ "the conclusion follows again" holds only for part 1: for $j \ge 2$ the kernel contains elements of even order ($C_4$). (ii) Burnside's theorem for a cyclic Sylow $2$-subgroup was called a different idea, but its usual proof is this argument iterated. *Fixed:* the remark now says that only part 1 carries over, with $C_4$ as the witness; that iterating the argument gives a subgroup of order $m$ which, holding every element of odd order, is the set of them and is normal; that this is the cyclic case of Burnside's theorem and no new idea; and that the general theorem, for a Sylow subgroup in the centre of its normaliser, needs transfer. The last paragraph of the section on techniques and the Connections bullet now say the same.
5. [[grp.classification.twice-odd-index-two]], *nit.* "The hypothesis that $m$ is odd is used once" is wrong: part 2 also uses it, since the orders of the elements of $K$ divide $m$. *Fixed:* it now says the hypothesis is used twice, and where.
6. Paragraph after [[grp.classification.twice-odd-with-cyclic-half]] (not a unit), *gap.* "The list is complete exactly when every group of order $m$ is cyclic" was not argued in the "only if" direction. *Fixed:* the paragraph now argues both directions; for "only if", $H \times C_2$ with $H$ of order $m$ not cyclic has $H \times \lbrace e \rbrace$ as its only subgroup of order $m$, so it has no cyclic one.
7. [[grp.classification.eg-four-groups-of-order-30]], *nit.* "The centre is the part of $\langle a \rangle$ fixed by $b$: all of $G$ for $C_{30}$" contradicts itself, since the fixed part has order $15$ when $t = 1$. *Fixed:* the example now says that $C_{30}$ is abelian, so its centre is the whole group, and that in the three non-abelian groups the centre is the fixed part. The *Idea* of the proof on a cyclic half and the paragraph on the script, which repeated the slip, are changed to match.
8. [[grp.classification.eg-four-groups-of-order-30]], *nit.* The number of classes of a direct product was given without a reason. *Fixed:* the example now shows that conjugation acts in each factor, so the classes of the product are the products of classes, and names the classes of $S_3$ and $D_5$. The script asserts the class sizes of $D_{15}$, $S_3$ and $D_5$ and that the classes of $C_5 \times S_3$ and $C_3 \times D_5$ are exactly the products of classes.
9. Front matter, the connection from [[grp.classification.order-30]] to [[grp.classification.twice-odd-index-two]], *nit.* Its reason said both proofs use the theorem for the uniqueness of the subgroup of order $15$; Proof A proves uniqueness itself, by squares. *Fixed:* the reason now says that Proof B takes the subgroup and its uniqueness from the theorem, and that Proof A finds both by itself and uses the theorem only through part 1 of the theorem on a cyclic half.
10. [[x.grp.classification.order-30.03]], *Where else*, *nit.* Non-simplicity was said to follow from part (d), which is about uniqueness; it follows from part 1 of the theorem when $m > 1$. *Fixed.*
11. [[x.grp.classification.order-30.06]] and the section on techniques, *nit.* The exercise was tagged [[tech.multiply-by-a-normal-subgroup]], but its solution forms no product of subgroups. *Fixed:* the tag is removed there, and the entry in the section on techniques now names Exercise 12 only.
12. Exercises answered word for word by the text, *unclear.* Exercise 2(a), (b), (c) were stated in the theorem on order $30$, the table and the example; Exercise 3(a), (d) were part 2 of [[grp.classification.twice-odd-index-two]]; Exercise 4(a) was answered in the comparison of the proofs; Exercise 8(a), (b) followed from the theorem's list and its centres; and the missing step of Exercise 10 was the display in part 1 of the proof on a cyclic half. *Fixed,* keeping every id, form and level: Exercise 2 now asks about an element of order $25$ in groups of order $50$ (false, $C_5 \times C_{10}$), about an involution commuting with an element of order $5$ at order $30$ (false, $D_{15}$ and $C_3 \times D_5$), and about the elements of order $35$ in groups of order $70$ (true, $24$). Exercise 3(a) now asks whether the product of two elements outside $K$ lies in $K$, and 3(d) whether every subgroup of odd order lies in $K$. Exercise 8(a) and (b) now compare $C_9 \times D_5$ with $C_3 \times D_{15}$ and $S_3 \times D_5$ with $C_2 \times D_{15}$, which the text does not discuss. In Exercise 10 step 4 is now given, citing part 1 of the theorem on a cyclic half, and the missing step is step 5, carrying the relation $b a b^{-1} = a^t$ across $\varphi$; the tag [[tech.take-an-outside-element-and-find-its-relations]] is dropped from it, and the section on techniques changed to match. For Exercise 4 the text was changed instead: the comparison of the proofs no longer says which Sylow subgroups are normal but points to Exercise 4, because Exercise 4(a) is the standard exercise that the lesson's plan asks for and the giveaway was one clause of a remark. The lesson still has fifteen exercises in all eight forms and at levels 1 to 4.
13. `check` attributes and the paragraph on the script, *unclear (overclaim).* `script` was on units whose claims are general (complete lists at orders $42$, $66$, $70$, $130$; the minimality claims of the four false statements; the universal parts of Exercises 2 to 6, 11 and 13 to 15) while the theorems were not marked. *Fixed* by applying the rule adopted in [[lesson.grp.classification.five-groups-of-order-12]] and [[lesson.grp.classification.list-up-to-15]] unit by unit. A unit keeps `script` when the script asserts every concrete claim it makes about named, finite groups; general facts it only cites, or argues in a line, do not take `script` away. A unit loses `script` when its own statement is general (about every $m$, every group of an order, "no smaller witness", or a complete list resting on a classification proof) or when it proves a general claim by an argument of its own. Applied:
   - *Keep `script`.* The pair (its claims are about $D_{15}$, $C_5 \times S_3$ and residues modulo $15$; the congruence $t^2 \equiv 1$ in any such group is argued in a line, and that the four are all the groups is cited); [[grp.classification.eg-four-groups-of-order-30]] (four named groups; the facts that every element of odd order lies in the cyclic half and how classes of a direct product arise are cited or argued in a line); [[grp.classification.false-nonabelian-order-30-centreless]] (named witnesses, and the non-abelian groups of orders $6$, $10$, $14$, $21$ read from cited lists; the script now also checks $D_7$); Exercise 1 (claims about $S_8$, asserted by search over all its elements); Exercise 7 (congruences modulo $45$ and $63$, and named groups identified by the cited part 3); Exercise 8 (named groups; the triviality of the centres of $D_3$, $D_5$ and $D_{15}$ is argued for these three only, and asserted).
   - *Lose `script`.* [[grp.classification.eg-orders-66-and-70]] and [[grp.classification.eg-order-42-outline]] (complete lists resting on a classification argument); [[grp.classification.false-twice-odd-cyclic-half]], [[grp.classification.false-four-times-odd-index-two]] and [[grp.classification.false-squarefree-cyclic]] ("no smaller witness" or "the smallest witness"); Exercises 2, 3, 4, 5 and 6 (an answer is a claim about every group of an order, or about every group of order $2m$; in Exercise 5 that the conclusion holds for every group of order $30$); Exercise 9 (a proof of a general statement; the attacker did not name it, but the rule takes `script` from it); Exercise 11 ("no smaller order"); Exercise 12 (its solution proves by its own argument how the subgroups of orders $6$ and $10$ of any group of order $30$ arise; the attacker did not name it, but the rule takes `script` from it); Exercises 13, 14 and 15 (proofs of general claims). The theorems and their proofs remain without `script`, and Exercise 10 never had it.
   No sentence was removed to keep a mark; the script still asserts every concrete claim and every instance of the units that lost it.
14. [[x.grp.classification.order-30.01]], *nit.* "$\langle a, b_2 \rangle$ is visibly $\langle v \rangle \times \langle u, (2\,3) \rangle$" hid that $u$ and $v$ lie in it. *Fixed:* the solution now computes $a^{10} = u$ and $a^6 = v$, and shows that the two factors commute, meet in $e$ and have $30$ products; the same for $b_3$. The script asserts each step.
15. Front matter and citations, *nit.* [[grp.classification.false-four-times-odd-index-two]] cited [[grp.permutations.a4-no-subgroup-of-order-6]], not in `assumes`, and used the lists of groups of orders $4$ and $12$ without citing them; Exercise 3(b) used that groups of orders $9$ and $15$ are abelian without citation; Exercises 14(c) and 15(a) used that a class, or a set of conjugate subgroups, has the size of an index without citation; Exercise 4(c) used Cauchy's theorem without citation; the reason for [[grp.actions.cauchy]] named Exercise 15, which does not use it; and the reason for [[grp.products.crt]] claimed a use that does not occur. *Fixed:* [[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.classification.order-4]], [[grp.classification.order-12]], [[grp.pgroups.order-p-squared]], [[grp.actions.class-size]] and [[grp.actions.orbit-stabiliser]] are added to `assumes` with reasons and cited where used; the false statement names the four other groups of order $12$; Exercise 3(b) cites [[grp.pgroups.order-p-squared]] and [[grp.classification.eg-order-15]]; Exercise 4(c) cites [[grp.actions.cauchy]]; the reasons for [[grp.actions.cauchy]], [[grp.products.crt]], [[grp.classification.eg-order-15]] and [[grp.products.internal-direct-product]] now name the places that use them.
16. Comparison of the two proofs (not a unit), *nit.* "Proof B uses neither Sylow theorem", but it cites that a group of order $15$ is cyclic, which rests on them. *Fixed:* it now says that Proof B finds the subgroup of order $15$ without the Sylow theorems, and that they enter only through that cited fact.
17. [[x.grp.classification.order-30.03]], *nit.* The statement did not ask for a proof or a witness, though the solution gave both. *Fixed:* it now asks for them. [[x.grp.classification.order-30.08]] had the same omission and now asks for a proof or an invariant that separates the groups.
18. [[x.grp.classification.order-30.15]], *What else*, *nit.* "The groups $x \mapsto ux + v$ of $\mathbb{F}_p$ have trivial centre" fails for $p = 2$. *Fixed:* it now says $p \ge 3$ and that for $p = 2$ the group has order $2$. The script checks $p = 2, 3, 5, 7$.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined in full the units changed in round 1 and those it found worth re-deriving: [[grp.classification.twice-odd-index-two]]; [[grp.classification.twice-odd-index-two.proof-regular-representation]] with the remark after it; [[grp.classification.twice-odd-with-cyclic-half]] with the paragraph after it; [[grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model]] with its *Idea* and the remark after it; [[grp.classification.order-30.proof-through-twice-odd]] with the comparison of the proofs; [[grp.classification.eg-four-groups-of-order-30]]; [[grp.classification.false-four-times-odd-index-two]]; Exercises 1, 2, 3, 4, 6, 8, 9, 10, 14 and 15; the front matter; the changed entries of the section on techniques and the Connections bullet on Burnside's theorem; and the answers of round 1. It spot-checked the numbers, and whether they merit their marks, of [[grp.classification.eg-orders-66-and-70]], [[grp.classification.eg-order-42-outline]], [[grp.classification.false-twice-odd-cyclic-half]], [[grp.classification.false-squarefree-cyclic]], [[grp.classification.false-nonabelian-order-30-centreless]] and Exercises 5, 11, 12 and 13. It recomputed the table of the four groups, the new parts of Exercises 1, 2, 8, 9 and 15, the subgroups of order $6$ at order $12$, Exercise 3(b), the affine groups of $\mathbb{F}_p$ for $p \le 7$ and the instance of Exercise 10, and re-derived by hand the proofs of the theorems on order $2m$ and on a cyclic half and Exercises 3, 4(c), 9, 10, 14 and 15; it found them all right, and found every "Fixed" answer of round 1 applied as described. So the text that round 1 rewrote, including Exercise 10's new step 5, has now been attacked. It raised 6 objections: no error, no gap, 1 unclear point and 5 nits. Each was checked before it was answered; all 6 are resolved by a change, none is open, and no unit is disputed. The changes of this round (in Exercises 2, 3, 9 and 15, the *Idea* of the proof on a cyclic half, the front matter and this record) were not attacked again; the script was rerun and asserts the new instance claims.

1. Exercises 2, 3, 8, 9 and 10, the paragraph after [[grp.classification.twice-odd-with-cyclic-half]], the remarks after its proof and after the proof on order $2m$, and `checks.attack`, *unclear (overclaim).* These carried `attacked` although their text was written after round 1, and the record said the changes were not attacked again; Exercise 10's rewrite had no check of any kind. *Fixed:* this round is recorded here and in `checks.attack`, which now names both rounds and what each examined. The attacker re-derived these units in this round, so `attacked` on them is now true of their present text. No unit gains `script`: Exercises 2, 3, 9 and 10 make claims about every group of an order, or prove a general statement, and the script checks them only on instances.
2. [[x.grp.classification.order-30.02]], part (b), *nit.* An involution commutes with an element of order $5$ exactly when the group has an element of order $10$, and the table in [[grp.classification.eg-four-groups-of-order-30]] lists none in $D_{15}$ or $C_3 \times D_5$, so (b) can be read off in one step. *Fixed:* the solution now gives this as a second route, proving the equivalence both ways and naming the table, and tags [[tech.compute-order-as-lcm]] for it; the entry for that technique and the reason for [[grp.foundations.commuting-coprime-orders]] name the new use. The question is kept, since the first route, through the inverting reflections, is a different argument. The script asserts the equivalence on the four groups and the counts $4, 0, 12, 0$ of elements of order $10$.
3. [[x.grp.classification.order-30.09]], line A, *nit.* $(x\ \ g^3x)(x\ \ g^2x)(x\ \ gx) = (x\ \ gx\ \ g^2x\ \ g^3x)$ holds when permutations compose right to left (recomputed: it sends $x \mapsto gx \mapsto g^2x \mapsto g^3x \mapsto x$), and left to right it gives the inverse $4$-cycle; the lesson did not state its convention. In *Where else* "is Proof of" was garbled. *Fixed:* the statement of the exercise now opens with the convention, $(\sigma\tau)(y) = \sigma(\tau(y))$, as in the library's format; *Where else* now reads "the proof of". The script's check of line A uses the same convention, and a comment there says so.
4. Front matter `assumes` and citations, *nit.* The reasons omitted uses of [[grp.cosets.quotient-group]] and [[grp.cosets.index-two-normal]] (Exercise 3(a)), [[grp.cosets.product-formula]] (Exercise 15(a)), [[grp.classification.twist-determines-the-group]] (Exercise 15(c), with $n = 6$) and [[grp.classification.order-18]] (the false statement on a cyclic half); Exercise 3(b) used that $C_7 \rtimes C_3$ is non-abelian of order $21$ without citation; Exercise 15(a) put the elements of order $3$ in $H$ without citing part 2 of [[grp.classification.twice-odd-index-two]]. *Fixed:* each of these five reasons now names the use; Exercise 3(b) cites [[grp.classification.eg-order-21]], whose reason now names it; Exercise 15(a) says that $H$, of order $21$, is the set of elements of odd order, citing part 2.
5. [[x.grp.classification.order-30.03]], part (d), *nit.* The statement takes $K$ to be any subgroup of index $2$, while part 2 of [[grp.classification.twice-odd-index-two]] speaks of the $K$ of part 1. *Fixed:* the solution now says that the given $K$ has order $m$, so by part 2 it is the only subgroup of order $m$ and is the set of elements of odd order. Part (b) had the same silent step and now says that $C_7 \rtimes C_3$ is the only subgroup of index $2$ of $C_2 \times (C_7 \rtimes C_3)$, by the same part 2.
6. [[grp.classification.twice-odd-with-cyclic-half.proof-twist-then-model]], *Idea*, *nit.* "By the theorem of lesson 4" named a lesson by number. *Fixed:* it cites [[grp.classification.twist-determines-the-group]]. The Connections bullet that said "the twist of lesson 4" now cites the two units alone.

**Script.** `checks/order_30.py` builds every group it needs as an explicit multiplication table: the twisted groups $G_t$ of order $2m$ from the rule $(a^i b^j)(a^k b^l) = a^{i + t^j k} b^{j + l}$, cyclic and dihedral groups, direct products, permutation groups in $S_3$, $S_4$ and $S_8$, the generalised dihedral group of $C_3 \times C_3$, the groups $C_7 \rtimes C_3$ and $F_{42}$ (also as maps $x \mapsto ux + v$ of $\mathbb{F}_7$), and the affine groups of $\mathbb{F}_p$ for $p \le 7$. It asserts, unit by unit:

- the pair: the orders of $r$, $s$, $a$, $b$, $a^5$, $a^3$, the twists $14$ and $11$, the twists $4$ in $C_3 \times D_5$ and $1$ in $C_{30}$, and the four solutions $1, 4, 11, 14$ modulo $15$;
- [[grp.classification.eg-four-groups-of-order-30]]: every entry of the table, the twist of every involution, the counts of elements of orders $3$, $5$, $15$, that in the non-abelian groups the centre is the part of $\langle a \rangle$ fixed by the twist and that $C_{30}$ is its own centre, the classes of $D_{15}$, $S_3$ and $D_5$, and that the classes of the two direct products are the products of classes;
- [[grp.classification.false-nonabelian-order-30-centreless]]: the centres of the witnesses and of $D_3$, $D_5$, $D_7$, $C_7 \rtimes C_3$ and $D_{15}$, and the orders $\gcd(t - 1, 15)$;
- Exercises 1, 7 and 8: every stated answer and step, among them the centraliser of $a$ in $S_8$ (by search over all $40320$ permutations), the element orders of $S_8$ (over all partitions of $8$), the decompositions $\langle v \rangle \times \langle u, (2\,3) \rangle$ and $\langle u \rangle \times \langle v, (5\,8)(6\,7) \rangle$, the solutions modulo $45$ and $63$ with explicit isomorphisms onto the products named, $C_3 \times C_{30}$, the centres in Exercise 8(a) and (b), and the isomorphism $C_2 \times D_{15} \cong D_{30}$.

It also checks, as instances only, the units that do not carry `script`: the three parts of [[grp.classification.twice-odd-index-two]] on $21$ groups of order $2m$; the four parts of [[grp.classification.twice-odd-with-cyclic-half]] for every odd $m$ from $3$ to $45$ (the count $2^k$, the bijection with factorisations, the common twist of all outside elements, the centre and involution counts, and for $m \le 35$ an explicit isomorphism onto the model); for [[grp.classification.order-30]] that the four groups have the stated twists and are pairwise distinct; the Sylow numbers, solutions, centres, involutions and models of [[grp.classification.eg-orders-66-and-70]]; the twists, centres, involutions and distinct invariants of the six groups of [[grp.classification.eg-order-42-outline]]; the witnesses of the three false statements that lost the mark, with the groups of orders $4$ and $12$ having a subgroup of index $2$ except $A_4$; and the stated answers of Exercises 2 to 6, 9 and 11 to 15 on every group the lesson names (for Exercise 2(b) also the equivalence of its second route on the four groups of order $30$) (for Exercise 3(d) on the groups of order at most $30$). The completeness of the lists at orders $30$, $42$, $66$, $70$ and $130$, the minimality claims, and the universal parts of the exercises rest on the proofs, not on the script. Exercise 10 is an argument, and the script does not check it.

The units marked `script` are the pair, [[grp.classification.eg-four-groups-of-order-30]], [[grp.classification.false-nonabelian-order-30-centreless]], and Exercises 1, 7 and 8. Every other unit is marked `attacked` only.
