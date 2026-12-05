---
id: lesson.grp.classification.five-groups-of-order-12
title: Five groups of order 12 - the dicyclic group and how to tell the five apart
cluster: grp.classification
state: draft
assumes:
  - id: grp.free.presentation
    reason: The dicyclic group is defined by two presentations, and the example on the family with x^3 = y^4 = e is a family of presentations.
  - id: grp.free.von-dyck
    reason: Proof A of the theorem on the two presentations defines the maps between them, and the map onto the model in S_3 x C_4, by images of generators that satisfy the relations; so do the example on S_3 x C_2 and the solution of Exercise 10.
  - id: grp.free.tietze
    reason: Proof B of the theorem on the two presentations passes from one to the other by adding and deleting a generator.
  - id: grp.free.metacyclic-by-generators
    reason: Proof B of the theorem on the two presentations, and the example on the family with x^3 = y^4 = e, quote the criterion that the group with x^m = y^n = e and y x y^-1 = x^t has order exactly mn when t^n = 1 mod m.
  - id: grp.classification.twist-congruence
    reason: The example on the family with x^3 = y^4 = e and the false statement on x^4 = y^3 = e use that conjugating x by y n times raises its exponent to the power t^n.
  - id: grp.classification.twist-determines-the-group
    reason: Proof B of the theorem on the two presentations computes in the normal form x^i y^j with the product rule given there.
  - id: grp.classification.standard-invariants
    reason: Both proofs of distinctness use that the order statistics, being abelian, the existence of an element of a given order and the existence of a subgroup of a given order are preserved by isomorphisms.
  - id: grp.classification.eg-a4-not-d6
    reason: Proof B of distinctness separates A_4 from D_6 by the subgroups of order 6, as that example does.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The column on subgroups of order 6 in the table of the five groups, Proof B of distinctness, Exercise 4, and the centralisers of 3-cycles in the solution of Exercise 5.
  - id: grp.zoo.dic3
    reason: The data sheet of Dic_3. This lesson proves what it uses about Dic_3 and points there for the rest.
  - id: grp.zoo.dicn
    reason: Exercise 15 works with the dicyclic group of order 4n.
  - id: grp.zoo.a4
    reason: The elements of A_4 (the identity, three products of two transpositions, eight 3-cycles) and its subgroup of order 4.
  - id: grp.zoo.dn
    reason: D_n as the group with 2n elements r^i s^j, where r has order n, s has order 2 and s r s^-1 = r^-1, given by these relations.
  - id: grp.zoo.s3
    reason: S_3 as a factor of the models S_3 x C_2 and S_3 x C_4, and as the quotient of D_6 and of Dic_3 by the centre.
  - id: grp.zoo.d4
    reason: The comparison with order 8 in the opening pair and in the false statement on quotients by the centre.
  - id: grp.zoo.q8
    reason: The comparison with order 8 in the opening pair and in the false statements.
  - id: grp.classification.nonabelian-order-8
    reason: The answer to the opening pair compares D_6 and Dic_3 with D_4 and Q_8, which differ in the same way.
  - id: grp.products.direct-product
    reason: The groups C_6 x C_2, S_3 x C_2 and S_3 x C_4, and the order of an element of a direct product as the least common multiple of the orders of its coordinates.
  - id: grp.products.crt
    reason: C_12 is C_3 x C_4, and C_6 x C_2 is C_3 x C_2 x C_2.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The table of the five groups and the solution of Exercise 13 use that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.foundations.commuting-coprime-orders
    reason: In the case t = 1 of the twist family, and in the solution of Exercise 13, a product of commuting elements of orders 3 and 4 has order 12.
  - id: grp.classification.twist-up-to-generator-change
    reason: The example on the family with x^3 = y^4 = e notes that replacing y by y^3 changes the twist t to t^3 and so gives no new group.
  - id: grp.sylow.existence
    reason: The solution of Exercise 13 uses that a group of order 12 has a subgroup of order 3 and a subgroup of order 4.
  - id: grp.foundations.order-of-power
    reason: The orders of the powers of an element of order 6 or 12, used for the order statistics of C_12, D_6 and Dic_3.
  - id: grp.permutations.sign
    reason: The model of Dic_3 in S_3 x C_4 is the kernel of a homomorphism built from the sign.
  - id: grp.homs.kernel-normal
    reason: The kernel of a homomorphism is a subgroup, which makes the model in S_3 x C_4 a subgroup.
  - id: grp.classification.order-6
    reason: The table of the five groups counts subgroups of order 6 using that a group of order 6 is C_6 or S_3, so that in an abelian group it is cyclic and in any case it has an element of order 3; the example on Dic_3, the false statement on quotients by the centre and Exercise 4 recognise a non-abelian group of order 6 as S_3.
  - id: grp.cosets.lagrange
    reason: Used throughout for the possible orders of elements and subgroups.
  - id: grp.cosets.index-two-normal
    reason: The rotation subgroup of D_6 and the subgroup generated by a in Dic_3 are normal because their index is 2; the answer to the opening pair uses it.
  - id: grp.sylow.conjugacy
    reason: The solution of Exercise 6 uses that the Sylow 2-subgroups of a group are conjugate, hence isomorphic. The Sylow 2 column of the table does not need it, since every subgroup of order 4 is listed there.
  - id: grp.sylow.counting
    reason: The solution of Exercise 13 narrows the number of Sylow 3-subgroups of a group of order 12 to 1 or 4.
  - id: grp.actions.cauchy
    reason: The solutions of Exercises 9 and 12 and part (b) of Exercise 15 use that a group of even order has an element of order 2.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 9 uses that a group of order 4 is abelian.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 9 uses that a group which is the internal direct product of two abelian subgroups is abelian.
  - id: grp.homs.aut-of-cyclic
    reason: The solution of Exercise 13 uses that C_4 has exactly two automorphisms; Exercise 2 finds the two automorphisms of C_3 directly.
  - id: grp.homs.n-over-c
    reason: The solution of Exercise 13 lets the group act by conjugation on a normal subgroup of order 4 and reads off a homomorphism to its automorphism group.
  - id: grp.homs.inner-automorphisms
    reason: The solution of Exercise 10 identifies the inner automorphisms with the quotient by the centre.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 12 reads the size of an orbit off the order of a stabiliser.
  - id: grp.actions.class-size
    reason: The solution of Exercise 5 finds the size of a conjugacy class of A_4 as the index of a centraliser.
  - id: grp.cosets.core
    reason: The solution of Exercise 12 uses that the kernel of the action on an orbit is the core of a point stabiliser.
  - id: grp.solvable.derived-subgroup
    reason: Used only in the solution of Exercise 14, which finds the smallest normal subgroup with abelian quotient; no proof of the lesson uses it.
techniques:
  - tech.distinguish-by-an-invariant
  - tech.count-elements-by-order
  - tech.rewrite-to-a-normal-form
  - tech.detect-in-a-concrete-model
  - tech.define-on-generators-and-check-relations
  - tech.change-the-presentation
  - tech.separate-existence-completeness-distinctness
  - tech.take-an-outside-element-and-find-its-relations
  - tech.compute-order-as-lcm
  - tech.recognise-a-dihedral-group
  - tech.pin-down-a-map-by-generator-images
  - tech.abelianise
  - tech.act-on-cosets
  - tech.narrow-the-sylow-count
  - tech.count-elements-until-no-room
  - tech.act-on-normal-subgroup-by-automorphisms
  - tech.realise-inside-a-concrete-group
  - tech.tabulate-and-guess
  - tech.recognise-a-product-from-inside
  - tech.act-by-conjugation-on-elements
connections:
  - from: grp.classification.order-12
    rel: uses
    to: grp.classification.order-12-five-distinct
    reason: The classification of groups of order 12 says that every group of order 12 is isomorphic to exactly one of the five; the word "exactly" is this theorem.
  - from: grp.classification.eg-twist-3-4
    rel: specialises
    to: grp.free.metacyclic-by-generators
    reason: The family x^3 = y^4 = e, y x y^-1 = x^t is the case m = 3, n = 4 of the criterion t^n = 1 mod m.
  - from: grp.classification.pair-d6-and-dic3
    rel: same-idea-as
    to: grp.classification.pair-d4-and-q8
    reason: In both pairs a cyclic subgroup of index 2 is inverted by an outside element b, every outside element squares to b^2, and the two groups differ only in whether b^2 is e or the element of order 2 of the cyclic subgroup.
  - from: grp.classification.false-inverted-cyclic-is-dihedral
    rel: contrasts-with
    to: grp.classification.dihedral-from-inverting-involution
    reason: The lemma recognises D_n from an element of order n inverted by an element of order 2; the false statement drops "of order 2", and Dic_3 is the witness at n = 6.
  - from: grp.classification.eg-s3-times-c2-is-d6
    rel: specialises
    to: grp.classification.dihedral-from-inverting-involution
    reason: The example finds in S_3 x C_2 an element of order 6 and an involution inverting it, which is part 1 of the lemma with n = 6; the example proves the case it needs directly.
  - from: grp.classification.order-12-five-distinct.proof-three-questions
    rel: uses
    to: grp.classification.eg-a4-not-d6
    reason: The last question, whether there is a subgroup of order 6, is answered for A_4 and D_6 by that example.
  - from: grp.classification.dic3-two-presentations
    rel: illuminates
    to: grp.zoo.dicn
    reason: Dic_3 is the dicyclic group of order 4n for n = 3; Exercise 15 shows which members of the family split as C_n by C_4, and that n = 2 gives Q_8.
checks:
  scripts: [checks/five_groups_order_12.py]
  attack: {date: 2026-12-05, objections: 27, open: 0, note: "two rounds: round 1 read the whole lesson, 17 objections; round 2 the 15 units changed in round 1 or with an error or gap objection, 10 objections; all resolved, and the changes of round 2 were not attacked again"}
---

# Five groups of order 12 - the dicyclic group and how to tell the five apart

Order $12$ is, after order $8$, the second order with five groups. Four of them are familiar: the cyclic group, a product of cyclic groups, the even permutations of four points and the symmetries of a regular hexagon. The fifth, the dicyclic group, is less familiar, and most of this lesson is about it: two presentations of it, a proof that it has exactly twelve elements, and a concrete copy. The lesson then sets the five side by side and proves that no two are isomorphic. That every group of order $12$ is one of the five is the next lesson, [[lesson.grp.classification.order-12-completeness]].

Notation. An *involution* is an element of order $2$. An element $b$ *inverts* an element $a$ if $b a b^{-1} = a^{-1}$. $D_6$ is the dihedral group of order $12$, written with a rotation $r$ of order $6$ and a reflection $s$ with $s^2 = e$ and $s r s^{-1} = r^{-1}$; its twelve elements are $r^i s^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$ ([[grp.zoo.dn]]). The *order statistics* of a finite group are the numbers of its elements of each order, written $d{:}c$ for "$c$ elements of order $d$", with the identity left out.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-d6-and-dic3 check=attacked -->
**Two groups of order 12 generated by an element of order 6 and an element inverting it.**

*Case 1: the symmetries of a regular hexagon.* Number the corners $1, \dots, 6$ anticlockwise. Let $a$ be the turn through a sixth of a revolution anticlockwise, $a = (1\,2\,3\,4\,5\,6)$, and let $b$ be the reflection in the line through corner $1$ and the centre, $b = (2\,6)(3\,5)$. Conjugating $a$ by $b$ relabels the entries of the cycle by $b$, which gives $(1\,6\,5\,4\,3\,2) = a^{-1}$. So

$$a^6 = e, \qquad b^2 = e, \qquad b a b^{-1} = a^{-1} = a^5 .$$

The twelve symmetries are the six turns $a^i$ and the six reflections $a^i b$ ($0 \le i < 6$). The powers $a^0, \dots, a^5$ have orders $1, 6, 3, 2, 3, 6$. For a reflection,

$$(a^i b)^2 = a^i\,(b a^i b^{-1})\,b^2 = a^i a^{-i}\, b^2 = b^2 = e,$$

using $b a^i b^{-1} = (b a b^{-1})^i = a^{-i}$. So all six reflections are involutions.

*Case 2: a group of complex matrices.* Let $\omega = \tfrac12 + \tfrac{\sqrt3}{2} i$, a complex number with $\omega^3 = -1$ and $\omega^6 = 1$, and $\omega^k \ne 1$ for $0 < k < 6$. Let

$$a = \begin{pmatrix} \omega & 0 \\ 0 & \omega^{-1} \end{pmatrix}, \qquad b = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}.$$

Then $a^k$ is the diagonal matrix with entries $\omega^k, \omega^{-k}$, so $a$ has order $6$ and $a^3 = -I$. Squaring $b$ gives $b^2 = -I$. For any diagonal matrix with entries $p, q$, conjugation by $b$ swaps the two entries, so $b a b^{-1}$ is diagonal with entries $\omega^{-1}, \omega$:

$$a^6 = I, \qquad b^2 = a^3 = -I, \qquad b a b^{-1} = a^{-1} = a^5 .$$

Consider the twelve matrices $a^i$ and $a^i b$ ($0 \le i < 6$). The $a^i$ are diagonal and different from one another; each $a^i b$ has zeros on the diagonal and $-\omega^i$, $\omega^{-i}$ off it, so these six differ from one another and from the $a^i$. The rules $b a^k = a^{-k} b$ and $b^2 = a^3$ turn the product of any two of the twelve into one of the twelve, and the inverse of each is among them, so they form a group of order $12$. The powers of $a$ have orders $1, 6, 3, 2, 3, 6$ as before. For the others the same computation as in Case 1 gives

$$(a^i b)^2 = a^i a^{-i}\, b^2 = b^2 = -I ,$$

so each $a^i b$ has order $4$.

**Prompt.** Count the involutions in each group. In each, what is the square of an element $a^i b$ outside $\langle a \rangle$, and why does it not depend on $i$? What did the two non-abelian groups of order $8$ show that predicts the answer?

<details>
<summary>What the two cases share</summary>

Case 1 has seven involutions: $a^3$ and the six reflections. Case 2 has one: $a^3 = -I$. The six matrices $a^i b$ all have order $4$.

In both groups every element outside $\langle a \rangle$ squares to $b^2$, because $b$ inverts every power of $a$ and so $(a^i b)^2 = a^i a^{-i} b^2$. So the two groups differ in exactly one fact, the value of $b^2$, and that fact decides the orders of all six outside elements at once.

There are only these two values. In a group of order $12$ generated by $a$ of order $6$ and $b$ inverting it, $\langle a \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and the quotient has order $2$; hence $b^2 \in \langle a \rangle$. Then $b$ commutes with $b^2$ and also inverts it, so $b^2 = (b^2)^{-1}$, and the only powers of $a$ equal to their own inverses are $e$ and $a^3$. So $b^2 = e$ or $b^2 = a^3$.

Order $8$ showed the same split with $a$ of order $4$: $D_4$, where $b^2 = e$, has five involutions, and $Q_8$, where $b^2 = a^2$, has one ([[grp.classification.pair-d4-and-q8]], [[grp.classification.nonabelian-order-8]]). Case 2 is the *dicyclic group* $\mathrm{Dic}_3$, the subject of this lesson.

</details>

## Statements

The five groups of the lesson are

$$C_{12}, \qquad C_6 \times C_2, \qquad A_4, \qquad D_6, \qquad \mathrm{Dic}_3 .$$

By the Chinese remainder theorem ([[grp.products.crt]]), $C_{12} \cong C_3 \times C_4$ and $C_6 \cong C_3 \times C_2$, so $C_6 \times C_2 \cong C_3 \times C_2 \times C_2$. The names $C_6 \times C_2$ and $C_3 \times C_2 \times C_2$ (and $C_2 \times C_6$) name one group; this library writes $C_6 \times C_2$. The dicyclic group is defined by the following theorem.

<!-- unit: kind=theorem id=grp.classification.dic3-two-presentations check=attacked,script -->
**Theorem (the dicyclic group of order 12 and its two presentations).** Let $G_1$ and $G_2$ be the groups given by the presentations ([[grp.free.presentation]])

$$G_1 = \langle a, b \mid a^6 = e,\ b^2 = a^3,\ b a b^{-1} = a^5 \rangle, \qquad G_2 = \langle x, y \mid x^3 = e,\ y^4 = e,\ y x y^{-1} = x^2 \rangle .$$

1. There is an isomorphism $\varphi : G_2 \to G_1$ with $\varphi(x) = a^2$ and $\varphi(y) = b$. Its inverse $\psi$ has $\psi(a) = x^2 y^2$ and $\psi(b) = y$.
2. $G_1$ has exactly $12$ elements. They are $a^i b^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$, and these twelve are different from one another. The element $a$ has order $6$ and $b$ has order $4$. Likewise the elements of $G_2$ are the twelve different products $x^i y^j$ with $0 \le i < 3$ and $0 \le j < 4$.
3. $G_1$ is not abelian. Its only involution is $a^3 = b^2$, and its centre is $\lbrace e, a^3 \rbrace$.

This group is the *dicyclic group of order $12$*, written $\mathrm{Dic}_3$ ([[grp.zoo.dic3]]). Since $a^5 = a^{-1}$, the third relation of $G_1$ says that $b$ inverts $a$. In the language of [[lesson.grp.classification.orders-2p-pq-and-p-squared]], $G_2$ is a group with $x$ of order $3$, $y$ of order $4$ and twist $t = 2$.

Part 2 has two halves. "At most $12$ elements" uses only the relations of $G_1$. "At least $12$" cannot come from the relations alone, since relations only ever make a group smaller; it needs a group in which the relations hold and which visibly has $12$ elements.

<!-- unit: kind=theorem id=grp.classification.order-12-five-distinct check=attacked,script -->
**Theorem (the five groups are different).** Each of $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$ has order $12$, and no two of them are isomorphic.

A classification of the groups of an order makes three claims: the listed groups exist, every group of the order is isomorphic to one of them, and no two of them are isomorphic. For order $12$ this lesson proves the first and the third: the first by the models of [[grp.classification.eg-five-groups-of-order-12]] (for $\mathrm{Dic}_3$, by the theorem above), the third by this theorem. The second is [[grp.classification.order-12]].

## Proofs

<!-- unit: kind=proof id=grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model of=grp.classification.dic3-two-presentations check=attacked -->
**Proof A: maps between the presentations, a normal form, and a model in $S_3 \times C_4$.**

*Idea.* Maps defined on generators that respect the relations give the isomorphism. Pushing every $b$ to the right bounds the order above by $12$; a concrete group of order $12$ in which the relations hold bounds it below.

*Part 1.* By von Dyck's theorem ([[grp.free.von-dyck]]), a choice of images for the generators that satisfies the defining relations extends to a homomorphism. Two facts about $G_1$ are used: $b a^k b^{-1} = (b a b^{-1})^k = a^{5k} = a^{-k}$ for every $k$, because conjugation by $b$ is a homomorphism; and $b^4 = (b^2)^2 = a^6 = e$.

For $\varphi$, check the relations of $G_2$ on $a^2$ and $b$: $(a^2)^3 = a^6 = e$; $b^4 = e$; and $b a^2 b^{-1} = a^{-2} = a^4 = (a^2)^2$. So $\varphi$ exists.

For $\psi$, first note a fact about $G_2$: $y^2$ commutes with $x$, because

$$y^2 x y^{-2} = y\,(y x y^{-1})\,y^{-1} = y x^2 y^{-1} = (y x y^{-1})^2 = x^4 = x .$$

Put $u = x^2 y^2$. Since $x^2$ and $y^2$ commute, $u^k = x^{2k} y^{2k}$ for every $k \ge 0$. Check the relations of $G_1$ on $u$ and $y$: $u^6 = x^{12} y^{12} = e$; $u^3 = x^6 y^6 = y^2$, using $x^3 = e$ and $y^4 = e$; and

$$y u y^{-1} = (y x y^{-1})^2 \cdot y y^2 y^{-1} = x^4 y^2 = x y^2 = x^{10} y^{10} = u^5 .$$

So $\psi$ exists. Now $\psi(\varphi(x)) = \psi(a^2) = u^2 = x^4 y^4 = x$ and $\psi(\varphi(y)) = y$. A homomorphism out of $G_2$ is determined by the images of $x$ and $y$, so $\psi \circ \varphi$ is the identity of $G_2$. Likewise $\varphi(\psi(a)) = \varphi(x^2 y^2) = a^4 b^2 = a^4 a^3 = a^7 = a$ and $\varphi(\psi(b)) = b$, so $\varphi \circ \psi$ is the identity of $G_1$. Hence $\varphi$ and $\psi$ are inverse isomorphisms.

*Part 2, at most $12$.* Multiplying $b a^k b^{-1} = a^{-k}$ on the right by $b$ gives $b a^k = a^{-k} b$. Since $a^{-1} = a^5$ and $b^{-1} = b^3$, every element of $G_1$ is a product of copies of $a$ and $b$. Moving each $b$ to the right past the powers of $a$ after it, with $b a^k = a^{-k} b$, turns the product into $a^i b^j$ for an integer $i$ and some $j \ge 0$. Writing $j = 2q + j'$ with $j' \in \lbrace 0, 1 \rbrace$ and using $b^2 = a^3$ gives $a^i b^j = a^{i + 3q} b^{j'}$, and $a^6 = e$ lets the exponent of $a$ be reduced modulo $6$. So every element is one of the twelve products $a^i b^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$.

*Part 2, at least $12$.* Let $S_3 \times C_4$ be the direct product ([[grp.products.direct-product]]), with $C_4$ written additively as the integers modulo $4$. The rule $(\sigma, k) \mapsto \operatorname{sgn}(\sigma) \cdot (-1)^k$ is a homomorphism onto $\lbrace 1, -1 \rbrace$, since the sign is one ([[grp.permutations.sign]]) and $k \mapsto (-1)^k$ is well defined modulo $4$. Its kernel

$$M = \lbrace (\sigma, k) \in S_3 \times C_4 : \operatorname{sgn}(\sigma) = (-1)^k \rbrace$$

is a subgroup ([[grp.homs.kernel-normal]]) with $24 / 2 = 12$ elements. Put $X = ((1\,2\,3), 0)$ and $Y = ((1\,2), 1)$, both in $M$. Then $X^3$ is the identity; $Y^4 = ((1\,2)^4, 4) = (e, 0)$; and

$$Y X Y^{-1} = \big( (1\,2)(1\,2\,3)(1\,2),\ 0 \big) = \big( (1\,3\,2),\ 0 \big) = X^2 .$$

So by von Dyck's theorem there is a homomorphism $G_2 \to M$ with $x \mapsto X$ and $y \mapsto Y$. Its image contains the twelve products $X^i Y^j = ((1\,2\,3)^i (1\,2)^j,\ j)$ for $0 \le i < 3$ and $0 \le j < 4$. These are different: the second coordinate gives $j$, and then the first gives $(1\,2\,3)^i$ and so $i$. So $G_2$ has at least $12$ elements, and by Part 1 so has $G_1$.

Together, $G_1$ has exactly $12$ elements, and since the twelve products $a^i b^j$ cover it they are all different. In particular $a^0, \dots, a^5$ are different, so $a$ has order $6$; and $b^2 = a^3 \ne e$ while $b^4 = e$, so $b$ has order $4$. Finally, the homomorphism $G_2 \to M$ above sends the twelve products $x^i y^j$ to twelve different elements, so these products are different in $G_2$; and $G_2$ has exactly $12$ elements, since $\varphi$ is a bijection onto $G_1$. So they are all the elements of $G_2$.

*Part 3.* $b a = a^{-1} b$, and $a^{-1} b \ne a b$ because $a^{-1} \ne a$, so $G_1$ is not abelian. Among the powers of $a$, only $a^3$ has order $2$. For the other six elements, $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} a^3 = a^3 \ne e$ and $(a^i b)^4 = a^6 = e$, so each has order $4$. So $a^3$ is the only involution. It is central: it commutes with $a$, and $b a^3 b^{-1} = a^{-3} = a^3$. No other element is central: for $i \notin \lbrace 0, 3 \rbrace$, $b a^i b^{-1} = a^{-i} \ne a^i$; and $a (a^i b) a^{-1} = a^{i+1} (b a^{-1}) = a^{i+1} a b = a^{i+2} b \ne a^i b$. So the centre is $\lbrace e, a^3 \rbrace$. $\blacksquare$

*Uses.* [[grp.free.presentation]], [[grp.free.von-dyck]], [[grp.products.direct-product]], [[grp.permutations.sign]], [[grp.homs.kernel-normal]].
*Packaging.* Direct; the order is squeezed between an upper bound from a normal form and a lower bound from a model.

<!-- unit: kind=proof id=grp.classification.dic3-two-presentations.proof-tietze-and-twist-criterion of=grp.classification.dic3-two-presentations check=attacked -->
**Proof B: Tietze moves, and the criterion for the twist family.**

*Idea.* Rewrite one presentation into the other by adding a generator and deleting one. For the order, recognise $G_2$ as a member of the family $x^m = y^n = e$, $y x y^{-1} = x^t$, whose order is known to be $mn$ when $t^n \equiv 1 \pmod m$; then compute in its normal form.

*Part 1.* Start from the presentation of $G_2$. Add a generator $a$ with the defining relation $a = x^2 y^2$; this does not change the group ([[grp.free.tietze]]). Since conjugation by $y$ is a homomorphism, $y^2 x y^{-2} = y x^2 y^{-1} = (y x y^{-1})^2 = x^4 = x$, so $y^2$ commutes with $x$, and in this group $a^2 = x^4 y^4 = x$; add the relation $x = a^2$, which follows from the others. Now delete the generator $x$, replacing it by $a^2$ in every relation. The relations become

$$a^6 = e, \qquad y^4 = e, \qquad y a^2 y^{-1} = a^4, \qquad a = a^4 y^2 .$$

The last says $y^2 = a^{-3} = a^3$, using $a^6 = e$. So $G_2 \cong \langle a, y \mid a^6 = e,\ y^4 = e,\ y a^2 y^{-1} = a^4,\ y^2 = a^3 \rangle$. These relations are equivalent to those of $G_1$ (with $y$ for $b$). From the relations of $G_1$: $y^4 = a^6 = e$ and $y a^2 y^{-1} = a^{-2} = a^4$. Conversely, from the four relations above: $y$ commutes with $y^2 = a^3$, so

$$y a y^{-1} = y\,a^3 a^{-2}\,y^{-1} = a^3 \cdot y a^{-2} y^{-1} = a^3 a^{-4} = a^{-1} = a^5 .$$

So the two presentations define isomorphic groups, by the substitutions of the statement.

*Part 2.* In $G_2$ the relation $y x y^{-1} = x^2$ has twist $t = 2$ with $m = 3$ and $n = 4$, and $2^4 = 16 \equiv 1 \pmod 3$. By the criterion [[grp.free.metacyclic-by-generators]], $G_2$ has order exactly $12$, with $x$ of order $3$, $y$ of order $4$, and the twelve products $x^i y^j$ ($0 \le i < 3$, $0 \le j < 4$) all different. By Part 1, $G_1$ also has order $12$, and its twelve elements are the images $\varphi(x^i y^j) = a^{2i} b^j$. Write $j = 2q + j'$ with $q, j' \in \lbrace 0, 1 \rbrace$; since $b^2 = a^3$, $a^{2i} b^j = a^{2i + 3q} b^{j'}$. As $i$ runs over $0, 1, 2$ and $q$ over $0, 1$, the exponent $2i + 3q$ takes the values $0, 2, 4, 3, 5, 7$, which are $0, 2, 4, 3, 5, 1$ modulo $6$: each residue once. So the twelve elements of $G_1$ are the products $a^k b^{j'}$ with $0 \le k < 6$ and $j' \in \lbrace 0, 1 \rbrace$, each once, and these products are different. In particular $a^0, \dots, a^5$ are different, so $a$ has order $6$; and $b^2 = a^3 \ne e$ while $b^4 = a^6 = e$, so $b$ has order $4$.

*Part 3.* In $G_2$, by [[grp.classification.twist-determines-the-group]], part 2,

$$(x^i y^j)(x^k y^l) = x^{\,i + 2^j k}\, y^{\,j + l} .$$

So $y x = x^2 y \ne x y$, and $G_2$ is not abelian. Squaring, $(x^i y^j)^2 = x^{\,i (1 + 2^j)} y^{2j}$. This is $e$ only if $2j \equiv 0 \pmod 4$, that is $j \in \lbrace 0, 2 \rbrace$. For $j = 0$ it needs $2i \equiv 0 \pmod 3$, so $i = 0$ and the element is $e$. For $j = 2$, $1 + 2^2 = 5 \equiv 2 \pmod 3$, so again $i = 0$, and the element is $y^2$. So $y^2$ is the only involution. For the centre: $x \cdot x^i y^j = x^{1+i} y^j$ and $x^i y^j \cdot x = x^{i + 2^j} y^j$, which agree exactly when $2^j \equiv 1 \pmod 3$, that is $j$ even; and $y \cdot x^i y^j = x^{2i} y^{j+1}$ and $x^i y^j \cdot y = x^i y^{j+1}$, which agree exactly when $i = 0$. So the centre is $\lbrace e, y^2 \rbrace$. Under $\varphi$, $y^2 \mapsto b^2 = a^3$. $\blacksquare$

*Uses.* [[grp.free.tietze]], [[grp.free.metacyclic-by-generators]], [[grp.classification.twist-determines-the-group]].
*Packaging.* Direct; a chain of equivalent presentations, then a computation in a normal form.

**Comparing the two proofs.** For Part 1 the two proofs have one idea, substituting $a^2$ for $x$ and $x^2 y^2$ for $a$: Proof A packages it as two homomorphisms that undo each other, Proof B as Tietze moves. For Part 2 they differ. Proof A gets the lower bound from a model it builds, the subgroup $M$ of $S_3 \times C_4$; this shows where $\mathrm{Dic}_3$ lives, and it is the copy in $S_7$ used in the next lesson, with $S_3$ acting on $1, 2, 3$ and $C_4$ turning $4, 5, 6, 7$. Proof B quotes a criterion whose proof builds the group on the set of pairs $(i, j)$, and it pays for that with the product rule, which makes Part 3 a computation with exponents. Proof B generalises at once to every twist family; Proof A's model generalises to the dicyclic groups of order $4n$ with $n$ odd, as pairs in $D_n \times C_4$ whose first coordinate is a rotation exactly when the second is even.

<!-- unit: kind=proof id=grp.classification.order-12-five-distinct.proof-order-statistics of=grp.classification.order-12-five-distinct check=attacked,script -->
**Proof A of distinctness: one table of order statistics.**

*Idea.* Isomorphic groups have the same number of elements of each order. Count, and find that the five counts differ.

Each group has order $12$ by its description in [[grp.classification.eg-five-groups-of-order-12]]. Their order statistics are as follows.

- *$C_{12}$.* If $c$ generates $C_{12}$, then $c^k$ has order $12 / \gcd(k, 12)$ ([[grp.foundations.order-of-power]]), so for each divisor $d$ of $12$ the elements of order $d$ are the $c^k$ with $\gcd(k, 12) = 12/d$, and there are as many of them as there are integers from $1$ to $d$ coprime to $d$: $2{:}1,\ 3{:}2,\ 4{:}2,\ 6{:}2,\ 12{:}4$.
- *$C_6 \times C_2$.* The order of a pair is the least common multiple of the orders of its coordinates ([[grp.products.direct-product]]). In $C_6$ there are $1, 1, 2, 2$ elements of orders $1, 2, 3, 6$; in $C_2$, one each of orders $1$ and $2$. A pair has order $2$ when its coordinates have orders $(1,2)$, $(2,1)$ or $(2,2)$: $3$ pairs. It has order $3$ when they have orders $(3,1)$: $2$ pairs. The other $6$ non-identity pairs have order $6$. So $2{:}3,\ 3{:}2,\ 6{:}6$.
- *$A_4$.* The three products of two disjoint transpositions have order $2$ and the eight $3$-cycles order $3$ ([[grp.zoo.a4]]): $2{:}3,\ 3{:}8$.
- *$D_6$.* The rotations $r, \dots, r^5$ have orders $6, 3, 2, 3, 6$, and the six reflections have order $2$, as in Case 1 of the opening pair: $2{:}7,\ 3{:}2,\ 6{:}2$.
- *$\mathrm{Dic}_3$.* By Part 3 of the proof of [[grp.classification.dic3-two-presentations]] the six elements $a^i b$ have order $4$, and the powers of $a$ have orders $1, 6, 3, 2, 3, 6$: $2{:}1,\ 3{:}2,\ 4{:}6,\ 6{:}2$.

The numbers of involutions are $1, 3, 3, 7, 1$. So $D_6$ differs from the other four. $C_{12}$ and $\mathrm{Dic}_3$ share the value $1$, but $C_{12}$ has elements of order $12$ and $\mathrm{Dic}_3$ has none. $C_6 \times C_2$ and $A_4$ share the value $3$, but they have $2$ and $8$ elements of order $3$. So any two of the five have different order statistics, and by [[grp.classification.standard-invariants]] no two are isomorphic. $\blacksquare$

*Uses.* [[grp.classification.standard-invariants]], [[grp.classification.dic3-two-presentations]], [[grp.foundations.order-of-power]], [[grp.products.direct-product]], [[grp.zoo.a4]], [[grp.zoo.dn]].
*Packaging.* Direct; a table, then a comparison of the rows in pairs.

<!-- unit: kind=proof id=grp.classification.order-12-five-distinct.proof-three-questions of=grp.classification.order-12-five-distinct check=attacked,script -->
**Proof B of distinctness: three yes-or-no questions.**

*Idea.* Ask, in turn: is the group abelian? Does it have an element of order $4$? Does it have a subgroup of order $6$? Each answer is preserved by isomorphisms, and the answers sort the five into five different places.

*Is it abelian?* $C_{12}$ and $C_6 \times C_2$ are, being cyclic or a product of cyclic groups. $A_4$ is not: $(1\,2\,3)(1\,2)(3\,4) = (1\,3\,4)$ while $(1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$. $D_6$ is not, since $s r = r^{-1} s \ne r s$. $\mathrm{Dic}_3$ is not, by [[grp.classification.dic3-two-presentations]], part 3.

*Among the two abelian groups: is there an element of order $4$?* $C_{12}$ has one, the cube of a generator, which has order $12/3 = 4$. In $C_6 \times C_2$ every element $g$ satisfies $g^6 = e$, because $6$ is a multiple of the orders $1, 2, 3, 6$ in $C_6$ and $1, 2$ in $C_2$; so no element has order $4$, since $4$ does not divide $6$.

*Among the three non-abelian groups: is there an element of order $4$?* $\mathrm{Dic}_3$ has one, $b$. In $A_4$ the elements have orders $1, 2, 3$. In $D_6$ the rotations have orders dividing $6$ and the reflections have order $2$. So $\mathrm{Dic}_3$ is separated from $A_4$ and $D_6$.

*Between $A_4$ and $D_6$: is there a subgroup of order $6$?* $D_6$ has one, the rotations $\langle r \rangle$; $A_4$ has none. Both facts, and two proofs that $A_4$ has none, are in [[grp.classification.eg-a4-not-d6]] ([[grp.permutations.a4-no-subgroup-of-order-6]]).

The five groups have five different sequences of answers, and each answer is an isomorphism invariant ([[grp.classification.standard-invariants]]), so no two are isomorphic. $\blacksquare$

*Uses.* [[grp.classification.standard-invariants]], [[grp.classification.eg-a4-not-d6]], [[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.classification.dic3-two-presentations]].
*Packaging.* Direct; a tree of three questions, each splitting the groups still together.

**Comparing the two proofs.** Proof A computes one invariant completely for all five groups and compares rows; it needs every element's order but no idea beyond counting, and it separates all ten pairs at once. Proof B asks only three questions and uses each where it helps, but its last question is harder than anything in Proof A: that $A_4$ has no subgroup of order $6$ needs an argument, while Proof A separates $A_4$ from $D_6$ by a count ($3$ against $7$ involutions). Proof B shows something Proof A hides: "is there an element of order $4$?" asks whether a subgroup of order $4$ is cyclic, and among these five groups "no subgroup of order $6$" picks out $A_4$, the only one with more than one subgroup of order $3$. These are the two forks of the case analysis in [[grp.classification.order-12]]. Neither proof generalises without change. At order $16$ the order statistics stop separating groups ([[grp.classification.false-order-statistics-complete]]), and a tree of questions has to be designed afresh for each order. Exercises 5 and 14 give two more invariants that separate all five; Exercise 6 separates the three non-abelian ones without counting elements of any order.

## Examples and false neighbours

Dropping a relation changes the group. Without $y^4 = e$, the relations $x^3 = e$ and $y x y^{-1} = x^2$ define an infinite group: the rules $x \mapsto 0$ and $y \mapsto 1$ into the integers under addition satisfy both relations, so by von Dyck's theorem $y$ maps onto a generator of the integers and has infinite order. Replacing $b^2 = a^3$ by $b^2 = e$ gives $D_6$, as in the opening pair. Replacing the twist $2$ by $1$ or $0$ gives $C_{12}$ or $C_4$ ([[grp.classification.eg-twist-3-4]]).

<!-- unit: kind=example id=grp.classification.eg-five-groups-of-order-12 check=attacked,script -->
**Example (the five groups of order 12 side by side).** Each group with a presentation and a concrete model, then a table.

- $C_{12} = \langle c \mid c^{12} = e \rangle$. Model: the integers modulo $12$; or, inside $S_7$, $\langle (1\,2\,3)(4\,5\,6\,7) \rangle$, a permutation of order $12$ because its cycles have lengths $3$ and $4$.
- $C_6 \times C_2 = \langle c, d \mid c^6 = d^2 = e,\ c d = d c \rangle$. Model: pairs of integers modulo $6$ and modulo $2$; it is also $C_3 \times C_2 \times C_2$.
- $A_4$. Model: the even permutations of $1, 2, 3, 4$ ([[grp.zoo.a4]]). A presentation is $\langle u, v \mid u^3 = v^2 = (uv)^3 = e \rangle$, with $u = (1\,2\,3)$ and $v = (1\,2)(3\,4)$; this lesson does not use it.
- $D_6 = \langle r, s \mid r^6 = s^2 = e,\ s r s^{-1} = r^{-1} \rangle$. Model: the symmetries of a regular hexagon, or $S_3 \times C_2$ ([[grp.classification.eg-s3-times-c2-is-d6]]).
- $\mathrm{Dic}_3 = \langle a, b \mid a^6 = e,\ b^2 = a^3,\ b a b^{-1} = a^{-1} \rangle = \langle x, y \mid x^3 = y^4 = e,\ y x y^{-1} = x^2 \rangle$. Models: the matrices of the opening pair; the subgroup $M$ of $S_3 \times C_4$ of pairs $(\sigma, k)$ with $\operatorname{sgn}(\sigma) = (-1)^k$; inside $S_7$, $\langle (1\,2\,3),\ (1\,2)(4\,5\,6\,7) \rangle$.

In the table, "Sylow $2$" is the isomorphism type of a subgroup of order $4$, $n_3$ and $n_2$ are the numbers of subgroups of order $3$ and of order $4$, and the last column counts subgroups of order $6$.

| Group | Order statistics | Order of centre | Sylow $2$ | $n_3$ | $n_2$ | Subgroups of order $6$ |
|---|---|---|---|---|---|---|
| $C_{12}$ | $2{:}1,\ 3{:}2,\ 4{:}2,\ 6{:}2,\ 12{:}4$ | $12$ | $C_4$ | $1$ | $1$ | $1$ |
| $C_6 \times C_2$ | $2{:}3,\ 3{:}2,\ 6{:}6$ | $12$ | $V_4$ | $1$ | $1$ | $3$ |
| $A_4$ | $2{:}3,\ 3{:}8$ | $1$ | $V_4$ | $4$ | $1$ | $0$ |
| $D_6$ | $2{:}7,\ 3{:}2,\ 6{:}2$ | $2$ | $V_4$ | $1$ | $3$ | $3$ |
| $\mathrm{Dic}_3$ | $2{:}1,\ 3{:}2,\ 4{:}6,\ 6{:}2$ | $2$ | $C_4$ | $1$ | $3$ | $1$ |

Reasons for the entries other than the order statistics, which are proved in [[grp.classification.order-12-five-distinct.proof-order-statistics]]:

- *Subgroups of order $3$.* Each holds two elements of order $3$, and two different ones share only $e$. So $n_3$ is half the number of elements of order $3$: $1, 1, 4, 1, 1$.
- *Subgroups of order $4$.* In the abelian groups there is exactly one: $C_{12}$, being cyclic, has exactly one subgroup of each order dividing $12$ ([[grp.foundations.subgroups-of-cyclic]]), and it is cyclic, generated by the cube of a generator, which has order $4$; in $C_6 \times C_2$ a subgroup of order $4$ consists of elements of order $1$ or $2$, since there are no elements of order $4$, and there are exactly $1 + 3 = 4$ of those, which form a subgroup because the group is abelian; its three non-identity elements are involutions, so it is $V_4$. In $A_4$ the only one is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, since a subgroup of order $4$ contains no element of order $3$; its three non-identity elements are involutions, so it is $V_4$. In $D_6$ there are three, $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$ for $i = 0, 1, 2$, and no others. A subgroup $H$ of order $4$ has elements of orders $1$, $2$ and $4$ only ([[grp.cosets.lagrange]]), and $D_6$ has no element of order $4$, so the three non-identity elements of $H$ are among the seven involutions $r^3$ and $r^i s$. If $H$ contains two reflections $r^i s$ and $r^k s$, it contains their product $r^i s r^k s = r^{i-k}$, a rotation in $H$ of order $1$ or $2$, hence $e$ or $r^3$; so $k = i$ or $k \equiv i + 3 \pmod 6$. So $H$ holds at most two reflections. Its three non-identity elements are among $r^3$ and the reflections, so it holds $r^3$ and exactly two reflections, $r^i s$ and $r^{i+3} s$: $H = \lbrace e, r^3, r^i s, r^{i+3} s \rbrace$, and replacing $i$ by $i + 3$ gives the same set, so $i = 0, 1, 2$ give all of them. Each of the three sets is a subgroup: $r^3$ commutes with every reflection, since $r^i s \cdot r^3 = r^{i-3} s = r^{i+3} s = r^3 \cdot r^i s$, so the product of any two of its three non-identity elements is the third, and each squares to $e$. So each is isomorphic to $V_4$. In $\mathrm{Dic}_3$ there are three, each cyclic ([[grp.classification.eg-dic3-data]]). So in each of the five groups all subgroups of order $4$ have the same isomorphism type, and that type is the entry in the column "Sylow $2$".
- *Centre.* The abelian groups are their own centres. $Z(A_4)$ is trivial ([[grp.classification.eg-a4-not-d6]]); $Z(D_6) = \lbrace e, r^3 \rbrace$, since $r^3$ commutes with $r$ and $s r^3 s^{-1} = r^{-3} = r^3$, while $s$ inverts $r^i$ for $i \notin \lbrace 0, 3 \rbrace$ and $r$ moves each reflection $r^i s$ to $r^{i+2} s$; and $Z(\mathrm{Dic}_3) = \lbrace e, a^3 \rbrace$ by [[grp.classification.dic3-two-presentations]].
- *Subgroups of order $6$.* A group of order $6$ is $C_6$ or $S_3$ ([[grp.classification.order-6]]). In the abelian groups each such subgroup is cyclic, generated by either of its two elements of order $6$; so there are $2/2 = 1$ in $C_{12}$ and $6/2 = 3$ in $C_6 \times C_2$. $A_4$ has none ([[grp.permutations.a4-no-subgroup-of-order-6]]). $D_6$ has exactly three. A subgroup $K$ of order $6$ is $C_6$ or $S_3$, so it has an element of order $3$; the only elements of order $3$ in $D_6$ are $r^2$ and $r^4$, so $K$ contains $N = \lbrace e, r^2, r^4 \rbrace$. Then $K$ is a union of left cosets $kN$ ($k \in K$) of $N$, so it is $N$ together with one other coset. The cosets other than $N$ are $\lbrace r, r^3, r^5 \rbrace$, $\lbrace s, r^2 s, r^4 s \rbrace$ and $\lbrace r s, r^3 s, r^5 s \rbrace$, so there are at most three choices. Each gives a subgroup: the first gives $\langle r \rangle$; the other two give $N$ with the reflections $r^i s$ of even $i$, or of odd $i$, and these are closed under products because $r^i s \cdot r^k s = r^{i-k}$, $r^{2m} \cdot r^i s = r^{i+2m} s$ and $r^i s \cdot r^{2m} = r^{i-2m} s$ keep the parity of the exponents. The last two are not abelian, so they are copies of $S_3$. $\mathrm{Dic}_3$ has only $\langle a \rangle$ ([[grp.classification.eg-dic3-data]]).

Only $C_{12}$ and $\mathrm{Dic}_3$ have cyclic Sylow $2$-subgroups, and only these two belong to the twist family of [[grp.classification.eg-twist-3-4]]. Only $A_4$ has more than one subgroup of order $3$.

<!-- unit: kind=example id=grp.classification.eg-dic3-data check=attacked,script -->
**Example ($\mathrm{Dic}_3$ worked through).** Write $\mathrm{Dic}_3 = \langle a, b \rangle$ with $a^6 = e$, $b^2 = a^3$, $b a b^{-1} = a^{-1}$, so that its elements are the twelve different products $a^i b^j$ ([[grp.classification.dic3-two-presentations]]). The rules for computing are $b a^k = a^{-k} b$ and $b^2 = a^3$.

*Orders.* The powers $a^0, \dots, a^5$ have orders $1, 6, 3, 2, 3, 6$. Each $a^i b$ squares to $a^3$ and so has order $4$. Order statistics: $2{:}1,\ 3{:}2,\ 4{:}6,\ 6{:}2$.

*Subgroups.* By Lagrange's theorem ([[grp.cosets.lagrange]]) a subgroup has order $1, 2, 3, 4, 6$ or $12$.

- Order $2$: generated by an involution, and $a^3$ is the only one; so $\langle a^3 \rangle$ alone.
- Order $3$: it holds two elements of order $3$, and there are only two, $a^2$ and $a^4$; so $\langle a^2 \rangle$ alone.
- Order $4$: it contains no element of order $3$ or $6$, so its three non-identity elements are among $a^3$ and the six $a^i b$. So it contains some $a^i b$, which has order $4$ and therefore generates it: $\langle a^i b \rangle = \lbrace e,\ a^i b,\ a^3,\ a^{i+3} b \rbrace$, because $(a^i b)^3 = a^3 \cdot a^i b = a^{i+3} b$. The six elements $a^i b$ fall into three such subgroups, for $i = 0, 1, 2$.
- Order $6$: it contains no element of order $4$, since $4$ does not divide $6$; so it lies in $\langle a \rangle$ and equals it.

So $\mathrm{Dic}_3$ has $8$ subgroups: one each of orders $1, 2, 3, 6, 12$ and three of order $4$.

*Normal subgroups.* A subgroup that is the only one of its order is normal, since a conjugate of a subgroup is a subgroup of the same order. So $\lbrace e \rbrace$, $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle a \rangle$ and the whole group are normal. The three of order $4$ are not: $b a^{-1} = a b$, so $a (a^i b) a^{-1} = a^{i+1} (b a^{-1}) = a^{i+2} b$, and conjugation by $a$ carries $\langle b \rangle$ to $\langle a^2 b \rangle$, then to $\langle a^4 b \rangle = \langle a b \rangle$, then back.

*Centre and quotient.* The centre is $Z = \langle a^3 \rangle$. The quotient $\mathrm{Dic}_3 / Z$ has order $6$ and is generated by the images $\bar a$ and $\bar b$. Since $a^3 \in Z$, $\bar a^3 = \bar e$, and $\bar a \ne \bar e$, so $\bar a$ has order $3$; since $b^2 = a^3 \in Z$ and $b \notin Z$, $\bar b$ has order $2$; and $\bar b \bar a \bar b^{-1} = \bar a^{-1} \ne \bar a$. So the quotient is a non-abelian group of order $6$, which is $S_3$.

<!-- unit: kind=example id=grp.classification.eg-twist-3-4 check=attacked,script -->
**Example (the family $x^3 = y^4 = e$, $y x y^{-1} = x^t$).** For an integer $t$ let

$$T_t = \langle x, y \mid x^3 = e,\ y^4 = e,\ y x y^{-1} = x^t \rangle .$$

The generators are named $x$ and $y$ as in $G_2$, so that $a$ and $b$ keep their meaning in $\mathrm{Dic}_3$, where $a$ has order $6$. Since $x^3 = e$, only $t$ modulo $3$ matters.

*Which $t$ give order $12$.* If $T_t$ has order $12$ with $x$ of order $3$ and $y$ of order $4$, then conjugating $x$ four times by $y$ gives $x = y^4 x y^{-4} = x^{t^4}$, so $t^4 \equiv 1 \pmod 3$ ([[grp.classification.twist-congruence]]). Modulo $3$: $0^4 = 0$, $1^4 = 1$, $2^4 = 16 \equiv 1$. So $t \equiv 1$ or $t \equiv 2$, and for these the criterion [[grp.free.metacyclic-by-generators]] says that $T_t$ has order exactly $12$. For $t \equiv 0$ the relation reads $y x y^{-1} = e$, so $x = e$, and $T_0$ is $\langle y \mid y^4 = e \rangle = C_4$, of order $4$.

*$t = 1$.* The relation says $x$ and $y$ commute, so $T_1$ is abelian. Its elements $x$ and $y$ commute and have coprime orders $3$ and $4$, so $xy$ has order $12$ ([[grp.foundations.commuting-coprime-orders]]) and $T_1 = \langle xy \rangle \cong C_{12}$.

*$t = 2$.* This is the presentation $G_2$ of [[grp.classification.dic3-two-presentations]], so $T_2 \cong \mathrm{Dic}_3$. It is not abelian, since $y x = x^2 y \ne x y$. Exercise 6 shows directly that it is not isomorphic to $A_4$ or to $D_6$.

Replacing $y$ by $y^3 = y^{-1}$, the other generator of $\langle y \rangle$, changes the twist $t$ to $t^3 \equiv t \pmod 3$, so no new group arises that way ([[grp.classification.twist-up-to-generator-change]]). The family gives two of the five groups. The other three have no element of order $4$, so none of them is generated by an element of order $3$ and an element of order $4$.

<!-- unit: kind=example id=grp.classification.eg-s3-times-c2-is-d6 check=attacked,script -->
**Example ($S_3 \times C_2$ is $D_6$).** Write $C_2$ additively as $\lbrace 0, 1 \rbrace$. In $S_3 \times C_2$ let $\rho = ((1\,2\,3), 1)$ and $\sigma = ((1\,2), 0)$. The order of a pair is the least common multiple of the orders of its coordinates, so $\rho$ has order $\operatorname{lcm}(3, 2) = 6$ and $\sigma$ has order $2$. Conjugating coordinate by coordinate,

$$\sigma \rho \sigma^{-1} = \big( (1\,2)(1\,2\,3)(1\,2),\ 1 \big) = \big( (1\,3\,2),\ 1 \big) = \rho^{-1},$$

since $(1\,3\,2) = (1\,2\,3)^{-1}$ and $-1 = 1$ in $C_2$. The powers of $\rho$ have even permutations as first coordinates and $\sigma$ does not, so $\sigma \notin \langle \rho \rangle$; then the six elements $\rho^i$ and the six elements $\rho^i \sigma$ are twelve different elements, the whole group.

So $r \mapsto \rho$, $s \mapsto \sigma$ satisfies the relations $r^6 = s^2 = e$, $s r s^{-1} = r^{-1}$ of $D_6$, and by von Dyck's theorem ([[grp.free.von-dyck]]) defines a homomorphism $D_6 \to S_3 \times C_2$. Its image contains $\rho$ and $\sigma$, so it is everything; both groups have $12$ elements, so it is an isomorphism. This is the case $n = 6$ of [[grp.classification.dihedral-from-inverting-involution]], part 1, proved here directly.

<!-- unit: kind=false-statement id=grp.classification.false-inverted-cyclic-is-dihedral check=attacked -->
**False: "a group of order $2n$ with a cyclic normal subgroup $\langle a \rangle$ of order $n$ and an element $b \notin \langle a \rangle$ that inverts $a$ is isomorphic to $D_n$."**

*Why it is tempting.* In $D_n$ the rotation subgroup is cyclic, normal, of order $n$, and every reflection inverts it. In such a group every element is $a^i$ or $a^i b$, and the rule $b a^k = a^{-k} b$ is the same as in $D_n$, so it looks as if the multiplication is the same.

*Witness.* $\mathrm{Dic}_3$ with $n = 6$: $\langle a \rangle$ has order $6$ and index $2$, so it is normal, and $b$ inverts $a$. But $\mathrm{Dic}_3$ has one involution and $D_6$ has seven, so they are not isomorphic. Smaller witnesses: $C_4 = \langle c \rangle$ with $n = 2$, $a = c^2$ and $b = c$ (here $a = a^{-1}$, so $b$ inverts $a$; but $C_4$ is not $D_2 \cong V_4$); and $Q_8$ with $n = 4$ ([[grp.zoo.q8]]). For $n$ odd the statement is true: $b^2$ lies in $\langle a \rangle$, which has index $2$, and $b^2$ commutes with $b$ while $b$ inverts it, so $b^2 = (b^2)^{-1}$; a cyclic group of odd order has no involution, so $b^2 = e$. Then the rule $r^i s^j \mapsto a^i b^j$ is an isomorphism from $D_n$, by the argument of [[grp.classification.eg-s3-times-c2-is-d6]]. So $n = 2$ is the smallest witness and every witness has $n$ even.

*Where the argument fails.* The multiplication rule needs one more fact: what $b^2$ is. $(a^i b)(a^k b) = a^{i-k} b^2$, and this is $a^{i-k}$ in $D_n$ but $a^{i-k+n/2}$ when $b^2 = a^{n/2}$. The recognition lemma [[grp.classification.dihedral-from-inverting-involution]] asks for $b$ of order $2$, and that is the hypothesis the statement leaves out.

<!-- unit: kind=false-statement id=grp.classification.false-s3-times-c2-is-new check=attacked,script -->
**False: "$S_3 \times C_2$ is a sixth group of order $12$."**

*Why it is tempting.* It is built from different pieces from any of the five: a product of a non-abelian group with a cyclic one, where $D_6$ is the symmetries of a hexagon and $\mathrm{Dic}_3$ is given by relations. Its order statistics $2{:}7,\ 3{:}2,\ 6{:}2$ are easy to compute and easy not to compare.

*Witness.* $S_3 \times C_2 \cong D_6$ ([[grp.classification.eg-s3-times-c2-is-d6]]).

*Where the argument fails.* How a group is built is not an invariant: one group can be built in several ways. Two descriptions name the same group as soon as there is an isomorphism, and here one is found by looking for an element of order $6$ and an involution inverting it.

<!-- unit: kind=false-statement id=grp.classification.false-twist-4-3 check=attacked,script -->
**False: "there is a group of order $12$ generated by $x$ of order $4$ and $y$ of order $3$ with $y x y^{-1} = x^3$."**

*Why it is tempting.* It looks like the twist family with the roles of $3$ and $4$ exchanged, and $3$ is coprime to $4$, so conjugation by $y$ could be the automorphism $x \mapsto x^3 = x^{-1}$ of $\langle x \rangle$.

*Why it is false.* No such group exists. Conjugating three times by $y$ gives $x = y^3 x y^{-3} = x^{3^3} = x^{27} = x^3$, using $x^4 = e$ ([[grp.classification.twist-congruence]], part 1). So $x^2 = e$, and $x$ cannot have order $4$. In fact the presentation $\langle x, y \mid x^4 = y^3 = e,\ y x y^{-1} = x^3 \rangle$ defines $C_6$: the relations force $x^2 = e$ and then $y x y^{-1} = x^3 = x$, so $x$ and $y$ commute and the group has at most $2 \cdot 3 = 6$ elements; and in $C_6 = \langle g \rangle$ the elements $g^3$ and $g^2$ satisfy the relations and generate.

*Where the argument fails.* Conjugation by $y$ must be an automorphism of $\langle x \rangle$ whose order divides the order of $y$. The automorphism $x \mapsto x^3$ of $C_4$ has order $2$, and $2$ does not divide $3$: in terms of the twist, $3^3 \equiv 3 \not\equiv 1 \pmod 4$.

<!-- unit: kind=false-statement id=grp.classification.false-quotient-by-centre-separates check=attacked,script -->
**False: "two non-abelian groups of the same order whose quotients by their centres are isomorphic are themselves isomorphic."**

*Why it is tempting.* The quotient by the centre is an isomorphism invariant, and for a non-abelian group it seems to carry the non-commutative part of the structure, the centre adding only something abelian.

*Witness.* $D_6$ and $\mathrm{Dic}_3$. Both have centre of order $2$: $\lbrace e, r^3 \rbrace$ and $\lbrace e, a^3 \rbrace$. In both the quotient is $S_3$: in $D_6 / Z$ the image of $r$ has order $3$, the image of $s$ has order $2$ and inverts it, and the same holds for $a$ and $b$ in $\mathrm{Dic}_3 / Z$ ([[grp.classification.eg-dic3-data]]). But $D_6 \not\cong \mathrm{Dic}_3$. At order $8$, $D_4$ and $Q_8$ both have quotient $V_4$ by the centre ([[grp.zoo.d4]], [[grp.zoo.q8]]).

*Where the argument fails.* The quotient remembers the cosets of the centre but not the orders of the elements inside a coset. The coset $s Z = \lbrace s, r^3 s \rbrace$ consists of two involutions, while the coset $b Z = \lbrace b, a^3 b \rbrace$ consists of two elements of order $4$. Isomorphic quotients are necessary for isomorphic groups, not sufficient.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $G = \langle x, y \mid x^3 = y^4 = e,\ y x y^{-1} = x^2 \rangle$, a group of order $12$ whose elements are the twelve different products $x^i y^j$ with $0 \le i < 3$ and $0 \le j < 4$. Find the order of each of the twelve elements.

<details>
<summary>Solution</summary>

Conjugation by $y$ is a homomorphism, so $y x^i y^{-1} = x^{2i}$, and conjugating $j$ times gives $y^j x^i y^{-j} = x^{2^j i}$. Modulo $3$, $2^j \equiv 1$ for $j$ even and $2^j \equiv 2$ for $j$ odd.

- $j = 0$: $e$ has order $1$, and $x$, $x^2$ have order $3$.
- $j = 2$: $y^2$ has order $2$, and it commutes with $x$ because $y^2 x y^{-2} = x^4 = x$. So for $i = 1, 2$ the element $x^i y^2$ is a product of commuting elements of orders $3$ and $2$, whose cyclic subgroups meet only in $e$; its order is $\operatorname{lcm}(3, 2) = 6$.
- $j = 1$ or $3$: $(x^i y^j)^2 = x^i \,(y^j x^i y^{-j})\, y^{2j} = x^{i + 2i} y^{2j} = x^{3i} y^{2j} = y^{2j}$, and $y^{2j}$ is $y^2$ for $j = 1$ and $y^6 = y^2$ for $j = 3$. So the square is $y^2 \ne e$ and the fourth power is $y^4 = e$: all six have order $4$.

| $j$ | $i = 0$ | $i = 1$ | $i = 2$ |
|---|---|---|---|
| $0$ | $1$ | $3$ | $3$ |
| $1$ | $4$ | $4$ | $4$ |
| $2$ | $2$ | $6$ | $6$ |
| $3$ | $4$ | $4$ | $4$ |

So the order statistics of $G$ are $2{:}1,\ 3{:}2,\ 4{:}6,\ 6{:}2$, the same as those of $\mathrm{Dic}_3$ in the presentation with $a$ and $b$, as they must be, since $G$ is $\mathrm{Dic}_3$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.compute-order-as-lcm]] (for $x^i y^2$).
**Where else.** The same count for $D_6$ and $\mathrm{Dic}_3$ in [[grp.classification.order-12-five-distinct.proof-order-statistics]]; the elements of each order in the groups of order $8$, [[grp.classification.eg-order-8-invariant-table]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Let $G = \langle x, y \mid x^3 = y^4 = e,\ y x y^{-1} = x^2 \rangle$, a group of order $12$ in which $x$ has order $3$ and $y$ has order $4$. Here is a proof that $y^2$ lies in the centre, with one step missing. Supply the missing step.

1. For $g \in G$ let $c_g$ be conjugation by $g$, the map $h \mapsto g h g^{-1}$. Since $c_y(x) = x^2$ and $c_y(x^2) = x^4 = x$, the map $c_y$ sends $X = \lbrace e, x, x^2 \rbrace$ onto itself, so its restriction to $X$ is an automorphism $\alpha$ of $X$. Since $c_{y^2}(h) = y (y h y^{-1}) y^{-1}$, the restriction of $c_{y^2}$ to $X$ is $\alpha \circ \alpha$.
2. An automorphism of $X$ sends $x$ to an element of order $3$, that is to $x$ or to $x^2$, and it is determined by the image of $x$; so $X$ has at most two automorphisms. It has two: the identity sends $x$ to $x$, and $\alpha$ of step 1 sends $x$ to $x^2$. So the automorphisms of $X$ form a group of order $2$ under composition.
3. *(missing)*
4. So $y^2 x y^{-2} = x$, that is, $y^2$ commutes with $x$. It also commutes with $y$. The elements that commute with $y^2$ form a subgroup, and it contains the generators $x$ and $y$; so it is all of $G$.

<details>
<summary>Solution</summary>

The missing step: in a group of order $2$ every element has order dividing $2$ (by Lagrange's theorem, [[grp.cosets.lagrange]]), so its square is the identity. Applied to $\alpha$ in the group of step 2, $\alpha \circ \alpha$ is the identity of $X$; by step 1 this is the restriction of $c_{y^2}$, so $c_{y^2}(x) = x$.

Any wording that says "the square of $\alpha$ is the identity because the automorphism group of $X$ has order $2$" fills the step. A direct computation, $y^2 x y^{-2} = y x^2 y^{-1} = (y x y^{-1})^2 = x^4 = x$, also proves the conclusion of step 4, but it does not use steps 1 and 2, so it is not the missing step of this proof.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation sends $\langle y \rangle$ into the automorphism group of $X$, and the size of that group decides how $y^2$ acts. The closing move of step 4, testing commutation with $y^2$ on the generators only, is part of the given proof, not of the missing step, so it is not tagged.
**Where else.** Proof B of the twist congruence, [[grp.classification.twist-congruence.proof-homomorphism-to-units]]; the action on a normal subgroup of order $4$ in Exercise 13 ([[x.grp.classification.five-groups-of-order-12.13]]); the action on a normal subgroup of order $3$ in [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false: every group of order $12$ that has exactly one element of order $2$ is cyclic.

<details>
<summary>Solution</summary>

False. $\mathrm{Dic}_3$ has order $12$ and exactly one involution, $a^3$ ([[grp.classification.dic3-two-presentations]], part 3), and it is not abelian, so it is not cyclic.

Among abelian groups of order $12$ the statement holds for the two groups of this lesson: $C_{12}$ has one involution and $C_6 \times C_2$ has three. The same false statement at order $8$ has witness $Q_8$ ([[grp.classification.false-unique-involution-cyclic]]).

**Techniques.** None from the registry. The solution reads a witness off the statement about $\mathrm{Dic}_3$.
**Where else.** The same witness-from-the-list step settles [[grp.classification.false-unique-involution-cyclic]] at order $8$ and [[grp.classification.false-inverted-cyclic-is-dihedral]] here.

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** For each of $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$, say whether it has a subgroup isomorphic to $C_4$, to $C_6$, to $V_4$, and to $S_3$. Which two of the five get the same four answers, and what tells those two apart?

<details>
<summary>Solution</summary>

| Group | $C_4$ | $C_6$ | $V_4$ | $S_3$ |
|---|---|---|---|---|
| $C_{12}$ | yes | yes | no | no |
| $C_6 \times C_2$ | no | yes | yes | no |
| $A_4$ | no | no | yes | no |
| $D_6$ | no | yes | yes | yes |
| $\mathrm{Dic}_3$ | yes | yes | no | no |

*$C_4$.* A subgroup isomorphic to $C_4$ is generated by an element of order $4$. Only $C_{12}$ and $\mathrm{Dic}_3$ have one (the order statistics in [[grp.classification.order-12-five-distinct.proof-order-statistics]]).

*$C_6$.* Likewise it needs an element of order $6$: $C_{12}$, $C_6 \times C_2$, $D_6$ (the rotation $r$) and $\mathrm{Dic}_3$ (the element $a$) have one; $A_4$ has none.

*$V_4$.* A copy of $V_4$ consists of $e$ and three involutions, so a group with only one involution has none: not $C_{12}$, not $\mathrm{Dic}_3$. In $C_6 \times C_2$ the four solutions of $g^2 = e$ form one; in $A_4$ the subgroup $V$ of the products of two transpositions is one; in $D_6$ the set $\lbrace e, r^3, s, r^3 s \rbrace$ is one, since $r^3$ commutes with $s$ ($s r^3 s^{-1} = r^{-3} = r^3$), so its three non-identity elements are involutions and the product of any two is the third.

*$S_3$.* $S_3$ is not abelian, so the abelian groups have no copy. $A_4$ has no subgroup of order $6$ at all ([[grp.permutations.a4-no-subgroup-of-order-6]]). The only subgroup of order $6$ of $\mathrm{Dic}_3$ is $\langle a \rangle$, which is cyclic ([[grp.classification.eg-dic3-data]]). $D_6$ has $\lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$: it is closed under products by the rules $s r^k = r^{-k} s$ and $s^2 = e$, which keep exponents even, and it is not abelian.

$C_{12}$ and $\mathrm{Dic}_3$ give the same four answers. One is abelian and the other is not; or, $C_{12}$ has an element of order $12$ and $\mathrm{Dic}_3$ has none.

**Techniques.** [[tech.distinguish-by-an-invariant]]: each column is an invariant, and the solution reads off which pairs the columns separate and which they do not.
**Where else.** The columns of the table in [[grp.classification.eg-five-groups-of-order-12]]; the invariant table for order $8$, [[grp.classification.eg-order-8-invariant-table]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** For each of $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$ find the number of conjugacy classes and the number of involutions. Prove from these two numbers alone that no two of the five groups are isomorphic. Does either number do so on its own?

<details>
<summary>Solution</summary>

Conjugation by a product $gh$ is conjugation by $h$ followed by conjugation by $g$. So when a group is generated by some elements, the class of $u$ is the set of elements reached from $u$ by conjugating again and again by those generators (in a finite group a generator's inverse is one of its powers).

*The abelian groups.* Every element is alone in its class: $12$ classes each.

*$D_6$.* Conjugation by $r$ fixes each rotation and sends $r^i s$ to $r \cdot r^i s \cdot r^{-1} = r^{i+2} s$; conjugation by $s$ sends $r^k$ to $r^{-k}$ and $r^i s$ to $s r^i s s^{-1} = r^{-i} s$. So the class of $r^k$ is $\lbrace r^k, r^{-k} \rbrace$, which gives $\lbrace e \rbrace$, $\lbrace r^3 \rbrace$, $\lbrace r, r^5 \rbrace$, $\lbrace r^2, r^4 \rbrace$. Both moves on reflections keep the parity of the exponent (read modulo $6$, which is even), and conjugating by $r$ reaches every exponent of the same parity, so the reflections fall into the two classes $\lbrace s, r^2 s, r^4 s \rbrace$ and $\lbrace r s, r^3 s, r^5 s \rbrace$. In all, $6$ classes.

*$\mathrm{Dic}_3$.* The same with $a$ and $b$: conjugation by $a$ sends $a^i b$ to $a^{i+2} b$ (as in [[grp.classification.eg-dic3-data]]), and conjugation by $b$ sends $a^k$ to $a^{-k}$ and $a^i b$ to $b a^i b b^{-1} = b a^i = a^{-i} b$. So the classes are $\lbrace e \rbrace$, $\lbrace a^3 \rbrace$, $\lbrace a, a^5 \rbrace$, $\lbrace a^2, a^4 \rbrace$, $\lbrace b, a^2 b, a^4 b \rbrace$, $\lbrace a b, a^3 b, a^5 b \rbrace$: $6$ classes.

*$A_4$.* Let $c$ be a $3$-cycle, fixing the point $k$, and let $v$ be a product of two disjoint transpositions. Conjugating $c$ by $v$ relabels its entries by $v$, so $v c v^{-1}$ is a $3$-cycle that fixes $v(k) \ne k$, and $v$ does not commute with $c$. So the centraliser $C_{A_4}(c)$ contains $\langle c \rangle$, of order $3$, and not $v$; its order is a multiple of $3$ dividing $12$ and less than $12$, and it is not $6$, because $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). So $C_{A_4}(c) = \langle c \rangle$, and the class of $c$ has $12 / 3 = 4$ elements ([[grp.actions.class-size]]). The eight $3$-cycles therefore make two classes of four. The three products of two disjoint transpositions make one class, since conjugation by $(1\,2\,3)$ sends $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$ and that to $(3\,1)(2\,4)$. With $\lbrace e \rbrace$ this gives $4$ classes. (The same arguments show that $Z(A_4)$ is trivial: no $3$-cycle commutes with every $v$, and no $v$ commutes with $(1\,2\,3)$.)

*The involutions.* $1$, $3$, $3$, $7$, $1$, from the order statistics in [[grp.classification.order-12-five-distinct.proof-order-statistics]].

*The pairs.* The five pairs (number of classes, number of involutions) are

$$(12, 1), \quad (12, 3), \quad (4, 3), \quad (6, 7), \quad (6, 1),$$

all different. An isomorphism $f : G \to H$ satisfies $f(g u g^{-1}) = f(g) f(u) f(g)^{-1}$, and every element of $H$ is some $f(g)$, so $f$ carries the class of $u$ onto the class of $f(u)$; as $f$ is a bijection, $G$ and $H$ have the same number of classes. It also carries involutions to involutions, since it preserves orders ([[grp.classification.standard-invariants]]). So isomorphic groups have equal pairs, and no two of the five are isomorphic.

*Neither alone.* The numbers of classes are $12, 12, 4, 6, 6$, which do not separate $C_{12}$ from $C_6 \times C_2$, or $D_6$ from $\mathrm{Dic}_3$. The involutions give $1, 3, 3, 7, 1$, which do not separate $C_{12}$ from $\mathrm{Dic}_3$, or $C_6 \times C_2$ from $A_4$. The pairs the one leaves together the other separates.

**Techniques.** [[tech.distinguish-by-an-invariant]]; [[tech.act-by-conjugation-on-elements]] (the classes of $A_4$ as orbits, with centralisers as stabilisers).
**Where else.** The order statistics in [[grp.classification.order-12-five-distinct.proof-order-statistics]]; two invariants that fail alone and succeed together for $D_4$ and $Q_8$ in [[grp.classification.false-agreeing-invariants-isomorphic]]; the classes of $D_n$ in [[grp.cosets.eg-classes-of-dn]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** Let $T$ be a group of order $12$ generated by an element $x$ of order $3$ and an element $y$ of order $4$ with $y x y^{-1} = x^2$. Prove that no two of $T$, $A_4$ and $D_6$ are isomorphic. Do not count the elements of a given order in any of the three groups, and do not use subgroups of order $6$; whether a subgroup of order $4$ is cyclic may be used.

<details>
<summary>Solution</summary>

*$A_4$ against the other two: the centre.* $Z(A_4)$ is trivial. Its non-identity elements are the $3$-cycles and the products of two disjoint transpositions. Let $c$ be a $3$-cycle, which fixes exactly one point $k$ of $\lbrace 1, 2, 3, 4 \rbrace$, and let $v$ be a product of two disjoint transpositions, which fixes no point. Conjugating $c$ by $v$ relabels its entries by $v$, so $v c v^{-1}$ is a $3$-cycle whose only fixed point is $v(k) \ne k$; hence $v c v^{-1} \ne c$, and $v$ and $c$ do not commute. So no $3$-cycle is central (it does not commute with $(1\,2)(3\,4)$), and no product of two transpositions is central (it does not commute with $(1\,2\,3)$). In $T$, $y^2$ commutes with $x$, because $y^2 x y^{-2} = y x^2 y^{-1} = (y x y^{-1})^2 = x^4 = x$, and it commutes with $y$; since $x$ and $y$ generate $T$, $y^2$ is central, and $y^2 \ne e$ because $y$ has order $4$. In $D_6$, $r^3$ commutes with $r$ and with $s$ (as $s r^3 s^{-1} = r^{-3} = r^3$), so it is central, and $r^3 \ne e$. An isomorphism carries the centre onto the centre, so $A_4$ is isomorphic to neither.

*$T$ against $D_6$: the Sylow $2$-subgroups.* Both groups have order $12 = 4 \cdot 3$, so their Sylow $2$-subgroups have order $4$. In $T$, $\langle y \rangle$ is one, and it is cyclic. In $D_6$, $P = \lbrace e, r^3, s, r^3 s \rbrace$ is one: $r^3$ and $s$ commute, so $P$ is closed under products, and its three non-identity elements square to $e$, so $P \cong V_4$. The Sylow $2$-subgroups of a finite group are all conjugate ([[grp.sylow.conjugacy]]), hence all isomorphic: every Sylow $2$-subgroup of $T$ is cyclic, and every Sylow $2$-subgroup of $D_6$ is isomorphic to $V_4$. An isomorphism $f : T \to D_6$ would carry $\langle y \rangle$ to a subgroup of $D_6$ of order $4$, which is a Sylow $2$-subgroup and so not cyclic, while $f(\langle y \rangle) = \langle f(y) \rangle$ is cyclic. So there is no such $f$.

$T$ is $\mathrm{Dic}_3$ ([[grp.classification.eg-twist-3-4]]; in fact there is only one such group up to isomorphism, since the presented group $T_2$ has order $12$ and maps onto $T$), but the argument does not need this. Exercise 14 gives a third invariant that separates all three.

**Techniques.** [[tech.distinguish-by-an-invariant]].
**Where else.** The centre separates $A_4$ from $D_6$ in [[grp.classification.eg-a4-not-d6]]; the shape of the Sylow $2$-subgroup is a fork of the case analysis in [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** Here is a "proof" that $\mathrm{Dic}_3 \cong D_6$. Exactly one step is wrong. Which, and why?

1. In $\mathrm{Dic}_3 = \langle a, b \rangle$ the element $a$ has order $6$, and in $D_6 = \langle r, s \rangle$ the element $r$ has order $6$.
2. Every element of $\mathrm{Dic}_3$ is $a^i b^j$ for exactly one pair with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$, and every element of $D_6$ is $r^i s^j$ for exactly one such pair.
3. Define $f(a^i b^j) = r^i s^j$ for every integer $i$ and $j \in \lbrace 0, 1 \rbrace$. This is well defined: since $a$ has order $6$, $a^i b^j$ is the product with exponent $i$ reduced modulo $6$, so by step 2 the element $a^i b^j$ determines $j$, and $i$ modulo $6$; and since $r$ has order $6$, $r^i s^j$ depends only on $j$ and on $i$ modulo $6$. By step 2, $f$ is a bijection.
4. In both groups the second generator inverts the first: $b a^k = a^{-k} b$ and $s r^k = r^{-k} s$ for all $k$.
5. For $j = 0$, $f(a^i \cdot a^k b^l) = f(a^{i+k} b^l) = r^{i+k} s^l = f(a^i) f(a^k b^l)$; and for $j = 1$, $l = 0$, $f(a^i b \cdot a^k) = f(a^{i-k} b) = r^{i-k} s = f(a^i b) f(a^k)$.
6. For $j = l = 1$, $(a^i b)(a^k b) = a^{i-k} b^2$, and $f(a^{i-k} b^2) = r^{i-k} s^2 = f(a^i b) f(a^k b)$.
7. So $f$ is a bijective homomorphism, an isomorphism.

<details>
<summary>Solution</summary>

Step 6 is wrong. In $\mathrm{Dic}_3$, $b^2 = a^3$, so the product $(a^i b)(a^k b) = a^{i-k} b^2$ is $a^{i-k+3}$, and $f$ sends it to $r^{i-k+3}$; but $f(a^i b) f(a^k b) = r^i s r^k s = r^{i-k}$. These differ, because $r^3 \ne e$. Step 6 evaluates $f$ on $a^{i-k} b^2$ by writing $s^2$ for $b^2$, but $f$ is defined only on products $a^m b^j$ with $j \in \lbrace 0, 1 \rbrace$, and $a^{i-k} b^2$ must first be rewritten as $a^{i-k+3}$; the step treats $b^2$ as if it behaved like $s^2 = e$, which is exactly the difference between the two groups ([[grp.classification.pair-d6-and-dic3]]). Steps 1 to 5 are true: step 3 defines $f$ for every integer exponent of $a$, so step 5 needs no reduction of exponents, and step 7 would follow if step 6 were right.

**Techniques.** None from the registry. The solution reduces the product to normal form with the relation $b^2 = a^3$ and compares.
**Where else.** The same missing fact makes [[grp.classification.false-inverted-cyclic-is-dihedral]] tempting; at order $8$ it separates $D_4$ from $Q_8$ in [[grp.classification.nonabelian-order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $G = \langle a, b \mid a^6 = e,\ b^2 = a^3,\ b a b^{-1} = a^{-1} \rangle$. The lines below, in the right order, prove that every element of $G$ is $a^i b^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$. Put them in order. Two lines do not belong.

- P. Using the rule just found, move every $b$ in the product to the right of every $a$. The number of copies of $b$ does not change, and the product becomes $a^i b^j$ with $i$ an integer and $j \ge 0$.
- Q. Squaring $b^2 = a^3$ gives $b^4 = a^6 = e$, so $b^{-1} = b^3$; and $a^{-1} = a^5$, since $a^6 = e$.
- R. Since $a$ and $b$ commute, $a^i b^j \cdot a^k b^l = a^{i+k} b^{j+l}$.
- S. Finally reduce $i$ modulo $6$, using $a^6 = e$. So every element is $a^i b^j$ with $0 \le i < 6$ and $j \in \lbrace 0, 1 \rbrace$.
- T. Hence every element of $G$, being a product of generators and their inverses, is a product of copies of $a$ and $b$ alone.
- U. In that expression write $j = 2q + j'$ with $j' \in \lbrace 0, 1 \rbrace$. Since $b^2 = a^3$, $b^j = a^{3q} b^{j'}$, and so $a^i b^j = a^{i + 3q} b^{j'}$.
- V. To bring such a product to a standard shape, rewrite the third relation: multiplying $b a b^{-1} = a^{-1}$ on the right by $b$ gives $b a = a^{-1} b$, and induction on $k$ gives $b a^k = a^{-k} b$ for all $k \ge 0$.
- W. The twelve products are different, because their images in $D_6$ are different.

<details>
<summary>Solution</summary>

Q, T, V, P, U, S.

Q removes inverses; T draws the consequence ("hence"); V refers to "such a product", the product of T, and finds the rule for moving $b$ past $a^k$ (the step of the induction is $b a^{k+1} = (b a^k) a = a^{-k} b a = a^{-k} a^{-1} b$); P uses "the rule just found"; U works on "that expression", the result of P; S finishes.

R does not belong: $a$ and $b$ do not commute, since $b a = a^{-1} b$ and $a^{-1} \ne a$. W does not belong: the lines prove only an upper bound, and W's claim has no support, because no homomorphism $f : G \to D_6$ sends the twelve products to twelve different elements. If one did, then $a^0, \dots, a^5$ would have six different images, so $f(a)$ would have order $6$ and be $r$ or $r^5$, whose cube is $r^3$; and $f(b)^2 = f(b^2) = f(a^3) = r^3$. But no element of $D_6$ squares to $r^3$: a rotation $r^k$ squares to $r^{2k}$, an even power of $r$, and a reflection squares to $e$. (Homomorphisms $G \to D_6$ do exist, the trivial one for instance; none is injective.) That the twelve products are different in $G$ needs a model of $G$ with twelve elements ([[grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model]]).

**Techniques.** [[tech.rewrite-to-a-normal-form]].
**Where else.** [[grp.classification.twist-determines-the-group.proof-normal-form]]; the normal form $a^i b^j$ for $Q_8$ in [[grp.classification.nonabelian-order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.09 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 9.** True or false: $\mathrm{Dic}_3$ is the internal direct product of two of its subgroups, neither of them $\lbrace e \rbrace$ nor the whole group.

<details>
<summary>Solution</summary>

False. Suppose $\mathrm{Dic}_3 = H \times K$ internally, with $H \cap K = \lbrace e \rbrace$ and $|H| \cdot |K| = 12$, both factors proper and non-trivial. A group of even order has an involution ([[grp.actions.cauchy]]), and $\mathrm{Dic}_3$ has only one, $a^3$. If $H$ and $K$ both had even order, both would contain $a^3$, against $H \cap K = \lbrace e \rbrace$. So one of them has odd order. The proper non-trivial divisors of $12$ that are odd are only $3$, so the orders are $3$ and $4$. A group of order $3$ is cyclic and a group of order $4$ is abelian ([[grp.pgroups.order-p-squared]]), and the internal direct product of two abelian subgroups is abelian ([[grp.products.internal-direct-product]]): the elements of $H$ commute with those of $K$. So $\mathrm{Dic}_3$ would be abelian, which it is not.

$\mathrm{Dic}_3$ is, however, a semidirect product: $\langle a^2 \rangle$ is normal of order $3$, $\langle b \rangle$ has order $4$, and they meet only in $e$. It is not a direct product because $b$ does not commute with $a^2$.

**Techniques.** None from the registry. The solution pins down the orders of the factors with the unique involution and then uses that a direct product of abelian groups is abelian.
**Where else.** The same unique-involution argument shows that no subgroup of order $4$ of $\mathrm{Dic}_3$ is $V_4$ (Exercise 4); and the same argument shows that $Q_8$, whose only involution lies in every subgroup of order $4$, is not split by a subgroup of order $2$ ([[grp.classification.false-order-8-split]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** How many automorphisms does $\mathrm{Dic}_3$ have? How many of them are conjugation by an element of $\mathrm{Dic}_3$?

<details>
<summary>Solution</summary>

$12$ automorphisms, of which $6$ are inner.

Write $\mathrm{Dic}_3 = \langle a, b \mid a^6 = e,\ b^2 = a^3,\ b a b^{-1} = a^{-1} \rangle$. An automorphism $f$ is determined by $f(a)$ and $f(b)$, and it preserves orders. The elements of order $6$ are $a$ and $a^5$; those of order $4$ are the six $a^i b$ ([[grp.classification.eg-dic3-data]]). So there are at most $2 \times 6 = 12$ automorphisms.

Each of the $12$ choices works. Put $u = a^{\varepsilon}$ with $\varepsilon = \pm 1$ and $v = a^i b$. Then $u^6 = e$; $v^2 = a^i (b a^i b^{-1}) b^2 = a^3 = a^{3\varepsilon} = u^3$, since $a^{-3} = a^3$; and $v u v^{-1} = a^i (b a^{\varepsilon} b^{-1}) a^{-i} = a^{-\varepsilon} = u^{-1}$. By von Dyck's theorem ([[grp.free.von-dyck]]) there is a homomorphism $f$ with $f(a) = u$ and $f(b) = v$. Its image contains $u$, hence $a$, and $v$, hence $b = a^{-i} v$; so it is surjective, and a surjective map of a finite set to itself is a bijection.

The inner automorphisms form a group isomorphic to the quotient by the centre ([[grp.homs.inner-automorphisms]]), and $Z(\mathrm{Dic}_3) = \lbrace e, a^3 \rbrace$, so there are $12 / 2 = 6$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.define-on-generators-and-check-relations]].
**Where else.** The automorphisms of $C_n$ in [[grp.homs.aut-of-cyclic]]; the maps between the two presentations in [[grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find a group of order $24$ that has a subgroup isomorphic to $D_6$ and a subgroup isomorphic to $\mathrm{Dic}_3$.

<details>
<summary>Solution</summary>

$S_3 \times C_4$, with $C_4$ written additively as the integers modulo $4$.

- The subgroup $S_3 \times \lbrace 0, 2 \rbrace$ is $S_3 \times C_2$, which is isomorphic to $D_6$ ([[grp.classification.eg-s3-times-c2-is-d6]]).
- The subgroup $M$ of pairs $(\sigma, k)$ with $\operatorname{sgn}(\sigma) = (-1)^k$ has order $12$ and is isomorphic to $\mathrm{Dic}_3$: it contains $X = ((1\,2\,3), 0)$ of order $3$ and $Y = ((1\,2), 1)$ of order $4$ with $Y X Y^{-1} = X^2$, and these generate it ([[grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model]]).

The group has a third subgroup of order $12$, $A_3 \times C_4 \cong C_3 \times C_4 \cong C_{12}$. Other answers can be checked the same way. Some natural guesses fail: $D_6 \times C_2$ has no element of order $4$, so it contains no $\mathrm{Dic}_3$; $\mathrm{Dic}_3 \times C_2$ has only three involutions, $(a^3, 0)$, $(e, 1)$ and $(a^3, 1)$, so it contains no $D_6$, which has seven.

**Techniques.** [[tech.realise-inside-a-concrete-group]].
**Where else.** The copy of $\mathrm{Dic}_3$ in $S_7$ in [[lesson.grp.classification.order-12-completeness]]; the affine model of the non-abelian group of order $pq$, [[grp.classification.eg-affine-model]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.12 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 12.** Find the least $n$ such that $S_n$ has a subgroup isomorphic to $\mathrm{Dic}_3$, and prove that no smaller $n$ works.

<details>
<summary>Solution</summary>

$n = 7$.

*A copy in $S_7$.* $x = (1\,2\,3)$ has order $3$, $y = (1\,2)(4\,5\,6\,7)$ has order $\operatorname{lcm}(2, 4) = 4$, and conjugating $x$ by $y$ relabels its entries, $y x y^{-1} = (2\,1\,3) = (1\,3\,2) = x^2$. So there is a homomorphism from $\mathrm{Dic}_3 = \langle x, y \mid x^3 = y^4 = e,\ y x y^{-1} = x^2 \rangle$ onto $\langle x, y \rangle$. Its kernel is a normal subgroup containing neither $y^2$ nor $x$, since their images $(4\,6)(5\,7)$ and $(1\,2\,3)$ are not the identity. The normal subgroups of $\mathrm{Dic}_3$ are $\lbrace e \rbrace$, $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle a \rangle$ and the whole group ([[grp.classification.eg-dic3-data]]), where $a^3 = y^2$ and $a^2 = x$; every one except $\lbrace e \rbrace$ contains $a^3$ or $a^2$. So the kernel is trivial and $\langle x, y \rangle \cong \mathrm{Dic}_3$.

*Nothing smaller.* Suppose $\mathrm{Dic}_3$ is isomorphic to a subgroup of $S_n$, so that it acts faithfully on $\lbrace 1, \dots, n \rbrace$. Each orbit $O$ has size $12 / |H|$, where $H$ is the stabiliser of a point of $O$ ([[grp.actions.orbit-stabiliser]]). The elements fixing every point of $O$ form the core of $H$, the intersection of its conjugates ([[grp.cosets.core]]). Faithful means that only $e$ fixes every point.

- The involution $z = a^3$ must move some point of some orbit $O$. Since $z$ is central, $z$ lies in a conjugate $g H g^{-1}$ exactly when $z = g^{-1} z g$ lies in $H$; so $z$ fixes every point of $O$ exactly when $z \in H$. So $H$ does not contain $z$, the only involution, and so $H$ has odd order, since a group of even order has an involution ([[grp.actions.cauchy]]). The subgroups of odd order are $\lbrace e \rbrace$ and $\langle a^2 \rangle$ ([[grp.classification.eg-dic3-data]]), so $|O|$ is $12$ or $4$.
- If $|O| = 12$ then $n \ge 12$. If $|O| = 4$, then $H = \langle a^2 \rangle$ is normal, so it is its own core, and $a^2$ fixes every point of $O$. So $a^2$ must move some point of another orbit $O'$, with stabiliser $H'$. As $\langle a^2 \rangle$ is normal, $a^2$ lies in every conjugate of $H'$ as soon as it lies in $H'$; so $a^2 \notin H'$. The subgroups not containing $a^2$ have order $1$, $2$ or $4$ (every subgroup of order $3$, $6$ or $12$ contains $\langle a^2 \rangle$, by the same list), so $|O'| \ge 12/4 = 3$.

So $n \ge 4 + 3 = 7$. The copy above has exactly these orbits, $\lbrace 1, 2, 3 \rbrace$ and $\lbrace 4, 5, 6, 7 \rbrace$.

**Techniques.** [[tech.act-on-cosets]]: each orbit is the action on the cosets of a stabiliser, with the core as kernel.
**Where else.** The bound $[G:H]$ for a homomorphism to $S_n$ in [[grp.actions.coset-action]]; the action of a group of order $12$ on its four Sylow $3$-subgroups in [[grp.classification.order-12-normal-sylow]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.13 form=true-false marking=rule level=3 check=attacked -->
**Exercise 13.** True or false: every group of order $12$ whose subgroups of order $4$ are cyclic has exactly one subgroup of order $3$.

<details>
<summary>Solution</summary>

True. Let $G$ have order $12$, with its subgroups of order $4$ cyclic. It has at least one subgroup of order $3$, by Sylow's theorem ([[grp.sylow.existence]]); so it is enough to show that it does not have more than one. Suppose it has more than one. The number of these divides $4$ and is congruent to $1$ modulo $3$ ([[grp.sylow.counting]]), so it is $4$. Two different subgroups of order $3$ meet only in $e$, so they contain $4 \times 2 = 8$ elements of order $3$. That leaves $4$ elements. A subgroup of order $4$ exists by Sylow's theorem ([[grp.sylow.existence]]), and it contains no element of order $3$, so it consists of exactly those $4$ elements; hence there is exactly one, $P$, and it is normal, being the only subgroup of its order. By hypothesis $P = \langle c \rangle$ is cyclic of order $4$.

Let $G$ act on $P$ by conjugation. This gives a homomorphism from $G$ to the automorphism group of $P$ ([[grp.homs.n-over-c]]), which has order $2$ ([[grp.homs.aut-of-cyclic]]). An element $x$ of order $3$ maps to an element whose order divides both $3$ and $2$, that is to the identity; so $x c x^{-1} = c$. Then $x$ and $c$ commute and have coprime orders $3$ and $4$, so $xc$ has order $12$ ([[grp.foundations.commuting-coprime-orders]]) and $G$ is cyclic. A cyclic group has only one subgroup of each order dividing its order ([[grp.foundations.subgroups-of-cyclic]]), against the assumption. So $G$ has exactly one subgroup of order $3$.

The two groups of this lesson with cyclic subgroups of order $4$, $C_{12}$ and $\mathrm{Dic}_3$, bear this out. The converse fails: $C_6 \times C_2$ and $D_6$ have one subgroup of order $3$ and non-cyclic subgroups of order $4$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.compute-order-as-lcm]] (for $xc$).
**Where else.** The first step of [[grp.classification.order-12-normal-sylow]]; groups of order $pq$ in [[grp.sylow.order-pq]]; the action on a normal subgroup of order $3$ in [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.14 form=compute marking=rule level=3 check=attacked -->
**Exercise 14.** For each of the five groups $G$ of this lesson, find the smallest normal subgroup $N$ such that $G / N$ is abelian, and name $G / N$ up to isomorphism. Do these quotients tell the five groups apart?

<details>
<summary>Solution</summary>

| $G$ | $N$ | $G / N$ |
|---|---|---|
| $C_{12}$ | $\lbrace e \rbrace$ | $C_{12}$ |
| $C_6 \times C_2$ | $\lbrace e \rbrace$ | $C_6 \times C_2$ |
| $A_4$ | $V$ | $C_3$ |
| $D_6$ | $\langle r^2 \rangle$ | $V_4$ |
| $\mathrm{Dic}_3$ | $\langle a^2 \rangle$ | $C_4$ |

If $G/N$ is abelian then the images of $g$ and $h$ commute, so $g h g^{-1} h^{-1} \in N$: $N$ contains every commutator. So in each case it is enough to find commutators that generate, together with their conjugates, a normal subgroup with abelian quotient; that subgroup is then the smallest one ([[grp.solvable.derived-subgroup]]).

- *Abelian groups.* $N = \lbrace e \rbrace$ already works.
- *$D_6$.* $r s r^{-1} s^{-1} = r \cdot (s r^{-1} s^{-1}) = r \cdot r = r^2$, so $N \supseteq \langle r^2 \rangle$, which is normal, being the only subgroup of order $3$. The quotient has order $4$ and is generated by $\bar r$ and $\bar s$, with $\bar r^2 = \bar e$, $\bar s^2 = \bar e$, and $\bar s \bar r \bar s^{-1} = \bar r^{-1} = \bar r$. So it is abelian with every element of order at most $2$, which is $V_4$.
- *$\mathrm{Dic}_3$.* $b a b^{-1} a^{-1} = a^{-2}$, so $N \supseteq \langle a^2 \rangle$, normal for the same reason. The quotient has order $4$ and is generated by $\bar a$ and $\bar b$, with $\bar a^2 = \bar e$ and $\bar b^2 = \bar a^3 = \bar a$. So it is generated by $\bar b$ alone and is cyclic of order $4$; it is $C_4$, not $V_4$, because $\bar b^2 = \bar a \ne \bar e$, as $a \notin \langle a^2 \rangle = \lbrace e, a^2, a^4 \rbrace$.
- *$A_4$.* With $c = (1\,2\,3)$ and $v = (1\,2)(3\,4)$, $c v c^{-1} = (2\,3)(1\,4)$ and $c v c^{-1} v^{-1} = (1\,4)(2\,3)(1\,2)(3\,4) = (1\,3)(2\,4)$. So $N$ contains $(1\,3)(2\,4)$ and, being normal, its conjugates; conjugation by $c$ moves the three products of two transpositions round in a circle, so $N \supseteq V$. The quotient $A_4 / V$ has order $3$, so it is cyclic and abelian.

The quotients $C_{12}$, $C_6 \times C_2$, $C_3$, $V_4$, $C_4$ are pairwise non-isomorphic (orders $12, 12, 3, 4, 4$; $C_{12}$ is cyclic and $C_6 \times C_2$ is not; $C_4$ is cyclic and $V_4$ is not). An isomorphism $G \to H$ carries the smallest such $N$ of $G$ onto that of $H$ and induces an isomorphism of the quotients. So yes: this single invariant separates all five.

**Techniques.** [[tech.abelianise]].
**Where else.** The homomorphisms from $S_n$ to an abelian group factor through the sign, [[grp.permutations.sign]]; [[grp.solvable.derived-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.five-groups-of-order-12.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** For $n \ge 2$ let $\mathrm{Dic}_n = \langle a, b \mid a^{2n} = e,\ b^2 = a^n,\ b a b^{-1} = a^{-1} \rangle$. Take as known that it has order $4n$, with the $4n$ different elements $a^i b^j$ for $0 \le i < 2n$ and $j \in \lbrace 0, 1 \rbrace$ ([[grp.zoo.dicn]]).

(a) How many involutions does $\mathrm{Dic}_n$ have?
(b) For $n = 2, \dots, 6$, decide whether $\mathrm{Dic}_n$ has a cyclic normal subgroup $N$ of order $n$ and a cyclic subgroup $C$ of order $4$ with $N \cap C = \lbrace e \rbrace$. State a rule for which $n$, and prove it.
(c) Which group is $\mathrm{Dic}_2$?

<details>
<summary>Solution</summary>

*(a)* One. Among the powers of $a$, only $a^n$ has order $2$. As in the opening pair, $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} a^n = a^n \ne e$, so the other $2n$ elements have order $4$.

*(b)* Working the cases gives: yes for $n = 3, 5$, no for $n = 2, 4, 6$. Rule: such $N$ and $C$ exist exactly when $n$ is odd; and then $NC$ has $n \cdot 4 = 4n$ elements, so $\mathrm{Dic}_n$ is a semidirect product of $C_n$ by $C_4$.

*$n$ odd.* Put $N = \langle a^2 \rangle$, cyclic of order $2n / 2 = n$. It is normal: $a$ commutes with $a^2$, and $b a^2 b^{-1} = a^{-2} \in N$. Put $C = \langle b \rangle = \lbrace e, b, a^n, a^n b \rbrace$, cyclic of order $4$. The elements $b$ and $a^n b$ are not powers of $a$. The element $a^n$ is an odd power of $a$; every element of $N$ is $a^{2k}$, and as $2n$ is even, $a^{2k} = a^n$ would need $2k \equiv n \pmod{2n}$, which is impossible for $n$ odd. So $N \cap C = \lbrace e \rbrace$.

*$n$ even.* Every subgroup of even order contains an involution, and by (a) the only one is $a^n$. Both $N$ (of order $n$, even) and $C$ (of order $4$) have even order, so both contain $a^n$, and $N \cap C \ne \lbrace e \rbrace$.

*(c)* $\mathrm{Dic}_2 = \langle a, b \mid a^4 = e,\ b^2 = a^2,\ b a b^{-1} = a^{-1} \rangle$, which is the presentation of $Q_8$ ([[grp.zoo.q8]]). So $\mathrm{Dic}_2 \cong Q_8$, and $\mathrm{Dic}_3$ is the next member of the family that contains $Q_8$.

A reader might go on to find that $\mathrm{Dic}_n$ is not abelian for $n \ge 2$, that its centre is $\lbrace e, a^n \rbrace$, that its quotient by the centre is $D_n$, and that for $n$ odd it is the twist family $x^n = y^4 = e$, $y x y^{-1} = x^{-1}$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.recognise-a-product-from-inside]].
**Where else.** Tabulating then proving in [[x.grp.classification.orders-2p-pq-and-p-squared.13]]; recognising a semidirect product from inside in [[grp.classification.order-12.proof-normal-sylow-3]].

</details>

## Techniques in this lesson

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves and find a difference.** Used in both proofs of [[grp.classification.order-12-five-distinct]] (the order statistics; three yes-or-no questions), in the table of [[grp.classification.eg-five-groups-of-order-12]], and in Exercises 4, 5 and 6. [[grp.classification.false-quotient-by-centre-separates]] shows an invariant that does not separate two of the five. Where else: [[grp.classification.eg-a4-not-d6]]; [[grp.classification.eg-order-8-invariant-table]]; [[grp.classification.order-statistics-complete-up-to-15]].

**[[tech.count-elements-by-order]]: sort the elements by their order.** Used in the opening pair, in Proof A of distinctness, in [[grp.classification.eg-dic3-data]], and in Exercise 1. Where else: the eight elements of order $3$ in [[grp.classification.order-12-normal-sylow]]; [[grp.classification.eg-order-8-invariant-table]].

**[[tech.rewrite-to-a-normal-form]]: push every word into the shape $a^i b^j$ and count the shapes.** Used for the upper bound in Proof A of [[grp.classification.dic3-two-presentations]] and in Exercise 8. Where else: [[grp.classification.twist-determines-the-group.proof-normal-form]]; [[grp.classification.nonabelian-order-8]].

**[[tech.detect-in-a-concrete-model]]: bound a presented group below by mapping it to a concrete group.** Used for the lower bound in Proof A of [[grp.classification.dic3-two-presentations]] (the subgroup $M$ of $S_3 \times C_4$), and in the opening pair, where the matrices show that the relations of $\mathrm{Dic}_3$ hold in a group of order $12$. Where else: [[grp.classification.eg-affine-model]]; the models of $Q_8$ in [[grp.zoo.q8]].

**[[tech.define-on-generators-and-check-relations]]: define a homomorphism out of a presented group by checking the relations on chosen images.** Used for the maps $\varphi$ and $\psi$ and the map onto $M$ in Proof A of [[grp.classification.dic3-two-presentations]], in [[grp.classification.eg-s3-times-c2-is-d6]], and in Exercise 10. Where else: [[grp.free.von-dyck]]; [[grp.classification.nonabelian-order-8]].

**[[tech.change-the-presentation]]: add or delete a generator with its defining relation.** Used in Proof B of [[grp.classification.dic3-two-presentations]]. Where else: [[grp.free.tietze]].

**[[tech.separate-existence-completeness-distinctness]]: split a classification into three claims.** This lesson proves existence and distinctness for order $12$; completeness is the next lesson. Where else: [[grp.classification.order-up-to-15.proof-assemble]]; [[grp.classification.order-8]].

**[[tech.take-an-outside-element-and-find-its-relations]]: pick $b$ outside a normal cyclic subgroup and pin down $b^2$ and the twist.** Used in the answer to the opening pair ($b^2$ is $e$ or $a^3$) and in [[grp.classification.false-inverted-cyclic-is-dihedral]] (for odd $n$, $b^2 = e$ is forced). Where else: [[grp.classification.nonabelian-order-8]]; [[grp.classification.order-12.proof-normal-sylow-3]].

**[[tech.compute-order-as-lcm]]: if two elements commute and their cyclic subgroups meet only in $e$ (for instance, if their orders are coprime, or if they are the two coordinates of a pair in a direct product), the order of their product is the least common multiple of their orders.** Used for $C_6 \times C_2$ in Proof A of distinctness, for $\rho$ in [[grp.classification.eg-s3-times-c2-is-d6]], for $xy$ in the case $t = 1$ of [[grp.classification.eg-twist-3-4]], and in Exercises 1 and 13. Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.classification.eg-table-up-to-15]].

**[[tech.recognise-a-dihedral-group]] (proposed by this cluster): find an element of order $n$ and an involution inverting it.** Used in [[grp.classification.eg-s3-times-c2-is-d6]]. Where else: [[grp.classification.dihedral-from-inverting-involution]]; [[grp.classification.order-2p]].

**[[tech.pin-down-a-map-by-generator-images]]: list the possible images of the generators.** Used in Exercise 10. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.classification.eg-three-kernels-one-group]].

**[[tech.realise-inside-a-concrete-group]]: model the group by permutations or matrices.** Used in Exercise 11. Where else: [[grp.classification.eg-affine-model]]; the copy of $\mathrm{Dic}_3$ in $S_7$ in [[lesson.grp.classification.order-12-completeness]].

**[[tech.abelianise]]: pass to the largest abelian quotient.** Used in Exercise 14. Where else: [[grp.permutations.sign]]; [[grp.solvable.derived-subgroup]].

**[[tech.act-on-cosets]]: a transitive action is the action on the cosets of a stabiliser, with the core as kernel.** Used in Exercise 12. Where else: [[grp.actions.coset-action]]; [[grp.classification.order-6.proof-coset-action]].

**[[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]] and [[tech.act-on-normal-subgroup-by-automorphisms]].** All three are used in Exercise 13: the number of subgroups of order $3$ is $1$ or $4$; four of them use up eight elements and leave room for one subgroup of order $4$; conjugation on that subgroup lands in a group of order $2$. The third is also the idea of the proof in Exercise 2, where conjugation by $y$ on $\langle x \rangle$ lands in a group of order $2$, so conjugation by $y^2$ is the identity on $\langle x \rangle$. Where else: [[grp.classification.order-12-normal-sylow]]; [[grp.sylow.order-pq]]; [[grp.classification.order-12]].

**[[tech.act-by-conjugation-on-elements]]: let the group act on itself by conjugation, so that the orbits are the conjugacy classes and the stabilisers the centralisers.** Used in Exercise 5, where the class of a $3$-cycle in $A_4$ has $12 / 3$ elements because its centraliser has order $3$. Where else: the classes of $D_n$ in [[grp.cosets.eg-classes-of-dn]]; [[grp.actions.class-equation]].

**[[tech.tabulate-and-guess]] and [[tech.recognise-a-product-from-inside]].** Both are used in Exercise 15: the cases $n = 2, \dots, 6$ suggest the rule, and for odd $n$ the group is recognised as a semidirect product from a normal subgroup and a complement. Where else: [[x.grp.classification.orders-2p-pq-and-p-squared.13]]; [[grp.classification.order-12.proof-normal-sylow-3]].

Exercises 3, 7 and 9 use none of these techniques. Each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Presentations and von Dyck's theorem ([[grp.free.presentation]], [[grp.free.von-dyck]], [[grp.free.tietze]]); the twist congruence and the criterion for the twist family ([[grp.classification.twist-congruence]], [[grp.free.metacyclic-by-generators]]); and the standard invariants ([[grp.classification.standard-invariants]]), with [[grp.classification.eg-a4-not-d6]] for the one fork that needs an argument.
- **What uses it.** The classification of the groups of order $12$ ([[grp.classification.order-12]]) takes its "at most one" half from [[grp.classification.order-12-five-distinct]] and its existence of $\mathrm{Dic}_3$ from [[grp.classification.dic3-two-presentations]]. The list of the groups of order at most $15$ ([[grp.classification.order-up-to-15]]) takes its row for order $12$ from both.
- **What it specialises.** The twist family of [[grp.classification.eg-twist-3-4]] is the case $m = 3$, $n = 4$ of [[grp.free.metacyclic-by-generators]]. $\mathrm{Dic}_3$ is the case $n = 3$ of the dicyclic groups $\mathrm{Dic}_n$ of order $4n$ ([[grp.zoo.dicn]]), of which $\mathrm{Dic}_2$ is $Q_8$ (Exercise 15).
- **What it is the same idea as.** The pair $D_6$, $\mathrm{Dic}_3$ is the pair $D_4$, $Q_8$ one size up ([[grp.classification.pair-d4-and-q8]]): a cyclic subgroup of index $2$, an outside element $b$ that inverts it, and the single choice $b^2 = e$ or $b^2 =$ the involution of the cyclic subgroup.
- **What it is easily confused with.** The recognition lemma for dihedral groups ([[grp.classification.dihedral-from-inverting-involution]]) needs an inverting element of order $2$; without that hypothesis the conclusion fails, and $\mathrm{Dic}_3$ is the witness ([[grp.classification.false-inverted-cyclic-is-dihedral]]). $S_3 \times C_2$ looks new and is $D_6$. The quotient by the centre does not separate $D_6$ from $\mathrm{Dic}_3$.
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined the whole lesson: every unit, the front matter, the opening paragraph, the comparisons of the proofs, the sections on techniques and connections, and this record. It recomputed with sympy the order statistics, centres and subgroup counts of the five groups, the table of Exercise 4, both presentations and the twist family by coset enumeration, the presentation with $x^4 = y^3 = e$ and that of $A_4$, the matrices of the opening pair, $|\mathrm{Aut}(\mathrm{Dic}_3)| = 12$ with $6$ inner, the three subgroups of order $12$ of $S_3 \times C_4$ and the failed guesses of Exercise 11, the absence of a copy of $\mathrm{Dic}_3$ in $S_6$, the quotients by the centre, the abelianisations, and the dicyclic groups for $n = 2, \dots, 8$, and found them all right. It raised 17 objections: 2 errors, 2 gaps, 5 unclear points and 8 nits. Each was checked by re-deriving the mathematics, and where a number was in question by the script or by sympy (the class numbers $12, 12, 4, 6, 6$, the residues $2i + 3q$ modulo $6$, the subgroups of orders $4$ and $6$ of $D_6$), before it was answered. All 17 were accepted, wholly or in part, and are resolved; each led to a change, objections 9 and 17 only in part, for the reasons given there. None is open, and no unit is disputed. Every unit is now marked `attacked`. The changes made in this round were not attacked again; the script was rerun on them.

1. Opening paragraph (not a unit), *error.* "Order $12$ is the first order with five groups" is false: order $8$ has five. *Fixed:* it now says that order $12$ is, after order $8$, the second order with five groups.
2. Section on techniques, gloss of [[tech.compute-order-as-lcm]] (not a unit), *error.* "The order of a product of commuting elements is the least common multiple" is false ($g \cdot g^{-1} = e$). The uses in the lesson were right. *Fixed:* the gloss now adds the registry's condition that the two cyclic subgroups meet only in $e$, with coprime orders and the coordinates of a pair in a direct product as the cases used here.
3. [[grp.classification.dic3-two-presentations.proof-tietze-and-twist-criterion]], Part 2, *gap.* The claim that the products $a^i b^j$ are the twelve elements borrowed Proof A's normal-form argument, which Proof B never makes. *Fixed:* Part 2 now pushes the normal form of $G_2$ through $\varphi$: the elements of $G_1$ are $a^{2i} b^j = a^{2i + 3q} b^{j'}$ with $j = 2q + j'$, and $2i + 3q$ runs over the residues modulo $6$ once each; the orders of $a$ and $b$ follow. The script asserts the residues and that the images are the twelve products.
4. [[grp.classification.dic3-two-presentations.proof-maps-normal-form-and-model]], last paragraph of Part 2, *unclear.* "Applying $\psi$, the products $x^i y^j$ are the twelve elements of $G_2$" does not follow, since $\psi(a^i b^j)$ is not visibly $x^i y^j$. *Fixed:* the paragraph now says that the map onto $M$ sends the twelve products $x^i y^j$ to twelve different elements, so they are different in $G_2$, and that $G_2$ has exactly $12$ elements because $\varphi$ is a bijection onto $G_1$.
5. [[grp.classification.eg-five-groups-of-order-12]], reasons for the table, *gap.* For $D_6$ the reasons listed three subgroups of order $4$ and three of order $6$ without showing there are no others, and the column "Sylow $2$" took all subgroups of order $4$ to have one type. *Fixed:* the reasons now prove that a subgroup of order $4$ of $D_6$ consists of $r^3$ and two reflections $r^i s$, $r^{i+3} s$, and that a subgroup of order $6$ contains $\lbrace e, r^2, r^4 \rbrace$ and one of the three other cosets of it, each of which gives a subgroup. The bullet now says that in each group all subgroups of order $4$ have the type in the column, so the column needs no conjugacy theorem. The script asserts the set of subgroups of order $6$ of $D_6$ exactly.
6. [[grp.classification.eg-five-groups-of-order-12]] and [[x.grp.classification.five-groups-of-order-12.13]], *nit.* Both used that a cyclic group has exactly one subgroup of each order dividing its order, without citation. *Fixed:* both cite [[grp.foundations.subgroups-of-cyclic]], which is added to `assumes`.
7. [[x.grp.classification.five-groups-of-order-12.02]], *unclear (form).* The missing step was word for word the display in Part 1 of Proof A, and appears again in Exercises 1 and 6. *Fixed:* the exercise keeps its id, form, level and conclusion ($y^2$ is central) but now proves it by a different idea: conjugation by $y$ restricts to an automorphism $\alpha$ of $\langle x \rangle$, the automorphisms of a group of order $3$ form a group of order $2$, and the missing step is that therefore $\alpha^2$, which is conjugation by $y^2$, is the identity. The solution says that the direct computation does not fill this step, and now tags [[tech.act-on-normal-subgroup-by-automorphisms]]; the section on techniques is changed to match.
8. [[x.grp.classification.five-groups-of-order-12.05]], *unclear (form).* Both numbers asked for (order of the centre, number of involutions) could be read off the table and the proof of distinctness, which left little for a level-2 proof. *Fixed:* the exercise now asks for the number of conjugacy classes and the number of involutions. The solution finds the classes ($12, 12, 4, 6, 6$; for $A_4$ by a centraliser of order $3$ and [[grp.actions.class-size]]), proves that both numbers are isomorphism invariants, and shows that the pairs separate the five while neither number does alone. It keeps the argument that $Z(A_4)$ is trivial, to which Exercise 6 refers. [[grp.actions.class-size]] and [[tech.act-by-conjugation-on-elements]] are added to the front matter. The script asserts the class numbers, the classes named for $D_6$ and $\mathrm{Dic}_3$, the class sizes and the centraliser in $A_4$.
9. [[x.grp.classification.five-groups-of-order-12.01]] and [[x.grp.classification.five-groups-of-order-12.03]], *nit (form).* Exercise 1's order statistics follow from $G \cong \mathrm{Dic}_3$ and Proof A of distinctness; Exercise 3's witness is given in that proof. *Fixed in part:* Exercise 1 now asks only for the order of each of the twelve elements $x^i y^j$, which the text does not list (it lists the $a^i b^j$); the solution still remarks on the order statistics. *Not changed* for Exercise 3: it is a level-1 true-false exercise, and recognising that a group of the lesson is the witness is the routine task it sets; the lesson has more than three exercises that are not cued by it (among them 9, 12, 13 and 14).
10. [[x.grp.classification.five-groups-of-order-12.07]], *unclear.* The solution blamed step 6 because $f$ was defined only on normal forms, but the same objection applied literally to step 5, whose exponents leave $0, \dots, 5$; so a solver could name two faulty steps. *Fixed:* step 3 now defines $f(a^i b^j) = r^i s^j$ for every integer $i$ and $j \in \lbrace 0, 1 \rbrace$, well defined because $a$ and $r$ both have order $6$. The solution now leads with the real failure, that $a^{i-k} b^2 = a^{i-k+3}$ is sent to $r^{i-k+3} \ne r^{i-k}$, and says why steps 1 to 5 are true.
11. [[x.grp.classification.five-groups-of-order-12.08]], reason that W does not belong, *nit.* It ruled out only the map with $a \mapsto r$ and $b \mapsto s$, while homomorphisms $G \to D_6$ do exist. *Fixed:* the reason now shows that no homomorphism $G \to D_6$ sends the twelve products to twelve different elements: the image of $a$ would have order $6$, so its cube would be $r^3$, and the image of $b$ would square to $r^3$, which no element of $D_6$ does. It notes that the trivial homomorphism exists. The script asserts these instances.
12. [[x.grp.classification.five-groups-of-order-12.06]], statement, *nit.* "The group of order $12$ generated by ..." presupposed uniqueness. *Fixed:* the statement says "a group"; the solution notes that any such group is isomorphic to $\mathrm{Dic}_3$, because the presented group $T_2$ of order $12$ maps onto it.
13. Comparison of the two proofs of distinctness (not a unit), *nit.* "Exercises 5, 6 and 14 give three more ways to separate the five", but Exercise 6 separates only the three non-abelian groups. *Fixed:* it now says that Exercises 5 and 14 give two more invariants that separate all five, and that Exercise 6 separates the three non-abelian ones without counting elements of any order.
14. [[grp.classification.eg-twist-3-4]], [[grp.classification.false-twist-4-3]] and [[x.grp.classification.five-groups-of-order-12.06]], *nit (notation).* The letter $a$ had order $6$ in the units on $\mathrm{Dic}_3$, order $3$ in the twist family and Exercise 6, and order $4$ in the false statement. *Fixed:* the three units now write the generators of a twist family as $x$ and $y$, as in $G_2$, and the example says so; the content of the example is unchanged ($t = 1$ gives $C_{12}$, $t = 2$ gives $\mathrm{Dic}_3$, and order $12$ occurs exactly when $t^4 \equiv 1 \pmod 3$). The reasons in `assumes`, the connection, the section on techniques and the comments of the script are changed to match.
15. [[grp.classification.false-twist-4-3]], *nit.* The section headed "Witness" held a proof of non-existence, the false statement being an existence claim. *Fixed:* the section is now headed "Why it is false" and opens by saying that no such group exists.
16. [[grp.classification.pair-d6-and-dic3]] and [[grp.classification.false-inverted-cyclic-is-dihedral]], `check=script`, *unclear (overclaim).* The pair's answer makes a general claim ($b^2 \in \lbrace e, a^3 \rbrace$ in any group of order $12$ generated by $a$ of order $6$ and $b$ inverting it) and the false statement makes general claims about odd $n$, and the script checks only instances. *Fixed:* `script` is removed from both, following the rule recorded in round 2 of [[lesson.grp.classification.list-up-to-15]]: a unit keeps `script` only when the script asserts every concrete claim it makes, and a unit that proves a general claim by an argument of its own does not. The script now also asserts, as instances, that in each of the five groups every generating pair $a$, $b$ with $a$ of order $6$ and $b$ inverting $a$ has $b^2 \in \lbrace e, a^3 \rbrace$. The other units marked `script` were checked against the same rule and keep it.
17. Front matter, reasons of `assumes` (not a unit), *nit.* [[grp.actions.cauchy]] was cited only for Exercises 9 and 12, [[grp.classification.order-6]] only for the table, and [[grp.sylow.conjugacy]] only for Exercise 6. *Fixed in part:* the reason for [[grp.actions.cauchy]] now names Exercise 15(b), and that for [[grp.classification.order-6]] names the example on $\mathrm{Dic}_3$, the false statement on quotients by the centre and Exercise 4. *Not changed:* Exercise 4 does not use Cauchy's theorem (it uses only the counts of elements of orders $2$, $4$ and $6$), and the column "Sylow $2$" no longer needs [[grp.sylow.conjugacy]], since every subgroup of order $4$ is now listed (objection 5); the reason says so.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the units changed in round 1 and those with an error or gap objection in round 1: [[grp.classification.pair-d6-and-dic3]], [[grp.classification.dic3-two-presentations]] and its two proofs, [[grp.classification.eg-five-groups-of-order-12]], [[grp.classification.eg-twist-3-4]], [[grp.classification.false-inverted-cyclic-is-dihedral]], [[grp.classification.false-twist-4-3]], and Exercises 1, 2, 5, 6, 7, 8 and 13; and also the opening paragraph, the gloss of [[tech.compute-order-as-lcm]], the comparison of the two proofs of distinctness, the changed reasons in `assumes`, `checks.attack`, and the answers to objections 9 and 17 of round 1. It recomputed with sympy the subgroups of orders $4$ and $6$ of $D_6$, that nothing in $D_6$ squares to $r^3$, the conjugacy classes of the five groups, the involutions, $n_2$ and the subgroups of order $6$, the orders of the twist family for $t = 0, \dots, 5$, the presentation with $x^4 = y^3 = e$, the residues $2i + 3q$ modulo $6$, and the model $M$ in $S_3 \times C_4$, and re-derived both proofs of the theorem on the two presentations, the new arguments for $D_6$ and the new solutions of Exercises 2 and 5, finding no false step. It raised 10 objections: no error, no gap, 3 unclear points and 7 nits. Each was checked before it was answered; all 10 are resolved, 9 by a change and 1 by a change to the record and the script only. None is open, and no unit is disputed. The changes made in this round were not attacked again; the script was rerun on them.

1. [[x.grp.classification.five-groups-of-order-12.02]], step 2, *unclear.* The given step showed only that an automorphism of $X$ is determined by the image of $x$, so that there are at most two, and then asserted a group of order $2$; in a fill-step exercise the given steps should be complete. *Fixed:* step 2 now says that there are at most two automorphisms and that there are two, the identity and $\alpha$ of step 1, which sends $x$ to $x^2$. The solution needed no change.
2. [[x.grp.classification.five-groups-of-order-12.02]], line on techniques, *nit.* It linked [[tech.check-on-generators]] while saying the move is given and not supplied, and that technique is in neither the front matter nor the section on techniques. *Fixed:* the link is removed; the line says in plain words that the closing move of step 4 belongs to the given proof and is not tagged, since the missing step does not make it.
3. [[x.grp.classification.five-groups-of-order-12.05]], `check=attacked,script`, *unclear (overclaim).* The solution proves by its own argument a general lemma, that an isomorphism carries conjugacy classes to conjugacy classes, so that the number of classes is an invariant; under the rule of round 1, objection 16, the unit should not keep `script`. Exercise 14 has the same feature. *Fixed:* `script` is removed from Exercises 5 and 14. Exercise 14's solution also argues general facts (the smallest $N$ contains every commutator; an isomorphism carries it to the smallest $N$ of the other group). The rule is applied as recorded: a unit whose text proves a general statement by its own argument, even a standard lemma in passing, does not keep `script`. The script still asserts every concrete answer of both exercises. Exercise 6 keeps `script`: its general facts (the centre and the Sylow subgroups are carried to the centre and the Sylow subgroups) are cited, not proved, and its group $T$ is one group up to isomorphism, as its solution says; the script asserts its concrete claims, including the new argument for $Z(A_4)$ (objection 4).
4. [[x.grp.classification.five-groups-of-order-12.06]], pointer to Exercise 5, *unclear.* The exercise forbids subgroups of order $6$ but took $Z(A_4) = \lbrace e \rbrace$ from the solution of Exercise 5, whose paragraph on $A_4$ uses [[grp.permutations.a4-no-subgroup-of-order-6]] for the centraliser of a $3$-cycle. Only the first part of that argument is needed. *Fixed:* the solution of Exercise 6 now gives the argument in full: a $3$-cycle $c$ fixes exactly one point $k$, a product $v$ of two disjoint transpositions fixes none, and $v c v^{-1}$ fixes only $v(k) \ne k$, so $v$ and $c$ do not commute; hence no non-identity element of $A_4$ is central. The script asserts this for every such $c$ and $v$.
5. [[x.grp.classification.five-groups-of-order-12.06]], statement against solution, *nit.* The separation of $T$ from $D_6$ in effect uses that $D_6$ has no cyclic subgroup of order $4$, which a solver could read as barred by "do not use the number of elements of any order". *Fixed:* the statement now bars counting the elements of a given order and using subgroups of order $6$, and says that whether a subgroup of order $4$ is cyclic may be used.
6. [[x.grp.classification.five-groups-of-order-12.07]], step 3, *nit.* Well-definedness of $f$ was justified only by "$a$ and $r$ both have order $6$"; it also needs the uniqueness half of step 2, so a solver could cite step 3 as a second flaw. *Fixed:* step 3 now says that $a^i b^j$ determines $j$, and $i$ modulo $6$, by step 2, and that $r^i s^j$ depends only on $j$ and on $i$ modulo $6$. Step 3 remains a true step, so step 6 is still the only wrong one.
7. [[grp.classification.dic3-two-presentations.proof-tietze-and-twist-criterion]], Part 1, *nit.* It borrowed "$y^2$ commutes with $x$" from Proof A. *Fixed:* Part 1 now computes $y^2 x y^{-2} = y x^2 y^{-1} = (y x y^{-1})^2 = x^4 = x$ itself.
8. [[grp.classification.eg-five-groups-of-order-12]], reasons for the column "Sylow $2$", *nit.* The bullet never said that the subgroup of order $4$ of $C_{12}$ is cyclic or that that of $C_6 \times C_2$ is $V_4$. *Fixed:* it now says that the one of $C_{12}$ is generated by the cube of a generator, of order $4$, and that the ones of $C_6 \times C_2$ and of $A_4$ have three involutions and so are $V_4$.
9. [[x.grp.classification.five-groups-of-order-12.13]], *nit.* "Exactly one" was proved by refuting "more than one", with "none" excluded only implicitly; and "$xc$ has order $12$" used [[grp.foundations.commuting-coprime-orders]] without citing it, whose reason in `assumes` named only the twist family. *Fixed:* the solution now opens with the existence of a subgroup of order $3$ by Sylow's theorem and cites [[grp.foundations.commuting-coprime-orders]] for $xc$; the reasons of that entry and of [[grp.sylow.existence]] in `assumes` now name Exercise 13; and the exercise and the section on techniques now tag [[tech.compute-order-as-lcm]] for $xc$.
10. Round 1, objection 16, and the paragraph on the script, *nit.* The script's check that in each of the five groups every generating pair $a$, $b$ with $a$ of order $6$ and $b$ inverting $a$ has $b^2 \in \lbrace e, a^3 \rbrace$ is vacuous in $C_{12}$ and $C_6 \times C_2$ (in an abelian group $b$ inverts $a$ only if $a = a^{-1}$, which fails for $a$ of order $6$) and in $A_4$ (no element of order $6$); it has content only in $D_6$ and $\mathrm{Dic}_3$. *Fixed in the record and the script only:* the record of round 1 is left as it was; the paragraph below now says this, and the script asserts that the number of such pairs is $0$ in $C_{12}$, $C_6 \times C_2$ and $A_4$ and positive in $D_6$ and $\mathrm{Dic}_3$. No unit changes, since [[grp.classification.pair-d6-and-dic3]] is not marked `script`.

**Script.** `checks/five_groups_order_12.py` builds the five groups as permutation groups (in $S_7$, $S_4$ and $S_6$), the groups $S_3 \times C_2$ and $S_3 \times C_4$ as pairs, $D_4$ and $Q_8$ as permutation groups, the matrices of the opening pair exactly in sympy, and the groups given by presentations by coset enumeration in sympy. It asserts:

- for the opening pair: the relations in both cases, the twelve matrices and their closure, the orders of all elements, $(a^i b)^2 = b^2$ in both groups, seven involutions against one, and five against one for $D_4$ and $Q_8$; and, as instances only of the general claim of the answer, that $b^2 \in \lbrace e, a^3 \rbrace$ for every generating pair of the kind in each of the five groups, a check that is vacuous in $C_{12}$, $C_6 \times C_2$ and $A_4$, which have no such pair, and has content only in $D_6$ and $\mathrm{Dic}_3$;
- for [[grp.classification.dic3-two-presentations]]: that both presentations define groups of order $12$; that in a copy of order $12$ the substitutions satisfy the relations and compose to the identity on generators; that the twelve normal forms are different in both presentations; the single involution and the centre; the model $M$ in $S_3 \times C_4$, its generators and their relations; and, for Proof B, the residues $2i + 3q$ modulo $6$ and that the images $a^{2i} b^j$ are the twelve products;
- for [[grp.classification.order-12-five-distinct]] and its two proofs: the order statistics of the five groups, that no two are isomorphic (by a search for isomorphisms), and the three yes-or-no answers;
- for the examples: the order of every member of the twist family for $t = 0, \dots, 5$ and its isomorphism type; every entry of the table of the five groups, the subgroups of orders $4$ and $6$ of $D_6$ exactly, and the identifications by the Chinese remainder theorem; the elements $\rho$ and $\sigma$ in $S_3 \times C_2$; the orders, all eight subgroups, the normal ones, the conjugation of the subgroups of order $4$ and the quotient by the centre of $\mathrm{Dic}_3$; and the presentation of $A_4$;
- for the false statements: the three witnesses to the statement on inverted cyclic subgroups, and, as instances only of the claim for odd $n$, that in $D_3$, $D_5$, $C_6$ and $C_{10}$ every element inverting an element of order $n$ from outside its cyclic subgroup is an involution; $S_3 \times C_2 \cong D_6$; that the relations $x^4 = y^3 = e$, $y x y^{-1} = x^3$ define a cyclic group of order $6$; and the quotients by the centre of $D_6$, $\mathrm{Dic}_3$, $D_4$ and $Q_8$ with the orders in the cosets of $s$ and of $b$;
- the answers to Exercises 1, 3, 4, 5, 6, 9, 10, 11, 12 and 14, including the conjugacy classes of Exercise 5, the argument of Exercise 6 that no $3$-cycle commutes with a product of two disjoint transpositions, the two failed guesses of Exercise 11 and, for Exercise 12, that $S_6$ has no elements $x$ of order $3$ and $y$ of order $4$ with $y x y^{-1} = x^2$.

The units marked `script` are the two theorems, the two proofs of distinctness, the four examples, three of the false statements ([[grp.classification.false-s3-times-c2-is-new]], [[grp.classification.false-twist-4-3]] and [[grp.classification.false-quotient-by-centre-separates]]), and Exercises 1, 3, 4, 6, 9, 10, 11 and 12. The other units are marked `attacked` only. Exercises 5 and 14 lost the mark in round 2 (objection 3): the script asserts every concrete answer of both, but their solutions prove general facts by arguments of their own. The script also checks instances only, which do not earn the mark: the general claim of the opening pair (vacuously in three of the five groups), the claim for odd $n$ in [[grp.classification.false-inverted-cyclic-is-dihedral]], the reason given in Exercise 8 for rejecting line W, Exercise 13 for the five groups of the lesson, and Exercise 15 for $n = 2, \dots, 8$ (the splitting for $n \le 6$). The proofs of [[grp.classification.dic3-two-presentations]] are arguments, and the script checks their conclusions and some of their steps, not every step.
