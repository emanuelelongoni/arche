---
id: lesson.grp.classification.list-up-to-15
title: The groups of order at most 15, and recognising a group from partial data
cluster: grp.classification
state: draft
assumes:
  - id: grp.classification.order-up-to-7
    reason: The proof of the full list takes orders 1 to 7 from it.
  - id: grp.classification.order-8
    reason: The proof of the full list takes order 8 from it; the opening pair, Exercise 1(b), the table fragment of Exercise 3 and the automorphism groups of Exercises 7(b) and 8 eliminate among its five groups, and the explore exercise on order 16 takes the five groups as factors of C_2 x G.
  - id: grp.classification.order-2p
    reason: The proof of the full list takes orders 10 and 14 from it.
  - id: grp.classification.order-12
    reason: The proof of the full list takes order 12 from it; every identification of a group of order 12 in the examples and exercises eliminates among its five groups.
  - id: grp.pgroups.order-p-squared
    reason: Order 9 in the proof of the full list, through the example of order 9, starts from the fact that a group of order 9 is abelian; Exercise 14 uses it at orders 4 and 9.
  - id: grp.sylow.order-pq
    reason: Order 15 in the proof of the full list, and Exercise 14, use that a group of order 15 is cyclic.
  - id: grp.cosets.lagrange
    reason: The proof of the full list shows that a group of prime order is cyclic; the lemma on abelian groups turns a subgroup of solutions of x^d = e into a divisor of the order.
  - id: grp.classification.standard-invariants
    reason: Every distinctness argument uses that the order statistics, the class equation and the number of squares are isomorphism invariants.
  - id: grp.foundations.subgroup
    reason: The proof of the lemma on abelian groups checks the subgroup test for the solutions of x^d = e.
  - id: grp.sylow.counting
    reason: The solution of Exercise 14 shows that a group of order 15 has one subgroup of order 3 and one of order 5.
  - id: grp.foundations.order-of-element
    reason: The definition of the order statistics uses that x^d = e exactly when the order of x divides d.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The table counts the elements of each order in a cyclic group as phi(d), from its unique subgroup of each order.
  - id: grp.products.direct-product
    reason: The table computes element orders in direct products componentwise, as least common multiples; Exercise 15 does the same at order 16.
  - id: grp.actions.class-equation
    reason: The table, the examples that recognise a group from its class equation, the false statements on class equations and on order statistics with class equations together, and Exercises 5 and 16 all use the class equation.
  - id: grp.free.presentation
    reason: The example on presentations, Exercise 6 and the false statement on relations work with groups given by generators and relations.
  - id: grp.free.von-dyck
    reason: Recognising a group from a presentation, in the example on presentations and in Exercise 6, maps the presented group onto a candidate; Exercise 8 builds the automorphisms of D_4 from the presentation of D_4; the false statement on relations maps one presented group onto every dihedral group.
  - id: grp.free.metacyclic-by-generators
    reason: The false statement on order 16 uses that a^4 = b^4 = e, b a b^-1 = a^-1 defines a group of order 16.
  - id: grp.sylow.normal-iff-unique
    reason: The example that recognises A_4 from its order statistics, Exercise 12 and Exercise 13(b) use that a Sylow subgroup is normal exactly when it is the only one.
  - id: grp.cosets.index-two-normal
    reason: The solutions of Exercises 13 and 15(d) use that a subgroup of index 2 is normal and so contains every square.
  - id: grp.homs.inner-automorphisms
    reason: Exercises 7 and 8 identify Inn(Q_8), Inn(D_6) and Inn(S_3) as quotients by the centre.
  - id: grp.homs.aut-of-cyclic
    reason: Exercise 7 identifies Aut(C_15) with the units modulo 15.
  - id: grp.products.internal-direct-product
    reason: Exercise 13 decides which groups on the list are internal direct products; Exercise 14 writes a group of order 15 as the direct product of its subgroups of orders 5 and 3.
  - id: grp.abelian.converse-of-lagrange
    reason: Exercise 9(c) uses that a finite abelian group has a subgroup of every order dividing its order.
  - id: grp.zoo.q8
    reason: The order statistics and class equation of Q_8 in the table, and Q_8 inside C_2 x Q_8 at order 16.
  - id: grp.zoo.a4
    reason: The order statistics and class equation of A_4 in the table and in the examples.
  - id: grp.zoo.dic3
    reason: The order statistics and class equation of Dic_3 in the table.
  - id: grp.zoo.dn
    reason: The rotations and reflections of D_n, used for D_3 to D_7 in the table and in the examples on presentations.
  - id: grp.classification.eg-a4-not-d6
    reason: The lower bound for the presentation of A_4 in the example on presentations, and Exercise 9(c), use that A_4 has no subgroup of order 6.
  - id: grp.classification.eg-order-9
    reason: The proof of the full list takes order 9 from it.
  - id: grp.classification.eg-order-15
    reason: The proof of the full list takes order 15 from it.
  - id: grp.classification.false-order-statistics-complete
    reason: The sharpness of the theorem on order statistics, and the answer of the opening pair, rest on its witness at order 16.
  - id: grp.abelian.finite-structure
    reason: The solution of Exercise 2 checks the number of abelian groups of each order against the structure theorem.
  - id: grp.pgroups.unique-subgroup-of-order-p
    reason: The answer of the opening pair uses that a 2-group with one element of order 2 is cyclic or generalised quaternion.
  - id: grp.zoo.dicn
    reason: The answer of the opening pair names the generalised quaternion group of order 16.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 15(d) counts subgroups of index 2 through the subgroups of a quotient.
techniques:
  - tech.separate-existence-completeness-distinctness
  - tech.distinguish-by-an-invariant
  - tech.count-elements-by-order
  - tech.eliminate-from-a-complete-list
  - tech.rewrite-to-a-normal-form
  - tech.define-on-generators-and-check-relations
  - tech.build-normal-subgroups-from-classes
  - tech.tabulate-and-guess
  - tech.search-the-small-groups-first
  - tech.lift-from-a-quotient
connections:
  - from: grp.classification.order-up-to-15
    rel: uses
    to: grp.classification.order-12
    reason: The completeness half of the full list is assembled order by order, and order 12 is the one order whose groups need a lesson of their own.
  - from: grp.classification.order-statistics-complete-up-to-15
    rel: contrasts-with
    to: grp.classification.false-order-statistics-complete
    reason: The order statistics are complete on groups of each order up to 15; the false statement has its witness at order 16, so the theorem is sharp.
  - from: grp.classification.solutions-of-x-to-the-d-in-abelian
    rel: same-idea-as
    to: grp.foundations.cyclic-by-counting
    reason: Both read structure from the number of solutions of x^d = e; there a bound on that number forces a cyclic group, here the solutions in an abelian group form a subgroup, so their number divides the order.
  - from: grp.classification.eg-recognise-from-presentation
    rel: uses
    to: grp.free.von-dyck
    reason: The lower bound on the order of each presented group comes from a homomorphism onto a known group, defined on generators by von Dyck's theorem.
  - from: grp.classification.false-class-equation-complete
    rel: contrasts-with
    to: grp.classification.order-statistics-complete-up-to-15
    reason: At orders 4, 8, 9 and 12 the class equation fails to separate groups that the order statistics separate.
checks:
  scripts: [checks/list_up_to_15.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 (2026-12-05) read the whole lesson, 15 objections; round 2 (2026-12-05) the 16 units changed in round 1 or with an error or gap objection, with the front matter, Connections and the Check record, 8 objections"}
---

# The groups of order at most 15, and recognising a group from partial data

The lessons before this one classified the groups of each order up to $15$ one order at a time. This lesson puts the results together into one list of $28$ groups, finds a single invariant that tells all of them apart, and then turns the list round: given a few facts about an unknown group of order at most $15$, which group is it?

Notation. $D_n$ is the dihedral group of order $2n$, written $\langle r, s \rangle$ with $r^n = s^2 = e$ and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]); $S_3 = D_3$. $Q_8$ is written $\langle a, b \rangle$ with $a^4 = e$, $b^2 = a^2$, $b a b^{-1} = a^{-1}$, and $\mathrm{Dic}_3$ is written $\langle a, b \rangle$ with $a^6 = e$, $b^2 = a^3$, $b a b^{-1} = a^{-1}$ ([[grp.zoo.q8]], [[grp.zoo.dic3]]). $V_4 = C_2 \times C_2$ and $C_2^3 = C_2 \times C_2 \times C_2$.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-two-identifications check=attacked -->
**Two unknown groups, each named from one fact.**

*Case 1.* A group $G$ of order $8$ is not cyclic and has exactly one element of order $2$. The groups of order $8$ are $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$ ([[grp.classification.order-8]]). Count the elements of order $2$ in each: $C_8$ has $1$ (the element $4$ of $\mathbb{Z}/8$); $C_4 \times C_2$ has $3$ (the non-identity elements of $\lbrace 0, 2 \rbrace \times \lbrace 0, 1 \rbrace$); $C_2^3$ has $7$; $D_4$ has $5$ ($r^2$ and the four reflections); $Q_8$ has $1$ ($a^2$). Two groups have exactly one, and of those only $Q_8$ is not cyclic. So $G \cong Q_8$.

*Case 2.* A group $G$ of order $12$ has class equation $12 = 1 + 3 + 4 + 4$. The groups of order $12$ are $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and $\mathrm{Dic}_3$ ([[grp.classification.order-12]]). The two abelian ones have twelve classes of size $1$. In $D_6$ the element $r^3$ commutes with $r$ and with $s$ (since $s r^3 s^{-1} = r^{-3} = r^3$), and in $\mathrm{Dic}_3$ the element $a^3 = b^2$ commutes with $a$ and with $b$; so each has at least two classes of size $1$. The class equation $1 + 3 + 4 + 4$ has only one. In $A_4$ the three double transpositions form one class and the eight $3$-cycles form two classes of four ([[grp.zoo.a4]]), which is $1 + 3 + 4 + 4$. So $G \cong A_4$.

**Prompt.** Each identification used one fact about $G$. What else did it need? Could the fact of Case 1 have named the group if $G$ had been of order $16$?

<details>
<summary>What the two cases share</summary>

Neither identification built anything inside $G$. Each needed two things besides the fact given: a complete list of the groups of that order, and the value of the fact on every group of the list. The fact then rules out all candidates but one, and completeness of the list says that $G$ must be the one left. Without completeness the argument proves nothing: a group missing from the list could share the fact.

The second need is as real as the first. The fact "not cyclic, one element of order $2$" picks out one group of order $8$ only because it happens to separate $Q_8$ from the rest.

At order $16$ the fact of Case 1 still names a group, but not by this route. A group of order $16$ is a $2$-group, and a $2$-group with only one element of order $2$, that is with only one subgroup of order $2$, is cyclic or generalised quaternion ([[grp.pgroups.unique-subgroup-of-order-p]]). So a non-cyclic group of order $16$ with one element of order $2$ is the generalised quaternion group $Q_{16}$ ([[grp.zoo.dicn]]), whose order statistics are $2{:}1,\ 4{:}10,\ 8{:}4$. That identification comes from a theorem about $p$-groups, not from running through a list. Other facts of the same kind fail at order $16$: "three elements of order $2$ and twelve of order $4$" holds in $C_4 \times C_4$ and in $C_2 \times Q_8$, which are not isomorphic ([[grp.classification.false-order-statistics-complete]]), and in a third group, $C_4 \rtimes C_4$ ([[grp.classification.false-statistics-and-class-equation-complete]]). So counts of elements by order do not always name a group of order $16$. This lesson shows that up to order $15$ they always do.

</details>

## Statements

<!-- unit: kind=definition id=grp.classification.order-statistics check=attacked,script -->
**Definition (order statistics).** Let $G$ be a finite group. Its *order statistics* are the values of the function that sends each positive integer $d$ to the number of elements of $G$ of order exactly $d$. We write them as a list of pairs $d{:}c$, meaning $c$ elements of order $d$, leaving out the identity and every $d$ with $c = 0$. For example $D_4$ has order statistics $2{:}5,\ 4{:}2$.

For each $d \ge 1$ write $s_d(G)$ for the number of solutions of $x^d = e$ in $G$. Since $x^d = e$ exactly when the order of $x$ divides $d$ ([[grp.foundations.order-of-element]]), $s_d(G)$ is the sum, over the divisors $k$ of $d$, of the number of elements of order $k$; the divisor $k = 1$ contributes the identity, which the written list leaves out. For example $s_2(D_4) = 1 + 5 = 6$. So the numbers $s_d(G)$ are determined by the order statistics; conversely the order statistics are recovered from the $s_d(G)$ by Möbius inversion, which this lesson does not need.

The number of groups of order $n$, counted up to isomorphism, is written $\operatorname{gnu}(n)$. So $\operatorname{gnu}(4) = 2$ and $\operatorname{gnu}(8) = 5$.

The order statistics are an isomorphism invariant ([[grp.classification.standard-invariants]]).

<!-- unit: kind=theorem id=grp.classification.order-up-to-15 check=attacked -->
**Theorem (the groups of order at most 15).** Up to isomorphism there are exactly $28$ groups of order at most $15$. They are:

| Order | $\operatorname{gnu}$ | Groups |
|---|---|---|
| $1$ | $1$ | the trivial group |
| $2, 3, 5, 7, 11, 13$ | $1$ each | $C_2, C_3, C_5, C_7, C_{11}, C_{13}$ |
| $4$ | $2$ | $C_4$, $V_4$ |
| $6$ | $2$ | $C_6$, $S_3$ |
| $8$ | $5$ | $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$, $Q_8$ |
| $9$ | $2$ | $C_9$, $C_3 \times C_3$ |
| $10$ | $2$ | $C_{10}$, $D_5$ |
| $12$ | $5$ | $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$, $\mathrm{Dic}_3$ |
| $14$ | $2$ | $C_{14}$, $D_7$ |
| $15$ | $1$ | $C_{15}$ |

Every group of order at most $15$ is isomorphic to one group of the list, and no two groups of the list are isomorphic. Read by order, $\operatorname{gnu}(1), \dots, \operatorname{gnu}(15)$ are $1, 1, 1, 2, 1, 2, 1, 5, 2, 2, 1, 5, 1, 2, 1$.

<!-- unit: kind=theorem id=grp.classification.solutions-of-x-to-the-d-in-abelian check=attacked -->
**Lemma (solutions of $x^d = e$ in an abelian group).** Let $G$ be a finite abelian group and $d \ge 1$. The solutions of $x^d = e$ form a subgroup of $G$. Consequently $s_d(G)$ divides $|G|$ for every $d$.

The hypothesis that $G$ is abelian is needed: in $S_3$ the solutions of $x^2 = e$ are $e$ and the three transpositions, four elements, and $4$ does not divide $6$.

<!-- unit: kind=theorem id=grp.classification.order-statistics-complete-up-to-15 check=attacked -->
**Theorem (the order statistics separate the groups of order at most 15).**

1. Any two different groups of the list in [[grp.classification.order-up-to-15]] that have the same order have different order statistics.
2. Consequently, two groups of order at most $15$ with the same order statistics are isomorphic.

Part 1 is a statement about $28$ named groups, and it is what the distinctness half of the full list rests on. Part 2 follows from part 1 together with the completeness half of the list. The bound $15$ is sharp: at order $16$ the groups $C_4 \times C_4$ and $C_2 \times Q_8$ have the same order statistics and are not isomorphic ([[grp.classification.false-order-statistics-complete]]).

## Proofs

<!-- unit: kind=proof id=grp.classification.order-up-to-15.proof-assemble of=grp.classification.order-up-to-15 check=attacked -->
**Proof of the full list: assemble the orders.**

*Idea.* A classification is three claims: the groups listed exist, every group is isomorphic to one of them, and no two of them are isomorphic. The first two have been proved order by order in earlier lessons; the third is part 1 of [[grp.classification.order-statistics-complete-up-to-15]].

*Existence.* Each listed group is given by a concrete model with the stated number of elements: $\mathbb{Z}/n$ for $C_n$, pairs for the direct products, the symmetries of a regular $n$-gon for $D_n$, the even permutations of four points for $A_4$, and the models of $Q_8$ and $\mathrm{Dic}_3$ in [[grp.zoo.q8]] and [[grp.zoo.dic3]]. The table in [[grp.classification.eg-table-up-to-15]] records the data of each, computed from these models.

*Completeness.* Let $G$ have order $n \le 15$.

- $n = 1$: $G$ is trivial.
- $n$ prime, that is $n \in \lbrace 2, 3, 5, 7, 11, 13 \rbrace$: take $g \ne e$. The order of $\langle g \rangle$ divides $n$ by Lagrange's theorem ([[grp.cosets.lagrange]]) and is more than $1$, so it is $n$, and $G = \langle g \rangle \cong C_n$.
- $n = 4$ or $6$: [[grp.classification.order-up-to-7]] gives $C_4$ or $V_4$, and $C_6$ or $S_3$.
- $n = 8$: [[grp.classification.order-8]] gives the five groups listed.
- $n = 9$: $G$ is abelian ([[grp.pgroups.order-p-squared]]) and is $C_9$ or $C_3 \times C_3$ by [[grp.classification.eg-order-9]].
- $n = 10$ or $14$: $n = 2p$ with $p = 5$ or $7$, and [[grp.classification.order-2p]] gives $C_{2p}$ or $D_p$.
- $n = 12$: [[grp.classification.order-12]] gives the five groups listed.
- $n = 15$: $G$ is cyclic, by [[grp.classification.eg-order-15]] (or by [[grp.sylow.order-pq]], since $3$ does not divide $5 - 1$).

*Distinctness.* Two groups of different orders are not isomorphic, since an isomorphism is a bijection. Two different groups of the list of the same order have different order statistics by part 1 of [[grp.classification.order-statistics-complete-up-to-15]], whose proofs of part 1 below use only the listed groups and not this theorem; the order statistics are an isomorphism invariant, so the two groups are not isomorphic.

*Count.* Adding the column $\operatorname{gnu}$ gives $1 + 6 + 2 + 2 + 5 + 2 + 2 + 5 + 2 + 1 = 28$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.classification.order-up-to-7]], [[grp.classification.order-8]], [[grp.pgroups.order-p-squared]], [[grp.classification.eg-order-9]], [[grp.classification.order-2p]], [[grp.classification.order-12]], [[grp.classification.eg-order-15]], [[grp.sylow.order-pq]], [[grp.classification.order-statistics-complete-up-to-15]] (part 1), [[grp.classification.standard-invariants]].
*Packaging.* Direct: three claims, the second split into cases by the order.

This proof has one idea, assembly. Its only new content is the distinctness half, which carries two proofs below.

<!-- unit: kind=proof id=grp.classification.solutions-of-x-to-the-d-in-abelian.proof-subgroup-test of=grp.classification.solutions-of-x-to-the-d-in-abelian check=attacked -->
**Proof of the lemma.**

*Idea.* In an abelian group, $d$-th powers respect products, so the solutions of $x^d = e$ are closed under multiplication.

Let $S = \lbrace x \in G : x^d = e \rbrace$. First, $e^d = e$, so $e \in S$. Next let $x, y \in S$. Because $G$ is abelian, the factors of $(xy)^d = xy\,xy \cdots xy$ can be rearranged into $x^d y^d$, so $(xy)^d = x^d y^d = e$ and $xy \in S$. Last, if $x \in S$ then $(x^{-1})^d = (x^d)^{-1} = e$, so $x^{-1} \in S$. By the subgroup test ([[grp.foundations.subgroup]]), $S$ is a subgroup, and by Lagrange's theorem ([[grp.cosets.lagrange]]) its order $s_d(G)$ divides $|G|$. $\blacksquare$

Put another way, $S$ is the kernel of the homomorphism $x \mapsto x^d$ of the abelian group $G$ to itself; that is the same argument in other words.

*Uses.* [[grp.foundations.subgroup]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.classification.order-statistics-complete-up-to-15.proof-compare-rows of=grp.classification.order-statistics-complete-up-to-15 check=attacked,script -->
**Proof A of the theorem: compare the rows of the table.**

*Idea.* Compute the order statistics of all $28$ groups once, and for each order with more than one group, point to an entry where the rows differ.

The order statistics of every group of the list are computed, with reasons, in [[grp.classification.eg-table-up-to-15]]. Only the orders $4, 6, 8, 9, 10, 12, 14$ have more than one group. For each, here is a count that differs.

- *Order 4.* $C_4$ has elements of order $4$; $V_4$ has none.
- *Order 6.* $C_6$ has elements of order $6$; $S_3$ has none.
- *Order 8.* The numbers of elements of order $2$ are $1, 3, 7, 5, 1$ for $C_8, C_4 \times C_2, C_2^3, D_4, Q_8$. This separates every pair except $C_8$ and $Q_8$, and $C_8$ has elements of order $8$ while $Q_8$ has none.
- *Order 9.* $C_9$ has elements of order $9$; $C_3 \times C_3$ has none.
- *Order 10.* $C_{10}$ has elements of order $10$; $D_5$ has none.
- *Order 12.* The numbers of elements of order $2$ are $1, 3, 3, 7, 1$ for $C_{12}, C_6 \times C_2, A_4, D_6, \mathrm{Dic}_3$. The pair $C_{12}$, $\mathrm{Dic}_3$ is separated by elements of order $12$ ($4$ against $0$), and the pair $C_6 \times C_2$, $A_4$ by elements of order $6$ ($6$ against $0$).
- *Order 14.* $C_{14}$ has elements of order $14$; $D_7$ has none.

That proves part 1. For part 2, let $G$ and $H$ have order $n \le 15$ and the same order statistics. By [[grp.classification.order-up-to-15]], $G \cong G'$ and $H \cong H'$ for groups $G'$ and $H'$ of the list, both of order $n$. Isomorphic groups have the same order statistics, so $G'$ and $H'$ have the same order statistics, and by part 1 they are the same group of the list. Hence $G \cong H$. $\blacksquare$

Read the comparisons again: every one uses only two numbers from a row, the number of elements of order $2$ and the largest order of an element. So those two numbers alone already separate the groups of each order up to $15$.

*Uses.* [[grp.classification.eg-table-up-to-15]], [[grp.classification.order-up-to-15]] (completeness, for part 2), [[grp.classification.standard-invariants]].
*Packaging.* Direct: a finite check, order by order.

<!-- unit: kind=proof id=grp.classification.order-statistics-complete-up-to-15.proof-abelian-subgroup-test of=grp.classification.order-statistics-complete-up-to-15 check=attacked,script -->
**Proof B of part 1: separate the abelian groups from the others first.**

*Idea.* In an abelian group every $s_d$ divides the order. Almost every non-abelian group of the list has some $s_d$ that does not, so its order statistics cannot be those of an abelian group. What is left is a comparison of abelian groups with abelian groups and of non-abelian groups with non-abelian groups, and there are few of each.

*Non-abelian against abelian.* By [[grp.classification.solutions-of-x-to-the-d-in-abelian]], if $H$ is abelian then $s_d(H)$ divides $|H|$ for every $d$. The numbers $s_d$ are determined by the order statistics, so a group $G$ with some $s_d(G)$ not dividing $|G|$ has order statistics different from those of every abelian group of its order. For seven of the eight non-abelian groups of the list there is such a $d$:

| Group | Order | $d$ | $s_d$ | Solutions of $x^d = e$ |
|---|---|---|---|---|
| $S_3$ | $6$ | $2$ | $4$ | $e$ and the three transpositions |
| $D_4$ | $8$ | $2$ | $6$ | $e$, $r^2$ and four reflections |
| $D_5$ | $10$ | $2$ | $6$ | $e$ and five reflections |
| $D_6$ | $12$ | $2$ | $8$ | $e$, $r^3$ and six reflections |
| $D_7$ | $14$ | $2$ | $8$ | $e$ and seven reflections |
| $A_4$ | $12$ | $3$ | $9$ | $e$ and the eight $3$-cycles |
| $\mathrm{Dic}_3$ | $12$ | $4$ | $8$ | $e$, $a^3$ and the six elements $a^i b$ |

The eighth is $Q_8$, whose values $s_1, s_2, s_4 = 1, 2, 8$ all divide $8$ (and $s_d$ is one of these for every $d$). Treat it directly. An abelian group of order $8$ with $s_2 = 2$, that is with one element of order $2$, is $C_8$: of the three abelian groups of order $8$, $C_8$, $C_4 \times C_2$ and $C_2^3$ have $s_2 = 2, 4, 8$. But $s_4(C_8) = 4$ while $s_4(Q_8) = 8$.

*Abelian against abelian.* The orders with two or more abelian groups on the list are $4, 8, 9, 12$, and in each the largest order of an element differs: $4$ and $2$ for $C_4, V_4$; $8, 4, 2$ for $C_8, C_4 \times C_2, C_2^3$; $9$ and $3$ for $C_9, C_3 \times C_3$; $12$ and $6$ for $C_{12}, C_6 \times C_2$. The largest order of an element is read off the order statistics.

*Non-abelian against non-abelian.* Only orders $8$ and $12$ have two or more non-abelian groups. At order $8$, $D_4$ has five elements of order $2$ and $Q_8$ has one. At order $12$, $A_4$, $D_6$, $\mathrm{Dic}_3$ have three, seven and one.

Every pair of different groups of one order falls under one of the three headings, so part 1 is proved. Part 2 follows from part 1 as in Proof A. $\blacksquare$

*Uses.* [[grp.classification.solutions-of-x-to-the-d-in-abelian]], [[grp.classification.eg-table-up-to-15]] (the values of $s_d$ and the counts of elements of order $2$), [[grp.classification.standard-invariants]].
*Packaging.* Direct, by cases on whether each of the two groups is abelian.

**Comparing the two proofs.** Proof A is a finite check: it reads the table and says nothing about why the check succeeds or where it will stop succeeding. Proof B uses the same table, but it puts a reason in front: an abelian group has subgroups where a non-abelian group may have only subsets, and counting shows the difference. That reason also shows where to look for the first failure. A non-abelian group whose numbers $s_d$ all divide its order passes the divisibility test, and then it is compared with abelian groups only through finer counts. $Q_8$ is such a group, and it survives here only because $C_8$ is the one abelian group of order $8$ with a single involution. At order $16$ the group $C_2 \times Q_8$ also passes the test, since its values $s_1, s_2, s_4 = 1, 4, 16$ all divide $16$, and this time an abelian group, $C_4 \times C_4$, has the same order statistics. So Proof B points straight at the witness of [[grp.classification.false-order-statistics-complete]], and Proof A does not. Neither proof generalises as it stands; Proof B's first step, the divisibility of each $s_d$ by the order, is the part that holds for every finite abelian group.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-table-up-to-15 check=attacked,script -->
**Example (one table for all 28 groups).** The table gives, for each group of order at most $15$, its order statistics, the order of its centre and its class equation. For an abelian group of order $n$ the centre is the whole group and the class equation is $n = 1 + 1 + \cdots + 1$; the column says "abelian".

| Order | Group | Order statistics | $\lvert Z \rvert$ | Class equation |
|---|---|---|---|---|
| $1$ | trivial | (none) | $1$ | $1$ |
| $p$ | $C_p$, $p = 2, 3, 5, 7, 11, 13$ | $p{:}(p-1)$ | $p$ | abelian |
| $4$ | $C_4$ | $2{:}1,\ 4{:}2$ | $4$ | abelian |
| $4$ | $V_4$ | $2{:}3$ | $4$ | abelian |
| $6$ | $C_6$ | $2{:}1,\ 3{:}2,\ 6{:}2$ | $6$ | abelian |
| $6$ | $S_3$ | $2{:}3,\ 3{:}2$ | $1$ | $1 + 2 + 3$ |
| $8$ | $C_8$ | $2{:}1,\ 4{:}2,\ 8{:}4$ | $8$ | abelian |
| $8$ | $C_4 \times C_2$ | $2{:}3,\ 4{:}4$ | $8$ | abelian |
| $8$ | $C_2^3$ | $2{:}7$ | $8$ | abelian |
| $8$ | $D_4$ | $2{:}5,\ 4{:}2$ | $2$ | $1 + 1 + 2 + 2 + 2$ |
| $8$ | $Q_8$ | $2{:}1,\ 4{:}6$ | $2$ | $1 + 1 + 2 + 2 + 2$ |
| $9$ | $C_9$ | $3{:}2,\ 9{:}6$ | $9$ | abelian |
| $9$ | $C_3 \times C_3$ | $3{:}8$ | $9$ | abelian |
| $10$ | $C_{10}$ | $2{:}1,\ 5{:}4,\ 10{:}4$ | $10$ | abelian |
| $10$ | $D_5$ | $2{:}5,\ 5{:}4$ | $1$ | $1 + 2 + 2 + 5$ |
| $12$ | $C_{12}$ | $2{:}1,\ 3{:}2,\ 4{:}2,\ 6{:}2,\ 12{:}4$ | $12$ | abelian |
| $12$ | $C_6 \times C_2$ | $2{:}3,\ 3{:}2,\ 6{:}6$ | $12$ | abelian |
| $12$ | $A_4$ | $2{:}3,\ 3{:}8$ | $1$ | $1 + 3 + 4 + 4$ |
| $12$ | $D_6$ | $2{:}7,\ 3{:}2,\ 6{:}2$ | $2$ | $1 + 1 + 2 + 2 + 3 + 3$ |
| $12$ | $\mathrm{Dic}_3$ | $2{:}1,\ 3{:}2,\ 4{:}6,\ 6{:}2$ | $2$ | $1 + 1 + 2 + 2 + 3 + 3$ |
| $14$ | $C_{14}$ | $2{:}1,\ 7{:}6,\ 14{:}6$ | $14$ | abelian |
| $14$ | $D_7$ | $2{:}7,\ 7{:}6$ | $1$ | $1 + 2 + 2 + 2 + 7$ |
| $15$ | $C_{15}$ | $3{:}2,\ 5{:}4,\ 15{:}8$ | $15$ | abelian |

*How each row is computed.*

- *Cyclic groups.* $C_n$ has one subgroup of each order $d$ dividing $n$, and that subgroup is cyclic, so $C_n$ has exactly $\varphi(d)$ elements of order $d$, where $\varphi$ is Euler's function ([[grp.foundations.subgroups-of-cyclic]]). For example $C_{12}$ has $\varphi(2), \varphi(3), \varphi(4), \varphi(6), \varphi(12) = 1, 2, 2, 2, 4$.
- *Direct products.* The order of $(g, h)$ is the least common multiple of the orders of $g$ and $h$ ([[grp.products.direct-product]]). In $C_6 \times C_2$, written additively as $\mathbb{Z}/6 \times \mathbb{Z}/2$: the elements of order $2$ are $(3, 0)$, $(0, 1)$, $(3, 1)$; those of order $3$ are $(2, 0)$, $(4, 0)$; the remaining six have order $6$. $C_4 \times C_2$, $C_2^3$, $V_4$ and $C_3 \times C_3$ are done the same way.
- *Dihedral groups.* The rotations $r^k$ form a copy of $C_n$. Each of the $n$ reflections $r^k s$ has order $2$, because $(r^k s)^2 = r^k (s r^k s^{-1}) s^2 = r^k r^{-k} = e$. So $D_n$ has the order statistics of $C_n$ with $n$ more elements of order $2$.
- *$Q_8$ and $\mathrm{Dic}_3$.* Write $m = 2$ for $Q_8$ and $m = 3$ for $\mathrm{Dic}_3$, so that $a$ has order $2m$ and $b^2 = a^m$. The powers of $a$ form a copy of $C_{2m}$. Each of the $2m$ elements $a^i b$ has $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} a^m = a^m$, which has order $2$, so $a^i b$ has order $4$.
- *$A_4$.* Its elements are $e$, three double transpositions of order $2$ and eight $3$-cycles ([[grp.zoo.a4]]).

*How the class equations are computed.* For $D_n$: conjugation by a rotation fixes each rotation, and conjugation by a reflection sends $r^k$ to $r^{-k}$; so the class of $r^k$ is $\lbrace r^k, r^{-k} \rbrace$. For the reflections, $r (r^k s) r^{-1} = r^{k+2} s$ and $s (r^k s) s^{-1} = r^{-k} s$, with exponents read modulo $n$. Conjugating by $r$ again and again shows that $r^k s$ is conjugate to $r^j s$ whenever $j \equiv k + 2t \pmod n$ for some integer $t$; conjugating by $s$ replaces $k$ by $-k$. When $n$ is odd every residue $j$ has the form $k + 2t$ modulo $n$ (take $t$ with $2t \equiv j - k$, possible since $2$ is invertible modulo $n$), so all $n$ reflections are conjugate. When $n$ is even, the parity of an exponent does not depend on the representative chosen modulo $n$, and both moves keep it ($k + 2$ and $-k$ have the parity of $k$); every conjugation in $D_n$ is a composite of conjugations by $r$ and by $s$, since $r$ and $s$ generate, so $r^k s$ is conjugate to the $r^j s$ with $j - k$ even and to no other reflection. Hence for $n$ odd the classes are $\lbrace e \rbrace$, $(n-1)/2$ pairs of rotations, and all $n$ reflections; for $n$ even they are $\lbrace e \rbrace$, $\lbrace r^{n/2} \rbrace$, $(n-2)/2$ pairs of rotations, and two classes of $n/2$ reflections. The same computation, with $a$ in place of $r$ and $b$ in place of $s$, gives the classes of $Q_8$ and $\mathrm{Dic}_3$: $\lbrace e \rbrace$, $\lbrace a^m \rbrace$, the pairs $\lbrace a^i, a^{-i} \rbrace$, and the elements $a^i b$ split by the parity of $i$ into two classes of $m$. For $A_4$ see [[grp.zoo.a4]]. The order of the centre is the number of classes of size $1$ ([[grp.actions.class-equation]]).

*Presentations.* Each non-abelian group of the list has a presentation on two generators, and coset enumeration by the check script confirms the order of each:

$$\begin{aligned}
D_n &= \langle r, s \mid r^n = s^2 = e,\ s r s^{-1} = r^{-1} \rangle \quad (n = 3, 4, 5, 6, 7), \\
Q_8 &= \langle a, b \mid a^4 = e,\ b^2 = a^2,\ b a b^{-1} = a^{-1} \rangle , \\
\mathrm{Dic}_3 &= \langle a, b \mid a^6 = e,\ b^2 = a^3,\ b a b^{-1} = a^{-1} \rangle , \\
A_4 &= \langle x, y \mid x^2 = y^3 = (xy)^3 = e \rangle .
\end{aligned}$$

The last is proved by hand in [[grp.classification.eg-recognise-from-presentation]].

<!-- unit: kind=example id=grp.classification.eg-recognise-from-order-statistics check=attacked,script -->
**Example (a group of order 12 with eight elements of order 3).** Let $G$ have order $12$, three elements of order $2$ and eight of order $3$. With $e$ these account for all $1 + 3 + 8 = 12$ elements.

*Read off the table.* Among the five groups of order $12$ only $A_4$ has eight elements of order $3$; the others have two. So $G \cong A_4$. The datum "three elements of order $2$" was not needed, and alone it would not have been enough: $C_6 \times C_2$ shares it.

*Why eight elements of order $3$ decides it.* Each subgroup of order $3$ holds exactly two elements of order $3$, and two different subgroups of order $3$ share only $e$, since their intersection is a subgroup of each of order less than $3$ and dividing $3$. So eight elements of order $3$ make four subgroups of order $3$. These are the Sylow $3$-subgroups of $G$, since $12 = 3 \cdot 4$, and as there are four of them none is normal ([[grp.sylow.normal-iff-unique]]). In the other four groups of order $12$ the two elements of order $3$ make a single subgroup of order $3$, which is therefore normal. The question "is a subgroup of order $3$ normal?" separates $A_4$ from the rest, and the count of elements of order $3$ answers it.

<!-- unit: kind=example id=grp.classification.eg-recognise-from-class-equation check=attacked,script -->
**Example (two class equations).**

*$10 = 1 + 2 + 2 + 5$.* A group with this class equation has order $10$ and a centre of order $1$ (one class of size $1$), so it is not abelian. The groups of order $10$ are $C_{10}$ and $D_5$, and only $D_5$ is not abelian. So the group is $D_5$. The class equation of $D_5$ in the table agrees, as it must.

*$12 = 1 + 1 + 2 + 2 + 3 + 3$.* The group has order $12$ and a centre of order $2$. Among the groups of order $12$ the abelian ones have a centre of order $12$ and $A_4$ has a centre of order $1$; both $D_6$ and $\mathrm{Dic}_3$ have exactly this class equation (see the table). So the class equation leaves two candidates, and one more datum is needed. Look inside the two classes of size $3$. In $D_6$ they are the two classes of three reflections, all of order $2$. In $\mathrm{Dic}_3$ they are $\lbrace b, a^2 b, a^4 b \rbrace$ and $\lbrace ab, a^3 b, a^5 b \rbrace$, all of order $4$. So "what is the order of an element in a class of size $3$?" decides, and so does the number of elements of order $2$ ($7$ against $1$).

The class equation also limits the normal subgroups, since a normal subgroup is a union of classes containing $\lbrace e \rbrace$, with order dividing the order of the group. For $1 + 3 + 4 + 4$ the possible sums containing the $1$ are $1, 4, 5, 8, 9, 12$, and of these only $1, 4, 12$ divide $12$. So a group with that class equation has no normal subgroup of order $6$, hence no subgroup of index $2$; that alone rules out $C_{12}$, $C_6 \times C_2$, $D_6$ and $\mathrm{Dic}_3$, which all have one.

<!-- unit: kind=example id=grp.classification.eg-recognise-from-presentation check=attacked,script -->
**Example (naming a group given by a presentation).** The method has three steps: bound the order of the presented group from above by finding a normal form for its elements, or by finding a normal subgroup and counting; map it onto a known group by choosing images of the generators that satisfy the relations ([[grp.free.von-dyck]]); and compare orders.

*$P = \langle a, b \mid a^2 = b^2 = (ab)^5 = e \rangle$.* Put $c = ab$, so $c^5 = e$. Then

$$a c a^{-1} = a (ab) a^{-1} = b a^{-1} = b a = b^{-1} a^{-1} = (ab)^{-1} = c^{-1} ,$$

using $a^{-1} = a$ and $b^{-1} = b$. Since $b = a^{-1} c = a c$, the group $P$ is generated by $a$ and $c$. The rule $a c = c^{-1} a$ moves every $a$ in a word to the right past the powers of $c$, and $a^2 = e$, $c^5 = e$ then reduce every word to $c^i a^j$ with $0 \le i < 5$ and $0 \le j < 2$. So $|P| \le 10$.

For a lower bound, label the corners of a regular pentagon $0, 1, 2, 3, 4$ in order, let $\rho$ be the rotation $x \mapsto x + 1$ and $\sigma$ the reflection $x \mapsto -x$ (modulo $5$), which generate $D_5$. Send $a \mapsto \sigma$ and $b \mapsto \sigma \rho$. Both images are reflections, so they square to $e$, and their product $\sigma \sigma \rho = \rho$ has order $5$, so $(ab)^5 = e$ holds among the images. By von Dyck's theorem there is a homomorphism $P \to D_5$ with these values on $a$ and $b$, and its image contains $\sigma$ and $\rho$, hence all of $D_5$. So $|P| \ge 10$. Therefore $|P| = 10$, the homomorphism is a bijection, and $P \cong D_5$.

*$Q = \langle x, y \mid x^2 = y^3 = (xy)^3 = e \rangle$.* Put $v = y x y^{-1}$ and $w = y^{-1} x y = y^2 x y^{-2}$; both have order dividing $2$, as conjugates of $x$. Since $y^3 = e$,

$$xyxyxy = x \cdot (y x y^{-1}) \cdot (y^2 x y^{-2}) \cdot y^3 = x v w ,$$

so the relation $(xy)^3 = e$ says $x v w = e$, that is $w = (xv)^{-1} = v x$. Conjugation by $y$ sends $x \mapsto v$, $v \mapsto y^2 x y^{-2} = w$ and $w \mapsto y^3 x y^{-3} = x$. Apply it to $w = v x$: the left side becomes $x$ and the right side $w v$, so $x = w v = (v x) v$. Multiplying on the right by $v$ gives $x v = v x$. So $x$ and $v$ commute, and $K = \lbrace e, x, v, xv \rbrace$, which contains $w = xv$, is a subgroup with at most $4$ elements. Conjugation by $y$ permutes $x, v, w$, so it carries $K$ into $K$; conjugation by $x \in K$ does too. Hence $K$ is normal in $Q = \langle x, y \rangle$, every element of $Q$ is $k y^j$ with $k \in K$ and $0 \le j < 3$, and $|Q| \le 12$.

For a lower bound send $x \mapsto (1\,2)(3\,4)$ and $y \mapsto (1\,2\,3)$ in $A_4$. Then $x^2 = e$ and $y^3 = e$ hold, and the product, composed right to left, is $(1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$, of order $3$. So there is a homomorphism $Q \to A_4$ ([[grp.free.von-dyck]]). Its image contains an element of order $2$ and one of order $3$, so its order is divisible by $6$; $A_4$ has no subgroup of order $6$ ([[grp.classification.eg-a4-not-d6]]), so the image is all of $A_4$. Hence $|Q| \ge 12$, so $|Q| = 12$ and $Q \cong A_4$.

<!-- unit: kind=false-statement id=grp.classification.false-class-equation-complete check=attacked,script -->
**False: "two finite groups with the same class equation are isomorphic."**

*Why it is tempting.* The class equation records the centre, the number of conjugacy classes and the size of each, and it named $A_4$ and $D_5$ in the examples above.

*Witness.* $C_4$ and $V_4$: both are abelian of order $4$, with class equation $1 + 1 + 1 + 1$. Every abelian group of order $n$ has the class equation $1 + \cdots + 1$, so the class equation cannot tell abelian groups of one order apart. Among non-abelian groups, $D_4$ and $Q_8$ both have $1 + 1 + 2 + 2 + 2$, and $D_6$ and $\mathrm{Dic}_3$ both have $1 + 1 + 2 + 2 + 3 + 3$. In each pair the numbers of elements of order $2$ differ ($5$ against $1$, $7$ against $1$), so the groups are not isomorphic.

*Where the argument fails.* The class equation records how many elements each class has, but not the orders of those elements. Two groups can have classes of the same sizes filled with elements of different orders: in $D_6$ the classes of size $3$ are reflections, in $\mathrm{Dic}_3$ they are elements of order $4$.

<!-- unit: kind=false-statement id=grp.classification.false-statistics-and-class-equation-complete check=attacked,script -->
**False: "two finite groups with the same order statistics and the same class equation are isomorphic."**

*Why it is tempting.* Each of the two invariants fails alone, but the witnesses to the failure of one are separated by the other: $C_4 \times C_4$ and $C_2 \times Q_8$ have the same order statistics but one is abelian, and $D_4$ and $Q_8$ have the same class equation but different order statistics.

*Witness.* Order $16$. Let $M = \langle a, b \mid a^4 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$; since $(-1)^4 \equiv 1 \pmod 4$, this is a group of order $16$ whose elements are $a^i b^j$ with $0 \le i, j < 4$ ([[grp.free.metacyclic-by-generators]]). It is written $C_4 \rtimes C_4$. Compare it with $C_2 \times Q_8$.

- *Order statistics.* In $M$, $b a^i b^{-1} = a^{-i}$, so $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = b^2$, and likewise $(a^i b^3)^2 = b^6 = b^2$; these eight elements have order $4$. Also $b^2$ commutes with $a$ (conjugating twice inverts twice), so $(a^i b^2)^2 = a^{2i}$, and the powers $a^i$ have $(a^i)^2 = a^{2i}$. That leaves $a^2$, $b^2$, $a^2 b^2$ of order $2$ and $a, a^3, a b^2, a^3 b^2$ of order $4$. So $M$ has order statistics $2{:}3,\ 4{:}12$. In $C_2 \times Q_8$ an element $(c, q)$ has order $2$ exactly when $q = a^2$ or ($q = e$ and $c \ne e$): three elements; the other twelve have order $4$. The order statistics agree.
- *Class equation.* In $M$, $a^i b^j$ commutes with $a$ exactly when $j$ is even, and with $b$ exactly when $i$ is even; so the centre is $\lbrace a^i b^j : i, j \text{ even} \rbrace$, of order $4$. The centre of $C_2 \times Q_8$ is $C_2 \times \lbrace e, a^2 \rbrace$, also of order $4$. In either group, for $x$ outside the centre the centraliser $C(x)$ contains the centre and $x$, so its order is more than $4$, divides $16$, and is less than $16$ because $x$ is not central; it is $8$, and the class of $x$ has $16/8 = 2$ elements ([[grp.actions.class-equation]]). So both groups have class equation $1 + 1 + 1 + 1 + 2 + 2 + 2 + 2 + 2 + 2$.
- *Not isomorphic.* In $C_2 \times Q_8$ every square is $(e, e)$ or $(e, a^2)$: two squares. In $M$ the elements $e$, $a^2$, $b^2$ are three different squares. The number of squares is an isomorphism invariant, so $M \not\cong C_2 \times Q_8$.

*Where the argument fails.* Two invariants that each separate some pairs need not together separate all pairs. Neither records which element a given element squares to.

<!-- unit: kind=false-statement id=grp.classification.false-more-elements-more-groups check=attacked,script -->
**False: "the number of groups of order $n$ does not decrease as $n$ grows."**

*Why it is tempting.* A larger set seems to leave more room for different multiplications, and the first values $\operatorname{gnu}(1), \dots, \operatorname{gnu}(4) = 1, 1, 1, 2$ do not decrease.

*Witness.* $\operatorname{gnu}(4) = 2$ and $\operatorname{gnu}(5) = 1$, by [[grp.classification.order-up-to-15]]. The list has a drop at every prime from $5$ to $13$ ($4 \to 5$, $6 \to 7$, $10 \to 11$, $12 \to 13$), and also from $8$ to $9$ ($5$ groups, then $2$) and from $14$ to $15$ ($2$, then $1$).

*Where the argument fails.* The number of groups depends on how $n$ factorises, not on its size. A prime admits only the cyclic group, whatever its size; a number with a repeated prime factor or with a factor $p$ dividing $q - 1$ for another prime factor $q$ admits more.

<!-- unit: kind=false-statement id=grp.classification.false-relations-hold-so-isomorphic check=attacked -->
**False: "if a group $H$ is generated by elements that satisfy the relations of a presentation, then $H$ is isomorphic to the group that the presentation defines."**

*Why it is tempting.* In each example above, the candidate group was generated by elements satisfying the relations, and turned out to be the presented group.

*Witness.* $V_4$ is generated by two elements $u, v$ with $u^2 = v^2 = e$. Let $P = \langle a, b \mid a^2 = b^2 = e \rangle$. For every $n \ge 3$, the reflections $s$ and $s r$ of $D_n$ square to $e$, so $a \mapsto s$, $b \mapsto s r$ defines a homomorphism $P \to D_n$ ([[grp.free.von-dyck]]); its image contains $s$ and $s \cdot s r = r$, hence all of $D_n$. So $P$ has at least $2n$ elements for every $n$, and $P$ is infinite. It is not $V_4$.

*Where the argument fails.* Von Dyck's theorem gives a homomorphism from the presented group onto $H$, which is a lower bound on the order of the presented group and nothing more. The step that was done in every example and is missing here is the upper bound: the relations $a^2 = b^2 = e$ say nothing about the order of $ab$, so no normal form with finitely many shapes exists.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Name each group up to isomorphism.

(a) A group of order $10$ with five elements of order $2$.
(b) A group of order $8$ with five elements of order $2$.
(c) A group of order $12$ with exactly one element of order $2$ and no element of order $12$.
(d) A group of order $14$ whose centre is trivial.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_5$. (b) $D_4$. (c) $\mathrm{Dic}_3$. (d) $D_7$.

In each case the list of groups of that order is complete ([[grp.classification.order-up-to-15]]), so it is enough to find the one group of the list with the property.

(a) The groups of order $10$ are $C_{10}$, with one element of order $2$, and $D_5$, with five.
(b) The groups of order $8$ have $1, 3, 7, 5, 1$ elements of order $2$ ($C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$, $Q_8$). Only $D_4$ has five.
(c) The groups of order $12$ with one element of order $2$ are $C_{12}$ and $\mathrm{Dic}_3$, and $C_{12}$ has an element of order $12$.
(d) $C_{14}$ is abelian, so its centre is the whole group; $D_7$ has trivial centre, since its class equation $1 + 2 + 2 + 2 + 7$ has one class of size $1$.

**Techniques.** [[tech.eliminate-from-a-complete-list]]: each part computes one invariant on every group of a complete list and keeps the one that matches.

**Where else.** The opening pair [[grp.classification.pair-two-identifications]]; [[grp.classification.eg-recognise-from-class-equation]]; Exercise 3.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Of the $28$ groups of order at most $15$, how many are cyclic, how many are abelian, and how many are not abelian?

<details>
<summary>Solution</summary>

**Answer.** $15$ cyclic, $20$ abelian, $8$ not abelian.

There is exactly one cyclic group of each order $1, \dots, 15$, which makes $15$. The abelian groups that are not cyclic are $V_4$; $C_4 \times C_2$ and $C_2^3$; $C_3 \times C_3$; $C_6 \times C_2$: five more, so $20$ abelian. The remaining $28 - 20 = 8$ are $S_3$, $D_4$, $Q_8$, $D_5$, $A_4$, $D_6$, $\mathrm{Dic}_3$, $D_7$.

As a check, the abelian groups of each order agree with the structure theorem ([[grp.abelian.finite-structure]]): order $8$ has the three partitions $3$, $2 + 1$, $1 + 1 + 1$ of the exponent, giving $C_8$, $C_4 \times C_2$, $C_2^3$; order $12 = 2^2 \cdot 3$ has two, from the two abelian groups of order $4$.

**Techniques.** None from the registry. The answer is read off the statement of [[grp.classification.order-up-to-15]].

**Where else.** The census of [[grp.classification.eg-census-of-small-groups]], which counts much further.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** A group $G$ of order $8$ has elements named $e, a, b, c, d, f, \dots$, different letters naming different elements. A fragment of its multiplication table reads:

| $\cdot$ | $a$ | $b$ | $c$ |
|---|---|---|---|
| $a$ | $c$ | $d$ | |
| $b$ | $f$ | $c$ | |
| $c$ | | | $e$ |

Which group is $G$?

<details>
<summary>Solution</summary>

**Answer.** $Q_8$.

From the table, $a^2 = c$, $b^2 = c$, $c^2 = e$, $ab = d$ and $ba = f$. Since $c \ne e$, the element $a$ has $a^2 \ne e$ and $a^4 = c^2 = e$, so $a$ has order $4$; likewise $b$. Since $d \ne f$, $ab \ne ba$, so $G$ is not abelian. The non-abelian groups of order $8$ are $D_4$ and $Q_8$ ([[grp.classification.order-8]]). The elements of order $4$ in $D_4$ are $r$ and $r^3$, which commute, being powers of $r$. In $G$ the two elements $a$ and $b$ of order $4$ do not commute. So $G$ is not $D_4$, and $G \cong Q_8$. The fragment is consistent with $Q_8$: with $a, b$ as in the notation above, $a^2 = b^2$ has order $2$ and $ab \ne ba$.

**Techniques.** [[tech.eliminate-from-a-complete-list]]: the table gives two invariants (not abelian; two non-commuting elements of order $4$), and they leave one of the five groups.

**Where else.** Exercise 1; [[grp.classification.false-involutions-complete-on-order-8]], where one invariant was not enough at order $8$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.04 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 4.** Fill in the missing step of this argument that $\mathrm{Dic}_3$ and $A_4$ have order statistics different from those of every abelian group of order $12$.

> In an abelian group $H$ of order $12$, the solutions of $x^d = e$ form a subgroup, so their number $s_d(H)$ divides $12$ for every $d$. In $\mathrm{Dic}_3$, ______. In $A_4$ the solutions of $x^3 = e$ are $e$ and the eight $3$-cycles, so $s_3(A_4) = 9$, which does not divide $12$. Since the numbers $s_d$ are determined by the order statistics, neither group has the order statistics of an abelian group.

<details>
<summary>Solution</summary>

**Answer.** "the solutions of $x^4 = e$ are $e$, $a^3$ and the six elements $a^i b$, so $s_4(\mathrm{Dic}_3) = 8$, which does not divide $12$."

The elements of $\mathrm{Dic}_3$ have orders $1$ ($e$), $2$ ($a^3$), $3$ ($a^2, a^4$), $6$ ($a, a^5$) and $4$ (the six $a^i b$, each with square $a^3$). The orders dividing $4$ are $1, 2, 4$, which gives $1 + 1 + 6 = 8$. No smaller $d$ works: $s_2 = 2$ and $s_3 = 3$ both divide $12$.

*Marking.* Accept any $d$ with $4 \mid d$ and $3 \nmid d$ in place of $4$ (for instance $d = 8$), with $s_d(\mathrm{Dic}_3) = 8$. The orders of the elements of $\mathrm{Dic}_3$ are $1, 2, 3, 4, 6$, and those dividing such a $d$ are $1, 2, 4$, so $s_d = 8$ again. No other $d$ fills the step: if $12 \mid d$ then $s_d = 12$, and if $4 \nmid d$ then the orders dividing $d$ are among $1, 2, 3, 6$ and $s_d$ is $1$, $2$, $3$ or $6$, each a divisor of $12$.

**Techniques.** [[tech.count-elements-by-order]]: the step counts the solutions of $x^4 = e$ by sorting the elements by their order.

**Where else.** [[grp.classification.order-statistics-complete-up-to-15.proof-abelian-subgroup-test]]; [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Which groups of order at most $15$ have exactly four conjugacy classes? Which have exactly five?

<details>
<summary>Solution</summary>

**Answer.** Four classes: $C_4$, $V_4$, $D_5$, $A_4$. Five classes: $C_5$, $D_4$, $Q_8$, $D_7$.

An abelian group of order $n$ has $n$ classes, so the abelian groups with four or five classes are those of order $4$ or $5$: $C_4$, $V_4$ and $C_5$. For the eight non-abelian groups, count the terms of the class equations in the table [[grp.classification.eg-table-up-to-15]]: $S_3$ has $3$ ($1 + 2 + 3$); $D_4$ and $Q_8$ have $5$ ($1 + 1 + 2 + 2 + 2$); $D_5$ has $4$ ($1 + 2 + 2 + 5$); $A_4$ has $4$ ($1 + 3 + 4 + 4$); $D_6$ and $\mathrm{Dic}_3$ have $6$; $D_7$ has $5$ ($1 + 2 + 2 + 2 + 7$).

So neither the number of classes nor even the order together with it names a group here: $C_4$ and $V_4$ share both, as do $D_4$ and $Q_8$.

**Techniques.** None from the registry. The count is read off the class equations in [[grp.classification.eg-table-up-to-15]].

**Where else.** [[grp.actions.class-equation]]; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** Name each group.

(a) $\langle x, y \mid x^4 = e,\ x^2 = y^2 = (xy)^2 \rangle$.
(b) $\langle a, b \mid a^2 = b^2 = (ab)^6 = e \rangle$.

<details>
<summary>Solution</summary>

**Answer.** (a) $Q_8$. (b) $D_6$.

(a) Call the group $P$. First turn the relations into those of the presentation of $Q_8$ in the notation above. The relation $(xy)^2 = x^2$ says $x y x y = x x$; cancelling $x$ on the left gives $y x y = x$, so $y x = x y^{-1}$. Since $y^2 = x^2$, also $y^{-2} = x^{-2}$, and so $y x y^{-1} = x y^{-2} = x x^{-2} = x^{-1}$. So $x^4 = e$, $y^2 = x^2$ and $y x y^{-1} = x^{-1}$ hold in $P$.

Upper bound. Since $y^4 = (y^2)^2 = (x^2)^2 = x^4 = e$, also $y^{-1} = y^3$ and $x^{-1} = x^3$, so every element of $P$ is a word in $x$ and $y$ without inverses. The relation $y x y^{-1} = x^{-1}$ gives $y x = x^{-1} y = x^3 y$, so every $y$ in such a word can be moved to the right past powers of $x$. Then $y^2 = x^2$ turns $y^2$ into a power of $x$, and $x^4 = e$. Every element is therefore $x^i y^j$ with $0 \le i < 4$ and $0 \le j < 2$, so $|P| \le 8$.

Lower bound. Use the quaternions $\pm 1, \pm i, \pm j, \pm k$ under multiplication, with $i^2 = j^2 = k^2 = ijk = -1$, and send $x \mapsto i$ and $y \mapsto j$. Then $i^4 = 1$ and $i^2 = j^2 = -1$; and $ij = k$, since $ijk = -1$ and $k^{-1} = -k$ give $ij = -k^{-1} = k$, so $(ij)^2 = k^2 = -1$. So the relations hold, and by von Dyck's theorem ([[grp.free.von-dyck]]) there is a homomorphism $P \to \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ whose image contains $i$, $j$ and so $k = ij$, hence all eight elements. So $|P| = 8$ and $P$ is isomorphic to this group, which is $Q_8$.

(b) Call the group $P$ and put $c = ab$, so $c^6 = e$. As in [[grp.classification.eg-recognise-from-presentation]], $a c a^{-1} = b a = (ab)^{-1} = c^{-1}$, and $b = a c$, so $P = \langle a, c \rangle$ and every element is $c^i a^j$ with $0 \le i < 6$, $0 \le j < 2$: $|P| \le 12$. In $D_6$ send $a \mapsto s$ and $b \mapsto s r$. Both are reflections, so the first two relations hold, and $s \cdot s r = r$ has order $6$. The image contains $s$ and $r$, so it is all of $D_6$. Hence $|P| = 12$ and $P \cong D_6$.

**Techniques.** [[tech.rewrite-to-a-normal-form]] for the upper bounds; [[tech.define-on-generators-and-check-relations]] for the homomorphisms that give the lower bounds.

**Where else.** [[grp.classification.eg-recognise-from-presentation]]; [[grp.free.metacyclic-by-generators]]; [[grp.classification.false-relations-hold-so-isomorphic]], where the upper bound is missing.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Each of the following groups has order at most $15$. Find it on the list.

(a) $\mathrm{Aut}(V_4)$. (b) $\mathrm{Aut}(C_{15})$. (c) $\mathrm{Inn}(Q_8)$. (d) $\mathrm{Inn}(D_6)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$. (b) $C_4 \times C_2$. (c) $V_4$. (d) $S_3$.

(a) Write $V_4 = \lbrace e, x, y, z \rbrace$; the product of any two different elements of $x, y, z$ is the third, and each squares to $e$. An automorphism fixes $e$ and permutes $x, y, z$, and is determined by that permutation, so $\mathrm{Aut}(V_4)$ embeds in the group of permutations of $\lbrace x, y, z \rbrace$, which is $S_3$. Conversely let $f$ fix $e$ and permute $x, y, z$. For $u, v \in V_4$: if one of them is $e$, $f(uv) = f(u) f(v)$ at once; if $u = v$, both sides are $e$; if $u \ne v$ are both not $e$, then $uv$ is the third non-identity element, and $f(u), f(v)$ are two different non-identity elements whose product is the third, which is $f(uv)$. So every permutation gives an automorphism, and $\mathrm{Aut}(V_4) \cong S_3$.

(b) $\mathrm{Aut}(C_{15})$ is isomorphic to the group of units modulo $15$ ([[grp.homs.aut-of-cyclic]]): $1, 2, 4, 7, 8, 11, 13, 14$, an abelian group of order $8$. The powers of $2$ are $2, 4, 8, 1$, so $2$ has order $4$. No unit has order $8$: every unit $u$ has $u^2 \equiv 1 \pmod 3$ and $u^4 \equiv 1 \pmod 5$, so $u^4 \equiv 1 \pmod{15}$. Of the abelian groups of order $8$, the one with an element of order $4$ and none of order $8$ is $C_4 \times C_2$. (Explicitly, $14 \equiv -1$ has order $2$ and lies outside $\langle 2 \rangle = \lbrace 1, 2, 4, 8 \rbrace$.)

(c) $\mathrm{Inn}(Q_8) \cong Q_8 / Z(Q_8)$ ([[grp.homs.inner-automorphisms]]), and $Z(Q_8) = \lbrace e, a^2 \rbrace$, so the quotient has order $4$. Every element of $Q_8$ squares to $e$ or $a^2$, so every element of the quotient squares to the identity. A group of order $4$ in which every element squares to the identity is $V_4$.

(d) $\mathrm{Inn}(D_6) \cong D_6 / Z(D_6)$, and $Z(D_6) = \lbrace e, r^3 \rbrace$ (the table), so the quotient has order $6$. It is not abelian: if it were, $s r s^{-1} r^{-1} = r^{-2}$ would lie in $Z(D_6)$, but $r^{-2} = r^4$ is neither $e$ nor $r^3$. The non-abelian group of order $6$ is $S_3$.

**Techniques.** [[tech.eliminate-from-a-complete-list]]: in (b), (c) and (d) the order and one or two invariants are computed and the list of that order leaves one group.

**Where else.** Exercise 8; [[grp.homs.inner-automorphisms]]; [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.08 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 8.** Find $\mathrm{Aut}(S_3)$ and $\mathrm{Aut}(D_4)$ on the list.

<details>
<summary>Solution</summary>

**Answer.** $\mathrm{Aut}(S_3) \cong S_3$ and $\mathrm{Aut}(D_4) \cong D_4$.

*$S_3$.* Write $S_3 = D_3 = \langle r, s \rangle$. An automorphism $f$ is determined by $f(r)$ and $f(s)$, since $r$ and $s$ generate. It preserves orders, so $f(r)$ is one of the two elements of order $3$ and $f(s)$ one of the three of order $2$: at most $6$ automorphisms. The centre of $S_3$ is trivial, so $\mathrm{Inn}(S_3) \cong S_3 / Z(S_3) \cong S_3$ has $6$ elements ([[grp.homs.inner-automorphisms]]). So $\mathrm{Aut}(S_3) = \mathrm{Inn}(S_3) \cong S_3$.

*$D_4$, the order.* An automorphism $f$ is determined by $f(r)$ and $f(s)$. It sends $r$ to an element of order $4$, $r$ or $r^3$. It sends $s$ to an element of order $2$, and not into $\langle f(r) \rangle = \langle r \rangle$, since otherwise the image of $f$ would lie in $\langle r \rangle$ and $f$ would not be onto; so $f(s)$ is one of the four reflections. So there are at most $8$. Each of the $8$ choices gives an automorphism: the elements $r' = r^{\pm 1}$ and $s' = r^k s$ satisfy $r'^4 = s'^2 = e$ and $s' r' s'^{-1} = r'^{-1}$, since every reflection inverts every rotation; so by von Dyck's theorem ([[grp.free.von-dyck]]) applied to the presentation of $D_4$ ([[grp.zoo.dn]]) there is a homomorphism $D_4 \to D_4$ with $r \mapsto r'$, $s \mapsto s'$, whose image contains $r$ and a reflection, hence is all of $D_4$; a surjection of a finite set onto itself is a bijection. So $|\mathrm{Aut}(D_4)| = 8$.

*$D_4$, which group of order 8.* Let $\varphi$ be the automorphism with $r \mapsto r$, $s \mapsto r s$. Then $\varphi^k(s) = r^k s$, so $\varphi$ has order $4$. Let $c_s$ be conjugation by $s$: $r \mapsto r^{-1}$, $s \mapsto s$. Then $\varphi c_s (s) = \varphi(s) = r s$, while $c_s \varphi(s) = s (r s) s^{-1} = s r = r^{-1} s$; these differ, so $\mathrm{Aut}(D_4)$ is not abelian. It is $D_4$ or $Q_8$ ([[grp.classification.order-8]]). It has at least two elements of order $2$: $c_s$, and conjugation by $r$, which sends $r \mapsto r$ and $s \mapsto r s r^{-1} = r^2 s$. $Q_8$ has only one, so $\mathrm{Aut}(D_4) \cong D_4$.

**Techniques.** [[tech.define-on-generators-and-check-relations]] to show that each of the $8$ choices is an automorphism; [[tech.eliminate-from-a-complete-list]] to name the group of order $8$.

**Where else.** Exercise 7; [[grp.homs.automorphism-group]]; [[grp.products.holomorph]], which is built from a group and its automorphism group.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.09 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 9.** True or false? Give a proof or a witness. Here "the list" is the list of the $28$ groups of order at most $15$.

(a) Every group of odd order at most $15$ is abelian.
(b) For every non-abelian group $G$ on the list, the index $[G : Z(G)]$ is even.
(c) Exactly one group $G$ on the list has a divisor $d$ of $|G|$ such that $G$ has no subgroup of order $d$.
(d) A group on the list with exactly one element of order $2$ is cyclic or is $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) False.

(a) The odd orders up to $15$ are $1, 3, 5, 7, 9, 11, 13, 15$, and the groups of these orders on the list are $C_1, C_3, C_5, C_7, C_9, C_3 \times C_3, C_{11}, C_{13}, C_{15}$, all abelian.

(b) The non-abelian groups and their centres, from the table: $S_3$, $D_5$, $A_4$, $D_7$ have trivial centre and even order, so the index is the order, $6, 10, 12, 14$. $D_4$ and $Q_8$ have centre of order $2$, index $4$. $D_6$ and $\mathrm{Dic}_3$ have centre of order $2$, index $6$. All even.

(c) The group is $A_4$, which has no subgroup of order $6$ ([[grp.classification.eg-a4-not-d6]]). Every other group on the list has a subgroup of each order dividing its order. Abelian groups do by [[grp.abelian.converse-of-lagrange]]. In $D_n$, for each divisor $d$ of $n$, $\langle r^{n/d} \rangle$ has order $d$ and $\langle r^{n/d}, s \rangle$ has order $2d$; every divisor of $2n$ is $d$ or $2d$ for a divisor $d$ of $n$, which covers $S_3, D_4, D_5, D_6, D_7$. $Q_8$ has $\langle a^2 \rangle$ and $\langle a \rangle$ of orders $2$ and $4$. $\mathrm{Dic}_3$ has $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle b \rangle$, $\langle a \rangle$ of orders $2, 3, 4, 6$.

(d) Witness: $\mathrm{Dic}_3$, whose only element of order $2$ is $a^3$; it is neither cyclic nor $Q_8$. The groups on the list with one element of order $2$ are $C_2, C_4, C_6, C_8, Q_8, C_{10}, C_{12}, \mathrm{Dic}_3, C_{14}$.

**Techniques.** [[tech.search-the-small-groups-first]]: each statement is tested on every group of the list in turn.

**Where else.** [[grp.pgroups.unique-subgroup-of-order-p]], which says what (d) becomes for groups of prime power order; [[grp.abelian.clt-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find each group, or show that none exists.

(a) The smallest non-abelian group with trivial centre.
(b) The smallest order of a non-abelian group with non-trivial centre, and every group of that order with both properties.
(c) The smallest group $G$ that is not cyclic and has no pair of non-trivial subgroups $N$, $H$ with $N$ normal, $N \cap H = \lbrace e \rbrace$ and $NH = G$.
(d) A group of order at most $15$ with an element of order $6$ and trivial centre.

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$. (b) Order $8$: $D_4$ and $Q_8$. (c) $Q_8$. (d) None exists.

(a) Every group of order at most $5$ is abelian (the list). $S_3$, of order $6$, is not abelian and its centre is trivial.

(b) Below $8$ the only non-abelian group is $S_3$, whose centre is trivial. At order $8$ both non-abelian groups qualify: $Z(D_4) = \lbrace e, r^2 \rbrace$ and $Z(Q_8) = \lbrace e, a^2 \rbrace$.

(c) The non-cyclic groups of order less than $8$ are $V_4$ and $S_3$. $V_4 = \langle (1, 0) \rangle \cdot \langle (0, 1) \rangle$ with both factors normal, and $S_3 = \langle r \rangle \cdot \langle s \rangle$ with $\langle r \rangle$ of index $2$, hence normal, and $\langle r \rangle \cap \langle s \rangle = \lbrace e \rbrace$. So no group of order less than $8$ qualifies. In $Q_8$, every subgroup other than $\lbrace e \rbrace$ contains $a^2$: it contains an element of order $2$ or $4$, the only element of order $2$ is $a^2$, and every element of order $4$ squares to $a^2$. So any two non-trivial subgroups meet in at least $\lbrace e, a^2 \rbrace$, and no such pair exists. It is the only answer of order $8$: $C_4 \times C_2$ and $C_2^3$ are direct products of two non-trivial subgroups, and $D_4 = \langle r \rangle \cdot \langle s \rangle$ with $\langle r \rangle$ of index $2$ and $\langle r \rangle \cap \langle s \rangle = \lbrace e \rbrace$.

(d) If $G$ has an element of order $6$ then $6$ divides $|G|$, so $|G| = 6$ or $12$. The groups of these orders with an element of order $6$ are $C_6$, $C_{12}$, $C_6 \times C_2$, $D_6$ and $\mathrm{Dic}_3$ (the table). The first three are abelian, and $D_6$ and $\mathrm{Dic}_3$ have centre of order $2$. None has trivial centre.

**Techniques.** [[tech.search-the-small-groups-first]] in (a), (b) and (c); [[tech.eliminate-from-a-complete-list]] in (d).

**Where else.** [[grp.zoo.counterexamples]]; [[grp.products.internal-semidirect-product]]; [[grp.classification.false-proper-subgroups-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find the wrong step.

> *Claim.* A group $G$ of order $12$ with exactly three elements of order $2$ is isomorphic to $A_4$.
>
> (1) By the classification of groups of order $12$, $G$ is isomorphic to one of $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$, $\mathrm{Dic}_3$.
> (2) $C_{12}$ is cyclic of even order, so it has exactly one element of order $2$.
> (3) In $\mathrm{Dic}_3$ every element $a^i b$ has order $4$, and among the powers of $a$ only $a^3$ has order $2$; so $\mathrm{Dic}_3$ has one element of order $2$.
> (4) $D_6$ has $r^3$ and six reflections of order $2$: seven elements.
> (5) In $C_6 \times C_2$, written additively, an element $(x, y)$ of order $2$ must have $x$ of order $2$ in $\mathbb{Z}/6$, so it is $(3, 0)$ or $(3, 1)$, and the group has two elements of order $2$.
> (6) $A_4$ has three elements of order $2$, the double transpositions.
> (7) So $A_4$ is the only group of order $12$ with three elements of order $2$, and $G \cong A_4$.

<details>
<summary>Solution</summary>

**Answer.** Step (5). The element $(0, 1)$ also has order $2$: $x$ may be $0$ as long as $y$ is not. An element $(x, y)$ has order $2$ when it is not the identity and both $x$ and $y$ have order dividing $2$, so the elements of order $2$ are $(3, 0)$, $(0, 1)$ and $(3, 1)$: three of them. So $C_6 \times C_2$ also has three elements of order $2$, step (7) does not follow, and the claim is false: $C_6 \times C_2$ is a counterexample. The right identification needs one more datum, for instance whether $G$ has an element of order $6$ (as $C_6 \times C_2$ does and $A_4$ does not).

**Techniques.** [[tech.count-elements-by-order]]: the flaw is found by recounting the elements of order $2$ in a direct product.

**Where else.** [[grp.classification.eg-recognise-from-order-statistics]]; [[grp.classification.false-involutions-complete-on-order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.12 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 12.** The lines below, in the right order, prove: *a group $G$ of order $12$ with eight elements of order $3$ is isomorphic to $A_4$.* Two lines do not belong. Give the order of the others.

- (A) A subgroup of order $3$ consists of $e$ and two elements of order $3$, and every element of order $3$ generates one.
- (B) Two different such subgroups share only $e$: their intersection is a subgroup of each, so its order divides $3$ and is less than $3$.
- (C) So the eight elements of order $3$ fall into exactly $8 / 2 = 4$ subgroups of order $3$.
- (D) Each of $C_{12}$, $C_6 \times C_2$, $D_6$ and $\mathrm{Dic}_3$ has only two elements of order $3$, hence only one subgroup of order $3$, while by (C) $G$ has four.
- (E) By the classification of groups of order $12$, $G$ is one of the five groups, and by (D) it is none of the first four; so $G \cong A_4$.
- (F) So $G$ has a normal subgroup of order $3$.
- (G) The four subgroups of order $3$ together make up a subgroup of order $9$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines F and G do not belong.

B refers to "such subgroups", introduced in A, so A comes first. C uses A (two elements of order $3$ per subgroup, every element in one) and B (no element in two). D quotes (C), and E quotes (D).

F is false: by [[grp.sylow.normal-iff-unique]] a normal subgroup of order $3$, being a Sylow $3$-subgroup, would be the only one, and $G$ has four. G is false: the union of the four subgroups has $1 + 4 \cdot 2 = 9$ elements but is not a subgroup, since $9$ does not divide $12$.

**Techniques.** [[tech.eliminate-from-a-complete-list]] in line E; [[tech.count-elements-by-order]] in lines A to C, which sort the elements of order $3$ into the subgroups they generate.

**Where else.** [[grp.classification.eg-recognise-from-order-statistics]]; [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** A group $G$ is a *direct product of two non-trivial subgroups* if it has normal subgroups $H, K \ne \lbrace e \rbrace$ with $H \cap K = \lbrace e \rbrace$ and $HK = G$.

(a) Prove that $D_6$ is such a direct product, and that $D_4$ and $Q_8$ are not.
(b) Which of the eight non-abelian groups of order at most $15$ are such direct products?

<details>
<summary>Solution</summary>

**Answer.** (b) Only $D_6$.

(a) *$D_6$.* Let $H = \langle r^2, s \rangle = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$ and $K = \langle r^3 \rangle = \lbrace e, r^3 \rbrace$. $H$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). $r^3$ is central (it commutes with $r$, and $s r^3 s^{-1} = r^{-3} = r^3$), so $K$ is normal. $r^3 \notin H$, so $H \cap K = \lbrace e \rbrace$, and $|HK| = |H| |K| / |H \cap K| = 12$, so $HK = D_6$. By [[grp.products.internal-direct-product]], $D_6 \cong H \times K \cong S_3 \times C_2$.

*$D_4$.* Suppose $D_4 = HK$ as in the definition. Then $|H| |K| = 8$ with both factors more than $1$, so one of them, say $H$, has order $2$ and the other order $4$. A normal subgroup $\lbrace e, h \rbrace$ of order $2$ has $g h g^{-1} \in \lbrace e, h \rbrace$ and $g h g^{-1} \ne e$, so $g h g^{-1} = h$ for every $g$: $h$ is central, and $h = r^2$, the only non-identity central element. But $K$ has index $2$, so it is normal and $D_4 / K$ has order $2$; hence $g^2 \in K$ for every $g$, in particular $r^2 \in K$. Then $r^2 \in H \cap K$, a contradiction.

*$Q_8$.* Every subgroup of $Q_8$ other than $\lbrace e \rbrace$ contains $a^2$: it contains an element of order $2$ or $4$, the only element of order $2$ is $a^2$, and every element of order $4$ squares to $a^2$. So two non-trivial subgroups always share $a^2$.

(b) $S_3$, $D_5$, $D_7$: the order is $2p$ with $p$ odd prime, so the factors would have orders $2$ and $p$; a normal subgroup of order $2$ is central, as shown for $D_4$, but these groups have trivial centre. $A_4$: the factors would have orders $2$ and $6$, or $3$ and $4$. The first needs a central element of order $2$, and $Z(A_4)$ is trivial. The second needs a normal subgroup of order $3$, which would be the only Sylow $3$-subgroup, but $A_4$ has four subgroups of order $3$. $\mathrm{Dic}_3$: with orders $2$ and $6$, the factor of order $2$ is central, so it is $\langle a^3 \rangle$; the factor of order $6$ contains no element $a^i b$ (those have order $4$, which does not divide $6$), so it is $\langle a \rangle$, which contains $a^3$. With orders $3$ and $4$, the factor of order $4$ is cyclic, generated by some $a^i b$ (the only elements of order $4$; a subgroup of order $4$ that is not cyclic would need three elements of order $2$), and $a (a^i b) a^{-1} = a^{i+2} b$, which is not in $\langle a^i b \rangle = \lbrace e, a^i b, a^3, a^{i+3} b \rbrace$; so that factor is not normal. With part (a), only $D_6$ is a direct product.

**Techniques.** None from the registry. The solution checks the definition of an internal direct product against what the list says about centres, squares and subgroups of each group.

**Where else.** [[grp.products.internal-direct-product]]; [[grp.products.cancellation]]; [[grp.classification.order-12]], where $D_6 \cong S_3 \times C_2$ is one of the five groups.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** For which $n \le 15$ is every group of order $n$ abelian? For which is every group of order $n$ cyclic? Give a reason for each $n$ that does not rest on reading the full list.

<details>
<summary>Solution</summary>

**Answer.** Every group of order $n$ is abelian exactly for $n = 1, 2, 3, 4, 5, 7, 9, 11, 13, 15$, and cyclic exactly for $n = 1, 2, 3, 5, 7, 11, 13, 15$.

*Cyclic.* $n = 1$: the trivial group. $n$ prime: an element $g \ne e$ generates a subgroup whose order divides $n$ and exceeds $1$ ([[grp.cosets.lagrange]]), so $G = \langle g \rangle$. $n = 15$: the subgroups of order $5$ number $1$ modulo $5$ and divide $3$, so there is one, $P$, normal; likewise the subgroups of order $3$ number $1$ modulo $3$ and divide $5$, so there is one, $Q$, normal ([[grp.sylow.counting]]). They meet in $e$, since $P \cap Q$ is a subgroup of both and its order divides $5$ and $3$; so $|PQ| = |P|\,|Q| / |P \cap Q| = 15$, and $PQ = G$. Two normal subgroups that meet in $e$ and together give $G$ make $G$ their direct product ([[grp.products.internal-direct-product]]), so $G \cong P \times Q \cong C_5 \times C_3 \cong C_{15}$ ([[grp.sylow.order-pq]]).

*Abelian but not always cyclic.* $n = 4$ and $n = 9$: a group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), and $V_4$ and $C_3 \times C_3$ are not cyclic.

*Not always abelian.* $n = 6, 10, 14$: $D_3$, $D_5$, $D_7$, since $s r s^{-1} = r^{-1} \ne r$ when $n \ge 3$. $n = 8$: $D_4$. $n = 12$: $D_6$.

**Techniques.** None from the registry. Each order is settled by the result that covers it, with a dihedral witness where the answer is no.

**Where else.** In the range of this exercise, every group of order $n$ is cyclic exactly when $n$ and $\varphi(n)$ have no common factor; the script checks this up to $15$, and it is a known theorem for every $n$, not proved in this library. [[grp.sylow.order-pq]]; [[grp.pgroups.order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Are the order statistics still a complete invariant at order $16$?

(a) Compute the order statistics of $C_2 \times G$ for each of the five groups $G$ of order $8$, and of $C_4 \times C_4$.
(b) Which of these six groups share their order statistics? Show that no two of the six are isomorphic.
(c) Let $M = \langle a, b \mid a^4 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$, a group of order $16$. Compute its order statistics and compare.
(d) Find an invariant that separates the groups of (b) and (c) that share their order statistics, and test whether the number of subgroups of each order does so.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_2 \times C_8$: $2{:}3,\ 4{:}4,\ 8{:}8$. $C_2 \times C_4 \times C_2$: $2{:}7,\ 4{:}8$. $C_2^4$: $2{:}15$. $C_2 \times D_4$: $2{:}11,\ 4{:}4$. $C_2 \times Q_8$: $2{:}3,\ 4{:}12$. $C_4 \times C_4$: $2{:}3,\ 4{:}12$. (b) $C_2 \times Q_8$ and $C_4 \times C_4$ share; all six are pairwise non-isomorphic. (c) $M$ has $2{:}3,\ 4{:}12$ too. (d) The number of squares, $4$, $3$, $2$ for $C_4 \times C_4$, $M$, $C_2 \times Q_8$, separates all three. The numbers of subgroups of orders $2$, $4$, $8$ are $3, 7, 3$ for $C_4 \times C_4$ and for $M$ and $3, 7, 7$ for $C_2 \times Q_8$: they separate $C_2 \times Q_8$ from the other two, but not $M$ from $C_4 \times C_4$.

(a) The order of $(c, g)$ is the least common multiple of the orders of $c$ and $g$. So $(c, g)$ satisfies $x^d = e$ exactly when $c^d = e$ and $g^d = e$, and $s_d(C_2 \times G) = s_d(C_2)\, s_d(G)$. With $s_d(C_2) = 2$ for even $d$: for $C_8$, $s_2, s_4, s_8 = 2, 4, 8$ give $4, 8, 16$, so $3$ of order $2$, $4$ of order $4$, $8$ of order $8$. For $C_4 \times C_2$, $s_2, s_4 = 4, 8$ give $8, 16$: $7$ and $8$. For $C_2^3$, $s_2 = 8$ gives $16$: $15$. For $D_4$, $s_2, s_4 = 6, 8$ give $12, 16$: $11$ and $4$. For $Q_8$, $s_2, s_4 = 2, 8$ give $4, 16$: $3$ and $12$. For $C_4 \times C_4$, $s_2 = 4$ and $s_4 = 16$: $3$ and $12$.

(b) The rows of (a) differ except for $C_2 \times Q_8$ and $C_4 \times C_4$, and groups with different rows are not isomorphic. Those two are not isomorphic because one is abelian and the other contains a copy of $Q_8$.

(c) As computed in [[grp.classification.false-statistics-and-class-equation-complete]], $M$ has $2{:}3,\ 4{:}12$. It is not abelian ($b a b^{-1} = a^{-1} \ne a$), so it is not $C_4 \times C_4$.

(d) Count the elements that are squares. In $C_4 \times C_4$ (additively) the doubles are $\lbrace 0, 2 \rbrace \times \lbrace 0, 2 \rbrace$: four. In $C_2 \times Q_8$ every square is $(e, e)$ or $(e, a^2)$: two. In $M$ the squares are $e$, $a^2$, $b^2$ (computed in the false statement), three. So the number of squares separates all three.

The number of subgroups of each order does less. Count them in each of the three groups $G$. Each has three elements of order $2$: $(2, 0)$, $(0, 2)$, $(2, 2)$ in $C_4 \times C_4$ (additively); $a^2$, $b^2$, $a^2 b^2$ in $M$; $(c, e)$, $(e, a^2)$, $(c, a^2)$ in $C_2 \times Q_8$, where $c$ generates $C_2$. In each group they are central (in $M$ because its centre is $\lbrace a^i b^j : i, j \text{ even} \rbrace$), and the product of any two of them is the third.

- *Order $2$.* One subgroup for each element of order $2$: three.
- *Order $4$.* A group of order $4$ is $C_4$ or $V_4$. Each of the twelve elements of order $4$ generates a cyclic subgroup of order $4$, which holds exactly two of them, $g$ and $g^{-1}$; so there are $12 / 2 = 6$ cyclic subgroups of order $4$. A subgroup isomorphic to $V_4$ consists of $e$ and three elements of order $2$; there are only three, and with $e$ they form a subgroup, so there is exactly one. In all, seven.
- *Order $8$.* A subgroup $H$ of order $8$ has index $2$, so it is normal and $G/H$ has order $2$; every square of $G/H$ is its identity, so $H$ contains every square of $G$ ([[grp.cosets.index-two-normal]]), and hence the subgroup $S$ that the squares generate. $S$ is normal, since a conjugate of a square is a square. By the correspondence theorem ([[grp.homs.correspondence]]), the subgroups of index $2$ of $G$ containing $S$ match the subgroups of index $2$ of $G/S$, so the two counts are equal. Every element of $G/S$ squares to the identity, so each is its own inverse, and $G/S$ is abelian, because $uv = (uv)^{-1} = v^{-1} u^{-1} = vu$. In $C_4 \times C_4$ the squares already form the subgroup $S = \lbrace 0, 2 \rbrace \times \lbrace 0, 2 \rbrace$ of order $4$; in $M$ the squares $e$, $a^2$, $b^2$ generate $S = \lbrace e, a^2, b^2, a^2 b^2 \rbrace$, of order $4$; in $C_2 \times Q_8$, $S = \lbrace (e, e), (e, a^2) \rbrace$ has order $2$. In the first two, $G/S$ has order $4$ and is $V_4$, whose subgroups of index $2$ are the three subgroups of order $2$: three. In $C_2 \times Q_8$, $G/S$ has order $8$ with every element of order at most $2$, and its subgroups of index $2$ have order $4$. Each such subgroup is $\lbrace e, u, v, uv \rbrace$ for two different non-identity elements $u$, $v$, and contains three such pairs; there are $7 \cdot 6 / 2 = 21$ pairs, so $21 / 3 = 7$ subgroups.

So $C_4 \times C_4$ and $M$ both have $3$, $7$ and $3$ subgroups of orders $2$, $4$ and $8$, while $C_2 \times Q_8$ has $3$, $7$ and $7$, as the script also confirms. That invariant separates $C_2 \times Q_8$ from the other two but not $M$ from $C_4 \times C_4$.

A reader may go on to ask how many groups of order $16$ share the order statistics $2{:}3,\ 4{:}12$. The three found here are all that occur among the groups built in this exercise; whether there are others among the $14$ groups of order $16$ reported in [[grp.classification.eg-census-of-small-groups]] is left open here and belongs to the lesson on orders $16$ to $31$.

**Techniques.** [[tech.tabulate-and-guess]]: parts (a) and (c) tabulate the order statistics, and the table suggests the question of (d). [[tech.distinguish-by-an-invariant]] in (b) and (d). [[tech.count-elements-by-order]] in (a), through the solutions of $x^d = e$, and in (d) for the subgroups of orders $2$ and $4$. [[tech.lift-from-a-quotient]] in (d), where the subgroups of index $2$ are counted in the quotient by the subgroup generated by the squares.

**Where else.** [[grp.classification.false-order-statistics-complete]]; [[x.grp.classification.what-classifying-means.12]]; [[grp.classification.order-statistics-complete-up-to-15.proof-abelian-subgroup-test]], whose comparison paragraph points at the order-$16$ witness $C_2 \times Q_8$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.list-up-to-15.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** For which $n \le 15$ do the groups of order $n$ have pairwise different class equations?

<details>
<summary>Solution</summary>

**Answer.** $n = 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15$; it fails at $n = 4, 8, 9, 12$.

Where there is one group of order $n$ there is nothing to separate: $n = 1, 2, 3, 5, 7, 11, 13, 15$. At $n = 6, 10, 14$ there are two groups, one abelian with $n$ classes of size $1$ and one dihedral with trivial centre; their class equations differ. At $n = 4$ and $9$ the two groups are both abelian, with the same class equation $1 + \cdots + 1$. At $n = 8$ three groups are abelian and $D_4$, $Q_8$ share $1 + 1 + 2 + 2 + 2$. At $n = 12$ two groups are abelian and $D_6$, $\mathrm{Dic}_3$ share $1 + 1 + 2 + 2 + 3 + 3$.

**Techniques.** [[tech.distinguish-by-an-invariant]] at $n = 6, 10, 14$; at $n = 4, 8, 9, 12$ the invariant is shown to fail by a pair that it does not separate.

**Where else.** [[grp.classification.false-class-equation-complete]]; Exercise 5.

</details>

## Techniques in this lesson

**[[tech.separate-existence-completeness-distinctness]]: split a classification into existence, completeness and distinctness.** The proof of [[grp.classification.order-up-to-15]] is organised this way, and the split shows that the only new content of this lesson's classification is distinctness. Where else: [[grp.classification.order-up-to-7]]; [[grp.classification.order-8]]; [[grp.classification.order-12]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves, and find a difference.** Used in both proofs of [[grp.classification.order-statistics-complete-up-to-15]], in the false statements on class equations and on order $16$ (where the number of squares does the work), and in Exercises 15 and 16. Where else: [[grp.classification.standard-invariants]]; [[grp.classification.eg-a4-not-d6]]; [[grp.classification.order-2p]].

**[[tech.eliminate-from-a-complete-list]]: compute invariants on every group of a complete list until one candidate is left.** The method of the opening pair and of the examples that recognise a group from its order statistics and from its class equation; used in Exercises 1, 3, 7, 8, 10(d) and line E of Exercise 12. It works only with a complete list in hand, which is the point of the pair. Where else: [[grp.classification.order-12]]; [[grp.classification.order-30]].

**[[tech.count-elements-by-order]]: sort the elements by their order, or count solutions of $x^d = e$.** Every row of [[grp.classification.eg-table-up-to-15]] is computed this way, and Proof B runs on the counts $s_d$. Used in Exercises 4, 11, 12 and 15. Where else: [[grp.classification.order-2p]]; [[grp.foundations.cyclic-by-counting]]; [[grp.sylow.counting]].

**[[tech.rewrite-to-a-normal-form]]: push every word into a fixed shape and count the shapes.** Gives the upper bound for $\langle a, b \mid a^2 = b^2 = (ab)^5 = e \rangle$ in [[grp.classification.eg-recognise-from-presentation]] and for both groups of Exercise 6. For $\langle x, y \mid x^2 = y^3 = (xy)^3 = e \rangle$ the upper bound came instead from a normal subgroup of order at most $4$. Where else: [[grp.classification.twist-determines-the-group]]; [[grp.free.metacyclic-by-generators]].

**[[tech.define-on-generators-and-check-relations]]: choose images of the generators and check the relations.** Gives every lower bound in [[grp.classification.eg-recognise-from-presentation]] and in Exercise 6, the homomorphisms onto $D_n$ in [[grp.classification.false-relations-hold-so-isomorphic]], and the automorphisms of $D_4$ in Exercise 8. Where else: [[grp.free.von-dyck]]; [[grp.classification.order-8]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes containing $\lbrace e \rbrace$, of order dividing the group's.** Used at the end of [[grp.classification.eg-recognise-from-class-equation]] to show that a group with class equation $1 + 3 + 4 + 4$ has no subgroup of index $2$. Where else: [[grp.classification.simple-up-to-200]]; [[grp.actions.class-equation]].

**[[tech.tabulate-and-guess]]: tabulate small cases and look for the pattern.** Used in Exercise 15, where the table of order statistics at order $16$ shows three coincident rows and raises the question of a finer invariant. Where else: [[grp.classification.eg-census-of-small-groups]]; [[x.grp.classification.what-classifying-means.12]].

**[[tech.search-the-small-groups-first]]: test a statement on the standard small groups in turn.** With all $28$ groups of order at most $15$ in hand, a statement about small groups can be tested on every one of them. Used in Exercise 9, where each part is settled group by group, and in Exercise 10(a) to (c), where the smallest witness is found by going up the list. Where else: [[grp.classification.false-order-pq-cyclic]]; [[grp.zoo.counterexamples]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** Used in Exercise 15(d), where the subgroups of index $2$ of three groups of order $16$ are counted as the subgroups of index $2$ of the quotient by the subgroup generated by the squares. Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]]; [[grp.abelian.converse-of-lagrange]].

Exercises 2, 5, 13 and 14 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the list uses.** Every earlier lesson of this cluster: [[grp.classification.order-up-to-7]], [[grp.classification.order-8]], [[grp.classification.order-2p]], the examples of orders $9$ and $15$ ([[grp.classification.eg-order-9]], [[grp.classification.eg-order-15]]) and [[grp.classification.order-12]]; behind them Lagrange's theorem, the Sylow theorems and the result that groups of order $p^2$ are abelian ([[grp.pgroups.order-p-squared]]). The lesson adds no new case of completeness; its new content is that one invariant, the order statistics, proves distinctness for all $28$ groups at once.
- **What it is sharp against.** The theorem [[grp.classification.order-statistics-complete-up-to-15]] fails at order $16$, by [[grp.classification.false-order-statistics-complete]]; and order statistics with the class equation together still fail there, by [[grp.classification.false-statistics-and-class-equation-complete]]. The class equation alone fails already at order $4$ ([[grp.classification.false-class-equation-complete]]).
- **What it is the same idea as.** The lemma [[grp.classification.solutions-of-x-to-the-d-in-abelian]] and the characterisation of cyclic groups by counting ([[grp.foundations.cyclic-by-counting]]) both read the structure of a group from the numbers $s_d$. For abelian groups the order statistics are a complete invariant in every order ([[x.grp.classification.what-classifying-means.13]], through the structure theorem [[grp.abelian.finite-structure]]); this lesson's theorem is the statement that up to order $15$ the non-abelian groups add no collision.
- **What uses it.** The recognition method of this lesson, a complete list and invariants computed on it, is how the later lessons on orders $4p$ and $30$ and the mixed sheet name the groups they meet. Presentations are named by the method of [[grp.classification.eg-recognise-from-presentation]], which rests on von Dyck's theorem ([[grp.free.von-dyck]]) for the lower bound and on a normal form for the upper bound; [[grp.classification.false-relations-hold-so-isomorphic]] shows what happens without the upper bound.
- **What it is easily confused with.** The census of [[grp.classification.eg-census-of-small-groups]] reports the numbers $\operatorname{gnu}(n)$ far beyond $15$; this lesson proves them only up to $15$.

## Check record

**Attack, round 1 (2026-12-05).** A second agent read the whole lesson: every unit, the front matter and the sections on techniques and connections. It re-derived every proof and solution by hand, rebuilt the $28$ groups and the groups of order $16$ used here as multiplication tables, ran coset enumeration on every presentation, and found every entry of the table, every value of $s_d$ in Proof B, every answer to the exercises, the values of $\operatorname{gnu}$ and the count $28$ correct. It raised fifteen objections: four errors (three in the record, one misleading answer), one gap, two unclear points and eight nits. Each was checked by recomputation before it was answered (the order statistics of $Q_{16}$, the presentation of Exercise 6(a), the values $s_d(\mathrm{Dic}_3)$ and the subgroup counts at order $16$, with sympy and the check script). All fifteen were accepted and are resolved; none is open, and no unit is disputed. Every unit is now marked `attacked`.

1. Front matter `checks.attack`, *error (record).* It recorded an attack dated 2026-12-04 with no objections, while this section said the lesson had not been attacked; no attack had taken place. *Fixed:* `checks.attack` now records this round: dated 2026-12-05, fifteen objections, none open.
2. Check record, paragraph on the script, *error (record).* It said the script asserts that "elements of order $2$" and "largest order of an element" separate all $28$ groups; across orders they do not ($S_3$ and $A_4$ both give $3, 3$; $C_4$ and $Q_8$ both give $1, 4$). *Fixed:* the assertion in the script already keys on the order as well, so it checks the right statement; the record now says "the groups of each order", the script's comment and printed label say the same, and the script also asserts that without the order the two numbers collide.
3. Units marked `script` whose claims the script cannot check: [[grp.classification.order-up-to-15]], [[grp.classification.order-up-to-15.proof-assemble]], [[grp.classification.order-statistics-complete-up-to-15]] (part 2 rests on completeness), [[grp.classification.solutions-of-x-to-the-d-in-abelian]] and its proof (a statement about every finite abelian group), [[x.grp.classification.list-up-to-15.13]] and [[x.grp.classification.list-up-to-15.14]] (judged proofs), *error (record).* *Fixed:* `script` is removed from all seven. The rule now applied is that `script` stays on a unit when every computation it makes about named groups is asserted, and goes when the unit's own content is a general statement or a proof to be judged. By the same rule `script` is also removed from [[grp.classification.false-relations-hold-so-isomorphic]], whose witness is infinite and whose images onto $D_n$ the script samples only for $n \le 8$ (objection 13). Units that identify a group by citing the completeness of a list proved in an earlier lesson keep `script` where every computation they make is asserted; that completeness is cited, not scripted. The opening pair [[grp.classification.pair-two-identifications]] now also loses `script`, because its answer at order $16$ (objection 4) rests on [[grp.pgroups.unique-subgroup-of-order-p]], which is planned and not yet written; the script asserts its computations.
4. [[grp.classification.pair-two-identifications]], revealed answer, *error (misleading).* The prompt asked whether the same fact ("not cyclic, exactly one element of order $2$") would name a group of order $16$; the answer discussed a different fact and read as "no", whereas the fact does name $Q_{16}$, through the theorem that a $2$-group with one involution is cyclic or generalised quaternion. *Fixed:* the answer now says yes, names $Q_{16}$ with its order statistics $2{:}1,\ 4{:}10,\ 8{:}4$, says that the identification comes from [[grp.pgroups.unique-subgroup-of-order-p]] and not from a list, and then gives a fact of the same kind that fails ("three of order $2$, twelve of order $4$", shared by $C_4 \times C_4$, $C_2 \times Q_8$ and $C_4 \rtimes C_4$). The script asserts the order statistics of $Q_{16}$ and that it is not cyclic; the unit is no longer marked `script` (objection 3).
5. [[grp.classification.eg-table-up-to-15]], class equations of $D_n$, *unclear.* "Conjugate to every $r^j s$ with $j - k$ even" did not give one class of reflections for odd $n$ when $j$ and $k$ are read in $0, \dots, n - 1$. *Fixed:* exponents are now read modulo $n$; the text says that $r^k s$ is conjugate to $r^j s$ when $j \equiv k + 2t \pmod n$, that every residue has this form when $n$ is odd, and that for even $n$ both conjugating moves keep the parity of the exponent, so the two classes are exactly the two parities.
6. [[x.grp.classification.list-up-to-15.15]], part (d), *gap.* The subgroup counts at order $16$ rested only on "the script finds". *Fixed:* the solution now counts by hand: three subgroups of order $2$; six cyclic subgroups of order $4$ from the twelve elements of order $4$ and one Klein four-group from the three central involutions; and the subgroups of order $8$ as the subgroups of index $2$ of the quotient by the subgroup generated by the squares, which is $V_4$, $V_4$ and of order $8$ with every element of order at most $2$, giving $3$, $3$ and $7$. The script asserts each step. [[grp.homs.correspondence]] is added to `assumes`, and [[tech.lift-from-a-quotient]] to the techniques of the lesson and of the exercise.
7. Front matter `assumes`, *nit.* [[grp.classification.eg-a4-not-d6]], [[grp.classification.eg-order-9]], [[grp.classification.eg-order-15]], [[grp.classification.false-order-statistics-complete]] and [[grp.abelian.finite-structure]] were used but not listed. *Fixed:* all five are added with reasons, and so are [[grp.pgroups.unique-subgroup-of-order-p]], [[grp.zoo.dicn]] and [[grp.homs.correspondence]], which the fixes of objections 4 and 6 introduce; the reason for [[grp.cosets.index-two-normal]] now names Exercise 15(d).
8. [[grp.classification.order-statistics]], *nit.* The written list leaves out the identity, so "the sum of the counts over the divisors of $d$" read literally gives $s_2(D_4) = 5$, not $6$. *Fixed:* the definition now says that the divisor $1$ contributes the identity and gives $s_2(D_4) = 1 + 5 = 6$.
9. [[x.grp.classification.list-up-to-15.06]], part (a), *nit.* The presentation to be named was word for word the presentation of $Q_8$ in the notation paragraph. *Fixed:* part (a) is now $\langle x, y \mid x^4 = e,\ x^2 = y^2 = (xy)^2 \rangle$, and the solution first derives $y x y^{-1} = x^{-1}$ from the relations, then bounds the order by a normal form and maps onto the quaternions by von Dyck's theorem. The script asserts the order $8$ by coset enumeration, that adding the relator $y x y^{-1} x$ does not shrink the group, and the relations among the images.
10. [[x.grp.classification.list-up-to-15.02]], *nit.* The statement of [[grp.classification.order-up-to-15]] already said that twenty of the groups are abelian and eight are not. *Fixed:* that sentence is removed from the theorem; the exercise is unchanged.
11. [[x.grp.classification.list-up-to-15.04]], *nit (marking).* Other values of $d$ fill the step equally well. *Fixed:* the solution now has a marking note accepting exactly the $d$ with $4 \mid d$ and $3 \nmid d$, each with $s_d(\mathrm{Dic}_3) = 8$, and says why no other $d$ works. The script asserts this for every $d \le 48$.
12. [[x.grp.classification.list-up-to-15.09]], part (c), *unclear.* "No subgroup of some order that divides its order" could be misread. *Fixed:* it now reads "has a divisor $d$ of $|G|$ such that $G$ has no subgroup of order $d$".
13. [[grp.classification.false-relations-hold-so-isomorphic]], *nit.* The witness said "for every $n \ge 2$", but whether [[grp.zoo.dn]] defines $D_2$ is not stated, and $n \ge 3$ suffices; and the script checks the dihedral images only for $n \le 8$. *Fixed:* the witness now says $n \ge 3$, the script's loop starts at $3$, and the unit is no longer marked `script` (objection 3): that the presented group is infinite rests on the proof.
14. Connections, first item, *nit.* "The examples of orders $9$ and $15$ in the same lesson" did not say which lesson. *Fixed:* the item names [[grp.classification.eg-order-9]] and [[grp.classification.eg-order-15]].
15. Whole lesson, *nit.* "The order statistics is" and "the order statistics are" were both used. *Fixed:* the plural is used throughout, as in [[lesson.grp.classification.what-classifying-means]]; the definition, the remark after it and the statement of Exercise 15 were changed.

**Attack, round 2 (2026-12-05).** A second agent examined, in full, the units changed in round 1 and those that had an error or gap objection: the front matter (`assumes` and `checks.attack`), [[grp.classification.pair-two-identifications]], [[grp.classification.order-statistics]], [[grp.classification.order-up-to-15]], [[grp.classification.order-up-to-15.proof-assemble]], [[grp.classification.solutions-of-x-to-the-d-in-abelian]] and its proof [[grp.classification.solutions-of-x-to-the-d-in-abelian.proof-subgroup-test]], [[grp.classification.order-statistics-complete-up-to-15]], [[grp.classification.eg-table-up-to-15]], [[grp.classification.false-relations-hold-so-isomorphic]], Exercises 2, 4, 6, 9, 13, 14 and 15, the Connections section and this Check record. It read Proof A's paragraph on part 2, the comparison of the two proofs and the computations in $M$ of [[grp.classification.false-statistics-and-class-equation-complete]] only for cross-references. It recomputed with sympy every row of the table, the order statistics of $Q_{16}$, the order statistics, class equations, centres, values $s_1, s_2, s_4$, squares and subgroup counts of $M$, $C_2 \times Q_8$ and $C_4 \times C_4$, the rows of Exercise 15(a), the accepted fills of Exercise 4, the orders of the presentations of Exercise 6 and of the example on presentations by coset enumeration, the answers of Exercises 9(c) and 13, the units modulo $15$, and the values of $\operatorname{gnu}$; and re-derived by hand the dihedral and dicyclic classes, the relations of Exercise 6(a), the count in Exercise 15(d), every case of Exercise 13(b), the Sylow counts at order $15$ and the infinite dihedral witness. It found no error and no gap, and raised eight objections: one unclear point and seven nits. Each was checked before it was answered, and the new assertions were run. All eight are resolved; none is open, and no unit is disputed.

1. [[grp.classification.pair-two-identifications]], prompt, *unclear.* "Could the same fact have named the group at order $16$?" followed two cases with two different facts, and the answer treated only the fact of Case 1 (the class equation of Case 2 cannot occur at order $16$). *Fixed:* the prompt now asks whether the fact of Case 1 could have named the group at order $16$, and the answer says "the fact of Case 1".
2. [[grp.classification.order-up-to-15.proof-assemble]], *nit.* The distinctness step said the proofs of the theorem on order statistics use only the listed groups and not the full list, but Proof A's paragraph on part 2 does cite the full list; and the *Uses* line left out [[grp.sylow.order-pq]], which is cited at $n = 15$. *Fixed:* the step now says "whose proofs of part 1 below use only the listed groups"; both proofs of part 1 read only the table and the lemma. [[grp.sylow.order-pq]] is added to *Uses*.
3. The rule for `script` in round 1, objection 3, *nit (record).* It was applied unevenly: the theorem [[grp.classification.order-statistics-complete-up-to-15]] lost `script` because part 2 rests on completeness, while Proof A, which proves part 2 from completeness, kept it; and Exercise 13 lost `script` as a judged proof while Exercise 15, also judged, kept it. *Fixed:* the rule is restated here and now applied to every unit. `script` is on a unit when the script asserts every concrete claim the unit makes: each order, count, list, value or class equation of a named group, each claim that two named groups are or are not isomorphic, and each identification of a group from data by reading a list whose completeness is cited. A general fact used as a step, cited by id or argued in a line (completeness of a list, a normal subgroup of order $2$ is central, a subgroup of index $2$ contains every square), is not a concrete claim: the attack checks it, the script asserts its instances, and it does not take `script` away. `script` is off a unit whose own statement is a general claim (the two theorems and the lemma), a unit that proves a general claim by an argument of its own rather than by reading a cited list (the proof of the full list, at the primes; the proof of the lemma; Exercise 14, which asks for exactly such arguments), and a unit with a claim no script reaches (the opening pair at order $16$; the infinite witness of [[grp.classification.false-relations-hold-so-isomorphic]]). Under this rule Proof A keeps `script`: its part 1 compares named rows, all asserted, and its part 2 places two groups on the list by the cited completeness and reads part 1, the same step as in the recognition examples. Exercise 15 keeps `script`: every claim of its answer and of its hand count is about named groups of order $16$ and is asserted. Exercise 13 is marked `script` again: its answers are claims about the eight named non-abelian groups, and the script now asserts each of them (the decomposition of $D_6$ and $D_6 \cong S_3 \times C_2$; that $\langle r^2 \rangle$ is the one normal subgroup of order $2$ of $D_4$ and lies in every subgroup of order $4$; that every non-trivial subgroup of $Q_8$ contains $a^2$; that every normal subgroup of order $2$ on the list is central; the trivial centres of $S_3$, $D_5$, $D_7$, $A_4$; the four subgroups of order $3$ of $A_4$, none normal; and for $\mathrm{Dic}_3$ the centre $\langle a^3 \rangle$, the one subgroup of order $6$, the three subgroups of order $4$ and the conjugate $a (a^i b) a^{-1} = a^{i+2} b$ outside each).
4. Connections, first item, *nit.* "From the same lesson, the examples of orders $9$ and $15$" read, after [[grp.classification.order-2p]], as if those examples were in that lesson. *Fixed:* "from the same lesson" is deleted; the item names the two examples by id.
5. Front matter `assumes`, *nit.* The reason for [[grp.classification.order-8]] said the exercise on order $16$ eliminates among the five groups of order $8$, whereas it takes them as factors; the reasons for [[grp.free.von-dyck]], [[grp.actions.class-equation]] and [[grp.sylow.normal-iff-unique]] left out Exercises 6 and 8, the false statement on order statistics with class equations, and Exercise 13(b). *Fixed:* the reason for [[grp.classification.order-8]] now says that the opening pair and Exercises 1(b), 3, 7(b) and 8 eliminate among its five groups and that Exercise 15 takes them as factors of $C_2 \times G$; the three other reasons name the missing uses. The reason for [[grp.products.internal-direct-product]] now also names Exercise 14 (objection 7).
6. [[x.grp.classification.list-up-to-15.06]], part (a), *nit.* The upper bound moved $y$ past powers of $x$ in "a word", but words may contain $y^{-1}$. *Fixed:* the solution first notes $y^4 = (x^2)^2 = x^4 = e$, so $y^{-1} = y^3$ and $x^{-1} = x^3$ and every element is a word without inverses. The script asserts that adding the relator $y^4$ leaves the order $8$.
7. [[x.grp.classification.list-up-to-15.14]], $n = 15$, *nit.* "They meet in $e$, so $G \cong P \times Q$" skipped $|PQ| = 15$. *Fixed:* the solution now says why $P \cap Q = \lbrace e \rbrace$, that $|PQ| = |P|\,|Q| / |P \cap Q| = 15$ so $PQ = G$, and cites [[grp.products.internal-direct-product]]. The script asserts these facts in $C_{15}$ and the two Sylow counts; the unit stays without `script`, by the rule of objection 3.
8. [[x.grp.classification.list-up-to-15.15]], *nit.* The answer to (d) gave only the number of squares, without the verdict on subgroup counts; and *Where else* said Proof B's comparison "explains why order $16$ is where the failure appears", which it does not. *Fixed:* the answer now also says that the subgroup counts $3, 7, 3$ and $3, 7, 7$ separate $C_2 \times Q_8$ from the other two but not $M$ from $C_4 \times C_4$; *Where else* now says the comparison "points at the order-$16$ witness $C_2 \times Q_8$".

**Script.** `checks/list_up_to_15.py` builds all $28$ groups of the list as explicit multiplication tables (cyclic and direct products by addition, $D_n$ and the dicyclic groups by their normal forms, $A_4$ as even permutations), checks the group axioms in full, and asserts: the orders and the counts $\operatorname{gnu}(1), \dots, \operatorname{gnu}(15)$ of the groups on the list; that no two listed groups of the same order are isomorphic, by a brute-force search for an isomorphism that does not use the order statistics; every entry of the table (order statistics, order of the centre, being abelian, class equation), the formula $\varphi(d)$ for cyclic groups and the dihedral class equations; the order of every presentation in the table, by sympy's coset enumeration; the relation between $s_d$ and the order statistics; the lemma for every abelian group on the list and every $d \le 15$ (instances only); that the order statistics differ for every pair of the same order; every value of $s_d$ in Proof B, and that $C_2 \times Q_8$ passes the divisibility test; the claims of the pair, including the order statistics of $Q_{16}$, and of the three recognition examples (including the maps of the presentation example and the identities $x v w = e$, $xv = vx$ in $A_4$); the witnesses to the four false statements (the three groups of order $16$, their order statistics, class equations, centres and numbers of squares, and that they are pairwise non-isomorphic; the drops in $\operatorname{gnu}$; the dihedral images of $\langle a, b \mid a^2 = b^2 = e \rangle$ for $3 \le n \le 8$); and the answers to all sixteen exercises, including the automorphism groups of Exercises 7 and 8 computed by brute force and identified on the list, the accepted fills of Exercise 4, both presentations of Exercise 6, the subgroup counts at order $16$ in Exercise 15 with each step of the hand count, every claim of the solution of Exercise 13 (added in round 2), that $y^4 = e$ in the presentation of Exercise 6(a), and the Sylow counts and $|PQ| = 15$ of Exercise 14 in $C_{15}$. It also asserts that the two numbers "elements of order $2$" and "largest order of an element" separate the groups of each order, as remarked after Proof A, and that across different orders they do not.

The script cannot check completeness: that every group of order at most $15$ is on the list rests on the proofs cited in [[grp.classification.order-up-to-15.proof-assemble]]. So [[grp.classification.order-up-to-15]], its proof [[grp.classification.order-up-to-15.proof-assemble]] and the theorem [[grp.classification.order-statistics-complete-up-to-15]] (whose part 2 rests on completeness) are not marked `script`. Nor are the lemma [[grp.classification.solutions-of-x-to-the-d-in-abelian]] and its proof, which are about every finite abelian group; [[grp.classification.false-relations-hold-so-isomorphic]], whose witness is infinite; Exercise 14, whose answer is a claim about all groups of each order, proved by arguments that do not read the list; and the opening pair, whose answer at order $16$ rests on a planned theorem. The script asserts the instances of all of these on the groups it builds. The rule applied is stated in round 2, objection 3. The statement in Exercise 14 that the pattern "$n$ and $\varphi(n)$ coprime" holds for every $n$ is reported, not checked; the script checks it for $n \le 15$ only. That $Q_{16}$ is the only non-cyclic group of order $16$ with one element of order $2$ rests on [[grp.pgroups.unique-subgroup-of-order-p]], not on the script.
