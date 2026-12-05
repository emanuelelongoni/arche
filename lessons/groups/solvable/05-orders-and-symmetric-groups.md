---
id: lesson.grp.solvable.orders-and-symmetric-groups
title: Which finite groups are solvable. Special orders and the symmetric groups
cluster: grp.solvable
state: draft
assumes:
  - id: grp.solvable.solvable-group
    reason: Every statement here is about solvable groups. Proof B for p-groups uses definition (b), a subnormal series with abelian factors; Proof A of the theorem on orders below 60 uses definition (c), a composition series with factors of prime order; Proof A for S_n uses definition (a), a trivial term of the derived series.
  - id: grp.solvable.solvable-equivalent-definitions
    reason: Proof A for p-groups refines an abelian series of a finite group to one with factors of prime order (Proof B of that theorem); Proof A on orders below 60 concludes by definition (c), which that theorem shows equivalent to (a) and (b).
  - id: grp.solvable.closure-properties
    reason: Proof A for p-groups, the proof for orders pq, p^2 q and pqr, the reduction lemma and step 3 of the answer to the pair all assemble a solvable group from a solvable normal subgroup and a solvable quotient (part 3); Proof B for S_n passes from the subgroup A_n to S_n (part 1).
  - id: grp.solvable.solvable-simple-is-prime-order
    reason: The reduction lemma and the equivalence of the forms of the odd order theorem use that a non-abelian simple group is not solvable and that an abelian simple group has prime order; both proofs for p-groups and Proof A on orders below 60 use that an abelian simple group has prime order; Proof B for S_n, the false statement on even order and Exercise 14 use that a simple solvable group has prime order.
  - id: grp.solvable.nonsolvable-section-criterion
    reason: Proof B for S_n applies part (a) to the section A_n/1; Exercises 9, 15 and 16 use part (b), that a non-solvable finite group has a non-abelian composition factor.
  - id: grp.solvable.abelian-quotient-criterion
    reason: The proof that A_n is perfect gets S_n' inside A_n because S_n/A_n is abelian, and Proof C for S_n uses that H' lies in N whenever H/N is abelian.
  - id: grp.solvable.derived-subgroup-functorial
    reason: The proof that S_n' = A_n uses that the derived subgroup of a subgroup lies in the derived subgroup of the group, and the example of S_5 uses that A_5' is characteristic in A_5.
  - id: grp.cosets.lagrange
    reason: The orders of a normal subgroup, of its quotient and of a composition factor divide the order of the group; the reduction lemma and both proofs on orders below 60 rest on this.
  - id: grp.homs.simple-group
    reason: The reduction lemma, the theorem on the smallest non-solvable group and the forms of the odd order theorem are statements about simple groups.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof A for p-groups takes the centre as a non-trivial abelian normal subgroup, and both proofs for p-groups use it to see that every composition factor of a p-group has order p; Exercise 18 takes a non-identity central element of a Sylow subgroup.
  - id: grp.pgroups.subgroups-of-every-order
    reason: Proof B for p-groups uses that a group of order p^m with m >= 1 has a normal subgroup of order p^(m-1).
  - id: grp.pgroups.order-p-squared
    reason: In the pair and in Exercise 8 a group of order p^2 is abelian, so a quotient of order 4 or a Sylow subgroup of order q^2 is an abelian factor.
  - id: grp.sylow.counting
    reason: The pair, the case pq and Exercises 3, 5, 6, 7, 8, 16 and 17 list the values of n_p allowed by n_p = 1 mod p and n_p dividing the index.
  - id: grp.sylow.normal-iff-unique
    reason: When the count leaves n_p = 1, the Sylow p-subgroup is normal; used in the pair, the case pq and the exercises on special orders.
  - id: grp.sylow.order-p2q
    reason: The theorem on orders pq, p^2 q, pqr takes from it a normal Sylow subgroup in a group of order p^2 q.
  - id: grp.sylow.order-pqr
    reason: The same theorem takes from it a normal Sylow subgroup in a group of order pqr.
  - id: grp.sylow.no-simple-below-60
    reason: Both proofs that every group of order less than 60 is solvable rest on it, and so does the theorem on the smallest non-solvable group.
  - id: grp.sylow.simple-of-order-60
    reason: The theorem on the smallest non-solvable group ends by identifying a simple group of order 60 with A_5; Exercises 9, 13 and 16 end the same way.
  - id: grp.permutations.sign
    reason: The proof that S_n' = A_n uses that A_n is the kernel of the sign, with abelian quotient; Exercise 11 uses that the sign is a homomorphism.
  - id: grp.permutations.alternating-group
    reason: A_n and its order n!/2 appear in every statement about the symmetric groups.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The proof that A_n is perfect, and Proof A for S_n, conclude from "every 3-cycle lies in A_n'" that A_n' = A_n.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The second route in the proof that A_n is perfect, and the example of S_5, use that the 3-cycles form one conjugacy class of S_n and conjugate a cycle by relabelling its entries.
  - id: grp.permutations.an-simple
    reason: Proof B for S_n uses that A_n is simple for n >= 5; Exercise 16 uses it for A_6.
  - id: grp.series.composition-series
    reason: Proof A on orders below 60 and Exercises 9 and 16 take a composition series of a finite group.
  - id: grp.actions.cauchy
    reason: The third form of the odd order theorem, and Exercises 11 and 14, produce an element of order 2 from a factor 2 of the order.
techniques: [tech.assemble-from-normal-subgroup-and-quotient, tech.narrow-the-sylow-count, tech.induct-through-the-centre, tech.induct-on-the-order, tech.take-a-minimal-counterexample, tech.write-generators-as-commutators, tech.conjugate-by-relabelling, tech.catch-one-generator-and-conjugate, tech.list-the-possible-kernels, tech.ask-what-the-proof-used, tech.drop-a-hypothesis, tech.test-against-infinite-groups, tech.count-elements-until-no-room, tech.act-by-conjugation-on-subgroups, tech.act-on-cosets, tech.compare-the-order-with-n-factorial, tech.act-on-itself-by-translation, tech.track-a-parity-invariant, tech.act-by-conjugation-on-elements, tech.distinguish-by-an-invariant, tech.lift-from-a-quotient, tech.search-the-small-groups-first, tech.ask-for-the-converse]
connections:
  - from: grp.solvable.sn-not-solvable
    rel: uses
    to: grp.solvable.an-perfect
    reason: Proofs A and C of the theorem on S_n rest on the identity (a b c) = [(a b d), (a c e)] for five distinct points, which is the content of the theorem that A_n is perfect.
  - from: grp.solvable.sn-not-solvable
    rel: uses
    to: grp.solvable.nonsolvable-section-criterion
    reason: Proof B applies the criterion to the non-abelian simple subgroup A_n of S_n, with no use of commutators.
  - from: grp.solvable.order-below-60-solvable
    rel: uses
    to: grp.sylow.no-simple-below-60
    reason: Both proofs reduce the theorem to the absence of non-abelian simple groups of order below 60, which is the Sylow cluster's theorem.
  - from: grp.solvable.odd-order-equivalent-forms
    rel: uses
    to: grp.solvable.solvable-orders-reduce-to-simple
    reason: The passage from "every non-abelian simple group has even order" to the odd order theorem is the reduction lemma applied to the set of odd positive integers.
  - from: grp.solvable.burnside-paqb
    rel: generalises
    to: grp.solvable.p-groups-solvable
    reason: A p-group has order p^a q^0, so the theorem on p-groups is the case b = 0 of Burnside's theorem; the groups of order pq and p^2 q are further cases.
  - from: grp.solvable.p-groups-solvable
    rel: same-idea-as
    to: grp.nilpotent.p-groups-nilpotent
    reason: Proof A inducts through the centre, taking G/Z(G) at each step; repeating the same step without stopping gives the upper central series, which reaches G, and that is the proof that finite p-groups are nilpotent.
  - from: grp.solvable.false-nonsolvable-contains-a5
    rel: contrasts-with
    to: grp.solvable.smallest-nonsolvable-group
    reason: A_5 is the smallest non-solvable group in order, but not a subgroup of every non-solvable group; GL_3(F_2), of order 168, is not solvable and has no subgroup of order 60.
checks:
  scripts: [checks/orders_and_symmetric_groups.py]
  attack: {date: 2026-12-05, objections: 20, open: 0, note: "two rounds. Round 1 (5 December), a fresh attacker given only this file, read the whole lesson, re-derived every proof and solution and recomputed the concrete claims in its own Python; it found every statement, proof and stated answer correct and raised 10 objections on framing and side remarks: 1 error, 0 gaps, 3 unclear, 6 nits, all accepted and fixed. Round 2 (5 December), a second fresh attacker given only this file, examined the seven units changed in round 1 (among them the one unit with an error), every assumes reason, the techniques list and the section on techniques; it found all round-1 fixes correct and raised 10 objections: 0 errors, 0 gaps, 1 unclear, 9 nits, all accepted and fixed. Over both rounds none was rejected and none is disputed. The six units whose text changed in round 2 have not been re-examined"}
---

# Which finite groups are solvable. Special orders and the symmetric groups

Throughout, $G$ is a group with identity $e$, the trivial subgroup is written $1$, and the commutator of $x, y \in G$ is $[x,y] = xyx^{-1}y^{-1}$ ([[grp.solvable.commutator]]). $G' = [G,G]$ is the derived subgroup and $G^{(0)} = G$, $G^{(i+1)} = (G^{(i)})'$ is the derived series. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. For a prime $p$ dividing $|G|$, $n_p$ is the number of Sylow $p$-subgroups of $G$.

A group is *solvable* when it satisfies one, and so all, of the conditions of [[grp.solvable.solvable-group]]: (a) some $G^{(n)}$ is trivial; (b) $G$ has a series $G = G_0 \ge G_1 \ge \dots \ge G_n = 1$ with each $G_{i+1}$ normal in $G_i$ and each factor $G_i/G_{i+1}$ abelian (an *abelian series*); (c) for finite $G$, a composition series of $G$ has all its factors of prime order. The last lesson ([[lesson.grp.solvable.closure-properties]]) proved that subgroups and quotients of solvable groups are solvable, and that $G$ is solvable when a normal subgroup $N$ and the quotient $G/N$ both are.

This lesson asks which finite groups are solvable. Two kinds of answer are given. The first is by the order alone: $p$-groups, groups of order $pq$, $p^2q$ and $pqr$, every group of order below $60$, and, stated without proof, every group of order $p^aq^b$ (Burnside) and every group of odd order (Feit and Thompson). One lemma reduces each such claim to a claim about simple groups. The second answer is a family that is not solvable: $S_n$ and $A_n$ for $n \ge 5$, with $A_5$ the smallest non-solvable group of all.

## Two cases first

<!-- unit: kind=pair id=grp.solvable.pair-groups-of-order-20-and-42 check=attacked,script -->
**Every group of order 20 and every group of order 42.**

*Case 1: order $20 = 2^2 \cdot 5$.* Let $G$ be any group of order $20$. The number $n_5$ of Sylow $5$-subgroups divides the index $4$ and is $1$ modulo $5$ ([[grp.sylow.counting]]). The divisors of $4$ are $1, 2, 4$, and of these only $1$ is congruent to $1$ modulo $5$. So $n_5 = 1$, and the one Sylow $5$-subgroup $P$ is normal in $G$ ([[grp.sylow.normal-iff-unique]]). $P$ has prime order, so it is cyclic and abelian. The quotient $G/P$ has order $4 = 2^2$, so it is abelian ([[grp.pgroups.order-p-squared]]). Hence

$$G \ \ge\ P \ \ge\ 1$$

is an abelian series, with factors of orders $4$ and $5$, and $G$ is solvable. Nothing was assumed about $G$ beyond its order.

To see it in one group, take the maps $x \mapsto ax + b$ of the field $\mathbb{F}_5$ with $a \ne 0$, composed as maps ([[grp.zoo.f20]]). A map with $a \ne 1$ fixes the point $x_0 = b(1-a)^{-1}$, since $ax_0 + b = x_0$ is the same as $(1 - a)x_0 = b$; writing $x = x_0 + y$, the map becomes $y \mapsto ay$, so its order is the order of $a$ in $\mathbb{F}_5^\times$, which is $1$, $2$ or $4$. The elements of order $5$ are therefore the four translations $x \mapsto x + b$ with $b \ne 0$, and $P$ is the group $T$ of the five translations. The map $(x \mapsto ax + b) \mapsto a$ is a homomorphism onto $\mathbb{F}_5^\times$ with kernel $T$, so $G/T$ is isomorphic to $\mathbb{F}_5^\times$, which is cyclic of order $4$ with generator $2$ (its powers are $2, 4, 3, 1$).

*Case 2: order $42 = 2 \cdot 3 \cdot 7$.* Let $G$ be any group of order $42$. Now $n_7$ divides $6$ and is $1$ modulo $7$; the divisors of $6$ are $1, 2, 3, 6$, and only $1$ qualifies. So the Sylow $7$-subgroup $P$ is normal and cyclic of order $7$. The quotient $Q = G/P$ has order $6$. In $Q$, the number of Sylow $3$-subgroups divides $2$ and is $1$ modulo $3$, so it is $1$; the Sylow $3$-subgroup $R$ of $Q$ is normal, of order $3$, with $Q/R$ of order $2$. Let $M$ be the subgroup of $G$ containing $P$ with $M/P = R$ ([[grp.homs.correspondence]]); it is normal in $G$, of order $21$. Then

$$G \ \ge\ M \ \ge\ P \ \ge\ 1$$

has factors of orders $2$, $3$ and $7$, all cyclic, and $G$ is solvable.

In the affine maps $x \mapsto ax + b$ of $\mathbb{F}_7$ (order $7 \cdot 6 = 42$, [[grp.zoo.affine-group-of-fp]]) the same argument as in Case 1 shows that the elements of order $7$ are the six non-identity translations, so $P$ is the group of translations, and $G/P$ is isomorphic to $\mathbb{F}_7^\times$, cyclic of order $6$ with generator $3$.

**Prompt.** The two groups have different orders and were handled by the same steps. List the steps. Which prime was counted, and why that one? What was known about the quotient before the argument started? Would the same steps work for a group of order $60 = 2^2 \cdot 3 \cdot 5$?

<details>
<summary>What the two cases share</summary>

Both arguments have three steps.

1. *Count at the largest prime.* For the largest prime $r$ dividing the order, the allowed values of $n_r$ are divisors of the index that are $1$ modulo $r$. The index is a product of smaller primes, and here no divisor of it other than $1$ is $1$ modulo $r$. So the Sylow $r$-subgroup is normal. It has prime order, so it is abelian.
2. *The quotient has smaller order, of a kind already understood.* Order $4$ is a prime power; order $6$ is a product of two primes and the same count works inside it.
3. *Assemble.* Each case wrote down an abelian series through the normal subgroup found in step 1. Equivalently: a solvable normal subgroup with a solvable quotient gives a solvable group ([[grp.solvable.closure-properties]], part 3).

This is the pattern of the theorem on orders $pq$, $p^2q$ and $pqr$ below, and the reduction lemma, applied to the set of divisors of a fixed positive integer $n$, turns it into a principle: if every group whose order divides $n$, and is neither $1$ nor a prime, has a proper non-trivial normal subgroup, then every group whose order divides $n$ is solvable. Orders $1$ and $p$ must be left out of the hypothesis, since a group of prime order has no proper non-trivial normal subgroup; they do no harm, because such groups are abelian.

For order $60$ step 1 fails: $n_5$ divides $12$ and is $1$ modulo $5$, which allows $n_5 = 1$ and $n_5 = 6$. The second value occurs, in $A_5$, and $A_5$ is not solvable ([[grp.solvable.sn-not-solvable]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.solvable.p-groups-solvable check=attacked -->
**Theorem (finite $p$-groups are solvable).** Let $p$ be a prime and $G$ a group of order $p^n$. Then $G$ is solvable. More precisely, $G$ has a series $G = G_0 > G_1 > \dots > G_n = 1$ in which each $G_{i+1}$ is normal in $G_i$ of index $p$; so every composition factor of $G$ has order $p$.

Finiteness is used: Proof A inducts on the order, and Proof B builds its chain in $n$ steps from a fact about finite $p$-groups. Without it the statement fails ([[grp.solvable.false-infinite-p-group-is-solvable]]).

<!-- unit: kind=theorem id=grp.solvable.orders-pq-p2q-pqr-solvable check=attacked -->
**Theorem (orders $pq$, $p^2q$ and $pqr$).** Let $p$, $q$ and $r$ be primes, not necessarily distinct. Every group of order $pq$, of order $p^2q$ or of order $pqr$ is solvable.

<!-- unit: kind=theorem id=grp.solvable.solvable-orders-reduce-to-simple check=attacked -->
**Theorem (the reduction to simple groups).** Let $S$ be a set of positive integers that contains every positive divisor of each of its members. Then the following are equivalent:

1. every group whose order lies in $S$ is solvable;
2. no non-abelian simple group has its order in $S$.

The hypothesis on $S$ is used, and the lemma fails without it ([[grp.solvable.false-reduction-without-divisor-closure]]). Examples of such sets: $\lbrace 1, 2, \dots, m \rbrace$ for any $m$; the divisors of one integer $N$; the integers $p^cq^d$ with $c, d \ge 0$ for two primes $p, q$; the odd positive integers.

<!-- unit: kind=theorem id=grp.solvable.order-below-60-solvable check=attacked -->
**Theorem (orders below 60).** Every group of order less than $60$ is solvable.

<!-- unit: kind=theorem id=grp.solvable.an-perfect check=attacked,script -->
**Theorem (the 3-cycle identity; $A_n$ is perfect).** Let $n \ge 5$ and let $a, b, c, d, e$ be five distinct points of $\lbrace 1, \dots, n \rbrace$. Then

$$(a\,b\,c) = \big[(a\,b\,d),\ (a\,c\,e)\big].$$

Hence every $3$-cycle of $S_n$ is a commutator of two $3$-cycles, $A_n' = A_n$ (that is, $A_n$ is perfect, [[grp.solvable.perfect-group]]), and $S_n' = A_n$.

The five points must be distinct; with four points the identity has no room and the conclusion is false ([[grp.solvable.false-three-cycle-argument-with-four-points]]).

<!-- unit: kind=theorem id=grp.solvable.sn-not-solvable check=attacked,script -->
**Theorem ($S_n$ and $A_n$).** For $n \ge 5$ neither $S_n$ nor $A_n$ is solvable. For $n \le 4$ the group $S_n$ is solvable, of derived length $0, 1, 2, 3$ for $n = 1, 2, 3, 4$, and so is every subgroup of it, $A_n$ among them.

<!-- unit: kind=theorem id=grp.solvable.smallest-nonsolvable-group check=attacked,script -->
**Theorem (the smallest non-solvable group).** A non-solvable group of order at most $60$ has order exactly $60$ and is isomorphic to $A_5$. So, up to isomorphism, $A_5$ is the only non-solvable group of order at most $60$.

<!-- unit: kind=theorem id=grp.solvable.burnside-paqb check=attacked -->
**Theorem (Burnside's $p^aq^b$ theorem). Stated, not proved.** Let $p$ and $q$ be primes and $a, b \ge 0$. Every group of order $p^aq^b$ is solvable.

*What is proved in this lesson.* The theorem is equivalent to the statement that *no non-abelian simple group has order $p^aq^b$*. This is the reduction lemma, [[grp.solvable.solvable-orders-reduce-to-simple]], applied to the set $S$ of all integers $p^cq^d$ with $c, d \ge 0$: a positive divisor of $p^cq^d$ is again of that form, by unique factorisation, so $S$ satisfies the hypothesis of the lemma. The cases $b = 0$ (a $p$-group), $p^1q^1$ and $p^2q^1$ are proved in this lesson by other means.

*What a proof needs.* Suppose $G$ is a non-abelian simple group of order $p^aq^b$. The first step is elementary and is Exercise 18: a non-identity element $z$ in the centre of a Sylow $q$-subgroup has a conjugacy class whose size is a power $p^k$ of $p$, and $k \ge 1$ because a non-abelian simple group has trivial centre. The second step is a lemma of Burnside: a finite group with a conjugacy class of size $p^k$, $k \ge 1$, for a prime $p$, is not simple. Burnside's proof of the lemma (1904) uses the complex characters of the finite group and the arithmetic of algebraic integers; it is not given in this library, which introduces characters only in outline ([[grp.extensions.maschke]]). Proofs that avoid characters were found later and are longer.

*Where it stops.* The theorem is about two primes. With three primes it is false: $A_5$ has order $2^2 \cdot 3 \cdot 5$ ([[grp.solvable.false-three-primes-always-solvable]]).

<!-- unit: kind=theorem id=grp.solvable.feit-thompson check=attacked -->
**Theorem (the odd order theorem of Feit and Thompson). Stated, not proved.** Every finite group of odd order is solvable.

*The form for simple groups.* Equivalently: **every non-abelian finite simple group has even order**, and so, by Cauchy's theorem ([[grp.actions.cauchy]]), contains an element of order $2$. That the forms are equivalent is proved below as [[grp.solvable.odd-order-equivalent-forms]]; the proof uses neither form.

*What is proved in this lesson.* The equivalence of the forms, and the reduction it rests on: a counterexample of least order would be a non-abelian simple group of odd order all of whose proper subgroups are solvable. (If a group $G$ of odd order had a normal subgroup $N$ with $1 < N < G$, then $N$ and $G/N$ would have odd order smaller than $|G|$, so would be solvable by minimality, and so would $G$; a simple group of odd order that is abelian has prime order and is solvable; and every proper subgroup has odd order smaller than $|G|$.) What is not proved here, and is the whole difficulty, is that such a group cannot exist.

*What the proof needs.* Walter Feit and John Thompson published the proof in 1963; it fills a whole issue of a journal, about 255 pages. It studies the maximal subgroups of a minimal counterexample, which are solvable by minimality, in great detail, and combines that analysis with the character theory of finite groups. A complete machine-checked version of the proof was finished in 2012. This lesson does not sketch the argument.

<!-- unit: kind=theorem id=grp.solvable.odd-order-equivalent-forms check=attacked -->
**Theorem (forms of the odd order theorem).** The following three statements are equivalent, and the proof of their equivalence assumes none of them.

1. Every finite group of odd order is solvable.
2. Every non-abelian finite simple group has even order.
3. Every non-abelian finite simple group contains an element of order $2$.

Since statement 1 is the theorem of Feit and Thompson ([[grp.solvable.feit-thompson]]), all three are true. The word "non-abelian" cannot be dropped from 2: every cyclic group of odd prime order is simple ([[grp.solvable.false-every-simple-group-has-even-order]]).

## Proofs

<!-- unit: kind=proof id=grp.solvable.p-groups-solvable.proof-induct-through-the-centre of=grp.solvable.p-groups-solvable check=attacked -->
**Proof A for $p$-groups: induct through the centre.**

*Idea.* The centre of a non-trivial $p$-group is a non-trivial abelian normal subgroup. Divide by it, apply induction to the smaller quotient, and assemble.

*Proof.* By strong induction on $n$, where $|G| = p^n$. If $n = 0$ then $G = 1$, which is solvable. Let $n \ge 1$ and suppose every group of order $p^m$ with $m < n$ is solvable. The centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]), so $|G/Z(G)| = p^m$ with $m < n$, and $G/Z(G)$ is solvable by the induction hypothesis. The centre is abelian, hence solvable, and it is normal in $G$ because $gzg^{-1} = z$ for every $z \in Z(G)$. So $G$ is solvable by part 3 of [[grp.solvable.closure-properties]].

For the more precise statement: an abelian series of a finite group refines to one whose factors have prime order (Proof B of [[grp.solvable.solvable-equivalent-definitions]]), and here every factor has order a power of $p$, so each factor of the refined series has order $p$; its length is then $n$, because the orders of the factors multiply to $p^n$. Finally, any composition factor $H/K$ of $G$, from any composition series, is a simple group whose order divides $p^n$ by Lagrange's theorem; its centre is a non-trivial normal subgroup ([[grp.pgroups.centre-nontrivial]]), so it is the whole factor, which is therefore abelian, and an abelian simple group has prime order, here $p$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.solvable.closure-properties]], [[grp.solvable.solvable-equivalent-definitions]], [[grp.cosets.lagrange]], [[grp.solvable.solvable-simple-is-prime-order]].
*Packaging.* Strong induction on $n$.

<!-- unit: kind=proof id=grp.solvable.p-groups-solvable.proof-chain-of-normal-subgroups-of-every-order of=grp.solvable.p-groups-solvable check=attacked -->
**Proof B for $p$-groups: a chain of subgroups of index $p$.**

*Idea.* A group of order $p^m$ with $m \ge 1$ has a normal subgroup of index $p$. Take one, then one inside it, and so on: the chain has factors of order $p$, which are cyclic.

*Proof.* Put $G_0 = G$. Suppose $G_i$ has been chosen, of order $p^{n-i}$ with $i < n$. By [[grp.pgroups.subgroups-of-every-order]], applied to the group $G_i$, there is a subgroup $G_{i+1}$ normal in $G_i$ of order $p^{n-i-1}$. After $n$ steps $G_n$ has order $1$. Each factor $G_i/G_{i+1}$ has order $p$, so it is cyclic ([[grp.cosets.lagrange]]: a group of prime order is generated by any non-identity element) and in particular abelian. So $G = G_0 > G_1 > \dots > G_n = 1$ is an abelian series with factors of order $p$, which gives the solvability of $G$ and the series of the theorem. For the last clause: any composition factor of $G$, from any composition series, is a simple group of order dividing $p^n$, so a simple $p$-group; it is abelian because its centre is non-trivial ([[grp.pgroups.centre-nontrivial]]) and normal, and an abelian simple group has prime order, here $p$. $\blacksquare$

*Uses.* [[grp.pgroups.subgroups-of-every-order]], [[grp.cosets.lagrange]], [[grp.pgroups.centre-nontrivial]], [[grp.solvable.solvable-simple-is-prime-order]], definition (b) of [[grp.solvable.solvable-group]].
*Packaging.* Direct; a construction in $n$ steps.

**Comparing the two proofs.** Proof A uses the centre and the closure of solvable groups under extensions; it is the template of this whole lesson (find a solvable normal subgroup, induct on the quotient). Proof B does not need the closure theorem at all: it writes down an abelian series. But it borrows a stronger fact about $p$-groups, whose usual proof is itself an induction through the centre, so the two proofs are closer than they look: the work done by the centre is in Proof A in plain view and in Proof B inside a citation. Each idea leads further. Repeating Proof A's step (divide by the centre) without stopping gives the upper central series, and that it reaches $G$ is the statement that finite $p$-groups are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]). Proof B's chain can even be chosen with every term normal in $G$ (take a subgroup $Z$ of order $p$ inside the centre, which is normal in $G$, choose such a chain for $G/Z$ by induction, and lift it through the correspondence theorem), which is the statement that finite $p$-groups are supersolvable ([[grp.solvable.supersolvable-group]]).

<!-- unit: kind=proof id=grp.solvable.orders-pq-p2q-pqr-solvable.proof-normal-sylow-and-small-quotient of=grp.solvable.orders-pq-p2q-pqr-solvable check=attacked -->
**Proof of the theorem on orders $pq$, $p^2q$ and $pqr$: a normal Sylow subgroup and a smaller quotient.**

*Idea.* In each case the Sylow theory gives a normal Sylow subgroup. It is a $p$-group, and the quotient has an order of a shape already handled.

*Repeated primes.* If two or three of the primes coincide, the order is $p^2$ or $p^3$ (a $p$-group, solvable by [[grp.solvable.p-groups-solvable]]) or, for $pqr$ with exactly two equal primes, of the shape $p^2q$ with $p \ne q$. So assume the primes in each shape are distinct.

*Order $pq$ with $p < q$.* The number $n_q$ divides the index $p$ and is $1$ modulo $q$ ([[grp.sylow.counting]]). Its possible values are $1$ and $p$, and $p$ is not $1$ modulo $q$ because $1 < p < q$. So $n_q = 1$ and the Sylow $q$-subgroup $Q$ is normal ([[grp.sylow.normal-iff-unique]]). $Q$ has order $q$ and $G/Q$ has order $p$; both have prime order, so both are cyclic. By part 3 of [[grp.solvable.closure-properties]], $G$ is solvable.

*Order $p^2q$ with $p \ne q$.* By [[grp.sylow.order-p2q]], $G$ has a normal Sylow subgroup $P$. Either $|P| = p^2$ and $|G/P| = q$, or $|P| = q$ and $|G/P| = p^2$. In both cases $P$ and $G/P$ are groups of prime power order, solvable by [[grp.solvable.p-groups-solvable]], and $G$ is solvable by part 3 of the closure theorem.

*Order $pqr$ with $p, q, r$ distinct.* By [[grp.sylow.order-pqr]], $G$ has a normal Sylow subgroup $P$, of prime order. The quotient $G/P$ has order the product of the two other primes, which are distinct, so it is solvable by the case $pq$. $P$ is cyclic. So $G$ is solvable. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]], [[grp.solvable.p-groups-solvable]], [[grp.solvable.closure-properties]].
*Packaging.* Direct, by cases; the case $pqr$ uses the case $pq$.

A second packaging of the same idea: the set of integers of the forms $p^n$ ($n \ge 0$), $pq$, $p^2q$ and $pqr$ (primes arbitrary) contains every divisor of each of its members, and no group with such an order is simple unless it has prime order: a $p$-group of order at least $p^2$ has a non-trivial centre, proper unless the group is abelian, and then a proper non-trivial subgroup; the other orders give a proper normal Sylow subgroup by the Sylow results cited above. The reduction lemma then gives the theorem in one line. The two packagings use the same facts; the second only moves the induction into the lemma.

<!-- unit: kind=proof id=grp.solvable.solvable-orders-reduce-to-simple.proof-induct-on-the-order of=grp.solvable.solvable-orders-reduce-to-simple check=attacked -->
**Proof of the reduction lemma: induct on the order.**

*Idea.* A group that is not simple splits into a normal subgroup and a quotient, both of smaller order dividing the original; a set closed under divisors contains their orders. So the only groups that can block solvability are simple ones.

*1 implies 2.* A non-abelian simple group is not solvable ([[grp.solvable.solvable-simple-is-prime-order]]: a simple solvable group is cyclic of prime order, so abelian). If one had order in $S$, statement 1 would fail.

*2 implies 1.* We show by strong induction on $m$ that every group of order $m \in S$ is solvable. Let $G$ have order $m \in S$ and suppose every group whose order is a member of $S$ smaller than $m$ is solvable. If $G = 1$ it is solvable. If $G$ is simple, statement 2 says it is not non-abelian, so it is abelian and therefore solvable. Otherwise $G$ is non-trivial and not simple, so it has a normal subgroup $N$ with $1 < N < G$. By Lagrange's theorem $|N|$ and $|G/N| = |G|/|N|$ divide $m$, so they lie in $S$ by the hypothesis on $S$, and both are smaller than $m$ because $N \ne 1$ and $N \ne G$. By the induction hypothesis $N$ and $G/N$ are solvable, and by part 3 of [[grp.solvable.closure-properties]] so is $G$. $\blacksquare$

*Uses.* [[grp.solvable.solvable-simple-is-prime-order]], [[grp.solvable.closure-properties]], [[grp.cosets.lagrange]], [[grp.homs.simple-group]].
*Packaging.* The first implication by contraposition; the second by strong induction on the order. The same induction is often written as a minimal counterexample (a non-solvable group of least order in $S$ must be simple); that is the same idea in other packaging.

<!-- unit: kind=proof id=grp.solvable.order-below-60-solvable.proof-composition-factors-have-smaller-order of=grp.solvable.order-below-60-solvable check=attacked -->
**Proof A for orders below 60: look at all composition factors at once.**

*Idea.* A composition factor of $G$ is a simple group whose order divides $|G|$. Below $60$ the only simple groups are the groups of prime order.

*Proof.* Let $|G| < 60$. $G$ is finite, so it has a composition series $G = G_0 > G_1 > \dots > G_k = 1$ ([[grp.series.composition-series]]), each factor $G_i/G_{i+1}$ simple. The order of $G_i/G_{i+1}$ divides $|G_i|$, which divides $|G|$, by Lagrange's theorem; so it is less than $60$. By [[grp.sylow.no-simple-below-60]] no non-abelian simple group has order less than $60$, so each factor is an abelian simple group, and an abelian simple group has prime order ([[grp.solvable.solvable-simple-is-prime-order]]). So $G$ has a composition series whose factors all have prime order, which is definition (c) of [[grp.solvable.solvable-group]]. $\blacksquare$

*Uses.* [[grp.series.composition-series]], [[grp.cosets.lagrange]], [[grp.sylow.no-simple-below-60]], [[grp.solvable.solvable-simple-is-prime-order]], [[grp.solvable.solvable-equivalent-definitions]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple of=grp.solvable.order-below-60-solvable check=attacked -->
**Proof B for orders below 60: a smallest counterexample would be simple.**

*Idea.* Take a non-solvable group of least order below $60$. Splitting it along a normal subgroup would give two smaller solvable pieces, so it cannot be split: it is simple, which the Sylow cluster rules out.

*Proof.* Suppose some group of order less than $60$ is not solvable, and let $G$ be one of least order. $G$ is not trivial. If $G$ had a normal subgroup $N$ with $1 < N < G$, then $N$ and $G/N$ would have orders less than $|G|$, so both would be solvable by the choice of $G$, and $G$ would be solvable by part 3 of [[grp.solvable.closure-properties]]. So $G$ is simple. It is not abelian, since abelian groups are solvable. So $G$ is a non-abelian simple group of order less than $60$, which [[grp.sylow.no-simple-below-60]] says does not exist. $\blacksquare$

*Uses.* [[grp.solvable.closure-properties]], [[grp.sylow.no-simple-below-60]].
*Packaging.* Minimal counterexample. It is the reduction lemma for $S = \lbrace 1, \dots, 59 \rbrace$, with the induction written as a least counterexample.

**Comparing the two proofs.** All the depth is in one input, the absence of non-abelian simple groups below $60$, and both proofs use it once. Proof B asks only about one group, the hypothetical counterexample, and needs nothing about series beyond part 3 of the closure theorem. Proof A asks about every composition factor at once and needs neither induction nor the closure theorem; instead it needs the existence of composition series and the equivalence of definition (c). Proof A shows more: in a group of order below $60$ every composition series has factors cyclic of prime order, and since their orders multiply to $|G|$, they are determined by the order: one $C_p$ for each prime factor $p$ of $|G|$, counted with multiplicity. Both proofs generalise, with one change each, to any set $S$ of orders closed under divisors in which no non-abelian simple group has its order: in Proof A every composition factor, and in Proof B each of $N$ and $G/N$, has order dividing $|G|$ by Lagrange's theorem, so in $S$; in Proof A each factor is then abelian simple and of prime order, and in Proof B both pieces are solvable by the choice of $G$. Proof B's form, a least counterexample, is the one in which the reduction lemma, Burnside's theorem and the odd order theorem are usually organised.

<!-- unit: kind=proof id=grp.solvable.an-perfect.proof-three-cycle-identity of=grp.solvable.an-perfect check=attacked,script -->
**Proof that $A_n$ is perfect: compute one commutator and spread it.**

*Idea.* Check the identity point by point. It expresses each generator of $A_n$ as a commutator of two elements of $A_n$, so $A_n'$ contains a generating set of $A_n$.

*The identity.* Put $x = (a\,b\,d)$ and $y = (a\,c\,e)$, so $x^{-1} = (a\,d\,b)$ and $y^{-1} = (a\,e\,c)$. The commutator $[x,y] = x\,y\,x^{-1}\,y^{-1}$ is applied right to left: first $y^{-1}$, then $x^{-1}$, then $y$, then $x$. Follow each of the five points.

- $a$: $y^{-1}$ sends it to $e$; $x^{-1}$ fixes $e$; $y$ sends $e$ to $a$; $x$ sends $a$ to $b$. So $a \mapsto b$.
- $b$: $y^{-1}$ fixes $b$; $x^{-1}$ sends $b$ to $a$; $y$ sends $a$ to $c$; $x$ fixes $c$. So $b \mapsto c$.
- $c$: $y^{-1}$ sends $c$ to $a$; $x^{-1}$ sends $a$ to $d$; $y$ fixes $d$; $x$ sends $d$ to $a$. So $c \mapsto a$.
- $d$: $y^{-1}$ fixes $d$; $x^{-1}$ sends $d$ to $b$; $y$ fixes $b$; $x$ sends $b$ to $d$. So $d \mapsto d$.
- $e$: $y^{-1}$ sends $e$ to $c$; $x^{-1}$ fixes $c$; $y$ sends $c$ to $e$; $x$ fixes $e$. So $e \mapsto e$.

Every other point is fixed by $x$ and $y$. So $[x,y] = (a\,b\,c)$. Each "fixes" in this list uses that the five points are distinct: for instance $y$ fixes $d$ because $d \notin \lbrace a, c, e \rbrace$.

*$A_n$ is perfect.* Let $n \ge 5$. Any $3$-cycle $(a\,b\,c)$ of $S_n$ leaves at least two points $d, e$ unmoved, and the identity writes it as a commutator of the $3$-cycles $(a\,b\,d)$ and $(a\,c\,e)$, which are even and so lie in $A_n$. Hence every $3$-cycle lies in $A_n'$. Since $A_n$ is generated by its $3$-cycles ([[grp.permutations.an-generated-by-3-cycles]]) and $A_n'$ is a subgroup, $A_n \le A_n'$; the other inclusion holds by definition. So $A_n' = A_n$.

*$S_n' = A_n$.* $A_n$ is the kernel of the sign ([[grp.permutations.sign]]), so $S_n/A_n$ has order $2$ and is abelian, and $S_n' \le A_n$ by [[grp.solvable.abelian-quotient-criterion]]. Conversely $A_n = A_n' \le S_n'$, because the derived subgroup of a subgroup lies in the derived subgroup of the group ([[grp.solvable.derived-subgroup-functorial]]). $\blacksquare$

*A second route to the middle step, with one instance.* $A_n'$ is characteristic in $A_n$, which is normal in $S_n$, so $A_n'$ is normal in $S_n$. It contains $(1\,2\,3) = [(1\,2\,4), (1\,3\,5)]$. Conjugating by $\sigma \in S_n$ relabels the entries of a cycle, and the $3$-cycles form one class of $S_n$ ([[grp.permutations.conjugacy-is-cycle-type]]); so $A_n'$ contains every $3$-cycle. This is the same identity used once, with the relabelling doing the work of the letters $a, \dots, e$.

*Uses.* [[grp.permutations.an-generated-by-3-cycles]], [[grp.permutations.sign]], [[grp.solvable.abelian-quotient-criterion]], [[grp.solvable.derived-subgroup-functorial]]; for the second route [[grp.permutations.conjugacy-is-cycle-type]] and [[grp.homs.characteristic-subgroup]].
*Packaging.* Direct computation.

<!-- unit: kind=proof id=grp.solvable.sn-not-solvable.proof-derived-series-stalls-at-an of=grp.solvable.sn-not-solvable check=attacked,script -->
**Proof A for $S_n$: the derived series stops at $A_n$.**

*Idea.* Compute the derived series. For $n \ge 5$ it reaches $A_n$ in one step and then stays there.

*Proof.* Let $n \ge 5$. By [[grp.solvable.an-perfect]], $S_n^{(1)} = A_n$ and $A_n' = A_n$, so by induction $S_n^{(k)} = A_n$ for every $k \ge 1$. $A_n$ is not trivial (it has order $n!/2 \ge 60$), so no term of the derived series of $S_n$ is trivial and $S_n$ is not solvable, by definition (a). The derived series of $A_n$ is constant at $A_n$, so $A_n$ is not solvable either.

For $n \le 4$: $S_1$ is trivial, of derived length $0$. $S_2$ has order $2$, abelian and non-trivial, of derived length $1$. $S_3' = A_3$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]), which has order $3$ and is abelian, so the derived series is $S_3 > A_3 > 1$ and the derived length is $2$. The derived series of $S_4$ is $S_4 > A_4 > V_4 > 1$ ([[grp.solvable.eg-derived-series-of-s4]]), of length $3$. Subgroups of solvable groups are solvable (part 1 of [[grp.solvable.closure-properties]]). $\blacksquare$

*Uses.* [[grp.solvable.an-perfect]], [[grp.solvable.eg-derived-series-of-s4]], [[grp.solvable.eg-derived-subgroup-of-symmetric-groups]], [[grp.solvable.closure-properties]].
*Packaging.* Direct computation; induction on $k$.

<!-- unit: kind=proof id=grp.solvable.sn-not-solvable.proof-an-is-a-simple-composition-factor of=grp.solvable.sn-not-solvable check=attacked,script -->
**Proof B for $S_n$: $A_n$ is a non-abelian simple subgroup.**

*Idea.* A solvable group has no non-abelian simple subgroup, and $A_n$ is one. No commutator is computed.

*Proof.* Let $n \ge 5$. $A_n$ is simple ([[grp.permutations.an-simple]]). It is not abelian: $(1\,2\,3)(1\,2\,4) = (1\,3)(2\,4)$ while $(1\,2\,4)(1\,2\,3) = (1\,4)(2\,3)$. A simple solvable group has prime order ([[grp.solvable.solvable-simple-is-prime-order]]), so $A_n$ is not solvable. $S_n$ contains $A_n$, and a subgroup of a solvable group is solvable, so $S_n$ is not solvable. In the language of [[grp.solvable.nonsolvable-section-criterion]]: $S_n > A_n > 1$ is a composition series whose factor $A_n/1$ is non-abelian simple. $\blacksquare$

*Uses.* [[grp.permutations.an-simple]], [[grp.solvable.solvable-simple-is-prime-order]], [[grp.solvable.closure-properties]], [[grp.solvable.nonsolvable-section-criterion]].
*Packaging.* Contrapositive of part 1 of the closure theorem.

<!-- unit: kind=proof id=grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients of=grp.solvable.sn-not-solvable check=attacked -->
**Proof C for $S_n$: no abelian quotient can kill a 3-cycle.**

*Idea.* If a group $H$ of permutations contains every $3$-cycle and $H/N$ is abelian, then $N$ contains every commutator of $H$, and by the identity every $3$-cycle is one. So the $3$-cycles pass down any chain of subgroups with abelian factors, which therefore never reaches $1$.

*Proof.* Let $n \ge 5$. *Claim:* if $H \le S_n$ contains every $3$-cycle and $N \trianglelefteq H$ with $H/N$ abelian, then $N$ contains every $3$-cycle. Indeed $H' \le N$ by [[grp.solvable.abelian-quotient-criterion]]. Given a $3$-cycle $(a\,b\,c)$, choose two further points $d, e$; the $3$-cycles $(a\,b\,d)$ and $(a\,c\,e)$ lie in $H$, so $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)] \in H' \le N$.

Now let $H$ be a subgroup of $S_n$ that contains every $3$-cycle (for instance $H = S_n$ or $H = A_n$), and let $H = H_0 \ge H_1 \ge \dots \ge H_k$ be any chain of subgroups with each $H_{i+1}$ normal in $H_i$ and each $H_i/H_{i+1}$ abelian. By the claim and induction on $i$, every $H_i$ contains every $3$-cycle; so $H_k \ne 1$. Hence no such chain ends in $1$: $H$ has no abelian series, and by definition (b) it is not solvable. $\blacksquare$

*Uses.* [[grp.solvable.an-perfect]] (the identity only), [[grp.solvable.abelian-quotient-criterion]], definition (b) of [[grp.solvable.solvable-group]].
*Packaging.* Induction along an arbitrary chain of subgroups with abelian factors.

**Comparing the three proofs.** Proofs A and C rest on the same identity, so they count as one idea in two packagings. A computes the derived series exactly, and for that it needs that the $3$-cycles generate $A_n$. C needs less: it never computes a derived subgroup and does not use that the $3$-cycles generate $A_n$; it runs down an arbitrary chain of subgroups with abelian factors and shows directly that every term keeps all the $3$-cycles. Its conclusion is no stronger than A's: a subgroup of $S_n$ containing every $3$-cycle contains $A_n$, which they generate, and $A_n$ has index $2$, so the subgroup is $A_n$ or $S_n$, the two groups A already handles. C's form, a chain of abelian steps that never loses the $3$-cycles, is the one met in the theory of equations, where one must show that no chain of abelian steps leads from $S_5$ to $1$. Proof B is a different idea. It knows nothing about commutators and uses a much harder theorem, the simplicity of $A_n$. In return it shows exactly what blocks solvability: the composition factors of $S_n$ are $C_2$ and $A_n$, and the second is a non-abelian simple group. Each idea generalises in its own direction: writing generators as commutators proves other groups perfect (the special linear groups $SL_n(F)$ over a field $F$, through transvections, [[grp.linear.transvections-generate]], with two small exceptions: $SL_2(\mathbb{F}_2)$ and $SL_2(\mathbb{F}_3)$ are not perfect, their derived subgroups having orders $3$ and $8$); finding a non-abelian simple section proves any group containing one non-solvable, for instance every group with a subgroup isomorphic to $A_5$.

<!-- unit: kind=proof id=grp.solvable.smallest-nonsolvable-group.proof-reduce-to-a-simple-group-of-order-60 of=grp.solvable.smallest-nonsolvable-group check=attacked -->
**Proof of the theorem on the smallest non-solvable group: a proper normal subgroup would split it.**

*Idea.* A non-solvable group of order $60$ cannot have a proper non-trivial normal subgroup, since both pieces would have order below $60$. So it is simple, and the simple groups of order $60$ are known.

*Proof.* Let $G$ be non-solvable with $|G| \le 60$. By [[grp.solvable.order-below-60-solvable]], $|G| = 60$. If $G$ had a normal subgroup $N$ with $1 < N < G$, then $|N|$ and $|G/N|$ would be less than $60$, so $N$ and $G/N$ would be solvable by the same theorem, and $G$ would be solvable by part 3 of [[grp.solvable.closure-properties]]. So $G$ is simple, and it is not abelian. By [[grp.sylow.simple-of-order-60]], $G \cong A_5$. Conversely $A_5$ has order $60$ and is not solvable ([[grp.solvable.sn-not-solvable]]). $\blacksquare$

*Uses.* [[grp.solvable.order-below-60-solvable]], [[grp.solvable.closure-properties]], [[grp.sylow.simple-of-order-60]], [[grp.solvable.sn-not-solvable]].
*Packaging.* Contradiction for the simplicity; then a citation. Exercise 9 gives a second route through a composition series.

<!-- unit: kind=proof id=grp.solvable.odd-order-equivalent-forms.proof-apply-the-reduction of=grp.solvable.odd-order-equivalent-forms check=attacked -->
**Proof of the equivalence of the forms: the reduction lemma on the odd integers.**

*Idea.* The odd positive integers are closed under taking divisors, so the reduction lemma applies to them. Cauchy's theorem and Lagrange's theorem turn "even order" into "has an element of order $2$" and back.

*Proof.* *1 implies 2.* Let $G$ be a non-abelian finite simple group. It is not solvable ([[grp.solvable.solvable-simple-is-prime-order]]), so by statement 1 its order is not odd.

*2 implies 1.* Let $S$ be the set of odd positive integers. Every positive divisor of an odd integer is odd, so $S$ satisfies the hypothesis of [[grp.solvable.solvable-orders-reduce-to-simple]]. Statement 2 says that no non-abelian simple group has order in $S$. By the lemma, every group with order in $S$, that is every finite group of odd order, is solvable.

*2 implies 3.* If $|G|$ is even, the prime $2$ divides $|G|$ and $G$ has an element of order $2$ by Cauchy's theorem ([[grp.actions.cauchy]]).

*3 implies 2.* An element of order $2$ generates a subgroup of order $2$, and $2$ divides $|G|$ by Lagrange's theorem. $\blacksquare$

*Uses.* [[grp.solvable.solvable-orders-reduce-to-simple]], [[grp.solvable.solvable-simple-is-prime-order]], [[grp.actions.cauchy]], [[grp.cosets.lagrange]].
*Packaging.* A cycle of implications, $1 \Rightarrow 2 \Rightarrow 1$ and $2 \Leftrightarrow 3$. None of the three statements is assumed anywhere in it.

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-derived-series-of-s5 check=attacked,script -->
**Example: the derived series of $S_5$.**

$S_5$ has order $120$. Its derived subgroup is $A_5$, of order $60$: every commutator is even, since the sign of $[x,y]$ is $\operatorname{sgn}(x)\operatorname{sgn}(y)\operatorname{sgn}(x)^{-1}\operatorname{sgn}(y)^{-1} = 1$, and every $3$-cycle is a commutator, so $S_5'$ contains the subgroup generated by the $3$-cycles, which is $A_5$.

Next, $A_5' = A_5$. One instance of the identity is enough: $(1\,2\,3) = [(1\,2\,4), (1\,3\,5)]$, with both entries in $A_5$, so $A_5'$ contains $(1\,2\,3)$. $A_5'$ is normal in $S_5$, being characteristic in the normal subgroup $A_5$. The twenty $3$-cycles of $S_5$ form one conjugacy class, so $A_5'$ contains all twenty, and they generate $A_5$. The derived series is therefore

$$S_5 \ >\ A_5 \ =\ A_5 \ =\ A_5 \ =\ \cdots,$$

with orders $120, 60, 60, \dots$, and it never reaches $1$. In the language of [[grp.solvable.solvable-residual]], the solvable residual of $S_5$ is $A_5$: the smallest normal subgroup with solvable quotient.

Compare $S_4 > A_4 > V_4 > 1$ ([[grp.solvable.eg-derived-series-of-s4]]). The difference lies at the second step: in $A_4$ there is no room for the identity, and $A_4' = V_4$ is smaller than $A_4$ ([[grp.solvable.false-three-cycle-argument-with-four-points]]).

<!-- unit: kind=example id=grp.solvable.eg-orders-below-60-by-shape check=attacked,script -->
**Example: the orders below 60, sorted by the rule that settles them.**

Sort the integers $1, \dots, 59$ by the shape of their factorisation into primes ($p, q, r$ distinct).

- $1$: the trivial group.
- $p^n$ with $n \ge 1$ (25 orders): $2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59$. Settled by [[grp.solvable.p-groups-solvable]].
- $pq$ (17 orders): $6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58$.
- $p^2q$ (8 orders): $12, 18, 20, 28, 44, 45, 50, 52$.
- $pqr$ (2 orders): $30, 42$.
- None of these shapes (6 orders): $24 = 2^3 \cdot 3$, $36 = 2^2 \cdot 3^2$, $40 = 2^3 \cdot 5$, $48 = 2^4 \cdot 3$, $54 = 2 \cdot 3^3$, $56 = 2^3 \cdot 7$.

The shapes $pq$, $p^2q$ and $pqr$ are settled by [[grp.solvable.orders-pq-p2q-pqr-solvable]]. The six left over need more. Each of them has exactly two prime divisors, so Burnside's theorem ([[grp.solvable.burnside-paqb]]) covers all six; without it, the theorem on orders below $60$ settles them through the Sylow cluster, and Exercises 6 and 7 settle them directly by Sylow arguments. The only orders below $60$ with three distinct prime divisors are $30$ and $42$, both square-free. The next order with three prime divisors is $60 = 2^2 \cdot 3 \cdot 5$, the order of $A_5$; it is the first order not of the form $p^aq^b$ or $pqr$, and the first at which a non-solvable group appears.

The same table, sorted instead by the argument that excludes a simple group of each order, is [[grp.sylow.eg-table-below-60]].

<!-- unit: kind=false-statement id=grp.solvable.false-three-primes-always-solvable check=attacked,script -->
**False: "a finite group whose order has at most three distinct prime divisors is solvable."**

*Why it is tempting.* Groups of order $p^aq^b$ are solvable (Burnside), and so are groups of order $pqr$. A third prime seems a small step from two, and order $pqr$ already has three.

*Witness.* $A_5$, of order $60 = 2^2 \cdot 3 \cdot 5$, which has exactly three distinct prime divisors, is not solvable ([[grp.solvable.sn-not-solvable]]). (Counted with multiplicity, $60$ has four prime factors; read that way the statement is a different one, and true: the orders with at most three prime factors so counted are $1$, $p$, $p^2$, $p^3$, $pq$, $p^2q$ and $pqr$, all settled in this lesson.)

*Where the tempting argument fails.* The proof for $pqr$ counts Sylow subgroups and uses that the order is a product of three distinct primes, with no bound on their size. $60 = 2^2 \cdot 3 \cdot 5$ is not of that form, since $2$ occurs twice, and at $60$ the count allows $n_5 = 6$, which $A_5$ realises. Burnside's argument needs a conjugacy class whose size is a power of a single prime, larger than $1$ (Exercise 18). With two primes, a central element of a Sylow subgroup for one prime has class size a power of the other. With three primes no such class need exist: the classes of $A_5$ have sizes $1, 12, 12, 15, 20$ ([[grp.zoo.a5-classes]]), and none of $12 = 2^2 \cdot 3$, $15 = 3 \cdot 5$, $20 = 2^2 \cdot 5$ is a prime power.

<!-- unit: kind=false-statement id=grp.solvable.false-three-cycle-argument-with-four-points check=attacked,script -->
**False: "the commutator argument for $A_n$ also works for $n = 4$, so $A_4$ is perfect."**

*Why it is tempting.* $A_4$ is generated by its $3$-cycles, just as $A_n$ is, and the argument for $A_n$ only seems to need a supply of $3$-cycles to write each $3$-cycle as a commutator.

*Witness.* In $A_4$, every commutator of two $3$-cycles lies in $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$: of the $64$ ordered pairs of the eight $3$-cycles, every one gives an element of $V_4$, and every element of $V_4$ occurs. The reason is that $V_4$ is normal in $A_4$ with quotient of order $3$, which is abelian, so all commutators of $A_4$ lie in $V_4$. In fact $A_4' = V_4$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]), and $A_4$ is not perfect.

*Where the argument fails.* The identity $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$ needs five distinct points. With four, the only choice is $e = d$, and then, for example, $[(1\,2\,4), (1\,3\,4)] = (1\,4)(2\,3)$. In the point-by-point check of the identity, the line for $c$ used that $y = (a\,c\,e)$ fixes $d$; with $e = d$ the cycle $y$ moves $d$, and $c$ is sent to $b$ instead of $a$.

<!-- unit: kind=false-statement id=grp.solvable.false-solvable-proper-subgroups-imply-solvable check=attacked,script -->
**False: "a finite group all of whose proper subgroups are solvable is solvable."**

*Why it is tempting.* Solvability is assembled from smaller pieces, and an induction on the order seems to supply every smaller piece as solvable.

*Witness.* $A_5$. Its $59$ subgroups have orders $1, 2, 3, 4, 5, 6, 10, 12$ and $60$ ([[grp.zoo.a5-subgroups]]); every proper one has order less than $60$, so it is solvable by [[grp.solvable.order-below-60-solvable]]. $A_5$ itself is not solvable.

*Where the argument fails.* The closure theorem assembles a group from a *normal* subgroup and its quotient, not from arbitrary subgroups. A simple group has no proper non-trivial normal subgroup, so knowing its subgroups gives no handle on it. What is true is Exercise 13: such a group, if not solvable, is perfect, and its quotient by its largest solvable normal subgroup is non-abelian simple.

<!-- unit: kind=false-statement id=grp.solvable.false-nonsolvable-contains-a5 check=attacked,script -->
**False: "every non-solvable finite group has a subgroup isomorphic to $A_5$."**

*Why it is tempting.* $A_5$ is the smallest non-solvable group, and every non-solvable group met so far ($S_n$ and $A_n$ for $n \ge 5$, $A_5 \times C_k$) contains a copy of it.

*Witness.* The group $GL_3(\mathbb{F}_2)$ of invertible $3 \times 3$ matrices over the field with two elements. Its order is $(2^3 - 1)(2^3 - 2)(2^3 - 4) = 7 \cdot 6 \cdot 4 = 168 = 2^3 \cdot 3 \cdot 7$ (choose the rows one at a time, each outside the span of the earlier ones). It is simple: its conjugacy classes have sizes $1, 21, 24, 24, 42, 56$, and the normal closure of every element other than $e$ is the whole group (the script checks this directly; [[grp.zoo.psl2-f7-classes-and-simplicity]] proves it for the isomorphic group $PSL_2(\mathbb{F}_7)$, [[grp.zoo.psl2-f7-fano-model]]). In particular it is perfect and not trivial, so it is not solvable (Exercise 2). Since $5$ does not divide $168$, by Lagrange's theorem it has no subgroup of order $60$, so none isomorphic to $A_5$.

*Where the argument fails.* "Smallest" refers to order, not to containment. What every non-solvable finite group does have is a non-abelian simple *section* $H/K$ ([[grp.solvable.nonsolvable-section-criterion]]), and that section may be a group other than $A_5$, and need not be a subgroup.

<!-- unit: kind=false-statement id=grp.solvable.false-reduction-without-divisor-closure check=attacked,script -->
**False: "if no non-abelian simple group has its order in a set $S$, then every group with order in $S$ is solvable" (for an arbitrary set $S$).**

*Why it is tempting.* It is the reduction lemma with one hypothesis left out, and the hypothesis that $S$ contains the divisors of its members looks like a technicality.

*Witness.* $S = \lbrace 780 \rbrace$, with $780 = 60 \cdot 13 = 2^2 \cdot 3 \cdot 5 \cdot 13$. In a group of order $780$, $n_{13}$ divides $60$ and is $1$ modulo $13$. The divisors of $60$ are $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$, with remainders $1, 2, 3, 4, 5, 6, 10, 12, 2, 7, 4, 8$ modulo $13$; only $1$ qualifies. So every group of order $780$ has a normal Sylow $13$-subgroup, proper and non-trivial, and no group of order $780$ is simple. Yet $A_5 \times C_{13}$ has order $780$ and is not solvable, since it contains $A_5 \times 1 \cong A_5$.

*Where the argument fails.* In the induction step, $G = A_5 \times C_{13}$ splits along $N = 1 \times C_{13}$, and the quotient $G/N \cong A_5$ has order $60$, which is not in $S$. The hypothesis says nothing about order $60$, and order $60$ is where the obstruction lives.

<!-- unit: kind=false-statement id=grp.solvable.false-every-simple-group-has-even-order check=attacked,script -->
**False: "every finite simple group has even order."**

*Why it is tempting.* It is the form of the odd order theorem for simple groups with one word missing, and it is the way the theorem is sometimes repeated.

*Witness.* The cyclic group $C_3$ is simple (by Lagrange its only subgroups are $1$ and $C_3$) and has odd order; so does $C_p$ for every odd prime $p$.

*Where it fails.* The abelian simple groups are exactly the groups of prime order ([[grp.solvable.solvable-simple-is-prime-order]]), and they are solvable; the odd order theorem says nothing against them. The correct form is "every *non-abelian* finite simple group has even order". The converse confusion fails too: a group of even order can be solvable, $C_2$ being the smallest example.

<!-- unit: kind=false-statement id=grp.solvable.false-infinite-p-group-is-solvable check=attacked -->
**False: "a group in which every element has order a power of $p$ is solvable."**

*Why it is tempting.* For finite groups this is the definition of a $p$-group, up to Cauchy's theorem, and finite $p$-groups are solvable.

*Witness.* The last lesson built finite $2$-groups $P_1, P_2, \dots$ with $\operatorname{dl}(P_n) \ge n$ ([[grp.solvable.false-infinite-product-of-solvable-is-solvable]]). Let $P$ be the group of sequences $(x_1, x_2, \dots)$ with $x_n \in P_n$ and only finitely many $x_n \ne e$, multiplied coordinatewise. An element of $P$ has finitely many non-identity coordinates, each of order a power of $2$, so its order is the largest of those orders, a power of $2$. That lesson showed that $P$ is not solvable: its projection onto $P_n$ is onto, so $P^{(k)}$ maps onto $P_n^{(k)}$, which is not trivial when $n > k$.

*Where the argument fails.* Proof A for $p$-groups inducts on the order $p^n$, and Proof B builds its chain in $n$ steps; both need $|P|$ finite, and $P$ is infinite. Each finite subgroup of $P$ is a finite $2$-group and is solvable, but their derived lengths have no bound.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For $n = 1, 2, \dots, 6$, list the orders of the terms of the derived series of $S_n$ until the series becomes constant, and give the derived length of $S_n$ when it is solvable.

<details>
<summary>Solution</summary>

**Answer.**

| $n$ | orders of $S_n, S_n', S_n'', \dots$ | derived length |
|---|---|---|
| 1 | $1$ | $0$ |
| 2 | $2, 1$ | $1$ |
| 3 | $6, 3, 1$ | $2$ |
| 4 | $24, 12, 4, 1$ | $3$ |
| 5 | $120, 60, 60, \dots$ | not solvable |
| 6 | $720, 360, 360, \dots$ | not solvable |

For every $n \ge 2$, $S_n' = A_n$, of order $n!/2$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]). $S_1$ is trivial. $A_2$ is trivial, so $S_2 > 1$. $A_3$ has order $3$, so it is abelian and $A_3' = 1$. $A_4' = V_4$, of order $4$, which is abelian, so $V_4' = 1$. For $n = 5, 6$, $A_n' = A_n$ by [[grp.solvable.an-perfect]], and the series is constant from the second term on.

**Techniques.** None from the registry. Each step reads off a derived subgroup computed in this or an earlier lesson.

**Where else.** The derived series of $S_4$ in full is [[grp.solvable.eg-derived-series-of-s4]]; that of $S_5$ is [[grp.solvable.eg-derived-series-of-s5]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.02 form=prove marking=judged level=1 check=attacked -->
**Exercise 2.** Prove that a solvable group $G$ with $G' = G$ is trivial. Deduce that a non-trivial perfect group is not solvable, and use this to give a two-line proof that $A_5$ is not solvable.

<details>
<summary>Solution</summary>

If $G' = G$ then by induction $G^{(k)} = G$ for every $k$: $G^{(0)} = G$, and if $G^{(k)} = G$ then $G^{(k+1)} = (G^{(k)})' = G' = G$. If $G$ is solvable, some $G^{(n)}$ is trivial, so $G = G^{(n)} = 1$.

The contrapositive: a non-trivial group with $G' = G$, that is a non-trivial perfect group, is not solvable. $A_5$ is non-trivial and perfect by [[grp.solvable.an-perfect]], so it is not solvable.

**Techniques.** None from the registry. The proof applies definition (a) of a solvable group to a derived series that is constant.

**Where else.** [[grp.solvable.solvable-residual]] (the derived series of a finite group stops at a perfect subgroup); [[grp.solvable.false-nonsolvable-contains-a5]], where $GL_3(\mathbb{F}_2)$ is shown non-solvable by being perfect.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false?

(a) Every group of order $100$ is solvable.
(b) Every group of order $120$ is solvable.
(c) Every group of order $180$ is solvable.
(d) Every group of order $1000$ is solvable.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) $100 = 2^2 \cdot 5^2$. In a group of order $100$, $n_5$ divides $4$ and is $1$ modulo $5$, so $n_5 = 1$: the Sylow $5$-subgroup $P$, of order $25$, is normal. $P$ is a $5$-group and $G/P$ has order $4$; both are solvable ([[grp.solvable.p-groups-solvable]]), so $G$ is solvable by part 3 of [[grp.solvable.closure-properties]]. (Burnside's theorem also gives it, since $100$ has two prime divisors.)

(b) $S_5$ has order $120$ and is not solvable ([[grp.solvable.sn-not-solvable]]).

(c) $A_5 \times C_3$ has order $180$ and contains $A_5 \times 1 \cong A_5$, which is not solvable; a subgroup of a solvable group is solvable, so $A_5 \times C_3$ is not.

(d) $1000 = 2^3 \cdot 5^3$. Now $n_5$ divides $8$ and is $1$ modulo $5$; the divisors $1, 2, 4, 8$ leave only $1$. The Sylow $5$-subgroup of order $125$ is normal, and the quotient has order $8$; both are $p$-groups, and $G$ is solvable.

**Techniques.** [[tech.narrow-the-sylow-count]] in (a) and (d); [[tech.assemble-from-normal-subgroup-and-quotient]] in (a) and (d).

**Where else.** The pair of this lesson, [[grp.solvable.pair-groups-of-order-20-and-42]]; Exercises 6 and 17; [[grp.sylow.order-p2q]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** In $A_5$, find elements $x, y$ with $[x, y] = (1\,2)(3\,4)$, and elements $u, v$ with $[u, v] = (1\,2\,3\,4\,5)$. Verify each answer point by point.

<details>
<summary>Solution</summary>

**Answer.** One choice: $x = (1\,2\,3)$, $y = (1\,2\,4)$; and $u = (1\,2\,3)$, $v = (1\,5)(2\,4)$. All four are even. Other choices exist; a different correct pair is marked correct.

*First commutator.* $x^{-1} = (1\,3\,2)$ and $y^{-1} = (1\,4\,2)$. Apply $y^{-1}$, then $x^{-1}$, then $y$, then $x$:
$1 \to 4 \to 4 \to 1 \to 2$; $2 \to 1 \to 3 \to 3 \to 1$; $3 \to 3 \to 2 \to 4 \to 4$; $4 \to 2 \to 1 \to 2 \to 3$; and $5$ is fixed. So $[x,y]$ sends $1 \mapsto 2$, $2 \mapsto 1$, $3 \mapsto 4$, $4 \mapsto 3$: it is $(1\,2)(3\,4)$. Both $x$ and $y$ fix $5$, so this commutator lives in $A_4$, as it must, since $A_4' = V_4$ contains $(1\,2)(3\,4)$.

*Second commutator.* $u^{-1} = (1\,3\,2)$ and $v^{-1} = v$. Apply $v$, then $u^{-1}$, then $v$, then $u$:
$1 \to 5 \to 5 \to 1 \to 2$; $2 \to 4 \to 4 \to 2 \to 3$; $3 \to 3 \to 2 \to 4 \to 4$; $4 \to 2 \to 1 \to 5 \to 5$; $5 \to 1 \to 3 \to 3 \to 1$. So $[u,v] = (1\,2\,3\,4\,5)$.

A computer search shows more: every element of $A_5$ is a commutator of two elements of $A_5$. That is stronger than $A_5' = A_5$, which only says every element is a product of commutators.

**Techniques.** None from the registry. Each answer is verified by applying the definition of a commutator point by point.

**Where else.** The identity for $3$-cycles in [[grp.solvable.an-perfect]]; [[grp.solvable.false-derived-subgroup-is-set-of-commutators]], where products of commutators are needed.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find the wrong step in this argument, and give a group that shows the step is wrong.

> *Claim.* Let $p \ne q$ be primes and $a, b \ge 1$. Every group of order $p^aq^b$ is solvable.
> (1) Let $G$ have order $p^aq^b$ and let $P$ be a Sylow $p$-subgroup, of order $p^a$.
> (2) The number $n_p$ of Sylow $p$-subgroups is $1$ modulo $p$ and divides $q^b$.
> (3) The divisors of $q^b$ are $1, q, q^2, \dots, q^b$, and none of them except $1$ is $1$ modulo $p$. So $n_p = 1$ and $P$ is normal in $G$.
> (4) $P$ is a $p$-group and $G/P$ is a $q$-group, so both are solvable.
> (5) Hence $G$ is solvable.

<details>
<summary>Solution</summary>

**Answer.** Step (3). A power of $q$ can be $1$ modulo $p$: $q^b = 4$ and $p = 3$ give $4 \equiv 1 \pmod 3$, and $q = 3$, $p = 2$ give $3 \equiv 1 \pmod 2$.

*Witness.* $S_4$, of order $24 = 2^3 \cdot 3$. It has $n_2 = 3$ (the three subgroups of order $8$, each a copy of $D_4$) and $n_3 = 4$ (the four subgroups generated by $3$-cycles). So neither Sylow subgroup of $S_4$ is normal, and the argument cannot start with either prime. The claim itself is true (it is Burnside's theorem, [[grp.solvable.burnside-paqb]]), and $S_4$ is solvable; what fails is this route to it. Steps (4) and (5) are correct once a normal Sylow subgroup is available.

**Techniques.** [[tech.narrow-the-sylow-count]] (the correct list of allowed values is the divisors of $q^b$ that are $1$ modulo $p$).

**Where else.** Exercise 7, which handles $n_2 = 3$ and $n_3 = 4$; [[grp.sylow.false-every-allowed-count-occurs]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** Without using that there is no non-abelian simple group of order below $60$, prove that every group of order $40$, of order $54$ and of order $56$ is solvable.

<details>
<summary>Solution</summary>

In each case we find a normal Sylow subgroup $P$; then $P$ and $G/P$ have prime power order, so both are solvable ([[grp.solvable.p-groups-solvable]]), and $G$ is solvable by part 3 of [[grp.solvable.closure-properties]].

*Order $40 = 2^3 \cdot 5$.* $n_5$ divides $8$ and is $1$ modulo $5$; among $1, 2, 4, 8$ only $1$ qualifies. The Sylow $5$-subgroup is normal, and the quotient has order $8$.

*Order $54 = 2 \cdot 3^3$.* $n_3$ divides $2$ and is $1$ modulo $3$, so $n_3 = 1$. The Sylow $3$-subgroup, of order $27$, is normal, and the quotient has order $2$.

*Order $56 = 2^3 \cdot 7$.* $n_7$ divides $8$ and is $1$ modulo $7$, so $n_7 \in \lbrace 1, 8 \rbrace$. If $n_7 = 1$ we are done, with quotient of order $8$. If $n_7 = 8$: two distinct subgroups of order $7$ meet only in $e$ (their intersection is a subgroup of each, of order dividing $7$, and not $7$), so the eight Sylow $7$-subgroups contain $8 \cdot 6 = 48$ elements of order $7$. That leaves $56 - 48 = 8$ elements whose order is not $7$. A Sylow $2$-subgroup has $8$ elements, none of order $7$, so it consists of exactly these $8$ elements; hence there is only one Sylow $2$-subgroup, and it is normal, with quotient of order $7$.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.count-elements-until-no-room]] for order $56$; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** The pair [[grp.solvable.pair-groups-of-order-20-and-42]]; [[grp.sylow.no-simple-below-60]]; [[grp.sylow.order-pqr]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.07 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 7.** Without using that there is no non-abelian simple group of order below $60$, prove that every group of order $24$, of order $36$ and of order $48$ is solvable. Check your argument on $S_4$.

<details>
<summary>Solution</summary>

Let $p = 2$ for orders $24$ and $48$ and $p = 3$ for order $36$; in each case $|G| = p^km$ with $m = 3$, $4$, $3$ respectively, and a Sylow $p$-subgroup has index $m$.

*The count.* $n_p$ divides $m$ and is $1$ modulo $p$. For $24$ and $48$: $n_2 \in \lbrace 1, 3 \rbrace$. For $36$: $n_3 \in \lbrace 1, 4 \rbrace$.

*If $n_p = 1$.* The Sylow $p$-subgroup $P$ is normal; $P$ is a $p$-group and $G/P$ has order $m \in \lbrace 3, 4 \rbrace$, a prime power. Both are solvable, so $G$ is.

*If $n_p = m$.* Let $G$ act by conjugation on the set of its $m$ Sylow $p$-subgroups $P_1, \dots, P_m$. This gives a homomorphism $\varphi : G \to S_m$ whose kernel $K$ is the set of elements normalising every $P_i$, that is $K = N_G(P_1) \cap \dots \cap N_G(P_m)$. The stabiliser of $P_1$ is $N_G(P_1)$, of index $n_p = m$ by orbit–stabiliser; so $|N_G(P_1)| = |G|/m = |P_1|$ and $N_G(P_1) = P_1$. Hence $K \le P_1$, and $K$ is a $p$-group, solvable. The image $\varphi(G) \cong G/K$ is a subgroup of $S_3$ or $S_4$, both solvable ([[grp.solvable.sn-not-solvable]]), so $G/K$ is solvable. By part 3 of [[grp.solvable.closure-properties]], $G$ is solvable.

*Check on $S_4$.* $S_4$ has $n_2 = 3$. The kernel of its action on the three Sylow $2$-subgroups is $V_4$, a $2$-group, and $S_4/V_4 \cong S_3$. (For order $36$ with $n_3 = 4$, the group $C_3 \times A_4$ is an instance: its kernel is $C_3 \times 1$, of order $3$.)

Note that we never needed $K \ne 1$; the argument works whether or not $|G|$ divides $m!$.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.act-by-conjugation-on-subgroups]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[grp.sylow.simple-embeds-in-alternating]], which uses the same action to rule out simple groups; Exercise 16; [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.08 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 8.** The lines below, in the right order, prove that a group of order $p^2q^2$, for primes $p < q$ with $(p, q) \ne (2, 3)$, is solvable. Two lines do not belong. Give the order of the others.

> A. Let $G$ have order $p^2q^2$ with $p < q$ primes and $(p, q) \ne (2, 3)$.
> B. The number $n_q$ divides $p^2$ and is $1$ modulo $q$, so $n_q \in \lbrace 1, p, p^2 \rbrace$.
> C. The value $p$ is excluded, because $1 < p < q$, so $p$ is not $1$ modulo $q$.
> D. The value $p^2$ remains to be excluded. If $n_q = p^2$, then $q$ divides $p^2 - 1 = (p-1)(p+1)$; as $0 < p - 1 < q$, $q$ divides $p + 1$, and $p + 1 \le q$ forces $q = p + 1$, so $p = 2$ and $q = 3$, which is excluded.
> E. Hence $n_q = 1$, and the Sylow $q$-subgroup $Q$ is normal in $G$.
> F. $Q$ has order $q^2$ and $G/Q$ has order $p^2$, so both are abelian, and $G$ is solvable.
> X. In the same way $n_p = 1$, because $n_p$ divides $q^2$ and no power of $q$ other than $1$ is $1$ modulo $p$.
> Y. So $G$ is abelian, being built from two abelian groups.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Lines X and Y do not belong.

The order is forced: A introduces $G$; B introduces $n_q$ and its three possible values; C excludes one of them, and D, which begins "remains to be excluded", excludes the last one and so comes after C; E draws the conclusion of C and D; F uses $Q$ from E.

X is false: for $p = 2$ every odd $q$ is $1$ modulo $2$, and in a group of order $100 = 2^2 \cdot 5^2$ the count allows $n_2 \in \lbrace 1, 5, 25 \rbrace$. Y is false: $Q$ and $G/Q$ abelian makes $G$ solvable, not abelian ($S_3$ is built from $A_3$ and $C_2$). In F, a group of order the square of a prime is abelian by [[grp.pgroups.order-p-squared]]. The excluded case $36 = 2^2 \cdot 3^2$ is Exercise 7.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** Exercise 3; [[grp.sylow.order-p2q]]; the pair of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.09 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 9.** Supply the missing step in this proof that a non-solvable group of order at most $60$ is isomorphic to $A_5$.

> (1) Let $G$ be non-solvable with $|G| \le 60$. Every group of order less than $60$ is solvable, so $|G| = 60$.
> (2) Take a composition series $G = G_0 > G_1 > \dots > G_k = 1$. Since $G$ is not solvable, some factor $G_i/G_{i+1}$ is a non-abelian simple group.
> (3) \_\_\_\_\_\_\_\_\_\_\_\_
> (4) So $G_i = G$ and $G_{i+1} = 1$: the series is $G > 1$, and $G$ is simple.
> (5) A simple group of order $60$ is isomorphic to $A_5$.

<details>
<summary>Solution</summary>

**Answer.** "The order of $G_i/G_{i+1}$ divides $|G_i|$, which divides $|G| = 60$, by Lagrange's theorem. No non-abelian simple group has order less than $60$. So $|G_i/G_{i+1}| = 60 = |G|$."

Step (4) then follows: $|G_i/G_{i+1}| = |G_i|/|G_{i+1}| = 60$ with $|G_i| \le 60$ forces $|G_i| = 60$ and $|G_{i+1}| = 1$. Step (2) uses part (b) of [[grp.solvable.nonsolvable-section-criterion]]; the missing step uses [[grp.sylow.no-simple-below-60]] and [[grp.cosets.lagrange]].

This is a second proof of [[grp.solvable.smallest-nonsolvable-group]]. The proof in the Proofs section splits $G$ along a normal subgroup; this one looks at its composition factors, as Proof A on orders below $60$ does.

**Techniques.** None from the registry. The step combines Lagrange's theorem with the Sylow cluster's list of small simple groups.

**Where else.** Proof A of [[grp.solvable.order-below-60-solvable]]; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find a non-solvable group of order $120$ that is not isomorphic to $S_5$, and prove that it is not.

<details>
<summary>Solution</summary>

**Answer.** $A_5 \times C_2$.

It has order $60 \cdot 2 = 120$. It is not solvable, because its subgroup $A_5 \times 1$ is isomorphic to $A_5$, which is not solvable, and subgroups of solvable groups are solvable.

It is not isomorphic to $S_5$. The centre of a direct product is the product of the centres, so $Z(A_5 \times C_2) = Z(A_5) \times C_2$, which has order $2$ because $Z(A_5) = 1$ ($A_5$ is simple and not abelian, so its centre, a normal subgroup, is not $A_5$ and is trivial). The centre of $S_5$ is trivial. An isomorphism carries centre to centre, so the groups are not isomorphic.

A third non-solvable group of order $120$ is $SL_2(\mathbb{F}_5)$ (Exercise 13). Its centre also has order $2$, but it differs from $A_5 \times C_2$: it has exactly one element of order $2$, namely $-I$, while $A_5 \times C_2$ has $31$ (fifteen of the form $(t, 0)$, fifteen $(t, 1)$, and $(e, 1)$, where $t$ runs over the involutions of $A_5$). Whether there are others is not settled here.

**Techniques.** [[tech.distinguish-by-an-invariant]] (the centre, and the number of involutions).

**Where else.** [[grp.zoo.sl2-f3-not-s4]], where $SL_2(\mathbb{F}_3)$ and $S_4$ are told apart the same way; [[grp.sylow.false-six-sylow-5-in-order-120]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.11 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 11.** Let $G$ be a group of order $2m$ with $m$ odd.

(a) Prove that $G$ has a normal subgroup of index $2$.
(b) Deduce from the odd order theorem that $G$ is solvable.
(c) Prove, without the odd order theorem, that every group of order $210$ is solvable.

<details>
<summary>Solution</summary>

(a) By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $t$ of order $2$. Let $G$ act on itself by left multiplication; this gives a homomorphism $\lambda : G \to \operatorname{Sym}(G)$, $\lambda(g)(x) = gx$ ([[grp.permutations.cayley]]). The permutation $\lambda(t)$ fixes no $x$, since $tx = x$ would give $t = e$, and $\lambda(t)^2 = \lambda(t^2)$ is the identity. So $\lambda(t)$ is a product of disjoint transpositions $(x \ \ tx)$, and as it moves all $2m$ elements there are exactly $m$ of them. Since $m$ is odd, $\lambda(t)$ is an odd permutation. Compose with the sign ([[grp.permutations.sign]], after numbering the elements of $G$ as $1, \dots, 2m$): $\operatorname{sgn} \circ \lambda : G \to \lbrace 1, -1 \rbrace$ is a homomorphism that takes the value $-1$ at $t$, so it is onto. Its kernel $N$ is normal of index $2$.

(b) $N$ has odd order $m$, so it is solvable by the odd order theorem ([[grp.solvable.feit-thompson]]). $G/N$ has order $2$. So $G$ is solvable by part 3 of [[grp.solvable.closure-properties]].

(c) $210 = 2 \cdot 105$ and $105 = 3 \cdot 5 \cdot 7$ is odd. By (a), a group of order $210$ has a normal subgroup $N$ of order $105$, which is of the shape $pqr$ and so solvable by [[grp.solvable.orders-pq-p2q-pqr-solvable]]. The quotient has order $2$, so $G$ is solvable.

**Techniques.** [[tech.act-on-itself-by-translation]]; [[tech.track-a-parity-invariant]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[grp.sylow.twice-odd-order]] and [[grp.permutations.order-twice-odd]], where part (a) is proved; Exercise 17 (order $150$).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** True or false?

(a) Every proper subgroup of $A_5$ is solvable.
(b) Every proper subgroup of $S_5$ is solvable.
(c) Every subgroup of $S_5$ of order greater than $24$ contains $A_5$.
(d) Every solvable subgroup of $S_6$ has order at most $24$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) A proper subgroup of $A_5$ has order dividing $60$ and less than $60$, so it is solvable by [[grp.solvable.order-below-60-solvable]].

(b) $A_5$ is a proper subgroup of $S_5$ and is not solvable.

(c) Let $H \le S_5$ with $|H| > 24$. Its index $k = 120/|H|$ is less than $5$, so $k \le 4$. Let $S_5$ act on the $k$ left cosets of $H$. This gives a homomorphism $S_5 \to S_k$ whose kernel $K$ is the core of $H$, the largest normal subgroup of $S_5$ inside $H$ ([[grp.actions.coset-action]]). Since $|S_5| = 120 > 24 \ge k!$, the map is not injective, so $K \ne 1$. The normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]), so $K \supseteq A_5$, and $H \supseteq K \supseteq A_5$. Consequently every solvable subgroup of $S_5$ has order at most $24$, and $S_4$ (a point stabiliser) attains $24$. A computer count of all $156$ subgroups of $S_5$ confirms that the subgroups of order more than $24$ are $A_5$ and $S_5$.

(d) The permutations of $\lbrace 1, \dots, 6 \rbrace$ that map $\lbrace 1, 2, 3, 4 \rbrace$ to itself form a subgroup $S_4 \times S_2$ of order $48$. It is a direct product of two solvable groups, so it is solvable ([[grp.solvable.products-of-solvable-groups]]).

**Techniques.** [[tech.act-on-cosets]]; [[tech.compare-the-order-with-n-factorial]]; [[tech.list-the-possible-kernels]] in (c).

**Where else.** [[grp.actions.n-factorial]]; [[grp.zoo.a5-missing-subgroup-orders]]; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $G$ be a finite group that is not solvable but all of whose proper subgroups are solvable.

(a) Prove that $G' = G$.
(b) Let $R$ be the largest solvable normal subgroup of $G$. Prove that $G/R$ is a non-abelian simple group.
(c) The group $SL_2(\mathbb{F}_5)$ of $2 \times 2$ matrices of determinant $1$ over $\mathbb{F}_5$ has order $120$, centre $\lbrace I, -I \rbrace$, satisfies $SL_2(\mathbb{F}_5)' = SL_2(\mathbb{F}_5)$, and all of its proper subgroups are solvable (a computer check). Deduce that $SL_2(\mathbb{F}_5)/\lbrace I, -I \rbrace$ is isomorphic to $A_5$.

<details>
<summary>Solution</summary>

(a) $G'$ is a subgroup of $G$. If it were proper it would be solvable, and $G/G'$ is abelian ([[grp.solvable.abelian-quotient-criterion]]), so $G$ would be solvable by part 3 of [[grp.solvable.closure-properties]]. So $G' = G$.

(b) $R$ exists by [[grp.solvable.solvable-radical]], and $R \ne G$ because $G$ is not solvable; so $G/R$ is not trivial. Let $M/R$ be a normal subgroup of $G/R$ other than $G/R$. Then $M$ is a normal subgroup of $G$ with $M \ne G$ ([[grp.homs.correspondence]]), so $M$ is a proper subgroup, hence solvable, hence $M \le R$ by the choice of $R$; so $M = R$. Thus $G/R$ is simple. If $G/R$ were abelian, then $G' \le R$, and by (a) $G = G' \le R$, which is false. So $G/R$ is non-abelian simple.

(c) Let $G = SL_2(\mathbb{F}_5)$ and $Z = \lbrace I, -I \rbrace$. $G$ is not trivial and $G' = G$, so $G$ is not solvable (Exercise 2), and its proper subgroups are solvable, so (b) applies. $Z$ is an abelian normal subgroup, so $Z \le R$. By (b), $G/R$ is non-abelian simple; its order divides $120/|Z| = 60$ and, by [[grp.sylow.no-simple-below-60]], is at least $60$. So $|G/R| = 60$, $R = Z$, and $G/Z$ is a simple group of order $60$, isomorphic to $A_5$ by [[grp.sylow.simple-of-order-60]].

**Techniques.** [[tech.take-a-minimal-counterexample]] is the setting (a group all of whose proper subgroups are solvable is what a least non-solvable group looks like); [[tech.assemble-from-normal-subgroup-and-quotient]] in (a); [[tech.lift-from-a-quotient]] in (b).

**Where else.** [[grp.solvable.false-solvable-proper-subgroups-imply-solvable]]; [[grp.linear.exceptional-isomorphisms]], where $PSL_2(\mathbb{F}_5) \cong A_5$ is proved by an action; the proof of the odd order theorem starts from such a group ([[grp.solvable.feit-thompson]]).

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Assume the odd order theorem. Prove:

(a) every composition factor of odd order, of any finite group, is cyclic of prime order;
(b) a finite group with no element of order $2$ is solvable;
(c) every non-solvable finite group has even order, and every non-abelian simple section $H/K$ of a finite group contains an element of order $2$.

<details>
<summary>Solution</summary>

(a) A composition factor is a simple group. If its order is odd, it is solvable by the odd order theorem, and a simple solvable group is cyclic of prime order ([[grp.solvable.solvable-simple-is-prime-order]]).

(b) If $|G|$ were even, $G$ would have an element of order $2$ by Cauchy's theorem ([[grp.actions.cauchy]]). So $|G|$ is odd and $G$ is solvable.

(c) The first part is the contrapositive of the odd order theorem. For the second, $H/K$ is a non-abelian finite simple group, so by [[grp.solvable.odd-order-equivalent-forms]] (statement 3) it contains an element of order $2$.

**Techniques.** None from the registry. Each part applies the odd order theorem, or one of its equivalent forms, together with Cauchy's theorem.

**Where else.** [[grp.solvable.odd-order-equivalent-forms]]; Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** For which $n < 200$ is there a non-solvable group of order $n$? You may use that a non-abelian simple group of order at most $200$ has order $60$ or $168$, and that simple groups of both orders exist. Find the answer, prove it, and say what general principle it illustrates.

<details>
<summary>Solution</summary>

*Small cases first.* $n = 60$: $A_5$. $n = 120$: $S_5$, $A_5 \times C_2$. $n = 168$: the simple group $GL_3(\mathbb{F}_2)$ ([[grp.solvable.false-nonsolvable-contains-a5]]). $n = 180$: $A_5 \times C_3$. Every $n < 60$ is excluded by [[grp.solvable.order-below-60-solvable]].

*Conjecture.* There is a non-solvable group of order $n < 200$ exactly when $60$ or $168$ divides $n$; that is, for $n \in \lbrace 60, 120, 168, 180 \rbrace$.

*Proof.* If $G$ is non-solvable of order $n$, part (b) of [[grp.solvable.nonsolvable-section-criterion]] gives a composition factor $G_i/G_{i+1}$ that is non-abelian simple. Its order divides $n$ by Lagrange's theorem and is at most $n < 200$, so it is $60$ or $168$, and $60$ or $168$ divides $n$. Conversely, if $s \in \lbrace 60, 168 \rbrace$ divides $n$, take a simple group $T$ of order $s$ and form $T \times C_{n/s}$: it has order $n$ and contains $T \times 1 \cong T$, which is not solvable, so it is not solvable. The multiples of $60$ or $168$ below $200$ are $60, 120, 180$ and $168$.

*The principle.* The same proof shows: for every $n$, there is a non-solvable group of order $n$ if and only if $n$ is divisible by the order of some non-abelian simple group. So the question "which orders force solvability?" is a question about the orders of simple groups, which is what the reduction lemma ([[grp.solvable.solvable-orders-reduce-to-simple]]) says in another form.

*What else a reader might find.* For $n = 120$ there are at least three non-solvable groups: $S_5$, $A_5 \times C_2$ and $SL_2(\mathbb{F}_5)$, pairwise non-isomorphic (Exercise 10). Whether these are all is not settled here. The simple groups of order up to $200$ are listed in [[grp.classification.simple-up-to-200]].

**Techniques.** [[tech.search-the-small-groups-first]]; [[tech.ask-for-the-converse]].

**Where else.** [[grp.solvable.false-reduction-without-divisor-closure]]; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.16 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 16.** Prove that there is no simple group of order $120$. Deduce that every non-solvable group of order $120$ has a composition factor isomorphic to $A_5$.

<details>
<summary>Solution</summary>

*No simple group of order 120.* Suppose $G$ is simple of order $120 = 2^3 \cdot 3 \cdot 5$. It is not abelian, since $120$ is not prime. The number $n_5$ divides $24$ and is $1$ modulo $5$, so $n_5 \in \lbrace 1, 6 \rbrace$. If $n_5 = 1$, the Sylow $5$-subgroup is a proper non-trivial normal subgroup, which simplicity forbids. So $n_5 = 6$.

Let $G$ act by conjugation on its six Sylow $5$-subgroups. This gives a homomorphism $\varphi : G \to S_6$. The action is transitive, so $\varphi$ is not trivial; its kernel is a normal subgroup other than $G$, hence trivial, and $\varphi$ is injective. Next, $\varphi(G) \cap A_6$ is the kernel of the sign restricted to $\varphi(G)$, so it is normal in $\varphi(G) \cong G$ of index $1$ or $2$; index $2$ would give a proper non-trivial normal subgroup of $G$. So $\varphi(G) \le A_6$, of index $360/120 = 3$.

Now let $A_6$ act on the three left cosets of $\varphi(G)$. This gives a homomorphism $\psi : A_6 \to S_3$ whose kernel is contained in $\varphi(G)$, so it is not $A_6$. $A_6$ is simple ([[grp.permutations.an-simple]]), so the kernel is trivial and $\psi$ is injective. But $|A_6| = 360 > 6 = |S_3|$. This contradiction shows that no simple group of order $120$ exists.

*Composition factors.* Let $G$ be non-solvable of order $120$. By part (b) of [[grp.solvable.nonsolvable-section-criterion]], some composition factor $F$ is non-abelian simple. Its order divides $120$ (Lagrange), is at least $60$ ([[grp.sylow.no-simple-below-60]]), and is not $120$ (just shown). The divisors of $120$ between $60$ and $119$ are $60$ alone. So $|F| = 60$ and $F \cong A_5$ by [[grp.sylow.simple-of-order-60]].

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.act-by-conjugation-on-subgroups]]; [[tech.act-on-cosets]]; [[tech.compare-the-order-with-n-factorial]]; [[tech.list-the-possible-kernels]].

**Where else.** [[grp.sylow.simple-embeds-in-alternating]]; Exercise 12(c); [[grp.classification.simple-up-to-200]], where order $120$ is one of the orders left by the arithmetic filters.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** For each of the orders $63$, $66$, $88$, $96$, $150$, $156$, $165$ and $168$, decide whether every group of that order is solvable, and name an argument that settles it.

<details>
<summary>Solution</summary>

**Answer.** Every group of order $63, 66, 88, 96, 150, 156$ or $165$ is solvable; not every group of order $168$ is.

- $63 = 3^2 \cdot 7$: shape $p^2q$, [[grp.solvable.orders-pq-p2q-pqr-solvable]].
- $66 = 2 \cdot 3 \cdot 11$: shape $pqr$, the same theorem.
- $88 = 2^3 \cdot 11$: $n_{11}$ divides $8$ and is $1$ modulo $11$, so $n_{11} = 1$; a normal $C_{11}$ with quotient of order $8$. (Burnside's theorem also covers it.)
- $96 = 2^5 \cdot 3$: two primes, so Burnside's theorem. Without it: $n_2 \in \lbrace 1, 3 \rbrace$, and the argument of Exercise 7 works unchanged (a Sylow $2$-subgroup has index $3$; if $n_2 = 3$ the kernel of the action on the Sylow $2$-subgroups is a $2$-group and the image lies in $S_3$).
- $150 = 2 \cdot 75$ with $75 = 3 \cdot 5^2$ odd: a normal subgroup of index $2$ (Exercise 11(a)) of order $75$, of shape $p^2q$, and a quotient of order $2$.
- $156 = 2^2 \cdot 3 \cdot 13$: $n_{13}$ divides $12$ and is $1$ modulo $13$, so $n_{13} = 1$; a normal $C_{13}$ with quotient of order $12$, of shape $p^2q$.
- $165 = 3 \cdot 5 \cdot 11$: shape $pqr$.
- $168 = 2^3 \cdot 3 \cdot 7$: $GL_3(\mathbb{F}_2)$ has order $168$ and is not solvable ([[grp.solvable.false-nonsolvable-contains-a5]]). Here the count allows $n_7 \in \lbrace 1, 8 \rbrace$, and $8$ occurs.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[grp.solvable.eg-orders-below-60-by-shape]]; Exercises 3 and 11; [[grp.sylow.simple-168-first-facts]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.orders-and-symmetric-groups.18 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 18.** Let $p \ne q$ be primes and let $G$ have order $p^aq^b$ with $b \ge 1$.

(a) Prove that $G$ has an element $z \ne e$ whose conjugacy class has size a power of $p$ (possibly $p^0 = 1$).
(b) Prove that if $G$ is non-abelian and simple, this class has size $p^k$ with $k \ge 1$.
(c) Check (a) on $S_4$ for both choices of the pair $(p, q)$. Does the conclusion of (a), with $p^k > 1$, hold for some prime in $A_5$?

<details>
<summary>Solution</summary>

(a) Let $Q$ be a Sylow $q$-subgroup, of order $q^b > 1$. Its centre is not trivial ([[grp.pgroups.centre-nontrivial]]); take $z \ne e$ in $Z(Q)$. Every element of $Q$ commutes with $z$, so $Q \le C_G(z)$. Let $G$ act on itself by conjugation: the class of $z$ is its orbit and $C_G(z)$ its stabiliser, so the class has size $[G : C_G(z)]$ ([[grp.actions.orbit-stabiliser]]). Since $Q \le C_G(z) \le G$, the index $[G : C_G(z)]$ divides $[G : Q] = p^a$ ([[grp.cosets.index-multiplicative]]), so it is a power of $p$.

(b) $Z(G)$ is a normal subgroup; in a non-abelian simple group it is not $G$, so it is trivial. Then $z \notin Z(G)$, its class has more than one element, and its size is $p^k$ with $k \ge 1$.

(c) $S_4$ has order $2^3 \cdot 3$. With $q = 3$: $(1\,2\,3)$ is central in its Sylow $3$-subgroup (which is cyclic) and its class, the eight $3$-cycles, has size $8 = 2^3$. With $q = 2$: $(1\,3)(2\,4)$ is central in the Sylow $2$-subgroup $\langle (1\,2\,3\,4), (1\,3) \rangle$, and its class, the three double transpositions, has size $3$. $A_5$ has class sizes $1, 12, 12, 15, 20$, none a prime power larger than $1$: with three primes in the order the argument of (a) breaks, since $[G : Q]$ is then a product of two primes' powers.

The remaining step of Burnside's theorem, that a class of size $p^k > 1$ makes the group not simple, needs characters ([[grp.solvable.burnside-paqb]]).

**Techniques.** [[tech.act-by-conjugation-on-elements]].

**Where else.** [[grp.actions.class-equation]]; [[grp.pgroups.centre-nontrivial]]; [[grp.solvable.false-three-primes-always-solvable]].

</details>

## Techniques in this lesson

**[[tech.assemble-from-normal-subgroup-and-quotient]]: prove solvability for a normal subgroup and its quotient, and carry it to the group.** The move of the whole lesson. Used in the pair, in Proof A for $p$-groups, in the proof for orders $pq$, $p^2q$, $pqr$, in the reduction lemma, in Proof B on orders below $60$ and in the proof of the theorem on the smallest non-solvable group, and in Exercises 3, 6, 7, 8, 11, 13(a) and 17. Where else: [[grp.solvable.closure-properties]], which makes the move possible; [[grp.solvable.hall-existence]].

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$.** Used in the pair, the case $pq$, the false statement on divisor closure, and Exercises 3, 5, 6, 7, 8, 16 and 17. Where else: [[grp.sylow.counting]]; [[grp.sylow.order-pqr]].

**[[tech.induct-through-the-centre]]: divide a $p$-group by its non-trivial centre and induct.** Proof A for $p$-groups. Where else: [[grp.nilpotent.p-groups-nilpotent]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.induct-on-the-order]] and [[tech.take-a-minimal-counterexample]]: the same induction in two packagings.** The reduction lemma inducts on the order; Proof B on orders below $60$ takes a least counterexample; the note on the odd order theorem describes its minimal counterexample; Exercise 13 studies what such a group looks like. Where else: [[grp.solvable.hall-existence]]; [[grp.solvable.maximal-subgroup-prime-power-index]].

**[[tech.write-generators-as-commutators]]: show a group is perfect by writing each generator as a commutator.** The identity $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$ in the proof that $A_n$ is perfect, and Proofs A and C for $S_n$; Exercise 4. Where else: [[grp.linear.transvections-generate]] (transvections are commutators in $SL_n(F)$, except in $SL_2(\mathbb{F}_2)$ and $SL_2(\mathbb{F}_3)$); [[grp.solvable.eg-derived-subgroup-of-symmetric-groups]].

**[[tech.conjugate-by-relabelling]] and [[tech.catch-one-generator-and-conjugate]]: one instance, then conjugation.** The second route in the proof that $A_n$ is perfect, and the example of $S_5$: $A_n'$ is normal in $S_n$, contains one $3$-cycle, so contains the whole class. Where else: [[grp.permutations.an-simple]]; [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.list-the-possible-kernels]]: a homomorphism out of a group with few normal subgroups.** Exercise 12(c) (the normal subgroups of $S_5$) and Exercise 16 (the kernel of a map out of the simple group $A_6$). Where else: [[grp.sylow.simple-embeds-in-alternating]]; [[grp.homs.simple-group]].

**[[tech.act-by-conjugation-on-subgroups]], [[tech.act-on-cosets]] and [[tech.compare-the-order-with-n-factorial]]: map to a small symmetric group.** Exercise 7 (the action on the Sylow subgroups, kernel inside a Sylow subgroup), Exercise 12(c) and Exercise 16. Where else: [[grp.actions.n-factorial]]; [[grp.sylow.simple-embeds-in-alternating]].

**[[tech.count-elements-until-no-room]]: count elements of prime order.** Exercise 6, order $56$. Where else: [[grp.sylow.no-simple-below-60]]; [[grp.sylow.order-pqr]].

**[[tech.act-on-itself-by-translation]] and [[tech.track-a-parity-invariant]]: an involution acting on $2m$ points, $m$ odd, is odd.** Exercise 11. Where else: [[grp.sylow.twice-odd-order]]; [[grp.permutations.cayley]].

**[[tech.act-by-conjugation-on-elements]]: class size is the index of a centraliser.** Exercise 18 and the false statement on three primes. Where else: [[grp.actions.class-equation]]; [[grp.zoo.a5-classes]].

**[[tech.ask-what-the-proof-used]]: reread a proof and mark each use of a hypothesis.** The false statement on four points (the identity needs five distinct points, and the line for $c$ shows where); the false statement on divisor closure (the induction needs the orders of $N$ and $G/N$ in $S$); the comparison of the three proofs for $S_n$ (Proof C needs only that the $3$-cycles are present). Where else: [[grp.solvable.false-derived-length-is-additive]].

**[[tech.drop-a-hypothesis]] and [[tech.test-against-infinite-groups]].** Five of the seven false statements each drop one hypothesis: "non-abelian" from the even-order form, divisor closure from the reduction lemma, two primes from Burnside's theorem, five points from the identity, finiteness from the theorem on $p$-groups. The other two are confusions rather than dropped hypotheses: [[grp.solvable.false-solvable-proper-subgroups-imply-solvable]] puts subgroups where the closure theorem needs normal subgroups, and [[grp.solvable.false-nonsolvable-contains-a5]] reads "smallest" as "contained in every". Where else: [[grp.solvable.false-infinite-product-of-solvable-is-solvable]]; [[grp.solvable.false-extension-of-abelian-is-abelian]].

**Also used.** [[tech.distinguish-by-an-invariant]] (centres and involution counts): Exercise 10; elsewhere [[grp.zoo.sl2-f3-not-s4]]. [[tech.lift-from-a-quotient]] (normal subgroups of $G/R$ come from $G$): Exercise 13; elsewhere [[grp.homs.correspondence]]. [[tech.search-the-small-groups-first]] and [[tech.ask-for-the-converse]]: Exercise 15; elsewhere [[grp.solvable.false-solvable-proper-subgroups-imply-solvable]].

Exercises 1, 2, 4, 9 and 14 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** Everything rests on the closure of solvable groups under extensions ([[grp.solvable.closure-properties]]) and on facts from three other clusters: the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]), the Sylow theorems and their applications to orders $p^2q$, $pqr$ and below $60$ ([[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]], [[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]]), and the alternating groups ([[grp.permutations.an-generated-by-3-cycles]], [[grp.permutations.an-simple]]).
- **What uses it.** That $S_n$ is not solvable for $n \ge 5$ is the group-theoretic half of the insolvability of the general quintic by radicals, which lies outside this library. The fact that minimal normal subgroups of solvable groups are abelian ([[grp.solvable.minimal-normal-elementary-abelian]]) and Hall's converse ([[grp.solvable.hall-converse]], whose outline rests on Burnside's theorem) use the results of this lesson.
- **What it generalises or specialises.** Burnside's theorem contains the theorems on $p$-groups and on orders $pq$ and $p^2q$ as special cases. The reduction lemma is the common form of the theorem on orders below $60$, of the reduction in Burnside's theorem and of the equivalence of the forms of the odd order theorem.
- **What it is the same idea as.** Proof A for $p$-groups and the proof that $p$-groups are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]) both divide by the centre. Proof C for $S_n$ and the proof that the special linear groups $SL_n(F)$ are perfect (apart from $SL_2(\mathbb{F}_2)$ and $SL_2(\mathbb{F}_3)$) both write generators as commutators.
- **What it is easily confused with.** "Smallest non-solvable group" with "contained in every non-solvable group" ([[grp.solvable.false-nonsolvable-contains-a5]]); "every non-abelian simple group has even order" with "every simple group has even order" ([[grp.solvable.false-every-simple-group-has-even-order]]); a statement about three primes with Burnside's two ([[grp.solvable.false-three-primes-always-solvable]]).
- No connection was looked for outside group theory beyond the remark on equations.

## Check record

**Attack, round 1.** On 5 December 2026 a fresh attacker, given only this file, examined the whole lesson, every unit: the front matter, the pair, all theorems, all proofs and comparison paragraphs, the examples, the false statements, Exercises 1 to 18 with their solutions, the techniques, the connections and this record. It re-derived every proof and every solution by hand, and recomputed in its own Python (right-to-left composition, $[x,y] = xyx^{-1}y^{-1}$) the identity $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$ for every ordered choice of five distinct points of $\lbrace 1, \dots, 6 \rbrace$, the point-by-point traces in the proof and in Exercise 4, the commutators and products of $3$-cycles quoted, the $64$ commutators of $3$-cycles in $A_4$, the sorting of $1, \dots, 59$ by shape, the allowed Sylow counts for every order discussed, the order and class sizes of $GL_3(\mathbb{F}_2)$, and the order and single involution of $SL_2(\mathbb{F}_5)$. It found every statement, every proof and every stated answer correct. It raised 10 objections, on framing and side remarks: 1 error, 0 gaps, 3 unclear, 6 nits. All 10 were accepted and fixed; none was rejected, none is open and no unit is disputed. Every unit is now marked `attacked`; those whose concrete claims the script asserts keep `script`.

**The round-1 objections, and what was done about each.**

1. [[grp.solvable.pair-groups-of-order-20-and-42]] (the answer to the prompt), unclear. The principle "whenever the order guarantees a proper non-trivial normal subgroup in every group of that order and of every divisor of it" was vacuous, since a group of prime order (and the trivial group) has no proper non-trivial normal subgroup. Now the hypothesis is asked only of the orders other than $1$ and primes, with a sentence saying why those are left out and why they do no harm.
2. [[grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients]] (the paragraph "Comparing the three proofs", which belongs to the unit of Proof C), error. "C proves more, that every subgroup of $S_n$ containing all $3$-cycles is non-solvable" claimed a stronger conclusion that is not one: such a subgroup contains $A_n$, which the $3$-cycles generate, and $A_n$ has index $2$, so it is $A_n$ or $S_n$, the groups Proof A handles. The paragraph now says that C needs less (no derived subgroup is computed, and it does not use that the $3$-cycles generate $A_n$) and that its conclusion is no stronger, with that reason.
3. [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]] (the paragraph "Comparing the two proofs"), unclear. It suggested that only Proof B generalises to any divisor-closed set of orders. Proof A does too: a composition factor has order dividing $|G|$, so in the set, hence it is abelian simple and of prime order. The paragraph now says both generalise, and that Proof B's form (a least counterexample) is the one in which the reduction lemma, Burnside's theorem and the odd order theorem are usually organised.
4. The same paragraph, nit. The Jordan–Hölder theorem is not needed to see that the composition factors are determined by the order: every composition series has factors of prime order, their orders multiply to $|G|$, and unique factorisation gives one $C_p$ for each prime factor $p$ of $|G|$ with multiplicity. The reference to Jordan–Hölder was replaced by this reason.
5. [[grp.solvable.p-groups-solvable]] (the sentence after the statement), nit. "Both proofs below induct on the order" was wrong for Proof B, a construction in $n$ steps. Now: Proof A inducts on the order, and Proof B builds its chain in $n$ steps from a fact about finite $p$-groups.
6. [[grp.solvable.p-groups-solvable]], [[grp.solvable.p-groups-solvable.proof-induct-through-the-centre]] and [[grp.solvable.p-groups-solvable.proof-chain-of-normal-subgroups-of-every-order]], nit. The statement "every composition factor of $G$ has order $p$" covers every composition series, and the proofs exhibited only one. Each proof now ends with the reason: a composition factor of a $p$-group is a simple $p$-group, abelian because its centre is non-trivial and normal, so of order $p$. The citation of [[grp.pgroups.centre-nontrivial]] was added to Proof B's Uses, Lagrange's theorem and [[grp.solvable.solvable-simple-is-prime-order]] to the Uses of both proofs where missing, and the `assumes` reason for [[grp.pgroups.centre-nontrivial]] was extended.
7. [[grp.solvable.false-three-primes-always-solvable]] ("Where the tempting argument fails"), unclear. "Square-free and small enough" suggested a bound that does not exist: the proof for $pqr$ works for every product of three distinct primes. Now: the proof uses that the order is a product of three distinct primes, with no bound on their size; $60$ is not of that form because $2$ occurs twice, and at $60$ the count allows $n_5 = 6$, which $A_5$ realises.
8. The section "Techniques in this lesson", the entry for [[tech.assemble-from-normal-subgroup-and-quotient]], nit. "In both proofs about order $60$" was ambiguous, and read as the two proofs on orders below $60$ it contradicted the comparison, since Proof A uses neither induction nor the closure theorem. Now: in Proof B on orders below $60$ and in the proof of the theorem on the smallest non-solvable group.
9. The same section, the entry for [[tech.drop-a-hypothesis]], nit. "Every false statement drops one hypothesis" was followed by five examples for seven false statements. Now: five of the seven drop one hypothesis; the other two are named as confusions (subgroups for normal subgroups; "smallest" for "contained in every").
10. Front matter, the `assumes` reason for [[grp.solvable.nonsolvable-section-criterion]], nit. The solution of Exercise 15 also uses part (b). The reason now lists Exercises 9, 15 and 16.

**Changed in round 1.** The text of seven units changed: [[grp.solvable.pair-groups-of-order-20-and-42]], [[grp.solvable.p-groups-solvable]], [[grp.solvable.p-groups-solvable.proof-induct-through-the-centre]], [[grp.solvable.p-groups-solvable.proof-chain-of-normal-subgroups-of-every-order]], [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]], [[grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients]] and [[grp.solvable.false-three-primes-always-solvable]]; so did the front matter (two `assumes` reasons and `checks`), the section "Techniques in this lesson" and this record. The only unit with an error in round 1 is among the seven; no unit had a gap. At the end of round 1 this changed text had not been re-examined; round 2 examined it. No concrete claim changed in round 1, so the script was unchanged.

**Attack, round 2.** On 5 December 2026 a second fresh attacker, given only this file, examined: the seven units changed in round 1 ([[grp.solvable.pair-groups-of-order-20-and-42]], [[grp.solvable.p-groups-solvable]], its two proofs, [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]] with its comparison paragraph, [[grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients]] with its comparison paragraph, and [[grp.solvable.false-three-primes-always-solvable]]), which include the one unit with an error in round 1; every `assumes` reason in the front matter, against the text it names; the `techniques` list and the `checks` note; and the section "Techniques in this lesson", with each exercise's own Techniques line. It read the exercises and the false statements for this purpose but did not re-attack them. It recomputed in its own Python the identity $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$ for all ordered choices of five distinct points of $\lbrace 1, \dots, 6 \rbrace$, $[(1\,2\,4), (1\,3\,4)] = (1\,4)(2\,3)$, the affine groups of $\mathbb{F}_5$ and $\mathbb{F}_7$, the allowed $n_5$ in order $60$, the class sizes of $A_5$, and the derived subgroups of $SL_2(\mathbb{F}_p)$ for $p = 2, 3, 5$. It found all ten round-1 fixes correct and no false statement introduced by them. It raised 10 objections: 0 errors, 0 gaps, 1 unclear, 9 nits. All 10 were accepted and fixed; none was rejected, none is open and no unit is disputed.

**The round-2 objections, and what was done about each.**

11. [[grp.solvable.false-three-primes-always-solvable]], unclear (borderline error). "At most three prime factors" could be read with multiplicity, and then the statement is true: the orders with at most three prime factors so counted are $1$, $p$, $p^2$, $p^3$, $pq$, $p^2q$, $pqr$, all settled in this lesson, and $60 = 2^2 \cdot 3 \cdot 5$ has four. The round-1 text, which points at the repeated $2$, invited that reading. The statement now reads "at most three *distinct* prime divisors", matching [[grp.solvable.eg-orders-below-60-by-shape]]; the witness says that $60$ has exactly three distinct prime divisors, and a parenthesis says why the reading with multiplicity gives a different, true statement. The script now asserts both counts for $60$ and, for every $m < 2000$ with at most three prime factors counted with multiplicity, that $m$ has one of the seven shapes.
12. [[grp.solvable.false-infinite-p-group-is-solvable]] ("Where the argument fails"), nit. It still said that both proofs for $p$-groups are inductions on the order, the claim corrected in round 1 for the sentence after the theorem. Now: Proof A inducts on the order $p^n$ and Proof B builds its chain in $n$ steps; both need $|P|$ finite.
13. Front matter, the `assumes` reason for [[grp.solvable.solvable-simple-is-prime-order]], nit. Its uses had grown in round 1 without the reason. It now also names both proofs for $p$-groups and Proof A on orders below $60$ (an abelian simple group has prime order) and Proof B for $S_n$, the false statement on even order and Exercise 14 (a simple solvable group has prime order).
14. [[grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients]] ("Comparing the three proofs", last sentence), nit. "The special linear groups" are not all perfect: $SL_2(\mathbb{F}_2)$, of order $6$, has derived subgroup of order $3$, and $SL_2(\mathbb{F}_3)$, of order $24$, has derived subgroup $Q_8$ of order $8$; in both the transvection with matrix rows $(1, 1)$ and $(0, 1)$ is not a product of commutators. The sentence now names these two exceptions, and so do the techniques entry for [[tech.write-generators-as-commutators]] and the Connections. The script now asserts, under this unit's id, the orders of $SL_2(\mathbb{F}_q)$ and of their derived subgroups for $q = 2, 3, 5, 7$ ($3$, $8$, $120$, $336$) and that the transvection lies in the derived subgroup exactly for $q = 5, 7$. The general claim, that $SL_n(F)$ is perfect in every other case, is cited and not checked.
15. The same unit (the proof), nit. With "abelian series" defined to end in $1$, "any abelian series ... so $H_k \ne 1$" left a contradiction implicit. The proof now takes any chain of subgroups with each term normal in the one before and abelian factors, shows its last term contains every $3$-cycle, and concludes that $H$ has no abelian series. The Idea, the Packaging and the comparison paragraph use the same wording.
16. [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]] ("Comparing the two proofs"), nit. "Both proofs generalise without change" to any divisor-closed set $S$ was inaccurate: Proof B as written uses only that $|N|$ and $|G/N|$ are less than $|G|$, which suffices for $\lbrace 1, \dots, 59 \rbrace$ but not for every divisor-closed $S$. Now: both generalise with one change each; in Proof A every composition factor, and in Proof B each of $N$ and $G/N$, has order dividing $|G|$ by Lagrange's theorem, so in $S$.
17. [[grp.solvable.pair-groups-of-order-20-and-42]] (the answer, the paragraph after the three steps), nit. "That order" had no antecedent. The principle is now stated for the divisors of a fixed positive integer $n$: if every group whose order divides $n$, and is neither $1$ nor a prime, has a proper non-trivial normal subgroup, then every group whose order divides $n$ is solvable.
18. The same unit (step 3 of the answer) and the `assumes` reason for [[grp.solvable.closure-properties]], nit. Step 3 said both cases assemble by part 3 of the closure theorem, but the cases write down an abelian series and use definition (b). Step 3 now says that each case wrote down an abelian series through the normal subgroup of step 1, and that part 3 of the closure theorem is the equivalent general form; the `assumes` reason now names step 3 of the answer.
19. The section "Techniques in this lesson", the entry for [[tech.assemble-from-normal-subgroup-and-quotient]], nit. Exercise 13(a) makes exactly this move ($G'$ proper would be solvable, $G/G'$ abelian). Exercise 13(a) was added to the entry and to the Techniques line of [[x.grp.solvable.orders-and-symmetric-groups.13]].
20. Front matter, `assumes`, nit. [[grp.solvable.solvable-equivalent-definitions]] is cited in the Uses of Proof A for $p$-groups (refining an abelian series to factors of prime order) and of Proof A on orders below $60$ (definition (c)), but was not in `assumes`. It was added, with that reason.

**Changed in round 2.** The text of six units changed: [[grp.solvable.pair-groups-of-order-20-and-42]], [[grp.solvable.order-below-60-solvable.proof-minimal-counterexample-is-simple]], [[grp.solvable.sn-not-solvable.proof-three-cycles-survive-abelian-quotients]], [[grp.solvable.false-three-primes-always-solvable]], [[grp.solvable.false-infinite-p-group-is-solvable]] and [[x.grp.solvable.orders-and-symmetric-groups.13]]; so did the front matter (two `assumes` reasons changed, one entry added, and `checks`), the section "Techniques in this lesson", the Connections and this record. This changed text has not been re-examined by an attacker. Every unit keeps the marks it had: all are `attacked` (round 1 read every unit), and `script` stays only on the units whose concrete claims the script asserts. Proof C for $S_n$ stays `attacked` only: the script asserts the new claim on $SL_2(\mathbb{F}_2)$ and $SL_2(\mathbb{F}_3)$, but its argument is general.

**Script.** `checks/orders_and_symmetric_groups.py` (plain Python with sympy, permutations composed right to left, $[x,y] = xyx^{-1}y^{-1}$) asserts the concrete claims of the units marked `script`: for the pair, the allowed values of $n_5$ in order $20$ and of $n_7$ in order $42$ (and of $n_5$ in order $60$), the order of the affine groups of $\mathbb{F}_5$ and $\mathbb{F}_7$, that their elements of prime order $5$, resp. $7$, are exactly the non-identity translations, the fixed point and order of each non-translation, normality of the translations, the homomorphism to $\mathbb{F}_p^\times$ and its cyclic image; for the theorem that $A_n$ is perfect, the identity $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$ for every ordered choice of five distinct points of $\lbrace 1, \dots, 7 \rbrace$, $A_5' = A_5$, $S_5' = A_5$, the twenty $3$-cycles as one class of $S_5$ and of $A_5$, and $S_n'$ of index $2$ with $A_n'$ equal to it for $n = 6, 7$; for the theorem on $S_n$ and its Proofs A and B, the derived series of $S_1, \dots, S_7$ (orders), the two products of $3$-cycles quoted, and that $n!/2$ is not prime for $4 \le n \le 11$; for the smallest non-solvable group, that $A_5$ has order $60$ and is not solvable; for the examples, the derived series of $S_5$ and the sorting of $1, \dots, 59$ by shape, with the six left-over orders, their factorisations and the orders with three prime divisors up to $60$; for Proof C for $S_n$, the orders of $SL_2(\mathbb{F}_q)$ and of its derived subgroup for $q = 2, 3, 5, 7$ and whether the transvection lies in it; for the false statements, the class sizes and centre of $A_5$, the number of distinct prime divisors and of prime factors with multiplicity of $60$, the shapes of the integers below $2000$ with at most three prime factors counted with multiplicity, all $64$ commutators of $3$-cycles in $A_4$ and $A_4' = V_4$, the two commutators quoted, the $59$ subgroups of $A_5$ and their orders and solvability, the order of $GL_3(\mathbb{F}_2)$, that it is perfect and simple (normal closures), its class sizes and $5 \nmid 168$, the count of $n_{13}$ in order $780$, and the simplicity of $C_3$; for the exercises, the answers of Exercises 1, 3, 4 (both commutators, and that every element of $A_5$ is a commutator), 5 ($n_2 = 3$, $n_3 = 4$ in $S_4$ from its $30$ subgroups), 6, 7 (the counts, the kernel $V_4$ in $S_4$ and the kernel of order $3$ in $C_3 \times A_4$), 8 (for all primes $p < q$ with $p < 60$, $q < 200$, the count forces $n_q = 1$ in order $p^2q^2$ except for $(2, 3)$; and the count in order $100$), 10 (order, non-solvability, centre and $31$ involutions of $A_5 \times C_2$, trivial centre of $S_5$), 11 (the arithmetic, and that left multiplication by an involution is odd in groups of order $10$, $30$ and $42$), 12 (the $156$ subgroups of $S_5$, which of them contain $A_5$, the largest solvable order $24$, and the solvable subgroup of order $48$ in $S_6$), 13 (order, centre, perfection, solvability of all proper subgroups, normal subgroups and the single involution of $SL_2(\mathbb{F}_5)$), 15, 16, 17 (factorisations and counts) and 18 (class sizes in $S_4$, $A_4$ and $A_5$, the centrality of the two elements quoted).

**Not checked by script.** The theorems on $p$-groups, on orders $pq$, $p^2q$, $pqr$, the reduction lemma, the theorem on orders below $60$, Burnside's theorem, the odd order theorem and the equivalence of its forms, and their proofs, which are general arguments; Proof C for $S_n$ (beyond the instances of $SL_2$ listed) and the proofs of the other statements beyond the instances listed; the claim that $SL_n(F)$ is perfect apart from the two exceptions; the false statement on infinite $p$-groups, whose witness is infinite and comes from the previous lesson; Exercises 2, 9 and 14, which have no concrete claim. The historical remarks in the units on Burnside's theorem and the odd order theorem (the years, the length of the published proof, the machine-checked version) are not checked by anything in this repository.
