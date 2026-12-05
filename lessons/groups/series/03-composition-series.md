---
id: lesson.grp.series.composition-series
title: Composition series
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: A composition series is a subnormal series in the sense defined there (written downwards, factors G_i/G_(i+1), length counting repeated terms); the theorem on series through a subnormal subgroup uses that a subgroup is subnormal exactly when it is a term of a subnormal series.
  - id: grp.series.refinement
    reason: The theorem that a series without repeated terms is a composition series exactly when it has no proper subnormal refinement is stated with refinements and proper refinements as defined there.
  - id: grp.series.subnormal-closure-properties
    reason: The solution of Exercise 15 uses that subnormality is transitive and that H cap K is subnormal in K when H is subnormal in G; the comparison after the proofs of existence uses transitivity to pass the chain conditions on subnormal subgroups from G to a term of the descent.
  - id: grp.series.order-from-factors
    reason: The proof of the theorem on abelian groups, the false statement on length (minimality of A_5) and Exercises 4 and 12 use that the order of a finite group is the product of the orders of the factors of a series.
  - id: grp.series.splicing-series
    reason: Proof B of the theorem on series through a normal subgroup pulls a composition series of each factor back into the gap between two terms; Exercises 6(d) and 16 splice series of a normal subgroup and of its quotient.
  - id: grp.series.series-on-subgroups-and-quotients
    reason: The solutions of Exercises 6(a) and 13 use the series induced on a subgroup and on a quotient, with factors that are subgroups or quotients of the old factors; the false statement on subgroups names the place where this stops helping.
  - id: grp.homs.simple-group
    reason: Composition series are defined by asking every factor to be simple; the trivial group is not simple.
  - id: grp.homs.maximal-normal-subgroup
    reason: Every use of a maximal normal subgroup M here passes through the equivalence "M is a maximal normal subgroup of G exactly when G/M is simple", which is that unit's and is cited, not proved.
  - id: grp.homs.correspondence
    reason: The proof that a series without repeated terms is a composition series exactly when it cannot be refined turns subgroups between G_(i+1) and G_i into subgroups of G_i/G_(i+1); Exercise 3(b) lifts a series of a quotient.
  - id: grp.homs.third-isomorphism
    reason: Proof B of the theorem on series through a normal subgroup identifies the factors of a pulled-back series with factors of the quotient.
  - id: grp.homs.second-isomorphism
    reason: The solution of Exercise 13 identifies (N cap G_i)/(N cap G_(i+1)) with a normal subgroup of G_i/G_(i+1).
  - id: grp.homs.simple-abelian
    reason: Both proofs of the theorem on cyclic groups and the proof of the theorem on abelian groups use that an abelian group is simple exactly when it has prime order.
  - id: grp.cosets.lagrange
    reason: The length bound in Proof B of existence (a chain of subgroups of a finite group G without repeated terms has at most log_2 |G| steps) applies Lagrange's theorem to each step; Proof A for cyclic groups gets the orders of the factors of a cyclic group from it.
  - id: grp.cosets.index-multiplicative
    reason: The length bound in Proof B of existence multiplies the indices of the steps of a chain; the solution of Exercise 10(a) uses [G:N] = [G:M][M:N].
  - id: grp.cosets.quotient-of-cyclic
    reason: Proof A of the theorem on cyclic groups uses that a quotient of a cyclic group is cyclic of the expected order.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Both proofs of the theorem on cyclic groups use that C_n has exactly one subgroup of each order d dividing n, and that the one of order e lies in the one of order d exactly when e divides d.
  - id: grp.foundations.subgroups-of-infinite-cyclic
    reason: The witness that Z has no composition series uses that every non-trivial subgroup of Z is infinite cyclic.
  - id: grp.permutations.normal-subgroups-of-s4
    reason: The example of S_4 and A_4 reads off their maximal normal subgroups from the lists of normal subgroups.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The example of S_5 and Exercise 8 use that for n >= 5 the normal subgroups of S_n are 1, A_n and S_n.
  - id: grp.permutations.an-simple
    reason: The example of S_5, Exercise 8 and the false statements with witness A_5 use that A_n is simple for n >= 5.
  - id: grp.permutations.finitary-alternating-group-simple
    reason: The example of an infinite group with a composition series, the witness that subgroups need not inherit composition series, and Exercises 6, 7 and 14 use that the even permutations of finite support of an infinite set form a simple group.
  - id: grp.sylow.no-simple-below-60
    reason: Used only to show that A_5 is a smallest witness to two false statements.
  - id: grp.classification.order-up-to-7
    reason: Lists the groups of order at most 7. Used for the minimality of V_4 in the false statement on uniqueness and of S_3 in Exercise 7(b); in Exercise 2 to know that no group of order 4 or 6 is simple and to recognise the non-abelian subgroups <r^2, s> and <r^2, rs> of order 6 of D_6 as S_3; and in Exercises 3(a) and 3(b) to recognise a non-abelian group of order 6 as S_3.
  - id: grp.zoo.s3
    reason: The example of S_3 reads its normal subgroups 1, A_3, S_3 off the data sheet.
  - id: grp.cosets.index-two-normal
    reason: Exercise 2 (the subgroups of index 2 of D_4, Q_8 and D_6) and Exercise 14(e) (the translations in D_infinity) use that a subgroup of index 2 is normal.
  - id: grp.cosets.dedekind-law
    reason: Case 2 of the solution of Exercise 13 uses Dedekind's law to get G_i = G_(i+1) A_i from G_i N = G_(i+1) N.
  - id: grp.cosets.finite-index-contains-normal
    reason: The solution of Exercise 16 uses that a subgroup of finite index contains a normal subgroup of finite index.
  - id: grp.pgroups.centre-nontrivial
    reason: The solution of Exercise 12 uses that a non-trivial finite p-group has non-trivial centre, to show that a simple p-group is abelian.
  - id: grp.products.subgroups-of-cp-squared
    reason: The solution of Exercise 11(b) uses that C_p x C_p has exactly p + 1 subgroups of order p.
  - id: grp.series.normal-closure-series
    reason: The proof in Exercise 17 decides subnormality of a reflection subgroup by its normal closure series (a subgroup is subnormal exactly when that series reaches it); the Where else of Exercise 15 refers to it.
  - id: grp.zoo.q8-subgroup-lattice
    reason: Exercise 2 takes from it that -1 is the only element of order 2 of Q_8, so that its subgroups of order 4 are the cyclic groups <i>, <j>, <k>.
  - id: grp.zoo.pruefer-group-subgroups
    reason: The comparison after the proofs of existence uses that the subgroups of Z(p^infinity) are its finite layers and itself, forming one chain, so that it has the descending chain condition on subgroups and no maximal proper subgroup.
  - id: grp.homs.false-every-group-has-maximal-normal
    reason: The remark after the theorem on maximal normal subgroups takes from it that (Q, +) has no maximal normal subgroup, the witness that finiteness is needed.
  - id: grp.permutations.centre-of-sn
    reason: Exercise 4(b) distinguishes S_5 from A_5 x C_2 by the trivial centre of S_5.
  - id: grp.permutations.sign
    reason: Exercise 7(c) defines the sign of a permutation of finite support through the sign on a finite set containing its support, and uses that it is a homomorphism there.
  - id: grp.zoo.z
    reason: The opening pair and the first false statement use the integers under addition.
  - id: grp.zoo.v4
    reason: V_4 is the smallest group with more than one composition series.
techniques: [tech.take-a-maximal-normal-subgroup, tech.induct-on-the-order, tech.choose-an-extremal-object, tech.iterate-until-the-chain-stabilises, tech.lift-from-a-quotient, tech.assemble-from-normal-subgroup-and-quotient, tech.restrict-and-project-a-series, tech.apply-dedekind-modular-law, tech.induct-along-a-series, tech.combine-all-conjugates, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.drop-a-hypothesis]
connections:
  - from: grp.series.composition-series
    rel: uses
    to: grp.series.subnormal-subgroup
    reason: A composition series is a subnormal series whose factors are simple, so each of its terms is a subnormal subgroup.
  - from: grp.series.composition-iff-unrefinable
    rel: uses
    to: grp.homs.correspondence
    reason: The subgroups that can be inserted between G_(i+1) and G_i are the preimages of the normal subgroups of G_i/G_(i+1), by the correspondence theorem.
  - from: grp.series.composition-series-exists
    rel: uses
    to: grp.series.maximal-normal-subgroup
    reason: Proof A takes a maximal normal subgroup at each step, so that the top factor is simple, and continues inside it.
  - from: grp.series.maximal-normal-subgroup
    rel: specialises
    to: grp.order.maximal-normal-subgroup-exists
    reason: A finite group is finitely generated, so the finite case is a case of the statement for finitely generated groups; the finite case needs only a choice of largest order, not Zorn's lemma.
  - from: grp.series.composition-series-through-a-normal-subgroup
    rel: specialises
    to: grp.series.refine-to-composition-series
    reason: Lesson 04 proves, by the Schreier refinement theorem, that in any group with a composition series every subnormal series without repetition refines to one; here the group is finite and the length bound log_2 |G| does the work.
  - from: grp.series.jordan-holder
    rel: uses
    to: grp.series.composition-iff-unrefinable
    reason: The proof of Jordan-Holder from the Schreier refinement theorem needs that a composition series has no proper subnormal refinement, so that refining it only repeats terms.
  - from: grp.series.composition-series-of-cyclic-groups
    rel: illuminates
    to: grp.series.arithmetic-from-jordan-holder
    reason: Composition series of C_n are the ordered factorisations of n into primes, so the Jordan-Holder theorem for C_n is the uniqueness of prime factorisation.
  - from: grp.series.abelian-composition-series
    rel: uses
    to: grp.homs.simple-abelian
    reason: The factors of a composition series of an abelian group are simple abelian groups, hence of prime order, and the order formula then makes the group finite.
checks:
  scripts: [checks/composition_series.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 17 changed units and units with an error or gap, and the assumes list"}
---

# Composition series

Throughout, a series of a group $G$ is written downwards, $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$, as in [[grp.series.subnormal-subgroup]]. It is subnormal when $G_{i+1} \trianglelefteq G_i$ for each $i$; its factors are the groups $G_i / G_{i+1}$; its length is $n$, repeated terms counted. Refinements and proper refinements are as in [[grp.series.refinement]]. A group is *simple* if it is not trivial and its only normal subgroups are $1$ and itself ([[grp.homs.simple-group]]); the trivial group is not simple. $C_n$ is the cyclic group of order $n$, and $D_n$ is the dihedral group of order $2n$.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-c12-and-z check=attacked -->
**Refining a series of $\mathbb{Z}/12$ and of $\mathbb{Z}$.**

*Case 1: $\mathbb{Z}/12$.* Write the group additively, and write $d\mathbb{Z}/12$ for the subgroup generated by the class of $d$. Every subgroup is normal, since the group is abelian. Start from the series

$$\mathbb{Z}/12 \;>\; 4\mathbb{Z}/12 \;>\; 0 ,$$

with terms of orders $12, 3, 1$ and factors of orders $4$ and $3$. The top factor, of order $4$, is cyclic and has a subgroup of order $2$; its preimage is $2\mathbb{Z}/12$, of order $6$, and it fits between the first two terms:

$$\mathbb{Z}/12 \;>\; 2\mathbb{Z}/12 \;>\; 4\mathbb{Z}/12 \;>\; 0 , \qquad \text{factors of orders } 2,\ 2,\ 3 .$$

Now nothing more can be inserted. A subgroup $K$ strictly between two consecutive terms would give a subgroup strictly between $1$ and a factor, and each factor has prime order, so by Lagrange's theorem it has no such subgroup. There is also a cruder reason: each strict step at least halves the order, and $12 < 2^4$, so a chain of subgroups of $\mathbb{Z}/12$ without repeated terms has at most three steps.

*Case 2: $\mathbb{Z}$.* Start from the series $\mathbb{Z} > 4\mathbb{Z} > 0$. The top factor $\mathbb{Z}/4\mathbb{Z}$ has order $4$, and as before $2\mathbb{Z}$ fits in: $\mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > 0$. The factors are $\mathbb{Z}/2\mathbb{Z}$, $2\mathbb{Z}/4\mathbb{Z}$, both of order $2$, and $4\mathbb{Z}/0 \cong \mathbb{Z}$. But now the bottom factor is infinite cyclic, and $8\mathbb{Z}$ fits between $4\mathbb{Z}$ and $0$:

$$\mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > 8\mathbb{Z} > 0 , \qquad \mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > 8\mathbb{Z} > 16\mathbb{Z} > 0 , \qquad \dots$$

Whatever has been done, the last non-zero term is $2^k \mathbb{Z}$, and $2^{k+1}\mathbb{Z}$ lies strictly between it and $0$.

**Prompt.** In Case 1 the refining stops, and in Case 2 it never does. Name two things that stop it in Case 1. What would a series of $\mathbb{Z}$ that cannot be refined have to end with?

<details>
<summary>What the two cases share, and where they differ</summary>

In both cases the move is the same: find a factor that has a proper non-trivial normal subgroup, and insert its preimage. The refining stops exactly when every factor has no such subgroup, that is, when every factor is simple. In $\mathbb{Z}/12$ that happens once the factors have prime order.

Two things stop it in Case 1. First, each factor eventually becomes simple. Second, and behind the first, the group is finite: every insertion splits one non-trivial factor into two non-trivial factors, each of order at least $2$, and the orders of the factors multiply to $12$, so there can never be more than three of them.

In Case 2 the bottom factor is always a non-zero subgroup of $\mathbb{Z}$, which is again infinite cyclic and never simple, so a series of $\mathbb{Z}$ that cannot be refined would have to end with a simple subgroup above $0$, and $\mathbb{Z}$ has none. The series of this lesson that cannot be refined are the composition series; $\mathbb{Z}/12$ has them and $\mathbb{Z}$ does not.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.composition-series check=attacked -->
**Definition (composition series).** A *composition series* of a group $G$ is a subnormal series

$$G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$$

every factor $G_i / G_{i+1}$ of which is a simple group. The *factors* of the composition series are these $n$ simple groups, listed in order.

- A simple group is not trivial, so a composition series has no repeated terms: $G_i \ne G_{i+1}$ for every $i$, and the inclusions are strict. Its length $n$ is therefore also its number of non-trivial factors.
- The trivial group has exactly one composition series, the series $1 = G_0$ of length $0$, which has no factors. A simple group $S$ has the composition series $S > 1$ of length $1$.
- A group *has a composition series* if at least one exists. Not every group has one ([[grp.series.false-every-group-has-a-composition-series]]); every finite group has one ([[grp.series.composition-series-exists]]).
- A group may have several composition series. That any two of them have the same length and the same factors up to order and isomorphism is the Jordan–Hölder theorem, [[grp.series.jordan-holder]], proved in a later lesson. Nothing in this lesson uses it.

<!-- unit: kind=theorem id=grp.series.maximal-normal-subgroup check=attacked -->
**Theorem (maximal normal subgroups exist in finite groups).** A *maximal normal subgroup* of a group $G$ is a normal subgroup $M \ne G$ such that no normal subgroup $K$ of $G$ satisfies $M < K < G$. By [[grp.homs.maximal-normal-subgroup]], a normal subgroup $M$ of $G$ is a maximal normal subgroup exactly when $G/M$ is simple. That equivalence belongs to the cluster on homomorphisms and is cited here, not proved.

Let $G$ be a finite group and $N$ a normal subgroup of $G$ with $N \ne G$. Then $N$ is contained in some maximal normal subgroup $M$ of $G$, and $G/M$ is simple. In particular every non-trivial finite group has a maximal normal subgroup, and so a simple quotient.

Finiteness is needed: $(\mathbb{Q}, +)$ is not trivial and has no maximal normal subgroup ([[grp.homs.false-every-group-has-maximal-normal]]).

<!-- unit: kind=theorem id=grp.series.composition-iff-unrefinable check=attacked -->
**Theorem (composition series are the series that cannot be refined).** Let $G$ be any group, finite or not, and let

$$G = G_0 > G_1 > \cdots > G_n = 1$$

be a subnormal series of $G$ without repeated terms. Then it is a composition series if and only if it has no proper refinement that is a subnormal series.

The hypothesis "without repeated terms" is used, and cannot be dropped ([[grp.series.false-unrefinable-series-is-a-composition-series]]).

<!-- unit: kind=theorem id=grp.series.composition-series-exists check=attacked -->
**Theorem (existence).** Every finite group has a composition series.

<!-- unit: kind=theorem id=grp.series.composition-series-through-a-normal-subgroup check=attacked -->
**Theorem (refining to a composition series).** Let $G$ be a finite group. Every subnormal series of $G$ without repeated terms has a refinement that is a composition series. In particular every subnormal subgroup of $G$, and so every normal subgroup, is a term of some composition series of $G$.

<!-- unit: kind=theorem id=grp.series.composition-series-of-cyclic-groups check=attacked -->
**Theorem (composition series of a cyclic group).** Let $n \ge 1$, and write $n = p_1^{a_1} \cdots p_k^{a_k}$ with $p_1, \dots, p_k$ distinct primes and each $a_j \ge 1$; put $m = a_1 + \cdots + a_k$. For each divisor $d$ of $n$ let $U_d$ be the subgroup of $C_n$ of order $d$.

1. For every sequence $(q_1, \dots, q_m)$ of primes with $q_1 q_2 \cdots q_m = n$, the chain

$$C_n = U_{d_0} > U_{d_1} > \cdots > U_{d_m} = 1, \qquad d_i = \frac{n}{q_1 \cdots q_i},$$

is a composition series of $C_n$ whose factors are $C_{q_1}, C_{q_2}, \dots, C_{q_m}$ in that order.
2. Every composition series of $C_n$ arises in this way from exactly one such sequence.
3. So $C_n$ has exactly

$$\frac{(a_1 + \cdots + a_k)!}{a_1! \cdots a_k!}$$

composition series, one for each ordering of the prime factors of $n$ counted with multiplicity. For $n = 1$ the empty sequence gives the one series of length $0$.

<!-- unit: kind=theorem id=grp.series.abelian-composition-series check=attacked -->
**Theorem (abelian groups).** Let $A$ be an abelian group.

1. $A$ has a composition series if and only if $A$ is finite.
2. If $A$ is finite of order $p_1^{a_1} \cdots p_k^{a_k}$, with distinct primes $p_j$, then every composition series of $A$ has length $a_1 + \cdots + a_k$, and its factors are cyclic of prime order, with $C_{p_j}$ occurring exactly $a_j$ times for each $j$.

That an abelian group is simple exactly when it has prime order is [[grp.homs.simple-abelian]], from the cluster on homomorphisms.

## Proofs

<!-- unit: kind=proof id=grp.series.maximal-normal-subgroup.proof-take-a-largest-proper-normal-subgroup of=grp.series.maximal-normal-subgroup check=attacked -->
**Proof that maximal normal subgroups exist in a finite group.**

*Idea.* Among the proper normal subgroups that contain $N$, take one of largest order. A normal subgroup strictly above it would be a larger member of the same family.

Let $\mathcal{F}$ be the set of normal subgroups $K$ of $G$ with $N \le K$ and $K \ne G$. It contains $N$, so it is not empty, and it is finite because $G$ is finite and so has finitely many subsets. Choose $M \in \mathcal{F}$ of largest order. Then $M$ is normal in $G$, $M \ne G$, and $N \le M$.

Suppose $K$ is a normal subgroup of $G$ with $M < K < G$. Then $N \le M \le K$ and $K \ne G$, so $K \in \mathcal{F}$. And $K$ strictly contains the finite set $M$, so $|K| > |M|$. This contradicts the choice of $M$. So no such $K$ exists, and $M$ is a maximal normal subgroup of $G$. By [[grp.homs.maximal-normal-subgroup]], $G/M$ is simple.

For the last sentence of the theorem: if $G$ is not trivial, then $N = 1$ is a normal subgroup different from $G$, and the first part applies to it. $\blacksquare$

*Uses.* [[grp.homs.maximal-normal-subgroup]] (only for "$G/M$ is simple").
*Packaging.* Direct: an extremal choice, then a contradiction with it.

The proof uses finiteness only to know that the family $\mathcal{F}$ has a member of largest order. Any hypothesis that stops a strictly increasing chain of normal subgroups would do; that is the ascending chain condition on normal subgroups ([[grp.series.chain-conditions]]). For finitely generated groups the same conclusion holds with Zorn's lemma in place of a largest order ([[grp.order.maximal-normal-subgroup-exists]]). Climbing from $N$ through a strictly increasing chain $N < K_1 < K_2 < \cdots$ of proper normal subgroups until it stops is the same choice made one step at a time, not a second idea, so only one proof is given.

<!-- unit: kind=proof id=grp.series.composition-iff-unrefinable.proof-insert-a-normal-subgroup-of-a-factor of=grp.series.composition-iff-unrefinable check=attacked -->
**Proof that a series without repeated terms is a composition series exactly when it cannot be refined.**

*Idea.* The subgroups that can be inserted between $G_i$ and $G_{i+1}$ are exactly the preimages of the normal subgroups of $G_i / G_{i+1}$ other than $1$ and the whole factor.

Fix $i$. Since $G_{i+1} \trianglelefteq G_i$, the correspondence theorem [[grp.homs.correspondence]], applied to the group $G_i$ and its normal subgroup $G_{i+1}$, says: the rule $K \mapsto K / G_{i+1}$ is a bijection from the subgroups $K$ with $G_{i+1} \le K \le G_i$ to the subgroups of $G_i / G_{i+1}$; it preserves inclusion; and $K \trianglelefteq G_i$ exactly when $K/G_{i+1} \trianglelefteq G_i / G_{i+1}$. $(\ast)$

*If the series is not a composition series, it has a proper subnormal refinement.* Some factor $G_i / G_{i+1}$ is not simple. It is not trivial, because $G_i \ne G_{i+1}$; this is where the hypothesis on repeated terms is used. A non-trivial group that is not simple has a normal subgroup other than $1$ and itself. By $(\ast)$ that subgroup is $K / G_{i+1}$ for a subgroup $K$ with $K \trianglelefteq G_i$, and $G_{i+1} < K < G_i$ because $K/G_{i+1}$ is neither $1$ nor the whole factor. Also $G_{i+1} \trianglelefteq K$: conjugation by an element of $K$ is conjugation by an element of $G_i$, which carries $G_{i+1}$ to itself. So inserting $K$ between $G_i$ and $G_{i+1}$ gives a subnormal series. It refines the given one, and properly, because $K$ lies strictly between two consecutive terms of a strictly decreasing chain and so is not one of its terms.

*If the series has a proper subnormal refinement, it is not a composition series.* Let the refinement have a term $K$ that is not a term of the given series. By [[grp.series.refinement]], the terms of the refinement are those of the given series with further terms inserted between consecutive ones, so for some $i$ the part of the refinement from $G_i$ to $G_{i+1}$ reads

$$G_i = K_0 \ge K_1 \ge \cdots \ge K_r = G_{i+1}, \qquad K_{j+1} \trianglelefteq K_j ,$$

and $K$ is one of the $K_j$. Let $t$ be the least index with $K_t \ne G_i$; it exists because $K_r = G_{i+1} \ne G_i$. Then $K_{t-1} = G_i$, so $K_t \trianglelefteq G_i$. If $K_t$ were $G_{i+1}$, then every $K_j$ with $j \ge t$ would lie between $G_{i+1}$ and $K_t = G_{i+1}$ and so equal $G_{i+1}$, and every $K_j$ with $j < t$ equals $G_i$; then no $K_j$ would be new, against the choice of $K$. So $G_{i+1} < K_t < G_i$ and $K_t \trianglelefteq G_i$. By $(\ast)$, $K_t / G_{i+1}$ is a normal subgroup of $G_i / G_{i+1}$ other than $1$ and the whole factor, so this factor is not simple. $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.series.refinement]], [[grp.homs.simple-group]].
*Packaging.* Both directions by contraposition.

<!-- unit: kind=proof id=grp.series.composition-series-exists.proof-descend-through-maximal-normal-subgroups of=grp.series.composition-series-exists check=attacked -->
**Proof A of existence: descend through maximal normal subgroups.**

*Idea.* Take a maximal normal subgroup $M$ of $G$; the top factor $G/M$ is then simple. Find a composition series of the smaller group $M$ in the same way.

Strong induction on $|G|$. If $|G| = 1$, the series $G$ of length $0$ is a composition series. Let $|G| > 1$ and suppose every group of smaller order has a composition series. By [[grp.series.maximal-normal-subgroup]], $G$ has a maximal normal subgroup $M$, and $G/M$ is simple. Since $M \ne G$ and $G$ is finite, $|M| < |G|$, so $M$ has a composition series $M = M_0 > M_1 > \cdots > M_k = 1$. Then

$$G > M = M_0 > M_1 > \cdots > M_k = 1$$

is a subnormal series of $G$: $M \trianglelefteq G$, and $M_{j+1} \trianglelefteq M_j$ for each $j$. Its factors are $G/M$, which is simple, and the factors $M_j / M_{j+1}$, which are simple. So it is a composition series of $G$. $\blacksquare$

*Uses.* [[grp.series.maximal-normal-subgroup]].
*Packaging.* Strong induction on the order of the group.

<!-- unit: kind=proof id=grp.series.composition-series-exists.proof-take-a-series-of-greatest-length of=grp.series.composition-series-exists check=attacked -->
**Proof B of existence: take a longest series.**

*Idea.* In a finite group a series without repeated terms is short, so there is a longest one; and a longest one cannot be refined, so it is a composition series.

*The length bound.* Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a chain of subgroups of $G$ without repeated terms; it need not be subnormal. Each index $[G_i : G_{i+1}]$ is at least $2$, because $G_{i+1} \ne G_i$. By Lagrange's theorem [[grp.cosets.lagrange]], $|G_i| = [G_i : G_{i+1}]\,|G_{i+1}|$ for each $i$, so, multiplying these equations (or applying [[grp.cosets.index-multiplicative]] along the chain), $|G| = [G_0 : G_1] \cdots [G_{n-1} : G_n] \cdot |G_n|$, with $|G_n| = 1$. So $|G| \ge 2^n$, that is, $n \le \log_2 |G|$.

*A longest series.* The subnormal series of $G$ without repeated terms form a non-empty family: it contains $G > 1$ if $G$ is not trivial, and the series $G$ of length $0$ if it is. Their lengths are bounded by $\log_2 |G|$, so the family has a member $S$ of greatest length.

*It cannot be refined.* Suppose $S$ had a proper refinement $T$ that is a subnormal series. Delete repeated terms from $T$, keeping one term from each run of equal consecutive terms. The result $T'$ is still a subnormal series, since if $K_j = K_{j+1}$ then $K_{j+2} \trianglelefteq K_{j+1} = K_j$. It has no repeated terms, it still contains every term of $S$, and it also contains the term of $T$ that is not a term of $S$. So $T'$ is longer than $S$, against the choice of $S$. Hence $S$ has no proper subnormal refinement, and by [[grp.series.composition-iff-unrefinable]] it is a composition series. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]], [[grp.series.composition-iff-unrefinable]].
*Packaging.* An extremal choice; contradiction.

**Comparing the two proofs.** They rest on different ideas. Proof A is a recursion from the top: it builds the series one simple quotient at a time, and all it needs from finiteness is that maximal normal subgroups exist and that the orders fall. Proof B constructs nothing: it shows that a longest series must be a composition series, and it uses finiteness only through the bound $n \le \log_2 |G|$.

What each shows that the other hides: Proof B shows that what matters is a bound on the lengths of series. It proves, word for word, that any group, finite or not, in which the subnormal series without repeated terms have bounded length has a composition series (Exercise 6(c)). Proof A shows how a composition series is found in practice, and how every composition series arises: its second term is always a maximal normal subgroup. That is the start of the count of composition series in [[grp.series.counting-composition-series]]. In $\mathbb{Z}$ both fail, and at different places: $\mathbb{Z}$ has maximal normal subgroups $p\mathbb{Z}$, so Proof A can start, but the descent $\mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > \cdots$ never reaches $0$; and Proof B's bound fails, since $\mathbb{Z}$ has series without repeated terms of every length.

Which generalises: Proof B generalises word for word only where the lengths of series without repeated terms are known in advance to be bounded (Exercise 6(c)). The proof for groups with chain conditions ([[grp.series.chain-conditions]]) is Proof A. Let $G$ have the ascending and the descending chain condition on subnormal subgroups. A normal subgroup of a term $M$ of the descent is subnormal in $M$, and $M$ is subnormal in $G$, so it is subnormal in $G$, subnormality being transitive ([[grp.series.subnormal-closure-properties]]). So the normal subgroups of every such $M$ satisfy the ascending chain condition, and, as in the remark after the proof of [[grp.series.maximal-normal-subgroup]], every non-trivial $M$ has a maximal normal subgroup: the descent can always take a further step. The terms $G > M_1 > M_2 > \cdots$ of the descent are subnormal in $G$ and strictly decreasing, so by the descending chain condition there are only finitely many of them, and the descent stops, which it can do only at $1$. Both conditions are needed. The Prüfer group $\mathbb{Z}(p^\infty)$ has the descending chain condition on all its subgroups, since its subgroups are its finite cyclic layers and itself ([[grp.zoo.pruefer-group-subgroups]]), so after one strict step down a chain lies in a finite group; but it has no maximal proper subgroup (same unit), and, being abelian, so no maximal normal subgroup, and Proof A cannot start. Being infinite and abelian, it has no composition series.

<!-- unit: kind=proof id=grp.series.composition-series-through-a-normal-subgroup.proof-refine-until-the-length-bound of=grp.series.composition-series-through-a-normal-subgroup check=attacked -->
**Proof A of refining: insert terms until no more fit.**

*Idea.* While some factor is not simple, insert one term. Each insertion makes the series longer, and the lengths are bounded, so the insertions stop, and they stop at a composition series.

Let $S_0$ be the given series. Suppose $S_j$ has been built: a subnormal series of $G$ without repeated terms that refines $S_0$. If $S_j$ is a composition series, stop. If not, the first half of the proof of [[grp.series.composition-iff-unrefinable]] inserts a single subgroup $K$ strictly between two consecutive terms of $S_j$, with $K$ normal in the term above it and containing the term below it as a normal subgroup. Call the result $S_{j+1}$. It is a subnormal series without repeated terms, it refines $S_j$ and so refines $S_0$, and its length is one more than that of $S_j$.

By the length bound in Proof B of [[grp.series.composition-series-exists]], every $S_j$ has length at most $\log_2 |G|$. So, if $S_0$ has length $n$, the process stops after at most $\log_2 |G| - n$ insertions, and it can stop only at a composition series that refines $S_0$.

*The second sentence.* Let $H$ be a subnormal subgroup of $G$. By [[grp.series.subnormal-subgroup]], $H$ is a term of some subnormal series of $G$: a chain $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ followed by $1 \trianglelefteq H$. Delete repeated terms as in Proof B of existence; $H$ is still a term. By the first sentence this series refines to a composition series, of which $H$ is a term. A normal subgroup is subnormal. $\blacksquare$

*Uses.* [[grp.series.composition-iff-unrefinable]] and its proof, [[grp.series.composition-series-exists]] (only its length bound), [[grp.series.subnormal-subgroup]].
*Packaging.* An iteration that must stop: induction on $\log_2 |G|$ minus the length.

<!-- unit: kind=proof id=grp.series.composition-series-through-a-normal-subgroup.proof-splice-composition-series-of-the-factors of=grp.series.composition-series-through-a-normal-subgroup check=attacked -->
**Proof B of refining: splice in composition series of the factors.**

*Idea.* Each factor $G_i / G_{i+1}$ is itself a finite group, so it has a composition series. Pull that series back into the gap between $G_i$ and $G_{i+1}$, and do this for every $i$.

Let the series be $G = G_0 > G_1 > \cdots > G_n = 1$. Fix $i$. The factor $Q = G_i / G_{i+1}$ is a finite group, so by [[grp.series.composition-series-exists]] it has a composition series $Q = Q_0 > Q_1 > \cdots > Q_r = 1$. By [[grp.series.splicing-series]], applied to the group $G_i$ and its normal subgroup $G_{i+1}$, the preimages $K_j$ of the $Q_j$ under the quotient map $G_i \to Q$ form a chain

$$G_i = K_0 > K_1 > \cdots > K_r = G_{i+1}, \qquad K_{j+1} \trianglelefteq K_j , \qquad K_j / K_{j+1} \cong Q_j / Q_{j+1} ,$$

the isomorphism being the third isomorphism theorem [[grp.homs.third-isomorphism]] applied to $K_{j+1} / G_{i+1} \trianglelefteq K_j / G_{i+1}$. So every factor of this chain is simple. Put the chains for $i = 0, 1, \dots, n-1$ one after another. The result runs from $G$ to $1$, contains every $G_i$, has each term normal in the one before, and has every factor simple. It is a composition series refining the given series. The second sentence of the theorem follows from the first as in Proof A. $\blacksquare$

*Uses.* [[grp.series.composition-series-exists]], [[grp.series.splicing-series]], [[grp.homs.third-isomorphism]].
*Packaging.* Direct, one factor at a time.

**Comparing the two proofs.** Proof A needs no existence theorem; with the series $G > 1$ (or the series of length $0$ when $G = 1$) it proves existence again. Proof B needs existence first, but only for the factors, and it never uses the length bound for $G$. Their ideas differ: Proof A is a global count that forces a process to stop; Proof B is local, gap by gap.

Proof B shows something Proof A hides: by the correspondence theorem, the composition series that refine a given series are exactly those obtained by choosing a composition series of each factor $G_i / G_{i+1}$ independently. So the number of composition series refining $G = G_0 > \cdots > G_n = 1$ is the product, over $i$, of the number of composition series of $G_i / G_{i+1}$. Proof B also generalises in a different direction: it shows that a group $G$ with a normal subgroup $N$ such that $N$ and $G/N$ both have composition series has one, finite or not (Exercise 6(d) and Exercise 16 use this). Proof A generalises to any group in which the lengths of series without repeated terms are bounded.

<!-- unit: kind=proof id=grp.series.composition-series-of-cyclic-groups.proof-chains-of-divisors of=grp.series.composition-series-of-cyclic-groups check=attacked -->
**Proof A for cyclic groups: chains of divisors.**

*Idea.* A subgroup of $C_n$ is fixed by its order, so a series is a chain of divisors of $n$; a factor is simple exactly when the step from one divisor to the next is a prime.

Let $C_n = \langle a \rangle$. By [[grp.foundations.subgroups-of-cyclic]], for each divisor $d$ of $n$ there is exactly one subgroup $U_d$ of order $d$, every subgroup is one of these, and $U_e \le U_d$ exactly when $e$ divides $d$. Since $C_n$ is abelian, every subgroup is normal in every subgroup that contains it, so every chain of subgroups is a subnormal series. A series without repeated terms is therefore

$$C_n = U_{d_0} > U_{d_1} > \cdots > U_{d_m} = 1, \qquad d_0 = n,\ d_m = 1,\ d_{i} \mid d_{i-1},\ d_i \ne d_{i-1} .$$

Its $i$-th factor $U_{d_{i-1}} / U_{d_i}$ is a quotient of a cyclic group, so it is cyclic ([[grp.cosets.quotient-of-cyclic]]), and by Lagrange's theorem it has order $q_i = d_{i-1} / d_i$. It is abelian, so by [[grp.homs.simple-abelian]] it is simple exactly when $q_i$ is prime. So the series is a composition series exactly when every $q_i$ is prime, and then its factors are $C_{q_1}, \dots, C_{q_m}$ in order.

Send such a composition series to the sequence $(q_1, \dots, q_m)$. Its terms are primes and their product is $d_0 / d_m = n$. In the other direction, a sequence of primes with product $n$ gives the divisors $d_i = n / (q_1 \cdots q_i)$, with $d_i = d_{i-1} / q_i$ and $d_m = 1$, hence a composition series. The divisors determine the primes and the primes determine the divisors, so the two rules are inverse to each other. This proves parts 1 and 2.

For part 3: by uniqueness of prime factorisation, a sequence of primes with product $n$ has length $m = a_1 + \cdots + a_k$ and contains $p_j$ exactly $a_j$ times. Such a sequence is fixed by choosing which $a_1$ of the $m$ places hold $p_1$, then which $a_2$ of the remaining places hold $p_2$, and so on, which can be done in

$$\binom{m}{a_1} \binom{m - a_1}{a_2} \cdots \binom{a_k}{a_k} = \frac{m!}{a_1! \cdots a_k!}$$

ways. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.quotient-of-cyclic]], [[grp.cosets.lagrange]], [[grp.homs.simple-abelian]].
*Packaging.* An explicit bijection, then a count.

<!-- unit: kind=proof id=grp.series.composition-series-of-cyclic-groups.proof-choose-the-top-factor-and-induct of=grp.series.composition-series-of-cyclic-groups check=attacked -->
**Proof B for cyclic groups (the count): choose the top factor, then recurse.**

*Idea.* The second term of a composition series of $C_n$ is a subgroup of prime index $p$, and what follows is a composition series of $C_{n/p}$. This gives a recursion for the number, and the multinomial coefficient satisfies the same recursion.

Let $c(n)$ be the number of composition series of $C_n$, and $M(n) = m! / (a_1! \cdots a_k!)$ as in the statement; $c(1) = M(1) = 1$. Let $n > 1$. In a composition series $C_n > G_1 > \cdots$, the factor $C_n / G_1$ is abelian and simple, so it has prime order $p$ by [[grp.homs.simple-abelian]], and $G_1 = U_{n/p}$ by [[grp.foundations.subgroups-of-cyclic]]. The rest of the series is a composition series of $U_{n/p} \cong C_{n/p}$. Conversely, for each prime $p$ dividing $n$, the factor $C_n / U_{n/p}$ has prime order and so is simple, and $U_{n/p}$ followed by any composition series of $U_{n/p}$ is a composition series of $C_n$. Different choices give different series. So

$$c(n) = \sum_{j=1}^{k} c(n / p_j) .$$

The numbers $M(n)$ satisfy the same recursion. Dividing $n$ by $p_j$ lowers $a_j$ and $m$ by one, so $M(n / p_j) = M(n) \cdot a_j / m$, and the sum over $j$ is $M(n) \cdot (a_1 + \cdots + a_k)/m = M(n)$. By strong induction on $n$, $c(n) = M(n)$ for every $n$. $\blacksquare$

*Uses.* [[grp.homs.simple-abelian]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* Strong induction on $n$.

**Comparing the two proofs.** Proof A gives a bijection with words in the primes, so it lists every composition series and its factors, and the count comes for free. Proof B gives only the count (and the top factor), by a recursion. But the recursion "the number of composition series of $G$ is the sum, over the maximal normal subgroups $M$ of $G$, of the number for $M$" holds in every finite group, by Proof A of existence ([[grp.series.counting-composition-series]]); Proof A for cyclic groups depends on the subgroups of $C_n$ being indexed by the divisors of $n$, which is special to cyclic groups. Both use the same fact about factors: a simple abelian group has prime order.

<!-- unit: kind=proof id=grp.series.abelian-composition-series.proof-simple-abelian-is-cyclic-of-prime-order of=grp.series.abelian-composition-series check=attacked -->
**Proof for abelian groups: the factors have prime order.**

*Idea.* Every factor of a composition series of an abelian group is a simple abelian group, so it has prime order. Then the order formula, read from the bottom of the series up, makes the group finite and fixes the factors.

Part 1. If $A$ is finite, it has a composition series by [[grp.series.composition-series-exists]]. Conversely, let $A = A_0 > A_1 > \cdots > A_n = 1$ be a composition series. Each $A_i$ is a subgroup of an abelian group, so abelian, and each factor $A_i / A_{i+1}$ is a quotient of an abelian group, so abelian. It is simple, so by [[grp.homs.simple-abelian]] it has prime order $q_{i+1}$. Show by downward induction on $i$ that $A_i$ is finite of order $q_{i+1} q_{i+2} \cdots q_n$. For $i = n$, $A_n = 1$ and the product is empty. If $A_{i+1}$ is finite, then $A_i$ is the union of the $q_{i+1}$ cosets of $A_{i+1}$ in $A_i$; these are disjoint and each has $|A_{i+1}|$ elements, so $|A_i| = q_{i+1} |A_{i+1}|$. At $i = 0$: $A$ is finite and $|A| = q_1 q_2 \cdots q_n$.

Part 2. Let $A$ be finite of order $p_1^{a_1} \cdots p_k^{a_k}$ and take any composition series. By Part 1 its factors are cyclic of prime orders $q_1, \dots, q_n$ with $q_1 \cdots q_n = |A|$. By uniqueness of prime factorisation, $n = a_1 + \cdots + a_k$ and each $p_j$ occurs exactly $a_j$ times among the $q_i$. $\blacksquare$

*Uses.* [[grp.homs.simple-abelian]], [[grp.series.composition-series-exists]], [[grp.series.order-from-factors]] (the downward induction is its proof, written out for a group not yet known to be finite).
*Packaging.* Direct; induction down the series.

Part 2 is the Jordan–Hölder theorem for finite abelian groups, obtained here from the arithmetic of the integers. In the other direction, [[grp.series.arithmetic-from-jordan-holder]] obtains the uniqueness of prime factorisation from the Jordan–Hölder theorem for $C_n$. Only one proof is given: the argument for Part 1 is the order formula, and no proof by a different idea is known to the writer.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-cyclic-groups check=attacked,script -->
**Example (small cyclic groups).** Write $U_d$ for the subgroup of order $d$, as in [[grp.series.composition-series-of-cyclic-groups]].

- $C_6$, $6 = 2 \cdot 3$: two composition series. The sequence $(2, 3)$ gives $C_6 > U_3 > 1$, with factors $C_2, C_3$; the sequence $(3, 2)$ gives $C_6 > U_2 > 1$, with factors $C_3, C_2$.
- $C_{12}$, $12 = 2^2 \cdot 3$: $3!/(2!\,1!) = 3$ composition series, from the sequences $(2, 2, 3)$, $(2, 3, 2)$, $(3, 2, 2)$:

$$C_{12} > U_6 > U_3 > 1, \qquad C_{12} > U_6 > U_2 > 1, \qquad C_{12} > U_4 > U_2 > 1 .$$

- $C_8$, $8 = 2^3$: one, $C_8 > U_4 > U_2 > 1$. More generally $C_{p^a}$ has exactly one composition series, since the only sequence is $(p, \dots, p)$.

<!-- unit: kind=example id=grp.series.eg-s3-a4-s4 check=attacked,script -->
**Example ($S_3$, $A_4$, $S_4$).** In each case the second term of a composition series is a maximal normal subgroup, read off from the list of normal subgroups.

- $S_3$: the normal subgroups are $1$, $A_3$ and $S_3$ ([[grp.zoo.s3]]). Only $A_3$ is maximal normal: $S_3 / A_3$ has order $2$, while $S_3/1 \cong S_3$ is not simple. $A_3$ has order $3$, so it is simple. So $S_3$ has exactly one composition series, $S_3 > A_3 > 1$, with factors $C_2, C_3$.
- $A_4$: the normal subgroups are $1$, $V_4$ and $A_4$ ([[grp.permutations.normal-subgroups-of-s4]]), with $V_4$ the subgroup of the identity and the three double transpositions. The only maximal normal subgroup is $V_4$, since $A_4/V_4$ has order $3$ and $A_4$ is not simple. In $V_4$ each of the three subgroups of order $2$ is normal of index $2$. So $A_4$ has exactly three composition series, $A_4 > V_4 > K > 1$ with $K$ one of the three subgroups of order $2$ of $V_4$; the factors are $C_3, C_2, C_2$.
- $S_4$: the normal subgroups are $1$, $V_4$, $A_4$ and $S_4$. The only maximal normal subgroup is $A_4$: $S_4/A_4$ has order $2$; $1$ is not maximal normal, since $S_4/1 \cong S_4$ is not simple ($V_4$ is a normal subgroup other than $1$ and $S_4$); and $S_4 / V_4$ has order $6$ and contains the normal subgroup $A_4/V_4$ of order $3$, so it is not simple. So the composition series of $S_4$ are $S_4 > A_4 > V_4 > K > 1$, three of them, with factors $C_2, C_3, C_2, C_2$. The term $K$, for instance the subgroup generated by $(1\,2)(3\,4)$, is subnormal in $S_4$ and not normal in it.

<!-- unit: kind=example id=grp.series.eg-s5 check=attacked,script -->
**Example ($S_5$).** The normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]). The second term of a composition series must be a normal subgroup $G_1 \ne S_5$ with $S_5/G_1$ simple. It is not $1$, because $S_5$ is not simple. So $G_1 = A_5$. Since $A_5$ is simple ([[grp.permutations.an-simple]]), the next term is $1$. So $S_5 > A_5 > 1$ is the only composition series of $S_5$, with factors $C_2$ and $A_5$. Its length is $2$, although $120 = 2^3 \cdot 3 \cdot 5$ has five prime factors.

<!-- unit: kind=example id=grp.series.eg-infinite-simple-group check=attacked -->
**Example (an infinite group with a composition series).** Let $\mathrm{FAlt}(\mathbb{N})$ be the group of even permutations of the set $\mathbb{N}$ of positive integers that move only finitely many points. It is simple ([[grp.permutations.finitary-alternating-group-simple]]), so $\mathrm{FAlt}(\mathbb{N}) > 1$ is a composition series of length $1$. Having a composition series does not make a group finite. What it says is that the group is assembled, by finitely many extensions, from simple groups.

<!-- unit: kind=example id=grp.series.eg-groups-without-composition-series check=attacked -->
**Example (groups with no composition series).** Each of the following is abelian and infinite, so it has no composition series by [[grp.series.abelian-composition-series]]:

- $\mathbb{Z}$ (a direct argument is in the next unit);
- $(\mathbb{Q}, +)$;
- the group of sequences $(x_1, x_2, \dots)$ with each $x_i \in \lbrace 0, 1 \rbrace$ and only finitely many $x_i = 1$, under addition modulo $2$ in each place: an infinite direct sum of copies of $C_2$.

For a non-abelian group the test is less direct. That $\mathbb{Z} \times F$ has no composition series is proved for $F = S_3$ in Exercise 14(d) (and for $F = C_2$ in 14(c), where the group is abelian), and the argument of 14(d) works for every finite group $F$.

<!-- unit: kind=false-statement id=grp.series.false-every-group-has-a-composition-series check=attacked -->
**False: "every group has a composition series."**

*Why it is tempting.* Every finite group has one, and the first step of Proof A of existence is available in many infinite groups: $\mathbb{Z}$ has the maximal normal subgroups $p\mathbb{Z}$, with simple quotients $\mathbb{Z}/p\mathbb{Z}$.

*Witness.* $\mathbb{Z}$. Suppose $\mathbb{Z} = G_0 > G_1 > \cdots > G_n = 0$ were a composition series. Since $\mathbb{Z} \ne 0$, $n \ge 1$, and $G_{n-1} \cong G_{n-1} / G_n$ is simple. But $G_{n-1}$ is a non-zero subgroup of $\mathbb{Z}$, so it is $m\mathbb{Z}$ for some $m \ge 1$ ([[grp.foundations.subgroups-of-infinite-cyclic]]), and $2m\mathbb{Z}$ is a normal subgroup of it other than $0$ and $m\mathbb{Z}$. So $G_{n-1}$ is not simple, a contradiction.

*Where the argument fails.* Proof A of existence is an induction on the order, and $\mathbb{Z}$ has no order to induct on: the descent $\mathbb{Z} > 2\mathbb{Z} > 4\mathbb{Z} > \cdots$ never stops. Proof B needs a bound on the lengths of series without repeated terms, and $\mathbb{Z}$ has such series of every length.

<!-- unit: kind=false-statement id=grp.series.false-unrefinable-series-is-a-composition-series check=attacked,script -->
**False: "a subnormal series that has no proper subnormal refinement is a composition series"** (the hypothesis "without repeated terms" of [[grp.series.composition-iff-unrefinable]], dropped).

*Why it is tempting.* It reads like the theorem, and refining is the only way to make a series finer.

*Witness.* In $G = C_2$, the series $C_2 \ge C_2 \ge 1$ has a trivial factor $C_2 / C_2$, which is not simple, so it is not a composition series. It has no proper refinement: the only subgroups of $C_2$ are $1$ and $C_2$, both already terms, so any refinement only repeats terms. The degenerate case is smaller still: the trivial group's series $1 \ge 1$ of length $1$ cannot be properly refined and is not a composition series.

*Where the argument fails.* In the proof of the theorem, the direction "not a composition series, so it can be refined" takes a factor that is not simple and uses a normal subgroup of it other than $1$ and itself. A trivial factor is not simple and has no such subgroup.

<!-- unit: kind=false-statement id=grp.series.false-composition-series-is-unique check=attacked,script -->
**False: "a finite group has only one composition series."**

*Why it is tempting.* For cyclic groups of prime power order, for $S_3$ and for $S_5$ the composition series is unique, and the factors of a composition series are unique in a sense made precise by [[grp.series.jordan-holder]].

*Witness.* $V_4$ has three composition series, $V_4 > K > 1$ for each of its three subgroups $K$ of order $2$. Order $4$ is the least possible: the groups of order at most $4$ are $1$, $C_2$, $C_3$, $C_4$ and $V_4$ ([[grp.classification.order-up-to-7]]), and each of the first four has exactly one composition series, by [[grp.series.composition-series-of-cyclic-groups]].

*Where the argument fails.* The second term of a composition series can be any maximal normal subgroup, and a group may have several. What does not change is the list of factors up to order, which is the content of [[grp.series.jordan-holder]].

<!-- unit: kind=false-statement id=grp.series.false-subgroups-inherit-composition-series check=attacked -->
**False: "a subgroup of a group with a composition series has a composition series."**

*Why it is tempting.* It is true for finite groups, where every subgroup is finite. It is also true for normal subgroups and for quotients by them (Exercise 13), and for subgroups of finite index (Exercise 16).

*Witness.* $G = \mathrm{FAlt}(\mathbb{N})$, the even permutations of $\mathbb{N}$ of finite support, is simple ([[grp.permutations.finitary-alternating-group-simple]]), so it has the composition series $G > 1$. For $k \ge 1$ let $t_k$ be the $3$-cycle $(3k{-}2 \;\; 3k{-}1 \;\; 3k)$. Each $t_k$ is even and moves three points, so lies in $G$; the $t_k$ move disjoint sets of points, so they commute; and they are all different. Let $A$ be the subgroup generated by all the $t_k$. It is abelian, because its generators commute, and infinite, because it contains the infinitely many $t_k$. By [[grp.series.abelian-composition-series]], $A$ has no composition series.

*Where the argument fails.* A series of $G$ induces a series on a subgroup $H$ whose factors are subgroups of the factors of $G$ ([[grp.series.series-on-subgroups-and-quotients]]). A subgroup of a simple group need not be simple, nor have a composition series: here the series $G > 1$ induces $A > 1$, whose factor $A$ is not simple. For a normal subgroup the induced factors are normal subgroups of simple factors, hence trivial or the whole factor, which is why the normal case is true.

<!-- unit: kind=false-statement id=grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup check=attacked,script -->
**False: "a maximal normal subgroup is a maximal subgroup."**

*Why it is tempting.* Both are "maximal", and in every abelian group, and in every group of order less than $60$, a maximal normal subgroup is a maximal subgroup.

*Witness.* The trivial subgroup of $A_5$. It is a maximal normal subgroup, since $A_5 / 1 \cong A_5$ is simple ([[grp.permutations.an-simple]]). It is not a maximal subgroup: $1 < \langle (1\,2)(3\,4) \rangle < A_5$.

Order $60$ is the least possible. Let $|G| < 60$ and let $M$ be a maximal normal subgroup. Then $G/M$ is simple of order less than $60$, so it is not non-abelian ([[grp.sylow.no-simple-below-60]]); it is abelian and simple, so of prime order ([[grp.homs.simple-abelian]]). A subgroup $H$ with $M \le H \le G$ has $[G:H]$ dividing $[G:M]$, a prime, so $H$ is $M$ or $G$; and $M$ is a maximal subgroup.

*Where the argument fails.* "Maximal normal" compares $M$ only with normal subgroups. By the correspondence theorem, subgroups between $M$ and $G$ correspond to subgroups of $G/M$, and normal ones to normal ones. A simple group $G/M$ has no normal subgroups between $1$ and itself, but if it is not of prime order it has other subgroups, and these pull back to subgroups strictly between $M$ and $G$.

<!-- unit: kind=false-statement id=grp.series.false-length-is-the-number-of-prime-factors check=attacked,script -->
**False: "the length of a composition series of a finite group is the number of prime factors of its order, counted with multiplicity."**

*Why it is tempting.* It holds for cyclic groups ([[grp.series.composition-series-of-cyclic-groups]]), for abelian groups ([[grp.series.abelian-composition-series]]), for groups of prime power order (Exercise 12), and for every group of order less than $60$.

*Witness.* $A_5$ is simple, so its only composition series $A_5 > 1$ has length $1$, while $60 = 2 \cdot 2 \cdot 3 \cdot 5$ has four prime factors. Order $60$ is the least possible: in a group of order less than $60$ every factor of a composition series is simple of order less than $60$, so of prime order by [[grp.sylow.no-simple-below-60]] and [[grp.homs.simple-abelian]], and the factor orders multiply to $|G|$ by [[grp.series.order-from-factors]].

*Where the argument fails.* The order formula makes $|G|$ the product of the orders of the factors. Each factor of prime order contributes one prime; a non-abelian simple factor contributes several.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.composition-series.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find every composition series of $V_4$ and of $C_{30}$. For each, give the orders of its terms and its factors. How many does each group have?

<details>
<summary>Solution</summary>

**Answer.** $V_4$ has $3$ and $C_{30}$ has $6$.

*$V_4$.* Write $V_4 = \lbrace e, x, y, z \rbrace$. The second term $G_1$ of a composition series is a normal subgroup with $V_4 / G_1$ simple. It is not $V_4$ (the series would repeat a term) and not $1$ (since $V_4$, being abelian of order $4$, is not simple by [[grp.homs.simple-abelian]]). So $G_1$ has order $2$: one of $\langle x \rangle$, $\langle y \rangle$, $\langle z \rangle$. Each is normal, since $V_4$ is abelian, with quotient of order $2$, which is simple; and each has order $2$, so the next term is $1$. The three series $V_4 > \langle x \rangle > 1$, $V_4 > \langle y \rangle > 1$, $V_4 > \langle z \rangle > 1$ have orders $4, 2, 1$ and factors $C_2, C_2$.

*$C_{30}$.* By [[grp.series.composition-series-of-cyclic-groups]], the composition series correspond to the orderings of $2, 3, 5$, so there are $3! = 6$. Writing each by the orders of its terms:

| orders of terms | factors |
|---|---|
| $30, 15, 5, 1$ | $C_2, C_3, C_5$ |
| $30, 15, 3, 1$ | $C_2, C_5, C_3$ |
| $30, 10, 5, 1$ | $C_3, C_2, C_5$ |
| $30, 10, 2, 1$ | $C_3, C_5, C_2$ |
| $30, 6, 3, 1$ | $C_5, C_2, C_3$ |
| $30, 6, 2, 1$ | $C_5, C_3, C_2$ |

**Techniques.** None from the registry. The answer for $V_4$ is read off from the definition, and the one for $C_{30}$ from the theorem on cyclic groups.

**Where else.** $V_4$ is the first of the groups $C_p \times C_p$, which have $p + 1$ composition series (Exercise 11); the count for $C_{30}$ is one case of the recursion in [[grp.series.counting-composition-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** How many composition series do $D_4$, $Q_8$ and $D_6$ have? For each group, list the possible second terms and say how many series pass through each.

<details>
<summary>Solution</summary>

**Answer.** $D_4$: $7$. $Q_8$: $3$. $D_6$: $4$.

In each case the second term $G_1$ is a maximal normal subgroup, that is a normal subgroup with $G/G_1$ simple ([[grp.homs.maximal-normal-subgroup]]), and the series continues with any composition series of $G_1$. So the number of composition series of $G$ is the sum, over the maximal normal subgroups $M$, of the number for $M$.

*$D_4 = \langle r, s \rangle$, with $r^4 = s^2 = e$ and $s r s^{-1} = r^{-1}$.* A simple quotient of $D_4$ has order $2$, $4$ or $8$. Groups of order $4$ ($C_4$ and $V_4$, [[grp.classification.order-up-to-7]]) are abelian and not of prime order, so not simple; and $D_4$ is not simple, since $\langle r \rangle$ is normal. So every maximal normal subgroup has index $2$, and every subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]) with quotient of order $2$, so is maximal normal. A subgroup of index $2$ contains every square, since the quotient has order $2$; the squares in $D_4$ are $e$ and $r^2$ (a reflection squares to $e$, and $r$, $r^3$ square to $r^2$). So it contains $\langle r^2 \rangle$, of order $2$, and is the union of $\langle r^2 \rangle$ with one of its other three cosets $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$. Each union is a subgroup, so the subgroups of index $2$ are $\langle r \rangle \cong C_4$, $\lbrace e, r^2, s, r^2 s \rbrace \cong V_4$ and $\lbrace e, r^2, rs, r^3 s \rbrace \cong V_4$, the last two having three elements of order $2$. These have $1$, $3$ and $3$ composition series (Example [[grp.series.eg-cyclic-groups]] and Exercise 1), so $D_4$ has $1 + 3 + 3 = 7$.

*$Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$.* As for $D_4$, a simple quotient has order $2$ ($Q_8$ itself is not simple, since $\langle i \rangle$ has index $2$ and so is normal), so the maximal normal subgroups are the subgroups of index $2$. Since $-1$ is the only element of order $2$ of $Q_8$ ([[grp.zoo.q8-subgroup-lattice]]), a subgroup of order $4$ is not $V_4$, so it is cyclic, generated by an element of order $4$; the elements of order $4$ are $\pm i$, $\pm j$, $\pm k$, so the subgroups of index $2$ are the three groups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, each cyclic of order $4$ with one composition series, through $\lbrace \pm 1 \rbrace$. So $Q_8$ has $3$, and all pass through its centre $\lbrace \pm 1 \rbrace$.

*$D_6 = \langle r, s \rangle$, with $r^6 = s^2 = e$ and $s r s^{-1} = r^{-1}$, of order $12$.* A simple quotient of $D_6$ has order $2$, $3$, $4$, $6$ or $12$. Orders $4$ and $6$ are excluded because the groups of those orders ($C_4$, $V_4$, $C_6$, $S_3$, by [[grp.classification.order-up-to-7]]) are not simple, and order $12$ because $\langle r \rangle$ is a proper non-trivial normal subgroup. Order $3$ is excluded too: in a quotient of order $3$ an element of order $2$ maps to an element whose order divides both $2$ and $3$, so to the identity; the kernel would then contain the six reflections and $e$, more than $12/3 = 4$ elements. So the maximal normal subgroups are the subgroups of index $2$, each of which is normal ([[grp.cosets.index-two-normal]]). Such a subgroup contains every square, hence $\langle r^2 \rangle$, of order $3$, and is the union of $\langle r^2 \rangle$ with one of its other three cosets $r\langle r^2 \rangle$, $s \langle r^2 \rangle$, $rs\langle r^2 \rangle$. Each of the three unions is a subgroup: $\langle r \rangle \cong C_6$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. The last two have order $6$ and are not abelian, since $s r^2 s^{-1} = r^{-2} = r^4 \ne r^2$ and likewise for $rs$; so each is isomorphic to $S_3$ ([[grp.classification.order-up-to-7]]). These have $2$, $1$ and $1$ composition series, so $D_6$ has $2 + 1 + 1 = 4$.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]].

**Where else.** The same sum over maximal normal subgroups is Proof B of [[grp.series.composition-series-of-cyclic-groups]] and the general count of [[grp.series.counting-composition-series]]; the examples of $S_4$ and $S_5$ ([[grp.series.eg-s3-a4-s4]], [[grp.series.eg-s5]]) start the same way.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** (a) Find every composition series of $S_4$ that refines $S_4 > V_4 > 1$.
(b) In $D_6 = \langle r, s \rangle$ (order $12$, $r$ of order $6$), let $Z = \lbrace e, r^3 \rbrace$, the centre. Find every composition series of $D_6$ that refines $D_6 > Z > 1$.

<details>
<summary>Solution</summary>

**Answer.** (a) Three: $S_4 > A_4 > V_4 > K > 1$, for each of the three subgroups $K$ of order $2$ of $V_4$. (b) One: $D_6 > \langle r \rangle > Z > 1$.

The terms of a refinement that lie between $G$ and a normal subgroup $N$ correspond, by [[grp.homs.correspondence]], to a composition series of $G/N$; the terms below $N$ form a composition series of $N$.

(a) $S_4 / V_4$ has order $6$, and its only composition series is the one through its normal subgroup $A_4/V_4$ of order $3$: the group $S_4/V_4$ is not abelian (the transpositions $(1\,2)$ and $(1\,3)$ do not commute modulo $V_4$, since their commutator $(1\,2\,3)$ or its inverse is not in $V_4$), so it is $S_3$ ([[grp.classification.order-up-to-7]]), which has one composition series ([[grp.series.eg-s3-a4-s4]]). Its preimage is $A_4$. Below $V_4$ there are three composition series (Exercise 1). So there are $1 \times 3 = 3$; they are all the composition series of $S_4$.

(b) $D_6 / Z$ has order $6$. It is not abelian: $s r s^{-1} r^{-1} = r^{-2}$, which is not in $Z$. So it is isomorphic to $S_3$ ([[grp.classification.order-up-to-7]]) and has exactly one composition series, through its subgroup of order $3$. The image of $r^2$ has order $3$ in $D_6/Z$ (since $r^2, r^4 \notin Z$ and $r^6 = e$), so that subgroup is generated by the image of $r^2$, and its preimage is $\langle r^2, r^3 \rangle = \langle r \rangle$. Below $Z$, which has order $2$, the only step is $Z > 1$. So the only refinement is $D_6 > \langle r \rangle > Z > 1$, with factors $C_2, C_3, C_2$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** The count "number of composition series of $G/N$ times number for $N$" is the remark after Proof B of [[grp.series.composition-series-through-a-normal-subgroup]]; lifting a series from a quotient is [[grp.series.splicing-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.04 form=compute marking=judged level=1 check=attacked,script -->
**Exercise 4.** (a) A group $G$ has a composition series whose factors are $C_2$, $C_2$ and $C_3$, in some order. What is $|G|$? Give three pairwise non-isomorphic examples.
(b) The same for a group with a composition series whose factors are $C_2$ and $A_5$; give two examples.
(c) Can a group of order $24$ have a composition series whose factors are $C_2$, $C_3$ and $C_3$?

<details>
<summary>Solution</summary>

**Answer.** (a) $|G| = 12$; for example $C_{12}$, $A_4$, $D_6$. (b) $|G| = 120$; for example $S_5$ and $A_5 \times C_2$. (c) No.

*Marking.* The orders and the answer to (c) are fixed. The examples in (a) and (b) are not: a reader must check that the groups given are pairwise non-isomorphic and that each has a composition series with the stated factors. So this exercise is marked by a reader.

$G$ is not given as finite, but its composition factors are. Let $G = G_0 > G_1 > \cdots > G_n = 1$ be the series. If $G_{i+1}$ is finite, then $G_i$ is the union of $|G_i / G_{i+1}|$ cosets of $G_{i+1}$, disjoint and each of $|G_{i+1}|$ elements, so $G_i$ is finite and $|G_i| = |G_i / G_{i+1}|\,|G_{i+1}|$. Going up from $G_n = 1$, $G$ is finite and $|G|$ is the product of the orders of the factors. This is the argument of Part 1 of the proof for abelian groups, and the proof of [[grp.series.order-from-factors]].

(a) $2 \cdot 2 \cdot 3 = 12$. $C_{12}$ has factors $C_2, C_2, C_3$ ([[grp.series.eg-cyclic-groups]]); $A_4$ has $C_3, C_2, C_2$ ([[grp.series.eg-s3-a4-s4]]); $D_6$ has $C_2, C_3, C_2$ (Exercise 3(b)). They are pairwise non-isomorphic: $C_{12}$ is abelian and the others are not, and $D_6$ has an element of order $6$ while $A_4$ has none.

(b) $2 \cdot 60 = 120$. $S_5 > A_5 > 1$ ([[grp.series.eg-s5]]) and $A_5 \times C_2 > A_5 \times 1 > 1$, whose factors are $C_2$ and $A_5$. They are not isomorphic: $A_5 \times C_2$ has a central element of order $2$, and $S_5$ has trivial centre ([[grp.permutations.centre-of-sn]]).

(c) $2 \cdot 3 \cdot 3 = 18 \ne 24$.

**Techniques.** None from the registry. Each part applies the order formula and looks up examples already computed.

**Where else.** The groups of order $12$ are exactly the groups with composition factors $C_2, C_2, C_3$, a remark taken up in [[grp.series.groups-with-given-small-factors]]; that the factors do not determine the group is [[grp.series.false-factors-determine-the-group]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims to produce a composition series of any finite group. Exactly one step is wrong. Which, and why?

1. Let $G$ be a finite group. If $G = 1$, the series $G$ is a composition series, and we stop.
2. Otherwise, among the subgroups of $G$ different from $G$, choose one, $M_1$, that is contained in no other subgroup different from $G$ (a maximal subgroup). One exists, because $G$ is finite and $1 \ne G$.
3. $M_1$ is normal in $G$, because no subgroup lies strictly between $M_1$ and $G$.
4. $G / M_1$ is simple: by the correspondence theorem its normal subgroups are $K / M_1$ for normal subgroups $K$ with $M_1 \le K \le G$, and such $K$ is $M_1$ or $G$.
5. Repeat inside $M_1$, and so on. The orders fall, so after finitely many steps we reach $1$, and $G > M_1 > M_2 > \cdots > 1$ is a composition series.

<details>
<summary>Solution</summary>

**Answer.** Step 3.

Being maximal among all subgroups says nothing about conjugates. In $S_3$ the subgroup $M_1 = \langle (1\,2) \rangle$ has index $3$, a prime, so by Lagrange's theorem no subgroup lies strictly between it and $S_3$: it is a maximal subgroup. But $(1\,3)(1\,2)(1\,3) = (2\,3) \notin M_1$, so it is not normal. Following the argument gives $S_3 > \langle (1\,2) \rangle > 1$, which is not even a subnormal series.

Step 4 is correct once $M_1$ is known to be normal. The repair is to choose $M_1$ maximal among the normal subgroups different from $G$, which is Proof A of [[grp.series.composition-series-exists]].

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** That a maximal subgroup need not be normal is [[grp.homs.false-maximal-subgroup-is-normal]]. In a finite $p$-group, and more generally in a finite nilpotent group, every maximal subgroup is normal ([[grp.nilpotent.finite-characterisation]]), so there the argument works. The reverse confusion is [[grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** True or false? Only the four verdicts are marked; the solution gives a proof or a witness for each, to compare with yours.

(a) If $G$ has a composition series and $N \trianglelefteq G$, then $G/N$ has a composition series.
(b) A group with a composition series is finitely generated.
(c) If there is a number $b$ such that every subnormal series of $G$ without repeated terms has length at most $b$, then $G$ has a composition series.
(d) If $G$ has a composition series of length $n$, then $G \times G$ has a composition series of length $2n$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) Let $G = G_0 > \cdots > G_n = 1$ be a composition series. The series induced on $G/N$ has terms $G_i N / N$, and its factors are quotients of the factors $G_i / G_{i+1}$ ([[grp.series.series-on-subgroups-and-quotients]]). A quotient of a simple group $S$ is $S/K$ for a normal subgroup $K$ of $S$, which is $1$ or $S$, so the quotient is isomorphic to $S$ or trivial. Delete repeated terms from the induced series: what is left is a subnormal series of $G/N$ whose factors are all simple, a composition series of length at most $n$.

(b) False. $\mathrm{FAlt}(\mathbb{N})$ is simple ([[grp.permutations.finitary-alternating-group-simple]]), so it has a composition series. Each of finitely many elements of it moves only finitely many points, so together they move only the points of some finite set $F$, and so does every product of them and their inverses. But $\mathrm{FAlt}(\mathbb{N})$ contains a $3$-cycle moving a point outside $F$. So no finite set generates it.

(c) True. The family of subnormal series without repeated terms is not empty and their lengths are bounded by $b$, so one of them, $S$, has greatest length. A proper subnormal refinement of $S$, with repeated terms deleted, would be a longer series without repeated terms. So $S$ has no proper subnormal refinement, and by [[grp.series.composition-iff-unrefinable]] it is a composition series.

(d) True. $N = G \times 1$ is normal in $G \times G$, isomorphic to $G$, and $(G \times G)/N \cong G$ by the projection onto the second factor. Take a composition series of $(G \times G)/N$, pull it back to a chain from $G \times G$ down to $N$, and continue with a composition series of $N$. By [[grp.series.splicing-series]] the result is a subnormal series whose factors are those of the two series, all simple, $n + n$ of them.

**Techniques.** (a) [[tech.restrict-and-project-a-series]]; (b) [[tech.test-against-infinite-groups]]; (c) [[tech.choose-an-extremal-object]]; (d) [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** (a) and its companion for normal subgroups are Exercise 13 and part of [[grp.series.refine-to-composition-series]]. (c) is Proof B of [[grp.series.composition-series-exists]] with the bound as a hypothesis; the converse, that in a group with a composition series of length $n$ every subnormal series without repeated terms has length at most $n$, is in [[grp.series.refine-to-composition-series]]. (d) is the case $H = G$ of [[grp.series.composition-factors-of-products]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.07 form=example-hunt marking=judged level=2 check=attacked -->
**Exercise 7.** Find:

(a) a group with exactly two composition series;
(b) a group of least possible order that has exactly one composition series and is not cyclic;
(c) an infinite group with a composition series of length $2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_6$. (b) $S_3$, of order $6$. (c) The group $\mathrm{FSym}(\mathbb{N})$ of all permutations of $\mathbb{N}$ of finite support, with $\mathrm{FSym}(\mathbb{N}) > \mathrm{FAlt}(\mathbb{N}) > 1$; or $\mathrm{FAlt}(\mathbb{N}) \times C_2$.

*Marking.* (a) and (c) have many right answers, and a reader must check that the group given in (a) has exactly two composition series and that the group given in (c) is infinite with a composition series of length $2$. So this exercise is marked by a reader. In (b) the answer is fixed up to isomorphism: $S_3$.

(a) By [[grp.series.composition-series-of-cyclic-groups]], $C_6$ has $2!/(1!\,1!) = 2$; so does $C_{pq}$ for any two distinct primes $p, q$.

(b) $S_3$ has exactly one ([[grp.series.eg-s3-a4-s4]]) and is not cyclic. A smaller non-cyclic group would have order less than $6$; the groups of order less than $6$ are $1$, $C_2$, $C_3$, $C_4$, $V_4$ and $C_5$ ([[grp.classification.order-up-to-7]]), and the only non-cyclic one, $V_4$, has three composition series (Exercise 1).

(c) For $\sigma$ of finite support, choose a finite set $F$ containing its support and let $\operatorname{sgn}(\sigma)$ be the sign of $\sigma$ as a permutation of $F$. It does not depend on $F$: the sign is the product over the cycles of $(-1)^{\text{length} - 1}$, and enlarging $F$ adds only fixed points, cycles of length $1$. Given $\sigma$ and $\tau$, take $F$ containing both supports; then $\operatorname{sgn}(\sigma\tau) = \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)$ because the sign is a homomorphism on the permutations of $F$ ([[grp.permutations.sign]]). A transposition has sign $-1$, so $\operatorname{sgn}$ is a homomorphism from $\mathrm{FSym}(\mathbb{N})$ onto $\lbrace \pm 1 \rbrace$, and its kernel, the even permutations of finite support, is $\mathrm{FAlt}(\mathbb{N})$ by definition. So $\mathrm{FAlt}(\mathbb{N})$ is normal of index $2$, the factor $\mathrm{FSym}(\mathbb{N}) / \mathrm{FAlt}(\mathbb{N})$ has order $2$, and $\mathrm{FAlt}(\mathbb{N})$ is simple ([[grp.permutations.finitary-alternating-group-simple]]). So $\mathrm{FSym}(\mathbb{N}) > \mathrm{FAlt}(\mathbb{N}) > 1$ is a composition series of length $2$. In the same way $\mathrm{FAlt}(\mathbb{N}) \times C_2 > \mathrm{FAlt}(\mathbb{N}) \times 1 > 1$ has factors $C_2$ and $\mathrm{FAlt}(\mathbb{N})$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** A finite group has exactly one composition series exactly when, in a composition series of it, every non-trivial term has exactly one maximal normal subgroup ([[grp.series.unique-composition-series]]); the smallest non-cyclic example $S_3$ is [[grp.series.false-unique-composition-series-implies-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** The following proof has one step missing, marked $[\ \ ?\ \ ]$. Supply it.

*Claim.* (i) A finite simple group $S$ has exactly one composition series, $S > 1$. (ii) For $n \ge 5$, $S_n$ has exactly one composition series, $S_n > A_n > 1$.

*Proof.* (i) Let $S = G_0 > G_1 > \cdots > G_m = 1$ be a composition series. $G_1$ is normal in $G_0 = S$ and different from $S$, so $G_1 = 1$ because $S$ is simple. So the series is $S > 1$, and $S > 1$ is a composition series since $S/1 \cong S$ is simple.

(ii) Let $S_n = G_0 > G_1 > \cdots$ be a composition series. $[\ \ ?\ \ ]$ So $G_1 = A_n$. Since $A_n$ is simple ([[grp.permutations.an-simple]]), part (i) applied to $A_n$ shows that the rest of the series is $A_n > 1$. And $S_n > A_n > 1$ is a composition series, since $S_n / A_n$ has order $2$. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** $G_1$ is a normal subgroup of $S_n$ different from $S_n$ with $S_n / G_1$ simple. By [[grp.permutations.normal-subgroups-of-sn]], the normal subgroups of $S_n$ are $1$, $A_n$ and $S_n$, so $G_1$ is $1$ or $A_n$. It is not $1$: then $S_n \cong S_n / 1$ would be simple, but $A_n$ is a normal subgroup of $S_n$ other than $1$ and $S_n$.

**Techniques.** None from the registry. The missing step reads the second term off a list of normal subgroups.

**Where else.** The same reading-off gives $S_3$ and $S_4$ in [[grp.series.eg-s3-a4-s4]]; the general criterion for a unique composition series is [[grp.series.unique-composition-series]], and the composition factors of all $S_n$ are [[grp.series.composition-factors-of-symmetric-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Put some of the following lines in order to prove: *an abelian group with a composition series is finite.* Two lines do not belong.

- A. So each factor $A_i / A_{i+1}$ has prime order; call it $q_{i+1}$.
- B. Let $A = A_0 > A_1 > \cdots > A_n = 1$ be a composition series of the abelian group $A$.
- C. Each factor is cyclic, so $A$ is cyclic.
- D. Applying the step just made for $i = n-1, n-2, \dots, 0$ in turn, starting from $A_n = 1$, shows that each $A_i$ is finite; for $i = 0$ this says that $A$ is finite, of order $q_1 q_2 \cdots q_n$.
- E. Each factor $A_i / A_{i+1}$ is a quotient of a subgroup of $A$, so it is abelian; it is also simple.
- F. If $A_{i+1}$ is finite, then $A_i$ is the union of the $q_{i+1}$ cosets of $A_{i+1}$ in $A_i$, each of size $|A_{i+1}|$, so $|A_i| = q_{i+1} |A_{i+1}|$.
- G. Every subgroup of $A$ is normal, so $A$ is simple.

<details>
<summary>Solution</summary>

**Answer.** B, E, A, F, D. Lines C and G do not belong.

B sets up the series; E says each factor is a simple abelian group; A applies [[grp.homs.simple-abelian]]; F is the inductive step; D, which refers back to the step just made, applies it down the series and concludes. Line C is false: a group whose composition factors are cyclic need not be cyclic ($V_4$). Line G is false: an abelian group in which every subgroup is normal is simple only if it has no subgroups other than $1$ and itself, which fails for $V_4$ and for $\mathbb{Z}$.

**Techniques.** [[tech.induct-along-a-series]].

**Where else.** This is the proof of part 1 of [[grp.series.abelian-composition-series]]. The same downward induction proves the order formula [[grp.series.order-from-factors]]; with "finite" replaced by "finitely generated" it shows that a group with a series whose factors are finitely generated is finitely generated.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** (a) Let $N \trianglelefteq G$ with $[G : N] = p$ a prime. Show that $N$ is a maximal normal subgroup of $G$, with no appeal to the simplicity of $G/N$.
(b) Show that in a finite abelian group the maximal normal subgroups are exactly the subgroups of prime index.
(c) Give a finite group with a maximal normal subgroup whose index is not a prime.

<details>
<summary>Solution</summary>

(a) $N \ne G$ because $[G:N] = p > 1$. Let $K$ be a normal subgroup with $N \le K \le G$. Then $[G:N] = [G:K]\,[K:N]$ ([[grp.cosets.index-multiplicative]]), so $[G:K]$ divides $p$ and is $1$ or $p$. If it is $1$ then $K = G$; if it is $p$ then $[K:N] = 1$ and $K = N$. So no normal subgroup lies strictly between $N$ and $G$.

(b) Let $A$ be finite abelian. Every subgroup is normal, so by [[grp.homs.maximal-normal-subgroup]] a subgroup $M$ is maximal normal exactly when $A/M$ is simple. $A/M$ is abelian, so by [[grp.homs.simple-abelian]] it is simple exactly when $|A/M| = [A:M]$ is prime.

(c) $G = A_5 \times C_2$ and $M = 1 \times C_2$. $M$ is normal and $G/M \cong A_5$, which is simple ([[grp.permutations.an-simple]]), so $M$ is maximal normal, of index $60$. (So is $1$ in $A_5$, of index $60$.) $\blacksquare$

**Techniques.** None from the registry. (a) compares indices; (b) and (c) apply the criterion "maximal normal exactly when the quotient is simple".

**Where else.** A subgroup of prime index is a maximal subgroup whether or not it is normal ([[grp.cosets.prime-index-maximal]]); maximal normal subgroups of index not prime are exactly those whose quotient is a non-abelian simple group, which is why [[grp.series.false-maximal-normal-subgroup-is-a-maximal-subgroup]] needs order $60$.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.11 form=compute marking=rule level=2 check=attacked -->
**Exercise 11.** Let $p$ and $q$ be distinct primes and $a, b \ge 0$.

(a) How many composition series does $C_{p^a q^b}$ have?
(b) How many composition series does $C_p \times C_p$ have?
(c) Evaluate both for $C_{72}$ and for $C_5 \times C_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\binom{a+b}{a}$. (b) $p + 1$. (c) $C_{72}$: $10$. $C_5 \times C_5$: $6$.

(a) By [[grp.series.composition-series-of-cyclic-groups]], the number is $(a+b)!/(a!\,b!) = \binom{a+b}{a}$: an ordering of $a$ copies of $p$ and $b$ copies of $q$ is fixed by the set of $a$ places, among $a + b$, that hold $p$.

(b) By [[grp.series.abelian-composition-series]] every composition series of $C_p \times C_p$ has length $2$, so it is $C_p \times C_p > L > 1$ with $|L| = p$. Conversely every subgroup $L$ of order $p$ gives one: it is normal (the group is abelian), and both factors have order $p$. So the composition series correspond to the subgroups of order $p$, of which there are $p + 1$ ([[grp.products.subgroups-of-cp-squared]]).

(c) $72 = 2^3 \cdot 3^2$, so $\binom{5}{3} = 10$. And $5 + 1 = 6$.

**Techniques.** None from the registry. (a) reads off the theorem on cyclic groups; (b) identifies the series with their middle terms and quotes a count of subgroups.

**Where else.** For $C_p^n$ the composition series are the complete flags of subspaces of $\mathbb{F}_p^n$, counted in [[grp.series.counting-composition-series]]; that subgroups of $C_p^n$ are subspaces is [[grp.zoo.elementary-abelian-subgroups-are-subspaces]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a group of order $p^n$, $p$ a prime. Show that every composition series of $G$ has length $n$ and that all its factors are cyclic of order $p$.

<details>
<summary>Solution</summary>

Let $G = G_0 > G_1 > \cdots > G_m = 1$ be a composition series; one exists since $G$ is finite. Each factor $F = G_i / G_{i+1}$ is simple, and its order $[G_i : G_{i+1}]$ divides $|G_i|$, which divides $p^n$ by Lagrange's theorem; so $F$ is a non-trivial group of order a power of $p$. Its centre $Z(F)$ is not trivial ([[grp.pgroups.centre-nontrivial]]), and the centre is a normal subgroup, so $Z(F) = F$ because $F$ is simple. So $F$ is abelian and simple, hence of order $p$ ([[grp.homs.simple-abelian]]). By the order formula [[grp.series.order-from-factors]], $p^n = |G| = p^m$, so $m = n$. $\blacksquare$

**Techniques.** None from the registry. The solution identifies the simple groups that can occur as factors and counts them with the order formula.

**Where else.** The same argument with "abelian" in place of "of prime power order" is [[grp.series.abelian-composition-series]]; that a group of order $p^n$ has a normal series with all factors of order $p$, a stronger statement, is [[grp.pgroups.subgroups-of-every-order]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.13 form=prove marking=judged level=4 check=attacked -->
**Exercise 13.** Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a composition series of a group $G$ (not necessarily finite), and let $N \trianglelefteq G$. Put $A_i = N \cap G_i$ and $B_i = G_i N$.

(a) Show that for each $i$ exactly one of the following holds: $A_i \ne A_{i+1}$, or $B_i \ne B_{i+1}$. Show that in the first case $A_i / A_{i+1} \cong G_i / G_{i+1}$, and in the second $B_i / B_{i+1} \cong G_i / G_{i+1}$.
(b) Deduce that $N$ and $G/N$ have composition series, with lengths adding up to $n$. Show also that each index $i$ contributes to exactly one of them: for each $i$, the factor $G_i / G_{i+1}$ is isomorphic to a factor of the series obtained for $N$ if $i$ is in the first case of (a), and to a factor of the series obtained for $G/N$ if $i$ is in the second, and $i$ is in exactly one of these cases.

<details>
<summary>Solution</summary>

By [[grp.series.series-on-subgroups-and-quotients]], $N = A_0 \ge A_1 \ge \cdots \ge A_n = 1$ is a subnormal series of $N$, and $G/N = B_0/N \ge B_1/N \ge \cdots \ge B_n/N = 1$ is a subnormal series of $G/N$.

(a) Fix $i$ and write $\pi$ for the quotient map $G_i \to G_i / G_{i+1}$.

*The factor on the $N$ side.* $A_i = N \cap G_i$ is normal in $G_i$, because $N$ is normal in $G$. So $\pi(A_i) = A_i G_{i+1} / G_{i+1}$ is a normal subgroup of the simple group $G_i / G_{i+1}$, and is either trivial or everything. By the second isomorphism theorem ([[grp.homs.second-isomorphism]]) applied in $G_i$, $\pi(A_i) \cong A_i / (A_i \cap G_{i+1}) = A_i / A_{i+1}$.

*The factor on the quotient side.* The map $G_i \to B_i / B_{i+1}$, $g \mapsto g B_{i+1}$, is a homomorphism. It is onto, because $B_i = G_i N$ and $N \le B_{i+1}$; its kernel contains $G_{i+1}$. So $B_i / B_{i+1}$ is a quotient of $G_i / G_{i+1}$, hence trivial or isomorphic to it.

*Case 1: $A_i G_{i+1} = G_i$.* Then $A_i / A_{i+1} \cong G_i / G_{i+1}$, so $A_i \ne A_{i+1}$. And $B_i = G_i N = A_i G_{i+1} N = G_{i+1} N = B_{i+1}$, since $A_i \le N$.

*Case 2: $A_i G_{i+1} = G_{i+1}$,* that is $A_i \le G_{i+1}$, so $A_i = A_i \cap G_{i+1} = A_{i+1}$. Suppose $B_i = B_{i+1}$, that is $G_i N = G_{i+1} N$. Since $G_{i+1} \le G_i$, Dedekind's law ([[grp.cosets.dedekind-law]]) gives

$$G_i = G_i \cap G_{i+1} N = G_{i+1} (G_i \cap N) = G_{i+1} A_i = G_{i+1},$$

against $G_i \ne G_{i+1}$. So $B_i \ne B_{i+1}$, and $B_i / B_{i+1}$, a non-trivial quotient of the simple group $G_i / G_{i+1}$, is isomorphic to it.

Exactly one case occurs, because $\pi(A_i)$ is trivial or everything, and in each case exactly one of the two inequalities holds.

(b) Delete repeated terms from $A_0 \ge \cdots \ge A_n$. What remains is a subnormal series of $N$ whose factors are the $A_i / A_{i+1}$ of Case 1, each isomorphic to $G_i / G_{i+1}$ and so simple: a composition series of $N$, of length the number $n_1$ of indices in Case 1. In the same way, $B_i / B_{i+1} \cong (B_i / N) / (B_{i+1}/N)$ by the third isomorphism theorem, so deleting repeated terms from the series $B_i / N$ leaves a composition series of $G/N$ of length the number $n_2$ of indices in Case 2. Every $i$ is in exactly one case, so $n_1 + n_2 = n$. For the last claim: an index $i$ in Case 1 keeps the step $A_i > A_{i+1}$ in the series of $N$, with factor $A_i / A_{i+1} \cong G_i / G_{i+1}$, and gives a repeated term $B_i = B_{i+1}$, deleted from the series of $G/N$; an index in Case 2 does the opposite, with $B_i / B_{i+1} \cong G_i / G_{i+1}$. So the factors of the two series are, up to isomorphism, the $G_i / G_{i+1}$, each index $i$ giving one factor to exactly one of the two series. The statement is about indices, not about isomorphism types: for $G = V_4$, the series $V_4 > \langle x \rangle > 1$ and $N = \langle x \rangle$, both factors are $C_2$, and $C_2$ is a factor of the series of $N$ and of the series of $G/N$. $\blacksquare$

**Techniques.** [[tech.restrict-and-project-a-series]], [[tech.apply-dedekind-modular-law]].

**Where else.** This is the theorem [[grp.series.length-additive]] of the Jordan–Hölder lesson, here for one given composition series and without the Jordan–Hölder theorem. That normal subgroups and quotients inherit composition series is also part of [[grp.series.refine-to-composition-series]], proved there by the Schreier refinement theorem; the plain subgroup case fails ([[grp.series.false-subgroups-inherit-composition-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.14 form=true-false marking=rule level=2 check=attacked -->
**Exercise 14.** For each group, decide whether it has a composition series: (a) $\mathbb{Q}/\mathbb{Z}$; (b) $\mathrm{FAlt}(\mathbb{N})$, the even permutations of $\mathbb{N}$ with finite support; (c) $\mathbb{Z} \times C_2$; (d) $\mathbb{Z} \times S_3$; (e) the infinite dihedral group $D_\infty$, the group of permutations of $\mathbb{Z}$ of the forms $x \mapsto x + k$ and $x \mapsto k - x$ for $k \in \mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** Only (b) has one.

(a) No: $\mathbb{Q}/\mathbb{Z}$ is abelian and infinite (the classes of $1/k$, $k \ge 1$, are all different), so [[grp.series.abelian-composition-series]] applies.

(b) Yes: it is simple ([[grp.permutations.finitary-alternating-group-simple]]), so $\mathrm{FAlt}(\mathbb{N}) > 1$ is a composition series.

(c) No: abelian and infinite.

(d) No. $N = \mathbb{Z} \times 1$ is normal in $\mathbb{Z} \times S_3$, being the kernel of the projection onto $S_3$. By Exercise 13, if $\mathbb{Z} \times S_3$ had a composition series, so would $N \cong \mathbb{Z}$, which has none ([[grp.series.false-every-group-has-a-composition-series]]).

(e) No. The translations $x \mapsto x + k$ form a subgroup $T \cong \mathbb{Z}$ of index $2$, hence normal ([[grp.cosets.index-two-normal]]). As in (d), a composition series of $D_\infty$ would give one of $T \cong \mathbb{Z}$.

**Techniques.** [[tech.test-against-infinite-groups]].

**Where else.** The same normal-subgroup test settles $\mathbb{Z} \times F$ for every finite group $F$, and every group with a normal subgroup isomorphic to $\mathbb{Z}$. A group with a composition series satisfies the ascending and the descending chain condition on its subnormal subgroups, which gives another test; chain conditions are the subject of [[grp.series.chain-conditions]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a non-trivial finite group. Call a subnormal subgroup $S \ne 1$ of $G$ *bottom* if no subnormal subgroup $H$ of $G$ satisfies $1 < H < S$.

(a) Show that a bottom subgroup is simple.
(b) Show that the bottom subgroups of $G$ are exactly the last non-trivial terms $G_{n-1}$ of the composition series of $G$.
(c) Find the bottom subgroups of $S_4$.

<details>
<summary>Solution</summary>

(a) Let $S$ be bottom and $K \trianglelefteq S$. A chain of subgroups from $S$ up to $G$, each normal in the next, extended by $K \trianglelefteq S$, shows that $K$ is subnormal in $G$ (subnormality is transitive, [[grp.series.subnormal-closure-properties]]). If $K \ne 1$ then $K = S$, since $S$ is bottom. So the only normal subgroups of $S$ are $1$ and $S$, and $S \ne 1$: $S$ is simple.

(b) *Bottom subgroups are last terms.* Let $S$ be bottom. By [[grp.series.composition-series-through-a-normal-subgroup]], $S$ is a term of some composition series. The term after $S$ is a normal subgroup of $S$ different from $S$, so it is $1$ by (a). So $S$ is the last non-trivial term.

*Last terms are bottom.* Let $G = G_0 > \cdots > G_n = 1$ be a composition series; $n \ge 1$ since $G \ne 1$. $S = G_{n-1} \cong G_{n-1} / G_n$ is simple and subnormal. Let $H$ be subnormal in $G$ with $1 < H \le S$. Then $H = H \cap S$ is subnormal in $S$ ([[grp.series.subnormal-closure-properties]]): there is a chain $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = S$. Since $S$ is simple, $H_1$ is $1$ or $S$; it is not $1$, as it contains $H \ne 1$; so $H_1 = S$, and in the same way, step by step, every $H_j = S$. So $H = S$, and $S$ is bottom.

(c) By (b) and [[grp.series.eg-s3-a4-s4]], the bottom subgroups of $S_4$ are the last non-trivial terms of its three composition series: the three subgroups of order $2$ of $V_4$, generated by $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. Neither $\langle (1\,2) \rangle$ nor $\langle (1\,2\,3) \rangle$ is subnormal in $S_4$, although each is simple, being of prime order. The reason is that the argument of "Last terms are bottom" in (b) used only that $S$ is simple and subnormal; so a simple subnormal subgroup is bottom, and either of these, if subnormal, would be one of the three bottom subgroups just found. Neither is: one contains a transposition and the other has order $3$. $\blacksquare$

**Techniques.** None from the registry. The statement supplies the smallest object; (a) uses that subnormality is transitive, and (b) uses the theorem on refining a series together with (a).

**Where else.** A composition series can thus be built from the bottom as well as from the top. The normal analogue, a minimal normal subgroup, need not be simple ([[grp.series.false-minimal-normal-subgroup-is-simple]]), and its structure is [[grp.series.minimal-normal-subgroup]]. The fact used in (b), that a subnormal subgroup of a simple group is trivial or everything, can also be read off from lesson 01's normal closure series ([[grp.series.normal-closure-series]]): in a simple group the normal closure of a non-trivial subgroup is the whole group.

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.16 form=true-false marking=rule level=3 check=attacked -->
**Exercise 16.** True or false? If $G$ has a composition series and $H$ is a subgroup of finite index in $G$, then $H$ has a composition series.

<details>
<summary>Solution</summary>

**Answer.** True.

A subgroup of finite index contains a normal subgroup $K$ of $G$ of finite index ([[grp.cosets.finite-index-contains-normal]]). Since $K \trianglelefteq G$, $K$ has a composition series, by Exercise 13. $K$ is normal in $H$ too, and $H/K$ is finite, of order $[H:K] \le [G:K]$, so it has a composition series ([[grp.series.composition-series-exists]]). Pull a composition series of $H/K$ back to a chain from $H$ down to $K$ and continue with a composition series of $K$: by [[grp.series.splicing-series]] this is a subnormal series of $H$ whose factors are those of the two series, all simple. $\blacksquare$

Without "finite index" the statement is false ([[grp.series.false-subgroups-inherit-composition-series]]). An infinite simple group has no proper subgroup of finite index at all, since $K$ above would be a normal subgroup other than $1$ and the group. Nor does $\mathrm{FAlt}(\mathbb{N}) \times C_2$ give anything new: there $K \cap (\mathrm{FAlt}(\mathbb{N}) \times 1)$ is a normal subgroup of finite index of the infinite simple group $\mathrm{FAlt}(\mathbb{N}) \times 1$, so it is all of it, and every subgroup of finite index contains $\mathrm{FAlt}(\mathbb{N}) \times 1$, has index $1$ or $2$, and is normal, a case of Exercise 13. A case that Exercise 13 does not cover is $G = \mathrm{FAlt}(\mathbb{N}) \times S_3$, with the composition series $G > \mathrm{FAlt}(\mathbb{N}) \times A_3 > \mathrm{FAlt}(\mathbb{N}) \times 1 > 1$, and $H = \mathrm{FAlt}(\mathbb{N}) \times \langle (1\,2) \rangle$, of index $3$ and not normal, since $\langle (1\,2) \rangle$ is not normal in $S_3$.

**Techniques.** [[tech.combine-all-conjugates]], [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** Taking the core of a subgroup of finite index to get a normal one is the move of [[grp.cosets.poincare]] and of [[grp.actions.n-factorial]]; assembling from a normal subgroup and a quotient is [[grp.series.series-with-factors-in-a-class]].

</details>

<!-- unit: kind=exercise id=x.grp.series.composition-series.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** Let $n \ge 3$ and $D_n = \langle r, s \rangle$ with $r$ of order $n$ and $s$ a reflection. The subgroup $\langle s \rangle$ of order $2$ is not normal in $D_n$. For which $n$ is $\langle s \rangle$ a term of some composition series of $D_n$? Compute small cases, state a conjecture, and prove it.

<details>
<summary>Solution</summary>

**Answer.** Exactly when $n$ is a power of $2$.

*Small cases.* A term of a subnormal series is subnormal, and conversely, in a finite group, a subnormal subgroup is a term of a composition series ([[grp.series.composition-series-through-a-normal-subgroup]]). So the question is when $\langle s \rangle$ is subnormal. For $n = 4$: $\langle s \rangle \trianglelefteq \langle r^2, s \rangle \trianglelefteq D_4$, each of index $2$, so $D_4 > \langle r^2, s \rangle > \langle s \rangle > 1$ is a composition series. For $n = 3$: the conjugates of $s$ are the three reflections, which generate $D_3$, so the smallest normal subgroup containing $\langle s \rangle$ is $D_3$ itself and $\langle s \rangle$ is not subnormal. For $n = 6$: the smallest normal subgroup containing $s$ is $\langle r^2, s \rangle \cong D_3$, and inside it the conjugates of $s$ generate everything, as for $n = 3$.

*Conjecture.* $\langle s \rangle$ is subnormal in $D_n$ exactly when $n$ is a power of $2$.

*Proof.* Use the normal closure series of [[grp.series.normal-closure-series]]: $H = \langle s \rangle$ is subnormal exactly when repeatedly taking the normal closure of $H$ inside the previous term reaches $H$. In $D_m = \langle \rho, s \rangle$, with $\rho$ of order $m$, the conjugates of $s$ are $\rho^k s \rho^{-k} = \rho^{2k} s$ (conjugating by a reflection $\rho^k s$ gives the same elements, since $(\rho^k s) s (\rho^k s)^{-1} = \rho^k s \rho^{-k}$), and the subgroup they generate is $\langle \rho^2, s \rangle$, since $(\rho^{2k} s) s = \rho^{2k}$. If $m$ is odd, $\langle \rho^2 \rangle = \langle \rho \rangle$, so the normal closure is all of $D_m$ and the series stops there. If $m$ is even, the normal closure is $\langle \rho^2, s \rangle$, a dihedral group of order $m$ in which $\rho^2$ has order $m/2$. Here "$D_m = \langle \rho, s \rangle$" means a group generated by $\rho$ of order $m$ and $s$ of order $2$ with $s \rho s^{-1} = \rho^{-1}$ and $s \notin \langle \rho \rangle$; the recursion passes through $m = 4$, $2$ and $1$, where this group is $D_4$, $V_4$ and $\langle s \rangle \cong C_2$, and the computation above uses only these relations, so it applies unchanged. So starting from $D_n$ with $n = 2^j u$, $u$ odd, the series is

$$D_n > \langle r^2, s \rangle > \langle r^4, s \rangle > \cdots > \langle r^{2^j}, s \rangle ,$$

and there it stops, at a group of order $2u$. This is $\langle s \rangle$ exactly when $u = 1$.

*What else a reader might find.* For $n$ a power of $2$, $D_n$ is a $2$-group and every subgroup is subnormal, by [[grp.pgroups.normalisers-grow]]; for other $n$, the normal subgroups $\langle r^d \rangle$ show that $D_n$ always has composition series through rotation subgroups, and counting them is [[grp.series.counting-composition-series]]. Lesson 01 found the defect of $\langle s \rangle$ in $D_{2^j}$ ([[grp.series.false-subnormal-defect-at-most-two]]).

**Techniques.** [[tech.combine-all-conjugates]], [[tech.search-the-small-groups-first]].

**Where else.** The normal closure series is [[grp.series.normal-closure-series]]; that a finite group is nilpotent exactly when every subgroup is subnormal ([[grp.nilpotent.finite-characterisation]]) gives another proof, since $D_n$ is nilpotent exactly when $n$ is a power of $2$.

</details>

## Techniques in this lesson

**[[tech.take-a-maximal-normal-subgroup]]: choose a maximal normal subgroup $M$, so that $G/M$ is simple, and continue inside $M$.** Used in Proof A of [[grp.series.composition-series-exists]], in Proof B for cyclic groups, in the examples of $S_3$, $A_4$, $S_4$ and $S_5$, and in Exercise 2. Where else: [[grp.series.jordan-holder]] (the proof through two maximal normal subgroups); [[grp.series.counting-composition-series]].

**[[tech.induct-on-the-order]]: prove a statement about finite groups by strong induction on the order.** Used in Proof A of existence. Where else: [[grp.sylow.existence]]; [[grp.actions.cauchy]].

**[[tech.choose-an-extremal-object]]: take a largest or smallest object of a kind and show it has the property.** Used in the proof of [[grp.series.maximal-normal-subgroup]] (a proper normal subgroup of largest order), in Proof B of existence (a longest series) and in Exercise 6(c). Where else: [[grp.sylow.containment]]; [[grp.abelian.finite-structure]].

**[[tech.iterate-until-the-chain-stabilises]]: repeat a construction and use a bound or a chain condition to find where it stops.** Used in Proof A of [[grp.series.composition-series-through-a-normal-subgroup]]: insert a term while some factor is not simple; the length bound stops the insertions. Where else: [[grp.series.chain-conditions]]; [[grp.series.fitting-lemma]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** Used in the proof of [[grp.series.composition-iff-unrefinable]], in Proof B of [[grp.series.composition-series-through-a-normal-subgroup]] and in Exercise 3. Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.assemble-from-normal-subgroup-and-quotient]]: prove a property of $G$ from the same property of $N$ and of $G/N$.** Used in Exercise 6(d) and Exercise 16, where a composition series of $G$ is spliced from one of $N$ and one of $G/N$. Where else: [[grp.series.series-with-factors-in-a-class]]; [[grp.solvable.closure-properties]].

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or push it into a quotient.** Used in Exercises 6(a) and 13. Where else: [[grp.series.series-on-subgroups-and-quotients]]; [[grp.solvable.closure-properties]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup containing one factor.** Used in Exercise 13, Case 2. Where else: [[grp.series.schreier-refinement]] (through the butterfly lemma); [[grp.cosets.dedekind-law]].

**[[tech.induct-along-a-series]]: handle one factor at a time, down a series.** Used in the proof of [[grp.series.abelian-composition-series]] and in Exercise 9. Where else: [[grp.series.jordan-holder]]; [[grp.solvable.solvable-group]].

**[[tech.combine-all-conjugates]]: make a subgroup normal by taking its core or its normal closure.** Used in Exercise 16 (a normal subgroup inside a subgroup of finite index) and Exercise 17 (the normal closure series of a reflection subgroup). Where else: [[grp.series.normal-closure-series]]; [[grp.cosets.core]].

**[[tech.test-against-infinite-groups]]: check a statement in $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, $D_\infty$ and infinite permutation groups.** Used in the false statements on existence and on subgroups, and in Exercises 6(b) and 14. Where else: [[grp.homs.false-every-group-has-maximal-normal]]; [[grp.series.chain-conditions]].

**[[tech.search-the-small-groups-first]]: test on the standard small groups.** Used for the minimality of $V_4$, of $S_3$ (Exercise 7) and of $A_5$, and in Exercises 5 and 17. Where else: [[grp.zoo.counterexamples]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used in [[grp.series.false-unrefinable-series-is-a-composition-series]] (the hypothesis "without repeated terms") and in the remark that finiteness is needed for [[grp.series.maximal-normal-subgroup]]. Where else: [[grp.series.false-subnormal-defect-at-most-two]].

Exercises 1, 4, 8, 10, 11, 12 and 15 use none of these. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** Series, subnormal series and refinements from lesson 01 ([[grp.series.subnormal-subgroup]], [[grp.series.refinement]]); the order formula, induced series and splicing from lesson 02 ([[grp.series.order-from-factors]], [[grp.series.series-on-subgroups-and-quotients]], [[grp.series.splicing-series]]); from the cluster on homomorphisms, simple groups, the correspondence theorem and the equivalence "maximal normal exactly when the quotient is simple" ([[grp.homs.simple-group]], [[grp.homs.correspondence]], [[grp.homs.maximal-normal-subgroup]]), and the simple abelian groups ([[grp.homs.simple-abelian]]). The theorem that composition series are the series that cannot be refined uses the correspondence theorem and nothing about finiteness.
- **What uses it.** The Schreier refinement theorem and the Jordan–Hölder theorem ([[grp.series.schreier-refinement]], [[grp.series.jordan-holder]]): one proof of Jordan–Hölder rests on the fact that a composition series cannot be properly refined, another on taking two different maximal normal subgroups. The counting of composition series in [[grp.series.counting-composition-series]] starts from Proof A of existence. Solvable groups ([[grp.solvable.solvable-group]]) are, among finite groups, those whose composition factors have prime order.
- **What it specialises.** The theorem on refining a series is the finite case of [[grp.series.refine-to-composition-series]], which needs the Schreier refinement theorem when the group is infinite. The existence of maximal normal subgroups in finite groups is a case of [[grp.order.maximal-normal-subgroup-exists]] for finitely generated groups.
- **What it illuminates.** The composition series of $C_n$ are the ordered prime factorisations of $n$, so the Jordan–Hölder theorem for $C_n$ is the uniqueness of prime factorisation ([[grp.series.arithmetic-from-jordan-holder]]). In the other direction, the theorem on abelian groups proves Jordan–Hölder for finite abelian groups from that arithmetic.
- **What it is easily confused with.** A maximal normal subgroup is not a maximal subgroup, and a maximal subgroup is not a maximal normal subgroup (Exercise 5). A series that cannot be refined is a composition series only if it has no repeated terms. Having a composition series is not having finite order, and it does not pass to arbitrary subgroups. Each of these is a false statement or an exercise above, with a witness.

## Check record

**Script.** `checks/composition_series.py` (plain Python, no libraries) builds the groups as permutation groups, finds normal subgroups as joins of normal closures of elements, and lists all composition series by descending through maximal normal subgroups. It asserts: the claims about $\mathbb{Z}/12$ in the pair (the claims about $\mathbb{Z}$ are not checked by script, so the pair is marked `none`); every claim of the examples of cyclic groups, of $S_3$, $A_4$, $S_4$ (including that $S_4$ is not simple and that $\langle (1\,2)(3\,4) \rangle$ is one of the terms $K$) and of $S_5$ (including that $120$ has five prime factors); the witnesses to the false statements on unrefinable series ($C_2$), on uniqueness ($V_4$, and one series each for $1$, $C_2$, $C_3$, $C_4$), on maximal normal subgroups and on length ($A_5$); and the answers to Exercises 1, 2, 3, 4 and 5 (for Exercise 2 also the squares of $D_4$, that the subgroups of order $4$ of $Q_8$ are the three generated by its six elements of order $4$, and that $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ in $D_6$ have order $6$ and are not abelian). For Exercise 4 it also checks, on the five groups of order $12$ ($C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$, $\mathrm{Dic}_3$), the remark in its Where else that groups of order $12$ have composition factors $C_2, C_2, C_3$; that these five are all the groups of order $12$ is not checked by script, and the remark is a pointer to [[grp.series.groups-with-given-small-factors]]. For the minimality of $A_5$ in two false statements, the lesson gives a proof from [[grp.sylow.no-simple-below-60]]; the script also checks the two statements on the 112 groups of order less than $60$ that it builds (all cyclic groups $C_1$ to $C_{59}$, the dihedral groups $D_3$ to $D_{29}$, and 26 others: $V_4$, $S_3$, $A_4$, $S_4$, $Q_8$, $\mathrm{Dic}_3$, $SL_2(\mathbb{F}_3)$ and direct products of small groups). That search is not exhaustive. The script also checks instances only, which do not earn the mark `script`: Exercise 7(a) and 7(b) (part (c) is about infinite groups, which no script builds, so Exercise 7 is not marked `script`); the formula of [[grp.series.composition-series-of-cyclic-groups]] for $n \le 300$ (counting chains of divisors with prime steps) and on the groups $C_n$ for $n = 1, 2, 6, 8, 9, 12, 30, 36$; Exercise 8 for $n = 5$; Exercise 10(c); Exercise 11 for $C_{72}$, $C_2 \times C_2$, $C_3 \times C_3$, $C_5 \times C_5$; Exercise 12 for seven groups of orders $8$ and $9$; the conclusion of Exercise 13(a) for every normal subgroup and every composition series of eight groups; Exercise 15 for seven groups; and Exercise 17 for $3 \le n \le 24$.

**Attack.**

### Round 1 (attack of the whole lesson)

On 5 December 2026 one attacker, given only this file, read every unit, re-derived every proof and solution, and recomputed by brute force: $D_4$ has $7$ composition series, $D_6$ has $4$, $A_4$ and $S_4$ have $3$ each, $Q_8$ has $3$, $C_{30}$ has $6$; the series of $C_{12}$, $C_6$ and $C_8$; the single refinement in Exercise 3(b); the values $10$ and $6$ in Exercise 11; the subnormal subgroups of $S_4$ in Exercise 15(c); and that $\langle s \rangle$ is a term of a composition series of $D_n$ for $n = 4, 8$ and not for $n = 3, 5, 6, 12$. Every main proof was re-derived without objection. It raised twelve objections. All are answered; none is open, and no unit is disputed. Every unit is now marked `attacked`.

**The objections, and what was done about each.**

1. [[x.grp.series.composition-series.13]], error. Part (b) asked to show that "each factor of the given series is a factor of exactly one of them". Factors of different series are compared only up to isomorphism, and so read the claim is false: for $V_4 > \langle x \rangle > 1$ and $N = \langle x \rangle$, $C_2$ is a factor of both series. **Fixed.** Part (b) now asks for the statement about indices: each $i$ is in exactly one case of (a), and $G_i / G_{i+1}$ is isomorphic to a factor of the series of $N$ or of $G/N$ according to the case. The solution ends with a proof of this and gives the $V_4$ example to show why the statement is about indices.
2. Front matter `assumes`, and Exercises 2, 3, 11, 12, 13, 14, 16, 17, gap. Solutions cited units not in `assumes`: [[grp.cosets.dedekind-law]] (Exercise 13), [[grp.pgroups.centre-nontrivial]] (12), [[grp.products.subgroups-of-cp-squared]] (11(b)), [[grp.cosets.index-two-normal]] (14(e), and used uncited in 2), [[grp.cosets.finite-index-contains-normal]] (16), [[grp.series.normal-closure-series]] (17). Exercise 2 used the groups of orders $4$ and $6$ uncited, and the reason for [[grp.classification.order-up-to-7]] named 3(b) where 3(a) cites it. **Fixed.** All six are in `assumes` with reasons; Exercise 2 now cites [[grp.cosets.index-two-normal]] and [[grp.classification.order-up-to-7]], Exercise 3(b) cites the latter, and its reason now names every use (the false statement on uniqueness, Exercises 2, 3(a), 3(b) and 7(b)). [[grp.zoo.s3]] was added for objection 8.
3. The comparison after the two proofs of existence (inside [[grp.series.composition-series-exists.proof-take-a-series-of-greatest-length]]), unclear, close to error. "Proof A generalises to any group in which the descent is forced to stop, which again is a chain condition" is false if read as the descending chain condition: the Prüfer group $\mathbb{Z}(p^\infty)$ has it on all subgroups, has no composition series, and has no maximal normal subgroup. **Fixed.** The sentence now asks for both things Proof A needs (a maximal normal subgroup at each non-trivial step, and a descent that reaches $1$), gives $\mathbb{Z}(p^\infty)$ as the reason both are needed, and says both hold under the ascending and the descending chain condition on subnormal subgroups.
4. [[x.grp.series.composition-series.07]] and this record, gap. Exercise 7 was marked `script`, but 7(c) is about $\mathrm{FSym}(\mathbb{N})$ and $\mathrm{FAlt}(\mathbb{N}) \times C_2$, which no script builds; and 7(a), 7(c), 4(a), 4(b) have many right answers, so rule marking needs a stated criterion. **Fixed.** Exercise 7 is marked `attacked` only, the script's line for it says it covers parts (a) and (b), and the Script paragraph above lists it among the instances. Exercises 4 and 7 now have a *Marking* paragraph after the answer: in 4(a), 4(b) any pairwise non-isomorphic groups shown to have the stated factors; in 7(a) any group shown to have exactly two composition series; in 7(c) any infinite group shown to have one of length $2$; 7(b) is fixed up to isomorphism.
5. [[x.grp.series.composition-series.06]], unclear. "Give a proof or a witness for each" cannot be marked by a rule. **Fixed** in the wording, and **answered** on the marking: FORMAT.md section 5 defines a `true-false` exercise as rule-marked on the verdict, with the reason in the solution, so `marking=rule` stays. The statement now says that only the four verdicts are marked and that the solution gives a proof or a witness for each.
6. [[x.grp.series.composition-series.15]], gap. In (c), "Neither $\langle (1\,2) \rangle$ nor $\langle (1\,2\,3) \rangle$ is subnormal in $S_4$" had no reason. **Fixed.** The solution now observes that the argument "last terms are bottom" in (b) used only that $S$ is simple and subnormal, so a simple subnormal subgroup is bottom; each of the two is simple, and neither is one of the three bottom subgroups found. The script already asserted both non-subnormality claims.
7. [[x.grp.series.composition-series.09]], nit. Under rule marking, B, E, A, D, F was also defensible, D announcing the induction and F supplying its step. **Fixed.** Line D now begins "Applying the step just made for $i = n-1, \dots, 0$ in turn", so it must follow F, and the solution says so.
8. [[grp.series.eg-s3-a4-s4]], nit. For $S_4$ the candidate $1$ was never excluded, and the normal subgroups of $S_3$ were listed without a citation. **Fixed.** The $S_4$ item now says $1$ is not maximal normal because $S_4$ is not simple ($V_4$ is normal), and the $S_3$ item cites [[grp.zoo.s3]]. The script asserts that $S_4$ is not simple.
9. [[grp.series.eg-groups-without-composition-series]], nit. "That $\mathbb{Z} \times F$ has no composition series for any finite group $F$ is part of Exercise 14", but Exercise 14 treats only $F = C_2$ and $S_3$. **Fixed.** It now says the case $F = S_3$ is Exercise 14(d) and $F = C_2$ is 14(c), and that the argument of 14(d) works for every finite $F$.
10. [[x.grp.series.composition-series.07]], Where else, nit. "Every term has exactly one maximal normal subgroup" is wrong for the last term $1$. **Fixed.** It now says "every non-trivial term", and names the series whose terms are meant.
11. [[x.grp.series.composition-series.06]], Where else for (c), nit. In "has all such series of length at most $n$", "such" could be read as "composition series". **Fixed.** It now says "every subnormal series without repeated terms has length at most $n$".
12. [[x.grp.series.composition-series.17]], nit. The proof called $\langle \rho^2, s \rangle$ "a dihedral group of order $m$" also for $m = 2, 4$, outside $D_n$ with $n \ge 3$, and the recursion passes through these. **Fixed.** The proof now says what "$D_m = \langle \rho, s \rangle$" means (generators and relations), that for $m = 4, 2, 1$ it is $D_4$, $V_4$, $C_2$, and that the computation uses only the relations, so it applies unchanged.

### Round 2 (second attack: changed units and units with an error or gap)

On 5 December 2026 a second attacker examined the seventeen units changed in round 1 or touched by an error or gap: Proof B of existence with the comparison after it ([[grp.series.composition-series-exists.proof-take-a-series-of-greatest-length]]), [[grp.series.eg-s3-a4-s4]], [[grp.series.eg-s5]], [[grp.series.eg-groups-without-composition-series]] and Exercises 2, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16 and 17; and the `assumes` list. It recomputed by brute force the counts of composition series of $S_3$ ($1$), $A_4$ ($3$), $S_4$ ($3$), $S_5$ ($1$), $D_4$ ($7$), $Q_8$ ($3$), $D_6$ ($4$), $V_4$ ($3$), $C_{72}$ ($10$) and $C_5 \times C_5$ ($6$); the maximal normal subgroups of $A_4$ and $S_4$; Exercise 3(a) and 3(b); that $S_4$ has $30$ subgroups, $7$ of them subnormal, with the bottom subgroups as stated; and that $\langle s \rangle$ is subnormal in $D_n$, $3 \le n \le 24$, exactly for $n = 4, 8, 16$. It re-derived Proof B of existence and Exercises 6, 9, 11, 12, 13, 14, 15, 16 (main argument) and 17 without objection, and found the round-1 fixes 2 and 5 to 12 correct. It raised nine objections. All are answered; none is open, and no unit is disputed. Every unit it examined stays marked `attacked`.

1. The comparison after the proofs of existence (in [[grp.series.composition-series-exists.proof-take-a-series-of-greatest-length]]), error. It credited the argument for groups with chain conditions to Proof B, which needs a bound on lengths known in advance; under the ascending and descending chain conditions on subnormal subgroups the argument is Proof A, and the paragraph's own last sentence said so. "Proof A generalises to any group in which ... the descent reaches $1$" was close to a tautology, and "groups with operators" was unsupported. This also completes round-1 objection 3. **Fixed.** The paragraph now says Proof B generalises word for word only under a length bound (Exercise 6(c)), and proves the chain-condition case by Proof A: normal subgroups of a term of the descent are subnormal in $G$ by transitivity, so the ascending condition gives a maximal normal subgroup at each step, and the descending condition stops the descent, which can stop only at $1$. The tautology and the mention of groups with operators are gone.
2. [[x.grp.series.composition-series.04]] and [[x.grp.series.composition-series.07]], unclear (marking). The *Marking* paragraphs ask a marker to assess an argument, which is not marking by a fixed rule. **Fixed.** Both exercises are now `marking=judged`, and each *Marking* paragraph says what a reader must check.
3. [[x.grp.series.composition-series.16]], unclear. "The interesting cases are groups such as $\mathrm{FAlt}(\mathbb{N}) \times C_2$" misled: there every subgroup of finite index contains $\mathrm{FAlt}(\mathbb{N}) \times 1$ and is normal, a case of Exercise 13. **Fixed.** The remark now proves that, and gives instead $G = \mathrm{FAlt}(\mathbb{N}) \times S_3$ with $H = \mathrm{FAlt}(\mathbb{N}) \times \langle (1\,2) \rangle$, of index $3$ and not normal.
4. [[x.grp.series.composition-series.04]], gap. The solution applied [[grp.series.order-from-factors]], a statement about finite groups, to a group not known to be finite. **Fixed.** The solution now proves by induction up the series that $G_i$ is finite with $|G_i| = |G_i / G_{i+1}|\,|G_{i+1}|$, and says this is the argument of Part 1 of the proof for abelian groups.
5. [[grp.series.composition-series-exists.proof-take-a-series-of-greatest-length]] and `assumes`, nit. The length bound, stated for any chain without repeated terms, was justified by the order formula for series, while the reason for [[grp.cosets.lagrange]] claimed it. **Fixed.** The bound is now stated for any chain of subgroups and proved from Lagrange's theorem at each step and [[grp.cosets.index-multiplicative]]; the proof's *Uses* and the reasons for both units say so, and the reason for [[grp.series.order-from-factors]] no longer claims the bound.
6. The comparison after the proofs of existence, nit. The facts about $\mathbb{Z}(p^\infty)$ had no source. **Fixed.** They now cite [[grp.zoo.pruefer-group-subgroups]] (its subgroups are its finite layers and itself; it has no maximal proper subgroup), with the one-line reason for the descending chain condition; the unit is in `assumes`.
7. [[x.grp.series.composition-series.02]], nit. The lists of subgroups of order $4$ of $D_4$ and of index $2$ of $Q_8$ had no reason for completeness, and recognising $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ as $S_3$ was not in the reason for [[grp.classification.order-up-to-7]]. **Fixed.** For $D_4$ the solution now argues, as for $D_6$, that a subgroup of index $2$ contains the squares $e, r^2$ and is $\langle r^2 \rangle$ together with one of three cosets; for $Q_8$ it uses that $-1$ is its only element of order $2$ ([[grp.zoo.q8-subgroup-lattice]], now in `assumes`), so subgroups of order $4$ are cyclic; for $D_6$ it shows the two subgroups of order $6$ are not abelian. The reason for [[grp.classification.order-up-to-7]] names this use. The script asserts the new claims.
8. [[x.grp.series.composition-series.04]] and [[x.grp.series.composition-series.07]], nit. "$S_5$ has trivial centre" and the sign on permutations of finite support had no source or reason. **Fixed.** Exercise 4(b) cites [[grp.permutations.centre-of-sn]]; Exercise 7(c) now defines the sign through a finite set containing the support, shows it does not depend on that set, and gets the homomorphism property from [[grp.permutations.sign]]. Both units are in `assumes`.
9. Front matter `assumes`, nit. The reason for [[grp.series.order-from-factors]] omitted the false statement on length, and [[grp.homs.false-every-group-has-maximal-normal]] was cited but not listed. **Fixed.** The reason now names the false statement on length; the unit is in `assumes`, with the remark after the theorem on maximal normal subgroups as its use.
