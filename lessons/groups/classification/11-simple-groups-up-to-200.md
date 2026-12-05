---
id: lesson.grp.classification.simple-groups-up-to-200
title: The simple groups of order at most 200
cluster: grp.classification
state: draft
assumes:
  - id: grp.homs.simple-group
    reason: The whole lesson is about this definition; an abelian simple group has prime order, which is used to know that a simple group of composite order is not abelian.
  - id: grp.actions.cauchy
    reason: The opening paragraph uses that a group of composite order has a subgroup of prime order, so an abelian simple group has prime order; Exercise 9 (Case 1) takes a subgroup of order 5 of N; Exercise 1 uses the same remark for abelian groups of the six orders.
  - id: grp.sylow.no-simple-below-60
    reason: The proof of the main theorem quotes it for every order below 60 instead of redoing those orders; the false statement on the filters cites it for order 56 through the Sylow cluster's example; Exercise 5 uses it.
  - id: grp.sylow.simple-of-order-60
    reason: The main theorem quotes from it that a simple group of order 60 is isomorphic to A_5.
  - id: grp.sylow.counting
    reason: Every list of possible numbers of Sylow subgroups (the values allowed for n_p) comes from it, in the definition of the four tests and in every proof and solution that counts Sylow subgroups.
  - id: grp.sylow.conjugacy
    reason: Part 5 of the theorem on filters uses that conjugation is transitive on the Sylow p-subgroups; so do the pair (order 72), Exercise 7 (every Sylow 2-subgroup of A_5 is conjugate to the one fixing 5, and some element moves a Sylow 5-subgroup of A_5), Exercise 9 (Case 1, the six Sylow 5-subgroups are conjugate and so all lie in N), Exercise 10 (the action on the eight Sylow 7-subgroups is transitive, and the Sylow 3-subgroups of N_G(P) are conjugate in N_G(P)) and Exercise 12 (order 240, the subgroups of order 3 are conjugate).
  - id: grp.sylow.normal-iff-unique
    reason: Part 3 of the theorem on filters, the pair (order 84) and every solution that ends with a single Sylow subgroup use that it is normal.
  - id: grp.sylow.containment
    reason: The example of order 144 uses that a 3-subgroup of N_G(Q) lies in its only Sylow 3-subgroup Q.
  - id: grp.sylow.arithmetic-condition
    reason: Test T3 is the condition of being forced at a prime, as defined there; Exercise 1 asks for it.
  - id: grp.sylow.elements-of-order-p
    reason: Two distinct subgroups of prime order meet only in e; every count of elements of order 5, 7, 11 or 3 (orders 105, 132, 168 and 180, Exercises 2, 6, 7, 8, 9 and 12) uses it.
  - id: grp.pgroups.centre-nontrivial
    reason: Part 1 of the theorem on filters removes prime-power orders by it.
  - id: grp.pgroups.order-p-squared
    reason: A Sylow 3-subgroup of order 9 is abelian, so it normalises each of its subgroups; used at orders 144, 180 and 252.
  - id: grp.classification.twice-odd-index-two
    reason: Part 2 of the theorem on filters removes the orders 2m with m odd by it; Exercise 9 uses its part 2 (in a group of order 30 the subgroup of order 15 is the set of elements of odd order).
  - id: grp.actions.coset-action
    reason: Part 4 of the theorem on filters, both proofs on order 120 and Exercise 5 let a group act on the left cosets of a subgroup.
  - id: grp.actions.n-factorial
    reason: Part 4 of the theorem on filters is its case of a simple group, sharpened to A_k.
  - id: grp.actions.transitive-is-coset-action
    reason: The remark after the proof of the theorem on filters uses it to say that the action on the Sylow p-subgroups is the action on the cosets of a normaliser, so that part 5 and the argument of the pair are one idea.
  - id: grp.actions.orbit-stabiliser
    reason: Part 5 of the theorem on filters reads n_p as the index of a normaliser; the example of order 144 uses the sizes of orbits of P on the Sylow 3-subgroups; Exercise 10 uses the stabilisers in N_G(P).
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 10 uses that a group of order 3 acting on 8 points fixes a number of them congruent to 8 modulo 3.
  - id: grp.permutations.sign
    reason: Part 4 of the theorem on filters composes with the sign to land in A_k; Proof B on order 120 uses that a 5-cycle is even; Exercise 4 that a 4-cycle is odd.
  - id: grp.permutations.alternating-group
    reason: A_k is the kernel of the sign and has order k!/2; used in part 4 of the theorem on filters and in both proofs on order 120.
  - id: grp.cosets.lagrange
    reason: The order of a subgroup of A_k divides k!/2; both proofs on order 120 compute the index 360/120 = 3 of G' in A_6; the order of N_G(D) is a multiple of 9 at orders 144, 180 and 252.
  - id: grp.cosets.index-two-normal
    reason: At order 180 with six Sylow 5-subgroups the image has index 2 in A_6 and so is normal there; Exercise 7 uses it to place a copy of A_5 inside A_6.
  - id: grp.cosets.product-formula
    reason: At orders 144, 180 and 252 the set PQ of two Sylow 3-subgroups meeting in a subgroup of order 3 has 27 elements.
  - id: grp.homs.first-isomorphism
    reason: In part 4 of the theorem on filters the kernel of a homomorphism onto a subgroup of a group of order 2 has index 1 or 2; Exercise 7 identifies the image of A_5 x C_3 acting on its Sylow 5-subgroups with the quotient by the kernel.
  - id: grp.homs.characteristic-subgroup
    reason: Exercises 8 and 9 pass normality from a normal subgroup to the only subgroup of a given order inside it.
  - id: grp.homs.correspondence
    reason: Exercises 8 and 9 take the preimage of a normal subgroup of a quotient.
  - id: grp.homs.n-over-c
    reason: Exercise 11 bounds N(P)/C(P) for a subgroup P of order 3 by Aut(C_3), of order 2.
  - id: grp.permutations.a5-simple
    reason: Existence of a simple group of order 60 in the main theorem; Exercise 7 uses it for the kernel of A_5 acting on its Sylow 5-subgroups.
  - id: grp.permutations.an-simple
    reason: Proof A on order 120 and the case of six Sylow 5-subgroups at order 180 use that A_6 is simple.
  - id: grp.zoo.psl2-f7
    reason: Existence of a simple group of order 168, its Sylow numbers 8, 28, 21 and its orders of elements; its simplicity is quoted from grp.linear.psl-simple (statement only, since the linear cluster is not a dependency of this one) and checked for this one group by the script.
  - id: grp.zoo.a5
    reason: The orders of the elements of A_5 (Exercise 4) and its Sylow numbers 5, 10, 6 (Exercise 7).
  - id: grp.zoo.s4
    reason: S_4 x C_3 is the model of order 72 in the pair.
  - id: grp.zoo.dn
    reason: D_28, of order 56, is the witness in Exercise 2.
  - id: grp.sylow.order-pq
    reason: Groups of order 15, 21 and 35 that the solutions meet are as it says (cyclic for 15 and 35; a group of order 21 has one subgroup of order 7).
  - id: grp.classification.order-30
    reason: Exercise 9 uses that a group of order 30 has a normal cyclic subgroup of order 15.
  - id: grp.classification.order-12-normal-sylow
    reason: Exercise 9 uses that a group of order 12 has a normal Sylow subgroup, the only one of its order; the witness of the false statement that unforced orders carry simple groups cites it for the fact that no group of order 12 is simple.
  - id: grp.sylow.eg-order-56-both-ways
    reason: The false statement on the filters cites it for the fact that no group of order 56 is simple.
techniques:
  - tech.sieve-the-orders
  - tech.narrow-the-sylow-count
  - tech.count-elements-until-no-room
  - tech.compare-the-order-with-n-factorial
  - tech.normalise-a-sylow-intersection
  - tech.act-by-conjugation-on-subgroups
  - tech.act-on-cosets
  - tech.list-the-possible-kernels
  - tech.orbit-sizes-divide-the-order
  - tech.count-two-ways
  - tech.count-fixed-points-mod-p
  - tech.pass-through-a-characteristic-subgroup
  - tech.lift-from-a-quotient
  - tech.identify-by-a-faithful-action-and-order
  - tech.realise-inside-a-concrete-group
  - tech.search-the-small-groups-first
connections:
  - from: grp.sylow.simple-embeds-in-alternating
    rel: specialises
    to: grp.classification.simple-order-filters
    reason: It is parts 4 and 5 of the theorem on filters, stated in the Sylow cluster for its own use below order 60.
  - from: grp.classification.simple-up-to-200
    rel: uses
    to: grp.sylow.no-simple-below-60
    reason: The proof quotes every order below 60 from it and treats only the orders from 60 to 200.
  - from: grp.classification.eg-order-144
    rel: same-idea-as
    to: grp.sylow.sylow-intersection-normaliser
    reason: Both take two Sylow p-subgroups meeting in a subgroup D of index p in each, put both inside N_G(D), and use that N_G(D) is then large.
  - from: grp.classification.simple-order-filters
    rel: uses
    to: grp.classification.twice-odd-index-two
    reason: Part 2 of the theorem on filters is the theorem on order twice an odd number, read as a statement about simple groups.
  - from: grp.classification.no-simple-of-order-120.proof-index-three-in-a6
    rel: uses
    to: grp.permutations.an-simple
    reason: The proof ends by finding a normal subgroup of A_6 other than e and A_6, which the simplicity of A_6 forbids.
  - from: grp.classification.false-filters-suffice
    rel: contrasts-with
    to: grp.sylow.no-room-for-a-second-sylow
    reason: The four tests look at one prime at a time and pass order 56; the count of elements plays two primes against each other and removes it.
checks:
  scripts: [checks/simple_up_to_200.py]
  attack: {date: 2026-12-05, objections: 28, open: 0, note: "two rounds: round 1 read the whole lesson, 20 objections (1 error, 1 gap, 3 unclear, 15 nits); round 2 the 17 units changed in round 1 or with an error or gap objection, plus the front matter, opening paragraph and check record, 8 nits; all 28 resolved; the changes of round 2 were not attacked again"}
---

# The simple groups of order at most 200

All groups in this lesson are finite. A group is *simple* when it is not $\lbrace e \rbrace$ and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]). An abelian simple group has prime order, since in an abelian group every subgroup is normal and a group of composite order $n$ has a subgroup of order a prime $p \mid n$ with $p < n$ ([[grp.actions.cauchy]]); and the cyclic groups $C_p$ are simple by Lagrange's theorem. So the question is about non-abelian simple groups. For a prime $p$ dividing $|G|$, $n_p$ or $n_p(G)$ is the number of Sylow $p$-subgroups of $G$ and $\mathrm{Syl}_p(G)$ is the set of them. If $|G| = n = p^a m$ with $p \nmid m$, the Sylow theorems ([[grp.sylow.counting]]) say that $n_p$ divides $m$ and $n_p \equiv 1 \pmod p$; a divisor $d$ of $m$ with $d \equiv 1 \pmod p$ is called a value *allowed for $n_p$*. The earlier lessons of this cluster built groups; this one shows that groups of most orders cannot be simple, and finds the orders up to $200$ that can.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-order-84-and-order-72 check=attacked -->
**Two orders, two normal subgroups.**

*Case 1: order 84.* Let $G$ have order $84 = 2^2 \cdot 3 \cdot 7$. The number $n_7$ divides $12$ and is $1$ modulo $7$. The divisors of $12$ are $1, 2, 3, 4, 6, 12$, which are $1, 2, 3, 4, 6, 5$ modulo $7$; only $1$ qualifies. So $G$ has exactly one Sylow $7$-subgroup $P$. Every conjugate $g P g^{-1}$ is again a subgroup of order $7$, hence a Sylow $7$-subgroup, hence $P$. So $P$ is normal, and it has order $7$: it is neither $\lbrace e \rbrace$ nor $G$.

*Case 2: order 72.* Let $G$ have order $72 = 2^3 \cdot 3^2$. The number $n_3$ divides $8$ and is $1$ modulo $3$; of $1, 2, 4, 8$ only $1$ and $4$ qualify. If $n_3 = 1$, the Sylow $3$-subgroup, of order $9$, is normal as in Case 1. If $n_3 = 4$, let $G$ act by conjugation on the set of its four Sylow $3$-subgroups. This gives a homomorphism $\psi$ from $G$ to the group of permutations of a four-element set, which has $4! = 24$ elements. Since $72 > 24$, $\psi$ is not injective, so its kernel $K$ is not $\lbrace e \rbrace$. The Sylow $3$-subgroups are conjugate ([[grp.sylow.conjugacy]]), so some element moves some Sylow $3$-subgroup, $\psi$ is not trivial, and $K \ne G$. The case $n_3 = 4$ happens: in $S_4 \times C_3$ the Sylow $3$-subgroups are the four subgroups $\langle c \rangle \times C_3$ with $c$ a $3$-cycle of $S_4$, and the kernel $K$ is the factor $\lbrace e \rbrace \times C_3$, of order $3$.

**Prompt.** Each argument produces a normal subgroup other than $\lbrace e \rbrace$ and $G$. Where does it come from in each case? Is there one construction that covers both, and what must the order of a simple group satisfy to escape it?

<details>
<summary>What the two cases share</summary>

In both cases $G$ acts by conjugation on its Sylow $p$-subgroups, for $p = 7$ and for $p = 3$. If there is only one, the action is on a single point and tells nothing, but the one Sylow subgroup is itself normal; it is not $\lbrace e \rbrace$, since $p$ divides $|G|$, and it is not $G$ unless $G$ is a $p$-group, which a non-abelian simple group is not (part 1 of [[grp.classification.simple-order-filters]] below). If there are $k > 1$, the action is a non-trivial homomorphism to the symmetric group on $k$ points, and its kernel is a normal subgroup other than $G$; it is not $\lbrace e \rbrace$ as soon as $|G|$ does not divide $k!$.

So a non-abelian simple group of order $n$ must have $n_p > 1$ for every prime $p$ dividing $n$, and $n$ must divide $n_p!$ for every such $p$. (For an abelian simple group $C_p$ both fail: $n_p = 1$, and $p$ does not divide $1!$.) The lesson sharpens $n_p!$ to $n_p!/2$, adds two more tests, and runs all of them over every order up to $200$. Only seven orders from $60$ to $200$ survive, and five of them fall to further arguments.

</details>

## Statements

<!-- unit: kind=definition id=grp.classification.order-sieve check=attacked -->
**Definition (the four tests).** Let $n > 1$ be an integer. Say that $n$

- *fails T1* if $n$ is a power of a prime;
- *fails T2* if $n = 2m$ with $m$ odd;
- *fails T3* if for some prime $p$ dividing $n$ the only value allowed for $n_p$ is $1$, that is, $n$ is *forced at $p$* in the sense of [[grp.sylow.arithmetic-condition]];
- *fails T4* if for some prime $p$ dividing $n$ there is no value $d > 1$ allowed for $n_p$ such that $n$ divides $d!/2$.

Say that $n$ *passes the sieve* if it fails none of the four. Each test depends only on the integer $n$, so all four can be run by machine over a range of orders; `checks/simple_up_to_200.py` does this.

<!-- unit: kind=theorem id=grp.classification.simple-order-filters check=attacked -->
**Theorem (what the order of a non-abelian simple group must satisfy).** Let $G$ be a non-abelian simple group of order $n$.

1. $n$ is not a power of a prime.
2. $n$ is not twice an odd number.
3. For every prime $p$ dividing $n$, $n_p(G) > 1$.
4. If $H$ is a subgroup of $G$ of index $k > 1$, then $G$ is isomorphic to a subgroup of $A_k$. In particular $n$ divides $k!/2$.
5. For every prime $p$ dividing $n$, $n$ divides $n_p(G)!/2$.

So $n$ passes the sieve: parts 1, 2, 3 and 5 are the tests T1 to T4, since $n_p(G)$ is itself an allowed value, greater than $1$ by part 3.

The hypothesis that $G$ is not abelian is used in parts 1 and 2; in part 3, whose proof uses part 1; in part 4, to know that $n > 2$; and so in part 5, which rests on parts 3 and 4. Without it every part fails for some group. $C_5$ has prime-power order, and $C_2$ has order twice $1$ ([[grp.classification.false-simple-order-not-prime-power]]). In $C_5$ there is one Sylow $5$-subgroup, so part 3 fails; and part 5 would ask $5$ to divide $1!/2$, which is not even an integer. In $C_2$ the subgroup $H = \lbrace e \rbrace$ has index $k = 2$, but $A_2$ has one element and cannot contain a copy of $C_2$, so part 4 fails. The converse fails: an order that passes the sieve need not be the order of a simple group ([[grp.classification.false-filters-suffice]]).

<!-- unit: kind=theorem id=grp.classification.no-simple-of-order-120 check=attacked -->
**Theorem (order 120).** No group of order $120$ is simple.

<!-- unit: kind=theorem id=grp.classification.no-simple-of-order-180 check=attacked -->
**Theorem (order 180).** No group of order $180$ is simple.

<!-- unit: kind=theorem id=grp.classification.simple-up-to-200 check=attacked -->
**Theorem (the simple groups of order at most 200).** Let $G$ be a non-abelian simple group of order at most $200$. Then $|G| = 60$ or $|G| = 168$. Both orders occur: $A_5$ has order $60$ and $\mathrm{PSL}_2(\mathbb{F}_7)$ has order $168$, and both are simple.

Two further facts complete the picture; this lesson quotes them and does not prove them. A simple group of order $60$ is isomorphic to $A_5$ ([[grp.sylow.simple-of-order-60]]). A simple group of order $168$ is isomorphic to $\mathrm{PSL}_2(\mathbb{F}_7)$; that is a known theorem which this library does not prove. With both, the simple groups of order at most $200$ are, up to isomorphism, the $46$ groups $C_p$ for the primes $p \le 199$, $A_5$ and $\mathrm{PSL}_2(\mathbb{F}_7)$.

The simplicity of $\mathrm{PSL}_2(\mathbb{F}_7)$ is quoted from [[grp.linear.psl-simple]], which belongs to a cluster this one does not depend on; the script checks it for this one group by computing the normal subgroup generated by each conjugacy class.

## Proofs

<!-- unit: kind=proof id=grp.classification.simple-order-filters.proof-from-earlier-results of=grp.classification.simple-order-filters check=attacked -->
**Proof of the theorem on filters.**

*Idea.* Each part names a normal subgroup that a group failing it would have: the centre, a subgroup of index $2$, a Sylow subgroup that is alone, or the kernel of an action on few points.

*Part 1.* Suppose $n = p^a$ with $p$ prime and $a \ge 1$. The centre $Z(G)$ is not $\lbrace e \rbrace$ ([[grp.pgroups.centre-nontrivial]]), and it is normal, since $g z g^{-1} = z$ for $z \in Z(G)$. As $G$ is simple, $Z(G) = G$, so $G$ is abelian, against the hypothesis.

*Part 2.* Suppose $n = 2m$ with $m$ odd. If $m = 1$ then $|G| = 2$ and $G$ is abelian. So $m \ge 3$, and [[grp.classification.twice-odd-index-two]] gives a normal subgroup of order $m$, with $1 < m < 2m$. That contradicts simplicity.

*Part 3.* Let $p$ divide $n$ and suppose $n_p(G) = 1$, with $P$ the one Sylow $p$-subgroup. Then $P$ is normal ([[grp.sylow.normal-iff-unique]]). Its order $p^a$ is greater than $1$ because $p$ divides $n$, and less than $n$ because $n$ is not a power of $p$, by part 1. That contradicts simplicity.

*Part 4.* The group $G$ acts on the set of the $k$ left cosets of $H$ by $g \cdot xH = gxH$ ([[grp.actions.coset-action]]). Numbering the cosets gives a homomorphism $\rho$ from $G$ to $S_k$. Its kernel is a normal subgroup of $G$. It is not $G$: since $k > 1$ there is a coset $xH \ne H$, and $x \cdot H = xH \ne H$, so $x$ is not in the kernel. As $G$ is simple, the kernel is $\lbrace e \rbrace$ and $\rho$ is injective. Now compose with the sign $\mathrm{sgn} : S_k \to \lbrace 1, -1 \rbrace$ ([[grp.permutations.sign]]). The kernel $L$ of $\mathrm{sgn} \circ \rho$ is normal in $G$, and $G/L$ is isomorphic to a subgroup of $\lbrace 1, -1 \rbrace$ ([[grp.homs.first-isomorphism]]), so $[G : L]$ is $1$ or $2$. If it were $2$, then $L$ would be a normal subgroup with $L \ne G$ and $|L| = n/2 > 1$, since $n > 2$ ($G$ is not abelian, and groups of order $1$ and $2$ are). So $L = G$, that is, every $\rho(g)$ is even and $\rho(G) \le A_k$. Thus $G \cong \rho(G) \le A_k$, and by Lagrange's theorem $n$ divides $|A_k| = k!/2$ ([[grp.permutations.alternating-group]]).

*Part 5.* Let $P$ be a Sylow $p$-subgroup. The group $G$ acts on $\mathrm{Syl}_p(G)$ by conjugation, transitively by [[grp.sylow.conjugacy]], and the stabiliser of $P$ is its normaliser $N_G(P)$. By [[grp.actions.orbit-stabiliser]], $n_p(G) = [G : N_G(P)]$. This is greater than $1$ by part 3, so part 4 applies with $H = N_G(P)$ and $k = n_p(G)$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.classification.twice-odd-index-two]], [[grp.sylow.normal-iff-unique]], [[grp.actions.coset-action]], [[grp.permutations.sign]], [[grp.homs.first-isomorphism]], [[grp.permutations.alternating-group]], [[grp.cosets.lagrange]], [[grp.sylow.conjugacy]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Parts 1 to 3 by contradiction; part 4 direct; part 5 by reduction to part 4.

Part 5 can also be proved by running the argument of part 4 on the action of $G$ on $\mathrm{Syl}_p(G)$ itself, which is the argument of the pair. That action is equivalent to the action on the cosets of $N_G(P)$ ([[grp.actions.transitive-is-coset-action]]), so this is the same idea in other packaging, and only one idea is given for the theorem. Part 4 is the case of a simple group of [[grp.actions.n-factorial]], with $S_k$ sharpened to $A_k$.

<!-- unit: kind=proof id=grp.classification.no-simple-of-order-120.proof-index-three-in-a6 of=grp.classification.no-simple-of-order-120 check=attacked -->
**Proof A for order 120: a subgroup of index 3 in $A_6$.**

*Idea.* Six Sylow $5$-subgroups place $G$ inside $A_6$ as a subgroup of index $3$; then $A_6$ acting on three cosets has a kernel, which a simple $A_6$ cannot have.

Suppose $G$ is simple of order $120 = 2^3 \cdot 3 \cdot 5$. Since $120$ is not prime, $G$ is not abelian. The values allowed for $n_5$ are the divisors of $24$ that are $1$ modulo $5$, namely $1$ and $6$. By part 3 of [[grp.classification.simple-order-filters]], $n_5(G) = 6$, and by parts 4 and 5, $G$ is isomorphic to a subgroup $G'$ of $A_6$. Then $[A_6 : G'] = 360/120 = 3$.

Let $A_6$ act on the three left cosets of $G'$ ([[grp.actions.coset-action]]). This gives a homomorphism $\theta : A_6 \to S_3$. Its kernel is normal in $A_6$. It is not $A_6$, because an element outside $G'$ moves the coset $G'$. It is not $\lbrace e \rbrace$, because $|A_6| = 360 > 6 = |S_3|$, so $\theta$ is not injective. This contradicts the simplicity of $A_6$ ([[grp.permutations.an-simple]]). $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.classification.simple-order-filters]] (parts 3 to 5), [[grp.permutations.alternating-group]], [[grp.cosets.lagrange]], [[grp.actions.coset-action]], [[grp.permutations.an-simple]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.classification.no-simple-of-order-120.proof-too-many-five-cycles of=grp.classification.no-simple-of-order-120 check=attacked -->
**Proof B for order 120: a subgroup of index 3 holds every element of order 5.**

*Idea.* An element of order $5$ cannot move three points, so it fixes every coset of a subgroup of index $3$ and lies in that subgroup; but $A_6$ has more elements of order $5$ than $120$.

As in Proof A, a simple group of order $120$ gives a subgroup $G'$ of $A_6$ of index $3$, and $A_6$ acts on its three left cosets through a homomorphism $\theta : A_6 \to S_3$. Let $g \in A_6$ have order $5$. Then $\theta(g)^5 = \theta(g^5)$ is the identity, so the order of $\theta(g)$ divides $5$. Every element of $S_3$ has order $1$, $2$ or $3$, so $\theta(g)$ is the identity, and in particular $g$ fixes the coset $G'$: $g G' = G'$, so $g \in G'$. Thus $G'$ contains every element of order $5$ of $A_6$.

A permutation of six points has order $5$ exactly when it is a $5$-cycle, since the lengths of its cycles must have least common multiple $5$ and add up to $6$. There are $6 \cdot 4! = 144$ of them: $6$ choices of the fixed point and $4! = 24$ cyclic orders of the other five. A $5$-cycle is a product of four transpositions, so it is even ([[grp.permutations.sign]]), and all $144$ lie in $A_6$. But $|G'| = 120 < 144$. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.classification.simple-order-filters]] (parts 3 to 5), [[grp.permutations.alternating-group]], [[grp.cosets.lagrange]], [[grp.actions.coset-action]], [[grp.permutations.sign]].
*Packaging.* Contradiction.

**Comparing the two proofs.** Both start in the same way, by placing $G$ in $A_6$ with index $3$, and they differ in how they exclude a subgroup of index $3$ of $A_6$. Proof A uses the simplicity of $A_6$, a theorem with a proof of its own; given that theorem it is two lines, and it is part 4 of the theorem on filters applied to $A_6$, which cannot have a subgroup of index $k$ unless $360$ divides $k!/2$. Proof B uses only a count of $5$-cycles and the fact that an element whose order has no prime factor at most $k$ fixes each of $k$ points it permutes. It is self-contained, and it generalises in a different direction: a subgroup of index $k$ contains every element whose order has only prime factors greater than $k$. The same count shows that $A_6$ has no subgroup of index $4$ either ($90 < 144$), while for index $2$ it needs the elements of order $3$ as well, as in the proof for order $180$. The two proofs share their first step, so they are two ideas only from the embedding on.

<!-- unit: kind=proof id=grp.classification.no-simple-of-order-180.proof-sylow-3-intersection of=grp.classification.no-simple-of-order-180 check=attacked -->
**Proof for order 180.**

*Idea.* With six Sylow $5$-subgroups, $G$ sits in $A_6$ with index $2$. With thirty-six, the elements of order $5$ leave too little room for ten Sylow $3$-subgroups unless two of them meet in a subgroup of order $3$, and the normaliser of that subgroup is then too large.

Suppose $G$ is simple of order $180 = 2^2 \cdot 3^2 \cdot 5$; it is not abelian, since $180$ is not prime. The values allowed for $n_5$ are the divisors of $36$ that are $1$ modulo $5$: $1$, $6$ and $36$. By part 3 of [[grp.classification.simple-order-filters]], $n_5 \ne 1$.

*Case $n_5 = 6$.* By parts 4 and 5, $G$ is isomorphic to a subgroup $G'$ of $A_6$, of index $360/180 = 2$. A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), and $1 < 180 < 360$, so $A_6$ is not simple, against [[grp.permutations.an-simple]]. (Without that theorem: a subgroup $H$ of index $2$ is normal and $A_6/H$ has order $2$, so $(gH)^2 = H$ and $g^2 \in H$ for every $g$; an element $g$ of odd order $2j + 1$ is the square $(g^{j+1})^2 = g^{2j+2}$, so $H$ contains every element of odd order, and $A_6$ has $1 + 40 + 40 + 144 = 225$ of these, the identity, the $3$-cycles, the products of two disjoint $3$-cycles and the $5$-cycles; $225 > 180$.)

*Case $n_5 = 36$.* Two distinct subgroups of order $5$ meet only in $e$ ([[grp.sylow.elements-of-order-p]]), so $G$ has $36 \cdot 4 = 144$ elements of order $5$. The values allowed for $n_3$ are the divisors of $20$ that are $1$ modulo $3$: $1$, $4$ and $10$. Part 3 excludes $1$, and part 5 excludes $4$ because $180$ does not divide $4!/2 = 12$; so $n_3 = 10$, and each Sylow $3$-subgroup has order $9$. If every two distinct Sylow $3$-subgroups met only in $e$, they would hold $10 \cdot 8 = 80$ elements other than $e$, each of order $3$ or $9$, and with the $144$ elements of order $5$ and the identity that makes $225 > 180$. So there are Sylow $3$-subgroups $P \ne Q$ with $D = P \cap Q \ne \lbrace e \rbrace$. As $D$ is a proper subgroup of $P$, $|D| = 3$.

Groups of order $9$ are abelian ([[grp.pgroups.order-p-squared]]), so every subgroup of $P$ is normal in $P$, and $P \le N_G(D)$; likewise $Q \le N_G(D)$. So $N = N_G(D)$ contains the set $PQ$, which has $|P||Q|/|P \cap Q| = 81/3 = 27$ elements ([[grp.cosets.product-formula]]). Hence $|N| \ge 27$; also $9$ divides $|N|$, since $P \le N$, and $|N|$ divides $180$ ([[grp.cosets.lagrange]]). The multiples of $9$ dividing $180$ are $9, 18, 36, 45, 90, 180$, so $|N|$ is $36$, $45$, $90$ or $180$. It is not $180$: otherwise $D$, of order $3$, would be normal in $G$. So $[G : N]$ is $5$, $4$ or $2$, and part 4 would make $180$ divide $60$, $12$ or $1$. None does. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.classification.simple-order-filters]], [[grp.cosets.index-two-normal]], [[grp.permutations.an-simple]], [[grp.sylow.elements-of-order-p]], [[grp.pgroups.order-p-squared]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Contradiction, in two cases.

Only one idea is given for each case. The second case is the move of [[grp.classification.eg-order-144]] with a different reason for the two Sylow $3$-subgroups to meet: there a congruence, here a count.

<!-- unit: kind=proof id=grp.classification.simple-up-to-200.proof-sieve-then-hand-cases of=grp.classification.simple-up-to-200 check=attacked -->
**Proof of the theorem on simple groups up to 200.**

*Idea.* Run the four tests over every order; they leave seven orders from $60$ to $200$, and each of the five that are not $60$ or $168$ falls to a count or to an argument of its own.

Let $G$ be a non-abelian simple group of order $n \le 200$. By [[grp.sylow.no-simple-below-60]], $n \ge 60$. By [[grp.classification.simple-order-filters]], $n$ passes the sieve. The table [[grp.classification.eg-sieve-table]], computed by the script, lists every $n \le 200$ that passes the sieve: $56, 60, 105, 120, 132, 144, 168, 180$. So $n$ is one of $60, 105, 120, 132, 144, 168, 180$.

*Order 105.* Here $105 = 3 \cdot 5 \cdot 7$. The values allowed for $n_7$ are the divisors of $15$ that are $1$ modulo $7$: $1$ and $15$; for $n_5$, the divisors of $21$ that are $1$ modulo $5$: $1$ and $21$. Part 3 of the theorem on filters gives $n_7 = 15$ and $n_5 = 21$. Distinct subgroups of prime order meet only in $e$ ([[grp.sylow.elements-of-order-p]]), so $G$ has $15 \cdot 6 = 90$ elements of order $7$ and $21 \cdot 4 = 84$ of order $5$: $174$ elements, more than $105$.

*Order 132.* Here $132 = 2^2 \cdot 3 \cdot 11$. The values allowed for $n_{11}$ are the divisors of $12$ that are $1$ modulo $11$: $1$ and $12$; so $n_{11} = 12$, giving $12 \cdot 10 = 120$ elements of order $11$. The values allowed for $n_3$ are the divisors of $44$ that are $1$ modulo $3$: $1$, $4$ and $22$. Part 3 excludes $1$ and part 5 excludes $4$, since $132$ does not divide $12$; so $n_3 = 22$, giving $44$ elements of order $3$. That is $164$ elements, more than $132$.

*Orders 120, 144 and 180.* No group of order $120$ is simple ([[grp.classification.no-simple-of-order-120]]), none of order $144$ ([[grp.classification.eg-order-144]]), and none of order $180$ ([[grp.classification.no-simple-of-order-180]]).

So $n = 60$ or $n = 168$. Both occur. $A_5$ is simple ([[grp.permutations.a5-simple]]) and has order $5!/2 = 60$. The group $\mathrm{SL}_2(\mathbb{F}_7)$ has order $(7^2 - 1)(7^2 - 7)/(7 - 1) = 336$, its centre is $\lbrace I, -I \rbrace$, and $\mathrm{PSL}_2(\mathbb{F}_7)$ is the quotient, of order $168$; it is simple by [[grp.linear.psl-simple]], quoted. $\blacksquare$

*Uses.* [[grp.sylow.no-simple-below-60]], [[grp.classification.simple-order-filters]], [[grp.classification.eg-sieve-table]], [[grp.sylow.elements-of-order-p]], [[grp.classification.no-simple-of-order-120]], [[grp.classification.eg-order-144]], [[grp.classification.no-simple-of-order-180]], [[grp.sylow.counting]], [[grp.permutations.a5-simple]], [[grp.zoo.psl2-f7]], [[grp.linear.psl-simple]] (quoted).
*Packaging.* Direct: a sieve, then the survivors one by one.

Only one idea is given for the theorem as a whole. Another arrangement sorts the orders into families first (orders $pq$, $p^2 q$, $pqr$, twice an odd number, $p^a m$ with $m < p$) and treats the rest by hand; it uses the same arguments in a different order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-sieve-table check=attacked,script -->
**Example (the sieve run up to 200).** Up to $200$ there are $139$ orders that are neither $1$, nor a prime ($46$ of them), nor a power of a prime other than a prime ($4, 8, 16, 32, 64, 128, 9, 27, 81, 25, 125, 49, 121, 169$, fourteen in all). The table sorts them by the first of the tests T2, T3, T4 that each one fails, applying the tests in that order.

| First test failed | Number | Orders |
|---|---|---|
| T2, twice an odd number | 49 | every order $4j + 2$ from $6$ to $198$ |
| T3, forced at some prime | 71 | 15, 20, 21, 28, 33, 35, 39, 40, 44, 45, 51, 52, 55, 57, 63, 65, 68, 69, 75, 76, 77, 84, 85, 87, 88, 91, 92, 93, 95, 99, 100, 104, 111, 115, 116, 117, 119, 123, 124, 129, 133, 135, 136, 140, 141, 143, 145, 147, 148, 152, 153, 155, 156, 159, 161, 164, 165, 171, 172, 175, 176, 177, 183, 184, 185, 187, 188, 189, 195, 196, 200 |
| T4, too large for every allowed $n_p!/2$ at some prime | 11 | 12, 24, 36, 48, 72, 80, 96, 108, 112, 160, 192 |
| none: passes the sieve | 8 | 56, 60, 105, 120, 132, 144, 168, 180 |

Of the four tests, T3 removes the most orders. For each survivor from $60$ on, the values $d > 1$ allowed for $n_p$ with $n$ dividing $d!/2$ are:

| $n$ | values left for each prime |
|---|---|
| 60 | $n_2$: 5, 15; $n_3$: 10; $n_5$: 6 |
| 105 | $n_3$: 7; $n_5$: 21; $n_7$: 15 |
| 120 | $n_2$: 15; $n_3$: 10, 40; $n_5$: 6 |
| 132 | $n_2$: 11, 33; $n_3$: 22; $n_{11}$: 12 |
| 144 | $n_2$: 9; $n_3$: 16 |
| 168 | $n_2$: 7, 21; $n_3$: 7, 28; $n_7$: 8 |
| 180 | $n_2$: 9, 15, 45; $n_3$: 10; $n_5$: 6, 36 |

For $A_5$ the actual values are $n_2 = 5$, $n_3 = 10$, $n_5 = 6$, one from each row of order $60$. The one survivor below $60$, order $56$, is removed by a count of elements in the Sylow cluster ([[grp.sylow.eg-order-56-both-ways]]).

<!-- unit: kind=example id=grp.classification.eg-order-144 check=attacked -->
**Example (order 144 in full).** No group of order $144 = 2^4 \cdot 3^2$ is simple.

Suppose $G$ is simple of order $144$; it is not abelian. The values allowed for $n_3$ are the divisors of $16$ that are $1$ modulo $3$: $1, 4, 16$. Part 3 of [[grp.classification.simple-order-filters]] excludes $1$, and part 5 excludes $4$, since $144$ does not divide $4!/2 = 12$. So $n_3 = 16$, and each Sylow $3$-subgroup has order $9$.

*Two Sylow $3$-subgroups meet in a subgroup of order 3.* Fix $P \in \mathrm{Syl}_3(G)$ and let $P$ act by conjugation on $\mathrm{Syl}_3(G)$. For $Q \in \mathrm{Syl}_3(G)$, the stabiliser of $Q$ in $P$ is $P \cap N_G(Q)$. This is a $3$-subgroup of $N_G(Q)$, in which $Q$ is a normal Sylow $3$-subgroup and so the only one; by [[grp.sylow.containment]] it lies in $Q$. So the stabiliser of $Q$ in $P$ is $P \cap Q$, and the orbit of $Q$ has $9/|P \cap Q|$ elements ([[grp.actions.orbit-stabiliser]]). The orbit of $P$ is $\lbrace P \rbrace$. If every $Q \ne P$ met $P$ only in $e$, every other orbit would have $9$ elements, and $16 = 1 + 9j$ for some integer $j$; but $15$ is not a multiple of $9$. So some $Q \ne P$ has $|P \cap Q| = 3$, the only order strictly between $1$ and $9$ that divides $9$.

*The normaliser of the intersection.* Let $D = P \cap Q$. Groups of order $9$ are abelian ([[grp.pgroups.order-p-squared]]), so $P$ and $Q$ both normalise $D$. Then $N = N_G(D)$ contains the set $PQ$, of $9 \cdot 9 / 3 = 27$ elements ([[grp.cosets.product-formula]]), and $|N|$ is a multiple of $9$ dividing $144$. The multiples of $9$ dividing $144$ are $9, 18, 36, 72, 144$, and those at least $27$ are $36, 72, 144$. As $D$ is not normal in $G$, $N \ne G$; so $[G : N]$ is $4$ or $2$, and part 4 of the theorem on filters would make $144$ divide $12$ or $1$. So $G$ is not simple.

The first step can be done by counting instead of by a congruence; that is [[x.grp.classification.simple-groups-up-to-200.03]].

<!-- unit: kind=example id=grp.classification.eg-order-168-sylow-numbers check=attacked -->
**Example (what simplicity forces at order 168).** Let $G$ be simple of order $168 = 2^3 \cdot 3 \cdot 7$; it is not abelian.

- The values allowed for $n_7$ are the divisors of $24$ that are $1$ modulo $7$: $1$ and $8$. So $n_7 = 8$. Distinct subgroups of order $7$ meet only in $e$ ([[grp.sylow.elements-of-order-p]]), so $G$ has $8 \cdot 6 = 48$ elements of order $7$, and the normaliser of a Sylow $7$-subgroup has index $8$ and order $21$.
- The values allowed for $n_3$ are the divisors of $56$ that are $1$ modulo $3$: $1, 4, 7, 28$. Part 3 of [[grp.classification.simple-order-filters]] excludes $1$ and part 5 excludes $4$ ($168$ does not divide $12$). So $n_3$ is $7$ or $28$.
- The values allowed for $n_2$ are the divisors of $21$, all odd: $1, 3, 7, 21$. Part 3 excludes $1$ and part 5 excludes $3$ ($168$ does not divide $3$). So $n_2$ is $7$ or $21$.

To compute in $\mathrm{PSL}_2(\mathbb{F}_7)$, let a matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ of $\mathrm{SL}_2(\mathbb{F}_7)$ act on the eight points $0, 1, \dots, 6, \infty$ of the projective line over $\mathbb{F}_7$ by $x \mapsto (ax + b)/(cx + d)$. A matrix that fixes $\infty$, $0$ and $1$ has $c = 0$, $b = 0$ and $a = d$, so it is scalar, and the scalar matrices of determinant $1$ are $\pm I$ since $a^2 = 1$ forces $a = \pm 1$ in $\mathbb{F}_7$; so the kernel of the action is the centre $\lbrace I, -I \rbrace$, and $\mathrm{PSL}_2(\mathbb{F}_7)$ is isomorphic to the group of permutations it induces. The maps $x \mapsto x + 1$, $x \mapsto 2x$ and $x \mapsto -1/x$ come from $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $\begin{pmatrix} 4 & 0 \\ 0 & 2 \end{pmatrix}$ and $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, each of determinant $1$ modulo $7$, and the script finds that they generate $168$ permutations, so they generate the whole image. In this group the script finds $n_7 = 8$, $n_3 = 28$ and $n_2 = 21$, and elements of orders $1, 2, 3, 4, 7$ in numbers $1, 21, 56, 42, 48$. The tests leave two values at the primes $3$ and $2$; [[x.grp.classification.simple-groups-up-to-200.10]] shows that $n_3 = 28$ in every simple group of order $168$. That $n_2 = 21$ in every such group is not proved here.

<!-- unit: kind=false-statement id=grp.classification.false-unforced-means-simple check=attacked,script -->
**False: "if the Sylow theorems allow $n_p > 1$ for every prime $p$ dividing $n$, there is a simple group of order $n$."**

*Why it is tempting.* A forced Sylow subgroup is the commonest reason for a group not to be simple, and the pair shows it at order $84$.

*Witness.* $n = 12$. The values allowed for $n_2$ are $1$ and $3$, and for $n_3$ are $1$ and $4$, so neither prime is forced. But no group of order $12$ is simple: each has a normal Sylow subgroup ([[grp.classification.order-12-normal-sylow]]). It is the smallest witness with $n > 1$: every $n$ with $1 < n < 12$ is a prime power or is forced at some prime. (For $n = 1$ the hypothesis holds vacuously, as no prime divides $1$, and the group of order $1$ is not simple by definition; that degenerate case is set aside.)

*Where the argument fails.* An allowed value is only a necessary condition. The action on the Sylow subgroups must also fit, which is test T4: by part 5 of [[grp.classification.simple-order-filters]], a non-abelian simple group of order $12$ with three Sylow $2$-subgroups would need $12$ to divide $3!/2 = 3$.

<!-- unit: kind=false-statement id=grp.classification.false-filters-suffice check=attacked,script -->
**False: "every order that passes the sieve is the order of a simple group."**

*Why it is tempting.* The four tests use every general reason met so far for a group not to be simple, and up to $200$ the sieve leaves only eight orders, two of which do carry simple groups.

*Witness.* $n = 56 = 2^3 \cdot 7$. It is not a prime power and not twice an odd number. The values allowed are $1, 8$ for $n_7$ and $1, 7$ for $n_2$, and $56$ divides both $8!/2 = 20160$ and $7!/2 = 2520$. So $56$ passes the sieve. But no group of order $56$ is simple ([[grp.sylow.eg-order-56-both-ways]]). It is the smallest witness: by the table [[grp.classification.eg-sieve-table]], $56$ is the smallest order that passes the sieve.

*Where the argument fails.* Each test looks at one prime at a time. The arguments that finish orders $56$, $105$ and $132$ count the elements that the Sylow subgroups for two primes would need and find too few elements, which no test about a single prime can see.

<!-- unit: kind=false-statement id=grp.classification.false-simple-order-divisible-by-5 check=attacked -->
**False: "the order of a non-abelian simple group is divisible by 5."**

*Why it is tempting.* The first example, $A_5$, has order $60$, and every alternating group $A_k$ with $k \ge 5$ is simple and has order divisible by $5$.

*Witness.* $\mathrm{PSL}_2(\mathbb{F}_7)$, simple of order $168 = 2^3 \cdot 3 \cdot 7$. By [[grp.classification.simple-up-to-200]] it is the smallest witness, since $60$ is the only smaller order of a non-abelian simple group.

*Where the argument fails.* The alternating groups have order divisible by $5$ because they contain $5$-cycles; nothing makes a simple group an alternating group. Among the orders from $60$ to $200$ that pass the sieve, $132$, $144$ and $168$ are not divisible by $5$; the sieve itself does not single out the prime $5$.

<!-- unit: kind=false-statement id=grp.classification.false-simple-order-not-prime-power check=attacked,script -->
**False: "the order of a simple group is never a power of a prime, nor twice an odd number" (the hypothesis "non-abelian" dropped from parts 1 and 2 of the theorem on filters).**

*Why it is tempting.* Parts 1 and 2 of [[grp.classification.simple-order-filters]] say exactly this for non-abelian simple groups, and the hypothesis is easy to forget.

*Witness.* $C_5$ is simple, since by Lagrange's theorem its only subgroups are $\lbrace e \rbrace$ and itself, and $5$ is a power of a prime. $C_2$ is simple and has order $2 = 2 \cdot 1$, twice an odd number.

*Where the argument fails.* In part 1 the conclusion $Z(G) = G$ contradicts nothing when $G$ is allowed to be abelian. In part 2 the subgroup of index $2$ found for $|G| = 2m$ is $\lbrace e \rbrace$ when $m = 1$.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the orders $88$, $126$, $140$, $156$, $175$ and $200$, list every prime $p$ dividing the order at which the only value allowed for $n_p$ is $1$.

<details>
<summary>Solution</summary>

**Answer.** $88$: $11$. $126$: $7$. $140$: $5$ and $7$. $156$: $13$. $175$: $5$ and $7$. $200$: $5$.

For each prime $p$, write $n = p^a m$ with $p \nmid m$ and list the divisors of $m$ that are $1$ modulo $p$.

- $88 = 2^3 \cdot 11$. For $p = 2$: the divisors of $11$ are $1$ and $11$, both odd, so both are allowed. For $p = 11$: the divisors of $8$ are $1, 2, 4, 8$, all less than $11$, so only $1$ is $1$ modulo $11$.
- $126 = 2 \cdot 3^2 \cdot 7$. For $p = 2$: every divisor of $63$ is allowed. For $p = 3$: the divisors of $14$ are $1, 2, 7, 14$, and $1$ and $7$ are $1$ modulo $3$. For $p = 7$: the divisors of $18$ are $1, 2, 3, 6, 9, 18$, congruent to $1, 2, 3, 6, 2, 4$ modulo $7$; only $1$.
- $140 = 2^2 \cdot 5 \cdot 7$. For $p = 2$: $1, 5, 7, 35$. For $p = 5$: the divisors of $28$ are $1, 2, 4, 7, 14, 28$, congruent to $1, 2, 4, 2, 4, 3$ modulo $5$; only $1$. For $p = 7$: the divisors of $20$ are $1, 2, 4, 5, 10, 20$, congruent to $1, 2, 4, 5, 3, 6$ modulo $7$; only $1$.
- $156 = 2^2 \cdot 3 \cdot 13$. For $p = 2$: $1, 3, 13, 39$. For $p = 3$: the divisors of $52$ are $1, 2, 4, 13, 26, 52$, and $1, 4, 13, 52$ are $1$ modulo $3$. For $p = 13$: every divisor of $12$ other than $1$ lies between $2$ and $12$, so is not $1$ modulo $13$; only $1$.
- $175 = 5^2 \cdot 7$. For $p = 5$: the divisors of $7$ are $1$ and $7$, and $7 \equiv 2$; only $1$. For $p = 7$: the divisors of $25$ are $1, 5, 25$, congruent to $1, 5, 4$ modulo $7$; only $1$.
- $200 = 2^3 \cdot 5^2$. For $p = 2$: $1, 5, 25$. For $p = 5$: the divisors of $8$ are $1, 2, 4, 8$, congruent to $1, 2, 4, 3$ modulo $5$; only $1$.

At each listed prime any group of that order has only one Sylow subgroup, which is normal ([[grp.sylow.normal-iff-unique]]); so, by part 3 of [[grp.classification.simple-order-filters]], no non-abelian group of these orders is simple. No abelian group of these orders is simple either, since an abelian simple group has prime order (the opening paragraph of this lesson, from [[grp.actions.cauchy]]) and none of the six orders is prime.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** The same list of divisors is test T3 of [[grp.classification.order-sieve]], run over all orders in [[grp.classification.eg-sieve-table]]; it is the whole of [[grp.sylow.forced-means-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.02 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 2.** Here is a proof that no group of order $56$ is simple. Exactly one step is wrong. Which, and why? Then repair the proof.

1. Let $G$ be simple of order $56 = 2^3 \cdot 7$.
2. The number $n_7$ divides $8$ and is $1$ modulo $7$, so it is $1$ or $8$; simplicity excludes $1$, so $n_7 = 8$.
3. Two distinct subgroups of order $7$ meet only in $e$, so $G$ has $8 \cdot 6 = 48$ elements of order $7$.
4. The number $n_2$ divides $7$ and is odd, so it is $1$ or $7$; simplicity excludes $1$, so $n_2 = 7$.
5. Two distinct Sylow $2$-subgroups meet only in $e$, since an element lying in both would lie in two different subgroups of the same order.
6. So the seven Sylow $2$-subgroups hold $7 \cdot 7 = 49$ elements other than $e$, none of order $7$.
7. With the $48$ elements of order $7$ and the identity, that makes $98 > 56$ elements, a contradiction.

<details>
<summary>Solution</summary>

**Answer.** Step 5.

Distinct subgroups of *prime* order meet only in $e$, because a common element other than $e$ generates each of them. Subgroups of order $8$ can share elements, and the reason given in step 5 proves nothing: an element may lie in many subgroups of the same order. A group of order $56$ shows it. In $D_{28}$, with a rotation $r$ of order $28$ and a reflection $s$, the Sylow $2$-subgroups are the seven subgroups $\langle r^7, r^i s \rangle$ for $i = 0, 1, \dots, 6$, each of order $8$, and any two of them meet in $\langle r^7 \rangle = \lbrace e, r^7, r^{14}, r^{21} \rbrace$, of order $4$.

*Repair.* Keep steps 1 to 4 and replace steps 5 to 7 by: the $56 - 48 = 8$ elements whose order is not $7$ include every element of every Sylow $2$-subgroup, since those have orders $1, 2, 4$ or $8$. A Sylow $2$-subgroup has $8$ elements, so it is exactly this set of $8$. Then there is only one Sylow $2$-subgroup, against step 4.

**Techniques.** [[tech.count-elements-until-no-room]].

**Where else.** The same count removes order $105$ and order $132$ in [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]] and drives [[grp.sylow.order-p2q.proof-count-elements]], and the case $n_5 = 36$ of [[grp.classification.no-simple-of-order-180.proof-sylow-3-intersection]], where the count is used to show that two Sylow $3$-subgroups, of order $9$, must meet in more than $e$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing step.

Let $G$ be simple of order $144 = 2^4 \cdot 3^2$. The four tests leave $n_3 = 16$ and $n_2 = 9$.

1. Suppose that every two distinct Sylow $3$-subgroups of $G$ meet only in $e$.
2. Each has $9$ elements, so the sixteen of them contain $16 \cdot 8 = 128$ elements other than $e$, each of order $3$ or $9$.
3. (missing)
4. So $G$ has exactly one Sylow $2$-subgroup, against $n_2 = 9$.
5. Hence two distinct Sylow $3$-subgroups of $G$ meet in a subgroup of order $3$.

<details>
<summary>Solution</summary>

**Step 3.** The remaining $144 - 128 = 16$ elements include the identity and every element whose order is a power of $2$, since such an element has order neither $3$ nor $9$. A Sylow $2$-subgroup has $16$ elements, all of order a power of $2$ by Lagrange's theorem, so it lies inside this set of $16$ and, having the same size, equals it. So every Sylow $2$-subgroup is this one set.

This is a second proof of the first step of [[grp.classification.eg-order-144]], which used a congruence modulo $9$ instead. The count needs that $n_2 > 1$, which holds in every simple group of this order by part 3 of [[grp.classification.simple-order-filters]]; the congruence needs nothing about $n_2$.

**Techniques.** [[tech.count-elements-until-no-room]].

**Where else.** The same count is the repair of [[x.grp.classification.simple-groups-up-to-200.02]] and the case $n_5 = 36$ of [[grp.classification.no-simple-of-order-180.proof-sylow-3-intersection]]; [[grp.sylow.no-room-for-a-second-sylow]] states the general form.

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.04 form=true-false marking=rule level=2 check=attacked -->
**Exercise 4.** True or false? Give a proof or a witness.

(a) A simple group that has a subgroup of index $5$ is isomorphic to $A_5$.
(b) Every non-abelian simple group of order at most $200$ has an element of order $4$.
(c) A simple group of order $168$ has no subgroup of index $2, 3, 4, 5$ or $6$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) $C_5$ is simple, since its order is prime, and its subgroup $\lbrace e \rbrace$ has index $5$. It is not isomorphic to $A_5$, which has $60$ elements.

(b) $A_5$ is simple of order $60$ and has no element of order $4$. An element of order $4$ in $S_5$ is a product of disjoint cycles whose lengths have least common multiple $4$ and add up to at most $5$, so it is a $4$-cycle (with one fixed point). A $4$-cycle is a product of three transpositions, so it is odd ([[grp.permutations.sign]]) and does not lie in $A_5$. The elements of $A_5$ have orders $1, 2, 3, 5$ only.

(c) Let $G$ be simple of order $168$. It is not abelian, since $168$ is not prime. If $H \le G$ had index $k$ with $2 \le k \le 6$, part 4 of [[grp.classification.simple-order-filters]] would make $168$ divide $k!/2$, which is $1, 3, 12, 60$ or $360$. None of these is a multiple of $168$: the first four are smaller, and $360 = 2 \cdot 168 + 24$. A proper subgroup of index $8$ does exist, the normaliser of a Sylow $7$-subgroup ([[grp.classification.eg-order-168-sylow-numbers]]).

**Techniques.** [[tech.search-the-small-groups-first]] (a); [[tech.compare-the-order-with-n-factorial]] (c). Part (b) uses none from the registry: it reads off the cycle types of $A_5$.

**Where else.** Testing a statement on the cyclic groups of prime order first also refutes [[grp.classification.false-simple-order-not-prime-power]]; comparing $|G|$ with $k!/2$ removes orders $144$ and $180$ in [[grp.classification.eg-order-144]] and [[grp.classification.no-simple-of-order-180]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be a non-abelian simple group. Prove that $G$ has no subgroup of index $2$, $3$ or $4$, and that if $G$ has a subgroup of index $5$ then $G \cong A_5$.

<details>
<summary>Solution</summary>

Let $H \le G$ have index $k$ with $2 \le k \le 5$. By part 4 of [[grp.classification.simple-order-filters]], obtained by letting $G$ act on the left cosets of $H$, $G$ is isomorphic to a subgroup $G'$ of $A_k$, and so $|G| \le |A_k| = k!/2$.

For $k = 2, 3, 4$ this gives $|G| \le 1, 3, 12$. But there is no non-abelian simple group of order less than $60$ ([[grp.sylow.no-simple-below-60]]). So no such $H$ exists.

For $k = 5$: $|G| \ge 60$ by the same theorem, and $|G| = |G'| \le |A_5| = 60$. So $|G'| = 60 = |A_5|$, hence $G' = A_5$ and $G \cong A_5$.

The hypothesis that $G$ is not abelian is needed: $C_5$ has a subgroup of index $5$ ([[x.grp.classification.simple-groups-up-to-200.04]]).

**Techniques.** [[tech.act-on-cosets]], [[tech.identify-by-a-faithful-action-and-order]].

**Where else.** The same identification by a faithful action and a comparison of orders shows that a simple group of order $60$ is $A_5$ once a subgroup of index $5$ is found ([[grp.sylow.simple-of-order-60]]), and that a subgroup of order $12$ of $S_4$ is $A_4$ ([[grp.classification.s4-index-two-is-a4]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** The lines below, put in the right order, prove that no group of order $280$ is simple. Two of the lines do not belong: they are false. Give the order of the seven lines that belong, and say why each of the other two is false.

- **A.** Two distinct subgroups of prime order meet only in $e$, so these give $8 \cdot 6 = 48$ elements of order $7$ and $56 \cdot 4 = 224$ elements of order $5$.
- **B.** The number of Sylow $2$-subgroups is $1$, since $35$ has no divisor other than $1$ that is congruent to $1$ modulo $2$.
- **C.** The number of Sylow $7$-subgroups divides $40$ and is $1$ modulo $7$, so it is $1$ or $8$; it is not $1$, so it is $8$.
- **D.** So $G$ has only one Sylow $2$-subgroup; it is normal and of order $8$, against simplicity.
- **E.** Suppose $G$ is simple of order $280 = 2^3 \cdot 5 \cdot 7$; it is not abelian, since $280$ is not prime.
- **F.** That leaves $280 - 48 - 224 = 8$ elements whose order is neither $5$ nor $7$.
- **H.** Since $280$ does not divide $8!/2$, the action on the Sylow $7$-subgroups has a kernel other than $\lbrace e \rbrace$.
- **J.** A Sylow $2$-subgroup has $8$ elements, none of order $5$ or $7$, so it consists of exactly those $8$ elements.
- **L.** In the same way the number of Sylow $5$-subgroups divides $56$ and is $1$ modulo $5$, so it is $1$ or $56$; it is not $1$, so it is $56$.

<details>
<summary>Solution</summary>

**Answer.** E, C, L, A, F, J, D. Lines B and H do not belong.

E sets up the contradiction and must come first. L says "in the same way", so it follows the line it copies, C. A uses the numbers $8$ and $56$ from C and L. F subtracts the counts of A. J uses the $8$ elements of F, and D draws the conclusion from J. So the order is forced.

B is false: every divisor of $35$ is odd, so $5$, $7$ and $35$ are all congruent to $1$ modulo $2$, and the Sylow theorems allow $n_2 \in \lbrace 1, 5, 7, 35 \rbrace$. The proof shows $n_2 = 1$ only at the end, by counting. H is false: $8!/2 = 20160 = 72 \cdot 280$, so $280$ does divide $8!/2$, and the action on the eight Sylow $7$-subgroups could be faithful as far as orders go.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]].

**Where else.** The same two moves remove orders $105$ and $132$ in [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]], and order $30$ in [[grp.classification.order-30.proof-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $G = A_5 \times C_3$, of order $180$.

(a) Find $n_2(G)$, $n_3(G)$ and $n_5(G)$.
(b) Let $G$ act by conjugation on its Sylow $5$-subgroups. Find the order of the kernel of this action.

<details>
<summary>Solution</summary>

**Answer.** (a) $n_2 = 5$, $n_3 = 10$, $n_5 = 6$. (b) $3$.

First, $A_5$ itself. Its elements of order $5$ are the $5!/5 = 24$ five-cycles, and each subgroup of order $5$ holds four of them, so $n_5(A_5) = 6$. Its elements of order $3$ are the $\binom{5}{3} \cdot 2 = 20$ three-cycles, two in each subgroup of order $3$, so $n_3(A_5) = 10$. A Sylow $2$-subgroup has order $4$. For each point $i$ of $\lbrace 1, \dots, 5 \rbrace$, the three products of two disjoint transpositions that fix $i$, together with $e$, form a subgroup $V_i$ of order $4$; these five subgroups are different, as $V_i$ moves every point but $i$. Every Sylow $2$-subgroup is conjugate to $V_5$ ([[grp.sylow.conjugacy]]), and $g V_5 g^{-1}$ consists of permutations fixing $g(5)$, so it is $V_{g(5)}$. So the Sylow $2$-subgroups are exactly $V_1, \dots, V_5$, and $n_2(A_5) = 5$. Write $C_3 = \langle c \rangle$.

(a) If $(a, c^i)$ has order $5$ or a power of $2$, then the order of $c^i$ divides both that order and $3$, so $c^i = e$. So the Sylow $5$-subgroups of $G$ are the subgroups $P \times \lbrace e \rbrace$ with $P \in \mathrm{Syl}_5(A_5)$, and $n_5(G) = 6$; likewise $n_2(G) = 5$. For $p = 3$, a Sylow $3$-subgroup $S$ of $G$ has order $9$. The subgroup $Z = \lbrace e \rbrace \times C_3$ is central, so $SZ$ is a subgroup of order $|S||Z|/|S \cap Z|$, a power of $3$ containing $S$; by maximality $SZ = S$, so $Z \le S$. The projection of $G$ onto $C_3$ maps $S$ onto $C_3$, since already $Z \le S$ maps onto it; its kernel on $S$ is $S \cap (A_5 \times \lbrace e \rbrace)$, which therefore has order $9/3 = 3$. So $S \cap (A_5 \times \lbrace e \rbrace) = P \times \lbrace e \rbrace$ with $P$ of order $3$ in $A_5$, and $S = (P \times \lbrace e \rbrace) Z = P \times C_3$, both sides having $9$ elements. Different $P$ give different $S$, so $n_3(G) = n_3(A_5) = 10$.

(b) The element $(a, c^i)$ conjugates $P \times \lbrace e \rbrace$ to $aPa^{-1} \times \lbrace e \rbrace$, since $(e, c^i)$ is central in $G$. So the kernel is $K_0 \times C_3$, where $K_0$ is the kernel of $A_5$ acting by conjugation on its six Sylow $5$-subgroups. $K_0$ is normal in $A_5$, and it is not $A_5$ because the Sylow $5$-subgroups are conjugate and there are six of them. As $A_5$ is simple ([[grp.permutations.a5-simple]]), $K_0 = \lbrace e \rbrace$, and the kernel is $\lbrace e \rbrace \times C_3$, of order $3$.

So the step "$G$ embeds in $A_6$" in the proof for order $180$ fails for this group. The action on its six Sylow $5$-subgroups has kernel $\lbrace e \rbrace \times C_3$, so its image is isomorphic to $G/(\lbrace e \rbrace \times C_3) \cong A_5$ ([[grp.homs.first-isomorphism]]). That image lies in $A_6$: its intersection with $A_6$ has index $1$ or $2$ in it, and a subgroup of index $2$ would be normal ([[grp.cosets.index-two-normal]]), which the simplicity of $A_5$ forbids. So the image is a subgroup of $A_6$ of order $60$, of index $6$, not $2$.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** A homomorphism out of a simple group is injective or trivial in part 4 of [[grp.classification.simple-order-filters.proof-from-earlier-results]] and in [[grp.classification.no-simple-of-order-120.proof-index-three-in-a6]], where it is applied to $A_6$.

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.08 form=true-false marking=rule level=2 check=attacked -->
**Exercise 8.** True or false? Every group of order $105$ has a normal Sylow $7$-subgroup. Give a proof or a witness.

<details>
<summary>Solution</summary>

**Answer.** True.

Let $|G| = 105 = 3 \cdot 5 \cdot 7$. The values allowed for $n_7$ are $1$ and $15$, and for $n_5$ are $1$ and $21$; neither prime is forced. If $n_7 = 15$ and $n_5 = 21$, then $G$ has $15 \cdot 6 = 90$ elements of order $7$ and $21 \cdot 4 = 84$ of order $5$, distinct subgroups of prime order meeting only in $e$; that is more than $105$. So $n_7 = 1$ or $n_5 = 1$.

If $n_7 = 1$ we are done. Suppose $n_5 = 1$, and let $P_5$ be the normal Sylow $5$-subgroup. The quotient $G/P_5$ has order $21$, and $21$ is forced at $7$ (the divisors of $3$ are $1$ and $3$, and $3 \not\equiv 1 \pmod 7$), so $G/P_5$ has a normal subgroup of order $7$. Its preimage $H$ in $G$ is a normal subgroup of order $35$ ([[grp.homs.correspondence]]). A group of order $35$ is cyclic, since $5$ does not divide $7 - 1$ ([[grp.sylow.order-pq]]). A cyclic group has exactly one subgroup of each order dividing its own, so $H$ has exactly one subgroup $P_7$ of order $7$; it is characteristic in $H$, hence normal in $G$ ([[grp.homs.characteristic-subgroup]]). It is a Sylow $7$-subgroup of $G$. So in either case the Sylow $7$-subgroup is normal.

For example, $C_{105}$ and $C_5 \times (C_7 \rtimes C_3)$, with $C_3$ acting faithfully on $C_7$ (as the maps $x \mapsto 2^j x$ act on the translations $x \mapsto x + b$ of $\mathbb{F}_7$), both have a normal Sylow $7$-subgroup, as they must.

**Techniques.** [[tech.count-elements-until-no-room]], [[tech.lift-from-a-quotient]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** The count is the one that removes order $105$ in [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]]; passing through the quotient and a characteristic subgroup is how [[grp.sylow.order-pqr.proof-normal-complement]] and [[grp.classification.order-30]] find their normal subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.09 form=true-false marking=rule level=3 check=attacked -->
**Exercise 9.** True or false? A group of order $60$ with more than one Sylow $5$-subgroup is simple. Give a proof or a witness.

<details>
<summary>Solution</summary>

**Answer.** True.

Let $|G| = 60$ with $n_5 > 1$. The values allowed for $n_5$ are $1$ and $6$, so $n_5 = 6$, and $G$ has $6 \cdot 4 = 24$ elements of order $5$. Suppose $N$ is a normal subgroup with $\lbrace e \rbrace \ne N \ne G$.

*Case 1: $5$ divides $|N|$.* Then $N$ has a subgroup of order $5$ ([[grp.actions.cauchy]]), which is a Sylow $5$-subgroup $P$ of $G$. Every conjugate $g P g^{-1}$ lies in $g N g^{-1} = N$, and the six Sylow $5$-subgroups are conjugate, so all of them, and all $24$ elements of order $5$, lie in $N$. So $|N| \ge 25$, and $|N|$ divides $60$ and is less than $60$: $|N| = 30$. By [[grp.classification.order-30]] the group $N$ has a cyclic subgroup $K$ of order $15$, and by part 2 of [[grp.classification.twice-odd-index-two]] $K$ is the set of elements of odd order of $N$. Then $K$ contains all $24$ elements of order $5$, but $|K| = 15$. This is impossible.

*Case 2: $5$ does not divide $|N|$.* Then $|N| \in \lbrace 2, 3, 4, 6, 12 \rbrace$. If $|N| = 12$, then $N$ has a normal Sylow subgroup $M$ of order $3$ or $4$ ([[grp.classification.order-12-normal-sylow]]); it is the only subgroup of its order in $N$, so it is characteristic in $N$ and normal in $G$ ([[grp.homs.characteristic-subgroup]]). Replacing $N$ by $M$, we may assume $|N| \in \lbrace 2, 3, 4, 6 \rbrace$. Then $G/N$ has order $30$, $20$, $15$ or $10$, and in each case it has a normal subgroup of order $5$: orders $20$, $15$ and $10$ are forced at $5$ (the divisors of $4$, $3$ and $2$ that are $1$ modulo $5$ are only $1$), and a group of order $30$ has a normal cyclic subgroup of order $15$ whose one subgroup of order $5$ is characteristic in it, hence normal ([[grp.classification.order-30]]). The preimage $Q$ of that subgroup is normal in $G$ ([[grp.homs.correspondence]]), of order $5|N|$, which is $10$, $15$, $20$ or $30$. So $Q$ is a normal subgroup of order divisible by $5$, other than $\lbrace e \rbrace$ and $G$, and Case 1 applied to $Q$ gives a contradiction.

So $G$ has no such $N$ and is simple. This gives another proof that $A_5$, which has six Sylow $5$-subgroups, is simple.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** The Sylow cluster plans the same statement as [[grp.sylow.order-60-several-sylow-5]]. Lifting a normal Sylow subgroup from a quotient is also the second case of [[x.grp.classification.simple-groups-up-to-200.08]]; passing through a characteristic subgroup gives the normal Sylow subgroups of [[grp.classification.order-30]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Let $G$ be a simple group of order $168$. Prove that $G$ has exactly $28$ subgroups of order $3$.

<details>
<summary>Solution</summary>

By [[grp.classification.eg-order-168-sylow-numbers]], $n_7 = 8$ and the normaliser of each Sylow $7$-subgroup has order $21$. Let $\Omega = \mathrm{Syl}_7(G)$, a set of $8$ subgroups, on which $G$ acts by conjugation. The kernel of the action is normal; it is not $G$, since the action is transitive on $8$ points ([[grp.sylow.conjugacy]]); so, $G$ being simple, the action is faithful.

*Step 1: a Sylow $7$-subgroup fixes only itself.* Let $P, Q \in \Omega$ with $P \le N_G(Q)$. The group $N_G(Q)$ has order $21$, and $21$ is forced at $7$, so $Q$ is its only subgroup of order $7$ and $P = Q$. So $P$ fixes the point $P$ and no other. The other $7$ points fall into orbits of $P$ of size $1$ or $7$, none of size $1$; so they form a single orbit. Hence $N_G(P)$, which contains $P$, is transitive on $\Omega \setminus \lbrace P \rbrace$, and the stabiliser in $N_G(P)$ of each $Q \ne P$ has order $21/7 = 3$ ([[grp.actions.orbit-stabiliser]]).

*Step 2: each subgroup of order 3 of $N_G(P)$ fixes exactly two points.* The subgroups of order $3$ of $N_G(P)$ are its Sylow $3$-subgroups; they are conjugate in $N_G(P)$, and there are $1$ or $7$ of them. Count the pairs $(X, Q)$ with $X \le N_G(P)$ of order $3$, $Q \in \Omega \setminus \lbrace P \rbrace$, and $X$ fixing $Q$. Each $Q$ is fixed by exactly one such $X$, its stabiliser in $N_G(P)$, since any $X$ fixing $Q$ lies in that stabiliser and has the same order. So there are $7$ pairs. Conjugate subgroups $X$ and $hXh^{-1}$, with $h \in N_G(P)$, fix equally many points of $\Omega \setminus \lbrace P \rbrace$, because $h$ carries the points fixed by $X$ to those fixed by $hXh^{-1}$. So each $X$ fixes the same number $f$ of these points, and $7 = f \cdot n_3(N_G(P))$. If $n_3(N_G(P)) = 1$ then $f = 7$, and $X$ fixes all eight points, against faithfulness. So $n_3(N_G(P)) = 7$ and $f = 1$: each subgroup of order $3$ of $N_G(P)$ fixes $P$ and exactly one other point.

*Step 3: every subgroup of order 3 of $G$ lies in exactly two of the normalisers.* Let $X \le G$ have order $3$. It acts on the $8$ points of $\Omega$, and the number of points it fixes is congruent to $8$ modulo $3$ ([[grp.actions.fixed-point-congruence]]), so it fixes at least $2$ points. If $X$ fixes $P$ then $X \le N_G(P)$, and by Step 2 $X$ fixes exactly two points.

*Step 4: count.* Count the pairs $(X, P)$ with $X$ of order $3$, $P \in \Omega$ and $X \le N_G(P)$. By $P$: each of the $8$ normalisers has $7$ subgroups of order $3$, which gives $56$. By $X$: each subgroup of order $3$ of $G$ lies in exactly $2$ of the normalisers. So the number of subgroups of order $3$ is $56/2 = 28$.

In $\mathrm{PSL}_2(\mathbb{F}_7)$ the script finds $28$ subgroups of order $3$, each normalising exactly two of the eight Sylow $7$-subgroups.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.list-the-possible-kernels]], [[tech.count-fixed-points-mod-p]], [[tech.count-two-ways]].

**Where else.** Counting pairs of subgroups in two ways also decides $n_3$ at order $240$ in [[x.grp.classification.simple-groups-up-to-200.12]]; the fixed points of a $p$-group modulo $p$ give the Sylow congruence itself ([[grp.sylow.counting]]) and the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.11 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 11.** (a) Find a group of order $168$ that is not simple but has eight Sylow $7$-subgroups. (b) Find one that, in addition, has $28$ Sylow $3$-subgroups.

<details>
<summary>Solution</summary>

**Answer.** (a) $F \times C_3$, where $F$ is the group of maps $x \mapsto ax + b$ of $\mathbb{F}_8$ with $a \ne 0$. (b) The group $\Gamma$ of maps $x \mapsto a\,\sigma^i(x) + b$ of $\mathbb{F}_8$, with $a \ne 0$, $b \in \mathbb{F}_8$, $i \in \lbrace 0, 1, 2 \rbrace$ and $\sigma(x) = x^2$.

(a) The maps $x \mapsto ax + b$ of the field $\mathbb{F}_8$ with $a \ne 0$ form a group $F$ under composition, of order $7 \cdot 8 = 56$. For each $c \in \mathbb{F}_8$, the maps $x \mapsto a(x - c) + c$ form a subgroup isomorphic to the multiplicative group $\mathbb{F}_8^{\times}$, which has order $7$. A map in it with $a \ne 1$ fixes only $c$, since $a(x - c) + c = x$ means $(a - 1)(x - c) = 0$. So these are eight different subgroups of order $7$, and as $n_7(F)$ divides $8$, $n_7(F) = 8$. The translations $x \mapsto x + b$ form the kernel of the homomorphism sending $x \mapsto ax + b$ to $a$, so they are a normal subgroup of order $8$. In $F \times C_3$ an element of order $7$ has trivial second component, so the Sylow $7$-subgroups are the eight subgroups $P \times \lbrace e \rbrace$, and the translations times $\lbrace e \rbrace$ form a normal subgroup of order $8$. So $F \times C_3$ has order $168$, eight Sylow $7$-subgroups, and is not simple.

(b) The map $\sigma(x) = x^2$ is an automorphism of the field $\mathbb{F}_8$, of order $3$: $\sigma^3(x) = x^8 = x$, and $\sigma$ is not the identity since $x^2 \ne x$ for $x \notin \lbrace 0, 1 \rbrace$. Because $\sigma$ respects sums and products, the composite of two maps of the form $x \mapsto a\,\sigma^i(x) + b$ is again of that form, and so is the inverse; so $\Gamma$ is a group. Its elements are all different: a map $g$ in $\Gamma$ gives back $b = g(0)$, then $a = g(1) - b$, then $\sigma^i(x) = (g(x) - b)/a$. So $|\Gamma| = 7 \cdot 8 \cdot 3 = 168$.

The translations are still normal: conjugating $x \mapsto x + c$ by $g(x) = a\,\sigma^i(x) + b$ gives $x \mapsto x + a\,\sigma^i(c)$. So $\Gamma$ is not simple. The eight subgroups of order $7$ found in (a) lie in $\Gamma$, and $n_7(\Gamma)$ divides $24$ and is $1$ modulo $7$, so it is $8$.

For $n_3$: a Sylow $3$-subgroup has order $3$, and $\langle \sigma \rangle$ is one. An element $g(x) = a\,\sigma^i(x) + b$ commutes with $\sigma$ exactly when $a\,\sigma^{i+1}(x) + b = a^2 \sigma^{i+1}(x) + b^2$ for all $x$; putting $x = 0$ gives $b = b^2$, and then $x = 1$ gives $a = a^2$. So $a = 1$ and $b \in \lbrace 0, 1 \rbrace$, and the centraliser of $\langle \sigma \rangle$ has $2 \cdot 3 = 6$ elements. The quotient $N_\Gamma(\langle \sigma \rangle) / C_\Gamma(\langle \sigma \rangle)$ embeds in the automorphism group of a group of order $3$, of order $2$ ([[grp.homs.n-over-c]]). If some $g$ conjugated $\sigma$ to $\sigma^2$, then $g \circ \sigma = \sigma^2 \circ g$, that is $a\,\sigma^{i+1}(x) + b = a^4 \sigma^{i+2}(x) + b^4$ for all $x$; putting $x = 0$ and then $x = 1$ gives $b = b^4$ and $a = a^4$, so $a^3 = 1$ and $a = 1$, as the order of $a$ divides $7$; then $\sigma^{i+1} = \sigma^{i+2}$, so $\sigma$ would be the identity. So the normaliser of $\langle \sigma \rangle$ is its centraliser, of order $6$, and $n_3(\Gamma) = 168/6 = 28$.

So $\Gamma$ has the same numbers of Sylow $7$- and Sylow $3$-subgroups as $\mathrm{PSL}_2(\mathbb{F}_7)$, and is not simple: it has $n_2 = 1$, against $21$. The Sylow numbers at two primes do not decide simplicity. In (a) the group $F \times C_3$ has $n_3 = 1$, since its subgroup $\lbrace e \rbrace \times C_3$ is central of order $3$ and so lies in every Sylow $3$-subgroup.

**Techniques.** [[tech.realise-inside-a-concrete-group]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** Affine maps of a finite field also model the groups of order $pq$ ([[grp.sylow.affine-group-of-order-pq]]) and the group of order $20$ ([[grp.classification.f4p]]); the number of conjugates of a subgroup as the index of its normaliser is also used in part 5 of [[grp.classification.simple-order-filters]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.simple-groups-up-to-200.12 form=explore marking=judged level=4 check=attacked -->
**Exercise 12.** Is there a non-abelian simple group whose order lies between $201$ and $260$? (a) For most orders in this range a few lines of arithmetic show that no group of that order is simple. Find the orders that resist such quick arguments, and say which arguments you used. (b) For each order left, decide whether a simple group of that order exists, or say what would be needed to decide.

<details>
<summary>Solution</summary>

**(a)** With sixty orders to try, the efficient course is to run cheap general tests over all of them and keep the hard arguments for what survives. The natural tests are the four of [[grp.classification.order-sieve]], which [[grp.classification.simple-order-filters]] shows every order of a non-abelian simple group passes. Only $240$ and $252$ pass them. A reader who used fewer tests has more orders left, each removable by one of the four. Counting the elements of order $p$ in the Sylow $p$-subgroups of prime order removes neither survivor: at $240$ the elements of orders $3$ and $5$ number at most $40 \cdot 2 + 16 \cdot 4 = 144$, and at $252$ the $36 \cdot 6 = 216$ elements of order $7$ leave $36$ others, room for a Sylow $3$-subgroup and a Sylow $2$-subgroup, which together have at most $9 + 4 - 1 = 12$ elements. (The script runs the tests; by hand, most orders fail T2 or T3 at once.) For $240 = 2^4 \cdot 3 \cdot 5$ the values left are $15$ for $n_2$; $10, 16, 40$ for $n_3$; $16$ for $n_5$. For $252 = 2^2 \cdot 3^2 \cdot 7$ they are $7, 9, 21, 63$ for $n_2$; $7, 28$ for $n_3$; $36$ for $n_7$.

**(b)** Neither order carries a simple group. Suppose $G$ is simple of the order in question.

*Order 240.* Here $n_5 = 16$, so $N_G(P)$ has order $240/16 = 15$ for each Sylow $5$-subgroup $P$, and a group of order $15$ is cyclic ([[grp.sylow.order-pq]]). An element $g$ of order $15$ generates a cyclic group with exactly one subgroup $P$ of order $5$; $\langle g \rangle$ centralises $P$, so $\langle g \rangle \le N_G(P)$, and by orders $\langle g \rangle = N_G(P)$. So the cyclic subgroups of order $15$ are exactly the normalisers of the Sylow $5$-subgroups. These sixteen normalisers are different: each is cyclic of order $15$ and so has exactly one subgroup of order $5$, which is the $P$ it normalises. A cyclic group of order $15$ has $8$ generators, the powers $g^j$ with $j$ prime to $15$, and two different cyclic subgroups share no generator; so $G$ has $16 \cdot 8 = 128$ elements of order $15$, besides $16 \cdot 4 = 64$ of order $5$.

Now count the pairs $(X, P)$ with $X$ of order $3$, $P$ a Sylow $5$-subgroup and $X \le N_G(P)$. Each cyclic $N_G(P)$ has one subgroup of order $3$, so there are $16$ pairs. The subgroups of order $3$ are the Sylow $3$-subgroups, all conjugate, and conjugating by $g$ carries the pairs containing $X$ to the pairs containing $gXg^{-1}$; so each lies in the same number $f$ of pairs, and $n_3 \cdot f = 16$. Of $10, 16, 40$ only $16$ divides $16$, so $n_3 = 16$ and $G$ has $32$ elements of order $3$. Then $64 + 128 + 32 = 224$ elements have order $3$, $5$ or $15$, and the other $16$ include every element of every Sylow $2$-subgroup, which has $16$ elements. So there is one Sylow $2$-subgroup, which is normal: a contradiction.

*Order 252.* Here $n_7 = 36$, so $G$ has $36 \cdot 6 = 216$ elements of order $7$, and the set $Y$ of elements of other orders has $36$ elements, the identity included. Each Sylow $3$-subgroup has order $9$ and $n_3 \ge 7$. If every two met only in $e$, they would hold at least $7 \cdot 8 = 56$ elements other than $e$, all in $Y$, which has only $35$. So two of them, $P \ne Q$, meet in $D$ of order $3$. As at order $144$, $P$ and $Q$ are abelian and normalise $D$, so $N = N_G(D)$ has at least $27$ elements and order a multiple of $9$ dividing $252$: $36$, $63$, $126$ or $252$. It is not $252$, since $D$ is not normal. Indices $4$ and $2$ are excluded because $252$ divides neither $12$ nor $1$. So $|N| = 36$. Then $7$ does not divide $|N|$, so $N$ has no element of order $7$ and $N \subseteq Y$; both have $36$ elements, so $N = Y$. But $Y$ is a union of conjugacy classes, since conjugation preserves orders; so $N$ is a normal subgroup of order $36$, a contradiction.

*What else a reader might find.* The two arguments are the two moves of the lesson: at $240$ a count of elements, made possible by counting pairs; at $252$ the normaliser of a Sylow intersection, finished by a count of elements. Running the tests further, the orders from $261$ to $360$ that pass are $264$, $280$, $288$, $315$, $336$, $351$ and $360$. Among them, $280$ is the order of [[x.grp.classification.simple-groups-up-to-200.06]], removed there by a count of elements, and $360$ carries the simple group $A_6$. It is a known fact, not proved here, that the orders of non-abelian simple groups below $1000$ are $60$, $168$, $360$, $504$ and $660$.

**Techniques.** [[tech.sieve-the-orders]], [[tech.count-two-ways]], [[tech.count-elements-until-no-room]], [[tech.normalise-a-sylow-intersection]].

**Where else.** The sieve is the first half of [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]]; the normaliser of a Sylow intersection removes orders $144$ and $180$ ([[grp.classification.eg-order-144]], [[grp.classification.no-simple-of-order-180]]).

</details>

## Techniques in this lesson

**[[tech.sieve-the-orders]]: run the cheap general tests over every order, and treat by hand only what survives.** Used in [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]], produced by the table [[grp.classification.eg-sieve-table]], and in Exercise 12. Where else: [[grp.sylow.no-simple-below-60]] and [[grp.sylow.eg-table-below-60]], for the orders below $60$. This technique is proposed, not yet in the registry.

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are 1 modulo p.** Used in the pair, in test T3, at every order treated by hand (105, 120, 132, 144, 168, 180) and in Exercises 1, 6, 8, 9 and 12. Where else: [[grp.sylow.forced-means-normal]]; [[grp.classification.order-30]].

**[[tech.count-elements-until-no-room]]: count the elements that many Sylow subgroups must hold.** Used at orders $105$ and $132$ in the proof of the main theorem, in the case $n_5 = 36$ at order $180$, and in Exercises 2, 3, 6, 8 and 12. Where else: [[grp.sylow.order-p2q.proof-count-elements]]; [[grp.classification.order-12-normal-sylow]].

**[[tech.compare-the-order-with-n-factorial]]: a homomorphism to a symmetric group that is too small has a kernel.** Used in the pair (order $72$), in parts 4 and 5 of the theorem on filters (as test T4), in Proof A on order $120$ (applied to $A_6$), at orders $144$ and $180$ (index of $N_G(D)$) and in Exercise 4(c). Where else: [[grp.sylow.sylow-count-factorial]]; [[grp.actions.n-factorial]].

**[[tech.normalise-a-sylow-intersection]]: take two Sylow subgroups that meet, and look at the normaliser of the intersection.** Used in [[grp.classification.eg-order-144]], in the proof for order $180$ and at order $252$ in Exercise 12. Where else: [[grp.sylow.sylow-intersection-normaliser]]; [[grp.sylow.simple-of-order-60]], where one proof finds a subgroup of index $5$ in this way.

**[[tech.act-by-conjugation-on-subgroups]]: the number of conjugates is the index of the normaliser.** Used in the pair, in part 5 of the theorem on filters, and in Exercises 10 and 11. Where else: [[grp.sylow.counting]]; [[grp.actions.orbit-stabiliser]].

**[[tech.act-on-cosets]]: act on the cosets of a subgroup to get a homomorphism to $S_k$.** Used in part 4 of the theorem on filters, in both proofs on order $120$ (with $A_6$ acting on the cosets of $G'$), and in Exercise 5. Where else: [[grp.actions.n-factorial]]; [[grp.classification.twist-up-to-generator-change.proof-act-on-cosets-of-b]].

**[[tech.list-the-possible-kernels]]: a homomorphism out of a simple group is injective or trivial.** Used in part 4 of the theorem on filters, in Proof A on order $120$ (for $A_6$), and in Exercises 7 and 10. Where else: [[grp.permutations.an-simple]]; [[grp.sylow.simple-of-order-60]].

**[[tech.orbit-sizes-divide-the-order]]: the set is a sum of orbit sizes, each dividing the order.** Used in the first step of [[grp.classification.eg-order-144]], where sixteen Sylow $3$-subgroups would be $1$ plus orbits of size $9$. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.sylow.counting]].

**[[tech.count-two-ways]]: count one set of pairs in two ways.** Used in Exercise 10 (pairs of a subgroup of order $3$ and a Sylow $7$-subgroup it normalises) and in Exercise 12 at order $240$. Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group fixes as many points as the whole set has, modulo $p$.** Used in Step 3 of Exercise 10. Where else: [[grp.sylow.counting]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup defined without choices inside a normal subgroup is normal.** Used in Exercises 8 and 9. Where else: [[grp.classification.order-30]]; [[grp.sylow.order-pqr]].

**[[tech.lift-from-a-quotient]]: find a subgroup of $G/N$ and take its preimage.** Used in Exercises 8 and 9. Where else: [[grp.sylow.normal-sylow-index]]; [[grp.homs.correspondence]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed in $S_n$ or $A_n$ and compare orders.** Used in Exercise 5 to name a simple group with a subgroup of index $5$ as $A_5$. Where else: [[grp.sylow.simple-of-order-60]]; [[grp.classification.s4-index-two-is-a4]].

**[[tech.realise-inside-a-concrete-group]]: model a group by affine maps of a field.** Used in Exercise 11. Where else: [[grp.sylow.affine-group-of-order-pq]]; [[grp.classification.eg-affine-model]].

**[[tech.search-the-small-groups-first]]: test a statement on the small standard groups.** Used in Exercise 4(a), where $C_5$ refutes it, and in [[grp.classification.false-simple-order-not-prime-power]]. Where else: [[grp.zoo.counterexamples]].

Exercise 4(b) uses none of these: it reads off the cycle types of $A_5$. Proof B on order $120$ turns on a move not in the registry, that an element whose order has only prime factors larger than $k$ fixes each of $k$ points it permutes; it is used only there and in the remark on index $2$ at order $180$, so it is not proposed as a technique.

## Connections

- **What the lesson uses.** The Sylow theorems for every count ([[grp.sylow.counting]], [[grp.sylow.conjugacy]]); the action on cosets and its kernel ([[grp.actions.n-factorial]]), sharpened by the sign to land in $A_k$; the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]); the theorem on order twice an odd number from this cluster ([[grp.classification.twice-odd-index-two]]); and, for orders $120$ and $180$, the simplicity of $A_6$ ([[grp.permutations.an-simple]]), which Proof B on order $120$ avoids.
- **What it extends.** The Sylow cluster proves that there is no non-abelian simple group of order below $60$ ([[grp.sylow.no-simple-below-60]]) and that a simple group of order $60$ is $A_5$ ([[grp.sylow.simple-of-order-60]]); this lesson carries the search to $200$. Parts 4 and 5 of the theorem on filters are the statement the Sylow cluster plans as [[grp.sylow.simple-embeds-in-alternating]], and the example of order $144$ is the move it plans as [[grp.sylow.sylow-intersection-normaliser]].
- **What it points to.** The group of order $168$ is studied in the linear cluster as $\mathrm{PSL}_2(\mathbb{F}_7)$ ([[grp.linear.psl-simple]], [[grp.linear.exceptional-isomorphisms]]) and in the Sylow cluster ([[grp.sylow.simple-168-first-facts]], [[grp.sylow.eg-gl3-f2]]). Dropping the bound $200$, the next order of a non-abelian simple group is $360$, that of $A_6$.
- **What it is easily confused with.** Allowed Sylow numbers do not make a simple group ([[grp.classification.false-unforced-means-simple]]); nor does passing every test ([[grp.classification.false-filters-suffice]]); nor do the Sylow numbers at two primes decide simplicity (Exercise 11). Sylow subgroups of composite order may share elements, which a count must not ignore (Exercise 2). The tests look at one prime at a time; the count of elements, as in [[grp.sylow.no-room-for-a-second-sylow]], plays two primes against each other, and that is what removes orders $56$, $105$ and $132$.
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent examined the whole lesson: the front matter, the opening paragraph, the pair, the definition of the four tests, the five theorems and their five proofs with the comparison of the proofs on order $120$, the three examples, the four false statements, Exercises 1 to 12, and the sections on techniques, connections and this record. It recomputed the whole sieve up to $200$ (the $139$ orders, the $49$, $71$ and $11$ orders removed first by T2, T3 and T4, the eight survivors and every row of values left), the survivors $240$ and $252$ from $201$ to $260$ with their values, the order $12$ as the smallest unforced order that is not a prime power, $\mathrm{PSL}_2(\mathbb{F}_7)$ from its three generators (order $168$, element orders, $n_7 = 8$, $n_3 = 28$, $n_2 = 21$, simplicity, and the $28$ subgroups of order $3$ each normalising two Sylow $7$-subgroups), $D_{28}$, $A_5$, $A_5 \times C_3$, $S_4 \times C_3$, the elements of odd order of $A_6$, and the groups $F$, $F \times C_3$ and $\Gamma$ of Exercise 11; it re-derived every proof and solution and checked the forms of the exercises, and found every concrete claim right and no proof that fails. It raised 20 objections: 1 error, 1 gap, 3 unclear points and 15 nits. Each was checked before it was answered, by re-deriving the mathematics and, where a number or a group was in question, by the script or by sympy (the survivors from $261$ to $360$, the Sylow $2$-subgroups of $A_5$, the action of $\mathrm{SL}_2(\mathbb{F}_7)$ on the projective line). Nineteen were accepted and resolved by a change; objection 20 asked for none. None is open, and no unit is disputed. Every unit is now marked `attacked`. The changes made in this round, including the reworded statement of Exercise 12 and the new sentences in the example on order $168$ and in Exercise 7, were not attacked again; the script was rerun on them and asserts their new concrete claims.

1. [[grp.classification.pair-order-84-and-order-72]], *error.* The answer to the prompt said that a simple group of order $n$ must have $n_p > 1$ for every prime $p$ dividing $n$, which is false for $C_p$. *Fixed:* it now says "a non-abelian simple group", and adds in a parenthesis that both conditions fail for $C_p$.
2. [[x.grp.classification.simple-groups-up-to-200.07]], *gap.* The solution showed that the $15$ products of two disjoint transpositions lie in five subgroups of order $4$, then concluded $n_2(A_5) = 5$ without showing that every subgroup of order $4$ is one of the five. *Fixed:* the solution now names the five subgroups $V_1, \dots, V_5$, shows they are different, and uses that every Sylow $2$-subgroup is conjugate to $V_5$ ([[grp.sylow.conjugacy]]) and that $g V_5 g^{-1} = V_{g(5)}$. The reason for [[grp.sylow.conjugacy]] in `assumes` names Exercise 7. The script asserts that the Sylow $2$-subgroups of $A_5$ are exactly the five $V_i$.
3. [[grp.classification.simple-order-filters]], paragraph after the statement, *unclear.* It said the hypothesis "non-abelian" is used in parts 1, 2 and 4, omitting part 3 (whose proof uses part 1) and part 5 (which rests on parts 3 and 4), and said only parts 1 and 2 fail without it, while $C_5$ breaks parts 3 and 5 and $C_2$ with $H = \lbrace e \rbrace$ breaks part 4. *Fixed:* the paragraph now says where each part uses the hypothesis and gives a witness for the failure of every part: $C_5$ for parts 1, 3 and 5, and $C_2$ for parts 2 and 4 ($A_2$ has one element). The script asserts these instances.
4. [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]], *Uses*, *nit.* The proof quotes [[grp.linear.psl-simple]] and uses the Sylow congruences at orders $105$ and $132$, but *Uses* listed neither. *Fixed:* *Uses* now lists [[grp.sylow.counting]] and [[grp.linear.psl-simple]] (quoted), beside [[grp.zoo.psl2-f7]], which the proof uses for the order of the group.
5. [[grp.classification.no-simple-of-order-120.proof-too-many-five-cycles]], *Uses*, *nit.* It lacked [[grp.sylow.counting]] (the values of $n_5$, taken from Proof A) and a citation for the order $360$ of $A_6$. *Fixed:* *Uses* now lists [[grp.sylow.counting]] and [[grp.permutations.alternating-group]]; Proof A, which also uses $|A_6| = 360$, now lists [[grp.permutations.alternating-group]] too.
6. [[grp.classification.no-simple-of-order-180.proof-sylow-3-intersection]], case $n_5 = 6$, *nit.* The parenthesis said that a subgroup of index $2$ contains the square of every element, hence every element of odd order, without a reason. *Fixed:* it now gives both reasons: $(gH)^2 = H$ in the quotient of order $2$, and an element $g$ of odd order $2j + 1$ is $(g^{j+1})^2$.
7. Opening paragraph (not a unit), *nit.* "An abelian simple group has prime order" was argued only for finite groups, and the lesson never said its groups are finite. *Fixed:* the paragraph now opens by saying that all groups in the lesson are finite.
8. [[grp.classification.eg-order-168-sylow-numbers]], *nit.* It identified $\mathrm{PSL}_2(\mathbb{F}_7)$ with the permutation group generated by $x \mapsto x + 1$, $x \mapsto 2x$ and $x \mapsto -1/x$ without a reason. *Fixed:* the example now lets $\mathrm{SL}_2(\mathbb{F}_7)$ act on the projective line by $x \mapsto (ax + b)/(cx + d)$, shows that the kernel is $\lbrace I, -I \rbrace$ (a matrix fixing $\infty$, $0$ and $1$ is scalar), names matrices of determinant $1$ giving the three maps, and says the script finds that they generate all $168$ permutations of the image. The script asserts the kernel, the three matrices, and that the image of $\mathrm{SL}_2(\mathbb{F}_7)$ is exactly the group generated, of order $168$.
9. [[x.grp.classification.simple-groups-up-to-200.03]], closing remark, *nit.* "The count needs the value of $n_2$ as well" overstated: it needs only $n_2 > 1$. *Fixed:* the remark now says that the count needs $n_2 > 1$, which part 3 of the theorem on filters gives, and that the congruence needs nothing about $n_2$.
10. [[x.grp.classification.simple-groups-up-to-200.02]], *Where else*, *unclear.* It described the case $n_5 = 36$ at order $180$ as one where the Sylow $3$-subgroups "are not assumed to meet only in $e$", while that proof assumes it for a contradiction. *Fixed:* it now says that there the count is used to show that two Sylow $3$-subgroups must meet in more than $e$.
11. [[x.grp.classification.simple-groups-up-to-200.08]], last paragraph, *nit.* "Two groups of order $105$ show it" is wrong for a universal statement, and $C_7 \rtimes C_3$ left the action unnamed. *Fixed:* the paragraph now says "For example", names the action of $C_3$ (the maps $x \mapsto 2^j x$ on the translations of $\mathbb{F}_7$, the model the script builds) and says that both groups have a normal Sylow $7$-subgroup, as they must.
12. [[x.grp.classification.simple-groups-up-to-200.12]], *What else*, *nit.* "Running the tests further, $360$ passes" hid that $264$, $280$, $288$, $315$, $336$ and $351$ pass first, and that $280$, the order of Exercise 6, is a survivor removed by a count. Recomputed: the orders from $261$ to $360$ that pass are exactly these and $360$. *Fixed:* the paragraph lists them, points to Exercise 6 for $280$, and keeps $A_6$ for $360$. The script asserts the list.
13. [[x.grp.classification.simple-groups-up-to-200.12]], order $240$, *nit.* "The cyclic subgroups of order $15$ are exactly the sixteen normalisers" used without saying it that different Sylow $5$-subgroups have different normalisers. *Fixed:* the solution now says that each normaliser is cyclic of order $15$ with one subgroup of order $5$, the $P$ it normalises, so the sixteen are different; it also says why the sixteen cyclic groups give $16 \cdot 8$ elements of order $15$ (eight generators each, none shared).
14. [[x.grp.classification.simple-groups-up-to-200.12]], statement, *nit.* "Run the four tests" named the move [[tech.sieve-the-orders]] in the statement. *Fixed:* the statement now asks whether there is a non-abelian simple group of an order from $201$ to $260$, and in part (a) for the orders that resist quick arguments, with the arguments used. The solution of (a) now starts by saying how the move could be chosen, then runs the four tests, and says what a reader who used fewer tests, or a count of elements of prime order, would find; the script asserts that arithmetic. The form, level and id are unchanged.
15. Notation, *nit.* $\varphi$ was the coset homomorphism in part 4 of the proof of the theorem on filters and Euler's function in Exercise 12, and $\phi$ was the Frobenius map in Exercise 11. *Fixed:* the coset homomorphism is now $\rho$, the Frobenius map is $\sigma$, and Exercise 12 counts the eight generators of a cyclic group of order $15$ in words.
16. Remark after [[grp.classification.simple-order-filters.proof-from-earlier-results]], *nit.* It cited [[grp.actions.transitive-is-coset-action]] as a warrant, but the id was not in `assumes`. *Fixed:* it is added to `assumes`, with the remark named as its use.
17. Front matter, `assumes` entry [[grp.classification.order-12-normal-sylow]], *nit.* Its reason named only Exercise 9, but [[grp.classification.false-unforced-means-simple]] also cites it. *Fixed:* the reason now names both.
18. This record, *nit.* It said the script asserts "$n_7 = 1$ in $C_7 \times A_4$" for the pair, a group the text never mentions. *Fixed:* that assertion is removed from the script and from this record.
19. [[grp.classification.false-unforced-means-simple]] and [[x.grp.classification.simple-groups-up-to-200.01]], *unclear.* Both carried `script` while each had a sentence arguing a general claim by its own reasoning: the false statement about every group of order $12$ with three Sylow $2$-subgroups, and Exercise 1 that no group of the listed orders is simple. *Fixed* by turning both sentences into citations, so that `script` stays true under the rule below: the false statement now cites part 5 of [[grp.classification.simple-order-filters]] (test T4) and the arithmetic $3!/2 = 3$, which the script asserts; Exercise 1 now cites [[grp.sylow.normal-iff-unique]] and part 3 of the same theorem.
20. Whole lesson, *nit (observation).* The route (a sieve; order $120$ by a subgroup of index $3$ in $A_6$; orders $144$ and $180$ by the normaliser of a Sylow $3$-intersection) is the standard one, but the wording is not a close paraphrase of any source, and no banned word occurs. *Not changed:* the attacker asked for no fix; the new text of this round was written in the same way, and none of the words that section 9 of the format bans occurs in it.

**Attack, round 2 (2026-12-05).** A second agent examined the units changed in round 1 and those with an error or gap objection in round 1: the pair [[grp.classification.pair-order-84-and-order-72]]; the theorem [[grp.classification.simple-order-filters]] and its proof [[grp.classification.simple-order-filters.proof-from-earlier-results]] with the remark after it; both proofs on order $120$ ([[grp.classification.no-simple-of-order-120.proof-index-three-in-a6]], [[grp.classification.no-simple-of-order-120.proof-too-many-five-cycles]]) with their comparison; [[grp.classification.no-simple-of-order-180.proof-sylow-3-intersection]]; [[grp.classification.simple-up-to-200.proof-sieve-then-hand-cases]]; [[grp.classification.eg-order-168-sylow-numbers]]; [[grp.classification.false-unforced-means-simple]]; Exercises 1, 2, 3, 7, 8, 10, 11 and 12; and the front matter, the opening paragraph and this record. That is seventeen units. It recomputed with sympy the whole sieve to $200$, the survivors from $201$ to $360$, the forced primes of Exercise 1, the order $12$, $D_{28}$, $S_4 \times C_3$, $A_5 \times C_3$, the Sylow $2$-subgroups of $A_5$, the elements of odd order and of order $5$ in $A_6$, $\mathrm{SL}_2(\mathbb{F}_7)$ on the projective line and the facts about $\mathrm{PSL}_2(\mathbb{F}_7)$ used in Exercise 10, the groups $F$, $F \times C_3$ and $\Gamma$ of Exercise 11, and the $46$ primes up to $200$; it re-derived every proof and solution in scope and found every concrete claim right, no proof that fails, and every round-1 fix present as recorded. So the changes of round 1 have now been attacked. It raised 8 objections, all nits. Each was checked against the text before it was answered, and all eight were accepted and resolved by a change. None is open and no unit is disputed. The changes of this round were not attacked again; the script was rerun on them and asserts their new concrete claims.

1. [[grp.classification.pair-order-84-and-order-72]], answer to the prompt, *nit.* The reason given for $n_p > 1$, that a single Sylow subgroup is normal, did not say why that subgroup is proper; it is $G$ itself when $G$ is a $p$-group. *Fixed:* the answer now says that the single Sylow subgroup is not $\lbrace e \rbrace$, since $p$ divides $|G|$, and is not $G$ unless $G$ is a $p$-group, which a non-abelian simple group is not (part 1 of the theorem on filters).
2. [[x.grp.classification.simple-groups-up-to-200.01]], closing sentence, *nit.* Part 3 of the theorem on filters is about non-abelian simple groups, so it did not cover abelian groups of the six orders. *Fixed:* the sentence now concludes that no non-abelian group of these orders is simple, and adds that no abelian one is either, since an abelian simple group has prime order (the opening paragraph, from [[grp.actions.cauchy]]) and none of the six orders is prime. The script now asserts that none of the six is prime, so the unit keeps `script`; the reason for [[grp.actions.cauchy]] in `assumes` names Exercise 1.
3. [[grp.classification.false-unforced-means-simple]], minimality, *nit.* "Every $n < 12$ is a prime power or is forced at some prime" fails at $n = 1$, which is neither, and for which the false statement's hypothesis holds vacuously while the group of order $1$ is not simple. *Fixed:* the claim is now that $12$ is the smallest witness with $n > 1$, and that every $n$ with $1 < n < 12$ is a prime power or is forced at some prime; a parenthesis sets the degenerate case $n = 1$ aside and says why it would otherwise count. The script now asserts that sentence as written, for each $n$ from $2$ to $11$.
4. [[grp.classification.no-simple-of-order-180.proof-sylow-3-intersection]] (case $n_5 = 36$), [[x.grp.classification.simple-groups-up-to-200.03]] (step 1) and [[x.grp.classification.simple-groups-up-to-200.12]] (order $252$), *nit.* "If any two distinct Sylow $3$-subgroups met only in $e$" can be read as "if some two met only in $e$", while each argument needs "every two". *Fixed:* all three now say "every two". The one other "any two" in the lesson, in Exercise 2 on $D_{28}$, states a fact about every pair and is left as it is.
5. [[grp.classification.no-simple-of-order-120.proof-index-three-in-a6]], *Uses*, *nit.* The index $[A_6 : G'] = 360/120 = 3$ is Lagrange's theorem, which *Uses* did not list; Proof B takes the same step. *Fixed:* [[grp.cosets.lagrange]] is now in the *Uses* of both proofs on order $120$, and its reason in `assumes` names them.
6. Front matter, `assumes` reason for [[grp.sylow.conjugacy]], *nit.* It described Exercise 10's use as "all subgroups of order $3$ are conjugate", while Exercise 10 uses conjugacy for the transitive action on the eight Sylow $7$-subgroups and for the Sylow $3$-subgroups of $N_G(P)$ being conjugate inside $N_G(P)$; and it omitted Exercise 9, whose Case 1 uses that the six Sylow $5$-subgroups are conjugate. Checked against the solutions: correct, and Exercise 7 also uses conjugacy for the Sylow $5$-subgroups of $A_5$ in part (b). *Fixed:* the reason now names these uses exactly, Exercise 9 among them.
7. [[grp.classification.eg-order-168-sylow-numbers]] and the `assumes` reason for [[grp.sylow.elements-of-order-p]], *nit.* The example counted $8 \cdot 6 = 48$ elements of order $7$ without a citation, and the reason did not name order $168$ or Exercise 9, which counts $24$ elements of order $5$. *Fixed:* the example now cites [[grp.sylow.elements-of-order-p]], and the reason names orders $105$, $132$, $168$ and $180$ and Exercises 2, 6, 7, 8, 9 and 12 (Exercise 7 counts the subgroups of orders $5$ and $3$ of $A_5$ from their elements).
8. [[x.grp.classification.simple-groups-up-to-200.07]], closing remark, *nit.* It said the image of the action on the six Sylow $5$-subgroups "is $A_5$", while it is a subgroup isomorphic to $A_5$ (acting transitively on six points, not the stabiliser of a point), and it did not say why the image lies in $A_6$ and not only in $S_6$. *Fixed:* the remark now says that the image is isomorphic to $G$ modulo the kernel $\lbrace e \rbrace \times C_3$, so to $A_5$ ([[grp.homs.first-isomorphism]]); that it lies in $A_6$ because its intersection with $A_6$ has index $1$ or $2$ in it and a subgroup of index $2$ would be normal ([[grp.cosets.index-two-normal]]), which the simplicity of $A_5$ forbids; and that it has order $60$ and index $6$ in $A_6$. The script now asserts that the $60$ elements of the factor $A_5$ act injectively and give the whole image, besides the $60$ even permutations it already asserted. The reasons for both cited ids in `assumes` name Exercise 7.

The attacker also asked that the note in `checks.attack`, which said the changes of round 1 had not been attacked again, be brought up to date; it now records both rounds.

**The rule for `script`.** A unit keeps `script` only when the script asserts every concrete claim it makes about named finite groups or particular integers; general facts it merely cites do not take the mark away. A unit whose own statement is general (about every group of an order, or every order), or which proves a general claim by an argument of its own, does not carry `script`, even where the script checks instances of it. By this rule the theorems, their proofs, the pair (its claims are about every group of order $84$ or $72$), the examples of orders $144$ and $168$, the false statement on the prime $5$, and Exercises 2, 3, 4, 5, 6, 8, 9, 10 and 12 carry `attacked` without `script`. Exercise 4 lacks `script` because part (c) is a general claim about every simple group of order $168$.

**Units marked `script`.** [[grp.classification.eg-sieve-table]], [[grp.classification.false-unforced-means-simple]], [[grp.classification.false-filters-suffice]], [[grp.classification.false-simple-order-not-prime-power]], and Exercises 1, 7 and 11. The minimality claims in the two false statements on orders $12$ and $56$ are about integers (no smaller order has the property), which the script checks over every smaller integer; the statement that no group of order $12$ or $56$ is simple is cited from other units, and the reason why three Sylow $2$-subgroups do not fit at order $12$ is cited from part 5 of the theorem on filters, with the arithmetic $3!/2 = 3$ asserted. In Exercise 1 the closing sentence, that no group of the listed orders is simple, cites part 3 of the theorem on filters and the fact that an abelian simple group has prime order; the one concrete claim it adds, that none of the six orders is prime, is asserted. [[grp.classification.false-simple-order-divisible-by-5]] lacks `script`: its claim that $168$ is the smallest witness rests on the main theorem, which is general; the script still checks the simplicity of $\mathrm{PSL}_2(\mathbb{F}_7)$ and which survivors of the sieve are not multiples of $5$.

**What the script asserts.** `checks/simple_up_to_200.py` asserts:

- the four tests over every order up to $200$: the $139$ composite orders that are not prime powers, the $49$, $71$ and $11$ orders removed first by T2, T3 and T4, the eight survivors, the values left at each prime for the survivors from $60$ on, and the Sylow numbers $5$, $10$, $6$ of $A_5$ (the sieve table);
- that $12$ is the smallest order, not a prime power, at which no prime is forced, and that every $n$ with $1 < n < 12$ is a prime power or is forced at some prime; that $56$ is the only order below $60$ that passes the sieve, with $8!/2 = 20160$ and $7!/2 = 2520$ both multiples of $56$; that $C_5$ and $C_2$ are simple; that $\mathrm{PSL}_2(\mathbb{F}_7)$, built on the projective line, has order $168$ and is simple; that $3!/2 = 3$ is not a multiple of $12$; that $132$, $144$, $168$ are the survivors from $60$ to $200$ not divisible by $5$ (the four false statements);
- the answers of Exercise 1, every list of allowed values in its solution, and that none of its six orders is prime; the counts $24$, $20$, $15$ of five-cycles, three-cycles and products of two disjoint transpositions in $A_5$, its Sylow numbers $6$, $10$, $5$, that its Sylow $2$-subgroups are exactly the five subgroups $V_i$, the Sylow numbers $5$, $10$, $6$ of $A_5 \times C_3$, the kernel of order $3$, and the image: $60$ even permutations, of index $6$ in $A_6$, all given already by the factor $A_5$ acting injectively, so isomorphic to $A_5$ (Exercise 7); for $F$, $F \times C_3$ and $\Gamma$, their orders, $n_7(F) = n_7(F \times C_3) = n_7(\Gamma) = 8$, $n_3(F \times C_3) = 1$, $n_3(\Gamma) = 28$, $n_2(\Gamma) = 1$, the normal subgroup of order $8$ in each, the centraliser of order $6$ of $\sigma$, and that neither is simple (Exercise 11).

It also asserts instances only, which do not earn the mark: for the pair, the arithmetic, the four Sylow $3$-subgroups of $S_4 \times C_3$ and the kernel of order $3$; the values $k!/2$ used in the theorem on filters, and its witnesses without the hypothesis "non-abelian" ($C_5$ has one Sylow $5$-subgroup, $1!/2$ is not an integer, $A_2$ has one element); the counts at orders $105$ and $132$; the simplicity of $A_5$; for order $120$, that $|A_6| = 360$, that $A_6$ has $144$ elements of order $5$ and is simple, and that $S_3$ has no element of order $5$; for orders $144$ and $180$, the arithmetic of the arguments and the $225$ elements of odd order of $A_6$; for order $168$, the allowed values, the realisation of $\mathrm{PSL}_2(\mathbb{F}_7)$ (the $336$ matrices of $\mathrm{SL}_2(\mathbb{F}_7)$ act on the projective line with kernel $\lbrace I, -I \rbrace$, the three generators come from the matrices named, of determinant $1$, and the image is exactly the group they generate, of order $168$) and, in $\mathrm{PSL}_2(\mathbb{F}_7)$, $n_7 = 8$, $n_3 = 28$, $n_2 = 21$, the numbers of elements of each order, normalisers of order $21$, and that each subgroup of order $3$ normalises exactly two Sylow $7$-subgroups (Exercise 10); for Exercise 2, that the seven Sylow $2$-subgroups of $D_{28}$ meet pairwise in the rotations of order dividing $4$; the arithmetic of Exercises 3, 5, 6, 9 and 12, including that $240$ and $252$ are the only orders from $201$ to $260$ that pass the sieve, that $264$, $280$, $288$, $315$, $336$, $351$ and $360$ are those from $261$ to $360$, the eight generators of a cyclic group of order $15$, and the bare counts $144 < 240$ and $36 \ge 12$ at $252$; the element orders of $A_5$ and the values $k!/2$ against $168$ in Exercise 4; and $n_7 = 1$ in $C_{105}$ and in $C_5 \times (C_7 \rtimes C_3)$ in Exercise 8.
