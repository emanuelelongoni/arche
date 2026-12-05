---
id: lesson.grp.sylow.forcing-a-normal-sylow
title: Forcing a normal Sylow subgroup by arithmetic
cluster: grp.sylow
state: draft
assumes:
  - id: grp.sylow.sylow-theorems
    reason: Most proofs and solutions here use the Sylow theorems in collected form; in particular the arithmetic test rests on the statement that n_p divides m and is 1 modulo p.
  - id: grp.sylow.counting
    reason: The proof that a forced order has a normal Sylow subgroup, and the solutions of Exercises 2, 3, 5, 6 and 12 to 16, confine n_p to the divisors of m that are 1 modulo p; the solutions of Exercises 7 and 8 use it through the order 75 example and the theorem that a forced order has a normal Sylow subgroup. Exercises 1 and 4 are arithmetic about the definition only.
  - id: grp.sylow.conjugacy
    reason: The proof that n_p > 1 gives a map to a symmetric group uses that the Sylow p-subgroups are conjugate, so that the action on them is transitive.
  - id: grp.sylow.normal-iff-unique
    reason: Turns n_p = 1 into normality, and normality into uniqueness, in the proofs, examples and solutions that conclude a Sylow subgroup is normal or unique.
  - id: grp.sylow.p-core
    reason: The solution of Exercise 9 uses that a normal p-subgroup lies in every Sylow p-subgroup, and not more.
  - id: grp.actions.coset-action
    reason: The proof of the theorem on the core of a Sylow subgroup, the toolkit and Exercises 9 to 11 let G act on the left cosets of a subgroup, with kernel the core.
  - id: grp.actions.n-factorial
    reason: The same proofs use that G modulo the core of a subgroup of index k embeds in S_k, so its order divides k!.
  - id: grp.actions.smallest-prime-index
    reason: The second proof that a group of order p q^k has a normal Sylow q-subgroup, the order 75 example and Exercise 14(d) cite it; the toolkit proof proves it again from the factorial bound.
  - id: grp.homs.kernel-normal
    reason: The toolkit's first tool, and every proof that produces a normal subgroup as the kernel of an action.
  - id: grp.homs.first-isomorphism
    reason: Turns the kernel of an action on k points into an embedding of the quotient in S_k.
  - id: grp.cosets.core
    reason: The core of a subgroup, the largest normal subgroup inside it, is the object the factorial bound controls.
  - id: grp.cosets.lagrange
    reason: Used throughout for orders of subgroups, quotients and intersections.
  - id: grp.products.internal-direct-product
    reason: The example of order 85 and the solutions of Exercises 7, 8 and 13 recognise a group as the direct product of two normal subgroups with trivial intersection.
  - id: grp.products.crt
    reason: The example of order 85 and the solutions of Exercises 7 and 13 identify a product of cyclic groups of coprime orders as cyclic.
  - id: grp.homs.aut-of-cyclic
    reason: The solutions of Exercises 7 and 13 use the order of the automorphism group of a cyclic group.
  - id: grp.homs.n-over-c
    reason: The solutions of Exercises 7 and 13 embed G modulo the centraliser of a normal subgroup in its automorphism group.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The solutions of Exercises 7 and 13 conclude that G is abelian from a cyclic quotient by a central subgroup.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The solutions of Exercises 5 and 16 take an element of order p in the multiplicative group of a finite field. That a field with q^j elements exists is field theory, outside this group-theory library; the two solutions say so.
  - id: grp.products.semidirect-product
    reason: The solution of Exercise 16 builds a group of order p^a q^b with a non-normal Sylow p-subgroup as a semidirect product.
  - id: grp.sylow.existence
    reason: Proof B for order p q^k starts from a Sylow q-subgroup, which exists by it.
  - id: grp.sylow.order-pq
    reason: The order 85 example names it as the general statement; the order 30 false statement and Exercise 14(e) take from it that a group of order pq with p not dividing q - 1 is cyclic, and that a non-abelian group of order pq exists when p divides q - 1.
  - id: grp.cosets.index-two-normal
    reason: The order 30 false statement concludes that its subgroup of order 15, of index 2, is normal.
  - id: grp.cosets.product-formula
    reason: The order 85 example, the order 30 false statement and the solutions of Exercises 2, 8 and 13 compute the order of a product of two subgroups, one of them normal.
  - id: grp.foundations.commuting-coprime-orders
    reason: The solutions of Exercises 2(b) and 13 multiply commuting elements of coprime orders to get an element whose order is the product.
  - id: grp.actions.cauchy
    reason: The solutions of Exercises 7 and 13 take elements of prime order dividing the order of the group.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 8 uses that a group of order 9 is abelian.
techniques: [tech.narrow-the-sylow-count, tech.show-normal-by-uniqueness, tech.use-the-smallest-prime-divisor, tech.compare-the-order-with-n-factorial, tech.act-on-cosets, tech.show-normal-as-a-kernel, tech.act-by-conjugation-on-subgroups, tech.map-into-a-product-by-components, tech.multiply-by-a-normal-subgroup, tech.tabulate-and-guess, tech.recognise-a-product-from-inside, tech.act-on-normal-subgroup-by-automorphisms, tech.rule-out-cyclic-central-quotient, tech.realise-inside-a-concrete-group, tech.count-elements-until-no-room, tech.search-the-small-groups-first, tech.build-a-semidirect-product, tech.ask-for-the-converse]
connections:
  - from: grp.sylow.index-below-p
    rel: specialises
    to: grp.sylow.forced-means-normal
    reason: If m < p then every divisor of m greater than 1 lies strictly between 1 and p and so is not 1 modulo p; the order is forced at p.
  - from: grp.sylow.order-p-times-q-power
    rel: specialises
    to: grp.sylow.index-below-p
    reason: Take the prime q in the role of p; the index of a Sylow q-subgroup is the prime p, which is less than q.
  - from: grp.sylow.order-p-times-q-power
    rel: generalises
    to: grp.sylow.order-pq-structure
    reason: With k = 1 the theorem is the statement that a group of order pq, p < q, has a normal subgroup of order q.
  - from: grp.sylow.sylow-count-factorial
    rel: specialises
    to: grp.actions.n-factorial
    reason: The action of G on its n_p Sylow p-subgroups by conjugation is equivalent to its action on the left cosets of N_G(P), a subgroup of index n_p.
  - from: grp.sylow.normal-core-of-a-sylow
    rel: uses
    to: grp.actions.n-factorial
    reason: Its proof applies the factorial bound to a Sylow p-subgroup of index m and reads off the power of p.
  - from: grp.sylow.false-unforced-means-not-normal
    rel: contrasts-with
    to: grp.sylow.forced-means-normal
    reason: The arithmetic test is sufficient and not necessary; order 30 fails it at every prime and still has normal Sylow 3- and 5-subgroups in every group.
checks:
  scripts: [checks/forcing_a_normal_sylow.py]
  attack: {date: 2026-12-05, objections: 18, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the seven units changed after round 1, the front matter, the techniques section and the Check record; the small edits made after round 2 have not been re-examined"}
---

# Forcing a normal Sylow subgroup by arithmetic

Throughout, $G$ is a finite group, $p$ is a prime, and $|G| = p^a m$ with $a \ge 1$ and $p \nmid m$. We write $\mathrm{Syl}_p(G)$ for the set of Sylow $p$-subgroups and $n_p = n_p(G)$ for their number. From the Sylow theorems ([[grp.sylow.sylow-theorems]]) we use: the Sylow $p$-subgroups are the subgroups of order $p^a$; they are all conjugate; $n_p$ divides $m$ and $n_p \equiv 1 \pmod p$; and a Sylow $p$-subgroup is normal exactly when $n_p = 1$ ([[grp.sylow.normal-iff-unique]]).

The question of this lesson is how much can be learned about a group from its order alone, and what other cheap tools produce a normal subgroup when the arithmetic is silent.

## Two cases first

<!-- unit: kind=pair id=grp.sylow.pair-order-15-and-order-12 check=attacked,script -->
**Two orders, one test.**

*Case 1: order $15 = 3 \cdot 5$.* For $p = 3$ the index of a Sylow $3$-subgroup is $5$. Its divisors are $1$ and $5$, and $5 \equiv 2 \pmod 3$. So $n_3 = 1$. For $p = 5$ the index is $3$, with divisors $1$ and $3$, and $3 \not\equiv 1 \pmod 5$. So $n_5 = 1$. Every group of order $15$, whatever it is, has a normal subgroup of order $3$ and a normal subgroup of order $5$, and no group had to be looked at to learn this.

*Case 2: order $12 = 2^2 \cdot 3$.* For $p = 3$ the index is $4$, with divisors $1, 2, 4$; both $1$ and $4$ are $1$ modulo $3$. For $p = 2$ the index is $3$, with divisors $1$ and $3$; both are odd, so both are $1$ modulo $2$. The arithmetic allows $n_3 \in \lbrace 1, 4 \rbrace$ and $n_2 \in \lbrace 1, 3 \rbrace$. Both larger values happen:

- In $A_4$ the eight $3$-cycles generate four subgroups of order $3$, namely $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$ and $\langle (2\,3\,4) \rangle$. So $n_3(A_4) = 4$.
- In $D_6$, the symmetries of a regular hexagon, write $r$ for the rotation by a sixth of a turn and $s$ for a reflection. The half turn $r^3$ commutes with every element, and the three sets $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$ for $i = 0, 1, 2$ are subgroups of order $4$. So $n_2(D_6) = 3$.

**Prompt.** In each case the counting theorem gives a list of allowed values of $n_p$. What property of the list decided the matter in Case 1? In Case 2, did the length of the list tell you that some group of order $12$ has a non-normal Sylow subgroup, or did that need a group to be found?

<details>
<summary>What the two cases share</summary>

In both cases the work is the same: list the divisors of the index $m$ and keep those that are $1$ modulo $p$. In Case 1 the list is $\lbrace 1 \rbrace$ at each prime, and then $n_p = 1$ in every group of that order: the order alone forces a normal Sylow subgroup. In Case 2 the list has a second entry at each prime, and the arithmetic stops there. It does not say that the second entry happens; that took the groups $A_4$ and $D_6$. The lesson names the first situation ("the order is forced at $p$"), and shows by order $30$ that the second situation does not by itself produce a non-normal Sylow subgroup.

</details>

## Statements

<!-- unit: kind=definition id=grp.sylow.arithmetic-condition check=attacked,script -->
**Definition (an order forced at a prime).** Let $n$ be a positive integer and $p$ a prime dividing $n$, and write $n = p^a m$ with $p \nmid m$. We say that $n$ is **forced at $p$** if $1$ is the only divisor of $m$ that is congruent to $1$ modulo $p$. Equivalently: no number of the form $1 + kp$ with $k \ge 1$ divides $m$.

The two forms agree because a divisor $d$ of $m$ with $d \equiv 1 \pmod p$ and $d > 1$ is a number $1 + kp$ with $k \ge 1$, and conversely. For example $15$ is forced at $3$ and at $5$; $12$ is forced at neither $2$ nor $3$.

<!-- unit: kind=theorem id=grp.sylow.forced-means-normal check=attacked -->
**Theorem (a forced order has a normal Sylow subgroup).** If $|G| = n$ and $n$ is forced at $p$, then $n_p(G) = 1$. The Sylow $p$-subgroup $S$ of $G$ is then normal in $G$, indeed it is the only subgroup of $G$ of order $p^a$, and it contains every element of $G$ whose order is a power of $p$.

<!-- unit: kind=theorem id=grp.sylow.index-below-p check=attacked -->
**Theorem (index smaller than the prime).** If $|G| = p^a m$ with $a \ge 1$ and $1 \le m < p$, then $G$ has exactly one Sylow $p$-subgroup, and it is normal. In particular every group of order $p^a$, $2p^a$, $3p^a$, ..., $(p-1)p^a$ has a normal Sylow $p$-subgroup.

The hypothesis $p \nmid m$ is automatic here, since $1 \le m < p$.

<!-- unit: kind=theorem id=grp.sylow.order-p-times-q-power check=attacked -->
**Theorem (order $p q^k$).** Let $p < q$ be primes, $k \ge 1$, and $|G| = p q^k$. Then $G$ has exactly one Sylow $q$-subgroup, and it is normal.

<!-- unit: kind=theorem id=grp.sylow.normal-core-of-a-sylow check=attacked -->
**Theorem (the core of a Sylow subgroup).** Let $|G| = p^a m$ with $p \nmid m$, let $S \in \mathrm{Syl}_p(G)$, and let $p^e$ be the largest power of $p$ dividing $m!$. Let $K = \bigcap_{g \in G} g S g^{-1}$ be the core of $S$. Then $K$ is a normal $p$-subgroup of $G$ and

$$|K| \ge p^{a - e}.$$

In particular, if $p^a \nmid m!$ then $G$ has a normal $p$-subgroup other than $\lbrace e \rbrace$; if moreover $m > 1$, then $G$ is not simple.

<!-- unit: kind=theorem id=grp.sylow.sylow-count-factorial check=attacked -->
**Theorem (many Sylow subgroups give a map to a symmetric group).** Suppose $n_p(G) = k > 1$. Conjugation permutes $\mathrm{Syl}_p(G)$ and so gives a homomorphism $\psi : G \to S_k$. Its image is transitive on the $k$ points, so $\psi$ is not trivial, and its kernel

$$K = \bigcap_{P \in \mathrm{Syl}_p(G)} N_G(P)$$

is a normal subgroup of $G$, different from $G$, contained in the normaliser of every Sylow $p$-subgroup. If $|G| \nmid k!$, then $K \ne \lbrace e \rbrace$, and so $G$ is not simple.

<!-- unit: kind=theorem id=grp.sylow.normal-subgroup-toolkit check=attacked -->
**Theorem (four sources of normal subgroups).** Let $G$ be a finite group.

1. *Kernels.* The kernel of a homomorphism out of $G$ is normal. In particular, if $G$ acts on a set, the elements that fix every point form a normal subgroup.
2. *Unique Sylow subgroups.* If $n_p(G) = 1$, the Sylow $p$-subgroup is normal. This holds in particular when $|G|$ is forced at $p$.
3. *Index the smallest prime.* If $H \le G$ and $[G : H] = p$ is the smallest prime dividing $|G|$, then $H$ is normal.
4. *Cores.* If $H \le G$ has index $k$, its core $\bigcap_{g} g H g^{-1}$ is a normal subgroup contained in $H$. If $k > 1$ and $|G| \nmid k!$, the core is neither $\lbrace e \rbrace$ nor $G$.

## Proofs

<!-- unit: kind=proof id=grp.sylow.forced-means-normal.proof-narrow-the-count of=grp.sylow.forced-means-normal check=attacked -->
**Proof that a forced order has a normal Sylow subgroup.**

*Idea.* The counting theorem confines $n_p$ to the divisors of $m$ that are $1$ modulo $p$, and "forced" says there is only one.

By [[grp.sylow.counting]], $n_p$ divides $m$ and $n_p \equiv 1 \pmod p$. Since $|G|$ is forced at $p$, the only such number is $1$, so $n_p = 1$. By [[grp.sylow.normal-iff-unique]] the unique Sylow $p$-subgroup $S$ is normal, and it contains every $p$-subgroup of $G$. Every subgroup of order $p^a$ is a Sylow $p$-subgroup by [[grp.sylow.sylow-theorems]], so $S$ is the only one. An element $x$ of order $p^j$ generates a $p$-subgroup $\langle x \rangle$, which lies in $S$. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.sylow-theorems]].
*Packaging.* Direct.

No proof with a different idea is offered: the theorem is the counting theorem read at an order where it leaves one value. Its use is that the test is mechanical, as the examples show.

<!-- unit: kind=proof id=grp.sylow.index-below-p.proof-narrow-the-count of=grp.sylow.index-below-p check=attacked -->
**Proof A that an index below $p$ forces normality: the order is forced.**

*Idea.* A divisor of $m$ that is $1$ modulo $p$ and larger than $1$ is at least $p + 1$, and $m$ is too small to have one.

Let $d$ be a divisor of $m$ with $d \equiv 1 \pmod p$ and $d > 1$. Then $d = 1 + kp$ with $k \ge 1$, so $d \ge p + 1 > m$. But a divisor of $m$ is at most $m$. So no such $d$ exists, $|G|$ is forced at $p$, and [[grp.sylow.forced-means-normal]] gives the conclusion. For the list of orders: the numbers $m = 1, 2, \dots, p - 1$ all satisfy $1 \le m < p$. $\blacksquare$

*Uses.* [[grp.sylow.forced-means-normal]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.index-below-p.proof-core-of-the-sylow of=grp.sylow.index-below-p check=attacked -->
**Proof B that an index below $p$ forces normality: the core of $S$ is all of $S$.**

*Idea.* Let $G$ permute the $m$ cosets of a Sylow subgroup. The image lies in $S_m$, whose order $m!$ has no factor $p$ when $m < p$, so the whole $p$-part of $G$ is in the kernel.

Let $S \in \mathrm{Syl}_p(G)$. The largest power of $p$ dividing $m! = 1 \cdot 2 \cdots m$ is $p^0 = 1$, because every factor is smaller than the prime $p$ and a prime dividing a product divides one of its factors. So $e = 0$ in [[grp.sylow.normal-core-of-a-sylow]], which gives a normal subgroup $K \le S$ with $|K| \ge p^a = |S|$. Hence $K = S$ and $S$ is normal. Uniqueness follows from [[grp.sylow.normal-iff-unique]]. $\blacksquare$

*Uses.* [[grp.sylow.normal-core-of-a-sylow]], [[grp.sylow.normal-iff-unique]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.normal-core-of-a-sylow.proof-coset-action of=grp.sylow.normal-core-of-a-sylow check=attacked -->
**Proof of the theorem on the core of a Sylow subgroup.**

*Idea.* The quotient of $G$ by the core of $S$ fits inside $S_m$, so it cannot carry more than $p^e$ of the $p$-part of $|G|$; the rest stays in the core.

Let $G$ act by left multiplication on the set of the $m$ left cosets of $S$. By [[grp.actions.coset-action]] this gives a homomorphism $\varphi : G \to S_m$ whose kernel is the core $K$ of $S$. So $K$ is normal ([[grp.homs.kernel-normal]]), and $K \le S$ since $S$ is one of the conjugates intersected; hence $K$ is a $p$-group, say $|K| = p^c$ with $c \le a$. By [[grp.homs.first-isomorphism]], $G/K$ is isomorphic to the image of $\varphi$, a subgroup of $S_m$, so $|G/K| = p^{a-c} m$ divides $m!$ by [[grp.cosets.lagrange]]. Then $p^{a-c}$ divides $m!$, so $a - c \le e$ by the choice of $e$, that is $|K| = p^c \ge p^{a-e}$.

If $p^a \nmid m!$ then $a > e$, so $|K| \ge p$ and $K \ne \lbrace e \rbrace$. If also $m > 1$, then $K \le S \ne G$, so $K$ is a normal subgroup other than $\lbrace e \rbrace$ and $G$: $G$ is not simple. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.cosets.core]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.order-p-times-q-power.proof-special-case of=grp.sylow.order-p-times-q-power check=attacked -->
**Proof A for order $p q^k$: the index $p$ is smaller than $q$.**

*Idea.* Read the order with the larger prime in front: $p q^k = q^k \cdot p$ with $p < q$.

Apply [[grp.sylow.index-below-p]] with the prime $q$ in place of $p$, exponent $k$ and $m = p$. Since $1 \le p < q$, the hypothesis holds, and the Sylow $q$-subgroup is unique and normal. Unwound, the arithmetic is: $n_q$ divides $p$ and $n_q \equiv 1 \pmod q$; $p \not\equiv 1 \pmod q$ because $0 < p - 1 < q$; so $n_q = 1$. $\blacksquare$

*Uses.* [[grp.sylow.index-below-p]].
*Packaging.* Direct; a special case.

<!-- unit: kind=proof id=grp.sylow.order-p-times-q-power.proof-smallest-prime-index of=grp.sylow.order-p-times-q-power check=attacked -->
**Proof B for order $p q^k$: index the smallest prime.**

*Idea.* The Sylow $q$-subgroup has prime index, and that prime is the smallest one dividing $|G|$.

Let $Q \in \mathrm{Syl}_q(G)$, so $|Q| = q^k$ and $[G : Q] = p$ by [[grp.cosets.lagrange]]. The primes dividing $|G|$ are $p$ and $q$, and $p < q$, so $p$ is the smallest. By [[grp.actions.smallest-prime-index]], $Q$ is normal, and by [[grp.sylow.normal-iff-unique]] it is the only Sylow $q$-subgroup. $\blacksquare$

*Uses.* [[grp.sylow.existence]], [[grp.cosets.lagrange]], [[grp.actions.smallest-prime-index]], [[grp.sylow.normal-iff-unique]].
*Packaging.* Direct.

**Comparing the proofs.** The theorems on index below $p$ and on order $p q^k$ each have a Proof A and a Proof B, and the theorem on the core has one proof. Between them they use two ideas.

- *Count the Sylow subgroups* (Proof A of each of the two theorems). It needs the full counting theorem, and it gives the strongest conclusion, $n_p = 1$, whenever the arithmetic allows. It generalises to every forced order, such as $9982$ below, where no index is small.
- *Let $G$ act on cosets and compare with a factorial* (Proof B of each of the two theorems, and the proof of the theorem on the core). It needs a subgroup of the right index (here a Sylow subgroup, which exists by [[grp.sylow.existence]]), the coset action, the first isomorphism theorem and Lagrange's theorem, but not the counting theorem; it would work with any subgroup of the right index in place of a Sylow subgroup, and the uniqueness of the Sylow subgroup then comes from [[grp.sylow.normal-iff-unique]]. Its conclusion can be weaker, a normal subgroup inside $S$ rather than $S$ itself, but its reach is different: in a group of order $108 = 2^2 \cdot 3^3$ the order is not forced at $3$ (since $4 \equiv 1 \pmod 3$), yet $3^3 \nmid 4!$ gives a normal subgroup of order at least $9$ (Exercise 11).

Neither idea contains the other. Order $5^a \cdot 4$ falls to both. Order $9982$ falls only to counting, since the index of a Sylow $7$-subgroup is $1426$ and $7$ divides $1426!$ many times. For a group of order $108$, of these two ideas only the factorial gives a normal $3$-subgroup.

<!-- unit: kind=proof id=grp.sylow.sylow-count-factorial.proof-conjugation-on-sylows of=grp.sylow.sylow-count-factorial check=attacked -->
**Proof that many Sylow subgroups give a map to $S_k$.**

*Idea.* Conjugation moves Sylow subgroups to Sylow subgroups; the elements that move none of them form the kernel, and they normalise each one.

For $g \in G$ and $P \in \mathrm{Syl}_p(G)$, the conjugate $g P g^{-1}$ is a subgroup of order $|P|$, so it is a Sylow $p$-subgroup ([[grp.sylow.sylow-theorems]]). The rule $g \cdot P = g P g^{-1}$ is an action: $e \cdot P = P$ and $(gh) P (gh)^{-1} = g (h P h^{-1}) g^{-1}$. Numbering the $k$ Sylow subgroups turns it into a homomorphism $\psi : G \to S_k$, whose kernel $K$ is normal ([[grp.homs.kernel-normal]]). An element $g$ lies in $K$ exactly when $g P g^{-1} = P$ for every $P$, that is, when $g \in N_G(P)$ for every $P$; this is the formula for $K$.

By [[grp.sylow.conjugacy]] every Sylow $p$-subgroup is a conjugate of any given one, so the action is transitive. Since $k > 1$, some element moves some point, so $\psi$ is not trivial and $K \ne G$. By [[grp.homs.first-isomorphism]], $G/K$ is isomorphic to a subgroup of $S_k$, so $|G/K|$ divides $k!$. If $K = \lbrace e \rbrace$ then $|G|$ divides $k!$. So if $|G| \nmid k!$, then $K \ne \lbrace e \rbrace$, and $K$ is a normal subgroup other than $\lbrace e \rbrace$ and $G$. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.sylow.conjugacy]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct; the final sentence is the contrapositive of "$K$ trivial implies $|G|$ divides $k!$".

The same theorem follows from [[grp.actions.n-factorial]] applied to $N_G(P)$, which has index $n_p = k$ by [[grp.sylow.counting]]: the action on $\mathrm{Syl}_p(G)$ is the action on the cosets of $N_G(P)$ under the bijection $g N_G(P) \mapsto g P g^{-1}$. That is the same idea in different packaging, so it is not counted as a second proof.

<!-- unit: kind=proof id=grp.sylow.normal-subgroup-toolkit.proof-assemble of=grp.sylow.normal-subgroup-toolkit check=attacked -->
**Proof of the four sources of normal subgroups.**

*Idea.* Tools 1, 2 and 4 are statements already proved; tool 3 follows from tool 4's factorial bound and the arithmetic of the smallest prime.

*Tool 1.* This is [[grp.homs.kernel-normal]]. An action of $G$ on a set $X$ is a homomorphism from $G$ to the group of permutations of $X$, and its kernel is the set of elements fixing every point.

*Tool 2.* This is [[grp.sylow.normal-iff-unique]], together with [[grp.sylow.forced-means-normal]] for forced orders.

*Tool 4.* Let $G$ act on the $k$ left cosets of $H$ by left multiplication. By [[grp.actions.coset-action]] its kernel is the core of $H$; it is normal by tool 1 and lies in $H$, because $H$ is one of the conjugates intersected. By [[grp.homs.first-isomorphism]] the quotient by the core embeds in $S_k$, so its order divides $k!$. If the core were $\lbrace e \rbrace$ then $|G|$ would divide $k!$; so when $|G| \nmid k!$ the core is not $\lbrace e \rbrace$. When $k > 1$, $H \ne G$, so the core, lying in $H$, is not $G$.

*Tool 3.* Let $K$ be the core of $H$, with $k = [G : H] = p$. By tool 4, $|G/K|$ divides $p!$, and it divides $|G|$ by [[grp.cosets.lagrange]]. Write $p! = p \cdot (p-1)!$. Every prime factor of $(p-1)!$ is less than $p$, and no prime less than $p$ divides $|G|$, so $\gcd(|G|, (p-1)!) = 1$; and $p^2 \nmid p!$. Hence $\gcd(|G|, p!)$ divides $p$, and so does $|G/K|$. On the other hand $K \le H$, so $|G/K| = [G : K] \ge [G : H] = p$. Therefore $[G : K] = p = [G : H]$, which with $K \le H$ gives $K = H$. So $H$ is its own core, hence normal. This is [[grp.actions.smallest-prime-index]], proved here again. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.forced-means-normal]], [[grp.actions.coset-action]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct, tool by tool.

**How the tools relate.** Tools 3 and 4 produce their normal subgroup as the kernel of the action on the cosets of $H$, so they are tool 1 applied to a well-chosen action. Tool 2 works differently: conjugation carries a Sylow $p$-subgroup to a Sylow $p$-subgroup, so when there is only one it is carried to itself. It is the only tool that needs the Sylow theorems. Tool 4 is the most widely applicable and the least precise: it gives a normal subgroup inside $H$ without saying which. Tool 3 is tool 4 at the one index where the factorial bound pins the core down exactly.

## Examples and false neighbours

<!-- unit: kind=example id=grp.sylow.eg-order-75 check=attacked,script -->
**Example (order $75$).** Let $|G| = 75 = 3 \cdot 5^2$. The Sylow $5$-subgroup $P$ has order $25$ and index $3$, and it is normal for two reasons.

- *Counting.* $n_5$ divides $3$ and is $1$ modulo $5$; since $3 \not\equiv 1 \pmod 5$, $n_5 = 1$. So $75$ is forced at $5$, and this is [[grp.sylow.order-p-times-q-power]] with $p = 3$, $q = 5$, $k = 2$.
- *Index.* $[G : P] = 3$ and $3$ is the smallest prime dividing $75$, so $P$ is normal by [[grp.actions.smallest-prime-index]].

The order is not forced at $3$: the index of a Sylow $3$-subgroup is $25$, and $25 \equiv 1 \pmod 3$, so $n_3 \in \lbrace 1, 25 \rbrace$. Both values happen. The cyclic group $C_{75}$ has $n_3 = 1$, and Exercise 6 builds a group of order $75$ with $n_3 = 25$.

<!-- unit: kind=example id=grp.sylow.eg-order-85 check=attacked,script -->
**Example (order $85$: only the cyclic group).** Let $|G| = 85 = 5 \cdot 17$. Then $n_{17}$ divides $5$ and is $1$ modulo $17$, so $n_{17} = 1$; and $n_5$ divides $17$ and is $1$ modulo $5$, and $17 \equiv 2 \pmod 5$, so $n_5 = 1$. The order is forced at both primes. Let $P_5$ and $P_{17}$ be the Sylow subgroups; both are normal, their intersection is trivial because its order divides $5$ and $17$, and $|P_5 P_{17}| = 85$ by the product formula. So $G$ is the internal direct product $P_5 \times P_{17} \cong C_5 \times C_{17}$ ([[grp.products.internal-direct-product]]), which is cyclic by [[grp.products.crt]]. Every group of order $85$ is cyclic. The general statement, for orders $pq$ with $p \nmid q - 1$, is [[grp.sylow.order-pq]]; here $5 \nmid 16$.

<!-- unit: kind=example id=grp.sylow.eg-order-9982 check=attacked,script -->
**Example (order $9982$: a forced order with no small index).** Let $|G| = 9982 = 2 \cdot 7 \cdot 23 \cdot 31$ and $p = 7$. The index of a Sylow $7$-subgroup is $m = 1426 = 2 \cdot 23 \cdot 31$, whose divisors and their residues modulo $7$ are

$$1 \mapsto 1,\quad 2 \mapsto 2,\quad 23 \mapsto 2,\quad 31 \mapsto 3,\quad 46 \mapsto 4,\quad 62 \mapsto 6,\quad 713 \mapsto 6,\quad 1426 \mapsto 5 .$$

Only the divisor $1$ is $1$ modulo $7$. So $9982$ is forced at $7$, and every group of order $9982$ has exactly one subgroup of order $7$; it is normal and contains every element of order $7$ ([[grp.sylow.forced-means-normal]]). No smallest-prime argument reaches this: the index is $1426$, far from prime, and $7$ divides $1426!$. Exercise 2 does the same at the other primes.

<!-- unit: kind=example id=grp.sylow.eg-unforced-orders check=attacked,script -->
**Example (orders forced at no prime).** Call $n > 1$ *unforced* if $n$ is not a prime power and $n$ is forced at no prime dividing it. (A prime power $p^a$ is forced at $p$, with $m = 1$.) A search over $2 \le n \le 10000$ by the check script gives:

- the unforced orders begin $12, 24, 30, 36, 48, 56, 60, 72, 80, 90, 96, 105$; the first eleven are all the unforced orders up to $100$;
- the smallest odd one is $105 = 3 \cdot 5 \cdot 7$, where $7 \equiv 1 \pmod 3$, $21 \equiv 1 \pmod 5$ and $15 \equiv 1 \pmod 7$;
- there are exactly $569$ unforced orders $n$ with $n \le 10000$, and $568$ with $n < 10000$, because $10000 = 2^4 \cdot 5^4$ is itself unforced ($5 \equiv 1 \pmod 2$, and $16 \equiv 1 \pmod 5$).

For every other order up to $10000$ that is not a prime power, the arithmetic alone produces a normal Sylow subgroup in every group of that order. For the $569$ unforced orders it produces nothing, and another tool is needed. The list is a list of orders at which the test is silent, not of orders at which some group lacks a normal Sylow subgroup: order $30$ is on it, and the false statement below shows that every group of order $30$ has a normal Sylow subgroup.

<!-- unit: kind=example id=grp.sylow.eg-order-561 check=attacked,script -->
**Example (order $561$: forced at two primes out of three).** Let $|G| = 561 = 3 \cdot 11 \cdot 17$.

- At $17$: $m = 33$ with divisors $1, 3, 11, 33$, which are $1, 3, 11, 16$ modulo $17$. Forced.
- At $11$: $m = 51$ with divisors $1, 3, 17, 51$, which are $1, 3, 6, 7$ modulo $11$. Forced.
- At $3$: $m = 187 = 11 \cdot 17$ with divisors $1, 11, 17, 187$, which are $1, 2, 2, 1$ modulo $3$. Not forced: the arithmetic allows $n_3 = 187$.

So the normal subgroups of orders $11$ and $17$ come for free, and the arithmetic leaves the Sylow $3$-subgroups undecided. Nevertheless every group of order $561$ is cyclic, so $n_3 = 1$ always; Exercise 13 asks for the proof, which combines the two normal Sylow subgroups with what is known about automorphisms of cyclic groups. The example shows the usual shape of an argument: the arithmetic settles some primes, and structure settles the rest.

<!-- unit: kind=false-statement id=grp.sylow.false-unforced-means-not-normal check=attacked,script -->
**False: "if $|G|$ is not forced at $p$, then some group of that order has a non-normal Sylow $p$-subgroup."**

*Why it is tempting.* In Case 2 above, each value the arithmetic allowed did happen. And the test is the only information about $n_p$ that the Sylow theorems supply from the order alone.

*Witness.* Order $30 = 2 \cdot 3 \cdot 5$ at $p = 5$ (and at $p = 3$). The order is forced at no prime: $n_5 \in \lbrace 1, 6 \rbrace$, $n_3 \in \lbrace 1, 10 \rbrace$, $n_2 \in \lbrace 1, 3, 5, 15 \rbrace$. Yet every group of order $30$ has $n_3 = n_5 = 1$. Proof: if $n_5 = 6$ and $n_3 = 10$, the subgroups of order $5$, any two of which meet in $\lbrace e \rbrace$, would hold $6 \cdot 4 = 24$ elements of order $5$, and the subgroups of order $3$ would hold $10 \cdot 2 = 20$ elements of order $3$, which is $44$ elements in a group of order $30$. So one of $P_5$, $P_3$ is normal, and their product $P_3 P_5$ is a subgroup of order $15$. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and it is cyclic by [[grp.sylow.order-pq]] since $3 \nmid 4$. A Sylow $5$-subgroup of $G$ has order $5$; its conjugates are subgroups of order $5$, they lie in the normal subgroup $P_3 P_5$ because $P_5$ does, and a cyclic group has only one subgroup of order $5$. So $n_5 = 1$, and likewise $n_3 = 1$. The four groups $C_{30}$, $D_{15}$, $S_3 \times C_5$ and $D_5 \times C_3$ have $n_3 = n_5 = 1$ and $n_2 = 1, 15, 3, 5$ respectively, so at $p = 2$ every allowed value happens.

*Where the argument fails.* The counting theorem gives necessary conditions on $n_p$, not sufficient ones. A value can pass both conditions and still be impossible for reasons the conditions cannot see, here the number of elements. [[grp.sylow.false-every-allowed-count-occurs]] is the same phenomenon seen from the side of the count.

<!-- unit: kind=false-statement id=grp.sylow.false-prime-factors-below-p check=attacked,script -->
**False: "if every prime factor of $m$ is smaller than $p$, the Sylow $p$-subgroup is normal."** (The hypothesis $m < p$ of [[grp.sylow.index-below-p]] weakened.)

*Why it is tempting.* [[grp.sylow.order-p-times-q-power]] needs only that the other prime is smaller, and with $m$ prime the two conditions agree.

*Witness.* $A_4$, of order $12 = 3 \cdot 4$ with $p = 3$, $m = 4$. The only prime factor of $m$ is $2 < 3$, and $n_3(A_4) = 4$. It is the smallest witness: below $12$, every order $p^a m$ with all prime factors of $m$ less than $p$ and $m > 1$ has $m < p$ (the orders $6$ at $3$ and $10$ at $5$). Dropping the hypothesis altogether gives an even smaller witness: $S_3$, of order $2 \cdot 3$ with $p = 2$ and $m = 3 > 2$, has $n_2 = 3$.

*Where the argument fails.* Proof A needs every divisor of $m$ to be less than $p + 1$. A product of small primes can be large: $4 = 3 + 1$.

<!-- unit: kind=false-statement id=grp.sylow.false-larger-prime-to-a-power check=attacked,script -->
**False: "if $|G| = p^j q^k$ with primes $p < q$, the Sylow $q$-subgroup is normal."** (The exponent $1$ on the smaller prime in [[grp.sylow.order-p-times-q-power]] dropped.)

*Why it is tempting.* With $j = 1$ it is the theorem, and the larger prime seems to be the one that is "rare".

*Witness.* $A_4$, of order $2^2 \cdot 3$: $n_3 = 4$. It is the smallest witness, because every order $p^j q^k$ below $12$ with $p < q$ has $j = 1$. The other half of the theorem fails too: in $S_3$, of order $2 \cdot 3$, the Sylow subgroup for the smaller prime is not normal ($n_2 = 3$).

*Where the argument fails.* In Proof A the index of a Sylow $q$-subgroup becomes $p^j$, which can be $1$ modulo $q$ ($4 \equiv 1 \pmod 3$). In Proof B the index $p^j$ is not prime, so the smallest-prime criterion does not apply.

<!-- unit: kind=false-statement id=grp.sylow.false-index-a-prime-not-smallest check=attacked,script -->
**False: "a subgroup of prime index is normal."** (The word "smallest" dropped from tool 3.)

*Why it is tempting.* Index $2$ always gives a normal subgroup ([[grp.cosets.index-two-normal]]), and $2$ is a prime.

*Witness.* In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has index $3$ and is not normal: $(1\,3)(1\,2)(1\,3) = (2\,3)$. Its core is $\lbrace e \rbrace$. The smallest prime dividing $6$ is $2$, not $3$.

*Where the argument fails.* In the proof of tool 3, $\gcd(|G|, p!)$ divides $p$ only because no prime smaller than $p$ divides $|G|$. Here $\gcd(6, 3!) = 6$, so $|G/K|$ may be $6$ and $K$ may be trivial.

<!-- unit: kind=false-statement id=grp.sylow.false-factorial-converse check=attacked,script -->
**False: "if $|G|$ divides $[G:H]!$, then the core of $H$ is trivial."** (The converse of tool 4.)

*Why it is tempting.* Tool 4 says the core is non-trivial when $|G| \nmid k!$, and it is natural to read the test as deciding the matter both ways.

*Witness.* $G = C_6$ and $H$ its subgroup of order $2$: $[G:H] = 3$, $|G| = 6$ divides $3! = 6$, and the core of $H$ is $H$ itself, since every subgroup of an abelian group is normal. It is the smallest witness: in a group of order at most $5$ every subgroup is normal, and the only non-trivial proper subgroups occur in orders $4$, where $4 \nmid 2!$.

*Where the argument fails.* The test bounds $|G/K|$ from above by a divisor of $k!$. When $|G|$ divides $k!$ the bound allows $K = \lbrace e \rbrace$ without requiring it.

## Exercises

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the numbers $45$, $63$, $100$ and $108$, list the primes at which it is forced.

<details>
<summary>Solution</summary>

**Answer.** $45$: at $3$ and at $5$. $63$: at $7$ only. $100$: at $5$ only. $108$: at no prime.

For each prime $p$ dividing $n$, write $n = p^a m$ and list the divisors of $m$ that are $1$ modulo $p$.

- $45 = 3^2 \cdot 5$. At $3$: $m = 5$, divisors $1, 5$, and $5 \equiv 2 \pmod 3$; forced. At $5$: $m = 9$, divisors $1, 3, 9$, residues $1, 3, 4$ modulo $5$; forced.
- $63 = 3^2 \cdot 7$. At $3$: $m = 7 \equiv 1 \pmod 3$; not forced. At $7$: $m = 9$, divisors $1, 3, 9$, residues $1, 3, 2$ modulo $7$; forced.
- $100 = 2^2 \cdot 5^2$. At $2$: $m = 25$, and every odd number is $1$ modulo $2$, so $5$ and $25$ qualify; not forced. At $5$: $m = 4$, divisors $1, 2, 4$, residues $1, 2, 4$ modulo $5$; forced.
- $108 = 2^2 \cdot 3^3$. At $2$: $m = 27$ is odd and greater than $1$; not forced. At $3$: $m = 4 \equiv 1 \pmod 3$; not forced.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** [[grp.sylow.order-pq]]; the order $85$ example [[grp.sylow.eg-order-85]]; [[grp.sylow.no-simple-below-60]], where the same lists start every case.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Let $|G| = 9982 = 2 \cdot 7 \cdot 23 \cdot 31$.

(a) For $p = 2, 23, 31$, list the values of $n_p$ that the counting theorem allows.

(b) Show that $G$ has a cyclic normal subgroup of index $2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $n_{23} = 1$ and $n_{31} = 1$; $n_2$ may be any of $1, 7, 23, 31, 161, 217, 713, 4991$. (b) The product of the Sylow $7$-, $23$- and $31$-subgroups.

(a) At $23$: $m = 434 = 2 \cdot 7 \cdot 31$, with divisors $1, 2, 7, 14, 31, 62, 217, 434$, whose residues modulo $23$ are $1, 2, 7, 14, 8, 16, 10, 20$. Only $1$ is $1$ modulo $23$. At $31$: $m = 322 = 2 \cdot 7 \cdot 23$, with divisors $1, 2, 7, 14, 23, 46, 161, 322$, whose residues modulo $31$ are $1, 2, 7, 14, 23, 15, 6, 12$. Only $1$ again. At $2$: $m = 4991 = 7 \cdot 23 \cdot 31$ is odd, so each of its eight divisors is $1$ modulo $2$, and the counting theorem excludes none of them.

(b) By (a) and the order $9982$ example [[grp.sylow.eg-order-9982]], the order is forced at $7$, $23$ and $31$, so the Sylow subgroups $P_7$, $P_{23}$, $P_{31}$ are normal ([[grp.sylow.forced-means-normal]]). Any two of them meet in $\lbrace e \rbrace$, since the order of the intersection divides two distinct primes.

*A normal subgroup of index $2$.* Since $P_{23}$ is normal, $P_7 P_{23}$ is a subgroup. It is normal, because $g P_7 P_{23} g^{-1} = (g P_7 g^{-1})(g P_{23} g^{-1}) = P_7 P_{23}$ for every $g \in G$, and it has order $7 \cdot 23 = 161$ by the product formula ([[grp.cosets.product-formula]]). In the same way $N = (P_7 P_{23}) P_{31}$ is a normal subgroup. Its order is $161 \cdot 31 = 4991$, because $P_7 P_{23} \cap P_{31}$ has order dividing both $161$ and $31$, which are coprime, and so is $\lbrace e \rbrace$. So $[G : N] = 9982 / 4991 = 2$.

*$N$ is cyclic.* For normal subgroups $A$, $B$ with $A \cap B = \lbrace e \rbrace$, elements $x \in A$ and $y \in B$ commute: $x y x^{-1} y^{-1}$ lies in $A$ (as $y x^{-1} y^{-1} \in A$) and in $B$ (as $x y x^{-1} \in B$), so it is $e$. Take generators $x_7, x_{23}, x_{31}$ of the three Sylow subgroups. They commute in pairs and have coprime orders, so $x_7 x_{23}$ has order $161$ and $x_7 x_{23} x_{31}$ has order $161 \cdot 31 = 4991$ ([[grp.foundations.commuting-coprime-orders]]). This element lies in $N$, whose order is $4991$, so it generates $N$, and $N$ is cyclic.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.multiply-by-a-normal-subgroup]].

**Where else.** The lesson on normalisers and inheritance, where a group all of whose Sylow subgroups are normal is shown to be their direct product; [[grp.products.internal-product-of-many]]; [[grp.nilpotent.finite-characterisation]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.03 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 3.** Supply the missing step.

> Let $p < q$ be primes, $k \ge 1$, $|G| = p q^k$, and $Q \in \mathrm{Syl}_q(G)$. By the counting theorem, $n_q$ divides $p$ and $n_q \equiv 1 \pmod q$. $\underline{\qquad\qquad}$ Hence $n_q = 1$, and $Q$ is normal.

<details>
<summary>Solution</summary>

**Answer.** "The divisors of $p$ are $1$ and $p$, and $p \not\equiv 1 \pmod q$, because $0 < p - 1 < q$, so $q$ does not divide $p - 1$."

Both facts are needed. The first lists the candidates; the second rules out $p$. The inequality $p - 1 < q$ comes from $p < q$, and $p - 1 > 0$ from $p \ge 2$; a positive integer smaller than $q$ is not a multiple of $q$.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** [[grp.sylow.order-pq-structure]], where the same step gives the normal subgroup of order $q$; [[grp.sylow.index-below-p.proof-narrow-the-count]], the same step with $m$ in place of $p$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** Let $p$ be a prime and suppose $n$ is forced at $p$. True or false:

(a) every divisor of $n$ that is divisible by $p$ is forced at $p$;

(b) if $p$ is odd, $2n$ is forced at $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) Write $n = p^a m$ with $p \nmid m$, and let $d$ be a divisor of $n$ with $p \mid d$. Write $d = p^b m'$ with $p \nmid m'$. Then $m'$ divides $n$ and is prime to $p^a$, so $m'$ divides $m$. Every divisor of $m'$ is a divisor of $m$, and the only divisor of $m$ that is $1$ modulo $p$ is $1$. So $d$ is forced at $p$.

(b) $n = 15$ is forced at $5$ (here $m = 3$). But $2n = 30 = 5 \cdot 6$ has $m = 6$, and $6 \equiv 1 \pmod 5$. Doubling multiplies $m$ by $2$, which brings in new divisors.

**Techniques.** None from the registry. The solution compares the divisor lists of the two values of $m$.

**Where else.** Part (a) says that a group of order $n$ forced at $p$ passes the property to the orders of all its subgroups and quotients that $p$ divides; compare the lesson on normalisers and inheritance, where Sylow subgroups are followed into subgroups and quotients. Part (b) is the arithmetic behind [[grp.sylow.false-unforced-means-not-normal]]: order $15$ is forced at $5$ and order $30$ is not.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false: every group of order $80$ has a normal Sylow $5$-subgroup.

<details>
<summary>Solution</summary>

**Answer.** False.

The arithmetic allows a counterexample: $80 = 5 \cdot 16$, and $16 \equiv 1 \pmod 5$, so $n_5 \in \lbrace 1, 16 \rbrace$. Here is a group with $n_5 = 16$. Let $F$ be a field with $16$ elements, for example $\mathbb{F}_2[t]/(t^4 + t + 1)$. That quotient is a field because $t^4 + t + 1$ is irreducible over $\mathbb{F}_2$: it has no root, since $0$ and $1$ both give the value $1$, so a factorisation would be into two irreducible quadratics; the only irreducible quadratic over $\mathbb{F}_2$ is $t^2 + t + 1$, and $(t^2 + t + 1)^2 = t^4 + t^2 + 1 \ne t^4 + t + 1$. (That a quotient by an irreducible polynomial is a field is field theory, outside this group-theory library.) Its multiplicative group is cyclic of order $15$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so it has an element $\zeta$ of order $5$; let $U = \langle \zeta \rangle$. Let $G$ be the set of maps $F \to F$ of the form $x \mapsto u x + b$ with $u \in U$ and $b \in F$. The composite of $x \mapsto ux + b$ after $x \mapsto u'x + b'$ is $x \mapsto uu'x + (ub' + b)$, the inverse of $x \mapsto ux + b$ is $x \mapsto u^{-1}x - u^{-1}b$, and two such maps are equal only if their values at $0$ and at $1$ agree, which fixes $b$ and $u$. So $G$ is a group of $5 \cdot 16 = 80$ permutations of $F$.

The maps $x \mapsto ux$ form a subgroup $P$ of order $5$, a Sylow $5$-subgroup. Conjugating $x \mapsto \zeta x$ by the translation $x \mapsto x + b$ gives $x \mapsto \zeta(x - b) + b = \zeta x + (1 - \zeta) b$, which sends $0$ to $(1 - \zeta) b \ne 0$ when $b \ne 0$, because $\zeta \ne 1$ and $F$ is a field. So the conjugate is not in $P$, $P$ is not normal, and $n_5 = 16$. The translations form a normal Sylow $2$-subgroup.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.realise-inside-a-concrete-group]].

**Where else.** [[grp.sylow.eg-affine-maps]], the same construction over a field with a prime number of elements; Exercise 6 over a plane over $\mathbb{F}_5$; [[grp.zoo.f20]], the maps $x \mapsto ax + b$ modulo $5$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a group of order $75$ whose Sylow $3$-subgroups are not normal, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** One exists: the maps $v \mapsto A^i v + b$ of $\mathbb{F}_5^2$, with $b \in \mathbb{F}_5^2$, $i \in \lbrace 0, 1, 2 \rbrace$ and $A = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$. It has $n_3 = 25$.

*$A$ has order $3$.* Its trace is $-1$ and its determinant is $1$, so its characteristic polynomial is $x^2 + x + 1$, and $A^2 + A + I = 0$ by the Cayley–Hamilton theorem. Then $A^3 - I = (A - I)(A^2 + A + I) = 0$, and $A \ne I$, so $A$ has order $3$.

*$A$ fixes only the zero vector.* $\det(A - I) = \det \begin{pmatrix} -1 & -1 \\ 1 & -2 \end{pmatrix} = 2 + 1 = 3 \ne 0$ in $\mathbb{F}_5$, so $A - I$ is invertible and $Av = v$ only for $v = 0$.

*The group.* As in Exercise 5, the composite of $v \mapsto A^i v + b$ after $v \mapsto A^j v + c$ is $v \mapsto A^{i+j} v + (A^i c + b)$, inverses have the same form, and distinct pairs $(i, b)$ give distinct maps (compare the values at $0$, then at a non-zero vector). So $G$ is a group of order $3 \cdot 25 = 75$.

*The Sylow $3$-subgroup is not normal.* $P = \lbrace v \mapsto A^i v \rbrace$ has order $3$. Conjugating $v \mapsto Av$ by the translation $v \mapsto v + b$ gives $v \mapsto A(v - b) + b$, which sends $0$ to $b - Ab$. For $b \ne 0$ this is not $0$, because $A$ fixes only $0$; so the conjugate is not in $P$. Hence $P$ is not normal, and $n_3 = 25$, the other value allowed by $25 \equiv 1 \pmod 3$.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** Exercise 5; [[grp.sylow.eg-affine-maps]]; [[grp.zoo.a4]], which is the same construction over the field with $4$ elements.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $G$ be a group of order $75$ whose Sylow $5$-subgroup is cyclic. Prove that $G$ is cyclic.

<details>
<summary>Solution</summary>

By the order $75$ example [[grp.sylow.eg-order-75]], the Sylow $5$-subgroup $P$ is normal, and by hypothesis $P \cong C_{25}$. Let $G$ act on $P$ by conjugation; since $P$ is normal, each conjugation restricts to an automorphism of $P$, and this gives a homomorphism $c : G \to \mathrm{Aut}(P)$ whose kernel is $C_G(P)$ ([[grp.homs.n-over-c]]).

- $|\mathrm{Aut}(P)|$ is the number of units modulo $25$, which is $20$ ([[grp.homs.aut-of-cyclic]]).
- $P$ is abelian, so $P \le C_G(P)$, and $|G / C_G(P)|$ divides $[G : P] = 3$.

So $|c(G)|$ divides both $20$ and $3$, hence is $1$: $C_G(P) = G$, and $P$ lies in the centre $Z(G)$. Then $G/Z(G)$ is a quotient of $G/P$, which has order $3$ and is cyclic; so $G/Z(G)$ is cyclic and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). An abelian group with a cyclic subgroup $P$ of order $25$ and a subgroup $T$ of order $3$ (by [[grp.actions.cauchy]]) is their internal direct product, since both are normal, they meet in $\lbrace e \rbrace$ and $|PT| = 75$; so $G \cong C_{25} \times C_3$, which is cyclic by [[grp.products.crt]].

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** Exercise 13; [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]]; [[grp.extensions.burnside-normal-complement]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Prove that every group of order $45$ is abelian.

<details>
<summary>Solution</summary>

By Exercise 1, $45$ is forced at $3$ and at $5$, so the Sylow subgroups $P_3$ (order $9$) and $P_5$ (order $5$) are both normal ([[grp.sylow.forced-means-normal]]). Their intersection has order dividing $9$ and $5$, so it is $\lbrace e \rbrace$, and $|P_3 P_5| = 9 \cdot 5 = 45$ by the product formula, so $P_3 P_5 = G$. By [[grp.products.internal-direct-product]], $G \cong P_3 \times P_5$. A group of order $9 = 3^2$ is abelian ([[grp.pgroups.order-p-squared]]), and a group of order $5$ is cyclic. So $G$ is a direct product of abelian groups, hence abelian.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.recognise-a-product-from-inside]].

**Where else.** The order $85$ example [[grp.sylow.eg-order-85]]; [[grp.nilpotent.finite-characterisation]]; [[grp.abelian.primary-decomposition]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims that every group of order $36$ has a normal Sylow $3$-subgroup. Exactly one step is wrong. Which, and why?

> (1) Let $S$ be a Sylow $3$-subgroup of $G$, of order $9$ and index $4$.
> (2) $G$ acts by left multiplication on the four left cosets of $S$. This gives a homomorphism $\varphi: G \to S_4$ whose kernel $K$ is the core of $S$; so $K \le S$ and $K$ is normal in $G$.
> (3) $G/K$ is isomorphic to a subgroup of $S_4$, so $|G/K|$ divides $24$; it also divides $36$; so it divides $12$.
> (4) Hence $|K| \ge 3$, and $K \ne \lbrace e \rbrace$.
> (5) $K$ is a non-trivial normal $3$-subgroup contained in the Sylow $3$-subgroup $S$, so $K = S$.
> (6) So $S$ is normal in $G$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

A normal $3$-subgroup lies in every Sylow $3$-subgroup ([[grp.sylow.p-core]]), but nothing makes it equal to one. Steps (1) to (4) are correct: (2) is [[grp.actions.coset-action]], (3) uses $\gcd(24, 36) = 12$, and (4) follows from $|K| = 36 / |G/K| \ge 36/12$. They show only that $|K|$ is $3$ or $9$.

The claim is false. In $G = C_3 \times A_4$, of order $36$, the Sylow $3$-subgroups are $C_3 \times T$ with $T$ one of the four subgroups of order $3$ of $A_4$, so $n_3 = 4$. The core of each is $C_3 \times \lbrace e \rbrace$, of order $3$. What the argument does prove is that every group of order $36$ has a normal subgroup of order $3$ or $9$, and so is not simple.

**Techniques.** [[tech.compare-the-order-with-n-factorial]], [[tech.act-on-cosets]].

**Where else.** [[grp.sylow.normal-core-of-a-sylow]], which gives exactly the bound of step (4); Exercise 11; [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.10 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $|G| = p^a m$ with $a \ge 1$ and $1 \le m < p$. The lines below, in the right order, prove that a Sylow $p$-subgroup of $G$ is normal. Two lines do not belong. Give the order and name the two.

- **A.** That number $m!$ is the product $1 \cdot 2 \cdots m$ of numbers less than $p$; as $p$ is prime, $p \nmid m!$, and so $p \nmid |G/K|$.
- **B.** Let $S$ be a Sylow $p$-subgroup of $G$; it has $m$ left cosets.
- **C.** Since $m < p$, $m$ divides $p - 1$.
- **D.** Since $K \le S$ and $|S| = p^a$, $K = S$, so $S$ is normal in $G$.
- **E.** Since $|G/K| = p^a m / |K|$ is not divisible by $p$, $p^a$ divides $|K|$.
- **F.** Left multiplication on those cosets gives a homomorphism $G \to S_m$ whose kernel $K$ is the core of $S$; so $K \le S$ and $K$ is normal in $G$.
- **G.** By the first isomorphism theorem $G/K$ is isomorphic to a subgroup of $S_m$, so $|G/K|$ divides $m!$.
- **H.** The kernel $K$ has index $n_p$ in $G$.

<details>
<summary>Solution</summary>

**Answer.** B, F, G, A, E, D. Lines C and H do not belong.

B introduces $S$ and its cosets; F builds the action on them; G turns its kernel into a divisibility; A starts from the number $m!$ that G ends with; E starts from the non-divisibility that A ends with; D concludes. Line C is false in general ($m = 4$, $p = 7$). Line H is not justified and is false in general: the index of the kernel is $|G/K|$, which divides $m!$ and has nothing to do with $n_p$ in general. In this situation $K = S$, so $[G:K] = m$, while $n_p = 1$; H fails whenever $m > 1$. (When $m = 1$ it holds by accident, since then $K = S = G$ and both numbers are $1$; it is still not a step of the proof.)

**Techniques.** [[tech.act-on-cosets]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** [[grp.sylow.index-below-p.proof-core-of-the-sylow]], which is this proof; [[grp.actions.smallest-prime-index]]; [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Let $|G| = 108$ and let $S$ be a Sylow $3$-subgroup of $G$. What orders can the core of $S$ have? Give a group for each possible order.

<details>
<summary>Solution</summary>

**Answer.** $9$ or $27$. The core has order $27$ in $C_{108}$, and order $9$ in $C_3 \times C_3 \times A_4$.

$108 = 2^2 \cdot 3^3$, so $|S| = 27$ and $[G : S] = 4$. The quotient of $G$ by the core $K$ embeds in $S_4$ ([[grp.actions.n-factorial]]), so $|G/K|$ divides $\gcd(108, 24) = 12$. Hence $|K| \ge 9$. As $K \le S$, $|K|$ divides $27$, so $|K| \in \lbrace 9, 27 \rbrace$. (This is [[grp.sylow.normal-core-of-a-sylow]] with $a = 3$ and $e = 1$, since the largest power of $3$ dividing $4! = 24$ is $3$.)

Both happen. In the abelian group $C_{108}$ every subgroup is normal, so $K = S$, of order $27$. In $C_3 \times C_3 \times A_4$ the Sylow $3$-subgroups are $C_3 \times C_3 \times T$ with $T$ one of the four subgroups of order $3$ of $A_4$, and their intersection, the core, is $C_3 \times C_3 \times \lbrace e \rbrace$, of order $9$. In particular every group of order $108$ has a normal subgroup of order $9$ or $27$, although $108$ is forced at no prime (Exercise 1).

**Techniques.** [[tech.compare-the-order-with-n-factorial]], [[tech.act-on-cosets]].

**Where else.** Exercise 9; [[grp.sylow.no-simple-below-60]]; [[grp.sylow.simple-of-order-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $|G| = 48$. Prove that $G$ has a normal subgroup of order $16$ or of order $8$. Prove further that if no subgroup of order $16$ is normal, then $G$ has a normal subgroup $K$ of order exactly $8$ with $G/K \cong S_3$.

<details>
<summary>Solution</summary>

$48 = 2^4 \cdot 3$, so a Sylow $2$-subgroup has order $16$ and $n_2$ divides $3$ and is odd: $n_2 \in \lbrace 1, 3 \rbrace$. If $n_2 = 1$, the Sylow $2$-subgroup is a normal subgroup of order $16$.

Suppose $n_2 = 3$, with Sylow $2$-subgroups $P_1, P_2, P_3$. Conjugation permutes them, giving a homomorphism $\psi : G \to S_3$ with kernel $K = N_G(P_1) \cap N_G(P_2) \cap N_G(P_3)$, a normal subgroup ([[grp.sylow.sylow-count-factorial]]). Since $[G : N_G(P_i)] = n_2 = 3$ ([[grp.sylow.counting]]), $|N_G(P_i)| = 16 = |P_i|$, so $N_G(P_i) = P_i$, and $K = P_1 \cap P_2 \cap P_3$.

- *Upper bound.* $K \le P_1 \cap P_2$, a proper subgroup of $P_1$ because $P_1 \ne P_2$ have the same order. So $|K|$ is a proper divisor of $16$: $|K| \le 8$.
- *Lower bound.* The action on the three Sylow subgroups is transitive ([[grp.sylow.conjugacy]]), so the image $\psi(G) \cong G/K$ is a subgroup of $S_3$ with an orbit of size $3$; its order is divisible by $3$, so it is $3$ or $6$, and $|K| = 48/|G/K|$ is $16$ or $8$.

Together, $|K| = 8$ and $|G/K| = 6$, so $\psi$ maps $G$ onto $S_3$ and $G/K \cong S_3$. This also shows the first statement in this case. For example, $S_4 \times C_2$ and $GL_2(\mathbb{F}_3)$ both have order $48$ and $n_2 = 3$, and in both the three Sylow $2$-subgroups meet in a subgroup of order $8$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.act-by-conjugation-on-subgroups]], [[tech.show-normal-as-a-kernel]].

**Where else.** The lesson on counting elements, where a group of order $12$ acts on its four Sylow $3$-subgroups; [[grp.sylow.simple-of-order-60]]; [[grp.sylow.p-core]], since here $K$ is the $2$-core of $G$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Prove that every group of order $561 = 3 \cdot 11 \cdot 17$ is cyclic.

<details>
<summary>Solution</summary>

By the order $561$ example [[grp.sylow.eg-order-561]], the order is forced at $11$ and at $17$, so the Sylow subgroups $P_{11}$ and $P_{17}$ are normal ([[grp.sylow.forced-means-normal]]), cyclic of prime order, and meet in $\lbrace e \rbrace$. The arithmetic at $3$ allows $n_3 = 187$, so more is needed. Two routes follow.

*Route 1: a central subgroup with cyclic quotient.* Let $N = P_{11} P_{17}$. It is a subgroup because $P_{17}$ is normal, it has order $187$ by the product formula, and it is normal, since $g N g^{-1} = (g P_{11} g^{-1})(g P_{17} g^{-1}) = N$. It is the internal direct product $P_{11} \times P_{17} \cong C_{11} \times C_{17}$, which is cyclic ([[grp.products.crt]]). Let $G$ act on $N$ by conjugation, giving a homomorphism $G \to \mathrm{Aut}(N)$ with kernel $C_G(N)$ ([[grp.homs.n-over-c]]). By [[grp.homs.aut-of-cyclic]], $|\mathrm{Aut}(N)|$ is the number of units modulo $187$, which is $10 \cdot 16 = 160$. Since $N$ is abelian, $N \le C_G(N)$, so $|G / C_G(N)|$ divides $[G : N] = 3$. As $3 \nmid 160$, $G / C_G(N)$ is trivial, so $N \le Z(G)$. Then $G/Z(G)$ is a quotient of $G/N$, which has order $3$, so $G/Z(G)$ is cyclic and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]).

*Route 2: two cyclic quotients.* $G/P_{17}$ has order $33$, which is forced at $3$ ($11 \equiv 2 \pmod 3$) and at $11$ ($3 \not\equiv 1 \pmod{11}$), so it is cyclic by the argument of the order $85$ example. Likewise $G/P_{11}$ has order $51$, forced at $3$ ($17 \equiv 2 \pmod 3$) and at $17$, so it is cyclic. The homomorphism $G \to G/P_{11} \times G/P_{17}$, $g \mapsto (g P_{11}, g P_{17})$, has kernel $P_{11} \cap P_{17} = \lbrace e \rbrace$. So $G$ is isomorphic to a subgroup of a product of two abelian groups, and is abelian.

*Conclusion.* By either route $G$ is abelian. It has elements of orders $3$, $11$ and $17$ ([[grp.actions.cauchy]]), which commute and have coprime orders, so their product has order $561$ ([[grp.foundations.commuting-coprime-orders]]). So $G$ is cyclic.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.rule-out-cyclic-central-quotient]] (Route 1), [[tech.map-into-a-product-by-components]] (Route 2).

**Where else.** Exercise 7; [[grp.sylow.order-pq]]; [[grp.products.crt]]. Route 2 is the move of [[grp.cosets.poincare]] and [[grp.nilpotent.finite-characterisation]]. The number $561$ satisfies $\gcd(561, \varphi(561)) = \gcd(561, 320) = 1$; a theorem not proved in this library says that every group of order $n$ is cyclic exactly when $\gcd(n, \varphi(n)) = 1$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $p$ be a prime, $k \ge 1$, and $|G| = p^k (4p + 1)$.

(a) List the values of $n_p$ that the counting theorem allows. How does the answer depend on $p$?

(b) For $p = 2$ and $|G| = 18$, which of the allowed values happen?

(c) For $p = 3$ and $|G| = 39$, which happen?

(d) For $p = 5$ and $|G| = 105$, which happen?

(e) What do (b), (c) and (d) suggest, and what would a general answer need?

<details>
<summary>Solution</summary>

**Answer.** (a) $n_p \in \lbrace 1, 4p + 1 \rbrace$ when $p$ is odd; $n_2 \in \lbrace 1, 3, 9 \rbrace$ when $p = 2$. (b) All three. (c) Both. (d) Only $1$.

(a) The index is $4p + 1$, which is prime to $p$. Both $1$ and $4p + 1$ are $1$ modulo $p$. Suppose $4p + 1 = de$ with $1 < d < 4p + 1$ and $d \equiv 1 \pmod p$. Then $e > 1$, and $e \equiv de = 4p + 1 \equiv 1 \pmod p$, so both $d$ and $e$ are at least $p + 1$, and $(p+1)^2 \le 4p + 1$, which says $p^2 \le 2p$, that is $p \le 2$. So for odd $p$ the only values are $1$ and $4p + 1$. For $p = 2$, $4p + 1 = 9 = 3 \cdot 3$, and $1, 3, 9$ are all odd.

(b) In $C_{18}$, $n_2 = 1$. In $S_3 \times C_3$ the elements of order $2$ are $(t, e)$ with $t$ one of the three transpositions, and each Sylow $2$-subgroup has order $2$, so $n_2 = 3$. In $D_9$, of order $18$, the nine reflections each generate a Sylow $2$-subgroup, so $n_2 = 9$.

(c) $39 = 3 \cdot 13$ and $4 \cdot 3 + 1 = 13$. In $C_{39}$, $n_3 = 1$. In the group of maps $x \mapsto ax + b$ modulo $13$ with $a \in \lbrace 1, 3, 9 \rbrace$ (note $3^3 = 27 \equiv 1 \pmod{13}$), the stabiliser of each of the $13$ points is a subgroup of order $3$, and they are distinct, because a map $x \mapsto ax + b$ with $a \ne 1$ fixes exactly one point; so $n_3 = 13$.

(d) $105 = 3 \cdot 5 \cdot 7$, with $n_5 \in \lbrace 1, 21 \rbrace$ and $n_7 \in \lbrace 1, 15 \rbrace$. Distinct subgroups of prime order meet in $\lbrace e \rbrace$, so if both were large there would be $21 \cdot 4 = 84$ elements of order $5$ and $15 \cdot 6 = 90$ of order $7$, $174$ in all, more than $105$. So one of $P_5$, $P_7$ is normal; call it $N$ and the other $R$. Then $NR$ is a subgroup of order $35$. It has index $3$, the smallest prime dividing $105$, so it is normal ([[grp.actions.smallest-prime-index]]). Order $35$ is forced at $5$ and at $7$, so $NR$ is cyclic, as in the order $85$ example, and has exactly one subgroup of order $5$. Every Sylow $5$-subgroup of $G$ is a conjugate of $P_5 \le NR$ and so lies in $NR$. Hence $n_5 = 1$ in every group of order $105$: the value $21$ is allowed and never happens.

(e) The three cases, side by side:

- $p = 2$, order $18$: allowed $1, 3, 9$; all happen.
- $p = 3$, order $39$: allowed $1, 13$; both happen.
- $p = 5$, order $105$: allowed $1, 21$; only $1$ happens.

When $4p + 1$ is a prime $q$, the value $q$ always happens at order $pq$: $p$ divides $q - 1 = 4p$, so there is a non-abelian group of order $pq$ ([[grp.sylow.order-pq]]), in which $n_p = q$. When $4p + 1$ is not prime, as for $p = 5$ ($21 = 3 \cdot 7$), the value may fail to happen. A general answer for every $p$ and every $k$ would need the structure of the groups of order $p^k(4p+1)$, which the counting theorem does not supply; this lesson does not settle it, and the check script checks only the cases above.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.realise-inside-a-concrete-group]] (part (c)), [[tech.count-elements-until-no-room]], [[tech.multiply-by-a-normal-subgroup]], [[tech.use-the-smallest-prime-divisor]], [[tech.tabulate-and-guess]].

**Where else.** [[grp.sylow.false-every-allowed-count-occurs]]; [[grp.sylow.false-unforced-means-not-normal]]; [[grp.sylow.order-pqr]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.15 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 15.** (a) Find the smallest $n > 1$ that is not a prime power and is forced at no prime. (b) Find the smallest $n > 1$ such that some group $G$ of order $n$ has no normal Sylow $p$-subgroup for any prime $p$ dividing $n$, and give such a group.

<details>
<summary>Solution</summary>

**Answer.** (a) $12$. (b) $24$, with $S_4$.

(a) The orders below $12$ that are not prime powers are $6, 10$: $6 = 3 \cdot 2$ is forced at $3$ ($2 \not\equiv 1 \pmod 3$), and $10 = 5 \cdot 2$ is forced at $5$. And $12$ is forced at neither prime (Case 2 of the opening pair).

(b) A group of prime power order $p^a > 1$ is its own Sylow $p$-subgroup, which is normal. For every other order below $24$ except $12$, part (a) and the list in [[grp.sylow.eg-unforced-orders]] (whose first two entries are $12$ and $24$) show that the order is forced at some prime, and then that Sylow subgroup is normal. So only order $12$ remains. Let $|G| = 12$ with $n_3 \ne 1$, so $n_3 = 4$. Four subgroups of order $3$, any two meeting in $\lbrace e \rbrace$, hold $4 \cdot 2 = 8$ elements of order $3$. A Sylow $2$-subgroup has $4$ elements, none of order $3$, so it lies among the $12 - 8 = 4$ remaining elements; there is room for only one, so $n_2 = 1$. Hence every group of order $n$ with $1 < n < 24$ has a normal Sylow $p$-subgroup for some prime $p$ dividing $n$.

In $S_4$ the Sylow $3$-subgroups are the four subgroups generated by $3$-cycles, so $n_3 = 4$; and the Sylow $2$-subgroups, of order $8$, are the three copies of $D_4$ that stabilise the three ways of splitting $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs, so $n_2 = 3$. Neither Sylow subgroup is normal.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.count-elements-until-no-room]].

**Where else.** [[grp.classification.order-12]]; [[grp.sylow.eg-sylow-subgroups-of-s4]]; [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.forcing-a-normal-sylow.16 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 16.** Let $p \ne q$ be primes and $a, b \ge 1$. Prove that every group of order $p^a q^b$ has a normal Sylow $p$-subgroup if and only if $p^a q^b$ is forced at $p$. Then show that "$q^b$" cannot be replaced by an arbitrary $m$ prime to $p$.

<details>
<summary>Solution</summary>

*If.* This is [[grp.sylow.forced-means-normal]].

*Only if.* Suppose $p^a q^b$ is not forced at $p$. The divisors of $q^b$ are the powers $q^j$, so $q^j \equiv 1 \pmod p$ for some $1 \le j \le b$. Let $F$ be a field with $q^j$ elements; one exists for every prime power, by a theorem of field theory that this group-theory library does not prove. Its multiplicative group is cyclic of order $q^j - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]), and $p$ divides $q^j - 1$, so there is $\zeta \in F$ of multiplicative order $p$. Let the cyclic group $C_{p^a} = \langle c \rangle$ act on the additive group of $F$ by $c^i \cdot x = \zeta^i x$; this is well defined because $\zeta^{p^a} = 1$, and each $\zeta^i$ acts by an automorphism of $(F, +)$. Form the semidirect product $H = F \rtimes C_{p^a}$ ([[grp.products.semidirect-product]]): its elements are pairs $(x, i)$ with $x \in F$, $i \in \mathbb{Z}/p^a$, multiplied by $(x, i)(y, l) = (x + \zeta^i y, i + l)$. It has order $q^j p^a$. Let $G = H \times C_{q^{b-j}}$, of order $p^a q^b$.

The subgroup $P = \lbrace ((0, i), e) \rbrace$ has order $p^a$, so it is a Sylow $p$-subgroup. Conjugate $((0, 1), e)$ by $((x, 0), e)$ with $x \ne 0$: since $(x, 0)^{-1} = (-x, 0)$,

$$(x, 0)(0, 1)(-x, 0) = (x, 1)(-x, 0) = (x - \zeta x, 1) = ((1 - \zeta) x, 1),$$

and $(1 - \zeta) x \ne 0$ because $\zeta \ne 1$ and $F$ is a field. So the conjugate is not in $P$, and $P$ is not normal.

*The restriction to prime powers is needed.* For $p = 5$ and $m = 6$, the order $30$ is not forced at $5$, yet every group of order $30$ has a normal Sylow $5$-subgroup ([[grp.sylow.false-unforced-means-not-normal]]). The construction above fails there because the divisor $6 \equiv 1 \pmod 5$ is not the size of a field.

*Instances.* With $p = 3$, $q^j = 4$, $a = 1$, $b = 2$ the construction gives $A_4$ ($n_3 = 4$). With $p = 2$, $q = 3$, $a = j = 1$, $b = 2$ it gives $S_3 \times C_3$ ($n_2 = 3$); with $a = 2$, $b = j = 1$ it gives the group $C_3 \rtimes C_4$ of order $12$, in which $n_2 = 3$. With $p = 5$, $q^j = 16$ it gives the group of Exercise 5, and with $p = 13$, $q^j = 27$ a group of order $351$ with $n_{13} = 27$.

**Techniques.** [[tech.ask-for-the-converse]], [[tech.build-a-semidirect-product]].

**Where else.** Exercises 5 and 6; [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]]; [[grp.products.holomorph]].

</details>

## Techniques in this lesson

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$.** The whole of the arithmetic test. Used in the proof that a forced order has a normal Sylow subgroup, in Proof A of each of the next two theorems, in the opening pair, in the examples of orders $75$, $85$, $9982$, $561$ and $30$, and in Exercises 1, 2, 3, 5, 8, 12, 13 and 14. Where else: [[grp.sylow.order-pq]], [[grp.sylow.order-p2q]], [[grp.sylow.no-simple-below-60]].

**[[tech.show-normal-by-uniqueness]]: the only subgroup of its order is normal.** Used in the proof that a forced order has a normal Sylow subgroup, in tool 2 of the toolkit, and in the last step of the false statement about order $30$, where a subgroup of order $5$ is the only one in a cyclic normal subgroup. Where else: [[grp.sylow.normal-iff-unique]], [[grp.homs.characteristic-subgroup]].

**[[tech.use-the-smallest-prime-divisor]]: index the smallest prime.** Used in Proof B for order $p q^k$, tool 3 of the toolkit (proved there from the factorial bound), the order $75$ example and Exercise 14(d). Where else: [[grp.actions.smallest-prime-index]], [[grp.cosets.index-two-normal]], [[grp.sylow.order-pqr]].

**[[tech.act-on-cosets]] and [[tech.compare-the-order-with-n-factorial]]: let $G$ permute the cosets of a subgroup and compare $|G|$ with $k!$.** Used in the theorem on the core of a Sylow subgroup, Proof B for index below $p$, tool 4, and Exercises 9, 10 and 11. The factorial comparison without cosets, on the set of Sylow subgroups, is the theorem that many Sylow subgroups give a map to $S_k$. Where else: [[grp.actions.n-factorial]], [[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]].

**[[tech.act-by-conjugation-on-subgroups]] and [[tech.show-normal-as-a-kernel]]: let $G$ permute its Sylow subgroups and take the kernel.** Used in the theorem on maps to $S_k$, tool 1, and Exercise 12. Where else: [[grp.sylow.counting]], [[grp.sylow.simple-of-order-60]], and the action of a group of order $12$ on its four Sylow $3$-subgroups in the lesson on counting elements.

**[[tech.act-on-normal-subgroup-by-automorphisms]] and [[tech.rule-out-cyclic-central-quotient]]: coprimality with $|\mathrm{Aut}(N)|$ makes $N$ central.** Used in Exercises 7 and 13 (Route 1). Where else: [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]], [[grp.homs.n-over-c]].

**[[tech.map-into-a-product-by-components]].** Exercise 13, Route 2: $G$ embeds in the product of its quotients by two normal subgroups that meet only in the identity. Where else: [[grp.products.crt]], [[grp.cosets.poincare]].

**[[tech.recognise-a-product-from-inside]] and [[tech.multiply-by-a-normal-subgroup]].** Exercise 8, the order $85$ example, and Exercises 2 and 14(d). Where else: [[grp.products.internal-direct-product]], [[grp.sylow.order-pqr]].

**[[tech.realise-inside-a-concrete-group]]: affine maps over a finite field.** Exercises 5, 6 and 14(c), where a group is built as maps $x \mapsto ax + b$ so that its Sylow subgroups can be computed. Where else: [[grp.sylow.eg-affine-maps]], [[grp.zoo.a4]].

**[[tech.build-a-semidirect-product]].** Exercise 16, which builds $F \rtimes C_{p^a}$ from an element of order $p$ in the multiplicative group of a finite field. Where else: [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]], [[grp.products.holomorph]].

**[[tech.count-elements-until-no-room]].** The false statement about order $30$, Exercises 14(d) and 15. It is the subject of the lesson on counting elements. Where else: [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]].

**[[tech.tabulate-and-guess]], [[tech.search-the-small-groups-first]] and [[tech.ask-for-the-converse]].** The list of unforced orders, Exercise 14(e), Exercise 15, and Exercise 16, which proves the converse of the arithmetic test for orders $p^a q^b$. Where else: [[grp.classification.order-up-to-15]], [[grp.sylow.false-every-allowed-count-occurs]].

Exercise 4 uses none of these: it compares lists of divisors directly.

## Connections

- **What the lesson uses.** The Sylow theorems in collected form ([[grp.sylow.sylow-theorems]]), above all the counting theorem ([[grp.sylow.counting]]) and the link between normality and uniqueness ([[grp.sylow.normal-iff-unique]]); and from the cluster on actions, the coset action and its factorial bound ([[grp.actions.coset-action]], [[grp.actions.n-factorial]], [[grp.actions.smallest-prime-index]]).
- **What is a special case of what.** Index below $p$ is a special case of "forced", and order $p q^k$ is a special case of index below $p$. Order $p q^k$ with $k = 1$ is the first part of [[grp.sylow.order-pq-structure]]. The theorem on maps to $S_k$ is [[grp.actions.n-factorial]] applied to the normaliser of a Sylow subgroup.
- **What uses it.** The classification of groups of small order ([[grp.classification.order-up-to-15]], [[grp.classification.order-30]]); the proof that no non-abelian simple group has order below $60$ ([[grp.sylow.no-simple-below-60]]), which starts by discarding every forced order; [[grp.sylow.order-p2q]] and [[grp.sylow.order-pqr]], which begin where the arithmetic stops.
- **What it is easily confused with.** "Not forced" is not "some group has a non-normal Sylow subgroup" (order $30$). A subgroup of prime index need not be normal unless the prime is the smallest. The factorial test proves a core non-trivial but not equal to the Sylow subgroup (Exercise 9). Each has a false statement or exercise above with a witness.
- **Where the arithmetic test is exact.** By Exercise 16, for orders $p^a q^b$ the test at $p$ decides the matter: forced at $p$ exactly when every group of that order has a normal Sylow $p$-subgroup. With three or more primes it is not exact. No connection outside group theory was looked for.

## Check record

**Before attack.** The lesson was written and its concrete claims scripted; no unit had been attacked.

**Attack, round 1 (5 December 2026).** One attacking agent, given only the lesson file, read the whole lesson unit by unit: the front matter, the opening pair, the definition, the six theorems and their proofs, the five examples, the five false statements, Exercises 1 to 16, the techniques section, the connections and this record. It re-derived every proof and solution by hand and recomputed the numbers with its own scripts, including Sylow counts and cores in the permutation groups the lesson names. It found no false mathematical claim. Counts: error 0, gap 0, unclear 3, nit 6; 9 objections in all. Each was checked again by the writer before it was answered.

1. *Front matter, `assumes` (nit).* Six units cited in proofs and solutions were missing ([[grp.sylow.existence]], [[grp.sylow.order-pq]], [[grp.cosets.index-two-normal]], [[grp.foundations.commuting-coprime-orders]], [[grp.actions.cauchy]], [[grp.pgroups.order-p-squared]]), and three reasons misattributed uses. Accepted: the six were added with reasons, together with [[grp.cosets.product-formula]], used in the same way and not listed; the reason for [[grp.products.crt]] no longer cites Exercise 8, the reason for [[grp.products.internal-direct-product]] cites Exercise 7 in place of Exercise 2, and the reason for [[grp.actions.smallest-prime-index]] now names the order $75$ example and Exercise 14(d).
2. *Exercise 10, line H (nit).* With $m = 1$, line H holds by accident. Accepted: the solution now says H is not justified and false in general, fails whenever $m > 1$, and holds only by accident when $m = 1$.
3. *Exercise 15(b) (unclear).* Read literally, the trivial group satisfies the condition. Accepted: part (b) now asks for the smallest $n > 1$.
4. *Exercise 16, instances (unclear).* The instance $S_3 \times C_3$ did not state $a$. Accepted: it now reads $a = j = 1$.
5. *Techniques section (nit).* The sentence joining [[tech.realise-inside-a-concrete-group]] and [[tech.build-a-semidirect-product]] matched no exercise's own list. Accepted: the sentence is split (realise inside a concrete group for Exercises 5, 6 and 14(c); semidirect product for Exercise 16), and Exercise 14's Techniques line now lists realise inside a concrete group for part (c).
6. *Check record (nit).* The record said the script checks that $187$ is forced where a solution says so, and no solution says so. Accepted: the claim is dropped from the record and the assertion from the script; the script now asserts, for Exercise 13, $\varphi(187) = 160$ and $3 \nmid 160$, which the solution does use.
7. *False statement that unforced means not normal (nit).* "The only general information about $n_p$" overlooked $n_p = [G : N_G(P)]$. Accepted: it now reads "the only information about $n_p$ that the Sylow theorems supply from the order alone".
8. *Paragraph comparing the proofs (unclear).* "The last three theorems" and "both pairs" were ambiguous. Accepted: the paragraph now names the two theorems with Proofs A and B and the theorem on the core with its one proof.
9. *Exercise 2, Techniques line (nit).* [[tech.multiply-by-a-normal-subgroup]] was listed, but the solution of (b) built a cyclic subgroup from generators. Accepted, by changing the solution: (b) now forms $P_7 P_{23}$ and then $N = P_7 P_{23} P_{31}$ as products with normal subgroups, computes their orders with the product formula, and then shows $N$ cyclic by the generator argument. It no longer needs [[grp.cosets.index-two-normal]].

Open after round 1: none. Rejected: none. Disputed: none.

**Units whose text changed after round 1:** [[grp.sylow.order-p-times-q-power.proof-smallest-prime-index]] (the comparing paragraph, which sits inside this unit), [[grp.sylow.false-unforced-means-not-normal]], [[x.grp.sylow.forcing-a-normal-sylow.02]], [[x.grp.sylow.forcing-a-normal-sylow.10]], [[x.grp.sylow.forcing-a-normal-sylow.14]] (Techniques line only), [[x.grp.sylow.forcing-a-normal-sylow.15]], [[x.grp.sylow.forcing-a-normal-sylow.16]]. Outside the units, the front matter, the techniques section and this record changed. The changed units have not yet been re-examined by an attacker; a second round on them is to follow. (It followed: see round 2.) Every unit is marked `attacked` because the round 1 attacker read and examined all of them.

**Attack, round 2 (5 December 2026).** A fresh attacking agent, given only the lesson file, examined the seven units changed after round 1 (Proof B for order $p q^k$ with the comparing paragraph, the false statement that unforced means not normal, and Exercises 2, 10, 14 (Techniques line), 15 and 16), the front matter (every `assumes` id, and each reason against the text), the techniques section and this record. It re-derived Proof B for order $p q^k$, the comparing paragraph, the order $30$ false statement and the solutions of Exercises 2, 10, 15 and 16, and recomputed with its own scripts the divisor lists and residues of Exercise 2(a), the facts quoted about unforced orders, the Sylow counts of the four groups of order $30$, of $S_3 \times C_3$, $D_9$ and $S_4$, the five instances of the construction of Exercise 16, and the facts the comparing paragraph quotes about $108$, $5^a \cdot 4$ and $1426$. It found the round 1 fixes present and effective, no false mathematical claim and no gap. Counts: error 0, gap 0, unclear 0, nit 9; 9 objections in all. Each was checked again by the writer before it was answered.

1. *Front matter, reason for [[grp.sylow.sylow-theorems]] (nit).* "Every proof and solution" was too strong: Exercises 1, 4 and 15(a) and tools 1, 3 and 4 use no Sylow theorem. Accepted: the reason now says "Most proofs and solutions".
2. *Front matter, reason for [[grp.sylow.normal-iff-unique]] (nit).* Not every proof and example uses it, and two proofs use the other direction, normal hence unique. Accepted: the reason now says it turns $n_p = 1$ into normality, and normality into uniqueness, in the proofs, examples and solutions that conclude a Sylow subgroup is normal or unique.
3. *Front matter, reason for [[grp.sylow.counting]] (nit).* The solutions of Exercises 7 and 8 list no divisors. Accepted, and the writer found that the solutions of Exercises 1 and 4 are arithmetic about the definition and do not use the counting theorem either: the reason now names Exercises 2, 3, 5, 6 and 12 to 16, says that Exercises 7 and 8 use the counting theorem through the order $75$ example and the theorem that a forced order has a normal Sylow subgroup, and that Exercises 1 and 4 are arithmetic only.
4. *Front matter, reason for [[grp.products.crt]], and Exercise 8 (nit).* The closing parenthetical of Exercise 8, naming $C_{45}$ and $C_3 \times C_3 \times C_5$, used CRT and the two groups of order $9$, which is more than [[grp.pgroups.order-p-squared]] gives. Accepted, by the second proposed fix: the parenthetical is dropped, since the exercise asks only that $G$ be abelian.
5. *Front matter, existence of finite fields (nit).* Exercises 5 and 16 take a field with $16$ or $q^j$ elements, and no unit of the library supplies one. Accepted: the library has no such unit, so Exercise 5 now gives $\mathbb{F}_2[t]/(t^4 + t + 1)$ with a proof that $t^4 + t + 1$ is irreducible over $\mathbb{F}_2$, Exercise 16 says that a field with $q^j$ elements exists by a theorem of field theory that this library does not prove, and both say that this dependency lies outside the group-theory library; the reason for [[grp.abelian.finite-subgroup-of-field-cyclic]] says the same. The script now asserts the irreducibility arithmetic and that every non-zero element of its $16$-element ring is invertible.
6. *Proof B for order $p q^k$, Uses line (nit).* The body cites [[grp.cosets.lagrange]] and the *Uses.* line omitted it. Accepted: added.
7. *The paragraph comparing the proofs (nit).* "Only the coset action and Lagrange's theorem" omitted a subgroup of the right index, the first isomorphism theorem, and [[grp.sylow.normal-iff-unique]] for uniqueness. Accepted: the sentence now names all of these and keeps "not the counting theorem".
8. *Exercise 15(b), closing sentence (nit).* "Every group of order less than $24$" included the trivial group. Accepted: it now reads "every group of order $n$ with $1 < n < 24$ has a normal Sylow $p$-subgroup for some prime $p$ dividing $n$". The script now asserts that every order $n$ with $1 < n < 24$ other than $12$ is a prime power or forced at some prime.
9. *This record (nit).* Round 1's item 6 says the script asserts $3 \nmid 160$, which the **Script** paragraph did not repeat; and round 1's item 7 had a label that could be confused with the example on unforced orders. Accepted: the script does assert $3 \nmid 160$ (and $3 \nmid 20$), and the **Script** paragraph now says so; round 1's item 7 is relabelled "False statement that unforced means not normal".

Open after round 2: none. Rejected: none. Disputed: none.

**Units whose text changed after round 2:** [[grp.sylow.order-p-times-q-power.proof-smallest-prime-index]] (its *Uses.* line and the comparing paragraph inside it), [[x.grp.sylow.forcing-a-normal-sylow.05]], [[x.grp.sylow.forcing-a-normal-sylow.08]], [[x.grp.sylow.forcing-a-normal-sylow.15]], [[x.grp.sylow.forcing-a-normal-sylow.16]]. Outside the units, the front matter and this record changed. There is no third round: these changes have not been re-examined by an attacker. They stay marked `attacked` because the round 1 attacker examined all of them and the round 2 attacker examined Proof B for order $p q^k$ and Exercises 15 and 16 again; but the edits made after round 2 rest on the writer's check and the script alone.

**Script.** `checks/forcing_a_normal_sylow.py` asserts, naming the unit beside each block:

- the opening pair: the allowed values at orders $15$ and $12$, $n_3(A_4) = 4$, $n_2(A_4) = 1$, $n_2(D_6) = 3$, $n_3(D_6) = 1$;
- that the two forms of the definition of "forced" agree for every $n \le 2000$; that orders $p^a m$ with $m < p$ and $p q^k$ with $p < q$ are forced, for primes below $60$ and small exponents;
- the arithmetic of the examples of orders $75$ (and $n_3(C_{75}) = 1$), $85$, $9982$ (divisor lists, residues, $7 \mid 1426!$) and $561$ (divisor lists, residues, $\varphi(187) = 160$ and $3 \nmid 160$), and the residues quoted for $105$ and $10000$;
- the list of unforced orders: its first twelve terms, eleven up to $100$, the first odd one $105$, the count $569$ for $n \le 10000$ and $568$ for $n < 10000$;
- the witnesses to the false statements: the allowed values at order $30$ and $n_2, n_3, n_5$ for $C_{30}$, $D_{15}$, $S_3 \times C_5$, $D_5 \times C_3$; $A_4$ and $S_3$, and the two minimality claims below $12$; the core of a subgroup of order $2$ in $S_3$, the conjugation $(1\,3)(1\,2)(1\,3) = (2\,3)$ and $\gcd(6, 3!) = 6$; the core of a subgroup of order $2$ in $C_6$ and the minimality claim for orders up to $5$;
- the answers to Exercises 1, 2 (including the orders $161$ and $4991$ and the index $2$ in (b)), 3 (the missing step, for all primes $p < q < 2000$), 4 (part (a) for every $n < 1500$), 5 (the group of order $80$, built on $\mathbb{F}_2[t]/(t^4 + t + 1)$, with $n_5 = 16$; that $t^4 + t + 1$ has no root in $\mathbb{F}_2$, that $(t^2 + t + 1)^2 = t^4 + t^2 + 1$, that $t^2 + t + 1$ is the only irreducible quadratic, and that every non-zero element of the quotient is invertible), 6 (the group of order $75$ with $n_3 = 25$), 9 ($C_3 \times A_4$: $n_3 = 4$, core of order $3$), 10 (the counterexample $m = 4$, $p = 7$ to line C, that $p \nmid m!$ for $m < p$, and an instance, $C_{28}$ at $7$, where $[G:K] = 4$ while $n_7 = 1$), 11 (cores of orders $27$ and $9$), 12 ($S_4 \times C_2$ and $GL_2(\mathbb{F}_3)$: $n_2 = 3$ and the intersection of the three Sylow $2$-subgroups of order $8$), 14 (part (a) for every prime below $20000$; $n_2$ in $C_{18}$, $S_3 \times C_3$, $D_9$; $n_3 = 13$ in the group of order $39$; the arithmetic of order $105$), 15 ($S_4$, that $12$ is the smallest unforced order, and that every order $n$ with $1 < n < 24$ other than $12$ is a prime power or forced at some prime) and 16 (the instances $A_4$, $S_3 \times C_3$ built as $\mathbb{F}_3 \rtimes C_2$ times $C_3$, $C_3 \rtimes C_4$, the groups of orders $80$ and $351$, and that $p q^b$ is forced at $p$ exactly when no $q^j$, $1 \le j \le b$, is $1$ modulo $p$, for primes below $40$).

For Exercises 7, 8 and 13 the concrete claims are arithmetic (the divisor lists that make $45$, $75$, $33$, $51$ and $561$ forced where the solutions say, and $\varphi(25) = 20$ and $\varphi(187) = 160$, with $3 \nmid 20$ and $3 \nmid 160$), and the script asserts all of it; the arguments themselves are proofs and are not checked by the script. The theorems and proofs are not marked `script`: the script checks some of their instances, not their statements.
