---
id: lesson.grp.sylow.no-simple-below-60
title: No non-abelian simple group of order less than 60
cluster: grp.sylow
state: draft
assumes:
  - id: grp.homs.simple-group
    reason: Every statement of the lesson is about simple groups; the definition (a non-trivial group whose only normal subgroups are the trivial subgroup and itself) is used in every proof.
  - id: grp.sylow.sylow-theorems
    reason: Every proof and solution takes from the collected Sylow theorems that the Sylow p-subgroups are the subgroups of order the full power of p, that they exist and are conjugate, and that n_p divides the index and is 1 modulo p.
  - id: grp.sylow.counting
    reason: The lemma on the normaliser of a Sylow intersection counts the Sylow subgroups inside the normaliser; the lemma on one normaliser inside another uses n_q = [G:N_G(Q)]; and every solution that lists the allowed values of n_p uses the counting theorem.
  - id: grp.sylow.conjugacy
    reason: Part 2 of the theorem that a simple group acts by even permutations, and the opening pair, use that conjugation is transitive on the Sylow subgroups, so that the action is not trivial.
  - id: grp.sylow.normal-iff-unique
    reason: Turns n_p = 1 into a normal Sylow subgroup in Proofs A and B of the main theorem and in the solutions of Exercises 1, 8, 12 and 17.
  - id: grp.sylow.forced-means-normal
    reason: Step (b) of Proof A of the main theorem, the order 40 in Proof B, and the solution of Exercise 17 exclude every order that is forced at some prime.
  - id: grp.sylow.eg-unforced-orders
    reason: Step (b) of Proof A takes from it that the orders below 60 forced at no prime and not prime powers are 12, 24, 30, 36, 48 and 56; the table checks the same list again.
  - id: grp.sylow.sylow-count-factorial
    reason: Part 2 of Proof A that a simple group acts by even permutations, steps (c) and (d) of Proof A of the main theorem, the opening pair, the order 324 example and the solutions of Exercises 1 and 8 use the map to S_k given by k > 1 Sylow subgroups and the factorial bound on its image.
  - id: grp.sylow.normal-core-of-a-sylow
    reason: Proof B of the prime-power test reads that test off the theorem on the core of a Sylow subgroup.
  - id: grp.sylow.counting-mod-higher-power
    reason: Part 3 of the lemma on the normaliser of a Sylow intersection uses its part 2 with j = 2.
  - id: grp.sylow.elements-of-order-p
    reason: The order 3393 example and the solutions of Exercises 8 and 11 count n_p (p - 1) elements of order p when p divides the order once, and use that subgroups of prime order meet trivially.
  - id: grp.sylow.order-pq-structure
    reason: Proof B of the main theorem disposes of the orders pq by its normal Sylow subgroup for the larger prime.
  - id: grp.sylow.order-p2q
    reason: Proof B of the main theorem disposes of the orders p^2 q.
  - id: grp.sylow.order-pqr
    reason: Proof B of the main theorem disposes of the orders 30 and 42, and the solution of Exercise 17 of the order 105.
  - id: grp.sylow.order-30
    reason: Step (e) of Proof A of the main theorem, and the false statement on passing every factorial test, which takes from it that no group of order 30 is simple.
  - id: grp.sylow.order-12
    reason: The false statement that a group which is not simple has a normal Sylow subgroup uses part 1 of it to show that order 24 is the least order of a non-trivial witness, and the solution of Exercise 7 uses part 1 of it for step (6).
  - id: grp.sylow.mersenne-order
    reason: Step (f) of Proof A and the order 56 in Proof B of the main theorem, the false statement on passing every factorial test and the Connections, which take from it that no group of order 56 is simple, and the solution of Exercise 17.
  - id: grp.sylow.index-below-p
    reason: The family of orders p^a m with m < p in Proof B of the main theorem.
  - id: grp.pgroups.centre-nontrivial
    reason: Step (a) of Proof A of the main theorem, and the prime-power family of Proof B, show that a group of order p^a with a at least 2 is not simple.
  - id: grp.actions.cauchy
    reason: Proof A of the theorem on order twice an odd number takes an element of order 2; step (a) of Proof A of the main theorem takes a subgroup of order p; the false statement on "non-abelian" uses it to show that an abelian simple group has prime order.
  - id: grp.actions.n-factorial
    reason: Part 1 of Proof A that a simple group acts by even permutations starts from the homomorphism to S_n given by the action on n cosets, with kernel the core, and adds simplicity to it.
  - id: grp.actions.coset-action
    reason: Part 1 of the theorem that a simple group acts by even permutations, Proof A of the prime-power test and the solutions of Exercises 3, 6, 13 and 18 let G act on the left cosets of a subgroup, with kernel the core.
  - id: grp.actions.smallest-prime-index
    reason: Part 1 of the lemma on the normaliser of a Sylow intersection uses that a subgroup of index p in a p-group is normal.
  - id: grp.permutations.sign
    reason: Proof A of the theorem on order twice an odd number and both proofs that a simple group acts by even permutations use that the sign is a homomorphism and that a product of k transpositions has sign (-1)^k.
  - id: grp.permutations.alternating-group
    reason: The theorem that a simple group acts by even permutations concludes that the image lies in A_n, of order n!/2.
  - id: grp.permutations.cayley
    reason: Proof A of the theorem on order twice an odd number and the solution of Exercise 15 let G act on itself by left multiplication.
  - id: grp.permutations.an-simple
    reason: The solutions of Exercises 11 and 13 use that A_6 is simple.
  - id: grp.permutations.a5-simple
    reason: The main theorem is sharp because A_5 is simple; the find-the-flaw Exercise 7 and Exercises 17 and 18 use it.
  - id: grp.homs.kernel-normal
    reason: Every proof that produces a normal subgroup as the kernel of an action or of the sign.
  - id: grp.homs.first-isomorphism
    reason: Turns an injective action into an isomorphism onto a subgroup of S_n or A_n, and the kernel of the sign into a subgroup of index 1 or 2.
  - id: grp.cosets.lagrange
    reason: Used throughout for orders of subgroups, images and quotients.
  - id: grp.cosets.index-multiplicative
    reason: Part 2 of the lemma on the normaliser of a Sylow intersection and the proof of the lemma on one normaliser inside another split an index through an intermediate subgroup.
  - id: grp.sylow.eg-sylow-subgroups-of-s4
    reason: The opening pair and the false statements on non-simple groups and on Sylow intersections use its three Sylow 2-subgroups of S_4 and their common intersection V.
  - id: grp.sylow.prime-power-subgroups
    reason: The comparison after the proofs of the prime-power test notes that Proof A works with any subgroup of order p^k, which exists by it.
  - id: grp.cosets.index-two-normal
    reason: The solution of Exercise 11 uses that a subgroup of index 2 in A_6 would be normal.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The witness of the false statement that every group of even order has a subgroup of index 2.
  - id: grp.pgroups.maximal-subgroups
    reason: The false statement on even orders uses that a group of order 2, 4 or 8 has a subgroup of index 2, to show that A_4 is the smallest witness.
  - id: grp.linear.psl-simple
    reason: Exercises 4 and 17 quote that GL_3(F_2), which equals PSL_3(F_2), is simple; nothing in the lesson proves it.
  - id: grp.solvable.derived-subgroup
    reason: Proof B that a simple group acts by even permutations uses that G' is the smallest normal subgroup with abelian quotient.
  - id: grp.extensions.burnside-normal-complement
    reason: Proof B of the theorem on order twice an odd number quotes Burnside's normal complement theorem, from a later cluster; Proof A does not use it.
techniques: [tech.compare-the-order-with-n-factorial, tech.narrow-the-sylow-count, tech.count-elements-until-no-room, tech.normalise-a-sylow-intersection, tech.act-by-conjugation-on-subgroups, tech.act-on-cosets, tech.track-a-parity-invariant, tech.act-on-itself-by-translation, tech.list-the-possible-kernels, tech.show-normal-as-a-kernel, tech.use-the-smallest-prime-divisor, tech.abelianise, tech.identify-by-a-faithful-action-and-order, tech.search-the-small-groups-first, tech.ask-for-the-converse, tech.tabulate-and-guess, tech.drop-a-hypothesis, tech.count-two-ways]
connections:
  - from: grp.sylow.prime-power-factorial-test
    rel: specialises
    to: grp.sylow.normal-core-of-a-sylow
    reason: Since p does not divide m, the power of p dividing m! equals the power dividing (m - 1)!, so the test is the last sentence of the theorem on the core of a Sylow subgroup, written with (m - 1)!.
  - from: grp.sylow.simple-embeds-in-alternating
    rel: uses
    to: grp.actions.n-factorial
    reason: Its part 1 starts from the embedding of G modulo the core of H in S_n and adds two facts about a simple group, that the core is trivial and that the image consists of even permutations.
  - from: grp.sylow.twice-odd-order
    rel: same-idea-as
    to: grp.sylow.order-30.proof-index-two-subgroup
    reason: That proof is Proof A of the theorem on order twice an odd number, carried out for k = 15.
  - from: grp.sylow.sylow-intersection-normaliser
    rel: uses
    to: grp.sylow.counting-mod-higher-power
    reason: Part 3 of the lemma, the existence of two Sylow subgroups meeting in index p, is the contrapositive of part 2 of that theorem with j = 2.
  - from: grp.sylow.normaliser-inside-normaliser
    rel: same-idea-as
    to: grp.sylow.false-every-allowed-count-occurs
    reason: The proof there that n_5 is not 6 in order 30 enlarges the normaliser of a Sylow 5-subgroup by a subgroup of order 15 in which it is the only Sylow 5-subgroup; the lemma here enlarges the normaliser of a Sylow q-subgroup by the normaliser of a Sylow p-subgroup in which it is the only one.
  - from: grp.sylow.no-simple-below-60
    rel: specialises
    to: grp.classification.simple-up-to-200
    reason: That statement lists the orders 60 and 168 for non-abelian simple groups up to 200; the part of it below 60, that no order occurs, is what this lesson proves.
  - from: grp.sylow.false-not-simple-means-normal-sylow
    rel: contrasts-with
    to: grp.sylow.forced-means-normal
    reason: Arithmetic on the order produces a normal Sylow subgroup, but a group can fail to be simple with no normal Sylow subgroup at all, as S_4 does; the kernel of an action is then the normal subgroup.
checks:
  scripts: [checks/no_simple_below_60.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 16 changed or error and gap units, the front matter, Techniques, Connections and the Check record; the small edits after round 2 have not been re-examined"}
---

# No non-abelian simple group of order less than 60

Throughout, $G$ is a finite group. A group is *simple* when it is not trivial and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]). For a prime $p$ write $|G| = p^a m$ with $p \nmid m$, $\mathrm{Syl}_p(G)$ for the set of Sylow $p$-subgroups and $n_p = n_p(G)$ for their number. From the Sylow theorems ([[grp.sylow.sylow-theorems]]) we use that the Sylow $p$-subgroups are the subgroups of order $p^a$, that they are all conjugate, that $n_p = [G : N_G(P)]$ for any one of them, $P$, and that $n_p$ divides $m$ and is $1$ modulo $p$. The values that pass these two conditions are the *allowed* values of $n_p$.

A group of prime order is simple and abelian. The question of this lesson is whether any other group of order below $60$ is simple, and the answer is no. The bound is sharp, since $A_5$ has order $60$ and is simple ([[grp.permutations.a5-simple]]). The previous two lessons produced normal Sylow subgroups from the order ([[lesson.grp.sylow.forcing-a-normal-sylow]]) and from counts of elements ([[lesson.grp.sylow.counting-elements]]). This lesson adds three moves for the orders where both are silent: let the group act and compare its order with that of the image, using that a simple group acts faithfully and by even permutations; when two Sylow subgroups overlap, take the normaliser of the overlap; and when the normaliser of one Sylow subgroup has a unique Sylow subgroup for another prime, put the first normaliser inside the second.

## Two cases first

<!-- unit: kind=pair id=grp.sylow.pair-order-24-and-order-36 check=attacked,script -->
**Two orders at which the arithmetic stops.**

*Case 1: order $24 = 2^3 \cdot 3$.* The number $n_2$ divides $3$ and is odd, so $n_2 \in \lbrace 1, 3 \rbrace$; the number $n_3$ divides $8$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$. The order is forced at neither prime. Suppose a group $G$ of order $24$ has three Sylow $2$-subgroups. Conjugation permutes them, and numbering them $1, 2, 3$ gives a homomorphism $\psi : G \to S_3$. Since $|G| = 24 > 6 = |S_3|$, the map $\psi$ is not injective, so its kernel $K$ is a normal subgroup other than $\lbrace e \rbrace$. And $K \ne G$: the three Sylow subgroups are conjugate, so some element moves the first to the second. So $G$ is not simple.

In $S_4$ this happens. Its three Sylow $2$-subgroups are the groups $D_a$, $D_b$, $D_c$ of symmetries of a square with corners labelled in three different orders ([[grp.sylow.eg-sylow-subgroups-of-s4]]); any two of them meet in

$$V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace ,$$

of index $2$ in each. Each is its own normaliser, since $n_2 = 3$ is also the index of each. The kernel of $\psi$ is the set of elements normalising all three, which is $D_a \cap D_b \cap D_c = V$, of order $4$, and the image has order $24 / 4 = 6$: it is all of $S_3$.

*Case 2: order $36 = 2^2 \cdot 3^2$.* Here $n_3$ divides $4$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$, and $n_2 \in \lbrace 1, 3, 9 \rbrace$. Suppose a group $G$ of order $36$ has four Sylow $3$-subgroups. Conjugation gives $\psi : G \to S_4$, and $36 > 24 = |S_4|$, so as before the kernel is neither $\lbrace e \rbrace$ nor $G$.

The group $A_4 \times C_3$ is an instance. Realise it as the permutations of $1, \dots, 7$ generated by $A_4$ acting on $1, 2, 3, 4$ and by $c = (5\,6\,7)$. Its Sylow $3$-subgroups have order $9$. For each $i \in \lbrace 1, 2, 3, 4 \rbrace$ let $t_i$ be a $3$-cycle of $A_4$ fixing $i$; the four subgroups $P_i = \langle t_i, c \rangle$ are the Sylow $3$-subgroups, so $n_3 = 4$. Each $P_i$ is its own normaliser, and any two meet in $\langle c \rangle$, of index $3$ in each. The kernel of $\psi$ is $P_1 \cap P_2 \cap P_3 \cap P_4 = \langle c \rangle$, a central subgroup of order $3$, and the image has order $12$; it consists of even permutations of the four subgroups, so it is $A_4$.

**Prompt.** In each case the counting theorem allowed a value $n_p = k > 1$. What did the comparison of $|G|$ with $k!$ decide, and what did it leave open? In the two concrete groups, where did the kernel come from, and how does it sit inside one Sylow subgroup?

<details>
<summary>What the two cases share</summary>

In both cases $|G| > k!$, so the action on the $k$ Sylow subgroups cannot be faithful, and because the action is transitive its kernel is not all of $G$. So no group of order $24$ or $36$ is simple, although neither order is forced at any prime and, in $S_4$, no Sylow subgroup is normal. The comparison says that a normal subgroup exists; it does not say which.

In both concrete groups the kernel is the intersection of the Sylow subgroups, because each is its own normaliser, and already two of them meet in a subgroup of index $p$ ($V$ of index $2$ in $D_a$; $\langle c \rangle$ of index $3$ in $P_i$). The lesson turns each observation into a statement: the comparison with $k!$, sharpened to $k!/2$ for a simple group, is [[grp.sylow.simple-embeds-in-alternating]] and the prime-power test; the overlap of index $p$ is the lemma on the normaliser of a Sylow intersection.

</details>

## Statements

<!-- unit: kind=theorem id=grp.sylow.simple-embeds-in-alternating check=attacked -->
**Theorem (a simple group acts by even permutations).** Let $G$ be a non-abelian simple group.

1. If $H \le G$ has index $n > 1$, the action of $G$ by left multiplication on the $n$ left cosets of $H$ is faithful, and every element of $G$ acts as an even permutation. So, once the cosets are numbered $1, \dots, n$, $G$ is isomorphic to a subgroup of $A_n$, and $|G|$ divides $n!/2$.
2. If $p$ is a prime with $n_p(G) = n > 1$, the action of $G$ by conjugation on $\mathrm{Syl}_p(G)$ is faithful, and every element acts as an even permutation. So $G$ is isomorphic to a subgroup of $A_n$, and $|G|$ divides $n!/2$.

In a non-abelian simple group $n_p > 1$ for every prime $p$ dividing $|G|$: otherwise the Sylow $p$-subgroup would be normal, not $\lbrace e \rbrace$, and not $G$, because a group of prime power order is not non-abelian simple (step (a) of Proof A of the main theorem). So part 2 becomes a test: *if for some prime $p$ dividing $n = |G|$ every allowed value $k > 1$ of $n_p$ has $n \nmid k!/2$, then no non-abelian simple group has order $n$.* The word "non-abelian" cannot be dropped ([[grp.sylow.false-abelian-simple-in-alternating]]).

<!-- unit: kind=theorem id=grp.sylow.prime-power-factorial-test check=attacked -->
**Theorem (the prime-power test).** Let $p$ be a prime and $|G| = p^k m$ with $k \ge 1$, $p \nmid m$ and $m > 1$. If $p^k \nmid (m-1)!$, then $G$ is not simple.

*Relation to the previous lesson.* Since $p \nmid m$, the power of $p$ dividing $m! = m \cdot (m-1)!$ is the power of $p$ dividing $(m-1)!$. So "$p^k \nmid (m-1)!$" says the same as "$p^k \nmid m!$", and the theorem restates the last sentence of [[grp.sylow.normal-core-of-a-sylow]], which also gives a normal $p$-subgroup of order at least $p^{k-e}$, where $p^e$ is the largest power of $p$ dividing $m!$. What the form with $(m-1)!$ adds is Proof A below, which needs only a subgroup of index $m$ and uses no property of the core beyond its being the kernel of an action. The test applies when $k$ is large compared with $m$: $p^k \nmid (m-1)!$ as soon as $k \ge (m-1)/(p-1)$ (Exercise 16). The hypothesis $m > 1$ cannot be dropped ([[grp.sylow.false-factorial-test-without-m-above-one]]).

<!-- unit: kind=theorem id=grp.sylow.twice-odd-order check=attacked -->
**Theorem (order twice an odd number).** Let $|G| = 2k$ with $k$ odd. Then $G$ has exactly one subgroup of index $2$. It is normal, and its elements are exactly the elements of $G$ of odd order. In particular, if $k > 1$ then $G$ is not simple.

The hypothesis that $k$ is odd cannot be dropped ([[grp.sylow.false-even-order-index-two]]).

<!-- unit: kind=theorem id=grp.sylow.sylow-intersection-normaliser check=attacked -->
**Lemma (the normaliser of a Sylow intersection).** Let $|G| = p^a m$ with $a \ge 1$ and $p \nmid m$. Let $P \ne Q$ be Sylow $p$-subgroups of $G$ whose intersection $D = P \cap Q$ has index $p$ in $P$, and let $M = N_G(D)$.

1. $D$ has index $p$ in $Q$ as well, $D$ is normal in $P$ and in $Q$, and $P$ and $Q$ both lie in $M$.
2. $P$ and $Q$ are two different Sylow $p$-subgroups of $M$. Hence $n_p(M) \ge p + 1$, and the index $[M : P]$, which divides $m$, is a multiple of $n_p(M)$. In particular $|M| \ge (p + 1) p^a$.
3. If $n_p(G) \not\equiv 1 \pmod{p^2}$, then Sylow $p$-subgroups $P \ne Q$ as above exist.

If $a \ge 2$ then $D \ne \lbrace e \rbrace$. So if $G$ is simple and $a \ge 2$, then $M \ne G$, and $M$ is a proper subgroup of index $[G : M] = m / [M : P] \le m / (p + 1)$. Nothing says that $D$ is normal in $G$ ([[grp.sylow.false-sylow-intersection-is-normal]]).

<!-- unit: kind=theorem id=grp.sylow.normaliser-inside-normaliser check=attacked -->
**Lemma (one Sylow normaliser inside another).** Let $P \in \mathrm{Syl}_p(G)$, and let $q \ne p$ be a prime such that the full power $q^b$ of $q$ dividing $|G|$ also divides $|N_G(P)|$. Suppose $N_G(P)$ has only one Sylow $q$-subgroup, $Q$. Then $Q$ is a Sylow $q$-subgroup of $G$, $N_G(P) \le N_G(Q)$, and

$$n_q(G) \text{ divides } n_p(G) .$$

In particular, if $1$ is the only allowed value of $n_q(G)$ that divides $n_p(G)$, then $n_q(G) = 1$.

<!-- unit: kind=theorem id=grp.sylow.no-simple-below-60 check=attacked -->
**Theorem (no non-abelian simple group below $60$).** Every simple group of order less than $60$ has prime order, and so is cyclic. Equivalently, no non-abelian simple group has order less than $60$.

## Proofs

<!-- unit: kind=proof id=grp.sylow.simple-embeds-in-alternating.proof-sign-of-the-action of=grp.sylow.simple-embeds-in-alternating check=attacked -->
**Proof A that a simple group acts by even permutations: the kernel of the sign.**

*Idea.* The kernel of the action is normal and not all of $G$, so it is trivial. Composing with the sign gives a homomorphism onto a group of order at most $2$; its kernel is normal of index $1$ or $2$, and index $2$ would be a normal subgroup other than $\lbrace e \rbrace$ and $G$.

*Part 1.* Let $\varphi : G \to S_n$ be the action of $G$ on the $n$ left cosets of $H$ by left multiplication, the cosets being numbered $1, \dots, n$ ([[grp.actions.coset-action]]); this is the map of [[grp.actions.n-factorial]]. Its kernel $K$ is the core of $H$, a normal subgroup of $G$ ([[grp.homs.kernel-normal]]) contained in $H$. Since $n > 1$, $H \ne G$, so $K \ne G$; since $G$ is simple, $K = \lbrace e \rbrace$, and $\varphi$ is injective. By [[grp.homs.first-isomorphism]], $G$ is isomorphic to its image $\varphi(G) \le S_n$.

The sign $\mathrm{sgn} : S_n \to \lbrace 1, -1 \rbrace$ is a homomorphism ([[grp.permutations.sign]]), so $\varepsilon = \mathrm{sgn} \circ \varphi$ is a homomorphism from $G$ to a group of order $2$. Its kernel $L$ is normal in $G$, and $[G : L] = |\varepsilon(G)|$ is $1$ or $2$. Suppose $[G : L] = 2$. Then $L \ne G$. Also $L \ne \lbrace e \rbrace$: otherwise $|G| = 2$, and a group of order $2$ is abelian, while $G$ is not. So $L$ would be a normal subgroup other than $\lbrace e \rbrace$ and $G$, against simplicity. Hence $L = G$: every $\varphi(g)$ is even, $\varphi(G) \le A_n$, and by [[grp.cosets.lagrange]] $|G|$ divides $|A_n| = n!/2$ ([[grp.permutations.alternating-group]]).

*Part 2.* Let $\psi : G \to S_n$ be the action of $G$ by conjugation on the $n$ Sylow $p$-subgroups, numbered $1, \dots, n$ ([[grp.sylow.sylow-count-factorial]]). Its kernel is normal. It is not $G$: by [[grp.sylow.conjugacy]] the action is transitive, and since $n > 1$ some element moves some Sylow subgroup. The rest of the argument of Part 1 applies to $\psi$ word for word. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]], [[grp.actions.coset-action]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.permutations.sign]], [[grp.permutations.alternating-group]], [[grp.cosets.lagrange]], [[grp.sylow.sylow-count-factorial]], [[grp.sylow.conjugacy]].
*Packaging.* Direct, twice: each time a kernel is shown to be $\lbrace e \rbrace$ or $G$ by simplicity, and the wrong one is excluded.

<!-- unit: kind=proof id=grp.sylow.simple-embeds-in-alternating.proof-perfect-group of=grp.sylow.simple-embeds-in-alternating check=attacked -->
**Proof B that a simple group acts by even permutations: a non-abelian simple group is its own derived subgroup.**

*Idea.* A homomorphism into an abelian group kills every commutator, and in a non-abelian simple group the commutators generate everything.

Faithfulness is proved as in Proof A. Let $G'$ be the derived subgroup of $G$, the smallest normal subgroup with abelian quotient ([[grp.solvable.derived-subgroup]]). If $G' = \lbrace e \rbrace$, then $G \cong G / \lbrace e \rbrace$ would be abelian; it is not, so $G' \ne \lbrace e \rbrace$, and by simplicity $G' = G$. The homomorphism $\varepsilon = \mathrm{sgn} \circ \varphi$ (or $\mathrm{sgn} \circ \psi$) maps $G$ into the abelian group $\lbrace 1, -1 \rbrace$, so $G / \ker \varepsilon$ is abelian ([[grp.homs.first-isomorphism]]) and $\ker \varepsilon$ contains $G' = G$. So every element acts as an even permutation. $\blacksquare$

*Uses.* [[grp.solvable.derived-subgroup]], [[grp.homs.first-isomorphism]], [[grp.permutations.sign]], and Proof A for faithfulness.
*Packaging.* Direct.

**Comparing the two proofs.** Both show that the sign of the action is trivial because it is a homomorphism out of $G$ into an abelian group, and both use simplicity first for faithfulness. For the sign, Proof A uses simplicity a second time, on the kernel of the sign, and has to set aside the case $|G| = 2$; Proof B uses simplicity to get $G = G'$, and needs no case. They are close to one idea in two packagings. Proof B says more: a non-abelian simple group has no homomorphism onto any abelian group other than the trivial one, so the same argument shows, for instance, that every matrix in the image of a linear representation of $G$ has determinant $1$.

<!-- unit: kind=proof id=grp.sylow.prime-power-factorial-test.proof-act-on-cosets of=grp.sylow.prime-power-factorial-test check=attacked -->
**Proof A of the prime-power test: act on the cosets of a Sylow subgroup.**

*Idea.* A simple group acts faithfully on the $m$ cosets of a Sylow $p$-subgroup, so $p^k m$ divides $m! = m \cdot (m-1)!$, and cancelling $m$ leaves $p^k \mid (m-1)!$.

We prove the contrapositive: if $G$ is simple, then $p^k \mid (m-1)!$. Let $S$ be a Sylow $p$-subgroup of $G$ ([[grp.sylow.sylow-theorems]]); it has order $p^k$ and index $m$. Let $G$ act by left multiplication on the $m$ left cosets of $S$; this gives a homomorphism $\varphi : G \to S_m$ whose kernel is the core of $S$ ([[grp.actions.coset-action]]). The kernel is normal and lies in $S$, and $S \ne G$ because $m > 1$, so the kernel is not $G$. As $G$ is simple, the kernel is $\lbrace e \rbrace$ and $\varphi$ is injective. By [[grp.homs.first-isomorphism]] and [[grp.cosets.lagrange]], $|G| = p^k m$ divides $|S_m| = m! = m \cdot (m-1)!$. Dividing by $m$, $p^k$ divides $(m-1)!$. $\blacksquare$

A variant gives the same divisibility without cancelling: $S$ fixes the coset $S$ itself, so $\varphi(S)$ lies in the stabiliser of one point, a copy of $S_{m-1}$, and $|S| = p^k$ divides $(m-1)!$. If $G$ is non-abelian simple and $m \ge 3$, then $\varphi(G) \le A_m$ by [[grp.sylow.simple-embeds-in-alternating]], so $\varphi(S)$ lies in the stabiliser of a point in $A_m$, a copy of $A_{m-1}$, and even $p^k \mid (m-1)!/2$.

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.actions.coset-action]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Contrapositive.

<!-- unit: kind=proof id=grp.sylow.prime-power-factorial-test.proof-core-of-the-sylow of=grp.sylow.prime-power-factorial-test check=attacked -->
**Proof B of the prime-power test: the core of the Sylow subgroup is not trivial.**

*Idea.* The theorem on the core of a Sylow subgroup compares $p^k$ with the power of $p$ in $m!$, and that power is the power of $p$ in $(m-1)!$ because $p \nmid m$.

Let $p^e$ be the largest power of $p$ dividing $m!$. Since $m! = m \cdot (m-1)!$ and $p \nmid m$, a power of $p$ divides $m!$ exactly when it divides $(m-1)!$ (a prime power coprime to $m$ that divides $m \cdot x$ divides $x$). So $p^e$ is also the largest power of $p$ dividing $(m-1)!$. If $p^k \nmid (m-1)!$, then $k > e$, and [[grp.sylow.normal-core-of-a-sylow]] gives a normal $p$-subgroup $K$ of $G$, contained in a Sylow $p$-subgroup $S$, with $|K| \ge p^{k-e} \ge p$. So $K \ne \lbrace e \rbrace$, and $K \le S \ne G$ since $m > 1$. So $G$ is not simple. $\blacksquare$

*Uses.* [[grp.sylow.normal-core-of-a-sylow]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is a restatement: the work was done in the previous lesson, and the proof only checks that $(m-1)!$ and $m!$ carry the same power of $p$. It gives more than non-simplicity, a normal $p$-subgroup of order at least $p^{k-e}$. Proof A uses no property of $S$ except its index: it works for any subgroup of order $p^k$ and index $m$, whether or not $p$ divides $m$ ([[grp.sylow.prime-power-subgroups]] provides one), and its variant with the point stabiliser adapts to the alternating group, where it gives $p^k \mid (m-1)!/2$ for a non-abelian simple group. For order $112 = 2^4 \cdot 7$ that refinement matters: $2^4$ divides $6! = 720$ but not $6!/2 = 360$ (Exercise 9).

<!-- unit: kind=proof id=grp.sylow.twice-odd-order.proof-parity-of-translations of=grp.sylow.twice-odd-order check=attacked -->
**Proof A of the theorem on order twice an odd number: the parity of a translation.**

*Idea.* Let $G$ permute its own elements by left multiplication. An element of order $2$ swaps the $2k$ elements in $k$ pairs, an odd number of transpositions; so the sign of the permutation is a homomorphism onto $\lbrace 1, -1 \rbrace$, and its kernel has index $2$.

By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $t$ of order $2$. For $g \in G$ let $\lambda_g$ be the permutation $x \mapsto gx$ of the set $G$; the map $g \mapsto \lambda_g$ is an injective homomorphism into the group of permutations of $G$ ([[grp.permutations.cayley]]). The permutation $\lambda_t$ fixes no element, since $tx = x$ forces $t = e$, and $\lambda_t \lambda_t = \lambda_{t^2}$ is the identity. So the $2k$ elements of $G$ fall into $k$ pairs $\lbrace x, tx \rbrace$, and $\lambda_t$ is the product of the $k$ disjoint transpositions that swap each pair. Its sign is $(-1)^k = -1$, because $k$ is odd ([[grp.permutations.sign]]).

So $\varepsilon(g) = \mathrm{sgn}(\lambda_g)$ defines a homomorphism $\varepsilon : G \to \lbrace 1, -1 \rbrace$ that takes the value $-1$, and its kernel $H$ is a normal subgroup ([[grp.homs.kernel-normal]]) of index $2$ ([[grp.homs.first-isomorphism]]).

*The elements of $H$.* $H$ has order $k$, which is odd, so every element of $H$ has odd order by [[grp.cosets.lagrange]]. Conversely let $g$ have odd order $r$. Then $\varepsilon(g)^r = \varepsilon(g^r) = 1$, and since $\varepsilon(g) = \pm 1$ and $r$ is odd, $\varepsilon(g) = 1$. So $H$ is exactly the set of elements of odd order.

*Uniqueness.* Let $L$ be any subgroup of index $2$. It has order $k$, so its elements have odd order, so $L \subseteq H$; as $|L| = |H|$, $L = H$.

Finally, if $k > 1$ then $H$ has order $k$, strictly between $1$ and $2k$, so it is a normal subgroup other than $\lbrace e \rbrace$ and $G$. $\blacksquare$

*Uses.* [[grp.actions.cauchy]], [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.twice-odd-order.proof-normal-complement of=grp.sylow.twice-odd-order check=attacked -->
**Proof B of the theorem on order twice an odd number: a normal complement to a Sylow $2$-subgroup.**

*Idea.* A Sylow $2$-subgroup of order $2$ is central in its own normaliser, and Burnside's normal complement theorem then supplies a normal subgroup of order $k$.

Since $2$ divides $|G|$ exactly once, a Sylow $2$-subgroup $P = \lbrace e, t \rbrace$ has order $2$. If $g \in N_G(P)$ then $g t g^{-1}$ lies in $P$ and is not $e$, so $g t g^{-1} = t$. Hence every element of $N_G(P)$ commutes with every element of $P$, that is, $P$ lies in the centre of $N_G(P)$. By Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]), $G$ has a normal subgroup $N$ with $N \cap P = \lbrace e \rbrace$ and $NP = G$; so $|N| = 2k/2 = k$ and $N$ has index $2$.

The image of an element of odd order $r$ in $G/N$, a group of order $2$, has order dividing both $r$ and $2$, so it is trivial: $N$ contains every element of odd order. Its own elements have odd order, by [[grp.cosets.lagrange]]. Uniqueness follows as in Proof A, and so does the last sentence. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.extensions.burnside-normal-complement]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A is elementary: Cayley's theorem and the sign. Proof B quotes a theorem proved much later by the transfer, so it explains nothing that Proof A does not; what it shows is where the statement sits. Burnside's theorem gives a normal complement whenever a Sylow $p$-subgroup is central in its normaliser, so Proof B generalises, for instance, to every group whose Sylow $2$-subgroups are cyclic (an automorphism of a cyclic $2$-group has order a power of $2$, and $[N_G(P) : C_G(P)]$ is odd). Proof A generalises to the same case by its own means (Exercise 15). Proof B of [[grp.sylow.order-30]] in the previous lesson is Proof A for $k = 15$.

<!-- unit: kind=proof id=grp.sylow.sylow-intersection-normaliser.proof-count-inside-the-normaliser of=grp.sylow.sylow-intersection-normaliser check=attacked -->
**Proof of the lemma on the normaliser of a Sylow intersection.**

*Idea.* A subgroup of index $p$ in a $p$-group is normal, so the normaliser of the overlap contains both Sylow subgroups. Inside that normaliser the number of Sylow $p$-subgroups is then more than $1$, so at least $p + 1$, and it divides the index of $P$.

*Part 1.* $P$ and $Q$ have the same order $p^a$ ([[grp.sylow.sylow-theorems]]), so $[Q : D] = |Q| / |D| = |P| / |D| = p$. The smallest prime dividing $|P| = p^a$ is $p$, and a subgroup whose index is the smallest prime dividing the order is normal ([[grp.actions.smallest-prime-index]]); so $D$ is normal in $P$, and likewise in $Q$. That is, $P \le N_G(D) = M$ and $Q \le M$.

*Part 2.* Since $P \le M \le G$, $[G : P] = [G : M][M : P]$ ([[grp.cosets.index-multiplicative]]), so $[M : P]$ divides $[G : P] = m$, which is prime to $p$. So $p^a$ is the full power of $p$ dividing $|M| = p^a [M : P]$, and $P$, $Q$ are Sylow $p$-subgroups of $M$; they are different by hypothesis. By [[grp.sylow.counting]] applied in $M$, $n_p(M)$ divides $[M : P]$ and is $1$ modulo $p$. It is at least $2$, so it is at least $p + 1$, and $|M| = p^a [M : P] \ge p^a n_p(M) \ge (p + 1) p^a$.

*Part 3.* Fix $S \in \mathrm{Syl}_p(G)$. If $[S : S \cap R] \ge p^2$ held for every Sylow $p$-subgroup $R \ne S$, part 2 of [[grp.sylow.counting-mod-higher-power]] with $j = 2$ would give $n_p \equiv 1 \pmod{p^2}$. So, under the hypothesis, some $R \ne S$ has $[S : S \cap R] < p^2$. This index is a power of $p$, and it is not $1$: $S \cap R = S$ would give $S \le R$, and then $S = R$ since both have order $p^a$. So $[S : S \cap R] = p$; take $P = S$ and $Q = R$. (This is part (a) of [[x.grp.sylow.conjugacy-and-counting.16]].)

*The last paragraph.* $|D| = p^{a-1}$, which is at least $p$ when $a \ge 2$. If $G$ is simple, the subgroup $D$, being neither $\lbrace e \rbrace$ nor $G$, is not normal, so $M \ne G$; and $[G : M] = [G : P] / [M : P] = m / [M : P] \le m / (p + 1)$ by Part 2. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.actions.smallest-prime-index]], [[grp.cosets.index-multiplicative]], [[grp.sylow.counting]], [[grp.sylow.counting-mod-higher-power]].
*Packaging.* Direct, part by part.

The lemma has one proof here. Its content is a count of Sylow subgroups inside a subgroup chosen so that it must contain two of them; another proof would have to find a different reason for $M$ to be large, and none is offered.

<!-- unit: kind=proof id=grp.sylow.normaliser-inside-normaliser.proof-unique-sylow-is-normalised of=grp.sylow.normaliser-inside-normaliser check=attacked -->
**Proof of the lemma on one normaliser inside another.**

*Idea.* Conjugation by an element of $N_G(P)$ maps $N_G(P)$ onto itself, so it maps the only Sylow $q$-subgroup of $N_G(P)$ to itself.

Write $N = N_G(P)$. The full power of $q$ dividing $|N|$ is $q^b$: it is at least $q^b$ by hypothesis and at most $q^b$ because $|N|$ divides $|G|$. So $Q$ has order $q^b$ and is a Sylow $q$-subgroup of $G$ ([[grp.sylow.sylow-theorems]]). Let $g \in N$. Then $g N g^{-1} = N$, so $g Q g^{-1}$ is a subgroup of $N$ of order $q^b$, that is, a Sylow $q$-subgroup of $N$; as $N$ has only one, $g Q g^{-1} = Q$, and $g \in N_G(Q)$. So $N \le N_G(Q)$. By [[grp.sylow.counting]] and [[grp.cosets.index-multiplicative]],

$$n_p(G) = [G : N] = [G : N_G(Q)] \, [N_G(Q) : N] = n_q(G) \, [N_G(Q) : N] ,$$

so $n_q(G)$ divides $n_p(G)$. The last sentence follows, since $n_q(G)$ is an allowed value that divides $n_p(G)$. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.sylow.counting]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct.

There is one proof, and the lemma is a small one; its interest is in when to reach for it. It is the move that settles order $4095$ below, where counting elements and factorials both fail. The same move appears in the previous lessons in disguise: in [[grp.sylow.false-every-allowed-count-occurs]], a Sylow $5$-subgroup of a group of order $30$ is normal in a subgroup of order $15$, which then lies in its normaliser.

<!-- unit: kind=proof id=grp.sylow.no-simple-below-60.proof-order-by-order of=grp.sylow.no-simple-below-60 check=attacked -->
**Proof A of the main theorem: order by order.**

*Idea.* An order below $60$ that is not prime falls to one of four arguments: a group of prime power order has a centre; most orders are forced at some prime; at $12$, $24$, $36$ and $48$ the action on the Sylow subgroups has too small an image; and at $30$ and $56$ elements are counted. The table [[grp.sylow.eg-table-below-60]] names the argument for each order.

Let $G$ be simple with $n = |G| < 60$. We show that $n$ is prime; then $G$ is cyclic, generated by any element other than $e$, since such an element generates a subgroup of order greater than $1$ dividing the prime $n$ ([[grp.cosets.lagrange]]). Suppose $n$ is not prime; $n > 1$ because $G$ is not trivial. In each case below we find a normal subgroup other than $\lbrace e \rbrace$ and $G$, a contradiction.

*(a) $n = p^a$ with $a \ge 2$* ($4, 8, 9, 16, 25, 27, 32, 49$). The centre $Z(G)$ is not $\lbrace e \rbrace$ ([[grp.pgroups.centre-nontrivial]]) and is normal, so by simplicity $Z(G) = G$ and $G$ is abelian. By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has a subgroup of order $p$; it is normal because $G$ is abelian, and it is neither $\lbrace e \rbrace$ nor $G$ because $a \ge 2$.

*(b) $n$ is not a prime power and is forced at some prime $p$.* Then $n_p = 1$ ([[grp.sylow.forced-means-normal]]), and the Sylow $p$-subgroup is normal of order $p^a$ with $1 < p^a < n$. By [[grp.sylow.eg-unforced-orders]], the orders below $60$ that are neither prime powers nor forced at any prime are $12, 24, 30, 36, 48, 56$; every other composite order below $60$ is handled here, and the table names one prime at which it is forced.

*(c) $n \in \lbrace 12, 24, 48 \rbrace$*, so $n = 2^a \cdot 3$. The number $n_2$ divides $3$ and is odd, so $n_2 \in \lbrace 1, 3 \rbrace$. If $n_2 = 1$ the Sylow $2$-subgroup is normal, of order $n/3$. If $n_2 = 3$, then $n \nmid 3! = 6$, and [[grp.sylow.sylow-count-factorial]] gives a normal subgroup other than $\lbrace e \rbrace$ and $G$.

*(d) $n = 36$.* Here $n_3 \in \lbrace 1, 4 \rbrace$. If $n_3 = 1$ the Sylow $3$-subgroup is normal; if $n_3 = 4$, then $36 \nmid 4! = 24$, and [[grp.sylow.sylow-count-factorial]] applies.

*(e) $n = 30$.* By [[grp.sylow.order-30]], $n_3 = 1$, so $G$ has a normal subgroup of order $3$.

*(f) $n = 56 = 2^3 \cdot 7$.* By [[grp.sylow.mersenne-order]] with $k = 3$ and $q = 7$, a Sylow $2$-subgroup or a Sylow $7$-subgroup is normal.

Every composite $n < 60$ lies in one of these cases, so $n$ is prime. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.sylow.normal-iff-unique]], [[grp.cosets.lagrange]], [[grp.pgroups.centre-nontrivial]], [[grp.actions.cauchy]], [[grp.sylow.forced-means-normal]], [[grp.sylow.eg-unforced-orders]], [[grp.sylow.sylow-count-factorial]], [[grp.sylow.order-30]], [[grp.sylow.mersenne-order]].
*Packaging.* Contradiction, by cases on the order.

<!-- unit: kind=proof id=grp.sylow.no-simple-below-60.proof-by-families of=grp.sylow.no-simple-below-60 check=attacked -->
**Proof B of the main theorem: by families of orders.**

*Idea.* Six families of orders, each with a theorem of the cluster that gives a normal subgroup, cover every composite order below $60$ except $24, 36, 40, 48, 56$. At $24$, $36$ and $48$ two Sylow subgroups overlap in index $p$ and the overlap is normal; $40$ is forced; $56$ is counted.

Let $G$ be simple of composite order $n < 60$; we derive a contradiction. If $n$ lies in one of the following families, the theorem named gives a normal subgroup other than $\lbrace e \rbrace$ and $G$:

- $n = p^a$ with $a \ge 2$: as in step (a) of Proof A;
- $n = pq$ with primes $p < q$: the Sylow $q$-subgroup is normal ([[grp.sylow.order-pq-structure]]);
- $n = p^2 q$ with distinct primes: [[grp.sylow.order-p2q]];
- $n = pqr$ with primes $p < q < r$: the Sylow $r$-subgroup is normal ([[grp.sylow.order-pqr]]);
- $n = 2k$ with $k > 1$ odd: a subgroup of index $2$ ([[grp.sylow.twice-odd-order]]);
- $n = p^a m$ with $1 < m < p$: the Sylow $p$-subgroup is normal ([[grp.sylow.index-below-p]]).

The last column of the table [[grp.sylow.eg-table-below-60]] gives, for each order in some family, the first family in this list to which it belongs. Only $54 = 2 \cdot 3^3$ needs one of the last two families, and it lies in both. The orders in no family are $24, 36, 40, 48, 56$.

*$n = 24$ or $48$*, so $n = 2^a \cdot 3$ with $a = 3$ or $4$, and $n_2 \in \lbrace 1, 3 \rbrace$. By simplicity $n_2 = 3$, and $3 \not\equiv 1 \pmod 4$. By part 3 of [[grp.sylow.sylow-intersection-normaliser]] there are Sylow $2$-subgroups $P \ne Q$ with $D = P \cap Q$ of index $2$ in each, and by part 2 the index $[M : P]$ of $P$ in $M = N_G(D)$ is a multiple of $n_2(M) \ge 3$ and a divisor of $3$. So $[M : P] = 3$, $|M| = n$, and $M = G$: $D$ is normal in $G$, of order $2^{a-1} \in \lbrace 4, 8 \rbrace$.

*$n = 36$.* By simplicity $n_3 = 4$, and $4 \not\equiv 1 \pmod 9$. The same lemma gives Sylow $3$-subgroups $P \ne Q$ meeting in $D$ of order $3$, and $[M : P]$ is a multiple of $n_3(M) \ge 4$ dividing $4$. So $M = G$ and $D$ is a normal subgroup of order $3$. (This is part (b) of [[x.grp.sylow.conjugacy-and-counting.16]].)

*$n = 40 = 2^3 \cdot 5$.* The number $n_5$ divides $8$ and is $1$ modulo $5$; the divisors $1, 2, 4, 8$ leave $1$ only. So the Sylow $5$-subgroup is normal ([[grp.sylow.forced-means-normal]]).

*$n = 56$.* As in step (f) of Proof A, by [[grp.sylow.mersenne-order]].

In every case $G$ has a normal subgroup other than $\lbrace e \rbrace$ and $G$, a contradiction. $\blacksquare$

*Uses.* [[grp.sylow.sylow-theorems]], [[grp.sylow.normal-iff-unique]], [[grp.pgroups.centre-nontrivial]], [[grp.actions.cauchy]], [[grp.sylow.order-pq-structure]], [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]], [[grp.sylow.twice-odd-order]], [[grp.sylow.index-below-p]], [[grp.sylow.sylow-intersection-normaliser]], [[grp.sylow.forced-means-normal]], [[grp.sylow.mersenne-order]].
*Packaging.* Contradiction, by cases on the shape of the order.

**Comparing the two proofs.** Proof A is an algorithm on the order for all but two orders: three mechanical tests (a prime power, forced at a prime, a factorial on an allowed value of $n_p$) and a table that applies them, with two quoted theorems, each proved by a count of elements, at $30$ and $56$. It needs no theorem about the families $pq$, $p^2 q$ and $pqr$, and its factorial step extends to orders with no family theorem at all, such as $324$ and $3393$ below. Proof B is organised by the shape of the order and leans on theorems proved for whole families, each with its own argument. At $24$, $36$ and $48$ the two proofs differ in what they produce. The factorial in Proof A shows that a kernel is neither $\lbrace e \rbrace$ nor $G$ without naming it; the intersection in Proof B names the normal subgroup, the overlap $D$, and gives its order. The intersection also reaches orders where the factorial fails, such as $144$ (Exercise 10). Neither proof gets past $30$ and $56$ by factorials alone: both orders pass every factorial test ([[grp.sylow.false-every-test-passed-means-simple]]), and both proofs count elements there (or, for $30$, use the parity of a translation).

## Examples and false neighbours

<!-- unit: kind=example id=grp.sylow.eg-table-below-60 check=attacked,script -->
**Example (every order below $60$, with its argument).** The column *Proof A* gives the argument of Proof A of the main theorem: "prime" for a prime order; "$p$-group" for step (a); "forced at $p$" for step (b), naming the largest prime at which the order is forced; the value of $n_p$ excluded by a factorial for steps (c) and (d); and "counting" for steps (e) and (f). The column *Proof B* gives the first family of Proof B to which the order belongs, in the order $p$-group, $pq$, $p^2 q$, $pqr$, twice odd, $m < p$, and otherwise the argument used for it there.

| $n$ | factorised | Proof A | Proof B |
|---|---|---|---|
| $2$ | $2$ | prime: cyclic | prime |
| $3$ | $3$ | prime: cyclic | prime |
| $4$ | $2^2$ | $p$-group: centre | $p$-group |
| $5$ | $5$ | prime: cyclic | prime |
| $6$ | $2 \cdot 3$ | forced at $3$ | $pq$ |
| $7$ | $7$ | prime: cyclic | prime |
| $8$ | $2^3$ | $p$-group: centre | $p$-group |
| $9$ | $3^2$ | $p$-group: centre | $p$-group |
| $10$ | $2 \cdot 5$ | forced at $5$ | $pq$ |
| $11$ | $11$ | prime: cyclic | prime |
| $12$ | $2^2 \cdot 3$ | $n_2 = 3$ fails: $12 \nmid 3!$ | $p^2 q$ |
| $13$ | $13$ | prime: cyclic | prime |
| $14$ | $2 \cdot 7$ | forced at $7$ | $pq$ |
| $15$ | $3 \cdot 5$ | forced at $5$ | $pq$ |
| $16$ | $2^4$ | $p$-group: centre | $p$-group |
| $17$ | $17$ | prime: cyclic | prime |
| $18$ | $2 \cdot 3^2$ | forced at $3$ | $p^2 q$ |
| $19$ | $19$ | prime: cyclic | prime |
| $20$ | $2^2 \cdot 5$ | forced at $5$ | $p^2 q$ |
| $21$ | $3 \cdot 7$ | forced at $7$ | $pq$ |
| $22$ | $2 \cdot 11$ | forced at $11$ | $pq$ |
| $23$ | $23$ | prime: cyclic | prime |
| $24$ | $2^3 \cdot 3$ | $n_2 = 3$ fails: $24 \nmid 3!$ | intersection, $p = 2$ |
| $25$ | $5^2$ | $p$-group: centre | $p$-group |
| $26$ | $2 \cdot 13$ | forced at $13$ | $pq$ |
| $27$ | $3^3$ | $p$-group: centre | $p$-group |
| $28$ | $2^2 \cdot 7$ | forced at $7$ | $p^2 q$ |
| $29$ | $29$ | prime: cyclic | prime |
| $30$ | $2 \cdot 3 \cdot 5$ | counting: order $30$ | $pqr$ |
| $31$ | $31$ | prime: cyclic | prime |
| $32$ | $2^5$ | $p$-group: centre | $p$-group |
| $33$ | $3 \cdot 11$ | forced at $11$ | $pq$ |
| $34$ | $2 \cdot 17$ | forced at $17$ | $pq$ |
| $35$ | $5 \cdot 7$ | forced at $7$ | $pq$ |
| $36$ | $2^2 \cdot 3^2$ | $n_3 = 4$ fails: $36 \nmid 4!$ | intersection, $p = 3$ |
| $37$ | $37$ | prime: cyclic | prime |
| $38$ | $2 \cdot 19$ | forced at $19$ | $pq$ |
| $39$ | $3 \cdot 13$ | forced at $13$ | $pq$ |
| $40$ | $2^3 \cdot 5$ | forced at $5$ | forced at $5$ |
| $41$ | $41$ | prime: cyclic | prime |
| $42$ | $2 \cdot 3 \cdot 7$ | forced at $7$ | $pqr$ |
| $43$ | $43$ | prime: cyclic | prime |
| $44$ | $2^2 \cdot 11$ | forced at $11$ | $p^2 q$ |
| $45$ | $3^2 \cdot 5$ | forced at $5$ | $p^2 q$ |
| $46$ | $2 \cdot 23$ | forced at $23$ | $pq$ |
| $47$ | $47$ | prime: cyclic | prime |
| $48$ | $2^4 \cdot 3$ | $n_2 = 3$ fails: $48 \nmid 3!$ | intersection, $p = 2$ |
| $49$ | $7^2$ | $p$-group: centre | $p$-group |
| $50$ | $2 \cdot 5^2$ | forced at $5$ | $p^2 q$ |
| $51$ | $3 \cdot 17$ | forced at $17$ | $pq$ |
| $52$ | $2^2 \cdot 13$ | forced at $13$ | $p^2 q$ |
| $53$ | $53$ | prime: cyclic | prime |
| $54$ | $2 \cdot 3^3$ | forced at $3$ | twice odd |
| $55$ | $5 \cdot 11$ | forced at $11$ | $pq$ |
| $56$ | $2^3 \cdot 7$ | counting: order $56$ | counting |
| $57$ | $3 \cdot 19$ | forced at $19$ | $pq$ |
| $58$ | $2 \cdot 29$ | forced at $29$ | $pq$ |
| $59$ | $59$ | prime: cyclic | prime |

The stubborn orders are the six forced at no prime: $12, 24, 30, 36, 48, 56$. Four of them fall to a factorial; $30$ and $56$ need something beyond the factorial tests: a count of elements (or, at $30$, the parity of a translation). The check script computes this table and asserts that every row printed here is the row it computes. For each row it asserts the arithmetic on which the argument named rests: for "forced at $p$", that $1$ is the only allowed value of $n_p$; for a factorial, the allowed values and the failure of divisibility; for "intersection", the allowed values $\lbrace 1, k \rbrace$ and $k \not\equiv 1 \pmod{p^2}$; for "counting" at $30$ and $56$, the allowed values and the element counts; for a $p$-group or a family, the shape of the order. That each argument then excludes the order is not asserted; it rests on the theorems cited in Proofs A and B.

<!-- unit: kind=example id=grp.sylow.eg-orders-324-3393-4095 check=attacked,script -->
**Example (three larger orders, each settled first by a different argument).** The orders $324$ and $3393$ both fall to a factorial; what differs is the argument tried first, and at $4095$ neither a factorial nor a count works.

*Order $324 = 2^2 \cdot 3^4$: a factorial.* The number $n_3$ divides $4$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$; the $2$-part says nothing, since $n_2$ may be any of $1, 3, 9, 27, 81$. If $n_3 = 1$ the Sylow $3$-subgroup is normal. If $n_3 = 4$, conjugation on the four Sylow $3$-subgroups gives $\psi : G \to S_4$ with kernel $K \ne G$ ([[grp.sylow.sylow-count-factorial]]). The order of $G/K$ divides both $324$ and $4! = 24$, so it divides $\gcd(324, 24) = 12$, and $|K| \ge 324/12 = 27$. Either way $G$ has a normal subgroup other than $\lbrace e \rbrace$ and $G$, so no group of order $324$ is simple. The prime-power test gives the same at once: $3^4 = 81$ does not divide $(4 - 1)! = 6$.

*Order $3393 = 3^2 \cdot 13 \cdot 29$: counting elements, or a factorial.* The allowed values are

$$n_3 \in \lbrace 1, 13 \rbrace, \qquad n_{13} \in \lbrace 1, 261 \rbrace, \qquad n_{29} \in \lbrace 1, 117 \rbrace ,$$

since the divisors of $377 = 13 \cdot 29$ that are $1$ modulo $3$ are $1$ and $13$; those of $261 = 9 \cdot 29$ that are $1$ modulo $13$ are $1$ and $261 = 20 \cdot 13 + 1$; and those of $117 = 9 \cdot 13$ that are $1$ modulo $29$ are $1$ and $117 = 4 \cdot 29 + 1$. So the arithmetic leaves $n_{13} = 261$ and $n_{29} = 117$ possible. They cannot both happen: the primes $13$ and $29$ divide $3393$ once, so by [[grp.sylow.elements-of-order-p]] there would be $261 \cdot 12 = 3132$ elements of order $13$ and $117 \cdot 28 = 3276$ of order $29$, which is $6408 > 3393$ elements. So every group of order $3393$ has a normal Sylow $13$-subgroup or a normal Sylow $29$-subgroup. A second route uses the prime $3$ instead: if $n_3 = 13$, conjugation gives a map to $S_{13}$, and $3393 \nmid 13!$ because the prime $29$ is larger than every factor of $13!$; so the kernel is neither $\lbrace e \rbrace$ nor $G$. This route gives only non-simplicity. The prime-power test is silent at all three primes (for instance $9$ divides $376!$).

*Order $4095 = 3^2 \cdot 5 \cdot 7 \cdot 13$: one normaliser inside another.* The allowed values are

$$n_3 \in \lbrace 1, 7, 13, 91 \rbrace, \quad n_5 \in \lbrace 1, 21, 91 \rbrace, \quad n_7 \in \lbrace 1, 15 \rbrace, \quad n_{13} \in \lbrace 1, 105 \rbrace .$$

Suppose $G$ is simple of order $4095$. It is not abelian (its order is not prime), so $n_p > 1$ for each of the four primes. The factorial tests exclude only $n_3 = 7$, because $13 \nmid 7!$; the values $n_3 \in \lbrace 13, 91 \rbrace$, $n_5 \in \lbrace 21, 91 \rbrace$, $n_7 = 15$ and $n_{13} = 105$ all satisfy $4095 \mid k!/2$. The prime-power test is silent at every prime. Counting elements fails too: there would be $105 \cdot 12 = 1260$ elements of order $13$, $15 \cdot 6 = 90$ of order $7$, at most $91 \cdot 4 = 364$ of order $5$, and at most $91 \cdot 8 = 728$ elements of $3$-power order other than $e$; with $e$ that is at most $2443$ elements, fewer than $4095$.

What works is the normaliser of a Sylow $7$-subgroup $P_7$. Since $n_7 = 15$, $|N_G(P_7)| = 4095/15 = 273 = 3 \cdot 7 \cdot 13$. Inside $N_G(P_7)$, the number of Sylow $13$-subgroups divides $21$ and is $1$ modulo $13$; the divisors $1, 3, 7, 21$ of $21$ are $1, 3, 7, 8$ modulo $13$, so that number is $1$. So $N_G(P_7)$ has a unique Sylow $13$-subgroup $Q$, of order $13$, the full power of $13$ in $4095$. By [[grp.sylow.normaliser-inside-normaliser]], $n_{13}(G)$ divides $n_7(G) = 15$; but $n_{13}(G) = 105$. In terms of orders: $N_G(P_7) \le N_G(Q)$ would make $273$ divide $|N_G(Q)| = 4095/105 = 39$. This contradiction shows that no group of order $4095$ is simple.

<!-- unit: kind=false-statement id=grp.sylow.false-not-simple-means-normal-sylow check=attacked,script -->
**False: "a group that is not simple has a normal Sylow $p$-subgroup for some prime $p$ dividing its order."**

*Why it is tempting.* In the previous two lessons every argument that showed a group was not simple did so by producing a normal Sylow subgroup, and so did most steps of Proof A of the main theorem.

*Witness.* $S_4$. Its normal subgroups $V$ (of order $4$) and $A_4$ show it is not simple, yet $n_2(S_4) = 3$ and $n_3(S_4) = 4$ ([[grp.sylow.eg-sylow-subgroups-of-s4]]), so neither Sylow subgroup is normal. The trivial group is a witness of order $1$, since it is not simple and no prime divides its order; among non-trivial groups, $S_4$ is a witness of least order. A non-trivial group of prime power order is its own Sylow subgroup, and that is normal. Below $24$ the only order that is neither a prime power nor forced at some prime is $12$ ([[grp.sylow.eg-unforced-orders]]), and every group of order $12$ has a normal Sylow subgroup by part 1 of [[grp.sylow.order-12]].

*Where the argument fails.* In the opening pair, order $24$ was settled by a kernel, not by a Sylow subgroup: the normal subgroup found was $V$, of order $4$, which is not a Sylow subgroup of a group of order $24$. Arguments by factorials and by intersections produce normal subgroups of orders the arithmetic does not predict.

<!-- unit: kind=false-statement id=grp.sylow.false-factorial-test-without-m-above-one check=attacked,script -->
**False: "if $|G| = p^k m$ with $k \ge 1$, $p \nmid m$ and $p^k \nmid (m-1)!$, then $G$ is not simple."** (The hypothesis $m > 1$ of the prime-power test dropped.)

*Why it is tempting.* The hypothesis looks like a formality, and the inequality $p^k \nmid (m-1)!$ seems to carry the whole content.

*Witness.* $C_p$, for any prime $p$: here $k = 1$, $m = 1$, and $(m-1)! = 0! = 1$, which $p$ does not divide. But $C_p$ is simple.

*Where the argument fails.* In Proof A, the kernel of the action on the cosets of $S$ lies in $S$, and it is not $G$ only because $S \ne G$, that is $m > 1$. With $m = 1$ there is one coset, the action is trivial, and the kernel is all of $G$.

<!-- unit: kind=false-statement id=grp.sylow.false-abelian-simple-in-alternating check=attacked,script -->
**False: "a simple group with a subgroup of index $n > 1$ is isomorphic to a subgroup of $A_n$."** (The word "non-abelian" dropped.)

*Why it is tempting.* Faithfulness of the action needs only simplicity, and the extra step to $A_n$ seems to need nothing more.

*Witness.* $C_2$, with its trivial subgroup of index $2$. The action on the two cosets swaps them, a transposition, so the image is $S_2$, which is not inside $A_2 = \lbrace e \rbrace$. No other simple group is a witness. A non-abelian simple group is not one, by [[grp.sylow.simple-embeds-in-alternating]]. An abelian simple group $A$ is cyclic of prime order: every subgroup of $A$ is normal, and by Cauchy's theorem ([[grp.actions.cauchy]]) $A$ has a subgroup of prime order, which must be all of $A$. In $C_p$ the only subgroup of index greater than $1$ is $\lbrace e \rbrace$, of index $p$, and the action on its $p$ cosets is the action of $C_p$ on itself by translation, in which a generator acts as a $p$-cycle and every element as a power of it. For an odd prime $p$ a $p$-cycle is even, so $C_p$ lands in $A_p$. So $C_2$ is the only witness. The check script confirms the parities for $p \le 13$; the argument here covers every $p$.

*Where the argument fails.* In Proof A the kernel $L$ of the sign has index $2$, and it was excluded because it would be a normal subgroup other than $\lbrace e \rbrace$ and $G$. For $|G| = 2$, $L = \lbrace e \rbrace$, and nothing is excluded.

<!-- unit: kind=false-statement id=grp.sylow.false-even-order-index-two check=attacked,script -->
**False: "every group of even order has a subgroup of index $2$."** (The hypothesis that $k$ is odd dropped from the theorem on order $2k$.)

*Why it is tempting.* Cauchy's theorem gives an element of order $2$ in every group of even order, and that element is all Proof A seems to use.

*Witness.* $A_4$, of order $12$, has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). It is the smallest witness: the even orders below $12$ are $2, 4, 8$, prime powers, where a subgroup of index $2$ exists ([[grp.pgroups.maximal-subgroups]]), and $6, 10$, which are twice an odd number.

*Where the argument fails.* Left multiplication by $t = (1\,2)(3\,4)$ swaps the twelve elements of $A_4$ in six pairs, an even permutation; in fact every element of $A_4$ acts on $A_4$ by an even permutation, so the sign gives nothing. The parity count needs the number $k$ of pairs to be odd.

<!-- unit: kind=false-statement id=grp.sylow.false-sylow-intersection-is-normal check=attacked,script -->
**False: "if two Sylow $p$-subgroups meet in a subgroup of index $p$ in each, that subgroup is normal in $G$."**

*Why it is tempting.* It is what happened at orders $24$, $36$ and $48$ in Proof B of the main theorem, and in both groups of the opening pair.

*Witness.* $S_5$ with $p = 2$. The Sylow $2$-subgroups have order $8$, and $n_2(S_5) = 15$. The subgroups $D_a$ and $D_b$ of the opening pair, regarded as permutations of $1, \dots, 5$ fixing $5$, are two of them, and they meet in $V$, of index $2$ in each. But $V$ is not normal in $S_5$: its normaliser is the set of permutations fixing $5$, a copy of $S_4$ of index $5$.

*Where the argument fails.* The lemma bounds $[M : P]$ from below by $n_p(M) \ge p + 1$. At orders $24$, $36$ and $48$ the index $m$ of $P$ in $G$ was so small that the bound forced $M = G$. In $S_5$, $m = 15$: $[M : P] = 24/8 = 3$ attains the lower bound $p + 1 = 3$, but $3$ is a proper divisor of $15$, so $M$ has index $5$ in $G$ and need not be $G$.

<!-- unit: kind=false-statement id=grp.sylow.false-every-test-passed-means-simple check=attacked,script -->
**False: "if an order $n$, not a prime power, passes every factorial test, some group of order $n$ is simple."** Here $n = p^a m$ *passes* at $p$ when some allowed value $k > 1$ of $n_p$ has $n \mid k!/2$ and $p^a \mid (m-1)!$, and *passes every factorial test* when it passes at every prime dividing it.

*Why it is tempting.* The factorial tests use the order alone and can be tried at every prime, and at $60$ they are passed by an order that is the order of a simple group. (They are not the only tests on the order alone: the theorem on order twice an odd number excludes $30$ and $90$, which pass every factorial test, but it says nothing at $56$.)

*Witness.* $n = 30$, the smallest witness. At $p = 2$, $n_2 = 5$ is allowed and $30 \mid 5!/2 = 60$; at $p = 3$, $n_3 = 10$ and $30 \mid 10!/2$; at $p = 5$, $n_5 = 6$ and $30 \mid 6!/2 = 360$; and the prime-power test is silent at each prime. Yet no group of order $30$ is simple ([[grp.sylow.order-30]]). Below $100$ the orders that are not prime powers and pass every factorial test are $30$, $56$, $60$ and $90$; only $60$ is the order of a simple group, since no group of order $56$ is simple ([[grp.sylow.mersenne-order]]) and none of order $90$ is ([[grp.sylow.twice-odd-order]]).

*Where the argument fails.* Each factorial test looks at one action at a time and asks only whether the group is too big for it. The count of elements in [[grp.sylow.order-30]] uses that the Sylow subgroups for different primes must fit into one group of $30$ elements, which no single action sees.

## Exercises

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $|G| = 72$. List the values of $n_2$ and of $n_3$ that the counting theorem allows. Can $G$ be simple?

<details>
<summary>Solution</summary>

**Answer.** $n_2 \in \lbrace 1, 3, 9 \rbrace$ and $n_3 \in \lbrace 1, 4 \rbrace$. No.

$72 = 2^3 \cdot 3^2$. The number $n_2$ divides $9$ and is odd: $1$, $3$ or $9$. The number $n_3$ divides $8$ and is $1$ modulo $3$; the divisors $1, 2, 4, 8$ are $1, 2, 1, 2$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$.

If $n_3 = 1$ the Sylow $3$-subgroup, of order $9$, is normal. If $n_3 = 4$, conjugation on the four Sylow $3$-subgroups gives a homomorphism $G \to S_4$ whose kernel $K$ is not $G$ ([[grp.sylow.sylow-count-factorial]]). Since $72 \nmid 4! = 24$, $K \ne \lbrace e \rbrace$; more precisely $|G/K|$ divides $\gcd(72, 24) = 24$, so $|K| \ge 3$. Either way $G$ is not simple.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.compare-the-order-with-n-factorial]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The same two steps settle orders $36$ and $324$: the opening pair and [[grp.sylow.eg-orders-324-3393-4095]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false: every group of order $90$ has a normal subgroup of order $45$.

<details>
<summary>Solution</summary>

**Answer.** True.

$90 = 2 \cdot 45$ with $45$ odd, so by [[grp.sylow.twice-odd-order]] a group of order $90$ has a subgroup of index $2$, that is of order $45$, and it is normal. It consists of the elements of odd order.

The other tools of the lesson say less here. The order is forced at no prime: $n_2 \in \lbrace 1, 3, 5, 9, 15, 45 \rbrace$, $n_3 \in \lbrace 1, 10 \rbrace$, $n_5 \in \lbrace 1, 6 \rbrace$. And $90$ passes every factorial test ([[grp.sylow.false-every-test-passed-means-simple]]). The check script confirms, in $D_{45}$, $C_{90}$ and $D_5 \times C_9$, that the elements acting by even translations are exactly the $45$ elements of odd order.

**Techniques.** None from the registry. The solution applies the theorem on order twice an odd number directly; the moves inside its proof are [[tech.act-on-itself-by-translation]] and [[tech.track-a-parity-invariant]].

**Where else.** Proof B of [[grp.sylow.order-30]] is the same argument at order $30$; [[grp.classification.order-2p]] is the case of order $2p$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.03 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 3.** Find a non-abelian group $G$ and a subgroup $H$ of index $n > 1$ such that the action of $G$ on the left cosets of $H$ is faithful but some element of $G$ acts as an odd permutation of the cosets.

<details>
<summary>Solution</summary>

**Answer.** $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$, $n = 3$.

$H$ is the stabiliser of the point $3$, so the rule $gH \mapsto g(3)$ is a bijection from the three cosets to the three points, and it carries the action on cosets to the natural action on points (if $g'H$ corresponds to $g'(3)$, then $g g' H$ corresponds to $g(g'(3))$). The natural action of $S_3$ is faithful, and $(1\,2)$ acts as the transposition of the cosets $(1\,3)H$ and $(2\,3)H$ (corresponding to the points $1$ and $2$), fixing $H$; that is an odd permutation.

The theorem that a simple group acts by even permutations does not apply, because $S_3$ is not simple: $A_3$ is a normal subgroup of index $2$, and it is exactly the kernel of the sign of this action.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.act-on-cosets]].

**Where else.** The kernel of the sign of an action as a source of a subgroup of index $2$: Proof A of [[grp.sylow.twice-odd-order]] and [[grp.permutations.alternating-group]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Suppose $G$ is a simple group of order $168 = 2^3 \cdot 3 \cdot 7$. Using only the counting theorem and the fact that $|G|$ divides $k!/2$ whenever $G$ has $k > 1$ Sylow $p$-subgroups, find the values of $n_2$, $n_3$ and $n_7$ that remain possible.

<details>
<summary>Solution</summary>

**Answer.** $n_7 = 8$, $n_3 \in \lbrace 7, 28 \rbrace$, $n_2 \in \lbrace 7, 21 \rbrace$.

$G$ is not abelian, since $168$ is not prime, so $n_p > 1$ for each $p$ (the remark after [[grp.sylow.simple-embeds-in-alternating]]).

- $n_7$ divides $24$ and is $1$ modulo $7$: the divisors are $1, 2, 3, 4, 6, 8, 12, 24$, and only $1$ and $8$ qualify. So $n_7 = 8$, and $168 \mid 8!/2 = 20160$, as it must.
- $n_3$ divides $56$ and is $1$ modulo $3$: the candidates are $1, 4, 7, 28$. The value $4$ fails, since $4!/2 = 12 < 168$. The values $7$ and $28$ pass: $7!/2 = 2520 = 15 \cdot 168$, and $28!/2$ is a multiple of $7!/2$.
- $n_2$ divides $21$ and is odd: $1, 3, 7, 21$. The value $3$ fails ($3!/2 = 3$); $7$ and $21$ pass as before.

The test cannot decide between the two remaining values at $3$ and at $2$. The group $\mathrm{GL}_3(\mathbb{F}_2)$ of invertible $3 \times 3$ matrices over the field with two elements has order $168$ and is simple ([[grp.linear.psl-simple]]); the check script finds $n_7 = 8$, $n_3 = 28$ and $n_2 = 21$ in it ([[grp.sylow.eg-gl3-f2]]).

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** [[grp.sylow.simple-168-first-facts]] continues from here; [[grp.sylow.order-60-sylow-numbers]] does the same at order $60$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.05 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 5.** Supply the missing step.

> Let $|G| = 48$ and suppose $n_2(G) = 3$. Since $3 \not\equiv 1 \pmod 4$, there are Sylow $2$-subgroups $P \ne Q$ whose intersection $D$ has order $8$, of index $2$ in each. Then $D$ is normal in $P$ and in $Q$, so $M = N_G(D)$ contains $P$ and $Q$. $\underline{\qquad\qquad}$ Hence $M = G$, and $D$ is a normal subgroup of $G$ of order $8$.

<details>
<summary>Solution</summary>

**Answer.** Since $P \le M$, $16$ divides $|M|$, and since $|M|$ divides $48$, $16$ is the largest power of $2$ dividing $|M|$; so $P$ and $Q$ are two different Sylow $2$-subgroups of $M$, so $n_2(M) > 1$. But $n_2(M)$ divides $[M : P]$, which divides $[G : P] = 3$. So $[M : P] = 3$ and $|M| = 48$.

The step is part 2 of [[grp.sylow.sylow-intersection-normaliser]] at an order where the index of $P$ is a prime: a divisor of $3$ greater than $1$ can only be $3$.

**Techniques.** [[tech.normalise-a-sylow-intersection]], [[tech.narrow-the-sylow-count]] (inside $M$).

**Where else.** The same step at orders $24$ and $36$ in Proof B of [[grp.sylow.no-simple-below-60]], and in part (b) of [[x.grp.sylow.conjugacy-and-counting.16]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** The lines below, in the right order, prove: *if $G$ is simple, $|G| = p^k m$ with $p \nmid m$ and $m > 1$, then $p^k$ divides $(m-1)!$.* Two lines do not belong. Give the order and name the two lines.

- **A.** Let $G$ act by left multiplication on the $m$ left cosets of $S$; this gives a homomorphism $\varphi$ from $G$ to $S_m$.
- **B.** The kernel of $\varphi$ is a normal subgroup contained in $S$, and $S \ne G$ because $m > 1$, so the kernel is not $G$.
- **C.** Since $G$ is simple, the kernel is $\lbrace e \rbrace$, and $\varphi$ is injective.
- **D.** So $p^k m$ divides $|S_m| = m!$, by Lagrange's theorem.
- **E.** Since $m! = m \cdot (m-1)!$, dividing by $m$ gives $p^k \mid (m-1)!$.
- **F.** Let $S$ be a Sylow $p$-subgroup of $G$; it has order $p^k$ and index $m$.
- **G.** Since $n_p = m$, every Sylow $p$-subgroup is its own normaliser.
- **H.** Since $p \nmid m$, no factor of $m!$ is divisible by $p$.

<details>
<summary>Solution</summary>

**Answer.** F, A, B, C, D, E. Lines G and H do not belong.

F introduces $S$, which A uses. A defines $\varphi$, B finds its kernel inside $S$ and not equal to $G$, C uses simplicity to make $\varphi$ injective, D applies Lagrange's theorem to the image, which is isomorphic to $G$, and E cancels $m$. Line G is unjustified: nothing says $n_p = m$ (in $A_5$ with $p = 5$, $m = 12$ and $n_5 = 6$). Line H is false: $p \nmid m$ does not stop smaller factors of $m!$ from being multiples of $p$ (with $p = 3$ and $m = 4$, the factor $3$ of $4!$ is divisible by $3$). Neither is needed.

**Techniques.** [[tech.act-on-cosets]], [[tech.list-the-possible-kernels]].

**Where else.** The same chain, with $S$ replaced by a subgroup of any index, is [[grp.actions.n-factorial]]; with conjugation on Sylow subgroups in place of cosets it is [[grp.sylow.sylow-count-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.07 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 7.** The following argument claims that no group of order $60$ is simple. Since $A_5$ is a simple group of order $60$, some step is wrong. Find the first wrong step and say why it is wrong.

> Suppose $G$ is simple of order $60 = 2^2 \cdot 3 \cdot 5$.
> (1) $n_3 \in \lbrace 1, 4, 10 \rbrace$. Simplicity excludes $1$, and $4$ is excluded because $60 \nmid 4!$. So $n_3 = 10$, and a Sylow $3$-subgroup has a normaliser of order $6$.
> (2) $n_2 \in \lbrace 1, 3, 5, 15 \rbrace$. Simplicity excludes $1$, and $3$ is excluded because $60 \nmid 3!$. So $n_2 \in \lbrace 5, 15 \rbrace$.
> (3) Neither $5$ nor $15$ is $1$ modulo $4$. So there are Sylow $2$-subgroups $P \ne Q$ whose intersection $D$ has order $2$.
> (4) $D$ has index $2$ in $P$ and in $Q$, so $M = N_G(D)$ contains both, and $n_2(M) \ge 3$. So $|M| = 4t$ where $t$ divides $15$ and is a multiple of $n_2(M)$; $t \in \lbrace 3, 5, 15 \rbrace$.
> (5) If $t = 15$ then $D$ is normal in $G$. If $t = 5$ then $M$ has index $3$, and $G$ maps to $S_3$ with a kernel other than $\lbrace e \rbrace$ and $G$. So $t = 3$: $|M| = 12$ and $n_2(M) = 3$.
> (6) A group of order $12$ with three Sylow $2$-subgroups has a normal Sylow $3$-subgroup, so the Sylow $3$-subgroup $R$ of $M$ is normal in $M$. Then $M \le N_G(R)$, so $12$ divides $|N_G(R)| = 6$, which is absurd.

<details>
<summary>Solution</summary>

**Answer.** Step (3): $5 \equiv 1 \pmod 4$.

Of the two values left in step (2), only $15$ is not $1$ modulo $4$. When $n_2 = 5$, part 2 of [[grp.sylow.counting-mod-higher-power]] puts no constraint on the intersections, and indeed in $A_5$, where $n_2 = 5$, any two Sylow $2$-subgroups meet in $\lbrace e \rbrace$ (the check script confirms it). So there is no $D$ to work with.

The other steps are correct. Step (1) uses $n_3 = [G : N_G(P_3)]$, so $|N_G(P_3)| = 6$. Steps (4) and (5) are [[grp.sylow.sylow-intersection-normaliser]] and the factorial test. Step (6) is part 1 of [[grp.sylow.order-12]] followed by the move of [[grp.sylow.normaliser-inside-normaliser]], made with $M$ in place of the normaliser of a Sylow subgroup: a subgroup with only one Sylow $3$-subgroup lies in that subgroup's normaliser. So with the error repaired the argument proves something true: in a simple group of order $60$, $n_2 \ne 15$, hence $n_2 = 5$. That is one of the facts of [[grp.sylow.order-60-sylow-numbers]].

**Techniques.** None from the registry. The flaw is found by checking each congruence against the numbers; the argument itself uses [[tech.normalise-a-sylow-intersection]] and [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same congruence modulo $p^2$ is read correctly at orders $24$, $36$ and $48$ in Proof B of [[grp.sylow.no-simple-below-60]], and its converse fails in [[grp.sylow.false-converse-of-higher-power-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Prove that no group of order $132$ is simple.

<details>
<summary>Solution</summary>

$132 = 2^2 \cdot 3 \cdot 11$. Suppose $G$ is simple of order $132$; then no Sylow subgroup is normal, so $n_p > 1$ for $p = 2, 3, 11$.

$n_{11}$ divides $12$ and is $1$ modulo $11$; among $1, 2, 3, 4, 6, 12$ only $1$ and $12$ qualify, so $n_{11} = 12$. $n_3$ divides $44$ and is $1$ modulo $3$; the divisors $1, 2, 4, 11, 22, 44$ are $1, 2, 1, 2, 1, 2$ modulo $3$, so $n_3 \in \lbrace 4, 22 \rbrace$. If $n_3 = 4$, the action on the four Sylow $3$-subgroups has a kernel other than $\lbrace e \rbrace$ and $G$, because $132 \nmid 4! = 24$ ([[grp.sylow.sylow-count-factorial]]). So $n_3 = 22$.

The primes $11$ and $3$ divide $132$ once, so by [[grp.sylow.elements-of-order-p]] $G$ has $12 \cdot 10 = 120$ elements of order $11$ and $22 \cdot 2 = 44$ elements of order $3$. That is $164$ elements other than $e$ in a group with $131$ of them, a contradiction. $\blacksquare$

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.compare-the-order-with-n-factorial]], [[tech.count-elements-until-no-room]].

**Where else.** Counting alone settles [[grp.sylow.order-pqr]] and the order $3393$ in [[grp.sylow.eg-orders-324-3393-4095]]; a factorial first and a count after is also the shape of Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Prove that no group of order $112$ is simple. Check that $112$ divides $7!$, and say why that does not spoil the argument.

<details>
<summary>Solution</summary>

$112 = 2^4 \cdot 7$. The number $n_2$ divides $7$ and is odd, so $n_2 \in \lbrace 1, 7 \rbrace$; $n_7$ divides $16$ and is $1$ modulo $7$, so $n_7 \in \lbrace 1, 8 \rbrace$.

Suppose $G$ is simple. It is not abelian, as $112$ is not prime, so $n_2 = 7$. By part 2 of [[grp.sylow.simple-embeds-in-alternating]], $G$ is isomorphic to a subgroup of $A_7$, so $112$ divides $7!/2 = 2520$. But $2520 = 22 \cdot 112 + 56$, so it does not. This contradiction proves the claim. $\blacksquare$

$7! = 5040 = 45 \cdot 112$, so the comparison with $S_7$ alone would have allowed $G$ to embed; the factor $2$ gained from the alternating group is what decides. The other prime does not help either: $n_7 = 8$ and $112$ divides $8!/2 = 20160$. Another route to the same contradiction is the variant of Proof A of the prime-power test: a Sylow $2$-subgroup $S$ of index $7$ fixes one coset, so in a simple $G$ its image lies in the stabiliser of a point in $A_7$, a copy of $A_6$ of order $360 = 2^3 \cdot 45$, which has no subgroup of order $16$.

Exercise 15 of [[lesson.grp.sylow.counting-elements]] proves more: every group of order $112$ has a normal Sylow subgroup ([[x.grp.sylow.counting-elements.15]]).

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** [[grp.sylow.simple-of-order-60]] uses the embedding in $A_5$; Exercise 13 uses the embedding in $A_6$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Prove that no group of order $144$ is simple.

<details>
<summary>Solution</summary>

$144 = 2^4 \cdot 3^2$. Suppose $G$ is simple; it is not abelian. The number $n_3$ divides $16$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 4, 16 \rbrace$. Simplicity excludes $1$. If $n_3 = 4$, $G$ would embed in $A_4$ ([[grp.sylow.simple-embeds-in-alternating]]), of order $12 < 144$. So $n_3 = 16$.

Now $16 \equiv 7 \pmod 9$, so by part 3 of [[grp.sylow.sylow-intersection-normaliser]] there are Sylow $3$-subgroups $P \ne Q$ (of order $9$) meeting in a subgroup $D$ of order $3$. Let $M = N_G(D)$. By part 2, $|M| = 9t$, where $t = [M : P]$ divides $16$ and is a multiple of $n_3(M)$, which is at least $2$ and $1$ modulo $3$, so at least $4$. Hence $t \in \lbrace 4, 8, 16 \rbrace$, and $[G : M] = 16/t \in \lbrace 4, 2, 1 \rbrace$.

- $[G : M] = 1$: $D$ is normal in $G$, of order $3$, against simplicity.
- $[G : M] = 2$: by part 1 of [[grp.sylow.simple-embeds-in-alternating]], $|G|$ divides $2!/2 = 1$, which is absurd.
- $[G : M] = 4$: $|G|$ divides $4!/2 = 12$, which is absurd.

So no group of order $144$ is simple. $\blacksquare$

None of the arithmetic tests of the lesson reaches $144$: it is forced at no prime, $n_2 = 3$ and $n_3 = 4$ fail the factorial test but $n_2 = 9$ and $n_3 = 16$ pass it, and the prime-power test is silent. The intersection is what decides.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.normalise-a-sylow-intersection]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same lemma settles $24$, $36$ and $48$ in Proof B of [[grp.sylow.no-simple-below-60]]; [[grp.sylow.simple-of-order-60]] uses the normaliser of an intersection to find a subgroup of index $5$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Prove that no group of order $180$ is simple.

<details>
<summary>Solution</summary>

$180 = 2^2 \cdot 3^2 \cdot 5$. Suppose $G$ is simple; it is not abelian, so $n_p > 1$ for each $p$.

*The prime $5$.* $n_5$ divides $36$ and is $1$ modulo $5$, so $n_5 \in \lbrace 6, 36 \rbrace$. If $n_5 = 6$, then $G$ is isomorphic to a subgroup $H$ of $A_6$ ([[grp.sylow.simple-embeds-in-alternating]]), of order $180$ and index $360/180 = 2$. A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), and it is neither $\lbrace e \rbrace$ nor $A_6$; but $A_6$ is simple ([[grp.permutations.an-simple]]). So $n_5 = 36$, and since $5$ divides $180$ once, $G$ has $36 \cdot 4 = 144$ elements of order $5$ ([[grp.sylow.elements-of-order-p]]).

*The prime $3$.* $n_3$ divides $20$ and is $1$ modulo $3$, so $n_3 \in \lbrace 4, 10 \rbrace$; $n_3 = 4$ would embed $G$ in $A_4$, of order $12$. So $n_3 = 10$. Here $10 \equiv 1 \pmod 9$, so the congruence modulo $9$ gives no intersection. Count instead. If every two of the ten Sylow $3$-subgroups met in $\lbrace e \rbrace$, they would contain $10 \cdot 8 = 80$ elements other than $e$, all of order $3$ or $9$, so different from the $144$ elements of order $5$; and $144 + 80 = 224 > 179$. So two of them, $P \ne Q$, meet in a subgroup $D \ne \lbrace e \rbrace$; since $D \ne P$, its order is $3$, and its index in $P$ is $3$.

*The normaliser of $D$.* By part 2 of [[grp.sylow.sylow-intersection-normaliser]], $M = N_G(D)$ has order $9t$, where $t = [M : P]$ divides $20$ and is a multiple of $n_3(M) \ge 4$, which is $1$ modulo $3$; so $n_3(M) \in \lbrace 4, 10 \rbrace$ and $t \in \lbrace 4, 10, 20 \rbrace$. Then $[G : M] = 20/t \in \lbrace 5, 2, 1 \rbrace$. Index $1$ makes $D$ normal; index $2$ or $5$ would make $|G|$ divide $2!/2 = 1$ or $5!/2 = 60$. Each is impossible. $\blacksquare$

The lemma on the intersection was stated for an overlap of index $p$, whatever produced it; here a count produced it, not the congruence.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.compare-the-order-with-n-factorial]], [[tech.count-elements-until-no-room]], [[tech.normalise-a-sylow-intersection]], [[tech.list-the-possible-kernels]].

**Where else.** Exercise 10 reaches its intersection by the congruence; [[grp.sylow.simple-of-order-60]] counts its way to an overlap of Sylow $2$-subgroups in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Prove that every group of order $315 = 3^2 \cdot 5 \cdot 7$ has a normal Sylow $3$-subgroup or a normal Sylow $5$-subgroup. Check also that counting elements and the factorial tests do not settle whether a group of this order can be simple.

<details>
<summary>Solution</summary>

The allowed values: $n_3$ divides $35$ and is $1$ modulo $3$, so $n_3 \in \lbrace 1, 7 \rbrace$ ($5$ and $35$ are $2$ modulo $3$); $n_5$ divides $63$ and is $1$ modulo $5$, so $n_5 \in \lbrace 1, 21 \rbrace$; $n_7$ divides $45$ and is $1$ modulo $7$, so $n_7 \in \lbrace 1, 15 \rbrace$.

Suppose $n_3 = 7$, and let $P$ be a Sylow $3$-subgroup. Then $|N_G(P)| = 315/7 = 45 = 3^2 \cdot 5$. In a group of order $45$ the number of Sylow $5$-subgroups divides $9$ and is $1$ modulo $5$, so it is $1$. So $N_G(P)$ has a unique Sylow $5$-subgroup $Q$, of order $5$, the full power of $5$ in $315$. By [[grp.sylow.normaliser-inside-normaliser]], $n_5(G)$ divides $n_3(G) = 7$. Since $21 \nmid 7$, $n_5(G) = 1$. So either $n_3 = 1$ or $n_5 = 1$. $\blacksquare$

*The other tests.* If no Sylow subgroup were normal, there would be $15 \cdot 6 = 90$ elements of order $7$ and $21 \cdot 4 = 84$ of order $5$, $174$ in all, leaving $141$ elements, more than enough for Sylow $3$-subgroups of order $9$: no contradiction. The factorial tests pass: $315$ divides $7!/2 = 2520$, $15!/2$ and $21!/2$, and the prime-power test is silent at each prime ($9 \mid 34!$, $5 \mid 62!$, $7 \mid 44!$).

**Techniques.** [[tech.narrow-the-sylow-count]]. The decisive move, putting one Sylow normaliser inside another, is not yet in the registry; see the techniques section of this lesson.

**Where else.** The same move settles order $4095$ in [[grp.sylow.eg-orders-324-3393-4095]], and it is step (6) of Exercise 7; in disguise it is in [[grp.sylow.false-every-allowed-count-occurs]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Prove that no group of order $120$ is simple.

<details>
<summary>Solution</summary>

$120 = 2^3 \cdot 3 \cdot 5$. Suppose $G$ is simple; it is not abelian. The number $n_5$ divides $24$ and is $1$ modulo $5$: of $1, 2, 3, 4, 6, 8, 12, 24$ only $1$ and $6$ qualify, and simplicity excludes $1$. So $n_5 = 6$, and by [[grp.sylow.simple-embeds-in-alternating]] $G$ is isomorphic to a subgroup $H$ of $A_6$, of order $120$ and index $360/120 = 3$.

Let $A_6$ act on the three left cosets of $H$. The kernel of this action is a normal subgroup of $A_6$, and it is not $A_6$ because the action is transitive on three points. Since $A_6$ is simple ([[grp.permutations.an-simple]]), the kernel is $\lbrace e \rbrace$, and $A_6$ embeds in $S_3$. But $|A_6| = 360 > 6 = |S_3|$. This contradiction proves the claim. $\blacksquare$

Groups of order $120$ exist in which every $n_p$ is greater than $1$, for instance $S_5$ ($n_5 = 6$, $n_3 = 10$, $n_2 = 15$), so no argument from Sylow numbers alone can work here; the simplicity of $A_6$ is what settles it.

**Techniques.** [[tech.compare-the-order-with-n-factorial]], [[tech.act-on-cosets]], [[tech.list-the-possible-kernels]].

**Where else.** [[grp.permutations.normal-subgroups-of-sn]] makes the same use of the simplicity of $A_n$; Exercise 11 uses it at index $2$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.14 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 14.** Let $n = p^a m$ with $p \nmid m$ and $m > 1$. Settle each statement.

(a) If $p^a \nmid (m-1)!$, then $n \nmid k!$ for every value $k$ of $n_p$ that the counting theorem allows.

(b) If some value $k > 1$ of $n_p$ is allowed, and $n \nmid k!$ for every allowed $k > 1$, then $p^a \nmid (m-1)!$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False; the smallest witness is $n = 72$ with $p = 3$.

(a) An allowed value $k$ divides $m$, so $k \le m$ and $k!$ divides $m!$. If $n \mid k!$, then $p^a m \mid m! = m \cdot (m-1)!$, and dividing by $m$ gives $p^a \mid (m-1)!$. This is the contrapositive of (a). The check script confirms (a) for every $n < 3000$ and every prime $p$ dividing $n$; the argument here proves it for all $n$. So the prime-power test at $p$ never excludes an order that the factorial test on $n_p$ at the same prime fails to exclude: it is the weaker test of the two, and its use is that it needs no list of allowed values.

(b) $72 = 3^2 \cdot 8$. The allowed values of $n_3$ are $1$ and $4$, and $72 \nmid 4! = 24$. But $9 \mid 7! = 5040 = 9 \cdot 560$. The check script confirms that no smaller $n$, at any prime $p$, has the property. The test on $n_3$ is stronger here because it uses that $n_3$ is a divisor of $8$ that is $1$ modulo $3$, not merely a number at most $8$.

**Techniques.** [[tech.ask-for-the-converse]].

**Where else.** [[grp.sylow.false-factorial-converse]] is another converse that fails in the same family of tests; [[grp.sylow.false-every-test-passed-means-simple]] shows that passing all of them proves nothing.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.15 form=true-false marking=rule level=3 check=attacked -->
**Exercise 15.** True or false: if a finite group $G$ of even order has a cyclic Sylow $2$-subgroup, then $G$ has a normal subgroup of index $2$. If true, which such groups are simple?

<details>
<summary>Solution</summary>

**Answer.** True. Of these groups only $C_2$ is simple.

Let $|G| = 2^a m$ with $a \ge 1$ and $m$ odd, and let $g$ generate a Sylow $2$-subgroup, so $|g| = 2^a$. Let $\lambda_g$ be the permutation $x \mapsto gx$ of the set $G$ ([[grp.permutations.cayley]]). Starting from any $x$, the elements $x, gx, g^2 x, \dots$ are distinct until $g^{2^a} x = x$, since $g^i x = g^j x$ forces $g^{i-j} = e$. So $\lambda_g$ is a product of disjoint cycles, each of length $2^a$, one for each right coset $\langle g \rangle x$, and there are $|G| / 2^a = m$ of them. A cycle of even length $2^a$ is an odd permutation, and $m$ is odd, so $\mathrm{sgn}(\lambda_g) = (-1)^m = -1$ ([[grp.permutations.sign]]). Hence $x \mapsto \mathrm{sgn}(\lambda_x)$ is a homomorphism from $G$ onto $\lbrace 1, -1 \rbrace$, and its kernel is a normal subgroup of index $2$.

If $|G| > 2$, that subgroup is neither $\lbrace e \rbrace$ nor $G$, so $G$ is not simple; if $|G| = 2$, $G = C_2$, which is simple. The check script confirms the odd translation in $C_5 \rtimes C_4$, the dicyclic group of order $12$, $C_{12}$ and $C_7 \rtimes C_4$.

The theorem on order twice an odd number is the case $a = 1$. For $a \ge 2$ the hypothesis that the Sylow $2$-subgroup is cyclic cannot be dropped: $A_4$ has Sylow $2$-subgroup $V_4$ and no subgroup of index $2$ ([[grp.sylow.false-even-order-index-two]]).

**Techniques.** [[tech.act-on-itself-by-translation]], [[tech.track-a-parity-invariant]].

**Where else.** Proof A of [[grp.sylow.twice-odd-order]]; Proof B of [[grp.sylow.order-30]]. Proof B of [[grp.sylow.twice-odd-order]] reaches the same conclusion by [[grp.extensions.burnside-normal-complement]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.16 form=prove marking=judged level=2 check=attacked -->
**Exercise 16.** Let $p$ be a prime and $m > 1$ an integer not divisible by $p$.

(a) Prove that the largest power of $p$ dividing $N!$ is $p^v$ with $v = \sum_{i \ge 1} \lfloor N / p^i \rfloor$, and deduce $v < N/(p-1)$ for $N \ge 1$.

(b) Deduce that no group of order $p^k m$ with $k \ge (m-1)/(p-1)$ is simple.

(c) For $p = 2$ and $m = 3, 5, 7, 9$, find the least $k$ for which the prime-power test excludes the order $2^k m$, and compare it with the bound in (b).

<details>
<summary>Solution</summary>

(a) Each integer $j$ with $1 \le j \le N$ contributes to $v$ the exponent of $p$ in $j$, which is the number of $i \ge 1$ with $p^i \mid j$. So $v$ counts the pairs $(i, j)$ with $p^i \mid j$, and for fixed $i$ there are $\lfloor N / p^i \rfloor$ such $j$. Hence $v = \sum_{i \ge 1} \lfloor N/p^i \rfloor \le \sum_{i \ge 1} N/p^i = N/(p-1)$, and the inequality is strict because the terms with $p^i > N$ are $0$ on the left and positive on the right.

(b) Apply (a) with $N = m - 1 \ge 1$: the power of $p$ in $(m-1)!$ is less than $(m-1)/(p-1) \le k$. So $p^k \nmid (m-1)!$, and [[grp.sylow.prime-power-factorial-test]] shows that a group of order $p^k m$ is not simple. $\blacksquare$

(c) The test excludes $2^k m$ exactly when $k$ exceeds the power of $2$ in $(m-1)!$. That power is $1$ in $2!$, $3$ in $4!$, $4$ in $6!$ and $7$ in $8!$. So the least $k$ is $2$, $4$, $5$, $8$ for $m = 3, 5, 7, 9$, against the bound $m - 1 = 2, 4, 6, 8$ of (b). The bound is attained for $m = 3, 5, 9$, where $m - 1$ is a power of $2$, and not for $m = 7$.

So for each fixed $m$ only finitely many orders $p^k m$, with $p$ a prime not dividing $m$ and $k \ge 1$, can be orders of simple groups. For a prime $p > m$ the bound $(m-1)/(p-1)$ is less than $1$, so (b) excludes every $p^k m$ with $k \ge 1$ (indeed $p \nmid (m-1)!$). Only the finitely many primes $p < m$ remain, and for each of them only the finitely many $k < (m-1)/(p-1)$.

**Techniques.** [[tech.count-two-ways]] (pairs $(i, j)$ in (a)), [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same count of pairs gives the order of a Sylow $p$-subgroup of $S_n$ in [[grp.sylow.sylow-of-sn]]; [[grp.sylow.normal-core-of-a-sylow]] uses the same power of $p$ in $m!$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.17 form=explore marking=judged level=4 check=attacked -->
**Exercise 17.** Say that an order $n$, with $2 \le n < 200$ and $n$ not prime, *survives* if none of the following excludes it: (i) $n$ is a prime power; (ii) $n$ is forced at some prime; (iii) $n$ is twice an odd number; (iv) at some prime $p$ dividing $n$, every allowed value $k > 1$ of $n_p$ has $n \nmid k!/2$; (v) at some prime $p$, $n = p^a m$ with $m > 1$ and $p^a \nmid (m-1)!$.

(a) Find the orders that survive.
(b) Decide, for each, whether a simple group of that order exists.
(c) What do (a) and (b) say about the non-abelian simple groups of order below $200$?

<details>
<summary>Solution</summary>

(a) A computer search, or a patient hand search organised by the factorisation, gives the survivors $56, 60, 105, 120, 132, 144, 168, 180$; the check script confirms the list.

(b)
- $56 = 2^3 \cdot 7$: a Sylow $2$- or $7$-subgroup is normal ([[grp.sylow.mersenne-order]]).
- $105 = 3 \cdot 5 \cdot 7$: the Sylow $7$-subgroup is normal ([[grp.sylow.order-pqr]]).
- $132$: Exercise 8, by counting elements.
- $144$: Exercise 10, by the normaliser of a Sylow intersection.
- $180$: Exercise 11, by counting, the simplicity of $A_6$ and an intersection.
- $120$: Exercise 13, by the simplicity of $A_6$.
- $60$: $A_5$ is simple ([[grp.permutations.a5-simple]]).
- $168$: $\mathrm{GL}_3(\mathbb{F}_2)$ is simple ([[grp.linear.psl-simple]]; over $\mathbb{F}_2$ the only scalar matrix is the identity and every determinant is $1$, so $\mathrm{GL}_3(\mathbb{F}_2) = \mathrm{PSL}_3(\mathbb{F}_2)$).

(c) Together with the main theorem, every non-abelian simple group of order below $200$ has order $60$ or $168$, which is the order part of [[grp.classification.simple-up-to-200]]. That statement says more, that there is only one group of each of these orders up to isomorphism; this lesson does not prove that ([[grp.sylow.simple-of-order-60]] does it for $60$).

A reader might also notice: the only odd survivor is $105$, and it falls to the theorem on order $pqr$; tests (iv) and (v) never exclude an order that (iv) alone does not (Exercise 14(a)), so (v) can be dropped from the list without changing it; and the survivors that are not orders of simple groups each needed one idea beyond the factorial tests: a count, an intersection, or the simplicity of a larger alternating group.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.compare-the-order-with-n-factorial]], [[tech.count-elements-until-no-room]], [[tech.normalise-a-sylow-intersection]].

**Where else.** [[grp.sylow.eg-unforced-orders]] is a search of the same kind for the arithmetic test alone; [[grp.sylow.eg-table-below-60]] is its exhaustive version below $60$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.no-simple-below-60.18 form=prove marking=judged level=2 check=attacked -->
**Exercise 18.** Let $G$ be a non-abelian simple group with a subgroup $H$ of index $n$, where $1 < n$.

(a) Prove that $n \ge 5$.
(b) Prove that if $n = 5$ then $G \cong A_5$.

<details>
<summary>Solution</summary>

By [[grp.sylow.simple-embeds-in-alternating]], the action on the cosets of $H$ is an isomorphism $\varphi$ from $G$ onto a subgroup of $A_n$, so $|G|$ divides $n!/2$.

(a) By [[grp.sylow.no-simple-below-60]], $|G| \ge 60$. For $n = 2, 3, 4$, $n!/2 = 1, 3, 12$, all smaller than $60$. So $n \ge 5$.

(b) If $n = 5$, $|G|$ divides $5!/2 = 60$ and is at least $60$, so $|G| = 60 = |A_5|$. Then $\varphi(G)$ is a subgroup of $A_5$ of order $60$, which is $A_5$, and $\varphi$ is an isomorphism from $G$ onto $A_5$. $\blacksquare$

**Techniques.** [[tech.identify-by-a-faithful-action-and-order]], [[tech.act-on-cosets]].

**Where else.** [[grp.sylow.simple-of-order-60]] finds a subgroup of index $5$ in a simple group of order $60$ and then argues as in (b); Proof A of [[grp.sylow.order-12]] identifies $A_4$ by a faithful action in the same way.

</details>

## Techniques in this lesson

**[[tech.compare-the-order-with-n-factorial]]: from $k > 1$ Sylow subgroups, or a subgroup of index $k > 1$, get a map to $S_k$ (to $A_k$ for a simple group), and compare orders.** Used in the opening pair, in the theorem that a simple group acts by even permutations, in Proof A of the prime-power test, in steps (c) and (d) of Proof A of the main theorem, in the examples of orders $324$ and $3393$, and in Exercises 1, 4, 7, 8, 9, 10, 11, 13, 16, 17. Where else: [[grp.sylow.sylow-count-factorial]]; [[grp.actions.n-factorial]]; [[grp.sylow.simple-of-order-60]].

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$.** The first step of nearly every argument: the opening pair, both proofs of the main theorem, the three examples, and Exercises 1, 4, 5, 7, 8, 9, 10, 11, 12. Where else: [[grp.sylow.forced-means-normal]]; [[grp.sylow.counting]].

**[[tech.count-elements-until-no-room]].** Used for $30$ and $56$ in both proofs of the main theorem (through the theorems cited), for $3393$ in the examples, and in Exercises 8, 11 and 17. Where else: [[grp.sylow.order-p2q]]; [[grp.sylow.order-pqr]].

**[[tech.normalise-a-sylow-intersection]]: take two Sylow subgroups meeting in index $p$ and study the normaliser of the overlap.** The lemma on the normaliser of a Sylow intersection is this move; used at $24$, $36$ and $48$ in Proof B of the main theorem and in Exercises 5, 7, 10, 11 and 17. The false statement on $S_5$ shows where it stops. Where else: [[x.grp.sylow.conjugacy-and-counting.16]]; [[grp.sylow.simple-of-order-60]].

**[[tech.act-by-conjugation-on-subgroups]].** Conjugation on the Sylow subgroups in the opening pair, in part 2 of the theorem on even permutations, and in Exercise 1. Where else: [[grp.sylow.counting]]; [[grp.sylow.order-12]].

**[[tech.act-on-cosets]].** Part 1 of the theorem on even permutations, Proof A of the prime-power test, and Exercises 3, 6, 13 and 18. Where else: [[grp.actions.coset-action]]; [[grp.sylow.normal-core-of-a-sylow]].

**[[tech.act-on-itself-by-translation]] and [[tech.track-a-parity-invariant]].** Together in Proof A of the theorem on order twice an odd number, the false statement on even orders, and Exercise 15; the parity alone in Proof A of the theorem on even permutations. Where else: [[grp.permutations.cayley]]; [[grp.sylow.order-30]].

**[[tech.list-the-possible-kernels]]: a homomorphism out of a simple group is injective or trivial.** Used in both proofs of the theorem on even permutations, in Proof A of the prime-power test, and in Exercises 6, 11 and 13. Where else: [[grp.permutations.an-simple]]; [[grp.sylow.simple-of-order-60]].

**[[tech.show-normal-as-a-kernel]].** The normal subgroups found by factorials are kernels: the opening pair and steps (c), (d) of Proof A. Where else: [[grp.homs.kernel-normal]]; [[grp.sylow.normal-subgroup-toolkit]].

**[[tech.use-the-smallest-prime-divisor]].** Part 1 of the lemma on a Sylow intersection: a subgroup of index $p$ in a $p$-group is normal. Where else: [[grp.actions.smallest-prime-index]]; [[grp.sylow.order-p-times-q-power]].

**[[tech.abelianise]].** Proof B of the theorem on even permutations: a non-abelian simple group equals its derived subgroup, so the sign of any action is trivial. Where else: [[grp.solvable.derived-subgroup]]; [[grp.permutations.alternating-group]].

**[[tech.identify-by-a-faithful-action-and-order]].** Exercise 18(b). Where else: [[grp.sylow.order-12]]; [[grp.sylow.simple-of-order-60]].

**[[tech.search-the-small-groups-first]].** Exercise 3, and the smallest witnesses of the false statements. Where else: [[grp.zoo.counterexamples]]; [[grp.zoo.s4]].

**[[tech.drop-a-hypothesis]].** The false statements on $m > 1$, on "non-abelian", and on $k$ odd each remove one hypothesis of a theorem and give the witness. Where else: [[grp.sylow.false-prime-factors-below-p]]; [[grp.sylow.false-larger-prime-to-a-power]].

**[[tech.count-two-ways]].** Exercise 16(a): the power of $p$ in $N!$ counts the pairs $(i, j)$ with $p^i \mid j$, first by $j$ and then by $i$. Where else: [[grp.sylow.sylow-of-sn]]; [[grp.actions.orbit-stabiliser]].

**[[tech.ask-for-the-converse]].** Exercise 14(b). Where else: [[grp.sylow.false-factorial-converse]]; [[grp.sylow.false-converse-of-higher-power-congruence]].

**[[tech.tabulate-and-guess]].** Exercise 17, and the table below $60$. Where else: [[grp.sylow.eg-unforced-orders]]; [[grp.classification.order-up-to-15]].

**A move not yet in the registry: put one Sylow normaliser inside another.** When $n_p$ is known, $N_G(P)$ has known order $|G|/n_p$; if the arithmetic inside $N_G(P)$ forces it to have a unique Sylow $q$-subgroup $Q$ of full order, then $N_G(P) \le N_G(Q)$ and $n_q$ divides $n_p$. The lemma [[grp.sylow.normaliser-inside-normaliser]] states it. It is used for order $4095$ in the examples, in Exercise 12 (order $315$) and in step (6) of Exercise 7, and in disguise in [[grp.sylow.false-every-allowed-count-occurs]]. It is near [[tech.narrow-the-sylow-count]], which it applies inside a subgroup, and near [[tech.normalise-a-sylow-intersection]], which also enlarges a normaliser to force a contradiction. It is not yet in the registry, and its addition has been requested of the orchestrating session.

## Connections

- **What the lesson uses.** The Sylow theorems in collected form ([[grp.sylow.sylow-theorems]]) and the congruence modulo a higher power ([[grp.sylow.counting-mod-higher-power]]); the arithmetic test and the factorial tests of [[lesson.grp.sylow.forcing-a-normal-sylow]] ([[grp.sylow.forced-means-normal]], [[grp.sylow.sylow-count-factorial]], [[grp.sylow.normal-core-of-a-sylow]]); the theorems on orders $pq$, $p^2 q$, $pqr$, $30$, $12$ and $2^k(2^k - 1)$ from the two lessons before; from other clusters, the centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]), the sign and Cayley's theorem ([[grp.permutations.sign]], [[grp.permutations.cayley]]), and in some exercises the simplicity of $A_5$ and $A_6$ ([[grp.permutations.an-simple]]).
- **What it specialises and restates.** The prime-power test is the last sentence of [[grp.sylow.normal-core-of-a-sylow]] written with $(m-1)!$. The theorem that a simple group acts by even permutations refines [[grp.actions.n-factorial]] for simple groups. The theorem on order twice an odd number is the general form of Proof B of [[grp.sylow.order-30]], and Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]) generalises it in another direction. The lemma on a Sylow intersection is [[x.grp.sylow.conjugacy-and-counting.16]] made into a statement with a count.
- **What uses it.** The identification of a simple group of order $60$ with $A_5$ ([[grp.sylow.simple-of-order-60]]) starts from the fact that no smaller order is possible and finds a subgroup of index $5$ as in Exercise 18; the facts about a simple group of order $168$ ([[grp.sylow.simple-168-first-facts]]) start from Exercise 4. The main theorem is the part below $60$ of [[grp.classification.simple-up-to-200]].
- **What it is easily confused with.** Not being simple and having a normal Sylow subgroup are different ([[grp.sylow.false-not-simple-means-normal-sylow]]); the overlap of two Sylow subgroups is not in general normal ([[grp.sylow.false-sylow-intersection-is-normal]]); and passing every factorial test proves nothing ([[grp.sylow.false-every-test-passed-means-simple]]). An order that passes every factorial test need not be the order of a simple group: $30$, $56$ and $90$ are not. Of these, $30$ and $90$ fall to the theorem on order twice an odd number, while $56$ is forced at no prime, is not twice an odd number and passes every factorial test; it falls to [[grp.sylow.mersenne-order]], whose proof counts elements.
- **Looked for and not found.** No connection was found between the parity argument and the intersection argument; they settle different orders below $60$ for different reasons.

## Check record

**Written.** The lesson was written and its concrete claims scripted on 5 December 2026, before any attack.

**Script.** `checks/no_simple_below_60.py` builds every group it uses from an explicit multiplication (permutations as tuples composed right to left, cyclic and semidirect products of cyclic groups by pairs, $\mathrm{GL}_3(\mathbb{F}_2)$ as $3 \times 3$ matrices), and finds Sylow subgroups by growing a maximal $p$-subgroup, checking its order and taking its conjugates. It asserts:

- for the opening pair, in $S_4$ and $A_4 \times C_3$: the Sylow numbers, the subgroups $D_a$, $D_b$, $D_c$, $V$ and $P_i$, their pairwise intersections, that each is its own normaliser, the kernel of the action on the Sylow subgroups, and the order and parity of its image;
- for the table below $60$: that each row printed in the lesson is the row computed, and for every $n$ from $2$ to $59$ the arithmetic on which the argument named in each column rests (for a $p$-group or a family, only the shape of the order; for "intersection", the allowed values and the congruence modulo $p^2$; for "counting", the allowed values and the element counts), but not that the argument then succeeds; that the unforced orders below $60$ are $12, 24, 30, 36, 48, 56$; and that the orders in no family of Proof B are $24, 36, 40, 48, 56$;
- every number in the example of orders $324$, $3393$ and $4095$: factorisations, allowed values, the element counts and their sums, the factorial divisibilities, that the prime-power test is silent where the text says so, and the orders $273$ and $39$ of the two normalisers;
- the witnesses of the false statements: the Sylow numbers and normal subgroups of $S_4$ and the list of unforced orders below $24$; for $p = 2, 3, 5, 7$, that $m = 1$ and $p \nmid 0!$; the regular actions of $C_p$ for every prime $p \le 13$ (for $p = 2$ the generator acts as a transposition; for odd $p$ every translation is even and every element other than $e$ generates $C_p$); that $A_4$ has no subgroup of order $6$ and that its translations are even; that $n_2(S_5) = 15$, that two of its Sylow $2$-subgroups meet in $V$, that the normaliser of $V$ has order $24$ and is exactly the stabiliser of $5$, and the numbers $[M : P] = 3 = p + 1$, $m = 15$ and index $5$; the orders below $100$ passing every factorial test; and that $30$ and $90$ are twice an odd number and $56$ is not;
- the answers and concrete claims of Exercises 1 to 5 and 7 to 18, including the Sylow numbers $8$, $28$, $21$ of $\mathrm{GL}_3(\mathbb{F}_2)$, that $A_5$ has five Sylow $2$-subgroups meeting pairwise in $\lbrace e \rbrace$, the least witness $72$ of Exercise 14(b) and statement (a) for every $n < 3000$, the odd translations of Exercise 15 in four groups, the valuations of Exercise 16 and that $p \nmid (m-1)!$ for $m < 60$ and primes $m < p < 200$, and the survivors of Exercise 17;
- for Exercise 2, that in the three groups $D_{45}$, $C_{90}$ and $D_5 \times C_9$ of order $90$ the even translations are exactly the $45$ elements of odd order;
- as instances only, that $A_5$ acts by even permutations on its Sylow subgroups, and that in the three groups $D_{15}$, $D_5 \times C_3$ and $S_3 \times C_5$ of order $30$ the even translations are exactly the elements of odd order.

**What the marks mean.** Every unit is marked `attacked`: the round 1 attacker read the whole lesson and re-derived every proof and solution. The pair, the two examples, the six false statements and Exercises 1, 3, 4, 5, 7 and 14 are also marked `script`: every concrete claim in them (an order, a count, a list of allowed values, a divisibility, a parity, a list of orders) is asserted. Besides these numbers, those units state conclusions that the script does not assert, because they rest on a proof in the unit or on a quoted theorem:

- the pair: that no group of order $24$ with $n_2 = 3$, or of order $36$ with $n_3 = 4$, is simple (the argument in the unit);
- the table: that the argument named in each row excludes the order; for a $p$-group, a family, "intersection" and "counting" the script checks only the arithmetic listed above, and that the argument then succeeds rests on the theorems cited in Proofs A and B ([[grp.pgroups.centre-nontrivial]], the family theorems, [[grp.sylow.sylow-intersection-normaliser]], [[grp.sylow.order-30]], [[grp.sylow.mersenne-order]]);
- the example of orders $324$, $3393$ and $4095$: that no group of these orders is simple (the arguments in the unit, with [[grp.sylow.sylow-count-factorial]], [[grp.sylow.elements-of-order-p]] and [[grp.sylow.normaliser-inside-normaliser]]);
- the first false statement: that $S_4$ is a non-trivial witness of least order (part 1 of [[grp.sylow.order-12]]);
- the false statement on $m > 1$: that $C_p$ is simple (Lagrange's theorem);
- the false statement on "non-abelian": that $C_2$ is the only witness (the argument in the unit, from Cauchy's theorem and the parity of a $p$-cycle; the script checks $p \le 13$ only);
- the false statement on even orders: that $A_4$ is the least witness (subgroups of index $2$ in groups of order $2$, $4$, $8$, from [[grp.pgroups.maximal-subgroups]]);
- the false statement on passing every factorial test: that no group of order $30$, $56$ or $90$ is simple ([[grp.sylow.order-30]], [[grp.sylow.mersenne-order]], [[grp.sylow.twice-odd-order]]);
- Exercise 4: that $\mathrm{GL}_3(\mathbb{F}_2)$ is simple (quoted from [[grp.linear.psl-simple]]);
- Exercise 7: that the repaired argument proves $n_2 = 5$ in a simple group of order $60$ (the argument in the solution);
- Exercise 14: statement (a) for all $n$, which the solution proves; the script checks it only for $n < 3000$, and the solution says so.

The theorems and proofs are not marked `script`, since checking instances does not earn the mark; nor are Exercises 2, 6, 8 to 13 and 15 to 18, whose content is a proof or an exploration, although the script asserts their numbers.

**What nothing checks.** The proofs themselves, read as arguments; the statements quoted from other clusters (Burnside's normal complement theorem in Proof B of the theorem on order twice an odd number, the simplicity of $A_6$ and of $\mathrm{GL}_3(\mathbb{F}_2)$, the classification of simple groups up to order $200$); and the claim in Exercise 17 that a hand search would find the same survivors.

**Round 1 (5 December 2026).** One attacking agent, given only the lesson file, read the whole lesson unit by unit, with the front matter and this record. It re-derived every proof and solution by hand and recomputed with its own Python and sympy scripts: the allowed values, forced primes, families and table rows for every order from $2$ to $59$; the unforced orders; the orders below $200$ passing every factorial test; Exercises 14 and 17; every number at $72$, $90$, $112$, $120$, $132$, $144$, $168$, $180$, $315$, $324$, $3393$ and $4095$; and, in permutation groups, $S_4$, $A_4 \times C_3$, $S_5$, $A_5$, $\mathrm{GL}_3(\mathbb{F}_2)$ and the translations of $A_4$. It found every row of the table, every theorem, proof and exercise answer correct. It raised 17 objections: **error 4, gap 1, unclear 4, nit 8**, all in remarks, wording and this record. Each was checked again before it was answered.

1. *Error, [[grp.sylow.false-sylow-intersection-is-normal]].* "Where the argument fails" said that $[M : P] = 3$ in $S_5$ satisfies the bound $[M : P] \ge p + 1$ "with room to spare"; it attains it exactly. Accepted and fixed: the text now says that $3$ attains the bound but is a proper divisor of $m = 15$, so $M$ has index $5$. The script asserts these numbers.
2. *Error, [[grp.sylow.false-every-test-passed-means-simple]].* "The factorial tests are the strongest tests in this lesson that use the order alone" is false: the theorem on order twice an odd number also uses the order alone and excludes $30$ and $90$. Accepted and fixed: the factorial tests are now described as tests on the order alone that can be tried at every prime, with a note that the twice-odd theorem excludes $30$ and $90$ but not $56$; the unit now cites the theorems that exclude $56$ and $90$. The script asserts that $30$ and $90$ are twice an odd number and $56$ is not.
3. *Error, this record.* "Two claims inside units marked `script` rest on theorems" understated the number, and Exercise 14 was marked `script` although (a) was checked only for $n < 3000$. Accepted and fixed: "What the marks mean" now lists every such conclusion; Exercise 14 now says that the script checks (a) only for $n < 3000$ and that the solution proves it for all $n$; the false statement on "non-abelian" now proves that $C_2$ is the only witness, and the script checks the parity of the translations of $C_p$ for every odd prime $p \le 13$.
4. *Error, this record and [[x.grp.sylow.no-simple-below-60.02]].* The record spoke of three groups of order $30$, Exercise 2 of three groups of order $90$, and the attacker took one of them to be false. Rejected: the script checks both, the groups of order $90$ under the id of Exercise 2 and the groups of order $30$ as instances of the theorem. The record now names both sets of groups, so that the two descriptions cannot be read as one; Exercise 2 is unchanged.
5. *Gap, [[x.grp.sylow.no-simple-below-60.16]].* The closing sentence claimed finiteness for each fixed $m$, but (b) bounds $k$ only for each fixed $p$. Accepted and fixed: the solution now adds that for a prime $p > m$ the bound is less than $1$, so every $k \ge 1$ is excluded, and only the finitely many primes $p < m$ remain. The script asserts $p \nmid (m-1)!$ for $m < 60$ and primes $m < p < 200$.
6. *Unclear, Connections.* "An order at which no test applies" fitted $56$ but not $30$ and $90$, which the twice-odd theorem excludes. Accepted and fixed: the sentence now speaks of an order that passes every factorial test, and says which theorem excludes each of $30$, $56$, $90$.
7. *Unclear, [[grp.sylow.no-simple-below-60.proof-by-families]] (the comparison of the two proofs).* Proof A was called "an algorithm on the order: four tests, each mechanical", needing "no theorem about families", although steps (e) and (f) quote theorems. Accepted and fixed: the comparison now says three mechanical tests and two quoted theorems, at $30$ and $56$, and no theorem about the families $pq$, $p^2 q$, $pqr$.
8. *Unclear, [[x.grp.sylow.no-simple-below-60.11]].* "If any two ... met in $\lbrace e \rbrace$" could be read as "some two". Accepted and fixed: "If every two".
9. *Unclear, [[grp.sylow.eg-table-below-60]].* "$30$ and $56$ need a count of elements" ignored the parity argument at $30$. Accepted and fixed.
10. *Nit, [[grp.sylow.simple-embeds-in-alternating.proof-perfect-group]] (the comparison; the attacker placed it under the theorem).* "Proof B uses simplicity once" forgot faithfulness. Accepted and fixed: both proofs use simplicity for faithfulness, and they differ in how they treat the sign.
11. *Nit, [[grp.sylow.prime-power-factorial-test]].* The remark said Proof A "never mentions the core", though it does, and that the theorem on the core gives a normal subgroup "of known size", though it gives a lower bound. Accepted and fixed: "uses no property of the core beyond its being the kernel of an action", and "of order at least $p^{k-e}$".
12. *Nit, [[grp.sylow.false-not-simple-means-normal-sylow]].* The trivial group is not simple and no prime divides its order, so it is a witness of order $1$. Accepted and fixed: $S_4$ is now called a witness of least order among non-trivial groups, and the trivial group is mentioned.
13. *Nit, [[grp.sylow.eg-orders-324-3393-4095]].* "Each excluded by a different argument", although $3393$ also falls to a factorial. Accepted and fixed: the title now says each is settled first by a different argument, and a sentence says that $324$ and $3393$ both fall to a factorial.
14. *Nit, Uses lines.* Proof A of the main theorem omitted [[grp.sylow.normal-iff-unique]]; Proof B omitted it and Cauchy's theorem; [[grp.actions.n-factorial]] appeared in a connection but in no proof or `assumes`. Accepted and fixed: both Uses lines now include [[grp.sylow.sylow-theorems]] and [[grp.sylow.normal-iff-unique]], Proof B's also [[grp.actions.cauchy]]; Part 1 of Proof A that a simple group acts by even permutations now cites [[grp.actions.n-factorial]], which is added to its Uses and to `assumes`.
15. *Nit, techniques.* [[tech.count-two-ways]] was tagged in Exercise 16 but listed nowhere else. Accepted and fixed: added to the front matter and to the techniques section.
16. *Nit, `assumes`.* The reason for [[grp.sylow.order-12]] omitted step (6) of Exercise 7. Accepted and fixed.
17. *Nit, [[x.grp.sylow.no-simple-below-60.05]].* The reason given for "$16$ is the largest power of $2$ dividing $|M|$" gave only "at most $16$". Accepted and fixed: $P \le M$ gives that $16$ divides $|M|$.

Answered: 16 accepted and fixed, 1 rejected (objection 4, with the record clarified); none open.

**Changed after round 1.** These units changed text after the round 1 attack and have not yet been re-examined by an attacker: grp.sylow.prime-power-factorial-test, grp.sylow.simple-embeds-in-alternating.proof-sign-of-the-action, grp.sylow.simple-embeds-in-alternating.proof-perfect-group, grp.sylow.no-simple-below-60.proof-order-by-order, grp.sylow.no-simple-below-60.proof-by-families, grp.sylow.eg-table-below-60, grp.sylow.eg-orders-324-3393-4095, grp.sylow.false-not-simple-means-normal-sylow, grp.sylow.false-abelian-simple-in-alternating, grp.sylow.false-sylow-intersection-is-normal, grp.sylow.false-every-test-passed-means-simple, x.grp.sylow.no-simple-below-60.05, x.grp.sylow.no-simple-below-60.11, x.grp.sylow.no-simple-below-60.14 and x.grp.sylow.no-simple-below-60.16; outside the units, the front matter, the techniques section, the Connections and this record also changed. The second round, below, examined these units and the units of the error and gap objections (which include [[x.grp.sylow.no-simple-below-60.02]]).

**Round 2 (5 December 2026).** A fresh attacking agent, given only the lesson file, examined the sixteen units that changed after round 1 or carried an error or gap objection (the fifteen listed above and [[x.grp.sylow.no-simple-below-60.02]]), with the front matter, the techniques section, the Connections and this record. It re-derived every proof and solution in them by hand and recomputed with its own sympy scripts: the allowed values, largest forced prime, first family and Proof A argument for every $n$ from $2$ to $59$ (all $58$ rows agree with the table); the unforced orders and the orders in no family; the orders below $200$ that pass every factorial test; Exercises 14 and 17; every number at $324$, $3393$ and $4095$ and the allowed values at $90$ and $180$; the valuations of Exercise 16(c) and $p \nmid (m-1)!$ for $m < 60$ and primes $m < p < 200$; $S_5$, $A_4 \times C_3$, the parity of a $p$-cycle for $p \le 13$, and the even translations of $D_{45}$. It found that all five error and gap objections of round 1 are resolved, and no mathematical error in any unit it examined and none introduced by the fixes. It raised 6 objections: **error 0, gap 0, unclear 2, nit 4**. Each was checked again before it was answered.

1. *Unclear, this record (the "Script" list).* The list did not match what the round 1 answers and the units say the script asserts: it named only "the regular actions of $C_2$ and $C_3$" although the unit on "non-abelian" and answer 3 speak of every odd prime $p \le 13$, and it omitted that $30$ and $90$ are twice an odd number and $56$ is not, that $p \nmid (m-1)!$ for $m < 60$ and primes $m < p < 200$, and the numbers $n_2(S_5) = 15$, $[M : P] = 3$, $m = 15$ and the normaliser of $V$ being the stabiliser of $5$. Accepted and fixed: the script already asserts all of these (the regular actions of $C_p$ for $p = 2, 3, 5, 7, 11, 13$), and the "Script" list now says so.
2. *Unclear, this record ("What the marks mean") and [[grp.sylow.eg-table-below-60]].* The table is marked `script`, but for "counting", "intersection", "$p$-group" and the families the script can check only the arithmetic, not that the argument succeeds; the record said it asserts "that the argument named in each column applies". Accepted and fixed: the table unit and the "Script" list now say exactly what arithmetic is asserted for each kind of row and that the success of the argument is not asserted, and "What the marks mean" has a bullet for the table naming the theorems it rests on.
3. *Nit, [[x.grp.sylow.no-simple-below-60.11]].* Elements other than $e$ were said to have order "$1$, $3$ or $9$". Accepted and fixed: "of order $3$ or $9$".
4. *Nit, `assumes`.* Four reasons omitted uses added after round 1: Cauchy's theorem in the false statement on "non-abelian"; [[grp.sylow.mersenne-order]] in the false statement on passing every factorial test and in the Connections; [[grp.sylow.order-30]] in that false statement; [[grp.sylow.sylow-count-factorial]] in Part 2 of Proof A that a simple group acts by even permutations. Accepted and fixed: the four reasons now name these uses.
5. *Nit, techniques section.* [[tech.act-by-conjugation-on-subgroups]] was said to be used in Exercise 4, whose solution neither tags it nor acts on anything. Accepted and fixed: Exercise 4 is dropped from that line.
6. *Nit, [[grp.sylow.no-simple-below-60.proof-by-families]].* The last column of the table was said to give the first family of every order, but for primes and for $24, 36, 40, 48, 56$ it gives something else. Accepted and fixed: it now gives, for each order in some family, the first family to which it belongs.

Answered: 6 accepted and fixed, none rejected; none open. Over both rounds: 23 objections (error 4, gap 1, unclear 6, nit 12), 22 accepted and fixed, 1 rejected, none open.

**Changed after round 2.** These units changed text in reply to round 2: grp.sylow.no-simple-below-60.proof-by-families, grp.sylow.eg-table-below-60 and x.grp.sylow.no-simple-below-60.11; outside the units, the `assumes` reasons and `checks.attack` in the front matter, the techniques section, and this record (the "Script" list, "What the marks mean", the end of round 1 and this paragraph). The edits are small and the check script is unchanged. There is no third round: these changes have not been re-examined by an attacker.
