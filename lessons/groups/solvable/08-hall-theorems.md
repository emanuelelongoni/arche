---
id: lesson.grp.solvable.hall-theorems
title: Hall subgroups and Hall's theorems
cluster: grp.solvable
state: draft
assumes:
  - id: grp.solvable.hall-subgroup
    reason: Every statement is about Hall pi-subgroups, pi-numbers and pi-groups, defined in lesson 7; the order criterion in the unit on p-complements restates the definition in terms of |G|.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: Both proofs of Hall's theorem, the proof of the containment theorem, the proof that Sylow systems are conjugate and the proof of Hall's converse take a minimal normal subgroup of a solvable group and use that it is an elementary abelian p-group.
  - id: grp.solvable.closure-properties
    reason: The inductions pass to subgroups and quotients of a solvable group, which are solvable; the proof of Hall's converse uses that an extension of a solvable group by a solvable group is solvable.
  - id: grp.solvable.schur-zassenhaus-abelian-case
    reason: Proof A of Hall's theorem, Exercise 17 and the conjugacy of Sylow systems use that an abelian normal Hall subgroup has a complement and that its complements are conjugate.
  - id: grp.solvable.schur-zassenhaus
    reason: Exercise 18 takes a complement of a normal Hall subgroup that need not be abelian.
  - id: grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients
    reason: The proof of Hall's converse passes p-complements to a normal subgroup and to the quotient; the conjugacy of Sylow systems passes p-complements to a quotient.
  - id: grp.solvable.burnside-paqb
    reason: The proof of Hall's converse uses Burnside's theorem, stated without proof in lesson 5, to show that the order of a minimal counterexample has at least three prime divisors.
  - id: grp.solvable.p-groups-solvable
    reason: The remark "What is proved here" under Hall's converse uses that a finite p-group is solvable to exclude a counterexample of prime-power order without Burnside's theorem.
  - id: grp.cosets.lagrange
    reason: Used throughout to show that a subgroup whose order divides two coprime numbers is trivial, and in the order criterion.
  - id: grp.cosets.product-formula
    reason: Used throughout to compute |HM|, |PQ| and the order of an intersection.
  - id: grp.cosets.product-is-subgroup
    reason: HM is a subgroup when M is normal; the factors of a Sylow system permute because their products are subgroups.
  - id: grp.cosets.permutable-subgroups
    reason: A Sylow system is defined by the condition that its members permute pairwise, and the theorem on Sylow systems builds subgroups as products of pairwise permuting subgroups.
  - id: grp.cosets.index-multiplicative
    reason: The proof of Hall's converse computes the index of an intersection inside a p-complement; Exercises 3, 8 and 14 compare indices along a chain of subgroups.
  - id: grp.cosets.coprime-indices
    reason: The theorem on intersections of p-complements and the proof of Hall's converse use that two subgroups of coprime indices meet in a subgroup whose index is the product of the two.
  - id: grp.cosets.dedekind-law
    reason: The proof of the containment theorem and Exercise 17 intersect the factorisation L = MH with a subgroup containing M.
  - id: grp.homs.correspondence
    reason: The inductions lift subgroups of G/M to subgroups of G containing M, with orders multiplied by |M| and conjugation preserved.
  - id: grp.sylow.existence
    reason: Proof B of Hall's theorem takes a Sylow subgroup of a normal subgroup, and Step 4 of the proof of Hall's converse takes a Sylow subgroup of an intersection of two p-complements; Hall {p}-subgroups are Sylow p-subgroups.
  - id: grp.sylow.conjugacy
    reason: Proof B of Hall's theorem conjugates two Sylow q-subgroups of a normal subgroup into each other.
  - id: grp.sylow.p-core
    reason: The proofs of Hall's converse and of the conjugacy of Sylow systems use that a normal p-subgroup lies in every Sylow p-subgroup.
  - id: grp.sylow.frattini-argument
    reason: Proof B of Hall's theorem factorises G as A N_G(Q) for a Sylow subgroup Q of a normal subgroup A.
techniques: [tech.induct-on-the-order, tech.take-a-minimal-normal-subgroup, tech.take-a-minimal-counterexample, tech.strengthen-the-statement-to-induct, tech.follow-a-sylow-into-subgroup-or-quotient, tech.bound-the-index-of-an-intersection, tech.carry-over-by-analogy, tech.frattini-argument, tech.ask-for-the-converse, tech.lift-from-a-quotient, tech.work-in-a-quotient, tech.squeeze-by-coprime-divisibility, tech.multiply-by-a-normal-subgroup, tech.act-by-conjugation-on-subgroups, tech.drop-a-hypothesis, tech.apply-dedekind-modular-law, tech.search-the-small-groups-first, tech.compare-the-order-with-n-factorial, tech.narrow-the-sylow-count, tech.tabulate-and-guess]
connections:
  - from: grp.solvable.hall-existence
    rel: generalises
    to: grp.sylow.conjugacy
    reason: For pi = {p} a Hall pi-subgroup is a Sylow p-subgroup, so the conjugacy half of Hall's theorem is the conjugacy theorem of Sylow; Sylow's theorems need no solvability, Hall's need it for general pi.
  - from: grp.solvable.hall-containment
    rel: generalises
    to: grp.sylow.containment
    reason: For pi = {p} the containment theorem says that every p-subgroup lies in a Sylow p-subgroup.
  - from: grp.solvable.hall-frattini-argument
    rel: generalises
    to: grp.sylow.frattini-argument
    reason: The proof uses only that the Hall pi-subgroups of N are conjugate in N; for pi = {p} this holds in every finite N, which gives the Frattini argument for Sylow subgroups.
  - from: grp.solvable.hall-existence
    rel: uses
    to: grp.solvable.schur-zassenhaus-abelian-case
    reason: Proof A meets a minimal normal subgroup M whose order is coprime to its index and takes its complements from the abelian case of the Schur–Zassenhaus theorem; Proof B avoids it.
  - from: grp.solvable.hall-existence
    rel: uses
    to: grp.solvable.minimal-normal-elementary-abelian
    reason: Both proofs induct through a minimal normal subgroup and split into cases by whether its prime lies in pi.
  - from: grp.solvable.hall-converse
    rel: generalises
    to: grp.solvable.burnside-paqb
    reason: A group of order p^a q^b has a p-complement and a q-complement (its Sylow subgroups), so Burnside's theorem is the case of Hall's converse with two primes (Exercise 13); the proof of Hall's converse in turn cites Burnside's theorem.
  - from: grp.solvable.sylow-systems-exist
    rel: uses
    to: grp.solvable.hall-subgroups-from-p-complements
    reason: A Sylow system is built by intersecting p-complements, and its products are the Hall subgroups that the theorem on p-complements produces.
  - from: grp.solvable.false-solvable-has-subgroup-of-every-order
    rel: contrasts-with
    to: grp.solvable.supersolvable-subgroups-of-every-order
    reason: A solvable group need have subgroups only of the orders coprime to their index, as A_4 shows; a supersolvable group has subgroups of every order dividing its order.
checks:
  scripts: [checks/hall_theorems.py]
  attack: {date: 2026-12-05, objections: 9, open: 0, note: "two rounds: round 1 read the whole lesson, every unit, and raised 5 objections (error 0, gap 0, unclear 1, nit 4); round 2, a fresh attacker, read the 5 units changed in round 1 and re-derived in full the conjugacy of Sylow systems and the proof of Hall's converse, and raised 4 objections (error 0, gap 0, unclear 1, nit 3). All 9 were accepted and fixed; none rejected or disputed. The changes made in round 2 (to Exercise 16, Proof B of Hall's theorem, the Uses of the proof of Hall's converse, and the front matter) have not been re-examined by an attacker."}
---

# Hall subgroups and Hall's theorems

Throughout, $G$ is a finite group with identity $e$, the trivial subgroup is written $1$, and conjugation is written out as $gxg^{-1}$ and $gHg^{-1}$. Permutations are composed as functions, right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The words of this lesson come from lesson 7 ([[grp.solvable.hall-subgroup]]):

- $\pi$ is a set of primes and $\pi'$ is the set of all primes not in $\pi$. A **$\pi$-number** is a positive integer all of whose prime factors lie in $\pi$; so $1$ is a $\pi$-number for every $\pi$. A **$\pi$-group** is a finite group whose order is a $\pi$-number, and a **$\pi$-subgroup** is a subgroup that is a $\pi$-group.
- For a positive integer $n$, the **$\pi$-part** $n_\pi$ is the largest $\pi$-number dividing $n$: if $n = \prod_p p^{a_p}$, then $n_\pi = \prod_{p \in \pi} p^{a_p}$. So $n = n_\pi n_{\pi'}$. For a single prime, $n_p$ means $n_{\lbrace p \rbrace}$.
- A **Hall $\pi$-subgroup** of $G$ is a subgroup $H$ such that $|H|$ is a $\pi$-number and $[G:H]$ is a $\pi'$-number. A **Hall subgroup** is a subgroup whose order is coprime to its index; it is a Hall $\pi$-subgroup for $\pi$ the set of primes dividing its order.

Two facts are used without comment. First, if $M$ is a normal subgroup of $G$, the subgroups of $G/M$ are the groups $L/M$ with $M \le L \le G$, with $|L/M| = |L|/|M|$, and $(gM)(L/M)(gM)^{-1} = gLg^{-1}/M$ ([[grp.homs.correspondence]]). Second, a subgroup whose order divides two coprime numbers is trivial, by Lagrange's theorem ([[grp.cosets.lagrange]]); in particular a $\pi$-subgroup and a $\pi'$-subgroup meet only in $e$.

## Two cases first

<!-- unit: kind=pair id=grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5 check=attacked,script -->
**Subgroups whose order is coprime to their index, in two groups of order divisible by three primes.**

*Case 1: $D_{15}$, of order $30 = 2 \cdot 3 \cdot 5$.* Let $r$ be a rotation of order $15$ and $s$ a reflection, so that $D_{15} = \lbrace r^k, r^k s : 0 \le k < 15 \rbrace$ and $srs^{-1} = r^{-1}$. Write $R = \langle r \rangle$. Each $r^k s$ has order $2$, because $(r^k s)^2 = r^k (s r^k s^{-1}) = r^k r^{-k} = e$. The divisors $d$ of $30$ with $d$ coprime to $30/d$ are $1, 2, 3, 5, 6, 10, 15, 30$; look at $6$, $10$ and $15$.

*Order $15$.* A subgroup of order $15$ has odd order, so it contains no element of order $2$, so no reflection; it lies in $R$, which has order $15$. So $R$ is the only one.

*Order $6$.* Let $H$ have order $6$. The map $D_{15} \to D_{15}/R$, a group of order $2$, restricts to a homomorphism on $H$ with kernel $H \cap R$, so $H \cap R$ has index $1$ or $2$ in $H$, order $6$ or $3$. It cannot be $6$, since $H \cap R \le R$ and $6$ does not divide $15$. So $H \cap R$ is the subgroup of order $3$ of the cyclic group $R$, namely $\langle r^5 \rangle$, and $H$ contains some reflection $r^i s$; then $H = \langle r^5 \rangle \cup \langle r^5 \rangle\, r^i s = \lbrace e, r^5, r^{10}, r^i s, r^{i+5} s, r^{i+10} s \rbrace$. This set depends only on $i$ modulo $5$, and it is a subgroup, because $r^a s \cdot r^b s = r^{a-b}$. So there are exactly five subgroups of order $6$, $H_i = \langle r^5, r^i s \rangle$ for $i = 0, \dots, 4$. Conjugation by $r$ sends $r^i s$ to $r^{i+1} s r^{-1} = r^{i+1} \cdot r s = r^{i+2} s$ (from $srs^{-1} = r^{-1}$ we get $sr^{-1} = rs$), so $rH_ir^{-1} = H_{i+2}$, indices modulo $5$. Since $2$ is invertible modulo $5$, repeated conjugation by $r$ carries $H_0$ through $H_2, H_4, H_1, H_3$: the five form one conjugacy class.

*Order $10$.* In the same way a subgroup of order $10$ meets $R$ in its subgroup of order $5$, $\langle r^3 \rangle$, and is $\langle r^3, r^i s \rangle$ for $i$ modulo $3$: three subgroups, and conjugation by $r$ sends the one for $i$ to the one for $i + 2$, so they form one class.

*Case 2: $A_4 \times C_5$, of order $60 = 2^2 \cdot 3 \cdot 5$.* Write $C_5 = \langle c \rangle$ and the elements as pairs $(a, c^k)$ with $a \in A_4$. The order of $(a, c^k)$ is the least common multiple of $|a| \in \lbrace 1, 2, 3 \rbrace$ and $|c^k| \in \lbrace 1, 5 \rbrace$. The orders coprime to their index are $1, 3, 4, 5, 12, 15, 20, 60$; look at $12$, $15$ and $20$.

*Order $12$.* Every element of a subgroup of order $12$ has order dividing $12$ (Lagrange), so it is $(a, e)$; the subgroup lies in $A_4 \times 1$, which has $12$ elements. So $A_4 \times 1$ is the only one.

*Order $20$.* Likewise every element has order dividing $20$, so it is $(a, c^k)$ with $|a| \in \lbrace 1, 2 \rbrace$, that is, $a \in V_4$, the subgroup of $A_4$ formed by $e$ and the three double transpositions. So the subgroup lies in $V_4 \times C_5$, which has $20$ elements: it is the only one.

*Order $15$.* The elements of order $5$ are exactly the $(e, c^k)$ with $k \ne 0$, so $1 \times C_5$ is the only subgroup of order $5$. Let $H$ have order $15$. By Cauchy's theorem ([[grp.actions.cauchy]]) $H$ has a subgroup of order $5$, which must be $1 \times C_5$. The projection $H \to A_4$, $(a, c^k) \mapsto a$, has kernel $H \cap (1 \times C_5) = 1 \times C_5$, so its image $P$ has order $3$, and $H \le P \times C_5$, which has $15$ elements: $H = P \times C_5$. Conversely each of the four subgroups $P$ of order $3$ of $A_4$ (its eight $3$-cycles fall into four pairs $\lbrace x, x^{-1} \rbrace$) gives one. Conjugating by $(g, e)$ sends $P \times C_5$ to $gPg^{-1} \times C_5$, and the four subgroups of order $3$ of $A_4$ are its Sylow $3$-subgroups, conjugate by Sylow's theorem ([[grp.sylow.conjugacy]]). So the four form one class.

Set beside this the alternating group $A_5$, which also has order $60$: it has five subgroups of order $12$, all conjugate, but none of order $15$ and none of order $20$ ([[grp.solvable.eg-hall-subgroups-of-a5]]).

**Prompt.** In each group, take the orders $d$ dividing $|G|$ with $d$ coprime to $|G|/d$. Is there always a subgroup of order $d$? How are the subgroups of one such order related to each other, and how does their number compare with their index? Why might $A_5$ behave differently from $A_4 \times C_5$?

<details>
<summary>What the two cases share</summary>

In both groups there is, for every such $d$, at least one subgroup of order $d$; these are the Hall subgroups. The subgroups of one order form a single conjugacy class: five, three and one in $D_{15}$; one, four and one in $A_4 \times C_5$. Their number divides their index ($5$ divides $5$, $3$ divides $3$, $1$ divides $2$; $1$ divides $5$, $4$ divides $4$, $1$ divides $3$), which is what one expects of a single conjugacy class: the number of conjugates of $H$ is $[G : N_G(H)]$, a divisor of $[G:H]$.

This is Sylow's theorem with a single prime replaced by a set of primes. It holds in both groups because both are solvable; [[grp.solvable.hall-existence]] proves it for every finite solvable group. It fails in $A_5$, which is not solvable: one family is missing altogether. Hall's converse ([[grp.solvable.hall-converse]]) says that this failure is typical: a finite group that has a Hall subgroup of every order allowed is solvable.

</details>

## Statements

<!-- unit: kind=definition id=grp.solvable.p-complement check=attacked -->
**Definition ($p$-complements; Hall subgroups by their order).** Let $G$ be a finite group of order $n$ and $p$ a prime. A **$p$-complement** of $G$ is a Hall $p'$-subgroup: a subgroup $H$ with $p \nmid |H|$ and $[G:H]$ a power of $p$.

*Order criterion.* For any set of primes $\pi$, a subgroup $H$ of $G$ is a Hall $\pi$-subgroup if and only if $|H| = n_\pi$. Indeed $n = |H| \cdot [G:H]$. If $|H|$ is a $\pi$-number and $[G:H]$ a $\pi'$-number, then by unique factorisation every prime power $p^{a_p}$ exactly dividing $n$ with $p \in \pi$ divides $|H|$, and none with $p \notin \pi$ does, so $|H| = n_\pi$. Conversely, if $|H| = n_\pi$, then $|H|$ is a $\pi$-number and $[G:H] = n_{\pi'}$ is a $\pi'$-number.

So a $p$-complement is a subgroup of order $n / n_p$, whose index is the order of a Sylow $p$-subgroup. A Hall $\lbrace p \rbrace$-subgroup is a Sylow $p$-subgroup; the trivial subgroup is the Hall $\pi$-subgroup when no prime of $\pi$ divides $n$, and $G$ is its own Hall $\pi$-subgroup when every prime dividing $n$ lies in $\pi$. In particular, if $p$ does not divide $n$, the only $p$-complement of $G$ is $G$. Since all primes outside the prime divisors of $n$ play no part, $\pi$ may always be replaced by its intersection with the set of primes dividing $n$.

<!-- unit: kind=theorem id=grp.solvable.hall-existence check=attacked -->
**Theorem (Hall's theorem).** Let $G$ be a finite solvable group and $\pi$ a set of primes. Then:

(a) $G$ has a Hall $\pi$-subgroup;

(b) any two Hall $\pi$-subgroups of $G$ are conjugate in $G$.

For $\pi = \lbrace p \rbrace$ this is Sylow's existence and conjugacy theorem for solvable groups. Sylow's theorems hold in every finite group; for sets of two or more primes, solvability cannot be dropped from either part ([[grp.solvable.false-hall-subgroups-exist-in-every-group]], [[grp.solvable.false-hall-subgroups-conjugate-in-every-group]]). Both proofs below use solvability in one way only: every non-trivial group they meet (the group itself, its quotients, some of its subgroups) has a minimal normal subgroup of prime power order.

<!-- unit: kind=theorem id=grp.solvable.hall-containment check=attacked -->
**Theorem (containment).** Let $G$ be a finite solvable group, $\pi$ a set of primes and $K$ a $\pi$-subgroup of $G$. Then $K$ lies in a Hall $\pi$-subgroup of $G$. Consequently, if $H$ is any Hall $\pi$-subgroup of $G$, then $K \le gHg^{-1}$ for some $g \in G$, and the Hall $\pi$-subgroups of $G$ are exactly the $\pi$-subgroups that are maximal under inclusion among $\pi$-subgroups.

The consequences follow from the first sentence and [[grp.solvable.hall-existence]]: the Hall $\pi$-subgroup containing $K$ is conjugate to $H$; a $\pi$-subgroup maximal under inclusion lies in a Hall $\pi$-subgroup and so equals it; and a Hall $\pi$-subgroup $H$ is contained in no larger $\pi$-subgroup, since a $\pi$-subgroup has order a $\pi$-number dividing $|G|$, so at most $|G|_\pi = |H|$. The theorem fails without solvability ([[grp.solvable.false-pi-subgroup-lies-in-hall-subgroup-in-every-group]]).

<!-- unit: kind=theorem id=grp.solvable.hall-frattini-argument check=attacked -->
**Theorem (the Frattini argument for Hall subgroups).** Let $G$ be a finite group, $N$ a solvable normal subgroup of $G$, $\pi$ a set of primes and $H$ a Hall $\pi$-subgroup of $N$. Then $G = N\, N_G(H)$.

Only $N$ need be solvable, not $G$. Solvability of $N$ is used only to know that the Hall $\pi$-subgroups of $N$ are conjugate in $N$; without it the conclusion can fail ([[grp.solvable.false-hall-frattini-without-solvability]]).

<!-- unit: kind=theorem id=grp.solvable.hall-subgroups-from-p-complements check=attacked -->
**Theorem (Hall subgroups from $p$-complements).** Let $G$ be a finite group of order $n$, let $P$ be the set of primes dividing $n$, and suppose that for each $p \in P$ the group $G$ has a $p$-complement $H_p$. Then for every subset $S$ of $P$,

$$\Big[ G : \bigcap_{p \in S} H_p \Big] = \prod_{p \in S} n_p ,$$

and for every set of primes $\pi$ the intersection $\bigcap_{p \in P \setminus \pi} H_p$ (which is $G$ when $P \subseteq \pi$) is a Hall $\pi$-subgroup of $G$.

No solvability is assumed. For a given $\pi$ the proof uses $H_p$ only for the primes $p \in P \setminus \pi$; so a finite group has a Hall $\pi$-subgroup as soon as it has a $p$-complement for each prime $p$ dividing its order with $p \notin \pi$.

<!-- unit: kind=definition id=grp.solvable.sylow-system check=attacked -->
**Definition (Sylow system).** Let $G$ be a finite group and $P$ the set of primes dividing $|G|$. A **Sylow system** of $G$ is a family $(S_p)_{p \in P}$ in which $S_p$ is a Sylow $p$-subgroup of $G$ for each $p$, and $S_p S_q = S_q S_p$ for all $p, q \in P$. Two subgroups $A, B$ with $AB = BA$ are said to **permute**; then $AB$ is a subgroup ([[grp.cosets.product-is-subgroup]], [[grp.cosets.permutable-subgroups]]). A **complement family** of $G$ is a family $(H_p)_{p \in P}$ in which $H_p$ is a $p$-complement of $G$ for each $p$. The group $G$ acts on both kinds of family by conjugating every member: $g \cdot (S_p) = (gS_pg^{-1})$, since a conjugate of a Sylow $p$-subgroup or of a $p$-complement is another one of the same order, and conjugation preserves the relation $S_pS_q = S_qS_p$. Two families are **conjugate** if one element $g$ carries the one to the other.

<!-- unit: kind=theorem id=grp.solvable.sylow-systems-exist check=attacked -->
**Theorem (Sylow systems).** Let $G$ be a finite group and $P$ the set of primes dividing $|G|$.

(a) For a complement family $(H_p)_{p \in P}$ put $S_q = \bigcap_{p \in P \setminus \lbrace q \rbrace} H_p$ for $q \in P$. Then $(S_q)$ is a Sylow system, and for every subset $\pi$ of $P$ the product of the $S_q$ with $q \in \pi$, taken in any order, is the Hall $\pi$-subgroup $\bigcap_{p \in P \setminus \pi} H_p$. Conversely, for a Sylow system $(S_q)$ the products $H_p = \prod_{q \in P \setminus \lbrace p \rbrace} S_q$ form a complement family. The two constructions are inverse bijections between complement families and Sylow systems, and they commute with conjugation.

(b) If $G$ is solvable, $G$ has a Sylow system.

(c) If $G$ is solvable, any two Sylow systems of $G$ are conjugate, and so are any two complement families.

Part (a) needs no solvability: a finite group has a Sylow system exactly when it has a $p$-complement for every prime $p$, which by Hall's converse ([[grp.solvable.hall-converse]]) happens exactly when it is solvable.

<!-- unit: kind=theorem id=grp.solvable.hall-converse check=attacked -->
**Theorem (Hall's converse).** Let $G$ be a finite group that has a $p$-complement for every prime $p$. Then $G$ is solvable.

*What is proved here.* The proof below is complete except at one step, where it cites Burnside's $p^aq^b$ theorem ([[grp.solvable.burnside-paqb]]), which this library states without proof. So Hall's converse is proved here from Burnside's theorem, and from nothing else that is unproved. Without that citation the same proof, together with the fact that a finite $p$-group is solvable ([[grp.solvable.p-groups-solvable]]), which excludes a single prime, shows only this: a group of least order satisfying the hypothesis without being solvable is a non-abelian simple group whose order has exactly two prime divisors. No argument can do without the content of Burnside's theorem, because Burnside's theorem is itself a case of Hall's converse: a group of order $p^aq^b$ has a $p$-complement and a $q$-complement, namely its Sylow subgroups (Exercise 13). So any proof of Hall's converse contains, in effect, a proof of Burnside's theorem; a proof that cites nothing must prove Burnside's theorem along the way, for instance by character theory. Hall's converse and Burnside's theorem are therefore equivalent, given the elementary part of the proof.

Together with [[grp.solvable.hall-existence]] and [[grp.solvable.hall-subgroups-from-p-complements]]: for a finite group $G$ the following are equivalent: $G$ is solvable; $G$ has a Hall $\pi$-subgroup for every $\pi$; $G$ has a $p$-complement for every prime $p$. The hypothesis needs every prime: one $p$-complement is not enough ([[grp.solvable.false-one-p-complement-implies-solvable]]).

## Proofs

<!-- unit: kind=proof id=grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus of=grp.solvable.hall-existence check=attacked -->
**Proof A of Hall's theorem: a minimal normal subgroup and the Schur–Zassenhaus theorem.**

*Idea.* Induct on $|G|$ through a minimal normal subgroup $M$, an elementary abelian $p$-group. If $p \in \pi$, then $M$ lies in every Hall $\pi$-subgroup and everything is decided in $G/M$. If $p \notin \pi$, lift a Hall $\pi$-subgroup of $G/M$ to its full preimage $L$. When $L$ is smaller than $G$ the induction applies to $L$; when $L = G$, the subgroup $M$ is an abelian normal Hall subgroup of $G$, the Hall $\pi$-subgroups of $G$ are exactly its complements, and the abelian case of the Schur–Zassenhaus theorem supplies them and conjugates them.

*Proof.* Fix $\pi$. We prove, by strong induction on $|G|$, that every finite solvable group $G$ has a Hall $\pi$-subgroup and that any two are conjugate in $G$. Write $n = |G|$. If $n = 1$, the only subgroup is $G$ itself, of order $1 = n_\pi$, so it is the unique Hall $\pi$-subgroup ([[grp.solvable.p-complement]], order criterion).

Let $n > 1$ and suppose the statement holds for every solvable group of order less than $n$. Among the non-trivial normal subgroups of $G$ (there is at least $G$) choose one, $M$, of least order; it is a minimal normal subgroup, so it is an elementary abelian $p$-group for some prime $p$, of order $p^m$ with $m \ge 1$ ([[grp.solvable.minimal-normal-elementary-abelian]]). The quotient $\bar G = G/M$ is solvable ([[grp.solvable.closure-properties]]) of order $n/p^m < n$.

*Case 1: $p \in \pi$.* Then $(n/p^m)_\pi = n_\pi/p^m$.

Existence. By the induction hypothesis $\bar G$ has a Hall $\pi$-subgroup $L/M$, of order $n_\pi/p^m$. So $|L| = n_\pi$, and $L$ is a Hall $\pi$-subgroup of $G$.

Conjugacy. Let $H$ and $K$ be Hall $\pi$-subgroups of $G$. Since $M$ is normal, $HM$ is a subgroup ([[grp.cosets.product-is-subgroup]]), and by the product formula ([[grp.cosets.product-formula]]) $|HM| = |H||M|/|H \cap M|$ divides $|H||M| = n_\pi p^m$, a $\pi$-number. Also $|HM|$ divides $n$. A $\pi$-number dividing $n$ divides $n_\pi$, so $|HM| \le n_\pi = |H|$; as $H \le HM$, we get $HM = H$, that is, $M \le H$. In the same way $M \le K$. Now $H/M$ and $K/M$ are subgroups of $\bar G$ of order $n_\pi/p^m$, so they are Hall $\pi$-subgroups of $\bar G$, and by the induction hypothesis there is $g \in G$ with $(gM)(H/M)(gM)^{-1} = K/M$, that is, $gHg^{-1}/M = K/M$. Both $gHg^{-1}$ and $K$ contain $M$, so by the correspondence theorem $gHg^{-1} = K$.

*Case 2: $p \notin \pi$.* Then $(n/p^m)_\pi = n_\pi$. First a remark: if $H$ is a Hall $\pi$-subgroup of $G$, then $H \cap M = 1$, since $|H \cap M|$ divides the $\pi$-number $|H|$ and the power $p^m$ of the prime $p \notin \pi$. So $|HM| = |H||M| = n_\pi p^m$ and $HM/M$ has order $n_\pi$: it is a Hall $\pi$-subgroup of $\bar G$.

Existence. By the induction hypothesis $\bar G$ has a Hall $\pi$-subgroup $L/M$; then $|L| = n_\pi p^m$.

- *Case 2a: $L \ne G$.* $L$ is solvable and $|L| < n$, so by the induction hypothesis $L$ has a Hall $\pi$-subgroup $H$, of order $|L|_\pi = n_\pi$. By the order criterion $H$ is a Hall $\pi$-subgroup of $G$.
- *Case 2b: $L = G$.* Then $n = n_\pi p^m$. So $M$ is a normal subgroup of order $p^m$ and index $n_\pi$, which is coprime to $p$: $M$ is an abelian normal Hall subgroup of $G$. By the abelian case of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-abelian-case]]), $M$ has a complement $H$: a subgroup with $HM = G$ and $H \cap M = 1$. Its order is $n/p^m = n_\pi$, so $H$ is a Hall $\pi$-subgroup of $G$.

Conjugacy. Let $H$ and $K$ be Hall $\pi$-subgroups of $G$. By the remark, $HM/M$ and $KM/M$ are Hall $\pi$-subgroups of $\bar G$, so by the induction hypothesis there is $g \in G$ with $(gM)(HM/M)(gM)^{-1} = KM/M$, that is, $gHg^{-1}M = KM$ (note $g(HM)g^{-1} = gHg^{-1} \cdot gMg^{-1} = gHg^{-1}M$). Put $H_1 = gHg^{-1}$, another Hall $\pi$-subgroup, and $J = H_1M = KM$, of order $n_\pi p^m$.

- *Case 2c: $J \ne G$.* $H_1$ and $K$ are subgroups of $J$ of order $n_\pi = |J|_\pi$, so they are Hall $\pi$-subgroups of the solvable group $J$, which is smaller than $G$. By the induction hypothesis $K = xH_1x^{-1}$ for some $x \in J$, so $K = (xg)H(xg)^{-1}$.
- *Case 2d: $J = G$.* Then $n = n_\pi p^m$ and $M$ is an abelian normal Hall subgroup of $G$ as in Case 2b. Both $H_1$ and $K$ are complements of $M$: $H_1M = G = KM$ and $H_1 \cap M = 1 = K \cap M$ by the remark. By the abelian case of the Schur–Zassenhaus theorem, they are conjugate in $G$; so $K$ is conjugate to $H$.

In every case $G$ has a Hall $\pi$-subgroup and any two are conjugate, which completes the induction. $\blacksquare$

*Uses.* [[grp.solvable.p-complement]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.closure-properties]], [[grp.solvable.schur-zassenhaus-abelian-case]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.homs.correspondence]].
*Packaging.* Strong induction on $|G|$, with $\pi$ fixed, and a case split on whether the prime of a minimal normal subgroup lies in $\pi$. The only cases that need more than the induction hypothesis are 2b and 2d, and they are the same situation: a normal $p$-subgroup $M$ with $p \notin \pi$ and $G/M$ a $\pi$-group.

<!-- unit: kind=proof id=grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument of=grp.solvable.hall-existence check=attacked -->
**Proof B of Hall's theorem: a minimal normal subgroup of $G/M$ and the Frattini argument.**

*Idea.* Keep the induction of Proof A, which settles everything except the situation of a normal $p$-subgroup $M$ with $p \notin \pi$ and $G/M$ a $\pi$-group. There, instead of quoting Schur–Zassenhaus, go one layer up: a minimal normal subgroup $A/M$ of the solvable group $G/M$ is a $q$-group with $q \in \pi$, and a Sylow $q$-subgroup $Q$ of $A$ is a piece of the wanted Hall subgroup. The Frattini argument gives $G = M N_G(Q)$; then either $N_G(Q)$ is smaller than $G$, and induction applies to it, or $Q$ is normal in $G$, and induction applies to $G/Q$.

*Proof.* Fix $\pi$ and argue by strong induction on $n = |G|$ as in Proof A: the case $n = 1$ is the same, and for $n > 1$ choose a minimal normal subgroup $M$ of $G$, elementary abelian of order $p^m$, $m \ge 1$ ([[grp.solvable.minimal-normal-elementary-abelian]]), and put $\bar G = G/M$, solvable of smaller order ([[grp.solvable.closure-properties]]).

*Case 1 ($p \in \pi$), Case 2a and Case 2c are word for word as in Proof A*, and use only the induction hypothesis, the order criterion, the product formula and the correspondence theorem. In brief: if $p \in \pi$, every Hall $\pi$-subgroup contains $M$ (because $HM$ is a $\pi$-subgroup containing $H$), so existence and conjugacy pass up from $\bar G$ through the correspondence theorem. If $p \notin \pi$, every Hall $\pi$-subgroup $H$ meets $M$ only in $e$ and $HM/M$ is a Hall $\pi$-subgroup of $\bar G$; a Hall $\pi$-subgroup $L/M$ of $\bar G$ with $L \ne G$ gives a Hall $\pi$-subgroup of $G$ inside $L$, by induction applied to $L$; and two Hall $\pi$-subgroups $H, K$ of $G$ can be conjugated so that $H_1M = KM = J$, after which, if $J \ne G$, induction applied to $J$ conjugates them.

What remains are Cases 2b and 2d, in which $p \notin \pi$ and $\bar G$ is a $\pi$-group: $n = n_\pi p^m$. They are treated here without the Schur–Zassenhaus theorem. If $\bar G = 1$, then $G = M$, $n_\pi = 1$, and the only Hall $\pi$-subgroup is $1$; both cases are settled. So let $\bar G \ne 1$. The solvable group $\bar G$ has a minimal normal subgroup, an elementary abelian $q$-group for a prime $q$; write it $A/M$, with $M < A \trianglelefteq G$ and $|A| = p^m q^k$, $k \ge 1$. Since $q$ divides $|\bar G| = n_\pi$, we have $q \in \pi$ and $q \ne p$.

*Case 2b, existence.* Let $Q$ be a Sylow $q$-subgroup of $A$ ([[grp.sylow.existence]]), of order $q^k$. By the Frattini argument ([[grp.sylow.frattini-argument]]), $G = A\, N_G(Q)$. Since $Q \cap M = 1$ (coprime orders), $|MQ| = p^m q^k = |A|$, so $A = MQ$ and $G = MQ\,N_G(Q) = M\,N_G(Q)$, because $Q \le N_G(Q)$. Put $N = N_G(Q)$.

- If $N \ne G$: by the product formula $n = |MN| = p^m |N| / |M \cap N|$, so $[G:N] = p^m/|M \cap N|$ is a power of $p$ and $|N|_\pi = n_\pi$. $N$ is solvable and smaller than $G$, so by the induction hypothesis it has a Hall $\pi$-subgroup $H$, of order $|N|_\pi = n_\pi$; $H$ is a Hall $\pi$-subgroup of $G$.
- If $N = G$: $Q$ is a non-trivial normal subgroup of $G$. The solvable group $G/Q$ is smaller than $G$, so it has a Hall $\pi$-subgroup $H/Q$, of order $(n/q^k)_\pi = n_\pi/q^k$ (as $q \in \pi$). Then $|H| = n_\pi$, and $H$ is a Hall $\pi$-subgroup of $G$.

*Case 2d, conjugacy.* Here $H_1$ and $K$ are Hall $\pi$-subgroups of $G$ with $H_1M = KM = G$. Take $A$ and $q$ as above. Since $H_1A \supseteq H_1M = G$, the product formula gives $|H_1 \cap A| = |H_1||A|/n = n_\pi \cdot p^m q^k / (n_\pi p^m) = q^k$; so $H_1 \cap A$ is a Sylow $q$-subgroup of $A$, and likewise $K \cap A$. By Sylow's conjugacy theorem in $A$ ([[grp.sylow.conjugacy]]) there is $a \in A$ with $a(K \cap A)a^{-1} = H_1 \cap A$. Put $K_1 = aKa^{-1}$; since $aAa^{-1} = A$, we have $K_1 \cap A = a(K \cap A)a^{-1} = H_1 \cap A$. Call this subgroup $Q_1$. It is normal in $H_1$, as the intersection of $H_1$ with the normal subgroup $A$ of $G$, and for the same reason normal in $K_1$. So $H_1$ and $K_1$ both lie in $N = N_G(Q_1)$.

- If $N \ne G$: $H_1$ and $K_1$ are subgroups of $N$ of order $n_\pi$; since $n_\pi$ divides $|N|$ and $|N|$ divides $n$, $|N|_\pi = n_\pi$, so they are Hall $\pi$-subgroups of the solvable group $N$, smaller than $G$, and by the induction hypothesis they are conjugate in $N$.
- If $N = G$: $Q_1$ is a normal subgroup of $G$ of order $q^k > 1$, contained in $H_1$ and in $K_1$. Then $H_1/Q_1$ and $K_1/Q_1$ are subgroups of $G/Q_1$ of order $n_\pi/q^k = (n/q^k)_\pi$, so Hall $\pi$-subgroups of the smaller solvable group $G/Q_1$, and by the induction hypothesis $(gQ_1)(H_1/Q_1)(gQ_1)^{-1} = K_1/Q_1$ for some $g \in G$; by the correspondence theorem $gH_1g^{-1} = K_1$.

In both sub-cases $K_1$ is conjugate to $H_1$, so $K = a^{-1}K_1a$ is conjugate to $H_1$, and hence to the original $H$. This completes the induction. $\blacksquare$

*Uses.* [[grp.solvable.p-complement]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.closure-properties]], [[grp.sylow.existence]], [[grp.sylow.conjugacy]], [[grp.sylow.frattini-argument]], [[grp.cosets.product-formula]], [[grp.cosets.product-is-subgroup]], [[grp.homs.correspondence]].
*Packaging.* Strong induction on $|G|$, with the same case split as Proof A; in the hard cases a second split, on whether the normaliser of a Sylow subgroup is all of $G$. The induction hypothesis is applied to groups that are neither quotients of $G$ by $M$ nor preimages of subgroups of $G/M$: to $N_G(Q)$ and to $G/Q$.

*Comparing the two proofs.* Proofs A and B share the frame and differ only at the hard case: a normal $p$-subgroup $M$ with $p \notin \pi$ and $G/M$ a $\pi$-group, where the Hall $\pi$-subgroups of $G$ are exactly the complements of $M$. Proof A quotes the abelian case of the Schur–Zassenhaus theorem, which is proved in lesson 7 from coset representatives of $M$ and uses that $M$ is abelian and that $|M|$ is coprime to $[G:M]$ ([[grp.solvable.schur-zassenhaus-abelian-case]]). Proof B uses only Sylow's theorems, the Frattini argument and the induction hypothesis. Its hard case never uses that $M$ is abelian, nor that it is minimal: only that $M$ is a normal $p$-subgroup and that $G$, and so $G/M$, is solvable, which provides the $q$-group $A/M$. So these are two ideas, not two packagings of one: Proof A obtains the complement from an argument inside the abelian group $M$, Proof B assembles it from Sylow subgroups one prime at a time. The two hypotheses they lean on in the hard case, "$M$ abelian" and "$G/M$ solvable", correspond to the two alternative hypotheses of the conjugacy part of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-conjugacy]]), either of which suffices there: that the normal Hall subgroup is solvable, of which "$M$ abelian" is a special case, or that the quotient is solvable; the hard case of Proof B is in effect a proof of that theorem for a normal $p$-subgroup of a solvable group. Proof B shows that Hall's theorem is Sylow theory carried along an induction; the frame common to both proofs, induction through a minimal normal subgroup, also proves the containment theorem below, which uses no Sylow theory; Proof A shows the one place where coprimality is used, and its hard case needs nothing of $G/M$ beyond its order.

<!-- unit: kind=proof id=grp.solvable.hall-containment.proof-conjugate-inside-km of=grp.solvable.hall-containment check=attacked -->
**Proof of the containment theorem: induction, and conjugacy inside $KM$.**

*Idea.* Induct on $|G|$ through a minimal normal $p$-subgroup $M$. The image of $K$ in $G/M$ lies in a Hall $\pi$-subgroup $L/M$. If $p \in \pi$, $L$ is the answer. If not, $K$ and a slice of a Hall $\pi$-subgroup of $L$ are both Hall $\pi$-subgroups of the group $KM$, so Hall's theorem conjugates the one into the other.

*Proof.* Fix $\pi$. We prove by strong induction on $|G|$ that in every finite solvable group $G$, every $\pi$-subgroup lies in a Hall $\pi$-subgroup; Hall's theorem ([[grp.solvable.hall-existence]]) is used as known for every finite solvable group. If $|G| = 1$, $K = G$ is itself the Hall $\pi$-subgroup. Let $|G| = n > 1$, suppose the statement for smaller solvable groups, and let $K$ be a $\pi$-subgroup of $G$. Choose a minimal normal subgroup $M$ of $G$, elementary abelian of order $p^m$ ([[grp.solvable.minimal-normal-elementary-abelian]]).

The image $KM/M$ has order $|K|/|K \cap M|$, a divisor of $|K|$, so it is a $\pi$-subgroup of the solvable group $G/M$, which is smaller than $G$. By the induction hypothesis $KM/M \le L/M$ for some Hall $\pi$-subgroup $L/M$ of $G/M$; so $K \le KM \le L$.

*Case $p \in \pi$.* Then $|L| = (n/p^m)_\pi \, p^m = n_\pi$, so $L$ is a Hall $\pi$-subgroup of $G$ containing $K$.

*Case $p \notin \pi$.* Then $|L| = n_\pi p^m$. By Hall's theorem, the solvable group $L$ has a Hall $\pi$-subgroup $H$, of order $|L|_\pi = n_\pi$, which is therefore a Hall $\pi$-subgroup of $G$. As $H \cap M = 1$ (coprime orders), $|MH| = p^m n_\pi = |L|$, so $L = MH$. Put $J = KM$, so that $M \le J \le L$. By Dedekind's law ([[grp.cosets.dedekind-law]]), $J = J \cap MH = M(H \cap J)$. Since $(H \cap J) \cap M \le H \cap M = 1$, the product formula gives $|H \cap J| = |J|/|M|$. Likewise $K \cap M = 1$ and $|K| = |J|/|M|$. Now $|J|/|M| = |J|/p^m = |J|_\pi$, because $|J|$ divides $|L| = n_\pi p^m$ and is divisible by $p^m$. So $K$ and $H \cap J$ are both Hall $\pi$-subgroups of the solvable group $J$, and by Hall's theorem applied to $J$ there is $x \in J$ with $K = x(H \cap J)x^{-1} \le xHx^{-1}$. The subgroup $xHx^{-1}$ is a Hall $\pi$-subgroup of $G$ containing $K$. $\blacksquare$

*Uses.* [[grp.solvable.hall-existence]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.closure-properties]], [[grp.cosets.dedekind-law]], [[grp.cosets.product-formula]], [[grp.homs.correspondence]].
*Packaging.* Strong induction on $|G|$; Hall's theorem is applied to the subgroups $L$ and $J$, which may equal $G$, so it is used as a theorem already proved, not as part of the induction hypothesis.

*One induction for all three.* If Hall's theorem were not yet known, the same induction would still go through, provided the statement carried from one order to the next is strengthened: "$G$ has a Hall $\pi$-subgroup $H$, and every $\pi$-subgroup of $G$ lies in a conjugate of $H$". This contains existence, conjugacy (a Hall $\pi$-subgroup lying in a conjugate of $H$ equals it, by order) and containment, and the case $p \notin \pi$, $L = G$ is where the Schur–Zassenhaus theorem enters, as in Proof A. Exercise 17 sets out that single induction. Keeping the three statements apart, as here, shows which parts of the argument each one needs: existence needs only the induction and a complement, conjugacy needs conjugacy in a quotient and in a subgroup, and containment needs conjugacy inside the subgroup $KM$.

<!-- unit: kind=proof id=grp.solvable.hall-frattini-argument.proof-conjugacy-in-n of=grp.solvable.hall-frattini-argument check=attacked -->
**Proof of the Frattini argument for Hall subgroups: correct $g$ by an element of $N$.**

*Idea.* Conjugating $H$ by any $g \in G$ gives another Hall $\pi$-subgroup of $N$; Hall's theorem in $N$ undoes the conjugation by an element of $N$, and what is left over normalises $H$.

*Proof.* The set $N\, N_G(H)$ is a subgroup of $G$, since $N$ is normal ([[grp.cosets.product-is-subgroup]]); we show that it contains every $g \in G$. Since $N$ is normal, $gHg^{-1} \le gNg^{-1} = N$, and $|gHg^{-1}| = |H| = |N|_\pi$, so $gHg^{-1}$ is a Hall $\pi$-subgroup of $N$ ([[grp.solvable.p-complement]], order criterion). Since $N$ is solvable, its Hall $\pi$-subgroups are conjugate in $N$ ([[grp.solvable.hall-existence]]): there is $x \in N$ with $gHg^{-1} = xHx^{-1}$. Then $(x^{-1}g)H(x^{-1}g)^{-1} = x^{-1}(gHg^{-1})x = H$, so $x^{-1}g \in N_G(H)$, and $g = x \cdot (x^{-1}g) \in N\,N_G(H)$. $\blacksquare$

*Uses.* [[grp.solvable.hall-existence]], [[grp.solvable.p-complement]], [[grp.cosets.product-is-subgroup]].
*Packaging.* Direct. In the language of actions: $N$ acts transitively by conjugation on the set of Hall $\pi$-subgroups of $N$, which $G$ permutes, so $G = N G_H$ with $G_H = N_G(H)$ the stabiliser; this is the same idea, the move recorded as [[tech.frattini-argument]]. The proof used solvability of $N$ only through conjugacy, so the conclusion holds for every normal subgroup $N$ whose Hall $\pi$-subgroups are conjugate in $N$; for $\pi = \lbrace p \rbrace$ that is every $N$, and the statement is the Frattini argument for Sylow subgroups ([[grp.sylow.frattini-argument]]).

<!-- unit: kind=proof id=grp.solvable.hall-subgroups-from-p-complements.proof-coprime-indices-multiply of=grp.solvable.hall-subgroups-from-p-complements check=attacked -->
**Proof of the theorem on $p$-complements: coprime indices multiply.**

*Idea.* The indices of the $H_p$ are powers of distinct primes, hence pairwise coprime, and when two subgroups have coprime indices the index of their intersection is the product. So the intersection over a set $S$ of primes cuts out exactly the $S$-part of $|G|$.

*Proof.* By the order criterion ([[grp.solvable.p-complement]]), $|H_p| = n/n_p$, so $[G : H_p] = n_p$. Write $D_S = \bigcap_{p \in S} H_p$, with $D_\emptyset = G$. We prove $[G : D_S] = \prod_{p \in S} n_p$ by induction on the number of elements of $S$. For $S = \emptyset$ both sides are $1$. Otherwise write $S = S' \cup \lbrace q \rbrace$ with $q \notin S'$, so that $D_S = D_{S'} \cap H_q$. By the induction hypothesis $[G : D_{S'}] = \prod_{p \in S'} n_p$, a number not divisible by $q$, and $[G : H_q] = n_q$ is a power of $q$; the two indices are coprime. By the theorem on coprime indices ([[grp.cosets.coprime-indices]]), $[G : D_{S'} \cap H_q] = [G:D_{S'}] \cdot [G:H_q] = \prod_{p \in S} n_p$.

Now let $\pi$ be a set of primes and $S = P \setminus \pi$. Then $[G : D_S] = \prod_{p \in P \setminus \pi} n_p = n_{\pi'}$, so $|D_S| = n / n_{\pi'} = n_\pi$, and $D_S$ is a Hall $\pi$-subgroup by the order criterion. $\blacksquare$

*Uses.* [[grp.solvable.p-complement]], [[grp.cosets.coprime-indices]].
*Packaging.* Induction on the number of subgroups intersected.

The theorem on coprime indices is itself short: $[G : X \cap Y]$ is divisible by $[G:X]$ and by $[G:Y]$ (index is multiplicative along $X \cap Y \le X \le G$), hence by their product when they are coprime; and it is at most $[G:X][G:Y]$, since $g(X \cap Y) \mapsto (gX, gY)$ is a well-defined injective map from the cosets of $X \cap Y$ to pairs of cosets ([[grp.cosets.poincare]]). Exercise 5 asks for this step.

<!-- unit: kind=proof id=grp.solvable.sylow-systems-exist.proof-intersect-p-complements of=grp.solvable.sylow-systems-exist check=attacked -->
**Proof of the theorem on Sylow systems: intersect $p$-complements, multiply Sylow subgroups, and induct through a minimal normal subgroup.**

*Idea.* Intersecting $p$-complements produces Hall subgroups, by the previous theorem; the Sylow subgroups so produced permute because each product of two of them fills a Hall subgroup of the right order. For conjugacy, induct through a minimal normal $p$-subgroup $N$: all members of a complement family except the $p$-complement contain $N$ and are settled in the quotient, and the $p$-complement is moved into place by an element of $N$, which fixes all the others.

*Proof.* Let $n = |G|$ and $P$ the set of primes dividing $n$.

*A lemma on permuting subgroups.* Let $A_1, \dots, A_k$ be subgroups of $G$ that permute pairwise. Then the product set $A_1A_2 \cdots A_k$ does not depend on the order of the factors, it is a subgroup, and if the orders $|A_i|$ are pairwise coprime it has order $|A_1| \cdots |A_k|$. Indeed, products of subsets are associative, and exchanging two neighbouring factors $A_iA_j$ does not change the product set because $A_iA_j = A_jA_i$; every rearrangement is a succession of such exchanges. For the rest, induct on $k$; the case $k = 1$ is clear. The set $B = A_1 \cdots A_{k-1}$ is a subgroup by induction, and $BA_k = A_1 \cdots A_{k-1}A_k = A_kA_1 \cdots A_{k-1} = A_kB$, so $BA_k$ is a subgroup ([[grp.cosets.product-is-subgroup]]). If the orders are pairwise coprime, then $|B| = |A_1| \cdots |A_{k-1}|$ by induction, $B \cap A_k = 1$ since its order divides the coprime numbers $|B|$ and $|A_k|$, and $|BA_k| = |B||A_k|$ by the product formula ([[grp.cosets.product-formula]]).

*(a), from complements to Sylow systems.* Let $(H_p)$ be a complement family. For $\pi \subseteq P$ write $D_\pi = \bigcap_{p \in P \setminus \pi} H_p$; by [[grp.solvable.hall-subgroups-from-p-complements]] it is a Hall $\pi$-subgroup, of order $n_\pi$. In particular $S_q = D_{\lbrace q \rbrace}$ has order $n_q$ and is a Sylow $q$-subgroup. If $q \in \pi$, then $P \setminus \pi \subseteq P \setminus \lbrace q \rbrace$, so $S_q$, the intersection over the larger set, lies in $D_\pi$. For distinct $q, q' \in P$, the product $S_qS_{q'}$ lies in the subgroup $D_{\lbrace q, q' \rbrace}$, and has $|S_q||S_{q'}| = n_qn_{q'}$ elements because $S_q \cap S_{q'} = 1$ (coprime orders); that is the order of $D_{\lbrace q, q' \rbrace}$. So $S_qS_{q'} = D_{\lbrace q, q' \rbrace}$ is a subgroup, and therefore $S_qS_{q'} = S_{q'}S_q$ ([[grp.cosets.product-is-subgroup]]). So $(S_q)$ is a Sylow system. For $\pi \subseteq P$, the lemma shows that the product of the $S_q$ with $q \in \pi$, in any order, is a subgroup of order $\prod_{q \in \pi} n_q = n_\pi$; it lies in $D_\pi$, which has the same order, so it equals $D_\pi$.

*(a), from Sylow systems to complements.* Let $(S_q)$ be a Sylow system. By the lemma, $H_p = \prod_{q \in P \setminus \lbrace p \rbrace} S_q$ is a subgroup of order $n/n_p$, a $p$-complement ([[grp.solvable.p-complement]]). So $(H_p)$ is a complement family.

*(a), the constructions are inverse.* Start from a Sylow system $(S_q)$, form $(H_p)$, and then $S'_q = \bigcap_{p \ne q} H_p$. For every $p \ne q$, $S_q$ is one of the factors of $H_p$ (the others contribute $e$), so $S_q \le S'_q$; both are Sylow $q$-subgroups, so $S_q = S'_q$. Start instead from a complement family $(H_p)$, form $(S_q)$, and then $H'_p = \prod_{q \ne p} S_q$. By the first part with $\pi = P \setminus \lbrace p \rbrace$, $H'_p = D_{P \setminus \lbrace p \rbrace} = H_p$. Finally, for $g \in G$, $g \big( \bigcap_{p \ne q} H_p \big) g^{-1} = \bigcap_{p \ne q} gH_pg^{-1}$ and $g \big(\prod S_q\big) g^{-1} = \prod gS_qg^{-1}$, so both constructions commute with conjugation.

*(b).* If $G$ is solvable, it has a Hall $p'$-subgroup, that is a $p$-complement, for every $p \in P$ ([[grp.solvable.hall-existence]]), so it has a complement family, and by (a) a Sylow system.

*(c).* Because the bijection of (a) commutes with conjugation, it is enough to show that any two complement families of a finite solvable group are conjugate. We prove a slightly more flexible statement, by strong induction on $|X|$: *for every finite solvable group $X$, every finite set $P$ of primes that contains all prime divisors of $|X|$, and any two families $(H_q)_{q \in P}$ and $(K_q)_{q \in P}$ in which $H_q$ and $K_q$ are $q$-complements of $X$, there is $x \in X$ with $xH_qx^{-1} = K_q$ for every $q \in P$.* (For $q \in P$ not dividing $|X|$, $H_q = K_q = X$.) The extra primes are allowed so that the families can be passed to a quotient without re-indexing.

If $|X| = 1$, every member is $1$ and $x = e$ works. Let $|X| > 1$ and suppose the statement for smaller solvable groups. Choose a minimal normal subgroup $N$ of $X$, elementary abelian of order $p^m$, $m \ge 1$ ([[grp.solvable.minimal-normal-elementary-abelian]]); then $p \in P$. For each $q \in P$, $H_qN/N$ is a $q$-complement of $X/N$ ([[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]]; directly: $|H_qN/N| = |H_q|/|H_q \cap N|$ divides $|H_q|$, so is prime to $q$, and $[X/N : H_qN/N] = [X : H_qN]$ divides $[X : H_q]$, a power of $q$), and likewise $K_qN/N$. By the induction hypothesis applied to $X/N$ there is $g \in X$ with $(gN)(H_qN/N)(gN)^{-1} = K_qN/N$, that is $gH_qg^{-1}N = K_qN$, for every $q \in P$. Replacing each $H_q$ by $gH_qg^{-1}$, we may assume $H_qN = K_qN$ for every $q \in P$.

For $q \ne p$: $|H_q| = |X|/|X|_q$ has the same $p$-part as $|X|$, so a Sylow $p$-subgroup of $H_q$ is a Sylow $p$-subgroup of $X$; the normal $p$-subgroup $N$ lies in every Sylow $p$-subgroup of $X$ ([[grp.sylow.p-core]]), so $N \le H_q$. Likewise $N \le K_q$. Hence $H_q = H_qN = K_qN = K_q$.

For $q = p$: put $L = H_pN = K_pN$. $H_p \cap N = 1$ (coprime orders), so $|L| = |H_p||N|$ and $[L : N] = |H_p|$, which is prime to $p$. So $N$ is an abelian normal Hall subgroup of $L$, and $H_p$ and $K_p$ are complements of $N$ in $L$ ($K_p \cap N = 1$ and $K_pN = L$ in the same way). By the abelian case of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-abelian-case]]) there is $y \in L$ with $yH_py^{-1} = K_p$. Write $y = uh$ with $u \in N$ and $h \in H_p$ (possible since $L = NH_p$); then $K_p = uhH_ph^{-1}u^{-1} = uH_pu^{-1}$. For $q \ne p$, $u \in N \le H_q$, so $uH_qu^{-1} = H_q = K_q$.

So conjugation by $u$ carries $(H_q)$ to $(K_q)$, and conjugation by $ug$ carries the original family to $(K_q)$. This completes the induction, and with it (c). $\blacksquare$

*Uses.* [[grp.solvable.hall-subgroups-from-p-complements]], [[grp.solvable.hall-existence]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]], [[grp.solvable.schur-zassenhaus-abelian-case]], [[grp.sylow.p-core]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.homs.correspondence]].
*Packaging.* Parts (a) and (b) are direct. Part (c) is a strong induction on the order, on a statement about families indexed by a fixed set of primes; it conjugates all members of a family at once, which Hall's theorem, applied to each member separately, does not give.

<!-- unit: kind=proof id=grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside of=grp.solvable.hall-converse check=attacked -->
**Proof of Hall's converse: a minimal counterexample, two $p$-complements, and Burnside's theorem.**

*Idea.* A smallest counterexample $G$ is simple, because $p$-complements pass to normal subgroups and quotients. Burnside's theorem forces at least three primes. A $p_1$-complement $H_1$ inherits $p$-complements from $G$, so it is solvable and has a minimal normal $p_i$-subgroup $N$; a third prime $p_j$ gives a $p_j$-complement $H_j$ that contains $N$ and with $G = H_jH_1$. Then every conjugate of $N$ lies in $H_j$, and the normal subgroup they generate is proper and non-trivial.

*Proof.* Suppose the theorem false, and let $G$ be a group of least order that has a $p$-complement for every prime $p$ and is not solvable.

*Step 1: $G$ is a non-abelian simple group.* $G \ne 1$ and $G$ is not abelian, since abelian groups are solvable. Suppose $N$ is a normal subgroup with $1 < N < G$. For each prime $p$, let $H$ be a $p$-complement of $G$; then $H \cap N$ is a $p$-complement of $N$ and $HN/N$ is a $p$-complement of $G/N$ ([[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]], with $\pi = p'$). So $N$ and $G/N$ satisfy the hypothesis and are smaller than $G$; by the choice of $G$ both are solvable, and then so is $G$ ([[grp.solvable.closure-properties]]), a contradiction. So $G$ has no normal subgroup other than $1$ and $G$.

*Step 2: $|G|$ has at least three prime divisors.* Write $|G| = n = p_1^{a_1} \cdots p_r^{a_r}$ with distinct primes $p_i$ and all $a_i \ge 1$. If $r \le 2$, then $n = p^aq^b$ for primes $p, q$ and $a, b \ge 0$, and $G$ is solvable by Burnside's theorem ([[grp.solvable.burnside-paqb]]). So $r \ge 3$. *This is the only use of Burnside's theorem.*

*Step 3: a solvable $p_1$-complement.* For each $i$ let $H_i$ be a $p_i$-complement of $G$, so $[G : H_i] = p_i^{a_i}$. For $j \ne 1$ the indices of $H_1$ and $H_j$ are coprime, so $[G : H_1 \cap H_j] = p_1^{a_1}p_j^{a_j}$ ([[grp.cosets.coprime-indices]]), and by multiplicativity of the index ([[grp.cosets.index-multiplicative]]) $[H_1 : H_1 \cap H_j] = p_j^{a_j}$, while $|H_1 \cap H_j| = n/(p_1^{a_1}p_j^{a_j})$ is not divisible by $p_j$. So $H_1 \cap H_j$ is a $p_j$-complement of $H_1$. For every other prime $p$ (that is, $p = p_1$ or $p$ not dividing $n$), $p$ does not divide $|H_1| = n/p_1^{a_1}$, and $H_1$ is its own $p$-complement. So $H_1$ satisfies the hypothesis; it is smaller than $G$ because $a_1 \ge 1$, so it is solvable by the choice of $G$.

*Step 4: a minimal normal subgroup of $H_1$ and a third prime.* $H_1 \ne 1$ because $r \ge 2$. Let $N$ be a minimal normal subgroup of $H_1$; it is an elementary abelian $p_i$-group for some $i$ ([[grp.solvable.minimal-normal-elementary-abelian]]), and $i \ne 1$ because $p_1$ does not divide $|H_1|$. Since $r \ge 3$, there is an index $j \notin \lbrace 1, i \rbrace$. The subgroup $H_1 \cap H_j$ has index $p_j^{a_j}$ in $H_1$, prime to $p_i$, so a Sylow $p_i$-subgroup $S$ of $H_1 \cap H_j$ has the full $p_i$-part of $|H_1|$ as its order, and is a Sylow $p_i$-subgroup of $H_1$. The normal $p_i$-subgroup $N$ of $H_1$ lies in every Sylow $p_i$-subgroup of $H_1$ ([[grp.sylow.p-core]]), so $N \le S \le H_j$.

*Step 5: a proper normal subgroup.* By Step 3 and the product formula, $|H_jH_1| = |H_j||H_1|/|H_1 \cap H_j| = \dfrac{(n/p_j^{a_j})(n/p_1^{a_1})}{n/(p_1^{a_1}p_j^{a_j})} = n$, so $G = H_jH_1$: every $g \in G$ is $g = yx$ with $y \in H_j$ and $x \in H_1$. Then $gNg^{-1} = y(xNx^{-1})y^{-1} = yNy^{-1}$, because $N$ is normal in $H_1$, and $yNy^{-1} \le H_j$ because $N \le H_j$ and $y \in H_j$. Let $R$ be the subgroup generated by all the conjugates $gNg^{-1}$, $g \in G$. It is normal in $G$, since conjugation permutes these generators; it is non-trivial, since it contains $N \ne 1$; and it lies in $H_j$, which is a proper subgroup because $a_j \ge 1$. This contradicts Step 1. So no counterexample exists. $\blacksquare$

*Uses.* [[grp.solvable.burnside-paqb]] (Step 2 only), [[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]], [[grp.solvable.closure-properties]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.cosets.coprime-indices]], [[grp.cosets.index-multiplicative]], [[grp.cosets.product-formula]], [[grp.sylow.existence]] (Step 4), [[grp.sylow.p-core]].
*Packaging.* Minimal counterexample (equivalently, strong induction on $|G|$), ending in a contradiction with simplicity.

Step 4 is where three primes are needed: the prime $p_j$ must differ from $p_1$, so that $H_j \ne H_1$ supplies a factorisation $G = H_jH_1$, and from $p_i$, so that $H_j$ still contains the $p_i$-subgroup $N$. With two primes there is no room, and Burnside's theorem is exactly what fills the gap.

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-hall-subgroups-of-affine-group-of-order-42 check=attacked,script -->
**Example: the Hall subgroups of the affine group of $\mathbb{F}_7$.**

Let $G$ be the group of maps $x \mapsto ax + b$ of $\mathbb{F}_7$ with $a \ne 0$, under composition ([[grp.zoo.affine-group-of-fp]]); $|G| = 42 = 2 \cdot 3 \cdot 7$. The map $G \to \mathbb{F}_7^\times$ sending $x \mapsto ax + b$ to $a$ is a homomorphism (composing $x \mapsto cx + d$ and then $x \mapsto ax + b$ gives $x \mapsto acx + (ad + b)$), onto, with kernel the group $T$ of the seven translations. So $T \trianglelefteq G$ and $G/T \cong \mathbb{F}_7^\times$, which is cyclic of order $6$, generated by $3$ (its powers are $3, 2, 6, 4, 5, 1$). A map $x \mapsto ax + b$ with $a \ne 1$ has exactly one fixed point, $c = b(1 - a)^{-1}$, and is conjugate by the translation $x \mapsto x + c$ to $x \mapsto ax$; so its order is the order of $a$ in $\mathbb{F}_7^\times$. The group is solvable ($G > T > 1$ has abelian factors), and its Hall subgroups are as follows.

| $\pi \cap \lbrace 2, 3, 7 \rbrace$ | order | number | the subgroups |
|---|---|---|---|
| $\emptyset$ | 1 | 1 | the trivial subgroup |
| $\lbrace 2 \rbrace$ | 2 | 7 | generated by one of the seven maps $x \mapsto -x + b$ |
| $\lbrace 3 \rbrace$ | 3 | 7 | generated by maps $x \mapsto ax + b$ with $a \in \lbrace 2, 4 \rbrace$ |
| $\lbrace 7 \rbrace$ | 7 | 1 | the translations $T$ |
| $\lbrace 2, 3 \rbrace$ | 6 | 7 | the point stabilisers $G_c$, $c \in \mathbb{F}_7$ |
| $\lbrace 2, 7 \rbrace$ | 14 | 1 | the maps $x \mapsto \pm x + b$, normal |
| $\lbrace 3, 7 \rbrace$ | 21 | 1 | the maps $x \mapsto ax + b$ with $a \in \lbrace 1, 2, 4 \rbrace$, normal |
| $\lbrace 2, 3, 7 \rbrace$ | 42 | 1 | $G$ |

*Order $6$.* Let $H$ have order $6$. Then $H \cap T = 1$ (coprime orders), so $|HT| = 42$ and $H \cong HT/T = G/T$ is cyclic of order $6$, generated by some $h \colon x \mapsto ax + b$ whose image $a$ has order $6$. As $a \ne 1$, $h$ fixes a point $c$, so $H = \langle h \rangle \le G_c = \lbrace x \mapsto a(x - c) + c \rbrace$, and both have order $6$: $H = G_c$. Conversely each $G_c$ has order $6$ (orbit–stabiliser, as $G$ is transitive on the seven points), and the seven are distinct, since a non-identity element of $G_c$ fixes only $c$. They are conjugate, because stabilisers of points in one orbit are conjugate ([[grp.actions.stabilisers-conjugate]]); each is its own normaliser, since there are $7 = [G : N_G(G_c)]$ of them. These are the maximal subgroups of index $7$ of [[grp.solvable.eg-maximal-subgroups-of-affine-group-of-order-42]].

*Orders $14$ and $21$.* A subgroup $K$ of order $14$ or $21$ has a subgroup of order $7$ by Cauchy's theorem, which is a Sylow $7$-subgroup of $G$; the only one is $T$, since $T$ is a normal Sylow $7$-subgroup ([[grp.sylow.normal-iff-unique]]). So $T \le K$, and $K/T$ is a subgroup of order $2$ or $3$ of the cyclic group $G/T \cong \mathbb{F}_7^\times$, which has exactly one subgroup of each order dividing $6$: $\lbrace \pm 1 \rbrace$ and $\lbrace 1, 2, 4 \rbrace$. So $K$ is unique, and it is normal, as the preimage of a subgroup of the abelian group $G/T$.

*Orders $2$ and $3$.* The elements of order $2$ have $a = -1$ (the only element of order $2$ of $\mathbb{F}_7^\times$): seven of them, one subgroup each. The elements of order $3$ have $a \in \lbrace 2, 4 \rbrace$: fourteen, two in each subgroup of order $3$, so seven subgroups.

As Hall's theorem predicts, the Hall subgroups of each order form one conjugacy class. The subgroups $P_2 = \langle x \mapsto -x \rangle$, $P_3 = \langle x \mapsto 2x \rangle$ and $P_7 = T$ form a Sylow system: $P_2P_3 = G_0$, $P_2P_7$ is the subgroup of order $14$ and $P_3P_7$ that of order $21$.

<!-- unit: kind=example id=grp.solvable.eg-hall-subgroups-of-a5 check=attacked,script -->
**Example: $A_5$ has Hall $\lbrace 2, 3 \rbrace$-subgroups but no Hall $\lbrace 3, 5 \rbrace$- or $\lbrace 2, 5 \rbrace$-subgroups.**

$|A_5| = 60 = 2^2 \cdot 3 \cdot 5$. Its elements have orders $1, 2, 3, 5$ only (the cycle types of even permutations of five points are $1^5$, $2^21$, $31^2$ and $5$), with $24$ elements of order $5$ ([[grp.zoo.a5-classes]]).

- *Hall $\lbrace 2, 3 \rbrace$-subgroups (order $12$, index $5$).* The five point stabilisers $\lbrace g \in A_5 : g(i) = i \rbrace$, each a copy of $A_4$, are conjugate, since $A_5$ is transitive on the five points ([[grp.actions.stabilisers-conjugate]]). They are all the subgroups of order $12$ ([[grp.zoo.a5-subgroups]]; the script checks it).
- *No Hall $\lbrace 3, 5 \rbrace$-subgroup (order $15$).* A group of order $15$ is cyclic ([[grp.sylow.order-pq]], since $3$ does not divide $5 - 1$), so it would contain an element of order $15$, and $A_5$ has none.
- *No Hall $\lbrace 2, 5 \rbrace$-subgroup (order $20$).* Suppose $H \le A_5$ has order $20$. The number of Sylow $5$-subgroups of $H$ divides $4$ and is $1$ modulo $5$ ([[grp.sylow.counting]]), so it is $1$, and the Sylow $5$-subgroup $P$ of $H$ is normal in $H$: $H \le N_{A_5}(P)$. But $A_5$ has $24/4 = 6$ subgroups of order $5$, all conjugate, so $|N_{A_5}(P)| = 60/6 = 10 < 20$. So there is no such $H$.
- *The Sylow subgroups.* Five of order $4$, ten of order $3$, six of order $5$, each family conjugate, as Sylow's theorems require of every finite group.

So $A_5$ has a $5$-complement (a copy of $A_4$) and no $2$-complement or $3$-complement. All three facts are in [[grp.zoo.a5-missing-subgroup-orders]] and [[grp.zoo.a5-subgroups]]; here they are read as statements about Hall subgroups.

<!-- unit: kind=example id=grp.solvable.eg-sylow-system-of-d15 check=attacked,script -->
**Example: a Sylow system of $D_{15}$.**

With $r$, $s$ as in the pair ($r$ of order $15$, $s$ a reflection), take

$$S_2 = \langle s \rangle, \qquad S_3 = \langle r^5 \rangle, \qquad S_5 = \langle r^3 \rangle,$$

of orders $2$, $3$ and $5$. The subgroups $S_3$ and $S_5$ are normal (every subgroup of $R = \langle r \rangle$ is normal in $D_{15}$, because $sr^ks^{-1} = r^{-k}$), so each permutes with every subgroup, and the family is a Sylow system. Its products are the Hall subgroups:

$$S_2S_3 = \langle r^5, s \rangle \ (\text{order } 6), \qquad S_2S_5 = \langle r^3, s \rangle \ (\text{order } 10), \qquad S_3S_5 = \langle r \rangle \ (\text{order } 15).$$

The corresponding complement family is $H_2 = S_3S_5$, $H_3 = S_2S_5$, $H_5 = S_2S_3$, and intersecting returns the system: $H_3 \cap H_5 = S_2$, $H_2 \cap H_5 = S_3$, $H_2 \cap H_3 = S_5$. Since $S_3$ and $S_5$ are the only subgroups of their orders, a Sylow system of $D_{15}$ is determined by its Sylow $2$-subgroup, one of the fifteen $\langle r^k s \rangle$; so $D_{15}$ has $15$ Sylow systems. They are conjugate, as [[grp.solvable.sylow-systems-exist]] (c) requires: the Sylow $2$-subgroups are conjugate, and conjugating a system carries $S_3$ and $S_5$ to themselves. The stabiliser of the system above is $N(S_2) \cap N(S_3) \cap N(S_5) = N(\langle s \rangle) = \lbrace e, s \rbrace$, of index $15$.

<!-- unit: kind=false-statement id=grp.solvable.false-hall-subgroups-exist-in-every-group check=attacked,script -->
**False: "every finite group has a Hall $\pi$-subgroup for every set of primes $\pi$."**

*Why it is tempting.* It is true for $\pi = \lbrace p \rbrace$ in every finite group (Sylow), it is true for every $\pi$ in solvable groups ([[grp.solvable.hall-existence]]), and so it is true in every group of order below $60$ ([[grp.solvable.order-below-60-solvable]]).

*Witness.* $A_5$, with $\pi = \lbrace 3, 5 \rbrace$ (order $15$) and with $\pi = \lbrace 2, 5 \rbrace$ (order $20$): [[grp.solvable.eg-hall-subgroups-of-a5]]. It is a witness of least order: a group of order below $60$ is solvable, and a non-solvable group of order $60$ is isomorphic to $A_5$ ([[grp.solvable.smallest-nonsolvable-group]]).

*Where the argument fails.* Both proofs of Hall's theorem begin with a minimal normal subgroup of prime power order. The only minimal normal subgroup of the simple group $A_5$ is $A_5$ itself, of order $60$, and the case split on "the prime of $M$" has nothing to split. The failure is forced, not accidental: by Hall's converse ([[grp.solvable.hall-converse]]), a non-solvable group lacks a $p$-complement for some prime $p$; for $A_5$ it lacks two, for $p = 2$ and $p = 3$.

<!-- unit: kind=false-statement id=grp.solvable.false-hall-subgroups-conjugate-in-every-group check=attacked,script -->
**False: "if a finite group has Hall $\pi$-subgroups, they are all conjugate."**

*Why it is tempting.* It holds for Sylow subgroups in every finite group and for all Hall subgroups in solvable groups; in $A_5$, the smallest non-solvable group, the Hall subgroups that exist are conjugate (the five copies of $A_4$, and the Sylow subgroups).

*Witness.* $G = GL_3(\mathbb{F}_2)$, the invertible $3 \times 3$ matrices over $\mathbb{F}_2$, of order $(8-1)(8-2)(8-4) = 168 = 2^3 \cdot 3 \cdot 7$; it is the simple group of order $168$ ([[grp.zoo.psl2-f7]]). Take $\pi = \lbrace 2, 3 \rbrace$: a Hall $\pi$-subgroup has order $24$ and index $7$.

- *Stabilisers of vectors.* $G$ is transitive on the seven non-zero vectors of $\mathbb{F}_2^3$ (any non-zero $v$ is the first vector of some basis, and the matrix with that basis as columns sends $e_1$ to $v$). So the stabiliser $G_v$ of a non-zero vector has order $168/7 = 24$ (orbit–stabiliser).
- *Stabilisers of planes.* $G$ is transitive on the seven planes (two-dimensional subspaces): a plane has a basis $u, w$, which extends to a basis $u, w, z$ of $\mathbb{F}_2^3$, and the matrix with columns $u, w, z$ sends the plane spanned by $e_1, e_2$ to it. So the stabiliser $G_W$ of a plane $W$ has order $24$.
- *Fourteen distinct subgroups.* $G_v$ is transitive on the six non-zero vectors other than $v$: fix a basis $v, u_0, z_0$; for any non-zero $u \ne v$ the vectors $v, u$ are linearly independent (over $\mathbb{F}_2$ two distinct non-zero vectors are), so they extend to a basis $v, u, z$, and the matrix sending $v, u_0, z_0$ to $v, u, z$ lies in $G_v$ and sends $u_0$ to $u$. So $G_v$ fixes no non-zero vector but $v$, and the seven $G_v$ are distinct. $G_v$ fixes no plane: if it fixed a plane $W$, it would permute among themselves the non-zero vectors of $W$ other than $v$, a set of two or three vectors, whereas it carries any one of the six non-zero vectors other than $v$ to all six. Hence no $G_v$ equals any $G_W$. Finally the seven $G_W$ are distinct: if $G_W = G_{W'}$ with $W \ne W'$, then $G_W$ fixes the line $W \cap W'$ (two distinct planes of $\mathbb{F}_2^3$ meet in a line $\lbrace 0, u \rbrace$), so $G_W \le G_u$, equal orders give $G_W = G_u$, and $G_u$ would fix a plane.
- *Two conjugacy classes.* $gG_vg^{-1} = G_{gv}$ ([[grp.actions.stabilisers-conjugate]]), so the conjugates of a vector stabiliser are vector stabilisers, never plane stabilisers. So $G$ has at least two conjugacy classes of Hall $\lbrace 2, 3 \rbrace$-subgroups, each of seven subgroups. The script lists all subgroups of $G$ and finds that these fourteen are all the subgroups of order $24$.

*Where the argument fails.* The proof of Sylow's conjugacy theorem lets a Sylow $p$-subgroup $P$ act on the cosets of another, $Q$, and finds a fixed point because the number of cosets is prime to $p$ and every orbit of a $p$-group has $p$-power size. For a set of primes this fails: a $\pi$-group acting on a set of size prime to all of $\pi$ may still have no fixed point. Here $G_v$ acts on the seven cosets of $G_W$, which correspond to the seven planes, and has no fixed point (its orbits have sizes $3$ and $4$: the planes through $v$, and the others). Both proofs of Hall's theorem replace that count by an induction through minimal normal subgroups of prime-power order; the only minimal normal subgroup of the simple group $GL_3(\mathbb{F}_2)$ is the whole group, of order $168$.

<!-- unit: kind=false-statement id=grp.solvable.false-pi-subgroup-lies-in-hall-subgroup-in-every-group check=attacked,script -->
**False: "if a finite group has a Hall $\pi$-subgroup, then every $\pi$-subgroup lies in one."**

*Why it is tempting.* It is true for $\pi = \lbrace p \rbrace$ in every finite group ([[grp.sylow.containment]]) and for every $\pi$ in solvable groups ([[grp.solvable.hall-containment]]).

*Witness.* $A_5$ and $\pi = \lbrace 2, 3 \rbrace$. The Hall $\pi$-subgroups are the five point stabilisers ([[grp.solvable.eg-hall-subgroups-of-a5]]). Let $x = (1\,2\,3)$ and $y = (1\,2)(4\,5)$, both even. Conjugating $x$ by $y$ relabels $1 \leftrightarrow 2$ and gives $(2\,1\,3) = x^{-1}$, so $K = \langle x, y \rangle = \lbrace e, x, x^2, y, xy, x^2y \rbrace$ (closed because $yx = x^{-1}y$) is a subgroup of order $6$, a $\pi$-subgroup. It fixes no point: $x$ moves $1, 2, 3$ and $y$ moves $4, 5$. So it lies in no point stabiliser, and in no Hall $\pi$-subgroup. The same follows from the fact that $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]).

*Where the argument fails.* The containment proof passes to $KM$ for a minimal normal $p$-subgroup $M$ and conjugates inside it; $A_5$ has no such $M$. The witness also shows that the Hall $\pi$-subgroups need not be the maximal $\pi$-subgroups when $G$ is not solvable: $K$ is a $\pi$-subgroup contained in no larger one (a $\pi$-subgroup of $A_5$ properly containing $K$ would have order $12$), yet it is not a Hall subgroup.

<!-- unit: kind=false-statement id=grp.solvable.false-solvable-has-subgroup-of-every-order check=attacked,script -->
**False: "a finite solvable group has a subgroup of every order dividing its order."**

*Why it is tempting.* It is true for abelian groups ([[grp.abelian.converse-of-lagrange]]) and for $p$-groups ([[grp.pgroups.subgroups-of-every-order]]), and Hall's theorem gives a subgroup of every order $d$ with $d$ coprime to $|G|/d$.

*Witness.* $A_4$, of order $12$, solvable ($A_4 > V_4 > 1$ has abelian factors), has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). Its subgroups have orders $1, 2, 3, 4, 12$. It is a witness of least order. Let $|G| < 12$. If $|G|$ is a prime power, $G$ has a subgroup of every order dividing $|G|$ ([[grp.pgroups.subgroups-of-every-order]]). Otherwise $|G|$ is $6$ or $10$, whose divisors are $1$, two primes and $|G|$ itself, and a subgroup of each prime order exists by Cauchy's theorem ([[grp.actions.cauchy]]).

*Where the argument fails.* Hall's theorem asks the order to be coprime to the index. For $d = 6$ in a group of order $12$ the index is $2$, which shares the prime $2$ with $6$: a subgroup of order $6$ would take only part of the Sylow $2$-subgroup, and nothing in the induction produces such a part. The groups in which every divisor of the order occurs include the supersolvable groups ([[grp.solvable.supersolvable-subgroups-of-every-order]]).

<!-- unit: kind=false-statement id=grp.solvable.false-one-p-complement-implies-solvable check=attacked,script -->
**False: "a finite group that has a $p$-complement for some prime $p$ dividing its order is solvable."**

*Why it is tempting.* Hall's converse ([[grp.solvable.hall-converse]]) derives solvability from $p$-complements, and one might hope that one complement does the work: for instance, a group with a normal $p$-complement is solvable as soon as the complement is.

*Witness.* $A_5$ and $p = 5$: a point stabiliser, a copy of $A_4$, has order $12$ and index $5$, so it is a $5$-complement; $A_5$ is not solvable. The group $GL_3(\mathbb{F}_2)$ goes further: it has a $2$-complement (order $21$) and a $7$-complement (order $24$), every prime but one, and is not solvable (Exercise 10).

*Where the argument fails.* The proof of Hall's converse uses a $p_1$-complement $H_1$ and then a $p_j$-complement for a third prime $p_j$, chosen after $H_1$ has been examined; and it uses that the hypothesis passes to $H_1$, which needs complements for all primes. With some complements missing, neither the descent to $H_1$ nor the choice of $p_j$ is available.

<!-- unit: kind=false-statement id=grp.solvable.false-intersection-with-subgroup-is-hall check=attacked,script -->
**False: "if $H$ is a Hall $\pi$-subgroup of $G$ and $K \le G$, then $H \cap K$ is a Hall $\pi$-subgroup of $K$."**

*Why it is tempting.* It holds when $K$ is normal ([[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]]), and the analogous statement for Sylow subgroups is just as tempting, and just as false ([[grp.sylow.false-intersection-with-subgroup-is-sylow]]).

*Witness.* $G = S_3$, $\pi = \lbrace 2 \rbrace$, $H = \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$. Then $H$ is a Hall $\lbrace 2 \rbrace$-subgroup of $G$ (order $2$, index $3$), and $H \cap K = 1$, while the Hall $\lbrace 2 \rbrace$-subgroup of $K$ is $K$ itself.

*Where the argument fails.* For $K$ normal, $HK$ is a subgroup and $[K : H \cap K] = [HK : H]$ divides $[G:H]$. For $K$ not normal, $HK$ need not be a subgroup ($\langle (1\,2) \rangle \langle (1\,3) \rangle$ has $4$ elements), and the count breaks. What survives in a solvable group is that *some conjugate* of $H$ meets $K$ in a Hall $\pi$-subgroup of $K$ (Exercise 3 (d)).

<!-- unit: kind=false-statement id=grp.solvable.false-hall-frattini-without-solvability check=attacked,script -->
**False: "if $N$ is a normal subgroup of a finite group $G$ and $H$ is a Hall $\pi$-subgroup of $N$, then $G = N\,N_G(H)$."**

*Why it is tempting.* For $\pi = \lbrace p \rbrace$ this is the Frattini argument, true for every $N$ ([[grp.sylow.frattini-argument]]); for solvable $N$ it is [[grp.solvable.hall-frattini-argument]].

*Witness.* Let $N = GL_3(\mathbb{F}_2)$ and let $\tau$ be the map $A \mapsto (A^{T})^{-1}$, the inverse of the transpose. It is an automorphism of $N$, since $((AB)^T)^{-1} = (B^TA^T)^{-1} = (A^T)^{-1}(B^T)^{-1}$, and $\tau^2$ is the identity. Let $G = N \rtimes \langle \tau \rangle$, the set of pairs $(A, \varepsilon)$ with $A \in N$ and $\varepsilon \in \lbrace 0, 1 \rbrace$, with $(A, \varepsilon)(B, \delta) = (A\,\tau^\varepsilon(B), \varepsilon + \delta)$; it has order $336$, and $N$ (the pairs with $\varepsilon = 0$) is normal of index $2$. Let $H = \lbrace (A, 0) : Ae_1 = e_1 \rbrace$, the stabiliser of $e_1$, a Hall $\lbrace 2, 3 \rbrace$-subgroup of $N$.

Write $t = (I, 1)$. Then $t(A, 0)t^{-1} = (\tau(A), 0)$, so $tHt^{-1} = \lbrace (\tau(A), 0) : Ae_1 = e_1 \rbrace$. For $Y = \tau(A)$ we have $A = \tau(Y)$, and $\tau(Y)e_1 = e_1$ says $(Y^T)^{-1}e_1 = e_1$, that is $Y^Te_1 = e_1$, that is, the first row of $Y$ is $(1, 0, 0)$. Such a $Y$ preserves the plane $W = \lbrace w : w_1 = 0 \rbrace$ (the first coordinate of $Yw$ is $w_1$). So $tHt^{-1}$ lies in the stabiliser of the plane $W$, and as both have order $24$, it is that stabiliser. Every element of $G$ outside $N$ is $(A, 0)\,t$, and conjugation by it carries $H$ to the conjugate by $A$ of a plane stabiliser, again a plane stabiliser, which is not $H$ ([[grp.solvable.false-hall-subgroups-conjugate-in-every-group]]). So no element outside $N$ normalises $H$. Inside $N$, the normaliser of $H$ is $H$: it lies between $H$ and $N$, the only subgroups of $N$ of order divisible by $24$ are of order $24$ or $168$, and $H$ is not normal in the simple group $N$. So $N_G(H) = H$ and $N\,N_G(H) = N \ne G$.

*Where the argument fails.* The proof corrects $g$ by an element of $N$ that conjugates $gHg^{-1}$ back to $H$; this needs $gHg^{-1}$ to be conjugate to $H$ inside $N$. Here $tHt^{-1}$ is a Hall $\lbrace 2, 3 \rbrace$-subgroup of $N$ in the other conjugacy class, and no element of $N$ brings it back.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For every set of primes $\pi$, list the Hall $\pi$-subgroups of $S_4$ and say how many there are. Which of the subgroups of $S_4$ of orders $4$, $6$ and $12$ are Hall subgroups?

<details>
<summary>Solution</summary>

**Answer.** Only $\pi \cap \lbrace 2, 3 \rbrace$ matters. For $\emptyset$: the trivial subgroup (one). For $\lbrace 2 \rbrace$: the three Sylow $2$-subgroups, of order $8$. For $\lbrace 3 \rbrace$: the four subgroups of order $3$. For $\lbrace 2, 3 \rbrace$: $S_4$ (one). No subgroup of order $4$, $6$ or $12$ is a Hall subgroup.

$|S_4| = 24 = 2^3 \cdot 3$. By the order criterion ([[grp.solvable.p-complement]]) a Hall $\pi$-subgroup has order $24_\pi$, which is $1$, $8$, $3$ or $24$ according as $\pi \cap \lbrace 2, 3 \rbrace$ is $\emptyset$, $\lbrace 2 \rbrace$, $\lbrace 3 \rbrace$ or $\lbrace 2, 3 \rbrace$. So the Hall subgroups are $1$, the Sylow subgroups and $S_4$. There are three Sylow $2$-subgroups, each a copy of $D_4$ ([[grp.zoo.s4-sylow-subgroups]]), and four Sylow $3$-subgroups (the eight $3$-cycles fall into four pairs $\lbrace x, x^{-1} \rbrace$); each family is one conjugacy class, by Sylow's theorem. A subgroup of order $4$, $6$ or $12$ has index $6$, $4$ or $2$, and in each case order and index share the prime $2$.

The same reasoning applies to any finite group whose order has only two prime divisors $p$ and $q$: the possible $\pi$-parts of $p^aq^b$ are $1$, $p^a$, $q^b$ and $p^aq^b$, so its Hall subgroups are $1$, its Sylow subgroups and the group. Hall subgroups that are neither appear only when the order has at least three prime divisors, as in the pair of this lesson.

**Techniques.** None from the registry. The solution reads the Hall subgroups off the prime factorisation of the order and the known Sylow subgroups of $S_4$.

**Where else.** [[grp.zoo.s4-subgroups]]; [[grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For each subset $\pi$ of $\lbrace 2, 3, 5 \rbrace$, give the number of Hall $\pi$-subgroups of $D_{15}$ (order $30$), of $A_4 \times C_5$ (order $60$) and of $A_5$ (order $60$). In the groups where the Hall subgroups of each order are conjugate, check that their number divides their index.

<details>
<summary>Solution</summary>

**Answer.**

| $\pi$ | order in $D_{15}$ | number in $D_{15}$ | order in $A_4 \times C_5$ and $A_5$ | number in $A_4 \times C_5$ | number in $A_5$ |
|---|---|---|---|---|---|
| $\emptyset$ | 1 | 1 | 1 | 1 | 1 |
| $\lbrace 2 \rbrace$ | 2 | 15 | 4 | 1 | 5 |
| $\lbrace 3 \rbrace$ | 3 | 1 | 3 | 4 | 10 |
| $\lbrace 5 \rbrace$ | 5 | 1 | 5 | 1 | 6 |
| $\lbrace 2, 3 \rbrace$ | 6 | 5 | 12 | 1 | 5 |
| $\lbrace 2, 5 \rbrace$ | 10 | 3 | 20 | 1 | 0 |
| $\lbrace 3, 5 \rbrace$ | 15 | 1 | 15 | 4 | 0 |
| $\lbrace 2, 3, 5 \rbrace$ | 30 | 1 | 60 | 1 | 1 |

*$D_{15}$.* The rows for orders $6$, $10$ and $15$ are in the pair. The elements of order $2$ are the fifteen reflections, so there are fifteen subgroups of order $2$. The elements of orders $3$ and $5$ are rotations, and the cyclic group $\langle r \rangle$ has one subgroup of each order dividing $15$.

*$A_4 \times C_5$.* Orders $12$, $15$ and $20$ are in the pair. An element $(a, c^k)$ has order dividing $4$ exactly when $k = 0$ and $a \in V_4$, so $V_4 \times 1$ is the only subgroup of order $4$. Elements of order $3$ are $(a, e)$ with $a$ a $3$-cycle: four subgroups. Elements of order $5$ are $(e, c^k)$: one subgroup.

*$A_5$.* From [[grp.solvable.eg-hall-subgroups-of-a5]].

*Divisibility.* In $D_{15}$ and $A_4 \times C_5$ the Hall subgroups of each order are conjugate (Hall's theorem, or the pair directly). The number of conjugates of $H$ is $[G : N_G(H)]$ (orbit–stabiliser for the conjugation action), and since $H \le N_G(H)$ this divides $[G:H]$. The table agrees: in $D_{15}$, $15 \mid 15$, $5 \mid 5$, $3 \mid 3$, and the others are $1$; in $A_4 \times C_5$, $4 \mid 20$ for $\lbrace 3 \rbrace$, $4 \mid 4$ for $\lbrace 3, 5 \rbrace$. In $A_5$ the Hall subgroups that exist are also conjugate ($5 \mid 15$, $10 \mid 20$, $6 \mid 12$, $5 \mid 5$), but two rows are $0$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: the number of subgroups in one conjugacy class is the index of the normaliser.

**Where else.** [[grp.solvable.eg-hall-subgroups-of-affine-group-of-order-42]]; [[x.grp.solvable.hall-theorems.08]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $G$ be a finite group and $\pi$, $\sigma$ sets of primes. True or false?

(a) If $H$ is a Hall $\pi$-subgroup of $G$ and $K \le G$, then $H \cap K$ is a Hall $\pi$-subgroup of $K$.
(b) If $H$ is a Hall $\pi$-subgroup of $G$ and $H \le K \le G$, then $H$ is a Hall $\pi$-subgroup of $K$.
(c) If $K$ is a Hall $\sigma$-subgroup of $G$ and $H$ is a Hall $\pi$-subgroup of $K$, then $H$ is a Hall subgroup of $G$.
(d) If $G$ is solvable, $H$ is a Hall $\pi$-subgroup of $G$ and $K \le G$, then $gHg^{-1} \cap K$ is a Hall $\pi$-subgroup of $K$ for some $g \in G$.
(e) In a finite solvable group, any two subgroups of the same order are conjugate.
(f) Every Hall subgroup of a finite group is trivial, a Sylow subgroup, or the whole group.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) True. (e) False. (f) False.

(a) $G = S_3$, $H = \langle (1\,2) \rangle$, $K = \langle (1\,3) \rangle$, $\pi = \lbrace 2 \rbrace$: $H \cap K = 1$, while $K$ is its own Hall $\lbrace 2 \rbrace$-subgroup ([[grp.solvable.false-intersection-with-subgroup-is-hall]]).

(b) $|H|$ is a $\pi$-number, and $[G:H] = [G:K][K:H]$ ([[grp.cosets.index-multiplicative]]), so $[K:H]$ divides the $\pi'$-number $[G:H]$ and is a $\pi'$-number.

(c) $H$ is a Hall $(\pi \cap \sigma)$-subgroup of $G$. Its order divides $|K|$, a $\sigma$-number, and is a $\pi$-number, so it is a $(\pi \cap \sigma)$-number. And $[G:H] = [G:K][K:H]$; a prime of $\pi \cap \sigma$ divides neither $[G:K]$ (a $\sigma'$-number) nor $[K:H]$ (a $\pi'$-number), so $[G:H]$ is a $(\pi \cap \sigma)'$-number.

(d) $K$ is solvable ([[grp.solvable.closure-properties]]), so it has a Hall $\pi$-subgroup $H_K$ ([[grp.solvable.hall-existence]]). $H_K$ is a $\pi$-subgroup of $G$, so it lies in some conjugate $gHg^{-1}$ ([[grp.solvable.hall-containment]]). Then $H_K \le gHg^{-1} \cap K$, a $\pi$-subgroup of $K$, of order at most $|K|_\pi = |H_K|$; so $gHg^{-1} \cap K = H_K$.

(e) In $S_4$, the subgroups $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $\langle (1\,2), (3\,4) \rangle = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ both have order $4$. $V_4$ is normal, so its only conjugate is itself, and the other is a different subgroup. The statement is true for subgroups whose order is coprime to their index: those are Hall subgroups.

(f) $D_{15}$ has Hall subgroups of orders $6$, $10$ and $15$ (the pair), none of which is trivial, a Sylow subgroup or the whole group.

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses in (a) and (e); [[tech.carry-over-by-analogy]] for (d), which is the statement for Sylow subgroups that some conjugate of $P$ meets a subgroup in one of its Sylow subgroups, carried over to Hall subgroups.

**Where else.** [[grp.sylow.false-intersection-with-subgroup-is-sylow]]; [[grp.sylow.sylow-of-subgroup]]; [[tech.follow-a-sylow-into-subgroup-or-quotient]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.04 form=prove marking=judged level=1 check=attacked -->
**Exercise 4.** Let $G$ be a finite group and $\pi$ a set of primes.

(a) If $H$ is a Hall $\pi$-subgroup and $K$ a Hall $\pi'$-subgroup of $G$, show that $H \cap K = 1$ and $G = HK = KH$.
(b) Let $N$ be a normal Hall subgroup of $G$ and $\sigma$ the set of primes dividing $|N|$. Show that the complements of $N$ in $G$ are exactly the Hall $\sigma'$-subgroups of $G$.
(c) Deduce that in a finite solvable group the complements of a normal Hall subgroup exist and are all conjugate.

<details>
<summary>Solution</summary>

Let $n = |G|$.

(a) $|H \cap K|$ divides $|H|$, a $\pi$-number, and $|K|$, a $\pi'$-number; these are coprime, so $H \cap K = 1$ (Lagrange). By the product formula $|HK| = |H||K| = n_\pi n_{\pi'} = n$, so the set $HK$ is all of $G$; the same count gives $KH = G$.

(b) $N$ is a Hall $\sigma$-subgroup: $|N|$ is a $\sigma$-number by the choice of $\sigma$, and $[G:N]$ is coprime to $|N|$, so it is a $\sigma'$-number. By the order criterion $|N| = n_\sigma$. If $K$ is a complement of $N$, then $|K| = |G|/|N| = n_{\sigma'}$ (from $NK = G$ and $N \cap K = 1$, by the product formula), so $K$ is a Hall $\sigma'$-subgroup. Conversely, if $K$ is a Hall $\sigma'$-subgroup, then by (a) applied to $N$ and $K$, $N \cap K = 1$ and $NK = G$: $K$ is a complement.

(c) If $G$ is solvable, Hall's theorem ([[grp.solvable.hall-existence]]) gives a Hall $\sigma'$-subgroup and shows that any two are conjugate; by (b) these are the complements of $N$. This is the Schur–Zassenhaus theorem with its conjugacy part ([[grp.solvable.schur-zassenhaus-conjugacy]]) in the special case where all of $G$ is solvable.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]]: the order of $H \cap K$ divides two coprime numbers.

**Where else.** [[grp.solvable.schur-zassenhaus]]; [[grp.cosets.coprime-indices]], the same statement with indices in place of orders.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.05 form=fill-step marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be a finite group of order $n$, let $p \ne q$ be primes dividing $n$, and let $H_p$ be a $p$-complement and $H_q$ a $q$-complement of $G$. The following proof that $H_p \cap H_q$ is a Hall subgroup has one step missing. Supply it.

1. $[G : H_p] = n_p$ and $[G : H_q] = n_q$.
2. $[G : H_p \cap H_q] = [G : H_p] \cdot [H_p : H_p \cap H_q]$, so $n_p$ divides $[G : H_p \cap H_q]$; in the same way $n_q$ divides it.
3. Since $n_p$ and $n_q$ are coprime, $n_pn_q$ divides $[G : H_p \cap H_q]$.
4. (missing)
5. Hence $[G : H_p \cap H_q] = n_pn_q$, so $|H_p \cap H_q| = n/(n_pn_q)$, which is the $\pi$-part of $n$ for $\pi$ the set of all primes other than $p$ and $q$: $H_p \cap H_q$ is a Hall $\pi$-subgroup.

<details>
<summary>Solution</summary>

**Missing step.** $[G : H_p \cap H_q] \le n_pn_q$.

*Proof of the step.* Write $D = H_p \cap H_q$ and send the coset $xD$ to the pair $(xH_p, xH_q)$. This is well defined: if $xD = yD$ then $x^{-1}y \in D$, so $x^{-1}y \in H_p$ and $x^{-1}y \in H_q$, and $xH_p = yH_p$, $xH_q = yH_q$. It is injective: if $xH_p = yH_p$ and $xH_q = yH_q$, then $x^{-1}y$ lies in $H_p$ and in $H_q$, so in $D$, and $xD = yD$. So the number of cosets of $D$ is at most the number of pairs, $[G:H_p][G:H_q] = n_pn_q$.

With step 3 this gives equality. The step uses nothing about $p$-complements; it is the bound of [[grp.cosets.poincare]], and steps 2–4 together are the theorem on coprime indices ([[grp.cosets.coprime-indices]]).

**Techniques.** [[tech.bound-the-index-of-an-intersection]].

**Where else.** [[grp.solvable.hall-subgroups-from-p-complements.proof-coprime-indices-multiply]]; [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]], Step 3; [[grp.cosets.poincare]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Let $N$ be a solvable normal subgroup of a finite group $G$, $\pi$ a set of primes and $H$ a Hall $\pi$-subgroup of $N$. The lines below, shuffled, prove that $G = N\,N_G(H)$. Two of them do not belong. Put the others in order.

(A) Then $x^{-1}g$ normalises $H$, that is, $x^{-1}g \in N_G(H)$.
(B) Hence $gHg^{-1} = H$, so $H$ is normal in $G$.
(C) Since $N$ is normal in $G$, $gHg^{-1} \le gNg^{-1} = N$.
(D) So $g = x \cdot x^{-1}g \in N\,N_G(H)$; as $g$ was arbitrary, $G = N\,N_G(H)$.
(E) Let $g \in G$.
(F) Since $N$ is solvable, there is $x \in N$ with $gHg^{-1} = xHx^{-1}$.
(G) Since $G$ is solvable, any two Hall $\pi$-subgroups of $G$ are conjugate in $G$.
(H) $gHg^{-1}$ has order $|H| = |N|_\pi$, so it is a Hall $\pi$-subgroup of $N$.

<details>
<summary>Solution</summary>

**Answer.** E, C, H, F, A, D. Lines B and G do not belong.

E fixes an arbitrary element. C and H show that $gHg^{-1}$ is again a Hall $\pi$-subgroup of $N$; H needs C, since a Hall $\pi$-subgroup of $N$ must lie in $N$. F applies the conjugacy part of Hall's theorem inside the solvable group $N$ ([[grp.solvable.hall-existence]]). A and D finish: $(x^{-1}g)H(x^{-1}g)^{-1} = x^{-1}(gHg^{-1})x = H$.

Line G is wrong twice over: $G$ is not assumed solvable, and Hall subgroups of $G$ are not what is at stake, only those of $N$. Line B is false in general: in $S_4$ with $N = A_4$ and $\pi = \lbrace 3 \rbrace$, a subgroup of order $3$ is a Hall $\pi$-subgroup of $N$ and is not normal in $S_4$. The argument shows only that each $g$ normalises $H$ after it has been corrected by an element of $N$.

**Techniques.** [[tech.frattini-argument]].

**Where else.** [[grp.sylow.frattini-argument]]; [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]]; [[x.grp.solvable.hall-theorems.15]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Count the Sylow systems of $S_4$, of $A_4$ and of $D_{15}$. For one Sylow system of each group, find the subgroup of elements that normalise every member of the system, and compare its index with your count.

<details>
<summary>Solution</summary>

**Answer.** $S_4$: $12$ Sylow systems, and the elements normalising every member of one system form a subgroup of order $2$, of index $12$. $A_4$: $4$, with a subgroup of order $3$, of index $4$. $D_{15}$: $15$, with a subgroup of order $2$, of index $15$.

*$S_4$.* The primes are $2$ and $3$. Take any Sylow $2$-subgroup $S_2$ (order $8$) and any Sylow $3$-subgroup $S_3$ (order $3$). They meet only in $e$ (coprime orders), so $|S_2S_3| = 24$ and $S_2S_3 = S_4 = S_3S_2$: every pair permutes. So the Sylow systems are all the pairs: $3 \cdot 4 = 12$. For the system with $S_3 = \langle (1\,2\,3) \rangle$ and $S_2$ the Sylow $2$-subgroup containing $(1\,2)$, namely $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace$: $N(S_2) = S_2$ (there are three Sylow $2$-subgroups, so $|N(S_2)| = 24/3$), and $N(S_3)$ is the stabiliser of the point $4$, a copy of $S_3$ (there are four Sylow $3$-subgroups, so $|N(S_3)| = 6$, and the stabiliser of $4$ normalises $\langle (1\,2\,3) \rangle$). Their intersection is $\lbrace e, (1\,2) \rbrace$: the only elements of $S_2$ fixing $4$.

*$A_4$.* The Sylow $2$-subgroup is $V_4$, which is normal; with any of the four Sylow $3$-subgroups it permutes, so there are $4$ systems. For $(V_4, S_3)$: $N(V_4) = A_4$ and $N_{A_4}(S_3) = S_3$ (four Sylow $3$-subgroups, so the normaliser has order $3$); the intersection is $S_3$, of index $4$.

*$D_{15}$.* From [[grp.solvable.eg-sylow-system-of-d15]]: $15$ systems, and the subgroup is $\lbrace e, s \rbrace$, of index $15$.

In each case the count equals the index. This is what [[grp.solvable.sylow-systems-exist]] (c) predicts: $G$ acts transitively by conjugation on its Sylow systems, the stabiliser of a system is the subgroup of elements normalising each member, and the number of systems is its index (orbit–stabiliser).

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: conjugation acts on families of subgroups, with the intersection of the normalisers as stabiliser.

**Where else.** [[grp.solvable.eg-sylow-system-of-d15]]; [[grp.actions.orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** For each $k \in \lbrace 1, 3, 5, 15 \rbrace$, find a group of order $30$ with exactly $k$ subgroups of order $10$, or prove that none exists.

<details>
<summary>Solution</summary>

**Answer.** $k = 1$: the cyclic group $C_{30}$ (also $C_3 \times D_5$). $k = 3$: $D_{15}$ (also $C_5 \times S_3$). $k = 5$ and $k = 15$: no such group.

Let $G$ have order $30 = 2 \cdot 3 \cdot 5$. A subgroup of order $10$ has index $3$, coprime to $10$: it is a Hall $\lbrace 2, 5 \rbrace$-subgroup. Every group of order less than $60$ is solvable ([[grp.solvable.order-below-60-solvable]]), so by Hall's theorem the subgroups of order $10$ exist and form one conjugacy class. If $H$ is one of them, the class has $[G : N_G(H)]$ members (orbit–stabiliser for the action by conjugation), and $[G:H] = [G:N_G(H)][N_G(H):H]$, so the number divides $[G:H] = 3$. So $k \in \lbrace 1, 3 \rbrace$.

*$k = 1$.* A cyclic group has exactly one subgroup of each order dividing its order; so $C_{30}$ has one subgroup of order $10$.

*$k = 3$.* The pair of this lesson shows that $D_{15}$ has exactly three: $\langle r^3, r^i s \rangle$ for $i = 0, 1, 2$.

The script also finds $1$ for $C_3 \times D_5$ and $3$ for $C_5 \times S_3$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of $H$ is the index of its normaliser, so it divides the index of $H$.

**Where else.** [[grp.sylow.counting]], where the same divisibility bounds the number of Sylow subgroups; [[x.grp.solvable.hall-theorems.02]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.09 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 9.** Let $G$ be a group of order $60$ that is not isomorphic to $A_5$. Show that $G$ has an element of order $15$ and a subgroup of order $20$. Show that $A_5$ has neither.

<details>
<summary>Solution</summary>

A non-solvable group of order at most $60$ is isomorphic to $A_5$ ([[grp.solvable.smallest-nonsolvable-group]]); so $G$ is solvable. By Hall's theorem ([[grp.solvable.hall-existence]]) it has a Hall $\lbrace 3, 5 \rbrace$-subgroup $K$, of order $60_{\lbrace 3, 5 \rbrace} = 15$, and a Hall $\lbrace 2, 5 \rbrace$-subgroup, of order $20$.

$K$ is cyclic. The number of its Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$, so it is $1$; the number of its Sylow $3$-subgroups divides $5$ and is $1$ modulo $3$, so it is $1$ ([[grp.sylow.counting]]). So $K$ has a normal subgroup $\langle x \rangle$ of order $3$ and a normal subgroup $\langle y \rangle$ of order $5$, meeting only in $e$. The commutator $xyx^{-1}y^{-1}$ lies in both (it is $x \cdot (yx^{-1}y^{-1})$ and $(xyx^{-1}) \cdot y^{-1}$), so it is $e$, and $x$ and $y$ commute. Then $(xy)^k = x^ky^k$ is $e$ only when $3 \mid k$ and $5 \mid k$ (as $x^k = y^{-k}$ lies in $\langle x \rangle \cap \langle y \rangle = 1$), so $xy$ has order $15$. This is the case $3 \nmid 5 - 1$ of [[grp.sylow.order-pq]].

$A_5$ has elements of orders $1, 2, 3, 5$ only, so none of order $15$, and it has no subgroup of order $20$ ([[grp.solvable.eg-hall-subgroups-of-a5]]).

**Techniques.** None from the registry. The solution applies the classification of the smallest non-solvable group, then Hall's theorem, then the standard argument for a group of order $pq$.

**Where else.** [[grp.solvable.eg-hall-subgroups-of-a5]]; [[grp.solvable.false-hall-subgroups-exist-in-every-group]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $G = GL_3(\mathbb{F}_2)$, of order $168 = 2^3 \cdot 3 \cdot 7$, a simple group. For each of $p = 2, 3, 7$, decide whether $G$ has a $p$-complement, and if so how many and in how many conjugacy classes. You may use that $G$ has eight subgroups of order $7$.

<details>
<summary>Solution</summary>

**Answer.** $p = 2$: eight $2$-complements (order $21$), one class. $p = 3$: none (order $56$). $p = 7$: fourteen $7$-complements (order $24$), in two classes of seven.

*$p = 2$, order $21$.* Let $P$ be a subgroup of order $7$. There are eight, all conjugate (Sylow), so $|N_G(P)| = 168/8 = 21$, and $N_G(P)$ is a $2$-complement. Conversely, let $K$ have order $21$. The number of Sylow $7$-subgroups of $K$ divides $3$ and is $1$ modulo $7$, so it is $1$: $K$ has a normal subgroup $P$ of order $7$, so $K \le N_G(P)$, and equal orders give $K = N_G(P)$. So the $2$-complements are the eight normalisers $N_G(P)$; they are conjugate because the $P$ are.

*$p = 3$, order $56$.* Suppose $K$ has order $56$, index $3$. Then $G$ acts on the three cosets of $K$ by left multiplication, which gives a homomorphism $G \to S_3$. Its kernel is a normal subgroup of $G$ contained in $K$ (it fixes the coset $K$), so it is not $G$; since $G$ is simple the kernel is $1$, and $G$ embeds in $S_3$, impossible as $168 > 6$. So there is no $3$-complement.

*$p = 7$, order $24$.* These are the Hall $\lbrace 2, 3 \rbrace$-subgroups: the seven stabilisers of non-zero vectors and the seven stabilisers of planes, two conjugacy classes ([[grp.solvable.false-hall-subgroups-conjugate-in-every-group]]); the script checks that there are no others.

So $G$ has $p$-complements for two of its three primes, and is not solvable; Hall's converse ([[grp.solvable.hall-converse]]) needs all of them ([[grp.solvable.false-one-p-complement-implies-solvable]]).

**Techniques.** [[tech.compare-the-order-with-n-factorial]] for $p = 3$; [[tech.narrow-the-sylow-count]] for $p = 2$, where the count of Sylow $7$-subgroups inside a group of order $21$ is forced to be $1$.

**Where else.** [[grp.sylow.simple-168-first-facts]]; [[grp.actions.n-factorial]]; [[grp.solvable.eg-hall-subgroups-of-a5]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.11 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 11.** Find the wrong step in this proof, and give the smallest example you can that shows the step is wrong.

*Claim.* In a finite solvable group $G$, any two Hall $\pi$-subgroups are conjugate.

*Proof.* Induct on $|G|$; the case $|G| = 1$ is clear. Let $M$ be a minimal normal subgroup of $G$, an elementary abelian $p$-group, and let $H$, $K$ be Hall $\pi$-subgroups of $G$.

1. If $p \in \pi$, then $M \le H$ and $M \le K$; $H/M$ and $K/M$ are Hall $\pi$-subgroups of $G/M$, conjugate by induction, so $H$ and $K$ are conjugate.
2. If $p \notin \pi$, then $H \cap M = K \cap M = 1$, and $HM/M$ and $KM/M$ are Hall $\pi$-subgroups of $G/M$.
3. By induction there is $g \in G$ with $g(HM)g^{-1} = KM$, that is, $(gHg^{-1})M = KM$.
4. The subgroups $gHg^{-1}$ and $K$ meet $M$ only in $e$ and have the same product with $M$; so $gHg^{-1} = K$. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** Step 4. Two subgroups that meet $M$ only in $e$ and have the same product with $M$ are two complements of $M$ in that product, and complements need not be equal.

*Example.* $G = S_3$, $\pi = \lbrace 2 \rbrace$, $M = A_3 = \langle (1\,2\,3) \rangle$, the only minimal normal subgroup, with $p = 3 \notin \pi$. Take $H = \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$. Then $HM = KM = S_3$ and $H \cap M = K \cap M = 1$, so with $g = e$ the hypotheses of step 4 hold, but $H \ne K$. (They are conjugate, as the claim says; the step is wrong, not the claim.) It is a smallest example: in a group of order less than $6$, which is abelian, every subgroup is normal and Hall subgroups of one order are equal.

*Repair.* Put $J = KM$. If $J \ne G$, then $gHg^{-1}$ and $K$ are Hall $\pi$-subgroups of the smaller solvable group $J$, and induction conjugates them. If $J = G$, then $M$ is an abelian normal Hall subgroup of $G$ and both are complements of it; the Schur–Zassenhaus theorem conjugates them ([[grp.solvable.schur-zassenhaus-abelian-case]]). This is Cases 2c and 2d of [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus]].

**Techniques.** [[tech.lift-from-a-quotient]]: the flaw is to treat lifting as if it determined a subgroup not containing the kernel; the correspondence theorem determines only subgroups that contain $M$. [[tech.search-the-small-groups-first]] finds the example.

**Where else.** [[grp.solvable.false-complements-conjugate-without-coprimality]]; [[grp.solvable.pair-complements-in-d5-and-a4]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.12 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 12.** Find the wrong step in this proof.

*Claim.* A finite group with a $p$-complement for every prime $p$ is solvable.

*Proof.* Let $G$ be a counterexample of least order.

1. $p$-complements pass to normal subgroups and to quotients, so a non-trivial proper normal subgroup $N$ would make $N$ and $G/N$ solvable, and $G$ with them. Hence $G$ is a non-abelian simple group.
2. A group of order $p^aq^b$ with $p \ne q$ primes and $a, b \ge 1$ has a normal Sylow subgroup, so it is not a non-abelian simple group. Hence $|G|$ has at least three prime divisors.
3. Let $p_1, \dots, p_r$ be these primes and $H_i$ a $p_i$-complement. $H_1$ inherits $p$-complements, so it is solvable; a minimal normal subgroup $N$ of $H_1$ is a $p_i$-group with $i \ne 1$; for a third index $j$, $N \le H_j$ and $G = H_jH_1$, so every conjugate of $N$ lies in $H_j$, and they generate a proper non-trivial normal subgroup of $G$, a contradiction. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** Step 2. The lemma it quotes is false: $S_4$ has order $2^3 \cdot 3$, and it has three Sylow $2$-subgroups and four Sylow $3$-subgroups, so neither is normal ([[grp.sylow.normal-iff-unique]]).

The conclusion of step 2, that no non-abelian simple group has order $p^aq^b$, is true, but it is Burnside's theorem ([[grp.solvable.burnside-paqb]]), whose proof is far deeper. A group of order $p^aq^b$ need not have a normal Sylow subgroup; what is true is that it is solvable, so it has *some* non-trivial normal subgroup of prime power order (its smallest non-trivial normal subgroup). Steps 1 and 3 are correct, as in [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]].

**Techniques.** [[tech.search-the-small-groups-first]]: $S_3$ and $A_4$ satisfy the false lemma, and $S_4$ is the next group to try; [[tech.narrow-the-sylow-count]] gives its Sylow numbers.

**Where else.** [[grp.sylow.false-not-simple-means-normal-sylow]]; [[x.grp.solvable.hall-theorems.13]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Assume Hall's converse: a finite group with a $p$-complement for every prime $p$ is solvable. Deduce that every group of order $p^aq^b$, for primes $p$ and $q$ and integers $a, b \ge 0$, is solvable. What does this say about any proof of Hall's converse?

<details>
<summary>Solution</summary>

Let $|G| = p^aq^b$; if $p = q$ the group is a $p$-group and solvable ([[grp.solvable.p-groups-solvable]]), so let $p \ne q$. Check the hypothesis prime by prime, using the order criterion ([[grp.solvable.p-complement]]): a $p$-complement is a subgroup of order $|G|/|G|_p$.

- For the prime $p$: a Sylow $q$-subgroup has order $q^b = |G|/p^a$, so it is a $p$-complement ([[grp.sylow.existence]]).
- For the prime $q$: a Sylow $p$-subgroup, of order $p^a$, is a $q$-complement.
- For any other prime $r$: $r$ does not divide $|G|$, and $G$ is its own $r$-complement.

So $G$ satisfies the hypothesis of Hall's converse and is solvable.

So every proof of Hall's converse contains a proof of Burnside's $p^aq^b$ theorem ([[grp.solvable.burnside-paqb]]). The proof in this lesson cites Burnside's theorem exactly once, to rule out simple groups whose order has two prime divisors; that citation cannot be replaced by an elementary argument unless Burnside's theorem itself has one. Hall's converse and Burnside's theorem are equivalent, given the elementary part of the proof.

**Techniques.** None from the registry. The solution checks the hypothesis of a theorem on a family of groups, finding the required subgroups among the Sylow subgroups.

**Where else.** [[grp.solvable.hall-converse]]; [[x.grp.solvable.hall-theorems.12]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $H$ be a Hall subgroup of a finite group $G$ (no solvability is assumed). Show that $N_G(N_G(H)) = N_G(H)$.

<details>
<summary>Solution</summary>

Put $K = N_G(H)$. Always $K \le N_G(K)$; we show the reverse. Let $g \in N_G(K)$. Then $gHg^{-1} \le gKg^{-1} = K$.

$H$ is normal in $K$, by the definition of the normaliser, and $|H|$ is coprime to $[K:H]$, because $[K:H]$ divides $[G:H] = [G:K][K:H]$ and $|H|$ is coprime to $[G:H]$. Consider the image of $gHg^{-1}$ in $K/H$: by the product formula it has order $|gHg^{-1}H|/|H| = |gHg^{-1}|/|gHg^{-1} \cap H|$, a divisor of $|gHg^{-1}| = |H|$; and it is a subgroup of $K/H$, so its order divides $[K:H]$. These two numbers are coprime, so the image is trivial, $gHg^{-1} \le H$, and since the orders are equal, $gHg^{-1} = H$. So $g \in N_G(H) = K$.

The middle paragraph is the uniqueness of a normal Hall subgroup ([[grp.solvable.normal-hall-subgroup-unique]]) applied to $H$ in $K$. For $H$ a Sylow subgroup the statement is [[grp.sylow.normaliser-self-normalising]], and the proof there is the same.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]]: the image of $gHg^{-1}$ in $K/H$ has order dividing $|H|$ and $[K:H]$. [[tech.carry-over-by-analogy]]: the statement and the proof are those for Sylow subgroups, with $p$ replaced by a set of primes.

**Where else.** [[grp.sylow.normaliser-self-normalising]]; [[grp.solvable.normal-hall-subgroup-unique]]; [[x.grp.solvable.hall-theorems.15]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite solvable group, $H$ a Hall $\pi$-subgroup of $G$, and $L$ a subgroup with $N_G(H) \le L \le G$. Show that $N_G(L) = L$.

<details>
<summary>Solution</summary>

Put $X = N_G(L)$, so $L \le X$ and $L \trianglelefteq X$. The group $L$ is solvable ([[grp.solvable.closure-properties]]), and $H \le N_G(H) \le L$ is a Hall $\pi$-subgroup of $L$ ([[x.grp.solvable.hall-theorems.03]] (b): its order is a $\pi$-number and $[L:H]$ divides $[G:H]$). By the Frattini argument for Hall subgroups ([[grp.solvable.hall-frattini-argument]]) applied in $X$ to the solvable normal subgroup $L$, $X = L\, N_X(H)$. But $N_X(H) \le N_G(H) \le L$, so $X = L$.

The case $L = N_G(H)$ is Exercise 14, which needs no solvability. For other $L$ the Frattini argument needs the Hall $\pi$-subgroups of $L$ to be conjugate in $L$, which is where solvability enters. The statement and the proof are those for Sylow subgroups ([[grp.sylow.normaliser-self-normalising]]), where conjugacy is free.

**Techniques.** [[tech.frattini-argument]]; [[tech.carry-over-by-analogy]], from the Sylow case.

**Where else.** [[grp.sylow.normaliser-self-normalising]]; [[x.grp.solvable.hall-theorems.06]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $n \ge 3$ and let $D_n$ be the dihedral group of order $2n$, with rotations $R = \langle r \rangle$ and reflections $r^ks$.

(a) For several odd $n$ with at least two prime divisors (say $n = 15, 21, 45$), count the Hall $\pi$-subgroups of $D_n$ for every set $\pi$ of primes.
(b) Guess a formula for the number in terms of $n$ and $\pi$, and prove it.
(c) Does your formula survive for even $n$? What does it say about the normalisers of the Hall subgroups?

<details>
<summary>Solution</summary>

**(a)** For $n = 15$ the counts are in Exercise 2: for $\pi \cap \lbrace 2, 3, 5 \rbrace = \lbrace 2 \rbrace, \lbrace 2, 3 \rbrace, \lbrace 2, 5 \rbrace, \lbrace 2, 3, 5 \rbrace$ they are $15, 5, 3, 1$, and when $2 \notin \pi$ they are all $1$. For $n = 21$ ($= 3 \cdot 7$): $21, 7, 3, 1$ for $\lbrace 2 \rbrace, \lbrace 2, 3 \rbrace, \lbrace 2, 7 \rbrace, \lbrace 2, 3, 7 \rbrace$, and $1$ when $2 \notin \pi$. For $n = 45$ ($= 3^2 \cdot 5$): $45, 5, 9, 1$ for $\lbrace 2 \rbrace, \lbrace 2, 3 \rbrace, \lbrace 2, 5 \rbrace, \lbrace 2, 3, 5 \rbrace$, and $1$ when $2 \notin \pi$.

**(b)** *Guess.* The number of Hall $\pi$-subgroups of $D_n$ is $n_{\pi'}$ if $2 \in \pi$, and $1$ if $2 \notin \pi$. In the table the count is the part of $n$ made of primes outside $\pi$.

*Proof.* Let $H$ be a Hall $\pi$-subgroup of $D_n$.

If $2 \notin \pi$, then $|H| = (2n)_\pi = n_\pi$ is odd, so $H$ has no element of order $2$, so no reflection (each $r^ks$ has order $2$, as $(r^ks)^2 = r^k r^{-k} = e$). So $H \le R$, and $R$, being cyclic, has exactly one subgroup of each order dividing $n$: $H$ is unique.

If $2 \in \pi$, then $|H| = (2n)_\pi = 2n_\pi$, since the power of $2$ in $2n$ is twice that in $n$. The subgroup $H \cap R$ is the kernel of the map $H \to D_n/R$, a group of order $2$, so it has index $1$ or $2$ in $H$; index $1$ would make $2n_\pi$ divide $n$, which fails because $2n_\pi$ contains a higher power of $2$ than $n$. So $|H \cap R| = n_\pi$, and $H \cap R = R_\pi$, the unique subgroup of $R$ of order $n_\pi$, generated by $r^m$ with $m = n/n_\pi = n_{\pi'}$. And $H$ contains a reflection $r^is$, so $H = R_\pi \cup R_\pi\, r^is = R_\pi \cup \lbrace r^{i + jm}s : 0 \le j < n_\pi \rbrace$. Conversely, for every $i$ this set is a subgroup of order $2n_\pi$: the product of two of its reflections is $r^{i+jm}s \cdot r^{i+km}s = r^{(j-k)m} \in R_\pi$, and $R_\pi$ times a reflection of the coset, or a reflection of the coset times $R_\pi$, stays in the coset, since $r^{lm} \cdot r^{i+jm}s = r^{i+(j+l)m}s$ and $r^{i+jm}s \cdot r^{lm} = r^{i+(j-l)m}s$ (from $sr^k = r^{-k}s$). The set depends only on $i$ modulo $m$, and different residues give different reflections. So there are exactly $m = n_{\pi'}$ Hall $\pi$-subgroups.

**(c)** The proof never used that $n$ is odd: the formula holds for every $n \ge 3$ (the script checks $n = 4, 6, 8, 10, 12, 18, 20, 30$ as well as odd $n$). For example $D_6$ has $6_{\lbrace 3 \rbrace} = 3$ Sylow $2$-subgroups, and $D_4$ has $1$.

*Normalisers.* All Hall $\pi$-subgroups are conjugate (Hall's theorem; $D_n$ is solvable, with $D_n > R > 1$), so their number is $[D_n : N(H)]$. When $2 \in \pi$ this gives $|N(H)| = 2n/n_{\pi'} = 2n_\pi = |H|$: every Hall $\pi$-subgroup containing reflections is its own normaliser. When $2 \notin \pi$, $H$ is normal.

*What else a reader might find.* When $2 \in \pi$, each Hall $\pi$-subgroup is generated by the rotation $r^m$ of order $n_\pi$ and a reflection. For $n_\pi \ge 3$ it is dihedral of order $2n_\pi$; for $n_\pi = 1$ it is $C_2$, generated by one reflection (for example $\pi = \lbrace 2 \rbrace$ with $n$ odd); for $n_\pi = 2$ it is $V_4 = \lbrace e, r^{n/2}, r^is, r^{i+n/2}s \rbrace$ (for example $\pi = \lbrace 2 \rbrace$ with $n = 6$). So the Hall subgroups of a dihedral group are dihedral, cyclic, or $V_4$. The number $n_{\pi'}$ is odd, and for $\pi = \lbrace 2 \rbrace$ it is the number of Sylow $2$-subgroups, which is odd, as Sylow's theorem requires; but for larger $\pi$ the count need not be $1$ modulo any prime of $\pi$ other than $2$ (in $D_{15}$, five Hall $\lbrace 2, 3 \rbrace$-subgroups, and $5 \not\equiv 1 \pmod 3$).

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** [[grp.zoo.dn-subgroups]]; [[grp.sylow.sylow-of-dihedral]]; [[grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.17 form=order-lines marking=rule level=3 check=attacked -->
**Exercise 17.** Fix a set of primes $\pi$. For a finite solvable group $G$ of order $n$, consider the statement

$$(\star)_G \qquad G \text{ has a Hall } \pi\text{-subgroup } H \text{ such that every } \pi\text{-subgroup of } G \text{ lies in a conjugate of } H.$$

The lines below, shuffled, form a proof of $(\star)_G$ by strong induction on $n$. Two do not belong. Put the others in order. Then explain why $(\star)_G$ gives existence, conjugacy and containment of Hall $\pi$-subgroups at once.

(a) Put $J = KM$. Since $M \le J \le MH$, Dedekind's law gives $J = M(H \cap J)$; so $H \cap J$ and $K$ are complements of $M$ in $J$, and both are Hall $\pi$-subgroups of $J$.
(b) If $p \notin \pi$, then $M$ lies in every Hall $\pi$-subgroup of $G$, so $H/M$ is a Hall $\pi$-subgroup of $G/M$.
(c) Let $K$ be a $\pi$-subgroup of $G$. Its image $KM/M$ is a $\pi$-subgroup of $G/M$, so it lies in some $gLg^{-1}/M$; replacing $K$ by $g^{-1}Kg$, which does not affect the claim, we may assume $KM \le L$.
(d) If $J \ne G$, the induction hypothesis gives a Hall $\pi$-subgroup $H_J$ of $J$ such that $K$ and $H \cap J$ lie in $J$-conjugates of $H_J$; having the order of $H_J$, they are $J$-conjugates of $H_J$, so $K$ is conjugate to $H \cap J \le H$.
(e) If $n = 1$, take $H = 1$. Otherwise let $M$ be a minimal normal subgroup of $G$, elementary abelian of order $p^m$.
(f) Otherwise $p \notin \pi$. If moreover $L \ne G$: by the induction hypothesis $L$ has a Hall $\pi$-subgroup $H$ such that every $\pi$-subgroup of $L$ lies in an $L$-conjugate of $H$; $H$ has order $|L|_\pi = n_\pi$, and $K \le L$.
(g) Since $KM = HM$, we get $K = H$.
(h) If $p \in \pi$: $|L| = n_\pi$, so $H = L$ is a Hall $\pi$-subgroup of $G$, and $K \le KM \le L$.
(i) By the induction hypothesis, $G/M$ has a Hall $\pi$-subgroup $L/M$ such that every $\pi$-subgroup of $G/M$ lies in a conjugate of $L/M$.
(j) Otherwise $J = G$; then $K$ and $H$ are complements of $M$ in $G$, and they are conjugate by the Schur–Zassenhaus theorem.
(k) Still with $p \notin \pi$, suppose now that $L = G$: $M$ is an abelian normal Hall subgroup of $G$; let $H$ be a complement of $M$, of order $n/p^m = n_\pi$.

<details>
<summary>Solution</summary>

**Answer.** e, i, c, h, f, k, a, d, j. Lines b and g do not belong.

Line e starts the induction, i applies it to $G/M$, and c reduces to $KM \le L$. Then come the three cases: h ($p \in \pi$), f ($p \notin \pi$, $L \ne G$), and k ($p \notin \pi$, $L = G$), with k followed by its argument for $K$: a, then d and j for the two sub-cases. The order is forced: c needs the $L$ of i; f opens with "Otherwise", which answers the condition of h; k opens with "Still with $p \notin \pi$", so it follows f; a needs the $H$ of k and $MH = G$; d and j need the $J$ of a; and j opens with "Otherwise", which answers the condition of d. Line b is false: when $p \notin \pi$, a Hall $\pi$-subgroup meets $M$ only in $e$. Line g is false: two complements of $M$ with the same product need not be equal (Exercise 11).

*Why $(\star)$ is the right statement.* Existence is part of it. Conjugacy: if $K$ is another Hall $\pi$-subgroup, it lies in a conjugate of $H$ of the same order, so it equals that conjugate. Containment: every $\pi$-subgroup lies in a conjugate of $H$, which is a Hall $\pi$-subgroup. Existence alone could be proved by this induction, but line d needs more than existence for the smaller group $J$: it needs that the two Hall $\pi$-subgroups $K$ and $H \cap J$ of $J$ are conjugate. So the statement carried through the induction must contain conjugacy, and the form $(\star)$ carries conjugacy and containment together. In [[grp.solvable.hall-containment.proof-conjugate-inside-km]] the same step is done by quoting Hall's theorem, proved beforehand.

**Techniques.** [[tech.strengthen-the-statement-to-induct]]: existence is strengthened to $(\star)$ so that the hypothesis for $J$ is strong enough; [[tech.induct-on-the-order]] and [[tech.take-a-minimal-normal-subgroup]] for the frame; [[tech.apply-dedekind-modular-law]] in line a.

**Where else.** [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-schur-zassenhaus]]; [[grp.solvable.hall-containment.proof-conjugate-inside-km]]; [[grp.cosets.dedekind-law]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.hall-theorems.18 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 18.** Let $N$ be a solvable normal subgroup of a finite group $G$, and $\pi$ a set of primes. Suppose that $G/N$ has a Hall $\pi$-subgroup. Show that $G$ has a Hall $\pi$-subgroup. Show by an example that "$N$ solvable" cannot be dropped.

<details>
<summary>Solution</summary>

Let $n = |G|$ and let $L/N$ be a Hall $\pi$-subgroup of $G/N$, so $N \le L$, $|L/N| = (n/|N|)_\pi$ and $L/N$ is a $\pi$-group. The $\pi$-part of a product is the product of the $\pi$-parts, so $n_\pi = (n/|N|)_\pi \cdot |N|_\pi = |L/N| \cdot |N|_\pi$. We look for a subgroup of $L$ of this order.

*Step 1: a Hall subgroup of $N$ and its normaliser.* $N$ is solvable, so it has a Hall $\pi$-subgroup $H_N$ ([[grp.solvable.hall-existence]]), of order $|N|_\pi$. Since $N \trianglelefteq L$ and $N$ is solvable, the Frattini argument for Hall subgroups ([[grp.solvable.hall-frattini-argument]]) gives $L = N\,X$ with $X = N_L(H_N)$.

*Step 2: the structure of $X$.* Put $Y = X \cap N = N_N(H_N)$, normal in $X$ because $N$ is normal in $L$. By the product formula $|X|/|Y| = |XN|/|N| = |L|/|N|$, so $X/Y$ has order $|L/N|$, a $\pi$-number. Also $H_N \trianglelefteq X$ and $H_N \le Y$, and $|Y/H_N|$ divides $[N : H_N] = |N|_{\pi'}$, a $\pi'$-number.

*Step 3: a complement in $X/H_N$.* In $\bar X = X/H_N$, the subgroup $\bar Y = Y/H_N$ is normal, of $\pi'$-order, and its index $[\bar X : \bar Y] = [X : Y] = |L/N|$ is a $\pi$-number: $\bar Y$ is a normal Hall subgroup of $\bar X$. By the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) it has a complement $C/H_N$, with $H_N \le C \le X$ and $|C/H_N| = [\bar X : \bar Y] = |L/N|$.

*Step 4: the Hall subgroup.* $|C| = |L/N| \cdot |H_N| = |L/N| \cdot |N|_\pi = n_\pi$, so $C$ is a Hall $\pi$-subgroup of $G$ ([[grp.solvable.p-complement]]).

*The example.* Take $G = N = A_5$ and $\pi = \lbrace 3, 5 \rbrace$. Then $G/N$ is trivial and has the trivial Hall $\pi$-subgroup, while $A_5$ has no subgroup of order $15$ ([[grp.solvable.eg-hall-subgroups-of-a5]]). Step 1 is where it breaks: $A_5$ has no Hall $\lbrace 3, 5 \rbrace$-subgroup to begin with.

Applied with $N$ a solvable normal subgroup and $G/N$ solvable, the result gives back Hall's existence theorem for the solvable group $G$, but only by using it for $N$ and $G/N$; it is a statement about extensions, not a new proof.

**Techniques.** [[tech.frattini-argument]] in Step 1; [[tech.work-in-a-quotient]] in Step 3, where $H_N$ is divided out so that $\bar Y$ becomes a normal Hall subgroup; [[tech.lift-from-a-quotient]] in Step 4.

**Where else.** [[grp.solvable.hall-frattini-argument]]; [[grp.solvable.schur-zassenhaus]]; [[grp.sylow.frattini-argument]].

</details>

## Techniques in this lesson

**[[tech.induct-on-the-order]] and [[tech.take-a-minimal-normal-subgroup]]: induct on $|G|$ through a minimal normal subgroup, which in a solvable group is an elementary abelian $p$-group.** The frame of both proofs of Hall's theorem, of the containment proof and of part (c) of the theorem on Sylow systems; in Hall's converse the minimal normal subgroup is taken in the $p_1$-complement $H_1$, not in $G$. Exercises 11 and 17. Where else: [[grp.solvable.maximal-subgroup-prime-power-index]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]]: a Hall or Sylow subgroup of $G$ meets a normal subgroup $N$ in one of $N$, and maps onto one of $G/N$.** In the remark of Case 2 of Proof A ($HM/M$ is a Hall $\pi$-subgroup of $G/M$), in Proof B ($H_1 \cap A$ is a Sylow $q$-subgroup of $A$), in part (c) on Sylow systems ($H_qN/N$), in Step 1 and Step 4 of Hall's converse, and in Exercise 3 (d), where a conjugate is needed because the subgroup is not normal. Where else: [[grp.sylow.sylow-of-normal-subgroup]]; [[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]].

**[[tech.squeeze-by-coprime-divisibility]] and [[tech.multiply-by-a-normal-subgroup]]: a $\pi$-subgroup and a $\pi'$-subgroup meet only in $e$; $HM$ is a subgroup when $M$ is normal, of order $|H||M|/|H \cap M|$.** Used at every step where $H \cap M = 1$ gives $|HM| = |H||M|$, and in Case 1 of Proof A, where $HM$ is a $\pi$-subgroup containing $H$ and so equals it. Exercises 4 and 14. Where else: [[grp.solvable.normal-hall-subgroup-unique]]; [[grp.solvable.maximal-subgroup-complements-minimal-normal]].

**[[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]]: solve the problem in $G/M$ and take preimages.** Case 1 of both proofs (Hall subgroups contain $M$, so they are preimages), the existence step of Case 2 (the preimage $L$), and Exercise 18. Exercise 11 shows the limit of the move: a subgroup that does not contain $M$ is not determined by its image. Where else: [[grp.homs.correspondence]]; [[grp.solvable.maximal-subgroup-prime-power-index]].

**[[tech.frattini-argument]]: when $N$ is transitive on a set of conjugate subgroups that $G$ permutes, $G = N$ times a stabiliser.** Proof B ($G = A\,N_G(Q)$), the Frattini argument for Hall subgroups and its proof, and Exercises 6, 15 and 18. Where else: [[grp.sylow.frattini-argument]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.bound-the-index-of-an-intersection]]: the cosets of $X \cap Y$ inject into pairs of cosets, so coprime indices multiply.** The theorem on intersections of $p$-complements, Step 3 of Hall's converse, and Exercise 5. Where else: [[grp.cosets.poincare]]; [[grp.cosets.coprime-indices]].

**[[tech.apply-dedekind-modular-law]]: a factorisation $L = MH$ passes to a subgroup $J$ with $M \le J \le L$ as $J = M(H \cap J)$.** In the containment proof and in Exercise 17, line a. Where else: [[grp.cosets.dedekind-law]]; [[x.grp.solvable.minimal-normal-and-maximal-subgroups.09]].

**[[tech.strengthen-the-statement-to-induct]]: carry a stronger statement through the induction.** Exercise 17 strengthens existence to $(\star)$, which carries conjugacy and containment, because the step for the subgroup $J = KM$ needs conjugacy in $J$. Part (c) on Sylow systems inducts on families indexed by a fixed set of primes that may include primes not dividing the order, so that the families pass to a quotient unchanged. The two proofs of Hall's theorem do not strengthen anything: existence and conjugacy are proved together, but each step uses only the induction hypothesis for the same part, and the containment theorem is proved afterwards, quoting Hall's theorem. Where else: [[grp.sylow.containment]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.take-a-minimal-counterexample]]: take a counterexample of least order and use that every smaller group satisfies the statement.** The proof of Hall's converse, which first shows that the counterexample is simple and then finds a proper normal subgroup in it; Exercise 12. Where else: [[grp.solvable.order-below-60-solvable]]; [[grp.solvable.odd-order-equivalent-forms]].

**[[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of $H$ is $[G : N_G(H)]$.** The answer to the pair, and Exercises 2, 7 and 8, where it shows that the number of Hall $\pi$-subgroups of a solvable group divides their index, and that the number of Sylow systems is the index of the subgroup normalising every member of one. Where else: [[grp.sylow.counting]]; [[grp.actions.stabilisers-conjugate]].

**[[tech.carry-over-by-analogy]]: replace a prime by a set of primes.** Hall's theorem, the containment theorem and the Frattini argument for Hall subgroups are Sylow's statements with $p$ replaced by $\pi$, true for solvable groups; Exercises 3 (d), 14 and 15 carry over three more. The false statements of this lesson are the places where the analogy breaks without solvability. Where else: [[grp.sylow.normaliser-self-normalising]]; [[grp.sylow.sylow-of-subgroup]].

**[[tech.ask-for-the-converse]]: having proved "solvable implies Hall subgroups", ask whether Hall subgroups imply solvable.** Hall's converse answers yes, with $p$-complements for every prime; the false statement on one $p$-complement and Exercise 10 show that every prime is needed; Exercise 13 shows that the converse is as deep as Burnside's theorem. Where else: [[grp.solvable.huppert-converse]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.drop-a-hypothesis]] and [[tech.search-the-small-groups-first]].** Five false statements drop a hypothesis of a theorem of this lesson: solvability, in Hall's theorem twice ($A_5$, $GL_3(\mathbb{F}_2)$), in the containment theorem ($A_5$) and in the Frattini argument ($GL_3(\mathbb{F}_2)$ extended by an automorphism); "every prime" in Hall's converse ($A_5$ with $p = 5$). One drops normality from a fact about normal subgroups ($S_3$), and one asks for every divisor of the order in place of the divisors coprime to their cofactor ($A_4$). Exercises 3, 11 and 12 find their witnesses among the small groups. Where else: [[grp.solvable.false-minimal-normal-subgroup-is-abelian]]; [[grp.sylow.false-intersection-with-subgroup-is-sylow]].

**[[tech.compare-the-order-with-n-factorial]] and [[tech.narrow-the-sylow-count]].** Exercise 10: a subgroup of index $3$ in a simple group of order $168$ would embed the group in $S_3$; a group of order $21$ has one Sylow $7$-subgroup. The same count shows in [[grp.solvable.eg-hall-subgroups-of-a5]] that a subgroup of order $20$ of $A_5$ would normalise a Sylow $5$-subgroup. Where else: [[grp.actions.n-factorial]]; [[grp.sylow.counting]].

**[[tech.tabulate-and-guess]].** Exercise 16 tabulates the Hall subgroups of dihedral groups before guessing the count $n_{\pi'}$. Where else: [[x.grp.solvable.minimal-normal-and-maximal-subgroups.14]]; [[grp.pgroups.counting-subgroups]].

Exercises 1, 9 and 13 use none of these techniques. Each says so in its solution, with what it does in their place.

## Connections

- **What the lesson's results use.** Hall's theorem uses that minimal normal subgroups of solvable groups are elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]]), the closure of solvability under subgroups and quotients ([[grp.solvable.closure-properties]]), and, in Proof A, the abelian case of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-abelian-case]]); Proof B uses Sylow's theorems and the Frattini argument instead ([[grp.sylow.conjugacy]], [[grp.sylow.frattini-argument]]). Hall's converse uses Burnside's $p^aq^b$ theorem ([[grp.solvable.burnside-paqb]]), stated without proof in lesson 5, and that $p$-complements pass to normal subgroups and quotients ([[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]]). The theorem on $p$-complements uses only the arithmetic of indices ([[grp.cosets.coprime-indices]]).
- **What they generalise.** For $\pi = \lbrace p \rbrace$, Hall's theorem, the containment theorem and the Frattini argument for Hall subgroups are the existence, conjugacy and containment theorems of Sylow and the Frattini argument ([[grp.sylow.conjugacy]], [[grp.sylow.containment]], [[grp.sylow.frattini-argument]]). The generalisation costs a hypothesis: Sylow's theorems hold in every finite group, Hall's need solvability. Hall's converse generalises Burnside's theorem, which is its case of two primes (Exercise 13). Exercise 4 (c) recovers the Schur–Zassenhaus theorem with conjugacy ([[grp.solvable.schur-zassenhaus-conjugacy]]) for solvable groups.
- **What uses them.** Together, Hall's theorem and its converse characterise finite solvable groups by their Hall subgroups, a characterisation with no reference to series or commutators. The supersolvable groups of lesson 9 have subgroups of every order dividing the group order, which is more than Hall's theorem gives a solvable group ([[grp.solvable.supersolvable-subgroups-of-every-order]]; $A_4$ marks the difference). The mixed sheet, lesson 10, asks for the Hall subgroups of a group whose order has three prime divisors.
- **What they are easily confused with.** A Hall subgroup against a subgroup of some order dividing $|G|$: only orders coprime to their index are promised ([[grp.solvable.false-solvable-has-subgroup-of-every-order]]). A $p$-complement (a subgroup of index $n_p$) against a complement of a normal subgroup (a subgroup meeting it only in $e$ and filling $G$ with it): a $p$-complement complements a Sylow $p$-subgroup only in the sense of orders, and it need not be normal or have a normal complement ([[grp.solvable.false-hall-subgroup-has-normal-complement]]). A Sylow system (one Sylow subgroup for each prime, pairwise permuting) against an arbitrary choice of Sylow subgroups, which need not permute: in $A_5$, no subgroup of order $4$ permutes with a subgroup of order $5$, since their product would be a subgroup of order $20$.
- **Not looked at.** The system normaliser of a Sylow system and the Carter subgroups of a solvable group, and the theorem that Hall subgroups exist in the wider class of groups built from $\pi$-groups and $\pi'$-groups, are left out of this lesson; no connection outside group theory was looked for.

## Check record

**Attack, round 1.** A second agent, given only the lesson file, examined the whole lesson, every unit, including the reasons in the front matter, the sections on techniques and connections, and this record. It re-derived both proofs of Hall's theorem case by case, the containment proof, the Frattini argument for Hall subgroups, the theorem on $p$-complements, all three parts of the theorem on Sylow systems, every step of the proof of Hall's converse and every exercise solution. It recomputed the concrete claims by brute force in its own code: the Hall subgroups and their classes for every $\pi$ in $D_{15}$, $A_4 \times C_5$, $A_5$, $S_4$ and the affine group of order $42$; the Sylow systems of $S_4$, $A_4$ and $D_{15}$; the counts of Exercises 8 and 16; the subgroups of $GL_3(\mathbb{F}_2)$; and the witness of order $336$. It found no false statement and no gap in a proof, and raised five objections (error 0, gap 0, unclear 1, nit 4). All five were accepted and fixed; none was rejected and none is disputed.

1. *Unclear, [[x.grp.solvable.hall-theorems.17]].* The lines admitted twelve correct orders: the three case blocks after e, i, c could come in any order, and so could the two sub-cases j and d; and the key put j ($J = G$) before d ($J \ne G$), the reverse of Proof A and of Exercise 11. *Accepted.* The lines now force one order: f opens "Otherwise $p \notin \pi$", answering h; k opens "Still with $p \notin \pi$, suppose now that $L = G$", so it follows f; j opens "Otherwise $J = G$", answering d. The key is now e, i, c, h, f, k, a, d, j, in the lesson's order of sub-cases, and the solution says which words force each step.
2. *Nit, [[grp.solvable.hall-converse]], "What is proved here".* (a) Without Burnside's theorem the proof does not exclude a prime-power order, since Step 2 is what disposes of $r = 1$; that needs the solvability of $p$-groups. (b) "The citation cannot be avoided by a cleverer argument" is too strong, since a proof may prove Burnside's theorem itself, say by character theory. *Accepted.* The text now cites [[grp.solvable.p-groups-solvable]] for the case of one prime, and says that any proof of Hall's converse contains in effect a proof of Burnside's theorem, as Exercise 13 states.
3. *Nit, [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]], the comparison of the two proofs.* The conjugacy part of the Schur–Zassenhaus theorem has two alternative hypotheses, the normal Hall subgroup solvable or the quotient solvable; it does not need both, and its hypothesis on the subgroup is "solvable", not "abelian". *Accepted.* The paragraph now says the two hypotheses of the proofs correspond to the two alternatives, either of which suffices, with "$M$ abelian" a special case of the first.
4. *Nit, [[grp.solvable.false-hall-subgroups-conjugate-in-every-group]], "Where the argument fails".* $GL_3(\mathbb{F}_2)$ does have a minimal normal subgroup, itself; what it lacks is one of prime-power order. *Accepted.* The sentence now says that the induction runs through minimal normal subgroups of prime-power order, and that the only minimal normal subgroup of $GL_3(\mathbb{F}_2)$ is the whole group, of order $168$.
5. *Nit, [[x.grp.solvable.hall-theorems.16]], "What else a reader might find".* "Dihedral of order $2n_\pi$" is wrong for $n_\pi = 1$ (the subgroup is $C_2$) and $n_\pi = 2$ (it is $V_4$), since the lesson's $D_m$ needs $m \ge 3$. *Accepted.* The solution now gives all three cases, with an example of each small case, and the script asserts the generators and the type of every Hall subgroup containing a reflection in the eighteen dihedral groups it checks.

*Units whose text changed in round 1:* [[grp.solvable.hall-converse]], [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]], [[grp.solvable.false-hall-subgroups-conjugate-in-every-group]], [[x.grp.solvable.hall-theorems.16]], [[x.grp.solvable.hall-theorems.17]]. Every unit is marked `attacked`, since round 1 examined them all; round 2, below, examined the text of these five units as it stood after round 1.

**Attack, round 2.** A fresh agent, given only the lesson file, examined the five units whose text changed in round 1, each read in full and re-derived: the statement of [[grp.solvable.hall-converse]] with "What is proved here" and the list of equivalent conditions; Proof B of Hall's theorem, [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]], in all four sub-cases, with its Uses, Packaging and the comparison of the two proofs; [[grp.solvable.false-hall-subgroups-conjugate-in-every-group]]; [[x.grp.solvable.hall-theorems.16]]; and [[x.grp.solvable.hall-theorems.17]], every line, the key and whether the order is forced. It checked that the record of round 1 and the note in the front matter agree with the text. Because the lesson is marked hard, it also re-derived in full the proof of part (c) of [[grp.solvable.sylow-systems-exist]] (conjugacy of Sylow systems) and Steps 1 to 5 of [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]]. In its own code it recomputed the counts of Hall $\pi$-subgroups of $D_n$ for every $\pi$ and $n = 15, 21, 45, 4, 6, 12, 18$ against the formula of Exercise 16, and in $GL_3(\mathbb{F}_2)$ the order $168$, the seven planes, the vector stabilisers of order $24$ and their orbits of sizes $3$ and $4$ on the planes. It found no error and no gap: both re-derived proofs are correct as written, and the key of Exercise 17 is the only valid order. It raised four objections (error 0, gap 0, unclear 1, nit 3). All four were accepted and fixed; none was rejected and none is disputed.

6. *Unclear, [[x.grp.solvable.hall-theorems.16]], "What else a reader might find".* The sentence "which agrees with $n_2 \equiv 1 \pmod 2$" used $n_2$ for the number of Sylow $2$-subgroups, but in this lesson $n_2$ is the $2$-part of $n$, and here $n$ is the dihedral parameter; read that way, the sentence is false for even $n$ (for $n = 6$, $n_2 = 2$). *Accepted.* The sentence now says in words that the number of Sylow $2$-subgroups is odd, as Sylow's theorem requires. The number is $n_{\pi'}$ with $2 \in \pi$, the part of $n$ made of odd primes, so it is odd; the script now asserts that every count with $2 \in \pi$ is odd, and the five Hall $\lbrace 2, 3 \rbrace$-subgroups of $D_{15}$.
7. *Nit, [[x.grp.solvable.hall-theorems.16]], part (b).* The check that $R_\pi \cup R_\pi\, r^is$ is a subgroup treated a reflection times a reflection and an element of $R_\pi$ times a reflection, but not a reflection times an element of $R_\pi$. *Accepted.* The missing product is $r^{i+jm}s \cdot r^{lm} = r^{i+(j-l)m}s$, by $sr^k = r^{-k}s$, again a reflection of the coset; the solution now gives both one-sided products.
8. *Nit, [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]], the comparison of the two proofs.* "Proof B shows that Hall's theorem is Sylow theory carried along an induction, which is why the same frame also proves the containment theorem" credits Proof B with something it does not supply: the proof of the containment theorem uses no Sylow theory and no Frattini argument, only the induction through a minimal normal subgroup common to both proofs, Dedekind's law, and Hall's theorem applied to $L$ and to $J$. *Accepted.* The causal clause is gone; the sentence now says that the frame common to both proofs also proves the containment theorem, which uses no Sylow theory.
9. *Nit, [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]], Uses.* Step 4 takes a Sylow $p_i$-subgroup of $H_1 \cap H_j$, which is Sylow's existence theorem, but [[grp.sylow.existence]] was missing from the Uses line, and its reason in the front matter mentioned only Proof B. Also, the statement [[grp.solvable.hall-converse]] cites [[grp.solvable.p-groups-solvable]], which was not among the `assumes`. *Accepted.* [[grp.sylow.existence]] is now in the Uses line, marked "Step 4", and its reason in the front matter names Step 4 of the proof of Hall's converse; [[grp.solvable.p-groups-solvable]] is now in `assumes`, with the remark that uses it as its reason.

*Units whose text changed in round 2:* [[x.grp.solvable.hall-theorems.16]], [[grp.solvable.hall-existence.proof-minimal-normal-subgroup-and-frattini-argument]], [[grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside]]; outside units, the front matter (`assumes` and the reason for [[grp.sylow.existence]]). Each of these units was examined by an attacker, so each stays `attacked`; but the changes made in round 2 have not been re-examined by an attacker. This was the last round of attack.

**Script.** `checks/hall_theorems.py` asserts the concrete claims of the units marked `script`, by brute force over multiplication tables, listing every subgroup of each group by closing under one more generator and finding the Hall $\pi$-subgroups by their order. Permutations are composed right to left. For the pair: the five, three and one subgroups of orders $6$, $10$ and $15$ of $D_{15}$, their explicit form $\langle r^5, r^is \rangle$ and $\langle r^3, r^is \rangle$, the conjugation $r(r^is)r^{-1} = r^{i+2}s$, and that each family is one class; the one, four and one subgroups of orders $12$, $15$ and $20$ of $A_4 \times C_5$, their explicit form, that each family is one class, and that the elements of $\lbrace 2, 3 \rbrace$-order lie in $A_4 \times 1$; that $A_5$ has no subgroup of order $15$ or $20$. For the examples: the full table of Hall subgroups of the affine group of order $42$, that those of order $6$ are the seven point stabilisers, cyclic and self-normalising, that those of orders $14$ and $21$ are the stated normal subgroups, and the counts of elements of orders $2$ and $3$; the table of Hall subgroups of $A_5$, that its subgroups of order $12$ are the five point stabilisers, its element orders, $|N(P_5)| = 10$ and the $24$ elements of order $5$; the Sylow system of $D_{15}$, its products and intersections, the fifteen Sylow systems and the stabiliser of order $2$. For the false statements: the witnesses in $A_5$ and $A_4$; for $GL_3(\mathbb{F}_2)$, that it is not solvable, that its fourteen subgroups of order $24$ are the seven vector and seven plane stabilisers in two classes of seven, that each vector stabiliser is transitive on the other six non-zero vectors and has orbits of sizes $3$ and $4$ on the planes; that $GL_3(\mathbb{F}_2)$ has subgroups of orders $21$ and $24$ and none of order $56$; the witness in $S_3$; and for the group of order $336$, that the inverse transpose is an automorphism (on a sample of pairs), that $N_G(H) = H$, that $N\,N_G(H)$ has order $168$, and that conjugating $H$ by $(I, 1)$ gives a plane stabiliser. For the exercises: Exercises 1, 2, 7, 8 and 10 (every count in their answers), Exercise 3 (the witnesses of (a), (e) and (f), and statement (d) in $S_4$, $D_{15}$ and the affine group of order $42$ for every subgroup and every $\pi$), Exercise 9 (in five solvable groups of order $60$ and in $A_5$), Exercise 11 (its witness in $S_3$, and that in each group of order less than $6$ the Hall subgroups of each order are unique), Exercise 12 (its witness), Exercise 16 (the formula for eighteen values of $n$, odd and even, that every count with $2 \in \pi$ is odd, the five Hall $\lbrace 2, 3 \rbrace$-subgroups of $D_{15}$, the tables quoted in (a), and that the Hall subgroups containing reflections are self-normalising of order $2n_\pi$, generated by $r^m$ and a reflection, and are $C_2$, $V_4$ or dihedral as $n_\pi$ is $1$, $2$ or at least $3$) and Exercise 18 (its example).

As sanity checks with no unit of their own, the script also verifies Hall's theorem (existence, conjugacy and containment, for every $\pi$) in nine solvable groups; the order criterion in four groups; the theorem on $p$-complements for every complement family of four groups; and, for five solvable groups, that the Sylow systems are in bijection with the complement families by the constructions of [[grp.solvable.sylow-systems-exist]], that they form one orbit under conjugation, and that their products are Hall subgroups. It also tests the statements of Exercises 14 and 15 in examples: the first in $GL_3(\mathbb{F}_2)$, $A_5$, $D_{15}$, $S_4$ and the affine group of order $42$, for every Hall subgroup; the second in four solvable groups, for every $\pi$ and every subgroup containing the normaliser of a Hall $\pi$-subgroup. These checks do not make the general statements `script`: the theorems, proofs and Exercises 14 and 15 are general arguments, marked `attacked` but not `script`, as are Exercises 4, 5, 6, 13 and 17, which make no concrete claim beyond what other units check.

