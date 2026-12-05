---
id: lesson.grp.solvable.schur-zassenhaus
title: The Schur–Zassenhaus theorem
cluster: grp.solvable
state: draft
assumes:
  - id: grp.cosets.lagrange
    reason: Every proof bounds the order of an intersection or of an element by Lagrange's theorem; the m-th roots in both proofs of the abelian case rest on n^|N| = e for n in N.
  - id: grp.cosets.coset
    reason: Both proofs of the abelian case work with the cosets of N as the elements of Q = G/N, and use that distinct cosets are disjoint, so that a transversal meets each coset exactly once.
  - id: grp.cosets.quotient-group
    reason: Both proofs of the abelian case compute in Q = G/N, and the theorem on normal Hall subgroups applies Lagrange's theorem in G/N.
  - id: grp.foundations.order-of-element
    reason: The theorem on normal Hall subgroups uses that g^k = e exactly when the order of g divides k; Exercise 7 computes the order of a power.
  - id: grp.cosets.permutable-subgroups
    reason: The theorem on Hall subgroups of normal subgroups, and Exercise 13, use that HM is a subgroup when M is normal.
  - id: grp.cosets.product-formula
    reason: The theorem on complements by order, and through it every proof that a subgroup of order [G:N] is a complement, computes |NH| = |N||H|/|N cap H|; the theorem on Hall subgroups of normal subgroups uses it for HM; the conjugacy proof uses it directly for |KA| = |K||A| in part (a) and |NR| = |N||R| in part (b).
  - id: grp.cosets.index-multiplicative
    reason: The theorem on Hall subgroups of normal subgroups and quotients writes [G:H] = [G:HM][HM:H].
  - id: grp.cosets.dedekind-law
    reason: Both parts of the proof of the conjugacy theorem intersect a factorisation G = NH with a subgroup containing N or containing H; so do the solutions of Exercises 6, 12 and 13.
  - id: grp.homs.correspondence
    reason: The existence proof lifts a complement of N/Z in G/Z to a subgroup K with Z <= K; both parts of the conjugacy proof pull a conjugacy in a quotient back to G.
  - id: grp.homs.second-isomorphism
    reason: "The existence proof computes [L : N cap L] = |LN/N| for L the normaliser of a Sylow subgroup; the theorem on Hall subgroups of quotients identifies HM/M with H/(H cap M); Exercise 3 identifies a complement with G/N."
  - id: grp.homs.characteristic-subgroup
    reason: A normal Hall subgroup is characteristic; the existence proof uses that Z(P) is characteristic in the normal subgroup P, and the conjugacy proof that the last term of the derived series of N is characteristic in N, so that each is normal in G.
  - id: grp.actions.action
    reason: Proof B of the abelian case lets G act on classes of transversals, and checks the two axioms.
  - id: grp.actions.stabilisers-conjugate
    reason: The pair and Proof B of the abelian case use that stabilisers of two points of one orbit are conjugate by an element carrying one point to the other.
  - id: grp.pgroups.centre-nontrivial
    reason: The existence proof needs Z(P) non-trivial for a non-trivial p-group P, so that G/Z(P) is smaller than G.
  - id: grp.sylow.existence
    reason: The existence proof takes a Sylow p-subgroup P of N.
  - id: grp.sylow.conjugacy
    reason: Part (b) of the conjugacy proof makes two Sylow q-subgroups of a normal subgroup M conjugate; the example of SL_2(F_3) uses that its subgroups of order 3, its Sylow 3-subgroups, are conjugate.
  - id: grp.sylow.counting
    reason: The example of groups of order 42 and Exercise 8 find a normal Sylow subgroup from the congruence and divisibility of the number of Sylow subgroups.
  - id: grp.sylow.frattini-argument
    reason: The existence proof factorises G = N N_G(P) for a Sylow subgroup P of the normal subgroup N.
  - id: grp.products.complement
    reason: The whole lesson is about complements of a normal subgroup, defined there.
  - id: grp.products.internal-semidirect-product
    reason: The examples of groups of order 42 and the solution of Exercise 5 write a group with a complemented normal subgroup as a semidirect product, with the complement acting by conjugation.
  - id: grp.homs.aut-of-cyclic
    reason: The example of groups of order 42 and Exercises 5 and 8 use that the automorphism group of a cyclic group of prime order p is cyclic of order p - 1.
  - id: grp.solvable.solvable-group
    reason: The conjugacy theorem is stated for N or G/N solvable.
  - id: grp.solvable.closure-properties
    reason: Part (a) of the conjugacy proof uses that N/A is solvable, and part (b) that a quotient of G/N is solvable, to apply the induction hypothesis.
  - id: grp.solvable.derived-series-functorial
    reason: Part (a) of the conjugacy proof uses that each term of the derived series of N is characteristic in N.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: Part (b) of the conjugacy proof takes a minimal normal subgroup of the solvable group G/N and uses that it has prime power order.
techniques: [tech.multiply-by-a-normal-subgroup, tech.choose-a-section-and-measure-its-failure, tech.average-over-the-group, tech.bezout-on-exponents, tech.split-with-a-section, tech.let-the-group-act, tech.frattini-argument, tech.squeeze-by-coprime-divisibility, tech.apply-dedekind-modular-law, tech.pass-through-a-characteristic-subgroup, tech.induct-on-the-order, tech.work-in-a-quotient, tech.lift-from-a-quotient, tech.follow-a-sylow-into-subgroup-or-quotient, tech.take-a-minimal-normal-subgroup, tech.show-normal-by-uniqueness, tech.act-by-conjugation-on-subgroups, tech.act-on-normal-subgroup-by-automorphisms, tech.recognise-a-product-from-inside, tech.rule-out-a-complement-by-element-orders, tech.narrow-the-sylow-count, tech.distinguish-by-an-invariant, tech.trap-a-commutator-in-two-normal-subgroups, tech.search-the-small-groups-first, tech.drop-a-hypothesis]
connections:
  - from: grp.solvable.schur-zassenhaus
    rel: uses
    to: grp.solvable.schur-zassenhaus-abelian-case
    reason: The existence proof reduces to an abelian normal Hall subgroup Z(P) of a smaller group K, where the abelian case supplies the complement.
  - from: grp.solvable.schur-zassenhaus
    rel: uses
    to: grp.sylow.frattini-argument
    reason: When a Sylow subgroup P of N is not normal in G, the factorisation G = N N_G(P) gives the smaller group N_G(P) in which to induct.
  - from: grp.solvable.normal-hall-subgroup-unique
    rel: generalises
    to: grp.sylow.normal-iff-unique
    reason: A normal Sylow p-subgroup is a normal Hall subgroup, so the theorem says it contains every p-subgroup and is the only Sylow p-subgroup; that is the forward direction of the Sylow statement.
  - from: grp.solvable.schur-zassenhaus-abelian-case
    rel: same-idea-as
    to: grp.extensions.maschke
    reason: Both make a choice compatible with a group by multiplying (or adding) its translates over the group and dividing by the number of terms, which is possible because that number is invertible on the module; here the module is N and the number is m = [G:N].
  - from: grp.solvable.schur-zassenhaus-abelian-case
    rel: illuminates
    to: grp.extensions.factor-set
    reason: Proof A shows that the factor set of a transversal, with values in an abelian group of order prime to m, becomes trivial after the transversal is corrected by the m-th roots u(x); in the language of factor sets every such extension splits, and the second half shows that any two splittings differ by conjugation.
  - from: grp.solvable.schur-zassenhaus-conjugacy
    rel: uses
    to: grp.sylow.conjugacy
    reason: Part (b) of the proof makes the Sylow q-subgroups M cap H and M cap K of a normal subgroup M conjugate, and so moves one complement until it shares a normal subgroup with the other.
  - from: grp.solvable.hall-existence
    rel: uses
    to: grp.solvable.schur-zassenhaus
    reason: The plan of lesson 8 gives a proof of Hall's theorem that applies the Schur–Zassenhaus theorem to a minimal normal subgroup M inside the preimage of a Hall subgroup of G/M.
  - from: grp.solvable.supersolvable-subgroups-of-every-order
    rel: uses
    to: grp.solvable.schur-zassenhaus-abelian-case
    reason: The planned proof in lesson 9 complements a normal subgroup of prime order p inside a subgroup of order dp with p not dividing d.
  - from: grp.solvable.false-complements-conjugate-without-coprimality
    rel: same-idea-as
    to: grp.products.false-complements-conjugate
    reason: Both rest on the same witness, V_4 with N of order 2, whose two complements are not conjugate because V_4 is abelian.
  - from: grp.solvable.schur-zassenhaus
    rel: contrasts-with
    to: grp.extensions.burnside-normal-complement
    reason: Schur–Zassenhaus complements a normal Hall subgroup, and the complement need not be normal; Burnside's theorem gives a Sylow subgroup, a Hall subgroup that need not be normal, a complement that is normal, under a hypothesis on its normaliser. The false statement on normal complements, with a Sylow 3-subgroup of S_4, shows that some hypothesis is needed.
checks:
  scripts: [checks/schur_zassenhaus.py]
  attack: {date: 2026-12-05, objections: 8, open: 0, note: "two rounds, each by a fresh attacker given only the lesson file. Round 1 read the whole lesson, every unit, and raised 6 nits (no error, gap or unclear point), all accepted and fixed. Round 2 examined the 4 units and 2 passages changed in round 1, re-derived the existence proof and both parts of the conjugacy proof in full, read the rest for serious errors, and raised 2 nits (no error, gap or unclear point), both accepted and fixed. Over both rounds: 8 nits, 8 accepted and fixed, none rejected or disputed. The text changed in round 2 (two units) has not been re-examined by an attacker."}
---

# The Schur–Zassenhaus theorem

Throughout, $G$ is a finite group with identity $e$, and the trivial subgroup is written $1$. A *complement* of a normal subgroup $N$ of $G$ is a subgroup $H$ with $NH = G$ and $N \cap H = 1$ ([[grp.products.complement]]); then $G$ is the internal semidirect product of $N$ by $H$, with $H$ acting on $N$ by conjugation ([[grp.products.internal-semidirect-product]]). When $N \trianglelefteq G$ we write $m = [G:N]$ and $Q = G/N$. The elements of $Q$ are the cosets of $N$; since $N$ is normal, the left coset $gN$ and the right coset $Ng$ are the same set, which we call simply a coset. Conjugation is written out as $g x g^{-1}$, the commutator is $[a,b] = aba^{-1}b^{-1}$, and for subgroups $[H,K]$ is the subgroup generated by all $[h,k]$ ([[grp.solvable.commutator-of-subgroups]]). Permutations compose right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$, so $g x g^{-1}$ is $x$ with each point $i$ relabelled $g(i)$.

The question of the lesson: when does a normal subgroup have a complement, and when are all its complements conjugate? The answer proved here: a normal subgroup has a complement whenever its order is coprime to its index, and the complements are then conjugate whenever the subgroup or its quotient is solvable, which by the odd order theorem is always.

## Two cases first

<!-- unit: kind=pair id=grp.solvable.pair-complements-in-d5-and-a4 check=attacked,script -->
**Two normal subgroups, their complements, and how the normal subgroup moves them.**

*Case 1: the rotations of $D_5$.* The dihedral group $D_5$ of order $10$ consists of the rotations $e, r, r^2, r^3, r^4$ of a regular pentagon and the reflections $s, rs, r^2s, r^3s, r^4s$, where $r$ is the rotation through a fifth of a turn, $s$ is a reflection, and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Let $N = \langle r \rangle$, of order $5$ and index $2$, so normal.

A complement $H$ of $N$ has $|G| = |N||H|/|N \cap H| = 5|H|$, so $|H| = 2$. Each reflection has order $2$: $(r^i s)^2 = r^i (s r^i s^{-1}) = r^i r^{-i} = e$, using $s = s^{-1}$. Conversely a subgroup of order $2$ is generated by an element of order $2$, which is not a rotation (the rotations form a group of odd order $5$), so is a reflection; and it meets $N$ only in $e$ and has $|N\langle r^i s \rangle| = 10$. So the complements of $N$ are exactly the five subgroups $\langle r^i s \rangle$, $i = 0, 1, 2, 3, 4$.

Conjugate them by $r$. Inverting both sides of $s r s^{-1} = r^{-1}$ gives $s r^{-1} s^{-1} = r$, and multiplying on the right by $s$ gives $s r^{-1} = r s$. So

$$r\,(r^i s)\,r^{-1} = r^{i+1} (s r^{-1}) = r^{i+1} (r s) = r^{i+2} s ,$$

with exponents modulo $5$. Conjugation by $r$ carries $\langle r^i s \rangle$ to $\langle r^{i+2} s \rangle$, and so moves the complements round the cycle

$$\langle s \rangle \to \langle r^2 s \rangle \to \langle r^4 s \rangle \to \langle r s \rangle \to \langle r^3 s \rangle \to \langle s \rangle .$$

The five elements $e, r, r^2, r^3, r^4$ of $N$ carry $\langle s \rangle$ to the five complements, one each.

*Case 2: the Klein four-group in $A_4$.* Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a normal subgroup of $A_4$ of order $4$ and index $3$ ([[grp.zoo.a4-normal-subgroups]]). A complement has order $12/4 = 3$, and any subgroup of order $3$ meets $V$ only in $e$, by Lagrange's theorem. The subgroups of order $3$ of $A_4$ are the four subgroups generated by $3$-cycles. For each point $i$, the subgroup generated by the $3$-cycle on the other three points is the stabiliser $A_{4,i}$ of $i$ in $A_4$: it fixes $i$, and the stabiliser has order $12/4 = 3$ by the orbit–stabiliser theorem, $A_4$ being transitive on four points. So

$$A_{4,4} = \langle (1\,2\,3) \rangle,\quad A_{4,3} = \langle (1\,2\,4) \rangle,\quad A_{4,2} = \langle (1\,3\,4) \rangle,\quad A_{4,1} = \langle (2\,3\,4) \rangle$$

are the four complements of $V$. Conjugating a stabiliser by $v$ gives the stabiliser of $v(i)$: $v\, A_{4,i}\, v^{-1} = A_{4,v(i)}$ ([[grp.actions.stabilisers-conjugate]]). The four elements of $V$ send the point $4$ to $4, 3, 2, 1$ respectively, so they carry $A_{4,4}$ to $A_{4,4}, A_{4,3}, A_{4,2}, A_{4,1}$: again the four complements, one each.

**Prompt.** In each case, write down $|N|$, the index $[G:N]$ and the number of complements. Which elements of $N$ leave a given complement where it is? What relation between the number of complements and $|N|$ holds in both cases, and why?

<details>
<summary>What the two cases share</summary>

In Case 1, $|N| = 5$, $[G:N] = 2$, and there are $5$ complements. In Case 2, $|N| = 4$, $[G:N] = 3$, and there are $4$ complements. In both cases:

- $N$ is abelian and its order is coprime to its index;
- complements exist, and they are exactly the subgroups of order $[G:N]$;
- they form one conjugacy class, and $N$ alone already moves any complement to any other;
- only $e \in N$ leaves a complement where it is, so $N$ permutes the complements *regularly*, and their number is $|N|$.

The first three points are the theorem of this lesson for abelian $N$, [[grp.solvable.schur-zassenhaus-abelian-case]]; Proof B of it builds a set on which $N$ acts regularly, and reads the complements off as stabilisers. The fourth point is special to these two cases. An element of $N$ normalising a complement $H$ commutes with it (Exercise 6), and in both cases no non-identity element of $N$ commutes with a complement: $r^j s \ne s r^j$ for $r^j \ne e$, and $(1\,2\,3)$ permutes the three non-identity elements of $V$ cyclically. In general the number of complements is $[N : C_N(H)]$, which divides $|N|$ (Exercise 6).

When the order and index of $N$ share a prime, all of this can fail: complements may not exist ([[grp.solvable.false-normal-subgroup-has-complement]]), or may not be conjugate ([[grp.solvable.false-complements-conjugate-without-coprimality]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.solvable.hall-subgroup check=attacked -->
**Definition (Hall subgroups).** Let $\pi$ be a set of primes and $\pi'$ the set of all other primes.

- A *$\pi$-number* is a positive integer all of whose prime factors lie in $\pi$; so $1$ is a $\pi$-number for every $\pi$.
- A *$\pi$-group* is a finite group whose order is a $\pi$-number.
- A *Hall $\pi$-subgroup* of a finite group $G$ is a subgroup $H$ such that $|H|$ is a $\pi$-number and $[G:H]$ is a $\pi'$-number.
- A *Hall subgroup* of $G$ is a subgroup $H$ with $\gcd(|H|, [G:H]) = 1$.

A Hall subgroup $H$ is a Hall $\pi$-subgroup for $\pi$ the set of primes dividing $|H|$, and conversely every Hall $\pi$-subgroup is a Hall subgroup. A Sylow $p$-subgroup is a Hall $\lbrace p \rbrace$-subgroup; $1$ and $G$ are Hall subgroups. A *normal Hall subgroup* is a normal subgroup $N$ with $\gcd(|N|, [G:N]) = 1$. In $S_4$ the subgroups of order $3$ are Hall subgroups ($\gcd(3, 8) = 1$), while $A_4$ ($\gcd(12, 2) = 2$) and $V_4$ ($\gcd(4, 6) = 2$) are not. Hall subgroups for a prime complement, the $p$-complements, are taken up in [[grp.solvable.p-complement]].

<!-- unit: kind=theorem id=grp.solvable.complement-of-normal-hall-subgroup-by-order check=attacked -->
**Lemma (complements by their order).** Let $N$ be a normal Hall subgroup of $G$ and $m = [G:N]$. A subgroup $H$ of $G$ is a complement of $N$ if and only if $|H| = m$.

The direction "complement implies order $m$" holds for every normal subgroup $N$; coprimality is used only for the converse.

<!-- unit: kind=theorem id=grp.solvable.normal-hall-subgroup-unique check=attacked -->
**Theorem (a normal Hall subgroup is determined by its order).** Let $N$ be a normal Hall subgroup of $G$ and $n = |N|$.

1. $N = \lbrace g \in G : g^n = e \rbrace$: it consists of the elements of $G$ whose order divides $n$.
2. Every subgroup of $G$ whose order divides $n$ lies in $N$.
3. $N$ is the only subgroup of $G$ of order $n$, and $N$ is characteristic in $G$.

<!-- unit: kind=theorem id=grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients check=attacked -->
**Theorem (Hall subgroups pass to normal subgroups and quotients).** Let $H$ be a Hall $\pi$-subgroup of $G$ and $M \trianglelefteq G$. Then $H \cap M$ is a Hall $\pi$-subgroup of $M$, and $HM/M$ is a Hall $\pi$-subgroup of $G/M$.

In particular, if $N$ is a normal Hall subgroup of $G$ and $M \trianglelefteq G$, then $N \cap M$ is a normal Hall subgroup of $M$ and $NM/M$ is a normal Hall subgroup of $G/M$. For a subgroup $M$ that is not normal, the first statement fails (Exercise 9).

<!-- unit: kind=theorem id=grp.solvable.schur-zassenhaus-abelian-case check=attacked -->
**Theorem (Schur–Zassenhaus, abelian case).** Let $N$ be an abelian normal subgroup of $G$ with $\gcd(|N|, [G:N]) = 1$. Then:

1. $N$ has a complement in $G$;
2. any two complements of $N$ are conjugate, by an element of $N$.

<!-- unit: kind=theorem id=grp.solvable.schur-zassenhaus check=attacked -->
**Theorem (Schur–Zassenhaus).** Let $N$ be a normal Hall subgroup of a finite group $G$. Then $N$ has a complement $H$ in $G$, and so $G$ is the semidirect product of $N$ by $H$, with $H \cong G/N$.

No hypothesis on $N$ or on $G/N$ is needed for existence.

<!-- unit: kind=theorem id=grp.solvable.schur-zassenhaus-conjugacy check=attacked -->
**Theorem (conjugacy of complements).** Let $N$ be a normal Hall subgroup of a finite group $G$, and suppose that

- (a) $N$ is solvable, or
- (b) $G/N$ is solvable.

Then any two complements of $N$ in $G$ are conjugate, by an element of $N$.

*What is proved, and what is not.* Both cases (a) and (b) are proved in full below; case (a) contains the abelian case. Since $|N|$ and $[G:N]$ are coprime, they are not both even, so one of $N$ and $G/N$ has odd order. By the odd order theorem of Feit and Thompson every group of odd order is solvable, so (a) or (b) always holds, and *all complements of a normal Hall subgroup are conjugate*. That unconditional form rests on [[grp.solvable.feit-thompson]], which this library states and does not prove; it is therefore not proved here. In any particular group where $N$ or $G/N$ is known to be solvable (for instance a $p$-group, an abelian group, or a group of order below $60$), the conclusion is proved.

## Proofs

<!-- unit: kind=proof id=grp.solvable.complement-of-normal-hall-subgroup-by-order.proof-squeeze-the-intersection of=grp.solvable.complement-of-normal-hall-subgroup-by-order check=attacked -->
**Proof of the lemma on complements by order.**

*Idea.* Coprimality squeezes $N \cap H$ to $1$, and the product formula then fills $G$.

Suppose first that $H$ is a complement of $N$, for any normal subgroup $N$. By the product formula ([[grp.cosets.product-formula]]), $|G| = |NH| = |N||H|/|N \cap H| = |N||H|$, so $|H| = |G|/|N| = m$.

Conversely, let $N$ be a normal Hall subgroup and $|H| = m$. The subgroup $N \cap H$ lies in both $N$ and $H$, so by Lagrange's theorem ([[grp.cosets.lagrange]]) its order divides $|N|$ and divides $|H| = m$. These are coprime, so $|N \cap H| = 1$. Then the product formula gives $|NH| = |N||H| = |N|m = |G|$, and since $NH \subseteq G$, the set $NH$ is all of $G$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct, in both directions.

<!-- unit: kind=proof id=grp.solvable.normal-hall-subgroup-unique.proof-orders-in-the-quotient of=grp.solvable.normal-hall-subgroup-unique check=attacked -->
**Proof that a normal Hall subgroup is determined by its order.**

*Idea.* The image in $G/N$ of an element whose order divides $n$ has order dividing both $n$ and $m$, so it is trivial.

Write $m = [G:N]$, so $\gcd(n, m) = 1$.

*Part 1.* If $g \in N$, then the order of $g$ divides $n$ by Lagrange's theorem, so $g^n = e$. Conversely let $g \in G$ with $g^n = e$. In $Q = G/N$, $(gN)^n = g^n N = N$, so the order of $gN$ divides $n$ ([[grp.foundations.order-of-element]]). By Lagrange's theorem in $Q$, the order of $gN$ also divides $|Q| = m$. So it divides $\gcd(n, m) = 1$, that is $gN = N$, and $g \in N$.

*Part 2.* Let $K \le G$ with $|K|$ dividing $n$. Each $k \in K$ has order dividing $|K|$ (Lagrange), hence dividing $n$, so $k^n = e$ and $k \in N$ by Part 1.

*Part 3.* A subgroup of order $n$ lies in $N$ by Part 2 and has the same order, so equals $N$. If $\alpha$ is an automorphism of $G$, then $\alpha(N)$ is a subgroup of order $n$, so $\alpha(N) = N$; that is, $N$ is characteristic in $G$ ([[grp.homs.characteristic-subgroup]]). $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.foundations.order-of-element]], [[grp.cosets.quotient-group]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Direct. Part 2 can also be proved without elements: $|KN/N| = |K|/|K \cap N|$ divides both $|K|$ and $m$, so $KN = N$. That is the same squeeze, applied to a subgroup instead of an element.

<!-- unit: kind=proof id=grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients.proof-the-index-divides-the-index of=grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients check=attacked -->
**Proof that Hall subgroups pass to normal subgroups and quotients.**

*Idea.* The index of $H \cap M$ in $M$, and the index of $HM/M$ in $G/M$, both divide the index of $H$ in $G$.

Since $M$ is normal, $HM$ is a subgroup of $G$ ([[grp.cosets.permutable-subgroups]]). By the product formula, $|HM| = |H||M|/|H \cap M|$, so

$$[M : H \cap M] = \frac{|M|}{|H \cap M|} = \frac{|HM|}{|H|} = [HM : H] .$$

By the multiplicativity of the index ([[grp.cosets.index-multiplicative]]), $[G:H] = [G:HM]\,[HM:H]$. So $[M : H \cap M]$ and $[G : HM]$ both divide $[G:H]$, which is a $\pi'$-number; a divisor of a $\pi'$-number is a $\pi'$-number, by unique factorisation.

*In $M$.* $|H \cap M|$ divides $|H|$ by Lagrange's theorem, so it is a $\pi$-number, and $[M : H \cap M]$ is a $\pi'$-number, as shown. So $H \cap M$ is a Hall $\pi$-subgroup of $M$.

*In $G/M$.* By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $HM/M \cong H/(H \cap M)$, whose order $|H|/|H \cap M|$ divides $|H|$ and so is a $\pi$-number. Its index in $G/M$ is $|G/M|/|HM/M| = (|G|/|M|)/(|HM|/|M|) = [G:HM]$, a $\pi'$-number as shown. So $HM/M$ is a Hall $\pi$-subgroup of $G/M$.

For the last sentence of the theorem, take $H = N$ and $\pi$ the set of primes dividing $|N|$. Then $N \cap M$ is normal in $G$, as an intersection of two normal subgroups, hence normal in $M$; and $NM/M$ is normal in $G/M$, as the image of a normal subgroup under the quotient map, which is onto. $\blacksquare$

*Uses.* [[grp.cosets.permutable-subgroups]], [[grp.cosets.product-formula]], [[grp.cosets.index-multiplicative]], [[grp.cosets.lagrange]], [[grp.homs.second-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section of=grp.solvable.schur-zassenhaus-abelian-case check=attacked -->
**Proof A of the abelian case: average the failure of a section.**

*Idea.* Choose one element $s(x)$ in each coset $x$. The elements $f(x,y) = s(x)s(y)s(xy)^{-1}$ of $N$ measure how far $s$ is from a homomorphism. Multiplying them over all of $Q$ and taking an $m$-th root gives a correction $u(x) \in N$ such that $x \mapsto u(x)^{-1} s(x)$ is a homomorphism, whose image is a complement. The same averaging, applied to two complements, produces an element of $N$ conjugating one to the other.

Write $Q = G/N$ and $m = |Q| = [G:N]$. The group $N$ is abelian, so products of elements of $N$ do not depend on the order of the factors; this is used throughout without further mention.

*Step 0: $m$-th roots in $N$.* Since $\gcd(m, |N|) = 1$, there are integers $a, b$ with $am + b|N| = 1$. For $n \in N$, $n^{|N|} = e$ by Lagrange's theorem, so $n = n^{am + b|N|} = (n^a)^m$. So the map $\rho : N \to N$, $\rho(n) = n^m$, is onto, hence one-to-one because $N$ is finite. **This is the line at which coprimality is used; it is used nowhere else in the proof.** Write $n^{1/m}$ for the unique element of $N$ whose $m$-th power is $n$. Because $N$ is abelian, $\rho$ is a homomorphism, so $(n n')^{1/m} = n^{1/m} n'^{1/m}$; and if $\alpha$ is an automorphism of $N$, then $\alpha(n^{1/m})^m = \alpha(n)$, so $\alpha(n^{1/m}) = \alpha(n)^{1/m}$.

*Step 1: $Q$ acts on $N$.* For $x \in Q$ and $n \in N$ put $x \cdot n = g n g^{-1}$ for any $g \in x$. This does not depend on $g$: another element of $x$ is $gk$ with $k \in N$, and $(gk) n (gk)^{-1} = g (k n k^{-1}) g^{-1} = g n g^{-1}$ because $N$ is abelian. Since $N$ is normal, $n \mapsto x \cdot n$ is an automorphism of $N$, the restriction of conjugation by $g$.

*Step 2: a section and its failure.* For each $x \in Q$ choose an element $s(x) \in x$. Then $s(x)s(y)$ lies in the coset $(s(x)N)(s(y)N) = xy$, as does $s(xy)$, so

$$f(x,y) = s(x)\,s(y)\,s(xy)^{-1} \in N, \qquad s(x)\,s(y) = f(x,y)\,s(xy) .$$

The map $s : Q \to G$ is a homomorphism exactly when every $f(x,y)$ is $e$.

*Step 3: the identity satisfied by $f$.* For $x, y, z \in Q$, evaluate $s(x)s(y)s(z)$ in two ways. Grouping the first two factors:

$$s(x)s(y)s(z) = f(x,y)\,s(xy)\,s(z) = f(x,y)\,f(xy,z)\,s(xyz) .$$

Grouping the last two, and moving $f(y,z)$ to the left past $s(x)$ by $s(x) f(y,z) = (s(x) f(y,z) s(x)^{-1})\, s(x)$:

$$s(x)s(y)s(z) = s(x)\,f(y,z)\,s(yz) = (x \cdot f(y,z))\, s(x)\, s(yz) = (x \cdot f(y,z))\, f(x,yz)\, s(xyz) .$$

Cancelling $s(xyz)$ on the right:

$$f(x,y)\, f(xy,z) = (x \cdot f(y,z))\, f(x,yz) \qquad \text{for all } x, y, z \in Q. \qquad (\ast)$$

*Step 4: average over $Q$.* Put $d(x) = \prod_{z \in Q} f(x,z) \in N$. Fix $x$ and $y$ and multiply the equations $(\ast)$ over all $z \in Q$. On the left the factor $f(x,y)$ occurs $m$ times, and the other factors give $d(xy)$. On the right, $\prod_z x \cdot f(y,z) = x \cdot d(y)$ because $n \mapsto x \cdot n$ is a homomorphism, and $\prod_z f(x, yz) = d(x)$ because $z \mapsto yz$ is a bijection of $Q$. So

$$f(x,y)^m\, d(xy) = (x \cdot d(y))\, d(x), \qquad\text{that is}\qquad f(x,y)^m = (x \cdot d(y))\, d(x)\, d(xy)^{-1} . \qquad (\ast\ast)$$

*Step 5: divide by $m$.* Put $u(x) = d(x)^{1/m}$. By Step 0, the $m$-th power of $(x \cdot u(y))\, u(x)\, u(xy)^{-1}$ is $(x \cdot d(y))\, d(x)\, d(xy)^{-1}$, which is $f(x,y)^m$ by $(\ast\ast)$. Since $\rho$ is one-to-one (Step 0, where coprimality entered),

$$f(x,y) = (x \cdot u(y))\, u(x)\, u(xy)^{-1} .$$

*Step 6: the corrected section is a homomorphism.* Put $t(x) = u(x)^{-1} s(x)$. It lies in $x$, since $u(x) \in N$ and $x = N s(x)$. Using $s(x)\, u(y)^{-1} = (x \cdot u(y))^{-1} s(x)$ (Step 1), then Step 2, then Step 5:

$$\begin{aligned}
t(x)\,t(y) &= u(x)^{-1}\, s(x)\, u(y)^{-1}\, s(y) = u(x)^{-1}\, (x \cdot u(y))^{-1}\, s(x)\, s(y) \\
&= u(x)^{-1}\, (x \cdot u(y))^{-1}\, f(x,y)\, s(xy) \\
&= u(x)^{-1}\, (x \cdot u(y))^{-1}\, (x \cdot u(y))\, u(x)\, u(xy)^{-1}\, s(xy) = u(xy)^{-1} s(xy) = t(xy).
\end{aligned}$$

*Step 7: the complement.* Let $H = t(Q)$, a subgroup because $t$ is a homomorphism. If $x \ne y$ then $t(x)$ and $t(y)$ lie in the distinct, hence disjoint, cosets $x$ and $y$, so $t$ is one-to-one and $|H| = m$. An element $t(x)$ of $H$ lies in $N$ only if $x$ is the coset $N$, the identity of $Q$, and then $t(x) = e$ because $t$ is a homomorphism; so $N \cap H = 1$. By the product formula $|NH| = |N| m = |G|$, so $NH = G$, and $H$ is a complement of $N$. This proves part 1.

*Step 8: conjugacy.* Let $H$ and $K$ be complements of $N$. Each meets every coset $x$ in exactly one element: in at most one, since two elements $h, h'$ of $H$ in one coset have $h^{-1}h' \in H \cap N = 1$; and in at least one, since $G = NH$ gives $x = Nh$ for some $h \in H$. Write $h(x)$ and $k(x)$ for the elements of $H$ and $K$ in $x$. Then $x \mapsto h(x)$ is a homomorphism, since $h(x)h(y)$ is an element of $H$ in the coset $xy$, so it is $h(xy)$; likewise for $k$. Use $h$ as the section in Step 1, so $x \cdot n = h(x)\, n\, h(x)^{-1}$, and put $c(x) = k(x)\, h(x)^{-1} \in N$. Then

$$c(xy)\, h(xy) = k(xy) = k(x)\, k(y) = c(x)\, h(x)\, c(y)\, h(y) = c(x)\, (x \cdot c(y))\, h(x)\, h(y) = c(x)\, (x \cdot c(y))\, h(xy),$$

so $c(xy) = c(x)\,(x \cdot c(y))$. Fix $x$ and multiply over all $y \in Q$; with $w = \prod_{y \in Q} c(y)$, and $y \mapsto xy$ a bijection of $Q$, this gives $w = c(x)^m\, (x \cdot w)$, that is $c(x)^m = w\, (x \cdot w)^{-1}$. Put $v = w^{1/m}$. The $m$-th power of $v\,(x \cdot v)^{-1}$ is $w\,(x \cdot w)^{-1} = c(x)^m$, so, $\rho$ being one-to-one (coprimality again, through Step 0), $c(x) = v\, (x \cdot v)^{-1}$. Therefore

$$k(x) = c(x)\, h(x) = v\, h(x)\, v^{-1}\, h(x)^{-1}\, h(x) = v\, h(x)\, v^{-1} .$$

As $x$ runs over $Q$, $h(x)$ runs over $H$ and $k(x)$ over $K$, so $K = v H v^{-1}$ with $v \in N$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.coset]], [[grp.cosets.quotient-group]], [[grp.cosets.product-formula]], [[grp.products.complement]]; Bezout's identity for coprime integers.
*Packaging.* Direct and constructive: from any section it computes a complement, and from any two complements an element of $N$ conjugating one to the other.

<!-- unit: kind=proof id=grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals of=grp.solvable.schur-zassenhaus-abelian-case check=attacked -->
**Proof B of the abelian case: let $G$ act on classes of transversals.**

*Idea.* Measure the difference of two transversals of $N$ by one element of $N$, the product of their differences coset by coset. Call two transversals equivalent when the difference is $e$. Left multiplication by $G$ permutes the classes, and $N$ permutes them regularly, because $n$ changes the difference by $n^m$. A group acting on a set on which a normal subgroup acts regularly is split by any point stabiliser, and the complements are exactly these stabilisers, which are conjugate.

As before, $Q = G/N$, $m = |Q|$, $N$ is abelian, and $\gcd(m, |N|) = 1$.

*Transversals and their difference.* A *transversal* of $N$ is a subset $S$ of $G$ that meets each coset of $N$ in exactly one element; write $S_x$ for the element of $S$ in the coset $x$. For two transversals $S$ and $R$, the elements $S_x$ and $R_x$ lie in the same coset $x = N R_x$, so $S_x R_x^{-1} \in N$. Put

$$\delta(S,R) = \prod_{x \in Q} S_x\, R_x^{-1} \in N .$$

Since $N$ is abelian the product does not depend on the order of the factors, and for transversals $S, R, T$:

$$\delta(S,R)\, \delta(R,T) = \prod_{x} S_x R_x^{-1} R_x T_x^{-1} = \delta(S,T), \qquad \delta(S,S) = e, \qquad \delta(R,S) = \delta(S,R)^{-1} .$$

So the relation $S \sim R$, meaning $\delta(S,R) = e$, is reflexive, symmetric and transitive. Let $\Omega$ be the set of its classes, and $[S]$ the class of $S$.

*$G$ acts on $\Omega$.* For $g \in G$ the set $gS = \lbrace gs : s \in S \rbrace$ is a transversal: left multiplication by $g$ permutes the cosets ($g \cdot x = gx$), so $gS$ meets the coset $x$ exactly in $g S_{g^{-1}x}$; that is, $(gS)_x = g\, S_{g^{-1}x}$. Then, reindexing the product by $x' = g^{-1}x$,

$$\delta(gS, gR) = \prod_x g\, S_{g^{-1}x}\, R_{g^{-1}x}^{-1}\, g^{-1} = g\, \delta(S,R)\, g^{-1},$$

because conjugation by $g$ is an automorphism of the normal subgroup $N$. So $S \sim R$ implies $gS \sim gR$, and $g[S] = [gS]$ is well defined. It is an action ([[grp.actions.action]]): $e S = S$, and $(gh)S = g(hS)$.

*$N$ acts regularly on $\Omega$.* Let $n \in N$. For each coset $x$ we have $n^{-1} x = x$, since $n^{-1} N S_x = N S_x$; so $(nS)_x = n S_x$ and

$$\delta(nS, S) = \prod_x n\, S_x\, S_x^{-1} = n^m .$$

Now take two classes $[S]$ and $[R]$. Then $\delta(nR, S) = \delta(nR, R)\, \delta(R,S) = n^m\, \delta(R,S)$, so $n[R] = [S]$ exactly when $n^m = \delta(R,S)^{-1} = \delta(S,R)$. **Since $\gcd(m, |N|) = 1$, the map $n \mapsto n^m$ is a bijection of $N$ (Step 0 of Proof A); this is the line at which coprimality is used.** So for any two classes there is exactly one $n \in N$ carrying the first to the second: $N$ is transitive on $\Omega$, and the stabiliser in $N$ of every class is $1$. In particular $|\Omega| = |N|$.

*Existence.* Fix $\omega \in \Omega$ and let $G_\omega$ be its stabiliser. For $g \in G$, the class $g\omega$ is $n\omega$ for some $n \in N$, since $N$ is transitive; then $n^{-1}g \in G_\omega$ and $g = n (n^{-1} g) \in N G_\omega$. So $G = N G_\omega$. And $N \cap G_\omega$ is the stabiliser of $\omega$ in $N$, which is $1$. So $G_\omega$ is a complement of $N$, for every $\omega \in \Omega$.

*Conjugacy.* Let $H$ be a complement of $N$. Then $H$ is a transversal (shown in Step 8 of Proof A), and $hH = H$ for $h \in H$, so $H$ fixes the class $[H]$: $H \le G_{[H]}$. By the existence paragraph $G_{[H]}$ is a complement, so it has order $m = |H|$ (lemma on complements by order), and $H = G_{[H]}$. Now let $K$ be another complement. Since $N$ is transitive on $\Omega$, $[K] = n[H]$ for some $n \in N$, and stabilisers along an orbit are conjugate ([[grp.actions.stabilisers-conjugate]]):

$$K = G_{[K]} = G_{n[H]} = n\, G_{[H]}\, n^{-1} = n H n^{-1} . \qquad \blacksquare$$

*Uses.* [[grp.actions.action]], [[grp.actions.stabilisers-conjugate]], [[grp.cosets.coset]], [[grp.cosets.lagrange]] (through Step 0 of Proof A), [[grp.solvable.complement-of-normal-hall-subgroup-by-order]].
*Packaging.* Direct: an action is built, and both halves of the theorem are read off from it.

**Comparing the two proofs.** They are one idea in two packagings. In each, $m$ elements of $N$ are multiplied together, one for each coset, and an $m$-th root is taken; that root is the only place where $\gcd(m, |N|) = 1$ enters (Step 0 and Step 5 of Proof A, again in Step 8; the regularity paragraph of Proof B). Indeed, fixing one transversal $S_0$, with $s(x)$ its element in the coset $x$, identifies $\Omega$ with $N$ by $[S] \mapsto \delta(S, S_0)$, and the action of $g$ becomes $n \mapsto (g n g^{-1})\, \delta(gS_0, S_0)$. Writing $g = n_0 s(y)$ with $n_0 \in N$ and $y = gN$, one finds $g\, s(y^{-1}x) = n_0 f(y, y^{-1}x)\, s(x)$, so $\delta(gS_0, S_0) = n_0^m \prod_{z \in Q} f(y, z) = n_0^m d(y)$, with $f$ and $d$ as in Proof A. So Proof B is Proof A's averaging made into an action. Both use that $N$ is abelian where the $m$ factors are multiplied: the product over $Q$ must not depend on the order of its factors, and must turn $(\ast)$ or $\delta(S,R)\delta(R,T) = \delta(S,T)$ into an identity. Proof A needs it at two further places, which Proof B avoids: in Step 1, so that $x \cdot n$ does not depend on the element of the coset $x$ chosen and $Q$ acts on $N$; and in Step 0, so that $n \mapsto n^m$ is a homomorphism and $m$-th roots can be taken factor by factor, as Steps 5 and 8 do.

The packagings differ in what they show and hide. Proof A is explicit: from a section it computes a complement (the example [[grp.solvable.eg-averaging-a-section-in-a4]] runs it by hand), and its identity $(\ast)$ is the identity of factor sets, so it is the form that generalises to the theory of extensions ([[grp.extensions.factor-set]]) and to the averaging in Maschke's theorem ([[grp.extensions.maschke]]). But it proves conjugacy by a second, separate computation. Proof B hides the formulas and gains structure: existence and conjugacy come at one stroke, as "every point stabiliser is a complement" and "stabilisers along an orbit are conjugate"; and it shows why the number of complements divides $|N|$: the map $\omega \mapsto G_\omega$ from $\Omega$ onto the set of complements is compatible with the action of $N$, so the complements form one orbit of $N$ (compare the regular actions in the pair and Exercise 6).

<!-- unit: kind=proof id=grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument of=grp.solvable.schur-zassenhaus check=attacked -->
**Proof of the Schur–Zassenhaus theorem: reduce to the abelian case by the Frattini argument.**

*Idea.* Induct on $|G|$. Take a Sylow subgroup $P$ of $N$. If $P$ is not normal in $G$, the Frattini argument puts all the needed information inside the proper subgroup $N_G(P)$. If $P$ is normal, its centre $Z$ is a non-trivial abelian normal subgroup of $G$ inside $N$; a complement of $N/Z$ in $G/Z$ lifts to a subgroup $K$ in which $Z$ is an abelian normal Hall subgroup, and the abelian case finishes.

The proof is by strong induction on $|G|$ ([[tech.induct-on-the-order]]): assume that for every finite group $G_1$ with $|G_1| < |G|$, every normal Hall subgroup of $G_1$ has a complement in $G_1$. Let $N$ be a normal Hall subgroup of $G$ and $m = [G:N]$. If $N = 1$, then $G$ is a complement. So let $N \ne 1$, let $p$ be a prime dividing $|N|$, and let $P$ be a Sylow $p$-subgroup of $N$ ([[grp.sylow.existence]]); $P \ne 1$. By the lemma on complements by order, it is enough to find a subgroup of $G$ of order $m$.

By the Frattini argument ([[grp.sylow.frattini-argument]]), since $N \trianglelefteq G$ and $P$ is a Sylow subgroup of $N$, $G = N L$ with $L = N_G(P)$. The subgroup $N \cap L$ is normal in $L$, being the intersection with $L$ of the normal subgroup $N$ of $G$. By the second isomorphism theorem $L/(N \cap L) \cong LN/N = G/N$, so $[L : N \cap L] = m$; and $|N \cap L|$ divides $|N|$, so it is coprime to $m$. Thus $N \cap L$ is a normal Hall subgroup of $L$.

*Case 1: $L \ne G$.* Then $|L| < |G|$, and by the induction hypothesis $N \cap L$ has a complement $H$ in $L$. By the lemma on complements by order, applied in $L$, $|H| = [L : N \cap L] = m$. So $H$ is a subgroup of $G$ of order $m$, and is a complement of $N$ in $G$.

*Case 2: $L = G$, that is, $P \trianglelefteq G$.* Let $Z = Z(P)$. It is non-trivial, because $P$ is a non-trivial $p$-group ([[grp.pgroups.centre-nontrivial]]). It is characteristic in $P$ (an automorphism of $P$ maps central elements to central elements), and $P$ is normal in $G$, so $Z$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]). It is abelian, and $Z \le P \le N$.

In $\bar G = G/Z$, the subgroup $\bar N = N/Z$ is normal, of order $|N|/|Z|$, which divides $|N|$, and of index $[G:N] = m$. So $\bar N$ is a normal Hall subgroup of $\bar G$, and $|\bar G| < |G|$ because $Z \ne 1$. By the induction hypothesis $\bar N$ has a complement in $\bar G$, of order $m$. By the correspondence theorem ([[grp.homs.correspondence]]) it is $K/Z$ for a subgroup $K$ with $Z \le K \le G$, and $|K| = m|Z|$.

In $K$, the subgroup $Z$ is normal (it is normal in $G$), abelian, and of index $m$, which is coprime to $|Z|$ because $|Z|$ divides $|N|$. By the abelian case ([[grp.solvable.schur-zassenhaus-abelian-case]]) $Z$ has a complement $H$ in $K$, and $|H| = [K:Z] = m$. So $H$ is a subgroup of $G$ of order $m$, and is a complement of $N$ in $G$.

In both cases $N$ has a complement, which completes the induction. Finally, $G$ is the internal semidirect product of $N$ by $H$ ([[grp.products.internal-semidirect-product]]), and $H \cong G/N$ by the map $h \mapsto hN$, which is one-to-one because $H \cap N = 1$ and onto because $NH = G$. $\blacksquare$

*Uses.* [[grp.solvable.complement-of-normal-hall-subgroup-by-order]], [[grp.solvable.schur-zassenhaus-abelian-case]], [[grp.sylow.existence]], [[grp.sylow.frattini-argument]], [[grp.homs.second-isomorphism]], [[grp.pgroups.centre-nontrivial]], [[grp.homs.characteristic-subgroup]], [[grp.homs.correspondence]], [[grp.products.internal-semidirect-product]].
*Packaging.* Strong induction on $|G|$, with two cases. The same argument can be packaged as a minimal counterexample (a least group in which some normal Hall subgroup has no complement must have every Sylow subgroup of $N$ normal in $G$, and then $Z(P)$ gives a contradiction); that is the same idea, not a second proof.

*Where coprimality is used.* Three times: to see that $N \cap L$, $N/Z$ and $Z$ are again Hall subgroups of $L$, $G/Z$ and $K$, so that the induction hypothesis and the abelian case apply; inside the abelian case at its $m$-th root; and in the lemma on complements by order, to turn "order $m$" into "complement". The Frattini argument itself does not need it.

*Why only one proof is given.* Every standard proof of existence for non-abelian $N$ goes through an abelian normal subgroup of $G$ inside $N$ and a reduction to the abelian case; the choices are only in how that subgroup is reached. Here it is reached through a Sylow subgroup and its centre, which works for any $N$. When $N$ is solvable one could instead take the last non-trivial term of the derived series of $N$, as in part (a) of the conjugacy proof; that is a variation of the same reduction.

<!-- unit: kind=proof id=grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow of=grp.solvable.schur-zassenhaus-conjugacy check=attacked -->
**Proof of the conjugacy theorem: induct through an abelian piece of $N$, or through a Sylow subgroup of a piece of $G/N$.**

*Idea.* In case (a), divide by an abelian characteristic subgroup $A$ of $N$: the images of two complements are conjugate in $G/A$ by induction, which puts both complements inside one group $KA$, where the abelian case applies to $A$. In case (b), a minimal normal subgroup $M/N$ of $G/N$ has prime power order; the traces of two complements on $M$ are Sylow subgroups of $M$, so after conjugating they coincide, both complements normalise that common trace $R$, and induction applies in $N_G(R)$ or in $G/R$.

Both parts are by strong induction on $|G|$. In each, $N$ is a normal Hall subgroup of $G$, $m = [G:N]$, and $H$ and $K$ are complements of $N$. Once $H$ and $K$ are shown to be conjugate by some $g \in G$, they are conjugate by an element of $N$: write $g = n h$ with $n \in N$ and $h \in H$ (possible as $G = NH$); then $K = g H g^{-1} = n (h H h^{-1}) n^{-1} = n H n^{-1}$.

Two facts are used repeatedly. (i) A conjugate $xHx^{-1}$ of a complement is a complement: it has order $m$ (lemma on complements by order). (ii) If $L \le G$ and $L \cap N$ is a normal Hall subgroup of $L$ of index $m$, then every subgroup of $L$ of order $m$ is a complement of $L \cap N$ in $L$, by the same lemma applied in $L$.

*Part (a): $N$ is solvable.* Assume the statement for every finite group $G_1$ with $|G_1| < |G|$ and every solvable normal Hall subgroup $N_1$ of $G_1$: any two complements of $N_1$ in $G_1$ are conjugate in $G_1$. If $N$ is abelian, the abelian case applies. Otherwise let $k$ be the derived length of $N$, so $k \ge 2$, and let $A = N^{(k-1)}$, the last non-trivial term of the derived series of $N$. Then $A \ne 1$, $A$ is abelian because $A' = N^{(k)} = 1$, and $A$ is characteristic in $N$ ([[grp.solvable.derived-series-functorial]]), hence normal in $G$ ([[grp.homs.characteristic-subgroup]]).

Pass to $\bar G = G/A$, of order less than $|G|$. The subgroup $N/A$ is normal in $\bar G$, of order dividing $|N|$ and of index $m$, so it is a normal Hall subgroup, and it is solvable as a quotient of $N$ ([[grp.solvable.closure-properties]]). The subgroup $HA/A$ is a complement of $N/A$: the product $(N/A)(HA/A) = NHA/A = G/A$; and, by Dedekind's law ([[grp.cosets.dedekind-law]]) with $A \le N$, $HA \cap N = A(H \cap N) = A$, so $(HA/A) \cap (N/A) = (HA \cap N)/A$ is trivial. Likewise $KA/A$ is a complement. By the induction hypothesis there is $g \in G$ with $(gA)(HA/A)(gA)^{-1} = KA/A$, that is $g H g^{-1} A = KA$, using $gAg^{-1} = A$ and the correspondence theorem. In particular $g H g^{-1} \le KA$.

Now work in $L = KA$. Here $A$ is normal and abelian, $K \cap A \le K \cap N = 1$, so $|L| = |K||A| = m|A|$ by the product formula ([[grp.cosets.product-formula]]), and $[L:A] = m$ is coprime to $|A|$. Both $K$ and $gHg^{-1}$ are subgroups of $L$ of order $m$, so both are complements of $A$ in $L$ (lemma on complements by order, applied in $L$ to $A$). By the abelian case there is $y \in L$ with $K = y (gHg^{-1}) y^{-1} = (yg) H (yg)^{-1}$. So $H$ and $K$ are conjugate in $G$.

*Part (b): $G/N$ is solvable.* Assume the statement for every finite group $G_1$ with $|G_1| < |G|$ and every normal Hall subgroup $N_1$ of $G_1$ with $G_1/N_1$ solvable: any two complements of $N_1$ in $G_1$ are conjugate in $G_1$. If $G = N$ then $H = K = 1$. Otherwise $G/N$ is a non-trivial solvable group. Let $M/N$ be a minimal normal subgroup of $G/N$; by the correspondence theorem $N \le M \trianglelefteq G$. By [[grp.solvable.minimal-normal-elementary-abelian]], $M/N$ is an elementary abelian $q$-group for a prime $q$; all that is used is that $|M/N| = q^b$ with $b \ge 1$. Since $q$ divides $|G/N| = m$, $q$ does not divide $|N|$.

By Dedekind's law with $N \le M$, $M = M \cap NH = N (M \cap H)$, and $N \cap (M \cap H) = 1$, so $|M \cap H| = |M|/|N| = q^b$. As $q$ does not divide $|N|$, the highest power of $q$ dividing $|M| = |N| q^b$ is $q^b$, so $M \cap H$ is a Sylow $q$-subgroup of $M$; so is $M \cap K$, by the same argument. By Sylow's theorem ([[grp.sylow.conjugacy]]) there is $x \in M$ with $x (M \cap H) x^{-1} = M \cap K$. Put $H_1 = x H x^{-1}$, a complement of $N$ by fact (i). Since $M$ is normal, $M \cap H_1 = x(M \cap H)x^{-1} = M \cap K$. Call this subgroup $R$. It is non-trivial, of order $q^b$, and it is normal in $H_1$ and in $K$, being the intersection of each with the normal subgroup $M$.

Let $L = N_G(R)$. Then $H_1 \le L$ and $K \le L$.

- *If $L \ne G$.* By Dedekind's law with $H_1 \le L$, $L = L \cap N H_1 = (L \cap N) H_1$, and $(L \cap N) \cap H_1 = 1$; so $H_1$ is a complement of $L \cap N$ in $L$, and $[L : L \cap N] = |H_1| = m$. The subgroup $L \cap N$ is normal in $L$ and its order divides $|N|$, so it is a normal Hall subgroup of $L$; and $L/(L \cap N) \cong H_1 \cong G/N$ is solvable. Also $K \le L$ has order $m$, so it too is a complement of $L \cap N$ in $L$ (fact (ii)). As $|L| < |G|$, the induction hypothesis gives $y \in L$ with $y H_1 y^{-1} = K$.
- *If $L = G$.* Then $R \trianglelefteq G$; pass to $\hat G = G/R$, of order less than $|G|$ because $R \ne 1$. Since $R \le H_1$, $N \cap R = 1$, so $|NR| = |N||R|$ by the product formula, and $NR/R$ is a normal subgroup of $\hat G$ (as $N$ and $R$ are normal in $G$) of order $|NR|/|R| = |N|$ and index $|G|/(|N||R|) = m/q^b$, coprime to $|N|$: a normal Hall subgroup. Its quotient $\hat G/(NR/R) \cong G/NR$ is a quotient of $G/N$, hence solvable. The subgroups $H_1/R$ and $K/R$ have order $m/q^b$, so they are complements of $NR/R$ in $\hat G$ (lemma on complements by order, applied in $\hat G$). By the induction hypothesis there is $g \in G$ with $(gR)(H_1/R)(gR)^{-1} = K/R$; since both $g H_1 g^{-1}$ and $K$ contain $R$, the correspondence theorem gives $g H_1 g^{-1} = K$.

In both sub-cases $K$ is conjugate to $H_1 = xHx^{-1}$, hence to $H$. This completes the induction. $\blacksquare$

*Uses.* [[grp.solvable.schur-zassenhaus-abelian-case]], [[grp.solvable.complement-of-normal-hall-subgroup-by-order]], [[grp.solvable.derived-series-functorial]], [[grp.solvable.closure-properties]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.homs.characteristic-subgroup]], [[grp.homs.correspondence]], [[grp.cosets.dedekind-law]], [[grp.cosets.product-formula]], [[grp.sylow.conjugacy]].
*Packaging.* Two strong inductions on $|G|$, with two sub-cases in part (b). The ideas of the two parts differ: part (a) reduces to the abelian case through an abelian characteristic subgroup of $N$, and never uses Sylow's theorems; part (b) never uses the abelian case and works with a Sylow subgroup of a minimal normal subgroup of $G/N$ instead. Part (b) uses nothing beyond Sylow's conjugacy theorem and the fact that a minimal normal subgroup of a solvable group has prime power order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-normal-hall-subgroups-of-small-groups check=attacked,script -->
**Example: the normal Hall subgroups of $S_3$, $A_4$, $D_n$ and $S_4$, with their complements.** In each group, $1$ and the group itself are normal Hall subgroups, with complements the whole group and $1$; only the others are listed.

- *$S_3$.* The normal subgroups are $1$, $A_3$ and $S_3$. $A_3$ has order $3$ and index $2$, so it is a normal Hall subgroup. Its complements are the subgroups of order $2$: $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$, one conjugacy class.
- *$A_4$.* The normal subgroups are $1$, $V_4$ and $A_4$ ([[grp.zoo.a4-normal-subgroups]]). $V_4$ is a normal Hall subgroup ($\gcd(4,3) = 1$), with the four subgroups of order $3$ as complements, one conjugacy class (Case 2 of the pair).
- *$S_4$.* The normal subgroups are $1$, $V_4$, $A_4$ and $S_4$ ([[grp.zoo.s4-normal-series]]). Since $\gcd(4, 6) = 2$ and $\gcd(12, 2) = 2$, neither $V_4$ nor $A_4$ is a Hall subgroup. **$S_4$ has no normal Hall subgroup other than $1$ and $S_4$**, so the theorem of this lesson says nothing about it. (Both $V_4$ and $A_4$ do have complements, $S_3$ and $\langle (1\,2) \rangle$; coprimality is sufficient, not necessary.)
- *$D_n$, $n \ge 3$*, with rotation $r$ of order $n$ and reflection $s$. By [[grp.zoo.dn-normal-subgroups]] the normal subgroups are the rotation subgroups $\langle r^{n/k} \rangle$, of order $k$ for each divisor $k$ of $n$; $D_n$ itself; and, for $n$ even, two subgroups of order $n$ and index $2$, which are not Hall because $n$ is even. The rotation subgroup of order $k$ has index $2n/k$. Writing $d = n/k$, it is a Hall subgroup exactly when $\gcd(k, 2d) = 1$, that is, **when $k$ is odd and $\gcd(k, n/k) = 1$**.

  For such $k > 1$, put $N_k = \langle r^{d} \rangle$. A complement has order $2d$. It cannot consist of rotations: the rotations form a cyclic group of order $n$, which has a subgroup of order $2d$ only if $2d$ divides $n = dk$, and $k$ is odd. So it contains a reflection, and by [[grp.zoo.dn-subgroups]] the subgroups of order $2d$ containing a reflection are $\langle r^{k}, s r^i \rangle$, for $0 \le i < k$. Each meets $N_k$ only in $e$: its rotations form $\langle r^k \rangle$, of order $d$, and a rotation in both $\langle r^k \rangle$ and $\langle r^d \rangle$ has order dividing $\gcd(d, k) = 1$. So **$N_k$ has exactly $k$ complements, $\langle r^k, s r^i \rangle$ for $0 \le i < k$**. They are conjugate, as the abelian case predicts: $r^j s = s r^{-j}$ gives $r^j (s r^i) r^{-j} = s r^{i - 2j}$, so conjugation by $r^j$ carries $\langle r^k, s r^i \rangle$ to $\langle r^k, s r^{i-2j} \rangle$, and $i - 2j$ runs through all residues modulo $k$ as $j$ does, $2$ being invertible modulo the odd number $k$.

  For example: $D_5$ has $N_5$, the rotations, with $5$ complements (Case 1 of the pair); $D_6$ has $N_3 = \langle r^2 \rangle$, with the $3$ complements $\langle r^3, s r^i \rangle \cong V_4$; $D_4$ has none; $D_9$ has only $N_9$ ($k = 3$ fails, as $\gcd(3,3) = 3$); $D_{15}$ has $N_3$, $N_5$ and $N_{15}$, with $3$, $5$ and $15$ complements.

The script lists the normal subgroups and complements of $S_3$, $A_4$ and $S_4$, and of $D_n$ for $3 \le n \le 15$, and checks every count and the single conjugacy class in each case.

<!-- unit: kind=example id=grp.solvable.eg-averaging-a-section-in-a4 check=attacked,script -->
**Example: running both proofs of the abelian case in $A_4$.** Let $G = A_4$ and $N = V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, so $m = 3$. Every element of $V$ satisfies $n^2 = e$, hence $n^3 = n$: the cube map is the identity on $V$, and $n^{1/3} = n$.

The three cosets are $V$, and, with $a = (1\,2\,3)$,

$$aV = \lbrace (1\,2\,3), (1\,3\,4), (2\,4\,3), (1\,4\,2) \rbrace, \qquad a^2V = \lbrace (1\,3\,2), (1\,4\,3), (2\,3\,4), (1\,2\,4) \rbrace .$$

Write $1, x, x^2$ for $V, aV, a^2V$. Choose the section $s(1) = e$, $s(x) = (1\,2\,3)$, $s(x^2) = (1\,2\,4)$; it is not a homomorphism, since $s(x)^2 = (1\,3\,2) \ne s(x^2)$.

*The factor set.* Since $s(1) = e$, $f(1, y) = f(y, 1) = e$. The other four values, computed right to left:

$$\begin{aligned}
f(x,x) &= (1\,2\,3)(1\,2\,3)(1\,2\,4)^{-1} = (1\,3\,2)(1\,4\,2) = (1\,4)(2\,3), \\
f(x,x^2) &= (1\,2\,3)(1\,2\,4)\, s(1)^{-1} = (1\,3)(2\,4), \\
f(x^2,x) &= (1\,2\,4)(1\,2\,3)\, s(1)^{-1} = (1\,4)(2\,3), \\
f(x^2,x^2) &= (1\,2\,4)(1\,2\,4)(1\,2\,3)^{-1} = (1\,4\,2)(1\,3\,2) = (1\,3)(2\,4).
\end{aligned}$$

*Averaging.* $d(1) = e$, and $d(x) = f(x,1) f(x,x) f(x,x^2) = (1\,4)(2\,3) \cdot (1\,3)(2\,4) = (1\,2)(3\,4)$, and likewise $d(x^2) = (1\,4)(2\,3)\cdot(1\,3)(2\,4) = (1\,2)(3\,4)$. The cube roots are $u = d$. One instance of Step 5 of Proof A: $x \cdot u(x) = (1\,2\,3)(1\,2)(3\,4)(1\,2\,3)^{-1} = (1\,4)(2\,3)$ (relabel $1 \to 2 \to 3 \to 1$), and $(1\,4)(2\,3) \cdot u(x) \cdot u(x^2)^{-1} = (1\,4)(2\,3) = f(x,x)$, as it should be. The script checks the identity $(\ast)$ and Steps 4 and 5 for all $x, y, z$.

*The corrected section.* $t(1) = e$, $t(x) = (1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$, $t(x^2) = (1\,2)(3\,4)(1\,2\,4) = (2\,3\,4)$. Now $t(x)^2 = (2\,3\,4) = t(x^2)$ and $t(x)t(x^2) = e$: $t$ is a homomorphism, and its image $H = \lbrace e, (2\,4\,3), (2\,3\,4) \rbrace$ is the stabiliser of $1$, a complement of $V$.

*Conjugacy.* Take the complement $K = \langle (1\,2\,3) \rangle$, the stabiliser of $4$. The elements of $H$ and $K$ in the cosets $x, x^2$ are $h(x) = (2\,4\,3)$, $k(x) = (1\,2\,3)$, $h(x^2) = (2\,3\,4)$, $k(x^2) = (1\,3\,2)$. So

$$c(x) = (1\,2\,3)(2\,4\,3)^{-1} = (1\,2)(3\,4), \qquad c(x^2) = (1\,3\,2)(2\,3\,4)^{-1} = (1\,3)(2\,4),$$

$c(1) = e$, and $w = c(1)c(x)c(x^2) = (1\,4)(2\,3)$, with cube root $v = w$. Step 8 of Proof A predicts $K = vHv^{-1}$; indeed $v$ sends $1$ to $4$, so it conjugates the stabiliser of $1$ to the stabiliser of $4$.

*Proof B.* A transversal picks one element from each of the three cosets, so there are $4^3 = 64$ transversals. The script sorts them by the relation $\delta(S,R) = e$ and finds $4 = |V|$ classes of $16$ transversals each; the stabilisers in $A_4$ of the four classes are exactly the four subgroups of order $3$; and $\delta(nS, S) = n^3 = n$ for $n \in V$.

<!-- unit: kind=example id=grp.solvable.eg-sl2-f3-complement-of-q8 check=attacked,script -->
**Example: a non-abelian normal Hall subgroup, $Q_8$ in $SL_2(\mathbb{F}_3)$.** Let $G = SL_2(\mathbb{F}_3)$, the $2 \times 2$ matrices of determinant $1$ over the field of three elements, a group of order $24$ ([[grp.zoo.sl2-f3]]). Put

$$i = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix},\qquad j = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix},\qquad u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}.$$

Then $i^2 = j^2 = -I$ and $ij = -ji$, and $\langle i, j \rangle = \lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ with $k = ij$ is a quaternion group $Q$ of order $8$. It consists of $\pm I$ and the six matrices of trace $0$ in $G$. It is the only subgroup of $G$ of order $8$, so it is a normal Sylow $2$-subgroup, and $\gcd(8, 3) = 1$: $Q$ is a **non-abelian** normal Hall subgroup. Its complements are the subgroups of order $3$. The matrix $u$ has order $3$, since $u^3 = \begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix} = I$; $G$ has eight elements of order $3$, so four subgroups of order $3$, and these are its Sylow $3$-subgroups, all conjugate ([[grp.sylow.conjugacy]]). So $Q$ has exactly four complements, one conjugacy class.

*The proof of existence, run on this example.* $N = Q$ is a $2$-group, so $p = 2$ and $P = Q$, which is normal in $G$: Case 2 of the proof. Its centre is $Z = \lbrace \pm I \rbrace$, which is also the centre of $G$. The quotient $G/Z$ has order $12$ (it is isomorphic to $A_4$, [[grp.zoo.eg-a4-as-psl2-f3]]), and $Q/Z$ is a Klein four-group, a normal Hall subgroup of it, since every element of $Q$ squares into $Z$. A complement of $Q/Z$ in $G/Z$ is the image of $\langle u \rangle$; its preimage is $K = \langle u \rangle Z$, of order $6$, and cyclic, since $-u$ has order $6$ ($-I$ is central of order $2$ and $u$ has order $3$). In $K$, the abelian normal subgroup $Z$ of order $2$ and index $3$ has a complement, and since a cyclic group has only one subgroup of order $3$, it is $H = \langle u \rangle$. So the proof returns $H = \langle u \rangle$.

*How $H$ acts on $Q$.* Conjugation by $u$ permutes the three pairs $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ cyclically, so the only elements of $Q$ commuting with $u$ are $\pm I$: $C_Q(H) = Z$. This agrees with the count of Exercise 6, $[Q : C_Q(H)] = 8/2 = 4$ complements. The complements are not normal, so $G$ is a semidirect product $Q \rtimes C_3$ that is not direct.

<!-- unit: kind=example id=grp.solvable.eg-groups-of-order-42-are-semidirect check=attacked,script -->
**Example: every group of order $42$ is a semidirect product of $C_7$ by a group of order $6$.** Let $|G| = 42 = 2 \cdot 3 \cdot 7$. The number of Sylow $7$-subgroups divides $6$ and is congruent to $1$ modulo $7$ ([[grp.sylow.counting]]); the only such divisor is $1$. So the Sylow $7$-subgroup $P$ is normal, of order $7$ and index $6$, and $\gcd(7, 6) = 1$. By the Schur–Zassenhaus theorem $P$ has a complement $H$ of order $6$, and

$$G \cong P \rtimes H,$$

with $H$ acting on $P$ by conjugation ([[grp.products.internal-semidirect-product]]). Here $P$ is abelian, so by the abelian case all complements are conjugate. A group of order $6$ is $C_6$ or $S_3$ ([[grp.sylow.order-pq]]), and the action is a homomorphism from $H$ to $\operatorname{Aut}(P) \cong (\mathbb{Z}/7)^\times$, which is cyclic of order $6$ ([[grp.homs.aut-of-cyclic]]).

Six actions give six groups, which the script builds as $C_7 \rtimes H$ and tells apart by the order of the centre and the number of elements of order $2$:

| $H$ | image of the action | the group | order of centre | elements of order $2$ |
|---|---|---|---|---|
| $C_6$ | trivial | $C_{42}$ | $42$ | $1$ |
| $C_6$ | order $2$ | $C_3 \times D_7$ | $3$ | $7$ |
| $C_6$ | order $3$ | $C_2 \times (C_7 \rtimes C_3)$ | $2$ | $1$ |
| $C_6$ | order $6$ | the affine group of $\mathbb{F}_7$ | $1$ | $7$ |
| $S_3$ | trivial | $C_7 \times S_3$ | $7$ | $3$ |
| $S_3$ | order $2$ | $D_{21}$ | $1$ | $21$ |

That there are no others needs more than this lesson: two homomorphisms $H \to \operatorname{Aut}(P)$ that differ by an automorphism of $H$ give isomorphic groups ([[grp.products.semidirect-isomorphism-criterion]]). With that criterion, a homomorphism from $C_6$ is fixed up to isomorphism by the order $d \in \lbrace 1, 2, 3, 6 \rbrace$ of its image ($\operatorname{Aut}(P)$ is cyclic, so it has exactly one subgroup of each order $d$ dividing $6$, and homomorphisms whose images have the same order have the same image; two homomorphisms with the same image send a generator to two generators of the same cyclic group of order $d$, which differ by a power $j$ coprime to $d$; $j$ can be chosen coprime to $6$, and then $x \mapsto x^j$ is an automorphism of $C_6$ carrying one homomorphism to the other), and a homomorphism from $S_3$ to the abelian group $\operatorname{Aut}(P)$ kills $A_3 = S_3'$, so it is trivial or has image of order $2$; and there is exactly one with image of order $2$, since it factors through $S_3/A_3 \cong C_2$ and $\operatorname{Aut}(P)$ has a single element of order $2$, namely $-1$. The point of the example for this lesson is the first paragraph: the complement exists, and so the classification reduces to a list of actions.

<!-- unit: kind=false-statement id=grp.solvable.false-normal-subgroup-has-complement check=attacked,script -->
**False: "every normal subgroup of a finite group has a complement."**

*Why it is tempting.* It holds in every example above, and in an abelian group of square-free order every subgroup is a direct factor.

*Witness.* $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition modulo $4$, with $N = \lbrace 0, 2 \rbrace$. A complement would have order $2$ and meet $N$ only in $e$; but the only element of order $2$ in $C_4$ is $2 \in N$. A second witness is $Q_8$ with $N = Z(Q_8) = \lbrace \pm 1 \rbrace$: a complement would have order $4$, so would contain an element of order $2$, and the only element of order $2$ in $Q_8$ is $-1 \in N$. In both, the order and the index of $N$ are both even. $C_4$ is a smallest witness: a group of order at most $3$ has no normal subgroup other than $1$ and itself, and in $V_4$ every subgroup of order $2$ has a complement.

*Where the argument fails.* At the $m$-th root, Step 0 of Proof A. In $C_4$, $m = 2$, and doubling sends both elements of $N$ to $0$: the map $n \mapsto n^m$ is not onto. With the section $s(N) = 0$, $s(1 + N) = 1$, written additively, the factor set has $f(1+N, 1+N) = 1 + 1 - 0 = 2$, and $d(1 + N) = 2$ has no "half" in $N$ (Exercise 11). In Proof B, every $n \in N$ has $n^m = e$, so $N$ fixes every class of transversals instead of acting regularly.

<!-- unit: kind=false-statement id=grp.solvable.false-complements-conjugate-without-coprimality check=attacked,script -->
**False: "if a normal subgroup has a complement, all its complements are conjugate."**

*Why it is tempting.* The abelian case says exactly this for an abelian normal subgroup, and the hypothesis on orders looks like a technical convenience.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ with $N = \langle a \rangle$. The complements are the subgroups of order $2$ other than $N$: $\langle b \rangle$ and $\langle ab \rangle$. Since $V_4$ is abelian, conjugation fixes every subgroup, so these two complements are not conjugate. Here $N$ is abelian; only coprimality has been dropped ($|N| = 2 = [G:N]$). This is a smallest witness: a witness needs $|N| \ge 2$ and $[G:N] \ge 2$ with a common prime factor, so $|G| \ge 4$, and in $C_4$ the subgroup of order $2$ has no complement. In $D_4$, the rotation subgroup $\langle r \rangle$ has four complements in two classes ([[grp.products.false-complements-conjugate]]).

*Where the argument fails.* At Step 8 of Proof A. With $H = \langle b \rangle$ and $K = \langle ab \rangle$, the non-identity coset $x = bN$ has $h(x) = b$ and $k(x) = ab$, so $c(x) = ab\,b^{-1} = a$ and $w = a$. A square root $v$ of $a$ in $N$ would be needed, and every element of $N$ squares to $e$.

<!-- unit: kind=false-statement id=grp.solvable.false-hall-subgroup-has-normal-complement check=attacked,script -->
**False: "a Hall subgroup $H$ of a finite group $G$ has a normal complement: a normal subgroup $K$ with $HK = G$ and $H \cap K = 1$."**

*Why it is tempting.* It reverses the roles in the Schur–Zassenhaus theorem, which gives a complement to a normal Hall subgroup; one expects the same with the normal subgroup on the other side.

*Witness.* $G = S_4$ and $H$ a Sylow $3$-subgroup, of order $3$ and index $8$, a Hall subgroup. A normal complement would be a normal subgroup of order $8$, and the normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.zoo.s4-normal-series]]). There are subgroups of order $8$, the three Sylow $2$-subgroups, and each is a complement of $H$ in the sense $HK = G$, $H \cap K = 1$; none is normal. A smaller witness is $S_3$ with $H = A_3$, a normal Hall subgroup: a normal complement would be a normal subgroup of order $2$, and $S_3$ has none. $S_3$ is a smallest witness. Every group of order less than $6$ is abelian, and in an abelian group a Hall subgroup is normal, so by the Schur–Zassenhaus theorem it has a complement, which is normal because the group is abelian.

*Where the argument fails.* Schur–Zassenhaus produces a complement of the *normal* subgroup, and says nothing about whether it is normal ([[grp.solvable.false-complement-of-normal-hall-subgroup-is-normal]]). Whether a Hall subgroup, for example a Sylow subgroup, has a normal complement is a different question, answered under extra hypotheses by Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]): a Sylow $p$-subgroup in the centre of its normaliser has a normal complement. In $S_4$ the normaliser of a Sylow $3$-subgroup is a copy of $S_3$, in whose centre it does not lie.

<!-- unit: kind=false-statement id=grp.solvable.false-complement-of-normal-hall-subgroup-is-normal check=attacked,script -->
**False: "a complement of a normal Hall subgroup is normal, so $G$ is the direct product of $N$ and the complement."**

*Why it is tempting.* $N$ is normal, $N \cap H = 1$, $NH = G$ and the orders are coprime; for a direct product one seems to need very little more.

*Witness.* $S_3$ with $N = A_3$ and $H = \langle (1\,2) \rangle$. Conjugating by $(1\,3)$ gives $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$ (relabel $1 \leftrightarrow 3$), which is not in $H$. A smallest witness, since every group of order less than $6$ is abelian.

*Where the argument fails.* The internal direct product needs both factors normal ([[grp.products.internal-direct-product]]). A complement $H$ is normal exactly when it centralises $N$: if $H$ is normal, then $[n,h] \in N \cap H = 1$ for $n \in N$, $h \in H$; if $H$ centralises $N$, then $N$ and $H$ both normalise $H$, so $G = NH$ does. In $S_3$ the element $(1\,2)$ inverts $A_3$ instead of centralising it.

<!-- unit: kind=false-statement id=grp.solvable.false-hall-subgroup-has-complement check=attacked,script -->
**False: "every Hall subgroup $H$ of a finite group $G$ has a complement: a subgroup $K$, normal or not, with $HK = G$ and $H \cap K = 1$."**

*Why it is tempting.* It is the Schur–Zassenhaus theorem with "normal" dropped. In a solvable group it is true: a Hall $\pi$-subgroup $H$ and a Hall $\pi'$-subgroup $K$, which exists by Hall's theorem ([[grp.solvable.hall-existence]]), have coprime orders, so $H \cap K = 1$ and $|HK| = |H||K| = |G|$.

*Witness.* $G = A_5$ and $H$ a Sylow $3$-subgroup, of order $3$ and index $20$. A complement would have order $20$. But $A_5$ has no subgroup of order $20$: such a subgroup would be maximal or lie in a maximal subgroup, and the maximal subgroups of $A_5$ have orders $12$, $10$ and $6$ ([[grp.solvable.eg-maximal-subgroups-of-a5]]), none of them $20$ or a multiple of $20$. A Sylow $2$-subgroup of $A_5$ (order $4$, index $15$) has no complement either, since $A_5$ has no subgroup of order $15$; a Sylow $5$-subgroup does, namely $A_4$. Granting Hall's theorem from lesson 8, $A_5$ is a smallest witness: every group of order less than $60$ is solvable ([[grp.solvable.order-below-60-solvable]]), where the statement is true, and $A_5$ is the only non-solvable group of order $60$ ([[grp.solvable.smallest-nonsolvable-group]]).

*Where the argument fails.* The existence proof uses the normality of $N$ twice: in the Frattini argument, which needs $G$ to permute the Sylow subgroups of $N$ by conjugation, and in passing to the quotient $G/Z$. A Sylow $3$-subgroup of the simple group $A_5$ is not normal, and $A_5$ has no non-trivial proper quotient.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each group $G$ and normal subgroup $N$, say whether $N$ is a normal Hall subgroup, and if it is, give the number of complements of $N$ and the number of their conjugacy classes.

(a) $G = C_{12} = \mathbb{Z}/12$ and $N = \lbrace 0, 3, 6, 9 \rbrace$.
(b) $G = S_3 \times C_3$ and $N = A_3 \times C_3$.
(c) $G = D_4$ and $N = \langle r \rangle$, the rotations.
(d) $G$ the group of maps $x \mapsto ax + b$ of $\mathbb{F}_5$ with $a \ne 0$, of order $20$, and $N$ the translations $x \mapsto x + b$.

<details>
<summary>Solution</summary>

(a) $|N| = 4$ and $[G:N] = 3$, so $N$ is a normal Hall subgroup ($G$ is abelian, so $N$ is normal). The complements are the subgroups of order $3$ (lemma on complements by order). A cyclic group has exactly one subgroup of each order dividing its order ([[grp.foundations.subgroups-of-cyclic]]), so there is **one** complement, $\lbrace 0, 4, 8 \rbrace$, and one class.

(b) $|N| = 9$ and $[G:N] = 2$, so $N$ is a normal Hall subgroup (index $2$, hence normal). The complements are the subgroups of order $2$, each generated by an element of order $2$. The order of $(\sigma, c)$ is the least common multiple of the orders of $\sigma$ and $c$, which is $2$ exactly when $\sigma$ is a transposition and $c = 0$. So there are **three** complements, $\langle ((1\,2), 0) \rangle$, $\langle ((1\,3), 0) \rangle$, $\langle ((2\,3), 0) \rangle$, in **one** class, because the three transpositions are conjugate in $S_3$.

(c) $|N| = 4$ and $[G:N] = 2$ share the factor $2$: **not** a normal Hall subgroup. (It does have complements: the four $\langle r^i s \rangle$, in two classes, $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$. The theorem predicts nothing here.)

(d) The map $(x \mapsto ax + b) \mapsto a$ is a homomorphism onto $\mathbb{F}_5^\times$ with kernel $N$, so $N$ is normal, of order $5$ and index $4$: a normal Hall subgroup. For each point $c \in \mathbb{F}_5$ the stabiliser $\lbrace x \mapsto a(x - c) + c : a \ne 0 \rbrace$ has order $4$, and it meets $N$ only in the identity map, since a translation fixing a point is the identity. So these are $5$ distinct complements (distinct, since the only map of the stabiliser of $c$ that fixes another point is the identity). As $N$ is abelian, all complements are conjugate, so their number is $[G : N_G(H)] \le [G : H] = 5$ for a complement $H$. So there are **exactly five** complements, in **one** class.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], in the lemma that a subgroup of order $m$ is a complement. In (d), [[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of $H$ is the index of its normaliser.

**Where else.** [[grp.solvable.eg-normal-hall-subgroups-of-small-groups]]; [[grp.sylow.counting]], where the same bound by an index counts Sylow subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false: if a normal subgroup $N$ of a finite group $G$ is the only subgroup of $G$ of its order, then $N$ is a Hall subgroup.

<details>
<summary>Solution</summary>

**False.** In $C_4$ the subgroup $N = \lbrace 0, 2 \rbrace$ is the only subgroup of order $2$ (a cyclic group has one subgroup of each order dividing its order), but $|N| = 2$ and $[C_4 : N] = 2$ are not coprime. In $Q_8$ the centre $\lbrace \pm 1 \rbrace$ is another witness: it is the only subgroup of order $2$, because $-1$ is the only element of order $2$.

The true statement goes the other way: a normal Hall subgroup is the only subgroup of its order ([[grp.solvable.normal-hall-subgroup-unique]]).

**Techniques.** [[tech.search-the-small-groups-first]]: the first cyclic group that is not of prime order already settles it.

**Where else.** [[grp.solvable.false-normal-subgroup-has-complement]], with the same two groups; [[grp.zoo.false-unique-subgroup-of-order-p-means-cyclic]], where $Q_8$ plays the same role.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Let $N$ be a normal subgroup of a group $G$ (finite or not), and $H$ a complement of $N$. Prove that $H \cong G/N$. Deduce that any two complements of $N$ are isomorphic, and give an example of two complements of one normal subgroup that are isomorphic but not conjugate.

<details>
<summary>Solution</summary>

Let $q : G \to G/N$ be the quotient map and $q_H$ its restriction to $H$, a homomorphism. Its kernel is $H \cap N = 1$, so it is one-to-one. Its image is $\lbrace hN : h \in H \rbrace = HN/N$, and $HN = NH = G$ because $N$ is normal (so $hN = Nh$) and $NH = G$; so $q_H$ is onto $G/N$. Hence $H \cong G/N$. (This is the second isomorphism theorem, $HN/N \cong H/(H \cap N)$, with $HN = G$ and $H \cap N = 1$.)

If $H$ and $K$ are complements, both are isomorphic to $G/N$, hence to each other. Isomorphic does not mean conjugate: in $V_4 = \lbrace e, a, b, ab \rbrace$ with $N = \langle a \rangle$, the complements $\langle b \rangle$ and $\langle ab \rangle$ are both cyclic of order $2$, and they are not conjugate since $V_4$ is abelian ([[grp.solvable.false-complements-conjugate-without-coprimality]]).

**Techniques.** None from the registry. The solution restricts the quotient map to $H$ and reads off its kernel and image.

**Where else.** [[grp.products.complements-are-isomorphic]]; the last sentence of [[grp.solvable.schur-zassenhaus]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** In each of the following groups of order $42$, let $P$ be the subgroup of order $7$. How many complements does $P$ have?

(a) $C_{42}$; (b) $C_7 \times S_3$; (c) $C_3 \times D_7$; (d) $C_2 \times (C_7 \rtimes C_3)$, where a generator of $C_3$ acts on $C_7 = \mathbb{Z}/7$ as multiplication by $2$; (e) $D_{21}$; (f) the group of maps $x \mapsto ax + b$ of $\mathbb{F}_7$ with $a \ne 0$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$; (b) $1$; (c) $7$; (d) $7$; (e) $7$; (f) $7$.

In each group $P$ is the unique, hence normal, Sylow $7$-subgroup (the number of Sylow $7$-subgroups divides $6$ and is $1$ modulo $7$). It is abelian, of order coprime to its index $6$, so its complements exist and are all conjugate. By Exercise 6 their number is $[P : C_P(H)]$ for any complement $H$, where $C_P(H)$ is the set of elements of $P$ fixed under conjugation by every element of $H$.

Each element $h$ of $H$ acts on $P = \mathbb{Z}/7$ (written additively) as multiplication by some $k \in \mathbb{F}_7^\times$ ([[grp.homs.aut-of-cyclic]]). If $k \ne 1$, the fixed points satisfy $(k - 1)y = 0$, so $y = 0$, since $k - 1$ is invertible modulo $7$. So $C_P(H) = P$ if $H$ centralises $P$, and $C_P(H) = 1$ otherwise.

- In (a) and (b), $P$ is a direct factor, so it is central and every complement centralises it: $1$ complement.
- In (c), $H = C_3 \times C_2$ with the $C_2$ of $D_7$ inverting $P$; in (d), $H = C_2 \times C_3$ with $C_3$ multiplying by $2$; in (e), $D_{21} = \langle \rho, \sigma \rangle$ with $\rho$ of order $21$ and $\sigma$ inverting $\rho$, so $P = \langle \rho^3 \rangle$ and the complement $\langle \rho^7, \sigma \rangle$ contains $\sigma$, which inverts $P$; in (f), the stabiliser of $0$ contains $x \mapsto 3x$. In each case some element of $H$ acts as a non-identity automorphism: $7$ complements.

In (f) the seven complements are the seven point stabilisers.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.solvable.eg-groups-of-order-42-are-semidirect]]; [[grp.sylow.order-pq]], where the action of one Sylow subgroup on the other decides the group.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be a group of order $12$ with a normal subgroup $P$ of order $3$.

(a) Show that $G$ is isomorphic to one of $C_{12}$, $C_6 \times C_2$, $C_3 \rtimes C_4$ (a generator of $C_4$ inverting $C_3$) and $S_3 \times C_2$, and that these four are pairwise non-isomorphic.
(b) For each of the four, give the number of complements of $P$.

<details>
<summary>Solution</summary>

(a) $P$ has order $3$ and index $4$, so it is a normal Hall subgroup, and it has a complement $H$ of order $4$ (here a Sylow $2$-subgroup will do). So $G \cong P \rtimes H$ with $H$ acting by conjugation, through a homomorphism $\varphi : H \to \operatorname{Aut}(P) \cong C_2$ ([[grp.homs.aut-of-cyclic]]). A group of order $4$ is $C_4$ or $V_4$.

- $H = C_4$, $\varphi$ trivial: $G = C_3 \times C_4 \cong C_{12}$, since $\gcd(3,4) = 1$.
- $H = C_4$, $\varphi$ onto: there is one such homomorphism (a generator goes to the non-identity automorphism, inversion), giving $C_3 \rtimes C_4$, the dicyclic group of order $12$ ([[grp.zoo.dic3]]).
- $H = V_4$, $\varphi$ trivial: $G = C_3 \times V_4 \cong C_6 \times C_2$.
- $H = V_4$, $\varphi$ non-trivial: its kernel is a subgroup $\langle b \rangle$ of order $2$; pick $a \in H \setminus \langle b \rangle$, which inverts $P$. Then $P\langle a \rangle \cong S_3$ has index $2$, so is normal; $\langle b \rangle$ is central, since $b$ centralises $P$ and commutes with $a$; and they meet only in $e$. So $G = P\langle a \rangle \times \langle b \rangle \cong S_3 \times C_2$, whichever subgroup is the kernel.

They are pairwise non-isomorphic: $C_{12}$ has an element of order $12$; $C_6 \times C_2$ is abelian and has none; $C_3 \rtimes C_4$ is non-abelian with an element of order $4$; $S_3 \times C_2$ is non-abelian with none (its elements have orders $1, 2, 3, 6$). The script compares the lists of element orders. ($A_4$, the fifth group of order $12$, has no normal subgroup of order $3$.)

(b) **$C_{12}$: $1$; $C_6 \times C_2$: $1$; $C_3 \rtimes C_4$: $3$; $S_3 \times C_2$: $3$.** The complements are the subgroups of order $4$, the Sylow $2$-subgroups. In the two abelian groups the Sylow $2$-subgroup is normal, hence unique. In the other two a complement acts on $P$ by a non-identity automorphism, so $C_P(H) = 1$ and there are $[P : C_P(H)] = 3$ complements (Exercise 6); equivalently, the number of Sylow $2$-subgroups is $1$ or $3$, and it is not $1$ because a normal complement would centralise $P$.

**Techniques.** [[tech.recognise-a-product-from-inside]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.classification.order-12]]; [[grp.solvable.eg-groups-of-order-42-are-semidirect]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $N$ be a normal subgroup of a finite group $G$ with a complement $H$, and suppose that all complements of $N$ are conjugate to $H$. Prove that $N_G(H) = H\, C_N(H)$ and that the number of complements of $N$ is $[N : C_N(H)]$. In particular it divides $|N|$.

<details>
<summary>Solution</summary>

*The normaliser.* $H \le N_G(H)$ and $G = NH$, so Dedekind's law gives $N_G(H) = N_G(H) \cap NH = (N_G(H) \cap N) H = N_N(H)\, H$.

*$N_N(H) = C_N(H)$.* If $n \in N$ commutes with every element of $H$, it normalises $H$. Conversely let $n \in N_N(H)$ and $h \in H$. The commutator $[n,h] = n h n^{-1} \cdot h^{-1}$ lies in $H$, since $n h n^{-1} \in H$; and $[n,h] = n \cdot h n^{-1} h^{-1}$ lies in $N$, since $h n^{-1} h^{-1} \in N$ by normality. So $[n,h] \in N \cap H = 1$, and $n$ commutes with $h$.

So $N_G(H) = H\, C_N(H)$, and $H \cap C_N(H) \le H \cap N = 1$, so $|N_G(H)| = |H||C_N(H)|$ by the product formula.

*The count.* $G$ acts by conjugation on the set of complements (a conjugate of a complement is a complement), and by hypothesis there is one orbit. By the orbit–stabiliser theorem the number of complements is

$$[G : N_G(H)] = \frac{|N||H|}{|H||C_N(H)|} = [N : C_N(H)],$$

which divides $|N|$ by Lagrange's theorem. The hypothesis holds whenever $N$ is a normal Hall subgroup and $N$ or $G/N$ is solvable, by the conjugacy theorem.

**Techniques.** [[tech.apply-dedekind-modular-law]], [[tech.trap-a-commutator-in-two-normal-subgroups]] (here one of the two subgroups, $H$, is only normalised by $n$, which is all the argument needs), [[tech.act-by-conjugation-on-subgroups]].

**Where else.** [[grp.sylow.counting]], where the number of Sylow subgroups is the index of a normaliser; [[grp.products.internal-direct-product]], where the same commutator shows that two normal subgroups meeting only in $e$ commute.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $N$ be a normal Hall subgroup of a finite group $G$ such that $G/N$ is cyclic. Without using the Schur–Zassenhaus theorem, find a complement of $N$ explicitly, as a cyclic subgroup.

<details>
<summary>Solution</summary>

Let $m = [G:N]$ and let $gN$ generate $G/N$, so $gN$ has order $m$. Let $t$ be the order of $g$. Since $(gN)^t = g^t N = N$, $m$ divides $t$; write $t = mk$. Since $g^m \in N$, $(g^m)^{|N|} = e$ by Lagrange's theorem, so $t$ divides $m|N|$, and $k$ divides $|N|$; in particular $\gcd(k, m) = 1$. Choose integers $a, b$ with $am + bk = 1$, and put $h = g^{bk}$.

- $h^m = g^{bkm} = (g^t)^b = e$, so the order of $h$ divides $m$.
- $hN = (gN)^{bk} = (gN)^{1 - am} = gN \cdot ((gN)^m)^{-a} = gN$.

So $h$ maps onto the generator $gN$ of $G/N$, and the subgroup $\langle h \rangle$ maps onto $G/N$, which has order $m$; so $|\langle h \rangle| \ge m$. Together with the first point, $|\langle h \rangle| = m$, and by the lemma on complements by order $\langle h \rangle$ is a complement of $N$.

The element $h$ is the "part of $g$ of order prime to $|N|$": $g = g^{am} g^{bk}$, a product of the commuting elements $g^{am} \in N$ and $h$.

**Techniques.** [[tech.bezout-on-exponents]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** [[grp.foundations.commuting-coprime-orders]]; Step 0 of [[grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section]], where the same identity $am + b|N| = 1$ produces $m$-th roots.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Prove that every group of order $255 = 3 \cdot 5 \cdot 17$ is cyclic. Give two arguments, one of which writes the group as a semidirect product.

<details>
<summary>Solution</summary>

Let $|G| = 255$. The number of Sylow $17$-subgroups divides $15$ and is $1$ modulo $17$; the divisors of $15$ are $1, 3, 5, 15$, and only $1$ is $1$ modulo $17$. So the Sylow $17$-subgroup $P$ is normal, cyclic of order $17$. Its automorphism group has order $16$ ([[grp.homs.aut-of-cyclic]]).

*First argument: a semidirect product.* $P$ is a normal Hall subgroup ($\gcd(17, 15) = 1$), so it has a complement $H$ of order $15$, and $G = P \rtimes H$ with $H$ acting through a homomorphism $H \to \operatorname{Aut}(P)$. The image has order dividing $\gcd(15, 16) = 1$, so the action is trivial and $G = P \times H$. A group of order $15 = 3 \cdot 5$ is cyclic, since $3$ does not divide $5 - 1$ ([[grp.sylow.order-pq]]). So $G \cong C_{17} \times C_{15}$, which is cyclic because $\gcd(17, 15) = 1$ ([[grp.products.crt]]).

*Second argument: through the centre.* Conjugation gives a homomorphism $G \to \operatorname{Aut}(P)$ with kernel $C_G(P)$, so $|G/C_G(P)|$ divides $\gcd(255, 16) = 1$: $P$ is central. Then $G/P$ has order $15$, so it is cyclic, and $P \le Z(G)$ makes $G/Z(G)$ a quotient of the cyclic group $G/P$, hence cyclic, so $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). An abelian group of order $255$ has elements of orders $3$, $5$ and $17$ (Cauchy), which commute, so their product has order $255$ ([[grp.foundations.commuting-coprime-orders]]).

The first argument needs the existence of a complement; the second avoids it, because the action of $G/P$ on $P$ is trivial and so $P$ is central from the start.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.recognise-a-product-from-inside]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** [[grp.sylow.order-pq]]; [[grp.sylow.order-pqr]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.09 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 9.** True or false: if $H$ is a Hall $\pi$-subgroup of a finite group $G$ and $K$ is any subgroup of $G$, then $H \cap K$ is a Hall $\pi$-subgroup of $K$.

<details>
<summary>Solution</summary>

**False.** In $S_3$ take $\pi = \lbrace 2 \rbrace$, $H = \langle (1\,2) \rangle$ (order $2$, index $3$: a Hall $\lbrace 2 \rbrace$-subgroup) and $K = \langle (1\,3) \rangle$. Then $H \cap K = 1$, whose index $2$ in $K$ is not a $\pi'$-number. The Hall $\lbrace 2 \rbrace$-subgroup of $K$ is $K$ itself.

The statement is true when $K$ is normal ([[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]]): then $[K : H \cap K] = [HK : H]$ divides $[G:H]$. For a subgroup $K$ that is not normal, $HK$ need not be a subgroup ($|HK| = 4$ here), and the argument has nothing to divide. What survives is the analogue for Sylow subgroups, with "some conjugate of $H$" in place of $H$.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.drop-a-hypothesis]].

**Where else.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], where a conjugate of a Sylow subgroup is needed for the same reason; [[grp.solvable.hall-containment]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** In the proof that a normal Hall subgroup $N$ of $G$ has a complement, by induction on $|G|$, we reach the case where a Sylow $p$-subgroup $P \ne 1$ of $N$ is normal in $G$. Put the lines below in order to finish this case; $m = [G:N]$. Two lines do not belong.

- A. By the induction hypothesis $N/Z$ has a complement in $G/Z$; it is $K/Z$ for a subgroup $K$ with $Z \le K \le G$ and $|K| = m|Z|$.
- B. $Z$ is characteristic in $P$, and $P$ is normal in $G$, so $Z$ is normal in $G$.
- C. $H$ is a subgroup of $G$ of order $m$, so it is a complement of $N$ in $G$.
- D. $Z$ is normal in $G$ because $Z$ is normal in $P$ and $P$ is normal in $G$.
- E. Let $Z = Z(P)$; it is non-trivial because $P$ is a non-trivial $p$-group, and it is abelian.
- F. In $K$ the subgroup $Z$ is normal and abelian, of index $m$, coprime to $|Z|$; by the abelian case it has a complement $H$ in $K$, and $|H| = m$.
- X. $N/Z$ is a normal subgroup of $G/Z$ of order dividing $|N|$ and of index $m$, so it is a normal Hall subgroup of $G/Z$; and $|G/Z| < |G|$.
- Y. Since $Z \le N$, the quotient $N/Z$ is abelian, so the abelian case applies to $N/Z$ in $G/Z$.

<details>
<summary>Solution</summary>

**Answer.** E, B, X, A, F, C. Lines D and Y do not belong.

E introduces $Z$, which every other line uses. B needs $Z$ to be $Z(P)$ to call it characteristic. X needs $Z$ normal (B) to form $G/Z$, and $Z \ne 1$ (E) for $|G/Z| < |G|$. A applies the induction hypothesis to the normal Hall subgroup found in X. F works in the $K$ of A. C finishes with the $H$ of F.

D reaches a true conclusion by an invalid reason: normality is not transitive, and a normal subgroup of a normal subgroup need not be normal in $G$ ([[grp.zoo.false-normal-in-normal-is-normal]]); line B gives the right reason, that $Z$ is characteristic. Y is false: $N/Z$ need not be abelian. For instance, in $G = C_7 \times S_3 \times C_5$ with $N = C_7 \times S_3$ (order $42$, index $5$) and $p = 7$, the Sylow subgroup $P = C_7$ is normal in $G$, $Z = P$, and $N/Z \cong S_3$. Nor does the proof need it: the induction hypothesis covers every normal Hall subgroup of a smaller group.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], [[tech.work-in-a-quotient]], [[tech.lift-from-a-quotient]], [[tech.induct-on-the-order]].

**Where else.** [[grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument]]; [[grp.solvable.p-groups-solvable.proof-induct-through-the-centre]], which also divides by a non-trivial centre and inducts.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** Here is a "proof" of a false claim. Find the one wrong step and say why it is wrong.

*Claim.* Every abelian normal subgroup $N$ of a finite group $G$ has a complement.

1. Let $Q = G/N$ and $m = |Q|$. For each $x \in Q$ choose $s(x) \in x$, put $f(x,y) = s(x)s(y)s(xy)^{-1} \in N$, and for $n \in N$ put $x \cdot n = s(x)\, n\, s(x)^{-1}$.
2. Evaluating $s(x)s(y)s(z)$ in two ways gives $f(x,y)\, f(xy,z) = (x \cdot f(y,z))\, f(x,yz)$ for all $x, y, z \in Q$.
3. Put $d(x) = \prod_{z \in Q} f(x,z)$. Multiplying the identity of step 2 over all $z \in Q$ gives $f(x,y)^m = (x \cdot d(y))\, d(x)\, d(xy)^{-1}$.
4. In a finite abelian group every element has exactly one $m$-th root; let $u(x)$ be the $m$-th root of $d(x)$ in $N$.
5. Then $f(x,y) = (x \cdot u(y))\, u(x)\, u(xy)^{-1}$, because both sides have the same $m$-th power.
6. So $t(x) = u(x)^{-1} s(x)$ satisfies $t(x)t(y) = t(xy)$, and $t(Q)$ is a complement of $N$.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

An element of a finite abelian group $N$ need not have an $m$-th root, and need not have only one: the map $n \mapsto n^m$ is a bijection of $N$ exactly when $\gcd(m, |N|) = 1$. (If a prime $p$ divides both, an element of order $p$, which exists by Cauchy's theorem, is sent to $e$, so the map is not one-to-one, hence not onto.) The true theorem, [[grp.solvable.schur-zassenhaus-abelian-case]], has exactly this hypothesis.

The claim is false: in $C_4$ (written additively) with $N = \lbrace 0, 2 \rbrace$, $m = 2$, choose $s(N) = 0$ and $s(1 + N) = 1$. Then $f(1+N, 1+N) = 1 + 1 - 0 = 2$ and all other values are $0$, so $d(N) = 0$ and $d(1+N) = 2$. A "square root" $u$ with $2u = 2$ would be needed in $N$, but $2u = 0$ for both $u \in N$. Indeed $N$ has no complement ([[grp.solvable.false-normal-subgroup-has-complement]]). Steps 1–3 hold for every abelian normal subgroup; steps 5 and 6 follow correctly from step 4.

**Techniques.** [[tech.drop-a-hypothesis]]: running Proof A without coprimality shows the one line that needs it.

**Where else.** [[grp.solvable.false-normal-subgroup-has-complement]]; [[grp.solvable.false-complements-conjugate-without-coprimality]], where the same root fails in Step 8.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.12 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 12.** In this proof that complements of a solvable normal Hall subgroup are conjugate, one step is missing. Supply it, with its reason.

*By strong induction on $|G|$. Let $N$ be a solvable, non-abelian normal Hall subgroup of $G$, and $H, K$ complements of $N$. Let $A \ne 1$ be the last non-trivial term of the derived series of $N$; it is abelian and characteristic in $N$, so normal in $G$. In $G/A$, the subgroup $N/A$ is a solvable normal Hall subgroup.*

*$(N/A)(HA/A) = G/A$, and* [missing step]. *So $HA/A$, and likewise $KA/A$, is a complement of $N/A$. By induction, $gHg^{-1}A = KA$ for some $g \in G$. In $KA$, both $K$ and $gHg^{-1}$ are complements of the abelian normal Hall subgroup $A$, so they are conjugate by the abelian case.*

<details>
<summary>Solution</summary>

**Missing step.** "$(HA/A) \cap (N/A)$ is trivial, because $HA \cap N = A(H \cap N) = A$."

**Reason.** By the correspondence theorem $(HA/A) \cap (N/A) = (HA \cap N)/A$. Dedekind's law ([[grp.cosets.dedekind-law]]), applied with $A \le N$, gives $AH \cap N = A(H \cap N)$, and $H \cap N = 1$. So the intersection is $A/A$, the trivial subgroup of $G/A$. Without this step $HA/A$ is only a supplement of $N/A$ (a subgroup whose product with it is everything), and the induction hypothesis, which is about complements, cannot be applied.

**Techniques.** [[tech.apply-dedekind-modular-law]], [[tech.work-in-a-quotient]].

**Where else.** [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]]; [[grp.products.complements-in-intermediate-and-quotient]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $N$ be a normal Hall subgroup of a finite group $G$, and $H$ a complement of $N$.

(a) Let $U$ be a solvable subgroup of $G$ with $\gcd(|U|, |N|) = 1$. Prove that $U$ lies in some conjugate of $H$.
(b) Deduce that every element $g \in G$ whose order is coprime to $|N|$ is conjugate to an element of $H$.
(c) Prove that in (a) the hypothesis "$U$ solvable" may be replaced by "$N$ solvable".

<details>
<summary>Solution</summary>

(a) $U \cap N = 1$, since its order divides the coprime numbers $|U|$ and $|N|$. So $UN$ is a subgroup ($N$ is normal) of order $|U||N|$, in which $N$ is normal of index $|U|$, coprime to $|N|$: $N$ is a normal Hall subgroup of $UN$, and $U$ is a complement of it. Another complement of $N$ in $UN$ is $UN \cap H$: by Dedekind's law with $N \le UN$, $UN = UN \cap NH = N(UN \cap H)$, and $(UN \cap H) \cap N \le H \cap N = 1$. The quotient $UN/N \cong U$ is solvable, so part (b) of the conjugacy theorem, applied in $UN$, gives $x \in UN$ with $U = x(UN \cap H)x^{-1} \le xHx^{-1}$.

(b) Apply (a) to the cyclic, hence solvable, group $U = \langle g \rangle$: $g \in xHx^{-1}$ for some $x$, so $x^{-1} g x \in H$.

(c) If $N$ is solvable, the same argument works with part (a) of the conjugacy theorem in place of part (b): in $UN$ the normal Hall subgroup $N$ is solvable, so its complements $U$ and $UN \cap H$ are conjugate.

Note that (b) needs no hypothesis on $N$ or $G/N$ at all, and that by the odd order theorem the hypothesis of (a) can be dropped entirely, since one of $U$ and $N$ has odd order.

**Techniques.** [[tech.apply-dedekind-modular-law]], [[tech.squeeze-by-coprime-divisibility]], [[tech.multiply-by-a-normal-subgroup]].

**Where else.** [[grp.sylow.containment]], the analogue for $p$-subgroups; [[grp.solvable.hall-containment]], the analogue for $\pi$-subgroups of solvable groups.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.14 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 14.** Find a finite group $G$ of smallest possible order with a normal Hall subgroup $N$ that is not abelian and whose complements are not normal.

<details>
<summary>Solution</summary>

**Answer.** Order $24$; for example $G = SL_2(\mathbb{F}_3)$ with $N = Q_8$ ([[grp.solvable.eg-sl2-f3-complement-of-q8]]), whose four complements of order $3$ are not normal.

*No smaller order works.* A non-normal complement is non-trivial, so $m = [G:N] \ge 2$. A non-abelian group has order at least $6$ and is not of prime order or of order $p^2$ (those are abelian). If $|N|$ is even, $m$ is odd, so $m \ge 3$, and $|G| = |N| m < 24$ forces $|N| \le 7$, so $|N| = 6$; but then $m$ is coprime to $6$, so $m \ge 5$ and $|G| \ge 30$. If $|N|$ is odd and $|G| < 24$, then $|N| \le 11$, so $|N| \in \lbrace 7, 9, 11 \rbrace$, and these groups are abelian. So $|G| \ge 24$.

*At order $24$.* Then $|N| = 8$ and $m = 3$, so $N$ is $D_4$ or $Q_8$, and a complement $H$ has order $3$. A complement is normal exactly when it centralises $N$ ([[grp.solvable.false-complement-of-normal-hall-subgroup-is-normal]]), that is, when conjugation by a generator of $H$ is the identity automorphism of $N$. That automorphism has order dividing $3$. The automorphism group of $D_4$ has order $8$ ([[grp.zoo.d4-automorphisms]]), so it has no element of order $3$, and for $N = D_4$ every complement is normal. So $N = Q_8$, with a complement acting by an automorphism of order $3$; $SL_2(\mathbb{F}_3)$ is such a group.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.zoo.q8-automorphisms]], which supplies automorphisms of order $3$ of $Q_8$; [[grp.products.semidirect-direct-iff-trivial-action]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** How many complements can a normal subgroup have?

(a) For each normal subgroup $N$ of $D_4$ other than $1$ and $D_4$, find the complements of $N$ and the number of their conjugacy classes.
(b) Find the complements of a subgroup of order $2$ in $C_2 \times C_2 \times C_2$.
(c) Collect the numbers of complements of normal Hall subgroups found in this lesson and compare each with $|N|$. State a conjecture, and test it against (a) and (b).
(d) Prove the conjecture where you can.

<details>
<summary>Solution</summary>

(a) Write $D_4 = \langle r, s \rangle$ with $r$ of order $4$, $s r s^{-1} = r^{-1}$. Its normal subgroups other than $1$ and $D_4$ are $Z = \langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$.

- $Z$: a complement has order $4$, and every subgroup of order $4$ ($\langle r \rangle$ and the two Klein four-groups) contains $r^2$. **None.**
- $\langle r \rangle$: the four $\langle r^i s \rangle$, in **two** classes (Exercise 1(c)).
- $\langle r^2, s \rangle$: a complement is generated by an element of order $2$ outside it, $rs$ or $r^3 s$: **two** complements, conjugate by $r$ ($r(rs)r^{-1} = r^3 s$), so one class.
- $\langle r^2, rs \rangle$: likewise $\langle s \rangle$ and $\langle r^2 s \rangle$, **two**, one class.

(b) Write the group as $\mathbb{F}_2^3$ and $N = \langle v \rangle$. A complement is a plane (subgroup of order $4$) not containing $v$. There are $7$ planes, $3$ of which contain $v$, so **four** complements; the group is abelian, so each is its own conjugacy class.

(c) The coprime cases of this lesson: $D_5$: $5$ complements, $|N| = 5$; $A_4$: $4$, $|N| = 4$; $SL_2(\mathbb{F}_3)$: $4$, $|N| = 8$; $S_3 \times C_3$: $3$, $|N| = 9$; $D_n$ with $N_k$: $k = |N|$; $C_{12}$: $1$, $|N| = 4$; groups of order $42$: $1$ or $7$, $|N| = 7$. *Conjecture: when $\gcd(|N|, [G:N]) = 1$, the complements form one conjugacy class and their number divides $|N|$.* Without coprimality both parts fail: in (a), $\langle r \rangle$ has $4$ complements, dividing $|N| = 4$, but in two classes; in (b), $4$ complements of a subgroup of order $2$, and $4$ does not divide $2$.

(d) The first part is the conjugacy theorem, proved when $N$ or $G/N$ is solvable (always, granting the odd order theorem). Given it, Exercise 6 gives the number as $[N : C_N(H)]$, a divisor of $|N|$.

*What else a reader might find.* In (b) the four complements correspond to the four homomorphisms from $\mathbb{F}_2^3/N$ to $N$: for abelian $N$ the complements of $N$ in a split extension correspond to the crossed homomorphisms of the quotient into $N$ ([[grp.products.complements-and-crossed-homomorphisms]]), and their conjugacy classes to a quotient group of these. Coprimality makes that quotient trivial, which is Step 8 of Proof A. Exercise 16 gives the count $[N : C_N(H)]$ a second meaning, as the order of $[N, H]$.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.drop-a-hypothesis]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** [[grp.products.false-complements-conjugate]]; [[grp.pgroups.counting-subgroups]], another count of subgroups governed by a congruence or divisibility.

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $N$ be an abelian normal subgroup of a finite group $G$ with $\gcd(|N|, [G:N]) = 1$, and let $H$ be a complement of $N$. Prove that $N$ is the internal direct product

$$N = C_N(H) \times [N, H],$$

where $[N,H]$ is the subgroup generated by the commutators $[n,h]$, $n \in N$, $h \in H$. Deduce that the number of complements of $N$ is $|[N,H]|$.

<details>
<summary>Solution</summary>

Let $m = |H| = [G:N]$. Since $\gcd(m, |N|) = 1$, choose $a$ with $am \equiv 1$ modulo $|N|$; then $n = (n^a)^m = (n^m)^a$ for every $n \in N$, as $n^{|N|} = e$.

*An averaging map.* Define $\pi : N \to N$ by $\pi(n) = \prod_{h \in H} h n h^{-1}$, a product in the abelian group $N$, so its order does not matter. Each map $n \mapsto h n h^{-1}$ is a homomorphism of $N$, and $N$ is abelian, so $\pi$ is a homomorphism. For $k \in H$, $k\,\pi(n)\,k^{-1} = \prod_h (kh) n (kh)^{-1} = \pi(n)$, since $h \mapsto kh$ is a bijection of $H$; so $\pi(N) \le C_N(H)$. For $c \in C_N(H)$, $\pi(c) = c^m$.

*$N = C_N(H) \times \ker \pi$.* If $c \in C_N(H) \cap \ker \pi$, then $c^m = \pi(c) = e$, so $c = (c^m)^a = e$. For $n \in N$, put $c = \pi(n)^a \in C_N(H)$; then $\pi(c) = c^m = \pi(n)^{am} = \pi(n)$, so $n c^{-1} \in \ker \pi$, and $n = (nc^{-1})\, c$. Both subgroups are normal in the abelian group $N$, so $N$ is their internal direct product.

*$\ker \pi = [N,H]$.* For $n \in N$, $h \in H$: $[n,h] = n\,(h n h^{-1})^{-1}$ lies in $N$, and $\pi(h n h^{-1}) = \prod_k (kh) n (kh)^{-1} = \pi(n)$, so $\pi([n,h]) = \pi(n)\pi(n)^{-1} = e$. So every generator of $[N,H]$ lies in the subgroup $\ker \pi$, and $[N,H] \le \ker \pi$. Conversely, if $\pi(n) = e$, then

$$\prod_{h \in H} [n,h] = \prod_{h \in H} n\, (h n h^{-1})^{-1} = n^m\, \pi(n)^{-1} = n^m,$$

so $n^m \in [N,H]$, and $n = (n^m)^a \in [N,H]$.

*The count.* The complements of $N$ are all conjugate (abelian case), so by Exercise 6 their number is $[N : C_N(H)] = |[N,H]|$, using $|N| = |C_N(H)|\,|[N,H]|$.

For example, in $S_3 \times C_3$ with $N = A_3 \times C_3$ and $H = \langle ((1\,2), 0) \rangle$: $C_N(H) = 1 \times C_3$ and $[N,H] = A_3 \times 1$, so there are $3$ complements (Exercise 1(b)).

**Techniques.** [[tech.average-over-the-group]], [[tech.bezout-on-exponents]].

**Where else.** [[grp.extensions.maschke]], where the same averaging splits off an invariant complement; [[grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.schur-zassenhaus.17 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 17.** True or false: if a complement $H$ of a normal Hall subgroup $N$ of $G$ is not normal in $G$, then $H$ is its own normaliser, $N_G(H) = H$.

<details>
<summary>Solution</summary>

**False.** Take $G = S_3 \times C_3$, $N = A_3 \times C_3$ (normal Hall, of order $9$ and index $2$) and $H = \langle ((1\,2), 0) \rangle$. $H$ is not normal: conjugating by $((1\,3), 0)$ gives $\langle ((2\,3), 0) \rangle$. But $(e, 1)$, a generator of the factor $C_3$, is central and lies outside $H$, so it normalises $H$: $N_G(H) = H \times C_3$, of order $6$.

In general $N_G(H) = H\, C_N(H)$ (Exercise 6), so $H$ is self-normalising exactly when $C_N(H) = 1$, and normal exactly when $C_N(H) = N$. The statement confuses "not every element of $N$ commutes with $H$" with "no element of $N$ other than $e$ does". In the pair, $C_N(H) = 1$, which is why the complements there are self-normalising.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.sylow.normaliser-self-normalising]], a true statement of a similar shape; [[grp.solvable.eg-sl2-f3-complement-of-q8]], where $C_N(H) = Z(Q_8)$ lies strictly between $1$ and $N$.

</details>

## Techniques in this lesson

**[[tech.choose-a-section-and-measure-its-failure]]: pick one element in each coset, and record by $f(x,y) = s(x)s(y)s(xy)^{-1}$ how far the choice is from a homomorphism.** The move behind Proof A of the abelian case (its Steps 2 and 3), Proof B's difference $\delta(S,R)$ of two transversals, the example in $A_4$, and Exercise 11. Where else: [[grp.extensions.factor-set]]; [[grp.extensions.transfer]], which also starts from a transversal.

**[[tech.average-over-the-group]]: multiply over the whole of $Q$ and divide by $m$.** Step 4 of Proof A, the definition of $\delta$ in Proof B, and Exercise 16. The division is possible because $m$ is invertible on $N$. Where else: [[grp.extensions.maschke]]; [[grp.extensions.transfer]].

**[[tech.bezout-on-exponents]]: from $am + b\lvert N \rvert = 1$, every element of $N$ has a unique $m$-th root.** Step 0 of Proof A, the regularity paragraph of Proof B, and Exercises 7 and 16. Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]].

**[[tech.split-with-a-section]]: show that $G \to Q$ splits by building a homomorphism back.** Step 6 of Proof A builds $t : Q \to G$ with $t(x) \in x$. Where else: [[grp.products.complement]]; [[grp.extensions.extension]].

**[[tech.let-the-group-act]] and [[tech.frattini-argument]]: find a set on which $G$ acts and a normal subgroup acts transitively, then $G = N G_\omega$.** Proof B, on classes of transversals; the existence proof, on the Sylow subgroups of $N$. Where else: [[grp.sylow.frattini-argument]]; [[grp.sylow.normaliser-self-normalising]].

**[[tech.squeeze-by-coprime-divisibility]]: an order dividing two coprime numbers is $1$.** The lemma on complements by order, the theorem on normal Hall subgroups, and Exercises 1, 7, 8 and 13. Where else: [[grp.sylow.order-pq]]; [[grp.products.internal-direct-product]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation $G = NH$ with a subgroup containing one factor.** Both parts of the conjugacy proof, and Exercises 6, 12 and 13. Where else: [[grp.cosets.dedekind-law]]; [[grp.products.complement]].

**[[tech.induct-on-the-order]], [[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]].** The existence proof (passing to $G/Z(P)$ and lifting $K/Z$), part (a) of the conjugacy proof (passing to $G/A$), part (b) (passing to $G/R$), and Exercise 10. Where else: [[grp.solvable.maximal-subgroup-prime-power-index]]; [[grp.solvable.hall-existence]].

**[[tech.pass-through-a-characteristic-subgroup]]: a characteristic subgroup of a normal subgroup is normal.** $Z(P)$ in the existence proof, the last derived term $A$ of $N$ in part (a) of the conjugacy proof, Exercise 10 (line B against line D), and the theorem that a normal Hall subgroup is characteristic. Where else: [[grp.solvable.minimal-normal-elementary-abelian]]; [[grp.sylow.order-pqr]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]] and [[tech.take-a-minimal-normal-subgroup]].** Part (b) of the conjugacy proof takes a minimal normal subgroup $M/N$ of $G/N$ and uses that $M \cap H$ and $M \cap K$ are Sylow subgroups of $M$. Where else: [[grp.solvable.hall-existence]]; [[grp.sylow.containment]].

**[[tech.show-normal-by-uniqueness]]: a subgroup that is the only one of its order is characteristic.** The theorem on normal Hall subgroups. Where else: [[grp.sylow.normal-iff-unique]]; [[grp.foundations.subgroups-of-cyclic]].

**[[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of $H$ is $[G : N_G(H)]$.** The pair (the normal subgroup moving the complements), and Exercises 1(d), 6 and 15. Where else: [[grp.sylow.counting]]; [[grp.cosets.normaliser]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]].** Exercise 6: for $n \in N$ normalising $H$, $[n,h]$ lies in $N \cap H = 1$; the same argument shows that a normal complement centralises $N$ ([[grp.solvable.false-complement-of-normal-hall-subgroup-is-normal]]). Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.recognise-a-product-from-inside]], [[tech.narrow-the-sylow-count]] and [[tech.distinguish-by-an-invariant]]: from a complement to a list of groups.** The example of order $42$ and Exercises 4, 5, 8 and 14: find a normal Sylow subgroup, complement it, and list the actions of the complement. Where else: [[grp.sylow.order-pq]]; [[grp.classification.order-12]].

**[[tech.rule-out-a-complement-by-element-orders]]: every element of the needed order already lies in $N$.** The false statement on complements, for $C_4$ and $Q_8$. Where else: [[grp.zoo.q8]]; [[grp.zoo.dic3]].

**[[tech.search-the-small-groups-first]] and [[tech.drop-a-hypothesis]].** Three of the five false statements drop one hypothesis of a theorem here: coprimality from existence and from conjugacy, and normality from existence. The other two ask for more than the theorem gives: a normal complement of a Hall subgroup, and a complement of a normal Hall subgroup that is itself normal. Exercises 2, 9, 11, 14, 15 and 17. Where else: [[grp.products.false-complements-conjugate]]; [[grp.solvable.false-complement-theorem-without-abelian]].

**[[tech.multiply-by-a-normal-subgroup]]: form $UN$ for a subgroup $U$ and a normal subgroup $N$.** Exercise 13, where $N$ becomes a normal Hall subgroup of $UN$ with $U$ as a complement. Where else: [[grp.sylow.containment]]; [[grp.solvable.products-of-solvable-groups]].

Exercise 3 uses none of these techniques; it restricts the quotient map to $H$.

## Connections

- **What the theorems use.** The abelian case uses only cosets, Lagrange's theorem and Bezout's identity (Proof A), or in addition the language of actions and stabilisers (Proof B). The general existence theorem adds Sylow's existence theorem, the Frattini argument ([[grp.sylow.frattini-argument]]) and the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]). The conjugacy theorem adds Dedekind's law, the derived series ([[grp.solvable.derived-series-functorial]]) for part (a), and Sylow's conjugacy theorem with the structure of minimal normal subgroups of solvable groups ([[grp.solvable.minimal-normal-elementary-abelian]]) for part (b). The unconditional conjugacy statement needs the odd order theorem ([[grp.solvable.feit-thompson]]), which is not proved in this library.
- **What uses them.** Hall's theorem on Hall subgroups of solvable groups, in one of its two planned proofs ([[grp.solvable.hall-existence]]); the theorem that a supersolvable group has subgroups of every order dividing its order ([[grp.solvable.supersolvable-subgroups-of-every-order]]); and the classification of groups of small order whenever the group has a normal Hall subgroup, in particular a normal Sylow subgroup, which is always a Hall subgroup (the example of order $42$; [[grp.classification.order-12]]).
- **What they generalise and specialise.** The theorem on normal Hall subgroups generalises the fact that a normal Sylow subgroup is the only one ([[grp.sylow.normal-iff-unique]]). The abelian case is the statement that, for coprime orders, every extension with abelian kernel splits and any two splittings are conjugate; in the language of [[grp.extensions.factor-set]] it is the vanishing of the second and first cohomology groups, which Proof A computes by hand without naming them.
- **What it is the same idea as.** The averaging in Proof A and in Exercise 16 is the averaging in Maschke's theorem ([[grp.extensions.maschke]]): make a choice invariant by summing its translates and dividing by the number of terms, which needs that number to be invertible.
- **What it is easily confused with.** Complementing a normal Hall subgroup, which always works, is not finding a normal complement of a Hall subgroup, which may fail ([[grp.solvable.false-hall-subgroup-has-normal-complement]]) and is the subject of Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]); nor complementing a Hall subgroup that is not normal, which may fail outside solvable groups ([[grp.solvable.false-hall-subgroup-has-complement]]). The failure of conjugacy without coprimality has the same witness as [[grp.products.false-complements-conjugate]].

## Check record

**Attack, round 1 (2026-12-05).** A fresh attacker, given only this lesson file, examined the whole lesson, every unit: the pair, the definition, the lemma and the theorems, every proof step by step (Proofs A and B of the abelian case, the existence proof, both parts of the conjugacy proof with every use of the induction hypothesis), the examples, the false statements with their smallest-witness claims, Exercises 1–17, the techniques section and the connections. It recomputed by its own brute force the values in $A_4$ and $SL_2(\mathbb{F}_3)$, the counts for $D_n$ with $3 \le n \le 15$, the six groups of order $42$ and the answers of Exercises 1, 4, 5, 14, 15 and 17. It found no error, no gap and nothing unclear, and raised six nits. All six were accepted and fixed; none was rejected and none is disputed. So every unit is now marked `attacked`, together with `script` where it was before.

1. *Nit, [[grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals]], "Comparing the two proofs".* It said both proofs use that $N$ is abelian "at the same point", but Proof A also uses it in Step 1 (for $x \cdot n$ to be well defined) and in Step 0 (for $n \mapsto n^m$ to be a homomorphism, needed in Steps 5 and 8); Proof B needs neither. *Accepted:* the paragraph now says both use it where the $m$ factors are multiplied, and names the two further places in Proof A.
2. *Nit, [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]].* "All groups of order less than $|G|$ whose normal Hall subgroup is solvable" is ambiguous, since a group may have several normal Hall subgroups. *Accepted:* both induction hypotheses now quantify over every smaller group $G_1$ and every normal Hall subgroup $N_1$ of $G_1$ that is solvable (part (a)) or has $G_1/N_1$ solvable (part (b)).
3. *Nit, [[grp.solvable.eg-groups-of-order-42-are-semidirect]].* The parenthesis justified the claim only for homomorphisms with the same image, not for images of the same order. *Accepted:* it now says that $\operatorname{Aut}(P)$ is cyclic, so has one subgroup of each order dividing $6$, and the script asserts this.
4. *Nit, [[x.grp.solvable.schur-zassenhaus.10]], solution.* Line D's conclusion, that $Z$ is normal in $G$, is true; only its reason is wrong, so "D is false" could mislead. *Accepted:* the solution now says D reaches a true conclusion by an invalid reason.
5. *Nit, "Techniques in this lesson", the paragraph on searching small groups and dropping a hypothesis.* "Each false statement drops one hypothesis" was inaccurate: two of the five drop none and ask for more. *Accepted:* it now says three of the five drop a hypothesis and names the other two.
6. *Nit, "Connections", "What uses them".* "A normal Sylow subgroup coprime to its index" has an empty qualifier, since a Sylow subgroup's order is always coprime to its index. *Accepted:* it now names a normal Hall subgroup, in particular a normal Sylow subgroup.

*Units whose text changed in round 1:* [[grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals]], [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]], [[grp.solvable.eg-groups-of-order-42-are-semidirect]], [[x.grp.solvable.schur-zassenhaus.10]]; and, outside any unit, one paragraph of "Techniques in this lesson" and one bullet of "Connections". Round 2 examined these changed units.

**Attack, round 2 (2026-12-05).** A second fresh attacker, given only this lesson file, examined the units and passages changed in round 1, read in full and checked step by step: Proof B of the abelian case with "Comparing the two proofs" and the paragraph after it; the conjugacy proof, re-derived independently and in full (the reduction to conjugacy by an element of $N$, facts (i) and (ii), part (a) with $A = N^{(k-1)}$, the complements $HA/A$ and $KA/A$, the induction in $G/A$ and the abelian case in $KA$; part (b) with the minimal normal $M/N$, the Sylow $q$-subgroups $M \cap H$ and $M \cap K$, $H_1$, $R$ and both sub-cases, every use of the induction hypothesis matched against its stated form, and the edge cases $m = q^b$ and $A = N$); the example of order $42$ with its table and the parenthesis on homomorphisms from $C_6$, checked for each $d \in \lbrace 1, 2, 3, 6 \rbrace$; the solution of Exercise 10; the paragraph of "Techniques in this lesson" on searching small groups and dropping a hypothesis, with the classification of all five false statements; and the bullet "What uses them". Because the lesson is hard, it also re-derived in full the existence proof [[grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument]], both cases, with the lemma on complements by order. By its own scripts it recomputed the identity of "Comparing the two proofs" in $A_4 \supset V_4$, $S_3 \supset A_3$ and $D_5 \supset C_5$, and the centres and involution counts of the six groups of order $42$. It read the rest of the lesson for serious errors and found none. It found no error, no gap and nothing unclear, and raised two nits. Both were accepted and fixed; none was rejected and none is disputed.

7. *Nit, [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]], the* Uses *line.* The proof uses the product formula directly, for $|KA| = |K||A|$ in part (a) and for $NR/R$ having order $|N|$ in part (b), but the *Uses* line did not name it, and its reason in the front matter covered only uses through the lemma on complements by order. *Accepted:* both places now cite the product formula (part (b) also says why $NR/R$ is normal: $N$ and $R$ are normal in $G$ in that sub-case), the *Uses* line names [[grp.cosets.product-formula]], and its reason in the front matter names these two uses.
8. *Nit, [[grp.solvable.eg-groups-of-order-42-are-semidirect]], "That there are no others".* For $H = S_3$ the text showed only that a homomorphism to $\operatorname{Aut}(P)$ is trivial or has image of order $2$; one group in the second case also needs that there is exactly one homomorphism with image of order $2$. *Accepted:* the text now says so, since such a homomorphism factors through $S_3/A_3 \cong C_2$ and $\operatorname{Aut}(P)$ has a single element of order $2$; the script asserts, by brute force over all maps $S_3 \to (\mathbb{Z}/7)^\times$, that there are exactly two homomorphisms, both trivial on $A_3$, one trivial and one with image of order $2$.

*Units whose text changed in round 2:* [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]], [[grp.solvable.eg-groups-of-order-42-are-semidirect]]. No attacker has examined these changes; this was the last round of attack.

**Departures from the plan.** The plan asked for the case "$G/N$ solvable" of the conjugacy theorem as an outline. Part (b) of [[grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow]] gives a complete proof instead, by induction through a Sylow subgroup of a minimal normal subgroup of $G/N$. Two units were added that the plan did not list: the lemma [[grp.solvable.complement-of-normal-hall-subgroup-by-order]], used by every proof, and the worked example [[grp.solvable.eg-averaging-a-section-in-a4]]; and one false statement, [[grp.solvable.false-hall-subgroup-has-complement]], which drops normality from the existence theorem.

**Script.** `checks/schur_zassenhaus.py` asserts the concrete claims of the units marked `script`, by brute force over multiplication tables, listing every subgroup of each group. For the pair: the five complements of the rotations in $D_5$, the conjugation $r(r^is)r^{-1} = r^{i+2}s$ and the regular action of $N$; the four complements of $V$ in $A_4$ as point stabilisers and their images under $V$. For the examples: the normal Hall subgroups and complements of $S_3$, $A_4$, $S_4$ and $D_n$ for $3 \le n \le 15$ with the counts $k$; every value of $f$, $d$, $u$, $t$, $c$, $w$, $v$ in $A_4$, the identity $(\ast)$ for all $27$ triples, and the $64$ transversals in four classes of $16$ with the four complements as stabilisers; in $SL_2(\mathbb{F}_3)$ the matrices $i$, $j$, $u$, the subgroup $Q$ and its uniqueness, the four complements, $Z$, the cyclic $K$ of order $6$, the cyclic permutation of $\lbrace \pm i \rbrace, \lbrace \pm j \rbrace, \lbrace \pm k \rbrace$ by $u$ and $C_Q(H) = Z$; the six groups of order $42$, that $\operatorname{Aut}(C_7)$ has exactly one subgroup of each order dividing $6$ and a single element of order $2$, that exactly one homomorphism $S_3 \to \operatorname{Aut}(C_7)$ has image of order $2$ and the only other is trivial, their normal Sylow $7$-subgroups, one class of complements in each, and the table of centres and involutions. For the false statements: $C_4$ and $Q_8$ without complements; the two complements in $V_4$; the normal subgroups of $S_4$ and $S_3$; the non-normal complement in $S_3$; that $A_5$ has no subgroups of order $20$ or $15$ and that a Sylow $5$-subgroup is complemented by a subgroup of order $12$. For the exercises: the answers of Exercises 1, 2, 4, 5 (with the element orders of the four groups), 8 (the arithmetic), 9, 11 (the values of $f$ and $d$ in $C_4$), 14 (the witness, $\lvert \operatorname{Aut}(D_4) \rvert = 8$ by brute force, and the arithmetic of small orders), 15 and 17. It also checks instances only, which do not earn the mark `script`: the lemma on complements by order and the theorem on normal Hall subgroups in five groups; the formulas of Exercise 6 and Exercise 16 and the conclusions of Exercise 13 in four or five groups each. The theorems and proofs are general arguments and carry no `script` mark, nor do the definition and Exercises 3, 6, 7, 10, 12, 13 and 16; they are marked `attacked` only.
