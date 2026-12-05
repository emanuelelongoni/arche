---
id: lesson.grp.pgroups.normalisers-grow
title: Normalisers grow, and maximal subgroups are normal of index p
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.p-group
    reason: Every theorem is about a finite p-group; the false statements on infinite p-groups and Exercise 14 use the element-wise definition.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof A of the theorem on normalisers and Proof B of the theorem on maximal subgroups begin from a non-trivial centre. Proof C of the centre theorem, given here, does not use it.
  - id: grp.cosets.normaliser
    reason: Every statement is about N_G(H), the largest subgroup of G in which H is normal; the proofs use that it is a subgroup containing H, and that H is normal in G exactly when N_G(H) = G.
  - id: grp.cosets.lagrange
    reason: Subgroups, quotients and indices in a group of order p^n are powers of p; the proofs use this at every step.
  - id: grp.cosets.index-multiplicative
    reason: The proof that a subgroup of index p is maximal, Exercise 5(a) and Exercise 12(a) use [G:K] [K:M] = [G:M].
  - id: grp.cosets.index-two-normal
    reason: The pair and Exercises 1, 6 and 10 use that a subgroup of index 2 is normal, so that its normaliser is the whole group; the example of S_3 inside S_4 uses that a subgroup of order 12 of S_4, having index 2, is normal.
  - id: grp.cosets.centre
    reason: Proofs A and B of the theorems use that Z(G) is a subgroup and is normal, and that its elements commute with everything.
  - id: grp.cosets.quotient-group
    reason: Proof A of the theorem on normalisers and Proof B of the theorem on maximal subgroups work in G/Z(G), of order |G|/|Z(G)|.
  - id: grp.cosets.subgroup-times-normal
    reason: Proof A forms the subgroup H Z(G), Proof B of the theorem on maximal subgroups forms M Z(G), and Exercise 13 forms M_1 M_2; each is a subgroup because one factor is normal.
  - id: grp.cosets.normalising-product
    reason: Exercise 14 uses that HK is a subgroup, with K normal in it, when H normalises K.
  - id: grp.cosets.product-formula
    reason: Exercise 13 computes the order of an intersection of two maximal subgroups from |M_1 M_2| = |M_1||M_2|/|M_1 cap M_2|.
  - id: grp.homs.correspondence
    reason: Proof A of the theorem on normalisers, Proofs A and B of the theorem on maximal subgroups, Proof A of the theorem on chains and the solution of Exercise 3 (the subgroups of order 9 of the Heisenberg group) pass between subgroups of G/K and subgroups of G containing K, keeping inclusions, normality and indices.
  - id: grp.homs.second-isomorphism
    reason: Proof B of the theorem on maximal subgroups identifies M Z(G)/M with Z(G)/(M cap Z(G)); Exercise 14 identifies HK/K with H/(H cap K).
  - id: grp.homs.first-isomorphism
    reason: The remark after the proof of the theorem on homomorphisms onto C_p uses that the kernel of a surjection onto C_p has index p; Exercise 5(c) uses that the image of G in S_p is isomorphic to G/K, and Exercise 13 that G/(M_1 cap M_2) is isomorphic to the image of the map into G/M_1 x G/M_2.
  - id: grp.homs.characteristic-subgroup
    reason: Proof C of the centre theorem notes that Z(M) is characteristic in M and so normal in G; it also checks this directly.
  - id: grp.foundations.order-of-power
    reason: Proof A of the theorem on maximal subgroups, Proof A of the theorem on chains and the solution of Exercise 4 find an element of order p in a non-trivial p-group as a power of any non-identity element.
  - id: grp.actions.coset-action
    reason: Proof B of the theorem on normalisers lets H act on the left cosets of H by left multiplication; Exercises 5(c) and 8 use the same action.
  - id: grp.actions.cosets-fixed-by-a-subgroup
    reason: Proof B of the theorem on normalisers identifies the cosets fixed by H with the cosets of H inside N_G(H).
  - id: grp.actions.fixed-point-congruence
    reason: Proof B of the theorem on normalisers, Proof C of the centre theorem and the solutions of Exercises 2(d) and 15 count fixed points modulo p.
  - id: grp.actions.smallest-prime-index
    reason: Exercise 5(b) uses that a subgroup whose index is the smallest prime dividing |G| is normal.
  - id: grp.actions.orbit-stabiliser
    reason: Exercise 5(c) uses that the size of an orbit divides the order of the acting group, to get p dividing the order of the image in S_p.
  - id: grp.actions.n-factorial
    reason: Exercise 5(c) uses that the action on the cosets of M gives a homomorphism to S_p whose kernel lies in M.
  - id: grp.actions.number-of-conjugates
    reason: The solutions of Exercises 12 and 15 use that H has as many conjugates as the index of N_G(H).
  - id: grp.homs.aut-of-cyclic
    reason: The solution of Exercise 7 uses that the automorphism group of a cyclic group of order p has order p - 1.
  - id: grp.pgroups.normal-meets-centre
    reason: The solution of Exercise 3 uses that a subgroup of order 9 of the Heisenberg group, being normal, meets the centre in more than the identity.
  - id: grp.pgroups.normal-of-order-p-central
    reason: The solution of Exercise 7 compares its argument with this theorem.
  - id: grp.solvable.derived-subgroup
    reason: Exercise 9 uses that G' is generated by commutators and lies in every normal subgroup with abelian quotient.
  - id: grp.solvable.solvable-group
    reason: Exercise 9(c) uses the definition of a solvable group by the derived series.
  - id: x.grp.pgroups.centre.05
    reason: Exercise 14 uses that G is a p-group when a normal subgroup N and the quotient G/N are, for any group G.
  - id: x.grp.pgroups.centre.04
    reason: Exercise 14 uses that a homomorphic image of a p-group is a p-group.
  - id: grp.permutations.normal-subgroups-of-s4
    reason: Exercise 14(c) uses the list of normal subgroups of S_4.
  - id: grp.sylow.existence
    reason: Exercise 17 takes a Sylow subgroup of a finite group that need not be a p-group.
  - id: grp.sylow.frattini-argument
    reason: Exercise 17 uses G = M N_G(P) for a normal subgroup M and a Sylow subgroup P of M.
  - id: grp.nilpotent.direct-product-of-sylows
    reason: Exercise 17 uses that a finite group whose Sylow subgroups are all normal is their direct product.
  - id: grp.pgroups.false-infinite-p-group-has-centre
    reason: The false statement on infinite p-groups reuses the group W built there and the fact that it is a p-group.
  - id: grp.zoo.q-and-q-mod-z
    reason: The false statement on homomorphisms of infinite p-groups uses the group C_(p^infinity) of complex roots of unity of p-power order, and the false statement on normalisers in infinite p-groups builds the locally dihedral 2-group D_(2^infinity) from C_(2^infinity), as a group of maps of the complex plane.
  - id: grp.zoo.heisenberg-p
    reason: The example of a normaliser chain and Exercise 3 work in the Heisenberg group of order 27, the upper unitriangular 3 x 3 matrices over F_3, written as triples.
  - id: grp.series.subnormal-subgroup
    reason: The theorem on chains concludes that every subgroup of a finite p-group is subnormal, which is defined there.
  - id: grp.products.direct-product
    reason: The false statement on the growth of a normaliser, and Exercise 6, work in D_4 x C_2.
  - id: grp.actions.stabilisers-conjugate
    reason: The example of S_3 inside S_4 uses that the conjugate of the stabiliser of 4 by g is the stabiliser of g(4).
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The example of S_3 inside S_4 uses that the 3-cycles generate A_4.
techniques: [tech.induct-through-the-centre, tech.lift-from-a-quotient, tech.count-fixed-points-mod-p, tech.restrict-the-action-to-a-subgroup, tech.interpret-the-fixed-points, tech.climb-by-normalisers, tech.choose-an-extremal-object, tech.multiply-by-a-normal-subgroup, tech.supplement-a-maximal-subgroup, tech.act-on-cosets, tech.use-the-smallest-prime-divisor, tech.act-by-conjugation-on-subgroups, tech.act-on-normal-subgroup-by-automorphisms, tech.map-into-a-product-by-components, tech.assemble-from-normal-subgroup-and-quotient, tech.abelianise, tech.frattini-argument, tech.argue-one-prime-at-a-time, tech.tabulate-and-guess, tech.search-the-small-groups-first, tech.do-linear-algebra-over-fp]
connections:
  - from: grp.actions.p-subgroup-normaliser-congruence
    rel: generalises
    to: grp.pgroups.normalisers-grow
    reason: Proof B of the theorem is that congruence for a proper subgroup H of a group of order p^n, where p divides [G:H]; the congruence holds for a p-subgroup of any finite group.
  - from: grp.pgroups.normalisers-grow
    rel: specialises
    to: grp.nilpotent.normaliser-condition
    reason: Finite p-groups are nilpotent, and in a nilpotent group every proper subgroup is smaller than its normaliser; Proof A of the theorem is the nilpotent proof with the centre in place of the upper central series.
  - from: grp.pgroups.maximal-subgroups
    rel: uses
    to: grp.pgroups.normalisers-grow
    reason: Proof A of the theorem on maximal subgroups applies the theorem on normalisers to a maximal subgroup and concludes that its normaliser is G.
  - from: grp.pgroups.maximal-subgroups
    rel: specialises
    to: grp.nilpotent.maximal-subgroups-normal
    reason: A maximal subgroup of a nilpotent group is normal of prime index; for a group of order p^n the prime is p.
  - from: grp.actions.smallest-prime-index
    rel: illuminates
    to: grp.pgroups.maximal-subgroups
    reason: In a group of order p^n the smallest prime dividing the order is p, so a subgroup of index p is normal by that theorem; Exercise 5 compares this with the proof through normalisers.
  - from: grp.pgroups.subgroups-subnormal
    rel: specialises
    to: grp.nilpotent.subgroups-subnormal
    reason: Every subgroup of a nilpotent group is subnormal; for a finite p-group the chain can be taken with every step of index p.
  - from: grp.pgroups.subgroups-subnormal
    rel: contrasts-with
    to: grp.pgroups.subgroups-of-every-order
    reason: That theorem gives normal subgroups of G of every order; this one puts a given subgroup at the bottom of a chain in which each term is normal only in the next, and Exercise 11 of the lesson on subgroups of every order shows that normal in G cannot be asked for.
  - from: grp.pgroups.homomorphism-onto-c-p
    rel: illuminates
    to: grp.pgroups.frattini-of-p-group
    reason: The maximal subgroups of a finite p-group are exactly the kernels of the homomorphisms onto C_p, which kill every p-th power and every commutator; this is the first step towards the description of the Frattini subgroup.
  - from: grp.pgroups.false-normalisers-grow-in-general
    rel: contrasts-with
    to: grp.pgroups.normalisers-grow
    reason: In S_3 the subgroup generated by a transposition is its own normaliser; its index 3 is not divisible by 2, which is where Proof B fails.
checks:
  scripts: [checks/normalisers_grow.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 10 changed units, the front matter, Techniques, Connections and the Check record"}
---

# Normalisers grow, and maximal subgroups are normal of index p

Throughout, $p$ is a prime and $G$ is a finite $p$-group, of order $p^n$ with $n \ge 0$ ([[grp.pgroups.p-group]]). By Lagrange's theorem ([[grp.cosets.lagrange]]) every subgroup, every quotient and every index in $G$ is a power of $p$. For a subgroup $H$ of a group $G$, the *normaliser* of $H$ is

$$N_G(H) = \lbrace g \in G : g H g^{-1} = H \rbrace ;$$

it is a subgroup of $G$ containing $H$, $H$ is normal in it, and it is the largest subgroup of $G$ in which $H$ is normal ([[grp.cosets.normaliser]]). So $N_G(H) = G$ exactly when $H$ is normal in $G$. A *maximal subgroup* of $G$ is a subgroup $M \ne G$ such that no subgroup $K$ satisfies $M < K < G$.

The dihedral group $D_m$ of order $2m$ is $\langle r, s \rangle$ with $|r| = m$, $|s| = 2$ and $s r s^{-1} = r^{-1}$; its elements are $r^i$ and $r^i s$ for $0 \le i < m$. Two products are used again and again: since $s r^{-i} = r^i s$,

$$r^i s r^{-i} = r^{2i} s, \qquad (r^j s)\, s\, (r^j s)^{-1} = r^j s\, s\, s\, r^{-j} = r^{2j} s .$$

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-dihedral-normaliser-chains check=attacked,script -->
**One subgroup of order 2, in two dihedral groups.**

*Case 1: $\langle s \rangle$ in $D_4$, of order $8$.* An element $g$ normalises $\langle s \rangle = \lbrace e, s \rbrace$ exactly when $g s g^{-1} = s$. By the products above, conjugating $s$ by $r^i$ or by $r^i s$ gives $r^{2i} s$, which is $s$ exactly when $r^{2i} = e$, that is $i \in \lbrace 0, 2 \rbrace$. So

$$N_{D_4}(\langle s \rangle) = \lbrace e, r^2, s, r^2 s \rbrace = \langle s, r^2 \rangle ,$$

of order $4$. It has index $2$ in $D_4$, so it is normal ([[grp.cosets.index-two-normal]]) and its own normaliser is $D_4$. The subgroups $\langle s \rangle < \langle s, r^2 \rangle < D_4$ have orders $2, 4, 8$.

*Case 2: $\langle s \rangle$ in $D_8$, of order $16$.* Now $|r| = 8$. As before, $g$ normalises $\langle s \rangle$ when $r^{2i} = e$, now meaning $i \in \lbrace 0, 4 \rbrace$:

$$N_{D_8}(\langle s \rangle) = \langle s, r^4 \rangle = \lbrace e, r^4, s, r^4 s \rbrace .$$

This subgroup is not normal: $r s r^{-1} = r^2 s$ is not in it. Conjugating its elements by $r^i$ or by $r^i s$ fixes $e$ and $r^4$ and sends $s$ to $r^{2i} s$ and $r^4 s$ to $r^{2i + 4} s$, so the conjugate stays inside exactly when $r^{2i} \in \lbrace e, r^4 \rbrace$, that is when $i$ is even. So

$$N_{D_8}(\langle s, r^4 \rangle) = \langle s, r^2 \rangle ,$$

of order $8$ and index $2$, whose normaliser is $D_8$. The chain is

$$\langle s \rangle \ <\ \langle s, r^4 \rangle \ <\ \langle s, r^2 \rangle \ <\ D_8 ,$$

of orders $2, 4, 8, 16$, each term the normaliser of the one before.

*For contrast.* In $S_3$ the subgroup $\langle (1\,2) \rangle$ is its own normaliser: conjugating $(1\,2)$ by $(1\,3)$ or by $(1\,2\,3)$ gives $(2\,3)$, and by $(2\,3)$ or by $(1\,3\,2)$ gives $(1\,3)$, so only $e$ and $(1\,2)$ normalise it.

**Prompt.** In both dihedral cases, take the normaliser again and again. How large is each step, where does the process stop, and what is each term to the next? Does the same happen in $S_3$?

<details>
<summary>What the two cases share</summary>

In $D_4$ and in $D_8$ each normaliser is exactly twice as large as the subgroup it normalises, and the process stops only when it reaches the whole group: in two steps for $D_4$, in three for $D_8$. Each term is normal in the next, because a subgroup is normal in its normaliser; but the early terms are not normal in the whole group. So the subgroup $\langle s \rangle$ sits at the bottom of a chain of subgroups, each normal of index $2$ in the next, that climbs to the whole group.

In $S_3$ the first step already fails. The theorem of this lesson says that in a finite $p$-group the first behaviour is forced: a proper subgroup is always strictly smaller than its normaliser ([[grp.pgroups.normalisers-grow]]), so the climb can only stop at the whole group. The group $S_3$ has order $6$, not a prime power.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.normalisers-grow check=attacked -->
**Theorem (normalisers grow).** Let $G$ be a finite $p$-group and $H$ a subgroup with $H \ne G$. Then $H$ is a proper subgroup of $N_G(H)$, so $[N_G(H) : H]$ is a power of $p$ greater than $1$.

Consequently, starting from any subgroup $H \ne G$ and taking normalisers repeatedly, $H \le N_G(H) \le N_G(N_G(H)) \le \cdots$, each inclusion is strict until $G$ is reached, and $G$ is reached after finitely many strict steps. Both hypotheses are needed: that $G$ is a $p$-group ([[grp.pgroups.false-normalisers-grow-in-general]]) and that $G$ is finite ([[grp.pgroups.false-normalisers-grow-in-infinite-p-groups]]).

<!-- unit: kind=theorem id=grp.pgroups.maximal-subgroups check=attacked -->
**Theorem (maximal subgroups).** Let $G$ be a finite $p$-group with $G \ne \lbrace e \rbrace$.

1. Every subgroup $H \ne G$ lies in at least one maximal subgroup of $G$. In particular $G$ has a maximal subgroup.
2. A subgroup $M$ of $G$ is maximal if and only if $[G : M] = p$.
3. Every maximal subgroup $M$ is normal in $G$, and $G/M$ is cyclic of order $p$.

Part 1 holds in every finite group: among the subgroups $K$ with $H \le K \ne G$, of which $H$ is one, choose one of largest order; no subgroup lies strictly between it and $G$. In part 2, the direction "index $p$ implies maximal" holds in every finite group, by the multiplicativity of the index. Part 3, and the other direction of part 2, fail for groups that are not $p$-groups ([[grp.pgroups.false-maximal-subgroups-normal-in-general]], [[grp.pgroups.false-maximal-subgroups-prime-index]]).

<!-- unit: kind=theorem id=grp.pgroups.subgroups-subnormal check=attacked -->
**Theorem (a chain from any subgroup up to $G$).** Let $G$ have order $p^n$ and let $H$ be a subgroup of order $p^k$. There are subgroups

$$H = H_0 < H_1 < \cdots < H_{n-k} = G$$

with $|H_i| = p^{k+i}$ and $H_i$ normal in $H_{i+1}$ for every $i < n - k$. In particular, if $k < n$, then $H$ is a normal subgroup of index $p$ of some subgroup of order $p^{k+1}$, and every subgroup of $G$ is subnormal ([[grp.series.subnormal-subgroup]]).

"Normal in the next term" cannot be strengthened to "normal in $G$": a subgroup of order $p^k$ need not lie in any normal subgroup of $G$ of order $p^{k+1}$ ([[x.grp.pgroups.subgroups-of-every-order.11]]).

<!-- unit: kind=theorem id=grp.pgroups.homomorphism-onto-c-p check=attacked -->
**Theorem (homomorphisms onto $C_p$).** Let $G$ be a finite $p$-group.

1. Every subgroup $H \ne G$ lies in a normal subgroup of $G$ of index $p$.
2. If $G \ne \lbrace e \rbrace$, there is a surjective homomorphism from $G$ onto the cyclic group $C_p$; given any subgroup $H \ne G$, it can be chosen with $H$ inside its kernel.

The normal subgroups of index $p$, the maximal subgroups, and the kernels of the surjections onto $C_p$ are the same subgroups.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.normalisers-grow.proof-centre-induction of=grp.pgroups.normalisers-grow check=attacked -->
**Proof A: through the centre.**

*Idea.* Central elements normalise every subgroup. If the centre is not inside $H$, multiplying $H$ by it gives a larger subgroup that normalises $H$. If the centre is inside $H$, divide by it, find a larger normaliser in the smaller group, and pull it back.

We use strong induction on $|G|$: assume the theorem for every $p$-group of smaller order. If $|G| = 1$ there is no subgroup $H \ne G$. Let $|G| > 1$, let $H \ne G$, and let $Z = Z(G)$, which is not trivial by [[grp.pgroups.centre-nontrivial]] and is a normal subgroup of $G$ ([[grp.cosets.centre]]).

*Case 1: $Z \not\subseteq H$.* Since $Z$ is normal, $HZ$ is a subgroup of $G$ ([[grp.cosets.subgroup-times-normal]]). It normalises $H$: for $h' \in H$ and $z \in Z$,

$$(h' z) H (h' z)^{-1} = h' \bigl( z H z^{-1} \bigr) h'^{-1} = h' H h'^{-1} = H ,$$

because $z$ commutes with every element of $H$, and $h' H h'^{-1} = H$ since $h' \in H$. So $HZ \subseteq N_G(H)$. And $HZ$ contains an element of $Z$ outside $H$. Hence $H < HZ \le N_G(H)$.

*Case 2: $Z \subseteq H$.* The quotient $\overline{G} = G/Z$ has order $|G|/|Z| < |G|$ ([[grp.cosets.quotient-group]]), and it is a $p$-group. By the correspondence theorem ([[grp.homs.correspondence]]), $\overline{H} = H/Z$ is a subgroup of $\overline{G}$, it is not all of $\overline{G}$ because $H \ne G$, and $H$ is exactly the set of $g \in G$ with $gZ \in \overline{H}$. The induction hypothesis gives $gZ \in N_{\overline{G}}(\overline{H})$ with $gZ \notin \overline{H}$. Then $g \notin H$. For $h \in H$,

$$g h g^{-1} Z = (gZ)(hZ)(gZ)^{-1} \in \overline{H} ,$$

so $g h g^{-1} \in H$. Thus $g H g^{-1} \subseteq H$, and the two sets have the same finite size, so $g H g^{-1} = H$. So $g \in N_G(H)$ and $g \notin H$.

In both cases $H < N_G(H)$. The index $[N_G(H) : H]$ is a power of $p$ by Lagrange's theorem, and it is not $1$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.cosets.centre]], [[grp.cosets.subgroup-times-normal]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]], [[grp.cosets.lagrange]].
*Packaging.* Strong induction on $|G|$, with two cases.

<!-- unit: kind=proof id=grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets of=grp.pgroups.normalisers-grow check=attacked -->
**Proof B: count the cosets that $H$ fixes.**

*Idea.* Let $H$ act on its own left cosets by left multiplication. The cosets it fixes are exactly the cosets of $H$ that lie in $N_G(H)$, so their number is $[N_G(H) : H]$. Since $H$ is a $p$-group, that number is congruent modulo $p$ to the number of all cosets, $[G : H]$, which $p$ divides.

Let $|G| = p^n$ and $|H| = p^k$ with $k < n$, and let $X$ be the set of left cosets of $H$ in $G$, so $|X| = [G : H] = p^{n-k}$, divisible by $p$. The group $G$ acts on $X$ by $g \cdot aH = gaH$ ([[grp.actions.coset-action]]); restrict this action to $H$. A coset $aH$ is fixed by every $h \in H$ exactly when $h a H = a H$ for all $h \in H$, that is $a^{-1} h a \in H$ for all $h \in H$, that is $a^{-1} H a \subseteq H$. Since $H$ is finite and $a^{-1} H a$ has $|H|$ elements, this says $a^{-1} H a = H$, which holds exactly when $a \in N_G(H)$ ([[grp.actions.cosets-fixed-by-a-subgroup]]). So the fixed cosets are the cosets $aH$ with $a \in N_G(H)$, the left cosets of $H$ in $N_G(H)$, and there are $[N_G(H) : H]$ of them.

The group $H$ has order a power of $p$ and $X$ is finite, so by the fixed-point congruence ([[grp.actions.fixed-point-congruence]])

$$[N_G(H) : H] \equiv |X| = [G : H] \equiv 0 \pmod p .$$

The coset $H$ itself is fixed, so $[N_G(H) : H] \ge 1$; being a positive multiple of $p$, it is at least $p$. Hence $H < N_G(H)$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.cosets-fixed-by-a-subgroup]], [[grp.actions.fixed-point-congruence]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count modulo $p$.

The lesson [[lesson.grp.actions.fixed-point-congruence]] gives the same proof in two lines, [[grp.pgroups.normalisers-grow.proof-fixed-cosets]], by quoting the congruence for $[N_G(H) : H]$ proved there; by the standard of this library the two are one idea.

**Comparing the two proofs.** They have different ideas.

- Proof A uses the centre and an induction. It shows something about where the larger normaliser comes from: either from central elements outside $H$, or from the normaliser of $H/Z(G)$ one level up. It works, with the upper central series in place of the centre, for every nilpotent group, finite or not ([[grp.nilpotent.normaliser-condition]]).
- Proof B uses no centre and no induction. It shows more than the theorem: $[N_G(H) : H] \equiv [G : H] \pmod p$. And it uses only that $H$ is a $p$-group and that $p$ divides $[G : H]$, so it proves that **a $p$-subgroup of any finite group whose index is divisible by $p$ is smaller than its normaliser** ([[grp.actions.p-subgroup-normaliser-congruence]]). That form is a step in the proof of the Sylow theorems ([[grp.sylow.existence]]). Because Proof B does not use the centre, it can be used to prove that the centre is not trivial (Proof C of [[grp.pgroups.centre-nontrivial]] below).

<!-- unit: kind=proof id=grp.pgroups.maximal-subgroups.proof-normaliser-of-a-maximal-subgroup of=grp.pgroups.maximal-subgroups check=attacked -->
**Proof A of the theorem on maximal subgroups: the normaliser of a maximal subgroup.**

*Idea.* The normaliser of a maximal subgroup $M$ is strictly larger than $M$, so it is $G$. Then $G/M$ is a non-trivial $p$-group with no subgroups but the trivial one and itself, which forces order $p$.

*Part 1* is shown after the statement.

*Part 3.* Let $M$ be maximal. By [[grp.pgroups.normalisers-grow]], $M < N_G(M) \le G$. By maximality $N_G(M) = G$, so $M$ is normal. The quotient $G/M$ has order $p^j$ with $j \ge 1$, since $M \ne G$. By the correspondence theorem ([[grp.homs.correspondence]]) the subgroups of $G/M$ correspond to the subgroups $K$ with $M \le K \le G$, and by maximality there are only two of these, $M$ and $G$. So $G/M$ has exactly two subgroups. Choose $x \in G/M$ other than the identity; its order is $p^t$ with $t \ge 1$, so $y = x^{p^{t-1}}$ has order $p$ ([[grp.foundations.order-of-power]]). The subgroup $\langle y \rangle$ is not trivial, so it is all of $G/M$. Hence $|G/M| = p$, and a group of order $p$ is cyclic.

*Part 2.* If $M$ is maximal, part 3 gives $[G : M] = p$. Conversely, let $[G : M] = p$ and let $M \le K \le G$. Then $[G : K] \cdot [K : M] = p$ ([[grp.cosets.index-multiplicative]]), so $[K : M] = 1$ or $[G : K] = 1$, that is $K = M$ or $K = G$. And $M \ne G$. So $M$ is maximal. $\blacksquare$

*Uses.* [[grp.pgroups.normalisers-grow]], [[grp.homs.correspondence]], [[grp.foundations.order-of-power]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.maximal-subgroups.proof-centre-inside-or-outside of=grp.pgroups.maximal-subgroups check=attacked -->
**Proof B of part 3: is the centre inside $M$ or not?**

*Idea.* If the centre is not inside $M$, then $M Z(G)$ is larger than $M$, so it is $G$, and a subgroup that together with central elements makes up $G$ is normal. If the centre is inside $M$, pass to $G/Z(G)$.

We use strong induction on $|G|$. Let $M$ be a maximal subgroup of $G$, and $Z = Z(G)$, a non-trivial normal subgroup ([[grp.pgroups.centre-nontrivial]], [[grp.cosets.centre]]).

*Case 1: $Z \not\subseteq M$.* Then $MZ$ is a subgroup ([[grp.cosets.subgroup-times-normal]]) strictly containing $M$, so $MZ = G$ by maximality. For $g = mz$ with $m \in M$, $z \in Z$, we get $g M g^{-1} = m (z M z^{-1}) m^{-1} = m M m^{-1} = M$. So $M$ is normal. Then $G/M$ has exactly two subgroups, by maximality and the correspondence theorem, and the argument of Proof A gives $|G/M| = p$. (In this case $G/M = MZ/M$ is isomorphic to $Z/(M \cap Z)$ by [[grp.homs.second-isomorphism]], a quotient of an abelian group.)

*Case 2: $Z \subseteq M$.* By the correspondence theorem, the subgroups of $G/Z$ containing $M/Z$ correspond to the subgroups of $G$ containing $M$, so $M/Z$ is a maximal subgroup of $G/Z$. The group $G/Z$ is a $p$-group of order less than $|G|$, and not trivial, since it has the proper subgroup $M/Z$. By the induction hypothesis $M/Z$ is normal of index $p$ in $G/Z$. By the correspondence theorem $M$ is normal in $G$ and $[G : M] = [G/Z : M/Z] = p$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.cosets.centre]], [[grp.cosets.subgroup-times-normal]], [[grp.homs.correspondence]], [[grp.homs.second-isomorphism]].
*Packaging.* Strong induction on $|G|$, with two cases.

**Comparing the two proofs.** Proof A is short because the work was done in [[grp.pgroups.normalisers-grow]]; with Proof B of that theorem behind it, it never uses the centre. Proof B repeats the case split of Proof A of the theorem on normalisers, applied to $M$ alone; it does not use that normalisers grow, but it needs the centre. In Case 1 it shows a little more: when $Z(G) \not\subseteq M$, the quotient $G/M$ is a quotient of the abelian group $Z(G)$. Both proofs get the index from the same fact, that a non-trivial $p$-group with only two subgroups has order $p$.

<!-- unit: kind=proof id=grp.pgroups.subgroups-subnormal.proof-climb-inside-the-normaliser of=grp.pgroups.subgroups-subnormal check=attacked -->
**Proof A of the theorem on chains: climb inside the normaliser.**

*Idea.* $H$ is normal in $N_G(H)$, and $N_G(H)/H$ is a non-trivial $p$-group. A subgroup of order $p$ of that quotient pulls back to a subgroup in which $H$ is normal of index $p$. Repeat.

We use induction on $n - k$. If $k = n$, then $H = G$ and the chain $H_0 = G$ will do. Let $k < n$ and put $N = N_G(H)$. By [[grp.pgroups.normalisers-grow]], $H < N$, and $H$ is normal in $N$. So $N/H$ is a group of order $p^j$ with $j \ge 1$. Choose a non-identity element of $N/H$; a power of it has order $p$ ([[grp.foundations.order-of-power]]) and generates a subgroup $C$ of order $p$. Let $H_1 = \lbrace g \in N : gH \in C \rbrace$. By the correspondence theorem ([[grp.homs.correspondence]]), $H_1$ is a subgroup of $N$ containing $H$, of order $p \cdot p^k = p^{k+1}$. And $H$ is normal in $H_1$, because it is normal in $N$ and $H_1 \le N$. Now $H_1$ has order $p^{k+1}$ and $n - (k+1) < n - k$, so by the induction hypothesis there is a chain $H_1 < H_2 < \cdots < H_{n-k} = G$ with each term normal of index $p$ in the next. Put $H_0 = H$ in front. $\blacksquare$

*Uses.* [[grp.pgroups.normalisers-grow]], [[grp.foundations.order-of-power]], [[grp.homs.correspondence]].
*Packaging.* Induction on $n - k$, building the chain from the bottom.

<!-- unit: kind=proof id=grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup of=grp.pgroups.subgroups-subnormal check=attacked -->
**Proof B of the theorem on chains: come down through a maximal subgroup.**

*Idea.* $H$ lies in a maximal subgroup $M$, which is normal of index $p$. Find the chain from $H$ to $M$ inside the smaller group $M$, and add $G$ on top.

We use strong induction on $n$, for all subgroups at once. If $H = G$ there is nothing to do. Otherwise, by part 1 of [[grp.pgroups.maximal-subgroups]], $H$ lies in a maximal subgroup $M$ of $G$, and by parts 2 and 3, $M$ is normal in $G$ of order $p^{n-1}$. The group $M$ is a $p$-group of smaller order containing $H$, so the induction hypothesis gives a chain $H = H_0 < H_1 < \cdots < H_{n-1-k} = M$ with $|H_i| = p^{k+i}$ and each term normal in the next. Put $H_{n-k} = G$; then $H_{n-k-1} = M$ is normal in $G$ with index $p$. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-subgroups]].
*Packaging.* Strong induction on $n$, building the chain from the top.

**Comparing the two proofs.** Proof A rests on the theorem on normalisers directly. Proof B rests on [[grp.pgroups.maximal-subgroups]], which follows from the theorem on normalisers by Proof A of that theorem, or from the non-trivial centre by its Proof B, without normalisers. They build different chains. Proof A starts at $H$ and chooses $H_1$ inside $N_G(H)$, so the first step is controlled. Proof B starts at $G$ and chooses $H_{n-k-1}$ normal in $G$, so the last step is controlled. A third route, used for all nilpotent groups, multiplies $H$ by the terms $Z_i$ of the upper central series: each $H Z_i$ is normal in $H Z_{i+1}$ ([[grp.nilpotent.subgroups-subnormal]]). It gives a chain with at most $c$ strict steps, where $c$ is the nilpotency class, and never more than $n - k$, since each strict step multiplies the order by a power of $p$ greater than $1$. It can be shorter than the chains above: for $H = \lbrace e \rbrace$ in an abelian group of order $p^n$ with $n \ge 2$ it is $\lbrace e \rbrace < G$, one step instead of $n$. It need not be: for $H = \langle s, r^2 \rangle$ in $D_8$, of class $3$, the upper central series is $\lbrace e \rbrace < \langle r^4 \rangle < \langle r^2 \rangle < D_8$, so $H Z_0 = H Z_1 = H Z_2 = H < H Z_3 = D_8$, one strict step, as for the chains above. Its steps need not have index $p$, and some may be equalities.

<!-- unit: kind=proof id=grp.pgroups.homomorphism-onto-c-p.proof-quotient-by-a-maximal-subgroup-above-h of=grp.pgroups.homomorphism-onto-c-p check=attacked -->
**Proof of the theorem on homomorphisms onto $C_p$.**

*Idea.* A maximal subgroup above $H$ is normal of index $p$; the quotient map onto it is the homomorphism.

*Part 1.* Let $H \ne G$. By part 1 of [[grp.pgroups.maximal-subgroups]], $H \le M$ for some maximal subgroup $M$, and by part 3, $M$ is normal of index $p$.

*Part 2.* Let $G \ne \lbrace e \rbrace$ and $H \ne G$; if no $H$ is given, take $H = \lbrace e \rbrace$, which is not $G$. With $M$ as in part 1, $G/M$ is cyclic of order $p$, so there is an isomorphism $\theta$ from $G/M$ onto $C_p$. The composite of the quotient map $G \to G/M$ with $\theta$ is a surjective homomorphism with kernel $M$, which contains $H$. $\blacksquare$

For the last sentence of the statement: the kernel $K$ of a surjection $G \to C_p$ is normal with $G/K$ of order $p$ ([[grp.homs.first-isomorphism]]), so it has index $p$; and subgroups of index $p$ are exactly the maximal subgroups, all normal, by [[grp.pgroups.maximal-subgroups]].

*Uses.* [[grp.pgroups.maximal-subgroups]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.centre-nontrivial.proof-induct-through-a-maximal-subgroup of=grp.pgroups.centre-nontrivial check=attacked -->
**Proof C of [[grp.pgroups.centre-nontrivial]]: induct through a maximal subgroup.**

The proofs in [[lesson.grp.pgroups.centre]] reduce the class equation modulo $p$, or apply the fixed-point congruence to conjugation, which is the same count. This proof has a different skeleton: it finds the central element inside the centre of a maximal subgroup.

*Idea.* A maximal subgroup $M$ is normal of index $p$, and by induction its centre $Z(M)$ is not trivial. An element $g$ outside $M$ acts on $Z(M)$ by conjugation; a fixed point other than $e$ commutes with $M$ and with $g$, and $M$ and $g$ generate $G$.

*No circle.* The theorem on maximal subgroups is used here through its Proof A, which uses the theorem on normalisers, which is used through its Proof B. Neither of those uses the centre.

We prove by induction on $n$ that a group $G$ of order $p^n$ with $n \ge 1$ has $Z(G) \ne \lbrace e \rbrace$; then $|Z(G)|$ is a power of $p$ greater than $1$, so $p$ divides it. If $n = 1$, $G$ is cyclic, hence abelian, and $Z(G) = G$. Let $n \ge 2$.

By [[grp.pgroups.maximal-subgroups]], $G$ has a maximal subgroup $M$, normal in $G$, of order $p^{n-1} \ge p$. By the induction hypothesis $Z(M) \ne \lbrace e \rbrace$, and $|Z(M)|$ is a positive power of $p$.

*$Z(M)$ is normal in $G$.* Let $g \in G$, $z \in Z(M)$ and $m \in M$. Since $M$ is normal, $g z g^{-1} \in M$ and $g^{-1} m g \in M$, so

$$(g z g^{-1})\, m = g\, z\, (g^{-1} m g)\, g^{-1} = g\, (g^{-1} m g)\, z\, g^{-1} = m\, (g z g^{-1}) .$$

So $g z g^{-1} \in Z(M)$. (This is the general fact that $Z(M)$ is characteristic in $M$, hence normal in $G$: [[grp.homs.characteristic-subgroup]].)

*A fixed point.* Choose $g \in G$ with $g \notin M$. The cyclic group $\langle g \rangle$ has order a power of $p$, and it acts on the finite set $Z(M)$ by conjugation, $g^i \cdot z = g^i z g^{-i}$. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) the number of fixed points is congruent to $|Z(M)| \equiv 0$ modulo $p$. The identity is fixed, so at least $p \ge 2$ points are fixed, and there is $z \in Z(M)$ with $z \ne e$ and $g z g^{-1} = z$.

*That $z$ is central.* The quotient $G/M$ has order $p$, so it is generated by any of its non-identity elements, such as $gM$. So every $x \in G$ has $xM = g^i M$ for some $i$, that is $x = g^i m$ with $m \in M$. The element $z$ commutes with $g$, and with $m$ because $z \in Z(M)$, so it commutes with $x$. Hence $z \in Z(G)$ and $Z(G) \ne \lbrace e \rbrace$. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-subgroups]] (through [[grp.pgroups.maximal-subgroups.proof-normaliser-of-a-maximal-subgroup]] and [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]]), [[grp.actions.fixed-point-congruence]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Induction on $n$.

Compared with the class-equation proofs, this one uses the fixed-point congruence twice (once inside Proof B of the theorem on normalisers, once here), but each time for a small, well-chosen action, and never counts conjugacy classes. It also says where to look for central elements: inside the centre of any maximal subgroup, among the elements fixed by one element outside it.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-normaliser-chain-in-heisenberg check=attacked,script -->
**Example (a normaliser chain in the Heisenberg group of order 27).** Let $G$ be the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$ ([[grp.zoo.heisenberg-p]]), written as triples $(a, b, c)$ for the matrix with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$, so that

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') .$$

The identity is $(0, 0, 0)$ and the centre is $\lbrace (0, 0, c) \rbrace$. Let $x = (1, 0, 0)$ and $H = \langle x \rangle = \lbrace (0,0,0), (1,0,0), (2,0,0) \rbrace$, a subgroup of order $3$ not inside the centre. For $g = (a, b, c)$ one computes $g x g^{-1} = (1, 0, -b)$, so $g$ normalises $H$ exactly when $b = 0$:

$$N_G(H) = \lbrace (a, 0, c) \rbrace ,$$

of order $9$. That is the kernel of the homomorphism $(a, b, c) \mapsto b$ onto $\mathbb{F}_3$, so it is normal, and its normaliser is $G$. The chain is $H < N_G(H) < G$, of orders $3, 9, 27$.

<!-- unit: kind=example id=grp.pgroups.eg-maximal-subgroups-of-small-groups check=attacked,script -->
**Example (the maximal subgroups of the groups of order 8).** By [[grp.pgroups.maximal-subgroups]] these are the subgroups of order $4$, all normal.

- $C_8$, written additively as the integers modulo $8$: one, $\lbrace 0, 2, 4, 6 \rbrace$, since a cyclic group has one subgroup of each order.
- $D_4$: three, $\langle r \rangle$, $\langle s, r^2 \rangle$ and $\langle rs, r^2 \rangle$.
- $Q_8$: three, $\langle i \rangle$, $\langle j \rangle$ and $\langle k \rangle$.
- $C_4 \times C_2$: three (Exercise 3).
- $C_2^3$: seven (Exercise 3).

The numbers $1, 3, 3, 3, 7$ are all $1$ modulo $2$; why they must be is [[grp.pgroups.maximal-subgroup-count]].

<!-- unit: kind=example id=grp.pgroups.eg-s3-in-s4 check=attacked,script -->
**Non-example ($S_3$ inside $S_4$).** Let $K$ be the set of permutations in $S_4$ that fix $4$, a copy of $S_3$ of order $6$ and index $4$.

*$K$ is maximal.* A subgroup strictly containing $K$ has order a proper multiple of $6$ dividing $24$, so $12$ or $24$. A subgroup of order $12$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and contains every square; every $3$-cycle $c$ is a square, $c = (c^2)^2$, so it contains all eight $3$-cycles, which generate $A_4$ ([[grp.permutations.an-generated-by-3-cycles]]); having order $12$, it is $A_4$. But $A_4$ contains no transposition, while $K$ does. So only $S_4$ strictly contains $K$.

*$K$ is its own normaliser.* For $g \in S_4$, the conjugate $g K g^{-1}$ is the set of permutations fixing $g(4)$ ([[grp.actions.stabilisers-conjugate]]). The permutations fixing $4$ include $(1\,2)$, $(1\,3)$ and $(2\,3)$, which together move $1$, $2$ and $3$; so $4$ is the only point fixed by all of $K$, and $g K g^{-1} = K$ only when $g(4) = 4$, that is $g \in K$.

So in a group that is not a $p$-group a maximal subgroup can be self-normalising and of index $4$, not prime. The theorems of this lesson exclude both in a $p$-group.

<!-- unit: kind=false-statement id=grp.pgroups.false-normalisers-grow-in-general check=attacked,script -->
**False: "in a finite group, a proper subgroup is properly contained in its normaliser"** (the hypothesis that $G$ is a $p$-group, dropped).

*Why it is tempting.* It holds in every abelian group, every finite $p$-group and every nilpotent group (finite or not, [[grp.nilpotent.normaliser-condition]]), and the first examples one computes are of this kind. It does not hold in every $p$-group: an infinite one can fail it ([[grp.pgroups.false-normalisers-grow-in-infinite-p-groups]]).

*Witness.* $H = \langle (1\,2) \rangle$ in $S_3$ is its own normaliser (the pair, "for contrast"). By Lagrange's theorem a subgroup strictly between $H$ and $S_3$ would have order $4$, which does not divide $6$; so $H$ is maximal, and as it is not normal its normaliser is $H$.

*Where the argument fails.* In Proof A at the first step: the centre of $S_3$ is trivial. In Proof B at the last step: $H$ is a $2$-group, and the count still holds, $[N_G(H) : H] \equiv [G : H] \pmod 2$, but $[G : H] = 3$ is odd. Indeed $H$ acting on the three cosets of $H$ fixes the coset $H$ and swaps the other two, and the congruence reads $1 \equiv 3$.

<!-- unit: kind=false-statement id=grp.pgroups.false-maximal-subgroups-normal-in-general check=attacked,script -->
**False: "the maximal subgroups of a finite group are normal."**

*Why it is tempting.* In abelian groups and in $p$-groups they are, and a subgroup of index $2$ is always normal.

*Witness.* $\langle (1\,2) \rangle$ in $S_3$ is maximal (previous witness), and $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$ is not in it.

*Where the argument fails.* Proof A of [[grp.pgroups.maximal-subgroups]] gets $N_G(M) > M$ from [[grp.pgroups.normalisers-grow]], which fails here: $N_{S_3}(M) = M$.

<!-- unit: kind=false-statement id=grp.pgroups.false-maximal-subgroups-prime-index check=attacked,script -->
**False: "a maximal subgroup of a finite group has prime index."**

*Why it is tempting.* A subgroup of prime index is always maximal, and in a $p$-group, and in the first non-abelian groups ($S_3$, $D_4$, $Q_8$, $D_5$), every maximal subgroup does have prime index.

*Witness.* A subgroup $C = \langle (1\,2\,3) \rangle$ of order $3$ in $A_4$ is maximal of index $4$: a subgroup strictly containing it has order $6$ or $12$, and $A_4$ has no subgroup of order $6$ ([[grp.pgroups.false-converse-of-lagrange]]). No group of order less than $12$ is a witness: the script checks all nineteen groups of those orders. The example $S_3$ in $S_4$ above is a second witness.

*Where the argument fails.* In Proof A of [[grp.pgroups.maximal-subgroups]], $M$ is normal, so the subgroups between $M$ and $G$ are those of $G/M$, and a non-trivial $p$-group with only two subgroups has order $p$. In $A_4$ the subgroup $C$ is not normal, there is no quotient $A_4/C$, and the index is not controlled.

<!-- unit: kind=false-statement id=grp.pgroups.false-index-p-squared-normal check=attacked,script -->
**False: "a subgroup of index $p^2$ in a $p$-group is normal."**

*Why it is tempting.* A subgroup of index $p$ is always normal, and in the first examples one meets ($Q_8$ and the abelian groups) every subgroup is normal.

*Witness.* $\langle s \rangle$ has index $4$ in $D_4$ and is not normal: $r s r^{-1} = r^2 s$.

*Where the argument fails.* The theorem on normalisers gives only $N_G(H) > H$, so a subgroup of index $p^2$ has a normaliser of index $1$ or $p$. Normality needs index $1$, and nothing forces it.

<!-- unit: kind=false-statement id=grp.pgroups.false-normality-transitive check=attacked,script -->
**False: "in a $p$-group, a normal subgroup of a normal subgroup is normal."**

*Why it is tempting.* The theorem on chains builds subgroups each normal in the next, and every step there has index $p$, which looks as strong as normality.

*Witness.* In $D_4$, $\langle s \rangle$ has index $2$ in $\langle s, r^2 \rangle$, so it is normal there; $\langle s, r^2 \rangle$ has index $2$ in $D_4$, so it is normal there; but $\langle s \rangle$ is not normal in $D_4$. This is the witness of [[grp.cosets.false-normality-transitive]], and no group of order less than $8$ is a witness: the script checks the nine groups of those orders.

*Where the argument fails.* For $K \trianglelefteq N \trianglelefteq G$ and $g \in G$, conjugation by $g$ carries $N$ to itself and so carries $K$ to a subgroup $g K g^{-1}$ of $N$, of the same order; but nothing makes it $K$ unless $g \in N$. What does pass down is a subgroup of $N$ that every automorphism of $N$ keeps ([[grp.homs.characteristic-subgroup]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-normaliser-grows-by-p check=attacked,script -->
**False: "if $H$ is a subgroup of a $p$-group that is not normal, then $[N_G(H) : H] = p$."**

*Why it is tempting.* In both cases of the pair each normaliser was exactly $p = 2$ times the subgroup, and Proof A of the theorem on chains climbs one factor $p$ at a time.

*Witness.* In $D_4 \times C_2$, with $C_2 = \lbrace e, t \rbrace$, let $H = \langle (s, e) \rangle$, of order $2$. An element $(g, c)$ normalises $H$ exactly when $g s g^{-1} = s$, so $N(H) = \langle s, r^2 \rangle \times C_2$, of order $8$, and $[N(H) : H] = 4$. And $H$ is not normal, since $(r, e)$ conjugates $(s, e)$ to $(r^2 s, e)$.

*Where the argument fails.* The theorem bounds the growth from below, by $p$, and Proof B gives a congruence modulo $p$, not an equality. Proof A of the theorem on chains chooses one factor $p$ inside $N_G(H)$; the normaliser itself can be larger.

<!-- unit: kind=false-statement id=grp.pgroups.false-normalisers-grow-in-infinite-p-groups check=attacked -->
**False: "in a $p$-group, finite or infinite, a proper subgroup is properly contained in its normaliser"** (the hypothesis that $G$ is finite, dropped).

*Why it is tempting.* The element-wise definition of a $p$-group does not mention finiteness, and the statement does not mention orders.

*Witness.* Use the infinite $p$-group $W$ of [[grp.pgroups.false-infinite-p-group-has-centre]]: $A$ is the infinite group of finitely supported sequences over $\mathbb{F}_p$, $B$ is the group of finitely supported functions $A \to \mathbb{F}_p$, $A$ acts on $B$ by translation, $(a \cdot f)(x) = f(x - a)$, and $W$ is the set of pairs $(f, a)$ with $(f, a)(g, b) = (f + a \cdot g, a + b)$. Every element of $W$ has order dividing $p^2$, as shown there. Let $H = \lbrace (0, a) : a \in A \rbrace$, a subgroup, and not all of $W$. Let $(f, b) \in W$. Since $(f, b) = (f, 0)(0, b)$ and $(0, b) \in H$, the element $(f, b)$ normalises $H$ exactly when $(f, 0)$ does. Now $(f, 0)^{-1} = (-f, 0)$ and, for $a \in A$,

$$(f, 0)(0, a)(-f, 0) = (f, a)(-f, 0) = (f - a \cdot f,\ a) .$$

This lies in $H$ for every $a$ exactly when $a \cdot f = f$ for every $a \in A$. As shown there, a finitely supported function on the infinite set $A$ that is unchanged by every translation is $0$. So $N_W(H) = H$.

*Where the argument fails.* Proof A: the centre of $W$ is trivial. Proof B: $H$ has infinite index, and the fixed-point congruence is a statement about finite sets.

*A further feature of infinite $p$-groups: even where normalisers do grow, the climb need not reach the group in finitely many steps.* Let $A = C_{2^\infty}$, the group of complex numbers $\omega$ with $\omega^{2^k} = 1$ for some $k \ge 0$ ([[grp.zoo.q-and-q-mod-z]]), and for $k \ge 0$ let $\mu_k = \lbrace \omega : \omega^{2^k} = 1 \rbrace$, cyclic of order $2^k$. Every subgroup of $A$ is $A$ or some $\mu_k$. Indeed, let $B \ne A$ be a subgroup, and choose $j$ with $\mu_j \not\subseteq B$. If $\omega \in B$ has order $2^k$, then $\omega$ generates the cyclic group $\mu_k$ of order $2^k$, so $\mu_k \subseteq B$, and $k < j$ since $\mu_j \subseteq \mu_k$ when $k \ge j$. So $B$ is the union of those of $\mu_0 \subseteq \mu_1 \subseteq \cdots \subseteq \mu_{j-1}$ that it contains, which is the largest of them. Now let $G$ be the set of maps $\mathbb{C} \to \mathbb{C}$ of the forms $z \mapsto \omega z$ and $z \mapsto \omega \bar z$ with $\omega \in A$. Write $\omega$ for the first map, $s$ for complex conjugation $z \mapsto \bar z$, and $\omega s$ for the composite $z \mapsto \omega \bar z$. For $\omega \in A$ we have $|\omega| = 1$, so $\bar \omega = \omega^{-1}$, and therefore $s \omega$ is the map $z \mapsto \overline{\omega z} = \omega^{-1} \bar z$, that is $s \omega = \omega^{-1} s$. With this, a composite of two maps of $G$ is again in $G$: $\omega \omega'$ is multiplication by $\omega \omega'$, $\omega (\omega' s) = (\omega \omega') s$, $(\omega s) \omega' = (\omega \omega'^{-1}) s$ and $(\omega s)(\omega' s) = \omega \omega'^{-1} s s = \omega \omega'^{-1}$, since $s s$ is the identity map. The identity map is the element $1$ of $A$; the inverse of $\omega$ is $\omega^{-1}$, and $\omega s$ is its own inverse by the last formula; and composition of maps is associative. So $G$ is a group under composition, with $A$ a subgroup, $s^2 = e$ and $s \omega s^{-1} = \omega^{-1}$. The maps listed are all different: $\omega$ and $\omega s$ both send $1$ to $\omega$, so the value at $1$ determines $\omega$, while $\omega$ sends $i$ to $\omega i$ and $\omega s$ sends it to $-\omega i$. We call $G$ the *locally dihedral $2$-group* $D_{2^\infty}$, since it is the union of its finite subgroups $H_k$ below, which for $k \ge 2$ are dihedral of order $2^{k+1}$. It is not the infinite dihedral group of the maps $x \mapsto \pm x + m$ of $\mathbb{Z}$, which is not a $2$-group, since $x \mapsto x + 1$ has infinite order. Every element of $G$ has order a power of $2$: $\omega$ does, and $(\omega s)^2 = \omega \omega^{-1} s^2 = e$. Conjugating a reflection $\omega s$ by $\eta \in A$ gives $\eta \omega s \eta^{-1} = \eta \omega \eta s = \eta^2 \omega s$, and conjugating by $s$ sends $\omega$ to $\omega^{-1}$.

*Normalisers grow in $G$.* Let $H \ne G$. If $H \subseteq A$, then $H$ is $A$ or some $\mu_k$; each is kept by conjugation by elements of $A$ (which is abelian) and by $s$ (which sends every element to its inverse, and a subgroup contains the inverses of its elements), so $H$ is normal and $N_G(H) = G > H$. Otherwise $H$ contains a reflection $\omega s$. Let $B = H \cap A$. Every reflection $\omega' s$ in $H$ lies in $B \omega s$, since $(\omega' s)(\omega s)^{-1} = \omega' s\, s\, \omega^{-1} = \omega' \omega^{-1}$ lies in $H$ and in $A$; so $H = B \cup B \omega s$. As $H \ne G$, $B \ne A$, so $B = \mu_k$ for some $k$. Choose $\eta \in \mu_{k+1}$ outside $\mu_k$. Then $\eta^2 \in \mu_k$, so conjugation by $\eta$ fixes every element of $B$ (as $A$ is abelian) and sends $\zeta \omega s$, for $\zeta \in B$, to $\eta^2 \zeta \omega s \in B \omega s$. So $\eta H \eta^{-1} \subseteq H$; since $H$ is finite, of order $2 |B| = 2^{k+1}$, and conjugation is injective, $\eta H \eta^{-1} = H$. So $\eta \in N_G(H)$, and $\eta \notin H$ since $\eta \in A$ and $\eta \notin B$.

*The climb from $\langle s \rangle$ never ends.* Let $H_k = \mu_k \cup \mu_k s$, a subgroup of order $2^{k+1}$, with $H_0 = \langle s \rangle$. Conjugation by $\eta \in A$ fixes every element of $\mu_k$ and sends $\omega s$ to $\eta^2 \omega s$. So $\eta H_k \eta^{-1} \subseteq H_k$ exactly when $\eta^2 \omega s \in \mu_k s$ for every $\omega \in \mu_k$, that is when $\eta^2 \in \mu_k$, that is when $\eta \in \mu_{k+1}$ (as $\eta^{2^{k+1}} = (\eta^2)^{2^k}$); and since $H_k$ is finite and conjugation is injective, $\eta H_k \eta^{-1} \subseteq H_k$ holds exactly when $\eta H_k \eta^{-1} = H_k$, that is when $\eta$ normalises $H_k$; and $\eta s$ normalises $H_k$ exactly when $\eta$ does, since $s \in H_k$. So $N_G(H_k) = H_{k+1}$. The chain $H_0 < H_1 < H_2 < \cdots$ is strictly increasing, every term is finite, and its union is $G$; so it never reaches $G$.

<!-- unit: kind=false-statement id=grp.pgroups.false-infinite-p-group-onto-c-p check=attacked -->
**False: "a non-trivial $p$-group has a maximal subgroup, and a homomorphism onto $C_p$"** (the hypothesis that $G$ is finite, dropped).

*Why it is tempting.* Both hold for every non-trivial finite $p$-group, and the proofs seem to need only a largest proper subgroup.

*Witness.* $C_{p^\infty}$, the group of complex numbers $\omega$ with $\omega^{p^k} = 1$ for some $k \ge 0$, under multiplication ([[grp.zoo.q-and-q-mod-z]]). It is an infinite abelian $p$-group. Every element is a $p$-th power inside it: if $\omega^{p^k} = 1$ and $\eta$ is a complex number with $\eta^p = \omega$, then $\eta^{p^{k+1}} = 1$, so $\eta \in C_{p^\infty}$. A homomorphism $\varphi$ to $C_p$ therefore sends $\omega = \eta^p$ to $\varphi(\eta)^p = e$, so it is trivial. Suppose $M$ were a maximal subgroup. It is normal, since the group is abelian, and $C_{p^\infty}/M$ has exactly two subgroups, so it is generated by any of its non-identity elements and is cyclic; an infinite cyclic group, or a finite one of composite order, has further subgroups, so $C_{p^\infty}/M$ is cyclic of some prime order $q$. The quotient map followed by an isomorphism onto $C_q$ is then a non-trivial homomorphism onto $C_q$. But every element of $C_{p^\infty}$ is a $q$-th power: for $q = p$ this was shown above, and for $q \ne p$, if $\omega^{p^k} = 1$, choose $q'$ with $q q' \equiv 1$ modulo $p^k$; then $\omega = (\omega^{q'})^q$. So every homomorphism to $C_q$ is trivial, as for $C_p$. Hence there is no maximal subgroup.

*Where the argument fails.* At part 1 of [[grp.pgroups.maximal-subgroups]]: choosing a proper subgroup of largest order needs finitely many subgroups, or at least a bound on their orders. In $C_{p^\infty}$ the groups of $p^k$-th roots of unity, $k = 0, 1, 2, \dots$, form an infinite strictly increasing chain of proper subgroups whose union is the whole group, so there is no largest proper subgroup of the kind the argument needs.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find $N_G(H)$ for every subgroup $H$ of $G = D_4$, and for every subgroup $H$ of $G = Q_8$.

<details>
<summary>Solution</summary>

**Answer.** In $D_4$: $N(\langle s \rangle) = N(\langle r^2 s \rangle) = \langle s, r^2 \rangle$; $N(\langle rs \rangle) = N(\langle r^3 s \rangle) = \langle rs, r^2 \rangle$; the other six subgroups ($\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle s, r^2 \rangle$, $\langle rs, r^2 \rangle$, $D_4$) have normaliser $D_4$. In $Q_8$ every one of the six subgroups has normaliser $Q_8$.

*$D_4$.* Its ten subgroups are: the trivial subgroup; the five subgroups of order $2$, $\langle r^2 \rangle$ and $\langle r^i s \rangle$ for $0 \le i \le 3$; the three of order $4$; and $D_4$. The trivial subgroup and $D_4$ are normal. $\langle r^2 \rangle$ is the centre, so it is normal. The subgroups of order $4$ have index $2$ and are normal ([[grp.cosets.index-two-normal]]). For $\langle r^i s \rangle$: an element $g$ normalises it exactly when $g r^i s g^{-1} = r^i s$. Conjugating $r^i s$ by $r^j$ gives $r^j r^i s r^{-j} = r^{i + 2j} s$, using $s r^{-j} = r^j s$; this is $r^i s$ exactly when $r^{2j} = e$, that is $j \in \lbrace 0, 2 \rbrace$. An element $r^j s$ can be written $r^{j-i} (r^i s)$, and $r^i s$ normalises $\langle r^i s \rangle$, so $r^j s$ normalises it exactly when $r^{j-i}$ does, that is when $j - i \equiv 0$ or $2$ modulo $4$. (Directly: $(r^j s)(r^i s)(r^j s)^{-1} = r^j r^{-i} s\, s\, s r^{-j} = r^{j-i} r^{j} s = r^{2j - i} s$, which is $r^i s$ exactly when $r^{2(j-i)} = e$.) So the normaliser is $\lbrace e, r^2, r^i s, r^{i+2} s \rbrace$: it is $\lbrace e, r^2, s, r^2 s \rbrace$ for $i$ even and $\lbrace e, r^2, rs, r^3 s \rbrace$ for $i$ odd.

*$Q_8$.* Its subgroups are $\lbrace 1 \rbrace$, $\langle -1 \rangle$ (the centre), $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ (each of index $2$) and $Q_8$: all normal.

In each group every subgroup other than $G$ is strictly smaller than its normaliser, as [[grp.pgroups.normalisers-grow]] requires.

**Techniques.** None from the registry. Each normaliser is computed from the definition, using the formula for conjugating $r^i s$.

**Where else.** The data sheets are [[grp.zoo.d4]] and [[grp.zoo.q8]]. A group in which every subgroup is normal, like $Q_8$, is a Dedekind group ([[grp.cosets.dedekind-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.02 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) A subgroup of a finite $p$-group that is equal to its own normaliser is the whole group.
(b) If $H$ and $K$ are subgroups of a finite $p$-group with $N_G(H) = N_G(K)$, then $H = K$.
(c) The normaliser of a subgroup of a finite $p$-group $G$ is normal in $G$.
(d) If $G$ is any finite group and $H$ is a subgroup of order a power of $p$ with $p$ dividing $[G : H]$, then $H < N_G(H)$.
(e) A finite group in which every proper subgroup is strictly smaller than its normaliser is a $p$-group.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) False.

(a) If $H \ne G$ then $H < N_G(H)$ by [[grp.pgroups.normalisers-grow]]. So $N_G(H) = H$ forces $H = G$. In other words, a finite $p$-group has no self-normalising proper subgroup.

(b) In $D_4$, $\langle s \rangle \ne \langle r^2 s \rangle$, but both have normaliser $\langle s, r^2 \rangle$ (Exercise 1).

(c) In $D_8$ (order $16$), $N(\langle s \rangle) = \langle s, r^4 \rangle$ (the pair), and $r s r^{-1} = r^2 s \notin \langle s, r^4 \rangle$.

(d) This is Proof B of the theorem word for word: $H$ acts on the $[G : H]$ left cosets of $H$, the fixed ones are the cosets of $H$ in $N_G(H)$, and the fixed-point congruence gives $[N_G(H) : H] \equiv [G : H] \equiv 0 \pmod p$; the coset $H$ is fixed, so $[N_G(H) : H] \ge p$. Nowhere did the proof use that $G$ is a $p$-group.

(e) $C_6$ is abelian, so every subgroup is normal and its normaliser is $C_6$; but $6$ is not a prime power.

**Techniques.** [[tech.count-fixed-points-mod-p]] for (d); [[tech.search-the-small-groups-first]] for (b), (c) and (e).

**Where else.** Part (d) is [[grp.actions.p-subgroup-normaliser-congruence]]; applied to a $p$-subgroup of largest order it is used in [[grp.sylow.existence]]. Part (e) leads to [[grp.nilpotent.finite-characterisation]]: the finite groups in which normalisers grow are exactly the nilpotent ones (Exercise 17 proves one direction from a related hypothesis).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** List the maximal subgroups of $C_4 \times C_2$, of $C_2^3$, and of the Heisenberg group of order $27$ written as triples $(a, b, c)$ over $\mathbb{F}_3$ with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$.

<details>
<summary>Solution</summary>

**Answer.** $C_4 \times C_2$ (written additively): $\langle (1, 0) \rangle$, $\langle (1, 1) \rangle$ and $\lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$. $C_2^3$: the seven subgroups $\lbrace 0, u, v, u + v \rbrace$ with $u \ne v$ non-zero. Heisenberg: the four subgroups $\lbrace a = 0 \rbrace$, $\lbrace b = 0 \rbrace$, $\lbrace a = b \rbrace$, $\lbrace a = -b \rbrace$, each the set of triples $(a, b, c)$ satisfying the condition.

By [[grp.pgroups.maximal-subgroups]] the maximal subgroups are the subgroups of index $p$.

*$C_4 \times C_2$.* The subgroups of order $4$: a cyclic one is generated by an element of order $4$, and the four such elements $(1, 0), (3, 0), (1, 1), (3, 1)$ fall into two cyclic subgroups, two in each. A non-cyclic one consists of $0$ and three elements of order $2$, and there are exactly three such elements, $(2,0), (0,1), (2,1)$, which with $0$ form a subgroup. Three in all.

*$C_2^3$.* Regard it as the vector space $\mathbb{F}_2^3$; subgroups are subspaces, and those of order $4$ are the planes. A plane is $\lbrace 0, u, v, u + v \rbrace$ for distinct non-zero $u, v$; there are $7 \cdot 6$ ordered pairs $(u, v)$ and each plane arises from $3 \cdot 2$ of them, so there are $7$.

*Heisenberg.* The centre is $Z = \lbrace (0, 0, c) \rbrace$, and $G/Z$ has order $9$. Every subgroup $M$ of order $9$ is normal (index $3$) and meets the centre in more than the identity ([[grp.pgroups.normal-meets-centre]]), so it contains $Z$, which has prime order. So the subgroups of order $9$ correspond to the subgroups of order $3$ of $G/Z$, which is the group of pairs $(a, b)$ under addition, a copy of $\mathbb{F}_3^2$; its four lines through $0$ are $b = 0$, $a = 0$, $a = b$, $a = -b$. Their preimages are the four subgroups listed.

**Techniques.** [[tech.do-linear-algebra-over-fp]] for $C_2^3$ and for the Heisenberg group.

**Where else.** The count of maximal subgroups as the number of hyperplanes of a vector space over $\mathbb{F}_p$ is [[grp.pgroups.maximal-subgroup-count]]; for the Heisenberg group it is [[x.grp.pgroups.subgroups-of-every-order.10]] with $p = 3$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step.

> Let $G$ have order $p^n$, let $H$ be a subgroup of order $p^k$ with $k < n$, and put $N = N_G(H)$.
> (1) Since normalisers grow in finite $p$-groups, $H < N$; and $H$ is normal in $N$.
> (2) So $N/H$ is a group of order $p^j$ with $j \ge 1$.
> (3) $\underline{\qquad\qquad}$
> (4) Let $K = \lbrace g \in N : gH \in C \rbrace$. By the correspondence theorem $K$ is a subgroup of $N$ containing $H$, with $|K| = p \cdot p^k$.
> (5) $H$ is normal in $K$, because $H$ is normal in $N$ and $K \le N$.

<details>
<summary>Solution</summary>

**Answer.** $N/H$ has a subgroup $C$ of order $p$.

Reason: choose $x \in N/H$ other than the identity. Its order divides $p^j$, so it is $p^t$ with $t \ge 1$, and $x^{p^{t-1}}$ has order $p$ ([[grp.foundations.order-of-power]]); let $C$ be the subgroup it generates. (Quoting [[grp.pgroups.subgroups-of-every-order]] for $N/H$, or Cauchy's theorem, would also do.) Step (4) needs $C$ by name, so the missing line must introduce it.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** This is one step of Proof A of the theorem on chains, [[grp.pgroups.subgroups-subnormal.proof-climb-inside-the-normaliser]]. The same lift from $N_G(P)/P$ appears in the proof that a $p$-subgroup lies in a Sylow subgroup ([[grp.sylow.containment]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ have order $p^n$ and let $M$ be a subgroup of index $p$. Prove that $M$ is normal in $G$ in three different ways:

(a) by looking at the subgroups between $M$ and $N_G(M)$;
(b) by looking at the primes dividing $|G|$;
(c) by letting $G$ act on the left cosets of $M$ and looking at the image in the symmetric group.

<details>
<summary>Solution</summary>

(a) By [[grp.pgroups.normalisers-grow]], $M < N_G(M)$. By the multiplicativity of the index, $[G : N_G(M)] \cdot [N_G(M) : M] = [G : M] = p$, and $[N_G(M) : M] > 1$, so $[N_G(M) : M] = p$ and $[G : N_G(M)] = 1$. Hence $N_G(M) = G$, and $M$ is normal.

(b) The only prime dividing $|G| = p^n$ is $p$, so $p$ is the smallest prime dividing $|G|$. A subgroup whose index is the smallest prime dividing the order of a finite group is normal ([[grp.actions.smallest-prime-index]]).

(c) $G$ acts on the set of $p$ left cosets of $M$ by left multiplication. This gives a homomorphism $\varphi : G \to S_p$ whose kernel $K$ is contained in $M$ ([[grp.actions.n-factorial]]): an element of $K$ fixes the coset $M$, so it lies in $M$. The image $\varphi(G)$ is isomorphic to $G/K$ ([[grp.homs.first-isomorphism]]), so its order is a power of $p$; and it is a subgroup of $S_p$, so its order divides $p! = p \cdot (p-1)!$, in which $p$ appears exactly once, since $(p-1)!$ is a product of numbers smaller than $p$. So $|\varphi(G)|$ is $1$ or $p$. The action is transitive on the $p$ cosets, so the orbit of $M$ has $p$ points, and $p$ divides $|\varphi(G)|$ by the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) applied to $\varphi(G)$ acting on the cosets, which has the same orbits. Hence $|G/K| = p = |G/M|$, and since $K \subseteq M$ the two have the same order, so $K = M$. A kernel is normal, so $M$ is normal. $\blacksquare$

All three are proofs that a subgroup of index $p$ is normal; (b) and (c) are really one proof, since the usual proof of [[grp.actions.smallest-prime-index]] is (c) with the prime factors of $(p-1)!$ compared with those of $|G|$.

**Techniques.** [[tech.climb-by-normalisers]] for (a); [[tech.use-the-smallest-prime-divisor]] for (b); [[tech.act-on-cosets]] for (c).

**Where else.** Argument (c) is the proof of [[grp.actions.smallest-prime-index]] and of [[grp.actions.prime-index-quotient]]. Argument (a) is the proof of part 3 of [[grp.pgroups.maximal-subgroups]], since a subgroup of index $p$ is maximal.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) Find the normaliser chain of $\langle s \rangle$ in $D_{16}$, the dihedral group of order $32$: the subgroups $\langle s \rangle$, $N(\langle s \rangle)$, $N(N(\langle s \rangle))$, and so on, until the chain stops.
(b) Do the same for $\langle (s, e) \rangle$ in $D_4 \times C_2$, with $C_2 = \lbrace e, t \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\langle s \rangle < \langle s, r^8 \rangle < \langle s, r^4 \rangle < \langle s, r^2 \rangle < D_{16}$, of orders $2, 4, 8, 16, 32$. (b) $\langle (s, e) \rangle < \langle s, r^2 \rangle \times C_2 < D_4 \times C_2$, of orders $2, 8, 16$.

(a) Here $|r| = 16$. For a divisor $d$ of $16$ the subgroup $\langle s, r^d \rangle$ consists of $r^{di}$ and $r^{di} s$, so it has order $2 \cdot 16/d$, and it contains $s$. Conjugating its elements by $r^j$ fixes the rotations $r^{di}$ (rotations commute) and sends $r^{di} s$ to $r^{di + 2j} s$; so $r^j$ normalises it exactly when $d$ divides $2j$. An element $r^j s$ normalises it exactly when $r^j$ does, because $s$ lies in it. For $d$ even, "$d$ divides $2j$" means "$d/2$ divides $j$", so

$$N(\langle s, r^d \rangle) = \langle s, r^{d/2} \rangle .$$

Starting from $\langle s \rangle = \langle s, r^{16} \rangle$ this gives $d = 8, 4, 2, 1$, and $\langle s, r \rangle = D_{16}$.

(b) An element $(g, c)$ conjugates $(s, e)$ to $(g s g^{-1}, e)$, so it normalises $\langle (s, e) \rangle$ exactly when $g s g^{-1} = s$, that is $g \in \lbrace e, r^2, s, r^2 s \rbrace$ (Exercise 1). So the normaliser is $\langle s, r^2 \rangle \times C_2$, of order $8$ and index $2$, hence normal ([[grp.cosets.index-two-normal]]), and the next normaliser is the whole group.

In (b) the first step multiplies the order by $4$, not by $2$: see [[grp.pgroups.false-normaliser-grows-by-p]].

**Techniques.** None from the registry. Each normaliser is computed from the definition.

**Where else.** Exercise 16 follows the same chain in every dihedral group. The dihedral $2$-groups are [[grp.pgroups.dihedral-quaternion-semidihedral]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $G$ be a finite $p$-group in which every subgroup of order $p$ is normal.

(a) Prove that every element of order $p$ lies in $Z(G)$.
(b) Which of the five groups of order $8$ satisfy the hypothesis?

<details>
<summary>Solution</summary>

(a) Let $x$ have order $p$ and $g \in G$. Since $\langle x \rangle$ is normal, $g x g^{-1} \in \langle x \rangle$, and conjugation by $g$ restricts to an automorphism $\alpha$ of $\langle x \rangle$: it is a homomorphism, and conjugation by $g^{-1}$ undoes it. If $|g| = p^a$, then $\alpha^{p^a}$ is conjugation by $g^{p^a} = e$, the identity map, so the order of $\alpha$ in $\mathrm{Aut}(\langle x \rangle)$ divides $p^a$. That automorphism group has order $p - 1$ ([[grp.homs.aut-of-cyclic]]), so by Lagrange's theorem the order of $\alpha$ also divides $p - 1$. The only common divisor of $p^a$ and $p - 1$ is $1$. So $\alpha$ is the identity, $g x g^{-1} = x$, and since $g$ was arbitrary, $x \in Z(G)$. $\blacksquare$

The same conclusion follows from [[grp.pgroups.normal-of-order-p-central]], applied to $\langle x \rangle$; the argument above is one of the proofs of that theorem.

(b) $C_8$, $C_4 \times C_2$, $C_2^3$ and $Q_8$. In an abelian group every subgroup is normal, and in $Q_8$ every subgroup is normal (Exercise 1). $D_4$ does not: $\langle s \rangle$ is not normal, and indeed $s$, of order $2$, is not central. The converse of (a) is also true, since a central subgroup is normal; so the hypothesis says exactly that every element of order $p$ is central.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.pgroups.normal-of-order-p-central.proof-automorphisms-of-c-p]] is this argument; [[grp.sylow.order-pq]] uses the same comparison of $|g|$ with $|\mathrm{Aut}(C_q)| = q - 1$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims to show that the subgroup $K \cong S_3$ of permutations fixing $4$ in $S_4$ is strictly smaller than its normaliser. Exactly one step is wrong. Which, and why?

> (1) $K$ acts on the set $X$ of the $4$ left cosets of $K$ in $S_4$ by left multiplication.
> (2) The coset $K$ is fixed by every element of $K$.
> (3) The number of cosets fixed by every element of $K$ is congruent to $|X| = 4$ modulo $2$.
> (4) So that number is even, and since it is at least $1$ by (2), it is at least $2$.
> (5) A coset $aK$ is fixed by every element of $K$ exactly when $a \in N_{S_4}(K)$.
> (6) So $N_{S_4}(K)$ contains a coset of $K$ other than $K$, and $K < N_{S_4}(K)$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

The fixed-point congruence modulo $p$ holds for actions of a group of order a power of $p$. Here the acting group is $K$, of order $6$, which is not a power of $2$, so nothing says the number of fixed cosets is even. In fact $K$ has two orbits on the four cosets: $\lbrace K \rbrace$ and the other three cosets together, an orbit of size $3$. Only one coset is fixed, and $K$ is its own normaliser ([[grp.pgroups.eg-s3-in-s4]]). Each of the other steps follows correctly from the steps before it, though the conclusions of (4) and (6) are false, since they rest on (3); (1), (2) and (5) are true, and (5) is [[grp.actions.cosets-fixed-by-a-subgroup]].

**Techniques.** None from the registry. Each step is tested against its stated reason.

**Where else.** The correct form of the argument is [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]], which needs the acting subgroup to be a $p$-group; with $K$ replaced by a $2$-subgroup of $S_4$ of index divisible by $2$, it works ([[grp.actions.p-subgroup-normaliser-congruence]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a non-trivial finite $p$-group, and let $G'$ be its derived subgroup, generated by all commutators $x^{-1} y^{-1} x y$.

(a) Prove that $G$ has a normal subgroup of index $p$.
(b) Prove that $G'$ is contained in every maximal subgroup of $G$; in particular $G' \ne G$.
(c) Deduce that every finite $p$-group is solvable.

<details>
<summary>Solution</summary>

(a) The trivial subgroup is not $G$, so it lies in a maximal subgroup $M$: take a subgroup $M \ne G$ of largest order. By [[grp.pgroups.maximal-subgroups]], $M$ is normal of index $p$.

(b) Let $M$ be maximal. Then $M$ is normal and $G/M$ has order $p$, so it is cyclic and abelian. For $x, y \in G$ the image of $x^{-1} y^{-1} x y$ in $G/M$ is a commutator in an abelian group, hence the identity; so every commutator lies in $M$, and so does the subgroup $G'$ they generate. Since $M \ne G$, also $G' \ne G$. (Equivalently: $G'$ lies in every normal subgroup with abelian quotient, [[grp.solvable.derived-subgroup]].)

(c) The derived series is $G = G^{(0)} \ge G^{(1)} \ge \cdots$ with $G^{(i+1)} = (G^{(i)})'$. Each $G^{(i)}$ is a subgroup of $G$, so a finite $p$-group, and by (b), applied to $G^{(i)}$, the inclusion $G^{(i+1)} \le G^{(i)}$ is strict whenever $G^{(i)} \ne \lbrace e \rbrace$. The orders decrease strictly until the trivial subgroup is reached, which happens after at most $n$ steps if $|G| = p^n$. So $G$ is solvable ([[grp.solvable.solvable-group]]). $\blacksquare$

**Techniques.** [[tech.choose-an-extremal-object]] for (a); [[tech.abelianise]] for (b).

**Where else.** The subgroup $G' G^p$ is the intersection of all maximal subgroups of $G$, the Frattini subgroup ([[grp.pgroups.frattini-of-p-group]]). That a finite $p$-group is solvable also follows from its being nilpotent ([[grp.nilpotent.p-groups-nilpotent]], [[grp.nilpotent.nilpotent-implies-solvable]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.10 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 10.** In $D_8$, of order $16$, the normaliser chain of $\langle s \rangle$ has three strict steps (the pair). The semidihedral group of order $16$ is

$$SD_{16} = \langle x, y \rangle, \qquad |x| = 8,\quad |y| = 2,\quad y x y^{-1} = x^3 ,$$

with elements $x^i$ and $x^i y$ for $0 \le i < 8$.

(a) Find a subgroup of $SD_{16}$ whose normaliser chain has three strict steps.
(b) Show that in no group of order $16$ does a normaliser chain have four strict steps.

<details>
<summary>Solution</summary>

**Answer.** (a) $\langle y \rangle$: its chain is $\langle y \rangle < \langle y, x^4 \rangle < \langle y, x^2 \rangle < SD_{16}$, of orders $2, 4, 8, 16$. (b) A chain with four strict steps would need five subgroups of distinct orders, the first of which is trivial, and the normaliser of the trivial subgroup is the whole group.

(a) From $y x y^{-1} = x^3$ we get $y x^{-i} = x^{-3i} y$, so

$$x^i y x^{-i} = x^i x^{-3i} y = x^{-2i} y .$$

So $x^i$ normalises $\langle y \rangle$ when $x^{2i} = e$, that is $i \in \lbrace 0, 4 \rbrace$, and $x^i y$ normalises it exactly when $x^i$ does, since $y$ does. So $N(\langle y \rangle) = \lbrace e, x^4, y, x^4 y \rbrace = \langle y, x^4 \rangle$. Next, conjugation by $y$ keeps this subgroup, since $y x^4 y^{-1} = x^{12} = x^4$; and $x^i$ sends $y$ to $x^{-2i} y$ and $x^4 y$ to $x^{4 - 2i} y$ while fixing $x^4$, so it keeps the subgroup exactly when $x^{2i} \in \lbrace e, x^4 \rbrace$, that is when $i$ is even. So $N(\langle y, x^4 \rangle)$ contains $\langle x^2, y \rangle$, of order $8$, and not $x$; being a subgroup of order dividing $16$ that contains a subgroup of order $8$ and is not the whole group, it equals $\langle x^2, y \rangle$. That has index $2$, so its normaliser is $SD_{16}$.

(b) Let $H_0 < H_1 < \cdots$ be a normaliser chain in a group of order $16$, with each $H_{i+1} = N(H_i)$ strictly larger than $H_i$. Each strict step at least doubles the order. If $H_0 = \lbrace e \rbrace$, then $H_1 = N(\lbrace e \rbrace) = G$, one step. Otherwise $|H_0| \ge 2$ and the orders are at least $2, 4, 8, 16$, so there are at most three strict steps.

Among the fourteen groups of order $16$ ([[grp.pgroups.order-16-list]]), only $D_8$ and $SD_{16}$ have a chain with three strict steps; the script checks this. In $Q_{16}$, the generalised quaternion group, the only subgroup of order $2$ is central, so every chain starting at order $2$ stops after one step.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The semidihedral groups are among the groups with a cyclic subgroup of index $2$ ([[grp.pgroups.dihedral-quaternion-semidihedral]], [[grp.pgroups.cyclic-maximal-subgroup]]). $D_8$, $SD_{16}$ and $Q_{16}$ are the groups of order $16$ of maximal class ([[grp.nilpotent.dihedral-nilpotent]], [[grp.pgroups.two-groups-of-maximal-class-data]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** The lines below, put in the right order, give the inductive step of a proof that a proper subgroup $H$ of a group $G$ of order $p^n$ is strictly smaller than its normaliser, assuming this for all $p$-groups of smaller order. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $Z = Z(G)$, which is not trivial since $n \ge 1$.
- **B.** In the remaining case $Z \subseteq H$, and $H/Z$ is a proper subgroup of $G/Z$, a $p$-group of smaller order.
- **C.** Then $g \notin H$, and $g h g^{-1} \in H$ for every $h \in H$, because $H$ is the full preimage of $H/Z$; so $g \in N_G(H)$ and $g \notin H$.
- **D.** If $Z \not\subseteq H$, then $HZ$ is a subgroup strictly containing $H$.
- **E.** By the induction hypothesis there is $gZ \in N_{G/Z}(H/Z)$ with $gZ \notin H/Z$.
- **F.** A coset $aH$ is fixed by left multiplication by every element of $H$ exactly when $a \in N_G(H)$.
- **G.** Each element $h'z$ of that subgroup, with $h' \in H$ and $z \in Z$, normalises $H$, because $z$ commutes with every element of $H$; so $H < HZ \le N_G(H)$.
- **H.** Since $H/Z$ is a subgroup of the abelian group $G/Z$, it is normal there.

<details>
<summary>Solution</summary>

**Answer.** A, D, G, B, E, C. Lines F and H do not belong.

A introduces $Z$, which every other line uses. D and G treat the case $Z \not\subseteq H$: G refers to "that subgroup" $HZ$, which D introduces. B begins "in the remaining case", so it comes after the first case is closed. E needs $H/Z$, which B introduces, and C uses the element $g$ that E produces.

Line F is a true statement from the other proof, [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]], and plays no part here. Line H is false: $G/Z(G)$ need not be abelian (for $D_8$ it is a copy of $D_4$), and if every $H/Z$ were normal the induction would not be needed.

**Techniques.** [[tech.induct-through-the-centre]].

**Where else.** The proof is [[grp.pgroups.normalisers-grow.proof-centre-induction]]. The same split, "is the centre inside or not", proves [[grp.pgroups.maximal-subgroups]] in [[grp.pgroups.maximal-subgroups.proof-centre-inside-or-outside]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $H$ be a subgroup of a finite group $G$ with $H \ne G$.

(a) Prove that the union of all the conjugates $g H g^{-1}$ has at most $|G| - [G : H] + 1$ elements, so it is not $G$.
(b) Now let $G$ be a $p$-group. Give a shorter proof that the union is not $G$, and show that it has at most $|G|/p$ elements.

<details>
<summary>Solution</summary>

(a) The conjugates of $H$ are permuted by $G$ acting by conjugation, and the stabiliser of $H$ is $N_G(H)$; so there are $[G : N_G(H)]$ of them ([[grp.actions.number-of-conjugates]]). Since $H \le N_G(H)$, $[G : H] = [G : N_G(H)] [N_G(H) : H]$, so there are at most $[G : H]$ conjugates. Each has $|H|$ elements, one of which is $e$. So the union has at most

$$1 + [G : H] (|H| - 1) = 1 + |G| - [G : H]$$

elements, and $[G : H] \ge 2$ because $H \ne G$, so this is less than $|G|$.

(b) By [[grp.pgroups.homomorphism-onto-c-p]], $H$ lies in a normal subgroup $M$ of index $p$. For every $g$, $g H g^{-1} \subseteq g M g^{-1} = M$. So the union of the conjugates lies in $M$, which has $|G|/p$ elements and is not $G$. $\blacksquare$

For $D_4$ and $H = \langle s \rangle$: the conjugates are $\langle s \rangle$ and $\langle r^2 s \rangle$, with union $\lbrace e, s, r^2 s \rbrace$ of $3$ elements; (a) allows $8 - 4 + 1 = 5$ and (b) allows $4$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]] for (a); [[tech.choose-an-extremal-object]] for (b), through a maximal subgroup above $H$.

**Where else.** Part (a) is [[grp.actions.union-of-conjugates]], also [[x.grp.actions.orbit-stabiliser.09]]. For infinite groups the statement fails ([[grp.actions.false-no-group-is-a-union-of-conjugates]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $M_1$ and $M_2$ be two different maximal subgroups of a finite $p$-group $G$. Prove that $M_1 \cap M_2$ is normal in $G$, has index $p^2$, and that $G/(M_1 \cap M_2)$ is isomorphic to $C_p \times C_p$.

<details>
<summary>Solution</summary>

Let $|G| = p^n$. By [[grp.pgroups.maximal-subgroups]], $M_1$ and $M_2$ are normal of order $p^{n-1}$.

*$M_1 M_2 = G$.* Since $M_1$ is normal, $M_1 M_2$ is a subgroup containing $M_1$ ([[grp.cosets.subgroup-times-normal]]). If it were $M_1$, then $M_2 \subseteq M_1$, and the two would be equal, having the same order. So $M_1 M_2$ strictly contains $M_1$, and $M_1 M_2 = G$ by maximality.

*The index.* By the product formula ([[grp.cosets.product-formula]]),

$$|M_1 \cap M_2| = \frac{|M_1| \, |M_2|}{|M_1 M_2|} = \frac{p^{n-1} p^{n-1}}{p^n} = p^{n-2} .$$

So $[G : M_1 \cap M_2] = p^2$. An intersection of normal subgroups is normal.

*The quotient.* Define $\varphi : G \to G/M_1 \times G/M_2$ by $\varphi(g) = (g M_1, g M_2)$. It is a homomorphism, since each component is a quotient map, and its kernel is the set of $g$ in both $M_1$ and $M_2$, that is $M_1 \cap M_2$. So $G/(M_1 \cap M_2)$ is isomorphic to the image of $\varphi$ ([[grp.homs.first-isomorphism]]), which has order $p^2$. The target has order $p \cdot p = p^2$, so $\varphi$ is onto, and $G/(M_1 \cap M_2) \cong G/M_1 \times G/M_2 \cong C_p \times C_p$. $\blacksquare$

In $D_4$: $\langle r \rangle \cap \langle s, r^2 \rangle = \langle r^2 \rangle$, of index $4$, and $D_4 / \langle r^2 \rangle$ is the Klein four-group.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]] for $M_1 M_2$ being a subgroup, of order $|M_1| |M_2| / |M_1 \cap M_2|$; [[tech.supplement-a-maximal-subgroup]] for $M_1 M_2 = G$; [[tech.map-into-a-product-by-components]] for the quotient.

**Where else.** Intersecting all the maximal subgroups gives the Frattini subgroup, with an elementary abelian quotient ([[grp.pgroups.frattini-of-p-group]], [[grp.pgroups.burnside-basis]]). The same map into a product proves [[grp.cosets.poincare]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.14 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 14.** Let $H$ and $K$ be subgroups of a group $G$, not necessarily finite, and suppose that $H$ normalises $K$: $h K h^{-1} = K$ for every $h \in H$. Use the element-wise definition of a $p$-group.

(a) Prove that if $H$ and $K$ are $p$-groups then the subgroup $HK$ is a $p$-group.
(b) Show that the hypothesis that $H$ normalises $K$ cannot be dropped.
(c) Let $G$ be finite. Prove that the subgroup generated by all the normal $p$-subgroups of $G$ is itself a normal $p$-subgroup, and find it for $S_4$ and $p = 2$.

<details>
<summary>Solution</summary>

(a) Since $H$ normalises $K$, $HK$ is a subgroup of $G$ and $K$ is normal in it ([[grp.cosets.normalising-product]]). By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $HK/K \cong H/(H \cap K)$, which is a homomorphic image of the $p$-group $H$ and so a $p$-group ([[x.grp.pgroups.centre.04]]). So the normal subgroup $K$ of $HK$ and the quotient $HK/K$ are both $p$-groups, and therefore $HK$ is a $p$-group: that a group is a $p$-group exactly when a normal subgroup and the quotient by it are, finite or not, is [[x.grp.pgroups.centre.05]]. Nothing here used finiteness.

(b) In $S_3$ let $H = \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$, both $2$-groups. Then $(1\,2)(1\,3) = (1\,3\,2)$ has order $3$, so no subgroup containing $H$ and $K$ is a $2$-group; the set $HK$ has $4$ elements and is not even a subgroup, since $4$ does not divide $6$. Here $(1\,2)$ conjugates $(1\,3)$ to $(2\,3)$, so $H$ does not normalise $K$.

(c) Let $N_1$ and $N_2$ be normal $p$-subgroups. $N_1$ normalises $N_2$, so $N_1 N_2$ is a $p$-subgroup by (a). It is normal: $g N_1 N_2 g^{-1} = (g N_1 g^{-1})(g N_2 g^{-1}) = N_1 N_2$. A finite group has finitely many normal $p$-subgroups $N_1, \dots, N_t$; by induction on $t$, the product $N_1 N_2 \cdots N_t$ is a normal $p$-subgroup. It contains each $N_i$ and lies in every subgroup containing all of them, so it is the subgroup they generate.

In $S_4$ the normal subgroups are $\lbrace e \rbrace$, the Klein four-group $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]); those of order a power of $2$ are $\lbrace e \rbrace$ and $V$. So the answer is $V$. $\blacksquare$

The statement "$G$ is a $p$-group if and only if $N$ and $G/N$ are" is [[x.grp.pgroups.centre.05]]; this exercise uses it in a new setting instead of proving it again.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]] for (a); [[tech.multiply-by-a-normal-subgroup]] for (a) and (c).

**Where else.** The subgroup of (c) is the largest normal $p$-subgroup, written $O_p(G)$; the product over all primes of these subgroups is the Fitting subgroup ([[grp.nilpotent.fitting-subgroup]]). Multiplying a $p$-subgroup by a normal $p$-subgroup is the step that shows every Sylow subgroup contains every normal $p$-subgroup ([[grp.sylow.containment]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ have order $p^n$.

(a) Prove that the number of conjugates of a subgroup $H$ is a power of $p$, and that it is $1$ exactly when $H$ is normal.
(b) Deduce that for each $k$ the number of subgroups of order $p^k$ that are not normal is divisible by $p$.
(c) Check (b) for the subgroups of order $2$ of $D_4$.

<details>
<summary>Solution</summary>

(a) $G$ acts on its subgroups by conjugation, the orbit of $H$ is the set of its conjugates, and its stabiliser is $N_G(H)$; so $H$ has $[G : N_G(H)]$ conjugates ([[grp.actions.number-of-conjugates]]). This index divides $|G| = p^n$, so it is a power of $p$. It is $1$ exactly when $N_G(H) = G$, that is when $H$ is normal.

(b) Conjugation preserves order, so $G$ acts on the set $\mathcal{S}_k$ of its subgroups of order $p^k$. The fixed points of this action are the normal subgroups of order $p^k$, by (a). Every other orbit has size a power of $p$ greater than $1$, so a multiple of $p$. The non-normal subgroups of order $p^k$ are the union of these orbits, so their number is a multiple of $p$. Equivalently, by the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), the number of subgroups of order $p^k$ is congruent modulo $p$ to the number of normal ones.

(c) $D_4$ has five subgroups of order $2$: $\langle r^2 \rangle$ is normal, and the four $\langle r^i s \rangle$ are not, falling into two orbits $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$ of size $2$. Four is divisible by $2$. $\blacksquare$

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** Combined with [[grp.pgroups.counting-normal-subgroups]], (b) shows that the number of all subgroups of order $p^k$ is $1$ modulo $p$, which is [[grp.pgroups.counting-subgroups]]; that lesson gives a proof through [[grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup]] in the other direction.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** For the subgroup $\langle s \rangle$ of order $2$ in the dihedral group $D_n$ of order $2n$, follow the normaliser chain $\langle s \rangle \le N(\langle s \rangle) \le N(N(\langle s \rangle)) \le \cdots$ until it stops.

(a) Do this for $D_4$, $D_8$, $D_{16}$ and guess the number of strict steps in $D_{2^m}$ as a function of its order.
(b) Do it for $D_3$, $D_6$, $D_{12}$ and $D_{10}$. Guess where the chain stops in general, and prove it.
(c) What happens for the other subgroup of order $2$ in $D_{2^m}$ that is not generated by a reflection?

<details>
<summary>Solution</summary>

*A formula.* For a divisor $d$ of $n$, the subgroup $\langle s, r^d \rangle$ consists of the $n/d$ rotations $r^{di}$ and the $n/d$ reflections $r^{di} s$; it has order $2n/d$ and contains $s$. Conjugating by $r^j$ fixes the rotations and sends $r^{di} s$ to $r^{di + 2j} s$, so $r^j$ normalises $\langle s, r^d \rangle$ exactly when $d$ divides $2j$; and $r^j s$ does exactly when $r^j$ does, since $s$ is in the subgroup. Hence

$$N(\langle s, r^d \rangle) = \begin{cases} \langle s, r^{d/2} \rangle & \text{if } d \text{ is even,} \\ \langle s, r^d \rangle & \text{if } d \text{ is odd,} \end{cases}$$

because for $d$ even, $d \mid 2j$ means $(d/2) \mid j$, and for $d$ odd it means $d \mid j$. The chain starts at $\langle s \rangle = \langle s, r^n \rangle$.

(a) $D_4$: $d = 4, 2, 1$, two steps (the pair). $D_8$: $d = 8, 4, 2, 1$, three steps. $D_{16}$: four steps (Exercise 6). Guess: in $D_{2^m}$, of order $2^{m+1}$, the chain has $m$ strict steps, one fewer than $\log_2$ of the order, and it reaches the whole group. Proof: from the formula, $d$ runs through $2^m, 2^{m-1}, \dots, 1$, and $\langle s, r \rangle = D_{2^m}$.

(b) $D_3$: $d = 3$ is odd, so $\langle s \rangle$ is its own normaliser (zero steps). $D_6$: $d = 6, 3$, one step, ending at $\langle s, r^3 \rangle$ of order $4$. $D_{12}$: $d = 12, 6, 3$, two steps, ending at $\langle s, r^3 \rangle$ of order $8$. $D_{10}$: $d = 10, 5$, one step, ending at $\langle s, r^5 \rangle$ of order $4$.

*Conjecture and proof.* Write $n = 2^a m$ with $m$ odd. The formula halves $d$ while it is even, so the chain has exactly $a$ strict steps and stops at $\langle s, r^m \rangle$, of order $2n/m = 2^{a+1}$, the largest power of $2$ dividing $2n$. So the chain stops at a Sylow $2$-subgroup of $D_n$, and it reaches $D_n$ exactly when $n$ is a power of $2$, which is exactly when $D_n$ is a $2$-group.

(c) In $D_{2^m}$ with $m \ge 1$, the rotation $z = r^{2^{m-1}}$ of order $2$ is central (it equals its own inverse, and $s z s^{-1} = z^{-1} = z$), so $\langle z \rangle$ is normal and its chain has one step, straight to $D_{2^m}$.

*What else a reader might find.* The end of the chain in (b) is a Sylow $2$-subgroup $P = \langle s, r^m \rangle$, and $N(P) = P$ by the formula, since $m$ is odd. The general fact that the normaliser of a Sylow subgroup is its own normaliser, $N(N(P)) = N(P)$ ([[grp.sylow.normaliser-self-normalising]]), does not give $N(P) = P$; what it gives is that a normaliser chain that reaches a Sylow subgroup $P$ stops at $N(P)$ at the latest. The length of the chain, $a$, does not depend on $m$: the odd part of $n$ only stops the climb.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The nilpotent dihedral groups are exactly those of order a power of $2$ ([[grp.nilpotent.dihedral-nilpotent]]); in the others the climb stops early, as [[grp.nilpotent.finite-characterisation]] predicts. A table of small cases leading to a conjecture is also how [[x.grp.pgroups.subgroups-of-every-order.13]] begins.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normalisers-grow.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a finite group in which every maximal subgroup is normal.

(a) Prove that every Sylow subgroup of $G$ is normal.
(b) Prove that every subgroup $H \ne G$ is strictly smaller than its normaliser.
(c) Show by an example that $G$ need not be a $p$-group.

<details>
<summary>Solution</summary>

(a) Let $P$ be a Sylow $p$-subgroup ([[grp.sylow.existence]]) and suppose $N_G(P) \ne G$. Then $N_G(P)$ lies in a maximal subgroup $M$ (a subgroup $M \ne G$ of largest order containing $N_G(P)$), which is normal by hypothesis. $P$ lies in $M$, and it is a Sylow $p$-subgroup of $M$, since its order is the largest power of $p$ dividing $|G|$ and hence $|M|$. By the Frattini argument ([[grp.sylow.frattini-argument]]), $G = M N_G(P)$. But $N_G(P) \subseteq M$, so $G = M$, a contradiction. So $N_G(P) = G$.

(b) By (a) and [[grp.nilpotent.direct-product-of-sylows]], $G$ is the internal direct product of its Sylow subgroups $P_1, \dots, P_r$, for distinct primes $p_1, \dots, p_r$: every element is uniquely $x_1 x_2 \cdots x_r$ with $x_i \in P_i$, and elements of different $P_i$ commute.

*$H$ splits along the primes.* Let $h = x_1 \cdots x_r \in H$. The orders $|x_i|$ are powers of distinct primes, so they are pairwise coprime. Fix $i$. By the Chinese remainder theorem choose an integer $u$ with $u \equiv 1$ modulo $|x_i|$ and $u \equiv 0$ modulo $|x_j|$ for each $j \ne i$. As the $x_j$ commute, $h^u = x_1^u \cdots x_r^u = x_i$. So $x_i \in H \cap P_i$. Writing $H_i = H \cap P_i$, this shows $H = H_1 H_2 \cdots H_r$.

*A normalising element.* Since $H \ne G$, some $H_i \ne P_i$. The group $P_i$ is a finite $p_i$-group, so by [[grp.pgroups.normalisers-grow]] there is $y \in P_i$ with $y H_i y^{-1} = H_i$ and $y \notin H_i$. For $j \ne i$, $y$ commutes with every element of $P_j$, so $y H_j y^{-1} = H_j$. Hence

$$y H y^{-1} = (y H_1 y^{-1}) \cdots (y H_r y^{-1}) = H_1 \cdots H_r = H .$$

So $y \in N_G(H)$. And $y \notin H$, because $y \in P_i$ and $H \cap P_i = H_i$ does not contain $y$. So $H < N_G(H)$.

(c) $C_6$: it is abelian, so its maximal subgroups (of orders $2$ and $3$) are normal; its order is not a prime power. $\blacksquare$

The converse of (b) holds in every finite group: if normalisers grow and $M$ is maximal, then $M < N_G(M)$ forces $N_G(M) = G$, as in Proof A of [[grp.pgroups.maximal-subgroups]]. So for finite groups "every maximal subgroup is normal" and "normalisers grow" are equivalent.

**Techniques.** [[tech.choose-an-extremal-object]] (a maximal subgroup above $N_G(P)$) and [[tech.frattini-argument]] for (a); [[tech.argue-one-prime-at-a-time]] and [[tech.climb-by-normalisers]] for (b).

**Where else.** These are two of the equivalent descriptions of a finite nilpotent group, [[grp.nilpotent.finite-characterisation]], with [[grp.nilpotent.maximal-subgroups-normal]] and [[grp.nilpotent.normaliser-condition]]. For infinite groups the two properties do not imply nilpotency ([[grp.nilpotent.false-normaliser-condition-implies-nilpotent]]).

</details>

## Techniques in this lesson

**[[tech.induct-through-the-centre]]: divide by a central subgroup and induct.** Used in Proof A of the theorem on normalisers and Proof B of the theorem on maximal subgroups, both with the whole centre in place of a central subgroup of order $p$ (either works), and in Exercise 11, which puts the lines of the first in order. Where else: [[grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element]], [[grp.nilpotent.p-groups-nilpotent]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take the preimage.** Used in Case 2 of both proofs just named (a larger normaliser of $H/Z$, a maximal subgroup $M/Z$), in Proof A of the theorem on chains and in Exercise 4 (a subgroup of order $p$ of $N_G(H)/H$). Where else: [[grp.pgroups.subgroups-of-every-order]], [[grp.sylow.existence]].

**[[tech.count-fixed-points-mod-p]].** Used in Proof B of the theorem on normalisers (the cosets fixed by $H$), in Proof C of the centre theorem (the points of $Z(M)$ fixed by $g$), in Exercise 2(d) (the cosets fixed by $H$, as in Proof B) and in Exercise 15 (normal subgroups as the fixed points of conjugation on subgroups). Where else: [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]], [[grp.sylow.counting]], [[x.grp.pgroups.centre.07]].

**[[tech.restrict-the-action-to-a-subgroup]].** Used in Proof B of the theorem on normalisers: $G$ acts on the cosets of $H$, and only $H$ is allowed to act. Where else: [[grp.sylow.conjugacy]], [[grp.sylow.containment]].

**[[tech.interpret-the-fixed-points]].** Used in Proof B of the theorem on normalisers (a fixed coset $aH$ means $a \in N_G(H)$), in Proof C of the centre theorem (a fixed point of conjugation commutes with $g$) and in Exercise 15 (a fixed subgroup is normal). Where else: [[grp.actions.cosets-fixed-by-a-subgroup]], [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]].

**[[tech.climb-by-normalisers]].** Used in Proof A of the theorem on maximal subgroups, in Proof A of the theorem on chains, and in Exercises 5(a) and 17(b). Where else: [[grp.nilpotent.normaliser-condition]], [[grp.nilpotent.finite-characterisation]], [[grp.series.subnormal-subgroup]].

**[[tech.choose-an-extremal-object]].** A maximal subgroup above $H$ is found as a proper subgroup of largest order containing $H$: part 1 of the theorem on maximal subgroups, used by Proof B of the theorem on chains, the theorem on homomorphisms onto $C_p$, and Exercises 9(a) and 12(b) (and 17(a), in a group that is not a $p$-group). Where else: [[grp.sylow.containment]], [[grp.pgroups.burnside-basis]].

**[[tech.multiply-by-a-normal-subgroup]].** Used in Proof A of the theorem on normalisers ($HZ(G)$), in Exercise 13 ($M_1 M_2$) and in Exercise 14 ($HK$ with $H$ normalising $K$, and products of normal $p$-subgroups). Where else: [[grp.cosets.product-is-subgroup]], [[grp.sylow.counting]].

**[[tech.supplement-a-maximal-subgroup]].** Used in Case 1 of Proof B of the theorem on maximal subgroups ($M Z(G) = G$) and in Exercise 13 ($M_1 M_2 = G$). Where else: [[grp.nilpotent.frattini-subgroup]], [[grp.permutations.primitive-group]].

**[[tech.act-on-cosets]].** Used in Exercise 5(c): the action on the $p$ cosets of $M$ gives a homomorphism to $S_p$. Where else: [[grp.actions.n-factorial]], [[grp.actions.smallest-prime-index]].

**[[tech.use-the-smallest-prime-divisor]].** Used in Exercise 5(b). Where else: [[grp.actions.smallest-prime-index]], [[grp.sylow.order-pq]].

**[[tech.act-by-conjugation-on-subgroups]].** Used in Exercises 12(a) and 15. Where else: [[grp.actions.number-of-conjugates]], [[grp.sylow.counting]].

**[[tech.act-on-normal-subgroup-by-automorphisms]].** Used in Exercise 7: conjugation by $g$ is an automorphism of the normal subgroup $\langle x \rangle$, whose automorphism group has order $p - 1$. Where else: [[grp.pgroups.normal-of-order-p-central.proof-automorphisms-of-c-p]], [[grp.homs.n-over-c]], [[grp.sylow.order-pq]].

**[[tech.map-into-a-product-by-components]].** Used in Exercise 13: $G/(M_1 \cap M_2)$ embeds in $G/M_1 \times G/M_2$. Where else: [[grp.cosets.poincare]], [[grp.products.crt]].

**[[tech.assemble-from-normal-subgroup-and-quotient]].** Used in Exercise 14(a): $HK$ is a $p$-group because $K$ and $HK/K$ are. Where else: [[x.grp.pgroups.centre.05]], [[grp.solvable.closure-properties]].

**[[tech.abelianise]].** Used in Exercise 9(b): every commutator dies in the abelian quotient $G/M$. Where else: [[grp.solvable.derived-subgroup]], [[grp.pgroups.frattini-of-p-group]].

**[[tech.frattini-argument]].** Used in Exercise 17(a). Where else: [[grp.sylow.frattini-argument]], [[grp.nilpotent.frattini-nilpotent]].

**[[tech.argue-one-prime-at-a-time]].** Used in Exercise 17(b): a subgroup of a direct product of Sylow subgroups splits into its intersections with them. Where else: [[grp.abelian.primary-decomposition]], [[grp.nilpotent.finite-characterisation]].

**[[tech.tabulate-and-guess]].** Used in Exercise 16. Where else: [[grp.pgroups.counting-subgroups]], [[x.grp.pgroups.subgroups-of-every-order.13]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 2(b), 2(c), 2(e) and 10. Where else: [[grp.zoo.counterexamples]], [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.do-linear-algebra-over-fp]].** Used in Exercise 3: the subgroups of index $p$ of $C_2^3$, and of the quotient of the Heisenberg group by its centre, are hyperplanes. Where else: [[grp.pgroups.elementary-abelian]], [[grp.pgroups.maximal-subgroup-count]].

Exercises 1, 6 and 8 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** The theorem on normalisers has two proofs with different foundations: Proof A uses that the centre of a $p$-group is not trivial ([[grp.pgroups.centre-nontrivial]]); Proof B uses only the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) for $H$ acting on its own cosets. Because Proof B avoids the centre, the order of the cluster can be reversed: Proof C of [[grp.pgroups.centre-nontrivial]] derives the non-trivial centre from the existence of a normal subgroup of index $p$. The other theorems follow from the theorem on normalisers and the correspondence theorem ([[grp.homs.correspondence]]).
- **What uses them.** That maximal subgroups are the kernels of maps onto $C_p$ is the first step towards the Frattini subgroup and the Burnside basis theorem ([[grp.pgroups.frattini-of-p-group]], [[grp.pgroups.burnside-basis]]); the count of maximal subgroups is [[grp.pgroups.maximal-subgroup-count]]. The theorem on chains is used whenever a subgroup of a $p$-group is enlarged by one factor $p$ at a time, as in the counting theorems ([[grp.pgroups.counting-subgroups]]).
- **What they generalise and specialise.** Proof B proves the congruence $[N_G(H) : H] \equiv [G : H] \pmod p$ for a $p$-subgroup of any finite group ([[grp.actions.p-subgroup-normaliser-congruence]]), which is a step towards the Sylow theorems ([[grp.sylow.existence]]). Three of the four theorems are the case of $p$-groups of statements about nilpotent groups: [[grp.nilpotent.normaliser-condition]], [[grp.nilpotent.maximal-subgroups-normal]], [[grp.nilpotent.subgroups-subnormal]]; the fourth, on homomorphisms onto $C_p$, follows from the second in the same way for a finite nilpotent group, with a prime that may depend on the maximal subgroup; for finite groups each of these properties characterises nilpotency ([[grp.nilpotent.finite-characterisation]]), and Exercise 17 proves one of the equivalences.
- **What they contrast with.** For a subgroup of index $p$ in a $p$-group, normality also follows from the theorem on the smallest prime index ([[grp.actions.smallest-prime-index]]); Exercise 5 compares the routes. The theorem on chains gives a chain of subgroups each normal in the next; the theorem on subgroups of every order ([[grp.pgroups.subgroups-of-every-order]]) gives normal subgroups of $G$, but not through a given subgroup ([[x.grp.pgroups.subgroups-of-every-order.11]]).
- **What they are easily confused with.** Normality is not transitive, even in a $p$-group, so "each term normal in the next" is not "each term normal in $G$" ([[grp.pgroups.false-normality-transitive]]). A subgroup of index $p^2$ need not be normal. A normaliser can grow by more than $p$. Outside $p$-groups, maximal subgroups can be self-normalising and of composite index. In an infinite $p$-group normalisers need not grow, and a non-trivial infinite $p$-group need have no maximal subgroup and no homomorphism onto $C_p$. Each of these is shown above by a false statement or an example with a witness.
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson, re-derived every proof and solution and examined all 41 units, which are now marked `attacked`. Its own brute-force checks (3666 assertions) covered the dihedral conjugation formulas in $D_4$, $D_8$ and $D_{16}$, the pair, the examples, the witnesses of the false statements (including all nineteen groups of order less than $12$ and the nine of order less than $8$), the answers of Exercises 1, 2, 3, 6, 7(b), 8, 10, 12 to 16 (Exercise 16 for $D_n$ with $3 \le n \le 40$), the theorems and Exercises 7(a), 12, 13 and 15 on all $24$ groups of orders $8$, $16$ and $27$, and Exercise 17 on $24$ groups; by hand it checked Proof A, the group $W$ and $C_{p^\infty}$. It found one wrong derivation (with a right answer) and no false answer. It raised ten objections; none is open and no unit is disputed.

1. `x.grp.pgroups.normalisers-grow.01` (error: derivation wrong, answer right): the solution said that conjugating $r^i s$ by $r^j s$ gives the same as conjugating by $r^j$, namely $r^{i+2j} s$; in fact it gives $r^{2j-i} s$, and the stated test would give the wrong normaliser for odd $i$. Fixed: the solution writes $r^j s = r^{j-i}(r^i s)$, so that $r^j s$ normalises $\langle r^i s \rangle$ exactly when $j - i \equiv 0$ or $2$ modulo $4$, and gives the direct formula $r^{2j-i} s$. The script asserts both conjugation formulas for every $i$ and $j$, and the normaliser $\lbrace e, r^2, r^i s, r^{i+2} s \rbrace$ for every $i$.
2. `grp.pgroups.false-normalisers-grow-in-general` (unclear): "why it is tempting" said the property holds in every $p$-group, which the lesson's own witness $W$ contradicts. Fixed: "every finite $p$-group"; the claim for nilpotent groups is kept, since it holds for every nilpotent group, finite or not ([[grp.nilpotent.normaliser-condition]]), and a pointer to the infinite counterexample is added.
3. `grp.pgroups.false-normalisers-grow-in-infinite-p-groups` (gap): the closing sentence, that the climb need not reach the group in finitely many steps even where normalisers grow, had no witness. Fixed: the witness is added with proofs: the infinite dihedral $2$-group $C_{2^\infty} \rtimes \langle s \rangle$ is a $2$-group in which every proper subgroup is smaller than its normaliser, and the normaliser of $H_k = \mu_k \cup \mu_k s$ is $H_{k+1}$, so the chain from $\langle s \rangle$ never stops. The script checks the normaliser computation inside the finite dihedral subgroups $D_{2^M}$, $2 \le M \le 6$ (instances only). (Built concretely and renamed the locally dihedral $2$-group in round 2, objection 1.)
4. `grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup` (unclear): the comparison said the route through the upper central series gives "a shorter chain", which is not always so; and it said both proofs rest on the theorem on normalisers, though Proof B rests on the theorem on maximal subgroups, which also has a proof through the centre. Fixed: the route gives at most $c$ strict steps and never more than $n - k$; an example where it is shorter (an abelian group, from $\lbrace e \rbrace$) and one where it is not ($\langle s, r^2 \rangle$ in $D_8$) are given, and the dependence of Proof B is stated exactly. The script checks both examples (instances).
5. `x.grp.pgroups.normalisers-grow.16` (unclear): the solution said that the end of the chain, a Sylow $2$-subgroup $P$ with $N(P) = P$, "is a case of" $N(N(P)) = N(P)$; that fact does not give $N(P) = P$. Fixed: $N(P) = P$ is now attributed to the formula ($m$ odd), and the fact about Sylow normalisers is stated for what it gives: a chain that reaches $P$ stops at $N(P)$ at the latest.
6. `x.grp.pgroups.normalisers-grow.08` (nit): steps (4) and (6) were called "correct as stated", though their conclusions are false. Fixed: each of the other steps follows correctly from those before it, and the conclusions of (4) and (6) are false because they rest on (3). The script now also asserts that only one coset is fixed and that $K$ is its own normaliser.
7. `grp.pgroups.normalisers-grow` (nit): "starting from any subgroup $H$ … $H < N_G(H) < \cdots$" fails for $H = G$. Fixed: the statement takes $H \ne G$ and says that the inclusions are strict until $G$ is reached.
8. Techniques in this lesson (nit): Exercise 13 was listed under [[tech.multiply-by-a-normal-subgroup]] and Exercise 17(a) under [[tech.choose-an-extremal-object]], but the exercises' own Techniques lines did not list them; and the parenthesis under [[tech.count-fixed-points-mod-p]] read as covering Exercise 2(d), which counts fixed cosets. Fixed: the two Techniques lines now list those techniques, with what each does there, and the parenthesis is split between 2(d) and 15.
9. Connections (nit): "all four theorems are the case of $p$-groups of statements about nilpotent groups" was followed by three statements. Fixed: "three of the four", and the fourth is said to follow from the second in the same way for finite nilpotent groups.
10. Front matter `assumes` (nit): [[grp.series.subnormal-subgroup]], [[grp.zoo.heisenberg-p]] and the orbit–stabiliser theorem, used in Exercise 5(c), were missing, and three reasons were incomplete. Fixed: the three entries are added, [[grp.actions.orbit-stabiliser]] is cited in Exercise 5(c), and the reasons for [[grp.foundations.order-of-power]] (Exercise 4), [[grp.homs.correspondence]] (Exercise 3) and [[grp.cosets.index-multiplicative]] (Exercise 12(a)) are completed; the reason for [[grp.zoo.q-and-q-mod-z]] now also names the new witness.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the ten units changed in round 1 (`x.grp.pgroups.normalisers-grow.01`, [[grp.pgroups.false-normalisers-grow-in-infinite-p-groups]], [[grp.pgroups.false-normalisers-grow-in-general]], [[grp.pgroups.subgroups-subnormal.proof-descend-through-a-maximal-subgroup]], `x.grp.pgroups.normalisers-grow.16`, `.08`, [[grp.pgroups.normalisers-grow]], `x.grp.pgroups.normalisers-grow.13`, `.17` and `.05`), the front matter, the Techniques section, the Connections and this record. It found no error and no gap, and the round-1 fixes hold. Its own script (25,581 assertions) confirmed Exercise 1, the witness in $S_3$, Exercise 8, the group $W$ in finite models, the locally dihedral $2$-group inside $D_{2^M}$ for $M \le 7$ ($N(H_k) = H_{k+1}$), the comparison paragraph after Proof B of the theorem on chains in $D_8$ and $D_{16}$, Exercise 16 for $n \le 64$, the illustration in $D_4$ closing Exercise 13, and Exercise 5(c); by hand it checked $W$ (trivial centre, $N_W(H) = H$) and the new witness built from $C_{2^\infty}$. It raised four objections, one unclear point and three nits; all are fixed, none is open and no unit is disputed. The units changed in this round are [[grp.pgroups.false-normalisers-grow-in-infinite-p-groups]], `x.grp.pgroups.normalisers-grow.05`, `x.grp.pgroups.normalisers-grow.13` and [[grp.pgroups.eg-s3-in-s4]] (citations only in the last three), with the front matter, the Connections and the Script paragraph.

1. [[grp.pgroups.false-normalisers-grow-in-infinite-p-groups]] (unclear): the group $C_{2^\infty} \rtimes \langle s \rangle$ was given only by its elements and two relations, with no unit on semidirect products assumed and no rule for multiplying $\omega s$ by $\omega' s$, so nothing showed that it exists; and the name "infinite dihedral $2$-group" invites confusion with the infinite dihedral group, which is not a $2$-group. Fixed: $G$ is now built as the maps $z \mapsto \omega z$ and $z \mapsto \omega \bar z$ of $\mathbb{C}$ with $\omega \in C_{2^\infty}$, so $s$ is complex conjugation; the text derives $s \omega = \omega^{-1} s$ from $\bar \omega = \omega^{-1}$, gives all four composition rules, the identity and inverses, shows that the maps listed are distinct by their values at $1$ and $i$, and names the group the locally dihedral $2$-group $D_{2^\infty}$, saying why it is not the infinite dihedral group of the maps $x \mapsto \pm x + m$ of $\mathbb{Z}$. The front matter reason for [[grp.zoo.q-and-q-mod-z]] uses the new name. The script now builds these maps for $\omega \in \mu_M$, $1 \le M \le 6$, composes them as maps, and asserts the composition rules, that the maps are distinct, and $N(H_k) = H_{k+1}$ (instances only; the unit stays `attacked` without `script`).
2. The same unit (nit): "Normalisers grow in $G$" and "the climb never ends" showed only $\eta H \eta^{-1} \subseteq H$ and concluded that $\eta$ normalises $H$, which in an infinite group needs a reason. Fixed: both places now say that $H$ (of order $2^{k+1}$), and $H_k$, are finite and conjugation is injective, so the inclusion is an equality; the step $\eta^2 \in \mu_k \Leftrightarrow \eta \in \mu_{k+1}$ is also given its reason.
3. Front matter `assumes` (nit): [[grp.homs.first-isomorphism]] is also used in Exercise 5(c) ("$\varphi(G)$ is isomorphic to $G/K$") and Exercise 13, and [[grp.cosets.index-two-normal]] in the example of $S_3$ inside $S_4$, but the reasons did not say so. Fixed: both reasons now list these uses, and Exercise 5(c), Exercise 13 and the example cite the two units where they are used.
4. Connections, "What they are easily confused with" (nit): "for infinite $p$-groups the theorems fail. Each of these is a false statement above with a witness" claimed too much: the lesson gives witnesses only for the theorem on normalisers and for the existence of a maximal subgroup and of a map onto $C_p$, and a subgroup of index $p$ is maximal in any group and normal in any $p$-group. Fixed: the sentence now says that in an infinite $p$-group normalisers need not grow, and that a non-trivial infinite $p$-group need have no maximal subgroup and no homomorphism onto $C_p$; and that each item is shown above by a false statement or an example with a witness.

**Script.** `checks/normalisers_grow.py` builds every group it uses from an explicit multiplication (permutations, pairs for metacyclic groups and direct products, triples for the Heisenberg group, $2 \times 2$ complex matrices for one group of order $16$, maps of the complex plane for the finite parts of the locally dihedral $2$-group), checks closure, identity and inverses for each and associativity for each group of order at most $32$, and finds subgroups by adjoining one element at a time. It asserts:

- the pair: the normalisers of $\langle s \rangle$ and of $\langle s, r^2 \rangle$ in $D_4$; the chain $\langle s \rangle < \langle s, r^4 \rangle < \langle s, r^2 \rangle < D_8$, its orders, that each term is normal in the next, which terms are normal in $D_8$, and the two conjugations used; that $\langle (1\,2) \rangle$ is its own normaliser in $S_3$;
- the examples: the normaliser chain in the Heisenberg group of order $27$ and the formula $g x g^{-1} = (1, 0, -b)$; the maximal subgroups of the five groups of order $8$, with their numbers $1, 3, 7, 3, 3$; that the copy of $S_3$ in $S_4$ is maximal, self-normalising, of index $4$, with only $S_4$ above it, and that the stabilisers of the four points are distinct and conjugate as stated;
- the witnesses of the first six false statements, including the fixed-coset count in $S_3$ and, by building all nineteen groups of order less than $12$, that none of them has a maximal subgroup of composite index;
- the answers to Exercises 1 (with the two conjugation formulas for every $i$ and $j$), 2 (the witnesses, and part (d) on 43 instances in five groups), 3, 6, 7(b), 8 (with the single fixed coset and the normaliser of $K$), 10 (including that, among fourteen pairwise non-isomorphic groups of order $16$, distinguished by element orders, centres and subgroup counts, only $D_8$ and $SD_{16}$ have a normaliser chain with three strict steps, and none has four) and 14 (the witness in $S_3$ and the subgroup $V$ of $S_4$); and the illustrations in $D_4$ that close Exercises 12 and 13, and part (c) of Exercise 15.

It also checks instances only, which do not earn the mark `script`: the four theorems on $29$ finite $p$-groups (all groups of order $8$, $16$ and $27$, and five more), for every proper subgroup; Exercise 5 (every subgroup of index $p$ in those groups is normal and is the kernel of the action on its cosets); Exercise 7(a) on the $19$ of those groups that satisfy its hypothesis; Exercises 9, 12, 13 and 15 on the same or similar groups; Exercise 16 for $D_n$ with $3 \le n \le 40$; Exercise 17 for ten groups that are not all $p$-groups, where "every maximal subgroup is normal" and "normalisers grow" agree; the two examples in the comparison after Proof B of the theorem on chains (the upper central series of $D_8$ and the chains $H Z_i$, and the one-step chain from $\lbrace e \rbrace$ in four abelian groups); and, for the locally dihedral $2$-group $D_{2^\infty}$, its finite subgroups $H_M$ built as the maps $z \mapsto \omega z$ and $z \mapsto \omega \bar z$ with $\omega \in \mu_M$, $1 \le M \le 6$ (the four composition rules, $s \omega = \omega^{-1} s$, that the $2^{M+1}$ maps are distinct, and $N(H_k) = H_{k+1}$ for $k < M$), and the conjugation formula and $N(H_k) = H_{k+1}$ inside the dihedral groups $D_{2^M}$ with $2 \le M \le 6$. The general statements, the proofs, and the two false statements about infinite groups are not checked by the script; the units marked `attacked` without `script` have been checked by the attacker's re-derivation only.
