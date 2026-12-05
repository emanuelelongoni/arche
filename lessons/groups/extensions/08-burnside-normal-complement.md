---
id: lesson.grp.extensions.burnside-normal-complement
title: Burnside's normal p-complement theorem
cluster: grp.extensions
state: draft
assumes:
  - id: grp.extensions.transfer
    reason: Both proofs of Burnside's theorem and the proof of the focal subgroup theorem use the transfer V from G to P/P' and that it is a homomorphism independent of the transversal.
  - id: grp.extensions.transfer-cycle-formula
    reason: The proof of the focal subgroup theorem, Proof A of Burnside's theorem, the example on A_4 and the solution of Exercise 7 evaluate the transfer on an element of P one cycle at a time.
  - id: grp.extensions.transfer-into-central-subgroup
    reason: The solution of Exercise 11 uses part 1, V(z) = z^n P' for z in Z(G) cap P; the false statement on a subgroup that is not Sylow uses that the transfer into a central subgroup is the n-th power map.
  - id: grp.sylow.sylow-theorems
    reason: The proof of the fusion lemma uses that the subgroups of order p^a, the full power of p in the order, are exactly the Sylow p-subgroups; the definition's proposition uses that a Sylow p-subgroup has that order.
  - id: grp.sylow.conjugacy
    reason: The proof of the fusion lemma conjugates one Sylow p-subgroup of a centraliser to another inside that centraliser.
  - id: grp.sylow.counting
    reason: The pair, the false statements and the solutions of Exercises 1, 9 and 15 count Sylow subgroups as the index of a normaliser and use n_p = 1 mod p.
  - id: grp.sylow.sylow-of-normal-subgroup
    reason: Proof B of the theorem on cyclic Sylow subgroups uses that P cap G_1 is a Sylow 2-subgroup of the normal subgroup G_1.
  - id: grp.sylow.sylow-of-quotient
    reason: The solution of Exercise 16 uses that PG'/G' is a Sylow p-subgroup of G/G'.
  - id: grp.sylow.order-pq
    reason: The solution of Exercise 9 uses that a group of order 33 is cyclic.
  - id: grp.homs.n-over-c
    reason: Proof A of the theorem on cyclic Sylow subgroups, the proof of the order restriction and the solutions of Exercises 8 and 13 embed N_G(P)/C_G(P) in Aut(P).
  - id: grp.homs.aut-of-cyclic
    reason: Proof A of the theorem on cyclic Sylow subgroups and the solution of Exercise 8 use that Aut(C_(p^a)) has order p^(a-1)(p-1).
  - id: grp.products.aut-of-elementary-abelian
    reason: The proof of the order restriction and the solution of Exercise 13 use that Aut(C_p x C_p) is GL_2(F_p), of order (p^2 - 1)(p^2 - p).
  - id: grp.pgroups.order-p-squared
    reason: The proof of the order restriction uses that a group of order p^2 is abelian.
  - id: grp.pgroups.centre-nontrivial
    reason: The proof of the order restriction and the solution of Exercise 15 use that a simple p-group has order p, since its centre is a non-trivial normal subgroup.
  - id: grp.permutations.cayley
    reason: Proof B of the theorem on cyclic Sylow subgroups uses the left regular representation.
  - id: grp.permutations.sign
    reason: Proof B of the theorem on cyclic Sylow subgroups uses that the sign is a homomorphism and that a cycle of even length is odd.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Proof B of the theorem on cyclic Sylow subgroups uses that a subgroup of a cyclic group is cyclic.
  - id: grp.solvable.commutator
    reason: The convention [a, b] = a b a^{-1} b^{-1}, used in the focal subgroup theorem and in the solutions of Exercises 2, 13 and 16.
  - id: grp.solvable.derived-subgroup
    reason: The focal subgroup theorem and Proof B of Burnside's theorem compare P with G' and P'.
  - id: grp.cosets.lagrange
    reason: The proposition in the definition, part 3 of the focal subgroup theorem, Proof A of the theorem on cyclic Sylow subgroups, the proof of the order restriction and several solutions bound the order of an element or a subgroup by Lagrange's theorem.
  - id: grp.cosets.product-formula
    reason: The proposition in the definition shows KP = G by counting |KP|.
  - id: grp.cosets.index-multiplicative
    reason: Proof A of the theorem on cyclic Sylow subgroups and the proof of the order restriction use that [N:C] divides [N:P], which divides [G:P]; part 4 of the focal subgroup theorem bounds the index of a subgroup containing P.
  - id: grp.cosets.centraliser
    reason: The proof of the fusion lemma works inside a centraliser C_G(y).
  - id: grp.cosets.normaliser
    reason: Every statement of the lesson is about the normaliser of a Sylow subgroup.
  - id: grp.homs.first-isomorphism
    reason: Both proofs of Burnside's theorem read the order of the kernel of the transfer off the order of its image.
  - id: grp.homs.second-isomorphism
    reason: The proposition in the definition identifies G/K with P, and the solution of Exercise 16 identifies PG'/G' with P/(P cap G').
  - id: grp.products.semidirect-product
    reason: The proposition in the definition recognises G as the semidirect product of K by P.
  - id: grp.classification.order-12
    reason: Exercise 1 runs through the five groups of order 12.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The solutions of Exercises 4 and 10 decide conjugacy in S_4 by cycle type.
  - id: grp.nilpotent.finite-characterisation
    reason: The solution of Exercise 12 uses that a finite group whose Sylow subgroups are all normal is nilpotent, and conversely.
  - id: grp.zoo.sl2-f3
    reason: The solution of Exercise 11 computes the centre and the derived subgroup of SL_2(F_3).
  - id: grp.solvable.eg-derived-subgroup-of-symmetric-groups
    reason: The comparison of the two proofs on cyclic Sylow subgroups uses that the abelianisation of S_N has order 2.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 13 lifts a subgroup of index 2 from G/K to G.
techniques: [tech.use-the-transfer, tech.frattini-argument, tech.control-fusion-in-the-normaliser, tech.act-on-normal-subgroup-by-automorphisms, tech.use-the-smallest-prime-divisor, tech.follow-a-sylow-into-subgroup-or-quotient, tech.act-on-itself-by-translation, tech.track-a-parity-invariant, tech.induct-on-the-order, tech.bezout-on-exponents, tech.show-normal-as-a-kernel, tech.recognise-a-product-from-inside, tech.narrow-the-sylow-count, tech.search-the-small-groups-first, tech.ask-for-the-converse, tech.trap-a-commutator-in-two-normal-subgroups, tech.squeeze-by-coprime-divisibility, tech.write-generators-as-commutators, tech.argue-one-prime-at-a-time]
connections:
  - from: grp.extensions.burnside-normal-complement
    rel: uses
    to: grp.extensions.transfer
    reason: The normal p-complement is the kernel of the transfer from G to P, and both proofs show that this transfer maps P onto itself.
  - from: grp.extensions.burnside-normal-complement
    rel: uses
    to: grp.extensions.burnside-fusion
    reason: Both proofs move each factor of the cycle formula back to a power of x by an element of N_G(P), which the fusion lemma supplies.
  - from: grp.extensions.burnside-normal-complement
    rel: uses
    to: grp.extensions.focal-subgroup
    reason: Proof B reads the theorem off the focal subgroup theorem, once the hypothesis has made the focal subgroup trivial.
  - from: grp.extensions.burnside-normal-complement
    rel: same-idea-as
    to: grp.extensions.central-coprime-is-direct
    reason: In both a subgroup of order prime to its index is shown to be a direct or semidirect factor by a transfer that restricts to a power map on that subgroup, with exponent prime to its order; Burnside's theorem needs centrality only in the normaliser, at the price of a fusion argument.
  - from: grp.extensions.burnside-fusion
    rel: same-idea-as
    to: grp.sylow.frattini-argument
    reason: Both correct a given element of G by an element of a subgroup in which all the relevant Sylow subgroups are conjugate, so that the product normalises a chosen Sylow subgroup.
  - from: grp.extensions.cyclic-sylow-smallest-prime
    rel: uses
    to: grp.extensions.burnside-normal-complement
    reason: Proof A shows that N_G(P) = C_G(P) because N_G(P)/C_G(P) has order dividing p - 1 and prime factors at least p, and then applies Burnside's theorem.
  - from: grp.extensions.cyclic-sylow-smallest-prime
    rel: generalises
    to: grp.sylow.twice-odd-order
    reason: A group of order 2k with k odd has a Sylow 2-subgroup of order 2, which is cyclic, and its normal 2-complement has index 2.
  - from: grp.extensions.simple-group-order-restriction
    rel: uses
    to: grp.extensions.cyclic-sylow-smallest-prime
    reason: The proof first shows that the Sylow subgroup for the smallest prime is not cyclic, then treats order p^2 by Burnside's theorem and GL_2(F_p).
  - from: grp.extensions.burnside-normal-complement
    rel: contrasts-with
    to: grp.extensions.schur-zassenhaus-abelian-kernel
    reason: Schur-Zassenhaus, here for an abelian kernel, finds a complement to a normal subgroup of coprime index; Burnside's theorem finds a normal complement to a Sylow subgroup, which need not be normal itself.
checks:
  scripts: [checks/burnside_normal_complement.py]
  attack: {date: 2026-12-05, objections: 13, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the units changed after round 1 (statement of Burnside's theorem, Proof B of it with its comparison paragraph, both proofs on cyclic Sylow subgroups, the false statement on abelian Sylow subgroups for the smallest prime, the proofs of the focal subgroup theorem and of the order restriction, Exercises 8, 11 and 15, the fusion-control paragraph of the Techniques section)"}
---

# Burnside's normal p-complement theorem

Throughout, $G$ is a finite group, $p$ is a prime, and $P$ is a Sylow $p$-subgroup of $G$, of order $p^a$; we write $n = [G : P]$, which is prime to $p$. An element of $G$ whose order is prime to $p$ is a *$p'$-element*. The transfer is the one of [[grp.extensions.transfer]]: for a left transversal $t_1, \dots, t_n$ of $P$ and $g \in G$, write $g t_i = t_{g(i)} h_i$ with $h_i \in P$; then $V(g) = h_1 \cdots h_n P'$ is a homomorphism $V \colon G \to P/P'$. When $P$ is abelian, $P' = \lbrace e \rbrace$ and $V$ is a homomorphism $G \to P$. Commutators are $[a, b] = a b a^{-1} b^{-1}$ ([[grp.solvable.commutator]]), and permutations compose right to left.

The question of the lesson: when is a Sylow $p$-subgroup $P$ the quotient of $G$ by a normal subgroup, so that $G$ is a semidirect product $K \rtimes P$ with $K$ normal? Lesson [[lesson.grp.extensions.derivations-and-schur-zassenhaus]] finds complements to a *normal* subgroup of coprime index. Here the normal subgroup is the unknown, and the answer is read off the normaliser of $P$.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-s3-at-2-and-a4-at-3 check=attacked,script -->
**Two Sylow subgroups that nothing moves.**

*Case 1: $S_3$ at $p = 2$.* The Sylow $2$-subgroups of $S_3$ are the three subgroups $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$ of order $2$. They are conjugate, so the normaliser of $P = \langle (1\,2) \rangle$ has index $3$ and is $P$ itself. The elements of odd order are $e$, $(1\,2\,3)$ and $(1\,3\,2)$; they form the subgroup $A_3$, which is normal, of order $3$ and index $2$. So $S_3 = A_3 \rtimes P$ with $A_3$ normal.

*Case 2: $A_4$ at $p = 3$.* The Sylow $3$-subgroups of $A_4$ are the four subgroups generated by $3$-cycles, one for each point fixed. They are conjugate, so the normaliser of $P = \langle (1\,2\,3) \rangle$ has index $4$ and is $P$ itself. The elements of order prime to $3$ are $e$ and the three double transpositions $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$; they form the Klein group $V_4$, which is normal, of order $4$ and index $3$. So $A_4 = V_4 \rtimes P$.

*For contrast: $A_4$ at $p = 2$.* Here $P = V_4$ is normal, so its normaliser is all of $A_4$, and conjugation by $(1\,2\,3)$ sends $(1\,2)(3\,4)$ to $(1\,4)(2\,3)$. The elements of odd order are $e$ and the eight $3$-cycles: nine elements, which cannot form a subgroup of a group of order $12$, since $9$ does not divide $12$. There is no normal subgroup of order $3$, because there are four Sylow $3$-subgroups.

**Prompt.** In Cases 1 and 2, what does every element of $N_G(P)$ do to every element of $P$? What happens to the same question in the contrasting case? And what do the elements of order prime to $p$ form in each case?

<details>
<summary>What the two cases share</summary>

In both cases $N_G(P) = P$ and $P$ is abelian, so every element of the normaliser commutes with every element of $P$: $P$ lies in the centre of its own normaliser. In both cases the elements of order prime to $p$ form a normal subgroup $K$ with $G/K \cong P$.

In the contrasting case the normaliser is larger than $P$ and moves the elements of $P$ about: $(1\,2\,3)$ permutes the three involutions of $V_4$ cyclically. There the elements of order prime to $p$ do not form a subgroup at all.

Burnside's theorem says that the first situation always produces the second: if $P$ lies in the centre of $N_G(P)$, then the elements of order prime to $p$ form a normal subgroup $K$ with $G = K \rtimes P$. The normal subgroup is found as the kernel of the transfer.

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.normal-p-complement check=attacked -->
**Definition and proposition (normal $p$-complement).** Let $G$ be a finite group of order $p^a m$ with $p \nmid m$. A *normal $p$-complement* of $G$ is a normal subgroup $K$ of $G$ such that $p$ does not divide $|K|$ and $G/K$ is a $p$-group; equivalently, by Lagrange's theorem, a normal subgroup of order $m$.

Let $K$ be a normal $p$-complement and $P$ any Sylow $p$-subgroup of $G$. Then:

1. $K \cap P = \lbrace e \rbrace$ and $KP = G$, so $G$ is the internal semidirect product $K \rtimes P$, and $G/K \cong P$.
2. $K$ is exactly the set of $p'$-elements of $G$. So $G$ has at most one normal $p$-complement, and every automorphism of $G$ maps it to itself.
3. If $p \nmid |G|$ then $K = G$; if $G$ is a $p$-group then $K = \lbrace e \rbrace$. Both always exist.

So "$G$ has a normal $p$-complement" is the same as "the $p'$-elements of $G$ form a subgroup of order $m$": a property of $G$ and $p$, with no choice involved.

<!-- unit: kind=theorem id=grp.extensions.burnside-fusion check=attacked -->
**Theorem (Burnside's fusion lemma).** Let $P$ be an abelian Sylow $p$-subgroup of $G$. If $x, y \in P$ and $y = g x g^{-1}$ for some $g \in G$, then $y = u x u^{-1}$ for some $u \in N_G(P)$.

In words: two elements of an abelian Sylow subgroup that are conjugate in $G$ are already conjugate in the normaliser. The hypothesis that $P$ is abelian cannot be dropped (Exercise 10 finds the smallest witness), and the normaliser cannot be replaced by the centraliser ([[grp.extensions.false-fusion-in-the-centraliser]]).

<!-- unit: kind=theorem id=grp.extensions.focal-subgroup check=attacked -->
**Definition and theorem (the focal subgroup).** Let $P$ be a Sylow $p$-subgroup of $G$, with $n = [G:P]$. The *focal subgroup* of $P$ in $G$ is

$$\mathrm{Foc}_G(P) = \big\langle\, x^{-1} y \;:\; x, y \in P \text{ and } y = g x g^{-1} \text{ for some } g \in G \,\big\rangle .$$

Let $V \colon G \to P/P'$ be the transfer. Then:

1. $P' \le \mathrm{Foc}_G(P) \le P \cap G'$; in particular $\mathrm{Foc}_G(P)$ is normal in $P$ and $P/\mathrm{Foc}_G(P)$ is abelian.
2. For every $x \in P$, the representatives of $V(x)$ lie in $x^n\, \mathrm{Foc}_G(P)$.
3. $\mathrm{Foc}_G(P) = P \cap G' = \lbrace x \in P : V(x) = P' \rbrace$.
4. $V(G) = V(P)$, and $V(G) \cong P / \mathrm{Foc}_G(P)$.

Nothing is assumed about $P$ beyond being a Sylow subgroup. Part 3 says that how much of $P$ survives in the abelianisation of $G$ is decided by which elements of $P$ are conjugate to which, that is, by the *fusion* of $P$ in $G$.

<!-- unit: kind=theorem id=grp.extensions.burnside-normal-complement check=attacked -->
**Theorem (Burnside's normal $p$-complement theorem).** Let $P$ be a Sylow $p$-subgroup of $G$ that lies in the centre of its normaliser: $P \le Z(N_G(P))$. Equivalently, $N_G(P) = C_G(P)$, a condition that already forces $P$ to be abelian. Then $G$ has a normal $p$-complement $K$. More precisely, with $n = [G:P]$:

1. the transfer $V \colon G \to P$ satisfies $V(x) = x^n$ for every $x \in P$;
2. $V$ maps $G$ onto $P$, and $K = \ker V$.

*The equivalence.* If $P \le Z(N_G(P))$, then every element of $N_G(P)$ commutes with every element of $P$, so $N_G(P) \le C_G(P)$; the reverse inclusion $C_G(P) \le N_G(P)$ always holds. Conversely, suppose $N_G(P) = C_G(P)$. Since $P \le N_G(P) = C_G(P)$, every element of $P$ commutes with every element of $P$, so $P$ is abelian; and every element of $N_G(P) = C_G(P)$ commutes with $P$, so $P \le Z(N_G(P))$. In particular "$P$ is abelian" is part of the hypothesis, not an extra condition: the single condition $N_G(P) = C_G(P)$ is the whole of it.

Neither of two tempting substitutes suffices: "$P$ is abelian" alone does not ([[grp.extensions.false-abelian-sylow-suffices]]), nor does "$N_G(P) = P$" alone ([[grp.extensions.false-self-normalising-sylow-suffices]]). The first always follows from the hypothesis but is weaker; the second is not comparable with it: in $S_4$ at $p = 2$ it holds and the hypothesis fails, and in $C_6$ at $p = 2$ the hypothesis holds while $N_G(P) = C_6 \ne P$. And $P$ must be a Sylow subgroup ([[grp.extensions.false-subgroup-not-sylow]]). The converse fails for non-abelian $P$ and holds for abelian $P$ (Exercises 2 and 3).

<!-- unit: kind=theorem id=grp.extensions.cyclic-sylow-smallest-prime check=attacked -->
**Theorem (cyclic Sylow subgroup for the smallest prime).** Let $p$ be the smallest prime dividing $|G|$, and suppose the Sylow $p$-subgroups of $G$ are cyclic. Then $N_G(P) = C_G(P)$, and $G$ has a normal $p$-complement.

In particular, a finite group whose Sylow $2$-subgroups are cyclic has a normal $2$-complement: if $|G|$ is even then $2$ is the smallest prime dividing it, and if $|G|$ is odd then $G$ itself is the complement. Both hypotheses are needed: "smallest" ([[grp.extensions.false-abelian-sylow-suffices]], where $p = 3$ in $S_3$) and "cyclic" ([[grp.extensions.false-smallest-prime-abelian-sylow]]).

<!-- unit: kind=theorem id=grp.extensions.simple-group-order-restriction check=attacked -->
**Theorem (a restriction on the order of a simple group).** Let $G$ be a non-abelian finite simple group and $p$ the smallest prime dividing $|G|$. Then $p^3$ divides $|G|$, or $p = 2$ and $12$ divides $|G|$. In particular $|G|$ is divisible by $12$ or by the cube of its smallest prime divisor.

The Feit–Thompson theorem ([[grp.solvable.feit-thompson]]), which is not used here, says that $p = 2$ always; then the theorem reads: $8$ or $12$ divides $|G|$.

## Proofs

<!-- unit: kind=proof id=grp.extensions.normal-p-complement.proof-orders-in-the-quotient of=grp.extensions.normal-p-complement check=attacked -->
**Proof of the proposition on normal $p$-complements.**

*Idea.* The orders $|K| = m$ and $|P| = p^a$ are coprime, which settles the intersection and the product; and an element of order prime to $p$ has an image of order prime to $p$ in the $p$-group $G/K$, so the image is trivial.

Let $|G| = p^a m$ with $p \nmid m$, let $K$ be a normal $p$-complement and $P$ a Sylow $p$-subgroup. First, $|K| = m$: $|K|$ divides $p^a m$ by Lagrange's theorem ([[grp.cosets.lagrange]]) and is prime to $p$, so it divides $m$; and $|G/K| = p^a m / |K|$ is a power of $p$, so $m$ divides $|K|$. Also $|P| = p^a$ ([[grp.sylow.sylow-theorems]]).

1. $K \cap P$ is a subgroup of both $K$ and $P$, so its order divides $m$ and $p^a$, which are coprime; hence $K \cap P = \lbrace e \rbrace$. By the product formula ([[grp.cosets.product-formula]]), $|KP| = |K||P|/|K \cap P| = mp^a = |G|$, so $KP = G$. A normal subgroup and a subgroup that meet only in $e$ and have product $G$ make $G$ an internal semidirect product ([[grp.products.semidirect-product]]). By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $G/K = PK/K \cong P/(P \cap K) = P$.

2. If $g \in K$, the order of $g$ divides $|K| = m$, so it is prime to $p$. Conversely let $g$ have order $k$ prime to $p$. In $G/K$ we have $(gK)^k = g^k K = K$, so the order of $gK$ divides $k$; it also divides $|G/K| = p^a$ by Lagrange's theorem. Hence it is $1$, and $g \in K$. So $K$ is the set of $p'$-elements. If $K_1$ and $K_2$ are normal $p$-complements, both equal that set, so $K_1 = K_2$. An automorphism of $G$ preserves the order of each element, so it maps the set of $p'$-elements onto itself.

3. If $p \nmid |G|$ then $a = 0$, $m = |G|$ and $K = G$; and $G$ itself is normal of order $m$. If $G$ is a $p$-group then $m = 1$ and $K = \lbrace e \rbrace$, which is normal of order $1$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.products.semidirect-product]], [[grp.homs.second-isomorphism]], [[grp.sylow.sylow-theorems]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.burnside-fusion.proof-two-sylows-in-a-centraliser of=grp.extensions.burnside-fusion check=attacked -->
**Proof of the fusion lemma: two Sylow subgroups in one centraliser.**

*Idea.* Both $P$ and $gPg^{-1}$ centralise $y$, so both are Sylow subgroups of the centraliser $C_G(y)$. Conjugating one to the other inside $C_G(y)$ corrects $g$ by an element that does not move $y$.

Let $C = C_G(y) = \lbrace c \in G : cy = yc \rbrace$, a subgroup of $G$ ([[grp.cosets.centraliser]]).

*$P \le C$.* $P$ is abelian and $y \in P$, so every element of $P$ commutes with $y$.

*$gPg^{-1} \le C$.* Let $w \in P$. Since $P$ is abelian, $w$ commutes with $x$, so

$$(gwg^{-1})\,y = (gwg^{-1})(gxg^{-1}) = g\,wx\,g^{-1} = g\,xw\,g^{-1} = (gxg^{-1})(gwg^{-1}) = y\,(gwg^{-1}) .$$

*Both are Sylow $p$-subgroups of $C$.* Both have order $p^a$, the largest power of $p$ dividing $|G|$. Since $|C|$ divides $|G|$, no larger power of $p$ divides $|C|$, and $p^a$ divides $|C|$ by Lagrange's theorem because $P \le C$. So $P$ and $gPg^{-1}$ are subgroups of $C$ of order the full power of $p$ in $|C|$, that is, Sylow $p$-subgroups of $C$ ([[grp.sylow.sylow-theorems]]).

*Correct $g$ inside $C$.* By the conjugacy of Sylow subgroups in the group $C$ ([[grp.sylow.conjugacy]]), there is $c \in C$ with $c\,(gPg^{-1})\,c^{-1} = P$. Put $u = cg$. Then $uPu^{-1} = P$, so $u \in N_G(P)$, and

$$u x u^{-1} = c\,(g x g^{-1})\,c^{-1} = c\, y\, c^{-1} = y ,$$

because $c$ commutes with $y$. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.cosets.lagrange]], [[grp.sylow.sylow-theorems]], [[grp.sylow.conjugacy]].

*Packaging.* Direct. The same argument, with "$P$ is abelian" replaced by "$x$ and $y$ commute with every element of $P$", is Exercise 15 of [[lesson.grp.sylow.conjugacy-and-counting]]; its part (c) shows the abelian hypothesis cannot simply be dropped.

<!-- unit: kind=proof id=grp.extensions.focal-subgroup.proof-transfer-modulo-fusion of=grp.extensions.focal-subgroup check=attacked -->
**Proof of the focal subgroup theorem: the transfer modulo fusion.**

*Idea.* The cycle formula writes $V(x)$ as a product of elements $x_j^{-1} x^{n_j} x_j$ of $P$, each conjugate in $G$ to $x^{n_j}$. Modulo the focal subgroup a conjugate counts as the element itself, so $V(x) \equiv x^{n_1 + \dots + n_r} = x^n$, and $n$ is prime to $p$.

Write $F = \mathrm{Foc}_G(P)$.

1. *$F \le P \cap G'$.* Each generator $x^{-1} y$ is a product of two elements of $P$, so lies in $P$. If $y = gxg^{-1}$ then $x^{-1} y = x^{-1} g x g^{-1} = [x^{-1}, g]$, a commutator, so lies in $G'$. Hence every generator lies in the subgroup $P \cap G'$, and so does $F$.

   *$P' \le F$.* For $a, b \in P$, put $x = a^{-1}$ and $y = b a^{-1} b^{-1} = b x b^{-1}$. Both lie in $P$, and $y$ is conjugate to $x$ by $b \in G$. So $x^{-1} y = a\, b a^{-1} b^{-1} = [a, b]$ is one of the generators of $F$. Every commutator of two elements of $P$ is in $F$, hence so is $P'$, the subgroup they generate.

   *$F$ is normal in $P$ with abelian quotient.* For $h \in P$ and $f \in F$, $h f h^{-1} = (h f h^{-1} f^{-1})\, f = [h, f]\, f$, and $[h, f] \in P' \le F$; so $hFh^{-1} \subseteq F$. For $a, b \in P$, the commutator of $aF$ and $bF$ in $P/F$ is $[a,b]F = F$, since $[a, b] \in P' \le F$; so any two elements of $P/F$ commute.

2. Let $x \in P$. By part 1 of [[grp.extensions.transfer]], $x$ permutes the $n$ left cosets of $P$; let its cycles have lengths $n_1, \dots, n_r$, and choose $x_j$ with $x_j P$ in the $j$-th cycle. By [[grp.extensions.transfer-cycle-formula]], $n_1 + \dots + n_r = n$, each $y_j = x_j^{-1} x^{n_j} x_j$ lies in $P$, and $V(x) = y_1 \cdots y_r P'$. Now $y_j$ and $x^{n_j}$ both lie in $P$ and $y_j = g x^{n_j} g^{-1}$ with $g = x_j^{-1}$, so $(x^{n_j})^{-1} y_j \in F$, that is, $y_j F = x^{n_j} F$. Multiplying in $P/F$,

$$y_1 \cdots y_r\, F = x^{n_1} \cdots x^{n_r}\, F = x^n F .$$

   Any representative of $V(x)$ is $y_1 \cdots y_r w$ with $w \in P' \le F$, so it lies in $x^n F$ as well.

3. We show $F \le P \cap G' \le \lbrace x \in P : V(x) = P' \rbrace \le F$. The first inclusion is part 1. For the second: $V$ is a homomorphism into the abelian group $P/P'$, so $V([a,b]) = V(a)V(b)V(a)^{-1}V(b)^{-1}$ is trivial for all $a, b \in G$, and $G'$, generated by commutators, lies in $\ker V$. For the third: if $x \in P$ and $V(x) = P'$, then $e$ is a representative of $V(x)$, so by part 2, $e \in x^n F$, that is, $x^n \in F$. The coset $xF$ in $P/F$ then satisfies $(xF)^n = F$, so its order divides $n$; it also divides $|P/F|$, a power of $p$, by Lagrange's theorem ([[grp.cosets.lagrange]]). As $n$ is prime to $p$, the order is $1$ and $x \in F$.

4. By part 3, the restriction of $V$ to $P$ is a homomorphism with kernel $P \cap \ker V = F$, so $V(P) \cong P/F$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]). Let $\pi \colon V(G) \to V(G)/V(P)$ be the quotient map ($V(G)$ is abelian, so $V(P)$ is normal in it). The kernel of $\pi \circ V$ is a subgroup of $G$ containing $P$, so its index divides $[G : P] = n$ ([[grp.cosets.index-multiplicative]]); and $\pi \circ V$ is onto, so $|V(G)/V(P)|$ equals that index and is prime to $p$. But $V(G)/V(P)$ is a quotient of a subgroup of the $p$-group $P/P'$, so its order is a power of $p$. Hence $V(G) = V(P) \cong P/F$. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]], [[grp.solvable.commutator]], [[grp.solvable.derived-subgroup]], [[grp.homs.first-isomorphism]], [[grp.cosets.index-multiplicative]], [[grp.cosets.lagrange]].

*Packaging.* Three inclusions closed into a cycle, each direct.

<!-- unit: kind=proof id=grp.extensions.burnside-normal-complement.proof-transfer-is-a-power-map-on-p of=grp.extensions.burnside-normal-complement check=attacked -->
**Proof A of Burnside's theorem: on $P$ the transfer is a power map.**

*Idea.* Compute $V(x)$ for $x \in P$ by the cycle formula. Each factor is an element of $P$ conjugate in $G$ to a power $x^{n_j}$; by the fusion lemma it is conjugate to $x^{n_j}$ by an element of the normaliser, and that element fixes $x^{n_j}$ because $P$ is central in the normaliser. So $V(x) = x^n$, a bijection of $P$ since $n$ is prime to $p$.

By the equivalence after the statement, $P$ is abelian, so $P' = \lbrace e \rbrace$ and the transfer is a homomorphism $V \colon G \to P$ ([[grp.extensions.transfer]]).

*$V(x) = x^n$ for $x \in P$.* By the cycle formula ([[grp.extensions.transfer-cycle-formula]]), $V(x) = y_1 \cdots y_r$ with $y_j = x_j^{-1} x^{n_j} x_j \in P$ and $n_1 + \dots + n_r = n$. The elements $x^{n_j}$ and $y_j$ both lie in $P$ and are conjugate in $G$, by $x_j^{-1}$. By the fusion lemma ([[grp.extensions.burnside-fusion]]), $y_j = u_j x^{n_j} u_j^{-1}$ for some $u_j \in N_G(P)$. Since $P \le Z(N_G(P))$, $u_j$ commutes with $x^{n_j}$, so $y_j = x^{n_j}$. Hence $V(x) = x^{n_1 + \dots + n_r} = x^n$.

*$V$ is onto $P$.* Since $\gcd(n, p^a) = 1$, there are integers $b, c$ with $bn + cp^a = 1$. For $x \in P$, $x^{p^a} = e$ by Lagrange's theorem, so $x = x^{bn + cp^a} = (x^b)^n = V(x^b)$. So every element of $P$ is a value of $V$.

*The kernel.* $K = \ker V$ is normal in $G$, and by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $|K| = |G|/|P| = n$, which is prime to $p$; and $G/K \cong P$ is a $p$-group. So $K$ is a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]], [[grp.extensions.burnside-fusion]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial of=grp.extensions.burnside-normal-complement check=attacked -->
**Proof B of Burnside's theorem: the focal subgroup is trivial.**

*Idea.* The focal subgroup theorem holds for every Sylow subgroup and says that the transfer kills exactly the focal subgroup of $P$. The hypothesis is used once, to show that no two distinct elements of $P$ are conjugate in $G$, so that the focal subgroup is trivial.

$P$ is abelian (equivalence after the statement), so the transfer is a homomorphism $V \colon G \to P$.

*No fusion in $P$.* Let $x, y \in P$ with $y$ conjugate to $x$ in $G$. By the fusion lemma ([[grp.extensions.burnside-fusion]]), $y = u x u^{-1}$ with $u \in N_G(P)$, and $u$ commutes with $x$ because $P \le Z(N_G(P))$. So $y = x$, and every generator $x^{-1}y$ of $\mathrm{Foc}_G(P)$ is $e$. Hence $\mathrm{Foc}_G(P) = \lbrace e \rbrace$.

*The transfer.* By part 3 of the focal subgroup theorem ([[grp.extensions.focal-subgroup]]), the elements of $P$ killed by $V$ form $\mathrm{Foc}_G(P) = \lbrace e \rbrace$, so $V$ is injective on $P$; by part 4, $V(G) \cong P/\lbrace e \rbrace$, so $V(G) = P$. Part 2 adds that $V(x) = x^n$ for $x \in P$, since $x^n \mathrm{Foc}_G(P) = \lbrace x^n \rbrace$. The kernel $K$ of $V$ is normal of order $|G|/|P| = n$ by the first isomorphism theorem, and it is a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.extensions.focal-subgroup]], [[grp.extensions.burnside-fusion]], [[grp.homs.first-isomorphism]].

*Packaging.* Direct, as a corollary of a general theorem.

**Comparing the two proofs.** By the standard of this library they are one idea in two arrangements: both evaluate the transfer on $P$ along cycles and move each factor back to a power of $x$ by the fusion lemma. The difference is where the hypothesis enters. Proof A uses "$P$ central in its normaliser" inside the computation, at each factor, and gets the formula $V(x) = x^n$ at once. Proof B first proves something true of *every* Sylow subgroup, that $P \cap G'$ is generated by fusion ([[grp.extensions.focal-subgroup]]), and uses the hypothesis only to see that there is no fusion. Proof B is the one that generalises: when $P$ is abelian but not central in its normaliser, the focal subgroup is generated by the elements $x^{-1} u x u^{-1}$ with $u \in N_G(P)$, and how much of $P$ survives in $G/G'$ is decided inside $N_G(P)$ (Exercise 16). Proof A is shorter, and it computes $V$ on $P$ directly as the power map $x \mapsto x^n$; Proof B reaches the same formula only afterwards, through part 2 of the focal subgroup theorem. In both, the complement is the kernel of the homomorphism $V$ on all of $G$, which agrees with that power map on $P$ but need not agree with it elsewhere: in $S_3$ at $p = 2$, with $n = 3$, $V((1\,3)) = (1\,2)$ while $(1\,3)^3 = (1\,3)$ is not even in $P = \langle (1\,2) \rangle$. Lesson [[lesson.grp.extensions.transfer]], Exercise 14, is the case $P \le Z(G)$, where $V$ is the power map on all of $G$ by part 2 of [[grp.extensions.transfer-into-central-subgroup]] (whose proof still evaluates $V$ along cycles) and no fusion argument is needed.

<!-- unit: kind=proof id=grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group of=grp.extensions.cyclic-sylow-smallest-prime check=attacked -->
**Proof A of the theorem on cyclic Sylow subgroups: no room in the automorphism group.**

*Idea.* $N_G(P)/C_G(P)$ acts faithfully on the cyclic group $P$, so its order divides $|\mathrm{Aut}(P)| = p^{a-1}(p-1)$; it is also prime to $p$, so it divides $p - 1$. Its prime factors divide $|G|$, so are at least $p$, and none of them can divide $p - 1$. So the quotient is trivial and Burnside's theorem applies.

Since $p$ divides $|G|$, $P = \langle x \rangle$ is cyclic of order $p^a$ with $a \ge 1$. Write $N = N_G(P)$ and $C = C_G(P)$. $P$ is abelian, so $P \le C \le N$.

*$[N:C]$ divides $p - 1$.* Conjugation gives a homomorphism $N \to \mathrm{Aut}(P)$ with kernel $C$, so $N/C$ embeds in $\mathrm{Aut}(P)$ ([[grp.homs.n-over-c]]) as a subgroup, and by Lagrange's theorem ([[grp.cosets.lagrange]]) $[N:C] = |N/C|$ divides $|\mathrm{Aut}(P)| = p^{a-1}(p-1)$ ([[grp.homs.aut-of-cyclic]]). Also $[N : P] = [N : C][C : P]$ and $[G : P] = [G : N][N : P]$ ([[grp.cosets.index-multiplicative]]), so $[N:C]$ divides $[G:P] = n$, which is prime to $p$. A divisor of $p^{a-1}(p-1)$ that is prime to $p$ divides $p - 1$.

*$[N:C] = 1$.* Suppose $[N : C] > 1$ and let $q$ be a prime dividing it. Then $q$ divides $|N|$, which divides $|G|$ by Lagrange's theorem, so $q \ge p$ because $p$ is the smallest prime dividing $|G|$. But $q$ divides $p - 1$, so $q \le p - 1$. This is impossible, so $N = C$.

So $N_G(P) = C_G(P)$, which is the first conclusion and also the hypothesis of Burnside's theorem ([[grp.extensions.burnside-normal-complement]]); that theorem gives a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]], [[grp.extensions.burnside-normal-complement]].

*Packaging.* Direct, with one step by contradiction.

<!-- unit: kind=proof id=grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation of=grp.extensions.cyclic-sylow-smallest-prime check=attacked,script -->
**Proof B, for $p = 2$: the sign of the regular representation.**

*Idea.* Let a generator $x$ of a cyclic Sylow $2$-subgroup act on $G$ by left multiplication. It moves the points in cycles of even length $2^a$, and there is an odd number of them, so it is an odd permutation. The sign then gives a normal subgroup of index $2$, and induction on $a$ gives the normal $2$-complement $K$. Finally, the commutator of an element of $N_G(P)$ with an element of $P$ lies in both $P$ and $K$, so it is trivial, which gives $N_G(P) = C_G(P)$. No transfer is used.

We prove by induction on $a \ge 0$: *if the Sylow $2$-subgroups of $G$ are cyclic of order $2^a$, then the elements of odd order of $G$ form a normal subgroup of index $2^a$.* By the proposition in the definition, this subgroup is the normal $2$-complement. (For $p = 2$ the smallest-prime hypothesis holds whenever $|G|$ is even.)

*Start.* If $a = 0$, $|G|$ is odd, every element has odd order, and the set is $G$, of index $1$.

*Step.* Let $a \ge 1$, $|G| = 2^a m$ with $m$ odd, and $P = \langle x \rangle$ a Sylow $2$-subgroup, so $x$ has order $2^a$. Let $\lambda \colon G \to \mathrm{Sym}(G)$, $\lambda_g(h) = gh$, be the left regular representation, an injective homomorphism ([[grp.permutations.cayley]]).

The cycle of $\lambda_x$ through a point $h$ is $\lbrace x^k h : k \in \mathbb{Z} \rbrace = Ph$, a right coset of $P$, and $x^k h = h$ exactly when $x^k = e$; so this cycle has length $2^a$. The right cosets of $P$ partition $G$ into $m$ sets. So $\lambda_x$ is a product of $m$ disjoint cycles, each of even length $2^a$. A cycle of length $\ell$ is a product of $\ell - 1$ transpositions, so a cycle of even length is odd, and the sign of $\lambda_x$ is $(-1)^m = -1$ ([[grp.permutations.sign]]).

So $\varepsilon = \mathrm{sign} \circ \lambda \colon G \to \lbrace 1, -1 \rbrace$ is a homomorphism onto a group of order $2$, and $G_1 = \ker \varepsilon$ is normal of index $2$, with $|G_1| = 2^{a-1} m$.

*The Sylow $2$-subgroups of $G_1$.* $P \cap G_1$ is a Sylow $2$-subgroup of $G_1$ ([[grp.sylow.sylow-of-normal-subgroup]]), so it has order $2^{a-1}$; it is a subgroup of the cyclic group $P$, so it is cyclic ([[grp.foundations.subgroups-of-cyclic]]). Every Sylow $2$-subgroup of $G_1$ is conjugate to it in $G_1$ ([[grp.sylow.conjugacy]]), hence also cyclic of order $2^{a-1}$.

*Induction.* By the induction hypothesis, the elements of odd order of $G_1$ form a normal subgroup $K$ of $G_1$ of index $2^{a-1}$, so $|K| = m$. Every element $g$ of odd order of $G$ lies in $G_1$: $\varepsilon(g)$ has order dividing the odd number $|g|$ and dividing $2$, so $\varepsilon(g) = 1$. So $K$ is the set of all elements of odd order of $G$. Conjugation by any element of $G$ preserves orders, so it maps this set onto itself; $K$ is therefore a normal subgroup of $G$, of index $2^a m / m = 2^a$. This ends the induction, and gives the second conclusion of the theorem for $p = 2$.

*$N_G(P) = C_G(P)$.* Let $K$ be the normal $2$-complement just found and $P$ a Sylow $2$-subgroup. By part 1 of the proposition in [[grp.extensions.normal-p-complement]], $K \cap P = \lbrace e \rbrace$ and $G/K \cong P$, which is cyclic and so abelian. Let $u \in N_G(P)$, $x \in P$, and $c = u x u^{-1} x^{-1}$. First, $c \in P$, because $u x u^{-1} \in P$ as $u$ normalises $P$. Second, $c \in K$, because its image $(uK)(xK)(uK)^{-1}(xK)^{-1}$ in the abelian group $G/K$ is $K$. So $c \in K \cap P = \lbrace e \rbrace$, that is, $u$ commutes with $x$. Hence $N_G(P) \le C_G(P)$, and $C_G(P) \le N_G(P)$ always holds. This is the first conclusion of the theorem, for $p = 2$. $\blacksquare$

So Proof B proves the whole theorem for $p = 2$; for odd $p$ the theorem is proved only by Proof A.

*Uses.* [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.sylow.sylow-of-normal-subgroup]], [[grp.sylow.conjugacy]], [[grp.foundations.subgroups-of-cyclic]], [[grp.extensions.normal-p-complement]].

*Packaging.* Induction on $a$, the exponent of $2$ in $|G|$, for the complement; then a direct argument for $N_G(P) = C_G(P)$.

**Comparing the two proofs.** The ideas differ. Proof A works for every prime and is two lines once Burnside's theorem is known; all its weight is in the transfer. Proof B uses no transfer and no fusion, only that the sign is a homomorphism on any symmetric group; but nothing like the sign exists for odd primes: the abelianisation of $S_N$ has order $2$ for $N \ge 2$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]), so every homomorphism from $S_N$ to an abelian group factors through the sign, and none maps onto a group of order $3$. So Proof B cannot be run for $p = 3$. Proof B also finds the complement as the last of a chain of subgroups each of index $2$ in the one before, which Proof A does not show. The case $a = 1$ of Proof B is the parity argument planned for [[grp.sylow.twice-odd-order]]; Exercise 17 of [[lesson.grp.extensions.transfer]] reaches the same chain by composing the transfer with $P \to P/P^2$.

<!-- unit: kind=proof id=grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2 of=grp.extensions.simple-group-order-restriction check=attacked -->
**Proof of the restriction on the order of a simple group: the normaliser inside $GL_2(\mathbb{F}_p)$.**

*Idea.* A simple group has no normal $p$-complement. So its Sylow $p$-subgroup for the smallest prime is not cyclic, and if it has order $p^2$ its normaliser must induce on it an automorphism other than the identity, of order prime to $p$, inside $GL_2(\mathbb{F}_p)$. The only prime that can supply such an automorphism is $p + 1$, which forces $p = 2$ and brings in the prime $3$.

Let $|P| = p^a$ with $a \ge 1$ (as $p$ divides $|G|$), and $N = N_G(P)$, $C = C_G(P)$.

*Step 1: $G$ has no normal $p$-complement.* Suppose $K$ were one. $K$ is normal and $G$ is simple, so $K = \lbrace e \rbrace$ or $K = G$. $K = G$ is impossible because $p$ divides $|G|$ but not $|K|$. If $K = \lbrace e \rbrace$, then $G \cong G/K$ is a $p$-group. A non-trivial $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]), which is normal, so $Z(G) = G$ and $G$ is abelian, contrary to hypothesis.

*Step 2: $a \ge 2$.* If $P$ were cyclic, [[grp.extensions.cyclic-sylow-smallest-prime]] would give a normal $p$-complement, contrary to Step 1. A group of order $p$ is cyclic, so $a \ge 2$.

*Step 3: the case $a = 2$.* If $a \ge 3$ there is nothing to prove, so let $a = 2$. A group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), and $P$ is not cyclic, so every non-identity element of $P$ has order $p$ (by Lagrange's theorem, [[grp.cosets.lagrange]], its order is $p$ or $p^2$, and $p^2$ would make $P$ cyclic); thus $P \cong C_p \times C_p$, and $\mathrm{Aut}(P) \cong GL_2(\mathbb{F}_p)$, of order

$$(p^2 - 1)(p^2 - p) = p\,(p-1)^2\,(p+1)$$

([[grp.products.aut-of-elementary-abelian]]). Since $P$ is abelian, $P \le C$. If $N = C$, Burnside's theorem ([[grp.extensions.burnside-normal-complement]]) would give a normal $p$-complement, contrary to Step 1. So $[N : C] > 1$; let $q$ be a prime dividing it.

$N/C$ embeds in $\mathrm{Aut}(P)$ ([[grp.homs.n-over-c]]), so $q$ divides $p(p-1)^2(p+1)$. As $P \le C$, $[N:C]$ divides $[N:P]$, which divides $[G:P]$ ([[grp.cosets.index-multiplicative]]) and so is prime to $p$; hence $q \ne p$, and $q$ divides $(p-1)^2 (p+1)$, so $q$ divides $p - 1$ or $p + 1$. Also $q$ divides $|G|$ and $q \ne p$, so $q > p$ because $p$ is the smallest prime dividing $|G|$. Then $q$ does not divide $p - 1$, which is a positive integer smaller than $q$. So $q$ divides $p + 1$, and as $q > p$ this gives $q = p + 1$. Of the two consecutive integers $p$ and $p + 1$, one is even; both are prime, so the even one is $2$, and since $p \ge 2$ we get $p = 2$ and $q = 3$.

So $p = 2$, and both $4 = |P|$ and $3 = q$ divide $|G|$; hence $12$ divides $|G|$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.pgroups.order-p-squared]], [[grp.products.aut-of-elementary-abelian]], [[grp.homs.n-over-c]], [[grp.cosets.index-multiplicative]], [[grp.cosets.lagrange]], [[grp.extensions.cyclic-sylow-smallest-prime]], [[grp.extensions.burnside-normal-complement]].

*Packaging.* Contradiction in Step 1, then a case split on $a$; the case $a = 2$ is direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-transfer-in-a4-at-3 check=attacked,script -->
**Example (the transfer of $A_4$ into a Sylow $3$-subgroup).** Let $G = A_4$, $p = 3$, $x = (1\,2\,3)$ and $P = \langle x \rangle$, so $n = [G:P] = 4$. By the pair, $N_G(P) = P$, which is abelian, so Burnside's theorem applies and predicts $V(x) = x^4 = x$.

The four elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ of $V_4$ form a left transversal of $P$: two of them, $t$ and $t'$, lie in the same left coset exactly when $t'^{-1} t \in P \cap V_4 = \lbrace e \rbrace$, and there are four cosets. The element $x$ fixes the coset $P$ (since $x \cdot e = e \cdot x$) and, having order $3$, permutes the other three cosets; it fixes none of them, because $t^{-1} x t$ is a $3$-cycle fixing $t^{-1}(4) \ne 4$ for $t \ne e$ in $V_4$, so it is not in $P$. So $x$ has one fixed coset and one cycle of length $3$. The cycle formula ([[grp.extensions.transfer-cycle-formula]]) gives the factor $e^{-1} x\, e = x$ for the fixed coset and $t^{-1} x^3 t = e$ for the $3$-cycle, so $V(x) = x$, as predicted.

The kernel of $V$ is exactly $V_4$: $V$ maps onto the group $P$ of order $3$, so its kernel has order $4$, and $V_4$ is the only subgroup of $A_4$ of order $4$, being its normal Sylow $2$-subgroup. This is the normal $3$-complement of the pair, now found as a kernel.

<!-- unit: kind=example id=grp.extensions.eg-two-simple-groups-against-the-bound check=attacked,script -->
**Example (two simple groups and the restriction on their orders).** In $A_5$, of order $60 = 2^2 \cdot 3 \cdot 5$, the smallest prime is $p = 2$ and a Sylow $2$-subgroup is $P = V_4$, the double transpositions of $\lbrace 1, 2, 3, 4 \rbrace$ with $e$. Here $a = 2$, and the proof of [[grp.extensions.simple-group-order-restriction]] runs through its last case: $N_{A_5}(P)$ is the copy of $A_4$ fixing $5$, of order $12$, while $C_{A_5}(P) = P$; so $[N : C] = 3 = p + 1$, the prime $q$ of the proof. Conjugation by $(1\,2\,3)$ permutes the three involutions of $P$ cyclically, an automorphism of order $3$ inside $GL_2(\mathbb{F}_2)$, which has order $6$. The bound is met through $12$, not through $8$, which does not divide $60$.

The subgroup $G_{168}$ of $S_7$ generated by $(1\,2\,3\,4\,5\,6\,7)$ and $(1\,2)(3\,6)$ has order $168 = 2^3 \cdot 3 \cdot 7$ and is simple; its Sylow $2$-subgroups have order $8$ and are not abelian. Here $a = 3$, and the proof stops at Step 2. (It is a copy of $GL_3(\mathbb{F}_2)$, [[grp.sylow.eg-gl3-f2]]; that isomorphism is not checked here.) Neither group has a normal $p$-complement for any prime $p$ dividing its order, as Step 1 of the proof requires.

<!-- unit: kind=false-statement id=grp.extensions.false-abelian-sylow-suffices check=attacked,script -->
**False: "if a Sylow $p$-subgroup of $G$ is abelian, then $G$ has a normal $p$-complement."**

*Why it is tempting.* When $P$ is abelian the transfer is a homomorphism $G \to P$ with nothing lost to $P'$, and it looks as if it ought to map $P$ onto itself.

*Witness.* $G = S_3$ and $p = 3$. Here $P = A_3$ is abelian (cyclic of order $3$). A normal $3$-complement would be a normal subgroup of order $2$; but $S_3$ has three Sylow $2$-subgroups, so none of them is normal. Order $6$ is the least: a group of order $1$, $2$, $3$ or $5$ is cyclic, a group of order $4$ is abelian ([[grp.pgroups.order-p-squared]]), and in an abelian group every Sylow subgroup is central in its normaliser, the whole group, so Burnside's theorem gives a normal $p$-complement.

*Where the argument fails.* In Proof A, the factor $y_j = x_j^{-1} x^{n_j} x_j$ is conjugate to $x^{n_j}$ by an element of $N_G(P)$, but that element need not commute with it. Here $P$ is normal, $N_G(P) = S_3$, and $(1\,2)$ inverts $(1\,2\,3)$. With $x = (1\,2\,3)$ and transversal $e$, $(1\,2)$, both cosets of $P$ are fixed and the factors are $x$ and $(1\,2)\, x\, (1\,2) = x^{-1}$, so $V(x) = e$, not $x^2$: the transfer is trivial. This is also the witness that "smallest" cannot be dropped from [[grp.extensions.cyclic-sylow-smallest-prime]]: $P$ is cyclic, but $3$ is not the smallest prime dividing $6$.

<!-- unit: kind=false-statement id=grp.extensions.false-smallest-prime-abelian-sylow check=attacked,script -->
**False: "if $p$ is the smallest prime dividing $|G|$ and the Sylow $p$-subgroups are abelian, then $G$ has a normal $p$-complement."**

*Why it is tempting.* The proof for cyclic Sylow subgroups seems to use only that $P$ is abelian, to get $P \le C_G(P)$, and that $p$ is smallest.

*Witness.* $G = A_4$ and $p = 2$, the smallest prime dividing $12$. The Sylow $2$-subgroup $V_4$ is abelian. A normal $2$-complement would be a normal subgroup of order $3$, but $A_4$ has four Sylow $3$-subgroups. Order $12$ is the least: by [[grp.extensions.cyclic-sylow-smallest-prime]], $P$ must be abelian and not cyclic, so $|P| \ge p^2$, and $G$ must not be a $p$-group; for $p = 2$ this gives $|G| = 2^a m$ with $a \ge 2$, $m$ odd and $m \ge 3$, so $|G| \ge 4 \cdot 3 = 12$; for odd $p$ it gives $|G| \ge p^2 q$ with $q > p$ a prime, at least $9 \cdot 5 = 45$.

*Where the argument fails.* At the step "$[N:C]$ divides $p - 1$", which used $|\mathrm{Aut}(P)| = p^{a-1}(p-1)$, true only for cyclic $P$. Here $\mathrm{Aut}(V_4) \cong GL_2(\mathbb{F}_2)$ has order $6$, and $N_G(V_4)/C_G(V_4) = A_4/V_4$ has order $3$, a prime larger than $p$.

<!-- unit: kind=false-statement id=grp.extensions.false-self-normalising-sylow-suffices check=attacked,script -->
**False: "if $N_G(P) = P$, then $G$ has a normal $p$-complement."**

*Why it is tempting.* In both cases of the pair $N_G(P) = P$, and a normaliser that adds nothing to $P$ seems to leave no room for fusion.

*Witness.* $G = S_4$ and $p = 2$, with $P = \langle (1\,2\,3\,4), (2\,4) \rangle$, a dihedral group of order $8$. There are three Sylow $2$-subgroups, so $N_G(P)$ has index $3$ and equals $P$. A normal $2$-complement would be a normal subgroup of order $3$, but $S_4$ has four Sylow $3$-subgroups. Order $24$ is the least. If $N_G(P) = P$ with $P$ abelian, then $P$ is central in its normaliser and Burnside's theorem applies; so $P$ is not abelian, and $|P| \ge p^3$ ([[grp.pgroups.order-p-squared]]). And $P$ is not normal, since otherwise $G = N_G(P) = P$ is a $p$-group, which has the normal $p$-complement $\lbrace e \rbrace$. So the number of Sylow $p$-subgroups, $[G : P]$, is greater than $1$ and congruent to $1$ modulo $p$ ([[grp.sylow.counting]]), hence at least $p + 1$. For $p = 2$ this gives $|G| \ge 8 \cdot 3 = 24$; for odd $p$, $|G| \ge 27 \cdot 4 = 108$.

*Where the argument fails.* $N_G(P) = P$ does not make $P$ central in its normaliser unless $P$ is abelian: $(2\,4)$ does not commute with $(1\,2\,3\,4)$. And the fusion lemma, which needs $P$ abelian, fails here too (Exercise 10).

<!-- unit: kind=false-statement id=grp.extensions.false-fusion-in-the-centraliser check=attacked,script -->
**False: "if $P$ is an abelian Sylow $p$-subgroup, two elements of $P$ that are conjugate in $G$ are conjugate in $C_G(P)$."**

*Why it is tempting.* In Burnside's theorem the conjugating element supplied by the fusion lemma ends up commuting with $P$.

*Witness.* $G = A_4$, $p = 2$, $P = V_4$. The three involutions of $V_4$ are conjugate in $A_4$: conjugation by $(1\,2\,3)$ sends $(1\,2)(3\,4)$ to $(1\,4)(2\,3)$, and conjugation by $(1\,3\,2)$ sends it to $(1\,3)(2\,4)$. But $C_{A_4}(V_4) = V_4$, which is abelian, so conjugation by its elements fixes every element of $V_4$, and no two distinct involutions are conjugate in it.

*Where the argument fails.* The proof of the fusion lemma corrects $g$ by an element $c$ of $C_G(y)$, which commutes with $y$ but need not commute with the rest of $P$; the result $u = cg$ normalises $P$ without centralising it. That $u$ can be taken in $C_G(P)$ is exactly the extra hypothesis of Burnside's theorem.

<!-- unit: kind=false-statement id=grp.extensions.false-subgroup-not-sylow check=attacked,script -->
**False: "if a $p$-subgroup $Q$ of $G$ lies in the centre of $N_G(Q)$, then $G$ has a normal subgroup $K$ with $K \cap Q = \lbrace e \rbrace$ and $KQ = G$."**

*Why it is tempting.* The hypothesis of Burnside's theorem looks like a property of the subgroup and its normaliser alone, and does not seem to care whether $Q$ is a Sylow subgroup.

*Witness.* $G = C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition modulo $4$, $p = 2$, $Q = \lbrace 0, 2 \rbrace$. $G$ is abelian, so $Q$ is central in $N_G(Q) = G$. A subgroup $K$ with $K \cap Q = \lbrace 0 \rbrace$ and $K + Q = G$ would have order $2$ by the product formula, but $Q$ is the only subgroup of order $2$ of $C_4$. Order $4$ is the least: in a group of order $1$, $2$ or $3$, a $p$-subgroup is trivial or a Sylow subgroup.

*Where the argument fails.* The transfer into the central subgroup $Q$ of index $2$ is $g \mapsto g + g$ ([[grp.extensions.transfer-into-central-subgroup]]), and on $Q$ it sends $2$ to $0$: the power map $x \mapsto x^n$ is a bijection of $Q$ only when $n = [G:Q]$ is prime to $p$, and here $n = 2 = p$. For a Sylow subgroup, $n$ is always prime to $p$.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** There are five groups of order $12$: $C_{12}$, $C_2 \times C_6$, $A_4$, the dihedral group $D_6$ of the hexagon, generated by a rotation $r$ of order $6$ and a reflection $s$, and the group $\mathrm{Dic}_3 = \langle c, d : c^3 = d^4 = e,\ d c d^{-1} = c^{-1} \rangle$, a semidirect product $C_3 \rtimes C_4$. For each of them and for $p = 2$ and $p = 3$, give the order of $N_G(P)$ for a Sylow $p$-subgroup $P$, say whether $P$ lies in the centre of $N_G(P)$, and say whether $G$ has a normal $p$-complement.

<details>
<summary>Solution</summary>

**Answer.**

| Group | $p$ | $P$ | order of $N_G(P)$ | $P$ central in $N_G(P)$ | normal $p$-complement |
|---|---|---|---|---|---|
| $C_{12}$ | $2$ | $C_4$ | $12$ | yes | yes, of order $3$ |
| $C_{12}$ | $3$ | $C_3$ | $12$ | yes | yes, of order $4$ |
| $C_2 \times C_6$ | $2$ | $V_4$ | $12$ | yes | yes, of order $3$ |
| $C_2 \times C_6$ | $3$ | $C_3$ | $12$ | yes | yes, of order $4$ |
| $A_4$ | $2$ | $V_4$ | $12$ | no | no |
| $A_4$ | $3$ | $C_3$ | $3$ | yes | yes, $V_4$ |
| $D_6$ | $2$ | $V_4$ | $4$ | yes | yes, $\langle r^2 \rangle$ |
| $D_6$ | $3$ | $\langle r^2 \rangle$ | $12$ | no | no |
| $\mathrm{Dic}_3$ | $2$ | $\langle d \rangle \cong C_4$ | $4$ | yes | yes, $\langle c \rangle$ |
| $\mathrm{Dic}_3$ | $3$ | $\langle c \rangle$ | $12$ | no | no |

*The abelian groups.* Every subgroup is normal, so $N_G(P) = G$, which is abelian, so $P$ is central in it; Burnside's theorem gives the complement, which is the subgroup of elements of order prime to $p$.

*$A_4$.* This is the pair: at $p = 3$, $N_G(P) = P$ and $V_4$ is the complement; at $p = 2$, $P = V_4$ is normal, $(1\,2\,3)$ moves its involutions, and a complement would be a normal subgroup of order $3$, which does not exist since there are four Sylow $3$-subgroups.

*$D_6$.* The number of Sylow $2$-subgroups divides $3$, so it is $1$ or $3$ ([[grp.sylow.counting]]). A Sylow $2$-subgroup has order $4$ and no element of order $4$ (rotations have order dividing $6$, reflections order $2$), so it is a Klein group, and the product of any two of its three involutions is the third. The product of two distinct reflections is a non-trivial rotation, so a Sylow $2$-subgroup contains at most two of the six reflections. Every reflection lies in some Sylow $2$-subgroup, so at least three are needed; hence there are $3$, $N_G(P)$ has order $12/3 = 4$ and equals $P$, which is abelian of order $4$ (a Klein group such as $\lbrace e, r^3, s, r^3 s \rbrace$), so $P$ is central in $N_G(P)$. The complement is $\langle r^2 \rangle$, the only subgroup of order $3$ (the only elements of order $3$ are $r^2$ and $r^4$), hence normal. At $p = 3$, $P = \langle r^2 \rangle$ is normal, so $N_G(P) = G$, and $s r^2 s^{-1} = r^{-2}$, so $P$ is not central in it. A normal $3$-complement would be a normal Sylow $2$-subgroup, and there are three.

*$\mathrm{Dic}_3$.* At $p = 2$, $P = \langle d \rangle$ is not normal: $c d c^{-1} = c\,(d c^{-1} d^{-1})\, d = c \cdot c \cdot d = c^2 d$, which is not a power of $d$ (if $c^2 d = d^k$ then $c^2 = d^{k-1}$ lies in $\langle c \rangle \cap \langle d \rangle = \lbrace e \rbrace$, as the orders $3$ and $4$ are coprime; but $c^2 \ne e$). So the number of Sylow $2$-subgroups is $3$, $N_G(P) = P$, and $P$, cyclic, is central in it. The complement is $\langle c \rangle$, normal because $d$ conjugates $c$ to $c^{-1}$ and $c$ commutes with itself. At $p = 3$, $P = \langle c \rangle$ is normal, $d$ inverts $c$, so $P$ is not central in $N_G(P) = G$; and there is no normal subgroup of order $4$, as there are three Sylow $2$-subgroups.

In every row, $P$ is abelian, and the last two columns agree. Exercise 2 shows that for abelian $P$ they always do.

**Techniques.** [[tech.narrow-the-sylow-count]], for the number of Sylow $2$-subgroups of $D_6$ and $\mathrm{Dic}_3$.

**Where else.** [[grp.classification.order-12]] finds these five groups; [[grp.sylow.counting]] counts Sylow subgroups in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.02 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 2.** Let $G$ be a finite group with a normal $p$-complement $K$ and an abelian Sylow $p$-subgroup $P$. The following lines, in the right order, prove that $P$ lies in the centre of $N_G(P)$. Two of the lines do not belong. Give the order of the others.

- (a) Since $K$ is normal, $x k^{-1} x^{-1} \in K$, so $c = k \cdot (x k^{-1} x^{-1}) \in K$.
- (b) Since $P$ is abelian, $u$ commutes with every element of $P$, so $c = e$.
- (c) Let $u \in N_G(P)$ and $x \in P$, and put $c = u x u^{-1} x^{-1}$.
- (d) Also $u x u^{-1} \in P$, because $u$ normalises $P$, so $c = (u x u^{-1})\, x^{-1} \in P$; hence $c \in K \cap P$.
- (e) Since $G = KP$, write $u = k w$ with $k \in K$ and $w \in P$.
- (f) Since $|K|$ is prime to $p$, every element of $K$ has order prime to $p$, so $c = e$.
- (g) As $K \cap P = \lbrace e \rbrace$, $c = e$, so $u$ commutes with $x$; as $u$ and $x$ were arbitrary, $P \le Z(N_G(P))$.
- (h) As $P$ is abelian, $w x w^{-1} = x$, so $c = k w x w^{-1} k^{-1} x^{-1} = k x k^{-1} x^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** (c), (e), (h), (a), (d), (g). Lines (b) and (f) do not belong.

*Why this order is forced.* (c) introduces $u$, $x$ and $c$. (e) splits $u$, which needs $u$. (h) uses $w$ from (e) and rewrites $c$. (a) uses the form of $c$ from (h). (d) concludes $c \in K \cap P$ and needs $c \in K$ from (a). (g) needs $c \in K \cap P$ from (d). The facts used along the way are that $G = KP$ and $K \cap P = \lbrace e \rbrace$, from the proposition in [[grp.extensions.normal-p-complement]].

*Why (b) and (f) are wrong.* (b) confuses "$P$ is abelian", a statement about pairs of elements of $P$, with "$N_G(P)$ centralises $P$"; $u$ need not lie in $P$. That confusion is the whole content of Burnside's theorem. (f) is true of $c$ but does not make $c$ trivial: it only says $c$ is a $p'$-element. The point of (d) is that $c$ is also in $P$.

So for abelian $P$, Burnside's theorem has a converse: $G$ has a normal $p$-complement if and only if $P \le Z(N_G(P))$. In line (e), $k = u w^{-1}$ lies in $N_G(P) \cap K$; so $N_G(P) = (N_G(P) \cap K)\, P$, and since its two factors are normal in $N_G(P)$ and meet only in $e$, $N_G(P) = (N_G(P) \cap K) \times P$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]]: $c = [u, x]$ is bracketed once to lie in $K$ and once to lie in $P$. Here only $K$ is normal, and $u$ normalises $P$, which is all that the second bracketing needs.

**Where else.** The same trap gives that two normal subgroups with trivial intersection commute elementwise, used in [[grp.products.internal-direct-product]]; and the converse question is the subject of Exercise 3.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Let $P$ be a Sylow $p$-subgroup of a finite group $G$.

(a) If $G$ has a normal $p$-complement, then $P \le Z(N_G(P))$.
(b) If $P \le Z(N_G(P))$, then every subgroup $H$ of $G$ that contains $P$ has a normal $p$-complement.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) *Witness.* $G = D_4$, the dihedral group of order $8$, and $p = 2$. Then $P = G$, and $\lbrace e \rbrace$ is a normal $2$-complement. But $N_G(P) = D_4$ is not abelian, so $P = D_4$ does not lie in $Z(D_4)$. For a witness with a non-trivial complement, take $D_4 \times C_3$: the normal $2$-complement is $\lbrace e \rbrace \times C_3$, and $P = D_4 \times \lbrace e \rbrace$ is again not abelian, so not central in anything that contains it. By Exercise 2 the statement is true when $P$ is abelian; any counterexample has a non-abelian $P$.

(b) *Proof.* $P \le H \le G$ and $|P|$ is the full power of $p$ dividing $|G|$, hence also the full power dividing $|H|$, which divides $|G|$; so $P$ is a Sylow $p$-subgroup of $H$. Its normaliser in $H$ is $N_H(P) = N_G(P) \cap H \le N_G(P)$, and every element of $N_G(P)$ commutes with every element of $P$; so $P \le Z(N_H(P))$. Burnside's theorem applied to $H$ gives a normal $p$-complement of $H$. $\blacksquare$

**Techniques.** [[tech.ask-for-the-converse]] for (a), whose smallest witness is a $p$-group; [[tech.follow-a-sylow-into-subgroup-or-quotient]] for (b).

**Where else.** The converse of Burnside's theorem for abelian $P$ is Exercise 2. Passing a Sylow hypothesis down to a subgroup is the content of [[grp.sylow.sylow-of-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** In $S_4$, let $P = \langle (1\,2\,3\,4), (2\,4) \rangle$, a Sylow $2$-subgroup, and $Q = \langle (1\,2\,3) \rangle$, a Sylow $3$-subgroup. Compute $\mathrm{Foc}_{S_4}(P)$ and $\mathrm{Foc}_{S_4}(Q)$ from the definition, compare each with the intersection of the Sylow subgroup with $S_4' = A_4$, and find the order of the image of the transfer from $S_4$ to $P/P'$ and to $Q$.

<details>
<summary>Solution</summary>

**Answer.** $\mathrm{Foc}(P) = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace = P \cap A_4$, and the transfer to $P/P'$ has image of order $2$. $\mathrm{Foc}(Q) = Q = Q \cap A_4$, and the transfer to $Q$ is trivial.

*$P$.* Its eight elements are $e$; the $4$-cycles $(1\,2\,3\,4)$ and $(1\,4\,3\,2)$; the double transpositions $(1\,3)(2\,4)$, $(1\,2)(3\,4)$, $(1\,4)(2\,3)$; and the transpositions $(2\,4)$, $(1\,3)$. Two elements of $S_4$ are conjugate exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so the pairs $x, y \in P$ conjugate in $S_4$ are the pairs within each of these four sets. The quotients $x^{-1} y$ are: $e$; $(1\,2\,3\,4)^{-1}(1\,4\,3\,2) = (1\,3)(2\,4)$ and its inverse; products of two double transpositions, which run over the three double transpositions; and $(2\,4)(1\,3) = (1\,3)(2\,4)$. So the generators are $e$ and the three double transpositions, which together with $e$ form the Klein group $V$ above. $P \cap A_4$ is the set of even elements of $P$, which is also $V$, in agreement with the focal subgroup theorem.

$P' = \langle (1\,3)(2\,4) \rangle$, the centre of the dihedral group $P$, so $P/P'$ has order $4$, and by part 4 of [[grp.extensions.focal-subgroup]] the image of the transfer is isomorphic to $P/V$, of order $2$.

*$Q$.* Its elements are $e$, $(1\,2\,3)$ and $(1\,3\,2)$, and the two $3$-cycles are conjugate in $S_4$. So $(1\,2\,3)^{-1}(1\,3\,2) = (1\,2\,3)$ is a generator, and $\mathrm{Foc}(Q) = Q$. Also $Q \le A_4$. The image of the transfer is $Q/\mathrm{Foc}(Q)$, trivial.

**Techniques.** None from the registry. The solution reads off the classes of $S_4$ by cycle type and applies the definition.

**Where else.** The transfer from $S_4$ to $D_4/D_4'$ is computed element by element in [[grp.extensions.eg-transfer-from-s4-to-d4]]. Exercise 14 computes a focal subgroup that is neither trivial nor all of $P$ for an abelian $P$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.05 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 5.** Which of the numbers $30$, $105$, $140$, $200$, $220$, $300$, $1001$ can be shown not to be the order of a non-abelian simple group from the restriction on the orders of simple groups proved in this lesson alone?

<details>
<summary>Solution</summary>

**Answer.** $30$, $105$, $140$, $220$ and $1001$.

Factorise and take the smallest prime $p$: $30 = 2 \cdot 3 \cdot 5$ ($p = 2$; $8 \nmid 30$, $4 \nmid 30$ so $12 \nmid 30$); $105 = 3 \cdot 5 \cdot 7$ ($p = 3$; $27 \nmid 105$, and $p \ne 2$); $140 = 2^2 \cdot 5 \cdot 7$ ($p = 2$; $8 \nmid 140$, $3 \nmid 140$); $220 = 2^2 \cdot 5 \cdot 11$ (same); $1001 = 7 \cdot 11 \cdot 13$ ($p = 7$, $7^3 \nmid 1001$). Each of these fails both alternatives of [[grp.extensions.simple-group-order-restriction]].

$200 = 2^3 \cdot 5^2$ is divisible by $8$, and $300 = 2^2 \cdot 3 \cdot 5^2$ by $12$, so the theorem says nothing about them. Both fall to other arguments: in a group of order $200$ the number of Sylow $5$-subgroups divides $8$ and is $1$ modulo $5$, so it is $1$, and that Sylow subgroup is normal; in a simple group of order $300$ that number would be $6$, and the action on the six Sylow $5$-subgroups would embed the group in $A_6$, of order $360$, which $300$ does not divide.

**Techniques.** None from the registry. The solution applies the theorem directly, one factorisation at a time.

**Where else.** [[grp.sylow.no-simple-below-60]] excludes orders by Sylow counting and actions; [[grp.sylow.simple-embeds-in-alternating]] is the embedding used for $300$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Let $G$ be a group of order $4m$ with $m$ odd.

(a) If the Sylow $2$-subgroups of $G$ are cyclic, then $G$ has a normal subgroup of index $4$.
(b) If the Sylow $2$-subgroups of $G$ are Klein four-groups, then $G$ has a normal subgroup of index $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) $2$ divides $|G|$, so it is the smallest prime dividing $|G|$, and the Sylow $2$-subgroups are cyclic. By [[grp.extensions.cyclic-sylow-smallest-prime]], $G$ has a normal $2$-complement $K$, of order $m$ and index $4$. Examples: $\mathrm{Dic}_3$ of order $12$, with $K = \langle c \rangle$ (Exercise 1), and $C_5 \rtimes C_4$ of order $20$, with $K = C_5$.

(b) *Witness.* $A_4$, of order $4 \cdot 3$, whose Sylow $2$-subgroup is $V_4$. A normal subgroup of index $4$ would have order $3$, and $A_4$ has four Sylow $3$-subgroups, none normal.

**Techniques.** [[tech.use-the-smallest-prime-divisor]] for (a); [[tech.search-the-small-groups-first]] for (b).

**Where else.** Exercise 13 decides exactly when a group with Klein four Sylow $2$-subgroups has a normal $2$-complement. The case $|G| = 2m$ is [[grp.sylow.twice-odd-order]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims that $A_4$ has a normal $2$-complement. Its conclusion is false. Find the one wrong step and say why it is wrong.

1. $P = V_4$ is an abelian Sylow $2$-subgroup of $A_4$, of index $n = 3$.
2. Since $P$ is abelian, the transfer is a homomorphism $V \colon A_4 \to P$.
3. For $x \in P$, the cycle formula gives $V(x) = \prod_j x_j^{-1} x^{n_j} x_j$, with $n_1 + \dots + n_r = 3$.
4. Each factor $x_j^{-1} x^{n_j} x_j$ lies in $P$ and is conjugate in $A_4$ to $x^{n_j} \in P$, so by the fusion lemma it equals $u x^{n_j} u^{-1}$ for some $u \in N_{A_4}(P)$.
5. Since $P$ is abelian, $u$ commutes with $x^{n_j}$, so each factor equals $x^{n_j}$.
6. Hence $V(x) = x^3 = x$ for $x \in P$, since $x^2 = e$; so $V$ maps $A_4$ onto $P$.
7. So $\ker V$ is a normal subgroup of order $12/4 = 3$, a normal $2$-complement.

<details>
<summary>Solution</summary>

**Answer.** Step 5.

$u$ lies in $N_{A_4}(V_4) = A_4$, not in $P$, and "$P$ is abelian" says only that elements *of $P$* commute with one another. Here $u$ can be $(1\,2\,3)$, which does not commute with $(1\,2)(3\,4)$. What step 5 needs is $P \le Z(N_G(P))$, the hypothesis of Burnside's theorem, which fails for $A_4$ at $p = 2$.

The other steps are correct: step 4 is the fusion lemma, which needs only that $P$ is an abelian Sylow subgroup, and step 6 would follow from step 5.

*What the transfer really is.* $P$ is normal, so each $x \in P$ fixes every coset $tP$ ($x t P = t (t^{-1} x t) P = tP$), and with the transversal $e$, $(1\,2\,3)$, $(1\,3\,2)$ the three factors for $x \ne e$ are the three involutions of $V_4$, whose product is $e$. So $V$ is trivial on $P$; in fact $V$ is trivial on all of $A_4$, since $\mathrm{Foc}_{A_4}(V_4) = V_4$.

**Techniques.** None from the registry. The flaw is found by checking which group the conjugating element lives in.

**Where else.** [[grp.extensions.false-fusion-in-the-centraliser]] is the same confusion stated as a false theorem; [[grp.extensions.false-power-map-with-abelian-subgroup]] is the same confusion for a subgroup that is abelian but not central.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** Let $G$ be a group of odd order, divisible by $3$ but not by $9$, and let $P$ be a Sylow $3$-subgroup. Supply the missing step (3).

1. $P$ has order $3$, so it is cyclic and in particular abelian; hence $P \le C_G(P) \le N_G(P)$.
2. Conjugation gives an injective homomorphism from $N_G(P)/C_G(P)$ into $\mathrm{Aut}(P)$, and $\mathrm{Aut}(P)$ has order $2$.
3. (missing)
4. So $N_G(P) = C_G(P)$, that is, $P \le Z(N_G(P))$.
5. Hence $G$ has a normal subgroup of order $|G|/3$.

<details>
<summary>Solution</summary>

**Answer.** (3) By (2) and Lagrange's theorem, $[N_G(P) : C_G(P)]$ divides $|\mathrm{Aut}(P)| = 2$. It also divides $|N_G(P)|$, which divides $|G|$, an odd number. A number dividing both $2$ and an odd number is $1$, so $[N_G(P) : C_G(P)] = 1$.

Step (2) uses [[grp.homs.n-over-c]] and [[grp.homs.aut-of-cyclic]] ($C_3$ has two automorphisms). Step (5) is Burnside's theorem. The whole argument is the case $p = 3$, $a = 1$ of [[grp.extensions.cyclic-sylow-smallest-prime]]: in a group of odd order, $3$ is the smallest prime if it divides the order at all. For example, in the non-abelian group of order $21$ the Sylow $3$-subgroups are self-normalising and the normal $3$-complement is the Sylow $7$-subgroup.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The same squeeze appears in Proof A of [[grp.extensions.cyclic-sylow-smallest-prime]], with $p - 1$ in place of $2$, and in [[grp.sylow.order-pq]], where a group of order $pq$ with $p \nmid q - 1$ is cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Prove that no group of order $396 = 2^2 \cdot 3^2 \cdot 11$ is simple.

<details>
<summary>Solution</summary>

Let $G$ have order $396$ and let $P$ be a Sylow $11$-subgroup, of order $11$. The number $n_{11}$ of Sylow $11$-subgroups divides $36$ and is $1$ modulo $11$ ([[grp.sylow.counting]]); the divisors of $36$ are $1, 2, 3, 4, 6, 9, 12, 18, 36$, and of these only $1$ and $12$ are $1$ modulo $11$.

If $n_{11} = 1$, then $P$ is normal, and it is neither trivial nor all of $G$, so $G$ is not simple.

If $n_{11} = 12$, then $N_G(P)$ has index $12$, so order $33 = 3 \cdot 11$. Since $3$ does not divide $11 - 1 = 10$, every group of order $33$ is cyclic ([[grp.sylow.order-pq]]). So $N_G(P)$ is abelian, and $P$ lies in its centre. By Burnside's theorem ([[grp.extensions.burnside-normal-complement]]), $G$ has a normal $11$-complement, a normal subgroup of order $36$, which is neither trivial nor all of $G$. So $G$ is not simple. $\blacksquare$

The restriction on the orders of simple groups does not settle $396$, since $12$ divides it.

**Techniques.** [[tech.narrow-the-sylow-count]], then Burnside's theorem applied to the normaliser found.

**Where else.** [[grp.sylow.normal-subgroup-toolkit]] collects the Sylow arguments for showing a group is not simple; the move from a small normaliser to a normal complement is used again in Exercise 15 for $A_5$, where it must fail.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.10 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 10.** Find a finite group $G$, a prime $p$, a Sylow $p$-subgroup $P$ of $G$ and two elements of $P$ that are conjugate in $G$ but not in $N_G(P)$, with $|G|$ as small as possible. Prove that no group of smaller order has such a pair.

<details>
<summary>Solution</summary>

**Answer.** The least order is $24$. In $S_4$ with $p = 2$, take $P = \langle (1\,2\,3\,4), (2\,4) \rangle$, $x = (1\,3)(2\,4)$ and $y = (1\,2)(3\,4)$.

*The example.* Both $x$ and $y$ lie in $P$ (Exercise 4 lists its elements), and they are conjugate in $S_4$ because they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). $S_4$ has three Sylow $2$-subgroups, so $N_{S_4}(P)$ has index $3$ and equals $P$. But $x = (1\,2\,3\,4)^2$ commutes with $(1\,2\,3\,4)$ and with $(2\,4)$, hence with all of $P$; so its only conjugate under $P$ is $x$ itself, and $y \ne x$.

*Nothing smaller.* Suppose $G$, $p$, $P$, $x$, $y$ are as required. By the fusion lemma ([[grp.extensions.burnside-fusion]]), $P$ is not abelian, so $|P| \ge p^3$, since groups of order $p$ and $p^2$ are abelian ([[grp.pgroups.order-p-squared]]). $P$ is not normal in $G$, since otherwise $N_G(P) = G$. So the number of Sylow $p$-subgroups is greater than $1$ and $1$ modulo $p$, hence at least $p + 1$, and it divides $[G : P]$ ([[grp.sylow.counting]]). So $|G| \ge p^3 (p + 1)$, and $[G:P]$ is prime to $p$. For $p = 2$, $[G:P]$ is odd and at least $3$, so $|G| \ge 8 \cdot 3 = 24$. For odd $p$, $|G| \ge 27 \cdot 4 = 108$. $\blacksquare$

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same lower bound appears in [[grp.extensions.false-self-normalising-sylow-suffices]]. Exercise 15 of [[lesson.grp.sylow.conjugacy-and-counting]] uses this pair of elements to show that the fusion lemma needs an abelian $P$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $P$ be a Sylow $p$-subgroup of a finite group $G$.

(a) Prove that $Z(G) \cap G' \cap P \le P'$.
(b) Deduce that if the Sylow $2$-subgroups of $G$ are abelian, then no element of order $2$ in $Z(G)$ lies in $G'$.
(c) Show that the word "abelian" cannot be removed from (b).

<details>
<summary>Solution</summary>

(a) Let $n = [G:P]$, prime to $p$, and $V \colon G \to P/P'$ the transfer. Let $z \in Z(G) \cap G' \cap P$. Since $z$ is central in $G$ and lies in $P$, $V(z) = z^n P'$ by part 1 of [[grp.extensions.transfer-into-central-subgroup]], which needs only $z \in Z(G) \cap P$ and not that $P$ is central. (Directly from the cycle formula: each factor $x_j^{-1} z^{n_j} x_j$ equals $z^{n_j}$, because $z$ is central.) Since $V$ is a homomorphism into an abelian group, it is trivial on commutators and hence on $G'$; so $V(z) = P'$, that is, $z^n \in P'$. The order of $z$ is a power of $p$, say $p^k$, and $\gcd(n, p^k) = 1$, so $bn + cp^k = 1$ for some integers $b, c$, and $z = z^{bn + cp^k} = (z^n)^b \in P'$. $\blacksquare$

(b) Let $z \in Z(G) \cap G'$ have order $2$. The subgroup $\lbrace e, z \rbrace$ is a $2$-subgroup, so it lies in some Sylow $2$-subgroup $P$ ([[grp.sylow.sylow-theorems]]). Then $z \in Z(G) \cap G' \cap P \le P'$ by (a), and $P' = \lbrace e \rbrace$ because $P$ is abelian. So $z = e$, a contradiction. $\blacksquare$

(c) Take $G = SL_2(\mathbb{F}_3)$, of order $24$ ([[grp.zoo.sl2-f3]]). Its centre is $\lbrace I, -I \rbrace$, and $-I$ has order $2$. Its Sylow $2$-subgroup $Q$ is a quaternion group of order $8$, normal, and $G' = Q$; so $-I \in Z(G) \cap G'$. This agrees with (a): $Q' = \lbrace I, -I \rbrace$, so $-I \in Q'$. The Sylow $2$-subgroup is not abelian, and the conclusion of (b) fails.

**Techniques.** [[tech.use-the-transfer]], [[tech.bezout-on-exponents]].

**Where else.** The same power map, with $P$ central in all of $G$, gives Exercise 14 of [[lesson.grp.extensions.transfer]]; with a central subgroup of finite index it gives [[grp.extensions.derived-exponent-divides-index]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Prove that a finite group has a normal $p$-complement for every prime $p$ if and only if it is nilpotent.

<details>
<summary>Solution</summary>

We use that a finite group is nilpotent if and only if all its Sylow subgroups are normal, and then it is the direct product of its Sylow subgroups ([[grp.nilpotent.finite-characterisation]]). For a prime $p$ not dividing $|G|$, $G$ itself is the normal $p$-complement, so only the primes $p_1, \dots, p_k$ dividing $|G|$ matter.

*If.* Let $G = P_1 \times \cdots \times P_k$ with $P_i$ the Sylow $p_i$-subgroup. The product $K_i$ of the $P_j$ with $j \ne i$ is normal (a product of normal subgroups), of order $|G|/|P_i|$, prime to $p_i$, with quotient $G/K_i \cong P_i$; so it is a normal $p_i$-complement.

*Only if.* Let $K_i$ be a normal $p_i$-complement for each $i$, fix $i$, let $P$ be a Sylow $p_i$-subgroup, and put $M = \bigcap_{j \ne i} K_j$, a normal subgroup (if $k = 1$, $M = G$ is a $p_1$-group and there is nothing to prove). Every element of $P$ has order a power of $p_i$, so prime to $p_j$ for $j \ne i$, and therefore lies in $K_j$, which is the set of $p_j'$-elements ([[grp.extensions.normal-p-complement]]). So $P \le M$. For $j \ne i$, $|M|$ divides $|K_j|$, which is prime to $p_j$. So no prime other than $p_i$ divides $|M|$, and $M$ is a $p_i$-group containing the Sylow $p_i$-subgroup $P$; hence $M = P$. So $P$ is normal. This holds for every $i$, so $G$ is nilpotent. $\blacksquare$

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** [[grp.nilpotent.finite-characterisation]] is the statement the argument reaches; [[grp.sylow.all-sylow-normal]] treats finite groups all of whose Sylow subgroups are normal.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a finite group whose Sylow $2$-subgroups are Klein four-groups. Prove that exactly one of the following holds:

(i) $G$ has a normal subgroup $K$ of odd order with $G/K \cong V_4$;
(ii) $G$ has no subgroup of index $2$.

Give an example of each.

<details>
<summary>Solution</summary>

*At most one.* If (i) holds, $G/K \cong V_4$ has a subgroup of index $2$, and its preimage in $G$ has index $2$ ([[grp.homs.correspondence]]); so (ii) fails.

*At least one.* Let $P$ be a Sylow $2$-subgroup, $N = N_G(P)$ and $C = C_G(P)$; $P$ is abelian, so $P \le C$. The group $N/C$ embeds in $\mathrm{Aut}(P)$ ([[grp.homs.n-over-c]]), which is $GL_2(\mathbb{F}_2)$, of order $6$ ([[grp.products.aut-of-elementary-abelian]]). Also $[N : C]$ divides $[N : P]$, which divides the odd number $[G : P]$. So $[N:C]$ is $1$ or $3$.

If $[N : C] = 1$, then $P \le Z(N)$, and Burnside's theorem gives a normal $2$-complement $K$, of odd order, with $G/K \cong P \cong V_4$: (i) holds.

If $[N : C] = 3$, choose $u \in N$ whose image in $N/C$ has order $3$, and let $\alpha$ be conjugation by $u$ on $P$, an automorphism of order $3$. It fixes $e$ and permutes the three involutions $a, b, c$ of $P$, where $ab = c$. It fixes none of them: if $\alpha(a) = a$, then either $\alpha(b) = b$, and then $\alpha(c) = \alpha(a)\alpha(b) = c$ and $\alpha$ is the identity; or $\alpha(b) = c$, and then $\alpha(c) = ac = b$, so $\alpha$ has order $2$. Either contradicts order $3$, and the same holds for $b$ and $c$. So $\alpha$ permutes $a, b, c$ in a $3$-cycle; renaming $b$ and $c$ if necessary, $u a u^{-1} = b$ and $u b u^{-1} = c$. Then

$$[a, u] = a\, u a^{-1} u^{-1} = a\, (u a u^{-1})^{-1} = a b^{-1} = ab = c, \qquad [b, u] = b\, c^{-1} = bc = a ,$$

so $a$ and $c$ lie in $G'$, and so does $b = ac$. Hence $P \le G'$. Now let $H$ be a subgroup of index $2$. It is normal and $G/H$ has order $2$, so it is abelian, and $G' \le H$; hence $P \le H$. But $|P| = 4$ is the full power of $2$ in $|G|$, while the largest power of $2$ dividing $|H| = |G|/2$ is $2$. This contradiction shows that (ii) holds.

*Examples.* (i): $D_6$, with $K = \langle r^2 \rangle$ and $D_6/K \cong V_4$ (Exercise 1); also $C_2 \times C_6$. (ii): $A_4$ and $A_5$, whose Sylow $2$-subgroups are Klein groups and which have no subgroup of index $2$; in both, $[N : C] = 3$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.write-generators-as-commutators]].

**Where else.** The same automorphism of order $3$ of $V_4$ is the obstruction in [[grp.extensions.false-smallest-prime-abelian-sylow]] and in the last case of [[grp.extensions.simple-group-order-restriction]]. Writing generators as commutators shows $A_5$ is perfect in [[grp.permutations.a5-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find a finite group $G$ and a prime $p$ such that a Sylow $p$-subgroup $P$ is abelian but does not lie in the centre of $N_G(P)$, and yet $G$ has a normal subgroup of index $p$.

<details>
<summary>Solution</summary>

**Answer.** $G = S_3 \times C_3$ and $p = 3$.

Here $P = A_3 \times C_3$, of order $9$, abelian and normal (its index is $2$), so $N_G(P) = G$. The element $((1\,2), e)$ of $G$ does not commute with $((1\,2\,3), e) \in P$, so $P$ is not central in $N_G(P)$. But $S_3 \times \lbrace e \rbrace$ is a normal subgroup of index $3$, the kernel of the projection onto $C_3$.

So Burnside's hypothesis is not necessary for $G$ to have *some* normal subgroup of index $p$; it is necessary, when $P$ is abelian, for a normal $p$-complement (Exercise 2), and indeed $G$ has none: a normal $3$-complement would be a normal subgroup of order $2$, and $G$ has three Sylow $2$-subgroups. The focal subgroup theorem measures the gap: $\mathrm{Foc}_G(P) = A_3 \times \lbrace e \rbrace$, so the image of the transfer has order $|P/\mathrm{Foc}_G(P)| = 3$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part 4 of [[grp.extensions.focal-subgroup]] gives the order of the image of the transfer used here; Exercise 16 shows that, for abelian $P$, the quotients of order $p$ of $G$ are already visible in $N_G(P)$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G = A_5$.

(a) For $p = 2, 3, 5$, find a Sylow $p$-subgroup $P$, its normaliser and its centraliser.
(b) For each $p$, is $P$ abelian, and does the hypothesis of Burnside's theorem hold? If it fails, how does the normaliser act on $P$?
(c) State and prove a general statement about non-abelian simple groups suggested by (b).
(d) Follow the proof of the restriction on the orders of simple groups for $A_5$: which case occurs, and what is the prime $q$ of that proof?

<details>
<summary>Solution</summary>

(a) *$p = 2$.* $P = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. Its normaliser is the group of even permutations fixing $5$, a copy of $A_4$ of order $12$ (so there are $60/12 = 5$ Sylow $2$-subgroups), and its centraliser is $P$.

*$p = 3$.* $P = \langle (1\,2\,3) \rangle$. Its normaliser has order $6$: the elements $e$, $(1\,2\,3)$, $(1\,3\,2)$, $(1\,2)(4\,5)$, $(1\,3)(4\,5)$, $(2\,3)(4\,5)$ (so there are $10$ Sylow $3$-subgroups). Its centraliser is $P$: $(1\,2)(4\,5)$ conjugates $(1\,2\,3)$ to $(2\,1\,3) = (1\,3\,2)$.

*$p = 5$.* $P = \langle (1\,2\,3\,4\,5) \rangle$. Its normaliser has order $10$ (there are $6$ Sylow $5$-subgroups) and contains $(2\,5)(3\,4)$, which conjugates $(1\,2\,3\,4\,5)$ to its inverse; its centraliser is $P$.

(b) In every case $P$ is abelian: it is $V_4$, $C_3$ and $C_5$ respectively. The hypothesis is the single condition $N_G(P) = C_G(P)$ (equivalently $P \le Z(N_G(P))$), and it fails in every case, since by (a) $[N_G(P) : C_G(P)]$ is $3$, $2$ and $2$. The normaliser acts on $P$ through $N_G(P)/C_G(P)$, a group of prime order, so each element outside $C_G(P)$ acts by an automorphism of order $3$, $2$ and $2$ respectively: for $p = 2$, $(1\,2\,3)$ permutes the three involutions of $V_4$ cyclically, and for $p = 3$ and $p = 5$ the elements outside $P$ invert $P$, as $(1\,2)(4\,5)$ and $(2\,5)(3\,4)$ do in (a). So the consequence "$P$ is abelian" survives, and what fails is that the normaliser moves the elements of $P$.

(c) **Statement.** If $G$ is a non-abelian finite simple group and $p$ divides $|G|$, then no Sylow $p$-subgroup of $G$ lies in the centre of its normaliser. In particular, a Sylow subgroup that is abelian has a normaliser strictly larger than its centraliser.

*Proof.* Otherwise Burnside's theorem gives a normal $p$-complement $K$. As in Step 1 of the proof of [[grp.extensions.simple-group-order-restriction]]: $K \ne G$ because $p$ divides $|G|$ and not $|K|$; and $K = \lbrace e \rbrace$ would make $G$ a $p$-group, whose centre is non-trivial ([[grp.pgroups.centre-nontrivial]]) and so equal to $G$, making $G$ abelian. Both contradict simplicity or non-commutativity. $\blacksquare$

(d) The smallest prime is $p = 2$ and $|P| = 4$, so the proof reaches its last case, $a = 2$. There $N/C = A_4/V_4$ has order $3$, so $q = 3 = p + 1$, and $12$ divides $60$.

A reader might go on to $G_{168}$ of [[grp.extensions.eg-two-simple-groups-against-the-bound]], where the Sylow $2$-subgroup is not abelian and the hypothesis fails differently, or ask which Sylow normalisers are as small as possible in larger alternating groups.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], to read $N_G(P)/C_G(P)$ as automorphisms of $P$.

**Where else.** [[grp.sylow.simple-of-order-60]] identifies every simple group of order $60$ with $A_5$ by its Sylow subgroups; [[grp.sylow.order-60-sylow-numbers]] finds the numbers $5$, $10$, $6$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.burnside-normal-complement.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $P$ be an abelian Sylow $p$-subgroup of a finite group $G$, and $N = N_G(P)$. Prove that $P \cap G' = P \cap N'$, and deduce that $[G : G']$ and $[N : N']$ are divisible by the same power of $p$.

<details>
<summary>Solution</summary>

*$P \cap N' \le P \cap G'$.* Every commutator of elements of $N$ is a commutator of elements of $G$, so $N' \le G'$.

*$P \cap G' \le P \cap N'$.* By the focal subgroup theorem ([[grp.extensions.focal-subgroup]]), $P \cap G' = \mathrm{Foc}_G(P)$, generated by the elements $x^{-1} y$ with $x, y \in P$ conjugate in $G$. For such a pair, the fusion lemma ([[grp.extensions.burnside-fusion]]) gives $u \in N$ with $y = u x u^{-1}$, so

$$x^{-1} y = x^{-1} u x u^{-1} = [x^{-1}, u] \in N' .$$

It also lies in $P$. So every generator of $\mathrm{Foc}_G(P)$ lies in the subgroup $P \cap N'$, and so does $\mathrm{Foc}_G(P) = P \cap G'$. $\blacksquare$

*The indices.* $G/G'$ is a group in which $PG'/G'$ is a Sylow $p$-subgroup ([[grp.sylow.sylow-of-quotient]]), and $PG'/G' \cong P/(P \cap G')$ by the second isomorphism theorem. So the largest power of $p$ dividing $[G : G']$ is $|P|/|P \cap G'|$. $P$ is also a Sylow $p$-subgroup of $N$ (its order is the full power of $p$ in $|G|$, hence in $|N|$), so the same argument in $N$ gives $|P|/|P \cap N'|$ for $[N : N']$. By the first part the two are equal. $\blacksquare$

So, for abelian $P$, whether $G$ has a quotient of order $p$, that is whether $p$ divides $[G:G']$, is decided inside $N_G(P)$. If moreover $P \le Z(N)$, every commutator $[x^{-1}, u]$ above is $e$, so $P \cap G' = \lbrace e \rbrace$; with the focal subgroup theorem this is Proof B of Burnside's theorem. For $A_5$ and $p = 2$: $N = A_4$, $N' = V_4 = P$, and $A_5' = A_5$, so both sides equal $P$.

**Techniques.** [[tech.control-fusion-in-the-normaliser]], to take the conjugating element of each pair in $N$; [[tech.follow-a-sylow-into-subgroup-or-quotient]], for $PG'/G'$; [[tech.use-the-transfer]], through the focal subgroup theorem.

**Where else.** Proof B of [[grp.extensions.burnside-normal-complement]] is the case $\mathrm{Foc}_G(P) = \lbrace e \rbrace$. [[grp.sylow.sylow-of-quotient]] states the fact used for $PG'/G'$; Exercise 14 is an instance where $P \cap G'$ is neither trivial nor all of $P$.

</details>

## Techniques in this lesson

**[[tech.use-the-transfer]]: build a homomorphism to an abelian group from a subgroup of finite index, and compute it along cycles.** Used in the proof of the focal subgroup theorem, in Proofs A and B of Burnside's theorem, and in Exercises 11 and 16. Where else: [[grp.extensions.derived-exponent-divides-index]], [[grp.extensions.central-coprime-is-direct.proof-transfer-into-the-kernel]], [[x.grp.extensions.transfer.17]].

**[[tech.frattini-argument]]: correct an element of $G$ by an element of a subgroup that is transitive on the relevant Sylow subgroups.** Used in the proof of the fusion lemma, where $g$ is corrected by $c \in C_G(y)$ so that $cg$ normalises $P$. Where else: [[grp.sylow.frattini-argument]].

**[[tech.control-fusion-in-the-normaliser]]: conjugate two Sylow subgroups of a centraliser to each other there, so that a conjugating element can be taken in $N_G(P)$.** The particular form of the Frattini move used in this lesson. The move is made in the proof of the fusion lemma; Proofs A and B of Burnside's theorem and Exercise 16 make it by reaching for that lemma, and in Exercise 16 it puts each generator of the focal subgroup inside $N'$. Where else: [[grp.sylow.frattini-argument]], the same correction without a centraliser.

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let the normaliser act on $P$ and read $N_G(P)/C_G(P)$ inside $\mathrm{Aut}(P)$.** Used in Proof A of the theorem on cyclic Sylow subgroups, in the proof of the restriction on the orders of simple groups, and in Exercises 8, 13 and 15. Where else: [[grp.extensions.outer-action]], [[grp.sylow.order-pq]].

**[[tech.use-the-smallest-prime-divisor]]: no prime factor of $|G|$ is smaller than $p$ or divides $p - 1$.** Used in Proof A of the theorem on cyclic Sylow subgroups, in the proof of the restriction on orders (where $q > p$), and in Exercise 6(a). Where else: [[grp.sylow.index-below-p]], [[grp.sylow.order-pq]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]].** Used in the proof of the fusion lemma ($P$ is a Sylow subgroup of $C_G(y)$), in Proof B of the theorem on cyclic Sylow subgroups ($P \cap G_1$ in $G_1$), and in Exercises 3(b) and 16 ($PG'/G'$ in $G/G'$). Where else: [[grp.sylow.sylow-of-normal-subgroup]], [[grp.sylow.sylow-of-quotient]].

**[[tech.act-on-itself-by-translation]], [[tech.track-a-parity-invariant]] and [[tech.induct-on-the-order]].** Together they make Proof B of the theorem on cyclic Sylow subgroups: $G$ acts on itself by left multiplication, the sign of that permutation is a homomorphism onto a group of order $2$, and induction passes to its kernel. Where else: [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.sylow.twice-odd-order]], [[grp.sylow.existence]].

**[[tech.bezout-on-exponents]].** Used in Proof A of Burnside's theorem, to see that $x \mapsto x^n$ is onto $P$, and in Exercise 11, to recover $z$ from $z^n$. Where else: [[grp.extensions.central-coprime-is-direct]], [[grp.extensions.normal-p-complement]] (a $p'$-element has trivial image in a $p$-group, the same coprimality).

**[[tech.show-normal-as-a-kernel]].** The normal $p$-complement is found as the kernel of the transfer in both proofs of Burnside's theorem, and $G_1$ as the kernel of the sign in Proof B of the theorem on cyclic Sylow subgroups. Where else: [[x.grp.extensions.transfer.14]], [[grp.sylow.twice-odd-order]].

**[[tech.recognise-a-product-from-inside]].** In the proposition on normal $p$-complements, $G = K \rtimes P$ from $K$ normal, $K \cap P = \lbrace e \rbrace$ and $KP = G$. Where else: [[grp.products.internal-direct-product]], [[x.grp.extensions.transfer.14]].

**[[tech.narrow-the-sylow-count]].** Exercises 1 and 9. Where else: [[grp.sylow.counting]], [[grp.sylow.normal-subgroup-toolkit]].

**[[tech.search-the-small-groups-first]].** Exercises 6(b), 10 and 14, and the least orders of the false statements. Where else: [[grp.extensions.false-power-map-with-abelian-subgroup]].

**[[tech.ask-for-the-converse]].** Exercise 3(a), with Exercise 2 supplying the extra hypothesis (abelian $P$) under which the converse holds.

**[[tech.trap-a-commutator-in-two-normal-subgroups]].** Exercise 2, with one of the two subgroups only normalised by the element. Where else: [[grp.products.internal-direct-product]].

**[[tech.squeeze-by-coprime-divisibility]].** Exercise 8, where $[N:C]$ divides $2$ and an odd number. The step "$[N:C]$ divides $p - 1$ and has prime factors at least $p$" of Proof A of the theorem on cyclic Sylow subgroups is the same squeeze with primes in place of a coprime pair.

**[[tech.write-generators-as-commutators]].** Exercise 13, where the three involutions of $V_4$ are written as commutators to put $P$ inside $G'$. Where else: [[grp.permutations.a5-simple]].

**[[tech.argue-one-prime-at-a-time]].** Exercise 12. Where else: [[grp.nilpotent.finite-characterisation]], [[grp.sylow.all-sylow-normal]].

Exercises 4, 5 and 7 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the theorems use.** Burnside's theorem rests on the transfer ([[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]]) and on the conjugacy of Sylow subgroups ([[grp.sylow.conjugacy]]), which the fusion lemma applies inside a centraliser. The corollaries add the automorphism groups of cyclic and of elementary abelian groups ([[grp.homs.aut-of-cyclic]], [[grp.products.aut-of-elementary-abelian]]) through [[grp.homs.n-over-c]].
- **What they generalise.** Exercise 14 of [[lesson.grp.extensions.transfer]], where $P \le Z(G)$, is the case of Burnside's theorem with no fusion argument. The theorem on cyclic Sylow subgroups contains [[grp.sylow.twice-odd-order]]: a Sylow $2$-subgroup of order $2$ is cyclic.
- **What they are the same idea as.** [[grp.extensions.central-coprime-is-direct]] also splits off a subgroup of order prime to its index by a transfer that is a power map on that subgroup. There the transfer is a power map on all of $G$, and the subgroup is central in $G$ and need not be a Sylow subgroup. The fusion lemma corrects a conjugating element as the Frattini argument does ([[grp.sylow.frattini-argument]]).
- **What uses them.** The lesson on groups all of whose Sylow subgroups are cyclic applies Burnside's theorem prime by prime to groups all of whose Sylow subgroups are cyclic ([[grp.extensions.cyclic-sylow-in-or-out-of-derived]], [[grp.extensions.all-sylow-cyclic]]). Exercise 9 shows the theorem at work excluding a simple order that Sylow counting alone leaves open.
- **What they are easily confused with.** "$P$ abelian" with "$P$ central in its normaliser"; "$N_G(P) = P$" with "$N_G(P) = C_G(P)$"; a normal $p$-complement with a complement to a normal subgroup (the latter always exists when the normal subgroup has order prime to its index, by the Schur–Zassenhaus theorem [[grp.solvable.schur-zassenhaus]], which [[grp.extensions.schur-zassenhaus-abelian-kernel]] proves for an abelian normal subgroup; the former often does not exist); a normal subgroup of index $p$ with a normal $p$-complement (Exercise 14). Each confusion has a false statement or an exercise above.
- **Beyond this lesson.** The focal subgroup theorem is the start of transfer theory: Exercise 16 is a case of the principle that, for abelian $P$, the normaliser controls the largest abelian $p$-quotient. No connection was looked for outside group theory.

## Check record

Written on 5 December 2026, and attacked twice on the same day (rounds 1 and 2 below). Every unit was examined in round 1 and is marked `attacked`; round 2 re-examined the units changed after round 1 and a few others, listed in its record.

**Script.** `checks/burnside_normal_complement.py` (plain Python, about 15 seconds) builds $S_3$, $A_4$, $S_4$, $A_5$, $D_4$, $D_5$, $D_6$, $C_4$, $C_{12}$, $C_2 \times C_6$, $\mathrm{Dic}_3$, $C_5 \rtimes C_4$, the non-abelian group of order $21$, $SL_2(\mathbb{F}_3)$, $S_3 \times C_3$, $D_4 \times C_3$, $S_3 \times C_2$ and $G_{168}$ as explicit groups, computes Sylow subgroups, normalisers, centralisers, focal subgroups, transfers along left transversals and normal $p$-complements (both as the set of $p'$-elements and, for small groups, by listing all normal subgroups), and asserts every concrete claim of the units marked `script`: the pair; the examples on $A_4$ at $p = 3$ and on $A_5$ and $G_{168}$ (including simplicity, by normal closures of conjugacy classes); the five false statements with their witnesses and the arithmetic behind each "least order"; the parity count of Proof B of the theorem on cyclic Sylow subgroups for five groups; and the answers of Exercises 1, 3, 4, 5, 6, 7, 10, 14 and 15. After round 2 it also asserts, for Exercise 15(b), that every Sylow subgroup of $A_5$ is abelian, the indices $[N_G(P) : C_G(P)] = 3, 2, 2$, that $(1\,2\,3)$ permutes the three involutions of $V_4$ cyclically, and that every element of $N_G(P)$ outside $P$ inverts $P$ for $p = 3, 5$; and, for the comparison of the two proofs of Burnside's theorem, that $V((1\,2\,3)) = e = (1\,2\,3)^3$ in $S_3$. After round 1 it also asserts $N_G(P) = C_G(P)$ for the five groups of Proof B of the theorem on cyclic Sylow subgroups, the transfer of $(1\,3)$ in $S_3$ into $\langle (1\,2) \rangle$ used in the comparison of the two proofs of Burnside's theorem, and, as instances, the two substitutes for the hypothesis named after Burnside's theorem ($S_4$ and $C_6$ at $p = 2$).

It also checks, as instances only, which do not earn the mark `script`: the proposition on normal $p$-complements, the fusion lemma, the focal subgroup theorem (all four parts) and Burnside's theorem on every Sylow subgroup of ten groups; the theorem on cyclic Sylow subgroups on eleven groups; the arithmetic step of the order restriction (a prime $q > p$ dividing $(p-1)^2(p+1)$ forces $p = 2$, $q = 3$) for all primes below $2000$, and $|GL_2(\mathbb{F}_p)|$ for $p = 2, 3, 5$; and the claims of Exercises 2, 8, 9, 11, 12, 13 and 16 on the groups listed. Theorems, proofs (except Proof B of the theorem on cyclic Sylow subgroups) and the exercises whose answer is a proof carry `attacked` without `script`.

**Departures from the plan.** The plan's example-hunt on fusion in $S_4$ became Exercise 10, which asks for the least order and its proof, since the bare witness is already Exercise 15 of [[lesson.grp.sylow.conjugacy-and-counting]]. Two false statements were added ([[grp.extensions.false-fusion-in-the-centraliser]], [[grp.extensions.false-subgroup-not-sylow]]), and Exercises 2, 3, 5, 8, 13, 14 and 16 go beyond the plan's list. The two proofs of Burnside's theorem are recorded as one idea in two arrangements.

### Attack round 1 (5 December 2026)

The attacker read the whole lesson, re-derived every proof by hand and recomputed every concrete claim with sympy. It confirmed the fusion lemma, all four parts of the focal subgroup theorem, both proofs of Burnside's theorem, Proof A on cyclic Sylow subgroups, the order restriction, every example and false statement, and Exercises 1 to 16 wherever it checked them. It raised seven objections: one *gap*, three *unclear* and three *nits*. Six were accepted and fixed; one was rejected with a clarification added. None is open.

1. [[grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation]], *gap*: the theorem has two conclusions, and Proof B proved only the existence of the normal $2$-complement, never $N_G(P) = C_G(P)$. **Fixed.** A closing paragraph now proves $N_G(P) = C_G(P)$ from the complement: for $u \in N_G(P)$ and $x \in P$ the commutator $u x u^{-1} x^{-1}$ lies in $P$, and in $K$ because $G/K \cong P$ is abelian, so it is $e$. The proof now says that it proves the whole theorem for $p = 2$, and that odd $p$ is proved only by Proof A. The script asserts $N_G(P) = C_G(P)$ for its five groups.
2. [[grp.extensions.burnside-normal-complement]], *unclear*: "$P$ is abelian and $N_G(P) = C_G(P)$" is redundant, since $N_G(P) = C_G(P)$ alone forces $P$ abelian, and "each hypothesis is needed" invites a search for a counterexample that cannot exist. **Fixed.** The statement now says the hypothesis is equivalent to $N_G(P) = C_G(P)$ alone, which forces $P$ abelian; the equivalence paragraph proves this; and "each hypothesis is needed" became "neither of two tempting substitutes suffices", noting that "$P$ abelian" is weaker and that "$N_G(P) = P$" is not comparable with the hypothesis ($S_4$ and $C_6$ at $p = 2$, both asserted by the script). The attacker's proposed wording, calling both substitutes "weaker conditions", was not used, because $N_G(P) = P$ is not weaker. Of the four recurrences: Proof A on cyclic Sylow subgroups and step 4 of Exercise 8 now state the single condition; Exercise 15(b) now names the single condition as what fails, with "$P$ abelian" as the consequence that survives. The Connections line contrasting "$N_G(P) = P$" with "$N_G(P) = C_G(P)$" has no redundancy (it names a confusion between two different conditions) and is unchanged.
3. Comparison after [[grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial]], *unclear*: the complement is not the kernel of a power map, since $V$ is $x \mapsto x^n$ only on $P$, and Proof B also yields that formula. **Fixed.** The paragraph now says Proof A computes $V$ on $P$ directly as the power map, Proof B reaches it afterwards through part 2 of the focal subgroup theorem, and the complement is the kernel of $V$, which agrees with the power map only on $P$; the attacker's witness in $S_3$ is quoted and asserted by the script. The same slip in the front-matter `same-idea-as` reason and in the matching Connections line was corrected to "a power map on that subgroup".
4. [[grp.extensions.false-smallest-prime-abelian-sylow]], *nit*: the least-order argument wrote the order as $4m$, but $|P| \ge 4$ only gives $2^a m$ with $a \ge 2$. **Fixed** as proposed; the script's assertion now ranges over $a \ge 2$.
5. [[x.grp.extensions.burnside-normal-complement.11]], *unclear*: the citation of [[grp.extensions.transfer-into-central-subgroup]] seemed to cover only a central subgroup. **Rejected, with a clarification.** Part 1 of that theorem states exactly the case used: for any subgroup $H$ of finite index and $z \in Z(G) \cap H$, $V(z) = z^n H'$. The solution now cites part 1 by number, says that it needs only $z \in Z(G) \cap P$, and adds the one-line derivation from the cycle formula.
6. *Uses* lists, *nit*: missing [[grp.cosets.index-multiplicative]] and [[grp.cosets.lagrange]] in the proof of the order restriction, [[grp.extensions.normal-p-complement]] in Proof B on cyclic Sylow subgroups, and [[grp.cosets.lagrange]] in the proof of the focal subgroup theorem. **Fixed**: all added, with citations at the steps, and the front-matter reasons for those two prerequisites updated.
7. Connections, *nit*: "always exists in the coprime case" goes beyond the abelian-kernel unit cited. **Fixed.** The line now credits the general statement to the Schur–Zassenhaus theorem [[grp.solvable.schur-zassenhaus]] and says that [[grp.extensions.schur-zassenhaus-abelian-kernel]] proves it for an abelian normal subgroup; the front-matter `contrasts-with` reason says "for an abelian kernel".

Also changed after round 1, at the orchestrator's request: the technique of the fusion lemma is now in this cluster's proposals, so the Techniques section names it as [[tech.control-fusion-in-the-normaliser]] in a paragraph of its own and the front matter lists it.

### Attack round 2 (5 December 2026)

**Units examined.** The statement of [[grp.extensions.burnside-normal-complement]] (with its equivalence and substitutes paragraphs); [[grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial]] with the comparison paragraph after it; [[grp.extensions.focal-subgroup.proof-transfer-modulo-fusion]]; [[grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group]]; [[grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation]]; [[grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2]]; [[grp.extensions.false-smallest-prime-abelian-sylow]]; [[x.grp.extensions.burnside-normal-complement.08]], [[x.grp.extensions.burnside-normal-complement.11]] and [[x.grp.extensions.burnside-normal-complement.15]]; the paragraph on [[tech.control-fusion-in-the-normaliser]] in the Techniques section; and this record's account of round 1. Other units were read only for context. All examined units were already marked `attacked` after round 1.

The attacker re-derived every step of these units by hand and recomputed the concrete claims with sympy. It judged round-1 objections 1, 4, 6 and 7 resolved, accepted the rejection of objection 5 (the solution of Exercise 11 now derives the case it needs from the cycle formula), and found objections 2 and 3 resolved except for the points raised again below. It confirmed the focal-subgroup proof, Proof B of Burnside's theorem, Proof A on cyclic Sylow subgroups, the order-restriction proof, Exercise 8 and Exercise 15(a) and (c). It raised six objections: three *unclear* and three *nits*. All six were accepted and fixed; none is open.

1. Comparison after [[grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial]], *unclear*: "agrees with that power map on $P$ but not elsewhere" says too much, since under the hypothesis $V$ can agree with $x \mapsto x^n$ outside $P$ (everywhere when $P \le Z(G)$; at $(1\,2\,3)$ in $S_3$). **Fixed** as proposed: "but need not agree with it elsewhere", keeping the witness $V((1\,3)) = (1\,2) \ne (1\,3)^3$, which the script asserts.
2. The same paragraph, *unclear*: in the case $P \le Z(G)$, "the formula needs neither cycles nor fusion" may be read as saying the power map on all of $G$ comes without the cycle decomposition. **Fixed.** The writer checked [[x.grp.extensions.transfer.14]]: it takes $V(g) = g^n$ from the theorem on central subgroups, whose part 2 is proved with the cycle formula. The sentence now says that $V$ is the power map on all of $G$ by part 2 of [[grp.extensions.transfer-into-central-subgroup]], whose proof still evaluates $V$ along cycles, and that no fusion argument is needed.
3. [[x.grp.extensions.burnside-normal-complement.15]], *unclear*: part (b) still asked "which part of the hypothesis" fails, though the hypothesis is now a single condition. **Fixed.** Part (b) now asks whether $P$ is abelian, whether the hypothesis holds, and, if not, how the normaliser acts on $P$; the solution answers those three questions in turn. Its new concrete claims (each $P$ abelian, the indices $3, 2, 2$, the cyclic permutation of the involutions of $V_4$, inversion for $p = 3, 5$) are asserted by the script.
4. [[grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation]], *nit*: the *Idea* line did not mention the closing commutator argument for $N_G(P) = C_G(P)$. **Fixed**: the Idea now ends with that argument.
5. The paragraph on [[tech.control-fusion-in-the-normaliser]], *nit*: (i) it said Exercise 16 uses the technique, but the Techniques line of Exercise 16 does not list it; (ii) "proposed in this cluster's proposals" is a note on the writing process in learner-facing text. **Fixed.** (i) Exercise 16 does make the move, by reaching for the fusion lemma to take each conjugating element in $N$ (the format allows the habit of reaching for a theorem to be a technique, and this cluster's `proposals.yaml` lists Exercise 16 as an instance), so its Techniques line now names [[tech.control-fusion-in-the-normaliser]]; the paragraph now says the move is made in the proof of the fusion lemma and, by reaching for the lemma, in Proofs A and B of Burnside's theorem and in Exercise 16. (ii) The clause is removed.
6. [[grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group]], *nit*: Lagrange's theorem is used twice without citation. **Fixed**: cited at "$[N:C]$ divides $|\mathrm{Aut}(P)|$" and at "$|N|$ divides $|G|$", added to *Uses*, and added to the front-matter reason for [[grp.cosets.lagrange]].

**Units changed in response to round 2**, which were not attacked again (round 2 was the last): [[grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial]] (its comparison paragraph), [[grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation]] (its Idea line), [[grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group]], [[x.grp.extensions.burnside-normal-complement.15]], [[x.grp.extensions.burnside-normal-complement.16]] (its Techniques line only), the Techniques paragraph on [[tech.control-fusion-in-the-normaliser]], and the front matter (the reason for [[grp.cosets.lagrange]] and `checks.attack`).
