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
    reason: The solution of Exercise 11 uses V(z) = z^n for z in Z(G) cap P; the false statement on a subgroup that is not Sylow uses that the transfer into a central subgroup is the n-th power map.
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
    reason: The proposition in the definition and several solutions bound the order of an element or a subgroup by Lagrange's theorem.
  - id: grp.cosets.product-formula
    reason: The proposition in the definition shows KP = G by counting |KP|.
  - id: grp.cosets.index-multiplicative
    reason: Proof A of the theorem on cyclic Sylow subgroups uses that [N:C] divides [N:P], which divides [G:P].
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
techniques: [tech.use-the-transfer, tech.frattini-argument, tech.act-on-normal-subgroup-by-automorphisms, tech.use-the-smallest-prime-divisor, tech.follow-a-sylow-into-subgroup-or-quotient, tech.act-on-itself-by-translation, tech.track-a-parity-invariant, tech.induct-on-the-order, tech.bezout-on-exponents, tech.show-normal-as-a-kernel, tech.recognise-a-product-from-inside, tech.search-the-small-groups-first, tech.ask-for-the-converse, tech.narrow-the-sylow-count, tech.drop-a-hypothesis]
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
    reason: In both a subgroup of order prime to its index is shown to be a direct or semidirect factor by a transfer that is a power map with exponent prime to its order; Burnside's theorem needs centrality only in the normaliser, at the price of a fusion argument.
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
    reason: Schur-Zassenhaus finds a complement to a normal subgroup of coprime index; Burnside's theorem finds a normal complement to a Sylow subgroup, which need not be normal itself.
checks:
  scripts: [checks/burnside_normal_complement.py]
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# Burnside's normal p-complement theorem

Throughout, $G$ is a finite group, $p$ is a prime, and $P$ is a Sylow $p$-subgroup of $G$, of order $p^a$; we write $n = [G : P]$, which is prime to $p$. An element of $G$ whose order is prime to $p$ is a *$p'$-element*. The transfer is the one of [[grp.extensions.transfer]]: for a left transversal $t_1, \dots, t_n$ of $P$ and $g \in G$, write $g t_i = t_{g(i)} h_i$ with $h_i \in P$; then $V(g) = h_1 \cdots h_n P'$ is a homomorphism $V \colon G \to P/P'$. When $P$ is abelian, $P' = \lbrace e \rbrace$ and $V$ is a homomorphism $G \to P$. Commutators are $[a, b] = a b a^{-1} b^{-1}$ ([[grp.solvable.commutator]]), and permutations compose right to left.

The question of the lesson: when is a Sylow $p$-subgroup $P$ the quotient of $G$ by a normal subgroup, so that $G$ is a semidirect product $K \rtimes P$ with $K$ normal? Lesson [[lesson.grp.extensions.derivations-and-schur-zassenhaus]] finds complements to a *normal* subgroup of coprime index. Here the normal subgroup is the unknown, and the answer is read off the normaliser of $P$.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-s3-at-2-and-a4-at-3 check=script -->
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

<!-- unit: kind=definition id=grp.extensions.normal-p-complement check=none -->
**Definition and proposition (normal $p$-complement).** Let $G$ be a finite group of order $p^a m$ with $p \nmid m$. A *normal $p$-complement* of $G$ is a normal subgroup $K$ of $G$ such that $p$ does not divide $|K|$ and $G/K$ is a $p$-group; equivalently, by Lagrange's theorem, a normal subgroup of order $m$.

Let $K$ be a normal $p$-complement and $P$ any Sylow $p$-subgroup of $G$. Then:

1. $K \cap P = \lbrace e \rbrace$ and $KP = G$, so $G$ is the internal semidirect product $K \rtimes P$, and $G/K \cong P$.
2. $K$ is exactly the set of $p'$-elements of $G$. So $G$ has at most one normal $p$-complement, and every automorphism of $G$ maps it to itself.
3. If $p \nmid |G|$ then $K = G$; if $G$ is a $p$-group then $K = \lbrace e \rbrace$. Both always exist.

So "$G$ has a normal $p$-complement" is the same as "the $p'$-elements of $G$ form a subgroup of order $m$": a property of $G$ and $p$, with no choice involved.

<!-- unit: kind=theorem id=grp.extensions.burnside-fusion check=none -->
**Theorem (Burnside's fusion lemma).** Let $P$ be an abelian Sylow $p$-subgroup of $G$. If $x, y \in P$ and $y = g x g^{-1}$ for some $g \in G$, then $y = u x u^{-1}$ for some $u \in N_G(P)$.

In words: two elements of an abelian Sylow subgroup that are conjugate in $G$ are already conjugate in the normaliser. The hypothesis that $P$ is abelian cannot be dropped (Exercise 10 finds the smallest witness), and the normaliser cannot be replaced by the centraliser ([[grp.extensions.false-fusion-in-the-centraliser]]).

<!-- unit: kind=theorem id=grp.extensions.focal-subgroup check=none -->
**Definition and theorem (the focal subgroup).** Let $P$ be a Sylow $p$-subgroup of $G$, with $n = [G:P]$. The *focal subgroup* of $P$ in $G$ is

$$\mathrm{Foc}_G(P) = \big\langle\, x^{-1} y \;:\; x, y \in P \text{ and } y = g x g^{-1} \text{ for some } g \in G \,\big\rangle .$$

Let $V \colon G \to P/P'$ be the transfer. Then:

1. $P' \le \mathrm{Foc}_G(P) \le P \cap G'$; in particular $\mathrm{Foc}_G(P)$ is normal in $P$ and $P/\mathrm{Foc}_G(P)$ is abelian.
2. For every $x \in P$, the representatives of $V(x)$ lie in $x^n\, \mathrm{Foc}_G(P)$.
3. $\mathrm{Foc}_G(P) = P \cap G' = \lbrace x \in P : V(x) = P' \rbrace$.
4. $V(G) = V(P)$, and $V(G) \cong P / \mathrm{Foc}_G(P)$.

Nothing is assumed about $P$ beyond being a Sylow subgroup. Part 3 says that how much of $P$ survives in the abelianisation of $G$ is decided by which elements of $P$ are conjugate to which, that is, by the *fusion* of $P$ in $G$.

<!-- unit: kind=theorem id=grp.extensions.burnside-normal-complement check=none -->
**Theorem (Burnside's normal $p$-complement theorem).** Let $P$ be a Sylow $p$-subgroup of $G$ that lies in the centre of its normaliser: $P \le Z(N_G(P))$. Equivalently, $P$ is abelian and $N_G(P) = C_G(P)$. Then $G$ has a normal $p$-complement $K$. More precisely, with $n = [G:P]$:

1. the transfer $V \colon G \to P$ satisfies $V(x) = x^n$ for every $x \in P$;
2. $V$ maps $G$ onto $P$, and $K = \ker V$.

*The equivalence.* If $P \le Z(N_G(P))$, then $P$ is abelian, since $P \le N_G(P)$, and every element of $N_G(P)$ commutes with every element of $P$, so $N_G(P) \le C_G(P)$; the reverse inclusion $C_G(P) \le N_G(P)$ always holds. Conversely, if $P$ is abelian and $N_G(P) = C_G(P)$, then $P \le N_G(P)$ and every element of $N_G(P) = C_G(P)$ commutes with $P$, so $P \le Z(N_G(P))$.

Each hypothesis is needed: an abelian $P$ alone does not suffice ([[grp.extensions.false-abelian-sylow-suffices]]), nor does $N_G(P) = P$ alone ([[grp.extensions.false-self-normalising-sylow-suffices]]), and $P$ must be a Sylow subgroup ([[grp.extensions.false-subgroup-not-sylow]]). The converse fails for non-abelian $P$ and holds for abelian $P$ (Exercises 2 and 3).

<!-- unit: kind=theorem id=grp.extensions.cyclic-sylow-smallest-prime check=none -->
**Theorem (cyclic Sylow subgroup for the smallest prime).** Let $p$ be the smallest prime dividing $|G|$, and suppose the Sylow $p$-subgroups of $G$ are cyclic. Then $N_G(P) = C_G(P)$, and $G$ has a normal $p$-complement.

In particular, a finite group whose Sylow $2$-subgroups are cyclic has a normal $2$-complement: if $|G|$ is even then $2$ is the smallest prime dividing it, and if $|G|$ is odd then $G$ itself is the complement. Both hypotheses are needed: "smallest" ([[grp.extensions.false-abelian-sylow-suffices]], where $p = 3$ in $S_3$) and "cyclic" ([[grp.extensions.false-smallest-prime-abelian-sylow]]).

<!-- unit: kind=theorem id=grp.extensions.simple-group-order-restriction check=none -->
**Theorem (a restriction on the order of a simple group).** Let $G$ be a non-abelian finite simple group and $p$ the smallest prime dividing $|G|$. Then $p^3$ divides $|G|$, or $p = 2$ and $12$ divides $|G|$. In particular $|G|$ is divisible by $12$ or by the cube of its smallest prime divisor.

The Feit–Thompson theorem ([[grp.solvable.feit-thompson]]), which is not used here, says that $p = 2$ always; then the theorem reads: $8$ or $12$ divides $|G|$.

## Proofs

<!-- unit: kind=proof id=grp.extensions.normal-p-complement.proof-orders-in-the-quotient of=grp.extensions.normal-p-complement check=none -->
**Proof of the proposition on normal $p$-complements.**

*Idea.* The orders $|K| = m$ and $|P| = p^a$ are coprime, which settles the intersection and the product; and an element of order prime to $p$ has an image of order prime to $p$ in the $p$-group $G/K$, so the image is trivial.

Let $|G| = p^a m$ with $p \nmid m$, let $K$ be a normal $p$-complement and $P$ a Sylow $p$-subgroup. First, $|K| = m$: $|K|$ divides $p^a m$ by Lagrange's theorem ([[grp.cosets.lagrange]]) and is prime to $p$, so it divides $m$; and $|G/K| = p^a m / |K|$ is a power of $p$, so $m$ divides $|K|$. Also $|P| = p^a$ ([[grp.sylow.sylow-theorems]]).

1. $K \cap P$ is a subgroup of both $K$ and $P$, so its order divides $m$ and $p^a$, which are coprime; hence $K \cap P = \lbrace e \rbrace$. By the product formula ([[grp.cosets.product-formula]]), $|KP| = |K||P|/|K \cap P| = mp^a = |G|$, so $KP = G$. A normal subgroup and a subgroup meeting it trivially with product $G$ make $G$ an internal semidirect product ([[grp.products.semidirect-product]]). By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $G/K = PK/K \cong P/(P \cap K) = P$.

2. If $g \in K$, the order of $g$ divides $|K| = m$, so it is prime to $p$. Conversely let $g$ have order $k$ prime to $p$. In $G/K$ we have $(gK)^k = g^k K = K$, so the order of $gK$ divides $k$; it also divides $|G/K| = p^a$ by Lagrange's theorem. Hence it is $1$, and $g \in K$. So $K$ is the set of $p'$-elements. If $K_1$ and $K_2$ are normal $p$-complements, both equal that set, so $K_1 = K_2$. An automorphism of $G$ preserves the order of each element, so it maps the set of $p'$-elements onto itself.

3. If $p \nmid |G|$ then $a = 0$, $m = |G|$ and $K = G$; and $G$ itself is normal of order $m$. If $G$ is a $p$-group then $m = 1$ and $K = \lbrace e \rbrace$, which is normal of order $1$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.products.semidirect-product]], [[grp.homs.second-isomorphism]], [[grp.sylow.sylow-theorems]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.burnside-fusion.proof-two-sylows-in-a-centraliser of=grp.extensions.burnside-fusion check=none -->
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

<!-- unit: kind=proof id=grp.extensions.focal-subgroup.proof-transfer-modulo-fusion of=grp.extensions.focal-subgroup check=none -->
**Proof of the focal subgroup theorem: the transfer modulo fusion.**

*Idea.* The cycle formula writes $V(x)$ as a product of elements $x_j^{-1} x^{n_j} x_j$ of $P$, each conjugate in $G$ to $x^{n_j}$. Modulo the focal subgroup a conjugate counts as the element itself, so $V(x) \equiv x^{n_1 + \dots + n_r} = x^n$, and $n$ is prime to $p$.

Write $F = \mathrm{Foc}_G(P)$.

1. *$F \le P \cap G'$.* Each generator $x^{-1} y$ is a product of two elements of $P$, so lies in $P$. If $y = gxg^{-1}$ then $x^{-1} y = x^{-1} g x g^{-1} = [x^{-1}, g]$, a commutator, so lies in $G'$. Hence every generator lies in the subgroup $P \cap G'$, and so does $F$.

   *$P' \le F$.* For $a, b \in P$, put $x = a^{-1}$ and $y = b a^{-1} b^{-1} = b x b^{-1}$. Both lie in $P$, and $y$ is conjugate to $x$ by $b \in G$. So $x^{-1} y = a\, b a^{-1} b^{-1} = [a, b]$ is one of the generators of $F$. Every commutator of two elements of $P$ is in $F$, hence so is $P'$, the subgroup they generate.

   *$F$ is normal in $P$ with abelian quotient.* For $h \in P$ and $f \in F$, $h f h^{-1} = (h f h^{-1} f^{-1})\, f = [h, f]\, f$, and $[h, f] \in P' \le F$; so $hFh^{-1} \subseteq F$. For $a, b \in P$, the commutator of $aF$ and $bF$ in $P/F$ is $[a,b]F = F$, since $[a, b] \in P' \le F$; so any two elements of $P/F$ commute.

2. Let $x \in P$. By part 1 of [[grp.extensions.transfer]], $x$ permutes the $n$ left cosets of $P$; let its cycles have lengths $n_1, \dots, n_r$, and choose $x_j$ with $x_j P$ in the $j$-th cycle. By [[grp.extensions.transfer-cycle-formula]], $n_1 + \dots + n_r = n$, each $y_j = x_j^{-1} x^{n_j} x_j$ lies in $P$, and $V(x) = y_1 \cdots y_r P'$. Now $y_j$ and $x^{n_j}$ both lie in $P$ and $y_j = g x^{n_j} g^{-1}$ with $g = x_j^{-1}$, so $(x^{n_j})^{-1} y_j \in F$, that is, $y_j F = x^{n_j} F$. Multiplying in $P/F$,

$$y_1 \cdots y_r\, F = x^{n_1} \cdots x^{n_r}\, F = x^n F .$$

   Any representative of $V(x)$ is $y_1 \cdots y_r w$ with $w \in P' \le F$, so it lies in $x^n F$ as well.

3. We show $F \le P \cap G' \le \lbrace x \in P : V(x) = P' \rbrace \le F$. The first inclusion is part 1. For the second: $V$ is a homomorphism into the abelian group $P/P'$, so $V([a,b]) = V(a)V(b)V(a)^{-1}V(b)^{-1}$ is trivial for all $a, b \in G$, and $G'$, generated by commutators, lies in $\ker V$. For the third: if $x \in P$ and $V(x) = P'$, then $e$ is a representative of $V(x)$, so by part 2, $e \in x^n F$, that is, $x^n \in F$. The coset $xF$ in $P/F$ then satisfies $(xF)^n = F$, so its order divides $n$; it also divides $|P/F|$, a power of $p$. As $n$ is prime to $p$, the order is $1$ and $x \in F$.

4. By part 3, the restriction of $V$ to $P$ is a homomorphism with kernel $P \cap \ker V = F$, so $V(P) \cong P/F$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]). Let $\pi \colon V(G) \to V(G)/V(P)$ be the quotient map ($V(G)$ is abelian, so $V(P)$ is normal in it). The kernel of $\pi \circ V$ is a subgroup of $G$ containing $P$, so its index divides $[G : P] = n$ ([[grp.cosets.index-multiplicative]]); and $\pi \circ V$ is onto, so $|V(G)/V(P)|$ equals that index and is prime to $p$. But $V(G)/V(P)$ is a quotient of a subgroup of the $p$-group $P/P'$, so its order is a power of $p$. Hence $V(G) = V(P) \cong P/F$. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]], [[grp.solvable.commutator]], [[grp.solvable.derived-subgroup]], [[grp.homs.first-isomorphism]], [[grp.cosets.index-multiplicative]].

*Packaging.* Three inclusions closed into a cycle, each direct.

<!-- unit: kind=proof id=grp.extensions.burnside-normal-complement.proof-transfer-is-a-power-map-on-p of=grp.extensions.burnside-normal-complement check=none -->
**Proof A of Burnside's theorem: on $P$ the transfer is a power map.**

*Idea.* Compute $V(x)$ for $x \in P$ by the cycle formula. Each factor is an element of $P$ conjugate in $G$ to a power $x^{n_j}$; by the fusion lemma it is conjugate to $x^{n_j}$ by an element of the normaliser, and that element fixes $x^{n_j}$ because $P$ is central in the normaliser. So $V(x) = x^n$, a bijection of $P$ since $n$ is prime to $p$.

By the equivalence after the statement, $P$ is abelian, so $P' = \lbrace e \rbrace$ and the transfer is a homomorphism $V \colon G \to P$ ([[grp.extensions.transfer]]).

*$V(x) = x^n$ for $x \in P$.* By the cycle formula ([[grp.extensions.transfer-cycle-formula]]), $V(x) = y_1 \cdots y_r$ with $y_j = x_j^{-1} x^{n_j} x_j \in P$ and $n_1 + \dots + n_r = n$. The elements $x^{n_j}$ and $y_j$ both lie in $P$ and are conjugate in $G$, by $x_j^{-1}$. By the fusion lemma ([[grp.extensions.burnside-fusion]]), $y_j = u_j x^{n_j} u_j^{-1}$ for some $u_j \in N_G(P)$. Since $P \le Z(N_G(P))$, $u_j$ commutes with $x^{n_j}$, so $y_j = x^{n_j}$. Hence $V(x) = x^{n_1 + \dots + n_r} = x^n$.

*$V$ is onto $P$.* Since $\gcd(n, p^a) = 1$, there are integers $b, c$ with $bn + cp^a = 1$. For $x \in P$, $x^{p^a} = e$ by Lagrange's theorem, so $x = x^{bn + cp^a} = (x^b)^n = V(x^b)$. So every element of $P$ is a value of $V$.

*The kernel.* $K = \ker V$ is normal in $G$, and by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $|K| = |G|/|P| = n$, which is prime to $p$; and $G/K \cong P$ is a $p$-group. So $K$ is a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]], [[grp.extensions.burnside-fusion]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.burnside-normal-complement.proof-focal-subgroup-is-trivial of=grp.extensions.burnside-normal-complement check=none -->
**Proof B of Burnside's theorem: the focal subgroup is trivial.**

*Idea.* The focal subgroup theorem holds for every Sylow subgroup and says that the transfer kills exactly the focal subgroup of $P$. The hypothesis is used once, to show that no two distinct elements of $P$ are conjugate in $G$, so that the focal subgroup is trivial.

$P$ is abelian (equivalence after the statement), so the transfer is a homomorphism $V \colon G \to P$.

*No fusion in $P$.* Let $x, y \in P$ with $y$ conjugate to $x$ in $G$. By the fusion lemma ([[grp.extensions.burnside-fusion]]), $y = u x u^{-1}$ with $u \in N_G(P)$, and $u$ commutes with $x$ because $P \le Z(N_G(P))$. So $y = x$, and every generator $x^{-1}y$ of $\mathrm{Foc}_G(P)$ is $e$. Hence $\mathrm{Foc}_G(P) = \lbrace e \rbrace$.

*The transfer.* By part 3 of the focal subgroup theorem ([[grp.extensions.focal-subgroup]]), the elements of $P$ killed by $V$ form $\mathrm{Foc}_G(P) = \lbrace e \rbrace$, so $V$ is injective on $P$; by part 4, $V(G) \cong P/\lbrace e \rbrace$, so $V(G) = P$. Part 2 adds that $V(x) = x^n$ for $x \in P$, since $x^n \mathrm{Foc}_G(P) = \lbrace x^n \rbrace$. The kernel $K$ of $V$ is normal of order $|G|/|P| = n$ by the first isomorphism theorem, and it is a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.extensions.focal-subgroup]], [[grp.extensions.burnside-fusion]], [[grp.homs.first-isomorphism]].

*Packaging.* Direct, as a corollary of a general theorem.

**Comparing the two proofs.** By the standard of this library they are one idea in two arrangements: both evaluate the transfer on $P$ along cycles and move each factor back to a power of $x$ by the fusion lemma. The difference is where the hypothesis enters. Proof A uses "$P$ central in its normaliser" inside the computation, at each factor, and gets the formula $V(x) = x^n$ at once. Proof B first proves something true of *every* Sylow subgroup, that $P \cap G'$ is generated by fusion ([[grp.extensions.focal-subgroup]]), and uses the hypothesis only to see that there is no fusion. Proof B is the one that generalises: when $P$ is abelian but not central in its normaliser, the focal subgroup is generated by the elements $x^{-1} u x u^{-1}$ with $u \in N_G(P)$, and how much of $P$ survives in $G/G'$ is decided inside $N_G(P)$ (Exercise 16). Proof A is shorter, and it shows that the complement is the kernel of an explicit power map. Lesson [[lesson.grp.extensions.transfer]], Exercise 14, is the case $P \le Z(G)$, where the power-map formula needs neither cycles nor fusion.

<!-- unit: kind=proof id=grp.extensions.cyclic-sylow-smallest-prime.proof-no-room-in-the-automorphism-group of=grp.extensions.cyclic-sylow-smallest-prime check=none -->
**Proof A of the theorem on cyclic Sylow subgroups: no room in the automorphism group.**

*Idea.* $N_G(P)/C_G(P)$ acts faithfully on the cyclic group $P$, so its order divides $|\mathrm{Aut}(P)| = p^{a-1}(p-1)$; it is also prime to $p$, so it divides $p - 1$. Its prime factors divide $|G|$, so are at least $p$, and none of them can divide $p - 1$. So the quotient is trivial and Burnside's theorem applies.

Since $p$ divides $|G|$, $P = \langle x \rangle$ is cyclic of order $p^a$ with $a \ge 1$. Write $N = N_G(P)$ and $C = C_G(P)$. $P$ is abelian, so $P \le C \le N$.

*$[N:C]$ divides $p - 1$.* Conjugation gives a homomorphism $N \to \mathrm{Aut}(P)$ with kernel $C$, so $N/C$ embeds in $\mathrm{Aut}(P)$ ([[grp.homs.n-over-c]]) and $[N:C]$ divides $|\mathrm{Aut}(P)| = p^{a-1}(p-1)$ ([[grp.homs.aut-of-cyclic]]). Also $[N : P] = [N : C][C : P]$ and $[G : P] = [G : N][N : P]$ ([[grp.cosets.index-multiplicative]]), so $[N:C]$ divides $[G:P] = n$, which is prime to $p$. A divisor of $p^{a-1}(p-1)$ that is prime to $p$ divides $p - 1$.

*$[N:C] = 1$.* Suppose $[N : C] > 1$ and let $q$ be a prime dividing it. Then $q$ divides $|N|$, which divides $|G|$, so $q \ge p$ because $p$ is the smallest prime dividing $|G|$. But $q$ divides $p - 1$, so $q \le p - 1$. This is impossible, so $N = C$.

So $P$ is abelian and $N_G(P) = C_G(P)$, and Burnside's theorem ([[grp.extensions.burnside-normal-complement]]) gives a normal $p$-complement. $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.index-multiplicative]], [[grp.extensions.burnside-normal-complement]].

*Packaging.* Direct, with one step by contradiction.

<!-- unit: kind=proof id=grp.extensions.cyclic-sylow-smallest-prime.proof-sign-of-the-regular-representation of=grp.extensions.cyclic-sylow-smallest-prime check=script -->
**Proof B, for $p = 2$: the sign of the regular representation.**

*Idea.* Let a generator $x$ of a cyclic Sylow $2$-subgroup act on $G$ by left multiplication. It moves the points in cycles of even length $2^a$, and there is an odd number of them, so it is an odd permutation. The sign then gives a normal subgroup of index $2$, and induction on $a$ does the rest. No transfer is used.

We prove by induction on $a \ge 0$: *if the Sylow $2$-subgroups of $G$ are cyclic of order $2^a$, then the elements of odd order of $G$ form a normal subgroup of index $2^a$.* By the proposition in the definition, this subgroup is the normal $2$-complement. (For $p = 2$ the smallest-prime hypothesis holds whenever $|G|$ is even.)

*Start.* If $a = 0$, $|G|$ is odd, every element has odd order, and the set is $G$, of index $1$.

*Step.* Let $a \ge 1$, $|G| = 2^a m$ with $m$ odd, and $P = \langle x \rangle$ a Sylow $2$-subgroup, so $x$ has order $2^a$. Let $\lambda \colon G \to \mathrm{Sym}(G)$, $\lambda_g(h) = gh$, be the left regular representation, an injective homomorphism ([[grp.permutations.cayley]]).

The cycle of $\lambda_x$ through a point $h$ is $\lbrace x^k h : k \in \mathbb{Z} \rbrace = Ph$, a right coset of $P$, and $x^k h = h$ exactly when $x^k = e$; so this cycle has length $2^a$. The right cosets of $P$ partition $G$ into $m$ sets. So $\lambda_x$ is a product of $m$ disjoint cycles, each of even length $2^a$. A cycle of length $\ell$ is a product of $\ell - 1$ transpositions, so a cycle of even length is odd, and the sign of $\lambda_x$ is $(-1)^m = -1$ ([[grp.permutations.sign]]).

So $\varepsilon = \mathrm{sign} \circ \lambda \colon G \to \lbrace 1, -1 \rbrace$ is a homomorphism onto a group of order $2$, and $G_1 = \ker \varepsilon$ is normal of index $2$, with $|G_1| = 2^{a-1} m$.

*The Sylow $2$-subgroups of $G_1$.* $P \cap G_1$ is a Sylow $2$-subgroup of $G_1$ ([[grp.sylow.sylow-of-normal-subgroup]]), so it has order $2^{a-1}$; it is a subgroup of the cyclic group $P$, so it is cyclic ([[grp.foundations.subgroups-of-cyclic]]). Every Sylow $2$-subgroup of $G_1$ is conjugate to it in $G_1$ ([[grp.sylow.conjugacy]]), hence also cyclic of order $2^{a-1}$.

*Induction.* By the induction hypothesis, the elements of odd order of $G_1$ form a normal subgroup $K$ of $G_1$ of index $2^{a-1}$, so $|K| = m$. Every element $g$ of odd order of $G$ lies in $G_1$: $\varepsilon(g)$ has order dividing the odd number $|g|$ and dividing $2$, so $\varepsilon(g) = 1$. So $K$ is the set of all elements of odd order of $G$. Conjugation by any element of $G$ preserves orders, so it maps this set onto itself; $K$ is therefore a normal subgroup of $G$, of index $2^a m / m = 2^a$. $\blacksquare$

*Uses.* [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.sylow.sylow-of-normal-subgroup]], [[grp.sylow.conjugacy]], [[grp.foundations.subgroups-of-cyclic]].

*Packaging.* Induction on $a$, the exponent of $2$ in $|G|$.

**Comparing the two proofs.** The ideas differ. Proof A works for every prime and is two lines once Burnside's theorem is known; all its weight is in the transfer. Proof B uses no transfer and no fusion, only that the sign is a homomorphism on any symmetric group; but nothing like the sign exists for odd primes: the abelianisation of $S_N$ has order $2$ for $N \ge 2$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]), so every homomorphism from $S_N$ to an abelian group factors through the sign, and none maps onto a group of order $3$. So Proof B cannot be run for $p = 3$. Proof B also finds the complement as the last of a chain of subgroups each of index $2$ in the one before, which Proof A does not show. The case $a = 1$ of Proof B is the parity argument planned for [[grp.sylow.twice-odd-order]]; Exercise 17 of [[lesson.grp.extensions.transfer]] reaches the same chain by composing the transfer with $P \to P/P^2$.

<!-- unit: kind=proof id=grp.extensions.simple-group-order-restriction.proof-normaliser-in-gl2 of=grp.extensions.simple-group-order-restriction check=none -->
**Proof of the restriction on the order of a simple group: the normaliser inside $GL_2(\mathbb{F}_p)$.**

*Idea.* A simple group has no normal $p$-complement. So its Sylow $p$-subgroup for the smallest prime is not cyclic, and if it has order $p^2$ its normaliser must act on it non-trivially through $GL_2(\mathbb{F}_p)$, by an automorphism of order prime to $p$. The only prime that can supply such an automorphism is $p + 1$, which forces $p = 2$ and brings in the prime $3$.

Let $|P| = p^a$ with $a \ge 1$ (as $p$ divides $|G|$), and $N = N_G(P)$, $C = C_G(P)$.

*Step 1: $G$ has no normal $p$-complement.* Suppose $K$ were one. $K$ is normal and $G$ is simple, so $K = \lbrace e \rbrace$ or $K = G$. $K = G$ is impossible because $p$ divides $|G|$ but not $|K|$. If $K = \lbrace e \rbrace$, then $G \cong G/K$ is a $p$-group. A non-trivial $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]), which is normal, so $Z(G) = G$ and $G$ is abelian, contrary to hypothesis.

*Step 2: $a \ge 2$.* If $P$ were cyclic, [[grp.extensions.cyclic-sylow-smallest-prime]] would give a normal $p$-complement, contrary to Step 1. A group of order $p$ is cyclic, so $a \ge 2$.

*Step 3: the case $a = 2$.* If $a \ge 3$ there is nothing to prove, so let $a = 2$. A group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), and $P$ is not cyclic, so every non-identity element of $P$ has order $p$ (by Lagrange's theorem its order is $p$ or $p^2$, and $p^2$ would make $P$ cyclic); thus $P \cong C_p \times C_p$, and $\mathrm{Aut}(P) \cong GL_2(\mathbb{F}_p)$, of order

$$(p^2 - 1)(p^2 - p) = p\,(p-1)^2\,(p+1)$$

([[grp.products.aut-of-elementary-abelian]]). Since $P$ is abelian, $P \le C$. If $N = C$, Burnside's theorem ([[grp.extensions.burnside-normal-complement]]) would give a normal $p$-complement, contrary to Step 1. So $[N : C] > 1$; let $q$ be a prime dividing it.

$N/C$ embeds in $\mathrm{Aut}(P)$ ([[grp.homs.n-over-c]]), so $q$ divides $p(p-1)^2(p+1)$. As $P \le C$, $[N:C]$ divides $[N:P]$, which divides $[G:P]$ and so is prime to $p$; hence $q \ne p$, and $q$ divides $(p-1)^2 (p+1)$, so $q$ divides $p - 1$ or $p + 1$. Also $q$ divides $|G|$ and $q \ne p$, so $q > p$ because $p$ is the smallest prime dividing $|G|$. Then $q$ does not divide $p - 1$, which is a positive integer smaller than $q$. So $q$ divides $p + 1$, and as $q > p$ this gives $q = p + 1$. Of the two consecutive integers $p$ and $p + 1$, one is even; both are prime, so the even one is $2$, and since $p \ge 2$ we get $p = 2$ and $q = 3$.

So $p = 2$, and both $4 = |P|$ and $3 = q$ divide $|G|$; hence $12$ divides $|G|$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.pgroups.order-p-squared]], [[grp.products.aut-of-elementary-abelian]], [[grp.homs.n-over-c]], [[grp.extensions.cyclic-sylow-smallest-prime]], [[grp.extensions.burnside-normal-complement]].

*Packaging.* Contradiction in Step 1, then a case split on $a$; the case $a = 2$ is direct.

