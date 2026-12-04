---
id: lesson.grp.series.subnormal-series
title: Subnormal subgroups and series
cluster: grp.series
state: draft
assumes:
  - id: grp.cosets.normal-subgroup
    reason: Every definition here is a chain in which each term is normal in the one before; the proofs use that a normal subgroup is carried to itself by conjugation by each element of the larger group.
  - id: grp.cosets.normal-closure
    reason: The normal closure series is defined by taking normal closures, and both of its proofs use that the normal closure of H in K is the smallest normal subgroup of K containing H.
  - id: grp.cosets.quotient-group
    reason: Proof A of the coprime-index theorem works in the quotient L/H by a normal subgroup H of L.
  - id: grp.cosets.lagrange
    reason: Both proofs of the coprime-index theorem compare orders of subgroups and quotients by Lagrange's theorem.
  - id: grp.cosets.index-multiplicative
    reason: Proof A of the coprime-index theorem uses that [L:H] divides [G:H] when H <= L <= G.
  - id: grp.cosets.product-formula
    reason: Proof B of the coprime-index theorem uses |MN| = |M||N|/|M cap N| to show that a product of two normal subgroups whose orders involve only the primes of a set pi is again such a subgroup.
  - id: grp.homs.homomorphism
    reason: The closure theorem is stated for images under surjective homomorphisms and for preimages under homomorphisms.
  - id: grp.homs.second-isomorphism
    reason: Proof A of the coprime-index theorem identifies the image KH/H of a subgroup K with K/(K cap H) to bound its order.
  - id: grp.homs.correspondence
    reason: Exercise 8(a) identifies the preimage of HN/N under the quotient map G -> G/N with HN, as the subgroup of G containing N that corresponds to HN/N.
  - id: grp.homs.characteristic-subgroup
    reason: Both proofs of the coprime-index theorem use that a characteristic subgroup of a normal subgroup is normal.
techniques: [tech.restrict-and-project-a-series, tech.combine-all-conjugates, tech.define-the-smallest-such-object, tech.induct-along-a-series, tech.pass-through-a-characteristic-subgroup, tech.squeeze-by-coprime-divisibility, tech.show-normal-by-uniqueness, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.lift-from-a-quotient, tech.climb-by-normalisers, tech.follow-a-sylow-into-subgroup-or-quotient, tech.tabulate-and-guess, tech.test-against-infinite-groups, tech.argue-one-prime-at-a-time]
connections:
  - from: grp.series.subnormal-subgroup
    rel: contrasts-with
    to: grp.cosets.normal-subgroup
    reason: Normality is not transitive (in D_4 a reflection subgroup is normal in a Klein four-subgroup that is normal in D_4, and is not normal in D_4); subnormality is transitive by its definition, and is the least relation containing normality that is.
  - from: grp.series.normal-closure-series
    rel: uses
    to: grp.cosets.normal-closure
    reason: Each term of the series is the normal closure of H in the term before, and both proofs use that it is the smallest normal subgroup containing H.
  - from: grp.series.subnormal-coprime-index-normal
    rel: uses
    to: grp.homs.characteristic-subgroup
    reason: Both proofs climb the chain from H to G by passing normality through a characteristic subgroup of a normal subgroup.
  - from: grp.series.subnormal-closure-properties
    rel: same-idea-as
    to: grp.solvable.closure-properties
    reason: Both intersect a series with a subgroup, or push it through a surjective homomorphism, term by term, and check that each new term is normal in the one before.
  - from: grp.series.composition-series
    rel: uses
    to: grp.series.subnormal-subgroup
    reason: A composition series is a subnormal series whose factors are simple, so every term of it is a subnormal subgroup.
  - from: grp.series.schreier-refinement
    rel: uses
    to: grp.series.refinement
    reason: The Schreier refinement theorem is a statement about refinements and equivalence of series, both defined here.
  - from: grp.series.subnormal-subgroup
    rel: illuminates
    to: grp.nilpotent.finite-characterisation
    reason: Exercise 15 shows that a finite group has every subgroup subnormal if and only if it is the direct product of its Sylow subgroups, which is one of the descriptions of a finite nilpotent group.
checks:
  scripts: [checks/subnormal_series.py]
  attack: {date: 2026-12-04, objections: 15, open: 0, note: "Two attacks by fresh agents of the session's model, given only the lesson and its script. First: 0 errors, 1 gap, 4 unclear, 5 nits, all fixed. Second (changed units and Connections): 0 errors, 0 gaps, 1 unclear, 4 nits, all fixed; Exercise 10, the comparison after Proof B and Connections changed again in this last round."}
---

# Subnormal subgroups and series

Throughout, $G$ is a group with identity $e$. A subgroup $H$ of a subgroup $K$ is normal in $K$, written $H \trianglelefteq K$, when $kHk^{-1} = H$ for every $k \in K$ ([[grp.cosets.normal-subgroup]]). Normality is not transitive: $H \trianglelefteq K$ and $K \trianglelefteq G$ do not give $H \trianglelefteq G$, and the first case of the pair below shows this in a group of order $8$. A subgroup that can be reached from $G$ by a finite chain of normal steps is called subnormal. This relation is transitive by its definition, and this lesson studies it: how to test for it, what it survives, and when it forces normality. Chains of normal steps that run all the way down to the trivial subgroup are the series on which the rest of the cluster is built.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-reflection-in-d4-and-transposition-in-s3 check=attacked,script -->
**A reflection in $D_4$ and a transposition in $S_3$.**

*Case 1: a reflection of the square.* Label the corners of a square $1, 2, 3, 4$ anticlockwise. Its eight symmetries form $D_4$; as permutations of the corners, $r = (1\,2\,3\,4)$ is the quarter turn and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$. Let $H = \langle s \rangle = \lbrace e, s \rbrace$.

The smallest normal subgroup of $D_4$ containing $H$ is generated by the conjugates of $s$. Conjugating by $r$ gives $r s r^{-1} = (1\,3) = r^2 s$, and conjugating by $r^2$, $r^3$ or any reflection gives $s$ or $r^2 s$ again. So the smallest normal subgroup containing $H$ is

$$V = \langle s, r^2 s \rangle = \lbrace e,\ r^2,\ s,\ r^2 s \rbrace = \lbrace e,\ (1\,3)(2\,4),\ (2\,4),\ (1\,3) \rbrace .$$

Repeat the step inside $V$: $V$ is abelian, so the smallest normal subgroup of $V$ containing $H$ is $H$ itself. The two steps give

$$H = \lbrace e, s \rbrace \trianglelefteq V \trianglelefteq D_4 ,$$

and yet $H$ is not normal in $D_4$, because $r s r^{-1} = r^2 s \notin H$.

*Case 2: a transposition in $S_3$.* Let $H = \langle (1\,2) \rangle = \lbrace e, (1\,2) \rbrace$ in $S_3$. Conjugating $(1\,2)$ by $(1\,2\,3)$ gives $(2\,3)$, and by $(1\,3\,2)$ gives $(1\,3)$. The three transpositions generate $S_3$, so the smallest normal subgroup of $S_3$ containing $H$ is $S_3$ itself. Repeating the step inside $S_3$ gives $S_3$ again, and so on for ever.

**Prompt.** In each case, take the smallest normal subgroup containing $H$, then the smallest normal subgroup of that containing $H$, and so on. Where does the process end? In which case can $H$ be joined to the whole group by a chain of subgroups, each normal in the next, and why does no such chain exist in the other?

<details>
<summary>What the two cases share</summary>

In both cases the process builds a descending chain $G = N_0 \ge N_1 \ge N_2 \ge \cdots$, each term the smallest normal subgroup of the one before that contains $H$. In $D_4$ the chain reaches $H$ after two steps: $D_4 > V > H$. In $S_3$ it stops at once: $S_3 = S_3 = \cdots$, and never reaches $H$.

The chain answers the question exactly. Suppose $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ is any chain from $H$ up to $G$. Its first step $H_1$ is a normal subgroup of $G$ containing $H$, so it contains $N_1$; and the same comparison continues down the chain. So the process descends at least as fast as any chain, and if it stalls above $H$, as in $S_3$, there is no chain at all. In $S_3$ the first step of any chain would be a normal subgroup containing $(1\,2)$, and the only one is $S_3$. This is the theorem [[grp.series.normal-closure-series]] below.

Case 1 is also the standard witness that normality is not transitive: $H \trianglelefteq V$ and $V \trianglelefteq D_4$, but $H$ is not normal in $D_4$.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.subnormal-subgroup check=attacked -->
**Definition (series; subnormal and normal series; subnormal subgroups and their defect).**

A *series* of a group $G$ is a finite chain of subgroups

$$G = G_0 \ge G_1 \ge \cdots \ge G_n = 1 .$$

Its *length* is $n$. Terms may repeat; a series *without repetition* has $G_i \ne G_{i+1}$ for every $i$.

- The series is *subnormal* if $G_{i+1} \trianglelefteq G_i$ for each $i$. Its *factors* are then the quotient groups $G_i / G_{i+1}$, for $i = 0, \dots, n-1$, listed with multiplicity; a repeated term gives a trivial factor.
- The series is *normal* if every term is normal in $G$: $G_i \trianglelefteq G$ for each $i$. A normal series is subnormal, since a normal subgroup of $G$ inside $G_i$ is normal in $G_i$.

*Warning on names.* Many books call a subnormal series a "normal series" and call a normal series an "invariant series". In this library "normal series" always means that every term is normal in $G$.

A subgroup $H$ of $G$ is *subnormal* in $G$, written $H \mathrel{\trianglelefteq\trianglelefteq} G$, if there is a finite chain of subgroups

$$H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_1 \trianglelefteq H_0 = G ,$$

each normal in the one before. The *defect* of $H$ in $G$ is the least $d$ for which such a chain exists. So $H$ has defect $0$ exactly when $H = G$, and defect at most $1$ exactly when $H \trianglelefteq G$.

A subgroup is subnormal exactly when it is a term of some subnormal series of $G$: a term $G_i$ of a subnormal series is joined to $G$ by the chain $G_i \trianglelefteq G_{i-1} \trianglelefteq \cdots \trianglelefteq G_0$; conversely a chain from $H$ to $G$ followed by the step $1 \trianglelefteq H$ is a subnormal series with $H$ as a term.

<!-- unit: kind=definition id=grp.series.refinement check=attacked -->
**Definition (refinement; equivalent series).** Let $G = G_0 \ge \cdots \ge G_m = 1$ and $G = H_0 \ge \cdots \ge H_n = 1$ be series of $G$.

- The second is a *refinement* of the first if the first is a subsequence of the second, term by term and with multiplicity: there are indices $0 = j_0 < j_1 < \cdots < j_m = n$ with $G_i = H_{j_i}$ for every $i$. The indices are strictly increasing, so each term of the first series, repeated terms included, is matched to its own place in the second, and $m \le n$. In other words, the second is obtained by inserting finitely many further subgroups between consecutive terms, and deleting none. An inserted subgroup may equal a term already there: such repeated terms are needed for the refinement theorem of [[grp.series.schreier-refinement]], where two refinements must be brought to the same length. A refinement of a subnormal series is called subnormal only if it is itself a subnormal series, that is, each inserted term is normal in the term above it and contains the term below as a normal subgroup.
- A refinement is *proper* if some term of the refinement is not a term of the original series. Inserting a copy of a term that is already there gives a refinement that is not proper.
- Two subnormal series are *equivalent* if they have the same length $n$ and there is a bijection $\sigma$ of $\lbrace 0, \dots, n-1 \rbrace$ with $G_i / G_{i+1} \cong H_{\sigma(i)} / H_{\sigma(i)+1}$ for every $i$. So the two lists of factors agree up to order and isomorphism, counted with multiplicity.

<!-- unit: kind=theorem id=grp.series.subnormal-closure-properties check=attacked -->
**Theorem (what subnormality survives).** Let $G$ be a group.

1. *Transitivity.* If $H \mathrel{\trianglelefteq\trianglelefteq} K$ and $K \mathrel{\trianglelefteq\trianglelefteq} G$, then $H \mathrel{\trianglelefteq\trianglelefteq} G$, with defect at most the sum of the two defects.
2. *Intersection with a subgroup.* If $H \mathrel{\trianglelefteq\trianglelefteq} G$ with defect $d$ and $K \le G$ is any subgroup, then $H \cap K \mathrel{\trianglelefteq\trianglelefteq} K$, with defect at most $d$. In particular, if $H \le K \le G$ then $H \mathrel{\trianglelefteq\trianglelefteq} K$.
3. *Intersection of two subnormal subgroups.* If $H \mathrel{\trianglelefteq\trianglelefteq} G$ and $K \mathrel{\trianglelefteq\trianglelefteq} G$, with defects $d$ and $d'$, then $H \cap K \mathrel{\trianglelefteq\trianglelefteq} G$, with defect at most $\max(d, d')$.
4. *Images.* If $f : G \to G'$ is a surjective homomorphism and $H \mathrel{\trianglelefteq\trianglelefteq} G$ with defect $d$, then $f(H) \mathrel{\trianglelefteq\trianglelefteq} G'$, with defect at most $d$. In particular every image of $H$ under an automorphism of $G$, and so every conjugate $gHg^{-1}$, is subnormal in $G$ with the same defect as $H$.
5. *Preimages.* If $f : G \to G'$ is any homomorphism and $H' \mathrel{\trianglelefteq\trianglelefteq} G'$ with defect $d$, then $f^{-1}(H') \mathrel{\trianglelefteq\trianglelefteq} G$, with defect at most $d$.

Surjectivity in part 4 cannot be dropped: [[grp.series.false-image-of-subnormal-is-subnormal]].

<!-- unit: kind=theorem id=grp.series.normal-closure-series check=attacked -->
**Theorem (the normal closure series decides subnormality).** For subgroups $H \le K$ of $G$, write $H^K$ for the normal closure of $H$ in $K$: the subgroup generated by all conjugates $kHk^{-1}$ with $k \in K$. It is the smallest normal subgroup of $K$ containing $H$ ([[grp.cosets.normal-closure]]): it is normal because conjugation by an element of $K$ permutes the set of conjugates of $H$, and every normal subgroup of $K$ containing $H$ contains all these conjugates.

Let $H \le G$. The *normal closure series* of $H$ in $G$ is defined by

$$N_0 = G, \qquad N_{i+1} = H^{N_i} \quad (i \ge 0).$$

Then:

1. $G = N_0 \ge N_1 \ge N_2 \ge \cdots \ge H$, and $N_{i+1} \trianglelefteq N_i$ for every $i$.
2. If $N_i = N_{i+1}$ for some $i$, then $N_j = N_i$ for every $j \ge i$.
3. If $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ is any chain of subgroups, each normal in the one before, then $N_i \le H_i$ for $i = 0, 1, \dots, d$.
4. Consequently $H$ is subnormal in $G$ with defect at most $d$ if and only if $N_d = H$. So $H$ is subnormal if and only if the normal closure series reaches $H$, and the defect is the first index $d$ with $N_d = H$. When $H$ has defect $d$, the series is strictly decreasing down to $H$: $N_0 > N_1 > \cdots > N_d = H$.

So a subgroup that is not subnormal has a normal closure series that stalls at a subgroup larger than $H$, as in $S_3$, or (in an infinite group) descends for ever without reaching $H$.

<!-- unit: kind=theorem id=grp.series.subnormal-coprime-index-normal check=attacked -->
**Theorem (a subnormal subgroup of coprime order and index is normal).** Let $G$ be a finite group and $H$ a subnormal subgroup of $G$ such that $|H|$ and $[G:H]$ are coprime. Then $H \trianglelefteq G$; indeed $H$ is characteristic in $G$.

In particular, a subnormal Sylow subgroup of a finite group is normal. Neither hypothesis can be dropped: [[grp.series.false-coprime-normal-without-subnormal]] and [[grp.series.false-subnormal-prime-power-index-normal]].

## Proofs

<!-- unit: kind=proof id=grp.series.subnormal-closure-properties.proof-intersect-and-project of=grp.series.subnormal-closure-properties check=attacked -->
**Proof of the closure theorem: intersect the chain, or push it through the map, term by term.**

*Idea.* Take a chain of normal steps from $H$ up to $G$. Intersecting every term with $K$, or applying $f$ to every term, or pulling every term back along $f$, gives a chain of the same length, and each step is still normal.

Fix a chain $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ of length $d$ equal to the defect of $H$.

*Part 1.* Take a chain from $H$ up to $K$ of length $a$ and a chain from $K$ up to $G$ of length $b$. Written one after the other, they form a chain from $H$ up to $G$ in which each term is normal in the one before; its length is $a + b$.

*Part 2.* Put $L_i = H_i \cap K$, a subgroup of $K$. Then $L_0 = G \cap K = K$ and $L_d = H \cap K$, and $L_{i+1} \le L_i$ because $H_{i+1} \le H_i$. To see $L_{i+1} \trianglelefteq L_i$, let $x \in L_i$ and $y \in L_{i+1}$. Then $x y x^{-1} \in H_{i+1}$, because $x \in H_i$, $y \in H_{i+1}$ and $H_{i+1} \trianglelefteq H_i$; and $x y x^{-1} \in K$, because $x$ and $y$ lie in the subgroup $K$. So $x y x^{-1} \in L_{i+1}$, that is, $x L_{i+1} x^{-1} \subseteq L_{i+1}$ for every $x \in L_i$; applying this to $x^{-1}$ gives the reverse inclusion. Hence $H \cap K = L_d \trianglelefteq L_{d-1} \trianglelefteq \cdots \trianglelefteq L_0 = K$ is a chain of length $d$. If $H \le K$ then $H \cap K = H$.

*Part 3.* Let $K = K_{d'} \trianglelefteq \cdots \trianglelefteq K_0 = G$ be a chain of length $d'$. Lengthen the shorter of the two chains by repeating its last term until both have length $m = \max(d, d')$; a repeated term is normal in itself, so each is still a chain of normal steps. Put $M_i = H_i \cap K_i$. Then $M_0 = G$, $M_m = H \cap K$, and $M_{i+1} \le M_i$. Let $x \in M_i$. Since $x \in H_i$ and $H_{i+1} \trianglelefteq H_i$, conjugation by $x$ carries $H_{i+1}$ onto itself; since $x \in K_i$, it carries $K_{i+1}$ onto itself. So it carries $M_{i+1} = H_{i+1} \cap K_{i+1}$ onto itself, and $M_{i+1} \trianglelefteq M_i$. This is a chain of length $m$ from $H \cap K$ up to $G$.

*Part 4.* Put $H'_i = f(H_i)$, a subgroup of $G'$. Then $H'_0 = f(G) = G'$ because $f$ is surjective, and $H'_d = f(H)$. Let $u \in H'_i$, say $u = f(x)$ with $x \in H_i$. Then $u H'_{i+1} u^{-1} = f(x H_{i+1} x^{-1}) = f(H_{i+1}) = H'_{i+1}$, because $f$ is a homomorphism and $H_{i+1} \trianglelefteq H_i$. So $f(H) = H'_d \trianglelefteq \cdots \trianglelefteq H'_0 = G'$, of length $d$. For an automorphism $\alpha$ of $G$ this gives that $\alpha(H)$ has defect at most $d$; applying the same to $\alpha^{-1}$ and $\alpha(H)$ gives the reverse inequality, so the defects are equal. Conjugation by $g$ is an automorphism.

*Part 5.* Let $H' = H'_d \trianglelefteq \cdots \trianglelefteq H'_0 = G'$ and put $P_i = f^{-1}(H'_i)$, a subgroup of $G$. Then $P_0 = f^{-1}(G') = G$, $P_d = f^{-1}(H')$, and $P_{i+1} \le P_i$. If $x \in P_i$ and $y \in P_{i+1}$ then $f(x y x^{-1}) = f(x) f(y) f(x)^{-1} \in H'_{i+1}$, because $f(x) \in H'_i$ and $H'_{i+1} \trianglelefteq H'_i$; so $x y x^{-1} \in P_{i+1}$, and as in part 2 this gives $P_{i+1} \trianglelefteq P_i$. No surjectivity is needed: $f^{-1}(G')$ is all of $G$ for any map. $\blacksquare$

*Uses.* [[grp.series.subnormal-subgroup]], [[grp.cosets.normal-subgroup]], [[grp.homs.homomorphism]].
*Packaging.* Direct, part by part.

**On a second proof.** Part 3 also follows from parts 1 and 2: $H \cap K$ is subnormal in $K$ by part 2, and $K$ is subnormal in $G$, so part 1 applies. That route gives only the bound $d + d'$ for the defect, where intersecting the two chains term by term gives $\max(d, d')$. The parts can also be proved by comparing normal closure series in place of arbitrary chains, using [[grp.series.normal-closure-series]]; that is the same idea, a term-by-term comparison of two chains, in other packaging. No proof by a different idea is known to the writer.

<!-- unit: kind=proof id=grp.series.normal-closure-series.proof-descend-at-least-as-fast of=grp.series.normal-closure-series check=attacked -->
**Proof A of the normal closure series theorem: compare term by term.**

*Idea.* Each term of the closure series is the smallest normal subgroup of the previous term containing $H$, so it sits inside the corresponding term of any chain from $H$ to $G$.

*Statement 1.* By definition $N_{i+1}$ is the normal closure of $H$ in $N_i$, so it is a normal subgroup of $N_i$ and contains $H$. In particular $N_{i+1} \le N_i$, and by induction on $i$ every $N_i$ contains $H$, so that $H^{N_i}$ is defined.

*Statement 2.* If $N_{i+1} = N_i$ then $N_{i+2} = H^{N_{i+1}} = H^{N_i} = N_{i+1}$; by induction all later terms equal $N_i$.

*Statement 3.* By induction on $i$. For $i = 0$, $N_0 = G = H_0$. Suppose $N_i \le H_i$ with $i < d$. The subgroup $H_{i+1}$ is normal in $H_i$, so $H_{i+1} \cap N_i$ is normal in $N_i$: for $x \in N_i \subseteq H_i$, conjugation by $x$ carries $H_{i+1}$ onto itself and $N_i$ onto itself. It contains $H$, since $H \le H_{i+1}$ and $H \le N_i$. The normal closure $N_{i+1}$ is the smallest normal subgroup of $N_i$ containing $H$, so $N_{i+1} \le H_{i+1} \cap N_i \le H_{i+1}$.

*Statement 4.* If $H$ has a chain of length $d$, statement 3 gives $N_d \le H_d = H$, and $H \le N_d$ by statement 1, so $N_d = H$. Conversely, if $N_d = H$, then $H = N_d \trianglelefteq N_{d-1} \trianglelefteq \cdots \trianglelefteq N_0 = G$ is a chain of length $d$ by statement 1. So the defect is the least $d$ with $N_d = H$. If $N_i = N_{i+1}$ for some $i < d$, then by statement 2 $N_d = N_i$, so $N_i = H$ with $i < d$, against the choice of $d$. So the terms down to $N_d$ are distinct. $\blacksquare$

*Uses.* [[grp.cosets.normal-closure]], [[grp.series.subnormal-subgroup]].
*Packaging.* Induction along the chain, on the index $i$.

<!-- unit: kind=proof id=grp.series.normal-closure-series.proof-induct-on-defect of=grp.series.normal-closure-series check=attacked -->
**Proof B of the forward half of statement 4: induction on the defect, moving the ambient group.**

This proof shows only that a chain of length $d$ from $H$ up to $G$ forces $N_d = H$. Statements 1, 2 and 3, the converse half of statement 4, and the claim that the series strictly decreases down to $H$ are proved in Proof A and not here.

*Idea.* The closure series of $H$ in $G$, with its first term removed, is the closure series of $H$ in $N_1$. Shrinking the ambient group can only shrink every term of the closure series. Since $N_1$ lies in the first step $H_1$ of any chain, induction inside $H_1$ finishes.

Write $N_i(H, K)$ for the $i$-th term of the closure series of $H$ in a subgroup $K \ge H$. Two facts are needed.

*Shift.* $N_i(H, G) = N_{i-1}(H, N_1(H, G))$ for $i \ge 1$. Both sides are built by the same rule from the same starting term $N_1(H, G)$.

*Monotonicity.* If $H \le A \le B$ then $N_j(H, A) \le N_j(H, B)$ for every $j$. For $j = 0$ this is $A \le B$. If $N_j(H, A) \le N_j(H, B)$, then every conjugate $xHx^{-1}$ with $x \in N_j(H, A)$ is a conjugate by an element of $N_j(H, B)$, so the generators of $N_{j+1}(H, A)$ lie among those of $N_{j+1}(H, B)$.

Now prove, by induction on $d$, that a chain $H = H_d \trianglelefteq \cdots \trianglelefteq H_0 = G$ of length $d$ forces $N_d(H, G) = H$. If $d = 0$ then $H = G = N_0$. Let $d \ge 1$. The subgroup $H_1$ is normal in $G$ and contains $H$, so $N_1(H, G) \le H_1$, since the normal closure is the smallest such subgroup. Inside $H_1$, the subgroup $H$ has the chain $H = H_d \trianglelefteq \cdots \trianglelefteq H_1$ of length $d - 1$, so by the induction hypothesis $N_{d-1}(H, H_1) = H$. Then, by the shift and monotonicity,

$$N_d(H, G) = N_{d-1}\bigl(H, N_1(H, G)\bigr) \le N_{d-1}(H, H_1) = H .$$

Since $H \le N_d(H, G)$, equality holds. $\blacksquare$

*Uses.* [[grp.cosets.normal-closure]], [[grp.series.subnormal-subgroup]].
*Packaging.* Induction on the length $d$ of a chain, over all groups at once.

**Comparing the two proofs.** Both rest on one fact: the normal closure is the smallest normal subgroup containing $H$. So by the standard of this library they are one idea in two packagings. Proof A walks down a fixed chain and compares it with the closure series step by step; it shows directly that the closure series is the fastest-descending chain of normal steps, which is statement 3. Proof B fixes nothing but the defect, and lets the ambient group change; its monotonicity lemma (a smaller ambient group gives a smaller closure series) is useful on its own. Proof A proves every statement of the theorem; Proof B proves only the forward half of statement 4, and does not reach statement 3.

<!-- unit: kind=proof id=grp.series.subnormal-coprime-index-normal.proof-only-subgroup-of-its-order of=grp.series.subnormal-coprime-index-normal check=attacked -->
**Proof A of the coprime-index theorem: $H$ is the only subgroup of its order one step up.**

*Idea.* If $H \trianglelefteq L$ and $[L:H]$ is coprime to $|H|$, then no other subgroup of $L$ has the order of $H$. So $H$ is characteristic in $L$, and therefore normal in the term above $L$. Repeat up the chain.

We prove, by induction on $d$, that if $H$ has a chain $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ of length $d$, then $H \trianglelefteq G$. Here $d$ is the length of some chain, not necessarily the defect. If $d \le 1$ then $H \trianglelefteq G$. Let $d \ge 2$, take such a chain, and put $L = H_{d-1}$.

*$H$ is the only subgroup of $L$ of order $|H|$.* Let $K \le L$ with $|K| = |H|$. Since $H \trianglelefteq L$, the quotient $L/H$ is a group ([[grp.cosets.quotient-group]]) and the image of $K$ in it is $KH/H$. By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $KH/H \cong K/(K \cap H)$, so by Lagrange's theorem the order of $KH/H$ divides $|K| = |H|$. The group $KH/H$ is a subgroup of $L/H$, so its order also divides $|L/H| = [L:H]$, and $[L:H]$ divides $[G:H] = [G:L][L:H]$ ([[grp.cosets.index-multiplicative]]). Since $|H|$ and $[G:H]$ are coprime, $KH/H$ is trivial, so $K \le H$, and $K = H$ because the orders are equal.

*$H$ is characteristic in $L$.* An automorphism of $L$ carries $H$ to a subgroup of $L$ of order $|H|$, which is $H$.

*One step up.* $L \trianglelefteq H_{d-2}$, and a characteristic subgroup of a normal subgroup is normal ([[grp.homs.characteristic-subgroup]]), so $H \trianglelefteq H_{d-2}$. Deleting $L$ from the chain leaves a chain $H \trianglelefteq H_{d-2} \trianglelefteq \cdots \trianglelefteq H_0 = G$ of length $d - 1$. The hypotheses on $|H|$ and $[G:H]$ have not changed, so by induction $H \trianglelefteq G$.

*Characteristic in $G$.* Now that $H \trianglelefteq G$, the argument above with $L = G$ shows that $H$ is the only subgroup of $G$ of order $|H|$, so it is characteristic in $G$. $\blacksquare$

*Uses.* [[grp.cosets.quotient-group]], [[grp.homs.second-isomorphism]], [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Induction on the length of a chain; the step is a uniqueness argument.

<!-- unit: kind=proof id=grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup of=grp.series.subnormal-coprime-index-normal check=attacked -->
**Proof B of the coprime-index theorem: climb inside the largest normal $\pi$-subgroup.**

*Idea.* Let $\pi$ be the set of primes dividing $|H|$. Every finite group has a largest normal subgroup whose order involves only primes in $\pi$, and it is characteristic. A subnormal subgroup of that kind climbs into it one step at a time. At the top, orders force it to be all of it.

Call a finite group a *$\pi$-group* if every prime dividing its order lies in $\pi$.

*Step 1: a largest normal $\pi$-subgroup.* Let $X$ be a finite group. If $M$ and $N$ are normal $\pi$-subgroups of $X$, then $MN$ is a subgroup, normal in $X$, and $|MN| = |M||N|/|M \cap N|$ ([[grp.cosets.product-formula]]) divides $|M||N|$, so $MN$ is a $\pi$-group. Hence the product $O_\pi(X)$ of all normal $\pi$-subgroups of $X$ (finitely many) is a normal $\pi$-subgroup containing every normal $\pi$-subgroup. An automorphism of $X$ carries normal $\pi$-subgroups to normal $\pi$-subgroups, so it carries $O_\pi(X)$ into itself, hence onto itself: $O_\pi(X)$ is characteristic in $X$.

*Step 2: a subnormal $\pi$-subgroup lies in $O_\pi$.* Let $H$ be a subnormal $\pi$-subgroup of a finite group $X$, of defect $d$; we show $H \le O_\pi(X)$ by strong induction on $d$, assuming the claim for every subnormal $\pi$-subgroup of defect less than $d$ in any finite group. If $d = 0$ then $H = X$ is a normal $\pi$-subgroup of itself. If $d \ge 1$, take a chain $H = H_d \trianglelefteq \cdots \trianglelefteq H_1 \trianglelefteq H_0 = X$. In $H_1$ the subgroup $H$ has defect at most $d - 1$, so $H \le O_\pi(H_1)$ by induction. Now $O_\pi(H_1)$ is characteristic in $H_1$ and $H_1 \trianglelefteq X$, so $O_\pi(H_1) \trianglelefteq X$ ([[grp.homs.characteristic-subgroup]]). It is a normal $\pi$-subgroup of $X$, so it lies in $O_\pi(X)$. Hence $H \le O_\pi(X)$.

*Step 3: orders.* Return to $G$ and $H$ as in the theorem, with $\pi$ the primes dividing $|H|$, and let $O = O_\pi(G)$. By step 2, $H \le O$. The order of $O$ divides $|G| = |H| \cdot [G:H]$ by Lagrange's theorem. Every prime dividing $|O|$ lies in $\pi$, and no prime in $\pi$ divides $[G:H]$, so $|O|$ is coprime to $[G:H]$ and therefore divides $|H|$. With $H \le O$ this gives $O = H$. So $H = O_\pi(G)$, which is characteristic, and so normal, in $G$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.cosets.lagrange]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Induction on the defect for step 2, then a direct comparison of orders.

**Comparing the two proofs.** Both climb the chain from $H$ to $G$ and pass normality through a characteristic subgroup at each step, which normality alone could not do. They differ in which characteristic subgroup. Proof A uses $H$ itself, made characteristic by a uniqueness argument that needs the coprimality at every step. Proof B uses a subgroup defined without reference to $H$, the largest normal $\pi$-subgroup, and uses coprimality only once, at the top. So Proof B proves more: *every* subnormal $\pi$-subgroup of a finite group lies in $O_\pi(G)$, with no condition on the index. For $\pi = \lbrace p \rbrace$ this says that a subnormal $p$-subgroup lies in the largest normal $p$-subgroup $O_p(G)$. Exercise 11(b) reaches the same place by another road: it puts a subnormal $p$-subgroup inside every Sylow $p$-subgroup, so inside their intersection, and that intersection is $O_p(G)$. Indeed the intersection is a $p$-group, and it is normal because a conjugate of a Sylow $p$-subgroup has the same order and so is again a Sylow $p$-subgroup, so conjugation permutes the Sylow $p$-subgroups; hence the intersection lies in $O_p(G)$. Conversely $O_p(G)$, a normal $p$-subgroup, lies in some Sylow $p$-subgroup $P$ ([[grp.sylow.containment]]), so in every conjugate of $P$, and these are all the Sylow $p$-subgroups ([[grp.sylow.conjugacy]]); only this direction needs the conjugacy theorem. Proof A shows something Proof B hides: at each step $H$ is the unique subgroup of its order in the next term up.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-series-of-s4 check=attacked,script -->
**Example (a subnormal series of $S_4$ that is not normal).** Let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $Z = \lbrace e, (1\,2)(3\,4) \rbrace$. Then

$$S_4 > A_4 > V_4 > Z > 1$$

is a subnormal series without repetition: $A_4$ has index $2$ in $S_4$, $V_4$ is normal in $S_4$ and so in $A_4$, and $Z$ and $1$ are normal in the abelian group $V_4$. Its factors have orders $2, 3, 2, 2$, so they are $C_2, C_3, C_2, C_2$. It is not a normal series: conjugating $(1\,2)(3\,4)$ by $(2\,3)$ gives $(1\,3)(2\,4) \notin Z$.

Deleting $Z$ gives $S_4 > A_4 > V_4 > 1$, a normal series with factors $C_2$, $C_3$ and $V_4$; the last is not cyclic, since every element of $V_4$ has order at most $2$. The first series is a proper refinement of this one. The chain $S_4 > S_3 > \cdots$, with $S_3$ the stabiliser of the point $4$, cannot begin a subnormal series: $S_3$ is not normal in $S_4$.

<!-- unit: kind=example id=grp.series.eg-equivalent-series check=attacked,script -->
**Example (equivalent and non-equivalent series).**

- In $C_6 = \langle x \rangle$ the series $C_6 > \langle x^2 \rangle > 1$ and $C_6 > \langle x^3 \rangle > 1$ have factors $C_2, C_3$ and $C_3, C_2$. They are equivalent, by the bijection that swaps the two places.
- In $V_4 = \lbrace e, a, b, ab \rbrace$ the series $V_4 > \langle a \rangle > 1$ and $V_4 > \langle b \rangle > 1$ are equivalent (both have factors $C_2, C_2$), yet no series refines both: a refinement of both would be a chain containing $\langle a \rangle$ and $\langle b \rangle$, and neither of these contains the other.
- In $D_4$ the normal series $D_4 > \langle r \rangle > 1$ and $D_4 > \langle r^2, s \rangle > 1$ are not equivalent: the factors are $C_2, C_4$ and $C_2, V_4$, and $C_4 \not\cong V_4$ because $C_4$ has an element of order $4$. Inserting the centre $\langle r^2 \rangle$ into each gives $D_4 > \langle r \rangle > \langle r^2 \rangle > 1$ and $D_4 > \langle r^2, s \rangle > \langle r^2 \rangle > 1$, each with three factors of order $2$. These refinements are equivalent. That two subnormal series always have equivalent refinements is [[grp.series.schreier-refinement]].

<!-- unit: kind=example id=grp.series.eg-subnormal-subgroups-of-d4 check=attacked,script -->
**Example (every subgroup of $D_4$ is subnormal).** With $r$ of order $4$ and $s$ a reflection, $D_4$ has ten subgroups: $1$, the centre $\langle r^2 \rangle$, the four subgroups $\langle s \rangle$, $\langle rs \rangle$, $\langle r^2 s \rangle$, $\langle r^3 s \rangle$ generated by one reflection, the rotation subgroup $\langle r \rangle$, the two Klein four-subgroups $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$, and $D_4$. Six are normal: $1$ and the centre, and the three subgroups of index $2$, and $D_4$. The other four have defect exactly $2$: $\langle s \rangle, \langle r^2 s \rangle \trianglelefteq \langle r^2, s \rangle \trianglelefteq D_4$ and $\langle rs \rangle, \langle r^3 s \rangle \trianglelefteq \langle r^2, rs \rangle \trianglelefteq D_4$. The normal closure series of $\langle s \rangle$ is $D_4 > \langle r^2, s \rangle > \langle s \rangle$, as in the pair. In $Q_8$, and in any abelian group, every subgroup is normal, so subnormal of defect at most $1$.

<!-- unit: kind=example id=grp.series.eg-subnormal-sylow check=attacked,script -->
**Example (a Sylow subgroup that is not subnormal).** By the coprime-index theorem a subnormal Sylow subgroup of a finite group is normal, so a Sylow subgroup that is not normal is not subnormal. In $D_6$, the twelve symmetries of a regular hexagon with $r$ of order $6$ and $s$ a reflection, the subgroup $P = \lbrace e, s, r^3, r^3 s \rbrace$ has order $4$, the largest power of $2$ dividing $12$, so it is a Sylow $2$-subgroup. It is not normal, since $r s r^{-1} = r^2 s \notin P$. So $P$ is not subnormal in $D_6$. Its normal closure is already $D_6$: it contains $s$, $r^2 s$ and $r^3$, hence $r^2$ and $r^3$, hence $r$.

<!-- unit: kind=false-statement id=grp.series.false-every-subgroup-subnormal check=attacked,script -->
**False: "every subgroup of a finite group is subnormal."**

*Why it is tempting.* It holds in every abelian group, in $Q_8$, in $D_4$, and in every group of prime power order (Exercise 10). A finite group has finite chains of subgroups everywhere, so it looks as though one should always be able to climb from $H$ to $G$ in normal steps.

*Witness.* $H = \langle (1\,2) \rangle$ in $S_3$. As in the pair, the normal closure of $H$ in $S_3$ is $S_3$, so the normal closure series stalls at $S_3 \ne H$, and by [[grp.series.normal-closure-series]] $H$ is not subnormal. No smaller group will do: a group of order less than $6$ is abelian.

*Where the argument fails.* Every chain from $H$ upward ends at a subgroup of $G$, but its last step must be normal in $G$. In $S_3$ the only normal subgroups are $1$, $A_3$ and $S_3$, and the only one containing $(1\,2)$ is $S_3$, so the first step from $S_3$ down towards $H$ cannot be taken.

<!-- unit: kind=false-statement id=grp.series.false-subnormal-defect-at-most-two check=attacked,script -->
**False: "a subnormal subgroup of a finite group has defect at most $2$."**

*Why it is tempting.* The standard witness that normality is not transitive has two steps, and in every group of order less than $16$ every subnormal subgroup has defect at most $2$. The reason for the second claim: if $H$ has defect $3$, the closure series $N_0 > N_1 > N_2 > N_3 = H$ is strictly decreasing, so $[G:H] \ge 2^3$, and $H \ne 1$ because the trivial subgroup is normal; so $|G| \ge 16$.

*Witness.* In $D_8$, the sixteen symmetries of a regular octagon, let $r$ be the rotation by an eighth of a turn and $s$ a reflection, so that $s r s = r^{-1}$ and $r^a s r^{-a} = r^{2a} s$. The conjugates of $s$ in $D_8$ are the $r^{2a} s$, which generate $\langle r^2, s \rangle$, of order $8$. Inside $\langle r^2, s \rangle$ the conjugates of $s$ are the $r^{4a} s$, which generate $\langle r^4, s \rangle$, of order $4$. That group is abelian, so the normal closure of $\langle s \rangle$ in it is $\langle s \rangle$. The normal closure series is

$$D_8 > \langle r^2, s \rangle > \langle r^4, s \rangle > \langle s \rangle ,$$

so by [[grp.series.normal-closure-series]] the subgroup $\langle s \rangle$ has defect exactly $3$. In the same way $\langle s \rangle$ has defect exactly $k$ in $D_{2^k}$, so the defect of a subnormal subgroup of a finite group is not bounded (Exercise 12).

*Where the argument fails.* The evidence comes only from groups of order less than $16$, and the one constraint it reflects is $[G:H] \ge 2^d$: each step of the closure series at least halves the order. Nothing else limits the number of steps, so in larger groups the defect can grow with the order, as $D_{2^k}$ shows.

<!-- unit: kind=false-statement id=grp.series.false-image-of-subnormal-is-subnormal check=attacked,script -->
**False: "the image of a subnormal subgroup under any homomorphism is subnormal in the target"** (surjectivity dropped from part 4 of [[grp.series.subnormal-closure-properties]]).

*Why it is tempting.* Images of normal steps are normal steps, and preimages need no surjectivity.

*Witness.* Let $G = C_2$ and $H = G$, which is subnormal in $G$ with defect $0$. Let $f : C_2 \to S_3$ send the generator to $(1\,2)$. Then $f(H) = \langle (1\,2) \rangle$, which is not subnormal in $S_3$ ([[grp.series.false-every-subgroup-subnormal]]).

*Where the argument fails.* Pushing the chain through $f$ gives $f(H) = f(H_d) \trianglelefteq \cdots \trianglelefteq f(H_0) = f(G)$, a chain that ends at the image $f(G)$, not at the target. So $f(H)$ is subnormal in $f(G)$, here $\langle (1\,2) \rangle$ in itself, and nothing connects $f(G)$ to $S_3$.

<!-- unit: kind=false-statement id=grp.series.false-coprime-normal-without-subnormal check=attacked,script -->
**False: "a subgroup of a finite group whose order is coprime to its index is normal"** (subnormality dropped from [[grp.series.subnormal-coprime-index-normal]]).

*Why it is tempting.* For normal Hall subgroups the coprimality makes the subgroup unique of its order, and it is tempting to think that coprimality alone makes it so.

*Witness.* $\langle (1\,2) \rangle$ in $S_3$ has order $2$ and index $3$, and it is not normal: it is one of three subgroups of order $2$. Any Sylow subgroup that is not normal is another witness.

*Where the argument fails.* Proof A needs a chain of normal steps from $H$ to climb; without one, the uniqueness argument has no subgroup $L$ in which $H$ is normal, so no quotient $L/H$ to work in. Proof B needs $H \le O_\pi(G)$, which comes from subnormality; here $\pi = \lbrace 2 \rbrace$ and $O_\pi(S_3) = 1$.

<!-- unit: kind=false-statement id=grp.series.false-subnormal-prime-power-index-normal check=attacked,script -->
**False: "a subnormal subgroup of prime power index is normal"** (coprimality dropped from [[grp.series.subnormal-coprime-index-normal]]).

*Why it is tempting.* A subnormal subgroup of prime index is normal (Exercise 6), and the coprime-index theorem covers a Sylow subgroup, whose index is coprime to $p$.

*Witness.* $\langle s \rangle$ in $D_4$ is subnormal of defect $2$, has index $4 = 2^2$, and is not normal.

*Where the argument fails.* $|H| = 2$ and $[G:H] = 4$ are not coprime. In Proof A, $\langle s \rangle$ is not the only subgroup of order $2$ in $L = \langle r^2, s \rangle$, so it is not characteristic in $L$; the automorphism of $L$ given by conjugation by $r$ moves it to $\langle r^2 s \rangle$. With prime index $p$, by contrast, the first term $N_1$ of the closure series has index $1$ or $p$ in $G$, and so is $G$ or $H$; with index $p^2$ it can lie strictly between.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $S_4$, compute the normal closure series of $H = \langle (1\,2)(3\,4) \rangle$ and of $K = \langle (1\,2\,3) \rangle$. Which of $H$ and $K$ is subnormal in $S_4$, and with what defect?

<details>
<summary>Solution</summary>

**Answer.** For $H$: $S_4 > V_4 > H$, so $H$ is subnormal of defect $2$. For $K$: $S_4 > A_4$, after which the series stays at $A_4$; so $K$ is not subnormal.

*$H$.* Two permutations are conjugate in $S_4$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so the conjugates of $(1\,2)(3\,4)$ in $S_4$ are the three elements $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$. Together with $e$ they form the group $V_4$, which is therefore the normal closure $N_1$. Inside $V_4$, which is abelian, the normal closure of $H$ is $H$. So $N_2 = H$, and by [[grp.series.normal-closure-series]] the defect is $2$. It is not $1$, because $H$ is not normal in $S_4$.

*$K$.* The conjugates of $(1\,2\,3)$ in $S_4$ are the eight $3$-cycles. They generate a subgroup of $A_4$ with more than $8$ elements, and its order divides $12$, so they generate $A_4$; thus $N_1 = A_4$. Inside $A_4$ the conjugate of $(1\,2\,3)$ by $(1\,2)(3\,4)$ is $(2\,1\,4)$, so the normal closure of $K$ in $A_4$ contains two different subgroups of order $3$. Its order is a multiple of $3$, divides $12$ and is greater than $3$, so it is $6$ or $12$; $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), so it is $A_4$. The series stalls at $A_4 \ne K$, and $K$ is not subnormal.

**Techniques.** [[tech.combine-all-conjugates]].

**Where else.** The normal closure as the group generated by all conjugates is also how [[grp.cosets.normal-closure]] is computed in [[grp.permutations.normal-subgroups-of-sn]]; the same calculation in $A_4$ is behind [[grp.permutations.a4-no-subgroup-of-order-6]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.02 form=find-flaw marking=rule level=1 check=attacked,script -->
**Exercise 2.** The following argument claims that normality is transitive. Exactly one step is wrong. Which, and why?

> Suppose $H \trianglelefteq K$ and $K \trianglelefteq G$, and let $g \in G$.
> (1) Since $H \le K$, we have $gHg^{-1} \le gKg^{-1}$.
> (2) Since $K \trianglelefteq G$, $gKg^{-1} = K$, so $gHg^{-1} \le K$.
> (3) The map $c : K \to K$, $c(x) = gxg^{-1}$, is well defined by (2) applied to $K$, and it is an automorphism of $K$ with inverse $x \mapsto g^{-1} x g$.
> (4) Since $H \trianglelefteq K$, every automorphism of $K$ carries $H$ onto $H$.
> (5) So $c(H) = H$, that is, $gHg^{-1} = H$. Hence $H \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

$H \trianglelefteq K$ says that $H$ is carried onto itself by conjugation by elements *of $K$*, the inner automorphisms of $K$. It says nothing about other automorphisms of $K$, and $c$ is conjugation by $g$, which need not lie in $K$. Steps (1), (2), (3) and (5) are correct.

*A witness.* In $D_4$ take $H = \langle s \rangle$, $K = \langle r^2, s \rangle$ and $g = r$. Then $c$ is an automorphism of $K$ with $c(s) = r s r^{-1} = r^2 s \notin H$.

Step (4) becomes true if "$H \trianglelefteq K$" is replaced by "$H$ is characteristic in $K$", and then the argument proves [[grp.homs.characteristic-subgroup]].

**Techniques.** None from the registry. Each step is tested against the definition of a normal subgroup.

**Where else.** The corrected argument, with a characteristic subgroup, is the step that both proofs of [[grp.series.subnormal-coprime-index-normal]] repeat at every level of the chain, and it is the step used in [[grp.sylow.order-pqr]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing sentence in this proof that $H \cap K$ is subnormal in $K$ whenever $H$ is subnormal in $G$ and $K \le G$.

> Let $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ and put $L_i = H_i \cap K$. Then $L_0 = K$, $L_d = H \cap K$ and $L_{i+1} \le L_i$. To show $L_{i+1} \trianglelefteq L_i$, let $x \in L_i$ and $y \in L_{i+1}$. $\underline{\qquad\qquad}$ So $x y x^{-1} \in H_{i+1} \cap K = L_{i+1}$.

<details>
<summary>Solution</summary>

**Answer.** "Since $x \in H_i$, $y \in H_{i+1}$ and $H_{i+1} \trianglelefteq H_i$, the element $x y x^{-1}$ lies in $H_{i+1}$; since $x$ and $y$ both lie in the subgroup $K$, it also lies in $K$."

Both halves are needed: the first uses the chain, the second only that $K$ is closed under products and inverses. Having $x L_{i+1} x^{-1} \subseteq L_{i+1}$ for every $x \in L_i$ is enough for normality, because applying it to $x^{-1}$ gives the reverse inclusion.

**Techniques.** [[tech.restrict-and-project-a-series]].

**Where else.** The same intersection, with the derived series in place of a chain, shows that subgroups of solvable groups are solvable ([[grp.solvable.closure-properties]]); with a composition series it turns a composition series of $G$ into a subnormal series of any subgroup ([[grp.series.composition-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.04 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find a group $G$ of the smallest possible order with subgroups $H \trianglelefteq K \trianglelefteq G$ such that $H$ is not normal in $G$. Show that no group of smaller order has such subgroups.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $8$: $G = D_4$, $K = \langle r^2, s \rangle$, $H = \langle s \rangle$, as in the pair.

*No smaller group.* A group of order $1$, $2$, $3$, $5$ or $7$ is cyclic, since by Lagrange's theorem any non-identity element generates it. A group of order $4$ is abelian, being of order $p^2$ ([[grp.pgroups.order-p-squared]]). In an abelian group every subgroup is normal, so none of these has the required subgroups. A group of order $6$ is $C_6$ or $S_3$ ([[grp.classification.order-up-to-7]]). $C_6$ is abelian. In $S_3$ the normal subgroups are $1$, $A_3$ and $S_3$. If $K = S_3$ then $H \trianglelefteq G$ already. If $K = A_3$, then $H$ is $1$ or $A_3$, both normal in $S_3$. If $K = 1$ then $H = 1$. So $S_3$ has no such pair either.

*Order $8$ works.* $V = \langle r^2, s \rangle$ has index $2$ in $D_4$, so it is normal; $\langle s \rangle$ is normal in the abelian group $V$; and $r s r^{-1} = r^2 s \notin \langle s \rangle$. Not every group of order $8$ works: in $Q_8$ every subgroup is normal.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same search of small groups settles [[grp.series.false-every-subgroup-subnormal]], whose smallest witness has order $6$; its use as a method is described in [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** List the subnormal subgroups, with their defects, of (a) $S_4$, (b) $A_4$, (c) $D_6$, the twelve symmetries of a regular hexagon. (d) Check that every subgroup of $Q_8$ is subnormal.

<details>
<summary>Solution</summary>

A subgroup is subnormal exactly when its normal closure series reaches it ([[grp.series.normal-closure-series]]), and if $H \le N$ with $N$ normal then $H$ is subnormal in $G$ whenever it is subnormal in $N$ (part 1 of [[grp.series.subnormal-closure-properties]]).

**(a) $S_4$: seven subnormal subgroups.** $S_4$ (defect $0$); $A_4$, $V_4$ and $1$ (defect $1$); and the three subgroups $\langle (1\,2)(3\,4) \rangle$, $\langle (1\,3)(2\,4) \rangle$, $\langle (1\,4)(2\,3) \rangle$ (defect $2$). Exercise 1 gives defect $2$ for $\langle (1\,2)(3\,4) \rangle$. The other two are its conjugates in $S_4$, since the three double transpositions have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), and a conjugate of a subnormal subgroup has the same defect (part 4 of [[grp.series.subnormal-closure-properties]]). No other subgroup is subnormal. A subgroup containing a transposition or a $4$-cycle contains an odd permutation, so its normal closure is a normal subgroup of $S_4$ containing an odd permutation. The normal subgroups of $S_4$ are $1$, $V_4$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-sn]]), so the normal closure is $S_4$ and the closure series stalls there. This disposes of the subgroups of order $2$ generated by a transposition, the cyclic subgroups of order $4$, the Klein four-subgroups containing a transposition, the subgroups of order $6$ and of order $8$. A subgroup of order $3$ is generated by a $3$-cycle, so it is a conjugate in $S_4$ of $\langle (1\,2\,3) \rangle$, all $3$-cycles having the same cycle type. Exercise 1 shows that $\langle (1\,2\,3) \rangle$ is not subnormal; if a conjugate of it were subnormal, then so would it be, by part 4 applied to conjugation back. So no subgroup of order $3$ is subnormal. Every subgroup of $S_4$ is of one of the kinds listed ([[grp.zoo.s4]]): the thirty subgroups are $1$, nine of order $2$, four of order $3$, seven of order $4$, four of order $6$, three of order $8$, $A_4$ and $S_4$.

**(b) $A_4$: six subnormal subgroups.** $A_4$ (defect $0$), $V_4$ and $1$ (defect $1$), and the three subgroups of order $2$ (defect $2$).

*The ten subgroups of $A_4$.* The elements of $A_4$ are $e$, the three double transpositions and the eight $3$-cycles. By Lagrange's theorem a subgroup has order $1$, $2$, $3$, $4$, $6$ or $12$. A subgroup of prime order is cyclic, generated by any of its non-identity elements, so there are three of order $2$ (one for each double transposition) and four of order $3$ (each contains two of the eight $3$-cycles). A subgroup of order $4$ has no element of order $3$, so it consists of $e$ and the three double transpositions: it is $V_4$. There is none of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). With $1$ and $A_4$ that makes ten.

*Order $2$: defect exactly $2$.* Each subgroup of order $2$ is normal in the abelian group $V_4$, and $V_4 \trianglelefteq A_4$, so its defect is at most $2$. It is not normal in $A_4$: conjugating a double transposition by a $3$-cycle moves it to another, for instance $(1\,2\,3)(1\,2)(3\,4)(1\,2\,3)^{-1} = (2\,3)(1\,4)$. So the defect is not $1$, and it is not $0$ either.

*Order $3$: not subnormal.* Exercise 1 shows that the normal closure of $\langle (1\,2\,3) \rangle$ in $A_4$ is $A_4$, so its closure series in $A_4$ stalls at $A_4$. Conjugation by an element of $S_4$ restricts to an automorphism of the normal subgroup $A_4$, and carries $\langle (1\,2\,3) \rangle$ to any other subgroup of order $3$, since all $3$-cycles are conjugate in $S_4$. Automorphisms preserve subnormality (part 4 of [[grp.series.subnormal-closure-properties]]), so none of the four is subnormal in $A_4$.

**(c) $D_6$: exactly the seven normal subgroups.** They are $1$, the centre $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ and $D_6$. The defects are $0$ for $D_6$ and $1$ for each of the other six, since each is normal and not all of $D_6$. The other nine of the sixteen subgroups ([[grp.zoo.dn]]) are the six generated by one reflection and the three Klein four-subgroups $\langle r^3, r^i s \rangle$. For a reflection $r^i s$, the conjugates are the reflections $r^{i + 2j} s$ (conjugating by $r^k$ or by $r^k s$ gives $r^{i+2k} s$ or $r^{2k-i} s$), which generate $\langle r^2, r^i s \rangle$, a copy of $S_3$; inside that copy the reflection again has normal closure the whole copy. So the closure series stalls at a group of order $6$. A Klein four-subgroup $\langle r^3, r^i s \rangle$ contains $r^i s$ and $r^3$, so its normal closure contains $\langle r^2, r^i s \rangle$ and $r^3$, and is $D_6$.

**(d) $Q_8$.** Every subgroup of $Q_8$ is normal: the subgroups other than $1$ and $Q_8$ are the centre $\lbrace \pm 1 \rbrace$ and three subgroups of index $2$. So each is subnormal of defect at most $1$.

**Techniques.** [[tech.combine-all-conjugates]].

**Where else.** In (c) the three non-normal Klein four-subgroups are the Sylow $2$-subgroups of $D_6$, so their failure to be subnormal is also forced by [[grp.series.subnormal-coprime-index-normal]]; see [[grp.series.eg-subnormal-sylow]]. Listing subgroups by type, as here, is the method of [[grp.zoo.s4]] and [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ be a group, not necessarily finite, and let $H$ be a subnormal subgroup of $G$ whose index $[G:H]$ is a prime $p$. Prove that $H$ is normal in $G$.

<details>
<summary>Solution</summary>

Let $N_1$ be the normal closure of $H$ in $G$, the first term after $G$ of the normal closure series. Then $H \le N_1 \le G$, and since $[G:H]$ is finite, $[G:H] = [G:N_1] \cdot [N_1:H]$ ([[grp.cosets.index-multiplicative]]). As $p$ is prime, one of the two factors is $1$: either $N_1 = G$ or $N_1 = H$.

If $N_1 = G$, then the normal closure series is $G = N_0 = N_1$, and by statement 2 of [[grp.series.normal-closure-series]] every later term is $G$. Since $H \ne G$ (its index is $p > 1$), the series never reaches $H$, and by statement 4 $H$ is not subnormal, against the hypothesis. So $N_1 = H$, and $H$, being equal to its normal closure, is normal in $G$. $\blacksquare$

Subnormality is needed: $\langle (1\,2) \rangle$ has prime index $3$ in $S_3$ and is not normal. A prime power index is not enough: [[grp.series.false-subnormal-prime-power-index-normal]].

**Techniques.** None from the registry. The solution combines the multiplicativity of the index with the test [[grp.series.normal-closure-series]].

**Where else.** A subgroup of index $2$ is normal without any hypothesis ([[grp.cosets.index-two-normal]]); a subgroup whose index is the smallest prime dividing the order of a finite group is normal ([[grp.actions.smallest-prime-index]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.07 form=true-false marking=rule level=1 check=attacked -->
**Exercise 7.** True or false? Give a proof or a witness for each.

(a) If $H$ is subnormal in $G$ and $H \le K \le G$, then $H$ is subnormal in $K$.
(b) If $H$ is subnormal in $K$ and $K$ is a subgroup of $G$, then $H$ is subnormal in $G$.
(c) If $H$ is subnormal in $G$ with defect $d$, then for every $g \in G$ the conjugate $gHg^{-1}$ is subnormal in $G$ with defect $d$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Intersect a chain $H = H_d \trianglelefteq \cdots \trianglelefteq H_0 = G$ with $K$: the subgroups $H_i \cap K$ form a chain from $H \cap K = H$ up to $G \cap K = K$, each normal in the one before. This is part 2 of [[grp.series.subnormal-closure-properties]].

(b) In $S_4$ let $K = \langle (1\,2), (3\,4) \rangle$, a Klein four-group, and $H = \langle (1\,2) \rangle$. Then $H$ is normal in the abelian group $K$, hence subnormal in $K$. But $H$ is not subnormal in $S_4$: its normal closure contains all six transpositions and so is $S_4$, and the closure series stalls there. The hypothesis missing is that $K$ be subnormal in $G$; with it, the statement is part 1 of the theorem.

(c) Conjugation by $g$ is an automorphism of $G$; it carries the chain $H_i$ to the chain $g H_i g^{-1}$, each term still normal in the one before. So $gHg^{-1}$ has defect at most $d$, and conjugating back by $g^{-1}$ gives the reverse inequality. This is part 4 of the theorem.

**Techniques.** None from the registry. Each part applies [[grp.series.subnormal-closure-properties]] or produces a witness from the list in Exercise 5.

**Where else.** Part (b) is the same gap as the failure of transitivity for normal subgroups ([[grp.cosets.normal-subgroup]]): a chain inside $K$ says nothing about how $K$ sits in $G$. Part (c) for normal subgroups is the statement that a conjugate of a normal subgroup is itself.

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** True or false? Give a proof or a witness for each.

(a) If $H$ is subnormal in $G$ and $N \trianglelefteq G$, then $HN$ is subnormal in $G$.
(b) If $H$ and $K$ are subnormal in a finite group $G$, then $HK$ is a subgroup of $G$.
(c) If $H$ is subnormal of defect $d$ in a finite group $G$, then $[G:H] \ge 2^d$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Let $\varphi : G \to G/N$ be the quotient map, a surjective homomorphism. By part 4 of [[grp.series.subnormal-closure-properties]], $\varphi(H) = HN/N$ is subnormal in $G/N$. By part 5, its preimage $\varphi^{-1}(HN/N)$ is subnormal in $G$. That preimage is $HN$: by the correspondence ([[grp.homs.correspondence]]) the preimage of $HN/N$ is the subgroup of $G$ containing $N$ that corresponds to it, and $HN$ is a subgroup containing $N$ (as $N$ is normal) whose image is $HN/N$. The defect of $HN$ is at most that of $H$.

(b) In $D_4$ let $H = \langle s \rangle$ and $K = \langle rs \rangle$; both are subnormal ([[grp.series.eg-subnormal-subgroups-of-d4]]). The set $HK = \lbrace e,\ rs,\ s,\ s \cdot rs \rbrace$ has four elements, and $s \cdot rs = r^{-1} = r^3$. It is not a subgroup, because $r^3 \cdot r^3 = r^2$ is not in it.

(c) By [[grp.series.normal-closure-series]], the closure series $N_0 > N_1 > \cdots > N_d = H$ is strictly decreasing. Each index $[N_i : N_{i+1}]$ is therefore at least $2$, and $[G:H] = \prod_{i=0}^{d-1} [N_i : N_{i+1}] \ge 2^d$ by [[grp.cosets.index-multiplicative]].

On (b): the subgroup generated by two subnormal subgroups of a finite group is always subnormal, a deep theorem of Wielandt that this lesson does not prove; here the subgroup generated is $D_4$ itself. The product set need not be that subgroup.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.restrict-and-project-a-series]], [[tech.search-the-small-groups-first]].

**Where else.** Pushing a property to $G/N$ and pulling it back to $HN$ is also how [[grp.solvable.closure-properties]] treats extensions. That a product of two subgroups is a subgroup only when they permute is [[grp.cosets.product-is-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $G$ be finite, and let $H$ be subnormal in $G$ with $|H|$ coprime to $[G:H]$. The lines below, put in the right order, prove the inductive step of a proof that $H \trianglelefteq G$, by induction on the length of a chain. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** Let $K \le L$ with $|K| = |H|$. The image $KH/H$ of $K$ in $L/H$ is isomorphic to $K/(K \cap H)$, so its order divides $|K| = |H|$.
- **B.** Its order also divides $|L/H| = [L:H]$, which divides $[G:H] = [G:L][L:H]$.
- **C.** Since $|H|$ and $[G:H]$ are coprime, $KH/H$ is trivial; so $K \le H$, and $K = H$ because the orders are equal.
- **D.** So $H$ is the only subgroup of $L$ of order $|H|$, and every automorphism of $L$ carries $H$ onto itself.
- **E.** Since $H$ is characteristic in $L$ and $L \trianglelefteq H_{d-2}$, we get $H \trianglelefteq H_{d-2}$.
- **F.** Let $H = H_d \trianglelefteq H_{d-1} \trianglelefteq \cdots \trianglelefteq H_0 = G$ with $d \ge 2$, and put $L = H_{d-1}$.
- **G.** Deleting $L$ leaves a chain of length $d - 1$ from $H$ up to $G$, so $H \trianglelefteq G$ by the induction hypothesis.
- **X.** Since $H \trianglelefteq L$ and $L \trianglelefteq H_{d-2}$, we get $H \trianglelefteq H_{d-2}$ at once.
- **Y.** By Sylow's theorem, $H$ is a Sylow subgroup of $L$.

<details>
<summary>Solution</summary>

**Answer.** F, A, B, C, D, E, G. Lines X and Y do not belong.

F introduces $L$, which every other line uses. A starts the uniqueness argument with a subgroup $K$ of $L$; B continues with "its order", the order of $KH/H$ from A; C combines A and B; D draws the conclusion of C for every $K$. E uses D (that $H$ is characteristic) to move up one step, and G closes the induction with the chain E produces.

Line X is false in general: it claims that normality is transitive (Exercise 2). Line Y is false in general: $|H|$ need not be a prime power. This is Proof A of [[grp.series.subnormal-coprime-index-normal]].

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], [[tech.show-normal-by-uniqueness]], [[tech.pass-through-a-characteristic-subgroup]].

**Where else.** The squeeze of lines A to C also shows that a normal Sylow subgroup is the only one of its order ([[grp.sylow.normal-iff-unique]]); passing normality through a characteristic subgroup is the key step of [[grp.sylow.order-pqr]] and of [[grp.series.minimal-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $p$ be a prime and $G$ a group of order $p^n$. (a) Prove that every subgroup $H$ of $G$ is subnormal in $G$, and that if $|H| = p^m$ its defect is at most $n - m$.
(b) Show that when $m = 0$ and $n \ge 2$ the bound is never attained.
(c) Take $p = 2$. For each $n \ge 2$, find a group of order $2^n$ and a subgroup of order $2$ in it whose defect is exactly $n - 1$.

<details>
<summary>Solution</summary>

(a) In a finite $p$-group every proper subgroup is strictly smaller than its normaliser ([[grp.pgroups.normalisers-grow]]). Define $K_0 = H$ and $K_{j+1} = N_G(K_j)$. Each $K_j$ is normal in its normaliser $K_{j+1}$. While $K_j \ne G$, the inclusion $K_j < K_{j+1}$ is strict, so $|K_{j+1}| \ge p \, |K_j|$ by Lagrange's theorem, the orders being powers of $p$. Starting from $|K_0| = p^m$, after at most $n - m$ strict steps the order reaches $p^n$, so $K_t = G$ for some $t \le n - m$. Read backwards,

$$H = K_0 \trianglelefteq K_1 \trianglelefteq \cdots \trianglelefteq K_t = G$$

is a chain of normal steps of length $t$, so $H$ is subnormal with defect at most $t \le n - m$. $\blacksquare$

(b) If $m = 0$ then $H = 1$, which is normal in $G$, so its defect is at most $1$. When $n \ge 2$ this is less than the bound $n - 0 = n$.

(c) Let $k = n - 1 \ge 1$ and take $D_{2^k}$, of order $2 \cdot 2^k = 2^n$, generated by a rotation $r$ of order $2^k$ and a reflection $s$. The subgroup $\langle s \rangle$ has order $2$ and defect exactly $k = n - 1$. *A lemma.* For $a \ge 1$ let $K_a = \langle r^a, s \rangle$. The conjugates of $s$ in $K_a$ are the elements $r^{2aj} s$ ($j$ an integer), since $r^{aj} s r^{-aj} = r^{2aj} s$ and $(r^{aj}s) s (r^{aj}s)^{-1} = r^{2aj} s$; they lie in $K_{2a}$, and they generate it, since they include $s$ and $r^{2a}s$, and $r^{2a}s \cdot s = r^{2a}$. So the normal closure of $\langle s \rangle$ in $K_a$ is $K_{2a}$. By induction the normal closure series of $\langle s \rangle$ in $D_{2^k}$ is $K_1 > K_2 > K_4 > \cdots > K_{2^k} = \langle s \rangle$, where $K_{2^j}$ has order $2^{k+1-j}$; it is strictly decreasing and first reaches $\langle s \rangle$ after $k$ steps, so the defect is exactly $k$ by [[grp.series.normal-closure-series]]. (This is the case $n = 2^k$ of Exercise 12, done here without it; for $k = 3$ it is [[grp.series.false-subnormal-defect-at-most-two]].) For $n = 2$ the group $D_2$ is the Klein four-group and the defect is $1$.

*What else is true.* The bound is always attained when $m = n$ (defect $0$) and when $m = n - 1$: a subgroup of index $p$ in a $p$-group is normal and proper, so has defect $1$. For $p = 2$ and every $m$ with $1 \le m \le n - 1$, the subgroup $\langle r^{2^{n-m}}, s \rangle$ of $D_{2^{n-1}}$ has order $2^m$. For $0 \le i < n - m$, its normal closure in $\langle r^{2^i}, s \rangle$ contains the normal closure of $\langle s \rangle$, which is $\langle r^{2^{i+1}}, s \rangle$ by the lemma in (c); that subgroup is normal in $\langle r^{2^i}, s \rangle$ and contains $r^{2^{n-m}}$ and $s$, so it is the normal closure. Hence the normal closure series is $\langle r, s \rangle > \langle r^2, s \rangle > \cdots > \langle r^{2^{n-m}}, s \rangle$, strictly decreasing, and the defect is exactly $n - m$.

**Techniques.** [[tech.climb-by-normalisers]].

**Where else.** The same climb proves that every subgroup of a finite nilpotent group is subnormal ([[grp.nilpotent.normaliser-condition]], [[grp.nilpotent.finite-characterisation]]); it is used again in Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $G$ be a finite group, $p$ a prime, $P$ a Sylow $p$-subgroup of $G$ and $H$ a subnormal subgroup of $G$.

(a) Show that $P \cap H$ is a Sylow $p$-subgroup of $H$.
(b) Deduce that a subnormal subgroup of $G$ whose order is a power of $p$ lies in every Sylow $p$-subgroup of $G$.
(c) Deduce that a subnormal Sylow $p$-subgroup of $G$ is normal.

<details>
<summary>Solution</summary>

(a) *First, one normal step.* Let $N \trianglelefteq X$ with $X$ finite, and let $Q$ be a Sylow $p$-subgroup of $X$. Since $N$ is normal, $QN$ is a subgroup, and by the product formula ([[grp.cosets.product-formula]])

$$[N : Q \cap N] = \frac{|N|}{|Q \cap N|} = \frac{|QN|}{|Q|} = [QN : Q] .$$

This divides $[X : Q]$, since $[X:Q] = [X:QN][QN:Q]$, and $[X:Q]$ is coprime to $p$. So $[N : Q \cap N]$ is coprime to $p$, while $Q \cap N$, a subgroup of $Q$, has order a power of $p$. Hence $|Q \cap N|$ is the largest power of $p$ dividing $|N|$, and $Q \cap N$ is a Sylow $p$-subgroup of $N$ ([[grp.sylow.sylow-subgroup]]).

*Then climb down the chain.* Let $H = H_d \trianglelefteq \cdots \trianglelefteq H_0 = G$. We show by induction on $i$ that $P \cap H_i$ is a Sylow $p$-subgroup of $H_i$. For $i = 0$ it is $P$. If $P \cap H_i$ is Sylow in $H_i$, apply the first step with $X = H_i$, $N = H_{i+1}$ and $Q = P \cap H_i$: then $Q \cap H_{i+1} = P \cap H_{i+1}$ is Sylow in $H_{i+1}$. At $i = d$ this is the claim.

(b) Let $H$ be subnormal with $|H|$ a power of $p$, and let $P$ be any Sylow $p$-subgroup of $G$. By (a), $P \cap H$ is a Sylow $p$-subgroup of $H$. But $H$ is itself a $p$-group, so its only Sylow $p$-subgroup is $H$. Hence $P \cap H = H$, that is, $H \le P$.

(c) Let $H$ be a subnormal Sylow $p$-subgroup. By (b) it lies in every Sylow $p$-subgroup $P$, and $|H| = |P|$, so $H = P$. So $H$ is the only Sylow $p$-subgroup of $G$, and therefore normal ([[grp.sylow.normal-iff-unique]]). $\blacksquare$

Part (c) is also a case of [[grp.series.subnormal-coprime-index-normal]], since a Sylow subgroup has order coprime to its index; the route here does not use that theorem. Part (b) says that a subnormal $p$-subgroup lies in the intersection of all Sylow $p$-subgroups, a normal subgroup of $G$ because the Sylow $p$-subgroups form a full set of conjugates ([[grp.sylow.conjugacy]]).

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], [[tech.show-normal-by-uniqueness]].

**Where else.** Intersecting a Sylow subgroup with a normal subgroup is used in [[grp.sylow.frattini-argument]] and [[grp.solvable.hall-existence]]; that a normal $p$-subgroup of $G$ lies in every Sylow $p$-subgroup follows from [[grp.sylow.containment]] and [[grp.sylow.conjugacy]].

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $D_n$ (of order $2n$) be generated by a rotation $r$ of order $n$ and a reflection $s$, with $s r s = r^{-1}$.

(a) Compute the normal closure series of $\langle s \rangle$ in $D_n$ for $n = 4, 6, 8, 12$.
(b) Guess for which $n$ the subgroup $\langle s \rangle$ is subnormal in $D_n$, and what its defect is.
(c) Prove your guess.

<details>
<summary>Solution</summary>

(a) Writing $\langle r^a, s \rangle$ for the subgroup generated by $r^a$ and $s$:

- $n = 4$: $D_4 > \langle r^2, s \rangle > \langle s \rangle$. Subnormal, defect $2$.
- $n = 6$: $D_6 > \langle r^2, s \rangle$, which has order $6$, and then the series stays there. Not subnormal.
- $n = 8$: $D_8 > \langle r^2, s \rangle > \langle r^4, s \rangle > \langle s \rangle$. Subnormal, defect $3$.
- $n = 12$: $D_{12} > \langle r^2, s \rangle > \langle r^4, s \rangle$, which has order $6$, and then it stays there. Not subnormal.

(b) *Conjecture.* Write $n = 2^k m$ with $m$ odd. Then $\langle s \rangle$ is subnormal in $D_n$ if and only if $m = 1$, and then its defect is $k$.

(c) *A lemma.* For an integer $a \ge 1$ let $K_a = \langle r^a, s \rangle$. The conjugates of $s$ in $K_a$ are the elements $r^{2aj} s$ with $j$ an integer: conjugating by $r^{aj}$ gives $r^{aj} s r^{-aj} = r^{2aj} s$, using $s r^{-aj} = r^{aj} s$; and conjugating by $r^{aj} s$ gives $r^{aj} s \, s \, s^{-1} r^{-aj} = r^{2aj} s$ again. These generate $K_{2a}$: they include $s$ and $r^{2a} s \cdot s = r^{2a}$, and each of them lies in $K_{2a}$. So the normal closure of $\langle s \rangle$ in $K_a$ is $K_{2a}$.

*The series.* By the lemma and induction, the normal closure series is $N_j = K_{2^j}$. The subgroup $\langle r^{2^j} \rangle$ equals $\langle r^{\gcd(2^j, n)} \rangle$, and $\gcd(2^j, n) = 2^{\min(j, k)}$. So $N_j = \langle r^{2^j}, s \rangle$ for $j \le k$, and $N_j = N_k = \langle r^{2^k}, s \rangle$ for all $j \ge k$. The rotation $r^{2^k}$ has order $m$, so $N_k$ has order $2m$; for $j \le k$ the order of $N_j$ is $2n/2^j$.

*Conclusion.* If $m = 1$ then $N_k = \langle s \rangle$, while $N_j$ has order $2n/2^j > 2$ for $j < k$; by [[grp.series.normal-closure-series]] the defect is exactly $k$. If $m > 1$ the series stops at $N_k$, of order $2m > 2$, and never reaches $\langle s \rangle$; so $\langle s \rangle$ is not subnormal. $\blacksquare$

*What else a reader might find.* Every reflection $r^i s$ behaves the same way, since the map fixing $r$ and sending $s$ to $r^i s$ extends to an automorphism of $D_n$, and automorphisms preserve defects. When $m > 1$ the series stalls at a copy of $D_m$ with $m$ odd, in which all reflections are conjugate. The case $n = 2^k$ shows that the bound of Exercise 10 is attained.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.combine-all-conjugates]].

**Where else.** The same computation of the conjugates of a reflection gives the normal subgroups of $D_n$ ([[grp.zoo.dn]]), and it returns in this cluster when deciding which dihedral groups are direct products of smaller groups.

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.13 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 13.** (a) Find a group $G$ and subgroups $G = K_0 \ge K_1 \ge K_2 \ge \cdots$, each subnormal in $G$, whose intersection is not subnormal in $G$.
(b) Can $G$ in (a) be finite? Prove your answer.

<details>
<summary>Solution</summary>

**Answer.** (a) The infinite dihedral group $G = \langle r, s \rangle$, with $r$ of infinite order, $s^2 = e$ and $s r s = r^{-1}$ ([[grp.zoo.infinite-dihedral]]), with $K_j = \langle r^{2^j}, s \rangle$. (b) No: in a finite group every such intersection is subnormal.

Every element of $G$ is $r^a$ or $r^a s$ for a unique integer $a$, and $K_j$ consists of the $r^a$ and $r^a s$ with $2^j$ dividing $a$. So $K_{j+1}$ has index $2$ in $K_j$, hence is normal in it, and $K_j$ is subnormal in $G$ with defect at most $j$. The intersection of all the $K_j$ consists of the $r^a$ and $r^a s$ with $a$ divisible by every power of $2$, that is $a = 0$: it is $\langle s \rangle = \lbrace e, s \rbrace$.

*$\langle s \rangle$ is not subnormal.* The computation in the lemma of Exercise 12 uses no finiteness: the normal closure of $\langle s \rangle$ in $\langle r^a, s \rangle$ is $\langle r^{2a}, s \rangle$. Starting from $N_0 = G = \langle r, s \rangle$, induction on $j$ gives that the normal closure series of $\langle s \rangle$ in $G$ is $N_j = \langle r^{2^j}, s \rangle = K_j$, and each $N_j$ is infinite. It never reaches $\langle s \rangle$, so by [[grp.series.normal-closure-series]] the subgroup $\langle s \rangle$ is not subnormal.

*(b) No finite example.* A finite group has finitely many subgroups, so a descending chain $K_0 \ge K_1 \ge \cdots$ in it is constant from some point on, and its intersection is one of the $K_j$, which is subnormal. More generally, in a finite group an intersection of any family of subnormal subgroups is an intersection of finitely many of them, and is subnormal by part 3 of [[grp.series.subnormal-closure-properties]], applied repeatedly.

**Techniques.** [[tech.test-against-infinite-groups]], [[tech.combine-all-conjugates]].

**Where else.** The same group and the same chain show that a descending chain of subgroups need not stop, the failure of the minimal condition in [[grp.series.chain-conditions]]; in the integers ([[grp.zoo.z]]) the chain $2\mathbb{Z} > 4\mathbb{Z} > 8\mathbb{Z} > \cdots$ of normal subgroups does the same.

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.14 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find every subnormal subgroup of $S_5$, with its defect.

<details>
<summary>Solution</summary>

**Answer.** $S_5$ (defect $0$), $A_5$ (defect $1$) and $1$ (defect $1$).

The normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]), and $A_5$ is simple ([[grp.permutations.a5-simple]]), so its normal subgroups are $1$ and $A_5$. Let $H = H_d \trianglelefteq \cdots \trianglelefteq H_0 = S_5$ be a chain. We show by induction on $i$ that each $H_i$ is $1$, $A_5$ or $S_5$. For $i = 0$ this holds. If $H_i = S_5$ then $H_{i+1}$ is a normal subgroup of $S_5$; if $H_i = A_5$ it is a normal subgroup of $A_5$; if $H_i = 1$ it is $1$. In each case $H_{i+1}$ is $1$, $A_5$ or $S_5$. So $H$ is one of the three, and each of them is normal in $S_5$, with the defects stated.

**Techniques.** None from the registry. The solution walks down a chain using the known lists of normal subgroups.

**Where else.** The same argument shows that in any simple group the only subnormal subgroups are $1$ and the group, and that for $n \ge 5$ the subnormal subgroups of $S_n$ are $1$, $A_n$ and $S_n$ ([[grp.permutations.an-simple]]). That is why a composition series of $S_n$ for $n \ge 5$ is forced ([[grp.series.composition-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.subnormal-series.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a finite group. Prove that the following are equivalent.

(i) Every subgroup of $G$ is subnormal in $G$.
(ii) For every prime $p$, a Sylow $p$-subgroup of $G$ is normal in $G$.
(iii) $G$ is the internal direct product of its Sylow subgroups, one for each prime dividing $|G|$.

<details>
<summary>Solution</summary>

Let $p_1, \dots, p_k$ be the distinct primes dividing $|G|$.

*(i) implies (ii).* A Sylow $p$-subgroup has order coprime to its index. If it is subnormal, it is normal by [[grp.series.subnormal-coprime-index-normal]] (or by Exercise 11(c)).

*(ii) implies (iii).* For each $i$ let $P_i$ be a Sylow $p_i$-subgroup, normal by (ii), and so the only one ([[grp.sylow.normal-iff-unique]]). Products of normal subgroups are normal subgroups. By induction on $j$, the product $P_1 \cdots P_j$ has order $|P_1| \cdots |P_j|$: the intersection $(P_1 \cdots P_j) \cap P_{j+1}$ has order dividing both $|P_1| \cdots |P_j|$ and a power of $p_{j+1}$, which are coprime, so it is trivial, and the product formula gives the order. For $j = k$ the order is $|G|$, so $P_1 \cdots P_k = G$. In the same way $P_i \cap \prod_{l \ne i} P_l = 1$ for each $i$, since the two orders are coprime. A group that is the product of normal subgroups each meeting the product of the others only in $e$ is their internal direct product ([[grp.products.internal-product-of-many]]).

*(iii) implies (i).* Let $G = P_1 \times \cdots \times P_k$ internally, with $|P_i|$ a power of $p_i$, and let $H \le G$.

*Step 1: $H$ is the product of the subgroups $H \cap P_i$.* Let $h \in H$ and write $h = h_1 \cdots h_k$ with $h_i \in P_i$; the $h_i$ commute with one another. Let $n$ be the order of $h$, write $n = p_i^{a_i} q_i$ with $q_i$ coprime to $p_i$, and put $u = h^{q_i}$. Then $e = h^n = h_1^n \cdots h_k^n$, because the $h_l$ commute, and each $h_l^n$ lies in $P_l$; since an element of the internal direct product is written in only one way as a product of one element from each factor, $h_l^n = e$ for every $l$, so the order of $h_l$ divides $n$. For $l \ne i$ the order of $h_l$ is a power of $p_l$ dividing $n$, hence divides $q_i$, so $h_l^{q_i} = e$; thus $u = h_i^{q_i}$. Since $q_i$ is coprime to the order of $h_i$, some power of $h_i^{q_i}$ is $h_i$. So $h_i$ is a power of $u \in H$, and $h_i \in H \cap P_i$. Hence $H = (H \cap P_1) \cdots (H \cap P_k)$.

*Step 2: chains in each factor.* Each $H \cap P_i$ is a subgroup of the $p_i$-group $P_i$, so by Exercise 10 there is a chain $H \cap P_i = A_{i,t} \trianglelefteq A_{i,t-1} \trianglelefteq \cdots \trianglelefteq A_{i,0} = P_i$; repeating the last term of the shorter chains, all $k$ chains can be given the same length $t$.

*Step 3: multiply the chains.* Put $B_j = A_{1,j} A_{2,j} \cdots A_{k,j}$. Elements of different factors commute, so $B_j$ is a subgroup, and conjugating $a_1 \cdots a_k \in B_{j+1}$ by $b_1 \cdots b_k \in B_j$ (with $a_i \in A_{i,j+1}$ and $b_i \in A_{i,j}$) gives $(b_1 a_1 b_1^{-1}) \cdots (b_k a_k b_k^{-1}) \in B_{j+1}$. So $B_{j+1} \trianglelefteq B_j$, with $B_0 = G$ and $B_t = H$ by Step 1. So $H$ is subnormal. $\blacksquare$

The groups described are the finite nilpotent groups ([[grp.nilpotent.finite-characterisation]]), so this exercise proves one of their descriptions: a finite group is nilpotent if and only if every subgroup is subnormal.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** Splitting an element of a product of groups of coprime orders into its components by taking powers is also the proof of [[grp.abelian.primary-decomposition]] and of [[grp.products.crt]]; the climb by normalisers is [[grp.nilpotent.normaliser-condition]].

</details>

## Techniques in this lesson

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or push it into a quotient.** Used in [[grp.series.subnormal-closure-properties.proof-intersect-and-project]] (intersecting a chain with $K$, intersecting two chains, pushing a chain through a surjection, pulling one back), in Exercise 3 (the step of that proof) and in Exercise 8(a) (pushing a chain into $G/N$). Where else: [[grp.solvable.closure-properties]]; [[grp.series.composition-series]]; [[grp.series.schreier-refinement]].

**[[tech.combine-all-conjugates]]: generate a normal subgroup from all conjugates.** The normal closure is the subgroup generated by all conjugates; the theorem [[grp.series.normal-closure-series]] iterates it, and Proof B uses the description by generators for its monotonicity lemma. Used in Exercises 1, 5, 12 and 13, each of which computes normal closures from conjugates. Where else: [[grp.cosets.core]]; [[grp.series.minimal-normal-subgroup]]; [[grp.free.presentation]].

**[[tech.define-the-smallest-such-object]]: define the smallest (or largest) object of a kind.** The normal closure series is built from smallest normal subgroups containing $H$, and both proofs of [[grp.series.normal-closure-series]] turn on that minimality. [[grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup]] defines the largest normal $\pi$-subgroup by multiplying all normal $\pi$-subgroups. Where else: [[grp.cosets.core]]; [[grp.solvable.derived-subgroup]]; [[grp.nilpotent.fitting-subgroup]].

**[[tech.induct-along-a-series]]: induct on the length of a chain, one step at a time.** Both proofs of [[grp.series.subnormal-coprime-index-normal]] induct along a chain (Proof A on the length of a chain, Proof B on the defect) and handle the top or bottom step of a chain. Where else: [[grp.series.jordan-holder]]; [[grp.solvable.solvable-group]]; [[grp.nilpotent.normaliser-condition]].

**[[tech.pass-through-a-characteristic-subgroup]]: a characteristic subgroup of a normal subgroup is normal.** Both proofs of [[grp.series.subnormal-coprime-index-normal]] use it at every step of the chain ($H$ itself in Proof A, $O_\pi$ in Proof B); Exercise 9 puts the steps of Proof A in order. Exercise 2 is the failed version of the move, with "normal" where "characteristic" is needed. Where else: [[grp.homs.characteristic-subgroup]]; [[grp.sylow.order-pqr]]; [[grp.series.minimal-normal-subgroup]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Proof A of the coprime-index theorem squeezes the order of $KH/H$ between $|H|$ and $[G:H]$; Exercise 9 is that squeeze put in order; Exercise 15 squeezes the order of an intersection of subgroups of coprime orders. Where else: [[grp.sylow.order-pq]]; [[grp.products.crt]]; [[grp.products.internal-direct-product]].

**[[tech.show-normal-by-uniqueness]]: the only subgroup with an invariant property is characteristic.** Proof A of the coprime-index theorem and Exercise 9 show $H$ is the only subgroup of its order in the next term up; Exercise 11(c) shows a subnormal Sylow subgroup is the only Sylow subgroup. Where else: [[grp.sylow.normal-iff-unique]]; [[grp.sylow.order-pq]]; [[grp.foundations.subgroups-of-cyclic]].

**[[tech.search-the-small-groups-first]]: test on the standard small groups.** Exercise 4 (the least order at which normality fails to be transitive) and Exercise 8(b) (a product of two subnormal subgroups that is not a subgroup, found in $D_4$). The witnesses to the false statements were found the same way. Where else: [[grp.zoo.counterexamples]]; [[grp.zoo.d4]]; [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used for the three false statements that drop surjectivity, subnormality and coprimality from the theorems of this lesson. Where else: [[grp.actions.smallest-prime-index]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.lift-from-a-quotient]]: solve in $G/N$ and take the preimage.** Exercise 8(a). Where else: [[grp.homs.correspondence]]; [[grp.sylow.existence]].

**[[tech.climb-by-normalisers]]: climb from $H$ to $G$ through successive normalisers.** Exercise 10; Exercise 15 uses its result. Where else: [[grp.nilpotent.normaliser-condition]]; [[grp.pgroups.normalisers-grow]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]]: a Sylow subgroup meets a normal subgroup in a Sylow subgroup.** Exercise 11, applied once for each step of a chain. Where else: [[grp.sylow.frattini-argument]]; [[grp.solvable.hall-existence]].

**[[tech.tabulate-and-guess]]: compute small cases, then conjecture.** Exercise 12. Where else: [[grp.foundations.totient-sum]].

**[[tech.test-against-infinite-groups]]: try the statement in an infinite group.** Exercise 13, in the infinite dihedral group. Where else: [[grp.zoo.q-and-q-mod-z]]; [[grp.series.chain-conditions]].

**[[tech.argue-one-prime-at-a-time]]: split into $p$-parts and reassemble.** Exercise 15, (iii) implies (i). Where else: [[grp.abelian.primary-decomposition]]; [[grp.nilpotent.finite-characterisation]].

Exercises 2, 6, 7 and 14 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What this lesson uses.** Normal subgroups and normal closures ([[grp.cosets.normal-subgroup]], [[grp.cosets.normal-closure]]), images and preimages under homomorphisms ([[grp.homs.homomorphism]]), and for the coprime-index theorem quotient groups ([[grp.cosets.quotient-group]]), Lagrange's theorem ([[grp.cosets.lagrange]]), the multiplicativity of the index ([[grp.cosets.index-multiplicative]]), the product formula ([[grp.cosets.product-formula]]), the second isomorphism theorem ([[grp.homs.second-isomorphism]]) and characteristic subgroups ([[grp.homs.characteristic-subgroup]]). Exercise 8(a) uses the correspondence between subgroups of $G/N$ and subgroups of $G$ containing $N$ ([[grp.homs.correspondence]]); Exercises 10, 11 and 15 use that normalisers grow in $p$-groups and the Sylow theorems, cited where they are used.
- **What it contrasts with.** Normality is not transitive (the pair, and Exercise 2); subnormality is. A subnormal subgroup of a finite group is normal as soon as its order is coprime to its index, or its index is prime (Exercise 6), but not when its index is only a prime power.
- **What uses it.** Every later lesson of the cluster: a composition series ([[grp.series.composition-series]]) is a subnormal series with simple factors, and a chief series ([[grp.series.chief-series]]) is a normal series without repetition that has no proper refinement (in the sense defined here) which is again a normal series. Refinement and equivalence, defined here, are the language of [[grp.series.schreier-refinement]] and [[grp.series.jordan-holder]]. The chain conditions on subnormal subgroups appear in [[grp.series.chain-conditions]].
- **What it illuminates.** In a finite nilpotent group every subgroup is subnormal, and conversely (Exercise 15); this is one of the descriptions collected in [[grp.nilpotent.finite-characterisation]], and the climb by normalisers of Exercise 10 is [[grp.nilpotent.normaliser-condition]].
- **The same idea.** The proof of the closure theorem intersects a chain with a subgroup and pushes it through a surjection term by term, as [[grp.solvable.closure-properties]] does with the derived series.
- **Intersections.** The intersection of two subnormal subgroups is subnormal in any group, and so is the intersection of finitely many (part 3 of the closure theorem, proved above). An intersection of infinitely many subnormal subgroups need not be subnormal; Exercise 13 gives a witness in the infinite dihedral group and proves that none exists in a finite group.
- **Joins: stated, not proved.** The subgroup generated by two subnormal subgroups is subnormal in every finite group, a theorem of Wielandt that is deeper and is not proved in this cluster; in infinite groups it can fail.

## Check record

### First attack

**Attack.** On 4 December 2026 one attacker, a fresh agent given only this file and its script, re-derived every proof and solution, recomputed the counts (thirty subgroups of $S_4$, ten of $A_4$, sixteen of $D_6$ with exactly the seven normal ones subnormal) and ran the script. It raised 10 objections: 0 errors, 1 gap, 4 unclear, 5 nits. It found every statement, proof and stated answer correct. All 10 objections were accepted. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. Connections section, unclear. "Stated, not proved" listed the intersection of two subnormal subgroups and the failure for infinitely many, both of which the lesson proves (part 3 of the closure theorem; Exercise 13). Fixed: those two facts now sit in their own bullet, with where they are proved, and only Wielandt's theorem on joins, and its failure in infinite groups, remains under "Stated, not proved".
2. [[grp.series.refinement]], unclear. The indices $j_0 \le j_1 \le \cdots$ let a "refinement" drop a repeated term, against "inserting further subgroups" and against counting factors with multiplicity. Fixed: the indices are now strictly increasing, so the original series is a subsequence of the refinement term by term with multiplicity; the definition says that an inserted term may equal one already there, and why the refinement theorem needs this.
3. [[x.grp.series.subnormal-series.05]], gap. (a) applied Exercise 1 to all three double-transposition subgroups and all four subgroups of order $3$, though it treats one of each; (b) did not show the order-$2$ subgroups are not normal in $A_4$, nor that its list of subgroups of $A_4$ is complete; (c) did not state the defects. Fixed: (a) now passes from Exercise 1 to the conjugates by cycle type and part 4 of the closure theorem; (b) lists the ten subgroups of $A_4$ with a reason for each order, shows the order-$2$ subgroups are not normal, and moves the order-$3$ case to all four subgroups by conjugation in $S_4$; (c) states the defects and cites the subgroup list. The script now asserts the subgroup counts by order for $S_4$, $A_4$ and $D_6$, the two conjugacy classes of subgroups used in (a), the non-normality and defects in (b), and the defects in (c).
4. [[x.grp.series.subnormal-series.10]], unclear. "Is the bound attained?" was ambiguous: for $m = 0$ and $n \ge 2$ it never is, and the solution treated only $m = 1$. Fixed: the question is split into (b), showing the bound fails for $m = 0$, and (c), asking for $p = 2$ and each $n \ge 2$ for a subgroup of order $2$ of defect $n - 1$. The solution answers both and adds that the bound is attained for $m = n - 1$, $m = n$, and, for $p = 2$, every $m \ge 1$, with a proof. The script asserts these for $D_{2^k}$ with $k \le 5$, and the bound itself for every subgroup of $D_4$, $D_8$, $D_{16}$ and $Q_8$; the unit is now marked `script`.
5. [[grp.series.normal-closure-series.proof-induct-on-defect]], unclear. Filed as a proof of the theorem, it proves only the forward half of statement 4. Fixed: the heading and an opening sentence now say exactly what it proves and what it leaves to Proof A, and the comparison paragraph says the same.
6. [[x.grp.series.subnormal-series.13]], nit. "Show that no finite group has such a chain" told the reader the witness must be infinite. Fixed: that sentence is now part (b), "Can $G$ in (a) be finite? Prove your answer."
7. [[x.grp.series.subnormal-series.15]], nit. Step 1 asserted that the order of $h_l$ divides $n$ without a warrant. Fixed: the solution now derives $h_l^n = e$ from $h^n = h_1^n \cdots h_k^n = e$ and the uniqueness of the decomposition in an internal direct product.
8. [[grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup]], nit. The comparison said Exercise 11 reaches "a subnormal $p$-subgroup lies in the largest normal $p$-subgroup", but Exercise 11(b) gives containment in every Sylow $p$-subgroup. Fixed: the paragraph now proves that the intersection of the Sylow $p$-subgroups is $O_p(G)$, which closes the gap.
9. [[grp.series.subnormal-coprime-index-normal.proof-only-subgroup-of-its-order]], nit. "Induction on the defect" did not fit a step that produces a chain of length $d - 1$, which need not be a shortest one. Fixed: the induction is now on the length of a chain, stated as such, as in Exercise 9.
10. [[x.grp.series.subnormal-series.08]], nit. Marked `script`, but nothing checked (a). Answered and strengthened: the one concrete claim of the unit is the witness in (b), which the script asserts; (a) and (c) are general statements. The script now also asserts instances of (a) (for every subnormal $H$ and normal $N$ in six groups, $HN$ is subnormal with defect at most that of $H$), alongside its instances of (c). The mark `script` is kept on the strength of (b).

**Changed after the attack.** The text of these units changed: [[grp.series.refinement]], [[grp.series.normal-closure-series.proof-induct-on-defect]], [[grp.series.subnormal-coprime-index-normal.proof-only-subgroup-of-its-order]], [[grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup]], and Exercises 5, 10, 13 and 15; so did the Connections section, one sentence of "Techniques in this lesson" (on the induction in the coprime-index proofs), and the script's checks of Exercises 5, 8 and 10. The second attack, below, examined this changed text.

### Second attack

**Attack.** On 4 December 2026 a second attacker, a fresh agent of the session's own model given only this file and its script, examined every unit changed after the first attack and the Connections section, and confirmed that each of the ten fixes above resolves its objection. It found [[grp.series.refinement]], [[grp.series.normal-closure-series.proof-induct-on-defect]], both proofs of the coprime-index theorem and Exercises 5, 8, 10, 13 and 15 sound apart from the points below. It raised 5 new objections: 0 errors, 0 gaps, 1 unclear, 4 nits. All 5 were accepted and fixed. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. Connections section, unclear (close to an error). "A chief series is a normal series that cannot be refined by normal subgroups of $G$" is false under this lesson's definition of refinement, which lets an inserted term repeat an existing one, so every series has a refinement; and a chief series must also be without repetition (else $G \ge G \ge 1$ would qualify for simple $G$). Fixed: it now reads "a normal series without repetition that has no proper refinement (in the sense defined here) which is again a normal series", using the definition of a proper refinement in [[grp.series.refinement]].
2. [[x.grp.series.subnormal-series.10]], nit. Part (c), and the proof in "What else is true", relied on the lemma of Exercise 12, which comes later and at a higher level; not circular, but out of order. Fixed: (c) now states and proves the lemma (the conjugates of $s$ in $\langle r^a, s \rangle$ are the $r^{2aj}s$, which generate $\langle r^{2a}, s \rangle$) and derives the normal closure series of $\langle s \rangle$ in $D_{2^k}$ from it, noting that this is the case $n = 2^k$ of Exercise 12; "What else is true" now cites the lemma in (c). The script's checks of (c) are unchanged and still cover every concrete claim.
3. Connections section, nit. The bullet headed "Intersections and joins" spoke only of intersections. Fixed: it is now headed "Intersections", and the bullet on Wielandt's theorem is headed "Joins: stated, not proved".
4. Connections section, nit. "What this lesson uses" omitted quotient groups, the multiplicativity of the index and the product formula, all used in the coprime-index proofs, and Exercise 8(a) cited [[grp.homs.correspondence]], which was neither in that list nor in `assumes`. Fixed: the list now names all of these, with the correspondence for Exercise 8(a) and the $p$-group and Sylow results for Exercises 10, 11 and 15; [[grp.homs.correspondence]] is added to `assumes` with its reason.
5. [[grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup]], nit. That the intersection of the Sylow $p$-subgroups is normal needs only that a conjugate of a Sylow $p$-subgroup is again one; the conjugacy theorem is needed only to put $O_p(G)$ inside every Sylow $p$-subgroup. Fixed: the comparison now gives the order argument for normality and cites [[grp.sylow.conjugacy]] only for the other direction.

**Changed after the second attack.** The text of [[x.grp.series.subnormal-series.10]] (part (c) and "What else is true"), of the comparison paragraph after [[grp.series.subnormal-coprime-index-normal.proof-largest-normal-pi-subgroup]], of the Connections section and of `assumes` changed. This was the last round of attack: these changes have not been examined by a further attacker.

**Script.** `checks/subnormal_series.py` builds the groups $S_3$, $S_4$, $A_4$, $S_5$, $A_5$, $D_n$ for $n \le 32$, $Q_8$ and $D_4 \times C_3$ by hand and asserts:

- the pair: the normal closures in $D_4$ and $S_3$, the chain $\langle s \rangle \trianglelefteq V \trianglelefteq D_4$ and that $\langle s \rangle$ is not normal in $D_4$;
- the examples: the series of $S_4$ and its factors, the equivalent and non-equivalent series of $C_6$, $V_4$ and $D_4$, the ten subgroups of $D_4$ with six normal and four of defect $2$, and the Sylow $2$-subgroup of $D_6$ that is not subnormal;
- the witnesses to the five false statements, including the defect of $\langle s \rangle$ in $D_4$, $D_8$ and $D_{16}$ ($2$, $3$, $4$);
- the answers to Exercises 1, 2 (the witness), 4, 5 (with the subgroup counts by order of $S_4$, $A_4$ and $D_6$), 8(b), 10(b) and 10(c) (for $D_{2^k}$, $k \le 5$, including the defects of $\langle r^{2^j}, s \rangle$), 12 (for every $n \le 32$) and 14 (the normal closures of all cyclic subgroups of $S_5$ and $A_5$).

It also asserts instances of the three theorems, which do not earn the mark `script`: for every subgroup of $S_3$, $S_4$, $A_4$, $D_4$, $D_6$, $D_8$, $D_{16}$ and $Q_8$, the defect read from the normal closure series equals the least length of a chain found by search over all subgroups; intersections of subnormal subgroups in six of these groups are subnormal within the stated defect bounds; every subnormal subgroup of coprime order and index in them is normal; Exercise 8(a), that $HN$ is subnormal with defect at most that of $H$, and the inequality $[G:H] \ge 2^d$ of Exercise 8(c); the bound of Exercise 10(a) for every subgroup of $D_4$, $D_8$, $D_{16}$ and $Q_8$; and, for Exercise 15, that every subgroup of $D_4 \times C_3$ is subnormal and is the product of its $2$-part and its $3$-part.
