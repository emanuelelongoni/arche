---
id: lesson.grp.permutations.sign
title: The sign of a permutation
cluster: grp.permutations
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: Part 3 of the parity theorem, the lemma on its three forms, Proof D, the theorem on the sign of a permutation of any finite set, the uniqueness theorem and the solutions of Exercises 12, 16, 17 and 21 are about homomorphisms to the group with elements 1 and -1 or to other groups; they use that a homomorphism sends e to e, inverses to inverses and products to products. Part 3 of the theorem on any finite set (sgn composed with the numbering isomorphism), the converse in the proof of the uniqueness theorem (psi composed with sgn) and Exercises 17 and 21 use that a composite of two homomorphisms is one. (Exercise 4 proves the facts it needs from scratch.)
  - id: grp.permutations.cycle-decomposition
    reason: The count c(sigma) of cycles, fixed points included, is read from the decomposition into disjoint cycles; the proof of the sign formulas multiplies the signs of the disjoint cycles of sigma.
  - id: grp.permutations.disjoint-permutations-commute
    reason: Proof A of the parity theorem moves a transposition past a disjoint one.
  - id: grp.permutations.cycle-as-transpositions
    reason: The lemma that the three forms of the parity theorem are equivalent uses that every permutation of at least two points is a product of transpositions; the first proof of the sign of a cycle uses that a k-cycle is a product of k - 1 of them.
  - id: grp.permutations.generators-of-sn
    reason: The uniqueness theorem and the solution of Exercise 16 use that the transpositions generate S_n (part (i)).
  - id: grp.permutations.transposition-merges-or-splits
    reason: Proof B of the parity theorem, and Exercise 13, use that multiplying a permutation on the right by a transposition changes its number of cycles by exactly one.
  - id: grp.permutations.adjacent-length-is-inversions
    reason: Proof C of the parity theorem uses the lemma, proved in the proof of that theorem, that multiplying on the right by an adjacent transposition changes the number of inversions by exactly one; Proof C repeats its short reason.
  - id: grp.permutations.conjugation-relabels
    reason: Step 2 of Proof C of the parity theorem, Proof D and the solution of Exercise 14 conjugate a transposition into another by applying the conjugator to its entries.
  - id: grp.permutations.orbits-of-a-permutation
    reason: Part 4 of the proof of the theorem on the sign of a permutation of any finite set counts cycles, fixed points included, as orbits and carries the orbits along the numbering.
  - id: grp.permutations.sym-depends-only-on-cardinality
    reason: The theorem on the sign of a permutation of any finite set carries a permutation of X to one of {1, ..., N} by the isomorphism of that theorem.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The second proof of the sign of a cycle, the uniqueness theorem and Exercise 16 use that permutations of the same cycle type (all k-cycles, all transpositions) are conjugate in S_n.
  - id: grp.permutations.order-from-cycle-type
    reason: The solutions of Exercises 3 and 9 compute the order of a permutation as the least common multiple of its cycle lengths.
  - id: grp.permutations.count-by-cycle-type
    reason: The example of signs by cycle type and the solution of Exercise 2 count the permutations of each cycle type.
  - id: grp.permutations.squares-in-sn
    reason: The false statement that every even permutation is a square uses the criterion for a permutation to be a square, through the number of cycles of each even length.
  - id: grp.homs.kernel-normal
    reason: The second solution of Exercise 12 uses that a kernel is a normal subgroup.
  - id: grp.homs.first-isomorphism
    reason: The second solution of Exercise 12 reads off the index of a kernel from the size of the image.
  - id: grp.foundations.cyclic-group
    reason: The solution of Exercise 21 works with a generator of the cyclic group of non-zero residues modulo a prime.
  - id: grp.zoo.q8
    reason: Exercise 16 asks for the homomorphisms from S_n to the quaternion group; the solution uses that 1 and -1 are its only elements of order at most 2.
techniques: [tech.track-a-parity-invariant, tech.check-well-definedness, tech.let-the-group-act, tech.induct-on-word-length, tech.conjugate-by-relabelling, tech.pin-down-a-map-by-generator-images, tech.abelianise, tech.fibres-are-cosets, tech.average-over-the-group, tech.count-by-successive-choices, tech.work-cycle-by-cycle]
connections:
  - from: grp.permutations.sign.proof-count-cycles
    rel: uses
    to: grp.permutations.transposition-merges-or-splits
    reason: Proof B tracks (-1)^(n - c) along a product of transpositions, and each factor changes c by exactly one by that theorem.
  - from: grp.permutations.sign.proof-count-inversions
    rel: uses
    to: grp.permutations.adjacent-length-is-inversions
    reason: Proof C tracks (-1)^inv along a product of adjacent transpositions, using the lemma inside the proof of that theorem that each one changes inv by exactly one.
  - from: grp.permutations.sign.proof-count-cycles
    rel: same-idea-as
    to: grp.permutations.minimal-transposition-length
    reason: Both follow the number of cycles along a product of transpositions, one step at a time; the least length needs the size of the change, the parity theorem only its parity.
  - from: grp.permutations.sign-is-unique
    rel: uses
    to: grp.permutations.conjugacy-is-cycle-type
    reason: All transpositions are conjugate, so a homomorphism to an abelian group takes one value on all of them.
  - from: grp.permutations.alternating-group
    rel: uses
    to: grp.permutations.sign
    reason: The alternating group is the kernel of sgn, so it is a normal subgroup of index 2 once sgn is known to be a homomorphism onto a group of order 2.
  - from: grp.permutations.sign
    rel: illuminates
    to: grp.permutations.subgroup-half-even
    reason: Restricting sgn to a subgroup H gives a homomorphism onto {1, -1} or onto {1}; Exercise 12 proves the theorem this way and by a bijection.
  - from: grp.permutations.order-twice-odd
    rel: uses
    to: grp.permutations.sign-of-a-cycle
    reason: The proof finds the sign of left multiplication by an element of order 2^a from its cycles, an odd number of cycles of even length 2^a, each odd by the sign of a cycle.
  - from: grp.permutations.eg-sign-permutation-matrices
    rel: contrasts-with
    to: grp.permutations.sign.proof-act-on-the-difference-product
    reason: Both read the sign from an algebraic object on which permutations act; the determinant proves nothing new when det is defined by the Leibniz formula, which contains sgn, while the difference product needs nothing about signs.
checks:
  scripts: [checks/sign.py]
  attack: {date: 2026-12-05, objections: 30, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 re-read the 29 units changed after round 1 or touched by its gap objections"}
---

# The sign of a permutation

Throughout, $n \ge 1$ and $S_n$ is the group of permutations of the set $\lbrace 1, \dots, n \rbrace$. Products are read from right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$, so in $\sigma\tau$ the permutation $\tau$ acts first. A **transposition** $(a\,b)$, with $a \ne b$, swaps $a$ and $b$ and fixes every other point; it is its own inverse. The **adjacent transpositions** are $s_i = (i\;\,i{+}1)$ for $1 \le i \le n - 1$. For $\sigma \in S_n$, $c(\sigma)$ is the number of cycles of $\sigma$ **including its fixed points**, so $c(e) = n$, and the **row** of $\sigma$ is the list $\sigma(1)\ \sigma(2)\ \cdots\ \sigma(n)$. The group $\lbrace 1, -1 \rbrace$ is the set of these two integers under multiplication.

Every permutation of at least two points is a product of transpositions in many ways ([[grp.permutations.cycle-as-transpositions]]). The question of this lesson is what all those ways have in common.

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-sign-words-in-s3-and-s4 check=attacked,script -->
**Writing permutations of three and four points as products of transpositions.**

*Case 1: $S_3$.* Following each point from right to left confirms each of these factorisations:

$$\begin{aligned}
e &= (1\,2)(1\,2) = (1\,2)(1\,3)(1\,2)(2\,3),\\
(1\,2\,3) &= (1\,3)(1\,2) = (1\,2)(2\,3) = (1\,2)(1\,3)(2\,3)(1\,2),\\
(1\,2) &= (1\,2) = (1\,3)(2\,3)(1\,3).
\end{aligned}$$

For example, in $(1\,2)(1\,3)(1\,2)(2\,3)$ the point $1$ is fixed by $(2\,3)$, sent to $2$ by $(1\,2)$, fixed by $(1\,3)$ and sent back to $1$ by $(1\,2)$. A search through all $3 + 9 + 27 + 81 + 243 = 363$ products of one to five of the three transpositions of $S_3$ finds the identity and the two $3$-cycles only as products of $2$ or $4$ factors, and each transposition only as a product of $1$, $3$ or $5$ factors.

*Case 2: $S_4$.* Here

$$\begin{aligned}
(1\,2\,3\,4) &= (1\,4)(1\,3)(1\,2) = (1\,2)(1\,3)(3\,4)(1\,4)(2\,4),\\
(1\,2)(3\,4) &= (1\,2)(3\,4) = (1\,2)(1\,3)(3\,4)(1\,4).
\end{aligned}$$

A search through all $6 + 36 + 216 + 1296 + 7776 = 9330$ products of one to five of the six transpositions of $S_4$ reaches all $24$ permutations. It finds $(1\,2\,3\,4)$ only with $3$ or $5$ factors, the identity and $(1\,2)(3\,4)$ only with $2$ or $4$, and for every one of the $24$ permutations it finds the number of factors always even or always odd, never both.

**Prompt.** In both cases one permutation has many factorisations, of different lengths. Which feature of the length never changes? Is there a way to predict it from the permutation alone, without factorising? What would have to be proved for "even" and "odd" to be properties of a permutation rather than of the way it was written down?

<details>
<summary>What the two cases share</summary>

In both cases the lengths of the factorisations of one permutation differ, but their **parity** does not: $e$, $(1\,2\,3)$ and $(1\,2)(3\,4)$ come only from an even number of transpositions, and $(1\,2)$ and $(1\,2\,3\,4)$ only from an odd number. The parity can be predicted: it is the parity of $n - c(\sigma)$, the number of points minus the number of cycles. In $S_3$, $e$ has $3$ cycles, $(1\,2\,3)$ has $1$ and $(1\,2)$ has $2$ (the fixed point $3$ counts), giving $0$, $2$ and $1$. In $S_4$, $(1\,2\,3\,4)$ has $1$ cycle and $(1\,2)(3\,4)$ has $2$, giving $3$ and $2$.

A search, however long, only covers short products. What has to be proved is that **no** permutation is a product of an even number of transpositions and also of an odd number. Multiplying a factorisation of $\sigma$ by the reverse of another factorisation of $\sigma$ gives a factorisation of $e$ whose length is the sum of the two lengths, so it is enough to prove that the identity is never a product of an odd number of transpositions. That is the parity theorem below, and it is proved four ways.

</details>

## Statements

<!-- unit: kind=definition id=grp.permutations.inversions check=attacked -->
**Definition (inversions).** Let $\sigma \in S_n$. An **inversion** of $\sigma$ is a pair of positions $i < j$ with $\sigma(i) > \sigma(j)$: a pair of entries of the row that stand in the wrong order. The number of inversions is written $\mathrm{inv}(\sigma)$. It lies between $0$, for $e$ only, and $n(n-1)/2$, for the row $n\ \,n{-}1\ \cdots\ 1$ only. By [[grp.permutations.adjacent-length-is-inversions]], $\mathrm{inv}(\sigma)$ is the least number of adjacent transpositions whose product is $\sigma$.

<!-- unit: kind=definition id=grp.permutations.even-and-odd check=attacked,script -->
**Definition (even and odd permutations; the sign).** Let $\sigma \in S_n$. Two formulations are used, and the parity theorem [[grp.permutations.sign]] shows that they agree.

- *By factorisations.* $\sigma$ is **even** if it is a product of an even number of transpositions, and **odd** if it is a product of an odd number of transpositions. The identity is the product of no transpositions, so it is even; this is the only factorisation available when $n = 1$, where there are no transpositions. For $n \ge 2$ every permutation is a product of transpositions ([[grp.permutations.cycle-as-transpositions]]), so it is even or odd. For example $(1\,3\,4) = (1\,4)(1\,3)$ in $S_4$, so the $3$-cycle $(1\,3\,4)$ is even.
- *By the sign.* By part 2 of [[grp.permutations.sign]], no permutation is both even and odd. So the rule $\operatorname{sgn}(\sigma) = 1$ if $\sigma$ is even and $\operatorname{sgn}(\sigma) = -1$ if $\sigma$ is odd defines a function $\operatorname{sgn} : S_n \to \lbrace 1, -1 \rbrace$, the **sign**, and $\sigma$ is even exactly when $\operatorname{sgn}(\sigma) = 1$ and odd exactly when $\operatorname{sgn}(\sigma) = -1$. If $\sigma$ is a product of $m$ transpositions then $\operatorname{sgn}(\sigma) = (-1)^m$.

The same definitions make sense for a permutation of any finite set, with the transpositions of that set; [[grp.permutations.sign-on-a-finite-set]] shows that the sign is then well defined, multiplicative and computed by the same formula, whatever numbering of the set is used.

Which permutations are even is worked out in this lesson: cycles of odd length ([[grp.permutations.sign-of-a-cycle]]), and every permutation of odd order and every square (Exercise 3); every commutator is even too ([[grp.permutations.commutators-in-sn]]).

Before the parity theorem is proved, "even" and "odd" are properties of factorisations, and nothing yet rules out a permutation that is both. No proof in this lesson uses the sign before it has proved that it is well defined.

<!-- unit: kind=theorem id=grp.permutations.sign check=attacked -->
**Theorem (the parity theorem, and the sign homomorphism).** Let $n \ge 1$.

1. The identity of $S_n$ is not a product of an odd number of transpositions.
2. If $\sigma = \tau_1 \tau_2 \cdots \tau_m = \tau'_1 \tau'_2 \cdots \tau'_{m'}$ with $m, m' \ge 0$ and every $\tau_j$ and $\tau'_j$ a transposition, the empty product being $e$, then $m \equiv m' \pmod 2$. So the parity of the number of factors does not depend on the factorisation, and no permutation is both even and odd.
3. There is a homomorphism $\varepsilon : S_n \to \lbrace 1, -1 \rbrace$ with $\varepsilon(\tau) = -1$ for every transposition $\tau$.

Moreover the homomorphism of part 3 is unique: it is the sign $\operatorname{sgn}$ of [[grp.permutations.even-and-odd]], which is therefore a homomorphism with $\operatorname{sgn}(\tau) = -1$ for every transposition $\tau$, and which is onto $\lbrace 1, -1 \rbrace$ for $n \ge 2$.

The sign exists only once part 2 is known, so part 3 does not mention it. The lemma [[grp.permutations.parity-reduces-to-the-identity]] shows that for each $n$ the three parts follow from any one of them, and that they give the sentence after them. Proof A below proves part 1; Proofs B and C prove part 2; Proof D produces a homomorphism as in part 3 directly.

<!-- unit: kind=theorem id=grp.permutations.parity-reduces-to-the-identity check=attacked -->
**Lemma (the three forms of the parity theorem are equivalent).** Fix $n \ge 1$. Parts 1, 2 and 3 of [[grp.permutations.sign]] are equivalent. More precisely: part 1 implies part 2; part 2 implies part 1; part 2 implies that the rule $\sigma \mapsto (-1)^m$, where $\sigma$ is any product of $m \ge 0$ transpositions, is a well-defined function, the sign $\operatorname{sgn}$, and that $\operatorname{sgn}$ is a homomorphism sending every transposition to $-1$, onto $\lbrace 1, -1 \rbrace$ for $n \ge 2$, so that part 3 holds; and if some homomorphism $\varepsilon : S_n \to \lbrace 1, -1 \rbrace$ sends every transposition to $-1$, as in part 3, then part 2 holds and $\varepsilon = \operatorname{sgn}$.

<!-- unit: kind=theorem id=grp.permutations.sign-of-a-cycle check=attacked -->
**Theorem (the sign of a cycle).** A cycle of length $k \ge 1$ has sign $(-1)^{k-1}$. So a cycle of odd length is an even permutation and a cycle of even length is an odd permutation. In particular transpositions are odd and $3$-cycles are even.

<!-- unit: kind=theorem id=grp.permutations.sign-formulas check=attacked -->
**Theorem (three ways to compute the sign).** Let $\sigma \in S_n$, and let the cycles of $\sigma$, fixed points included, have lengths $\ell_1, \dots, \ell_c$, so that $c = c(\sigma)$ and $\ell_1 + \cdots + \ell_c = n$. Then

$$\operatorname{sgn}(\sigma) \;=\; \prod_{r=1}^{c} (-1)^{\ell_r - 1} \;=\; (-1)^{\,n - c(\sigma)} \;=\; (-1)^{\mathrm{inv}(\sigma)} .$$

In words: $\sigma$ is odd exactly when it has an odd number of cycles of even length; exactly when $n - c(\sigma)$ is odd; exactly when it has an odd number of inversions.

<!-- unit: kind=theorem id=grp.permutations.sign-on-a-finite-set check=attacked -->
**Theorem (the sign of a permutation of any finite set).** Let $X$ be a finite set with $N \ge 1$ elements, and call a permutation of $X$ that swaps two points of $X$ and fixes the rest a transposition of $X$. Let $\pi \in \operatorname{Sym}(X)$, and let $c(\pi)$ be its number of cycles on $X$, fixed points included.

1. The parity of the number of factors in a factorisation of $\pi$ into transpositions of $X$ does not depend on the factorisation. So $\operatorname{sgn}_X(\pi) = (-1)^m$, for any factorisation of $\pi$ into $m \ge 0$ transpositions of $X$, is well defined on $\operatorname{Sym}(X)$ (for $N \ge 2$ every permutation of $X$ has such a factorisation).
2. For every bijection $\beta : X \to \lbrace 1, \dots, N \rbrace$, $\operatorname{sgn}_X(\pi) = \operatorname{sgn}(\beta\pi\beta^{-1})$, the sign in $S_N$.
3. $\operatorname{sgn}_X : \operatorname{Sym}(X) \to \lbrace 1, -1 \rbrace$ is a homomorphism, $-1$ on every transposition of $X$.
4. $\operatorname{sgn}_X(\pi) = (-1)^{N - c(\pi)}$; equivalently, $\pi$ is odd exactly when it has an odd number of cycles of even length.

So the sign of a permutation of positions, residues, cards or subsets is found from its cycles alone, and no numbering of the set needs to be chosen. Where no confusion arises, $\operatorname{sgn}_X$ is written $\operatorname{sgn}$.

<!-- unit: kind=theorem id=grp.permutations.sign-is-unique check=attacked -->
**Theorem (homomorphisms to an abelian group; the sign is the only homomorphism onto $\lbrace 1, -1 \rbrace$).** Let $n \ge 2$, let $A$ be an abelian group with identity $1_A$, and let $\varphi : S_n \to A$ be a homomorphism. Put $a = \varphi((1\,2))$. Then $a^2 = 1_A$, $\varphi$ takes the value $a$ on every transposition, and

$$\varphi(\sigma) = \begin{cases} 1_A & \text{if } \sigma \text{ is even,} \\ a & \text{if } \sigma \text{ is odd.} \end{cases}$$

Conversely, for every $a \in A$ with $a^2 = 1_A$ this rule is a homomorphism. So the homomorphisms $S_n \to A$ correspond one to one to the elements $a$ of $A$ with $a^2 = 1_A$, and every one of them is $\psi \circ \operatorname{sgn}$ for a homomorphism $\psi : \lbrace 1, -1 \rbrace \to A$. In particular $\operatorname{sgn}$ is the only homomorphism from $S_n$ onto $\lbrace 1, -1 \rbrace$; the only other homomorphism $S_n \to \lbrace 1, -1 \rbrace$ is the trivial one.

## Proofs

<!-- unit: kind=proof id=grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation of=grp.permutations.parity-reduces-to-the-identity check=attacked -->
**Proof that the three forms are equivalent.**

*Idea.* Two factorisations of the same permutation, one of them read backwards, make a factorisation of the identity whose length is the sum of their lengths.

*Part 1 implies part 2.* Let $\sigma = \tau_1 \cdots \tau_m = \tau'_1 \cdots \tau'_{m'}$ with all factors transpositions. The inverse of a product is the product of the inverses in the reverse order, and each transposition is its own inverse, so $\sigma^{-1} = \tau'_{m'} \cdots \tau'_1$. Hence

$$e = \sigma^{-1}\sigma = \tau'_{m'} \cdots \tau'_2\, \tau'_1\, \tau_1 \tau_2 \cdots \tau_m ,$$

a product of $m + m'$ transpositions. By part 1, $m + m'$ is even, so $m \equiv m' \pmod 2$.

*Part 2 implies part 1.* The identity is the empty product, a product of $0$ transpositions, and part 2 allows $m' = 0$. So by part 2 every factorisation of $e$ into transpositions has an even number of factors.

*Part 2 gives the sign, a homomorphism; so part 3 holds.* For $n = 1$ the group $S_1$ has one element, $\operatorname{sgn}(e) = 1$, the map is a homomorphism, and there are no transpositions; nothing more is claimed. Let $n \ge 2$. Every $\sigma \in S_n$ is a product of transpositions ([[grp.permutations.cycle-as-transpositions]]), and by part 2 all its factorisations have lengths of one parity, so $\operatorname{sgn}(\sigma) = (-1)^m$ for any factorisation of length $m$; this is [[grp.permutations.even-and-odd]]. If $\sigma = \tau_1 \cdots \tau_m$ and $\pi = \tau'_1 \cdots \tau'_k$, then writing the two factorisations one after the other gives $\sigma\pi = \tau_1 \cdots \tau_m \tau'_1 \cdots \tau'_k$, so

$$\operatorname{sgn}(\sigma\pi) = (-1)^{m+k} = (-1)^m (-1)^k = \operatorname{sgn}(\sigma)\operatorname{sgn}(\pi) .$$

A transposition $\tau$ is a product of one transposition, itself, so $\operatorname{sgn}(\tau) = -1$. The map is onto because $\operatorname{sgn}(e) = 1$ and $\operatorname{sgn}((1\,2)) = -1$. So $\operatorname{sgn}$ is a homomorphism as in part 3, onto for $n \ge 2$.

*Part 3 implies part 2, and the homomorphism is the sign.* Let $\varepsilon$ be a homomorphism as in part 3 and $\sigma = \tau_1 \cdots \tau_m = \tau'_1 \cdots \tau'_{m'}$. Then $\varepsilon(\sigma) = \varepsilon(\tau_1) \cdots \varepsilon(\tau_m) = (-1)^m$, and in the same way $\varepsilon(\sigma) = (-1)^{m'}$. So $(-1)^m = (-1)^{m'}$, that is $m \equiv m' \pmod 2$. Then $\varepsilon(\sigma) = (-1)^m = \operatorname{sgn}(\sigma)$ for every $\sigma$ that is a product of transpositions, which for $n \ge 2$ is every $\sigma$ and for $n = 1$ is $\sigma = e$ as the empty product; so $\varepsilon = \operatorname{sgn}$. $\blacksquare$

*Uses.* [[grp.permutations.cycle-as-transpositions]], [[grp.homs.homomorphism]].
*Packaging.* Direct, implication by implication.

<!-- unit: kind=proof id=grp.permutations.sign.proof-identity-is-not-an-odd-product of=grp.permutations.sign check=attacked,script -->
**Proof A of the parity theorem: rewrite the factors until the identity visibly moves a point.**

*Idea.* Take a point $a$ of the first factor. Rewrite neighbouring pairs of factors, keeping the product and the number of factors, so that the last factor containing $a$ moves one place to the left at each step. Either two neighbouring factors cancel, which leaves a shorter odd product equal to $e$, or in the end $a$ occurs only in the first factor, and then the product moves $a$.

This proves part 1; the lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 2 and 3 and the sign.

For odd $m \ge 1$ let $P(m)$ be the statement: no product of $m$ transpositions in $S_n$ is the identity. We prove $P(m)$ for every odd $m$ by strong induction on $m$.

*Base.* A single transposition $(a\,b)$ sends $a$ to $b \ne a$, so it is not $e$. That is $P(1)$.

*Step.* Let $m \ge 3$ be odd, assume $P(m')$ for every odd $m' < m$, and suppose for a contradiction that $e = \tau_1 \tau_2 \cdots \tau_m$ with every $\tau_j$ a transposition. Let $a$ be one of the two points of $\tau_1$. Call the largest $k$ such that $\tau_k$ contains $a$ the *position* of $a$; it exists because $\tau_1$ contains $a$.

*If the position of $a$ is $1$.* Then $\tau_1 = (a\,b)$ for some $b \ne a$, and no other factor contains $a$. Reading the product from the right, $\tau_m, \dots, \tau_2$ each fix $a$ and then $\tau_1$ sends $a$ to $b$. So the product sends $a$ to $b \ne a$ and is not $e$: a contradiction.

*If the position of $a$ is $k \ge 2$.* Write $\tau_k = (a\,x)$. The factor $\tau_{k-1}$ contains both $a$ and $x$, or neither, or $x$ and not $a$, or $a$ and not $x$. These are the four cases.

1. $\tau_{k-1} = (a\,x)$. Then $\tau_{k-1}\tau_k = e$. Deleting these two factors writes $e$ as a product of $m - 2$ transpositions, and $m - 2$ is odd and at least $1$. That contradicts $P(m - 2)$.
2. $\tau_{k-1} = (u\,v)$ with $u, v$ both different from $a$ and $x$. Disjoint permutations commute ([[grp.permutations.disjoint-permutations-commute]]), so $(u\,v)(a\,x) = (a\,x)(u\,v)$. Replace the pair $\tau_{k-1}\tau_k$ by $(a\,x)(u\,v)$.
3. $\tau_{k-1} = (x\,u)$ with $u \ne a$. Then $(x\,u)(a\,x) = (a\,u)(u\,x)$. Both sides are the $3$-cycle $(a\,u\,x)$. On the left, reading from the right: $a \mapsto x \mapsto u$, $u \mapsto u \mapsto x$, $x \mapsto a \mapsto a$. On the right: $a \mapsto a \mapsto u$, $u \mapsto x \mapsto x$, $x \mapsto u \mapsto a$. Every other point is fixed by all four transpositions. Replace the pair by $(a\,u)(u\,x)$.
4. $\tau_{k-1} = (a\,u)$ with $u \ne x$. Then $(a\,u)(a\,x) = (a\,x)(x\,u)$. Both sides are the $3$-cycle $(a\,x\,u)$. On the left: $a \mapsto x \mapsto x$, $x \mapsto a \mapsto u$, $u \mapsto u \mapsto a$. On the right: $a \mapsto a \mapsto x$, $x \mapsto u \mapsto u$, $u \mapsto x \mapsto a$. Replace the pair by $(a\,x)(x\,u)$.

In cases 2, 3 and 4 the new product is still $e$ and still has $m$ factors, because only two neighbouring factors were replaced by two factors with the same product. The new factor in place $k - 1$ contains $a$; the new factor in place $k$, which is $(u\,v)$, $(u\,x)$ or $(x\,u)$, does not; and the factors after place $k$ are unchanged and do not contain $a$. So the position of $a$ is now $k - 1$. The first factor still contains $a$: it is unchanged if $k - 1 \ge 2$, and it is the new factor in place $k - 1$ if $k - 1 = 1$.

Repeat. Each repetition lowers the position of $a$ by one, so after at most $k - 1$ repetitions either case 1 occurs, contradicting $P(m-2)$, or the position of $a$ is $1$, which was shown impossible. Either way the assumption $e = \tau_1 \cdots \tau_m$ fails. So $P(m)$ holds. $\blacksquare$

*Uses.* [[grp.permutations.disjoint-permutations-commute]], [[grp.permutations.parity-reduces-to-the-identity]]; otherwise only the rule for multiplying permutations.
*Packaging.* Strong induction on the odd number of factors; inside the step, a contradiction reached by a descent on the position of $a$.

<!-- unit: kind=proof id=grp.permutations.sign.proof-count-cycles of=grp.permutations.sign check=attacked -->
**Proof B of the parity theorem: follow the number of cycles.**

*Idea.* Each transposition changes the number of cycles by exactly one, so it flips the parity of $n - c$. Starting from $e$, where $n - c = 0$, the parity of $n - c(\sigma)$ therefore records the parity of the number of factors in any factorisation of $\sigma$.

This proves part 2. Let $\sigma = \tau_1 \tau_2 \cdots \tau_m$ with every $\tau_j$ a transposition. Put $\pi_0 = e$ and $\pi_j = \pi_{j-1}\tau_j$ for $1 \le j \le m$, so that $\pi_m = \sigma$. By [[grp.permutations.transposition-merges-or-splits]], multiplying on the right by a transposition changes the number of cycles by exactly one: $c(\pi_j) = c(\pi_{j-1}) \pm 1$. Hence

$$(-1)^{n - c(\pi_j)} = -\,(-1)^{n - c(\pi_{j-1})} \qquad (1 \le j \le m).$$

Since $c(\pi_0) = c(e) = n$, induction on $j$ gives $(-1)^{n - c(\pi_j)} = (-1)^j$, and for $j = m$

$$(-1)^m = (-1)^{\,n - c(\sigma)} .$$

The right-hand side depends only on $\sigma$. So two factorisations of $\sigma$, of lengths $m$ and $m'$, have $(-1)^m = (-1)^{m'}$, which is part 2. The lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 1 and 3 and the sign, and the display shows $\operatorname{sgn}(\sigma) = (-1)^{n - c(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.transposition-merges-or-splits]], [[grp.permutations.parity-reduces-to-the-identity]].
*Packaging.* Direct: a quantity with two values that every factor flips, followed by induction on the number of factors.

<!-- unit: kind=proof id=grp.permutations.sign.proof-count-inversions of=grp.permutations.sign check=attacked -->
**Proof C of the parity theorem: follow the number of inversions.**

*Idea.* An adjacent transposition changes the number of inversions by exactly one, and every transposition is a product of an odd number of adjacent ones. So every transposition flips the parity of the number of inversions.

This proves part 2. For $\pi \in S_n$ write $\varepsilon(\pi) = (-1)^{\mathrm{inv}(\pi)}$.

*Step 1: an adjacent transposition flips $\varepsilon$.* Let $1 \le i \le n - 1$. For positions $p < q$ other than the pair $i, i+1$ we have $s_i(p) < s_i(q)$, because $s_i$ exchanges two neighbouring positions and keeps every other position on the same side of both. Since $(\pi s_i)(q) = \pi(s_i(q))$, such a pair $(p, q)$ is an inversion of $\pi s_i$ exactly when $(s_i(p), s_i(q))$ is an inversion of $\pi$, and $(p, q) \mapsto (s_i(p), s_i(q))$ is a bijection from the pairs other than $(i, i+1)$ to themselves. The pair $(i, i+1)$ is an inversion of $\pi s_i$ exactly when $\pi(i+1) > \pi(i)$, that is, exactly when it is not an inversion of $\pi$. So $\mathrm{inv}(\pi s_i) = \mathrm{inv}(\pi) \pm 1$ and $\varepsilon(\pi s_i) = -\varepsilon(\pi)$. This is the lemma inside the proof of [[grp.permutations.adjacent-length-is-inversions]].

*Step 2: every transposition is a product of an odd number of adjacent ones.* Let $1 \le a < b \le n$ and put $w = s_a s_{a+1} \cdots s_{b-2}$, with $w = e$ when $b = a + 1$. Applying $w$ to $b - 1$, the factor $s_{b-2}$ acts first and sends $b - 1$ to $b - 2$, then $s_{b-3}$ sends $b - 2$ to $b - 3$, and so on, until $s_a$ sends $a + 1$ to $a$; so $w(b - 1) = a$. No factor of $w$ moves $b$, so $w(b) = b$. By [[grp.permutations.conjugation-relabels]], $w\, s_{b-1}\, w^{-1} = (w(b-1)\;\, w(b)) = (a\,b)$, that is,

$$(a\,b) = s_a s_{a+1} \cdots s_{b-2}\; s_{b-1}\; s_{b-2} \cdots s_{a+1} s_a ,$$

a product of $(b - 1 - a) + 1 + (b - 1 - a) = 2(b - a) - 1$ adjacent transpositions. Applying Step 1 once for each of these factors, $\varepsilon(\pi\,(a\,b)) = (-1)^{2(b-a)-1}\varepsilon(\pi) = -\varepsilon(\pi)$ for every $\pi \in S_n$.

*Step 3.* Let $\sigma = \tau_1 \cdots \tau_m$ with every $\tau_j$ a transposition, and put $\pi_0 = e$, $\pi_j = \pi_{j-1}\tau_j$. By Step 2, $\varepsilon(\pi_j) = -\varepsilon(\pi_{j-1})$, and $\varepsilon(e) = 1$ because $e$ has no inversions. By induction on $j$, $\varepsilon(\pi_j) = (-1)^j$, so $(-1)^m = (-1)^{\mathrm{inv}(\sigma)}$, which depends only on $\sigma$. That is part 2. The lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 1 and 3 and the sign, and the equation $(-1)^m = (-1)^{\mathrm{inv}(\sigma)}$ then reads $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.adjacent-length-is-inversions]] (the lemma in its proof, repeated in Step 1), [[grp.permutations.conjugation-relabels]], [[grp.permutations.parity-reduces-to-the-identity]].
*Packaging.* Direct: as in Proof B, a quantity with two values that every factor flips, with a reduction from all transpositions to adjacent ones.

<!-- unit: kind=proof id=grp.permutations.sign.proof-act-on-the-difference-product of=grp.permutations.sign check=attacked -->
**Proof D of the parity theorem: let permutations act on a polynomial.**

*Idea.* Permuting the variables of the polynomial $\Delta = \prod_{i<j}(x_j - x_i)$ can only change its sign. The sign it acquires is multiplicative, because permuting variables is an action of $S_n$, and a transposition changes it.

This proves part 3 directly, by producing a homomorphism $\varepsilon$ as there. Let $\mathbb{Z}[x_1, \dots, x_n]$ be the ring of polynomials in $n$ variables with integer coefficients.

*The action.* For $\sigma \in S_n$ and a polynomial $f$, let $\sigma \cdot f$ be the polynomial obtained from $f$ by putting $x_{\sigma(k)}$ in place of $x_k$, for every $k$ at the same time:

$$(\sigma \cdot f)(x_1, \dots, x_n) = f(x_{\sigma(1)}, \dots, x_{\sigma(n)}) .$$

So $\sigma \cdot x_k = x_{\sigma(k)}$. A substitution of this kind preserves sums and products and fixes every integer. We check that $\sigma \cdot (\tau \cdot f) = (\sigma\tau) \cdot f$. On a variable,

$$\sigma \cdot (\tau \cdot x_k) = \sigma \cdot x_{\tau(k)} = x_{\sigma(\tau(k))} = (\sigma\tau) \cdot x_k ,$$

because $\tau \cdot x_k$ is the variable with index $\tau(k)$, and $\sigma$ replaces the variable with index $\tau(k)$ by the one with index $\sigma(\tau(k))$. The two maps $f \mapsto \sigma \cdot (\tau \cdot f)$ and $f \mapsto (\sigma\tau) \cdot f$ both preserve sums and products and fix integers, and they agree on every variable. Every polynomial is built from integers and variables by sums and products, so the two maps agree on every polynomial. Also $e \cdot f = f$. So this is a left action of $S_n$ on polynomials. (The care is needed. When $f$ is written as $f(x_1, \dots, x_n)$, the variable in the $k$-th argument place of $\tau \cdot f$ is $x_{\tau(k)}$, and $\sigma$ acts on its index $\tau(k)$. Applying $\sigma$ to the argument place $k$ instead would give $x_{\tau(\sigma(k))}$, and with that error the rule would look like a right action. Exercise 15 is about this.)

*Permuting the variables of $\Delta$.* Let

$$\Delta = \prod_{1 \le i < j \le n} (x_j - x_i) ,$$

with $\Delta = 1$ when $n = 1$. Since $\sigma \cdot$ preserves products,

$$\sigma \cdot \Delta = \prod_{1 \le i < j \le n} \big(x_{\sigma(j)} - x_{\sigma(i)}\big) .$$

Fix a pair $i < j$ and let $p < q$ be the numbers $\sigma(i), \sigma(j)$ in increasing order. The factor $x_{\sigma(j)} - x_{\sigma(i)}$ is $x_q - x_p$ if $\sigma(i) < \sigma(j)$, and $-(x_q - x_p)$ if $\sigma(i) > \sigma(j)$, that is, if $(i, j)$ is an inversion of $\sigma$. The rule sending the two-element set $\lbrace i, j \rbrace$ to $\lbrace \sigma(i), \sigma(j) \rbrace$ is a bijection from the set of two-element subsets of $\lbrace 1, \dots, n \rbrace$ to itself, with inverse given by $\sigma^{-1}$. So as $(i, j)$ runs over the pairs, $x_q - x_p$ runs over the factors of $\Delta$, each exactly once, and

$$\sigma \cdot \Delta = (-1)^{\mathrm{inv}(\sigma)}\, \Delta .$$

Write $\varepsilon(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$, so that $\sigma \cdot \Delta = \varepsilon(\sigma)\Delta$.

*$\varepsilon$ is a homomorphism.* For $\sigma, \tau \in S_n$,

$$\varepsilon(\sigma\tau)\,\Delta = (\sigma\tau) \cdot \Delta = \sigma \cdot (\tau \cdot \Delta) = \sigma \cdot \big(\varepsilon(\tau)\Delta\big) = \varepsilon(\tau)\,(\sigma \cdot \Delta) = \varepsilon(\tau)\,\varepsilon(\sigma)\,\Delta ,$$

using the action, then that $\sigma \cdot$ preserves products and fixes the integer $\varepsilon(\tau)$. The polynomial $\Delta$ is not zero: putting $x_k = k$ for every $k$ gives the product of the positive integers $j - i$. Polynomials with integer coefficients have no zero divisors, so $\Delta$ can be cancelled: $\varepsilon(\sigma\tau) = \varepsilon(\sigma)\varepsilon(\tau)$.

*$\varepsilon$ is $-1$ on transpositions.* Let $n \ge 2$. The row of $(1\,2)$ is $2\ 1\ 3\ \cdots\ n$, whose only inversion is the pair of positions $1, 2$; so $\varepsilon((1\,2)) = -1$. For any transposition $(a\,b)$ choose $\pi \in S_n$ with $\pi(1) = a$ and $\pi(2) = b$; by [[grp.permutations.conjugation-relabels]], $\pi\,(1\,2)\,\pi^{-1} = (a\,b)$. The values of $\varepsilon$ are numbers, which commute, so

$$\varepsilon((a\,b)) = \varepsilon(\pi)\,\varepsilon((1\,2))\,\varepsilon(\pi^{-1}) = \varepsilon((1\,2))\,\varepsilon(\pi\pi^{-1}) = \varepsilon((1\,2))\,\varepsilon(e) = -1 .$$

So $\varepsilon$ is a homomorphism $S_n \to \lbrace 1, -1 \rbrace$ that sends every transposition to $-1$, which is part 3. For $n = 1$ the trivial map serves, and $\varepsilon$ is that map. By the lemma [[grp.permutations.parity-reduces-to-the-identity]], part 2 holds and $\varepsilon = \operatorname{sgn}$; then part 1 follows. As a by-product, $\sigma \cdot \Delta = \operatorname{sgn}(\sigma)\,\Delta$ and $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.conjugation-relabels]], [[grp.permutations.parity-reduces-to-the-identity]], [[grp.homs.homomorphism]].
*Packaging.* Direct: an action on a set of polynomials, read off on one element with two possible images.

**Comparing the four proofs.** All four prove the same theorem, but they rest on three ideas.

- *Proof A* uses nothing but the rule for multiplying permutations. It never mentions $n$, so it works word for word for permutations of an infinite set that move only finitely many points. It gives no formula for the sign, and it is the longest: the induction is there only to deal with cancellation, and the four rewriting rules must each be checked.
- *Proofs B and C* are one idea with two different counters ([[tech.track-a-parity-invariant]]): find a number attached to each permutation that every generator changes by exactly one (the number of cycles; the number of inversions), and read the parity of the length of a word from it. B needs the merge-or-split theorem and works with all transpositions at once; C needs only the easier count for adjacent transpositions, and pays for it with the factorisation of $(a\,b)$ in Step 2. Each delivers a formula for the sign, $(-1)^{n - c(\sigma)}$ and $(-1)^{\mathrm{inv}(\sigma)}$, and B is in effect the proof of [[grp.permutations.minimal-transposition-length]] with the size of each change forgotten.
- *Proof D* is the second idea ([[tech.let-the-group-act]]): find an object on which the group acts and which has exactly two possible images, $\Delta$ and $-\Delta$. Multiplicativity then comes from the action axiom without any work, and the only computation is on one transposition. Of the three ideas it is the one that recurs most widely: an alternating multilinear form changes sign when two of its arguments are exchanged, and the determinant is built on that behaviour. The determinant of a permutation matrix gives the same homomorphism, with the warning recorded in [[grp.permutations.eg-sign-permutation-matrices]].

Proof A is the only one that proves part 1 head on; the others prove part 2 or part 3 and reach part 1, and the sign, through the lemma.

<!-- unit: kind=proof id=grp.permutations.sign-of-a-cycle.proof-write-the-cycle-as-transpositions of=grp.permutations.sign-of-a-cycle check=attacked -->
**First proof of the sign of a cycle: count the transpositions.**

*Idea.* A $k$-cycle is a product of $k - 1$ transpositions.

A cycle of length $1$ is the identity, whose sign is $1 = (-1)^0$. Let $k \ge 2$. By [[grp.permutations.cycle-as-transpositions]], $(a_1\,a_2\,\cdots\,a_k) = (a_1\,a_k)(a_1\,a_{k-1}) \cdots (a_1\,a_2)$, a product of $k - 1$ transpositions. By [[grp.permutations.even-and-odd]] and the parity theorem [[grp.permutations.sign]], its sign is $(-1)^{k-1}$. $\blacksquare$

*Uses.* [[grp.permutations.cycle-as-transpositions]], [[grp.permutations.sign]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.sign-of-a-cycle.proof-count-the-inversions-of-a-standard-cycle of=grp.permutations.sign-of-a-cycle check=attacked -->
**Second proof of the sign of a cycle: count inversions on one representative.**

*Idea.* Conjugate permutations have the same sign, so it is enough to find the sign of one $k$-cycle, and the row of $(1\,2\,\cdots\,k)$ has exactly $k - 1$ inversions.

The sign is a homomorphism to a commutative group, so for $\pi, \sigma \in S_n$

$$\operatorname{sgn}(\pi\sigma\pi^{-1}) = \operatorname{sgn}(\pi)\operatorname{sgn}(\sigma)\operatorname{sgn}(\pi)^{-1} = \operatorname{sgn}(\sigma) .$$

All $k$-cycles in $S_n$ have the same cycle type, so they are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), and all have the sign of $\gamma = (1\,2\,\cdots\,k)$. The row of $\gamma$ is $2\ 3\ \cdots\ k\ 1\ \,k{+}1\ \cdots\ n$. Its inversions are the pairs of positions $(i, k)$ with $i < k$, since $\gamma(i) = i + 1 > 1 = \gamma(k)$. There are no others: the entries in positions $1, \dots, k - 1$ increase; the entries in positions $k + 1, \dots, n$ increase and are larger than every earlier entry; and the entry $1$ in position $k$ is smaller than every later one. So $\mathrm{inv}(\gamma) = k - 1$, and by Proof C or Proof D of [[grp.permutations.sign]], $\operatorname{sgn}(\gamma) = (-1)^{\mathrm{inv}(\gamma)} = (-1)^{k-1}$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.sign.proof-count-inversions]] (for $\operatorname{sgn} = (-1)^{\mathrm{inv}}$), [[grp.permutations.sign]].
*Packaging.* Direct: reduce to one representative of a conjugacy class.

The first proof uses a factorisation and the second a count. The second shows, from conjugation invariance alone, that the sign depends only on the cycle type, so that one representative of each type is enough; it still needs a formula, $\operatorname{sgn} = (-1)^{\mathrm{inv}}$, to evaluate that representative. The first two formulas of [[grp.permutations.sign-formulas]] then follow from multiplicativity, one cycle at a time; the third, $(-1)^{\mathrm{inv}}$, comes from Proof C or Proof D, not from the cycles.

<!-- unit: kind=proof id=grp.permutations.sign-formulas.proof-evaluate-on-a-cycle of=grp.permutations.sign-formulas check=attacked -->
**Proof of the three formulas: evaluate on cycles.**

*Idea.* The sign is multiplicative, a permutation is the product of its cycles, and the sign of a cycle is known.

By [[grp.permutations.cycle-decomposition]], $\sigma = \gamma_1 \gamma_2 \cdots \gamma_c$, where $\gamma_r$ is the cycle of $\sigma$ of length $\ell_r$; a cycle of length $1$ is the identity and may be included in the product without changing it. The sign is a homomorphism ([[grp.permutations.sign]], the sentence after part 3) and $\operatorname{sgn}(\gamma_r) = (-1)^{\ell_r - 1}$ by [[grp.permutations.sign-of-a-cycle]], so

$$\operatorname{sgn}(\sigma) = \prod_{r=1}^{c} (-1)^{\ell_r - 1} = (-1)^{\sum_r (\ell_r - 1)} = (-1)^{\,n - c} ,$$

because the lengths add up to $n$. The product $\prod_r (-1)^{\ell_r - 1}$ is $-1$ exactly when an odd number of its factors are $-1$, that is, when an odd number of the $\ell_r$ are even. The third formula, $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$, was shown in Step 3 of [[grp.permutations.sign.proof-count-inversions]], and again in [[grp.permutations.sign.proof-act-on-the-difference-product]]. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.sign]], [[grp.permutations.sign-of-a-cycle]] (either proof), [[grp.permutations.sign.proof-count-inversions]].
*Packaging.* Direct: split into cycles and multiply.

The formula $(-1)^{n - c(\sigma)}$ also comes straight out of Proof B, without the cycles being taken one at a time.

<!-- unit: kind=proof id=grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering of=grp.permutations.sign-on-a-finite-set check=attacked -->
**Proof of the sign on a finite set: number the set.**

*Idea.* A numbering $\beta$ of $X$ turns permutations of $X$ into permutations of $\lbrace 1, \dots, N \rbrace$, transpositions into transpositions and cycles into cycles of the same length, and respects products. So everything known for $S_N$ carries over, and the result cannot depend on $\beta$ because no step of the definition mentions $\beta$.

Fix a bijection $\beta : X \to \lbrace 1, \dots, N \rbrace$ and put $\Phi(\pi) = \beta\pi\beta^{-1}$. By [[grp.permutations.sym-depends-only-on-cardinality]], $\Phi : \operatorname{Sym}(X) \to S_N$ is an isomorphism; its inverse is $\rho \mapsto \beta^{-1}\rho\beta$.

*Cycles go to cycles.* Let $(x_1\,\cdots\,x_k)$ be a cycle of $X$, with $k \ge 2$. For each $i$, $\Phi\big((x_1\,\cdots\,x_k)\big)$ sends $\beta(x_i)$ to $\beta(x_{i+1})$ (indices modulo $k$), because $\beta^{-1}$ takes $\beta(x_i)$ back to $x_i$; a point not of the form $\beta(x_i)$ is $\beta(y)$ for a $y$ outside the cycle, and goes to $\beta(y)$. So $\Phi\big((x_1\,\cdots\,x_k)\big) = (\beta(x_1)\,\cdots\,\beta(x_k))$. With $k = 2$: $\Phi$ sends each transposition of $X$ to a transposition of $\lbrace 1, \dots, N \rbrace$, and $\Phi^{-1}$ does the reverse, by the same computation with $\beta^{-1}$.

*Part 1.* If $\pi = t_1 \cdots t_m$ with each $t_j$ a transposition of $X$, then $\Phi(\pi) = \Phi(t_1) \cdots \Phi(t_m)$, a product of $m$ transpositions in $S_N$. So two factorisations of $\pi$, of lengths $m$ and $m'$, give two factorisations of $\Phi(\pi)$ of the same lengths, and part 2 of [[grp.permutations.sign]] gives $m \equiv m' \pmod 2$. For $N \ge 2$, $\Phi(\pi)$ is a product of transpositions ([[grp.permutations.cycle-as-transpositions]]), and applying $\Phi^{-1}$ factor by factor writes $\pi$ as a product of as many transpositions of $X$.

*Part 2.* By the computation in part 1, $\operatorname{sgn}(\Phi(\pi)) = (-1)^m = \operatorname{sgn}_X(\pi)$. The bijection $\beta$ was arbitrary, and $\operatorname{sgn}_X$ was defined without it, so this holds for every $\beta$.

*Part 3.* $\operatorname{sgn}_X = \operatorname{sgn} \circ \Phi$ by part 2, a composite of two homomorphisms. A transposition of $X$ is a product of one transposition, so its sign is $-1$.

*Part 4.* The cycles of a permutation of a finite set, fixed points included, are its orbits ([[grp.permutations.orbits-of-a-permutation]], part 3, and [[grp.permutations.cycle-decomposition]], part 3), so $c(\pi)$ is the number of orbits of $\pi$ on $X$ and the lengths of its cycles are the sizes of those orbits. Since $\Phi$ is a homomorphism, $\Phi(\pi)^j = \Phi(\pi^j) = \beta\pi^j\beta^{-1}$ for every integer $j$, so

$$\Phi(\pi)^j\big(\beta(x)\big) = \beta\big(\pi^j(x)\big) \qquad (x \in X,\ j \in \mathbb{Z}) .$$

Hence $\beta$ maps the orbit $\lbrace \pi^j(x) : j \in \mathbb{Z} \rbrace$ of $x$ under $\pi$ onto the orbit of $\beta(x)$ under $\Phi(\pi)$, and, being injective, it keeps its size. Every point of $\lbrace 1, \dots, N \rbrace$ is $\beta(x)$ for some $x$, so every orbit of $\Phi(\pi)$ is the image of an orbit of $\pi$, and different orbits of $\pi$, being disjoint, have disjoint images. So $\beta$ matches the orbits of $\pi$ one to one with those of $\Phi(\pi)$, sizes kept, fixed points included: $\Phi(\pi)$ has $c(\pi)$ cycles with the same lengths as those of $\pi$. By [[grp.permutations.sign-formulas]] in $S_N$, $\operatorname{sgn}_X(\pi) = \operatorname{sgn}(\Phi(\pi)) = (-1)^{N - c(\pi)}$, and $\Phi(\pi)$, hence $\pi$, is odd exactly when it has an odd number of cycles of even length. $\blacksquare$

*Uses.* [[grp.permutations.sym-depends-only-on-cardinality]], [[grp.permutations.cycle-as-transpositions]], [[grp.permutations.orbits-of-a-permutation]], [[grp.permutations.cycle-decomposition]], [[grp.permutations.sign]], [[grp.permutations.sign-formulas]], [[grp.homs.homomorphism]].
*Packaging.* Direct: transport of structure along a bijection.

That $\operatorname{sgn}(\beta\pi\beta^{-1})$ does not depend on $\beta$ can also be seen directly, without part 1: two numberings $\beta, \beta'$ give $\beta'\pi\beta'^{-1} = \kappa\,(\beta\pi\beta^{-1})\,\kappa^{-1}$ with $\kappa = \beta'\beta^{-1} \in S_N$, and conjugate permutations have the same sign (Exercise 3(e)). So $\operatorname{sgn}(\beta\pi\beta^{-1})$ could even serve as the definition of $\operatorname{sgn}_X(\pi)$. That is the same idea in another packaging: a change of numbering is a conjugation.

<!-- unit: kind=proof id=grp.permutations.sign-is-unique.proof-transpositions-are-conjugate-and-generate of=grp.permutations.sign-is-unique check=attacked -->
**Proof that the sign is the only one: transpositions are conjugate and generate.**

*Idea.* A homomorphism to an abelian group is constant on each conjugacy class. All transpositions form one class and they generate $S_n$, so one value fixes the whole homomorphism.

*One value on all transpositions.* All transpositions have the same cycle type, so each is conjugate to $(1\,2)$ ([[grp.permutations.conjugacy-is-cycle-type]]): $\tau = \pi (1\,2) \pi^{-1}$ for some $\pi$. Since $A$ is abelian, $\varphi(\tau) = \varphi(\pi)\,a\,\varphi(\pi)^{-1} = a$.

*$a^2 = 1_A$.* $a^2 = \varphi((1\,2))\varphi((1\,2)) = \varphi((1\,2)^2) = \varphi(e) = 1_A$.

*The formula.* Every $\sigma \in S_n$ is a product of transpositions, $\sigma = \tau_1 \cdots \tau_m$ ([[grp.permutations.generators-of-sn]], part (i)). Then $\varphi(\sigma) = a^m$, which is $1_A$ when $m$ is even and $a$ when $m$ is odd, because $a^2 = 1_A$. By the parity theorem [[grp.permutations.sign]] the parity of $m$ is that of $\sigma$.

*Conversely.* Let $a \in A$ with $a^2 = 1_A$, and let $\psi : \lbrace 1, -1 \rbrace \to A$ send $1$ to $1_A$ and $-1$ to $a$. Checking the four products, $\psi$ is a homomorphism; the only one that needs the hypothesis is $\psi((-1)(-1)) = \psi(1) = 1_A = a^2 = \psi(-1)\psi(-1)$. So $\psi \circ \operatorname{sgn}$ is a homomorphism, as a composite of two, and it is the rule of the theorem. Two different $a$ give homomorphisms with different values at $(1\,2)$. So the homomorphisms $S_n \to A$ correspond one to one to the solutions of $a^2 = 1_A$.

With $A = \lbrace 1, -1 \rbrace$ both elements satisfy $a^2 = 1$: $a = 1$ gives the trivial homomorphism and $a = -1$ gives $\operatorname{sgn}$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.generators-of-sn]], [[grp.permutations.sign]], [[grp.homs.homomorphism]].
*Packaging.* Direct: a homomorphism is fixed by its values on a generating set, and here all the generators are conjugate.

No second proof with a different idea is given here. Another route goes through the alternating group: a homomorphism to an abelian group kills every commutator, and the commutators generate $A_n$ ([[grp.permutations.commutators-in-sn]]), so the kernel contains $A_n$, which has index $2$. That route needs the next lesson.

## Examples and false neighbours

<!-- unit: kind=example id=grp.permutations.eg-sign-s3-by-inversions check=attacked,script -->
**Example (the six elements of $S_3$ by inversions).** For each permutation, its row, its inversions (as pairs of positions), and the sign $(-1)^{\mathrm{inv}}$:

| Permutation | Row | Inversions | $\mathrm{inv}$ | Sign |
|---|---|---|---|---|
| $e$ | $1\ 2\ 3$ | none | $0$ | $1$ |
| $(1\,2)$ | $2\ 1\ 3$ | $(1,2)$ | $1$ | $-1$ |
| $(2\,3)$ | $1\ 3\ 2$ | $(2,3)$ | $1$ | $-1$ |
| $(1\,2\,3)$ | $2\ 3\ 1$ | $(1,3)$, $(2,3)$ | $2$ | $1$ |
| $(1\,3\,2)$ | $3\ 1\ 2$ | $(1,2)$, $(1,3)$ | $2$ | $1$ |
| $(1\,3)$ | $3\ 2\ 1$ | $(1,2)$, $(1,3)$, $(2,3)$ | $3$ | $-1$ |

The three transpositions are odd and the identity and the two $3$-cycles are even, as [[grp.permutations.sign-of-a-cycle]] says. The transposition $(1\,3)$ has three inversions, not one: the number of inversions is not the number of transpositions in a factorisation, only its parity is forced. Here $(1\,3) = (1\,2)(2\,3)(1\,2)$, a product of three adjacent transpositions, and no product of fewer adjacent ones equals it ([[grp.permutations.adjacent-length-is-inversions]]).

<!-- unit: kind=example id=grp.permutations.eg-sign-by-cycle-type check=attacked,script -->
**Example (the sign of every cycle type in $S_5$ and $S_6$).** By [[grp.permutations.sign-formulas]] the sign depends only on the cycle type, and a permutation is odd exactly when it has an odd number of cycles of even length. The type is written with exponents for repeated lengths, so $2^2\,1$ means two $2$-cycles and a fixed point; the number of permutations of each type is from [[grp.permutations.count-by-cycle-type]].

| Type in $S_5$ | Number | Sign | | Type in $S_6$ | Number | Sign |
|---|---|---|---|---|---|---|
| $1^5$ | $1$ | $1$ | | $1^6$ | $1$ | $1$ |
| $2\,1^3$ | $10$ | $-1$ | | $2\,1^4$ | $15$ | $-1$ |
| $2^2\,1$ | $15$ | $1$ | | $2^2\,1^2$ | $45$ | $1$ |
| $3\,1^2$ | $20$ | $1$ | | $2^3$ | $15$ | $-1$ |
| $3\,2$ | $20$ | $-1$ | | $3\,1^3$ | $40$ | $1$ |
| $4\,1$ | $30$ | $-1$ | | $3\,2\,1$ | $120$ | $-1$ |
| $5$ | $24$ | $1$ | | $3^2$ | $40$ | $1$ |
| | | | | $4\,1^2$ | $90$ | $-1$ |
| | | | | $4\,2$ | $90$ | $1$ |
| | | | | $5\,1$ | $144$ | $1$ |
| | | | | $6$ | $120$ | $-1$ |

The even permutations number $1 + 15 + 20 + 24 = 60$ in $S_5$ and $1 + 45 + 40 + 40 + 90 + 144 = 360$ in $S_6$: half of $120$ and half of $720$. The type $4\,2$ is even although neither of its cycles is: two odd cycles make an even permutation.

<!-- unit: kind=example id=grp.permutations.eg-sign-difference-product-n3 check=attacked,script -->
**Example (the difference product for three variables).** For $n = 3$,

$$\Delta = (x_2 - x_1)(x_3 - x_1)(x_3 - x_2) .$$

Under $(1\,2)$, which puts $x_2$ for $x_1$ and $x_1$ for $x_2$,

$$(1\,2) \cdot \Delta = (x_1 - x_2)(x_3 - x_2)(x_3 - x_1) = -\Delta ,$$

since the first factor is the negative of $x_2 - x_1$ and the other two are the factors $x_3 - x_1$ and $x_3 - x_2$ of $\Delta$ in the other order. Under $(1\,2\,3)$, which puts $x_2$ for $x_1$, $x_3$ for $x_2$ and $x_1$ for $x_3$,

$$(1\,2\,3) \cdot \Delta = (x_3 - x_2)(x_1 - x_2)(x_1 - x_3) = (x_3 - x_2) \cdot \big(-(x_2 - x_1)\big) \cdot \big(-(x_3 - x_1)\big) = \Delta .$$

Two factors change sign, matching the two inversions of $(1\,2\,3)$ in the table of $S_3$ above.

<!-- unit: kind=example id=grp.permutations.eg-sign-reversal check=attacked -->
**Example (the reversal).** Let $\omega_n \in S_n$ be the reversal $i \mapsto n + 1 - i$, with row $n\ \,n{-}1\ \cdots\ 1$. Every pair of positions is an inversion, so $\mathrm{inv}(\omega_n) = n(n-1)/2$. Its cycles are the transpositions $(i\;\,n{+}1{-}i)$ for $i < (n+1)/2$, together with the fixed point $(n+1)/2$ when $n$ is odd, so $\omega_n$ is a product of $\lfloor n/2 \rfloor$ disjoint transpositions and $n - c(\omega_n) = \lfloor n/2 \rfloor$. Both formulas of [[grp.permutations.sign-formulas]] must give the same parity, and they do: $n(n-1)/2$ and $\lfloor n/2 \rfloor$ are both even when $n \equiv 0$ or $1 \pmod 4$ and both odd when $n \equiv 2$ or $3 \pmod 4$. (Write $n = 4q + r$ with $0 \le r \le 3$; then $n(n-1)/2$ is $2q(4q-1)$, $2q(4q+1)$, $(4q+1)(2q+1)$ or $(2q+1)(4q+3)$, and $\lfloor n/2 \rfloor$ is $2q$, $2q$, $2q+1$ or $2q+1$.) So $\omega_n$ is even exactly when $n \equiv 0$ or $1 \pmod 4$: the reversals of $4$ and $5$ points are even, those of $6$ and $7$ points are odd.

<!-- unit: kind=example id=grp.permutations.eg-sign-quarter-turn check=attacked,script -->
**Example (a quarter turn of a face of a Rubik's cube).** The cube has $8$ corner pieces and $12$ edge pieces that move; the centres of the faces stay where they are. Ignore which way round a piece sits and record only where each piece is. A quarter turn of one face moves the four corners of that face round a $4$-cycle and the four edges of that face round another $4$-cycle, and leaves the other pieces in place. Signs of permutations of these sets of positions are read from their cycles ([[grp.permutations.sign-on-a-finite-set]]). On the $8$ corner positions it is a $4$-cycle, so it is odd; on the $12$ edge positions it is a $4$-cycle, so it is odd; on all $20$ positions it is a product of two $4$-cycles, so it is even.

So after any sequence of face turns the permutation of the corners and the permutation of the edges have the same sign. A half turn is two quarter turns, and a quarter turn in either direction moves the corners and the edges of its face round $4$-cycles, so it is odd on both sets by part 4 of [[grp.permutations.sign-on-a-finite-set]]. The permutation of the corners after a sequence of turns is the product of the permutations made by the turns, and so is that of the edges; by part 3 of that theorem each sign is the product of the signs of the quarter turns, so both are $(-1)^q$, where $q$ is the number of quarter turns. A position reached from the solved cube by exchanging two corners, with every other piece in its place, has corner sign $-1$ and edge sign $1$, so no sequence of face turns reaches it.

<!-- unit: kind=example id=grp.permutations.eg-sign-permutation-matrices check=attacked -->
**Example, with a caution (the determinant of a permutation matrix).** For $\sigma \in S_n$ let $P_\sigma$ be the $n \times n$ matrix whose $j$-th column is the standard basis vector $e_{\sigma(j)}$, so that $P_\sigma e_j = e_{\sigma(j)}$. Then $P_\sigma P_\tau e_j = P_\sigma e_{\tau(j)} = e_{\sigma(\tau(j))} = P_{\sigma\tau} e_j$ for every $j$, so $P_\sigma P_\tau = P_{\sigma\tau}$ and $\sigma \mapsto P_\sigma$ is a homomorphism to the invertible matrices. For a transposition $\tau$, $P_\tau$ is the identity matrix with two columns exchanged, so $\det P_\tau = -1$. Since the determinant is multiplicative, $\sigma \mapsto \det P_\sigma$ is a homomorphism to $\lbrace 1, -1 \rbrace$ that is $-1$ on transpositions, and by the lemma [[grp.permutations.parity-reduces-to-the-identity]] it is $\operatorname{sgn}$.

*The caution.* This is a proof of the parity theorem only if the determinant, its multiplicativity and its change of sign under an exchange of columns were established without the sign. If $\det$ is defined by the Leibniz formula $\det M = \sum_{\pi \in S_n} \operatorname{sgn}(\pi)\, M_{\pi(1),1} \cdots M_{\pi(n),n}$, the sign is part of the definition, and the proofs of those two properties use that $\operatorname{sgn}$ is well defined and multiplicative: the argument is circular. It becomes a proof when the determinant is built another way, for example defined by expansion along the first column, one size at a time, and shown to be multilinear and alternating and multiplicative from that definition.

<!-- unit: kind=false-statement id=grp.permutations.false-even-order-means-odd check=attacked,script -->
**False: "a permutation of even order is odd."**

*Why it is tempting.* A transposition has order $2$ and is odd, a $4$-cycle has order $4$ and is odd, and in $S_3$ the elements of even order are exactly the odd ones.

*Witness.* $(1\,2)(3\,4)$ in $S_4$ has order $2$ and is a product of two transpositions, so it is even.

*Where the argument fails.* The order is the least common multiple of the cycle lengths, while the sign multiplies one factor $-1$ for each cycle of even length. One cycle of even length makes the order even; only an odd number of them makes the permutation odd. The statement "odd order implies even" does hold: a permutation of odd order has only cycles of odd length, so it is even (Exercise 3(a)).

<!-- unit: kind=false-statement id=grp.permutations.false-even-length-cycle-is-even check=attacked,script -->
**False: "a cycle of even length is an even permutation."**

*Why it is tempting.* The words match, and the length of a cycle is the obvious number to attach to it.

*Witness.* The transposition $(1\,2)$ in $S_2$ is a cycle of length $2$ and is odd; so is the $4$-cycle $(1\,2\,3\,4)$.

*Where the argument fails.* The parity of a cycle is that of the number of transpositions needed to write it, which is one less than its length ([[grp.permutations.sign-of-a-cycle]]). Even length means odd permutation, and odd length means even permutation.

<!-- unit: kind=false-statement id=grp.permutations.false-sign-is-parity-of-cycle-count check=attacked,script -->
**False: "$\operatorname{sgn}(\sigma) = (-1)^{c(\sigma)}$, where $c(\sigma)$ is the number of cycles."**

*Why it is tempting.* The correct formula $(-1)^{n - c(\sigma)}$ involves only the number of cycles, and for even $n$ the two agree.

*Witness.* The identity of $S_3$ has $c = 3$ cycles, all fixed points, so the formula gives $-1$, but the identity is even. The identity of $S_1$ fails in the same way.

*Where the argument fails.* $(-1)^{n - c} = (-1)^n (-1)^{c}$, so the false formula is right for every $\sigma$ when $n$ is even and wrong for every $\sigma$ when $n$ is odd. Counting the cycles is right; forgetting that the identity has $n$ of them is the error.

<!-- unit: kind=false-statement id=grp.permutations.false-every-even-permutation-is-a-square check=attacked,script -->
**False: "every even permutation is the square of a permutation."**

*Why it is tempting.* Every square is even ($\operatorname{sgn}(\pi^2) = \operatorname{sgn}(\pi)^2 = 1$), and for $n \le 5$ every even permutation is a square: a $3$-cycle is the square of its inverse, a $5$-cycle is the square of its cube, and a product of two disjoint transpositions $(a\,b)(c\,d)$ is the square of the $4$-cycle $(a\,c\,b\,d)$.

*Witness.* $\sigma = (1\,2\,3\,4)(5\,6)$ in $S_6$ is even, being a product of two cycles of even length, and it is not a square. By [[grp.permutations.squares-in-sn]], a permutation is a square exactly when, for each even length, it has an even number of cycles of that length; $\sigma$ has one cycle of length $4$. A search of $S_n$ for $n \le 6$ finds no other witness: for $n \le 5$ every even permutation is a square, and in $S_6$ the even permutations that are not squares are exactly those of type $4\,2$.

*Where the argument fails.* "Square implies even" holds because $\operatorname{sgn}$ is a homomorphism to a group in which every square is $1$. The converse would need the squares to fill a whole subgroup of index $2$, and the squares need not form a subgroup at all.

<!-- unit: kind=false-statement id=grp.permutations.false-parity-for-any-generating-set check=attacked,script -->
**False: "for any set of generators, the parity of the number of factors is determined by the element" (the hypothesis that the generators are transpositions, dropped).**

*Why it is tempting.* That is what the parity theorem says about transpositions, and its statement does not seem to use anything special about them.

*Witness.* Take the subgroup $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ of $S_3$ with the generating set of its two $3$-cycles. Then $(1\,2\,3) = (1\,3\,2)(1\,3\,2)$: one element is a product of one generator and also of two. Likewise $e = (1\,2\,3)(1\,3\,2) = (1\,2\,3)(1\,2\,3)(1\,2\,3)$, so the number of factors is not determined modulo $2$ or modulo $3$. (With the single generator $(1\,2\,3)$ the parity still fails: $(1\,2\,3) = (1\,2\,3)^4$, a product of one factor and of four, and $e$ is the empty product and also $(1\,2\,3)^3$. But now the length is determined modulo $3$: a product of $k$ factors is $(1\,2\,3)^k$, which depends only on $k$ modulo $3$, the order of $(1\,2\,3)$, and takes a different value for each residue.) Generating sets of the whole of $S_3$ fail too: with the generators $(1\,2)$ and $(1\,2\,3)$, which generate $S_3$, $e$ is the empty product and also $(1\,2\,3)^3$, a product of three.

*Where the argument fails.* Every proof of the parity theorem produces, or rests on, a homomorphism to $\lbrace 1, -1 \rbrace$ that sends each generator to $-1$ (the lemma [[grp.permutations.parity-reduces-to-the-identity]]). A homomorphism sends an element of order $3$ to an element whose order divides $3$, and in $\lbrace 1, -1 \rbrace$ that is $1$. So no such homomorphism exists for $3$-cycles, and the parity of the number of factors means nothing.

<!-- unit: kind=false-statement id=grp.permutations.false-every-hom-from-sn-factors-through-the-sign check=attacked,script -->
**False: "every homomorphism out of $S_n$ factors through the sign" (the hypothesis that the target is abelian, dropped from [[grp.permutations.sign-is-unique]]).**

*Why it is tempting.* The uniqueness theorem says it for every abelian target, with no other condition.

*Witness.* The identity map $S_3 \to S_3$ is a homomorphism. The identity and $(1\,2\,3)$ have the same sign but different images, so the map is not $\psi \circ \operatorname{sgn}$ for any $\psi$.

*Where the argument fails.* In the proof, $\varphi(\pi\tau\pi^{-1}) = \varphi(\pi)\varphi(\tau)\varphi(\pi)^{-1}$ equals $\varphi(\tau)$ only because the target is abelian. In $S_3$ the images of the three transpositions are three different elements.

## Exercises

<!-- unit: kind=exercise id=x.grp.permutations.sign.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $\sigma \in S_8$ have row $5\ 2\ 8\ 1\ 4\ 7\ 3\ 6$. Find $\operatorname{sgn}(\sigma)$ in four ways: (a) by counting inversions; (b) from the cycle type; (c) by writing $\sigma$ as a product of transpositions; (d) from $n - c(\sigma)$.

<details>
<summary>Solution</summary>

**Answer.** $\operatorname{sgn}(\sigma) = -1$ each time: $13$ inversions; cycle type $4\,3\,1$; five transpositions; $8 - 3 = 5$.

(a) Count, for each position, the later entries smaller than the entry there. Entry $5$ (position $1$): $2, 1, 4, 3$, so $4$. Entry $2$: $1$, so $1$. Entry $8$: $1, 4, 7, 3, 6$, so $5$. Entry $1$: none. Entry $4$: $3$, so $1$. Entry $7$: $3, 6$, so $2$. Entries $3$ and $6$: none. Total $4 + 1 + 5 + 1 + 2 = 13$, odd.

(b) Following points: $1 \mapsto 5 \mapsto 4 \mapsto 1$, $2 \mapsto 2$, $3 \mapsto 8 \mapsto 6 \mapsto 7 \mapsto 3$. So $\sigma = (1\,5\,4)(3\,8\,6\,7)$ with $2$ fixed. Exactly one cycle has even length, so $\sigma$ is odd.

(c) $(1\,5\,4) = (1\,4)(1\,5)$ and $(3\,8\,6\,7) = (3\,7)(3\,6)(3\,8)$, so $\sigma = (1\,4)(1\,5)(3\,7)(3\,6)(3\,8)$, five transpositions.

(d) $c(\sigma) = 3$ (two cycles and the fixed point $2$), so $n - c(\sigma) = 5$.

**Techniques.** None from the registry. Each part reads the sign off one of the formulas of [[grp.permutations.sign-formulas]] or off the definition [[grp.permutations.even-and-odd]].

**Where else.** The counts $13$ in (a), $5$ in (c) and $5$ in (d), and the single cycle of even length in (b), are not all equal; only their parities must agree; the least numbers of adjacent and of arbitrary transpositions are $13$ and $5$ by [[grp.permutations.adjacent-length-is-inversions]] and [[grp.permutations.minimal-transposition-length]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** List the cycle types of the even permutations in $S_7$. Then find the number of even permutations in $S_7$ by adding up the number of permutations of each type on your list.

<details>
<summary>Solution</summary>

**Answer.** Eight types: $1^7$, $3\,1^4$, $2^2\,1^3$, $5\,1^2$, $4\,2\,1$, $3^2\,1$, $3\,2^2$, $7$, with $1 + 70 + 105 + 504 + 630 + 280 + 210 + 720 = 2520$ permutations.

A permutation of $S_7$ is even exactly when $7 - c(\sigma)$ is even ([[grp.permutations.sign-formulas]]), that is, when it has an odd number $c$ of cycles, fixed points included: $c = 7, 5, 3$ or $1$. The cycle types with $7$ parts: $1^7$. With $5$ parts: $3\,1^4$ and $2^2\,1^3$. With $3$ parts: $5\,1^2$, $4\,2\,1$, $3^2\,1$, $3\,2^2$. With $1$ part: $7$.

The number of permutations of a type is $7!$ divided by the product, over the cycle lengths $k$ that occur, of $k^{m_k} m_k!$, where $m_k$ is the number of cycles of length $k$ ([[grp.permutations.count-by-cycle-type]]). This gives $5040/5040 = 1$; $5040/(3 \cdot 24) = 70$; $5040/(4 \cdot 2 \cdot 6) = 105$; $5040/(5 \cdot 2) = 504$; $5040/(4 \cdot 2) = 630$; $5040/(9 \cdot 2) = 280$; $5040/(3 \cdot 4 \cdot 2) = 210$; $5040/7 = 720$. The sum is $2520 = 7!/2$.

**Techniques.** None from the registry. The list is read off the formula $(-1)^{n - c}$ and the counts off the formula for the size of a cycle type.

**Where else.** That exactly half of $S_n$ is even for $n \ge 2$ is part of [[grp.permutations.alternating-group]]; Exercise 20 obtains it again by setting $x = 1$ in a polynomial identity. The same tally for $S_5$ and $S_6$ is [[grp.permutations.eg-sign-by-cycle-type]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each. Here $n \ge 2$ and $\sigma, \pi \in S_n$; a statement is true if it holds for every such $n$, $\sigma$ and $\pi$, and false if it fails for some.

(a) Every permutation of odd order is even.
(b) Every square $\pi^2$ is even.
(c) The product of two odd permutations is odd.
(d) If $\sigma^3$ is odd, then $\sigma$ is odd.
(e) $\pi\sigma\pi^{-1}$ and $\sigma$ have the same sign.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True. (e) True.

(a) Let $\sigma$ have odd order $d$. Then $1 = \operatorname{sgn}(e) = \operatorname{sgn}(\sigma^d) = \operatorname{sgn}(\sigma)^d$, and $(-1)^d = -1$ for odd $d$, so $\operatorname{sgn}(\sigma) = 1$. Another way: the order is the least common multiple of the cycle lengths ([[grp.permutations.order-from-cycle-type]]), so every cycle length divides the odd number $d$ and is odd, and every cycle of odd length is even ([[grp.permutations.sign-of-a-cycle]]).

(b) $\operatorname{sgn}(\pi^2) = \operatorname{sgn}(\pi)^2 = 1$, because $\operatorname{sgn}$ is a homomorphism.

(c) $(1\,2)$ and $(2\,3)$ are odd in $S_3$ and $(1\,2)(2\,3) = (1\,2\,3)$ is even: reading from the right, $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 3$, $3 \mapsto 2 \mapsto 1$. In general $\operatorname{sgn}(\sigma\pi) = (-1)(-1) = 1$ for odd $\sigma, \pi$: the product of two odd permutations is always even, so (c) fails for every $n \ge 2$; in $S_2$, $(1\,2)(1\,2) = e$.

(d) $\operatorname{sgn}(\sigma^3) = \operatorname{sgn}(\sigma)^3 = \operatorname{sgn}(\sigma)$, since $x^3 = x$ for $x = \pm 1$.

(e) $\operatorname{sgn}(\pi\sigma\pi^{-1}) = \operatorname{sgn}(\pi)\operatorname{sgn}(\sigma)\operatorname{sgn}(\pi)^{-1} = \operatorname{sgn}(\sigma)$, because the values commute.

**Techniques.** None from the registry. Each part applies the homomorphism property of [[grp.permutations.sign]] to a word in $\sigma$ and $\pi$, and (c) adds a witness.

**Where else.** Parts (a) and (b) are the even elements listed after [[grp.permutations.even-and-odd]], and squares of even elements are used in [[grp.permutations.an-has-no-subgroup-of-index-two]]; the converse-looking statement "even order implies odd" is false, [[grp.permutations.false-even-order-means-odd]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.04 form=prove marking=judged level=1 check=attacked -->
**Exercise 4.** Let $\varepsilon : S_n \to \lbrace 1, -1 \rbrace$ be any function with $\varepsilon(\sigma\tau) = \varepsilon(\sigma)\varepsilon(\tau)$ for all $\sigma, \tau \in S_n$; for example the function defined in Proof D by $\sigma \cdot \Delta = \varepsilon(\sigma)\Delta$. Prove that for all $\sigma, \tau \in S_n$:

(a) $\varepsilon(e) = 1$; (b) $\varepsilon(\sigma^{-1}) = \varepsilon(\sigma)$; (c) $\varepsilon(\tau\sigma\tau^{-1}) = \varepsilon(\sigma)$; (d) $\varepsilon(\sigma\tau) = \varepsilon(\tau\sigma)$.

<details>
<summary>Solution</summary>

Two facts about the group $\lbrace 1, -1 \rbrace$ are used: its elements commute, and each is its own inverse ($1 \cdot 1 = 1$ and $(-1)(-1) = 1$).

(a) $\varepsilon(e) = \varepsilon(e \cdot e) = \varepsilon(e)^2 = 1$, since the square of $\pm 1$ is $1$.

(b) $\varepsilon(\sigma)\varepsilon(\sigma^{-1}) = \varepsilon(\sigma\sigma^{-1}) = \varepsilon(e) = 1$ by (a). So $\varepsilon(\sigma^{-1})$ is the inverse of $\varepsilon(\sigma)$, which is $\varepsilon(\sigma)$ itself.

(c) $\varepsilon(\tau\sigma\tau^{-1}) = \varepsilon(\tau)\varepsilon(\sigma)\varepsilon(\tau^{-1}) = \varepsilon(\tau)\varepsilon(\sigma)\varepsilon(\tau) = \varepsilon(\sigma)\varepsilon(\tau)^2 = \varepsilon(\sigma)$, using (b) and then that the values commute.

(d) $\varepsilon(\sigma\tau) = \varepsilon(\sigma)\varepsilon(\tau) = \varepsilon(\tau)\varepsilon(\sigma) = \varepsilon(\tau\sigma)$. $\blacksquare$

**Techniques.** None from the registry. The solution applies the multiplicative property and uses that $\lbrace 1, -1 \rbrace$ is commutative with every element its own inverse.

**Where else.** Part (c) is the step "a homomorphism to an abelian group is constant on conjugacy classes" in [[grp.permutations.sign-is-unique.proof-transpositions-are-conjugate-and-generate]] and in Proof D, where it moves the value $-1$ from $(1\,2)$ to every transposition.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.05 form=find-flaw marking=rule level=1 check=attacked,script -->
**Exercise 5.** The following argument claims to show that $\varepsilon(\pi) = (-1)^{\mathrm{inv}(\pi)}$ is a homomorphism. Exactly one step is wrong. Which, and why?

1. Let $\sigma, \tau \in S_n$.
2. Every inversion of $\sigma\tau$ comes either from an inversion of $\sigma$ or from an inversion of $\tau$, so $\mathrm{inv}(\sigma\tau) = \mathrm{inv}(\sigma) + \mathrm{inv}(\tau)$.
3. Hence $\varepsilon(\sigma\tau) = (-1)^{\mathrm{inv}(\sigma) + \mathrm{inv}(\tau)} = (-1)^{\mathrm{inv}(\sigma)}(-1)^{\mathrm{inv}(\tau)} = \varepsilon(\sigma)\varepsilon(\tau)$.

<details>
<summary>Solution</summary>

**Answer.** Step 2. The number of inversions is not additive.

*Witness.* Take $\sigma = \tau = (1\,2)$ in $S_2$. Each has one inversion, but $\sigma\tau = e$ has none: $0 \ne 1 + 1$. An inversion of $\sigma$ can be undone by $\tau$, and then it is counted in $\mathrm{inv}(\sigma) + \mathrm{inv}(\tau)$ but is not an inversion of the product.

*What is true.* $\mathrm{inv}(\sigma\tau) \equiv \mathrm{inv}(\sigma) + \mathrm{inv}(\tau) \pmod 2$, and that is all step 3 needs. But this congruence is the statement that $\varepsilon$ is a homomorphism, so it cannot be assumed; it is proved in Proofs C and D of [[grp.permutations.sign]]. Step 3 is correct as an inference from step 2.

**Techniques.** None from the registry. The flaw is found by testing the claimed equation on the smallest case.

**Where else.** The same error, a count that is additive only modulo $2$, would break [[grp.permutations.sign.proof-count-cycles]] if the number of cycles were claimed to change by $+1$ at every step; [[grp.permutations.transposition-merges-or-splits]] says it changes by $+1$ or $-1$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.06 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness for each. Each statement is about every $n \ge 1$; it is true if it holds for every $n$, and false if it fails for some $n$.

(a) If $\sigma \in S_n$ is a product of $m$ transpositions and also of $m'$ transpositions, then $m - m'$ is even.
(b) If $\sigma \in S_n$ is a product of $m$ $3$-cycles and also of $m'$ $3$-cycles, then $m - m'$ is even.
(c) A product of $m$ cycles of length $4$ is even exactly when $m$ is even.
(d) A product of $k$ transpositions and any number of $3$-cycles, in any order, is even exactly when $k$ is even.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) This is part 2 of the parity theorem [[grp.permutations.sign]].

(b) It fails for $n = 3$ (and for every $n \ge 3$, with the same permutations). In $S_3$, $e = (1\,2\,3)(1\,3\,2)$, a product of two $3$-cycles, and $e = (1\,2\,3)(1\,2\,3)(1\,2\,3)$, a product of three, since $(1\,2\,3)$ has order $3$. Here $m - m' = -1$.

(c) Each $4$-cycle has sign $(-1)^3 = -1$ ([[grp.permutations.sign-of-a-cycle]]), so the product has sign $(-1)^m$, which is $1$ exactly when $m$ is even.

(d) Each transposition has sign $-1$ and each $3$-cycle sign $1$, so the product has sign $(-1)^k$ whatever the order of the factors.

**Techniques.** None from the registry. Each part applies the multiplicativity of the sign, and (b) gives a witness.

**Where else.** Part (b) is [[grp.permutations.false-parity-for-any-generating-set]]: a parity count needs a homomorphism to $\lbrace 1, -1 \rbrace$ sending each generator to $-1$, and none exists for $3$-cycles.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.07 form=compute marking=rule level=2 check=attacked -->
**Exercise 7.** Use the action of $S_n$ on polynomials from Proof D, $\sigma \cdot f = f(x_{\sigma(1)}, \dots, x_{\sigma(n)})$, and $\Delta = \prod_{i<j}(x_j - x_i)$.

(a) For $n = 4$, write out the image under $(1\,2)$ of each of the six factors of $\Delta$, and find $(1\,2) \cdot \Delta$.
(b) For $1 \le a < b \le n$, how many factors of $\Delta$ does $(a\,b)$ send to the negative of a factor of $\Delta$?
(c) What is $(a\,b) \cdot \Delta$?

<details>
<summary>Solution</summary>

**Answer.** (a) $(1\,2) \cdot \Delta = -\Delta$, with only the factor $x_2 - x_1$ changing sign. (b) $2(b - a) - 1$. (c) $-\Delta$.

(a) $(1\,2)$ puts $x_2$ for $x_1$ and $x_1$ for $x_2$. The factors go as follows: $x_2 - x_1 \mapsto x_1 - x_2 = -(x_2 - x_1)$; $x_3 - x_1 \mapsto x_3 - x_2$; $x_4 - x_1 \mapsto x_4 - x_2$; $x_3 - x_2 \mapsto x_3 - x_1$; $x_4 - x_2 \mapsto x_4 - x_1$; $x_4 - x_3 \mapsto x_4 - x_3$. The images are the six factors of $\Delta$, one of them negated, so $(1\,2) \cdot \Delta = -\Delta$.

(b) Write $\tau = (a\,b)$. The factor $x_j - x_i$ ($i < j$) goes to $x_{\tau(j)} - x_{\tau(i)}$, which is the negative of a factor of $\Delta$ exactly when $\tau(i) > \tau(j)$. Go through the pairs $i < j$.

- $i = a$, $j = b$: $\tau(a) = b > a = \tau(b)$. One pair.
- $i = a$, $a < j < b$: $\tau(a) = b > j = \tau(j)$. That is $b - a - 1$ pairs.
- $a < i < b$, $j = b$: $\tau(i) = i > a = \tau(b)$. Another $b - a - 1$ pairs.
- $i = a$ and $j > b$: $\tau(a) = b < j$. No.
- $i < a$ and $j \in \lbrace a, b \rbrace$: $\tau(i) = i < a \le \tau(j)$. No.
- $i = b$, $j > b$: $\tau(b) = a < j$. No.
- Neither $i$ nor $j$ in $\lbrace a, b \rbrace$: both are fixed. No.

So exactly $1 + 2(b - a - 1) = 2(b - a) - 1$ factors change sign. These pairs are the inversions of $\tau$, so $\mathrm{inv}((a\,b)) = 2(b - a) - 1$.

(c) The images of the factors are again the factors of $\Delta$, each once, because $\lbrace i, j \rbrace \mapsto \lbrace \tau(i), \tau(j) \rbrace$ is a bijection of the two-element subsets; an odd number of them carry a minus sign. So $(a\,b) \cdot \Delta = -\Delta$.

**Techniques.** None from the registry. The solution counts directly, case by case, where Proof D moves the value from $(1\,2)$ to $(a\,b)$ by conjugation.

**Where else.** The count $2(b - a) - 1$ is also the number of adjacent transpositions in the factorisation of $(a\,b)$ in [[grp.permutations.sign.proof-count-inversions]], as [[grp.permutations.adjacent-length-is-inversions]] says it must be; [[grp.permutations.eg-sign-difference-product-n3]] is part (a) for $n = 3$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Each rule below is a permutation of the integers modulo $m$ for the $m$ given. Is it even or odd?

(a) $x \mapsto x + 1$, with $m = 10$.
(b) $x \mapsto -x$, with $m = 11$; and with $m = 12$.
(c) $x \mapsto 3x$, with $m = 7$.
(d) $x \mapsto 2x + 1$, with $m = 9$.

<details>
<summary>Solution</summary>

**Answer.** (a) Odd. (b) Odd, and odd. (c) Odd. (d) Even.

Each rule is a permutation of a set of $m$ residues, and its sign is read from its cycles as for $S_m$ ([[grp.permutations.sign-on-a-finite-set]]).

(a) $0 \mapsto 1 \mapsto \cdots \mapsto 9 \mapsto 0$ is one cycle of length $10$, which has sign $(-1)^9 = -1$.

(b) $x \mapsto -x$ fixes $x$ exactly when $2x \equiv 0$, and otherwise swaps $x$ and $-x$. For $m = 11$ only $0$ is fixed and the other ten residues form $5$ transpositions: sign $(-1)^5 = -1$. For $m = 12$ the residues $0$ and $6$ are fixed and the other ten form $5$ transpositions: again $-1$.

(c) $0$ is fixed, and $1 \mapsto 3 \mapsto 2 \mapsto 6 \mapsto 4 \mapsto 5 \mapsto 1$ (the powers of $3$ modulo $7$) is a cycle of length $6$: sign $(-1)^5 = -1$.

(d) $0 \mapsto 1 \mapsto 3 \mapsto 7 \mapsto 6 \mapsto 4 \mapsto 0$ (for instance $2 \cdot 7 + 1 = 15 \equiv 6$ and $2 \cdot 4 + 1 = 9 \equiv 0$), a cycle of length $6$; then $2 \mapsto 5 \mapsto 2$, a transposition; and $8 \mapsto 17 \equiv 8$ is fixed. Sign $(-1)^5 (-1)^1 = 1$.

**Techniques.** [[tech.work-cycle-by-cycle]].

**Where else.** The sign of the cycles of multiplication modulo a prime is Exercise 21; the sign of translation by an element of a finite group is the heart of [[grp.permutations.order-twice-odd]]; the cycles of doubling modulo $7$ are [[grp.permutations.eg-cycles-out-shuffle-of-8]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) Find the least $n$ such that $S_n$ contains an even permutation of order $6$, with an example. (b) Find an odd permutation of order $6$ in $S_5$. (c) Find two odd permutations whose product is a $3$-cycle. (d) Find the least $n$ such that $S_n$ contains an even permutation of order $4$, with an example.

<details>
<summary>Solution</summary>

**Answer.** (a) $n = 7$, for instance $(1\,2\,3)(4\,5)(6\,7)$. (b) $(1\,2\,3)(4\,5)$. (c) $(1\,2)$ and $(2\,3)$. (d) $n = 6$, for instance $(1\,2\,3\,4)(5\,6)$.

The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]), and the permutation is odd exactly when it has an odd number of cycles of even length ([[grp.permutations.sign-formulas]]).

(a) Order $6$ needs a cycle of even length, and evenness then needs a second one, so an even permutation of order $6$ has at least two cycles of even length; their lengths divide $6$, so they are $2$ or $6$. It also needs a cycle whose length is divisible by $3$. If one of the even cycles has length $6$, that one serves, and $n \ge 6 + 2 = 8$. Otherwise there are at least two $2$-cycles and a $3$-cycle, and $n \ge 7$. The example $(1\,2\,3)(4\,5)(6\,7)$ has order $6$ and two cycles of even length.

(b) $(1\,2\,3)(4\,5)$ has order $\operatorname{lcm}(3, 2) = 6$ and one cycle of even length.

(c) $(1\,2)(2\,3) = (1\,2\,3)$, as in Exercise 3.

(d) Order $4$ needs a cycle of length divisible by $4$, and every cycle length divides the order $4$, so that cycle is a $4$-cycle; evenness needs a second cycle of even length; so $n \ge 6$. The example $(1\,2\,3\,4)(5\,6)$ has order $4$ and two cycles of even length.

**Techniques.** [[tech.work-cycle-by-cycle]].

**Where else.** Part (a) shows that no even permutation of six points has order $6$; the largest order of an element of $S_n$ is [[grp.permutations.landau-function]]. Part (d) is the witness of [[grp.permutations.false-every-even-permutation-is-a-square]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Number the positions in a deck of $52$ cards $0, 1, \dots, 51$ from the top. A perfect out-shuffle cuts the deck into the top $26$ and the bottom $26$ cards and interleaves them exactly, the top card staying on top. Is the out-shuffle, as a permutation of the $52$ positions, even or odd?

<details>
<summary>Solution</summary>

**Answer.** Odd.

*The rule.* The new order, by old positions, is $0, 26, 1, 27, \dots, 25, 51$. So the card in position $i \le 25$ moves to $2i$, and the card in position $26 + j$ (with $0 \le j \le 25$) moves to $2j + 1 = 2(26 + j) - 51$. Both say $i \mapsto 2i$ modulo $51$ for $0 \le i \le 50$, and position $51$ stays put.

*The cycles.* Sort the positions $0, \dots, 50$ by their common factor with $51 = 3 \cdot 17$.

- $0$ is fixed, and so is $51$.
- $17 \mapsto 34 \mapsto 68 - 51 = 17$: one transposition.
- The $32$ positions coprime to $51$. The powers of $2$ modulo $51$ are $2, 4, 8, 16, 32, 13, 26, 1$, so $2$ has order $8$ modulo $51$. For $u$ coprime to $51$, $2^k u \equiv u$ exactly when $2^k \equiv 1$ (cancel the invertible $u$), so every cycle has length $8$: four cycles.
- The $16$ positions $3k$ with $1 \le k \le 16$. Doubling sends $3k$ to $3 \cdot (2k \bmod 17)$, and $2^4 = 16 \equiv -1$, so $2$ has order $8$ modulo $17$; as before every cycle has length $8$: two cycles.

That accounts for $2 + 2 + 32 + 16 = 52$ positions. The shuffle has six cycles of length $8$, each odd, and one transposition. Its sign, read from its cycles ([[grp.permutations.sign-on-a-finite-set]]), is $(-1)^6 \cdot (-1) = -1$. Equivalently, $c = 9$ and $52 - 9 = 43$ is odd.

**Techniques.** [[tech.work-cycle-by-cycle]].

**Where else.** The out-shuffle of $8$ cards is [[grp.permutations.eg-cycles-out-shuffle-of-8]]; the order of $2$ modulo $51$, which is $8$, is also the number of out-shuffles that restore the deck. Exercise 21 finds the cycles of multiplication by a generator of the non-zero residues modulo a prime, where every non-zero residue is coprime to the modulus and no splitting is needed.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $\omega \in S_n$ be the reversal $i \mapsto n + 1 - i$ and $N = n(n-1)/2$. Prove that for every $\sigma \in S_n$:

(a) $\mathrm{inv}(\sigma^{-1}) = \mathrm{inv}(\sigma)$;
(b) $\mathrm{inv}(\sigma\omega) = N - \mathrm{inv}(\sigma) = \mathrm{inv}(\omega\sigma)$.

<details>
<summary>Solution</summary>

(a) Send an inversion $(i, j)$ of $\sigma$, with $i < j$ and $\sigma(i) > \sigma(j)$, to the pair $(p, q) = (\sigma(j), \sigma(i))$. Then $p < q$ and $\sigma^{-1}(p) = j > i = \sigma^{-1}(q)$, so $(p, q)$ is an inversion of $\sigma^{-1}$. The same rule applied to $\sigma^{-1}$ sends $(p, q)$ back to $(\sigma^{-1}(q), \sigma^{-1}(p)) = (i, j)$. So the rule is a bijection from the inversions of $\sigma$ to those of $\sigma^{-1}$, and the counts agree.

(b) *$\sigma\omega$.* Let $i < j$; then $\omega(i) > \omega(j)$. The pair $(i, j)$ is an inversion of $\sigma\omega$ when $\sigma(\omega(i)) > \sigma(\omega(j))$, that is, when the pair of positions $\omega(j) < \omega(i)$ is **not** an inversion of $\sigma$. The rule $\lbrace i, j \rbrace \mapsto \lbrace \omega(i), \omega(j) \rbrace$ is a bijection from the set of $N$ pairs to itself, with inverse given by $\omega^{-1} = \omega$. So the inversions of $\sigma\omega$ correspond to the pairs that are not inversions of $\sigma$, and $\mathrm{inv}(\sigma\omega) = N - \mathrm{inv}(\sigma)$.

*$\omega\sigma$.* $(i, j)$ is an inversion of $\omega\sigma$ when $\omega(\sigma(i)) > \omega(\sigma(j))$, that is, when $\sigma(i) < \sigma(j)$, since $\omega$ reverses order. So the inversions of $\omega\sigma$ are exactly the pairs that are not inversions of $\sigma$, and $\mathrm{inv}(\omega\sigma) = N - \mathrm{inv}(\sigma)$. $\blacksquare$

In terms of rows: the row of $\sigma\omega$ is the row of $\sigma$ read backwards, and the row of $\omega\sigma$ is the row of $\sigma$ with each entry $k$ replaced by $n + 1 - k$.

**Techniques.** None from the registry. Each part matches two sets of pairs by an explicit bijection.

**Where else.** The bijection $\lbrace i, j \rbrace \mapsto \lbrace \sigma(i), \sigma(j) \rbrace$ on pairs is the step in [[grp.permutations.sign.proof-act-on-the-difference-product]] that turns $\sigma \cdot \Delta$ into $\pm\Delta$; with $\sigma = e$, part (b) gives the count for the reversal in [[grp.permutations.eg-sign-reversal]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $H$ be a subgroup of $S_n$ that contains an odd permutation $t$. Prove that exactly half of the elements of $H$ are even, and that the even elements of $H$ form a subgroup of $H$ of index $2$.

<details>
<summary>Solution</summary>

Let $E$ be the set of even elements of $H$ and $O$ the set of odd ones. $H$ is finite, as a subset of $S_n$.

*$E$ is a subgroup of $H$.* $e \in E$. If $g, h \in E$ then $\operatorname{sgn}(gh^{-1}) = \operatorname{sgn}(g)\operatorname{sgn}(h)^{-1} = 1$, and $gh^{-1} \in H$, so $gh^{-1} \in E$.

*$|E| = |O|$.* Define $f : E \to O$ by $f(h) = th$. It lands in $O$: $th \in H$ and $\operatorname{sgn}(th) = (-1)(1) = -1$. It is injective, because $th = th'$ gives $h = h'$ on multiplying by $t^{-1}$. It is surjective: for $g \in O$, $t^{-1}g \in H$ and $\operatorname{sgn}(t^{-1}g) = (-1)(-1) = 1$, so $t^{-1}g \in E$ and $f(t^{-1}g) = g$. So $|E| = |O|$, and since $H = E \cup O$ with $E \cap O$ empty, $|E| = |H|/2$.

*Index $2$.* The left cosets of $E$ in $H$ are $E$ itself and $tE = O$, the image of $f$, and these two cover $H$. So $[H : E] = 2$. $\blacksquare$

*A second solution.* The restriction of $\operatorname{sgn}$ to $H$ is a homomorphism $H \to \lbrace 1, -1 \rbrace$; it is onto because $\operatorname{sgn}(t) = -1$. Its kernel is $E$, which is therefore a normal subgroup of $H$ ([[grp.homs.kernel-normal]]), and by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $H/E$ has two elements, so $[H : E] = 2$ and $|E| = |H|/2$.

So for every subgroup $H$ of $S_n$, either all its elements are even or exactly half of them are.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** This is [[grp.permutations.subgroup-half-even]], and with $H = S_n$ it gives $|A_n| = n!/2$ in [[grp.permutations.alternating-group]]. The same two fibres of the sign are used in [[grp.permutations.order-twice-odd]] to find a subgroup of index $2$ in a group of order twice an odd number.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.13 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 13.** Some of the lines below, put in the right order, prove part 2 of the parity theorem. The proof may use the theorem that multiplying a permutation on the right by a transposition changes its number of cycles by exactly one, but no part of the parity theorem and nothing about the sign; it ends with the statement of part 2, and every line in it is needed. Two lines do not belong. Give the order, and say why each line left out does not belong.

- A. Hence $(-1)^{n - c(\pi_j)} = -(-1)^{n - c(\pi_{j-1})}$ for each $j \ge 1$.
- B. So any two factorisations of $\sigma$ into transpositions have lengths of the same parity.
- C. Let $\sigma = \tau_1 \cdots \tau_m$ with each $\tau_j$ a transposition, and put $\pi_0 = e$ and $\pi_j = \pi_{j-1}\tau_j$ for $1 \le j \le m$, so that $\pi_m = \sigma$.
- D. Since $\operatorname{sgn}$ is a homomorphism and sends every transposition to $-1$, $(-1)^m = \operatorname{sgn}(\sigma)$, which depends only on $\sigma$.
- E. Taking $j = m$ gives $(-1)^m = (-1)^{n - c(\sigma)}$, a number fixed by $\sigma$ alone.
- F. Multiplying a permutation on the right by a transposition changes its number of cycles by exactly one, so $c(\pi_j) = c(\pi_{j-1}) \pm 1$ for each $j \ge 1$.
- G. Since $c(\pi_0) = n$, induction on $j$ gives $(-1)^{n - c(\pi_j)} = (-1)^j$ for $0 \le j \le m$.
- H. The least number of transpositions with product $\sigma$ is $n - c(\sigma)$, so $m = n - c(\sigma)$.

<details>
<summary>Solution</summary>

**Answer.** C, F, A, G, E, B. Lines D and H do not belong.

C introduces $\sigma$, its factorisation and the partial products. F gives the change in the number of cycles at each step ([[grp.permutations.transposition-merges-or-splits]]), and A turns it into a change of sign. G starts the induction from $\pi_0 = e$, which has $n$ cycles, and uses A at each step. E is G at $j = m$. B compares two factorisations through E. No other order works: A needs F, G needs A, E needs G and B needs E, and C must come first because it defines the $\pi_j$.

D uses that $\operatorname{sgn}$ is a well-defined homomorphism, which is the sentence after part 3 of the theorem and rests on part 2 itself, so it is not allowed: placed before B it assumes what is being proved, and placed after B it is still not justified by the lines (it would need the lemma [[grp.permutations.parity-reduces-to-the-identity]] as well) and is not needed for the conclusion, which B has already stated. H is false: by [[grp.permutations.minimal-transposition-length]] the least length is $n - c(\sigma)$, but a factorisation may be longer, so $m \ge n - c(\sigma)$, not $m = n - c(\sigma)$.

**Techniques.** [[tech.track-a-parity-invariant]].

**Where else.** The same order of lines, with the number of inversions in place of $n - c$ and line F replaced by Steps 1 and 2 of Proof C, gives [[grp.permutations.sign.proof-count-inversions]]; the 15-puzzle in Exercise 18 uses a third quantity, the colour of the cell holding the empty space.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.14 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 14.** The following proof has a step missing. State the missing step. (A proof of it is not asked for; the solution gives one.)

*Claim.* For every $\pi \in S_n$ and every transposition $(a\,b)$ of $S_n$, $(-1)^{\mathrm{inv}(\pi\,(a\,b))} = -(-1)^{\mathrm{inv}(\pi)}$.

1. For every $\rho \in S_n$ and $1 \le i \le n - 1$, $\mathrm{inv}(\rho\, s_i) = \mathrm{inv}(\rho) \pm 1$, so $(-1)^{\mathrm{inv}(\rho s_i)} = -(-1)^{\mathrm{inv}(\rho)}$.
2. (missing)
3. Write $\pi\,(a\,b) = \pi\, t_1 t_2 \cdots t_r$ with the factors of step 2, and apply step 1 to $\rho = \pi$, then to $\rho = \pi t_1$, and so on up to $\rho = \pi t_1 \cdots t_{r-1}$. The sign $(-1)^{\mathrm{inv}}$ changes $r$ times, and $r$ is odd, so it ends as $-(-1)^{\mathrm{inv}(\pi)}$.

<details>
<summary>Solution</summary>

**The missing step.** Every transposition $(a\,b)$ with $a < b$ is a product $t_1 \cdots t_r$ of an odd number $r$ of adjacent transpositions. Any statement to this effect is correct, and so is any correct explicit factorisation of $(a\,b)$ into an odd number of adjacent transpositions; the standard one is

$$(a\,b) = s_a s_{a+1} \cdots s_{b-2}\; s_{b-1}\; s_{b-2} \cdots s_{a+1} s_a , \qquad r = 2(b - a) - 1 .$$

*Why the step is true, by induction on $b - a$.* If $b - a = 1$ then $(a\,b) = s_a$, one factor. If $b - a \ge 2$, conjugate $(a{+}1\;\,b)$ by $s_a$: by [[grp.permutations.conjugation-relabels]], $s_a\,(a{+}1\;\,b)\,s_a^{-1} = (s_a(a{+}1)\;\,s_a(b)) = (a\,b)$, because $s_a$ sends $a + 1$ to $a$ and fixes $b$, which is at least $a + 2$. Since $s_a^{-1} = s_a$, this says $(a\,b) = s_a\,(a{+}1\;\,b)\,s_a$. By the induction hypothesis $(a{+}1\;\,b)$ is the displayed product with $a + 1$ in place of $a$, which has $2(b - a - 1) - 1$ factors; adding $s_a$ on each side gives the displayed product for $(a\,b)$, with $2(b - a) - 1$ factors. $\blacksquare$

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** Step 2 of [[grp.permutations.sign.proof-count-inversions]] proves the same factorisation by one conjugation instead of an induction; [[grp.permutations.generators-of-sn]] reaches all transpositions from adjacent ones in the same way; Exercise 7 finds that $(a\,b)$ has exactly $2(b - a) - 1$ inversions, so this factorisation is as short as possible.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.15 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 15.** For $\sigma \in S_n$ and a polynomial $f$ in $x_1, \dots, x_n$, let $\sigma \cdot f = f(x_{\sigma(1)}, \dots, x_{\sigma(n)})$, the rule of Proof D. The following argument claims that $\sigma \cdot (\tau \cdot f) = (\tau\sigma) \cdot f$, with the factors in the opposite order to Proof D. Exactly one step is wrong. Find it, and decide which of $(\sigma\tau) \cdot f$ and $(\tau\sigma) \cdot f$ equals $\sigma \cdot (\tau \cdot f)$ when $f = x_1 + 2x_2 + 3x_3$, $\sigma = (1\,2)$ and $\tau = (2\,3)$.

1. Put $g = \tau \cdot f = f(x_{\tau(1)}, \dots, x_{\tau(n)})$. In the $i$-th argument place of $f$ stands the variable $x_{\tau(i)}$.
2. By definition, $\sigma \cdot g$ is obtained from $g$ by putting $x_{\sigma(k)}$ in place of $x_k$, for every $k$ at once.
3. So the variable in the $i$-th argument place, $x_{\tau(i)}$, is replaced by $x_{\tau(\sigma(i))}$.
4. Hence $\sigma \cdot g = f(x_{\tau(\sigma(1))}, \dots, x_{\tau(\sigma(n))}) = (\tau\sigma) \cdot f$.

<details>
<summary>Solution</summary>

**Answer.** Step 3. The variable in the $i$-th place is $x_k$ with $k = \tau(i)$, and step 2 replaces it by $x_{\sigma(k)} = x_{\sigma(\tau(i))}$. Step 3 applied $\sigma$ to the place $i$ instead of to the index $k$ of the variable. Corrected, step 4 reads $\sigma \cdot g = f(x_{\sigma(\tau(1))}, \dots, x_{\sigma(\tau(n))}) = (\sigma\tau) \cdot f$, as in Proof D. In the example, $\sigma \cdot (\tau \cdot f) = (\sigma\tau) \cdot f \ne (\tau\sigma) \cdot f$.

*The example.* $\tau = (2\,3)$ puts $x_3$ for $x_2$ and $x_2$ for $x_3$: $\tau \cdot f = x_1 + 2x_3 + 3x_2$. Then $\sigma = (1\,2)$ puts $x_2$ for $x_1$ and $x_1$ for $x_2$: $\sigma \cdot (\tau \cdot f) = x_2 + 2x_3 + 3x_1$. Reading from the right, $\sigma\tau = (1\,2)(2\,3)$ sends $1 \mapsto 2$, $2 \mapsto 3$, $3 \mapsto 1$, so $\sigma\tau = (1\,2\,3)$ and $(\sigma\tau) \cdot f = f(x_2, x_3, x_1) = x_2 + 2x_3 + 3x_1$, which agrees. And $\tau\sigma = (2\,3)(1\,2) = (1\,3\,2)$ sends $1 \mapsto 3$, $2 \mapsto 1$, $3 \mapsto 2$, so $(\tau\sigma) \cdot f = f(x_3, x_1, x_2) = x_3 + 2x_1 + 3x_2$, which does not.

*Why the test needs such an $f$.* With $f = \Delta$ the error is invisible: $(\sigma\tau) \cdot \Delta$ and $(\tau\sigma) \cdot \Delta$ are both $\operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)\Delta$, because the values of the sign commute. A polynomial whose coefficients tell the variables apart is needed to see which order is right.

**Techniques.** None from the registry. The wrong step is found by tracking one variable through two substitutions, and confirmed on an instance.

**Where else.** The same care decides whether a rule is a left or a right action in [[grp.actions.action]]; the rule $(\sigma \cdot f)(x_1, \dots, x_n) = f(x_{\sigma^{-1}(1)}, \dots, x_{\sigma^{-1}(n)})$, by contrast, satisfies $\sigma \cdot (\tau \cdot f) = (\tau\sigma) \cdot f$ and is a right action.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.16 form=compute marking=rule level=3 check=attacked -->
**Exercise 16.** Let $n \ge 2$. How many homomorphisms are there from $S_n$ to each of the following groups?

(a) $C_{12}$. (b) $C_2 \times C_2$. (c) The quaternion group $Q_8$. (d) $C_m$, for each $m \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** (a) $2$. (b) $4$. (c) $2$. (d) $2$ if $m$ is even, $1$ if $m$ is odd.

(a), (b), (d). These groups are abelian, so by [[grp.permutations.sign-is-unique]] the homomorphisms from $S_n$ correspond to the elements $a$ with $a^2$ equal to the identity. Write the groups additively. In $C_{12}$ these are $0$ and $6$. In $C_2 \times C_2$ every element satisfies $a + a = 0$, so all four. In $C_m$ the solutions of $2a \equiv 0 \pmod m$ are $0$, and $m/2$ when $m$ is even.

(c) $Q_8$ is not abelian, so the uniqueness theorem does not apply directly. Let $\varphi : S_n \to Q_8$ be a homomorphism. For a transposition $\tau$, $\varphi(\tau)^2 = \varphi(\tau^2) = 1$, and the only elements of $Q_8$ with square $1$ are $1$ and $-1$. Both commute with every element of $Q_8$. Every transposition is $\pi\,(1\,2)\,\pi^{-1}$ for some $\pi$ ([[grp.permutations.conjugacy-is-cycle-type]]), so $\varphi(\tau) = \varphi(\pi)\varphi((1\,2))\varphi(\pi)^{-1} = \varphi((1\,2))$, the last step because $\varphi((1\,2))$ is $\pm 1$ and commutes with $\varphi(\pi)$. So $\varphi$ takes one value $z \in \lbrace 1, -1 \rbrace$ on all transpositions, and since they generate $S_n$ ([[grp.permutations.generators-of-sn]]), $\varphi$ is determined by $z$. Both values occur: $z = 1$ gives the trivial homomorphism, and $z = -1$ gives $\sigma \mapsto \operatorname{sgn}(\sigma)$, read as an element of the subgroup $\lbrace 1, -1 \rbrace$ of $Q_8$. So there are exactly $2$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** The same count, done for every abelian target, is the proof of [[grp.permutations.sign-is-unique]]; the homomorphisms out of $S_3$ to every small group are listed in [[grp.homs.eg-homomorphisms-out-of-s3]]; Exercise 17 uses the count with target $\lbrace 1, -1 \rbrace$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** Let $n \ge 2$. The group $S_n$ permutes the $n(n-1)/2$ two-element subsets of $\lbrace 1, \dots, n \rbrace$ by $\sigma \cdot \lbrace a, b \rbrace = \lbrace \sigma(a), \sigma(b) \rbrace$; write $\sigma^{(2)}$ for the permutation of the two-element subsets that $\sigma$ induces.

(a) Find the cycle type of $(1\,2)^{(2)}$.
(b) For which $n$ is $\sigma^{(2)}$ even for every $\sigma \in S_n$?
(c) Express $\operatorname{sgn}(\sigma^{(2)})$ in terms of $\operatorname{sgn}(\sigma)$ and $n$.
(d) What happens for subsets of size $k$?

<details>
<summary>Solution</summary>

(a) $(1\,2)$ fixes the subset $\lbrace 1, 2 \rbrace$ and every subset containing neither $1$ nor $2$. It swaps $\lbrace 1, x \rbrace$ with $\lbrace 2, x \rbrace$ for each of the $n - 2$ points $x \ge 3$. So $(1\,2)^{(2)}$ is a product of $n - 2$ disjoint transpositions, with $1 + (n-2)(n-3)/2$ fixed subsets, and its sign is $(-1)^{n-2} = (-1)^n$.

(b) and (c). The rule is an action, $(\sigma\tau) \cdot A = \sigma \cdot (\tau \cdot A)$, so $\sigma \mapsto \sigma^{(2)}$ is a homomorphism from $S_n$ to the group of permutations of the two-element subsets, and composing with the sign of that group, a homomorphism by [[grp.permutations.sign-on-a-finite-set]], gives a homomorphism $\chi : S_n \to \lbrace 1, -1 \rbrace$, $\chi(\sigma) = \operatorname{sgn}(\sigma^{(2)})$. By [[grp.permutations.sign-is-unique]], $\chi$ is trivial or equal to $\operatorname{sgn}$, according to its value on $(1\,2)$, which is $(-1)^n$ by (a). So

$$\operatorname{sgn}(\sigma^{(2)}) = \operatorname{sgn}(\sigma)^{n} ,$$

and $\sigma^{(2)}$ is even for every $\sigma$ exactly when $n$ is even. For $n = 3$ the three two-element subsets are the complements of the three points, and indeed $\sigma^{(2)}$ has the same sign as $\sigma$.

(d) For $1 \le k \le n - 1$, $(1\,2)$ swaps the $k$-subsets containing exactly one of $1, 2$ in pairs, $\lbrace 1 \rbrace \cup B \leftrightarrow \lbrace 2 \rbrace \cup B$ with $B$ a $(k-1)$-subset of $\lbrace 3, \dots, n \rbrace$, and fixes the others. That is $\binom{n-2}{k-1}$ transpositions, so the same argument gives $\operatorname{sgn}(\sigma^{(k)}) = \operatorname{sgn}(\sigma)^{\binom{n-2}{k-1}}$. For example, $S_6$ acts on the twenty $3$-subsets by permutations of sign $\operatorname{sgn}(\sigma)^{6}$, all even.

*What else a reader might find.* The pattern of which $\binom{n-2}{k-1}$ are odd follows Lucas's theorem on binomial coefficients modulo $2$; and the sign of the induced permutation of ordered pairs can be found the same way.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.permutations.sign-is-unique]], from which the step is taken; Exercise 21, where the sign of a whole family of permutations is fixed by its value on one generator; [[grp.permutations.order-twice-odd]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** A $4 \times 4$ tray holds fifteen square tiles numbered $1$ to $15$ and one empty cell. A move slides a tile that shares a side with the empty cell into the empty cell. Number the cells $1$ to $16$ row by row from the top left, and start with tile $i$ in cell $i$ for $i \le 15$ and the empty cell at $16$. Prove that no sequence of moves ends with tiles $14$ and $15$ exchanged and every other tile, and the empty cell, where it started.

<details>
<summary>Solution</summary>

Treat the empty cell as a tile labelled $16$. A position is then a permutation $\alpha$ of $\lbrace 1, \dots, 16 \rbrace$: $\alpha(c)$ is the label in cell $c$. The starting position is $e$.

*A move is a transposition.* A move exchanges the contents of the empty cell $b$ and a neighbouring cell $d$. The new position $\alpha'$ has $\alpha'(b) = \alpha(d)$, $\alpha'(d) = \alpha(b) = 16$, and $\alpha'(c) = \alpha(c)$ otherwise; that is, $\alpha' = \alpha\,(b\,d)$. So after $m$ moves the position is $\tau_1 \tau_2 \cdots \tau_m$, a product of $m$ transpositions.

*The number of moves is even.* Colour the cell in row $r$ and column $s$ black if $r + s$ is even and white if it is odd. Cells sharing a side differ by one in exactly one of $r$, $s$, so they have different colours. Each move takes the empty cell to a neighbouring cell, so it changes the colour of the cell holding $16$. A sequence that starts and ends with the empty cell in cell $16$ therefore has an even number of moves.

*The target is odd.* The target position has $14$ in cell $15$, $15$ in cell $14$ and everything else in place: it is the transposition $(14\;\,15)$, which is odd.

So the target would be a product of an even number of transpositions and also a single transposition, which the parity theorem [[grp.permutations.sign]] forbids. No sequence of moves reaches it. $\blacksquare$

*Packaging.* Contradiction, resting on two quantities that each move flips: the sign of the position, and the colour of the cell holding the empty space.

**Techniques.** [[tech.track-a-parity-invariant]].

**Where else.** The face turns of the cube in [[grp.permutations.eg-sign-quarter-turn]]; [[grp.permutations.sign.proof-count-cycles]], where the flipping quantity is $n - c$. The converse, that every even position with the empty cell at $16$ can be reached, is true but needs more: the moves that return the empty cell generate the even permutations of the fifteen tiles.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.19 form=explore marking=judged level=3 check=attacked -->
**Exercise 19.** Let $S_n$ act on polynomials with rational coefficients by $\sigma \cdot f = f(x_{\sigma(1)}, \dots, x_{\sigma(n)})$, as in Proof D, let $\Delta = \prod_{i<j}(x_j - x_i)$, and call a polynomial *symmetric* if every permutation fixes it.

(a) Show that $\Delta^2$ is symmetric and that $\sigma \cdot \Delta = \Delta$ exactly when $\sigma$ is even.
(b) For $n = 3$, find a polynomial fixed by every even permutation that is neither symmetric nor a rational multiple of $\Delta$.
(c) Describe all polynomials fixed by every even permutation, for any $n$; state a conjecture and prove it.

<details>
<summary>Solution</summary>

(a) $\sigma \cdot \Delta = \operatorname{sgn}(\sigma)\Delta$ (Proof D), and the action preserves products, so $\sigma \cdot \Delta^2 = \operatorname{sgn}(\sigma)^2\Delta^2 = \Delta^2$. And $\sigma \cdot \Delta = \Delta$ exactly when $\operatorname{sgn}(\sigma) = 1$, because $\Delta \ne 0$ and $\Delta \ne -\Delta$.

(b) $g = x_1^2 x_2 + x_2^2 x_3 + x_3^2 x_1$. The even permutations of $S_3$ are $e$, $(1\,2\,3)$ and $(1\,3\,2) = (1\,2\,3)^2$, and $(1\,2\,3)$ puts $x_2, x_3, x_1$ for $x_1, x_2, x_3$, which sends $g$ to $x_2^2 x_3 + x_3^2 x_1 + x_1^2 x_2 = g$; so all three fix $g$. But $(1\,2) \cdot g = x_2^2 x_1 + x_1^2 x_3 + x_3^2 x_2 \ne g$, and $g$ is not a multiple of $\Delta$, since $(1\,2)$ sends $\Delta$ to $-\Delta$ and $g$ to a polynomial other than $-g$. In fact $g = \tfrac12\big(e_1 e_2 - 3e_3 - \Delta\big)$, where $e_1 = x_1 + x_2 + x_3$, $e_2 = x_1x_2 + x_1x_3 + x_2x_3$ and $e_3 = x_1x_2x_3$ are symmetric.

(c) *Conjecture.* A polynomial $f$ is fixed by every even permutation exactly when $f = S + \Delta T$ with $S$ and $T$ symmetric.

*Proof.* If $f = S + \Delta T$, then $\sigma \cdot f = S + \operatorname{sgn}(\sigma)\Delta T$, which is $f$ for even $\sigma$. Conversely, let $f$ be fixed by every even permutation. For $n = 1$ every polynomial is symmetric and $\Delta = 1$; let $n \ge 2$ and $t = (1\,2)$. Put

$$S = \tfrac12 (f + t \cdot f), \qquad R = \tfrac12 (f - t \cdot f), \qquad f = S + R .$$

For even $\sigma$: $\sigma \cdot f = f$, and $\sigma \cdot (t \cdot f) = (\sigma t) \cdot f = t \cdot \big((t\sigma t) \cdot f\big) = t \cdot f$, since $t\sigma t$ is even and $t^{-1} = t$. For odd $\sigma$: $\sigma t$ and $t\sigma$ are even, so $\sigma \cdot f = t \cdot ((t\sigma) \cdot f) = t \cdot f$ and $\sigma \cdot (t \cdot f) = (\sigma t) \cdot f = f$. Hence $\sigma \cdot S = S$ for every $\sigma$, and $\sigma \cdot R = \operatorname{sgn}(\sigma) R$.

Now fix $i < j$. Let $\bar R$ be the polynomial obtained from $R$ by putting $x_i$ for $x_j$. The transposition $(i\,j)$ sends $R$ to $-R$; putting $x_i$ for $x_j$ in $(i\,j) \cdot R$, both of the places that $(i\,j)$ exchanged now hold $x_i$, so the result is $\bar R$; doing the same to $-R$ gives $-\bar R$. So $\bar R = -\bar R$ and $\bar R = 0$. Regard $R$ as a polynomial in $x_j$ with coefficients polynomials in the other variables: it vanishes at $x_j = x_i$, so it is divisible by $x_j - x_i$, which is monic of degree one in $x_j$. The $n(n-1)/2$ polynomials $x_j - x_i$ are irreducible, and no two are rational multiples of each other; polynomials over $\mathbb{Q}$ have unique factorisation, so their product $\Delta$ divides $R$: $R = \Delta T$. Finally, for every $\sigma$, $\operatorname{sgn}(\sigma)\Delta T = \sigma \cdot R = (\sigma \cdot \Delta)(\sigma \cdot T) = \operatorname{sgn}(\sigma)\Delta\,(\sigma \cdot T)$, and cancelling $\operatorname{sgn}(\sigma)\Delta \ne 0$ gives $\sigma \cdot T = T$. So $T$ is symmetric and $f = S + \Delta T$. $\blacksquare$

*What else a reader might find.* The decomposition is unique: if $S + \Delta T = 0$ with $S, T$ symmetric, applying $t$ gives $S - \Delta T = 0$, so $S = 0$ and $T = 0$. $\Delta^2$, being symmetric, is a polynomial in $e_1, e_2, e_3$; for $n = 3$ it is $e_1^2 e_2^2 - 4e_2^3 - 4e_1^3 e_3 + 18e_1e_2e_3 - 27e_3^2$, the discriminant of a cubic. The halving needs $2$ to be invertible: over a field in which $1 + 1 = 0$, $\Delta = -\Delta$ and part (a) fails.

**Techniques.** [[tech.average-over-the-group]].

**Where else.** The averaging $S = \tfrac12(f + t \cdot f)$ over the two cosets of the even permutations is the same move as the averaging that produces an invariant inner product or a projection in representation theory; [[grp.permutations.sign.proof-act-on-the-difference-product]] is the action used.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.20 form=prove marking=judged level=4 check=attacked -->
**Exercise 20.** Prove that for every $n \ge 1$, as polynomials in $x$,

$$\sum_{\sigma \in S_n} \operatorname{sgn}(\sigma)\, x^{c(\sigma)} = x(x - 1)(x - 2) \cdots (x - n + 1) .$$

Deduce that for $n \ge 2$ exactly half of the permutations in $S_n$ are even.

<details>
<summary>Solution</summary>

*Step 1: the count without signs.* We show $\sum_{\sigma \in S_n} y^{c(\sigma)} = y(y + 1) \cdots (y + n - 1)$ by induction on $n$. For $n = 1$ both sides are $y$. Let $n \ge 2$. For $\sigma \in S_n$ define $\sigma' \in S_{n-1}$ by cutting $n$ out of its cycle: $\sigma'(i) = \sigma(i)$ if $\sigma(i) \ne n$, and $\sigma'(i) = \sigma(n)$ if $\sigma(i) = n$, for $1 \le i \le n - 1$. (If $\sigma(n) = n$ the second case does not occur. If $\sigma(n) \ne n$, the values of $\sigma'$ are the values of $\sigma$ other than $n$, each once, so $\sigma'$ is a permutation of $\lbrace 1, \dots, n-1 \rbrace$.) If $\sigma$ fixes $n$, then $c(\sigma) = c(\sigma') + 1$. Otherwise the cycle $(\cdots\ p\ \,n\ \,\sigma(n)\ \cdots)$ of $\sigma$ through $n$, of length at least $2$, becomes $(\cdots\ p\ \,\sigma(n)\ \cdots)$ and no cycle disappears, so $c(\sigma) = c(\sigma')$.

Conversely, a given $\rho \in S_{n-1}$ is $\sigma'$ for exactly $n$ permutations $\sigma$: the one that agrees with $\rho$ and fixes $n$, and for each $p \in \lbrace 1, \dots, n - 1 \rbrace$ the one that inserts $n$ after $p$ ($\sigma(p) = n$, $\sigma(n) = \rho(p)$, and $\sigma(i) = \rho(i)$ otherwise). These are different, and every $\sigma$ with $\sigma' = \rho$ is one of them, with $p = \sigma^{-1}(n)$ when $\sigma(n) \ne n$. So

$$\sum_{\sigma \in S_n} y^{c(\sigma)} = \sum_{\rho \in S_{n-1}} \big(y \cdot y^{c(\rho)} + (n - 1)\, y^{c(\rho)}\big) = (y + n - 1) \sum_{\rho \in S_{n-1}} y^{c(\rho)} ,$$

and the induction hypothesis gives the claim.

*Step 2: the signs.* By [[grp.permutations.sign-formulas]], $\operatorname{sgn}(\sigma) = (-1)^{n - c(\sigma)} = (-1)^n (-1)^{c(\sigma)}$. So, putting $y = -x$ in Step 1,

$$\sum_{\sigma} \operatorname{sgn}(\sigma)\, x^{c(\sigma)} = (-1)^n \sum_{\sigma} (-x)^{c(\sigma)} = (-1)^n (-x)(-x + 1) \cdots (-x + n - 1) = x(x - 1) \cdots (x - n + 1) ,$$

taking one factor $-1$ out of each of the $n$ factors.

*The deduction.* At $x = 1$ the left side is the number of even permutations minus the number of odd ones, and for $n \ge 2$ the right side has the factor $x - 1 = 0$. So the two numbers are equal. $\blacksquare$

*Packaging.* Induction on $n$, through a map $S_n \to S_{n-1}$ all of whose fibres have $n$ elements; then a substitution.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** Choosing a permutation one point at a time, with a known number of options at each step, is also how $|S_n| = n!$ is counted in [[grp.permutations.order-of-sn]]; Exercise 12 gives the half-even statement for every subgroup containing an odd permutation; the coefficients of $y(y+1)\cdots(y+n-1)$ count permutations by their number of cycles.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.sign.21 form=prove marking=judged level=4 check=attacked -->
**Exercise 21.** Let $p$ be an odd prime and $a$ an integer not divisible by $p$. Let $\mu_a$ be the permutation $r \mapsto ar$ of the $p - 1$ non-zero residues modulo $p$. Prove that $\mu_a$ is even if and only if $a$ is congruent to a square modulo $p$. You may use that the non-zero residues modulo $p$ form a cyclic group under multiplication.

<details>
<summary>Solution</summary>

Let $U$ be the group of non-zero residues modulo $p$ under multiplication, cyclic of order $p - 1$ with generator $g$ ([[grp.foundations.cyclic-group]]). Since $p$ is odd, $p - 1$ is even.

*A homomorphism.* $\mu_a$ is a permutation of $U$, with inverse $\mu_{a^{-1}}$, and $\mu_a(\mu_b(r)) = abr = \mu_{ab}(r)$, so $a \mapsto \mu_a$ is a homomorphism from $U$ to the group of permutations of $U$. Composing with the sign of that group, a homomorphism by [[grp.permutations.sign-on-a-finite-set]], gives a homomorphism $\chi : U \to \lbrace 1, -1 \rbrace$, $\chi(a) = \operatorname{sgn}(\mu_a)$.

*Its value on $g$.* The cycle of $\mu_g$ through $r$ is $r, gr, g^2 r, \dots$, and $g^k r = r$ exactly when $g^k = 1$, that is, when $p - 1$ divides $k$. So every cycle of $\mu_g$ has length $p - 1$: $\mu_g$ is a single cycle through all of $U$, of even length $p - 1$. So $c(\mu_g) = 1$, and by part 4 of [[grp.permutations.sign-on-a-finite-set]] its sign is $(-1)^{(p-1)-1} = -1$, as for a cycle of even length in [[grp.permutations.sign-of-a-cycle]]. So $\chi(g) = -1$ and $\chi(g^k) = (-1)^k$.

*The squares.* Every $a \in U$ is $g^k$ for some $k$, determined modulo the even number $p - 1$, so the parity of $k$ is determined by $a$. If $k$ is even, $a = (g^{k/2})^2$ is a square and $\chi(a) = 1$. If $a = b^2$ with $b = g^j$, then $a = g^{2j}$, so $k \equiv 2j \pmod{p-1}$ is even and $\chi(a) = 1$. So $\chi(a) = 1$, that is $\mu_a$ is even, exactly when $k$ is even, exactly when $a$ is a square. $\blacksquare$

*Packaging.* Direct: a homomorphism out of a cyclic group is fixed by its value on a generator.

**Techniques.** [[tech.abelianise]], [[tech.pin-down-a-map-by-generator-images]]. The abelian quotient is the image of the sign of $\operatorname{Sym}(U)$: the question about the permutations $\mu_a$ is pushed into $\lbrace 1, -1 \rbrace$, where it becomes a question about a homomorphism out of a cyclic group.

**Where else.** The same computation for left multiplication on any finite group is [[grp.permutations.order-twice-odd]]; Exercise 8(c) is the case $p = 7$, $a = 3$, restricted to the non-zero residues (the fixed point $0$ does not change the sign), where $3$ is not a square modulo $7$ (the squares are $1, 2, 4$); Exercise 17 fixes the sign of an induced permutation by its value on one generator in the same way.

</details>

## Techniques in this lesson

**[[tech.track-a-parity-invariant]]: attach a two-valued quantity that every generator flips.** Used in Proof B (the parity of $n - c$), Proof C (the parity of $\mathrm{inv}$), Exercise 13 (Proof B put in order) and Exercise 18 (the sign of a position of the 15-puzzle, alongside the colour of the empty cell); the quarter-turn example uses it with two quantities at once. Where else: [[grp.permutations.minimal-transposition-length]] and [[grp.permutations.adjacent-length-is-inversions]], where the quantity is kept whole instead of modulo $2$; the parity of word length in a group with a presentation whose relators all have even length ([[grp.free.symmetric-group-presentation]]).

**[[tech.check-well-definedness]]: two representatives, one value.** The sign is defined from a factorisation, and a permutation has many. The lemma [[grp.permutations.parity-reduces-to-the-identity]] reduces well-definedness to the single factorisation question about $e$, and no proof uses the sign of [[grp.permutations.even-and-odd]] until part 2 of the parity theorem has been proved. Exercise 13 tests the point: line D uses that the sign is a well-defined homomorphism, which rests on the statement being proved. The same move makes the sign of a permutation of any finite set independent of the numbering ([[grp.permutations.sign-on-a-finite-set]]). Where else: maps on cosets in [[grp.homs.first-isomorphism]]; [[grp.permutations.false-parity-for-any-generating-set]], where the analogous definition is not well defined.

**[[tech.induct-on-word-length]]: induct on the number of factors, handling cancellation.** Used in Proof A, where a cancellation of two neighbouring factors hands the problem to a shorter word. Where else: [[grp.free.symmetric-group-presentation]]; normal forms in free groups.

**[[tech.let-the-group-act]]: find a set with exactly the right orbit.** Used in Proof D: $S_n$ acts on polynomials, and the orbit of $\Delta$ is $\lbrace \Delta, -\Delta \rbrace$, which turns the action into a homomorphism to $\lbrace 1, -1 \rbrace$. It is not counted in Exercises 7, 15, 17 and 19, where the action is given in the statement. Where else: [[grp.permutations.cayley]]; [[grp.actions.orbit-stabiliser]].

**[[tech.conjugate-by-relabelling]]: conjugate a cycle by applying the conjugator to its entries.** Used in Proof C (Step 2, $(a\,b) = w\,s_{b-1}\,w^{-1}$), Proof D (moving the value from $(1\,2)$ to $(a\,b)$) and Exercise 14 ($(a\,b) = s_a\,(a{+}1\;\,b)\,s_a$). Where else: [[grp.permutations.conjugation-relabels]]; [[grp.permutations.generators-of-sn]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators.** Used in the proof of [[grp.permutations.sign-is-unique]] and in Exercises 16, 17 and 21. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.homs.eg-homomorphisms-out-of-s3]].

**[[tech.abelianise]]: push the question into an abelian quotient.** Used in Exercise 21, where a question about the permutations $\mu_a$ is pushed through the sign of $\operatorname{Sym}(U)$ into its abelian image $\lbrace 1, -1 \rbrace$ and becomes one about the homomorphism $a \mapsto \operatorname{sgn}(\mu_a)$ out of a cyclic group. The uniqueness theorem is the statement that the sign is the largest abelian quotient of $S_n$. Where else: [[grp.permutations.commutators-in-sn]]; [[grp.solvable.derived-subgroup]].

**[[tech.fibres-are-cosets]]: the elements with a given image form a coset.** Used in Exercise 12: the odd elements of $H$ are the coset $tE$ of the even ones. Where else: [[grp.permutations.subgroup-half-even]]; [[grp.homs.first-isomorphism]].

**[[tech.average-over-the-group]]: average to make an invariant.** Used in Exercise 19: $\tfrac12(f + t \cdot f)$ is fixed by every permutation when $f$ is fixed by the even ones. Where else: invariant inner products for representations of finite groups.

**[[tech.count-by-successive-choices]]: build the object piece by piece and multiply the options.** Used in Exercise 20, where inserting $n$ into a permutation of $n - 1$ points has $n$ options, one of which adds a cycle. Where else: [[grp.permutations.order-of-sn]]; [[grp.permutations.count-by-cycle-type]].

**[[tech.work-cycle-by-cycle]]: answer the question on each cycle and assemble** (proposed by this cluster). Used in the proof of [[grp.permutations.sign-formulas]] and in Exercises 8, 9 and 10. Where else: [[grp.permutations.order-from-cycle-type]]; [[grp.permutations.squares-in-sn]].

Exercises 1 to 7, 11 and 15 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the parity theorem uses.** Proof A uses only the rule for multiplying permutations and that disjoint transpositions commute. Proof B uses [[grp.permutations.transposition-merges-or-splits]], and is the proof of [[grp.permutations.minimal-transposition-length]] read modulo $2$. Proof C uses the lemma inside the proof of [[grp.permutations.adjacent-length-is-inversions]] and the conjugation formula [[grp.permutations.conjugation-relabels]]. Proof D uses an action on polynomials and the same conjugation formula. All four reach the other forms of the theorem through [[grp.permutations.parity-reduces-to-the-identity]], which needs [[grp.permutations.cycle-as-transpositions]].
- **What uses it.** The alternating group is the kernel of the sign ([[grp.permutations.alternating-group]]), and the next lesson's theorems on it start here: a subgroup is either even or half even ([[grp.permutations.subgroup-half-even]]; Exercise 12), $A_n$ is the only subgroup of index $2$ ([[grp.permutations.unique-subgroup-of-index-two]], through [[grp.permutations.sign-is-unique]]), and commutators are even ([[grp.permutations.commutators-in-sn]]). In [[grp.permutations.order-twice-odd]] the sign of the regular representation finds a subgroup of index $2$.
- **What it is the same idea as.** The uniqueness theorem says that the largest abelian quotient of $S_n$, for $n \ge 2$, has order $2$; that is the abelianisation of $S_n$ ([[grp.solvable.derived-subgroup]]). The determinant of a permutation matrix is the sign ([[grp.permutations.eg-sign-permutation-matrices]]), and Proof D is the same idea as the determinant's change of sign under an exchange of columns.
- **What it is easily confused with.** Parity of the permutation against parity of its order ([[grp.permutations.false-even-order-means-odd]]); the length of a cycle against its parity ([[grp.permutations.false-even-length-cycle-is-even]]); $(-1)^{c}$ against $(-1)^{n-c}$ ([[grp.permutations.false-sign-is-parity-of-cycle-count]]); even against square ([[grp.permutations.false-every-even-permutation-is-a-square]]); transpositions against other generators ([[grp.permutations.false-parity-for-any-generating-set]]); abelian targets against all targets ([[grp.permutations.false-every-hom-from-sn-factors-through-the-sign]]).
- **A hypothesis with no witness given.** The parity theorem is stated for $S_n$ with $n$ finite. Proof A applies unchanged to permutations of an infinite set that move finitely many points. For permutations of an infinite set that move infinitely many points, no factorisation into finitely many transpositions exists, so the theorem says nothing; this lesson gives no witness to anything further.

## Check record

Written by one agent on 4 December 2026.

**Script.** `checks/sign.py` asserts every concrete claim of the units marked `script`: the factorisations and the exhaustive searches of the pair (all $363$ words of length at most $5$ in $S_3$ and all $9330$ in $S_4$, with the parity of each permutation equal to that of $n - c$); the example $(1\,3\,4) = (1\,4)(1\,3)$ in [[grp.permutations.even-and-odd]]; the four rewriting identities of Proof A, for every choice of distinct labels in $\lbrace 1, \dots, 5 \rbrace$, and their identification with the $3$-cycles named there; the table of $S_3$; the tables of $S_5$ and $S_6$ (types, counts and signs, checked against a census of the groups); the difference product for $n = 3$; the quarter turn; the witnesses of all six false statements, including a search showing that for $n \le 5$ every even permutation is a square and that in $S_6$ the non-squares among even permutations are exactly the type $4\,2$; and the answers of Exercises 1, 2, 3, 5, 6, 8, 9, 10 and 15, including, since round 1, that Exercise 3(c) fails in $S_2$ and Exercise 6(b) in $S_n$ for $3 \le n \le 7$, and the subgroup and the single-generator identities in the witness of [[grp.permutations.false-parity-for-any-generating-set]]; and, since round 2, that with the single generator $(1\,2\,3)$ the length is determined modulo $3$, that $(1\,2)$ and $(1\,2\,3)$ generate $S_3$, that a half turn of the cube is even on the corners and on the edges and a quarter turn the other way odd on both, the single cycle of even length in Exercise 1(b), and the list $3k$, $1 \le k \le 16$, in Exercise 10.

It also checks instances of general claims, which do not earn the mark `script`: the three formulas for the sign on $S_n$ for $n \le 6$ and multiplicativity for $n \le 4$; Proof A's rewriting procedure run on every word of length $3$ in $S_6$ and every word of length $5$ in nine of its transpositions, with the product preserved at each step and the point $a$ moved at the end; the factorisation of $(a\,b)$ into $2(b-a)-1$ adjacent transpositions and the change of $\mathrm{inv}$ by one, for small $n$; the change of $c$ by one; $\sigma \cdot \Delta = (-1)^{\mathrm{inv}(\sigma)}\Delta$ for $n \le 4$ and the left-action identity on two non-symmetric polynomials over $S_3$; the inversions of the standard cycle; the two homomorphisms $S_n \to \lbrace 1, -1 \rbrace$ for $n = 2, 3$; the reversal for $n \le 13$; permutation matrices on $S_4$; Exercise 7 for $n \le 8$; Exercise 11 for $n \le 6$; Exercise 12 on all $30$ subgroups of $S_4$; Exercise 14 for $n \le 8$; Exercise 16 for $n = 2, 3, 4$ and $m \le 8$, by building each homomorphism from the images of generators; Exercise 17 for $n \le 7$ and four cases of part (d); the parity facts of Exercise 18; [[grp.permutations.sign-on-a-finite-set]] on a set of five labels (all $120$ numberings give one sign, equal to $(-1)^{N - c}$; transpositions odd; multiplicativity on a sample); Exercise 19 for $n = 3$, including the expression of $g$ and of $\Delta^2$ through $e_1, e_2, e_3$; Exercise 20 for $n \le 6$; and Exercise 21 for the odd primes up to $31$.

Nothing checks Exercises 4 and 13, the general proofs, or the reasoning in any solution.

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson ("Examined: all units"), re-derived the proofs and solutions, and recomputed the concrete claims; it found no error and every computation correct. It checked in particular that no proof uses the sign before part 2 is proved, that Proof D's rule is a left action, Proof A's four rewriting identities and its descent, Proofs B and C, and Exercises 9(a), 9(d), 17 and 21 by search. It raised the seventeen objections below, labelled as the attacker labelled them: 2 *gap*, 6 *unclear*, 9 *nit*. Units unchanged, or changed only in wording as the objections asked, are marked `attacked`. Units whose statement, argument or answer changed, and the units added in answer to this round, were marked `none` after round 1: [[grp.permutations.sign]], [[grp.permutations.parity-reduces-to-the-identity]], [[x.grp.permutations.sign.13]], [[x.grp.permutations.sign.14]], and the new [[grp.permutations.sign-on-a-finite-set]] with its proof [[grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering]]. Round 2 examined all six, and they are now marked `attacked`.

1. *unclear*, [[grp.permutations.sign]] and [[grp.permutations.parity-reduces-to-the-identity]]. Part 3 was stated about $\operatorname{sgn}$, which exists only once part 2 holds, so "the three parts follow from any one" was not what the lemma proved. Fixed: part 3 now says that there is a homomorphism $S_n \to \lbrace 1, -1 \rbrace$ sending every transposition to $-1$; a sentence after the parts says that it is unique and is $\operatorname{sgn}$, which is onto for $n \ge 2$. The lemma, its proof's headings, the openings and closings of Proofs A–D, the comparison paragraph and the citation in the proof of [[grp.permutations.sign-formulas]] were brought into line.
2. *gap*, [[grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation]] ("Part 2 implies part 1"). Part 2 was applied with $m' = 0$, which it did not allow. Fixed: part 2 now says $m, m' \ge 0$, the empty product being $e$, and the proof says that it uses $m' = 0$.
3. *gap*, [[grp.permutations.even-and-odd]], affecting [[grp.permutations.eg-sign-quarter-turn]] and Exercises 8, 10, 17 and 21. The sign was defined only on $S_n$, but these units take signs of permutations of other finite sets, and Exercises 17 and 21 use that sign as a homomorphism. Fixed: the new theorem [[grp.permutations.sign-on-a-finite-set]] shows, by transport along any numbering $\beta$, that the sign on $\operatorname{Sym}(X)$ is well defined, equal to $\operatorname{sgn}(\beta\pi\beta^{-1})$ for every $\beta$, a homomorphism, and $(-1)^{N - c}$. The definition points to it, and the six units cite it where they use it.
4. *unclear*, [[grp.permutations.false-parity-for-any-generating-set]]. The text said "$A_3$, generated by $(1\,2\,3)$" but used $(1\,3\,2)$ as a factor, and $A_3$ is defined only in the next lesson. Fixed: the witness is the subgroup $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ of $S_3$ with its two $3$-cycles as generators, and a parenthesis adds the single-generator form $(1\,2\,3) = (1\,2\,3)^4$, $e = (1\,2\,3)^3$. The script asserts both.
5. *unclear*, [[x.grp.permutations.sign.13]]. Line D, placed after B, was a true consequence, so "D does not belong" was not forced by a fixed rule. Fixed: the statement now says what the proof may use (the merge-or-split theorem, but no part of the parity theorem and nothing about the sign), that it ends with part 2 and that every line is needed; line D now uses that $\operatorname{sgn}$ is a homomorphism, which is excluded wherever it is placed, and the solution says why it fails before B and after B.
6. *unclear*, [[x.grp.permutations.sign.14]]. It was rule-marked but asked for a proof, and any odd-length factorisation into adjacent transpositions should be accepted. Fixed: it asks only for the statement of the missing step, keeps `marking=rule`, and the solution says that any such statement or any correct odd-length factorisation is accepted; the proof of the step stays in the solution.
7. *unclear*, [[x.grp.permutations.sign.09]]. "It is odd exactly when..." read as being about the order. Fixed: "the permutation is odd exactly when...".
8. *unclear*, the paragraph after the two proofs of [[grp.permutations.sign-of-a-cycle]]. It said the second proof finds the sign before any formula is known, and that this is why the sign formulas can be checked cycle by cycle. Fixed: the second proof shows from conjugation invariance alone that the sign depends only on the cycle type, still needs $\operatorname{sgn} = (-1)^{\mathrm{inv}}$ for its representative, and the formulas follow from multiplicativity.
9. *nit*, [[grp.permutations.sign-formulas.proof-evaluate-on-a-cycle]]. "(by its first proof, so that nothing here is circular)" implied that the second proof would be circular. Fixed: "(either proof)".
10. *nit*, [[grp.permutations.sign-is-unique]]. The title said "the only homomorphism to $\lbrace 1, -1 \rbrace$", but the trivial one exists. Fixed: the title says "onto".
11. *nit*, [[x.grp.permutations.sign.03]](c) and [[x.grp.permutations.sign.06]](b). With $n$ unrestricted, 3(c) is true for $n = 1$ and 6(b) for $n \le 2$. Fixed: Exercise 3 takes $n \ge 2$, and both exercises say that a statement is false if it fails for some $n$; the solutions say for which $n$ it fails.
12. *nit*, [[x.grp.permutations.sign.01]] (Where else). "The four counts $13, 5, 5, 5$ differ." Fixed: "are not all equal".
13. *nit*, [[x.grp.permutations.sign.03]] (Where else). The sentence about "even order implies odd" was garbled. Fixed as the attacker proposed.
14. *nit*, [[grp.permutations.false-even-order-means-odd]]. "The converse direction" named the wrong statement. Fixed: 'The statement "odd order implies even" does hold'.
15. *nit*, the front matter `assumes`. The reason for [[grp.permutations.conjugation-relabels]] omitted Step 2 of Proof C; the reason for [[grp.homs.homomorphism]] cited Exercise 4, which proves its facts from scratch, and omitted Exercise 17. Fixed: both reasons rewritten; an entry for [[grp.permutations.sym-depends-only-on-cardinality]] was added for the new theorem.
16. *nit*, [[x.grp.permutations.sign.21]] (Techniques). The tag [[tech.abelianise]] was a weak match, since $U$ is already abelian. Answered and clarified: the registry's move includes pushing a question into the image of the sign, and that is the move here, with the sign of $\operatorname{Sym}(U)$, not of $U$; a sentence after the tag, and the Techniques section, now say so.
17. *nit*, [[x.grp.permutations.sign.10]] (Where else) and [[grp.permutations.sign.proof-act-on-the-difference-product]]. Exercise 21 finds the cycles of multiplication by a generator only, and Proof D's parenthesis spoke of a "position $k$" that its computation does not have. Fixed: "by a generator of the non-zero residues"; the parenthesis now names the argument place $k$ and the index $\tau(k)$.

Open after round 1: none.

**Circularity of the units the sign proofs rely on (2026-12-05).** The attacker could not see, from this file, whether the results that Proofs A–D, the lemma and the other proofs here cite are themselves proved without the sign. The fixer read those proofs in the other lessons of this cluster, without editing them:

- [[grp.permutations.transposition-merges-or-splits.proof-cut-or-join-the-cycles]] (used by Proof B): multiplies out the cycles through $a$ and $b$; uses [[grp.permutations.cycle-decomposition]], [[grp.permutations.disjoint-permutations-commute]] and [[grp.permutations.conjugation-relabels]].
- [[grp.permutations.adjacent-length-is-inversions.proof-each-adjacent-swap-moves-the-inversion-count-by-one]] (its lemma is used, and repeated, by Proof C): uses only the product of permutations.
- [[grp.permutations.conjugation-relabels.proof-chase-one-point]] (Proofs C and D, Exercise 14): evaluates at every point; uses [[grp.permutations.cycle]], [[grp.cosets.conjugation-preserves-structure]] and [[grp.permutations.cycle-decomposition]].
- [[grp.permutations.cycle-as-transpositions.proof-follow-each-point]] and [[grp.permutations.cycle-as-transpositions.proof-peel-off-the-last-point]] (the lemma, the first proof of the sign of a cycle, the new theorem): follow points through products; use [[grp.permutations.cycle]] and [[grp.permutations.cycle-decomposition]].
- [[grp.permutations.disjoint-permutations-commute.proof-check-pointwise]] (Proof A) and [[grp.permutations.disjoint-permutations-commute.proof-conjugation-fixes-the-labels]].
- [[grp.permutations.cycle-decomposition.proof-orbits-of-the-cyclic-subgroup]] and [[grp.permutations.cycle-decomposition.proof-induction-on-support]] (the sign formulas, and the proofs above), resting on [[grp.permutations.orbits-of-a-permutation.proof-least-return-time]], which involves no sign and which Part 4 of the proof of [[grp.permutations.sign-on-a-finite-set]] now cites directly (round 2).
- [[grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off]] (the second proof of the sign of a cycle, the uniqueness theorem, Exercise 16).
- [[grp.permutations.generators-of-sn.proof-split-each-cycle]], part (i) (the uniqueness theorem, Exercise 16); the other proofs of [[grp.permutations.generators-of-sn]] were searched and mention neither sign nor parity.
- [[grp.permutations.sym-depends-only-on-cardinality.proof-relabel]] (the new theorem [[grp.permutations.sign-on-a-finite-set]]): a relabelling isomorphism; uses [[grp.permutations.symmetric-group]], [[grp.homs.homomorphism]] and [[grp.permutations.order-of-sn]].

None of them uses the sign, the parity theorem, or the words even and odd of permutations, so no proof here is circular and none is marked `disputed`. Two limits. [[grp.cosets.conjugation-preserves-structure]] and [[grp.homs.homomorphism]] lie outside this directory and were not read; they are general facts about groups, stated before permutations are signed. And one unit of the conjugacy lesson does use the sign, part 3 of [[grp.permutations.centraliser-distinct-cycle-lengths]] (with its proof [[grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle]]), which says so; nothing in this lesson cites it.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, re-read the units changed after round 1 and the units that round 1's two *gap* objections touched, 29 units in all: [[grp.permutations.sign]], [[grp.permutations.parity-reduces-to-the-identity]] with its proof [[grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation]], [[grp.permutations.even-and-odd]], [[grp.permutations.sign-on-a-finite-set]] with its proof [[grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering]], Proofs A–D of the parity theorem ([[grp.permutations.sign.proof-identity-is-not-an-odd-product]], [[grp.permutations.sign.proof-count-cycles]], [[grp.permutations.sign.proof-count-inversions]], [[grp.permutations.sign.proof-act-on-the-difference-product]]), [[grp.permutations.sign-of-a-cycle]] with both its proofs and the comparison paragraph, [[grp.permutations.sign-formulas.proof-evaluate-on-a-cycle]], [[grp.permutations.sign-is-unique]] with its proof, [[grp.permutations.eg-sign-quarter-turn]], [[grp.permutations.false-even-order-means-odd]], [[grp.permutations.false-parity-for-any-generating-set]], and Exercises 1, 3, 6, 8, 9, 10, 13, 14, 17 and 21. It re-derived each proof and solution by hand and recomputed the concrete claims with its own script: Exercise 1, the cycle structures of Exercise 8, the cycles of Exercise 10, the least $n$ in Exercise 9 by exhaustive search for $n \le 8$, Exercise 17 for $n \le 7$, Exercise 21 for the odd primes below $40$, Proof A's four rewriting identities, the factorisation and the inversions of $(a\,b)$ for $n \le 8$, and the identities in the witness of the false generating-set statement. All were right. It found that Exercise 13 has exactly one admissible order and that Proofs B and C and line C of Exercise 13 still read correctly with an empty factorisation. It found no *error* and no *gap*, and raised the thirteen objections below: 3 *unclear*, 10 *nit*. Each was fixed, as a direct fix of that objection, in the unit or front-matter entry it names, so the units keep `attacked`; the one exception is the second point of objection 2, answered with a reason; where a fix added a concrete claim to a unit marked `script`, the script now asserts it.

1. *unclear*, [[grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering]] (the paragraph after the proof). "Part 2 can also be seen without part 1" overclaimed: the conjugation argument shows only that $\operatorname{sgn}(\beta\pi\beta^{-1})$ does not depend on $\beta$, and part 2 equates it with $\operatorname{sgn}_X$, which needs part 1. Fixed as proposed: the paragraph now says exactly that, and that this number could serve as the definition of $\operatorname{sgn}_X$.
2. *nit*, the same proof, Part 4. The step from "each cycle goes to a cycle of the same length" to "the cycles of $\pi$ go to the cycles of $\Phi(\pi)$" left disjointness and uniqueness implicit. Fixed as proposed: Part 4 now uses $\Phi(\pi)^j(\beta(x)) = \beta(\pi^j(x))$ to match the orbits of $\pi$ one to one with those of $\Phi(\pi)$, sizes kept, fixed points included, citing [[grp.permutations.orbits-of-a-permutation]] (added to `assumes`) and part 3 of [[grp.permutations.cycle-decomposition]]. On the further point that cycle decomposition was applied to $\operatorname{Sym}(X)$ rather than $S_N$: [[grp.permutations.cycle-decomposition]] is stated for any finite set $X$, so that use was licensed.
3. *unclear*, [[grp.permutations.false-parity-for-any-generating-set]]. The parenthesis "with the single generator $(1\,2\,3)$ the same happens" followed "not determined modulo $2$ or modulo $3$", but with one generator the length is determined modulo $3$. Fixed: the parenthesis says the parity still fails and the length is now determined modulo $3$; the script asserts it.
4. *nit*, the same unit. The witness generates a subgroup, while the dropped hypothesis suggests generating sets of $S_n$. Fixed (the attacker's optional fix): a sentence adds the generating set $\lbrace (1\,2), (1\,2\,3) \rbrace$ of $S_3$, with $e$ the empty product and $(1\,2\,3)^3$; the script asserts that it generates $S_3$.
5. *nit*, [[grp.permutations.eg-sign-quarter-turn]]. "Each turn multiplies both signs by $-1$" is false for a half turn, and multiplicativity (part 3 of [[grp.permutations.sign-on-a-finite-set]]) was used without being cited. Fixed: the paragraph counts quarter turns, a half turn being two, and cites parts 3 and 4; the script asserts the half turn and the reverse quarter turn.
6. *nit*, the comparison paragraph after the proofs of [[grp.permutations.sign-of-a-cycle]]. Only the first two formulas of [[grp.permutations.sign-formulas]] follow cycle by cycle. Fixed: "the first two formulas", and the third is attributed to Proof C or D.
7. *unclear*, [[x.grp.permutations.sign.01]] (Where else). "The four counts $13, 5, 5, 5$" did not match part (b), which counts one cycle of even length. Fixed as proposed; the script asserts the count in (b).
8. *nit*, [[x.grp.permutations.sign.09]](d). "Which for $n \le 7$ is a $4$-cycle" suggested longer cycles for larger $n$. Fixed: every cycle length divides the order $4$, so the cycle is a $4$-cycle.
9. *nit*, [[x.grp.permutations.sign.10]]. "$17 \nmid k$" was vacuous for $k \le 16$. Fixed: "$1 \le k \le 16$"; the script asserts the list.
10. *nit*, [[x.grp.permutations.sign.21]] (Where else). Exercise 8(c) permutes all seven residues, $\mu_3$ only the six non-zero ones. Fixed: "restricted to the non-zero residues (the fixed point $0$ does not change the sign)".
11. *nit*, [[x.grp.permutations.sign.21]] ("its value on $g$"). It cited [[grp.permutations.sign-of-a-cycle]], a theorem about $S_n$, for a permutation of $U$. Fixed: it now cites part 4 of [[grp.permutations.sign-on-a-finite-set]], $(-1)^{(p-1)-1} = -1$, and keeps the reference to the sign of a cycle as a comparison.
12. *nit*, [[x.grp.permutations.sign.13]] (Where else). For inversions, the analogue of line F is not "changes by exactly one" for an arbitrary transposition. Fixed: "with line F replaced by Steps 1 and 2 of Proof C".
13. *nit*, the front matter, the `assumes` reason for [[grp.homs.homomorphism]] (following round-1 objection 15). Composites of homomorphisms are also used in the converse of the uniqueness proof and in part 3 of [[grp.permutations.sign-on-a-finite-set]], which the reason omitted. Fixed: the reason names both, and lists that theorem among the units about homomorphisms.

Round 2 judged round 1's two *gap* objections (there were no *error* objections), objections 2 and 3, both resolved, apart from the wording points it raised as its objections 1, 2, 5 and 11, fixed above. It gave no verdict on round 1's *unclear* and *nit* objections. No round-1 objection was judged unresolved.

Open after round 2: none. No unit is marked `disputed`.
