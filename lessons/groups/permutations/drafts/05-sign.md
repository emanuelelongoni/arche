---
id: lesson.grp.permutations.sign
title: The sign of a permutation
cluster: grp.permutations
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: Part 3 of the parity theorem, the uniqueness theorem and the solutions of Exercises 4, 12, 16 and 21 are about homomorphisms to the group with elements 1 and -1; they use that a homomorphism sends e to e, inverses to inverses and products to products.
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
    reason: Proof D of the parity theorem and Exercise 14 conjugate a transposition into another by applying the conjugator to its entries.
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
techniques: [tech.track-a-parity-invariant, tech.check-well-definedness, tech.let-the-group-act, tech.induct-on-word-length, tech.conjugate-by-relabelling, tech.check-on-generators, tech.pin-down-a-map-by-generator-images, tech.abelianise, tech.fibres-are-cosets, tech.work-cycle-by-cycle]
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
    to: grp.permutations.sign-formulas
    reason: The proof computes the sign of left multiplication by an element of order 2 from its cycle type, a product of |G|/2 transpositions.
  - from: grp.permutations.eg-sign-permutation-matrices
    rel: contrasts-with
    to: grp.permutations.sign.proof-act-on-the-difference-product
    reason: Both read the sign from an algebraic object on which permutations act; the determinant proves nothing new when det is defined by the Leibniz formula, which contains sgn, while the difference product needs nothing about signs.
checks:
  scripts: [checks/sign.py]
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# The sign of a permutation

Throughout, $n \ge 1$ and $S_n$ is the group of permutations of the set $\lbrace 1, \dots, n \rbrace$. Products are read from right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$, so in $\sigma\tau$ the permutation $\tau$ acts first. A **transposition** $(a\,b)$, with $a \ne b$, swaps $a$ and $b$ and fixes every other point; it is its own inverse. The **adjacent transpositions** are $s_i = (i\;\,i{+}1)$ for $1 \le i \le n - 1$. For $\sigma \in S_n$, $c(\sigma)$ is the number of cycles of $\sigma$ **including its fixed points**, so $c(e) = n$, and the **row** of $\sigma$ is the list $\sigma(1)\ \sigma(2)\ \cdots\ \sigma(n)$. The group $\lbrace 1, -1 \rbrace$ is the set of these two integers under multiplication.

Every permutation of at least two points is a product of transpositions in many ways ([[grp.permutations.cycle-as-transpositions]]). The question of this lesson is what all those ways have in common.

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-sign-words-in-s3-and-s4 check=script -->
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

<!-- unit: kind=definition id=grp.permutations.inversions check=none -->
**Definition (inversions).** Let $\sigma \in S_n$. An **inversion** of $\sigma$ is a pair of positions $i < j$ with $\sigma(i) > \sigma(j)$: a pair of entries of the row that stand in the wrong order. The number of inversions is written $\mathrm{inv}(\sigma)$. It lies between $0$, for $e$ only, and $n(n-1)/2$, for the row $n\ \,n{-}1\ \cdots\ 1$ only. By [[grp.permutations.adjacent-length-is-inversions]], $\mathrm{inv}(\sigma)$ is the least number of adjacent transpositions whose product is $\sigma$.

<!-- unit: kind=definition id=grp.permutations.even-and-odd check=script -->
**Definition (even and odd permutations; the sign).** Let $\sigma \in S_n$. Two formulations are used, and the parity theorem [[grp.permutations.sign]] shows that they agree.

- *By factorisations.* $\sigma$ is **even** if it is a product of an even number of transpositions, and **odd** if it is a product of an odd number of transpositions. The identity is the product of no transpositions, so it is even; this is the only factorisation available when $n = 1$, where there are no transpositions. For $n \ge 2$ every permutation is a product of transpositions ([[grp.permutations.cycle-as-transpositions]]), so it is even or odd. For example $(1\,3\,4) = (1\,4)(1\,3)$ in $S_4$, so the $3$-cycle $(1\,3\,4)$ is even.
- *By the sign.* By part 2 of [[grp.permutations.sign]], no permutation is both even and odd. So the rule
$$\operatorname{sgn}(\sigma) = \begin{cases} 1 & \text{if } \sigma \text{ is even,} \\ -1 & \text{if } \sigma \text{ is odd} \end{cases}$$
defines a function $\operatorname{sgn} : S_n \to \lbrace 1, -1 \rbrace$, the **sign**, and $\sigma$ is even exactly when $\operatorname{sgn}(\sigma) = 1$ and odd exactly when $\operatorname{sgn}(\sigma) = -1$. If $\sigma$ is a product of $m$ transpositions then $\operatorname{sgn}(\sigma) = (-1)^m$.

Before the parity theorem is proved, "even" and "odd" are properties of factorisations, and nothing yet rules out a permutation that is both. No proof in this lesson uses the sign before it has proved that it is well defined.

<!-- unit: kind=theorem id=grp.permutations.sign check=none -->
**Theorem (the parity theorem, and the sign homomorphism).** Let $n \ge 1$.

1. The identity of $S_n$ is not a product of an odd number of transpositions.
2. If $\sigma = \tau_1 \tau_2 \cdots \tau_m = \tau'_1 \tau'_2 \cdots \tau'_{m'}$ with every $\tau_j$ and $\tau'_j$ a transposition, then $m \equiv m' \pmod 2$. So the parity of the number of factors does not depend on the factorisation, and no permutation is both even and odd.
3. The sign $\operatorname{sgn} : S_n \to \lbrace 1, -1 \rbrace$ is a homomorphism, and $\operatorname{sgn}(\tau) = -1$ for every transposition $\tau$. For $n \ge 2$ it is onto.

The lemma [[grp.permutations.parity-reduces-to-the-identity]] shows that for each $n$ the three parts follow from any one of them. Proof A below proves part 1; Proofs B, C and D prove part 2 directly, and Proof D also proves part 3 directly.

<!-- unit: kind=theorem id=grp.permutations.parity-reduces-to-the-identity check=none -->
**Lemma (the three forms of the parity theorem are equivalent).** Fix $n \ge 1$. Parts 1, 2 and 3 of [[grp.permutations.sign]] are equivalent, in this sense: part 1 implies part 2; part 2 implies part 1 and implies that the rule $\sigma \mapsto (-1)^m$, where $\sigma$ is any product of $m$ transpositions, is a well-defined homomorphism with the properties stated in part 3; and if some homomorphism $\varepsilon : S_n \to \lbrace 1, -1 \rbrace$ sends every transposition to $-1$, then part 2 holds and $\varepsilon = \operatorname{sgn}$.

<!-- unit: kind=theorem id=grp.permutations.sign-of-a-cycle check=none -->
**Theorem (the sign of a cycle).** A cycle of length $k \ge 1$ has sign $(-1)^{k-1}$. So a cycle of odd length is an even permutation and a cycle of even length is an odd permutation. In particular transpositions are odd and $3$-cycles are even.

<!-- unit: kind=theorem id=grp.permutations.sign-formulas check=none -->
**Theorem (three ways to compute the sign).** Let $\sigma \in S_n$, and let the cycles of $\sigma$, fixed points included, have lengths $\ell_1, \dots, \ell_c$, so that $c = c(\sigma)$ and $\ell_1 + \cdots + \ell_c = n$. Then

$$\operatorname{sgn}(\sigma) \;=\; \prod_{r=1}^{c} (-1)^{\ell_r - 1} \;=\; (-1)^{\,n - c(\sigma)} \;=\; (-1)^{\mathrm{inv}(\sigma)} .$$

In words: $\sigma$ is odd exactly when it has an odd number of cycles of even length; exactly when $n - c(\sigma)$ is odd; exactly when it has an odd number of inversions.

<!-- unit: kind=theorem id=grp.permutations.sign-is-unique check=none -->
**Theorem (the sign is the only homomorphism to $\lbrace 1, -1 \rbrace$).** Let $n \ge 2$, let $A$ be an abelian group with identity $1_A$, and let $\varphi : S_n \to A$ be a homomorphism. Put $a = \varphi((1\,2))$. Then $a^2 = 1_A$, $\varphi$ takes the value $a$ on every transposition, and

$$\varphi(\sigma) = \begin{cases} 1_A & \text{if } \sigma \text{ is even,} \\ a & \text{if } \sigma \text{ is odd.} \end{cases}$$

Conversely, for every $a \in A$ with $a^2 = 1_A$ this rule is a homomorphism. So the homomorphisms $S_n \to A$ correspond one to one to the elements $a$ of $A$ with $a^2 = 1_A$, and every one of them is $\psi \circ \operatorname{sgn}$ for a homomorphism $\psi : \lbrace 1, -1 \rbrace \to A$. In particular $\operatorname{sgn}$ is the only homomorphism from $S_n$ onto $\lbrace 1, -1 \rbrace$; the only other homomorphism $S_n \to \lbrace 1, -1 \rbrace$ is the trivial one.

## Proofs

<!-- unit: kind=proof id=grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation of=grp.permutations.parity-reduces-to-the-identity check=none -->
**Proof that the three forms are equivalent.**

*Idea.* Two factorisations of the same permutation, one of them read backwards, make a factorisation of the identity whose length is the sum of their lengths.

*Part 1 implies part 2.* Let $\sigma = \tau_1 \cdots \tau_m = \tau'_1 \cdots \tau'_{m'}$ with all factors transpositions. The inverse of a product is the product of the inverses in the reverse order, and each transposition is its own inverse, so $\sigma^{-1} = \tau'_{m'} \cdots \tau'_1$. Hence

$$e = \sigma^{-1}\sigma = \tau'_{m'} \cdots \tau'_2\, \tau'_1\, \tau_1 \tau_2 \cdots \tau_m ,$$

a product of $m + m'$ transpositions. By part 1, $m + m'$ is even, so $m \equiv m' \pmod 2$.

*Part 2 implies part 1.* The identity is the product of $0$ transpositions, so by part 2 every factorisation of $e$ into transpositions has an even number of factors.

*Part 2 implies part 3.* For $n = 1$ the group $S_1$ has one element, $\operatorname{sgn}(e) = 1$, the map is a homomorphism, and there are no transpositions; nothing more is claimed. Let $n \ge 2$. Every $\sigma \in S_n$ is a product of transpositions ([[grp.permutations.cycle-as-transpositions]]), and by part 2 all its factorisations have lengths of one parity, so $\operatorname{sgn}(\sigma) = (-1)^m$ for any factorisation of length $m$; this is [[grp.permutations.even-and-odd]]. If $\sigma = \tau_1 \cdots \tau_m$ and $\pi = \tau'_1 \cdots \tau'_k$, then writing the two factorisations one after the other gives $\sigma\pi = \tau_1 \cdots \tau_m \tau'_1 \cdots \tau'_k$, so

$$\operatorname{sgn}(\sigma\pi) = (-1)^{m+k} = (-1)^m (-1)^k = \operatorname{sgn}(\sigma)\operatorname{sgn}(\pi) .$$

A transposition $\tau$ is a product of one transposition, itself, so $\operatorname{sgn}(\tau) = -1$. The map is onto because $\operatorname{sgn}(e) = 1$ and $\operatorname{sgn}((1\,2)) = -1$.

*A homomorphism that is $-1$ on transpositions gives part 2.* Let $\varepsilon$ be such a homomorphism and $\sigma = \tau_1 \cdots \tau_m = \tau'_1 \cdots \tau'_{m'}$. Then $\varepsilon(\sigma) = \varepsilon(\tau_1) \cdots \varepsilon(\tau_m) = (-1)^m$, and in the same way $\varepsilon(\sigma) = (-1)^{m'}$. So $(-1)^m = (-1)^{m'}$, that is $m \equiv m' \pmod 2$. Then $\varepsilon(\sigma) = (-1)^m = \operatorname{sgn}(\sigma)$ for every $\sigma$ that is a product of transpositions, which for $n \ge 2$ is every $\sigma$ and for $n = 1$ is $\sigma = e$ as the empty product; so $\varepsilon = \operatorname{sgn}$. $\blacksquare$

*Uses.* [[grp.permutations.cycle-as-transpositions]], [[grp.homs.homomorphism]].
*Packaging.* Direct, implication by implication.

<!-- unit: kind=proof id=grp.permutations.sign.proof-identity-is-not-an-odd-product of=grp.permutations.sign check=script -->
**Proof A of the parity theorem: rewrite the factors until the identity visibly moves a point.**

*Idea.* Take a point $a$ of the first factor. Rewrite neighbouring pairs of factors, keeping the product and the number of factors, so that the last factor containing $a$ moves one place to the left at each step. Either two neighbouring factors cancel, which leaves a shorter odd product equal to $e$, or in the end $a$ occurs only in the first factor, and then the product moves $a$.

This proves part 1; the lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 2 and 3.

For odd $m \ge 1$ let $P(m)$ be the statement: no product of $m$ transpositions in $S_n$ is the identity. We prove $P(m)$ for every odd $m$ by strong induction on $m$.

*Base.* A single transposition $(a\,b)$ sends $a$ to $b \ne a$, so it is not $e$. That is $P(1)$.

*Step.* Let $m \ge 3$ be odd, assume $P(m')$ for every odd $m' < m$, and suppose for a contradiction that $e = \tau_1 \tau_2 \cdots \tau_m$ with every $\tau_j$ a transposition. Let $a$ be one of the two points of $\tau_1$. Call the largest $k$ such that $\tau_k$ contains $a$ the *position* of $a$; it exists because $\tau_1$ contains $a$.

*If the position of $a$ is $1$.* Then $\tau_1 = (a\,b)$ for some $b \ne a$, and no other factor contains $a$. Reading the product from the right, $\tau_m, \dots, \tau_2$ each fix $a$ and then $\tau_1$ sends $a$ to $b$. So the product sends $a$ to $b \ne a$ and is not $e$: a contradiction.

*If the position of $a$ is $k \ge 2$.* Write $\tau_k = (a\,x)$. The factor $\tau_{k-1}$ contains both $a$ and $x$, or neither, or $x$ and not $a$, or $a$ and not $x$. These are the four cases.

1. $\tau_{k-1} = (a\,x)$. Then $\tau_{k-1}\tau_k = e$. Deleting these two factors writes $e$ as a product of $m - 2$ transpositions, and $m - 2$ is odd and at least $1$. That contradicts $P(m - 2)$.
2. $\tau_{k-1} = (u\,v)$ with $u, v$ both different from $a$ and $x$. Disjoint permutations commute ([[grp.permutations.disjoint-permutations-commute]]), so $(u\,v)(a\,x) = (a\,x)(u\,v)$. Replace the pair $\tau_{k-1}\tau_k$ by $(a\,x)(u\,v)$.
3. $\tau_{k-1} = (x\,u)$ with $u \ne a$. Then
$$(x\,u)(a\,x) = (a\,u)(u\,x) .$$
Both sides are the $3$-cycle $(a\,u\,x)$. On the left, reading from the right: $a \mapsto x \mapsto u$, $u \mapsto u \mapsto x$, $x \mapsto a \mapsto a$. On the right: $a \mapsto a \mapsto u$, $u \mapsto x \mapsto x$, $x \mapsto u \mapsto a$. Every other point is fixed by all four transpositions. Replace the pair by $(a\,u)(u\,x)$.
4. $\tau_{k-1} = (a\,u)$ with $u \ne x$. Then
$$(a\,u)(a\,x) = (a\,x)(x\,u) .$$
Both sides are the $3$-cycle $(a\,x\,u)$. On the left: $a \mapsto x \mapsto x$, $x \mapsto a \mapsto u$, $u \mapsto u \mapsto a$. On the right: $a \mapsto a \mapsto x$, $x \mapsto u \mapsto u$, $u \mapsto x \mapsto a$. Replace the pair by $(a\,x)(x\,u)$.

In cases 2, 3 and 4 the new product is still $e$ and still has $m$ factors, because only two neighbouring factors were replaced by two factors with the same product. The new factor in place $k - 1$ contains $a$; the new factor in place $k$, which is $(u\,v)$, $(u\,x)$ or $(x\,u)$, does not; and the factors after place $k$ are unchanged and do not contain $a$. So the position of $a$ is now $k - 1$. The first factor still contains $a$: it is unchanged if $k - 1 \ge 2$, and it is the new factor in place $k - 1$ if $k - 1 = 1$.

Repeat. Each repetition lowers the position of $a$ by one, so after at most $k - 1$ repetitions either case 1 occurs, contradicting $P(m-2)$, or the position of $a$ is $1$, which was shown impossible. Either way the assumption $e = \tau_1 \cdots \tau_m$ fails. So $P(m)$ holds. $\blacksquare$

*Uses.* [[grp.permutations.disjoint-permutations-commute]], [[grp.permutations.parity-reduces-to-the-identity]]; otherwise only the rule for multiplying permutations.
*Packaging.* Strong induction on the odd number of factors; inside the step, a contradiction reached by a descent on the position of $a$.

<!-- unit: kind=proof id=grp.permutations.sign.proof-count-cycles of=grp.permutations.sign check=none -->
**Proof B of the parity theorem: follow the number of cycles.**

*Idea.* Each transposition changes the number of cycles by exactly one, so it flips the parity of $n - c$. Starting from $e$, where $n - c = 0$, the parity of $n - c(\sigma)$ therefore records the parity of the number of factors in any factorisation of $\sigma$.

This proves part 2. Let $\sigma = \tau_1 \tau_2 \cdots \tau_m$ with every $\tau_j$ a transposition. Put $\pi_0 = e$ and $\pi_j = \pi_{j-1}\tau_j$ for $1 \le j \le m$, so that $\pi_m = \sigma$. By [[grp.permutations.transposition-merges-or-splits]], multiplying on the right by a transposition changes the number of cycles by exactly one: $c(\pi_j) = c(\pi_{j-1}) \pm 1$. Hence

$$(-1)^{n - c(\pi_j)} = -\,(-1)^{n - c(\pi_{j-1})} \qquad (1 \le j \le m).$$

Since $c(\pi_0) = c(e) = n$, induction on $j$ gives $(-1)^{n - c(\pi_j)} = (-1)^j$, and for $j = m$

$$(-1)^m = (-1)^{\,n - c(\sigma)} .$$

The right-hand side depends only on $\sigma$. So two factorisations of $\sigma$, of lengths $m$ and $m'$, have $(-1)^m = (-1)^{m'}$, which is part 2. The lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 1 and 3, and the display shows $\operatorname{sgn}(\sigma) = (-1)^{n - c(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.transposition-merges-or-splits]], [[grp.permutations.parity-reduces-to-the-identity]].
*Packaging.* Direct: a quantity with two values that every factor flips, followed by induction on the number of factors.

<!-- unit: kind=proof id=grp.permutations.sign.proof-count-inversions of=grp.permutations.sign check=none -->
**Proof C of the parity theorem: follow the number of inversions.**

*Idea.* An adjacent transposition changes the number of inversions by exactly one, and every transposition is a product of an odd number of adjacent ones. So every transposition flips the parity of the number of inversions.

This proves part 2. For $\pi \in S_n$ write $\varepsilon(\pi) = (-1)^{\mathrm{inv}(\pi)}$.

*Step 1: an adjacent transposition flips $\varepsilon$.* Let $1 \le i \le n - 1$. For positions $p < q$ other than the pair $i, i+1$ we have $s_i(p) < s_i(q)$, because $s_i$ exchanges two neighbouring positions and keeps every other position on the same side of both. Since $(\pi s_i)(q) = \pi(s_i(q))$, such a pair $(p, q)$ is an inversion of $\pi s_i$ exactly when $(s_i(p), s_i(q))$ is an inversion of $\pi$, and $(p, q) \mapsto (s_i(p), s_i(q))$ is a bijection from the pairs other than $(i, i+1)$ to themselves. The pair $(i, i+1)$ is an inversion of $\pi s_i$ exactly when $\pi(i+1) > \pi(i)$, that is, exactly when it is not an inversion of $\pi$. So $\mathrm{inv}(\pi s_i) = \mathrm{inv}(\pi) \pm 1$ and $\varepsilon(\pi s_i) = -\varepsilon(\pi)$. This is the lemma inside the proof of [[grp.permutations.adjacent-length-is-inversions]].

*Step 2: every transposition is a product of an odd number of adjacent ones.* Let $1 \le a < b \le n$ and put $w = s_a s_{a+1} \cdots s_{b-2}$, with $w = e$ when $b = a + 1$. Applying $w$ to $b - 1$, the factor $s_{b-2}$ acts first and sends $b - 1$ to $b - 2$, then $s_{b-3}$ sends $b - 2$ to $b - 3$, and so on, until $s_a$ sends $a + 1$ to $a$; so $w(b - 1) = a$. No factor of $w$ moves $b$, so $w(b) = b$. By [[grp.permutations.conjugation-relabels]], $w\, s_{b-1}\, w^{-1} = (w(b-1)\;\, w(b)) = (a\,b)$, that is,

$$(a\,b) = s_a s_{a+1} \cdots s_{b-2}\; s_{b-1}\; s_{b-2} \cdots s_{a+1} s_a ,$$

a product of $(b - 1 - a) + 1 + (b - 1 - a) = 2(b - a) - 1$ adjacent transpositions. Applying Step 1 once for each of these factors, $\varepsilon(\pi\,(a\,b)) = (-1)^{2(b-a)-1}\varepsilon(\pi) = -\varepsilon(\pi)$ for every $\pi \in S_n$.

*Step 3.* Let $\sigma = \tau_1 \cdots \tau_m$ with every $\tau_j$ a transposition, and put $\pi_0 = e$, $\pi_j = \pi_{j-1}\tau_j$. By Step 2, $\varepsilon(\pi_j) = -\varepsilon(\pi_{j-1})$, and $\varepsilon(e) = 1$ because $e$ has no inversions. By induction on $j$, $\varepsilon(\pi_j) = (-1)^j$, so $(-1)^m = (-1)^{\mathrm{inv}(\sigma)}$, which depends only on $\sigma$. That is part 2. The lemma [[grp.permutations.parity-reduces-to-the-identity]] gives parts 1 and 3, and shows $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.adjacent-length-is-inversions]] (the lemma in its proof, repeated in Step 1), [[grp.permutations.conjugation-relabels]], [[grp.permutations.parity-reduces-to-the-identity]].
*Packaging.* Direct: as in Proof B, a quantity with two values that every factor flips, with a reduction from all transpositions to adjacent ones.

<!-- unit: kind=proof id=grp.permutations.sign.proof-act-on-the-difference-product of=grp.permutations.sign check=none -->
**Proof D of the parity theorem: let permutations act on a polynomial.**

*Idea.* Permuting the variables of the polynomial $\Delta = \prod_{i<j}(x_j - x_i)$ can only change its sign. The sign it acquires is multiplicative, because permuting variables is an action of $S_n$, and a transposition changes it.

This proves part 3 directly, by producing the homomorphism. Let $\mathbb{Z}[x_1, \dots, x_n]$ be the ring of polynomials in $n$ variables with integer coefficients.

*The action.* For $\sigma \in S_n$ and a polynomial $f$, let $\sigma \cdot f$ be the polynomial obtained from $f$ by putting $x_{\sigma(k)}$ in place of $x_k$, for every $k$ at the same time:

$$(\sigma \cdot f)(x_1, \dots, x_n) = f(x_{\sigma(1)}, \dots, x_{\sigma(n)}) .$$

So $\sigma \cdot x_k = x_{\sigma(k)}$. A substitution of this kind preserves sums and products and fixes every integer. We check that $\sigma \cdot (\tau \cdot f) = (\sigma\tau) \cdot f$. On a variable,

$$\sigma \cdot (\tau \cdot x_k) = \sigma \cdot x_{\tau(k)} = x_{\sigma(\tau(k))} = (\sigma\tau) \cdot x_k ,$$

because $\tau \cdot x_k$ is the variable with index $\tau(k)$, and $\sigma$ replaces the variable with index $\tau(k)$ by the one with index $\sigma(\tau(k))$. The two maps $f \mapsto \sigma \cdot (\tau \cdot f)$ and $f \mapsto (\sigma\tau) \cdot f$ both preserve sums and products and fix integers, and they agree on every variable. Every polynomial is built from integers and variables by sums and products, so the two maps agree on every polynomial. Also $e \cdot f = f$. So this is a left action of $S_n$ on polynomials. (The care is needed: applying $\sigma$ to the position $k$ instead of to the index $\tau(k)$ would give $x_{\tau(\sigma(k))} = (\tau\sigma) \cdot x_k$, and with that error the rule would look like a right action. Exercise 15 is about this.)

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

So $\varepsilon$ is a homomorphism $S_n \to \lbrace 1, -1 \rbrace$ that sends every transposition to $-1$. By the lemma [[grp.permutations.parity-reduces-to-the-identity]], part 2 holds and $\varepsilon = \operatorname{sgn}$; then parts 1 and 3 follow. For $n = 1$ there is nothing to prove. As a by-product, $\sigma \cdot \Delta = \operatorname{sgn}(\sigma)\,\Delta$ and $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$. $\blacksquare$

*Uses.* [[grp.permutations.conjugation-relabels]], [[grp.permutations.parity-reduces-to-the-identity]], [[grp.homs.homomorphism]].
*Packaging.* Direct: an action on a set of polynomials, read off on one element with two possible images.

**Comparing the four proofs.** All four prove the same theorem, but they rest on three ideas.

- *Proof A* uses nothing but the rule for multiplying permutations. It never mentions $n$, so it works word for word for permutations of an infinite set that move only finitely many points. It gives no formula for the sign, and it is the longest: the induction is there only to deal with cancellation, and the four rewriting rules must each be checked.
- *Proofs B and C* are one idea with two different counters ([[tech.track-a-parity-invariant]]): find a number attached to each permutation that every generator changes by exactly one (the number of cycles; the number of inversions), and read the parity of the length of a word from it. B needs the merge-or-split theorem and works with all transpositions at once; C needs only the easier count for adjacent transpositions, and pays for it with the factorisation of $(a\,b)$ in Step 2. Each delivers a formula for the sign, $(-1)^{n - c(\sigma)}$ and $(-1)^{\mathrm{inv}(\sigma)}$, and B is in effect the proof of [[grp.permutations.minimal-transposition-length]] with the size of each change forgotten.
- *Proof D* is the second idea ([[tech.let-the-group-act]]): find an object on which the group acts and which has exactly two possible images, $\Delta$ and $-\Delta$. Multiplicativity then comes from the action axiom without any work, and the only computation is on one transposition. Of the three ideas it is the one that recurs most widely: an alternating multilinear form changes sign when two of its arguments are exchanged, and the determinant is built on that behaviour. The determinant of a permutation matrix gives the same homomorphism, with the warning recorded in [[grp.permutations.eg-sign-permutation-matrices]].

Proof A is the only one that proves part 1 head on; the others prove part 2 or part 3 and reach part 1 through the lemma.

<!-- unit: kind=proof id=grp.permutations.sign-of-a-cycle.proof-write-the-cycle-as-transpositions of=grp.permutations.sign-of-a-cycle check=none -->
**First proof of the sign of a cycle: count the transpositions.**

*Idea.* A $k$-cycle is a product of $k - 1$ transpositions.

A cycle of length $1$ is the identity, whose sign is $1 = (-1)^0$. Let $k \ge 2$. By [[grp.permutations.cycle-as-transpositions]], $(a_1\,a_2\,\cdots\,a_k) = (a_1\,a_k)(a_1\,a_{k-1}) \cdots (a_1\,a_2)$, a product of $k - 1$ transpositions. By [[grp.permutations.even-and-odd]] and the parity theorem [[grp.permutations.sign]], its sign is $(-1)^{k-1}$. $\blacksquare$

*Uses.* [[grp.permutations.cycle-as-transpositions]], [[grp.permutations.sign]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.sign-of-a-cycle.proof-count-the-inversions-of-a-standard-cycle of=grp.permutations.sign-of-a-cycle check=none -->
**Second proof of the sign of a cycle: count inversions on one representative.**

*Idea.* Conjugate permutations have the same sign, so it is enough to find the sign of one $k$-cycle, and the row of $(1\,2\,\cdots\,k)$ has exactly $k - 1$ inversions.

The sign is a homomorphism to a commutative group, so for $\pi, \sigma \in S_n$

$$\operatorname{sgn}(\pi\sigma\pi^{-1}) = \operatorname{sgn}(\pi)\operatorname{sgn}(\sigma)\operatorname{sgn}(\pi)^{-1} = \operatorname{sgn}(\sigma) .$$

All $k$-cycles in $S_n$ have the same cycle type, so they are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), and all have the sign of $\gamma = (1\,2\,\cdots\,k)$. The row of $\gamma$ is $2\ 3\ \cdots\ k\ 1\ \,k{+}1\ \cdots\ n$. Its inversions are the pairs of positions $(i, k)$ with $i < k$, since $\gamma(i) = i + 1 > 1 = \gamma(k)$. There are no others: the entries in positions $1, \dots, k - 1$ increase; the entries in positions $k + 1, \dots, n$ increase and are larger than every earlier entry; and the entry $1$ in position $k$ is smaller than every later one. So $\mathrm{inv}(\gamma) = k - 1$, and by Proof C or Proof D of [[grp.permutations.sign]], $\operatorname{sgn}(\gamma) = (-1)^{\mathrm{inv}(\gamma)} = (-1)^{k-1}$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.sign.proof-count-inversions]] (for $\operatorname{sgn} = (-1)^{\mathrm{inv}}$), [[grp.permutations.sign]].
*Packaging.* Direct: reduce to one representative of a conjugacy class.

The first proof uses a factorisation and the second a count; the second shows that the sign is a function of the cycle type before any formula is known, which is the reason [[grp.permutations.sign-formulas]] can be checked cycle by cycle.

<!-- unit: kind=proof id=grp.permutations.sign-formulas.proof-evaluate-on-a-cycle of=grp.permutations.sign-formulas check=none -->
**Proof of the three formulas: evaluate on cycles.**

*Idea.* The sign is multiplicative, a permutation is the product of its cycles, and the sign of a cycle is known.

By [[grp.permutations.cycle-decomposition]], $\sigma = \gamma_1 \gamma_2 \cdots \gamma_c$, where $\gamma_r$ is the cycle of $\sigma$ of length $\ell_r$; a cycle of length $1$ is the identity and may be included in the product without changing it. The sign is a homomorphism (part 3 of [[grp.permutations.sign]]) and $\operatorname{sgn}(\gamma_r) = (-1)^{\ell_r - 1}$ by [[grp.permutations.sign-of-a-cycle]], so

$$\operatorname{sgn}(\sigma) = \prod_{r=1}^{c} (-1)^{\ell_r - 1} = (-1)^{\sum_r (\ell_r - 1)} = (-1)^{\,n - c} ,$$

because the lengths add up to $n$. The product $\prod_r (-1)^{\ell_r - 1}$ is $-1$ exactly when an odd number of its factors are $-1$, that is, when an odd number of the $\ell_r$ are even. The third formula, $\operatorname{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$, was shown in Step 3 of [[grp.permutations.sign.proof-count-inversions]], and again in [[grp.permutations.sign.proof-act-on-the-difference-product]]. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.sign]], [[grp.permutations.sign-of-a-cycle]] (by its first proof, so that nothing here is circular), [[grp.permutations.sign.proof-count-inversions]].
*Packaging.* Direct: split into cycles and multiply.

The formula $(-1)^{n - c(\sigma)}$ also comes straight out of Proof B, without the cycles being taken one at a time.

<!-- unit: kind=proof id=grp.permutations.sign-is-unique.proof-transpositions-are-conjugate-and-generate of=grp.permutations.sign-is-unique check=none -->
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

<!-- unit: kind=example id=grp.permutations.eg-sign-s3-by-inversions check=script -->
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

<!-- unit: kind=example id=grp.permutations.eg-sign-by-cycle-type check=script -->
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

<!-- unit: kind=example id=grp.permutations.eg-sign-difference-product-n3 check=script -->
**Example (the difference product for three variables).** For $n = 3$,

$$\Delta = (x_2 - x_1)(x_3 - x_1)(x_3 - x_2) .$$

Under $(1\,2)$, which puts $x_2$ for $x_1$ and $x_1$ for $x_2$,

$$(1\,2) \cdot \Delta = (x_1 - x_2)(x_3 - x_2)(x_3 - x_1) = -\Delta ,$$

since the first factor is the negative of $x_2 - x_1$ and the other two are the factors $x_3 - x_1$ and $x_3 - x_2$ of $\Delta$ in the other order. Under $(1\,2\,3)$, which puts $x_2$ for $x_1$, $x_3$ for $x_2$ and $x_1$ for $x_3$,

$$(1\,2\,3) \cdot \Delta = (x_3 - x_2)(x_1 - x_2)(x_1 - x_3) = (x_3 - x_2) \cdot \big(-(x_2 - x_1)\big) \cdot \big(-(x_3 - x_1)\big) = \Delta .$$

Two factors change sign, matching the two inversions of $(1\,2\,3)$ in the table of $S_3$ above.

<!-- unit: kind=example id=grp.permutations.eg-sign-reversal check=none -->
**Example (the reversal).** Let $\omega_n \in S_n$ be the reversal $i \mapsto n + 1 - i$, with row $n\ \,n{-}1\ \cdots\ 1$. Every pair of positions is an inversion, so $\mathrm{inv}(\omega_n) = n(n-1)/2$. Its cycles are the transpositions $(i\;\,n{+}1{-}i)$ for $i < (n+1)/2$, together with the fixed point $(n+1)/2$ when $n$ is odd, so $\omega_n$ is a product of $\lfloor n/2 \rfloor$ disjoint transpositions and $n - c(\omega_n) = \lfloor n/2 \rfloor$. Both formulas of [[grp.permutations.sign-formulas]] must give the same parity, and they do: $n(n-1)/2$ and $\lfloor n/2 \rfloor$ are both even when $n \equiv 0$ or $1 \pmod 4$ and both odd when $n \equiv 2$ or $3 \pmod 4$. (Write $n = 4q + r$ with $0 \le r \le 3$; then $n(n-1)/2$ is $2q(4q-1)$, $2q(4q+1)$, $(4q+1)(2q+1)$ or $(2q+1)(4q+3)$, and $\lfloor n/2 \rfloor$ is $2q$, $2q$, $2q+1$ or $2q+1$.) So $\omega_n$ is even exactly when $n \equiv 0$ or $1 \pmod 4$: the reversals of $4$ and $5$ points are even, those of $6$ and $7$ points are odd.

<!-- unit: kind=example id=grp.permutations.eg-sign-quarter-turn check=script -->
**Example (a quarter turn of a face of a Rubik's cube).** The cube has $8$ corner pieces and $12$ edge pieces that move; the centres of the faces stay where they are. Ignore which way round a piece sits and record only where each piece is. A quarter turn of one face moves the four corners of that face round a $4$-cycle and the four edges of that face round another $4$-cycle, and leaves the other pieces in place. On the $8$ corner positions it is a $4$-cycle, so it is odd; on the $12$ edge positions it is a $4$-cycle, so it is odd; on all $20$ positions it is a product of two $4$-cycles, so it is even.

So after any sequence of face turns the permutation of the corners and the permutation of the edges have the same sign: each turn multiplies both signs by $-1$. A position reached from the solved cube by exchanging two corners, with every other piece in its place, has corner sign $-1$ and edge sign $1$, so no sequence of face turns reaches it.

<!-- unit: kind=example id=grp.permutations.eg-sign-permutation-matrices check=none -->
**Example, with a caution (the determinant of a permutation matrix).** For $\sigma \in S_n$ let $P_\sigma$ be the $n \times n$ matrix whose $j$-th column is the standard basis vector $e_{\sigma(j)}$, so that $P_\sigma e_j = e_{\sigma(j)}$. Then $P_\sigma P_\tau e_j = P_\sigma e_{\tau(j)} = e_{\sigma(\tau(j))} = P_{\sigma\tau} e_j$ for every $j$, so $P_\sigma P_\tau = P_{\sigma\tau}$ and $\sigma \mapsto P_\sigma$ is a homomorphism to the invertible matrices. For a transposition $\tau$, $P_\tau$ is the identity matrix with two columns exchanged, so $\det P_\tau = -1$. Since the determinant is multiplicative, $\sigma \mapsto \det P_\sigma$ is a homomorphism to $\lbrace 1, -1 \rbrace$ that is $-1$ on transpositions, and by the lemma [[grp.permutations.parity-reduces-to-the-identity]] it is $\operatorname{sgn}$.

*The caution.* This is a proof of the parity theorem only if the determinant, its multiplicativity and its change of sign under an exchange of columns were established without the sign. If $\det$ is defined by the Leibniz formula $\det M = \sum_{\pi \in S_n} \operatorname{sgn}(\pi)\, M_{\pi(1),1} \cdots M_{\pi(n),n}$, the sign is part of the definition, and the proofs of those two properties use that $\operatorname{sgn}$ is well defined and multiplicative: the argument is circular. It becomes a proof when the determinant is built another way, for example defined by expansion along the first column, one size at a time, and shown to be multilinear and alternating and multiplicative from that definition.

<!-- unit: kind=false-statement id=grp.permutations.false-even-order-means-odd check=script -->
**False: "a permutation of even order is odd."**

*Why it is tempting.* A transposition has order $2$ and is odd, a $4$-cycle has order $4$ and is odd, and in $S_3$ the elements of even order are exactly the odd ones.

*Witness.* $(1\,2)(3\,4)$ in $S_4$ has order $2$ and is a product of two transpositions, so it is even.

*Where the argument fails.* The order is the least common multiple of the cycle lengths, while the sign multiplies one factor $-1$ for each cycle of even length. One cycle of even length makes the order even; only an odd number of them makes the permutation odd. The converse direction does hold: a permutation of odd order has only cycles of odd length, so it is even (Exercise 3).

<!-- unit: kind=false-statement id=grp.permutations.false-even-length-cycle-is-even check=script -->
**False: "a cycle of even length is an even permutation."**

*Why it is tempting.* The words match, and the length of a cycle is the obvious number to attach to it.

*Witness.* The transposition $(1\,2)$ in $S_2$ is a cycle of length $2$ and is odd; so is the $4$-cycle $(1\,2\,3\,4)$.

*Where the argument fails.* The parity of a cycle is that of the number of transpositions needed to write it, which is one less than its length ([[grp.permutations.sign-of-a-cycle]]). Even length means odd permutation, and odd length means even permutation.

<!-- unit: kind=false-statement id=grp.permutations.false-sign-is-parity-of-cycle-count check=script -->
**False: "$\operatorname{sgn}(\sigma) = (-1)^{c(\sigma)}$, where $c(\sigma)$ is the number of cycles."**

*Why it is tempting.* The correct formula $(-1)^{n - c(\sigma)}$ involves only the number of cycles, and for even $n$ the two agree.

*Witness.* The identity of $S_3$ has $c = 3$ cycles, all fixed points, so the formula gives $-1$, but the identity is even. The identity of $S_1$ fails in the same way.

*Where the argument fails.* $(-1)^{n - c} = (-1)^n (-1)^{c}$, so the false formula is right for every $\sigma$ when $n$ is even and wrong for every $\sigma$ when $n$ is odd. Counting the cycles is right; forgetting that the identity has $n$ of them is the error.

<!-- unit: kind=false-statement id=grp.permutations.false-every-even-permutation-is-a-square check=script -->
**False: "every even permutation is the square of a permutation."**

*Why it is tempting.* Every square is even ($\operatorname{sgn}(\pi^2) = \operatorname{sgn}(\pi)^2 = 1$), and for $n \le 5$ every even permutation is a square: a $3$-cycle is the square of its inverse, a $5$-cycle is the square of its cube, and a product of two disjoint transpositions $(a\,b)(c\,d)$ is the square of the $4$-cycle $(a\,c\,b\,d)$.

*Witness.* $\sigma = (1\,2\,3\,4)(5\,6)$ in $S_6$ is even, being a product of two cycles of even length, and it is not a square. By [[grp.permutations.squares-in-sn]], a permutation is a square exactly when, for each even length, it has an even number of cycles of that length; $\sigma$ has one cycle of length $4$. A search of $S_n$ for $n \le 6$ finds no other witness: for $n \le 5$ every even permutation is a square, and in $S_6$ the even permutations that are not squares are exactly those of type $4\,2$.

*Where the argument fails.* "Square implies even" holds because $\operatorname{sgn}$ is a homomorphism to a group in which every square is $1$. The converse would need the squares to fill a whole subgroup of index $2$, and the squares need not form a subgroup at all.

<!-- unit: kind=false-statement id=grp.permutations.false-parity-for-any-generating-set check=script -->
**False: "for any set of generators, the parity of the number of factors is determined by the element" (the hypothesis that the generators are transpositions, dropped).**

*Why it is tempting.* That is what the parity theorem says about transpositions, and its statement does not seem to use anything special about them.

*Witness.* In $A_3$, generated by the $3$-cycle $(1\,2\,3)$, we have $(1\,2\,3) = (1\,3\,2)(1\,3\,2)$: one element is a product of one $3$-cycle and also of two. Likewise $e = (1\,2\,3)(1\,3\,2) = (1\,2\,3)(1\,2\,3)(1\,2\,3)$, so the number of $3$-cycle factors is not determined modulo $2$ or modulo $3$.

*Where the argument fails.* Every proof of the parity theorem produces, or rests on, a homomorphism to $\lbrace 1, -1 \rbrace$ that sends each generator to $-1$ (the lemma [[grp.permutations.parity-reduces-to-the-identity]]). A homomorphism sends an element of order $3$ to an element whose order divides $3$, and in $\lbrace 1, -1 \rbrace$ that is $1$. So no such homomorphism exists for $3$-cycles, and the parity of the number of factors means nothing.

<!-- unit: kind=false-statement id=grp.permutations.false-every-hom-from-sn-factors-through-the-sign check=script -->
**False: "every homomorphism out of $S_n$ factors through the sign" (the hypothesis that the target is abelian, dropped from [[grp.permutations.sign-is-unique]]).**

*Why it is tempting.* The uniqueness theorem says it for every abelian target, with no other condition.

*Witness.* The identity map $S_3 \to S_3$ is a homomorphism. The identity and $(1\,2\,3)$ have the same sign but different images, so the map is not $\psi \circ \operatorname{sgn}$ for any $\psi$.

*Where the argument fails.* In the proof, $\varphi(\pi\tau\pi^{-1}) = \varphi(\pi)\varphi(\tau)\varphi(\pi)^{-1}$ equals $\varphi(\tau)$ only because the target is abelian. In $S_3$ the images of the three transpositions are three different elements.
