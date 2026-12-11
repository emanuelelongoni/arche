---
id: lesson.grp.permutations.conjugacy
title: "Conjugacy in S_n: relabelling, cycle type and centralisers"
cluster: grp.permutations
state: draft
assumes:
  - id: grp.cosets.conjugate
    reason: Conjugate elements and conjugacy classes are defined there, with the fact that conjugacy is an equivalence relation; every statement of this lesson is about them.
  - id: grp.cosets.conjugation-preserves-structure
    reason: "The proof of the relabelling formula passes from one cycle to a product of cycles using that conjugation by a fixed element respects products; Exercises 12(b), 19 and 20 use the same fact, and 12(b) also that conjugate elements have the same order."
  - id: grp.cosets.centraliser
    reason: The centraliser C_G(x) and the fact that it is a subgroup are used in the theorems on centralisers and in the coset description of all conjugators.
  - id: grp.cosets.centre
    reason: The theorem on the centre of S_n is about Z(S_n), defined as the set of elements commuting with every element.
  - id: grp.cosets.class-of-central-element
    reason: "Proof B that Z(S_n) is trivial, and Exercise 6(b), use that an element is central exactly when its conjugacy class has one element."
  - id: grp.cosets.class-size-is-index
    reason: "Proof B of the centraliser formula, the counting proof for an n-cycle, part 2 of the corollary on distinct cycle lengths, Proof B on the centre and the solutions of Exercises 4 and 13 use that the class of x has [G : C_G(x)] elements."
  - id: grp.cosets.index
    reason: Class sizes are indices of centralisers.
  - id: grp.cosets.lagrange
    reason: "Turns an index [S_n : C] into n!/|C| in the counting proofs (Proof B of the centraliser formula, Proof B for a long cycle, part 2 of the corollary on distinct cycle lengths, Proof B on the centre) and in Exercise 20, and rules out subsets of the wrong size in Exercise 15."
  - id: grp.permutations.cycle
    reason: Cycles, supports and fixed points are the objects that conjugation relabels.
  - id: grp.permutations.cycle-decomposition
    reason: "Part 3 of the relabelling proof, the proof of the conjugacy criterion, Proof A of the centraliser formula and the proof on coprime powers use that the disjoint cycle decomposition is unique up to the order of the factors."
  - id: grp.permutations.disjoint-permutations-commute
    reason: "The proof on coprime powers raises a product of disjoint cycles to a power factor by factor; Proof A of the centraliser formula (the subgroup R), the corollary on distinct cycle lengths, step 4 of Exercise 7 and the solutions of Exercises 11, 18 and 21 use that permutations with disjoint supports commute."
  - id: grp.permutations.cycle-type
    reason: The conjugacy criterion is stated in terms of cycle type, with fixed points counted as parts of size 1.
  - id: grp.permutations.count-by-cycle-type
    reason: "Proof B of the centraliser formula, the counting proof for an n-cycle and the solutions of Exercises 20(b) and 22 use the number n! / prod i^(m_i) m_i! of permutations of a given type."
  - id: grp.permutations.power-of-a-cycle
    reason: "The proof that sigma is conjugate to its coprime powers uses that the k-th power of an l-cycle is one l-cycle when gcd(k, l) = 1; the counting proof for an n-cycle and Exercise 20 use that a k-cycle has order k; Exercise 12(c) uses the general case, that the square of a cycle of even length 2l is two cycles of length l."
  - id: grp.permutations.order-from-cycle-type
    reason: "The proof on coprime powers uses that every cycle length divides the order; Exercise 16 compares the order, the lcm of the cycle lengths, with the order of the centraliser; Exercise 4 reads the orders off the cycle types; Exercise 21 uses that a product of disjoint transpositions has order 2."
  - id: grp.permutations.sign
    reason: "Forward reference: the sign is lesson 05 of this cluster, after this one. Part 3 of the corollary on distinct cycle lengths and its proof use that the sign is a homomorphism. Exercise 7 does not need this entry: its preamble states the parity facts it uses."
  - id: grp.permutations.even-and-odd
    reason: "Forward reference, as for the sign: part 3 of the corollary on distinct cycle lengths speaks of even permutations and of A_n, the set of them."
  - id: grp.permutations.sign-of-a-cycle
    reason: "Forward reference, as for the sign: the proof of part 3 of the corollary on distinct cycle lengths uses that a cycle of odd length is even."
  - id: grp.foundations.order-of-power
    reason: "Exercise 12(b) uses that sigma^k has order m / gcd(k, m) when sigma has order m."
  - id: grp.foundations.generators-of-cyclic
    reason: "Exercise 19 uses that the generators of a cyclic group of order m are the powers with exponent coprime to m; Exercise 20 also uses that there are phi(k) of them."
  - id: grp.foundations.units-mod-n
    reason: "Exercise 20 states the order of the normaliser with Euler's phi, the number of residues modulo k coprime to k, defined there."
  - id: grp.cosets.normal-subgroup
    reason: "Exercise 15 uses that a normal subgroup contains every conjugate of each of its elements, so it is a union of conjugacy classes."
  - id: grp.cosets.normaliser
    reason: "Exercises 14 and 20 are about the normaliser N_G(H) of a subgroup, defined there."
  - id: grp.cosets.conjugates-of-subgroup-count
    reason: "Exercise 14 uses that a subgroup H of G has [G : N_G(H)] conjugates, to find the order of the normaliser from the number of conjugates; Exercise 20 uses it in the other direction."
techniques: [tech.conjugate-by-relabelling, tech.fibres-are-cosets, tech.count-by-successive-choices, tech.compare-sizes-to-force-equality, tech.count-two-ways, tech.build-normal-subgroups-from-classes, tech.act-by-conjugation-on-subgroups, tech.transport-structure-along-an-isomorphism, tech.realise-inside-a-concrete-group, tech.tabulate-and-guess]
connections:
  - from: grp.permutations.conjugacy-is-cycle-type
    rel: uses
    to: grp.permutations.conjugation-relabels
    reason: One direction of the criterion is the relabelling formula; the other builds the conjugator and checks it with the same formula.
  - from: grp.permutations.conjugation-relabels
    rel: same-idea-as
    to: grp.permutations.sym-depends-only-on-cardinality
    reason: Conjugating by sigma is the isomorphism Sym(X) -> Sym(X), rho -> sigma rho sigma^-1, induced by the bijection sigma of X onto itself, so it renames the points and keeps the shape.
  - from: grp.permutations.centraliser-of-permutation
    rel: equivalent-to
    to: grp.permutations.count-by-cycle-type
    reason: Given the conjugacy criterion and |class| times |centraliser| = n!, each formula gives the other; Proof A of the centraliser formula does not use the count, so it proves the count again.
  - from: grp.permutations.class-splitting-in-an
    rel: uses
    to: grp.permutations.centraliser-of-permutation
    reason: "For n >= 2, a class of S_n inside A_n splits exactly when the centraliser in S_n contains no odd permutation, which is read off from the generators R and W of the centraliser."
  - from: grp.permutations.conjugacy-is-cycle-type
    rel: contrasts-with
    to: grp.permutations.class-splitting-in-an
    reason: In S_n the cycle type decides conjugacy; in A_n it does not, since the conjugator built by aligning cycles may be odd.
  - from: grp.permutations.aut-of-sn
    rel: uses
    to: grp.permutations.centre-of-sn
    reason: For n >= 3 the centre is trivial, so conjugation gives an injective map from S_n to its group of inner automorphisms.
  - from: grp.permutations.centraliser-of-n-cycle
    rel: specialises
    to: grp.permutations.centraliser-of-permutation
    reason: For an n-cycle, or an (n-1)-cycle with n >= 3, the formula gives n or n - 1, the order of the cyclic subgroup generated.
checks:
  scripts: [checks/conjugacy.py]
  attack: {date: 2026-12-05, objections: 25, open: 0, note: "two rounds: round 1 read the whole lesson (12 objections: 1 error, 3 gap, 3 unclear, 5 nit); round 2 examined 23 units (those changed or added after round 1 and the error and gap units), the assumes reasons and the Connections section (13 objections: 2 error, 4 unclear, 7 nit); all fixed; nothing disputed"}
---

# Conjugacy in $S_n$: relabelling, cycle type and centralisers

Throughout, permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. The conjugate of $\tau$ by $\sigma$ is $\sigma\tau\sigma^{-1}$, and two elements are conjugate in a group $G$ when one is a conjugate of the other by an element of $G$ ([[grp.cosets.conjugate]]). The cycle type of a permutation counts its fixed points as cycles of length $1$ ([[grp.permutations.cycle-type]]).

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-conjugacy-relabel-two-ways check=attacked,script -->
**One permutation, conjugated twice.**

Let $\tau = (1\,2\,3)(4\,5)$ in $S_5$. To compute $\sigma\tau\sigma^{-1}$ at a point $x$: apply $\sigma^{-1}$, then $\tau$, then $\sigma$.

*Case 1: conjugate by $\sigma = (1\,4)(2\,5\,3)$.* As a table, $\sigma$ sends $1, 2, 3, 4, 5$ to $4, 5, 2, 1, 3$, so $\sigma^{-1}$ sends $1, 2, 3, 4, 5$ to $4, 3, 5, 1, 2$. Then

| $x$ | $\sigma^{-1}(x)$ | $\tau(\sigma^{-1}(x))$ | $\sigma(\tau(\sigma^{-1}(x)))$ |
|---|---|---|---|
| $1$ | $4$ | $5$ | $3$ |
| $2$ | $3$ | $1$ | $4$ |
| $3$ | $5$ | $4$ | $1$ |
| $4$ | $1$ | $2$ | $5$ |
| $5$ | $2$ | $3$ | $2$ |

So $\sigma\tau\sigma^{-1}$ sends $1 \mapsto 3 \mapsto 1$ and $2 \mapsto 4 \mapsto 5 \mapsto 2$: it is $(1\,3)(2\,4\,5)$.

*Case 2: conjugate by $(1\,2)$.* This element is its own inverse. The same procedure gives $1 \mapsto 2 \mapsto 3 \mapsto 3$, $2 \mapsto 1 \mapsto 2 \mapsto 1$, $3 \mapsto 3 \mapsto 1 \mapsto 2$, and $4 \mapsto 5$, $5 \mapsto 4$, all fixed by $(1\,2)$ before and after. So $(1\,2)\tau(1\,2)^{-1} = (1\,3\,2)(4\,5)$.

**Prompt.** In each case take the bracket expression $(1\,2\,3)(4\,5)$ and replace every symbol $i$ in it by its image under the conjugating element. Compare what you get with the answer computed point by point. What do the two answers have in common with $\tau$, and what has changed?

<details>
<summary>What the two cases share</summary>

In Case 1, replacing each symbol by its image under $\sigma$ turns $(1\,2\,3)(4\,5)$ into $(4\,5\,2)(1\,3)$, and $(4\,5\,2)$ is the same cycle as $(2\,4\,5)$: this is the answer. In Case 2, replacing $1$ by $2$ and $2$ by $1$ turns it into $(2\,1\,3)(4\,5)$, and $(2\,1\,3) = (1\,3\,2)$: again the answer. The point-by-point computation was not needed.

In both cases the answer has the same shape as $\tau$: one $3$-cycle and one $2$-cycle on disjoint points. Only the names of the points have changed, and they have changed by the conjugating element. The reason: if $\tau$ sends $a$ to $b$, then $\sigma\tau\sigma^{-1}$ sends $\sigma(a)$ to $\sigma(b)$, since $\sigma^{-1}$ first takes $\sigma(a)$ back to $a$. Conjugating renames the points and keeps every arrow.

</details>

## Statements

<!-- unit: kind=theorem id=grp.permutations.conjugation-relabels check=attacked -->
**Theorem (conjugation relabels).** Let $\sigma \in S_n$.

1. For a $k$-cycle $(a_1\,a_2\,\dots\,a_k)$ in $S_n$,
$$\sigma\,(a_1\,a_2\,\dots\,a_k)\,\sigma^{-1} = (\sigma(a_1)\,\sigma(a_2)\,\dots\,\sigma(a_k)).$$
In particular every conjugate of a $k$-cycle is a $k$-cycle.
2. If $\tau = c_1 c_2 \cdots c_r$ is a product of cycles, disjoint or not, then $\sigma\tau\sigma^{-1}$ is the product, in the same order, of the cycles obtained from $c_1, \dots, c_r$ by applying $\sigma$ to every entry.
3. If $c_1, \dots, c_r$ are the disjoint cycles of $\tau$, then the relabelled cycles are again disjoint, so their product is the disjoint cycle decomposition of $\sigma\tau\sigma^{-1}$. Consequently $\sigma\tau\sigma^{-1}$ has the same cycle type as $\tau$.

<!-- unit: kind=theorem id=grp.permutations.conjugacy-is-cycle-type check=attacked -->
**Theorem (conjugacy in $S_n$ is cycle type).** Let $\tau, \rho \in S_n$.

1. $\tau$ and $\rho$ are conjugate in $S_n$ if and only if they have the same cycle type.
2. If they have the same cycle type, write $\rho$ under $\tau$, each written as a product of disjoint cycles with every fixed point written as a cycle of length $1$, so that each cycle of $\rho$ stands under a cycle of $\tau$ of the same length. The permutation $\sigma$ sending each entry of $\tau$ to the entry directly beneath it satisfies $\sigma\tau\sigma^{-1} = \rho$.
3. If $\sigma\tau\sigma^{-1} = \rho$, the set of all $\sigma' \in S_n$ with $\sigma'\tau\sigma'^{-1} = \rho$ is the left coset $\sigma\, C_{S_n}(\tau)$.

<!-- unit: kind=theorem id=grp.permutations.number-of-classes-of-sn check=attacked -->
**Theorem (classes of $S_n$ and partitions).** Sending a conjugacy class of $S_n$ to the cycle type of its elements is a well-defined bijection from the set of conjugacy classes of $S_n$ to the set of partitions of $n$. So $S_n$ has exactly $p(n)$ conjugacy classes, where $p(n)$ is the number of partitions of $n$. The first values are $p(1), \dots, p(8) = 1, 2, 3, 5, 7, 11, 15, 22$.

<!-- unit: kind=theorem id=grp.permutations.centraliser-of-permutation check=attacked -->
**Theorem (centraliser of a permutation).** Let $\tau \in S_n$ have $m_i$ cycles of length $i$ for each $i$, fixed points counted as cycles of length $1$, so that $\sum_i i\,m_i = n$.

1. $$|C_{S_n}(\tau)| = \prod_{i=1}^{n} i^{m_i}\, m_i! .$$
2. Write $\tau = c_1 c_2 \cdots c_r$, listing every cycle, those of length $1$ included, with $c_j = (a_{j,1}\,a_{j,2}\,\dots\,a_{j,k_j})$. Here, as in the convention of [[grp.permutations.cycle-decomposition]], a cycle $(a)$ of length $1$ is a written symbol recording the fixed point $a$, one for each fixed point; its *entry set* is $\lbrace a \rbrace$, and as a permutation it is $e$. With this convention the entry sets of $c_1, \dots, c_r$ are the orbits of $\tau$, and the list $c_1, \dots, c_r$ is determined by $\tau$ up to the order of the list and the choice of the first entry of each cycle. Let $R$ be the subgroup generated by $c_1, \dots, c_r$. For each permutation $\pi$ of the indices $1, \dots, r$ with $k_{\pi(j)} = k_j$ for every $j$, let $w_\pi$ be the permutation sending $a_{j,t}$ to $a_{\pi(j),t}$ for all $j$ and $t$, and let $W$ be the set of all these $w_\pi$. Then $R$ and $W$ are subgroups of $C_{S_n}(\tau)$ of orders $\prod_j k_j = \prod_i i^{m_i}$ and $\prod_i m_i!$, and every element of $C_{S_n}(\tau)$ can be written in exactly one way as $u w$ with $u \in R$ and $w \in W$.

So the centraliser is generated by the cycles of $\tau$ together with permutations that carry each cycle of $\tau$ onto a cycle of the same length, entry by entry.

<!-- unit: kind=theorem id=grp.permutations.centraliser-distinct-cycle-lengths check=attacked -->
**Corollary (cycles of pairwise distinct lengths).** Let $\alpha \in S_n$ have disjoint cycle decomposition $\alpha = \gamma_1 \gamma_2 \cdots \gamma_m$, where every point lies in exactly one $\gamma_j$ (fixed points are cycles of length $1$) and the lengths $k_1, \dots, k_m$ are pairwise distinct. Then:

1. $C_{S_n}(\alpha) = \lbrace \gamma_1^{e_1} \gamma_2^{e_2} \cdots \gamma_m^{e_m} : e_j \in \mathbb{Z} \rbrace$, an abelian group of order $k_1 k_2 \cdots k_m$.
2. $\alpha$ has exactly $n! / (k_1 k_2 \cdots k_m)$ conjugates in $S_n$.
3. If moreover every $k_j$ is odd, every element of $C_{S_n}(\alpha)$ is an even permutation, so $C_{S_n}(\alpha) \le A_n$, where $A_n$ is the set of even permutations in $S_n$.

Part 3 uses the sign of a permutation and the words even and odd, which come later in this cluster ([[lesson.grp.permutations.sign]]), and is listed among the lesson's assumptions for that reason. For $n \ge 2$ it is the case of [[grp.permutations.class-splitting-in-an]] in which a class of $S_n$ splits in $A_n$; for $n = 1$ the type $1$ has distinct odd parts, but $A_1 = S_1$ and nothing splits. The hypothesis that the lengths are distinct, fixed points included, cannot be dropped in part 2: see [[grp.permutations.false-conjugacy-class-size-ignores-repeats]].

<!-- unit: kind=theorem id=grp.permutations.centraliser-of-n-cycle check=attacked -->
**Theorem (centraliser of a long cycle).** Let $n \ge 1$.

1. If $\alpha$ is an $n$-cycle in $S_n$, then $C_{S_n}(\alpha) = \langle \alpha \rangle$, of order $n$: the permutations commuting with $\alpha$ are exactly its $n$ powers.
2. If $n \ge 3$ and $\beta$ is an $(n-1)$-cycle in $S_n$, then $C_{S_n}(\beta) = \langle \beta \rangle$, of order $n - 1$.

The hypothesis $n \ge 3$ in part 2 is needed: for $n = 2$ an "$(n-1)$-cycle" is the identity, whose centraliser is all of $S_2$.

<!-- unit: kind=theorem id=grp.permutations.centre-of-sn check=attacked -->
**Theorem (the centre of $S_n$).** For $n \ge 3$, $Z(S_n) = \lbrace e \rbrace$. For $n \le 2$, $S_n$ is abelian and $Z(S_n) = S_n$.

<!-- unit: kind=theorem id=grp.permutations.conjugate-to-coprime-powers check=attacked -->
**Theorem (conjugate to its coprime powers).** Let $\sigma \in S_n$ have order $m$, and let $k$ be an integer with $\gcd(k, m) = 1$. Then $\sigma^k$ has the same cycle type as $\sigma$, so $\sigma^k$ is conjugate to $\sigma$ in $S_n$. In particular ($k = -1$) every element of $S_n$ is conjugate to its inverse.

## Proofs

<!-- unit: kind=proof id=grp.permutations.conjugation-relabels.proof-chase-one-point of=grp.permutations.conjugation-relabels check=attacked -->
**Proof that conjugation relabels.**

*Idea.* $\sigma\tau\sigma^{-1}$ undoes $\sigma$, applies $\tau$, and redoes $\sigma$. So it does to $\sigma(a)$ what $\tau$ does to $a$, with the answer renamed by $\sigma$.

*Part 1.* Let $c = (a_1\,\dots\,a_k)$, with indices read modulo $k$, so $c(a_i) = a_{i+1}$ and $c$ fixes every point outside $\lbrace a_1, \dots, a_k \rbrace$. Let $y$ be a point. If $y = \sigma(a_i)$ for some $i$, then $\sigma^{-1}(y) = a_i$, so

$$\sigma c \sigma^{-1}(y) = \sigma(c(a_i)) = \sigma(a_{i+1}).$$

If $y$ is not of the form $\sigma(a_i)$, then $\sigma^{-1}(y)$ is not one of $a_1, \dots, a_k$, so $c$ fixes it and $\sigma c \sigma^{-1}(y) = \sigma(\sigma^{-1}(y)) = y$. The points $\sigma(a_1), \dots, \sigma(a_k)$ are distinct because $\sigma$ is injective. So $\sigma c \sigma^{-1}$ sends $\sigma(a_i)$ to $\sigma(a_{i+1})$ for each $i$ and fixes every other point: it is the $k$-cycle $(\sigma(a_1)\,\dots\,\sigma(a_k))$.

*Part 2.* Conjugation by $\sigma$ respects products ([[grp.cosets.conjugation-preserves-structure]]): inserting $\sigma^{-1}\sigma = e$ between the factors,

$$\sigma c_1 c_2 \cdots c_r \sigma^{-1} = (\sigma c_1 \sigma^{-1})(\sigma c_2 \sigma^{-1}) \cdots (\sigma c_r \sigma^{-1}),$$

and each factor on the right is given by part 1.

*Part 3.* The support of the relabelled cycle $\sigma c_j \sigma^{-1}$ is $\sigma(\operatorname{supp} c_j)$. Since $\sigma$ is injective, disjoint sets have disjoint images, so the relabelled cycles are disjoint. They have the same lengths as $c_1, \dots, c_r$, and both $\tau$ and $\sigma\tau\sigma^{-1}$ fix the remaining points, of which there are equally many. By the uniqueness of the disjoint cycle decomposition ([[grp.permutations.cycle-decomposition]]), this product is the decomposition of $\sigma\tau\sigma^{-1}$, which therefore has the cycle type of $\tau$. $\blacksquare$

*Uses.* [[grp.permutations.cycle]], [[grp.cosets.conjugation-preserves-structure]], [[grp.permutations.cycle-decomposition]].
*Packaging.* Direct: evaluate at every point.

The writer knows no second proof with a different idea. Writing $\tau$ in two-line notation and applying $\sigma$ to both rows gives the two-line notation of $\sigma\tau\sigma^{-1}$; that is the same idea (if $\tau(a) = b$ then $\sigma\tau\sigma^{-1}(\sigma(a)) = \sigma(b)$) in another packaging.

<!-- unit: kind=proof id=grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off of=grp.permutations.conjugacy-is-cycle-type check=attacked -->
**Proof of the conjugacy criterion.**

*Idea.* Conjugating keeps the shape (part 3 of the relabelling theorem). Conversely, two permutations of the same shape differ only in the names of their points, and the renaming can be read off by writing one under the other.

*Conjugate implies same type.* If $\rho = \sigma\tau\sigma^{-1}$, then $\rho$ has the cycle type of $\tau$ by part 3 of [[grp.permutations.conjugation-relabels]].

*Same type implies conjugate, with the conjugator of part 2.* Suppose $\tau$ and $\rho$ have the same cycle type. Write all cycles of $\tau$, fixed points as cycles of length $1$, one after another, and call the entries in the order written $a_1, a_2, \dots, a_n$. Every point appears exactly once. Since $\rho$ has the same number of cycles of each length, its cycles, fixed points included, can be written in an order in which the $j$-th cycle of $\rho$ has the same length as the $j$-th cycle of $\tau$; call the entries $b_1, \dots, b_n$ in the order written. Again every point appears exactly once:

$$\begin{aligned} \tau &= (a_1\,\dots\,a_{k_1})(a_{k_1+1}\,\dots\,a_{k_1+k_2})\cdots \\ \rho &= (b_1\,\dots\,b_{k_1})(b_{k_1+1}\,\dots\,b_{k_1+k_2})\cdots \end{aligned}$$

So the rule $\sigma(a_i) = b_i$ for $i = 1, \dots, n$ defines a permutation $\sigma$. By [[grp.permutations.conjugation-relabels]], $\sigma\tau\sigma^{-1}$ is obtained from the upper line by replacing each $a_i$ by $\sigma(a_i) = b_i$, which gives the lower line. Cycles of length $1$ are the identity in either line, so the equality holds whether or not they are written. Hence $\sigma\tau\sigma^{-1} = \rho$.

*All conjugators (part 3).* Let $\sigma' \in S_n$. Then

$$\sigma'\tau\sigma'^{-1} = \sigma\tau\sigma^{-1} \iff \sigma^{-1}\sigma'\,\tau = \tau\,\sigma^{-1}\sigma' \iff \sigma^{-1}\sigma' \in C_{S_n}(\tau) \iff \sigma' \in \sigma\, C_{S_n}(\tau),$$

where the first step multiplies on the left by $\sigma^{-1}$ and on the right by $\sigma'$ (and back), and the last holds because $\sigma^{-1}\sigma' = c$ is the same as $\sigma' = \sigma c$. $\blacksquare$

*Uses.* [[grp.permutations.conjugation-relabels]], [[grp.permutations.cycle-decomposition]], [[grp.permutations.cycle-type]], [[grp.cosets.centraliser]].
*Packaging.* Direct, in each direction; the converse is a construction.

Different alignments give different conjugators: rotating the entries of one cycle of $\rho$, or exchanging two cycles of $\rho$ of equal length, changes $\sigma$. Part 3 says that these changes run through one coset of the centraliser, which is how [[grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments]] counts it.

<!-- unit: kind=proof id=grp.permutations.number-of-classes-of-sn.proof-classes-match-partitions of=grp.permutations.number-of-classes-of-sn check=attacked -->
**Proof that the classes match the partitions.**

*Idea.* The criterion says that the cycle type is a complete invariant of conjugacy; it remains to see that every partition is a cycle type.

*Well defined.* All elements of one class have the same cycle type, by [[grp.permutations.conjugacy-is-cycle-type]].

*Injective.* Two classes with the same cycle type contain elements of the same type, which are conjugate by the same theorem, so the classes are equal.

*Surjective.* Let $\lambda = (\lambda_1, \dots, \lambda_r)$ be a partition of $n$. Cut the list $1, 2, \dots, n$ into consecutive blocks of lengths $\lambda_1, \dots, \lambda_r$ and make each block a cycle: the first is $(1\,\dots\,\lambda_1)$, the second $(\lambda_1 + 1\,\dots\,\lambda_1 + \lambda_2)$, and so on. These cycles are disjoint and cover every point, so their product has cycle type $\lambda$.

So the number of classes is the number of partitions. The values of $p(n)$ for $n \le 8$ are counted by listing; for instance the five partitions of $4$ are $4$; $3, 1$; $2, 2$; $2, 1, 1$; $1, 1, 1, 1$. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]].
*Packaging.* Direct: a bijection checked in three parts.

<!-- unit: kind=proof id=grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments of=grp.permutations.centraliser-of-permutation check=attacked -->
**Proof A of the centraliser formula: write $\tau$ under itself.**

*Idea.* $\sigma$ commutes with $\tau$ exactly when $\sigma\tau\sigma^{-1} = \tau$, that is, when relabelling $\tau$ by $\sigma$ gives $\tau$ back. Such a relabelling must carry each cycle onto a cycle of the same length, starting anywhere on it. Count the choices.

Use the notation of part 2 of the theorem, with indices of the entries of $c_j$ read modulo $k_j$. Cycles of length $1$ are written symbols, one for each fixed point, as part 2 of the theorem says: the written cycle $(a)$ records the point $a$, and its entry set is $\lbrace a \rbrace$. Two written cycles $(b_1\,\dots\,b_k)$ and $(a_1\,\dots\,a_k)$ of length $k$ are equal exactly when $b_1, \dots, b_k$ is a rotation of $a_1, \dots, a_k$, that is, $b_t = a_{t+e}$ for all $t$ and some fixed $e$; for $k = 1$ this says $b_1 = a_1$.

*Description of the centraliser.* Let $\sigma \in S_n$. By [[grp.permutations.conjugation-relabels]], the cycles of $\sigma\tau\sigma^{-1}$ of length at least $2$ are the $(\sigma(a_{j,1})\,\dots\,\sigma(a_{j,k_j}))$ with $k_j \ge 2$. Its fixed points are the $\sigma(a)$ with $a$ fixed by $\tau$, since $\sigma\tau\sigma^{-1}(\sigma(a)) = \sigma(\tau(a))$ equals $\sigma(a)$ exactly when $\tau(a) = a$. So the written cycles of $\sigma\tau\sigma^{-1}$, one $1$-cycle for each fixed point, are $(\sigma(a_{j,1})\,\dots\,\sigma(a_{j,k_j}))$ for $j = 1, \dots, r$. By the uniqueness of the written decomposition with one $1$-cycle per fixed point ([[grp.permutations.cycle-decomposition]]), $\sigma\tau\sigma^{-1} = \tau$ exactly when these written cycles are those of $\tau$, that is, exactly when there are a permutation $\pi$ of $1, \dots, r$ and integers $e_1, \dots, e_r$ with

$$\sigma(a_{j,t}) = a_{\pi(j),\, t + e_j} \qquad \text{for all } j \text{ and } t, \qquad k_{\pi(j)} = k_j . \qquad (\ast)$$

($\pi$ is a permutation because $\sigma$ is a bijection and distinct written cycles of $\tau$ have disjoint entry sets, so distinct $j$ cannot be sent to the same cycle.) Conversely, for any $\pi$ preserving lengths and any $e_1, \dots, e_r$, the rule $(\ast)$ defines a bijection, since it maps the entries of $c_j$ bijectively onto the entries of $c_{\pi(j)}$ and $\pi$ is a bijection; and that bijection commutes with $\tau$ by the description just given.

*Counting (part 1).* Build an element of the centraliser by successive choices. First choose $\pi$: it permutes the $m_i$ cycles of length $i$ among themselves for each $i$, in $\prod_i m_i!$ ways. Then choose each $e_j$ modulo $k_j$, in $\prod_j k_j = \prod_i i^{m_i}$ ways. Different choices give different $\sigma$: $\sigma(a_{j,1})$ lies in the cycle $c_{\pi(j)}$ at position $1 + e_j$, so $\sigma$ determines $\pi$ and every $e_j$ modulo $k_j$. Hence $|C_{S_n}(\tau)| = \prod_i i^{m_i} m_i!$.

*Structure (part 2).* The element $c_1^{f_1} \cdots c_r^{f_r}$ of $R$ is the case $\pi = $ identity, $e_j = f_j$ of $(\ast)$, and $w_\pi$ is the case $e_j = 0$; so $R$ and $W$ lie in the centraliser. $R$ is a subgroup by definition. $W$ is closed under products, since $w_\pi w_{\pi'}(a_{j,t}) = w_\pi(a_{\pi'(j),t}) = a_{\pi\pi'(j),t}$, so $w_\pi w_{\pi'} = w_{\pi\pi'}$; it contains $w_{\mathrm{id}} = e$ and the inverse $w_{\pi^{-1}}$ of each $w_\pi$, and different $\pi$ give different $w_\pi$, so $|W| = \prod_i m_i!$. The disjoint cycles $c_j$ commute ([[grp.permutations.disjoint-permutations-commute]]), so $R$ consists of the products $c_1^{f_1} \cdots c_r^{f_r}$, and such a product acts on the entries of $c_j$ as $c_j^{f_j}$; so it determines each $f_j$ modulo $k_j$, and $|R| = \prod_j k_j$. Finally the element given by $(\ast)$ is $u\, w_\pi$ with $u = \prod_l c_l^{e_{\pi^{-1}(l)}}$: indeed $w_\pi$ sends $a_{j,t}$ to $a_{\pi(j),t}$, and then $u$ moves it $e_j$ places along $c_{\pi(j)}$. For uniqueness, let $u' w_{\pi'}$ be any product with $u' = \prod_l c_l^{f_l} \in R$ and $w_{\pi'} \in W$. It sends $a_{j,t}$ to $a_{\pi'(j),\, t + f_{\pi'(j)}}$, so it is the element given by $(\ast)$ with $\pi = \pi'$ and $e_j = f_{\pi'(j)}$. Since an element of the centraliser determines $\pi$ and each $e_j$ modulo $k_j$, two such products that are equal have the same $\pi'$, so the same $w_{\pi'}$, and the same $f_l$ modulo $k_l$, so the same $u'$. So the factorisation is unique. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]] ($\sigma$ commutes with $\tau$ exactly when $\sigma\tau\sigma^{-1} = \tau$), [[grp.permutations.conjugation-relabels]], [[grp.permutations.cycle-decomposition]], [[grp.permutations.disjoint-permutations-commute]].
*Packaging.* Direct: a description of the set, then a count by successive choices.

<!-- unit: kind=proof id=grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size of=grp.permutations.centraliser-of-permutation check=attacked -->
**Proof B of part 1: divide the order of the group by the size of the class.**

*Idea.* The conjugates of $\tau$ correspond to the left cosets of its centraliser, and the conjugates of $\tau$ are known: they are all the permutations of its cycle type, which have already been counted.

By [[grp.cosets.class-size-is-index]] (the coset description in part 3 of [[grp.permutations.conjugacy-is-cycle-type]] is the same fact), the class of $\tau$ has $[S_n : C_{S_n}(\tau)]$ elements, which is $n! / |C_{S_n}(\tau)|$ by Lagrange's theorem ([[grp.cosets.lagrange]]). By [[grp.permutations.conjugacy-is-cycle-type]] the class of $\tau$ is the set of all permutations with the cycle type of $\tau$, and by [[grp.permutations.count-by-cycle-type]] there are $n! / \prod_i i^{m_i} m_i!$ of them. Equating the two expressions for the size of the class gives $|C_{S_n}(\tau)| = \prod_i i^{m_i} m_i!$. $\blacksquare$

*Uses.* [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.count-by-cycle-type]].
*Packaging.* Direct: count one set in two ways.

**Comparing the two proofs.** Proof B is three lines, but it gives only the order, and only because the number of permutations of each type was counted beforehand. Proof A uses neither that count nor Lagrange's theorem: it describes the centraliser, which shows what its elements are (rotations of each cycle, and shuffles of cycles of equal length) and gives part 2. Run backwards through Proof B's equation, Proof A proves [[grp.permutations.count-by-cycle-type]] again. Proof A is the one that generalises: its description $(\ast)$ holds for any permutation of any set, finite or not, all of whose cycles are finite. The factorisation $R W$ then holds only with $R$ taken to be the group of all products of rotations, one on each cycle, since the subgroup generated by the cycles contains only the products of finitely many of them; and the count needs the set to be finite. The description of $C_{S_n}(\tau)$ is what [[grp.permutations.class-splitting-in-an]] needs to decide whether the centraliser contains an odd permutation.

<!-- unit: kind=proof id=grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle of=grp.permutations.centraliser-distinct-cycle-lengths check=attacked -->
**Proof of the corollary.**

*Idea.* With no two cycles of the same length there is nothing to shuffle, so only the rotations of each cycle are left.

*Parts 1 and 2.* Each length occurs once, so every $m_i$ is $0$ or $1$. In part 2 of [[grp.permutations.centraliser-of-permutation]] the only permutation $\pi$ of the cycles preserving lengths is the identity, so $W = \lbrace e \rbrace$ and $C_{S_n}(\alpha) = R$, the subgroup generated by $\gamma_1, \dots, \gamma_m$. These commute ([[grp.permutations.disjoint-permutations-commute]]), so $R$ is abelian and consists of the products $\gamma_1^{e_1} \cdots \gamma_m^{e_m}$. Its order is $\prod_i i^{m_i} m_i! = k_1 \cdots k_m$, by part 1 of the theorem. The number of conjugates is $n! / (k_1 \cdots k_m)$ by [[grp.cosets.class-size-is-index]] and [[grp.cosets.lagrange]].

*Part 3, using the sign.* A cycle of length $k \ge 2$ has sign $(-1)^{k-1}$ ([[grp.permutations.sign-of-a-cycle]]), which is $1$ when $k$ is odd; a cycle of length $1$ is $e$, of sign $1$. The sign is a homomorphism ([[grp.permutations.sign]]), so every product $\gamma_1^{e_1} \cdots \gamma_m^{e_m}$ has sign $1$ when all $k_j$ are odd: it is even ([[grp.permutations.even-and-odd]]) and lies in $A_n$. $\blacksquare$

*Uses.* [[grp.permutations.centraliser-of-permutation]], [[grp.permutations.disjoint-permutations-commute]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]]; for part 3 [[grp.permutations.sign-of-a-cycle]], [[grp.permutations.sign]], [[grp.permutations.even-and-odd]].
*Packaging.* Direct: a special case of the theorem.

<!-- unit: kind=proof id=grp.permutations.centraliser-of-n-cycle.proof-follow-one-point-round-the-cycle of=grp.permutations.centraliser-of-n-cycle check=attacked -->
**Proof A of the long-cycle theorem: one point decides everything.**

*Idea.* If $\gamma$ commutes with an $n$-cycle $\alpha$, then knowing $\gamma$ at one point gives $\gamma$ at the next point of the cycle, and so on round the cycle.

*Part 1.* Write $\alpha = (a_1\,a_2\,\dots\,a_n)$ with indices modulo $n$, so $a_{1+t} = \alpha^t(a_1)$ and $\alpha^j(a_t) = a_{t+j}$. Let $\gamma$ commute with $\alpha$. Then $\gamma$ commutes with every power of $\alpha$. Since $a_1, \dots, a_n$ are all the points, $\gamma(a_1) = a_{1+j}$ for some $j$. For every $t$,

$$\gamma(a_{1+t}) = \gamma(\alpha^t(a_1)) = \alpha^t(\gamma(a_1)) = \alpha^t(a_{1+j}) = a_{1+t+j} = \alpha^j(a_{1+t}),$$

and the points $a_{1+t}$ are all the points, so $\gamma = \alpha^j$. Conversely every power of $\alpha$ commutes with $\alpha$. The powers $e, \alpha, \dots, \alpha^{n-1}$ are distinct because they send $a_1$ to different points, so the centraliser has order $n$.

*Part 2.* Let $\beta$ be an $(n-1)$-cycle with $n \ge 3$, and let $p$ be its one fixed point; since $n - 1 \ge 2$, $\beta$ moves the other $n - 1$ points. Let $\gamma$ commute with $\beta$. Then $\beta(\gamma(p)) = \gamma(\beta(p)) = \gamma(p)$, so $\gamma(p)$ is a fixed point of $\beta$, and therefore $\gamma(p) = p$. So $\gamma$ permutes the other $n - 1$ points, and on them $\beta$ is a single cycle through all of them. The argument of part 1, applied on those $n - 1$ points, gives $j$ with $\gamma = \beta^j$ on them; both also fix $p$, so $\gamma = \beta^j$. As in part 1 the powers of $\beta$ are $n - 1$ distinct elements. $\blacksquare$

*Uses.* [[grp.permutations.cycle]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.centraliser-of-n-cycle.proof-count-the-n-cycles of=grp.permutations.centraliser-of-n-cycle check=attacked -->
**Proof B of the long-cycle theorem: count the conjugates.**

*Idea.* The cyclic group $\langle\alpha\rangle$ lies inside the centraliser, and the centraliser has exactly as many elements, because there are exactly $(n-1)!$ conjugates.

*Part 1.* By [[grp.permutations.count-by-cycle-type]] with one cycle of length $n$, there are $n!/n = (n-1)!$ $n$-cycles in $S_n$, and by [[grp.permutations.conjugacy-is-cycle-type]] they form the class of $\alpha$. By [[grp.cosets.class-size-is-index]] and Lagrange's theorem, $|C_{S_n}(\alpha)| = n!/(n-1)! = n$. The powers of $\alpha$ commute with $\alpha$, so $\langle\alpha\rangle \le C_{S_n}(\alpha)$, and $|\langle\alpha\rangle| = n$ because an $n$-cycle has order $n$. A subset of a finite set with as many elements as the set is the whole set, so $C_{S_n}(\alpha) = \langle\alpha\rangle$.

*Part 2.* For $n \ge 3$ the type of $\beta$ is one cycle of length $n - 1$ and one of length $1$; these lengths differ, so there are $n!/((n-1) \cdot 1)$ such elements, and the same argument gives $|C_{S_n}(\beta)| = n - 1 = |\langle\beta\rangle|$. $\blacksquare$

*Uses.* [[grp.permutations.count-by-cycle-type]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]], [[grp.permutations.power-of-a-cycle]] (an $n$-cycle has order $n$).
*Packaging.* Direct: an inclusion, then equal sizes.

**Comparing the two proofs.** Proof A is local: it uses only the commuting relation, works in the symmetric group of any set on which $\alpha$ acts as a single cycle, finite or not (a permutation of $\mathbb{Z}$ commuting with $x \mapsto x + 1$ is a translation, by the same computation), and generalises to the centraliser of any cycle ([[x.grp.permutations.conjugacy.11]]). Proof B is global: it needs the whole group to be finite and the count of $n$-cycles, and it gives the answer without seeing a single element of the centraliser. Proof B is part 1 of [[grp.permutations.centraliser-of-permutation]] in a special case; Proof A is Proof A of that theorem in a case where there is only one cycle to align.

<!-- unit: kind=proof id=grp.permutations.centre-of-sn.proof-conjugate-by-a-transposition of=grp.permutations.centre-of-sn check=attacked -->
**Proof A that $Z(S_n)$ is trivial for $n \ge 3$: move one arrow.**

*Idea.* An element other than $e$ has an arrow $a \mapsto b$ with $a \ne b$. Conjugating by a transposition that moves $b$ but not $a$ redirects that arrow, so the element is not central.

Let $n \ge 3$ and $\sigma \in S_n$ with $\sigma \ne e$. Choose a point $a$ with $b = \sigma(a) \ne a$. Since $n \ge 3$ there is a point $c$ different from $a$ and $b$. Let $\rho = (b\,c)$, which is its own inverse and fixes $a$. Then

$$\rho\sigma\rho^{-1}(a) = \rho(\sigma(\rho(a))) = \rho(\sigma(a)) = \rho(b) = c \ne b = \sigma(a).$$

So $\rho\sigma\rho^{-1} \ne \sigma$, that is, $\sigma$ does not commute with $\rho$, and $\sigma \notin Z(S_n)$. The identity is central in every group. So $Z(S_n) = \lbrace e \rbrace$. For $n \le 2$ the group $S_n$ has at most two elements, the identity and possibly one transposition, which commute. $\blacksquare$

*Uses.* [[grp.cosets.centre]].
*Packaging.* Contrapositive: an element other than $e$ is shown not to be central.

<!-- unit: kind=proof id=grp.permutations.centre-of-sn.proof-classes-of-size-one of=grp.permutations.centre-of-sn check=attacked -->
**Proof B: a central element is alone in its class.**

*Idea.* $\sigma$ is central exactly when its class has one element, that is, when its centraliser has order $n!$. The formula for the order of the centraliser equals $n!$ only for the identity once $n \ge 3$.

By [[grp.cosets.class-of-central-element]], $\sigma$ is central exactly when its class is $\lbrace\sigma\rbrace$, which by [[grp.cosets.class-size-is-index]] and Lagrange's theorem happens exactly when $|C_{S_n}(\sigma)| = n!$. Let $\sigma$ have $m_i$ cycles of length $i$, so $|C_{S_n}(\sigma)| = \prod_i i^{m_i} m_i!$ by [[grp.permutations.centraliser-of-permutation]]. Two inequalities bound this product.

*First, $i^m m! \le (im)!$ for $i, m \ge 1$, with equality only when $i = 1$, or when $i = 2$ and $m = 1$.* Split the factors $1, 2, \dots, im$ of $(im)!$ into $m$ blocks of $i$ consecutive integers, the $t$-th block ending at $it$. The product of the $t$-th block is at least its largest factor $it$, so $(im)! \ge \prod_{t=1}^{m} it = i^m m!$. Equality needs every block to have product equal to its largest factor. For $i = 1$ each block is a single factor. For $i \ge 2$ the $t$-th block contains $it - 1$, which must then be $1$, so $it = 2$: this forces $i = 2$ and $t = 1$, and since it must hold for every $t \le m$, also $m = 1$.

*Second, $\prod_i (i m_i)! \le n!$, with equality exactly when at most one $i$ has $m_i \ne 0$.* The numbers $n_i = i m_i$ add up to $n$. For two numbers, $(a + b)!/(a!\,b!)$ is the binomial coefficient $\binom{a+b}{a}$, a whole number, and it is at least $a + b \ge 2$ when $a, b \ge 1$. Combining the blocks two at a time gives the inequality, strict as soon as two of the $n_i$ are non-zero.

So $\prod_i i^{m_i} m_i! \le \prod_i (i m_i)! \le n!$. For $n \ge 1$, equality throughout forces $\sigma$ to have cycles of a single length $i$ with $i = 1$ (so $\sigma = e$) or with $i = 2$ and $m_2 = 1$ (so $n = 2$ and $\sigma$ is a transposition). For $n \ge 3$ only the identity is left. For $n \le 2$ the equality case shows that every element is central: the identity always, and in $S_2$ the transposition $(1\,2)$ as well. $\blacksquare$

*Uses.* [[grp.cosets.class-of-central-element]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]], [[grp.permutations.centraliser-of-permutation]].
*Packaging.* Direct: an inequality with its case of equality.

**Comparing the two proofs.** Proof A exhibits, for each $\sigma \ne e$, an element that does not commute with it, and it never uses finiteness beyond needing a third point: the same argument shows that the symmetric group of any set with at least three elements has trivial centre. Proof B produces no witness; it uses the whole machinery of class sizes and centralisers and gets the answer from arithmetic. Its gain is quantitative. The first inequality gives $|C_{S_n}(\sigma)| \le \prod_i (i m_i)!$, so the class of $\sigma$ has at least $n! / \prod_i (i m_i)!$ elements, the number of ways to choose which points lie in cycles of each length. For a transposition this lower bound is $n!/(2!\,(n-2)!) = \binom{n}{2}$, the exact size of its class. [[x.grp.permutations.conjugacy.10]] gives a third route, by cases on the cycle type, which is Proof A organised by the shape of $\sigma$.

<!-- unit: kind=proof id=grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type of=grp.permutations.conjugate-to-coprime-powers check=attacked -->
**Proof that $\sigma$ is conjugate to $\sigma^k$ when $\gcd(k, m) = 1$.**

*Idea.* Raising to a power coprime to the order raises each cycle to a power coprime to its length, and such a power of a cycle is again one cycle of the same length.

If $m = 1$ then $\sigma = e = \sigma^k$. Let $m \ge 2$. Since $\sigma^m = e$, $\sigma^k = \sigma^{k'}$ where $k'$ is the remainder of $k$ modulo $m$; then $1 \le k' < m$ and $\gcd(k', m) = \gcd(k, m) = 1$, so we may assume $k \ge 1$. Write $\sigma = c_1 \cdots c_r$ as a product of disjoint cycles of lengths $\ell_1, \dots, \ell_r \ge 2$. Each $\ell_j$ divides $m$, because $m$ is the least common multiple of the cycle lengths ([[grp.permutations.order-from-cycle-type]]). Disjoint cycles commute ([[grp.permutations.disjoint-permutations-commute]]), so $\sigma^k = c_1^k \cdots c_r^k$, and $c_j^k$ moves only points of the support of $c_j$. A common divisor of $k$ and $\ell_j$ divides $k$ and $m$, so $\gcd(k, \ell_j) = 1$, and by [[grp.permutations.power-of-a-cycle]] $c_j^k$ is a single cycle of length $\ell_j$ on the support of $c_j$. So $c_1^k \cdots c_r^k$ is a product of disjoint cycles of lengths $\ell_1, \dots, \ell_r$: it is the disjoint cycle decomposition of $\sigma^k$, which therefore has the cycle type of $\sigma$. By [[grp.permutations.conjugacy-is-cycle-type]], $\sigma^k$ is conjugate to $\sigma$. The case $k = -1$ gives the inverse. $\blacksquare$

*Uses.* [[grp.permutations.cycle-decomposition]], [[grp.permutations.order-from-cycle-type]], [[grp.permutations.disjoint-permutations-commute]], [[grp.permutations.power-of-a-cycle]], [[grp.permutations.conjugacy-is-cycle-type]].
*Packaging.* Direct.

For the inverse there is also an explicit conjugator: the inverse of $(a_1\,a_2\,\dots\,a_k)$ is $(a_k\,\dots\,a_2\,a_1)$, so the permutation that reverses each cycle, $a_i \mapsto a_{k+1-i}$ on each cycle of $\sigma$, conjugates $\sigma$ to $\sigma^{-1}$ by [[grp.permutations.conjugation-relabels]]. This conjugator is its own inverse. It is the same idea (relabelling) made explicit; [[x.grp.permutations.conjugacy.18]] finds another conjugator of the same kind as a by-product of writing $\sigma$ as a product of two such reversals.

## Examples and false neighbours

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-classes-of-s4 check=attacked,script -->
**Example (the five classes of $S_4$).** The partitions of $4$ give five classes. With $m_i$ the number of cycles of length $i$, the centraliser has order $\prod_i i^{m_i} m_i!$ and the class has $24$ divided by that.

| cycle type | a representative | centraliser order | class size |
|---|---|---|---|
| $1, 1, 1, 1$ | $e$ | $1^4 \cdot 4! = 24$ | $1$ |
| $2, 1, 1$ | $(1\,2)$ | $2 \cdot 1^2 \cdot 2! = 4$ | $6$ |
| $2, 2$ | $(1\,2)(3\,4)$ | $2^2 \cdot 2! = 8$ | $3$ |
| $3, 1$ | $(1\,2\,3)$ | $3 \cdot 1 = 3$ | $8$ |
| $4$ | $(1\,2\,3\,4)$ | $4$ | $6$ |

The sizes add up to $1 + 6 + 3 + 8 + 6 = 24$. So $S_4$ has six $4$-cycles, three products of two disjoint transpositions, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, eight $3$-cycles and six transpositions, and any two elements in the same row are conjugate.

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-all-conjugators check=attacked,script -->
**Example (every conjugator, by aligning in every way).** Find all $\sigma \in S_5$ with $\sigma(1\,2\,3)(4\,5)\sigma^{-1} = (1\,4\,2)(3\,5)$.

Write the target under the source, $3$-cycle under $3$-cycle and $2$-cycle under $2$-cycle. The $3$-cycle $(1\,4\,2)$ can be written starting at any of its three entries, and $(3\,5)$ starting at either entry:

| entries of $(1\,2\,3)(4\,5)$ | $1\ 2\ 3\ 4\ 5$ | $\sigma$ |
|---|---|---|
| under them: $(1\,4\,2)(3\,5)$ | $1\ 4\ 2\ 3\ 5$ | $(2\,4\,3)$ |
| $(1\,4\,2)(5\,3)$ | $1\ 4\ 2\ 5\ 3$ | $(2\,4\,5\,3)$ |
| $(4\,2\,1)(3\,5)$ | $4\ 2\ 1\ 3\ 5$ | $(1\,4\,3)$ |
| $(4\,2\,1)(5\,3)$ | $4\ 2\ 1\ 5\ 3$ | $(1\,4\,5\,3)$ |
| $(2\,1\,4)(3\,5)$ | $2\ 1\ 4\ 3\ 5$ | $(1\,2)(3\,4)$ |
| $(2\,1\,4)(5\,3)$ | $2\ 1\ 4\ 5\ 3$ | $(1\,2)(3\,4\,5)$ |

(In the first row, $\sigma$ sends $1 \mapsto 1$, $2 \mapsto 4$, $3 \mapsto 2$, $4 \mapsto 3$, $5 \mapsto 5$, which is $(2\,4\,3)$.) These are six different permutations, and there are no others: by part 3 of [[grp.permutations.conjugacy-is-cycle-type]] the conjugators form one coset of the centraliser of $(1\,2\,3)(4\,5)$, which has order $3 \cdot 2 = 6$ by [[grp.permutations.centraliser-distinct-cycle-lengths]].

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-centraliser-of-double-transposition check=attacked,script -->
**Example (the centraliser of $(1\,2)(3\,4)$ in $S_4$).** Here $m_2 = 2$, so the centraliser has order $2^2 \cdot 2! = 8$. In the notation of [[grp.permutations.centraliser-of-permutation]], $R$ is generated by $(1\,2)$ and $(3\,4)$ and is $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$; $W = \lbrace e, (1\,3)(2\,4) \rbrace$, where $(1\,3)(2\,4)$ carries the cycle $(1\,2)$ onto $(3\,4)$ entry by entry. The products $uw$ give the other four elements: $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,3\,2\,4)$ and $(1\,4\,2\,3)$. The group is generated by $(1\,3\,2\,4)$, of order $4$, and $(1\,2)$, and $(1\,2)(1\,3\,2\,4)(1\,2)^{-1} = (2\,3\,1\,4) = (1\,4\,2\,3)$ is the inverse of $(1\,3\,2\,4)$. So it is a dihedral group of order $8$ ([[grp.zoo.d4]]), the symmetries of a square with corners $1, 3, 2, 4$ in that order.

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-centraliser-of-two-3-cycles check=attacked,script -->
**Example (the centraliser of $(1\,2\,3)(4\,5\,6)$ in $S_6$).** Here $m_3 = 2$, so the centraliser has order $3^2 \cdot 2! = 18$. $R = \langle (1\,2\,3), (4\,5\,6) \rangle$ has the $9$ elements $(1\,2\,3)^a (4\,5\,6)^b$, and $W = \lbrace e, w \rbrace$ with $w = (1\,4)(2\,5)(3\,6)$, which carries $(1\,2\,3)$ onto $(4\,5\,6)$. The centraliser is $R \cup Rw$. It is not abelian: $w (1\,2\,3) w^{-1} = (4\,5\,6)$ by relabelling, so $w$ does not commute with $(1\,2\,3)$.

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-centraliser-3-4-in-s7 check=attacked,script -->
**Example (a centraliser that is just the cyclic group).** Let $s = (1\,2\,3)(4\,5\,6\,7)$ in $S_7$. Its cycle lengths, $3$ and $4$, are distinct and there is no fixed point, so by [[grp.permutations.centraliser-distinct-cycle-lengths]] the centraliser is $\lbrace (1\,2\,3)^a (4\,5\,6\,7)^b \rbrace$, of order $3 \cdot 4 = 12$. The element $s$ itself has order $\operatorname{lcm}(3, 4) = 12$, so here $C_{S_7}(s) = \langle s \rangle$: indeed $s^4 = (1\,2\,3)$ and $s^9 = (4\,5\,6\,7)$, so both cycles are powers of $s$. The class of $s$ has $5040 / 12 = 420$ elements.

<!-- unit: kind=example id=grp.permutations.eg-conjugacy-equal-class-sizes-in-s6 check=attacked,script -->
**Non-example (equal class sizes, different classes).** In $S_6$ the transpositions form a class of $\binom{6}{2} = 15$ elements, with centraliser of order $2 \cdot 4! = 48$. The products of three disjoint transpositions, such as $(1\,2)(3\,4)(5\,6)$, also form a class of $15$ elements, with centraliser of order $2^3 \cdot 3! = 48$. Both classes consist of elements of order $2$. They are different classes, because the cycle types differ. Equal size and equal order do not make two classes the same; this coincidence in $S_6$ is the first sign of its exceptional automorphism ([[grp.permutations.outer-automorphism-of-s6]]).

<!-- unit: kind=false-statement id=grp.permutations.false-conjugation-by-the-inverse check=attacked,script -->
**False: "$\sigma\tau\sigma^{-1}$ is obtained by applying $\sigma^{-1}$ to the entries of $\tau$."**

*Why it is tempting.* In $\sigma\tau\sigma^{-1}$ the factor $\sigma^{-1}$ acts first, so it looks as though it should be the one that touches the entries.

*Witness.* $\sigma = (1\,2\,3)$ and $\tau = (1\,2)$ in $S_3$. Then $\sigma\tau\sigma^{-1} = (\sigma(1)\,\sigma(2)) = (2\,3)$; check at $2$: $\sigma^{-1}(2) = 1$, $\tau(1) = 2$, $\sigma(2) = 3$. Applying $\sigma^{-1} = (1\,3\,2)$ to the entries gives $(3\,1) = (1\,3)$ instead.

*Where the argument fails.* $\sigma^{-1}$ acts first on the point, not on the entries: it takes the point $\sigma(a)$ back to $a$ so that $\tau$ can act. The entry $a$ of $\tau$ is thus renamed $\sigma(a)$. The permutation relabelled by $\sigma^{-1}$ is $\sigma^{-1}\tau\sigma$, which here is $(1\,3)$.

<!-- unit: kind=false-statement id=grp.permutations.false-same-order-conjugate check=attacked,script -->
**False: "elements of $S_n$ of the same order are conjugate."**

*Why it is tempting.* Conjugate elements have the same order, and in $S_3$ the converse holds: the elements of order $2$ are the transpositions and those of order $3$ are the $3$-cycles.

*Witness.* $(1\,2)$ and $(1\,2)(3\,4)$ in $S_4$ both have order $2$. Their cycle types $2, 1, 1$ and $2, 2$ differ, so they are not conjugate. $n = 4$ is the smallest case: in $S_3$ each order other than $1$ belongs to one cycle type.

*Where the argument fails.* The order is the least common multiple of the cycle lengths ([[grp.permutations.order-from-cycle-type]]), and different partitions can have the same least common multiple. Conjugacy needs the whole partition, not its least common multiple.

<!-- unit: kind=false-statement id=grp.permutations.false-same-type-conjugate-in-a-subgroup check=attacked,script -->
**False: "two elements of a subgroup $H$ of $S_n$ with the same cycle type are conjugate in $H$."**

*Why it is tempting.* They are conjugate in $S_n$, and the cycle type looks like a property of the element alone.

*Witness.* $H = \langle (1\,2\,3) \rangle = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in $S_3$. The two $3$-cycles have the same type, but $H$ is abelian, so each element of $H$ is conjugate in $H$ only to itself. They are conjugate in $S_3$, for instance by $(2\,3)$, which is not in $H$.

*Where the argument fails.* The proof of [[grp.permutations.conjugacy-is-cycle-type]] builds the conjugator by aligning cycles, and that conjugator need not lie in $H$. By part 3 of that theorem every conjugator lies in one coset of the centraliser, and that coset may miss $H$ altogether. For $H = A_n$ this is the subject of [[grp.permutations.class-splitting-in-an]].

<!-- unit: kind=false-statement id=grp.permutations.false-centraliser-of-a-cycle-is-cyclic check=attacked,script -->
**False: "the centraliser in $S_n$ of a $k$-cycle is the cyclic group it generates."**

*Why it is tempting.* It is true for $k = n$ and for $k = n - 1$ ([[grp.permutations.centraliser-of-n-cycle]]), and those are the first cases one checks.

*Witness.* $(1\,2)$ in $S_4$ commutes with $(3\,4)$, which is not a power of $(1\,2)$; the centraliser is $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$, of order $2 \cdot 1^2 \cdot 2! = 4$. This is the smallest case: for $n \le 3$ every $k$-cycle with $k \ge 2$ has $k \ge n - 1$. Likewise $(5\,6)$ commutes with $(1\,2\,3\,4)$ in $S_6$, whose centraliser has order $4 \cdot 2! = 8$.

*Where the argument fails.* Proof A of the long-cycle theorem shows that a permutation commuting with a cycle agrees with a power of it on the cycle's support. Off the support it is free, as long as it permutes the fixed points of the cycle among themselves ([[x.grp.permutations.conjugacy.11]]). When the cycle has at least two fixed points, there is something to permute.

<!-- unit: kind=false-statement id=grp.permutations.false-conjugator-is-unique check=attacked,script -->
**False: "if $\tau$ and $\rho$ are conjugate, exactly one $\sigma$ satisfies $\sigma\tau\sigma^{-1} = \rho$."**

*Why it is tempting.* The aligning construction produces one $\sigma$, and it looks forced.

*Witness.* $\tau = \rho = (1\,2\,3)$ in $S_3$: all three powers $e$, $(1\,2\,3)$, $(1\,3\,2)$ satisfy $\sigma\tau\sigma^{-1} = \tau$.

*Where the argument fails.* The alignment involves choices: where to start writing each cycle, and in which order to write cycles of equal length. By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] the conjugators form a coset of $C_{S_n}(\tau)$, so there are exactly $|C_{S_n}(\tau)|$ of them. For $n \ge 2$ the centraliser is never trivial: if $\tau \ne e$ it contains $\tau$, and if $\tau = e$ it is all of $S_n$. So for $n \ge 2$ the conjugator is never unique.

<!-- unit: kind=false-statement id=grp.permutations.false-centre-trivial-for-all-n check=attacked,script -->
**False: "the centre of $S_n$ is trivial for every $n \ge 2$."**

*Why it is tempting.* Proof A of [[grp.permutations.centre-of-sn]] looks as though it works whenever $\sigma$ moves a point.

*Witness.* $S_2 = \lbrace e, (1\,2) \rbrace$ has two elements and is abelian, so its centre is $S_2$.

*Where the argument fails.* Proof A needs a third point $c$, different from $a$ and $b = \sigma(a)$, to build the transposition $(b\,c)$. In $S_2$ there is none. In Proof B the equality $2^1 \cdot 1! = 2!$ is exactly the exceptional case $i = 2$, $m = 1$.

<!-- unit: kind=false-statement id=grp.permutations.false-conjugacy-class-size-ignores-repeats check=attacked,script -->
**False: "a permutation with cycle lengths $k_1, \dots, k_m$ (fixed points included) has $n!/(k_1 \cdots k_m)$ conjugates", the hypothesis of distinct lengths dropped.**

*Why it is tempting.* It is the corollary [[grp.permutations.centraliser-distinct-cycle-lengths]] with its hypothesis removed, and the formula $n!/\prod k_j$ is right whenever no length repeats.

*Witness.* $(1\,2)$ in $S_4$ has cycle lengths $2, 1, 1$, so the formula gives $24/2 = 12$. But the conjugates are the six transpositions.

*Where the argument fails.* With a repeated length the group $W$ of [[grp.permutations.centraliser-of-permutation]] is not trivial: here it swaps the two fixed points $3$ and $4$, and the centraliser has order $2 \cdot 1^2 \cdot 2! = 4$, not $2$. The factors $m_i!$ in the general formula are exactly what the false statement forgets.

## Exercises

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $\alpha = (3\,2\,5\,4\,1)$ and $\sigma = (1\,3)(2\,4\,5)$ in $S_5$. Compute, each as a product of disjoint cycles:

(a) $\sigma\alpha\sigma^{-1}$;
(b) $\sigma^{-1}\alpha\sigma$;
(c) $\rho\,(1\,2)(3\,4\,5)\,\rho^{-1}$, where $\rho = (1\,5\,2)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $(1\,4\,2\,5\,3)$. (b) $(1\,5\,4\,2\,3)$. (c) $(1\,5)(2\,3\,4)$.

(a) $\sigma$ sends $1 \mapsto 3$, $3 \mapsto 1$, $2 \mapsto 4$, $4 \mapsto 5$, $5 \mapsto 2$. Replacing each entry of $(3\,2\,5\,4\,1)$ by its image gives $(1\,4\,2\,5\,3)$, by [[grp.permutations.conjugation-relabels]]. Check at one point: $\sigma\alpha\sigma^{-1}(1) = \sigma(\alpha(3)) = \sigma(2) = 4$, and $(1\,4\,2\,5\,3)$ sends $1$ to $4$.

(b) $\sigma^{-1}\alpha\sigma = \sigma^{-1}\alpha(\sigma^{-1})^{-1}$ is $\alpha$ relabelled by $\sigma^{-1} = (1\,3)(2\,5\,4)$, which sends $3 \mapsto 1$, $2 \mapsto 5$, $5 \mapsto 4$, $4 \mapsto 2$, $1 \mapsto 3$. So the answer is $(1\,5\,4\,2\,3)$. It differs from (a): the two conjugates coincide only when $\sigma^2$ commutes with $\alpha$.

(c) $\rho$ sends $1 \mapsto 5$, $5 \mapsto 2$, $2 \mapsto 1$, and fixes $3, 4$. Relabelling gives $(5\,1)(3\,4\,2) = (1\,5)(2\,3\,4)$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The same move computes the conjugates of a $3$-cycle needed in [[grp.permutations.three-cycles-conjugate-in-an]] and the conjugates of a transposition in [[grp.permutations.generators-of-sn.proof-conjugate-up-from-two-generators]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $n \ge 3$ and $\alpha = (1\,2\,3\,\dots\,n)$. Compute $\rho\alpha\rho^{-1}$ for

(a) $\rho = (1\,2)$;
(b) $\rho = (1\,n)$;
(c) $\rho$ the reversal $i \mapsto n + 1 - i$.

In each case say whether $\rho$ commutes with $\alpha$.

<details>
<summary>Solution</summary>

**Answer.** (a) $(2\,1\,3\,4\,\dots\,n)$. (b) $(n\,2\,3\,\dots\,n-1\,1)$, which is $(1\,n\,2\,3\,\dots\,n-1)$. (c) $(n\,n-1\,\dots\,2\,1) = \alpha^{-1}$. None of the three commutes with $\alpha$.

Each is [[grp.permutations.conjugation-relabels]]: apply $\rho$ to every entry of $(1\,2\,\dots\,n)$.

(a) Swap the symbols $1$ and $2$: $(2\,1\,3\,\dots\,n)$. This sends $2 \mapsto 1 \mapsto 3$, while $\alpha$ sends $2 \mapsto 3$ and $1 \mapsto 2$; they differ at $1$, which goes to $3$ instead of $2$.

(b) Swap $1$ and $n$: $(n\,2\,3\,\dots\,n-1\,1)$. Starting the cycle at $1$ gives $(1\,n\,2\,3\,\dots\,n-1)$. It sends $1 \mapsto n$, while $\alpha$ sends $1 \mapsto 2$, and $n \ne 2$ because $n \ge 3$.

(c) The reversal sends $i$ to $n + 1 - i$, so the result is $(n\,n-1\,\dots\,1)$, the cycle $(1\,2\,\dots\,n)$ read backwards, which is $\alpha^{-1}$. Since $n \ge 3$, $\alpha^{-1} \ne \alpha$ (they differ at $1$), so the reversal does not commute with $\alpha$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** Conjugating $(1\,2)$ by the powers of $(1\,2\,\dots\,n)$ is the step that shows $S_n$ is generated by two elements ([[grp.permutations.generators-of-sn.proof-conjugate-up-from-two-generators]]). Part (c) shows that the reversal and $\alpha$ generate a dihedral group of order $2n$ ([[grp.zoo.dn]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In $S_7$ let $\tau = (5\,3\,4\,1\,2)$ and $\mu = (3\,4\,2\,1\,5)$.

(a) Check that $\sigma = (5\,3\,4\,2)(6\,7)$ satisfies $\sigma\tau\sigma^{-1} = \mu$.
(b) Does $\sigma^{-1}$ also satisfy it?
(c) How many elements of $S_7$ conjugate $\tau$ to $\mu$? List those that fix both $6$ and $7$, and find one that is a transposition.

<details>
<summary>Solution</summary>

**Answer.** (a) Yes. (b) No: $\sigma^{-1}\tau\sigma = (2\,5\,3\,1\,4)$. (c) $10$. Those fixing $6$ and $7$ are $(2\,5\,3\,4)$, $(1\,2)$, $(1\,3)(2\,4\,5)$, $(1\,4\,3\,5)$ and $(1\,5\,4)(2\,3)$; the transposition $(1\,2)$ is one.

(a) $\sigma$ sends $5 \mapsto 3$, $3 \mapsto 4$, $4 \mapsto 2$, $2 \mapsto 5$, fixes $1$ and swaps $6, 7$. Relabelling $(5\,3\,4\,1\,2)$ gives $(3\,4\,2\,1\,5) = \mu$.

(b) $\sigma^{-1}$ sends $3 \mapsto 5$, $4 \mapsto 3$, $2 \mapsto 4$, $5 \mapsto 2$, and fixes $1$. Relabelling $\tau$ by it gives $(2\,5\,3\,1\,4)$, which sends $1 \mapsto 4$, whereas $\mu$ sends $1 \mapsto 5$.

(c) By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] the conjugators form the coset $\sigma\, C_{S_7}(\tau)$. The type of $\tau$ is $5, 1, 1$, so $|C_{S_7}(\tau)| = 5 \cdot 1^2 \cdot 2! = 10$ by [[grp.permutations.centraliser-of-permutation]]: the centraliser consists of $\tau^j \epsilon$ with $0 \le j \le 4$ and $\epsilon \in \lbrace e, (6\,7) \rbrace$. So there are $10$ conjugators. Those fixing $6$ and $7$ are the conjugators aligning $(5\,3\,4\,1\,2)$ with the five ways of writing $\mu$, and leaving $6, 7$ in place. Writing $\mu$ as $(1\,5\,3\,4\,2)$ under $(5\,3\,4\,1\,2)$ gives $5 \mapsto 1$, $3 \mapsto 5$, $4 \mapsto 3$, $1 \mapsto 4$, $2 \mapsto 2$, that is $(1\,4\,3\,5)$. Writing it as $(5\,3\,4\,2\,1)$ gives $5 \mapsto 5$, $3 \mapsto 3$, $4 \mapsto 4$, $1 \mapsto 2$, $2 \mapsto 1$: the transposition $(1\,2)$. The other three starting points give $(2\,5\,3\,4)$ (which is $\sigma(6\,7)$), $(1\,3)(2\,4\,5)$ and $(1\,5\,4)(2\,3)$. Multiplying each of the five by $(6\,7)$ gives the other five conjugators.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.fibres-are-cosets]].

**Where else.** The coset of conjugators is the fibre of $g \mapsto g\tau g^{-1}$, as in [[grp.cosets.class-size-is-index]]; the same fibre, intersected with $A_n$, decides [[grp.permutations.splitting-by-centraliser]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** List the conjugacy classes of $S_5$: for each give the cycle type, a representative, the order of its elements, the order of the centraliser of a representative and the size of the class. Check that the sizes add up to $|S_5|$.

<details>
<summary>Solution</summary>

**Answer.** Seven classes:

| cycle type | representative | order | centraliser | class size |
|---|---|---|---|---|
| $1, 1, 1, 1, 1$ | $e$ | $1$ | $120$ | $1$ |
| $2, 1, 1, 1$ | $(1\,2)$ | $2$ | $2 \cdot 3! = 12$ | $10$ |
| $2, 2, 1$ | $(1\,2)(3\,4)$ | $2$ | $2^2 \cdot 2! \cdot 1 = 8$ | $15$ |
| $3, 1, 1$ | $(1\,2\,3)$ | $3$ | $3 \cdot 2! = 6$ | $20$ |
| $3, 2$ | $(1\,2\,3)(4\,5)$ | $6$ | $3 \cdot 2 = 6$ | $20$ |
| $4, 1$ | $(1\,2\,3\,4)$ | $4$ | $4 \cdot 1 = 4$ | $30$ |
| $5$ | $(1\,2\,3\,4\,5)$ | $5$ | $5$ | $24$ |

By [[grp.permutations.number-of-classes-of-sn]] there is one class for each of the $7$ partitions of $5$. The centraliser orders come from [[grp.permutations.centraliser-of-permutation]], the class sizes are $120$ divided by them ([[grp.cosets.class-size-is-index]]), and the orders are least common multiples of the cycle lengths ([[grp.permutations.order-from-cycle-type]]). The sum is $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120$.

Two pairs of classes share a size ($20$ and $20$) or an order ($2$ and $2$) without being equal, as [[grp.permutations.false-same-order-conjugate]] warns.

**Techniques.** None from the registry. The table applies the conjugacy criterion and the centraliser formula to each partition in turn.

**Where else.** Which of these classes lie in $A_5$, and which split there, is [[grp.permutations.classes-of-a5]]; the sizes are the input to [[grp.permutations.a5-simple]] through [[grp.permutations.normal-iff-union-of-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find the order of the centraliser of each element in the symmetric group named. (The four orders are the answer that is marked; the solution also describes the centralisers in (a) and (b).)

(a) $(1\,2)$ in $S_5$.
(b) $(1\,2)(3\,4)(5\,6)$ in $S_6$.
(c) $(1\,2\,3\,4\,5\,6)$ in $S_6$.
(d) $(1\,2\,3)(4\,5\,6)(7\,8\,9)$ in $S_9$.

<details>
<summary>Solution</summary>

**Answer.** (a) $12$. (b) $48$. (c) $6$. (d) $162$.

All four orders are $\prod_i i^{m_i} m_i!$ from [[grp.permutations.centraliser-of-permutation]].

(a) Type $2, 1, 1, 1$: $2 \cdot 1^3 \cdot 3! = 12$. Here $R = \lbrace e, (1\,2) \rbrace$ and $W$ is the set of all permutations of the fixed points $3, 4, 5$, a copy of $S_3$. Every element of the centraliser is $\epsilon q$ with $\epsilon \in \lbrace e, (1\,2) \rbrace$ and $q$ a permutation fixing $1$ and $2$.

(b) Type $2, 2, 2$: $2^3 \cdot 3! = 48$. $R = \langle (1\,2), (3\,4), (5\,6) \rangle$ has $8$ elements, and $W$, of order $6$, permutes the three transpositions as blocks; for instance $(1\,3)(2\,4)$ exchanges $(1\,2)$ and $(3\,4)$ and fixes $5$ and $6$. Each element of the centraliser permutes the three pairs and may swap the two points inside each pair.

(c) Type $6$: $6$, so the centraliser is $\langle (1\,2\,3\,4\,5\,6) \rangle$ by [[grp.permutations.centraliser-of-n-cycle]].

(d) Type $3, 3, 3$: $3^3 \cdot 3! = 162$, made of $27$ rotations of the three cycles and $6$ ways of permuting them.

**Techniques.** None from the registry. Each answer applies the centraliser formula to a cycle type and reads off $R$ and $W$.

**Where else.** The group in (b) is the stabiliser of a partition of six points into three pairs, used in [[grp.permutations.outer-automorphism-of-s6]]; groups of the shape in (b) and (d), rotations of blocks combined with permutations of the blocks, recur as the centralisers in [[grp.permutations.class-splitting-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** Inside $S_4$ consider the subgroups $D = \langle (1\,2\,3\,4), (1\,3) \rangle$ of order $8$, $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, and $A_4$, which consists of $e$, the eight $3$-cycles and the three elements of $V$ other than $e$. True or false?

(a) $(1\,2)(3\,4)$ and $(1\,4)(2\,3)$ are conjugate in $D$.
(b) $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ are conjugate in $D$.
(c) $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ are conjugate in $V$.
(d) $(1\,2\,3)$ and $(1\,3\,2)$ are conjugate in $A_4$.
(e) $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ are conjugate in $A_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) False. (e) True.

Let $r = (1\,2\,3\,4)$. The elements of $D$ are $e$, $r$, $r^2 = (1\,3)(2\,4)$, $r^3 = (1\,4\,3\,2)$, $(1\,3)$, $(2\,4)$, $(1\,2)(3\,4)$ and $(1\,4)(2\,3)$.

(a) Relabelling by $r$, which sends $1 \mapsto 2 \mapsto 3 \mapsto 4 \mapsto 1$: $r(1\,2)(3\,4)r^{-1} = (2\,3)(4\,1) = (1\,4)(2\,3)$, and $r \in D$.

(b) $r^2$ commutes with $r$ (a power of it) and with $(1\,3)$, since relabelling $(1\,3)(2\,4)$ by $(1\,3)$ gives $(3\,1)(2\,4)$, the same element. So $r^2$ commutes with both generators of $D$ and hence with every element of $D$; it is central in $D$, and its class in $D$ is $\lbrace r^2 \rbrace$ ([[grp.cosets.class-of-central-element]]). So no element of $D$ conjugates $(1\,2)(3\,4)$ to $r^2$: conjugating $r^2$ by $g^{-1}$ would give back $r^2$, not $(1\,2)(3\,4)$. They are conjugate in $S_4$, by [[grp.permutations.conjugacy-is-cycle-type]], but not in $D$.

(c) $V$ is abelian: the product of two different non-identity elements is the third, in either order. In an abelian group each element is conjugate only to itself.

(d) In $S_4$ one conjugator is found by writing $(1\,3\,2)$ under $(1\,2\,3)$: $1 \mapsto 1$, $2 \mapsto 3$, $3 \mapsto 2$, so $(2\,3)$. By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] all conjugators form the coset $(2\,3)\,C_{S_4}((1\,2\,3))$. The centraliser has order $3 \cdot 1 = 3$ by [[grp.permutations.centraliser-of-permutation]], so it is $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. The coset is $\lbrace (2\,3),\ (2\,3)(1\,2\,3),\ (2\,3)(1\,3\,2) \rbrace = \lbrace (2\,3), (1\,3), (1\,2) \rbrace$, computing right to left: $(2\,3)(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 1 \mapsto 1$ and $2 \mapsto 3 \mapsto 2$. All three conjugators are transpositions, and none lies in $A_4$. So the two $3$-cycles are not conjugate in $A_4$.

(e) $(1\,3\,2) \in A_4$ sends $1 \mapsto 3$, $3 \mapsto 2$, $2 \mapsto 1$, so relabelling gives $(1\,3\,2)(1\,2)(3\,4)(1\,3\,2)^{-1} = (3\,1)(2\,4) = (1\,3)(2\,4)$.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.fibres-are-cosets]].

**Where else.** Part (d) is the smallest instance of a class of $S_n$ that splits in $A_n$ with $A_n$ non-abelian ([[grp.permutations.class-splitting-in-an]], [[grp.zoo.a4]]); the smallest of all is in $A_3$, which is abelian, so its two $3$-cycles are not conjugate there ([[grp.permutations.false-same-type-conjugate-in-an]]); $V$ is normal in $S_4$ (Exercise 15(a)), hence in $A_4$, and part (e) is one instance of its class of type $2, 2$ not splitting in $A_4$ ([[grp.permutations.klein-four-in-s4]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** Here $A_4$ is the set of even permutations in $S_4$. Take as known: every permutation is either even or odd, and not both; a transposition is odd and a $3$-cycle is even; a product of an even and an odd permutation is odd, and a product of two odd ones is even. The following argument claims that any two $3$-cycles in $A_4$ are conjugate in $A_4$. Exactly one step is wrong. Which, and why? Is the claim true?

1. Let $x$ and $y$ be $3$-cycles in $A_4$. They have the same cycle type, so there is $\sigma \in S_4$ with $\sigma x \sigma^{-1} = y$.
2. If $\sigma$ is even, it lies in $A_4$ and we are done. Otherwise $\sigma$ is odd.
3. The $3$-cycle $x$ moves three points, so there are two points $d$ and $f$ that $x$ does not move.
4. The transposition $t = (d\,f)$ has support disjoint from that of $x$, so $t$ commutes with $x$.
5. Then $(\sigma t) x (\sigma t)^{-1} = \sigma (t x t^{-1}) \sigma^{-1} = \sigma x \sigma^{-1} = y$.
6. $\sigma$ and $t$ are both odd, so $\sigma t$ is even and lies in $A_4$, and it conjugates $x$ to $y$.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong. A $3$-cycle in $S_4$ moves three of the four points and so leaves exactly one point unmoved, not two. The claim is false: $(1\,2\,3)$ and $(1\,3\,2)$ are not conjugate in $A_4$.

Every other step is correct. Step 1 is [[grp.permutations.conjugacy-is-cycle-type]]; step 4 is [[grp.permutations.disjoint-permutations-commute]]; step 5 is the computation $(\sigma t) x (\sigma t)^{-1} = \sigma t x t^{-1} \sigma^{-1}$; step 2 uses that a permutation that is not even is odd, and step 6 the other parity facts stated at the top, which are proved in [[grp.permutations.sign]] and [[grp.permutations.sign-of-a-cycle]].

*Witness.* The conjugators in $S_4$ from $(1\,2\,3)$ to $(1\,3\,2)$ are exactly $(1\,2)$, $(1\,3)$, $(2\,3)$, transpositions and so odd, hence not even: Exercise 6(d) computed them as one coset of the centraliser of $(1\,2\,3)$, which is $\langle (1\,2\,3) \rangle$. So none lies in $A_4$. What the argument needs is an odd permutation commuting with $x$; the centraliser of $(1\,2\,3)$ in $S_4$ has only the three powers of $(1\,2\,3)$, which are $e$ and two $3$-cycles, all even.

In $S_5$ step 3 is true ($x = (1\,2\,3)$ leaves $4$ and $5$ unmoved), and the argument proves that all $3$-cycles are conjugate in $A_5$.

**Techniques.** None from the registry. The flaw is found by counting the points that a $3$-cycle leaves unmoved in a set of four.

**Where else.** The repaired argument, which needs an odd permutation commuting with $x$, is [[grp.permutations.splitting-by-centraliser.proof-repair-the-conjugator-with-an-odd-centralising-element]]; for $n \ge 5$ it gives [[grp.permutations.three-cycles-conjugate-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, in the right order, prove that two permutations $\tau$ and $\rho$ in $S_n$ with the same cycle type are conjugate. Two lines do not belong. Give the order of the others.

- (A) By the relabelling formula, $\sigma\tau\sigma^{-1}$ is obtained from the display of $\tau$ by replacing each $a_i$ by $\sigma(a_i) = b_i$.
- (B) The rule $\sigma(b_i) = a_i$ for $i = 1, \dots, n$ defines a permutation $\sigma$ with $\sigma\tau\sigma^{-1} = \rho$.
- (C) Write $\tau$ as a product of disjoint cycles, fixed points as cycles of length $1$, and call its entries $a_1, \dots, a_n$ in the order written; each point appears exactly once.
- (D) The result is the display of $\rho$, so $\sigma\tau\sigma^{-1} = \rho$.
- (E) Since each of the lists $a_1, \dots, a_n$ and $b_1, \dots, b_n$ contains every point exactly once, the rule $\sigma(a_i) = b_i$ for $i = 1, \dots, n$ defines a permutation $\sigma$ of the points.
- (F) Since $\tau$ and $\rho$ have the same order, $\rho$ is a power of $\tau$.
- (G) Write $\rho$ in the same way, with its cycles in an order such that the $j$-th cycle of $\rho$ has the same length as the $j$-th cycle of $\tau$, and call its entries $b_1, \dots, b_n$ in the order written.

<details>
<summary>Solution</summary>

**Answer.** C, G, E, A, D. Lines B and F do not belong.

C and G set up the two displays, one under the other; G needs C because it refers to the cycles of $\tau$. E defines $\sigma$ from the two lists, which needs both. A applies [[grp.permutations.conjugation-relabels]] to that $\sigma$, and D reads off the result.

B has the direction backwards: the rule $\sigma(b_i) = a_i$ defines the inverse of the permutation of line E, and that inverse conjugates $\rho$ to $\tau$. It conjugates $\tau$ to $\rho$ only when the square of the permutation of line E commutes with $\tau$, which fails in general: in Exercise 1, (a) and (b) give different answers. F is false: $(1\,2)$ and $(1\,2)(3\,4)$ have the same order and neither is a power of the other; and it is not needed.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The same alignment, with blocks in place of cycles, conjugates one partition of a set into blocks of given sizes into another ([[grp.permutations.block]]); with matrices in place of permutations, writing one canonical form under another is how similar matrices are recognised ([[tech.classify-matrices-by-canonical-form]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.09 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 9.** Let $X$ be any set, finite or not, and let $\alpha, \beta$ be permutations of $X$ with $\alpha\beta = \beta\alpha$. Write $F$ for the set of points fixed by $\alpha$. The following proof that $\beta$ maps $F$ bijectively onto $F$ has one step missing. Supply it.

1. Let $x \in F$. Then $\alpha(\beta(x)) = \beta(\alpha(x)) = \beta(x)$, so $\beta(x) \in F$. Hence $\beta$ maps $F$ into $F$.
2. *(missing)*
3. So every $y \in F$ is $\beta(\beta^{-1}(y))$ with $\beta^{-1}(y) \in F$: the map $F \to F$ given by $\beta$ is surjective. It is injective because $\beta$ is. So $\beta$ maps $F$ bijectively onto $F$.
4. Since $\beta$ is a bijection of $X$ mapping $F$ onto $F$, it also maps the complement of $F$, the support of $\alpha$, onto itself.

<details>
<summary>Solution</summary>

**Answer.** Step 2: *$\beta^{-1}$ also commutes with $\alpha$, so by step 1 applied to $\beta^{-1}$ in place of $\beta$, $\beta^{-1}$ maps $F$ into $F$.* The first claim holds because multiplying $\alpha\beta = \beta\alpha$ on the left and on the right by $\beta^{-1}$ gives $\beta^{-1}\alpha = \alpha\beta^{-1}$.

Step 3 uses exactly this: it needs $\beta^{-1}(y) \in F$ for $y \in F$. For finite $X$ one could instead argue that an injective map from the finite set $F$ to itself is surjective; the step supplied here works for every set. (For an infinite set an injective map into itself need not be onto: $n \mapsto n + 1$ on the natural numbers.)

**Techniques.** None from the registry. The missing step uses that the elements commuting with $\alpha$ form a subgroup, which is closed under inverses.

**Where else.** That the centraliser is closed under inverses is part of [[grp.cosets.centraliser]]; the fact proved here is the first step of Proof A of [[grp.permutations.centraliser-of-n-cycle]], part 2, and of [[x.grp.permutations.conjugacy.11]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $\sigma \in S_n$, $\sigma \ne e$. Prove each of the following.

(a) If $\sigma$ has a cycle of length at least $3$, some transposition does not commute with $\sigma$.
(b) If $\sigma$ has at least two cycles of length $2$, some transposition does not commute with $\sigma$.
(c) If $n \ge 3$ and $\sigma$ is a single transposition, some transposition does not commute with $\sigma$.
(d) Deduce that $Z(S_n) = \lbrace e \rbrace$ for $n \ge 3$.

<details>
<summary>Solution</summary>

A transposition $t$ commutes with $\sigma$ exactly when $\sigma t \sigma^{-1} = t$, and $\sigma (a\,b) \sigma^{-1} = (\sigma(a)\,\sigma(b))$ by [[grp.permutations.conjugation-relabels]]. So it suffices in each case to find a transposition $(a\,b)$ with $(\sigma(a)\,\sigma(b)) \ne (a\,b)$, that is, with $\lbrace \sigma(a), \sigma(b) \rbrace \ne \lbrace a, b \rbrace$.

(a) Let $(a\,b\,c\,\dots)$ be a cycle of $\sigma$ of length at least $3$, so $\sigma(a) = b$, $\sigma(b) = c$, and $a, b, c$ are distinct. Then $\sigma(a\,b)\sigma^{-1} = (b\,c) \ne (a\,b)$, since $c \notin \lbrace a, b \rbrace$.

(b) Let $(a\,b)$ and $(c\,d)$ be two cycles of $\sigma$ of length $2$; the four points are distinct. Take $t = (a\,c)$. Then $\sigma t \sigma^{-1} = (b\,d) \ne (a\,c)$.

(c) Let $\sigma = (a\,b)$. Since $n \ge 3$ there is a point $c \notin \lbrace a, b \rbrace$, and $\sigma(c) = c$. Take $t = (a\,c)$. Then $\sigma t \sigma^{-1} = (b\,c) \ne (a\,c)$.

(d) A permutation other than $e$ either has a cycle of length at least $3$, or all its cycles have length at most $2$ and at least one has length $2$; in the second case it has at least two cycles of length $2$, or exactly one, in which case it is a single transposition. So (a), (b) and (c) cover every $\sigma \ne e$ when $n \ge 3$, and no such $\sigma$ is central. The identity is central. So $Z(S_n) = \lbrace e \rbrace$. Case (c) is where $n \ge 3$ is used: in $S_2$ the transposition $(1\,2)$ is central.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** This is Proof A of [[grp.permutations.centre-of-sn]] sorted by cycle type. It also shows that the only element commuting with every transposition is $e$, so that a homomorphism fixing all transpositions is controlled, as in [[grp.permutations.automorphisms-preserving-transpositions]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $\alpha = (a_1\,a_2\,\dots\,a_k)$ be a $k$-cycle in $S_n$ with $k \ge 2$, and let $\beta \in S_n$ commute with $\alpha$.

(a) Prove that $\beta$ maps the support $\lbrace a_1, \dots, a_k \rbrace$ of $\alpha$ onto itself and agrees on it with a power of $\alpha$.
(b) Deduce that $\beta = \alpha^j \gamma$ for some $j$ and some $\gamma$ that fixes every $a_i$, and that $|C_{S_n}(\alpha)| = k\,(n - k)!$.
(c) For $k = n$, deduce that $\beta$ is a power of $\alpha$. Must $\beta$ be a power of $\alpha$ when $k < n$?

<details>
<summary>Solution</summary>

(a) Since $\beta$ commutes with $\alpha$, $\beta\alpha\beta^{-1} = \alpha$. By [[grp.permutations.conjugation-relabels]], $\beta\alpha\beta^{-1} = (\beta(a_1)\,\beta(a_2)\,\dots\,\beta(a_k))$. Two cycles of length $k \ge 2$ are equal only if they have the same entries in the same cyclic order, so $\beta(a_1), \dots, \beta(a_k)$ is a rotation of $a_1, \dots, a_k$: there is $j$ with $\beta(a_t) = a_{t+j}$ for every $t$, indices modulo $k$. So $\beta$ maps the support onto itself and agrees there with $\alpha^j$, which sends $a_t$ to $a_{t+j}$.

(b) Let $\gamma = \alpha^{-j}\beta$. On the support, $\gamma(a_t) = \alpha^{-j}(a_{t+j}) = a_t$. So $\gamma$ fixes every $a_i$, and $\beta = \alpha^j\gamma$. Since $\gamma$ is a product of elements commuting with $\alpha$, it commutes with $\alpha$, and it maps the $n - k$ fixed points of $\alpha$ among themselves. Conversely, any $\alpha^j \gamma$ with $\gamma$ fixing every $a_i$ commutes with $\alpha$, since such a $\gamma$ has support disjoint from that of $\alpha$ ([[grp.permutations.disjoint-permutations-commute]]). The pair $(j \bmod k, \gamma)$ is determined by $\beta$ (the first by $\beta(a_1)$, then $\gamma = \alpha^{-j}\beta$), and there are $k$ choices of $j$ and $(n-k)!$ of $\gamma$. So $|C_{S_n}(\alpha)| = k\,(n-k)!$, which is $\prod_i i^{m_i} m_i!$ for the type $k, 1, \dots, 1$ when $k \ge 2$, as [[grp.permutations.centraliser-of-permutation]] says.

(c) If $k = n$ there are no other points, so $\gamma = e$ and $\beta = \alpha^j$. If $k < n$, no: when $k \le n - 2$ a transposition of two fixed points of $\alpha$ commutes with $\alpha$ and is not a power of it, for instance $(5\,6)$ and $(1\,2\,3\,4)$ in $S_6$. When $k = n - 1$, $\gamma$ fixes all points but one, hence also that one, so $\beta$ is a power of $\alpha$ after all, as in [[grp.permutations.centraliser-of-n-cycle]].

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The same move, applied to every cycle at once, is Proof A of [[grp.permutations.centraliser-of-permutation]]. Exercise 9 ([[x.grp.permutations.conjugacy.09]]) proves the first half of (a) without cycle notation, for any set.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** True or false? Give a proof or a witness.

(a) Every $\sigma \in S_n$ is conjugate to $\sigma^2$.
(b) If $\sigma \in S_n$ is conjugate to $\sigma^k$, then $k$ is coprime to the order of $\sigma$.
(c) $\sigma \in S_n$ is conjugate to $\sigma^2$ if and only if $\sigma$ has odd order.
(d) Two different permutations that commute with each other are never conjugate.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False.

(a) $\sigma = (1\,2)$ in $S_2$: $\sigma^2 = e$, which is conjugate only to itself.

(b) Let $m$ be the order of $\sigma$ and $d = \gcd(k, m)$. The order of $\sigma^k$ is $m/d$ ([[grp.foundations.order-of-power]]). Conjugate elements have the same order ([[grp.cosets.conjugation-preserves-structure]]), so $m/d = m$ and $d = 1$.

(c) If $m$ is odd, $\gcd(2, m) = 1$ and $\sigma$ is conjugate to $\sigma^2$ by [[grp.permutations.conjugate-to-coprime-powers]]. If $m$ is even, $\gcd(2, m) = 2$, so by (b) $\sigma$ is not conjugate to $\sigma^2$. Equivalently, by [[grp.permutations.power-of-a-cycle]], squaring keeps every cycle of odd length a cycle and splits a cycle of even length $2l$ into two cycles of length $l$, which changes the cycle type exactly when some cycle has even length.

(d) $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ commute (both lie in the abelian group $V$ of Exercise 6), are different, and have the same cycle type, so they are conjugate; $(2\,3)$ conjugates the first to the second.

**Techniques.** None from the registry. Each part applies a known statement or gives a witness.

**Where else.** In $A_n$ the answer to "is $\sigma$ conjugate to $\sigma^{-1}$" changes ([[grp.permutations.conjugate-to-inverse-in-an]]), and in $A_5$ a $5$-cycle is not conjugate to its square ([[grp.permutations.classes-of-a5]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** For $G = S_3$, $S_4$ and $S_5$, find the proportion of ordered pairs $(x, y) \in G \times G$ with $xy = yx$.

<details>
<summary>Solution</summary>

**Answer.** $1/2$ for $S_3$, $5/24$ for $S_4$, $7/120$ for $S_5$.

Count the commuting pairs by their first entry: for fixed $x$, the $y$ commuting with $x$ form $C_G(x)$, so the number of pairs is $\sum_{x \in G} |C_G(x)|$. Now sort the $x$ by conjugacy class. If $K$ is the class of $x$, then $|K| \cdot |C_G(x)| = |G|$ ([[grp.cosets.class-size-is-index]] and Lagrange's theorem), and every element of $K$ has a centraliser of the same order. So each class contributes $\sum_{x \in K} |C_G(x)| = |K| \cdot |G|/|K| = |G|$, and the number of commuting pairs is $k(G) \cdot |G|$, where $k(G)$ is the number of classes. The proportion is $k(G)\,|G| / |G|^2 = k(G)/|G|$.

By [[grp.permutations.number-of-classes-of-sn]], $k(S_n) = p(n)$: $3$, $5$ and $7$ for $n = 3, 4, 5$. So the proportions are $3/6 = 1/2$, $5/24$ and $7/120$.

**Techniques.** [[tech.count-two-ways]].

**Where else.** The same count gives the bound on commuting pairs in a non-abelian group ([[grp.cosets.commuting-probability]]), and summing fixed points over the group is the method of [[grp.actions.orbit-counting]], of which this is the case of the action by conjugation.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.14 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 14.** (a) How many subgroups of $S_4$ are conjugate to $H = \langle (1\,2\,3\,4) \rangle$? What is the order of the normaliser $N_{S_4}(H)$, and what is it?
(b) The same for $K = \langle (1\,2\,3\,4\,5) \rangle$ in $S_5$. Find an element of order $4$ in $N_{S_5}(K)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $3$ conjugates; the normaliser has order $8$ and is $\langle (1\,2\,3\,4), (1\,3) \rangle$. (b) $6$ conjugates; the normaliser has order $20$; $(2\,3\,5\,4)$ has order $4$ and lies in it.

*Conjugates of a cyclic subgroup.* For $g \in S_n$, $gHg^{-1}$ consists of the conjugates of the powers of $(1\,2\,3\,4)$, which are the powers of $g(1\,2\,3\,4)g^{-1}$; so $gHg^{-1} = \langle g(1\,2\,3\,4)g^{-1} \rangle$, the cyclic subgroup generated by another $4$-cycle. Conversely, each $4$-cycle is $g(1\,2\,3\,4)g^{-1}$ for some $g$, by [[grp.permutations.conjugacy-is-cycle-type]]. So the conjugates of $H$ are exactly the subgroups generated by $4$-cycles.

(a) There are $6$ four-cycles in $S_4$ (Example [[grp.permutations.eg-conjugacy-classes-of-s4]]), and each cyclic subgroup of order $4$ contains exactly two of them, its two generators $c$ and $c^3$; the other elements are $e$ and $c^2$, of type $2, 2$. So there are $6/2 = 3$ such subgroups. The number of conjugates of $H$ is $[S_4 : N_{S_4}(H)]$ ([[grp.cosets.conjugates-of-subgroup-count]]), so $|N_{S_4}(H)| = 24/3 = 8$. The group $\langle (1\,2\,3\,4), (1\,3) \rangle$ has order $8$ (it is $D$ of Exercise 6) and normalises $H$: $(1\,3)$ relabels $(1\,2\,3\,4)$ to $(3\,2\,1\,4) = (1\,4\,3\,2) = (1\,2\,3\,4)^{-1}$, which lies in $H$. So it is the normaliser.

(b) There are $4! = 24$ five-cycles in $S_5$, each subgroup of order $5$ contains $4$ of them, so there are $6$ such subgroups, all conjugate as in (a). So $|N_{S_5}(K)| = 120/6 = 20$. The element $\rho = (2\,3\,5\,4)$ has order $4$, and relabelling $(1\,2\,3\,4\,5)$ by it gives $(1\,3\,5\,2\,4)$, which is $(1\,2\,3\,4\,5)^2$; so $\rho K \rho^{-1} = K$ and $\rho \in N_{S_5}(K)$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.conjugate-by-relabelling]].

**Where else.** The normaliser of order $20$ is the Frobenius group [[grp.zoo.f20]], the affine maps $x \mapsto ax + b$ modulo $5$; it is used to decide which powers of a $5$-cycle are conjugate in $A_5$ ([[grp.permutations.classes-of-a5]]). Counting Sylow subgroups as the index of a normaliser is [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.15 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 15.** True or false? Each of the following subsets of $S_4$ is a normal subgroup of $S_4$.

(a) $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.
(b) $\lbrace e, (1\,2)(3\,4) \rbrace$.
(c) $\langle (1\,2\,3\,4) \rangle$.
(d) The identity together with the eight $3$-cycles.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) False.

A normal subgroup contains, with each element, all its conjugates, so it is a union of conjugacy classes ([[grp.cosets.normal-subgroup]]); and in $S_4$ the classes are the cycle types ([[grp.permutations.conjugacy-is-cycle-type]]).

(a) $V$ is a subgroup: the product of two different non-identity elements is the third (for instance $(1\,2)(3\,4) \cdot (1\,3)(2\,4) = (1\,4)(2\,3)$), and each element is its own inverse. It is $\lbrace e \rbrace$ together with the whole class of type $2, 2$, so every conjugate of an element of $V$ lies in $V$, and $V$ is normal.

(b) Relabelling by $(2\,3)$ gives $(2\,3)(1\,2)(3\,4)(2\,3)^{-1} = (1\,3)(2\,4)$, which is not in the subset.

(c) Relabelling by $(1\,2)$ gives $(1\,2)(1\,2\,3\,4)(1\,2)^{-1} = (2\,1\,3\,4) = (1\,3\,4\,2)$, which is not one of the powers $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$, $(1\,4\,3\,2)$.

(d) The set has $9$ elements, and $9$ does not divide $24$, so by Lagrange's theorem ([[grp.cosets.lagrange]]) it is not a subgroup at all, although it is a union of classes.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** Running through all sums of class sizes that include $1$ and divide $24$ finds every normal subgroup of $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]); the same method proves [[grp.permutations.a5-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.16 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 16.** Every permutation $\sigma$ lies in its own centraliser together with all its powers, so $\langle\sigma\rangle \le C_{S_n}(\sigma)$. Find the smallest $n$ for which $S_n$ contains an element $\sigma$ with $C_{S_n}(\sigma) = \langle\sigma\rangle$ that is neither an $n$-cycle nor an $(n-1)$-cycle, and give one. (The number $n$ and the element are the answer that is marked. The solution also states and proves a criterion, in terms of the cycle type, for $C_{S_n}(\sigma) = \langle\sigma\rangle$, from which the answer is found.)

<details>
<summary>Solution</summary>

**Answer.** $n = 5$, with $\sigma = (1\,2\,3)(4\,5)$. Criterion: $C_{S_n}(\sigma) = \langle\sigma\rangle$ exactly when the cycle lengths of $\sigma$, fixed points included as $1$'s, are pairwise distinct and pairwise coprime. (Because the lengths are distinct, at most one fixed point is allowed; the coprimality condition puts no restriction on it, since $1$ is coprime to every number.)

*The criterion.* Let $\sigma$ have $m_i$ cycles of length $i$. Since $\langle\sigma\rangle \le C_{S_n}(\sigma)$ and both are finite, they are equal exactly when their orders are equal. By [[grp.permutations.centraliser-of-permutation]] and [[grp.permutations.order-from-cycle-type]],

$$|C_{S_n}(\sigma)| = \prod_i i^{m_i} m_i! \ \ge\ \prod_{i : m_i > 0} i \ \ge\ \operatorname{lcm}\lbrace i : m_i > 0 \rbrace = |\sigma| .$$

The first inequality drops the factors $i^{m_i - 1} m_i!$, each at least $1$, so it is an equality exactly when each of them is $1$: for $i \ge 2$ the factor $i^{m_i - 1}$ is $1$ only when $m_i = 1$, and for $i = 1$ the factor $m_1!$ is $1$ only when $m_1 \le 1$. So it is an equality exactly when every $m_i \le 1$. The second is an equality exactly when the distinct lengths are pairwise coprime: the least common multiple of numbers equals their product only when no prime divides two of them. So $C_{S_n}(\sigma) = \langle\sigma\rangle$ exactly when the lengths are distinct and pairwise coprime.

*The smallest $n$.* Partitions of $n$ into distinct, pairwise coprime parts, other than $n$ and $n - 1, 1$, are needed. For $n \le 4$ there are none: the partitions with distinct parts are $1$; $2$; $3$ and $2, 1$; $4$ and $3, 1$, each of the excluded shapes. For $n = 5$ the partition $3, 2$ qualifies. So $\sigma = (1\,2\,3)(4\,5)$, of order $6$, has a centraliser of order $3 \cdot 2 = 6$, which is $\langle\sigma\rangle$.

Further examples from the criterion: $(1\,2\,3)(4\,5\,6\,7)$ in $S_7$ and in $S_8$; $(1\,2\,3)(4\,5)$ in $S_6$; but not $(1\,2\,3)(4\,5\,6\,7\,8\,9)$, since $3$ and $6$ are not coprime.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** An inclusion of finite groups turned into equality by comparing orders is how Proof B of [[grp.permutations.centraliser-of-n-cycle]] works, and how [[grp.permutations.s4-modulo-v4]] identifies a quotient. For $n \ge 2$, when $C_{S_n}(\sigma) = \langle\sigma\rangle$ and $\sigma$ is even, the centraliser lies in $A_n$, so no odd permutation commutes with $\sigma$ and its class splits in $A_n$ ([[grp.permutations.splitting-by-centraliser]], [[grp.permutations.class-splitting-in-an]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.17 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 17.** Which conjugacy class of $S_n$ is the largest, and which class other than $\lbrace e \rbrace$ is the smallest?

(a) For $n = 3, \dots, 7$ find the sizes of the classes of $S_n$, and the largest and the smallest non-identity class in each.
(b) Which class is the largest for every $n \ge 3$? Prove your answer.
(c) What happens with the smallest non-identity class?

<details>
<summary>Solution</summary>

(a) Class sizes are $n!$ divided by the centraliser orders $\prod_i i^{m_i} m_i!$ ([[grp.permutations.centraliser-of-permutation]]).

| $n$ | largest class | its size | smallest class other than $\lbrace e \rbrace$ | its size |
|---|---|---|---|---|
| $3$ | $2, 1$ | $3$ | $3$ | $2$ |
| $4$ | $3, 1$ | $8$ | $2, 2$ | $3$ |
| $5$ | $4, 1$ | $30$ | $2, 1, 1, 1$ | $10$ |
| $6$ | $5, 1$ | $144$ | $2, 1^4$ and $2, 2, 2$ | $15$ each |
| $7$ | $6, 1$ | $840$ | $2, 1^5$ | $21$ |

The full lists, as cycle type: class size. For $n = 3$: $1^3$: $1$; $2, 1$: $3$; $3$: $2$. For $n = 4$ see [[grp.permutations.eg-conjugacy-classes-of-s4]], and for $n = 5$ Exercise 4 ([[x.grp.permutations.conjugacy.04]]). For $n = 6$, eleven classes:

$1^6$: $1$; $2, 1^4$: $15$; $2, 2, 1, 1$: $45$; $2, 2, 2$: $15$; $3, 1^3$: $40$; $3, 2, 1$: $120$; $3, 3$: $40$; $4, 1, 1$: $90$; $4, 2$: $90$; $5, 1$: $144$; $6$: $120$; total $720$.

For $n = 7$, fifteen classes:

$1^7$: $1$; $2, 1^5$: $21$; $2, 2, 1^3$: $105$; $2, 2, 2, 1$: $105$; $3, 1^4$: $70$; $3, 2, 1, 1$: $420$; $3, 2, 2$: $210$; $3, 3, 1$: $280$; $4, 1^3$: $210$; $4, 2, 1$: $630$; $4, 3$: $420$; $5, 1, 1$: $504$; $5, 2$: $504$; $6, 1$: $840$; $7$: $720$; total $5040$.

For instance the $6, 1$ class has $5040/6 = 840$ elements and the $4, 3$ class $5040/12 = 420$.

(b) *Conjecture: for $n \ge 3$ the $(n-1)$-cycles form the unique largest class of $S_n$, of size $n!/(n-1) = n\,(n-2)!$.* Equivalently, the centraliser order $z = \prod_i i^{m_i} m_i!$ is at least $n - 1$ for every type, with equality only for the type $n - 1, 1$.

*Proof.* Let $f = m_1$ be the number of fixed points, and let $P$ be the product of the cycle lengths that are at least $2$, with $s$ their sum, so $s + f = n$ and $z \ge f! \cdot P$. If there is no cycle of length at least $2$, $\sigma = e$ and $z = n! > n - 1$. Otherwise, $P \ge s$: for one length this is an equality, and for two or more lengths $a, b \ge 2$ we have $ab - a - b = (a-1)(b-1) - 1 \ge 0$, so multiplying lengths one at a time never gives less than adding them, with equality only for two lengths both equal to $2$.

- If $f = 0$: $z \ge P \ge s = n > n - 1$.
- If $f = 1$: $z \ge P \ge s = n - 1$. Equality needs a single cycle of length $n - 1$, or exactly two cycles of length $2$ with $n = 5$; in the second case $m_2 = 2$ and $z = 2^2 \cdot 2! = 8 > 4$. So equality holds only for type $n - 1, 1$.
- If $f \ge 2$: $z \ge f! \cdot s \ge f s$, and $fs - (f + s - 1) = (f - 1)(s - 1) > 0$ because $f \ge 2$ and $s \ge 2$. So $z > n - 1$.

So $z \ge n - 1$ with equality only for the $(n-1)$-cycles, which therefore form the unique largest class. $\blacksquare$

(c) The table suggests the conjecture that the transpositions form the unique smallest non-identity class for $n = 5$ and for every $n \ge 7$. At $n = 3$ the smallest is another type (the $3$-cycles), and so it is at $n = 4$ (the type $2, 2$); at $n = 6$ there is a tie with the type $2, 2, 2$, the coincidence noted in [[grp.permutations.eg-conjugacy-equal-class-sizes-in-s6]]. A computation of all class sizes for $n \le 12$ (in the script for this lesson) finds no further exception. A proof would show that every type other than $2, 1^{n-2}$ and $1^n$ has a centraliser of order less than $2 \cdot (n-2)!$. Among the competitors are the types $3, 1^{n-3}$, with centraliser $3\,(n-3)!$, and $2, 2, 1^{n-4}$, with centraliser $8\,(n-4)!$, and both are smaller once $n \ge 5$; the type $2, 2, 2, 1^{n-6}$, with centraliser $48\,(n-6)!$, ties at $n = 6$ and is smaller from $n = 7$. This solution does not give the general proof. A reader might also ask which class is largest in $A_n$, where classes can split.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The smallest classes matter for normal subgroups: a normal subgroup is a union of classes ([[grp.permutations.normal-iff-union-of-classes]]), and the size of the transposition class is used in [[grp.permutations.involution-class-sizes]] to show that automorphisms of $S_n$ for $n \ne 6$ send transpositions to transpositions.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.18 form=prove marking=judged level=4 check=attacked -->
**Exercise 18.** Prove that every element of $S_n$ is a product of two elements $s, t$ with $s^2 = t^2 = e$. Deduce again that every element of $S_n$ is conjugate to its inverse.

<details>
<summary>Solution</summary>

*One cycle.* Let $c = (a_0\,a_1\,\dots\,a_{k-1})$ be a $k$-cycle, indices modulo $k$, so $c(a_i) = a_{i+1}$. Think of $a_i$ as the residue $i$ modulo $k$: then $c$ is $x \mapsto x + 1$. Define permutations of the support by $s_c(a_i) = a_{-i}$ and $t_c(a_i) = a_{1-i}$, the maps $x \mapsto -x$ and $x \mapsto 1 - x$, and let both fix every other point. Each is its own inverse, since $-(-i) = i$ and $1 - (1 - i) = i$. And

$$t_c(s_c(a_i)) = t_c(a_{-i}) = a_{1+i} = c(a_i),$$

so $c = t_c s_c$. (Geometrically, $c$ is the rotation of a regular $k$-gon with corners $a_0, \dots, a_{k-1}$ by one step, and $s_c$, $t_c$ are two reflections of the $k$-gon whose product is that rotation.) For $k = 1$ all three maps are the identity.

*Any permutation.* Write $\sigma = c_1 \cdots c_r$ as a product of disjoint cycles, fixed points included as cycles of length $1$. Let $s = s_{c_1} \cdots s_{c_r}$ and $t = t_{c_1} \cdots t_{c_r}$. The factors of $s$ have disjoint supports, so they commute ([[grp.permutations.disjoint-permutations-commute]]) and $s^2 = s_{c_1}^2 \cdots s_{c_r}^2 = e$; likewise $t^2 = e$. On the support of $c_j$, $s$ acts as $s_{c_j}$ and $t$ as $t_{c_j}$, so $ts$ acts as $t_{c_j} s_{c_j} = c_j$, which is how $\sigma$ acts there. The supports cover every point, so $ts = \sigma$.

*Conjugate to the inverse.* Since $s = s^{-1}$ and $t = t^{-1}$,

$$s \sigma s^{-1} = s (ts) s = st = s^{-1} t^{-1} = (ts)^{-1} = \sigma^{-1}.$$

So $s$ conjugates $\sigma$ to $\sigma^{-1}$, which recovers the case $k = -1$ of [[grp.permutations.conjugate-to-coprime-powers]] with an explicit conjugator of order at most $2$. The conjugator $s$ reverses each cycle about one of its points, $a_i \mapsto a_{-i}$. It is a reversal of the same kind as the conjugator described after the proof of that theorem, but a different reflection of each cycle: for $(1\,2\,3\,4)$ that conjugator is $(1\,4)(2\,3)$ and $s$ is $(2\,4)$, and for a $2$-cycle that conjugator swaps the two points while $s$ fixes them.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** The same factorisation of a rotation into two reflections is the structure of the dihedral group [[grp.zoo.dn]]; writing a cycle as addition modulo $k$ is how [[grp.permutations.power-of-a-cycle]] is proved. A group in which every element is a product of two elements of order at most $2$ (equivalently, every element is carried to its inverse by conjugation by an element of order at most $2$) is called strongly real; the symmetric groups are examples, and so are the dihedral groups.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Let $\sigma, \tau \in S_n$. Prove that the cyclic subgroups $\langle\sigma\rangle$ and $\langle\tau\rangle$ are conjugate in $S_n$ if and only if $\sigma$ and $\tau$ have the same cycle type.

<details>
<summary>Solution</summary>

For $g \in S_n$, conjugation by $g$ respects products ([[grp.cosets.conjugation-preserves-structure]]), so $g\sigma^k g^{-1} = (g\sigma g^{-1})^k$ for every $k$, and $g\langle\sigma\rangle g^{-1} = \langle g\sigma g^{-1}\rangle$.

*If the types agree.* By [[grp.permutations.conjugacy-is-cycle-type]] there is $g$ with $g\sigma g^{-1} = \tau$, and then $g\langle\sigma\rangle g^{-1} = \langle\tau\rangle$.

*If the subgroups are conjugate.* Suppose $g\langle\sigma\rangle g^{-1} = \langle\tau\rangle$. Then $\langle g\sigma g^{-1}\rangle = \langle\tau\rangle$, so $g\sigma g^{-1}$ is a generator of the cyclic group $\langle\tau\rangle$ of order $m = |\tau|$. The generators of a cyclic group of order $m$ generated by $\tau$ are the powers $\tau^k$ with $\gcd(k, m) = 1$ ([[grp.foundations.generators-of-cyclic]]). So $g\sigma g^{-1} = \tau^k$ with $\gcd(k, m) = 1$, and $\tau^k$ has the cycle type of $\tau$ by [[grp.permutations.conjugate-to-coprime-powers]]. Also $g\sigma g^{-1}$ has the cycle type of $\sigma$. So $\sigma$ and $\tau$ have the same cycle type. $\blacksquare$

The statement says in particular that all generators of one cyclic subgroup of $S_n$ have the same cycle type.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** Carrying a generator to a generator under conjugation is the step in counting the cyclic subgroups of order $4$ and $5$ in Exercise 14 ([[x.grp.permutations.conjugacy.14]]), and in identifying the Sylow subgroups of $S_p$ with the subgroups generated by $p$-cycles ([[grp.sylow.counting]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.20 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 20.** Let $1 \le k \le n$, let $c = (1\,2\,\dots\,k)$ in $S_n$ (for $k = 1$ this is $e$), and let $H = \langle c \rangle$.

(a) Find the order of the normaliser $N_{S_n}(H)$ as a function of $n$ and $k$. Treat $k = 1$ and $k = 2$ with care.
(b) How many subgroups of $S_7$ are conjugate to $\langle (1\,2\,3\,4\,5) \rangle$, and what is the order of its normaliser?

(The marked answers are the formula in (a) and the two numbers in (b). The solution also describes the elements of the normaliser.)

<details>
<summary>Solution</summary>

**Answer.** (a) $|N_{S_n}(H)| = \varphi(k)\cdot k\cdot (n-k)!$ for $2 \le k \le n$, where $\varphi(k)$ is the number of residues modulo $k$ coprime to $k$ ([[grp.foundations.units-mod-n]]); and $|N_{S_n}(H)| = n!$ for $k = 1$. For $k = 2$ the formula gives $2\,(n-2)!$, since $\varphi(2) = 1$. (b) $126$ conjugates; the normaliser has order $40$.

*The case $k = 1$.* Then $H = \lbrace e \rbrace$, and $g\lbrace e \rbrace g^{-1} = \lbrace e \rbrace$ for every $g$, so the normaliser is $S_n$, of order $n!$. The formula of the other cases would give $1 \cdot 1 \cdot (n-1)! = (n-1)!$, which is wrong for $n \ge 2$: it counts the centraliser of a $1$-cycle as if the point $1$ had to stay put, but a $1$-cycle is $e$ and constrains nothing.

*Which conjugates of $c$ lie in $H$, for $k \ge 2$.* Let $g \in S_n$. Conjugation by $g$ is a bijection of $S_n$ that respects products ([[grp.cosets.conjugation-preserves-structure]]), so $gHg^{-1} = \langle gcg^{-1} \rangle$, and $gHg^{-1}$ has the same order $k$ as $H$. Hence $gHg^{-1} = H$ exactly when $gcg^{-1} \in H$: if $gcg^{-1} \in H$ then $\langle gcg^{-1} \rangle \le H$, and two subgroups of the same finite order, one inside the other, are equal. Now $gcg^{-1}$ is a $k$-cycle, of order $k$ ([[grp.permutations.conjugation-relabels]], [[grp.permutations.power-of-a-cycle]]). An element of order $k$ in the cyclic group $H$ of order $k$ generates $H$, so it is $c^a$ with $\gcd(a, k) = 1$ ([[grp.foundations.generators-of-cyclic]]); conversely each such $c^a$ is a $k$-cycle with support $\lbrace 1, \dots, k \rbrace$ ([[grp.permutations.power-of-a-cycle]]). So

$$g \in N_{S_n}(H) \iff gcg^{-1} = c^a \text{ for some } a \text{ with } 1 \le a \le k,\ \gcd(a, k) = 1 .$$

*Counting, for $k \ge 2$.* For each of the $\varphi(k)$ values of $a$, the $k$-cycles $c$ and $c^a$ have the same cycle type, so some $g_a$ conjugates $c$ to $c^a$ ([[grp.permutations.conjugacy-is-cycle-type]]), and the set of all $g$ with $gcg^{-1} = c^a$ is the left coset $g_a\,C_{S_n}(c)$ (part 3 of the same theorem). By Exercise 11 ([[x.grp.permutations.conjugacy.11]]), or by [[grp.permutations.centraliser-of-permutation]] for the type $k, 1^{n-k}$, $|C_{S_n}(c)| = k\,(n-k)!$; this is where $k \ge 2$ is used, because only then is the type of $c$ the partition $k, 1^{n-k}$. Different values of $a$ give different elements $c^a$, so these cosets are disjoint, and $|N_{S_n}(H)| = \varphi(k)\cdot k\,(n-k)!$.

*What the elements are.* Each $g$ in the normaliser conjugates $c$ to a $k$-cycle with support $\lbrace 1, \dots, k \rbrace$; by the relabelling formula that support is $g(\lbrace 1, \dots, k \rbrace)$, so $g$ maps $\lbrace 1, \dots, k \rbrace$ onto itself and so permutes the other $n - k$ points among themselves. Name the point $i \le k$ by the residue $i$ modulo $k$ (so $k$ is $0$); then $c$ is $x \mapsto x + 1$. The equation $gc = c^a g$ says $g(x + 1) = g(x) + a$ for every residue $x$, so $g(x) = ax + b$ with $b = g(0)$. So the normaliser consists of the permutations that act on $\lbrace 1, \dots, k \rbrace$ as an affine map $x \mapsto ax + b$ modulo $k$ with $\gcd(a, k) = 1$, and on the other $n - k$ points in any way: $\varphi(k)$ choices of $a$, $k$ of $b$, $(n-k)!$ of the rest, which counts the normaliser again. For $k = 2$ the only $a$ is $1$, so the normaliser of $\langle (1\,2) \rangle$ is its centraliser, the permutations that map $\lbrace 1, 2 \rbrace$ onto itself.

*Checks.* For $k = n = 4$ the formula gives $2 \cdot 4 \cdot 1 = 8$, and for $k = n = 5$ it gives $4 \cdot 5 \cdot 1 = 20$, the orders found in Exercise 14.

(b) Here $n = 7$ and $k = 5$, so $|N_{S_7}(H)| = 4 \cdot 5 \cdot 2! = 40$, and the number of conjugates of $H$ is $[S_7 : N_{S_7}(H)] = 5040/40 = 126$ ([[grp.cosets.conjugates-of-subgroup-count]]). As a check, the conjugates of $H$ are the subgroups generated by $5$-cycles; there are $\binom{7}{5} \cdot 4! = 504$ five-cycles in $S_7$ ([[grp.permutations.count-by-cycle-type]]), and each such subgroup contains $\varphi(5) = 4$ of them, its generators, so there are $504/4 = 126$.

**Techniques.** [[tech.fibres-are-cosets]], [[tech.realise-inside-a-concrete-group]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The affine maps modulo $5$ are [[grp.zoo.f20]], the case $k = n = 5$; counting the subgroups generated by $p$-cycles as the index of a normaliser is how [[grp.sylow.counting]] treats the Sylow subgroups of $S_p$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.21 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 21.** An *involution* is an element of order exactly $2$. True or false? (The verdicts are marked; the reasons are in the solution.)

(a) For every $n \ge 4$, every element of $S_n$ is a product of two involutions of $S_n$.
(b) Every element of $S_3$ is a product of two involutions of $S_3$.
(c) For every $n \ge 4$, every element of $S_n$ is a product of two involutions of $S_n$ that commute with each other.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) Let $n \ge 4$ and $\sigma \in S_n$. Exercise 18 ([[x.grp.permutations.conjugacy.18]]) writes $\sigma = ts$ with $s^2 = t^2 = e$, where on each cycle $(a_0\,a_1\,\dots\,a_{k-1})$ of $\sigma$, indices modulo $k$, $s$ sends $a_i \mapsto a_{-i}$ and $t$ sends $a_i \mapsto a_{1-i}$. Such $s$ and $t$ are involutions unless they are $e$. On a cycle of length $k \ge 2$, $t$ moves $a_0$ to $a_1$; on a cycle of length $k \ge 3$, $s$ moves $a_1$ to $a_{k-1} \ne a_1$. So if $\sigma$ has a cycle of length at least $3$, both $s$ and $t$ are involutions and we are done. Otherwise every cycle of $\sigma$ has length $1$ or $2$, and there are three cases.

- $\sigma = e$. Then $\sigma = (1\,2)(1\,2)$, a product of two involutions.
- $\sigma = (a_1\,b_1)(a_2\,b_2)\cdots(a_r\,b_r)$, disjoint, with $r \ge 2$. Then $\sigma = \alpha\beta$ with $\alpha = (a_1\,b_1)$ and $\beta = (a_2\,b_2)\cdots(a_r\,b_r)$. Each is a non-empty product of disjoint transpositions, so it has order $\operatorname{lcm}(2, \dots, 2) = 2$ ([[grp.permutations.order-from-cycle-type]]).
- $\sigma = (a\,b)$, a single transposition. Since $n \ge 4$ there are two more points $c, d$. Then $\alpha = (a\,b)(c\,d)$ and $\beta = (c\,d)$ are involutions, and $\alpha\beta = (a\,b)(c\,d)(c\,d) = (a\,b)$, because disjoint transpositions commute ([[grp.permutations.disjoint-permutations-commute]]) and $(c\,d)^2 = e$.

So every element of $S_n$ is a product of two involutions when $n \ge 4$.

(b) The elements of $S_3$ are $e$, three transpositions and two $3$-cycles, of orders $1$, $2$ and $3$, so the involutions are the transpositions. A product of a transposition with itself is $e$. Two different transpositions of $\lbrace 1, 2, 3 \rbrace$ share exactly one point; write them $(a\,b)$ and $(a\,c)$. Then $(a\,b)(a\,c)$ sends $a \mapsto c$, $c \mapsto a \mapsto b$ and $b \mapsto a$, so it is the $3$-cycle $(a\,c\,b)$. So no transposition of $S_3$, for instance $(1\,2)$, is a product of two involutions. This is the step of (a) that needs $n \ge 4$: for a single transposition there is no second pair $c, d$. (The same failure happens in $S_2$, whose only involution is $(1\,2)$, with square $e$.)

(c) If $\alpha$ and $\beta$ commute and $\alpha^2 = \beta^2 = e$, then $(\alpha\beta)^2 = \alpha\beta\alpha\beta = \alpha^2\beta^2 = e$. So a product of two commuting involutions has order $1$ or $2$, and the $3$-cycle $(1\,2\,3)$, of order $3$, is not one, in any $S_n$ with $n \ge 3$. The factors in (a) need not commute.

**Techniques.** None from the registry. Part (a) repairs the factorisation of Exercise 18 in the cases where one factor is $e$; parts (b) and (c) give witnesses.

**Where else.** The factorisation into two reflections is the structure of the dihedral group [[grp.zoo.dn]]; Exercise 18 ([[x.grp.permutations.conjugacy.18]]) is the version that allows a factor to be $e$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.conjugacy.22 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 22.** How many elements of the symmetric group named are conjugate to the given permutation (the permutation itself included)?

(a) The permutation of $\lbrace 1, \dots, 8 \rbrace$ with one-line notation $6\,4\,3\,2\,8\,1\,7\,5$, in $S_8$.
(b) The permutation of $\lbrace 1, \dots, 8 \rbrace$ with one-line notation $5\,6\,1\,7\,8\,4\,2\,3$, in $S_8$.
(c) $(1\,5\,9\,2)(3\,7\,4)(6\,8)$ in $S_9$.

<details>
<summary>Solution</summary>

**Answer.** (a) $420$. (b) $1260$. (c) $15120$.

By [[grp.permutations.conjugacy-is-cycle-type]] the conjugates are the permutations of the same cycle type, and by [[grp.permutations.count-by-cycle-type]] there are $n!/\prod_i i^{m_i} m_i!$ of them, where $m_i$ is the number of cycles of length $i$, fixed points included.

(a) The permutation sends $1 \mapsto 6 \mapsto 1$, $2 \mapsto 4 \mapsto 2$, $5 \mapsto 8 \mapsto 5$, and fixes $3$ and $7$: it is $(1\,6)(2\,4)(5\,8)$, of type $2, 2, 2, 1, 1$ (the cycles are also found in [[x.grp.permutations.cycles.23]]). So $m_2 = 3$, $m_1 = 2$, and the number is $40320/(2^3 \cdot 3! \cdot 1^2 \cdot 2!) = 40320/96 = 420$.

(b) It sends $1 \mapsto 5 \mapsto 8 \mapsto 3 \mapsto 1$ and $2 \mapsto 6 \mapsto 4 \mapsto 7 \mapsto 2$: it is $(1\,5\,8\,3)(2\,6\,4\,7)$, of type $4, 4$. So $m_4 = 2$ and the number is $40320/(4^2 \cdot 2!) = 40320/32 = 1260$.

(c) The type is $4, 3, 2$, with every point in a cycle and the lengths distinct, so by [[grp.permutations.centraliser-distinct-cycle-lengths]] the number is $9!/(4 \cdot 3 \cdot 2) = 362880/24 = 15120$.

**Techniques.** None from the registry. Each part reads off the cycle type and applies the count of permutations of a given type.

**Where else.** The same count gives the class sizes of $S_5$ in Exercise 4 ([[x.grp.permutations.conjugacy.04]]) and the counts of [[x.grp.permutations.order-and-cycle-type.03]].

</details>

## Techniques in this lesson

**[[tech.conjugate-by-relabelling]]: compute a conjugate by renaming the entries; conjugate one permutation into another by aligning cycles.** This is the move of the lesson. Used in the pair, in the proofs of [[grp.permutations.conjugacy-is-cycle-type]] and of the centraliser formula (Proof A), in the example of all conjugators, and in Exercises 1, 2, 3, 6, 8, 10, 11 and 14. Where else: [[grp.permutations.generators-of-sn]], [[grp.permutations.an-simple]], [[grp.permutations.class-splitting-in-an]], [[grp.permutations.aut-of-sn]].

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** The conjugators from $\tau$ to $\rho$ form a left coset of $C_{S_n}(\tau)$ (part 3 of the conjugacy criterion); this gives Proof B of the centraliser formula, and is used in Exercises 3, 6(d) and 20. Where else: [[grp.actions.transporter-is-coset]], [[grp.homs.first-isomorphism]], [[grp.permutations.splitting-by-centraliser]].

**[[tech.count-by-successive-choices]]: build the object a piece at a time and multiply the options.** Proof A of the centraliser formula chooses first how the cycles are shuffled and then how far each is rotated. Where else: [[grp.permutations.order-of-sn.proof-choose-images-one-at-a-time]], [[grp.permutations.count-by-cycle-type.proof-choose-the-cycles-in-turn]], [[grp.linear.order-of-gl]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion, and let the count do the rest.** Proof B of the long-cycle theorem ($\langle\alpha\rangle \le C_{S_n}(\alpha)$, both of order $n$) and Exercise 16. Where else: [[grp.permutations.s4-modulo-v4]], [[grp.cosets.product-formula]].

**[[tech.count-two-ways]]: count one set in two ways.** Proof B of the centraliser formula counts the class of $\tau$ by its cycle type and as an index; Exercise 13 counts commuting pairs by their first entry and by class. Where else: [[grp.actions.orbit-counting]], [[grp.cosets.commuting-probability]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes whose total size divides the order.** Exercise 15. Where else: [[grp.permutations.normal-subgroups-of-s4]], [[grp.permutations.a5-simple]].

**[[tech.act-by-conjugation-on-subgroups]]: the number of conjugates of a subgroup is the index of its normaliser.** Exercises 14 and 20. Where else: [[grp.sylow.counting]], [[grp.permutations.classes-of-a5]].

**[[tech.transport-structure-along-an-isomorphism]]: conjugation carries a statement across.** Exercise 19, where conjugation carries a generator of one cyclic subgroup to a generator of its conjugate. Where else: [[grp.permutations.sym-depends-only-on-cardinality]], [[grp.cosets.centraliser-of-conjugate]].

**[[tech.realise-inside-a-concrete-group]]: model a cycle as $x \mapsto x + 1$ modulo $k$.** Exercise 18, where the model shows each cycle to be a product of two reflections, and Exercise 20, where it shows the normaliser of a $k$-cycle to act as the affine maps modulo $k$. Where else: [[grp.permutations.power-of-a-cycle]], [[grp.zoo.f20]].

**[[tech.tabulate-and-guess]]: tabulate small cases and conjecture.** Exercise 17. Where else: [[grp.permutations.involution-recurrence]], [[grp.permutations.landau-function]].

Exercises 4, 5, 7, 9, 12, 21 and 22 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What this lesson uses.** Conjugates, conjugacy classes, centralisers and the centre from [[grp.cosets.conjugate]], [[grp.cosets.centraliser]] and [[grp.cosets.centre]]; the fact that a class has $[G : C_G(x)]$ elements ([[grp.cosets.class-size-is-index]]); and from the earlier lessons of this cluster the disjoint cycle decomposition ([[grp.permutations.cycle-decomposition]]), the cycle type and the count of permutations of each type ([[grp.permutations.count-by-cycle-type]]), and the powers of a cycle ([[grp.permutations.power-of-a-cycle]]); Lagrange's theorem ([[grp.cosets.lagrange]]) in the counting proofs; and, for Exercises 12, 14, 15, 19 and 20, normalisers and the number of conjugates of a subgroup ([[grp.cosets.normaliser]], [[grp.cosets.conjugates-of-subgroup-count]]), normal subgroups ([[grp.cosets.normal-subgroup]]), the order of a power ([[grp.foundations.order-of-power]]), the generators of a cyclic group ([[grp.foundations.generators-of-cyclic]]) and Euler's $\varphi$ ([[grp.foundations.units-mod-n]]). The sign, from the later [[lesson.grp.permutations.sign]], is used by part 3 of [[grp.permutations.centraliser-distinct-cycle-lengths]] and its proof, which the front matter lists among the assumptions, and by Exercise 7, whose preamble states the parity facts it needs (every permutation is even or odd and not both, a transposition is odd, a $3$-cycle is even, and how parities multiply). No other statement, proof or solution of the lesson uses it; [[lesson.grp.permutations.sign]] in turn does not use part 3 of the corollary.
- **What it is the same idea as.** The relabelling formula is the special case $X = Y$ of [[grp.permutations.sym-depends-only-on-cardinality]]: a bijection of the underlying set renames the points and so carries each permutation to one of the same shape. The conjugacy criterion has the same form as the classification of square matrices up to similarity by a canonical form ([[tech.classify-matrices-by-canonical-form]]): an invariant that is preserved by conjugation and, conversely, decides it.
- **Equivalent pairs.** The centraliser formula and the count by cycle type each follow from the other, given the criterion and $|\text{class}| \cdot |C| = n!$. Proof A of the centraliser formula is independent of the count, so it proves the count again.
- **What uses it.** The conjugacy classes of $A_n$ ([[grp.permutations.class-splitting-in-an]], which needs the structure $R W$ of the centraliser and part 3 of the corollary on distinct lengths), the normal subgroups of $S_4$ and the simplicity of $A_5$ (through [[grp.permutations.normal-iff-union-of-classes]]), the generation of $S_n$ by conjugating one transposition ([[grp.permutations.generators-of-sn]]), and the automorphisms of $S_n$ ([[grp.permutations.aut-of-sn]], which needs the trivial centre to see $S_n$ inside its own automorphism group, and the class sizes to see that transpositions go to transpositions).
- **What it contrasts with.** In $S_n$ the cycle type decides conjugacy; in a subgroup it does not ([[grp.permutations.false-same-type-conjugate-in-a-subgroup]]), and in $A_n$, for $n \ge 2$, it fails exactly for the types with distinct odd parts. Equal order or equal class size does not decide conjugacy either ([[grp.permutations.false-same-order-conjugate]], [[grp.permutations.eg-conjugacy-equal-class-sizes-in-s6]]).
- No connection outside group theory was looked for, beyond the remark on matrices.

## Check record

**Written.** By one agent on 4 December 2026, from the blueprint entry for this lesson. Exercises 20, 21 and 22 were added on 5 December 2026, after the first attack, to cover the normaliser of the subgroup generated by a $k$-cycle for general $k \le n$, the factorisation into two elements of order exactly $2$ with its condition $n \ge 4$, and three counts of conjugates.

**Script.** `checks/conjugacy.py` composes right to left, and checks that convention at the start against a product worked by hand. It asserts every concrete claim of the units marked `script`: the pair (the two tables and both conjugates); the six examples (the classes of $S_4$, the six conjugators and their alignments, the three centralisers with their $R$ and $W$, the centraliser of $(1\,2\,3)(4\,5\,6\,7)$ and the powers $s^4$, $s^9$, the two classes of size $15$ in $S_6$); the witnesses of the seven false statements; and the answers to Exercises 1 to 7, 12 to 17 and 20 to 22, including the ten conjugators of Exercise 3, the table of Exercise 4, the conjugacy claims inside $D$, $V$ and $A_4$ of Exercise 6, the commuting proportions of Exercise 13 by direct count, the two normalisers of Exercise 14, the smallest $n$ of Exercise 16 together with the criterion for $n \le 7$, the table and the competing centraliser orders of Exercise 17, the orders $40$ and the count $126$ of Exercise 20(b), the witnesses of Exercise 21(b) and (c), and the three counts of Exercise 22 (the two in $S_8$ also by brute force over $S_8$).

It also checks, for small $n$ only, instances of general statements, which do not earn the mark `script`: the relabelling formula and the conjugacy criterion for every pair of elements of $S_n$ with $n \le 6$; the number of classes, the centraliser formula and the centre for $n \le 6$; the factorisation $C = R W$ for every element of $S_6$; the corollary on distinct lengths, with its part 3, for $n \le 7$; the long-cycle theorem for $n \le 7$; the inequality of Proof B on the centre for $n \le 7$, with the strict bound for $3 \le n \le 7$ and the equality for $(1\,2)$ in $S_2$; coprime powers for $n \le 6$; the three cases of Exercise 10 on every element of $S_n$ for $3 \le n \le 6$; the case $(1\,2\,3\,4)$ in $S_6$ of Exercise 11; the table of Exercise 17 for $3 \le n \le 12$; the two involutions of Exercise 18 for every element of $S_n$ with $n \le 6$; Exercise 19 for $n \le 5$; the formula and the description of the normaliser in Exercise 20(a) for every $1 \le k \le n \le 6$; and the construction of Exercise 21(a), with both factors of order exactly $2$, on every element of $S_n$ for $4 \le n \le 7$. After round 2 it also asserts: that $A_3$ is abelian and its two $3$-cycles are not conjugate in it, while $A_4$ is not abelian (Exercise 6, Where else); the lower bound $n!/\prod_i (i m_i)!$ on class sizes for $n \le 8$, its value $\binom{n}{2}$ for a transposition, and that $S_1$ and $S_2$ are abelian (Proof B on the centre and its comparison); $A_1 = S_1$ (the remark after the corollary); for $2 \le n \le 6$, that an even $\sigma$ with $C_{S_n}(\sigma) = \langle\sigma\rangle$ commutes with no odd permutation and its class splits into two classes of $A_n$ (Exercise 16, Where else); the full lists of class sizes for $n = 3, 6, 7$ against a count over the whole group (Exercise 17(a)); and, for Exercise 18's Where else, the equivalence of the two descriptions of a strongly real element on every element of $S_n$ with $n \le 5$, and that every element of the dihedral group $\langle (1\,2\,\dots\,n), i \mapsto n + 1 - i \rangle$ is a product of two elements of order at most $2$ for $3 \le n \le 7$. The theorems, the proofs and Exercises 8 to 11, 18 and 19 are not marked `script`.

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson, re-derived the proofs and solutions, and recomputed every concrete claim with its own script, composing right to left; it found every computation correct, including the flawed step of Exercise 7 and the order of the lines of Exercise 8. It raised the twelve objections below: 1 *error*, 3 *gap*, 3 *unclear*, 5 *nit*. Every unit was examined. Units unchanged, or changed only as the objections asked, are marked `attacked`. Proof A of the centraliser formula ([[grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments]]) was marked `none`: the fix of objection 2 added a step of new reasoning (on the fixed points of $\sigma\tau\sigma^{-1}$) that round 1 did not see. Exercises 20, 21 and 22, added after round 1, were marked `script` and had not been attacked. (Round 2 then examined all four; see below.) The front matter, the Techniques section and the Connections section are not units; objections on them were fixed in place.

1. *error*, the paragraph comparing the proofs on the centre (in [[grp.permutations.centre-of-sn.proof-classes-of-size-one]]). "The centraliser of any $\sigma \ne e$ has order strictly less than $n!$" is false for $n = 2$, where the centraliser of $(1\,2)$ is $S_2$. Fixed: the sentence now says "for $n \ge 3$" and names the exception; the script asserts both.
2. *gap*, [[grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments]] and part 2 of [[grp.permutations.centraliser-of-permutation]]. As permutations all $1$-cycles are $e$, so "equal cycles are rotations" and "distinct cycles have disjoint supports" fail for $k = 1$, and the proof did not determine $\pi$ on the fixed points. Fixed: part 2 of the theorem and the proof now say that a $1$-cycle $(a)$ is a written symbol recording the fixed point $a$, one per fixed point, with entry set $\lbrace a \rbrace$, and that uniqueness is that of the written decomposition with this convention, as in [[grp.permutations.cycle-decomposition]]; the proof adds that the fixed points of $\sigma\tau\sigma^{-1}$ are the images under $\sigma$ of those of $\tau$, so the relabelled written cycles are exactly the written cycles of $\sigma\tau\sigma^{-1}$.
3. *gap*, [[x.grp.permutations.conjugacy.07]] and the Connections bullet "What this lesson uses". Step 6 and the witness need "a transposition is odd" and "a $3$-cycle is even", which the preamble did not state, and the Connections bullet said that only part 3 of the corollary uses the sign. Fixed: the preamble now states both facts with the rules for multiplying parities; the solution cites [[grp.permutations.sign]] and [[grp.permutations.sign-of-a-cycle]] only as the place where they are proved; the Connections bullet names both users of the sign. Part 3 of [[grp.permutations.centraliser-distinct-cycle-lengths]] is not an exercise, so [[grp.permutations.sign]], [[grp.permutations.even-and-odd]] and [[grp.permutations.sign-of-a-cycle]] are now in `assumes`, each marked as a forward reference with its reason; its proof no longer cites [[grp.permutations.cycle-as-transpositions]] (lesson 04) or [[grp.permutations.alternating-group]] (lesson 06), and $A_n$ is defined in the statement as the set of even permutations. The sign lesson cites [[grp.permutations.conjugation-relabels]] and [[grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off]] but not part 3 of the corollary, so there is no loop.
4. *gap*, Exercises 12, 14, 15 and 19 ([[x.grp.permutations.conjugacy.12]], [[x.grp.permutations.conjugacy.14]], [[x.grp.permutations.conjugacy.15]], [[x.grp.permutations.conjugacy.19]]). They used results neither assumed nor proved here, and the reason given for [[grp.permutations.order-from-cycle-type]] said that Exercise 12 compares the order with the centraliser, which it does not. Fixed: `assumes` now lists [[grp.foundations.order-of-power]] (Exercise 12(b)), [[grp.cosets.normaliser]] and [[grp.cosets.conjugates-of-subgroup-count]] (Exercise 14, and the new Exercise 20), [[grp.cosets.normal-subgroup]] (Exercise 15) and [[grp.foundations.generators-of-cyclic]] (Exercise 19, and Exercise 20), and also [[grp.foundations.units-mod-n]] for Euler's $\varphi$ in Exercise 20; each id was checked to be in the blueprint. The reason for [[grp.permutations.order-from-cycle-type]] now names Exercises 4, 16 and 21 and what each uses.
5. *nit*, the `Uses` lists of four proofs. Fixed: [[grp.cosets.lagrange]] added to [[grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle]] (its part 3 no longer cites [[grp.permutations.alternating-group]]: see objection 3); [[grp.permutations.cycle-decomposition]] added to [[grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off]] and to [[grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type]]; for "an $n$-cycle has order $n$" in [[grp.permutations.centraliser-of-n-cycle.proof-count-the-n-cycles]], [[grp.permutations.power-of-a-cycle]] is added, whose part 1 states exactly that (it is already assumed).
6. *unclear*, the remark after [[grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type]] and [[x.grp.permutations.conjugacy.18]]. The remark said Exercise 18 shows the conjugator "can be chosen of order at most $2$", though the reversal $a_i \mapsto a_{k+1-i}$ already has that order; Exercise 18 called its $s$ "the explicit conjugator described after the proof", which it is not. Fixed: the remark says the reversal is its own inverse and that Exercise 18 finds another conjugator of the same kind; Exercise 18 says $s$ is a reversal of the same kind but a different reflection of each cycle, with the instance $(1\,4)(2\,3)$ against $(2\,4)$ for $(1\,2\,3\,4)$, which the script asserts.
7. *unclear*, the exercises marked `marking=rule` that ask for more than a fixed rule can mark: Exercises 5, 7, 12 and 16. Fixed for Exercises 5 and 16: each statement now says what is marked (the four orders; the number $n$ and the element), and that the description or the criterion is in the solution. Answered for Exercises 7 and 12: section 5 of the format defines `find-flaw` as rule-marked on the step and the reason, and `true-false` as rule-marked on the verdict with the reason in the solution, which is what these two ask. The new Exercises 20 and 21 say what is marked in the same way.
8. *unclear*, [[x.grp.permutations.conjugacy.16]]. "The number $1$ is coprime to every number, so at most one fixed point is allowed" did not follow, since $\gcd(1, 1) = 1$. Fixed: distinctness of the lengths allows at most one fixed point, and coprimality puts no restriction on it.
9. *unclear*, [[x.grp.permutations.conjugacy.17]], part (c). The exceptions $n = 3, 4, 6$ lay outside the stated range $n \ge 7$, and $n = 5$ was left out. Fixed: "for $n = 5$ and for every $n \ge 7$", with $n = 3$ and $n = 4$ (another type is smallest) and $n = 6$ (a tie) stated apart. The nit that parts (a) and (b) named the technique [[tech.tabulate-and-guess]] is also fixed: they now ask for the class sizes and for the largest class, without the words "tabulate" and "conjecture".
10. *nit*, [[grp.permutations.centraliser-of-n-cycle.proof-follow-one-point-round-the-cycle]], part 1. "Since $\alpha$ moves every point" was the wrong reason, and false for $n = 1$. Fixed: "since $a_1, \dots, a_n$ are all the points".
11. *nit*, [[x.grp.permutations.conjugacy.06]], "Where else". It said that part (e) shows the class of $V$ does not split and that this is why $V$ is normal in $A_4$. Fixed: $V$ is normal in $S_4$ (Exercise 15(a)), hence in $A_4$, and part (e) is one instance of its class not splitting.
12. *nit*, three smaller points. (a) The solution of Exercise 7 said "this was computed" without saying where; fixed: it names Exercise 6(d). (b) The Techniques section listed Proof A of the centre under [[tech.conjugate-by-relabelling]], but that proof evaluates at one point and relabels nothing; fixed: removed from the list. (c) The comparison after Proof B of the centraliser formula said Proof A extends to "any set with finitely many cycles"; fixed: to any set all of whose cycles are finite, the count needing finitely many cycles as well.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the units changed or added after round 1 and the units of the round-1 error and gap objections: [[grp.permutations.centraliser-of-permutation]]; Proof A ([[grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments]]) and Proof B ([[grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size]], with the comparison); [[grp.permutations.centraliser-distinct-cycle-lengths]] and its proof [[grp.permutations.centraliser-distinct-cycle-lengths.proof-no-cycles-to-shuffle]]; both proofs of the long-cycle theorem, with the comparison; Proof B on the centre ([[grp.permutations.centre-of-sn.proof-classes-of-size-one]], with the comparison); [[grp.permutations.conjugacy-is-cycle-type.proof-align-and-read-off]]; [[grp.permutations.conjugate-to-coprime-powers.proof-same-cycle-type]], with the remark after it; Exercises 5, 6, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21 and 22; the front matter `assumes` reasons; and the Connections section. Its own script, composing right to left, recomputed the answers of Exercises 5, 6, 12(d), 16, 17, 20, 21 and 22 and the conjugator of Exercise 14(b), and the criteria of Exercises 12(c) and 16 for small $n$; it re-derived both proofs of the centraliser formula, the corollary, both long-cycle proofs, Proof B on the centre, the conjugacy criterion and coprime powers, and found no hole in them. It raised the thirteen objections below, numbered 13 to 25 (the attacker's number in brackets): 2 *error*, 4 *unclear*, 7 *nit*. Each was re-derived before it was accepted; all are fixed and none is open. Every unit examined in round 1 or round 2 is now marked `attacked` (with `script` where the script asserts its concrete claims); every change below is a direct fix of an objection on that unit, so no mark was lowered. No unit is disputed.

13. (1) *error*, [[x.grp.permutations.conjugacy.06]], Where else. "Part (d) is the smallest instance of a class of $S_n$ that splits in $A_n$" is false: in $A_3$, which is abelian, the two $3$-cycles are already not conjugate. **Fixed:** part (d) is the smallest instance with $A_n$ non-abelian, and the smallest of all is in $A_3$, with a pointer to [[grp.permutations.false-same-type-conjugate-in-an]], whose planned witness is that pair. The script asserts both.
14. (2) *unclear*, [[grp.permutations.centre-of-sn.proof-classes-of-size-one]], the comparison. The "more" claimed for Proof B (for $n \ge 3$ the centraliser of $\sigma \ne e$ has order less than $n!$) was the theorem restated. **Fixed:** the gain is now the quantitative bound the proof gives, $|C_{S_n}(\sigma)| \le \prod_i (i m_i)!$, so the class of $\sigma$ has at least $n!/\prod_i (i m_i)!$ elements, which for a transposition is $\binom{n}{2}$, the exact size. The attacker's longer suggestion, that equality holds for every type with at most one $i$-cycle for each $i \ge 3$, was not used: it is false (for a $3$-cycle in $S_3$ the bound is $1$ and the class has $2$ elements); the script asserts, for $n \le 8$, that equality holds only for $e$ and the transpositions, and the text claims only the transposition case.
15. (3) *nit*, [[grp.permutations.centre-of-sn.proof-classes-of-size-one]]. The proof never concluded the clause $Z(S_n) = S_n$ for $n \le 2$. **Fixed:** a closing sentence draws it from the equality case.
16. (4) *unclear*, [[grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size]], the comparison. "Finitely many cycles as well" brought the reader back to a finite set, and for infinitely many cycles the factorisation $R W$ fails with $R$ the subgroup generated by the cycles, which holds only products of finitely many rotations. **Fixed:** only the description $(\ast)$ is said to generalise; $R W$ needs $R$ to be all products of rotations, and the count needs a finite set. This supersedes the wording of round-1 objection 12(c).
17. (5) *nit*, [[grp.permutations.centraliser-of-permutation.proof-count-the-self-alignments]]. The Uses line omitted [[grp.cosets.centraliser]], and uniqueness of $u w$ was asserted without showing that an arbitrary $u' w_{\pi'}$ is the element given by $(\ast)$ with $\pi = \pi'$. **Fixed:** [[grp.cosets.centraliser]] is in Uses, and the proof now computes $u' w_{\pi'}(a_{j,t}) = a_{\pi'(j),\, t + f_{\pi'(j)}}$ and reads off uniqueness. The factorisation is checked for every element of $S_6$.
18. (6) *error*, [[x.grp.permutations.conjugacy.18]], Where else. "Every element is a product of two involutions", with involution of order exactly $2$ as Exercise 21 defines it, fails in $S_2$ and $S_3$, so "the symmetric groups are the first examples" was false. **Fixed:** "two elements of order at most $2$, equivalently conjugate to its inverse by such an element"; "the first examples" is replaced by "the symmetric groups are examples, and so are the dihedral groups". The script asserts the equivalence on every element of $S_n$, $n \le 5$, and the property for the dihedral groups of degree $3$ to $7$.
19. (7) *unclear*, [[x.grp.permutations.conjugacy.17]], part (a). It asked for the class sizes but the solution gave only the extremes. **Fixed:** the solution gives the full lists for $n = 3$, $6$ and $7$ ($11$ and $15$ classes for the last two) and points to the example of $S_4$ and Exercise 4 for $n = 4, 5$; the script checks the lists against a count over the whole group.
20. (8) *nit*, [[x.grp.permutations.conjugacy.17]], part (c). "The nearest competitors" is wrong for some $n$: at $n = 8$ the type $2, 2, 2, 2$ has centraliser $384 > 360$, and at $n = 6$ the type $3, 3$ ties $3, 1^3$. **Fixed:** "Among the competitors are"; the inequalities stated for the two types were correct and stay.
21. (9) *nit*, [[x.grp.permutations.conjugacy.07]]. Step 2 and the witness use that every permutation is even or odd and not both, which the preamble did not state (what remained of round-1 objection 3). **Fixed:** the preamble states it; the solution says step 2 uses it and the witness says "odd, hence not even"; the Connections bullet repeats the preamble's list.
22. (10) *unclear*, [[x.grp.permutations.conjugacy.16]], Where else. "Elements whose centraliser is as small as possible decide class splitting" misdescribed splitting, which depends on whether $C_{S_n}(\sigma) \le A_n$. **Fixed:** "For $n \ge 2$, when $C_{S_n}(\sigma) = \langle\sigma\rangle$ and $\sigma$ is even, the centraliser lies in $A_n$, so its class splits", citing the planned [[grp.permutations.splitting-by-centraliser]]. The clause $n \ge 2$ is added because for $n = 1$ there is no odd permutation and nothing splits. The script asserts the statement for $2 \le n \le 6$.
23. (11) *nit*, the remark after [[grp.permutations.centraliser-distinct-cycle-lengths]] and the Connections bullet "What it contrasts with". The type $1$ of $S_1$ has distinct odd parts, but $A_1 = S_1$. **Fixed:** both say "for $n \ge 2$", the remark names the case $n = 1$, and the same clause is added to the reason of the front-matter connection to [[grp.permutations.class-splitting-in-an]], which had the same gap.
24. (12) *nit*, the front matter `assumes` reasons. The reason for [[grp.permutations.count-by-cycle-type]] named Proof B on the centre, which does not use the count, and left out Exercises 20(b) and 22; several reasons omitted users. **Fixed:** that reason now names Proof B of the centraliser formula, the counting proof for an $n$-cycle and Exercises 20(b) and 22; the reasons for [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]], [[grp.permutations.power-of-a-cycle]], [[grp.cosets.class-of-central-element]], [[grp.permutations.disjoint-permutations-commute]] and [[grp.permutations.cycle-decomposition]] now list the users the attacker found. Lesson 02 was read for [[grp.permutations.power-of-a-cycle]]: its part 2 states the general case ($c^m$ is $\gcd(k, m)$ cycles of length $k/\gcd(k, m)$), which is what Exercise 12(c) uses, and the reason now says so.
25. (13) *nit*, Connections, "What this lesson uses". It did not mention the entries added to `assumes` after round 1. **Fixed:** it now names Lagrange's theorem for the counting proofs and, for Exercises 12, 14, 15, 19 and 20, the normaliser, the number of conjugates of a subgroup, normal subgroups, the order of a power, the generators of a cyclic group and Euler's $\varphi$.

**Round-1 objections judged in round 2.** Round 2 judged all four round-1 error and gap objections resolved (1, 2, 3, 4), with two residues: of objection 1, that the corrected sentence claimed nothing beyond the theorem (objection 14 above), and of objection 3, the even/odd dichotomy in Exercise 7 (objection 21 above). Both are fixed. No round-1 objection is open.

**Circularity of Proof B and of the `equivalent-to` connection.** The attacker could not check from this file whether the proofs of [[grp.permutations.count-by-cycle-type]] use the centraliser formula. They were read in lesson 02: [[grp.permutations.count-by-cycle-type.proof-fill-a-template-and-divide]] uses [[grp.permutations.cycle-decomposition]] and [[grp.permutations.order-of-sn]], and [[grp.permutations.count-by-cycle-type.proof-choose-the-cycles-in-turn]] uses [[grp.permutations.cycle-decomposition]]; neither uses the centraliser or the conjugacy criterion. The centraliser appears there only in the paragraph comparing the two proofs, as a remark pointing forward. So Proof B of the centraliser formula is not circular, and the `equivalent-to` connection, which says that each formula gives the other, stands; no change was needed.
