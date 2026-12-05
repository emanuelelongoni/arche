---
id: lesson.grp.extensions.central-extensions
title: Central extensions
cluster: grp.extensions
state: draft
assumes:
  - id: grp.extensions.extension
    reason: Every statement is about an extension (G, ι, π) of A by Q, and items 5 of the commutator pairing and 3 of the theorem on C_2 by V_4 are about equivalence of extensions as defined there.
  - id: grp.extensions.outer-action
    reason: The definition of a central extension identifies centrality with the triviality of the action of an extension with abelian kernel (item 4 there), and uses that equivalent extensions have the same action (item 5).
  - id: grp.extensions.equivalence-is-isomorphism
    reason: Proof A of split-central-is-direct turns an equivalence from E to the direct-product extension round, to get a homomorphic section of E.
  - id: grp.extensions.section
    reason: Both proofs of the commutator pairing and both proofs of the theorem on C_2 by V_4 choose normalised sections, and several proofs write every element of G as ι(a)s(x).
  - id: grp.extensions.split-iff-complement
    reason: Both proofs of split-central-is-direct pass between homomorphic sections and complements by it.
  - id: grp.extensions.retraction-gives-direct-product
    reason: Proof A of split-central-is-direct turns a normal complement into an equivalence with the direct-product extension, by the step from (c) to (b) there.
  - id: grp.extensions.two-cocycle
    reason: The cocycle identity, the coboundary dc and H^2(Q, A) are used with the notation fixed there; this lesson specialises them to the trivial action.
  - id: grp.extensions.factor-set
    reason: The definition of a central extension uses its bijection from classes to H^2; Proof B of the commutator pairing uses f_{s'} = f_s + dc (item 2); Proof A of the theorem on C_2 by V_4 uses that extensions with equal factor sets are equivalent (item 4).
  - id: grp.extensions.group-from-cocycle
    reason: Item 5 of the commutator pairing realises every cocycle as a factor set; both proofs of the theorem on C_2 by V_4 build the extension of a bilinear cocycle.
  - id: grp.extensions.split-iff-class-zero
    reason: Item (c) of split-central-is-direct and item 4 of the theorem on cyclic quotients.
  - id: grp.extensions.h2-of-cyclic
    reason: Item 1 of the theorem on cyclic quotients is that theorem for the trivial action, where A^Q = A and N(a) = na.
  - id: grp.solvable.commutator
    reason: The convention [a, b] = a b a^{-1} b^{-1}, used throughout.
  - id: grp.solvable.commutator-identities
    reason: Proof A of the commutator pairing uses the product rules and the inverse rule; the computation of (gh)^2 uses the exchange rule ab = [a, b] ba.
  - id: grp.solvable.central-commutator-powers
    reason: The solution of Exercise 15 computes the factor set of a section u_1^i u_2^j with [u_2^j, u_1^i] = [u_2, u_1]^{ij}.
  - id: grp.solvable.power-of-product-with-central-commutator
    reason: The solution of Exercise 15 shows that p-th powers of lifts are additive for odd p.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The remark after the proof of the theorem on cyclic quotients, the false statement on abelian quotients, and the solutions of Exercises 11 and 12.
  - id: grp.classification.order-up-to-7
    reason: The least-order claims of the false statements run through the groups of order at most 7.
  - id: grp.classification.order-8
    reason: Both proofs of the theorem on C_2 by V_4 name the middle groups from the list of groups of order 8.
  - id: grp.zoo.q8
    reason: The pair, the false statements and Exercise 11 compute in Q_8 with i^2 = j^2 = k^2 = -1, ij = k, ji = -k.
  - id: grp.zoo.d4
    reason: The examples, the false statements and Exercise 4 compute in D_4 with r = (1 2 3 4) and s = (2 4).
  - id: grp.pgroups.centre-nontrivial
    reason: The example on groups over their centres and the solution of Exercise 12 use that a non-trivial finite p-group has a non-trivial centre.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 12 uses that a group of order p^2 is abelian, hence C_{p^2} or C_p × C_p.
  - id: grp.pgroups.order-p-cubed
    reason: The solution of Exercise 15 names the four groups of order p^3 that occur.
  - id: grp.products.crt
    reason: The solutions of Exercises 5 and 6 use that C_m × C_n is cyclic when m and n are coprime.
  - id: grp.linear.order-of-gl
    reason: The solution of Exercise 6 finds |SL_2(F_3)| = 24 from |GL_2(F_3)| = 48.
techniques: [tech.compute-with-central-commutators, tech.expand-a-commutator-of-products, tech.choose-a-section-and-measure-its-failure, tech.do-linear-algebra-over-fp, tech.translate-into-commutator-language, tech.rule-out-a-complement-by-element-orders, tech.rule-out-cyclic-central-quotient, tech.recognise-a-product-from-inside, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.diagonalise-the-relation-matrix, tech.act-on-lines, tech.build-a-semidirect-product, tech.check-on-generators]
connections:
  - from: grp.extensions.central-extension
    rel: specialises
    to: grp.extensions.factor-set
    reason: The central extensions of A by Q are the extensions with abelian kernel whose action is trivial, so their classes are H^2(Q, A) for the trivial action.
  - from: grp.extensions.central-extensions-of-cyclic
    rel: specialises
    to: grp.extensions.h2-of-cyclic
    reason: For the trivial action A^Q = A and the norm is multiplication by n, so A^Q / N(A) becomes A/nA.
  - from: grp.extensions.central-extensions-of-cyclic
    rel: generalises
    to: grp.cosets.quotient-by-centre-cyclic
    reason: Item 2 says that G is abelian when G/K is cyclic for some central K; the theorem there is the case K = Z(G).
  - from: grp.extensions.split-central-is-direct
    rel: uses
    to: grp.extensions.retraction-gives-direct-product
    reason: Proof A shows that a complement of a central kernel is normal and then applies the step from a normal complement to the direct-product extension.
  - from: grp.extensions.commutator-pairing
    rel: generalises
    to: grp.pgroups.class-two-commutator-pairing
    reason: When G' lies in Z(G), G is a central extension of Z(G) by the abelian group G/Z(G), and the pairing there is c_E for this extension.
  - from: grp.extensions.commutator-pairing
    rel: generalises
    to: grp.nilpotent.class-two-commutator-pairing
    reason: The same specialisation, A = Z(G); that statement adds that the pairing on G/Z(G) has trivial radical, which holds because A is the whole centre.
  - from: grp.extensions.central-extensions-of-c2-by-v4
    rel: uses
    to: grp.extensions.commutator-pairing
    reason: The square of a lift is a quadratic form whose polar form is the commutator pairing, and the middle group is abelian exactly when that pairing is zero.
  - from: grp.extensions.false-pairing-determines-class
    rel: contrasts-with
    to: grp.extensions.central-extensions-of-c2-by-v4
    reason: The pairing does not determine the class, but the squares of lifts do when the kernel is C_2 and the quotient V_4.
  - from: grp.linear.finite-subgroups-of-su2
    rel: illuminates
    to: grp.extensions.central-extension
    reason: SU(2) over SO(3) is a non-split central extension with kernel C_2; Exercise 6 meets the binary tetrahedral group SL_2(F_3) over A_4, one of the finite cases.
checks:
  scripts: [checks/central_extensions.py]
  attack: {date: 2026-12-05, objections: 11, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 7 changed units; the round-2 fixes were not re-attacked"}
---

# Central extensions

Throughout, an extension of $A$ by $Q$ is a triple $E = (G, \iota, \pi)$ as in [[grp.extensions.extension]]: $\iota \colon A \to G$ is injective, $\pi \colon G \to Q$ is surjective and $\iota(A) = \ker \pi$. We say "kernel $A$, quotient $Q$"; some books say "an extension of $Q$ by $A$" for the same thing. In this lesson the kernel $A$ is abelian and written additively, with identity $0$; its image $\iota(A)$ inside $G$ is written multiplicatively. A *lift* of $x \in Q$ is an element $g \in G$ with $\pi(g) = x$. Commutators follow [[grp.solvable.commutator]]: $[a, b] = a b a^{-1} b^{-1}$. For a normalised section $s$ ([[grp.extensions.section]]) the factor set is defined by $\iota(f_s(x, y)) = s(x)\, s(y)\, s(xy)^{-1}$, as in [[lesson.grp.extensions.factor-sets]].

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-q8-and-c4xc2-over-c2 check=attacked,script -->
**Two extensions with kernel $C_2$ and quotient $V_4$.**

*Case 1: $C_4 \times C_2$ over a subgroup of order $2$.* Write $G = C_4 \times C_2$ additively, with elements $(a, b)$, $a$ taken modulo $4$ and $b$ modulo $2$. Let $K = \lbrace (0,0), (2,0) \rbrace$. The quotient $G/K$ has four elements, the cosets of $(0,0)$, $(1,0)$, $(0,1)$ and $(1,1)$, and each has order at most $2$ because $2(a, b) = (2a, 0)$ lies in $K$. So $G/K \cong V_4$. Since $G$ is abelian, $K$ is central and any two lifts of any two elements of $V_4$ commute. Doubling a lift gives an element of $K$ that depends only on the coset: the lifts $(1,0)$, $(3,0)$, $(1,1)$, $(3,1)$ of the cosets of $(1,0)$ and $(1,1)$ double to $(2,0) \ne (0,0)$, and the lifts $(0,1)$, $(2,1)$ of the coset of $(0,1)$ double to $(0,0)$. So doubling separates the coset of $(0,1)$ from the other two non-zero cosets, though not those two from each other. There is no subgroup $H$ with $H \cap K = \lbrace (0,0) \rbrace$ and $H + K = G$: such an $H$ would have order $4$ and be isomorphic to $G/K \cong V_4$, so it would contain three elements of order $2$ outside $K$, and $G$ has only two, $(0,1)$ and $(2,1)$.

*Case 2: $Q_8$ over $\lbrace \pm 1 \rbrace$.* In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ we have $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$. The subgroup $\lbrace \pm 1 \rbrace$ is the centre. The quotient has the four cosets $\lbrace \pm 1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$, and each element squares into $\lbrace \pm 1 \rbrace$, so the quotient is $V_4$. Now

$$[i, j] = i\, j\, i^{-1} j^{-1} = i\, j\, (-i)(-j) = (ij)(ij) = k^2 = -1 .$$

Changing the lifts changes nothing: $-1$ is central, so $[-i, j] = (-1)\, i\, j\, (-1)^{-1} i^{-1} j^{-1} = [i, j]$, and likewise for $-j$. The same computation for the pairs $j, k$ and $k, i$ gives $[j,k] = i^2 = -1$ and $[k,i] = j^2 = -1$, while two lifts of the same coset, such as $i$ and $-i$, commute. So the commutator of lifts of two different non-identity elements of $V_4$ is always $-1$. The only element of order $2$ in $Q_8$ is $-1$, so no subgroup of order $4$ meets $\lbrace \pm 1 \rbrace$ only in $1$.

**Prompt.** In each case: is the kernel central, does it have a complement, and for two elements $x, y$ of the quotient with lifts $g, h$, where does $[g, h]$ lie and does it change when other lifts are chosen? What do the two cases share, and where do they differ?

<details>
<summary>What the two cases share</summary>

Both are central extensions with kernel $C_2$ and quotient $V_4$, and neither splits. In both, the commutator of two lifts lies in the kernel, because the quotient is abelian, and it does not depend on which lifts are taken, because changing a lift multiplies it by a central element, which cancels out of a commutator. So each extension carries a function $c(x, y)$ on $V_4 \times V_4$ with values in $C_2$. In Case 1 it is identically $0$. In Case 2 it is the non-identity element exactly when $x$ and $y$ are different and non-identity. This function measures how far the middle group is from abelian; it is the commutator pairing [[grp.extensions.commutator-pairing]]. It does not tell the extensions with abelian middle group apart: those are told apart by the squares of lifts, which in Case 1 are non-trivial over two of the three non-identity cosets. The squares of lifts determine everything when the kernel is $C_2$ and the quotient is $V_4$ ([[grp.extensions.central-extensions-of-c2-by-v4]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.central-extension check=attacked -->
**Definition (central extension).** An extension $E = (G, \iota, \pi)$ of $A$ by $Q$ is *central* if $\iota(A) \le Z(G)$.

1. In a central extension $A$ is abelian, since $\iota(A) \cong A$ is a subgroup of the abelian group $Z(G)$, and the action of $E$ on $A$ ([[grp.extensions.outer-action]], item 4) is trivial: $g\, \iota(a)\, g^{-1} = \iota(a)$ for all $g \in G$ and $a \in A$. Conversely, an extension with abelian kernel whose action is trivial is central, because then $g\, \iota(a)\, g^{-1} = \iota(\pi(g) \cdot a) = \iota(a)$ for every $g$. Equivalent extensions have the same action, so an extension equivalent to a central one is central.
2. So the central extensions of an abelian group $A$ by $Q$ are the extensions of $A$ by $Q$ whose action is trivial, and [[grp.extensions.factor-set]] gives a bijection from their equivalence classes onto $H^2(Q, A)$ for the trivial action ([[grp.extensions.two-cocycle]]). For the trivial action the formulas read

   $$f(y, z) + f(x, yz) = f(x, y) + f(xy, z), \qquad (dc)(x, y) = c(x) + c(y) - c(xy), \qquad (a, x)(b, y) = \big(a + b + f(x, y),\ xy\big) .$$

   In this lesson $H^2(Q, A)$ always means $H^2$ for the trivial action.
3. If $K \le Z(G)$, the inclusion of $K$ and the quotient map $G \to G/K$ make $G$ a central extension of $K$ by $G/K$. In particular every group is a central extension of $Z(G)$ by $G/Z(G)$.

<!-- unit: kind=theorem id=grp.extensions.split-central-is-direct check=attacked -->
**Theorem (a split central extension is a direct product).** Let $E = (G, \iota, \pi)$ be a central extension of $A$ by $Q$. The following are equivalent.

- (a) $E$ splits.
- (b) $E$ is equivalent to the direct-product extension $1 \to A \to A \times Q \to Q \to 1$, with $a \mapsto (a, e)$ and $(a, x) \mapsto x$.
- (c) The class of $E$ in $H^2(Q, A)$ is $0$.

Moreover, every complement $K$ of $\iota(A)$ in $G$ is normal, and $G$ is the internal direct product of $\iota(A)$ and $K$.

Centrality is needed: $S_3$ over $A_3$ splits and $S_3$ is not $A_3 \times C_2$ ([[grp.extensions.false-split-means-direct]]).

<!-- unit: kind=theorem id=grp.extensions.central-extensions-of-cyclic check=attacked -->
**Theorem (central extensions of a cyclic group).** Let $Q = \langle t \rangle$ be cyclic of finite order $n$ and $A$ an abelian group. Let $E = (G, \iota, \pi)$ be a central extension of $A$ by $Q$ and $u$ a lift of $t$.

1. $u^n = \iota(a_u)$ for an element $a_u \in A$, and the coset $a_u + nA$ depends only on the equivalence class of $E$. The rule $E \mapsto a_u + nA$ induces a bijection from the equivalence classes of central extensions of $A$ by $Q$ onto $A / nA$.
2. $G$ is abelian.
3. The map $A \times \mathbb{Z} \to G$, $(b, k) \mapsto \iota(b)\, u^k$, is a surjective homomorphism whose kernel is the cyclic subgroup generated by $(-a_u, n)$. So $G \cong (A \times \mathbb{Z}) / \langle (-a_u, n) \rangle$.
4. $E$ splits if and only if $a_u \in nA$, and then $G \cong A \times C_n$.

For an infinite cyclic quotient every extension splits ([[grp.extensions.free-quotient-splits]]), so the only central extension of $A$ by $\mathbb{Z}$, up to equivalence, is $A \times \mathbb{Z}$.

<!-- unit: kind=theorem id=grp.extensions.commutator-pairing check=attacked -->
**Theorem (the commutator pairing).** Let $E = (G, \iota, \pi)$ be a central extension of $A$ by an abelian group $Q$, written multiplicatively. Let $s$ be a normalised section and $f_s$ its factor set.

1. For $g, h \in G$ the commutator $[g, h]$ lies in $\iota(A)$ and depends only on $\pi(g)$ and $\pi(h)$. So there is a function $c_E \colon Q \times Q \to A$, the *commutator pairing* of $E$, with

   $$\iota\big(c_E(\pi(g), \pi(h))\big) = [g, h] \qquad \text{for all } g, h \in G .$$

2. $c_E$ is bilinear: $c_E(x x', y) = c_E(x, y) + c_E(x', y)$ and $c_E(x, y y') = c_E(x, y) + c_E(x, y')$.
3. $c_E$ is alternating: $c_E(x, x) = 0$, and so $c_E(y, x) = -c_E(x, y)$.
4. $c_E(x, y) = f_s(x, y) - f_s(y, x)$, whichever normalised section $s$ is used.
5. Equivalent extensions have the same pairing. For every normalised $2$-cocycle $f$, the function $f - f^\tau$, where $f^\tau(x, y) = f(y, x)$, is alternating and bilinear, and $[f] \mapsto f - f^\tau$ is a well-defined homomorphism from $H^2(Q, A)$ to the group $\operatorname{Alt}(Q, A)$ of alternating bilinear maps $Q \times Q \to A$ under pointwise addition. It sends the class of $E$ to $c_E$.
6. These are equivalent: $G$ is abelian; $c_E = 0$; $f_s$ is symmetric for some normalised section $s$; $f_s$ is symmetric for every normalised section $s$.

Both hypotheses are needed for item 1: see [[grp.extensions.false-commutator-of-lifts-without-centrality]].

<!-- unit: kind=theorem id=grp.extensions.central-extensions-of-c2-by-v4 check=attacked,script -->
**Theorem (the central extensions of $C_2$ by $V_4$).** Write $C_2$ additively as $\mathbb{F}_2 = \lbrace 0, 1 \rbrace$ and identify $V_4$ with $\mathbb{F}_2^2$, written additively, with $e_1 = (1,0)$, $e_2 = (0,1)$ and $x = (x_1, x_2)$. A *quadratic form* on $\mathbb{F}_2^2$ is a function

$$q(x) = \alpha x_1 + \beta x_2 + \gamma x_1 x_2 \qquad (\alpha, \beta, \gamma \in \mathbb{F}_2);$$

since $x_i^2 = x_i$ in $\mathbb{F}_2$, this is the usual $\alpha x_1^2 + \gamma x_1 x_2 + \beta x_2^2$. Let $E = (G, \iota, \pi)$ be a central extension of $\mathbb{F}_2$ by $\mathbb{F}_2^2$.

1. For each $x \in \mathbb{F}_2^2$ the square $g^2$ of a lift $g$ of $x$ lies in $\iota(\mathbb{F}_2)$ and does not depend on the lift. Define $q_E(x)$ by $\iota(q_E(x)) = g^2$. Then $q_E$ is a quadratic form, and

   $$q_E(x + y) - q_E(x) - q_E(y) = c_E(x, y),$$

   the commutator pairing of [[grp.extensions.commutator-pairing]].
2. The eight quadratic forms are exactly the eight functions $q \colon \mathbb{F}_2^2 \to \mathbb{F}_2$ with $q(0) = 0$.
3. $H^2(\mathbb{F}_2^2, \mathbb{F}_2)$ has $8$ elements, and $E \mapsto q_E$ induces a bijection from it onto the eight quadratic forms. In terms of cocycles: the normalised $2$-cocycles are exactly the $16$ bilinear maps $\mathbb{F}_2^2 \times \mathbb{F}_2^2 \to \mathbb{F}_2$, the coboundaries are $0$ and $x_1 y_2 + x_2 y_1$, and the class of a bilinear $b$ goes to the form $x \mapsto b(x, x)$.
4. The middle group has order $8$, and the elements of order $4$ in it are the lifts of the non-zero $x$ with $q_E(x) = 1$. The eight classes give:

| $q_E$ | values at $e_1, e_2, e_1 + e_2$ | middle group | classes |
|---|---|---|---|
| $0$ | $0, 0, 0$ | $C_2 \times C_2 \times C_2$ | $1$ |
| $x_1$, $x_2$, $x_1 + x_2$ | two of them $1$ | $C_4 \times C_2$ | $3$ |
| $x_1 x_2$, $x_1 + x_1 x_2$, $x_2 + x_1 x_2$ | exactly one $1$ | $D_4$ | $3$ |
| $x_1 + x_2 + x_1 x_2$ | $1, 1, 1$ | $Q_8$ | $1$ |

## Proofs

<!-- unit: kind=proof id=grp.extensions.split-central-is-direct.proof-complement-is-normal of=grp.extensions.split-central-is-direct check=attacked -->
**Proof A that a split central extension is a direct product: the complement is normal.**

*Idea.* A complement of a central subgroup is normalised by itself and by the central subgroup, and these two generate $G$. A normal complement gives a direct product.

*(a) implies (b), and the moreover.* Suppose $E$ splits. By [[grp.extensions.split-iff-complement]], $\iota(A)$ has a complement; let $K$ be any complement, so $\iota(A) \cap K = \lbrace e \rbrace$ and $\iota(A) K = G$. Let $g \in G$ and $k' \in K$. Since $G = \iota(A) K$, write $g = \iota(a)\, k$ with $a \in A$ and $k \in K$. Then

$$g\, k'\, g^{-1} = \iota(a)\, (k k' k^{-1})\, \iota(a)^{-1} = k k' k^{-1} \in K,$$

where the middle step holds because $\iota(a)$ is central and so commutes with $k k' k^{-1}$, and the last because $K$ is a subgroup. So $g K g^{-1} \subseteq K$ for every $g$, and $K$ is normal. The subgroup $\iota(A)$ is normal too, being central. Two normal subgroups that meet in $\lbrace e \rbrace$ and whose product is $G$ make $G$ their internal direct product, which is the moreover. Since $\iota(A)$ has a normal complement, the step from (c) to (b) of [[grp.extensions.retraction-gives-direct-product]] shows that $E$ is equivalent to the direct-product extension.

*(b) implies (a).* The direct-product extension has the homomorphic section $x \mapsto (0, x)$. Suppose $E$ is equivalent to it. By [[grp.extensions.equivalence-is-isomorphism]] there is a morphism $\theta$ from the direct-product extension to $E$; it is a homomorphism $A \times Q \to G$ with $\pi(\theta(a, x)) = x$. Then $x \mapsto \theta(0, x)$ is a homomorphism and a section of $E$, so $E$ splits.

*(a) if and only if (c).* This is [[grp.extensions.split-iff-class-zero]]. $\blacksquare$

*Uses.* [[grp.extensions.split-iff-complement]], [[grp.extensions.retraction-gives-direct-product]], [[grp.extensions.equivalence-is-isomorphism]], [[grp.extensions.split-iff-class-zero]].
*Packaging.* Direct; a cycle of implications.

<!-- unit: kind=proof id=grp.extensions.split-central-is-direct.proof-multiply-in-coordinates of=grp.extensions.split-central-is-direct check=attacked -->
**Proof B: multiply in coordinates.**

*Idea.* A homomorphic section gives every element coordinates $(a, x)$, and centrality makes the coordinates multiply as in $A \times Q$.

*(a) implies (b), and the moreover.* Let $s$ be a homomorphic section. Each $g \in G$ is $\iota(a)\, s(x)$ for exactly one pair $(a, x)$: the equation forces $x = \pi(g)$, because $\pi(\iota(a)) = e$; then $g\, s(x)^{-1}$ lies in $\ker \pi = \iota(A)$, which gives $a$, and $a$ is unique because $\iota$ is injective. Define $\theta \colon A \times Q \to G$ by $\theta(a, x) = \iota(a)\, s(x)$; it is a bijection by what was just said. It is a homomorphism:

$$\theta(a, x)\, \theta(b, y) = \iota(a)\, s(x)\, \iota(b)\, s(y) = \iota(a)\, \iota(b)\, s(x)\, s(y) = \iota(a + b)\, s(xy) = \theta\big((a, x)(b, y)\big),$$

where the second step moves the central element $\iota(b)$ past $s(x)$, and the third uses that $\iota$ and $s$ are homomorphisms. Also $\theta(a, e) = \iota(a)$, since $s(e) = e$, and $\pi(\theta(a, x)) = x$. So $\theta$ is a morphism from the direct-product extension to $E$, and $E$ is equivalent to it. The complement $s(Q)$ is $\theta(\lbrace 0 \rbrace \times Q)$, the image of a normal subgroup of $A \times Q$ under an isomorphism, so it is normal. Every complement of $\iota(A)$ is $s(Q)$ for some homomorphic section $s$ ([[grp.extensions.split-iff-complement]]), so every complement is normal, and $G$ is the internal direct product of $\iota(A)$ and it, as in Proof A.

The other implications are as in Proof A. $\blacksquare$

*Uses.* [[grp.extensions.split-iff-complement]], [[grp.extensions.split-iff-class-zero]], and for (b) implies (a) [[grp.extensions.equivalence-is-isomorphism]].
*Packaging.* Direct: an explicit isomorphism.

**Comparing the two proofs.** Both rest on one fact, that kernel elements commute with everything, but they use it on different sides. Proof A conjugates the complement by kernel elements and then calls on the theorem about normal complements as a black box. Proof B builds the isomorphism by hand; it is the computation of [[grp.extensions.group-from-cocycle]] for the factor set $f_s = 0$, and with a section that is not a homomorphism the same coordinates multiply by the twisted rule $(a, x)(b, y) = (a + b + f_s(x, y), xy)$, which is where the theory of [[lesson.grp.extensions.factor-sets]] starts. A third route goes through (c): if the class is $0$, then $E$ is equivalent to the extension built from the cocycle $0$, whose product $(a, x)(b, y) = (a + b, xy)$ is that of $A \times Q$.

<!-- unit: kind=proof id=grp.extensions.central-extensions-of-cyclic.proof-one-lift-and-its-powers of=grp.extensions.central-extensions-of-cyclic check=attacked -->
**Proof of the theorem on cyclic quotients.**

*Idea.* Every element is a kernel element times a power of one lift $u$, and everything about the extension is recorded by $u^n$.

*Item 1.* The action of $E$ is trivial (the definition [[grp.extensions.central-extension]], item 1). For the trivial action the subgroup $A^Q$ of fixed points is all of $A$, and the norm $N(a) = a + t \cdot a + \cdots + t^{n-1} \cdot a$ is $na$. So [[grp.extensions.h2-of-cyclic]], items 1 and 2, says: $u^n = \iota(a_u)$ for some $a_u \in A$; the coset $a_u + nA$ depends only on $E$; and $H^2(Q, A) \cong A / nA$ by an isomorphism sending the class of $E$ to $a_u + nA$. Composing with the bijection from equivalence classes to $H^2(Q, A)$ of [[grp.extensions.factor-set]] gives item 1.

*Item 2.* Let $g \in G$. Then $\pi(g) = t^k$ for some integer $k$, and $\pi(u^k) = t^k$, so $g u^{-k} \in \ker \pi = \iota(A)$ and $g = \iota(b)\, u^k$ for some $b \in A$. For two such elements,

$$\iota(b)\, u^k \cdot \iota(b')\, u^l = \iota(b)\, \iota(b')\, u^{k+l} = \iota(b')\, \iota(b)\, u^{l+k} = \iota(b')\, u^l \cdot \iota(b)\, u^k,$$

where the first and last steps move a central element and the middle one uses that $A$ is abelian and that powers of $u$ commute. So $G$ is abelian.

*Item 3.* Write $\varphi(b, k) = \iota(b)\, u^k$. By the computation in item 2, $\varphi(b, k)\, \varphi(b', l) = \iota(b + b')\, u^{k + l} = \varphi(b + b', k + l)$, so $\varphi$ is a homomorphism, and it is surjective by the first sentence of item 2. Since $u^n = \iota(a_u)$, $\varphi(-a_u, n) = \iota(-a_u)\, \iota(a_u) = e$, so the subgroup generated by $(-a_u, n)$ lies in the kernel. Conversely, if $\iota(b)\, u^k = e$, apply $\pi$: $t^k = e$, so $k = nm$ for an integer $m$. Then $u^k = (u^n)^m = \iota(m a_u)$, so $\iota(b + m a_u) = e$ and $b = -m a_u$, as $\iota$ is injective; that is, $(b, k) = m\,(-a_u, n)$. The first isomorphism theorem gives the isomorphism.

*Item 4.* By [[grp.extensions.split-iff-class-zero]], $E$ splits exactly when its class is $0$, and the bijection of item 1 sends the class $0$ (the semidirect product, here $A \times Q$) to the coset $nA$; so $E$ splits exactly when $a_u \in nA$. Then $G \cong A \times C_n$ by [[grp.extensions.split-central-is-direct]]. $\blacksquare$

*Uses.* [[grp.extensions.h2-of-cyclic]], [[grp.extensions.factor-set]], [[grp.extensions.split-iff-class-zero]], [[grp.extensions.split-central-is-direct]].
*Packaging.* Direct.

Item 2 has two other proofs that are worth knowing. The centre $Z(G)$ contains $\iota(A)$, so $G/Z(G)$ is a quotient of $G/\iota(A) \cong C_n$ and is cyclic, and [[grp.cosets.quotient-by-centre-cyclic]] says $G$ is abelian. And by the commutator pairing, $c_E(t^i, t^j) = ij\, c_E(t, t) = 0$, because a bilinear alternating map vanishes on any two powers of one element; then $G$ is abelian by item 6 of [[grp.extensions.commutator-pairing]]. The second argument shows where cyclicity enters: with two generators an alternating map need not vanish.

<!-- unit: kind=proof id=grp.extensions.commutator-pairing.proof-change-lifts-by-central-elements of=grp.extensions.commutator-pairing check=attacked -->
**Proof A of the commutator pairing: change lifts by central elements.**

*Idea.* Two lifts of one element differ by a central element, which drops out of any commutator. Bilinearity is the product rule for commutators, with the conjugation removed because the commutators are central.

*Item 1.* Let $g, h \in G$. Since $\pi$ is a homomorphism, $\pi([g, h]) = [\pi(g), \pi(h)]$ (item 6 of [[grp.solvable.commutator-identities]]), and this is $e$ because $Q$ is abelian. So $[g, h] \in \ker \pi = \iota(A)$. Any other lifts of $\pi(g)$ and $\pi(h)$ are $g\, \iota(a)$ and $h\, \iota(b)$ with $a, b \in A$, since two elements with the same image differ by an element of the kernel. Then

$$[g\,\iota(a),\, h\,\iota(b)] = g\, \iota(a)\, h\, \iota(b)\, \iota(a)^{-1} g^{-1}\, \iota(b)^{-1} h^{-1} = g\, h\, g^{-1} h^{-1} = [g, h],$$

because $\iota(a)$ and $\iota(b)$ are central, so each can be moved next to its inverse and cancelled. Since $\iota$ is injective, $c_E$ is well defined.

*Item 2.* Let $x, x', y \in Q$ with lifts $g, g', h$. Then $gg'$ is a lift of $xx'$. The product rule (item 3 of [[grp.solvable.commutator-identities]]) gives

$$[g g', h] = \big(g\, [g', h]\, g^{-1}\big)\, [g, h] = [g', h]\, [g, h],$$

because $[g', h]$ lies in $\iota(A)$, which is central. So $\iota(c_E(xx', y)) = \iota(c_E(x', y))\, \iota(c_E(x, y)) = \iota(c_E(x, y) + c_E(x', y))$, and $c_E(xx', y) = c_E(x, y) + c_E(x', y)$ as $\iota$ is an injective homomorphism. The second product rule, $[g, hh'] = [g, h]\, (h\, [g, h']\, h^{-1})$, gives linearity in the second variable in the same way.

*Item 3.* $c_E(x, x) = 0$ because $[g, g] = e$. And $[h, g] = [g, h]^{-1}$ (item 1 of [[grp.solvable.commutator-identities]]), so $c_E(y, x) = -c_E(x, y)$.

*Item 4.* By definition of the factor set, $s(x)\, s(y) = \iota(f_s(x, y))\, s(xy)$ and $s(y)\, s(x) = \iota(f_s(y, x))\, s(yx) = \iota(f_s(y, x))\, s(xy)$, using $yx = xy$. So

$$[s(x), s(y)] = s(x)\, s(y)\, \big(s(y)\, s(x)\big)^{-1} = \iota(f_s(x, y))\, s(xy)\, s(xy)^{-1}\, \iota(f_s(y, x))^{-1} = \iota\big(f_s(x, y) - f_s(y, x)\big),$$

and $s(x), s(y)$ are lifts of $x, y$.

*Item 5.* Let $\theta$ be a morphism from $E$ to an extension $E' = (G', \iota', \pi')$. For lifts $g, h$ of $x, y$ in $G$, the elements $\theta(g), \theta(h)$ are lifts of $x, y$ in $G'$, since $\pi' \circ \theta = \pi$. As $\theta$ is a homomorphism with $\theta \circ \iota = \iota'$,

$$\iota'\big(c_{E'}(x, y)\big) = [\theta(g), \theta(h)] = \theta([g, h]) = \theta\big(\iota(c_E(x, y))\big) = \iota'\big(c_E(x, y)\big),$$

so $c_{E'} = c_E$. Now let $f$ be any normalised $2$-cocycle. By [[grp.extensions.group-from-cocycle]], the group $G_f$ is an extension of $A$ by $Q$ with the trivial action, hence central, and $x \mapsto (0, x)$ is a normalised section with factor set $f$. By item 4 for $G_f$, its pairing is $f - f^\tau$, which by items 2 and 3 is alternating and bilinear. If $f' = f + dc$ is cohomologous to $f$, then $dc(x, y) = c(x) + c(y) - c(xy)$ is symmetric in $x$ and $y$ because $xy = yx$, so $f' - f'^\tau = f - f^\tau$. So $[f] \mapsto f - f^\tau$ is well defined on $H^2(Q, A)$, and it is a homomorphism because $f \mapsto f - f^\tau$ is additive. By item 4 it sends the class $[f_s]$ of $E$ to $c_E$.

*Item 6.* If $G$ is abelian, every commutator is $e$ and $c_E = 0$. If $c_E = 0$, every commutator $[g, h]$ is $\iota(0) = e$, so $G$ is abelian. By item 4, $c_E = 0$ holds exactly when $f_s$ is symmetric, for any one normalised section $s$; so "for some" and "for every" are both equivalent to $c_E = 0$. $\blacksquare$

*Uses.* [[grp.solvable.commutator-identities]], [[grp.extensions.factor-set]] (the definition of $f_s$), [[grp.extensions.group-from-cocycle]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.commutator-pairing.proof-read-off-the-factor-set of=grp.extensions.commutator-pairing check=attacked -->
**Proof B of the commutator pairing: read it off the factor set.**

*Idea.* Define the pairing as $f - f^\tau$ from one factor set. Coboundaries are symmetric when $Q$ is abelian and the action trivial, so the definition does not depend on the section; and the cocycle identity, used three times, makes it bilinear. No commutator identity is needed.

Fix a normalised section $s$, write $f = f_s$, and put $c(x, y) = f(x, y) - f(y, x)$.

*The commutator of two section values.* As in item 4 of Proof A, $[s(x), s(y)] = \iota(c(x, y))$; that computation uses only the definition of $f$ and $xy = yx$.

*Independence of the section.* Another normalised section is $s'(x) = \iota(b(x))\, s(x)$ for a normalised $1$-cochain $b$, and $f_{s'} = f + db$ ([[grp.extensions.factor-set]], item 2). Here $db(x, y) = b(x) + b(y) - b(xy)$ is symmetric in $x$ and $y$, as $xy = yx$. So $f_{s'}(x, y) - f_{s'}(y, x) = c(x, y)$.

*Item 1.* Let $g, h$ be lifts of $x, y$. If $x = e$, then $g \in \iota(A)$ is central, so $[g, h] = e$, and $c(e, y) = f(e, y) - f(y, e) = 0$ by normalisation; the case $y = e$ is the same. If $x = y \ne e$, then $h = \iota(a)\, g$ for some $a \in A$, and $[g, h] = g\, \iota(a)\, g\, g^{-1} g^{-1} \iota(a)^{-1} = e$ because $\iota(a)$ is central, while $c(x, x) = 0$. If $x \ne y$ and both differ from $e$, there is a normalised section $s'$ with $s'(x) = g$ and $s'(y) = h$, since a section may choose its value in each fibre freely. Then $[g, h] = \iota(f_{s'}(x, y) - f_{s'}(y, x)) = \iota(c(x, y))$ by the two paragraphs above. In every case $[g, h] = \iota(c(x, y))$, which gives item 1 and item 4 with $c_E = c$.

*Item 2.* Write the cocycle identity at three triples:

$$\begin{aligned} f(xy, z) &= f(y, z) + f(x, yz) - f(x, y) && \text{at } (x, y, z),\\ f(z, xy) &= f(z, x) + f(zx, y) - f(x, y) && \text{at } (z, x, y),\\ f(xz, y) &= f(z, y) + f(x, zy) - f(x, z) && \text{at } (x, z, y). \end{aligned}$$

Subtracting the second from the first,

$$c(xy, z) = f(xy, z) - f(z, xy) = f(y, z) + f(x, yz) - f(z, x) - f(zx, y) .$$

Since $zx = xz$, the third line can be substituted for $f(zx, y)$:

$$c(xy, z) = \big(f(x, z) - f(z, x)\big) + \big(f(y, z) - f(z, y)\big) + \big(f(x, yz) - f(x, zy)\big) = c(x, z) + c(y, z),$$

the last bracket being $0$ because $yz = zy$. Since $c(u, v) = -c(v, u)$ by the definition of $c$, linearity in the second variable follows: $c(x, yz) = -c(yz, x) = -c(y, x) - c(z, x) = c(x, y) + c(x, z)$.

*Item 3.* $c(x, x) = f(x, x) - f(x, x) = 0$.

*Item 5.* Equivalent extensions have the same class ([[grp.extensions.factor-set]], item 3), and cohomologous cocycles have the same $f - f^\tau$ by the symmetry of coboundaries shown above. The computation of item 2 used only the cocycle identity and the commutativity of $Q$, so $f - f^\tau$ is bilinear and alternating for every normalised cocycle $f$; the map is additive.

*Item 6.* As in Proof A: $G$ is abelian exactly when all commutators vanish, which by item 1 is $c = 0$, which is the symmetry of $f$. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]], [[grp.extensions.two-cocycle]], [[grp.extensions.section]].
*Packaging.* Direct; item 2 is a calculation with three instances of one identity.

**Comparing the two proofs.** Proof A works in the group and needs the product rules for commutators; centrality does the work in one line each time. Proof B works with one function and needs only the cocycle identity, and it proves a statement about cocycles that does not mention a group: for an abelian $Q$ and the trivial action, the antisymmetrisation of any $2$-cocycle is bilinear. Proof B still needs the group for item 1, where two lifts of one element must be compared; there it uses centrality directly, exactly as Proof A does. The two generalise in different directions. Proof A's argument for item 1 works for any central extension, abelian quotient or not: $[g, h]$ depends only on $\pi(g)$ and $\pi(h)$, though it need not lie in $\iota(A)$; and with $A = Z(G)$ it is the pairing of a group of class two ([[grp.pgroups.class-two-commutator-pairing]]). Proof B is the first step of the theory that relates $H^2(Q, A)$ to alternating maps on $Q$ (Exercise 14).

<!-- unit: kind=proof id=grp.extensions.central-extensions-of-c2-by-v4.proof-squares-of-lifts-form-a-quadratic-form of=grp.extensions.central-extensions-of-c2-by-v4 check=attacked,script -->
**Proof A of the theorem on $C_2$ by $V_4$: squares of lifts form a quadratic form.**

*Idea.* The square of a lift does not depend on the lift, since the kernel is central of exponent $2$. The square of a product is the product of the squares times a commutator, which makes $q_E$ quadratic with polar form $c_E$. A section built from two lifts has a factor set read off from $q_E$, so $q_E$ determines the class, and bilinear cocycles realise every form.

*Item 1.* Let $g$ be a lift of $x$. Then $\pi(g^2) = 2x = 0$, so $g^2 \in \iota(\mathbb{F}_2)$. Any other lift is $\iota(a)\, g$, and $(\iota(a)\, g)^2 = \iota(a)^2 g^2 = \iota(2a)\, g^2 = g^2$, because $\iota(a)$ is central and $2a = 0$. So $q_E$ is well defined, and $q_E(0) = 0$ because $e$ is a lift of $0$. For lifts $g$ of $x$ and $h$ of $y$, the product $gh$ is a lift of $x + y$, and

$$(gh)^2 = g\, (hg)\, h = g\, [h, g]\, g\, h\, h = [h, g]\, g^2 h^2,$$

by the exchange rule $hg = [h, g]\, gh$ (item 2 of [[grp.solvable.commutator-identities]]) and then because $[h, g] \in \iota(\mathbb{F}_2)$ is central. So $q_E(x + y) = c_E(y, x) + q_E(x) + q_E(y)$, and $c_E(y, x) = -c_E(x, y) = c_E(x, y)$ in $\mathbb{F}_2$. That $q_E$ is a quadratic form follows from item 2.

*Item 2.* The form with coefficients $\alpha, \beta, \gamma$ takes the values $\alpha$, $\beta$, $\alpha + \beta + \gamma$ at $e_1$, $e_2$, $e_1 + e_2$, and $0$ at $0$. A function $q$ with $q(0) = 0$ is the form with $\alpha = q(e_1)$, $\beta = q(e_2)$, $\gamma = q(e_1 + e_2) - q(e_1) - q(e_2)$, and with no other coefficients. So the map from coefficients to functions is a bijection from $\mathbb{F}_2^3$ onto the eight functions vanishing at $0$.

*Item 3, injectivity.* Choose lifts $u_1$ of $e_1$ and $u_2$ of $e_2$, and let $s(x) = u_1^{x_1} u_2^{x_2}$, the exponents read as integers $0$ or $1$. This is a normalised section. Write $q = q_E$, $c = c_E$ and $c_{12} = c(e_1, e_2)$. For $x, y \in \mathbb{F}_2^2$,

$$s(x)\, s(y) = u_1^{x_1}\, u_2^{x_2}\, u_1^{y_1}\, u_2^{y_2} = \iota(x_2 y_1\, c_{12})\, u_1^{x_1 + y_1}\, u_2^{x_2 + y_2} .$$

If $x_2 y_1 = 0$, one of $u_2^{x_2}$, $u_1^{y_1}$ is $e$ and nothing moves. If $x_2 = y_1 = 1$, the exchange rule gives $u_2 u_1 = [u_2, u_1]\, u_1 u_2 = \iota(c(e_2, e_1))\, u_1 u_2$, with $c(e_2, e_1) = c_{12}$ in $\mathbb{F}_2$, and the central factor moves to the front. The exponent $x_1 + y_1$ is an integer from $0$ to $2$; it is $2$ exactly when $x_1 y_1 = 1$, and then $u_1^2 = \iota(q(e_1))$. Likewise for $u_2$. So

$$f_s(x, y) = q(e_1)\, x_1 y_1 + c_{12}\, x_2 y_1 + q(e_2)\, x_2 y_2, \qquad c_{12} = q(e_1 + e_2) + q(e_1) + q(e_2),$$

the second formula being item 1 at $x = e_1$, $y = e_2$. So $f_s$ is determined by $q_E$. If two central extensions $E$, $E'$ of $\mathbb{F}_2$ by $\mathbb{F}_2^2$ have $q_E = q_{E'}$, sections built in this way in each have the same factor set, so the two have the same class in $H^2$ ([[grp.extensions.factor-set]], item 2) and are equivalent (item 4). Conversely equivalent extensions have the same $q$, since a morphism carries lifts to lifts and squares to squares and is the identity on the kernel. So $E \mapsto q_E$ is well defined and injective on classes.

*Item 3, surjectivity, and the count.* Given $q = \alpha x_1 + \beta x_2 + \gamma x_1 x_2$, let $b(x, y) = \alpha x_1 y_1 + \gamma x_1 y_2 + \beta x_2 y_2$. A bilinear map $b$ is a normalised $2$-cocycle for the trivial action: $b(x, 0) = b(0, y) = 0$, and both sides of the cocycle identity equal $b(x, y) + b(x, z) + b(y, z)$. In the group $G_b$ of [[grp.extensions.group-from-cocycle]] the lift $(0, x)$ of $x$ has $(0, x)^2 = (b(x, x), 0)$, and $b(x, x) = \alpha x_1 + \gamma x_1 x_2 + \beta x_2 = q(x)$, using $x_i^2 = x_i$. So every form is $q_E$ for some $E$, and there are exactly $8$ classes, so $H^2(\mathbb{F}_2^2, \mathbb{F}_2)$ has $8$ elements.

*Item 4.* The middle group has order $|\mathbb{F}_2| \cdot |\mathbb{F}_2^2| = 8$. Its elements are $e$ and $z = \iota(1)$, of order $1$ and $2$, and the two lifts of each non-zero $x$; such a lift $g$ has $g^2 = \iota(q_E(x))$, so it has order $2$ if $q_E(x) = 0$ and order $4$ if $q_E(x) = 1$ (then $g^2 = z$ and $g^4 = z^2 = e$). So the number of elements of order $4$ is $2 \cdot \#\lbrace x \ne 0 : q_E(x) = 1 \rbrace$, and there is none of order $8$. By item 1 the commutator pairing is the polar form $\gamma (x_1 y_2 + x_2 y_1)$, so by item 6 of [[grp.extensions.commutator-pairing]] the middle group is abelian exactly when $\gamma = 0$. Now use the list of groups of order $8$ ([[grp.classification.order-8]]). If $\gamma = 0$ and $q_E = 0$, the group is abelian of exponent $2$: $C_2^3$. If $\gamma = 0$ and $q_E \ne 0$, the values $\alpha, \beta, \alpha + \beta$ are not all $0$, so exactly two are $1$; the group is abelian with elements of order $4$ and none of order $8$: $C_4 \times C_2$. These are the forms $x_1$, $x_2$, $x_1 + x_2$. If $\gamma = 1$, the group is non-abelian of order $8$, so $D_4$, with $2$ elements of order $4$, or $Q_8$, with $6$. The values at $e_1, e_2, e_1 + e_2$ are $\alpha, \beta, \alpha + \beta + 1$: all three are $1$ when $\alpha = \beta = 1$, giving $Q_8$; in the other three cases exactly one is $1$, giving $D_4$. $\blacksquare$

*Uses.* [[grp.extensions.commutator-pairing]], [[grp.solvable.commutator-identities]], [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.classification.order-8]].
*Packaging.* Direct: an invariant, shown to be complete (injective) and to take every value (surjective).

<!-- unit: kind=proof id=grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles of=grp.extensions.central-extensions-of-c2-by-v4 check=attacked,script -->
**Proof B: enumerate the cocycles.**

*Idea.* Over $\mathbb{F}_2$ the cocycle identity is a system of linear equations. Two families of its instances already force a cocycle to be bilinear; then divide by the coboundaries, and read the quadratic form off the diagonal.

*The cocycles.* Write $a = e_1$, $b = e_2$, $a + b$ for the non-zero elements of $\mathbb{F}_2^2$. A normalised cochain $f$ is fixed by its $9$ values $f(x, y)$ with $x, y$ non-zero, so there are $2^9 = 512$ of them; signs do not matter over $\mathbb{F}_2$. Two cases of the cocycle identity $f(y, z) + f(x, y + z) = f(x, y) + f(x + y, z)$, with the zero terms dropped by normalisation, are:

- (I) $z = y$, with $x, y$ non-zero and different: $f(x + y, y) = f(x, y) + f(y, y)$;
- (II) $y = x$, with $x, z$ non-zero and different: $f(x, x + z) = f(x, z) + f(x, x)$.

Put $\alpha = f(a, a)$, $\beta = f(b, b)$, $p = f(a, b)$, $r = f(b, a)$. Then (II) at $(x, z) = (a, b)$ and at $(b, a)$ gives $f(a, a + b) = p + \alpha$ and $f(b, a + b) = r + \beta$; (I) at $(x, y) = (a, b)$ and at $(b, a)$ gives $f(a + b, b) = p + \beta$ and $f(a + b, a) = r + \alpha$; and (I) at $(x, y) = (a, a + b)$ gives $f(b, a + b) = f(a, a + b) + f(a + b, a + b)$, so $f(a + b, a + b) = \alpha + \beta + p + r$. So a cocycle is fixed by $(\alpha, \beta, p, r)$, and there are at most $16$. A bilinear map $m_{11} x_1 y_1 + m_{12} x_1 y_2 + m_{21} x_2 y_1 + m_{22} x_2 y_2$ is a normalised cocycle (as in Proof A), with $(\alpha, \beta, p, r) = (m_{11}, m_{22}, m_{12}, m_{21})$, and these take all $16$ values. So the normalised cocycles are exactly the $16$ bilinear maps.

*The coboundaries.* A normalised $1$-cochain $c$ is fixed by $c(a), c(b), c(a + b)$, so there are $8$, and $d$ is a homomorphism from them to the cocycles. Its kernel is the set of $c$ with $c(x) + c(y) = c(x + y)$, the homomorphisms $\mathbb{F}_2^2 \to \mathbb{F}_2$, of which there are $4$ (one for each choice of $c(a), c(b)$). So there are $8/4 = 2$ coboundaries. The cochain with $c(a) = c(b) = 0$ and $c(a + b) = 1$ is not a homomorphism, and $dc(a, b) = dc(b, a) = 1$, $dc(a, a) = dc(b, b) = 0$: so $dc = x_1 y_2 + x_2 y_1$. The coboundaries are $0$ and $x_1 y_2 + x_2 y_1$, and $H^2$ has $16/2 = 8$ elements.

*The diagonal.* For a bilinear $b$ let $D(b)(x) = b(x, x) = m_{11} x_1 + (m_{12} + m_{21}) x_1 x_2 + m_{22} x_2$. Then $D$ is additive, it maps the $16$ bilinear maps onto the $8$ quadratic forms (coefficients $(\alpha, \beta, \gamma) = (m_{11}, m_{22}, m_{12} + m_{21})$), and its kernel, $m_{11} = m_{22} = 0$ and $m_{12} = m_{21}$, is exactly the set of coboundaries. So $D$ induces a bijection, indeed an isomorphism of groups, from $H^2(\mathbb{F}_2^2, \mathbb{F}_2)$ onto the quadratic forms under addition. For the extension $G_b$ of a bilinear cocycle, the lift $(0, x)$ has square $(b(x, x), 0)$, so $q_{G_b} = D(b)$; every central extension is equivalent to one of these, and equivalent extensions have the same squares of lifts. This is item 3. The polar form of $D(b)$ is $b(x, y) + b(y, x)$, which is $c_E$ by item 4 of [[grp.extensions.commutator-pairing]]: that is item 1, once squares of lifts are known not to depend on the lift (the first paragraph of Proof A). Item 2 is the count of coefficients, and item 4 follows from items 1 and 3 by the last paragraph of Proof A. $\blacksquare$

*Uses.* [[grp.extensions.two-cocycle]], [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.extensions.commutator-pairing]].
*Packaging.* Direct: solve the linear system, then compute a quotient.

**Comparing the two proofs.** Proof A works in the middle group and needs only that the kernel is central of exponent $2$; its invariant, the square of a lift, is visible in any model of the group, and the same idea with $p$-th powers, together with the commutator pairing, sorts the central extensions of $C_p$ by $C_p \times C_p$ for odd $p$ (Exercise 15). There the $p$-th power turns out additive, so it no longer determines the pairing, and the pair of the two is needed. Proof B works with cocycles alone and gives more: $H^2$ is a group, $D$ is an isomorphism of groups onto the quadratic forms, and the description of every cocycle as bilinear is specific to this case. For kernel $C_2$ and quotient $C_4$ there are two classes, $C_2 \times C_4$ and $C_8$, but both bilinear maps $C_4 \times C_4 \to C_2$, namely $0$ and $(i, j) \mapsto ij$ modulo $2$, are coboundaries: the class of $C_8$ contains no bilinear cocycle. So Proof B's first step does not survive a change of quotient, while Proof A's kind of invariant, a power of a lift, does ([[grp.extensions.h2-of-cyclic]]). Both proofs end with the same identification of middle groups, which counts elements of order $4$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-groups-over-their-centres check=attacked,script -->
**Example (non-abelian groups of order $8$ over their centres).** Let $G$ be a non-abelian group of order $8$. Its centre is non-trivial ([[grp.pgroups.centre-nontrivial]]) and not all of $G$. If $Z(G)$ had order $4$, then $G/Z(G)$ would be cyclic of order $2$ and $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $Z(G)$ has order $2$, and $G/Z(G)$ has order $4$ and is not cyclic for the same reason: it is $V_4$. So $G$ is a central extension of $C_2$ by $V_4$ with non-zero commutator pairing. In $D_4 = \langle r, s \rangle$ with $r = (1\,2\,3\,4)$ and $s = (2\,4)$, the centre is $\lbrace e, r^2 \rbrace$; in $Q_8$ it is $\lbrace \pm 1 \rbrace$. By contrast $S_3$ has trivial centre, so its only central subgroup is $\lbrace e \rbrace$ and it is a central extension only in the useless way, of $\lbrace e \rbrace$ by $S_3$.

<!-- unit: kind=example id=grp.extensions.eg-cyclic-by-cyclic check=attacked,script -->
**Example (kernel $C_m$, quotient $C_n$).** By [[grp.extensions.central-extensions-of-cyclic]] the classes correspond to $C_m / n C_m$. The subgroup $n C_m$ is generated by $n$ modulo $m$, so it is the subgroup generated by $\gcd(m, n)$, and $C_m / nC_m$ has $\gcd(m, n)$ elements. So there are $\gcd(m, n)$ classes, and all the middle groups are abelian. For the class with $u^n = \iota(k)$, item 3 gives $G \cong \mathbb{Z}^2 / \langle (m, 0), (-k, n) \rangle$, and the lift $u$ has order $n$ times the order of $k$ in $C_m$.

- $m = n = 2$: two classes, $V_4$ ($k = 0$) and $C_4$ ($k = 1$, where $u$ has order $4$).
- $m = n = 3$: three classes, $C_3 \times C_3$ ($k = 0$) and $C_9$ twice ($k = 1, 2$, where $u$ has order $9$). This is the pair of inequivalent extensions on $C_9$ of [[grp.extensions.eg-c9-two-ways]].
- $m = 2$, $n = 4$: two classes, $C_2 \times C_4$ and $C_8$.
- $m$ and $n$ coprime: one class, $C_m \times C_n \cong C_{mn}$.

<!-- unit: kind=false-statement id=grp.extensions.false-central-with-abelian-quotient-is-abelian check=attacked,script -->
**False: "a central extension with abelian quotient has an abelian middle group."**

*Why it is tempting.* It is true when the quotient is cyclic ([[grp.extensions.central-extensions-of-cyclic]]), and "abelian up to a central subgroup" sounds like "abelian".

*Witness.* $Q_8$ over $\lbrace \pm 1 \rbrace$, and $D_4$ over $\lbrace e, r^2 \rbrace$: both quotients are $V_4$ and both groups are non-abelian. Order $8$ is the least: by [[grp.classification.order-up-to-7]] the only non-abelian group of order less than $8$ is $S_3$, whose centre is trivial, so its only central subgroup is $\lbrace e \rbrace$, with the non-abelian quotient $S_3$.

*Where the argument fails.* An abelian quotient says only that every commutator $[g, h]$ lies in $\iota(A)$, not that it is $e$; which element it is, is the commutator pairing. The cyclic case works because an alternating bilinear map on a cyclic group is zero, $c(t^i, t^j) = ij\, c(t, t) = 0$. On a group with two generators it need not be.

<!-- unit: kind=false-statement id=grp.extensions.false-pairing-determines-class check=attacked,script -->
**False: "two central extensions of $A$ by an abelian $Q$ with the same commutator pairing are equivalent."**

*Why it is tempting.* The pairing is an invariant of the class ([[grp.extensions.commutator-pairing]], item 5), and it decides whether the middle group is abelian, the first thing one asks.

*Witness.* The least is order $4$: kernel $C_2$, quotient $C_2$. The pairing on the cyclic group $C_2$ is zero for every extension, and there are two classes, $V_4$ and $C_4$ ([[grp.extensions.eg-cyclic-by-cyclic]]). With a non-abelian middle group: $D_4$ over $\lbrace e, r^2 \rbrace$, with $\bar r \mapsto e_1$ and $\bar s \mapsto e_2$, and $Q_8$ over $\lbrace \pm 1 \rbrace$, with $\bar\imath \mapsto e_1$ and $\bar\jmath \mapsto e_2$. Both pairings are the only non-zero alternating form on $\mathbb{F}_2^2$, $x_1 y_2 + x_2 y_1$. The squares of lifts differ: for $D_4$, $q = x_1 + x_1 x_2$ ($r^2 \ne e$, $s^2 = e$, $(rs)^2 = e$); for $Q_8$, $q = x_1 + x_2 + x_1 x_2$. The middle groups are not even isomorphic. Below order $4$ the kernel or the quotient is trivial and there is one class.

*Where the argument fails.* The pairing is a homomorphism from $H^2(Q, A)$ to $\operatorname{Alt}(Q, A)$, and its kernel consists of the classes whose middle group is abelian (item 6). Those classes, and everything that differs by one of them, are invisible to it. For $C_2$ by $V_4$ the kernel has four classes, the four with $\gamma = 0$ in [[grp.extensions.central-extensions-of-c2-by-v4]], and the squares of lifts see what the pairing misses.

<!-- unit: kind=false-statement id=grp.extensions.false-abelian-by-abelian-central-or-split check=attacked,script -->
**False: "an extension with abelian kernel and abelian quotient is central or splits."**

*Why it is tempting.* When the middle group is abelian the extension is central, and the first non-abelian examples, $S_3$ over $A_3$ and $D_4$ over $\langle r \rangle$, split.

*Witness.* $Q_8$ with kernel $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$ and quotient $C_2$. It is not central: $j\, i\, j^{-1} = (ji)(-j) = (-k)(-j) = kj = -i$, so the quotient acts on the kernel by inversion. It does not split: a complement would be a subgroup of order $2$ outside $\langle i \rangle$, and the only element of order $2$, which is $-1$, lies in $\langle i \rangle$. Order $8$ is the least. In an abelian group every extension is central. The only non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]), and its abelian normal subgroups are $\lbrace e \rbrace$, which is central, and $A_3$, which has the complement $\langle (1\,2) \rangle$.

*Where the argument fails.* Abelian kernel and quotient leave room for a non-trivial action and, with it, a non-zero class. Here $C_2 = \langle t \rangle$ acts on $C_4$ by $t \cdot a = -a$, so $A^Q = \lbrace 0, 2 \rbrace$ and $N(a) = a - a = 0$, and [[grp.extensions.h2-of-cyclic]] gives two classes for this action: $D_4$, which splits, and $Q_8$, which neither splits nor is central.

<!-- unit: kind=false-statement id=grp.extensions.false-squares-of-lifts-additive check=attacked,script -->
**False: "for a central extension of $C_2$ by $V_4$, the square of a lift gives a homomorphism $V_4 \to C_2$."**

*Why it is tempting.* When the middle group is abelian, $(gh)^2 = g^2 h^2$, and $x \mapsto q_E(x)$ is then additive. For odd $p$, the $p$-th power of lifts is additive for every central extension of $C_p$ by $C_p \times C_p$ (Exercise 15).

*Witness.* $Q_8$ over $\lbrace \pm 1 \rbrace$ with $\bar\imath \mapsto e_1$, $\bar\jmath \mapsto e_2$: $i^2 = j^2 = k^2 = -1$, so $q(e_1) = q(e_2) = q(e_1 + e_2) = 1$, while $q(e_1) + q(e_2) = 0$. $D_4$ over $\lbrace e, r^2 \rbrace$, with $\bar r \mapsto e_1$ and $\bar s \mapsto e_2$, is a witness too: $q(e_1) = 1$, $q(e_2) = 0$ and $q(e_1 + e_2) = 0$. Every central extension of $C_2$ by $V_4$ has order $8$, so the question of a smaller witness does not arise. The witnesses are exactly the extensions with non-abelian middle group, since the failure of additivity is $c_E$, which is $0$ exactly when the middle group is abelian ([[grp.extensions.commutator-pairing]], item 6).

*Where the argument fails.* $(gh)^2 = [h, g]\, g^2 h^2$, not $g^2 h^2$: the commutator term is the polar form. For odd $p$, $(gh)^p = g^p h^p [h, g]^{p(p-1)/2}$, and the exponent $p(p-1)/2$ is a multiple of $p$, which kills the extra term when the kernel has exponent $p$.

<!-- unit: kind=false-statement id=grp.extensions.false-commutator-of-lifts-without-centrality check=attacked,script -->
**False: "in any extension with abelian quotient, the commutator of two lifts depends only on their images" (the hypothesis that the kernel is central, dropped).**

*Why it is tempting.* The commutator does lie in the kernel when the quotient is abelian, so it seems a function on the quotient should result.

*Witness.* $D_4$ with kernel $\langle r \rangle$ and quotient $C_2$. The elements $e$ and $r$ both lift the identity of the quotient, but $[s, e] = e$ while $[s, r] = s r s^{-1} r^{-1} = r^{-1} r^{-1} = r^2$. Dropping instead the hypothesis that the quotient is abelian: in $C_2 \times S_3$ with central kernel $C_2 \times \lbrace e \rbrace$, the commutator of $(0, (1\,2))$ and $(0, (1\,3))$ is $(0, \sigma)$ for a $3$-cycle $\sigma$, which is not in the kernel. That one depends only on the images, since the second half of item 1 of [[grp.extensions.commutator-pairing.proof-change-lifts-by-central-elements]] (changing lifts by central elements) does not use that $Q$ is abelian; but it is not a value in $A$.

*Where the argument fails.* Expanding the definition, $[g, h\, \iota(b)] = [g, h] \cdot h\, \big(g\, \iota(b)\, g^{-1} \iota(b)^{-1}\big)\, h^{-1}$, and the extra factor is $e$ exactly when $\iota(b)$ commutes with $g$. In the witness, $g = s$, $h = e$ and $\iota(b) = r$, and the extra factor is $s r s^{-1} r^{-1} = r^2$.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.01 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 1.** Let $g, h$ be elements of a group such that $[h, g]$ commutes with $g$. Supply the missing expression, and the reasons for the two equalities next to it.

> $(gh)^2 = g\, (hg)\, h = \ \underline{\qquad}\ = [h, g]\, g^2 h^2 .$

<details>
<summary>Solution</summary>

**Answer.** $g\, [h, g]\, g h\, h$.

The equality before it replaces $hg$ by $[h, g]\, gh$, which is the exchange rule $ab = [a, b]\, ba$ for $a = h$, $b = g$ ([[grp.solvable.commutator-identities]], item 2). The equality after it moves $[h, g]$ to the front past $g$, which is allowed because $[h, g]$ commutes with $g$; then $g\, g\, h\, h = g^2 h^2$. In a central extension with abelian quotient, $[h, g]$ is central, so the hypothesis always holds there.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** Proof A of [[grp.extensions.central-extensions-of-c2-by-v4]] turns this identity into the polar form of the squares of lifts. The general power, $(gh)^n = g^n h^n [h, g]^{n(n-1)/2}$, is [[grp.solvable.power-of-product-with-central-commutator]], used in Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness.

(a) There is a central extension with kernel $C_3$ and quotient $C_2$ that does not split.
(b) Every extension with kernel $C_2$ is central.
(c) If a central extension splits, its middle group is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

(a) By [[grp.extensions.central-extensions-of-cyclic]] the classes correspond to $C_3 / 2C_3$. Since $2 \cdot 2 = 4 \equiv 1$ modulo $3$, every element $a$ of $C_3$ is $2 \cdot (2a)$, so $2C_3 = C_3$ and there is one class, the split one, with middle group $C_3 \times C_2 \cong C_6$.

(b) Let $\iota(C_2) = \lbrace e, z \rbrace$, a normal subgroup. Conjugation by any $g$ maps it to itself and fixes $e$, so it fixes $z$: $g z g^{-1} = z$. So $\iota(C_2)$ is central.

(c) $G = C_2 \times S_3$ with kernel $C_2 \times \lbrace e \rbrace$, which is central, and complement $\lbrace 0 \rbrace \times S_3$. The extension splits and $G$ is not abelian. What is true is that $G \cong A \times Q$ ([[grp.extensions.split-central-is-direct]]), which is abelian only when $Q$ is.

**Techniques.** None from the registry. Part (a) applies the classification of central extensions of a cyclic group; (b) uses that conjugation fixes the identity; (c) is a direct product.

**Where else.** Part (b) says that a normal subgroup with exactly two elements is central in any group; for extensions it is the remark that $\operatorname{Aut}(C_2)$ is trivial, so the action of any extension with kernel $C_2$ is trivial ([[grp.extensions.outer-action]]). Part (a) is the coprime case of [[grp.extensions.eg-cyclic-by-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $p$ be a prime and let $H$ be the group of matrices

$$M(a, b, c) = \begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix}, \qquad a, b, c \in \mathbb{F}_p,$$

under multiplication. Show that $Z(H) = \lbrace M(0, 0, c) \rbrace$ and that $(a, b, c) \mapsto (a, b)$ identifies $H / Z(H)$ with $\mathbb{F}_p^2$, and compute the commutator pairing of $H$ as a central extension of $Z(H) \cong \mathbb{F}_p$ (identified by $M(0,0,c) \mapsto c$) by $\mathbb{F}_p^2$.

<details>
<summary>Solution</summary>

**Answer.** $c\big((a, b), (a', b')\big) = a b' - a' b$, the determinant of the matrix with rows $(a, b)$ and $(a', b')$.

Multiplying out, $M(a, b, c)\, M(a', b', c') = M(a + a', b + b', c + c' + a b')$. So $(a, b, c) \mapsto (a, b)$ is a surjective homomorphism $H \to \mathbb{F}_p^2$ with kernel $K = \lbrace M(0, 0, c) \rbrace$. Write $g = M(a, b, c)$ and $h = M(a', b', c')$. Then $gh$ and $hg$ have the same first two coordinates and third coordinates $c + c' + ab'$ and $c + c' + a'b$. So $gh = M(0, 0, ab' - a'b)\, hg$, because $M(0, 0, d)\, M(x, y, w) = M(x, y, w + d)$. Hence

$$[g, h] = gh\, (hg)^{-1} = M(0, 0, a b' - a' b) .$$

This shows that $g$ is central exactly when $ab' - a'b = 0$ for all $a', b'$, that is, when $a = b = 0$: so $Z(H) = K$, and $H / Z(H) \cong \mathbb{F}_p^2$ by the first isomorphism theorem. The pairing is $ab' - a'b$. It is non-zero, so $H$ is not abelian, and it is bilinear and alternating, as [[grp.extensions.commutator-pairing]] requires.

**Techniques.** None from the registry. The solution multiplies two matrices in both orders and compares.

**Where else.** This is the Heisenberg group [[grp.zoo.heisenberg-p]]; for $p = 3$ it reappears in Exercise 6(c), and the pairing being the determinant is an instance of [[grp.pgroups.class-two-commutator-pairing]]. Exercise 13 shows that every group with $G/Z(G) \cong C_p \times C_p$ has a pairing of this shape.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $D_4 = \langle r, s \rangle$ with $r = (1\,2\,3\,4)$ and $s = (2\,4)$. Its centre is $Z = \lbrace e, r^2 \rbrace$ and $D_4 / Z \cong V_4$. Each way of identifying $D_4 / Z$ with $\mathbb{F}_2^2$ makes $D_4$ a central extension of $\mathbb{F}_2$ by $\mathbb{F}_2^2$, with a quadratic form $q$ given by the squares of lifts.

(a) Find $q$ for the identification $\bar r \mapsto e_1$, $\bar s \mapsto e_2$.
(b) Find identifications that give the other two forms belonging to $D_4$ in the table of [[grp.extensions.central-extensions-of-c2-by-v4]].
(c) Which form does $Q_8$ give for $\bar\imath \mapsto e_1$, $\bar\jmath \mapsto e_2$, and can a different identification for $Q_8$ give one of the forms of (a) or (b)?

<details>
<summary>Solution</summary>

**Answer.** (a) $q = x_1 + x_1 x_2$. (b) $\bar r \mapsto e_2$, $\bar s \mapsto e_1$ gives $x_2 + x_1 x_2$; $\bar r \mapsto e_1 + e_2$, $\bar s \mapsto e_1$ gives $x_1 x_2$. (c) $x_1 + x_2 + x_1 x_2$, and no.

(a) The cosets of $Z$ are $\lbrace e, r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$, sent to $0$, $e_1$, $e_2$ and $e_1 + e_2$. Squares: $r^2 \ne e$, $s^2 = e$, and $(rs)^2 = e$ because $rs$ is a reflection. So $q(e_1) = 1$, $q(e_2) = 0$, $q(e_1 + e_2) = 0$, which is $x_1 + x_1 x_2$ by the formula $\gamma = q(e_1 + e_2) - q(e_1) - q(e_2) = 1$.

(b) In every identification, $q$ is $1$ exactly at the image of $\bar r$, since $r$ and $r^3$ are the only elements of order $4$; and $\gamma = 1$ because $D_4$ is not abelian. So the three forms with $\gamma = 1$ and one value $1$ are obtained by sending $\bar r$ to $e_1$, $e_2$ or $e_1 + e_2$. Sending $\bar r \mapsto e_2$, $\bar s \mapsto e_1$ gives values $0, 1, 0$, the form $x_2 + x_1 x_2$; sending $\bar r \mapsto e_1 + e_2$, $\bar s \mapsto e_1$ gives values $0, 0, 1$ (the coset of $rs$ goes to $e_2$, and $(rs)^2 = e$), the form $x_1 x_2$.

(c) $i^2 = j^2 = k^2 = -1$, so $q = 1$ at all three non-zero points: $x_1 + x_2 + x_1 x_2$. Every identification gives this form, since every element of $Q_8$ outside the centre has order $4$. The forms of (a) and (b) take the value $0$ somewhere off $0$, so $Q_8$ never gives them; that is another proof that $D_4 \not\cong Q_8$.

**Techniques.** None from the registry. Each part reads the values of $q$ off the orders of elements.

**Where else.** The three classes on $D_4$ are an instance of [[grp.extensions.count-classes-on-a-middle-group]]: one middle group, several inequivalent extensions related by twisting the quotient ([[grp.extensions.twisted-classes]]). The same happens for $C_4 \times C_2$ in the table.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find all central extensions with kernel $C_6$ and quotient $C_4$, up to equivalence, and the middle group of each, up to isomorphism.

<details>
<summary>Solution</summary>

**Answer.** Two classes. The split one has middle group $C_6 \times C_4 \cong C_{12} \times C_2$; the other has middle group $C_{24}$.

By [[grp.extensions.central-extensions-of-cyclic]], the classes correspond to $C_6 / 4C_6$. Writing $C_6 = \lbrace 0, 1, \ldots, 5 \rbrace$, the multiples of $4$ are $0, 4, 2$, so $4C_6 = \lbrace 0, 2, 4 \rbrace$ has index $2$: two classes, represented by $a_u = 0$ and $a_u = 1$.

For $a_u = 0$ the extension splits and $G \cong C_6 \times C_4$ ([[grp.extensions.split-central-is-direct]]). Since $C_6 \cong C_2 \times C_3$ and $C_3 \times C_4 \cong C_{12}$ ([[grp.products.crt]]), this is $C_{12} \times C_2$. It is not cyclic: every element has order dividing $\operatorname{lcm}(6, 4) = 12$.

For $a_u = 1$, a lift $u$ of a generator $t$ has $u^4 = \iota(1)$, of order $6$. If $u^k = e$ then $t^k = e$, so $4 \mid k$, and $u^k = \iota(1)^{k/4} = \iota(k/4)$ is $e$ exactly when $6 \mid k/4$. So $u$ has order $24 = |G|$, and $G \cong C_{24}$. Item 3 of the theorem gives the same answer by another route: $G \cong \mathbb{Z}^2 / \langle (6, 0), (-1, 4) \rangle$, and integer row and column operations reduce the relation matrix with rows $(6, 0)$ and $(-1, 4)$ to the diagonal matrix with entries $1$ and $24$ (add $6$ times the second row to the first to get $(0, 24)$, then clear the $4$ in the second row by a column operation), so $G \cong \mathbb{Z}/24$.

The two middle groups are not isomorphic, so the classes are told apart by their groups as well.

**Techniques.** [[tech.diagonalise-the-relation-matrix]].

**Where else.** The same relation matrix computation identifies every abelian group given by generators and relations ([[grp.abelian.smith-normal-form]]). The count $\gcd(6, 4) = 2$ is [[grp.extensions.eg-cyclic-by-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness.

(a) There is a central extension with kernel $C_2$ and quotient $A_4$ that does not split.
(b) There is a central extension with kernel $C_5$ and quotient $C_6$ that does not split.
(c) There is a central extension with kernel $C_3$ and quotient $C_3 \times C_3$ that does not split and whose middle group is non-abelian of exponent $3$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Let $G = SL_2(\mathbb{F}_3)$, the $2 \times 2$ matrices over $\mathbb{F}_3$ of determinant $1$. The determinant maps $GL_2(\mathbb{F}_3)$, of order $(9 - 1)(9 - 3) = 48$ ([[grp.linear.order-of-gl]]), onto $\mathbb{F}_3^\times$ of order $2$, so $|G| = 24$. Let $G$ act on the four lines (one-dimensional subspaces) of $\mathbb{F}_3^2$. A matrix that fixes every line has $e_1$, $e_2$ and $e_1 + e_2$ as eigenvectors, so it is scalar, $\lambda I$, and $\lambda^2 = \det = 1$ gives $\lambda = \pm 1$. So the action gives a homomorphism $G \to S_4$ with kernel $\lbrace \pm I \rbrace$ and image of order $12$. A subgroup of order $12$ of $S_4$ has index $2$, so it contains the square of every element of $S_4$, and every $3$-cycle $\sigma$ is the square of $\sigma^2$; the $3$-cycles generate $A_4$, so the image is $A_4$. The kernel $\lbrace \pm I \rbrace$ is central. So $G$ is a central extension of $C_2$ by $A_4$. If $g \in G$ has $g^2 = I$, its minimal polynomial divides $x^2 - 1 = (x - 1)(x + 1)$, which has distinct roots in $\mathbb{F}_3$, so $g$ is diagonalisable with eigenvalues in $\lbrace 1, -1 \rbrace$; $\det g = 1$ forces the two to be equal, so $g = \pm I$. So $-I$ is the only element of order $2$. A complement would be isomorphic to $A_4$, which has three elements of order $2$. So the extension does not split.

(b) By [[grp.extensions.central-extensions-of-cyclic]] the classes correspond to $C_5 / 6C_5$, and $6C_5 = C_5$ because $6 \equiv 1$ modulo $5$. So every such extension splits, with middle group $C_5 \times C_6 \cong C_{30}$ ([[grp.products.crt]]).

(c) Take $H$ of Exercise 3 with $p = 3$, a central extension of $\mathbb{F}_3$ by $\mathbb{F}_3^2$ with pairing $ab' - a'b \ne 0$, so $H$ is non-abelian. By induction on $k$, $M(a, b, c)^k = M(ka, kb, kc + \tfrac{k(k-1)}{2} ab)$, using the product rule of Exercise 3; for $k = 3$ this is $M(0, 0, 3ab) = I$. So $H$ has exponent $3$. If the extension split, $H$ would be $C_3 \times (C_3 \times C_3)$ by [[grp.extensions.split-central-is-direct]], which is abelian. So it does not split.

**Techniques.** [[tech.act-on-lines]], [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** $SL_2(\mathbb{F}_3)$ over $A_4$ is the finite piece of $SU(2)$ over $SO(3)$ ([[grp.linear.finite-subgroups-of-su2]]); the same count of involutions rules out a complement of $\lbrace \pm 1 \rbrace$ in $Q_8$ (the pair of this lesson). Acting on lines to find a quotient by the scalars is the route to [[grp.linear.projective-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Find a central extension with kernel $C_2$ and quotient $S_3$ that does not split, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** The dicyclic group of order $12$, $G = \langle a, x \rangle$ with $a^3 = x^4 = e$ and $x a x^{-1} = a^{-1}$, with kernel $\langle x^2 \rangle$.

*Construction.* Let $C_4 = \langle x \rangle$ act on $C_3 = \langle a \rangle$ by inversion, $x \cdot a = a^{-1}$; this is a homomorphism $C_4 \to \operatorname{Aut}(C_3) \cong C_2$, sending $x$ to inversion. The semidirect product $C_3 \rtimes C_4$ has order $12$, its elements are $a^i x^j$ with $0 \le i < 3$ and $0 \le j < 4$, and $x a x^{-1} = a^{-1}$.

*The kernel is central.* $x^2 a x^{-2} = (a^{-1})^{-1} = a$, so $x^2$ commutes with $a$ and with $x$, hence with everything.

*The quotient is $S_3$.* $G / \langle x^2 \rangle$ has order $6$ and is generated by the images $\bar a$, $\bar x$. It is not abelian: $\bar x \bar a \bar x^{-1} = \bar a^{-1}$, and $\bar a^{-1} \ne \bar a$ because $a^2 \notin \langle x^2 \rangle$. A non-abelian group of order $6$ is $S_3$ ([[grp.classification.order-up-to-7]]).

*It does not split.* A complement would be isomorphic to $S_3$ and contain three elements of order $2$. Compute squares: $(a^i)^2 = a^{2i}$, which is $e$ only for $i = 0$; for $j = 1$ or $3$, $(a^i x^j)^2 = a^i (x^j a^i x^{-j}) x^{2j} = a^i a^{-i} x^{2j} = x^2$, which is not $e$; for $j = 2$, $(a^i x^2)^2 = a^{2i} x^4 = a^{2i}$, which is $e$ only for $i = 0$. So $x^2$ is the only element of order $2$, and there is no complement.

**Techniques.** [[tech.build-a-semidirect-product]], [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** This group is [[grp.zoo.dic3]]. The same test, "the only involution is central", rules out a complement in $Q_8$ over its centre and in $SL_2(\mathbb{F}_3)$ over $\lbrace \pm I \rbrace$ (Exercise 6). The split extension with these kernel and quotient is $C_2 \times S_3$, by [[grp.extensions.split-central-is-direct]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.08 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 8.** Find a central extension $(G, \iota, \pi)$ with quotient $V_4$, any kernel, and non-abelian middle group, together with elements $g, h \in G$ such that $\pi(g)$ and $\pi(h)$ generate $V_4$ and $g^2 = h^2 = (gh)^2 = e$; or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** None exists.

Since $V_4$ is abelian, $[h, g]$ lies in $\iota(A)$ and is central (item 1 of [[grp.extensions.commutator-pairing]]). So $(gh)^2 = [h, g]\, g^2 h^2$, by the exchange rule and centrality, and with $g^2 = h^2 = (gh)^2 = e$ this gives $[h, g] = e$: $g$ and $h$ commute. The four elements $e$, $\pi(g)$, $\pi(h)$, $\pi(gh)$ are all of $V_4$, so every element of $G$ is $\iota(a)$ times one of $e, g, h, gh$, as two lifts of one element differ by a kernel element. These products commute pairwise, because $\iota(a)$ is central and $g, h$ commute. So $G$ is abelian, against the requirement.

Without centrality such elements exist. In $G = S_3 \times C_2$, written with $C_2 = \lbrace 0, 1 \rbrace$, the subgroup $A_3 \times \lbrace 0 \rbrace$ is normal, abelian and not central, with quotient $V_4$; the elements $g = ((1\,2), 0)$ and $h = (e, 1)$ map to generators of $V_4$, satisfy $g^2 = h^2 = (gh)^2 = e$, and $G$ is not abelian.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** The identity $(gh)^2 = [h, g]\, g^2 h^2$ is Exercise 1, and its consequence $q_E(x + y) = q_E(x) + q_E(y) + c_E(x, y)$ is item 1 of [[grp.extensions.central-extensions-of-c2-by-v4]]: if the squares vanish on generators and on their sum, the pairing vanishes.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $E = (G, \iota, \pi)$ be a central extension of $A$ by an abelian group $Q$, with commutator pairing $c$. The lines below, put in the right order, prove that $c(x x', y) = c(x, y) + c(x', y)$. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $x, x', y \in Q$, and choose lifts $g$ of $x$, $g'$ of $x'$ and $h$ of $y$.
- **B.** Then $g g'$ is a lift of $x x'$, so $\iota(c(x x', y)) = [g g', h]$.
- **C.** Expanding the commutator of line B by the product rule for commutators, $[g g', h] = \big(g\, [g', h]\, g^{-1}\big)\, [g, h]$.
- **D.** In the first factor of line C, the commutator $[g', h]$ lies in $\iota(A)$, which is central, so $g\, [g', h]\, g^{-1} = [g', h]$.
- **E.** Hence $\iota(c(xx', y)) = [g', h]\, [g, h] = \iota(c(x', y) + c(x, y))$, and since $\iota$ is injective, $c(xx', y) = c(x, y) + c(x', y)$.
- **F.** Since $G$ is abelian, $[g, h] = e$.
- **G.** Since $Q$ is abelian, $x x' = x' x$, and so $g g' = g' g$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines F and G do not belong.

A introduces the elements. B needs $g g'$ from A and produces $[gg', h]$, which C expands, as C says. D simplifies the first factor of C, which it names, so it comes after C. E combines B, C and D with the definition of $c$, so it comes last. The order is forced: B uses the elements of A, C names B, D names C, and E rests on B, C and D, and no other order of A to E puts every line after the lines it uses or names. Line F is false in general: $G$ need not be abelian, and if it were, the pairing would be $0$ and there would be nothing to prove. Line G is false: lifts of commuting elements need not commute, which is the point of the pairing; in $Q_8$, $ij = -ji$.

**Techniques.** [[tech.expand-a-commutator-of-products]], [[tech.compute-with-central-commutators]].

**Where else.** The same expansion, with the conjugation not removable, is the general product rule used to compute derived subgroups ([[grp.solvable.commutator-identities]]); with the conjugation removed by centrality it is [[grp.pgroups.class-two-commutator-pairing]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.10 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 10.** The following argument claims that if $G / Z(G)$ is abelian then $G$ is abelian. Exactly one step is wrong. Which, and why?

> Let $Z = Z(G)$, let $s$ be a section of $G \to G/Z$, and let $g, h \in G$ with $x = gZ$ and $y = hZ$.
> (1) $g = s(x)\, a$ and $h = s(y)\, b$ for some $a, b \in Z$, since $g$ and $s(x)$ lie in the same coset of $Z$, and so do $h$ and $s(y)$.
> (2) Since $a$ and $b$ are central, $gh = s(x)\, s(y)\, ab$ and $hg = s(y)\, s(x)\, ab$.
> (3) $s(x)\, s(y)$ lies in the coset $xy$, so $s(x)\, s(y) = s(xy)\, z$ for some $z \in Z$.
> (4) Likewise $s(y)\, s(x) = s(yx)\, z$ with the same $z$, since $yx = xy$.
> (5) So $s(x)\, s(y) = s(xy)\, z = s(yx)\, z = s(y)\, s(x)$, and by (2), $gh = hg$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

Since $yx = xy$, the elements $s(x)\, s(y)$ and $s(y)\, s(x)$ both lie in the coset $s(xy) Z$, but the central corrections need not be equal: $s(x)\, s(y) = s(xy)\, z$ and $s(y)\, s(x) = s(xy)\, z'$, and $z\, z'^{-1} = [s(x), s(y)]$, the commutator pairing. In factor-set terms, the step assumes $f_s(x, y) = f_s(y, x)$, which holds exactly when $G$ is abelian ([[grp.extensions.commutator-pairing]], item 6). The claim is false: $Q_8 / \lbrace \pm 1 \rbrace \cong V_4$ is abelian and $Q_8$ is not. Every other step is correct; (2) uses only that $a$ and $b$ commute with everything.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** The correct version of the computation is item 4 of [[grp.extensions.commutator-pairing]]. A related slip, treating a section as if it were a homomorphism, is what [[grp.extensions.false-every-extension-splits]] guards against; and [[grp.extensions.false-central-with-abelian-quotient-is-abelian]] is the false claim itself.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Prove that there is no group $G$ with $G / Z(G) \cong Q_8$.

<details>
<summary>Solution</summary>

Suppose $\varphi \colon G \to Q_8$ is a surjective homomorphism with kernel $Z = Z(G)$. Choose $x, y \in G$ with $\varphi(x) = i$ and $\varphi(y) = j$. Since $i^2 = j^2 = -1$, $\varphi(x^2) = \varphi(y^2)$, so $x^2 = y^2 w$ for some $w \in Z$.

The element $x^2$ commutes with $x$. It also commutes with $y$: $y$ commutes with $y^2$ and with the central $w$, hence with $y^2 w = x^2$. Now $i$ and $j$ generate $Q_8$, so for every $g \in G$ the image $\varphi(g)$ is a product of $i^{\pm 1}$ and $j^{\pm 1}$; the same product of $x^{\pm 1}$ and $y^{\pm 1}$ has the same image, so $g$ is that product times an element of $Z$. The set of elements commuting with $x^2$ is a subgroup (the centraliser of $x^2$) containing $x$, $y$ and $Z$, so it is all of $G$. Hence $x^2 \in Z$, and $\varphi(x^2) = e$. But $\varphi(x^2) = i^2 = -1 \ne 1$. This contradiction shows that no such $G$ exists.

**Techniques.** [[tech.check-on-generators]].

**Where else.** The argument evaluates the relation $i^2 = j^2$ on lifts, as the squares of lifts are evaluated in [[grp.extensions.central-extensions-of-c2-by-v4]]. A non-trivial cyclic group is never $G/Z(G)$ either ([[grp.cosets.quotient-by-centre-cyclic]]); by contrast $V_4 \cong D_4 / Z(D_4)$ and $C_p \times C_p \cong H / Z(H)$ for the group $H$ of Exercise 3 ([[grp.zoo.heisenberg-p]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $p$ be a prime and $G$ a non-abelian group of order $p^3$. Prove that $Z(G)$ has order $p$, that $G / Z(G) \cong C_p \times C_p$, and that the derived subgroup $G'$ equals $Z(G)$.

<details>
<summary>Solution</summary>

By [[grp.pgroups.centre-nontrivial]], $Z(G) \ne \lbrace e \rbrace$, and $Z(G) \ne G$ since $G$ is not abelian; so $|Z(G)|$ is $p$ or $p^2$. If it were $p^2$, then $G/Z(G)$ would have order $p$ and be cyclic, and [[grp.cosets.quotient-by-centre-cyclic]] would make $G$ abelian. So $|Z(G)| = p$, and $G/Z(G)$ has order $p^2$. It is not cyclic, by the same theorem; a group of order $p^2$ is $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared]]), so it is $C_p \times C_p$.

Since $G / Z(G)$ is abelian, the image of each commutator $[g, h]$ in it is $[gZ(G), hZ(G)] = e$, so every commutator lies in $Z(G)$, and $G' \le Z(G)$. Since $G$ is not abelian, some commutator is not $e$, so $G' \ne \lbrace e \rbrace$. As $|Z(G)| = p$ is prime, $G' = Z(G)$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], [[tech.translate-into-commutator-language]].

**Where else.** In the language of this lesson, $G$ is a central extension of $C_p$ by $C_p \times C_p$ with non-zero pairing; Exercise 15 sorts all of them. The bound by the cyclic quotient is used again in [[grp.extensions.eg-groups-over-their-centres]] and in [[grp.pgroups.order-p-cubed]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $p$ be a prime and let $G$ be a group, not necessarily finite, with $G / Z(G) \cong C_p \times C_p$. Prove that $G'$ has order $p$.

<details>
<summary>Solution</summary>

$G$ is a central extension of $Z(G)$ by $Q = G/Z(G) \cong C_p \times C_p$, which is abelian, so it has a commutator pairing $c$, bilinear and alternating ([[grp.extensions.commutator-pairing]]); write $Z(G)$ multiplicatively here, so that $c(x, y) = [g, h]$ for lifts $g, h$ of $x, y$. Write $Q$ additively as $\mathbb{F}_p^2$ with basis $\bar x, \bar y$, and put $w = c(\bar x, \bar y)$. Bilinearity gives $w^p = c(p \bar x, \bar y) = c(0, \bar y) = e$, so $|w|$ divides $p$, and $w^k$ depends only on $k$ modulo $p$. Every element of $Q$ is $a \bar x + b \bar y$ with integers $a, b$, unique modulo $p$. For $u = a \bar x + b \bar y$ and $v = a' \bar x + b' \bar y$, bilinearity and $c(\bar x, \bar x) = c(\bar y, \bar y) = e$, $c(\bar y, \bar x) = w^{-1}$ give

$$c(u, v) = w^{a b'}\, w^{-a' b} = w^{a b' - a' b},$$

which does not depend on the integers chosen, since $w^p = e$. So every commutator of $G$ is a power of $w$, and $w$ is itself a commutator; hence $G'$, the subgroup generated by the commutators, is $\langle w \rangle$. If $w = e$, every commutator is $e$, $G$ is abelian, and $G / Z(G)$ is trivial, not $C_p \times C_p$. So $|G'| = |w| = p$.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.translate-into-commutator-language]].

**Where else.** The formula $w^{ab' - a'b}$ is the determinant pairing of Exercise 3, and Exercise 12 is the case $|G| = p^3$. Here $Z(G)$ has index $p^2$ and $G'$ is finite of order $p$; that $G'$ is finite whenever $Z(G)$ has finite index is [[grp.extensions.schur-centre-finite-index]]. The same use of a pairing on a vector space over $\mathbb{F}_p$ is [[grp.pgroups.class-two-commutator-pairing]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $Q$ be abelian and $A$ abelian, and let $\Phi \colon H^2(Q, A) \to \operatorname{Alt}(Q, A)$ send the class of a central extension to its commutator pairing.

(a) Prove that the classes whose middle group is abelian form a subgroup of $H^2(Q, A)$, namely the kernel of $\Phi$.
(b) For $Q = V_4$ and $A = C_2$, find the sizes of the kernel and the image of $\Phi$.
(c) Let $Q = C_n \times C_m$ with generators $e_1$ of order $n$ and $e_2$ of order $m$. Prove that $\Phi$ is surjective.

<details>
<summary>Solution</summary>

(a) By item 5 of [[grp.extensions.commutator-pairing]], $\Phi([f]) = f - f^\tau$ is a well-defined homomorphism, so its kernel is a subgroup. By item 6, the class of $E$ lies in the kernel exactly when $c_E = 0$, that is, when the middle group is abelian.

(b) By [[grp.extensions.central-extensions-of-c2-by-v4]], four of the eight classes have abelian middle group (those with $\gamma = 0$), so the kernel has $4$ elements and the image has $8/4 = 2$. An alternating bilinear map $\mathbb{F}_2^2 \times \mathbb{F}_2^2 \to \mathbb{F}_2$ is fixed by its value at $(e_1, e_2)$, so $\operatorname{Alt}(V_4, C_2)$ has $2$ elements and $\Phi$ is onto.

(c) Write $x \in Q$ as $x_1 e_1 + x_2 e_2$, with $x_1$ an integer modulo $n$ and $x_2$ an integer modulo $m$. Let $\omega \in \operatorname{Alt}(Q, A)$ and $w = \omega(e_1, e_2)$. Bilinearity gives $n w = \omega(n e_1, e_2) = \omega(0, e_2) = 0$ and likewise $m w = 0$. So $b(x, y) = x_1 y_2\, w$ is well defined: changing $x_1$ by a multiple of $n$ or $y_2$ by a multiple of $m$ changes it by a multiple of $nw$ or of $mw$, which is $0$. It is bilinear, so it is a normalised $2$-cocycle for the trivial action (both sides of the cocycle identity equal $b(x, y) + b(x, z) + b(y, z)$). By bilinearity and alternation, $\omega(x, y) = x_1 y_2\, \omega(e_1, e_2) + x_2 y_1\, \omega(e_2, e_1) = (x_1 y_2 - x_2 y_1)\, w$, and $b(x, y) - b(y, x) = (x_1 y_2 - y_1 x_2)\, w$ is the same. So $\Phi([b]) = \omega$.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** For $Q = C_p \times C_p$ and $A = C_p$, the cocycle $b$ of (c) gives the group of Exercise 3, and the kernel of $\Phi$ there is sorted by $p$-th powers in Exercise 15. The construction of a cocycle from a bilinear map is also the surjectivity step of Proof A of [[grp.extensions.central-extensions-of-c2-by-v4]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.central-extensions.15 form=explore marking=judged level=4 check=attacked -->
**Exercise 15.** Let $p$ be an odd prime. Sort the central extensions with kernel $C_p$ and quotient $C_p \times C_p$.

(a) For such an extension, show that $u \mapsto (\text{the } p\text{-th power of a lift of } u)$ is a well-defined homomorphism $P \colon C_p \times C_p \to C_p$.
(b) Show that the pair $(c_E, P)$, the commutator pairing and the map of (a), determines the class of $E$, and that every pair occurs. How many classes are there?
(c) Name the middle group of each class, and count the classes giving each group.
(d) What changes for $p = 2$?

<details>
<summary>Solution</summary>

Write the kernel additively as $\mathbb{F}_p$ and the quotient as $\mathbb{F}_p^2$ with basis $e_1, e_2$.

(a) If $g$ lifts $u$, then $\pi(g^p) = pu = 0$, so $g^p \in \iota(\mathbb{F}_p)$. Another lift is $\iota(a)\, g$, and $(\iota(a)\, g)^p = \iota(pa)\, g^p = g^p$, as $\iota(a)$ is central. For lifts $g, h$ of $u, v$, the commutator $[g, h]$ is central, so [[grp.solvable.power-of-product-with-central-commutator]] gives $(gh)^p = g^p h^p [h, g]^{p(p-1)/2}$. Since $p$ is odd, $(p-1)/2$ is an integer and $p$ divides $p(p-1)/2$; and $[h, g]^p = e$ because the kernel has exponent $p$. So $(gh)^p = g^p h^p$ and $P(u + v) = P(u) + P(v)$.

(b) Choose lifts $u_1, u_2$ of $e_1, e_2$ and the section $s(x) = u_1^{x_1} u_2^{x_2}$, with $0 \le x_i < p$. Put $\gamma = c_E(e_2, e_1)$. By [[grp.solvable.central-commutator-powers]], $u_2^{x_2} u_1^{y_1} = [u_2^{x_2}, u_1^{y_1}]\, u_1^{y_1} u_2^{x_2} = \iota(x_2 y_1 \gamma)\, u_1^{y_1} u_2^{x_2}$. And $u_1^{x_1 + y_1}$ is $u_1^{x_1 + y_1 - p} u_1^p = \iota(P(e_1))\, u_1^{x_1 + y_1 - p}$ when $x_1 + y_1 \ge p$. So

$$f_s(x, y) = x_2 y_1\, \gamma + \kappa(x_1, y_1)\, P(e_1) + \kappa(x_2, y_2)\, P(e_2),$$

where $\kappa(i, j) = 1$ if $i + j \ge p$ and $0$ otherwise (the carry). So the class is determined by $\gamma$, $P(e_1)$ and $P(e_2)$, that is by $(c_E, P)$, since $c_E$ is fixed by $c_E(e_1, e_2) = -\gamma$ and $P$ by its values on a basis. Conversely, for any $\gamma, \alpha, \beta \in \mathbb{F}_p$, the same formula with $P(e_1) = \alpha$, $P(e_2) = \beta$ is a normalised cocycle: $x_2 y_1 \gamma$ is bilinear, and $\kappa(x_1, y_1)$ is the carry cocycle of [[grp.extensions.h2-of-cyclic]] composed with the projection $x \mapsto x_1$, and a cocycle composed with a homomorphism is a cocycle. In its group the invariants are $c = -\gamma$ on $(e_1, e_2)$ and $P(e_1) = \alpha$, $P(e_2) = \beta$, computed from $(0, e_1)^p$ and $(0, e_2)^p$. So every pair occurs. Both are invariants of the class: $c_E$ by item 5 of [[grp.extensions.commutator-pairing]], and $P$ because a morphism $\theta$ from $E$ to an extension $E' = (G', \iota', \pi')$ carries lifts to lifts ($\pi' \circ \theta = \pi$), $p$-th powers to $p$-th powers (it is a homomorphism), and is the identity on the kernel ($\theta \circ \iota = \iota'$), so $P_{E'} = P_E$. So different pairs belong to different classes, the classes correspond one to one to the pairs, and there are $p \cdot p^2 = p^3$ classes.

(c) The middle group $G$ has order $p^3$. It is abelian exactly when $c_E = 0$ ([[grp.extensions.commutator-pairing]]). Every element outside $\iota(\mathbb{F}_p)$ has $g^p = \iota(P(\pi(g)))$, so $G$ has exponent $p$ exactly when $P = 0$, and otherwise exponent $p^2$ (as $g^{p^2} = \iota(p P(\pi g)) = e$). By [[grp.pgroups.order-p-cubed]]:

| $c_E$ | $P$ | middle group | classes |
|---|---|---|---|
| $0$ | $0$ | $C_p^3$ | $1$ |
| $0$ | $\ne 0$ | $C_{p^2} \times C_p$ | $p^2 - 1$ |
| $\ne 0$ | $0$ | non-abelian of exponent $p$ | $p - 1$ |
| $\ne 0$ | $\ne 0$ | non-abelian of exponent $p^2$ | $(p-1)(p^2 - 1)$ |

The counts add up to $1 + (p^2 - 1) + (p - 1) + (p - 1)(p^2 - 1) = p^3$. For $p = 3$: $1$, $8$, $2$, $16$, out of $27$.

(d) For $p = 2$ the exponent $p(p-1)/2 = 1$ is not a multiple of $2$, and $P$ becomes the quadratic form $q_E$ with polar form $c_E$: it determines $c_E$, and it is additive only when $c_E = 0$. The number of classes is still $8 = p^3$, which is also $|\operatorname{Alt}(\mathbb{F}_2^2, \mathbb{F}_2)| \cdot |\operatorname{Hom}(\mathbb{F}_2^2, \mathbb{F}_2)| = 2 \cdot 4$, but the classes are no longer the pairs $(c_E, P)$ with $P$ a homomorphism. The four classes with $c_E = 0$ are the pairs $(0, P)$ with $P$ one of the four homomorphisms $0$, $x_1$, $x_2$, $x_1 + x_2$; for the four with $c_E \ne 0$, $P = q_E$ is not a homomorphism. All eight are sorted by the form alone ([[grp.extensions.central-extensions-of-c2-by-v4]]). The middle groups change too: $C_2^3$, $C_4 \times C_2$, $D_4$ and $Q_8$, with $1$, $3$, $3$ and $1$ classes, in place of the counts $1$, $p^2 - 1$, $p - 1$, $(p-1)(p^2-1)$ of the table, which would give $1$, $3$, $1$, $3$. A reader might also find that $\operatorname{GL}_2(\mathbb{F}_p)$ acts on the classes by changing the basis of the quotient, and that the orbits of $\operatorname{GL}_2(\mathbb{F}_p) \times \mathbb{F}_p^\times$ are exactly the four rows of the table, which is the count of [[grp.extensions.twisted-classes]].

**Techniques.** [[tech.compute-with-central-commutators]], [[tech.choose-a-section-and-measure-its-failure]], [[tech.do-linear-algebra-over-fp]], [[tech.distinguish-by-an-invariant]].

**Where else.** The invariant $P$ is the $p$-th power map of a class-two $p$-group, which with the pairing classifies extraspecial groups ([[grp.pgroups.class-two-commutator-pairing]]). The case of a cyclic quotient, where only $P$ is left, is [[grp.extensions.central-extensions-of-cyclic]]. The orbit count in (d) is an instance of [[grp.extensions.count-classes-on-a-middle-group]].

</details>

## Techniques in this lesson

**[[tech.compute-with-central-commutators]]: when commutators are central, they behave like a bilinear form.** Used in Proof A of [[grp.extensions.commutator-pairing]] (bilinearity, with the conjugation removed), in Proof A of [[grp.extensions.central-extensions-of-c2-by-v4]] ($(gh)^2 = [h, g] g^2 h^2$), and in Exercises 1, 8, 9 and 15. Where else: [[grp.solvable.power-of-product-with-central-commutator]]; [[grp.pgroups.class-two-commutator-pairing]]; the Heisenberg group [[grp.zoo.heisenberg-p]].

**[[tech.expand-a-commutator-of-products]]: reduce a commutator of products to commutators of the factors.** Used in Proof A of [[grp.extensions.commutator-pairing]] and in Exercise 9. Where else: [[grp.solvable.commutator-identities]]; computations of derived subgroups in [[grp.solvable.derived-subgroup]].

**[[tech.choose-a-section-and-measure-its-failure]]: pick representatives and study the correction.** Used in Proof B of [[grp.extensions.commutator-pairing]] (the pairing as $f - f^\tau$), in Proof A of [[grp.extensions.central-extensions-of-c2-by-v4]] (the section $u_1^{x_1} u_2^{x_2}$), and in Exercises 10, 14 and 15. Where else: [[grp.extensions.factor-set]]; [[grp.extensions.h2-of-cyclic]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian group as a vector space.** Used in Proof B of [[grp.extensions.central-extensions-of-c2-by-v4]] (the cocycle identity as linear equations over $\mathbb{F}_2$) and in Exercises 13 and 15. Where else: [[grp.pgroups.class-two-commutator-pairing]]; [[grp.linear.order-of-gl]].

**[[tech.translate-into-commutator-language]]: say "commutes", "abelian quotient" and "central" with commutators.** Used in item 6 of [[grp.extensions.commutator-pairing]] and in Exercises 12 and 13. Where else: [[grp.solvable.commutator-subgroup-criteria]]; [[grp.solvable.normal-subgroup-without-commutators-central]].

**[[tech.rule-out-a-complement-by-element-orders]]: no complement when the needed elements are all in the kernel.** Used in the pair (both cases), in [[grp.extensions.false-abelian-by-abelian-central-or-split]] and in Exercises 6 and 7. Where else: [[grp.extensions.false-every-extension-splits]]; [[grp.extensions.pair-d4-and-q8-over-c4]].

**[[tech.rule-out-cyclic-central-quotient]]: a group cyclic over a central subgroup is abelian.** Used in the remark after the proof of [[grp.extensions.central-extensions-of-cyclic]], in [[grp.extensions.eg-groups-over-their-centres]] and in Exercise 12. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.pgroups.order-p-cubed]].

**[[tech.recognise-a-product-from-inside]]: two normal subgroups meeting only in $e$ and generating $G$ give a direct product.** Used in Proof A of [[grp.extensions.split-central-is-direct]]. Where else: [[grp.products.internal-direct-product]]; [[grp.extensions.retraction-gives-direct-product]].

**[[tech.distinguish-by-an-invariant]]: tell groups or extensions apart by something preserved.** Used in Proof A of [[grp.extensions.central-extensions-of-c2-by-v4]] (elements of order $4$ separate $D_4$ from $Q_8$), in [[grp.extensions.false-pairing-determines-class]] (the squares separate classes the pairing does not) and in Exercise 15. Where else: [[grp.extensions.false-isomorphic-middle-groups-equivalent]]; [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]]: the smallest witnesses are among the standard small groups.** Used for the least orders in three of the five false statements. Where else: [[grp.extensions.false-every-extension-splits]]; [[grp.extensions.false-split-means-direct]].

**[[tech.diagonalise-the-relation-matrix]]**, in Exercise 5; where else [[grp.abelian.smith-normal-form]]. **[[tech.act-on-lines]]**, in Exercise 6(a); where else [[grp.linear.projective-groups]]. **[[tech.build-a-semidirect-product]]**, in Exercise 7; where else [[grp.products.semidirect-product]]. **[[tech.check-on-generators]]**, in Exercise 11; where else [[grp.cosets.centraliser]].

Exercises 2, 3 and 4 use none of these techniques; each says so in its solution, with what it uses instead.

A move used here that is not in the registry: lift elements of the quotient, evaluate a word on the lifts (a commutator, a square, a $p$-th power, $u^n$), and show the value does not depend on the lifts, so that it is an invariant of the extension. It is the common step of item 1 of [[grp.extensions.commutator-pairing]], item 1 of [[grp.extensions.central-extensions-of-c2-by-v4]], [[grp.extensions.h2-of-cyclic]], and Exercises 11 and 15. It is proposed for the registry by this cluster.

## Connections

- **What the lesson uses.** The classification of extensions with abelian kernel by $H^2$ ([[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]]), specialised to the trivial action; the cyclic case [[grp.extensions.h2-of-cyclic]]; the splitting criteria of [[lesson.grp.extensions.split-extensions]]; and the commutator identities of [[grp.solvable.commutator-identities]].
- **What it specialises.** A central extension is an extension with abelian kernel and trivial action, so its classes are $H^2(Q, A)$ for that action. The theorem on cyclic quotients is [[grp.extensions.h2-of-cyclic]] with $A^Q = A$ and $N(a) = na$.
- **What it generalises.** Item 2 of the theorem on cyclic quotients contains [[grp.cosets.quotient-by-centre-cyclic]] (take $\iota(A) = Z(G)$). The commutator pairing with $A = Z(G)$ is the pairing of a group of class two ([[grp.pgroups.class-two-commutator-pairing]], [[grp.nilpotent.class-two-commutator-pairing]]).
- **What uses it.** Exercise 15 and the classification of groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]) sort central extensions of $C_p$ by $C_p \times C_p$. The study of $G'$ when $Z(G)$ has finite index, [[grp.extensions.schur-centre-finite-index]], starts from the fact that commutators depend only on cosets of the centre, which is item 1 of Proof A without the abelian quotient. The non-split central extension $SU(2) \to SO(3)$ and its finite pieces, such as $SL_2(\mathbb{F}_3)$ over $A_4$ in Exercise 6, are in [[grp.linear.finite-subgroups-of-su2]].
- **What it is easily confused with.** An abelian quotient over a central kernel does not make the middle group abelian; the pairing does not determine the class; abelian kernel and abelian quotient do not make an extension central or split; squares of lifts need not be additive. Each is a false statement above with a witness. A split extension is a direct product only when it is central ([[grp.extensions.false-split-means-direct]]).
- No connection was looked for outside group theory, apart from the remark on quadratic forms over $\mathbb{F}_2$, which are the subject of the theorem on $C_2$ by $V_4$.

## Check record

Written on 5 December 2026 and attacked twice the same day. Round 1 read the whole lesson, so every unit is marked `attacked`; round 2 read the seven units changed after round 1. The units whose every concrete claim the script asserts are also marked `script`. No unit is disputed. The changes made after round 2, in three units, were not attacked again.

**Script.** `checks/central_extensions.py` asserts every concrete claim of the units marked `script`: the pair (the quotients, the commutators and squares of lifts in $C_4 \times C_2$ and $Q_8$, and the absence of complements); the two examples (the centres of $D_4$, $Q_8$ and $S_3$; the number of classes with kernel $C_m$ and quotient $C_n$ for eight pairs $(m, n)$, by brute force over normalised cocycles, and the middle groups for $C_2$ by $C_2$, $C_3$ by $C_3$ and $C_2$ by $C_4$); the theorem on $C_2$ by $V_4$ (16 cocycles, all bilinear; 2 coboundaries; 8 classes; for each class the squares of lifts, the polar identity, the middle group and the counts 1, 3, 3, 1) and its two proofs (the factor set of the section $u_1^{x_1} u_2^{x_2}$, the parametrisation by $(\alpha, \beta, p, r)$, the count of homomorphisms, the diagonal map, the elements of order $4$, and the remark that for kernel $C_2$ and quotient $C_4$ both bilinear maps are coboundaries); the five false statements with their witnesses and the least-order checks in $S_3$ and $D_4$ (and, for the false statement on squares of lifts, that all eight central extensions of $C_2$ by $V_4$ have order $8$ and that $q_E$ is additive exactly when the middle group is abelian; and, for the false statement without centrality, the identity $[g, h\, \iota(b)] = [g, h] \cdot h\, (g\, \iota(b)\, g^{-1} \iota(b)^{-1})\, h^{-1}$ for all $g, h \in D_4$ and $\iota(b) \in \langle r \rangle$, with the extra factor trivial exactly when $\iota(b)$ commutes with $g$, and that in $C_2 \times S_3$ the commutator depends only on the images in $S_3$); and the answers of Exercises 2, 3 (for $p = 2, 3, 5$), 4, 5, 6 and 7. It also checks instances only, which do not earn the mark `script`: items 4 and 6 of the commutator pairing on all eight classes of $C_2$ by $V_4$ and every normalised section; Exercise 15 for $p = 3$ (the $3^9$ cocycles found by linear algebra over $\mathbb{F}_3$, the $729$ coboundaries, the $27$ values of $(c_E, P)$, $P$ additive for every cocycle, and the counts $1, 8, 2, 16$ by building the $27$ groups, and the four orbits of $\operatorname{GL}_2(\mathbb{F}_3) \times \mathbb{F}_3^\times$ on the invariants in part (d); and for $p = 2$ in part (d), the $8 = 2 \cdot 4$ classes, sorted by the form alone, with $q_E$ additive exactly when $c_E = 0$, the four classes with $c_E = 0$ having as $q_E$ exactly the four homomorphisms and the other four having a $q_E$ that is not one, and the counts $1, 3, 3, 1$ against $1, 3, 1, 3$ from the formulas of the table); the contrast without centrality in Exercise 8; the conclusions of Exercises 12 and 13 for $D_4$, $Q_8$ and the Heisenberg group of order $27$; and part (b) of Exercise 14.

Not checked by script: the general theorems and their proofs, and Exercises 1, 8, 9, 10, 11, 12, 13, 14 and 15 as proofs.

### Attack round 1 (5 December 2026)

The attacker read the whole lesson, re-derived every proof and solution by hand, and recomputed in its own scripts the cocycles, coboundaries and classes of $C_2$ by $V_4$, the parametrisation of Proof B, the factor set of the section $u_1^{x_1} u_2^{x_2}$, the remark on $C_2$ by $C_4$, the whole of Exercise 15 for $p = 3$, the Heisenberg group for $p = 2, 3, 5$, $SL_2(\mathbb{F}_3)$, the dicyclic group, $D_4$, Exercise 5, the three cocycle-identity instances of Proof B of the pairing, and the proofs of Exercises 8, 10, 11, 12 and 14. It found one error, in a sentence of Exercise 15(d), and no failing proof. It raised seven objections: one *error*, one *gap*, one *unclear* and four *nits*. All seven were checked and accepted; all are fixed, and none is open.

1. [[x.grp.extensions.central-extensions.15]], error: part (d) said that for $p = 2$ "the classes number $8$, not $2 \cdot 4$", but $2 \cdot 4 = 8$; what changes is not the number of classes but their parametrisation. *Fixed:* part (d) now says the number is still $8 = p^3 = |\operatorname{Alt}| \cdot |\operatorname{Hom}|$, that the classes are no longer the pairs $(c_E, P)$ because $P = q_E$ is not a homomorphism, and that the form alone sorts them; it adds that the counts of middle groups become $1, 3, 3, 1$ where the formulas of the table would give $1, 3, 1, 3$. The script asserts these claims for $p = 2$.
2. [[x.grp.extensions.central-extensions.09]], gap: lines C and D did not depend on B and C, so other orders (A, D, B, C, E and others) were also correct proofs, and a rule-marked answer could be wrongly failed. *Fixed:* line C now expands "the commutator of line B" and line D works "in the first factor of line C", so A, B, C, D, E is the only order; the solution says why.
3. [[grp.extensions.pair-q8-and-c4xc2-over-c2]], unclear: "doubling a lift tells the cosets apart" was wrong, since the cosets of $(1,0)$ and $(1,1)$ both double to $(2,0)$. *Fixed:* the sentence now says that doubling gives an element of $K$ depending only on the coset, and that it separates the coset of $(0,1)$ from the other two but not those two from each other. The script asserts the doubling map on cosets.
4. [[x.grp.extensions.central-extensions.13]], nit: the solution wrote $w^{ab'}$ with $a, b' \in \mathbb{F}_p$ before proving $w^p = e$. *Fixed:* $w^p = e$ is proved first, the coordinates are taken as integers, and the solution notes that $w^{ab' - a'b}$ does not depend on the integers chosen.
5. [[grp.extensions.false-commutator-of-lifts-without-centrality]], nit: "changes $[g, h]$ by a conjugate of $\iota(b)$ times $\iota(b)^{-1}$" was not exact. *Fixed:* the step now gives $[g, h\, \iota(b)] = [g, h] \cdot h\, (g\, \iota(b)\, g^{-1} \iota(b)^{-1})\, h^{-1}$, says the extra factor is $e$ exactly when $\iota(b)$ commutes with $g$, and evaluates it in the witness ($r^2$). The script asserts the identity on all of $D_4$.
6. [[grp.extensions.false-squares-of-lifts-additive]], nit: the $D_4$ witness did not say which identification of $D_4 / Z$ with $\mathbb{F}_2^2$ is meant. *Fixed:* it now says $\bar r \mapsto e_1$, $\bar s \mapsto e_2$; the script asserts the three values.
7. The comparison paragraph after [[grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles]], nit: it said that $p$-th powers sort the central extensions of $C_p$ by $C_p \times C_p$ for odd $p$, but they need the commutator pairing as well, since $P$ is then additive and does not determine $c_E$. *Fixed:* the sentence now says "together with the commutator pairing" and why the pair is needed.

Changed after round 1, and not yet re-attacked: [[grp.extensions.pair-q8-and-c4xc2-over-c2]], [[grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles]] (the comparison paragraph), [[grp.extensions.false-squares-of-lifts-additive]], [[grp.extensions.false-commutator-of-lifts-without-centrality]], [[x.grp.extensions.central-extensions.09]], [[x.grp.extensions.central-extensions.13]] and [[x.grp.extensions.central-extensions.15]], with the front matter and this Check record.

### Attack round 2 (5 December 2026)

Round 2 examined the seven units changed after round 1: [[grp.extensions.pair-q8-and-c4xc2-over-c2]], [[grp.extensions.central-extensions-of-c2-by-v4.proof-enumerate-the-cocycles]] with the comparison paragraph after it, [[grp.extensions.false-squares-of-lifts-additive]], [[grp.extensions.false-commutator-of-lifts-without-centrality]], [[x.grp.extensions.central-extensions.09]], [[x.grp.extensions.central-extensions.13]] and [[x.grp.extensions.central-extensions.15]]; it read the statement of [[grp.extensions.central-extensions-of-c2-by-v4]], the statement and Proof A of [[grp.extensions.commutator-pairing]], the definition and this record for reference only. It found all seven round-1 objections resolved, re-derived Proof B of the theorem on $C_2$ by $V_4$ and the solutions of Exercises 9 and 13, and recomputed Exercise 15(b) for $p = 3$ and $p = 5$. It raised four new objections: one *gap*, two *unclear* and one *nit*. All four were checked and accepted; all are fixed, and none is open.

1. [[x.grp.extensions.central-extensions.15]], gap: part (b) counted $p^3$ classes from "the pair determines the class" and "every pair occurs", without showing that equivalent extensions have the same pair; part (a) showed only that $P$ does not depend on the lift inside one extension. *Fixed:* part (b) now says that both are invariants of the class, $c_E$ by item 5 of the commutator pairing and $P$ because a morphism of extensions carries lifts to lifts and $p$-th powers to $p$-th powers and is the identity on the kernel, so that classes and pairs correspond one to one.
2. [[x.grp.extensions.central-extensions.15]], unclear: part (d) read as saying that $q_E$ is never a homomorphism for $p = 2$, while it is one exactly when $c_E = 0$. *Fixed:* part (d) now says that $q_E$ is additive only when $c_E = 0$, that the four classes with $c_E = 0$ are the pairs $(0, P)$ with $P$ one of the four homomorphisms, and that for the four with $c_E \ne 0$, $q_E$ is not a homomorphism. The script asserts both halves for $p = 2$.
3. [[grp.extensions.false-commutator-of-lifts-without-centrality]], unclear: "Proof A, item 1" was ambiguous (three proofs in the lesson are called Proof A), and the first half of that item uses that $Q$ is abelian, which fails for $S_3$. *Fixed:* the sentence now cites [[grp.extensions.commutator-pairing.proof-change-lifts-by-central-elements]] by id and says that only its second half, changing lifts by central elements, is used, and that this half does not need $Q$ abelian.
4. [[grp.extensions.false-squares-of-lifts-additive]], nit: "Order $8$ is the least" was vacuous, since every central extension of $C_2$ by $V_4$ has order $8$, and the reason given did not bear on the order. *Fixed:* the sentence now says that every such extension has order $8$, so no smaller witness can exist, and that the witnesses are exactly those with non-abelian middle group. The script asserts both. The count in the Techniques section changed with it: least orders are now claimed in three of the five false statements.

Changed after round 2, and not attacked again: [[x.grp.extensions.central-extensions.15]] (parts (b) and (d)), [[grp.extensions.false-commutator-of-lifts-without-centrality]] (the witness paragraph), [[grp.extensions.false-squares-of-lifts-additive]] (the last sentence of the witness), with the sentence on least orders in the Techniques section, the front matter and this record.
