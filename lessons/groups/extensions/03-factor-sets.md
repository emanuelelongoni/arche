---
id: lesson.grp.extensions.factor-sets
title: Factor sets and the second cohomology group for an abelian kernel
cluster: grp.extensions
state: draft
assumes:
  - id: grp.extensions.extension
    reason: Every theorem is about extensions of an abelian group A by a group Q, and the bijection of the main theorem is onto equivalence classes in the sense defined there.
  - id: grp.extensions.outer-action
    reason: Item 4 gives the action of Q on an abelian kernel by conjugation by lifts; the factor-set theorem is stated for a fixed action, and its proof uses item 5 (equivalent extensions have the same action).
  - id: grp.extensions.equivalence-is-isomorphism
    reason: The proof of injectivity in the factor-set theorem builds a morphism of extensions; the five lemma makes it an isomorphism and shows that equivalence is symmetric, so that "equivalence class" makes sense.
  - id: grp.extensions.section
    reason: Factor sets are defined from normalised sections; the proof uses that two sections over the same point differ by an element of the kernel.
  - id: grp.extensions.split-extension
    reason: The theorem on the zero class is a criterion for this definition.
  - id: grp.extensions.split-iff-complement
    reason: Proof A for cyclic quotients shows splitting by exhibiting a complement; the solution of Exercise 15 turns a splitting into a subgroup isomorphic to the quotient.
  - id: grp.extensions.free-quotient-splits
    reason: The remark after the theorem on cyclic quotients deduces H^2(Z, A) = 0 from it.
  - id: grp.homs.first-isomorphism
    reason: Both proofs for cyclic quotients pass from a surjective homomorphism with kernel B^2 (or N(A)) to an isomorphism of quotients.
  - id: grp.products.semidirect-product
    reason: The zero class is the class of the semidirect product, whose multiplication (n, h)(m, k) = (n f(h)(m), hk) is the product of the group built from the zero cocycle.
  - id: grp.order.well-defined-map
    reason: The class of an extension is defined through a choice of section, and the proofs check that it does not depend on the choice.
  - id: grp.homs.aut-of-cyclic
    reason: The false statements on non-zero factor sets and on counting groups (Aut(C_2) trivial, Aut(C_3) = C_2) and Exercises 4, 14 and 15 list the actions of a cyclic group on a finite cyclic kernel through the automorphisms a -> ua of Z/m with u a unit. (Exercise 3 needs the automorphisms of Z, which its solution finds directly.)
  - id: grp.zoo.q8
    reason: Case 2 of the opening pair computes with the multiplication of Q_8, and Exercise 10 uses that Q_8 is not abelian.
  - id: grp.classification.order-8
    reason: The solution of Exercise 2 names groups of order 8 by their numbers of involutions and elements of order 4, and needs the list of the five groups for that.
  - id: grp.zoo.dn
    reason: The example of a cyclic kernel inverted by C_2 identifies the split class with the dihedral group.
  - id: grp.zoo.dicn
    reason: The same example identifies the other class, for even m, with the dicyclic group; Exercise 15 names the dicyclic group of order 12.
  - id: grp.zoo.infinite-dihedral
    reason: The solution of Exercise 3 identifies the split extension of Z by C_2 with the sign action as the infinite dihedral group.
  - id: grp.cosets.lagrange
    reason: The solutions of Exercises 5 and 13 use that the order of an element, and of a subgroup or image, divides the order of a finite group.
techniques: [tech.choose-a-section-and-measure-its-failure, tech.evaluate-a-product-two-ways, tech.check-well-definedness, tech.take-an-outside-element-and-find-its-relations, tech.distinguish-by-an-invariant, tech.bezout-on-exponents, tech.tabulate-and-guess, tech.diagonalise-the-relation-matrix, tech.search-the-small-groups-first]
connections:
  - from: grp.extensions.split-iff-class-zero
    rel: specialises
    to: grp.extensions.factor-set
    reason: The split extensions with a given action form the single class 0 of the bijection between equivalence classes and H^2(Q, A).
  - from: grp.extensions.group-from-cocycle
    rel: generalises
    to: grp.products.semidirect-product
    reason: For the zero cocycle the product (a, x)(b, y) = (a + x.b + f(x, y), xy) is the multiplication of the semidirect product A x| Q.
  - from: grp.extensions.factor-set
    rel: uses
    to: grp.extensions.outer-action
    reason: The cocycle identity has an action term x.f(y, z), and the action is the one item 4 of the outer-action theorem attaches to an extension with abelian kernel.
  - from: grp.extensions.central-extension
    rel: specialises
    to: grp.extensions.factor-set
    reason: A central extension is an extension with abelian kernel and trivial action, so its classes are H^2(Q, A) for the trivial action and the cocycle identity loses its action term.
  - from: grp.extensions.complements-and-h1
    rel: same-idea-as
    to: grp.extensions.factor-set
    reason: Both measure a section by how far it is from a homomorphism; there a homomorphic section is changed by a function c with dc = 0 (a derivation), here a section is changed by any c, which adds dc to the factor set.
  - from: grp.extensions.h2-of-cyclic
    rel: illuminates
    to: grp.pgroups.cyclic-maximal-subgroup
    reason: Exercise 14 lists the groups of order 16 with a cyclic subgroup of index 2 as the classes in H^2(C_2, C_8) under the four actions.
checks:
  scripts: [checks/factor_sets.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 9 changed units, the introduction and the changed front-matter reasons; the round-2 fixes were not re-attacked"}
---

# Factor sets and the second cohomology group for an abelian kernel

Throughout, $Q$ is a group with identity $e$, and $A$ is an abelian group written additively, with zero $0$. An extension of $A$ by $Q$ is written $1 \to A \xrightarrow{\iota} G \xrightarrow{\pi} Q \to 1$, with kernel $A$ and quotient $Q$ ([[grp.extensions.extension]]); some books call the same thing an extension of $Q$ by $A$. The middle group $G$ is written multiplicatively. Since $\iota$ is a homomorphism, $\iota(a)\iota(b) = \iota(a + b)$, and sums in $A$ become products in $G$; since it is injective, an element of $\iota(A)$ names exactly one element of $A$. The steps of the proofs in the Proofs section always write $\iota$. Elsewhere (in the *Idea* lines of proofs, the false statements, the solutions of exercises and the commentary) a shorthand is used in both directions. Inside $G$, an element $a \in A$ sometimes stands for $\iota(a)$, with sums in $A$ written as products in $G$: for instance $u^2 = a$ means $u^2 = \iota(a)$, and $u\, b\, u^{-1} = t \cdot b$ means $u\, \iota(b)\, u^{-1} = \iota(t \cdot b)$. Conversely, an element of $\iota(A)$ is sometimes written additively, as the element of $A$ it names, and $\iota(A)$ itself is sometimes written $A$: for instance $2u^2 = 0$ means $u^4 = e$ when $u^2 \in \iota(A)$, and $G = A \cup uA$ means $G = \iota(A) \cup u\,\iota(A)$.

By item 4 of [[grp.extensions.outer-action]], an extension with abelian kernel has an *action*: for $x \in Q$ and any $g \in G$ with $\pi(g) = x$,

$$\iota(x \cdot a) = g\, \iota(a)\, g^{-1} ,$$

and $x \cdot a$ does not depend on the lift $g$ chosen. This is an action of $Q$ on $A$ by automorphisms.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-carry-and-quaternion-signs check=attacked,script -->
**Two multiplication tables with a correction term.**

*Case 1: adding two-digit numbers.* Let $G = \mathbb{Z}/100$, let $A = \lbrace 0, 10, 20, \dots, 90 \rbrace$ be the subgroup of multiples of $10$, and let $Q = G/A$. Two residues lie in the same coset of $A$ exactly when they have the same last digit, so $Q$ is the group $\mathbb{Z}/10$ of last digits. Choose a representative of each coset: the digit $x \in \lbrace 0, 1, \dots, 9 \rbrace$ itself, and call it $s(x)$. Adding two representatives gives a number with the right last digit, but not always a representative:

$$s(x) + s(y) = s(x + y \bmod 10) + f(x, y), \qquad f(x, y) = \begin{cases} 0 & \text{if } x + y \le 9, \\ 10 & \text{if } x + y \ge 10 . \end{cases}$$

For instance $s(7) + s(5) = 12 = s(2) + 10$ and $s(3) + s(4) = 7 = s(7) + 0$. The correction $f(x, y)$ lies in $A$: it is the carry of school arithmetic.

*Case 2: the quaternion group.* Let $G = Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ ([[grp.zoo.q8]]), with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$. Let $A = \lbrace 1, -1 \rbrace$, the centre. The quotient $Q = G/A$ has four elements, the cosets $\bar 1, \bar\imath, \bar\jmath, \bar k$, and each squares to $\bar 1$, so $Q \cong V_4$. Choose the representatives $s(\bar 1) = 1$, $s(\bar\imath) = i$, $s(\bar\jmath) = j$, $s(\bar k) = k$. Then

$$s(x)\, s(y) = f(x, y)\, s(xy), \qquad f(x, y) \in \lbrace 1, -1 \rbrace ,$$

with the signs $f$ given by this table (row $x$, column $y$):

| $f(x,y)$ | $\bar 1$ | $\bar\imath$ | $\bar\jmath$ | $\bar k$ |
|---|---|---|---|---|
| $\bar 1$ | $+$ | $+$ | $+$ | $+$ |
| $\bar\imath$ | $+$ | $-$ | $+$ | $-$ |
| $\bar\jmath$ | $+$ | $-$ | $-$ | $+$ |
| $\bar k$ | $+$ | $+$ | $-$ | $-$ |

For instance $s(\bar\jmath)s(\bar\imath) = ji = -k = (-1)\, s(\bar k)$. The table is not symmetric: $f(\bar\imath, \bar\jmath) = +1$ and $f(\bar\jmath, \bar\imath) = -1$.

**Prompt.** In each case the chosen representatives multiply as the quotient does, up to a correction lying in the subgroup $A$. Can the corrections be any function at all? Compute $\big(s(x)s(y)\big)s(z)$ and $s(x)\big(s(y)s(z)\big)$ in terms of corrections and compare. In which case does it matter in what order the factors are written?

<details>
<summary>What the two cases share</summary>

In both cases the representatives multiply as in the quotient up to a correction in the kernel: $s(x) s(y) = f(x, y)\, s(xy)$. The corrections are not arbitrary. Multiplying three representatives in two ways gives, in Case 1,

$$\big(s(x) + s(y)\big) + s(z) = s(x + y + z) + f(x, y) + f(x + y, z), \qquad s(x) + \big(s(y) + s(z)\big) = s(x + y + z) + f(y, z) + f(x, y + z),$$

with sums in $Q$ taken modulo $10$, so associativity forces $f(y, z) + f(x, y + z) = f(x, y) + f(x + y, z)$: both sides count the carries in adding three digits. In Case 2 the same computation gives $f(y, z)\, f(x, yz) = f(x, y)\, f(xy, z)$, because $A$ is central, so a sign can be moved to the front past any factor. The general case, where $A$ need not be central, adds one twist: a correction $f(y, z)$ that has to be moved past $s(x)$ is changed by conjugation by $s(x)$. That identity, with the twist, is [[grp.extensions.factor-set]].

The order of the factors matters in Case 2: $f$ is not symmetric, and that is where $Q_8$ fails to be abelian, since $s(\bar\imath) s(\bar\jmath)$ and $s(\bar\jmath) s(\bar\imath)$ differ by $f(\bar\imath,\bar\jmath) f(\bar\jmath,\bar\imath)^{-1} = -1$. In Case 1 everything commutes and $f$ is symmetric. The lesson on central extensions takes up that difference ([[grp.extensions.commutator-pairing]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.two-cocycle check=attacked -->
**Definition and proposition (cocycles, coboundaries and $H^2$).** A *$Q$-module* is an abelian group $A$ together with an action of $Q$ on $A$ by automorphisms: $e \cdot a = a$, $(xy) \cdot a = x \cdot (y \cdot a)$ and $x \cdot (a + b) = x \cdot a + x \cdot b$ for $x, y \in Q$ and $a, b \in A$. Equivalently, a homomorphism $Q \to \operatorname{Aut}(A)$. The *trivial* action has $x \cdot a = a$ for all $x$ and $a$.

For a $Q$-module $A$:

1. A *normalised $1$-cochain* is a function $c \colon Q \to A$ with $c(e) = 0$. They form an abelian group $C^1(Q, A)$ under pointwise addition.
2. A *normalised $2$-cocycle* is a function $f \colon Q \times Q \to A$ with $f(e, y) = f(x, e) = 0$ for all $x, y$, satisfying the *cocycle identity*

   $$x \cdot f(y, z) + f(x, yz) = f(x, y) + f(xy, z) \qquad \text{for all } x, y, z \in Q .$$

   They form a subgroup $Z^2(Q, A)$ of the group of all functions $Q \times Q \to A$ under pointwise addition.
3. For $c \in C^1(Q, A)$, its *coboundary* is $(dc)(x, y) = c(x) + x \cdot c(y) - c(xy)$. Then $dc \in Z^2(Q, A)$, and $d \colon C^1(Q, A) \to Z^2(Q, A)$ is a homomorphism. Its image $B^2(Q, A)$ is the group of *normalised $2$-coboundaries*.
4. The *second cohomology group* is the quotient $H^2(Q, A) = Z^2(Q, A) / B^2(Q, A)$. Two cocycles in the same coset are *cohomologous*; the coset of $f$ is its *class* $[f]$.
5. *Normalised and unnormalised.* Many books define $H^2(Q, A)$ with all functions $Q \times Q \to A$ that satisfy the cocycle identity, modulo the coboundaries $dc$ of all functions $c \colon Q \to A$. That gives the same group: every such cocycle is cohomologous, in that sense, to a normalised one, and a normalised cocycle is the coboundary of some function exactly when it is the coboundary of a normalised one. So sending the class of a normalised cocycle to its class among all cocycles is an isomorphism. This lesson uses only normalised cocycles and cochains.

Everything depends on the action, and the notation hides it: the same groups $Q$ and $A$ with two different actions can have different $H^2$ ([[grp.extensions.false-h2-ignores-the-action]]).

<!-- unit: kind=theorem id=grp.extensions.factor-set check=attacked -->
**Theorem (factor sets).** Let $E = (G, \iota, \pi)$ be an extension of an abelian group $A$ by $Q$, and make $A$ a $Q$-module by the action of $E$. For a normalised section $s$ of $E$ ([[grp.extensions.section]]) define its *factor set* $f_s \colon Q \times Q \to A$ by

$$\iota\big(f_s(x, y)\big) = s(x)\, s(y)\, s(xy)^{-1} .$$

1. $f_s$ is a normalised $2$-cocycle.
2. If $s'$ is another normalised section, there is exactly one $c \in C^1(Q, A)$ with $s'(x) = \iota(c(x))\, s(x)$ for all $x$, and $f_{s'} = f_s + dc$. So the class $[E] = [f_s] \in H^2(Q, A)$ does not depend on the section. Conversely, for every $c \in C^1(Q, A)$, the rule $s'(x) = \iota(c(x))\, s(x)$ defines a normalised section.
3. Equivalent extensions of $A$ by $Q$ have the same action and the same class.
4. Fix a $Q$-module $A$. The rule $E \mapsto [E]$ induces a bijection from the set of equivalence classes of extensions of $A$ by $Q$ whose action is the given one onto $H^2(Q, A)$.

The hypothesis that $A$ is abelian is what gives an action at all. For a non-abelian kernel, conjugation by $s(x)$ depends on the choice of $s(x)$, and $x \mapsto$ (conjugation by $s(x)$) need not be a homomorphism ([[grp.extensions.false-lifts-give-an-action]]); the theory of this lesson does not apply as stated.

<!-- unit: kind=theorem id=grp.extensions.group-from-cocycle check=attacked -->
**Theorem (the group of a cocycle).** Let $A$ be a $Q$-module and $f \colon Q \times Q \to A$ a function with $f(e, y) = f(x, e) = 0$ for all $x, y$. On the set $A \times Q$ define

$$(a, x)(b, y) = \big(a + x \cdot b + f(x, y),\ xy\big) .$$

1. This product is associative if and only if $f$ satisfies the cocycle identity.
2. If $f \in Z^2(Q, A)$, the set $A \times Q$ with this product is a group $G_f$, with identity $(0, e)$ and inverse $(a, x)^{-1} = \big({-x^{-1}} \cdot a - f(x^{-1}, x),\ x^{-1}\big)$.
3. With $\iota(a) = (a, e)$ and $\pi(a, x) = x$, $G_f$ is an extension of $A$ by $Q$ whose action is the given one, and $s(x) = (0, x)$ is a normalised section with factor set $f_s = f$. Every element of $G_f$ is $(a, x) = \iota(a)\, s(x)$.

For $f = 0$ the product is $(a, x)(b, y) = (a + x \cdot b, xy)$, the semidirect product $A \rtimes Q$ of [[grp.products.semidirect-product]].

<!-- unit: kind=theorem id=grp.extensions.split-iff-class-zero check=attacked -->
**Theorem (split means class zero).** Let $E$ be an extension of an abelian group $A$ by $Q$, with its action, and let $s$ be a normalised section. For $c \in C^1(Q, A)$, the section $x \mapsto \iota(c(x))\, s(x)$ is a homomorphism if and only if $dc = -f_s$. Consequently $E$ splits ([[grp.extensions.split-extension]]) if and only if $[E] = 0$ in $H^2(Q, A)$. The extensions with a given action that split are exactly those equivalent to the standard extension $1 \to A \to A \rtimes Q \to Q \to 1$, whose class is $0$.

<!-- unit: kind=theorem id=grp.extensions.h2-of-cyclic check=attacked -->
**Theorem ($H^2$ of a finite cyclic group).** Let $Q = \langle t \rangle$ be cyclic of finite order $n$, and let $A$ be a $Q$-module. Put

$$A^Q = \lbrace a \in A : t \cdot a = a \rbrace, \qquad N(a) = a + t \cdot a + t^2 \cdot a + \cdots + t^{n-1} \cdot a .$$

$A^Q$ is the set of elements fixed by all of $Q$, a subgroup; $N \colon A \to A$ is a homomorphism, and $N(A) \le A^Q$.

1. Let $E = (G, \iota, \pi)$ be an extension of $A$ by $Q$ with the given action, and $u \in G$ with $\pi(u) = t$. Then $u^n = \iota(a_u)$ for an element $a_u \in A^Q$. Replacing $u$ by another lift $\iota(b)\, u$ replaces $a_u$ by $a_u + N(b)$. So the coset $a_u + N(A)$ depends only on $E$.
2. The map $Z^2(Q, A) \to A^Q / N(A)$, $f \mapsto \sum_{k=1}^{n-1} f(t^k, t) + N(A)$, is a surjective homomorphism with kernel $B^2(Q, A)$. So it induces an isomorphism

   $$H^2(Q, A) \cong A^Q / N(A) .$$

   It sends the class of an extension $E$ to the coset $a_u + N(A)$ of item 1.
3. For $a \in A^Q$ the *carry cocycle* $f_a(t^i, t^j) = a$ if $i + j \ge n$ and $0$ if $i + j < n$ (for $0 \le i, j \le n - 1$) is a normalised $2$-cocycle, it corresponds to $a + N(A)$, and $f_a + f_b = f_{a + b}$. Every class in $H^2(Q, A)$ is $[f_a]$ for some $a \in A^Q$, and $[f_a] = [f_b]$ if and only if $a - b \in N(A)$.

For an infinite cyclic group $Q$ every extension splits ([[grp.extensions.free-quotient-splits]]), so $H^2(Q, A) = 0$ for every $Q$-module $A$.

## Proofs

<!-- unit: kind=proof id=grp.extensions.two-cocycle.proof-everything-is-additive of=grp.extensions.two-cocycle check=attacked -->
**Proof that $Z^2$ is a group, that $d$ lands in it, and that normalised $H^2$ is the usual $H^2$.**

*Idea.* Every condition in the definition is a sum of terms each of which is additive in $f$ or in $c$, because each $x$ acts by an automorphism; the rest is one expansion. For item 5, the cocycle identity at triples containing $e$ fixes $f(e, y)$ and $f(x, e)$ in terms of $f(e, e)$, and subtracting $d$ of a constant function normalises $f$.

*$C^1(Q, A)$ and $Z^2(Q, A)$ are groups.* The functions $Q \to A$, and the functions $Q \times Q \to A$, form abelian groups under pointwise addition, because $A$ does. The conditions $c(e) = 0$ and $f(e, y) = f(x, e) = 0$ hold for $0$ and are preserved by sums and negatives. If $f$ and $g$ satisfy the cocycle identity, so does $f - g$: each $x$ acts by an automorphism, so $x \cdot (f - g)(y, z) = x \cdot f(y, z) - x \cdot g(y, z)$, and subtracting the identity for $g$ from the identity for $f$ gives the identity for $f - g$. By the subgroup test, $Z^2(Q, A)$ is a subgroup.

*$dc$ is normalised.* $(dc)(e, y) = c(e) + e \cdot c(y) - c(y) = 0$, since $c(e) = 0$ and $e$ acts as the identity; $(dc)(x, e) = c(x) + x \cdot 0 - c(x) = 0$.

*$dc$ satisfies the cocycle identity.* Expand both sides, using $x \cdot (y \cdot a) = (xy) \cdot a$ and additivity of the action:

$$\begin{aligned} x \cdot (dc)(y, z) + (dc)(x, yz) &= x \cdot c(y) + xy \cdot c(z) - x \cdot c(yz) + c(x) + x \cdot c(yz) - c(xyz) \\ &= c(x) + x \cdot c(y) + xy \cdot c(z) - c(xyz), \\ (dc)(x, y) + (dc)(xy, z) &= c(x) + x \cdot c(y) - c(xy) + c(xy) + xy \cdot c(z) - c(xyz) \\ &= c(x) + x \cdot c(y) + xy \cdot c(z) - c(xyz) . \end{aligned}$$

*$d$ is a homomorphism.* $(d(c + c'))(x, y) = (dc)(x, y) + (dc')(x, y)$ because $x \cdot (c(y) + c'(y)) = x \cdot c(y) + x \cdot c'(y)$.

So $B^2(Q, A)$, the image of a homomorphism, is a subgroup of the abelian group $Z^2(Q, A)$, and the quotient $H^2(Q, A)$ is an abelian group.

*Item 5: normalised and unnormalised.* Write $Z^2_{\mathrm{all}}$ for the group of all functions $Q \times Q \to A$ satisfying the cocycle identity (a group by the argument above for $Z^2$, without the normalisation) and $B^2_{\mathrm{all}}$ for the set of the $dc$ with $c$ any function $Q \to A$. The expansion above and the proof that $d$ is a homomorphism do not use $c(e) = 0$, so $d$ is a homomorphism from all functions $Q \to A$ to $Z^2_{\mathrm{all}}$, and $B^2_{\mathrm{all}}$, its image, is a subgroup of $Z^2_{\mathrm{all}}$. Then $Z^2 \le Z^2_{\mathrm{all}}$ and $B^2 \le B^2_{\mathrm{all}}$, so the inclusion $Z^2 \to Z^2_{\mathrm{all}}$ followed by the quotient map to $Z^2_{\mathrm{all}} / B^2_{\mathrm{all}}$ is a homomorphism that is $0$ on $B^2$. It therefore induces a well-defined homomorphism $Z^2 / B^2 \to Z^2_{\mathrm{all}} / B^2_{\mathrm{all}}$, sending $[f]$ to the class of $f$ among all cocycles. It remains to show that it is onto and that its kernel is $0$. Let $f \colon Q \times Q \to A$ be any function satisfying the cocycle identity, and put $a = f(e, e)$. The identity at $(e, e, z)$ reads $f(e, z) + f(e, z) = f(e, e) + f(e, z)$, so $f(e, z) = a$; at $(x, e, e)$ it reads $x \cdot f(e, e) + f(x, e) = f(x, e) + f(x, e)$, so $f(x, e) = x \cdot a$. The coboundary of the constant function $k(x) = a$ is $(dk)(x, y) = a + x \cdot a - a = x \cdot a$, by the same formula as in item 3. So $f - dk$ has $(f - dk)(e, y) = a - e \cdot a = 0$ and $(f - dk)(x, e) = x \cdot a - x \cdot a = 0$: it is normalised, and since $dk \in B^2_{\mathrm{all}} \le Z^2_{\mathrm{all}}$ it satisfies the cocycle identity and is cohomologous to $f$ among all cocycles. So $f - dk \in Z^2$, and the class of $f$ among all cocycles is the image of $[f - dk]$: the homomorphism is onto. For its kernel, let $f \in Z^2$ have class $0$ among all cocycles, that is $f = dc$ for some function $c \colon Q \to A$. Then $0 = f(e, e) = c(e) + e \cdot c(e) - c(e) = c(e)$, so $c$ is normalised and $f \in B^2(Q, A)$. So the kernel is $0$, and the homomorphism is an isomorphism. $\blacksquare$

*Uses.* The subgroup test, that a quotient of an abelian group by a subgroup is a group, and that a homomorphism vanishing on a subgroup induces a homomorphism on the quotient.
*Packaging.* Direct: verification.

<!-- unit: kind=proof id=grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity of=grp.extensions.factor-set check=attacked -->
**Proof of the factor-set theorem: associativity is the cocycle identity.**

*Idea.* Multiply three representatives $s(x)\, s(y)\, s(z)$ in the two possible bracketings. Pushing every correction to the front, past the representatives, turns each correction $a$ that passes $s(x)$ into $x \cdot a$. The two results are equal because $G$ is associative, and their equality is the cocycle identity.

Write $E = (G, \iota, \pi)$. We use one rule throughout. If $\pi(g) = x$, then by the definition of the action

$$g\, \iota(a) = \iota(x \cdot a)\, g \qquad \text{for all } a \in A . \qquad (\dagger)$$

*$f_s$ is well defined.* $\pi\big(s(x)s(y)s(xy)^{-1}\big) = xy(xy)^{-1} = e$, so $s(x)s(y)s(xy)^{-1}$ lies in $\ker \pi = \iota(A)$, and since $\iota$ is injective it is $\iota(a)$ for exactly one $a \in A$. So

$$s(x)\, s(y) = \iota\big(f_s(x, y)\big)\, s(xy) . \qquad (\ast)$$

*Item 1.* Since $s(e) = e$, $f_s(e, y)$ is given by $\iota(f_s(e, y)) = s(y)s(y)^{-1} = e$, so $f_s(e, y) = 0$; likewise $f_s(x, e) = 0$. For the identity, compute $s(x)s(y)s(z)$ twice. Grouping the first two factors and applying $(\ast)$ twice:

$$\big(s(x)s(y)\big)s(z) = \iota(f_s(x, y))\, s(xy)\, s(z) = \iota(f_s(x, y))\, \iota(f_s(xy, z))\, s(xyz) = \iota\big(f_s(x, y) + f_s(xy, z)\big)\, s(xyz) .$$

Grouping the last two, applying $(\ast)$, then $(\dagger)$ with $g = s(x)$, then $(\ast)$ again:

$$s(x)\big(s(y)s(z)\big) = s(x)\, \iota(f_s(y, z))\, s(yz) = \iota(x \cdot f_s(y, z))\, s(x)\, s(yz) = \iota\big(x \cdot f_s(y, z) + f_s(x, yz)\big)\, s(xyz) .$$

$G$ is associative, so the two are equal. Cancelling $s(xyz)$ on the right and using that $\iota$ is injective gives $x \cdot f_s(y, z) + f_s(x, yz) = f_s(x, y) + f_s(xy, z)$.

*Item 2.* $s'(x)$ and $s(x)$ both lie over $x$, so $\pi(s'(x) s(x)^{-1}) = e$ and $s'(x) s(x)^{-1} = \iota(c(x))$ for exactly one $c(x) \in A$. Since $s'(e) = s(e) = e$, $c(e) = 0$, so $c \in C^1(Q, A)$. Conversely, for any $c \in C^1(Q, A)$, the element $\iota(c(x)) s(x)$ lies over $x$ and equals $e$ when $x = e$, so $x \mapsto \iota(c(x)) s(x)$ is a normalised section. Now compute, using $(\dagger)$ to move $\iota(c(y))$ to the left past $s(x)$, then $(\ast)$, and $\iota(c(xy))^{-1} = \iota(-c(xy))$ because $\iota$ is a homomorphism:

$$\begin{aligned} s'(x)\, s'(y)\, s'(xy)^{-1} &= \iota(c(x))\, s(x)\, \iota(c(y))\, s(y)\, s(xy)^{-1}\, \iota(c(xy))^{-1} \\ &= \iota(c(x))\, \iota(x \cdot c(y))\, \iota(f_s(x, y))\, \iota(-c(xy)) \\ &= \iota\big(c(x) + x \cdot c(y) + f_s(x, y) - c(xy)\big) . \end{aligned}$$

So $f_{s'} = f_s + dc$. Any two normalised sections differ in this way, so their factor sets are cohomologous, and $[E] = [f_s]$ does not depend on $s$. This is the check that a definition through a choice does not depend on it ([[grp.order.well-defined-map]]).

*Item 3.* Let $\theta$ be a morphism from $E$ to $E' = (G', \iota', \pi')$, so $\theta \circ \iota = \iota'$ and $\pi' \circ \theta = \pi$. The two extensions have the same action by item 5 of [[grp.extensions.outer-action]]; directly: if $\pi(g) = x$ then $\pi'(\theta(g)) = x$, and $\iota'(x \cdot a) = \theta(g\, \iota(a)\, g^{-1}) = \theta(g)\, \iota'(a)\, \theta(g)^{-1}$, which is the action of $E'$ applied to $a$. Next, $s' = \theta \circ s$ is a normalised section of $E'$, since $\pi' \theta s(x) = \pi s(x) = x$ and $\theta(e) = e$. Applying $\theta$ to $(\ast)$ gives $s'(x) s'(y) = \theta(\iota(f_s(x, y)))\, s'(xy) = \iota'(f_s(x, y))\, s'(xy)$, so $f_{s'} = f_s$ and $[E'] = [E]$. Equivalence is a symmetric relation by [[grp.extensions.equivalence-is-isomorphism]], so the same holds whichever extension the morphism starts from.

*Item 4.* By items 2 and 3, $E \mapsto [E]$ is constant on each equivalence class of extensions with the given action, so it induces a map on the set of classes.

*Surjective.* For $f \in Z^2(Q, A)$, the group $G_f$ of [[grp.extensions.group-from-cocycle]] is an extension of $A$ by $Q$ with the given action and a normalised section with factor set $f$. Its class is $[f]$.

*Injective.* Let $E = (G, \iota, \pi)$ and $E' = (G', \iota', \pi')$ have the given action and $[E] = [E']$. Choose normalised sections $s$ of $E$ and $s'$ of $E'$; then $f_{s'} - f_s = dc$ for some $c \in C^1(Q, A)$. By item 2, $s''(x) = \iota'(-c(x))\, s'(x)$ is a normalised section of $E'$ with factor set $f_{s'} + d(-c) = f_{s'} - dc = f_s$. Write $f = f_s = f_{s''}$. Every $g \in G$ can be written as $\iota(a)\, s(x)$ in exactly one way: $x$ must be $\pi(g)$, and then $g\, s(x)^{-1} \in \ker \pi = \iota(A)$ determines $a$. The same holds in $G'$ with $s''$. Define $\theta \colon G \to G'$ by $\theta(\iota(a) s(x)) = \iota'(a) s''(x)$. In $G$, by $(\dagger)$ and $(\ast)$,

$$\iota(a)\, s(x)\, \iota(b)\, s(y) = \iota(a)\, \iota(x \cdot b)\, s(x)\, s(y) = \iota\big(a + x \cdot b + f(x, y)\big)\, s(xy),$$

and the same computation in $G'$, with the same action and the same $f$, gives $\iota'(a)\, s''(x)\, \iota'(b)\, s''(y) = \iota'\big(a + x \cdot b + f(x, y)\big)\, s''(xy)$. So $\theta$ is a homomorphism. Also $\theta(\iota(a)) = \theta(\iota(a) s(e)) = \iota'(a)$ and $\pi'(\theta(\iota(a) s(x))) = x = \pi(\iota(a) s(x))$. So $\theta$ is a morphism of extensions, and $E$ and $E'$ are equivalent. $\blacksquare$

*Uses.* [[grp.extensions.section]], [[grp.extensions.outer-action]] (items 4 and 5), [[grp.extensions.equivalence-is-isomorphism]], [[grp.extensions.two-cocycle]], [[grp.extensions.group-from-cocycle]] for surjectivity, [[grp.order.well-defined-map]].
*Packaging.* Direct. Item 1 evaluates one product in two ways; item 4 shows a map is well defined, surjective and injective.

<!-- unit: kind=proof id=grp.extensions.group-from-cocycle.proof-expand-both-bracketings of=grp.extensions.group-from-cocycle check=attacked -->
**Proof that a cocycle builds a group.**

*Idea.* The same computation as in item 1 of the factor-set theorem, read backwards: expand both bracketings of a product of three pairs, and the difference between them is exactly the two sides of the cocycle identity.

*Item 1.* For $(a, x), (b, y), (c, z) \in A \times Q$:

$$\begin{aligned} \big((a, x)(b, y)\big)(c, z) &= \big(a + x \cdot b + f(x, y),\ xy\big)(c, z) = \big(a + x \cdot b + f(x, y) + xy \cdot c + f(xy, z),\ xyz\big), \\ (a, x)\big((b, y)(c, z)\big) &= (a, x)\big(b + y \cdot c + f(y, z),\ yz\big) = \big(a + x \cdot b + xy \cdot c + x \cdot f(y, z) + f(x, yz),\ xyz\big), \end{aligned}$$

where the second line uses that $x$ acts additively and $x \cdot (y \cdot c) = (xy) \cdot c$. The two agree exactly when $f(x, y) + f(xy, z) = x \cdot f(y, z) + f(x, yz)$. So the identity for all $x, y, z$ gives associativity, and conversely associativity at $a = b = c = 0$ gives the identity.

*Item 2.* Associativity is item 1. $(0, e)(b, y) = (e \cdot b + f(e, y), y) = (b, y)$ and $(a, x)(0, e) = (a + x \cdot 0 + f(x, e), x) = (a, x)$, by the normalisation. For the inverse, put $w = \big({-x^{-1}} \cdot a - f(x^{-1}, x),\ x^{-1}\big)$. Then

$$w\, (a, x) = \big({-x^{-1}} \cdot a - f(x^{-1}, x) + x^{-1} \cdot a + f(x^{-1}, x),\ e\big) = (0, e),$$

$$(a, x)\, w = \big(a - a - x \cdot f(x^{-1}, x) + f(x, x^{-1}),\ e\big) .$$

The cocycle identity at $(x, x^{-1}, x)$ reads $x \cdot f(x^{-1}, x) + f(x, e) = f(x, x^{-1}) + f(e, x)$, that is $x \cdot f(x^{-1}, x) = f(x, x^{-1})$; so $(a, x)\, w = (0, e)$ as well.

*Item 3.* $\iota(a)\iota(b) = (a + e \cdot b + f(e, e), e) = \iota(a + b)$, so $\iota$ is a homomorphism, and it is injective. $\pi$ is a homomorphism because second coordinates multiply as in $Q$, and it is surjective. $\ker \pi = A \times \lbrace e \rbrace = \iota(A)$. So $G_f$ is an extension of $A$ by $Q$. Next, $\iota(a)(0, x) = (a + f(e, x), x) = (a, x)$, so every element is $\iota(a)\, s(x)$ with $s(x) = (0, x)$. The section $s$ satisfies $\pi(s(x)) = x$ and $s(e) = (0, e)$, the identity. Its factor set: $s(x)s(y) = (f(x, y), xy) = \iota(f(x, y))\, s(xy)$, so $f_s = f$. Finally the action: $s(x)\, \iota(a) = (x \cdot a + f(x, e), x) = (x \cdot a, x) = \iota(x \cdot a)\, s(x)$, so conjugation by the lift $s(x)$ of $x$ sends $\iota(a)$ to $\iota(x \cdot a)$, and the action of the extension is the given one.

For $f = 0$ the product $(a, x)(b, y) = (a + x \cdot b, xy)$ is that of [[grp.products.semidirect-product]] for the homomorphism $Q \to \operatorname{Aut}(A)$ sending $x$ to $a \mapsto x \cdot a$. $\blacksquare$

*Uses.* [[grp.extensions.two-cocycle]] (the cocycle identity), [[grp.extensions.extension]], [[grp.products.semidirect-product]] for the last remark.
*Packaging.* Direct: verification of axioms.

<!-- unit: kind=proof id=grp.extensions.split-iff-class-zero.proof-correct-the-section of=grp.extensions.split-iff-class-zero check=attacked -->
**Proof that split means class zero.**

*Idea.* A section is a homomorphism exactly when its factor set is $0$, and changing the section by $c$ adds $dc$. So a homomorphic section can be reached from $s$ exactly when $-f_s$ is a coboundary.

By item 2 of [[grp.extensions.factor-set]], $s_c(x) = \iota(c(x))\, s(x)$ is a normalised section with factor set $f_s + dc$. By $(\ast)$ in that proof, $s_c(x)\, s_c(y) = \iota\big((f_s + dc)(x, y)\big)\, s_c(xy)$, so $s_c$ is a homomorphism if and only if $(f_s + dc)(x, y) = 0$ for all $x, y$ ($\iota$ is injective), that is, if and only if $dc = -f_s$.

If $E$ splits, it has a homomorphic section $\sigma$, which is normalised ([[grp.extensions.split-extension]]); then $f_\sigma = 0$ and $[E] = [f_\sigma] = 0$. Conversely, if $[E] = 0$ then $f_s = dc_0$ for some $c_0 \in C^1(Q, A)$, and $c = -c_0$ has $dc = -f_s$ because $d$ is a homomorphism ([[grp.extensions.two-cocycle]]); so $s_c$ is a homomorphic section and $E$ splits.

The standard extension $A \to A \rtimes Q \to Q$, with $a \mapsto (a, e)$ and $(a, x) \mapsto x$, is the extension $G_0$ of [[grp.extensions.group-from-cocycle]], whose section $x \mapsto (0, x)$ has factor set $0$; so its class is $0$. By item 4 of [[grp.extensions.factor-set]], the extensions with the given action and class $0$ are exactly those equivalent to it. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.extensions.two-cocycle]], [[grp.extensions.split-extension]].
*Packaging.* Direct, both directions.

<!-- unit: kind=proof id=grp.extensions.h2-of-cyclic.proof-nth-power-of-a-lift of=grp.extensions.h2-of-cyclic check=attacked -->
**Proof A for cyclic quotients: the $n$-th power of a lift.**

*Idea.* A lift $u$ of the generator $t$ has $u^n$ in the kernel, and $u^n$ is the whole of what an extension of $A$ by a cyclic group can hide. Changing the lift changes $u^n$ by a norm; and when $u^n$ is a norm, some lift has $u^n = e$ and generates a complement.

*Preliminaries.* Since $t$ generates $Q$, an element fixed by $t$ is fixed by every $t^k$, by induction on $k$; so $A^Q$ is the set of elements fixed by all of $Q$. It is the kernel of the homomorphism $a \mapsto t \cdot a - a$, so a subgroup. $N$ is a sum of the homomorphisms $a \mapsto t^k \cdot a$, so a homomorphism. And $t \cdot N(a) = t \cdot a + t^2 \cdot a + \cdots + t^n \cdot a = N(a)$, since $t^n \cdot a = e \cdot a = a$ is the term $a$ moved to the end; so $N(A) \le A^Q$.

*Item 1.* $\pi(u^n) = t^n = e$, so $u^n = \iota(a_u)$ for one $a_u \in A$. The element $u$ commutes with $u^n$, and conjugation by $u$, a lift of $t$, sends $\iota(a_u)$ to $\iota(t \cdot a_u)$; so $t \cdot a_u = a_u$. Every other lift of $t$ is $\iota(b)\, u$ with $b \in A$, since lifts of $t$ form the coset $\iota(A)\, u$. By induction on $m \ge 1$,

$$(\iota(b)\, u)^m = \iota\big(b + t \cdot b + \cdots + t^{m-1} \cdot b\big)\, u^m :$$

for $m = 1$ both sides are $\iota(b)\, u$, and for the step multiply by $\iota(b)\, u$ on the right and use $u^m\, \iota(b) = \iota(t^m \cdot b)\, u^m$, which is the rule $(\dagger)$ of the proof of [[grp.extensions.factor-set]], because $u^m$ is a lift of $t^m$. At $m = n$ this gives $a_{\iota(b) u} = a_u + N(b)$. If $\theta$ is a morphism from $E$ to $E'$, then $\theta(u)$ is a lift of $t$ in $E'$ and $\theta(u)^n = \theta(\iota(a_u)) = \iota'(a_u)$. So the coset $a_u + N(A)$ depends only on the equivalence class of $E$.

*The cocycle formula.* Let $s$ be a normalised section of $E$ and $u = s(t)$. By induction on $m$ with $1 \le m \le n$,

$$u^m = \iota\Big(\sum_{k=1}^{m-1} f_s(t^k, t)\Big)\, s(t^m) :$$

for $m = 1$ the sum is empty; for the step, multiply on the right by $u = s(t)$ and use $s(t^m)\, s(t) = \iota(f_s(t^m, t))\, s(t^{m+1})$. At $m = n$, $s(t^n) = s(e) = e$, so $a_u = \Phi(f_s)$, where $\Phi(f) = \sum_{k=1}^{n-1} f(t^k, t)$. Applied to $G_f$ with $s(x) = (0, x)$, whose factor set is $f$, this shows $\Phi(f) \in A^Q$ for every $f \in Z^2(Q, A)$. $\Phi$ is additive in $f$, so $f \mapsto \Phi(f) + N(A)$ is a homomorphism $Z^2(Q, A) \to A^Q / N(A)$, and it sends $f_s$ to the coset of item 1.

*Coboundaries go to $0$.* For $c \in C^1(Q, A)$, the terms $c(t^k) - c(t^{k+1})$ telescope:

$$\Phi(dc) = \sum_{k=1}^{n-1} \big(c(t^k) + t^k \cdot c(t) - c(t^{k+1})\big) = c(t) - c(t^n) + \sum_{k=1}^{n-1} t^k \cdot c(t) = N(c(t)),$$

since $c(t^n) = c(e) = 0$. So $\Phi(B^2) \subseteq N(A)$.

*Only coboundaries go to $0$.* Let $f \in Z^2(Q, A)$ with $\Phi(f) = N(b)$. In $G_f$ the lift $u = (0, t)$ has $u^n = \iota(N(b))$, so the lift $v = \iota(-b)\, u$ has $v^n = \iota(N(b) + N(-b)) = e$. Let $K = \lbrace v^k : 0 \le k \le n - 1 \rbrace$, the cyclic subgroup generated by $v$. $\pi(v^k) = t^k$, and these are distinct for $0 \le k \le n - 1$, so $\pi$ maps $K$ bijectively onto $Q$. Hence $K \cap \iota(A) = \lbrace e \rbrace$, and $K\, \iota(A) = G_f$ because every $g$ has $\pi(g) = \pi(v^k)$ for some $k$, so $g\, v^{-k} \in \iota(A)$. So $K$ is a complement of $\iota(A)$, the extension $G_f$ splits by [[grp.extensions.split-iff-complement]], its class is $0$ by [[grp.extensions.split-iff-class-zero]], and its class is $[f]$ by [[grp.extensions.group-from-cocycle]]. So $f \in B^2(Q, A)$.

*Item 3, and surjectivity.* Write $i \oplus j$ for the remainder of $i + j$ on division by $n$, so that $t^i t^j = t^{i \oplus j}$, and $\kappa(i, j) = 1$ if $i + j \ge n$, $0$ otherwise, so that $i + j = (i \oplus j) + n\, \kappa(i, j)$ for $0 \le i, j \le n - 1$. Then $f_a(t^i, t^j) = \kappa(i, j)\, a$. It is normalised: $\kappa(0, j) = \kappa(i, 0) = 0$. Because $a \in A^Q$, $t^i \cdot f_a(t^j, t^k) = f_a(t^j, t^k)$, so the cocycle identity at $(t^i, t^j, t^k)$ says

$$\kappa(j, k) + \kappa(i, j \oplus k) = \kappa(i, j) + \kappa(i \oplus j, k) .$$

Both sides equal the number of carries, $\lfloor (i + j + k)/n \rfloor$. For the left side, $i + j + k = i + (j \oplus k) + n\,\kappa(j, k) = \big(i \oplus (j \oplus k)\big) + n\big(\kappa(i, j \oplus k) + \kappa(j, k)\big)$ with $0 \le i \oplus (j \oplus k) \le n - 1$; the right side is the same with the brackets the other way. So $f_a \in Z^2(Q, A)$. If $n \ge 2$, only the term $k = n - 1$ of $\Phi(f_a) = \sum_{k=1}^{n-1} \kappa(k, 1)\, a$ is non-zero, so $\Phi(f_a) = a$: the homomorphism of item 2 is surjective. (If $n = 1$, then $Q$ is trivial, $N$ is the identity, $A^Q / N(A) = 0$ and $Z^2 = 0$, so there is nothing to prove.) Pointwise, $f_a + f_b = f_{a + b}$.

So item 2 holds: the homomorphism $Z^2 \to A^Q / N(A)$ is surjective with kernel $B^2$, and by the first isomorphism theorem it induces $H^2(Q, A) \cong A^Q / N(A)$. For item 3: $\Phi(f - f_{\Phi(f)}) = 0$, so every $f$ is cohomologous to $f_{\Phi(f)}$; and $[f_a] = [f_b]$ exactly when $\Phi(f_a - f_b) = a - b$ lies in $N(A)$. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]] (the rules $(\ast)$ and $(\dagger)$), [[grp.extensions.group-from-cocycle]], [[grp.extensions.split-iff-complement]], [[grp.extensions.split-iff-class-zero]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; the injectivity step builds a complement.

<!-- unit: kind=proof id=grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle of=grp.extensions.h2-of-cyclic check=attacked -->
**Proof B for cyclic quotients: change the section to powers of one lift.**

*Idea.* Choose the section $t^i \mapsto u^i$ made of powers of a single lift. Its factor set is a carry cocycle, so every class has a carry representative; then decide by an explicit cochain when a carry cocycle is a coboundary.

The following steps are as in Proof A: the preliminaries; item 1; the cocycle formula $a_{s(t)} = \Phi(f_s)$ for a normalised section $s$, where $\Phi(f) = \sum_{k=1}^{n-1} f(t^k, t)$, which gives $\Phi(f) \in A^Q$ for every $f \in Z^2(Q, A)$ and gives the last sentence of item 2 (the class of $E$ goes to $a_u + N(A)$); the formula $\Phi(dc) = N(c(t))$; the fact that $f_a$ is a cocycle with $f_a + f_b = f_{a+b}$; and $\Phi(f_a) = a$ for $n \ge 2$.

*Every cocycle is cohomologous to a carry cocycle.* Let $f \in Z^2(Q, A)$, and in $G_f$ let $u = (0, t)$, so that $u^n = \iota(a)$ with $a = \Phi(f) \in A^Q$ (Proof A, the cocycle formula). Define $s'(t^i) = u^i$ for $0 \le i \le n - 1$; this names each element of $Q$ once, $\pi(u^i) = t^i$, and $s'(e) = u^0 = e$, so $s'$ is a normalised section. For $0 \le i, j \le n - 1$: if $i + j \le n - 1$ then $s'(t^i)\, s'(t^j) = u^{i + j} = s'(t^{i + j})$; if $i + j \ge n$ then $s'(t^i)\, s'(t^j) = u^n\, u^{i + j - n} = \iota(a)\, s'(t^{i \oplus j})$. So $f_{s'} = f_a$. The section $x \mapsto (0, x)$ of $G_f$ has factor set $f$, so by item 2 of [[grp.extensions.factor-set]], $f$ and $f_a$ are cohomologous.

*When a carry cocycle is a coboundary.* If $a = N(b)$, let $c(t^i) = b + t \cdot b + \cdots + t^{i-1} \cdot b$ for $0 \le i \le n - 1$ (so $c(e) = 0$). Then $c(t^i) + t^i \cdot c(t^j) = \sum_{k=0}^{i + j - 1} t^k \cdot b$, so

$$(dc)(t^i, t^j) = \sum_{k=0}^{i + j - 1} t^k \cdot b - \sum_{k=0}^{(i \oplus j) - 1} t^k \cdot b .$$

If $i + j \le n - 1$ this is $0$. If $i + j \ge n$ then $i \oplus j = i + j - n$, and what is left is $\sum_{k = i + j - n}^{i + j - 1} t^k \cdot b$, a sum over $n$ consecutive exponents; since $t^n = e$ these are $t^0, \dots, t^{n-1}$ in some order, and the sum is $N(b) = a$. So $dc = f_a$. Conversely, let $f_a = dc$. If $n \ge 2$, then $a = \Phi(f_a) = \Phi(dc) = N(c(t))$. If $n = 1$, then $N$ is the identity of $A$, so $N(A) = A$ and $a \in N(A)$ in any case.

So $a \mapsto [f_a]$ is a homomorphism $A^Q \to H^2(Q, A)$, surjective by the first step, with kernel $N(A)$ by the second; it induces $A^Q / N(A) \cong H^2(Q, A)$, and its inverse sends $[f]$ to $\Phi(f) + N(A)$. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.homs.first-isomorphism]], and the steps of Proof A listed at the start.
*Packaging.* Direct: a normal form for cocycles, then an explicit cochain.

**Comparing the two proofs.** Both rest on the same observation, that a lift $u$ of $t$ has $u^n$ in $A^Q$ and that changing the lift adds a norm; and both need the carry computation to show that every element of $A^Q$ occurs. So by the standard of this library they share one idea and differ in a second step. Proof A shows that a cocycle with $\Phi(f) \in N(A)$ is a coboundary without writing the coboundary down: it corrects the lift so that $v^n = e$ and lets $\langle v \rangle$ be a complement. Proof B puts every cocycle into a normal form, the carry cocycle, and writes down a cochain $c$ with $dc = f_a$ when $a = N(b)$. With it, it exhibits the homomorphic section explicitly. If $u$ is a lift of $t$ with $u^n = \iota(a)$, the section $t^i \mapsto u^i$ has factor set $f_a$ (the computation of the first step), so by [[grp.extensions.split-iff-class-zero]] the section $t^i \mapsto \iota(-c(t^i))\, u^i$ is a homomorphism; by the formula for the powers of $\iota(b')\, u$ in item 1 of Proof A, taken with $b' = -b$, this section is $t^i \mapsto v^i$ with $v = \iota(-b)\, u$, the generator of Proof A's complement. Proof A uses the criterion for splitting by complements and generalises to the statement that an extension of $A$ by $\langle t \rangle$ is fixed by the single element $u^n$. Proof B's method, first choosing a section adapted to a presentation of $Q$ and then reducing cocycles to a normal form, is a way of computing $H^2$ for other groups too. But neither proof's conclusion extends to a non-cyclic $Q$, where $H^2$ is not described by one fixed subgroup and one norm: for $Q = V_4$ there is no single element whose power carries everything, and [[grp.extensions.central-extensions-of-c2-by-v4]] needs two lifts and their commutator.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-inverting-cyclic-index-two check=attacked -->
**Example (a cyclic kernel inverted by the quotient $C_2$: dihedral and dicyclic).** Let $A = \mathbb{Z}/m$ with $m \ge 3$, and let $Q = C_2 = \langle t \rangle$ act by $t \cdot a = -a$. Then $A^Q = \lbrace a : 2a = 0 \rbrace$, which is $\lbrace 0, m/2 \rbrace$ for even $m$ and $\lbrace 0 \rbrace$ for odd $m$, and $N(a) = a + (-a) = 0$. By [[grp.extensions.h2-of-cyclic]], $H^2(C_2, A) \cong A^Q$.

- For odd $m$ there is one class, the split one: $A \rtimes C_2$, which is the dihedral group $D_m$ ([[grp.zoo.dn]]).
- For even $m$ there are two classes. The class $0$ gives $D_m$. The class of $a = m/2$ gives a group with a lift $u$ of $t$ such that $u^2 = \iota(m/2)$, where $m/2$ is the element of order $2$ in $A$, and $u\, \iota(a)\, u^{-1} = \iota(-a)$ for every $a \in A$: the dicyclic group of order $2m$ ([[grp.zoo.dicn]]), which for $m = 4$ is $Q_8$.

The two groups for even $m$ are told apart by their involutions. In $G_f$, $(a, t)^2 = (a + t \cdot a + f(t, t), e) = (f(t, t), e)$. For $f = 0$ all $m$ elements $(a, t)$ are involutions, and with $m/2 \in A$ there are $m + 1$. For $f(t, t) = m/2$ none of them is, and $m/2$ is the only involution. The script checks the class counts and the involution counts for $3 \le m \le 8$.

<!-- unit: kind=false-statement id=grp.extensions.false-any-function-is-a-factor-set check=attacked,script -->
**False: "every normalised function $f \colon Q \times Q \to A$ defines a group by the product $(a, x)(b, y) = (a + x \cdot b + f(x, y), xy)$."**

*Why it is tempting.* The product has an identity $(0, e)$ for every normalised $f$, every element has a left inverse, and the formula looks like the factor-set formula of a real extension.

*Witness.* $A = \mathbb{Z}/3$, $Q = C_2 = \lbrace e, t \rbrace$ acting by $t \cdot a = -a$, and $f(t, t) = 1$. Then

$$\big((0, t)(0, t)\big)(0, t) = (1, e)(0, t) = (1, t), \qquad (0, t)\big((0, t)(0, t)\big) = (0, t)(1, e) = (t \cdot 1, t) = (2, t) .$$

The product is not associative.

*Where the argument fails.* By item 1 of [[grp.extensions.group-from-cocycle]] associativity is equivalent to the cocycle identity. At $(t, t, t)$ it reads $t \cdot f(t, t) + f(t, e) = f(t, t) + f(e, t)$, that is $t \cdot f(t, t) = f(t, t)$: the value $f(t, t)$ must lie in $A^Q$, which here is $\lbrace 0 \rbrace$. In group terms: a lift $u$ of $t$ commutes with $u^2$, so $u^2$ must be fixed by the action. The script confirms that $f(t, t) = 0$ is the only cocycle here.

<!-- unit: kind=false-statement id=grp.extensions.false-nonzero-factor-set-means-nonsplit check=attacked,script -->
**False: "if some normalised section has a non-zero factor set, the extension does not split."**

*Why it is tempting.* A split extension has a section with factor set $0$, and the factor set measures the failure of the section to be a homomorphism; a non-zero measurement looks like a proof of failure.

*Witness.* $G = \mathbb{Z}/6$, $A = \lbrace 0, 2, 4 \rbrace \cong C_3$, and $Q = G/A \cong C_2$, with $t$ the coset of odd numbers. The section $s(t) = 1$ has $f_s(t, t) = s(t) + s(t) - s(e) = 2 \neq 0$. The section $s'(t) = 3$ has $f_{s'}(t, t) = 6 = 0$, and indeed $\lbrace 0, 3 \rbrace$ is a complement of $A$. The two differ by $c(t) = 1 - 3 = 4$, and $(dc)(t, t) = 4 + 4 - 0 = 2$ (the action is trivial): $f_s = f_{s'} + dc$.

Order $6$ is the least possible. If $A$ or $Q$ is trivial every factor set is $0$. Otherwise $|A|\,|Q| \ge 4$, and the only case below $6$ is $A = Q = C_2$. There the action is trivial ($\operatorname{Aut}(C_2)$ is trivial) and $(dc)(t, t) = 2c(t) = 0$, so $B^2 = 0$, and a non-zero factor set does mean a non-zero class.

*Where the argument fails.* The factor set depends on the section; only its class does not ([[grp.extensions.factor-set]], item 2). The criterion of [[grp.extensions.split-iff-class-zero]] is that the class is $0$, that is, that the factor set of some section, not of every section, is $0$.

<!-- unit: kind=false-statement id=grp.extensions.false-classes-count-groups check=attacked,script -->
**False: "$H^2(Q, A)$ has as many elements as there are middle groups": the number of classes equals the number of isomorphism types of middle groups of extensions of $A$ by $Q$ with the given action.**

*Why it is tempting.* By [[grp.extensions.factor-set]] the classes correspond to the extensions, and an extension is "a group with a normal subgroup and a quotient".

*Witness.* $A = Q = C_3$; the action is trivial, since a homomorphism $C_3 \to \operatorname{Aut}(C_3) \cong C_2$ is trivial. By [[grp.extensions.h2-of-cyclic]], $H^2 \cong A / 3A = A$, with three classes $[f_0], [f_1], [f_2]$. The class $0$ gives $C_3 \times C_3$. For $a \ne 0$ a lift $u$ of $t$ has $u^3 = a \neq 0$, so $u$ has order $9$ and $G \cong C_9$. Three classes, two groups.

Order $8$ is the least possible. Below it, with $A$ and $Q$ non-trivial, the cases are $A = Q = C_2$ (two classes, giving $V_4$ and $C_4$) and, at order $6$, $C_3$ by $C_2$ with either action and $C_2$ by $C_3$ (one class each, giving $C_6$, $S_3$ and $C_6$). At order $8$, $A = V_4$ by $Q = C_2$ with trivial action has $H^2 \cong V_4 / 2V_4 = V_4$: four classes, giving $C_2^3$ once and $C_4 \times C_2$ three times. Another witness of order $8$ is $A = C_2$ by $Q = V_4$: eight classes and four groups, $C_2^3$, $C_4 \times C_2$ (three classes), $D_4$ (three classes) and $Q_8$ (one), which [[grp.extensions.central-extensions-of-c2-by-v4]] works out.

*Where the argument fails.* The bijection is with equivalence classes, and equivalence asks for a morphism that is the identity on $A$ and on $Q$. Extensions with isomorphic middle groups need not be equivalent ([[grp.extensions.false-isomorphic-middle-groups-equivalent]]): here the automorphism $a \mapsto -a$ of $A$ carries the class $[f_1]$ to $[f_2]$, a twist in the sense of [[grp.extensions.twisted-classes]].

<!-- unit: kind=false-statement id=grp.extensions.false-h2-ignores-the-action check=attacked -->
**False: "$H^2(Q, A)$ depends only on the groups $Q$ and $A$."**

*Why it is tempting.* The notation $H^2(Q, A)$ names only the two groups.

*Witness.* $Q = C_2 = \langle t \rangle$ and $A = V_4 = (\mathbb{Z}/2)^2$. With the trivial action, $A^Q = A$ and $N(a) = 2a = 0$, so $H^2 \cong V_4$ has four elements. With $t$ swapping the coordinates, $A^Q = \lbrace (0,0), (1,1) \rbrace$ and $N(p, q) = (p + q, p + q)$, so $N(A) = A^Q$ and $H^2 = 0$: every extension splits, and the only middle group is $V_4 \rtimes C_2 \cong D_4$. With an infinite kernel the same happens for $A = \mathbb{Z}$ and $Q = C_2$: the trivial action gives two classes and the action $a \mapsto -a$ gives one (Exercise 3). The script checks the finite case only.

*Where the argument fails.* Every ingredient of the definition ([[grp.extensions.two-cocycle]]) contains the action: the term $x \cdot f(y, z)$ of the cocycle identity and the term $x \cdot c(y)$ of a coboundary. In the cyclic case, $A^Q$ and $N$ are both made from the action.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $G = \mathbb{Z}/9$, $A = \lbrace 0, 3, 6 \rbrace$ and $Q = G/A = \lbrace \bar 0, \bar 1, \bar 2 \rbrace$, where $\bar r$ is the set of residues congruent to $r$ modulo $3$. Write $t = \bar 1$.

(a) Find the factor set of the section $s(\bar 0) = 0$, $s(\bar 1) = 1$, $s(\bar 2) = 2$.

(b) Find the factor set of the section $s'(\bar 0) = 0$, $s'(\bar 1) = 4$, $s'(\bar 2) = 2$.

(c) Find $c \in C^1(Q, A)$ with $f_{s'} = f_s + dc$.

(d) Compute $f(t, t) + f(t^2, t)$ for both factor sets.

<details>
<summary>Solution</summary>

$G$ is abelian, so the action is trivial and the factor set is $f(x, y) = s(x) + s(y) - s(x + y)$, computed in $\mathbb{Z}/9$.

**(a)** $f_s(x, y) = 0$ when $x$ or $y$ is $\bar 0$, and $f_s(\bar 1, \bar 1) = 1 + 1 - 2 = 0$, $f_s(\bar 1, \bar 2) = f_s(\bar 2, \bar 1) = 1 + 2 - 0 = 3$, $f_s(\bar 2, \bar 2) = 2 + 2 - 1 = 3$. It is the carry of adding digits in base $3$, times $3$.

**(b)** $f_{s'}(\bar 1, \bar 1) = 4 + 4 - 2 = 6$, $f_{s'}(\bar 1, \bar 2) = f_{s'}(\bar 2, \bar 1) = 4 + 2 - 0 = 6$, $f_{s'}(\bar 2, \bar 2) = 2 + 2 - 4 = 0$, and $0$ when an argument is $\bar 0$.

**(c)** $c = s' - s$: $c(\bar 0) = 0$, $c(\bar 1) = 3$, $c(\bar 2) = 0$. Check: $(dc)(\bar 1, \bar 1) = 3 + 3 - 0 = 6$, $(dc)(\bar 1, \bar 2) = (dc)(\bar 2, \bar 1) = 3 + 0 - 0 = 3$, $(dc)(\bar 2, \bar 2) = 0 + 0 - 3 = 6$; adding these to $f_s$ gives $6, 6, 6, 0$, which is $f_{s'}$.

**(d)** For $f_s$: $f_s(\bar 1, \bar 1) + f_s(\bar 2, \bar 1) = 0 + 3 = 3$. For $f_{s'}$: $6 + 6 = 12 = 3$. Both are $3$, as [[grp.extensions.h2-of-cyclic]] requires: the sum is $u^3$ for the lift $u = s(t)$, and $1 + 1 + 1 = 3$, $4 + 4 + 4 = 12 = 3$. Here $N(b) = 3b = 0$ for every $b \in A$, so $H^2(Q, A) \cong A$ and the extension $\mathbb{Z}/9$ has the class of $3$, a generator.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]]: two sections are chosen and their failures compared.

**Where else.** The same comparison of two sections underlies the proof that the transfer does not depend on the transversal ([[grp.extensions.transfer]]) and the classification of central extensions ([[grp.extensions.central-extension]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Let $Q = C_2 = \langle t \rangle$. For each of the following $Q$-modules $A$, find $H^2(Q, A)$ and name the middle group of an extension in each class.

(a) $A = \mathbb{Z}/4$, trivial action. (b) $A = \mathbb{Z}/4$, $t \cdot a = -a$. (c) $A = V_4 = (\mathbb{Z}/2)^2$, trivial action. (d) $A = V_4$, with $t$ swapping the two coordinates.

<details>
<summary>Solution</summary>

**Answer.** (a) $H^2 \cong C_2$: $C_4 \times C_2$ and $C_8$. (b) $H^2 \cong C_2$: $D_4$ and $Q_8$. (c) $H^2 \cong V_4$: $C_2^3$ once and $C_4 \times C_2$ three times. (d) $H^2 = 0$: $D_4$.

By [[grp.extensions.h2-of-cyclic]], $H^2 \cong A^Q / N(A)$ with $N(a) = a + t \cdot a$, and the class of $a \in A^Q$ is that of a group with a lift $u$ of $t$ such that $u^2 = a$ and $u b u^{-1} = t \cdot b$. Every element is $b$ or $bu$ with $b \in A$, and $(bu)^2 = b\,(t \cdot b)\, u^2$, which in additive notation is $b + t \cdot b + a$.

**(a)** $A^Q = A$ and $N(a) = 2a$, so $N(A) = \lbrace 0, 2 \rbrace$ and $H^2 \cong \mathbb{Z}/2$, with classes of $a = 0$ and $a = 1$. For $a = 0$ the extension splits with trivial action: $C_4 \times C_2$. For $a = 1$, $u^2$ generates $A$, so $u$ has order $8$ and the group is $C_8$.

**(b)** $A^Q = \lbrace a : -a = a \rbrace = \lbrace 0, 2 \rbrace$ and $N(a) = a - a = 0$, so $H^2 \cong \mathbb{Z}/2$, with classes $a = 0$ and $a = 2$. For $a = 0$: $C_4 \rtimes C_2$ with inversion, the dihedral group $D_4$. For $a = 2$: $(bu)^2 = b - b + 2 = 2$ for every $b$, so the eight elements comprise the identity, one involution $2$, and six elements of order $4$; a non-abelian group of order $8$ with a single involution is $Q_8$.

**(c)** $A^Q = A$, $N(a) = 2a = 0$, so $H^2 \cong V_4$: four classes. For $a = 0$: $V_4 \times C_2 = C_2^3$. For $a \ne 0$: the group is abelian (generated by $A$ and $u$, which commute) and $(bu)^2 = 2b + a = a \neq 0$, so the four elements $bu$ have order $4$ and none has order $8$ (elements of $A$ have order at most $2$): the group is $C_4 \times C_2$. Three classes give it.

**(d)** $A^Q = \lbrace (0, 0), (1, 1) \rbrace$ and $N(p, q) = (p + q, p + q)$, so $N(A) = A^Q$ and $H^2 = 0$. The only extension is $V_4 \rtimes C_2$, which is non-abelian (the swap does not commute with $(1, 0)$); its involutions are the three of $A$ and the $bu$ with $b + t \cdot b = 0$, that is $b \in \lbrace (0,0), (1,1) \rbrace$, five in all, so it is $D_4$.

Every action of $C_2$ on $V_4$ is one of these: $\operatorname{Aut}(V_4)$ permutes the three non-zero elements, and an element of order $2$ swaps two of them and fixes the third, so it is (d) after relabelling.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: each class is pinned down by $u^2 \in A$ and the action of $u$; [[tech.distinguish-by-an-invariant]]: the middle groups are named by counting involutions and elements of order $4$.

**Where else.** The same two numbers, $u^2$ and the action of $u$, organise the classification of the groups of order $8$ ([[grp.classification.order-8]]) and of $p$-groups with a cyclic subgroup of index $p$ ([[grp.pgroups.cyclic-maximal-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.03 form=compute marking=rule level=2 check=attacked -->
**Exercise 3.** Find, up to isomorphism, every group $G$ that has a normal subgroup $A$ isomorphic to $\mathbb{Z}$ with $[G : A] = 2$.

<details>
<summary>Solution</summary>

**Answer.** Three groups: $\mathbb{Z}$ (with $A = 2\mathbb{Z}$), $\mathbb{Z} \times C_2$, and the infinite dihedral group $D_\infty = \mathbb{Z} \rtimes C_2$ with $C_2$ acting by $a \mapsto -a$.

Such a $G$ is the middle group of an extension of $A = \mathbb{Z}$ by $Q = C_2 = \langle t \rangle$, and conversely. The action of $t$ is an automorphism of $\mathbb{Z}$ whose square is the identity; an automorphism of $\mathbb{Z}$ is determined by the image of $1$, which must generate $\mathbb{Z}$ and so is $1$ or $-1$; so the automorphisms are $a \mapsto a$ and $a \mapsto -a$, and both square to the identity. By [[grp.extensions.factor-set]] and [[grp.extensions.h2-of-cyclic]], for each action the middle groups are those of the classes in $A^Q / N(A)$, and every middle group is isomorphic to one of the groups built from a representative.

*Trivial action.* $A^Q = \mathbb{Z}$ and $N(a) = 2a$, so $H^2 \cong \mathbb{Z}/2$, with classes $a = 0$ and $a = 1$. For $a = 0$ the extension splits with trivial action, and the semidirect product with trivial action is the direct product $\mathbb{Z} \times C_2$. For $a = 1$ there is a lift $u$ of $t$ with $u^2 = 1$, the generator of $A$; then $A = \langle u^2 \rangle$ and $G = A \cup uA = \langle u \rangle$. The powers $u^{2k} = k \in A$ are non-zero for $k \neq 0$, and odd powers lie outside $A$, so $u$ has infinite order and $G \cong \mathbb{Z}$, with $A$ the subgroup of index $2$.

*Sign action.* $A^Q = \lbrace a : -a = a \rbrace = \lbrace 0 \rbrace$, so $H^2 = 0$ and the only middle group is $\mathbb{Z} \rtimes C_2 = D_\infty$.

The three are pairwise non-isomorphic: $\mathbb{Z}$ has no element of finite order other than $e$, $\mathbb{Z} \times C_2$ is abelian with an element of order $2$, and $D_\infty$ is not abelian.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: an element $u$ outside $A$ is described by $u^2 \in A$ and its action on $A$; [[tech.distinguish-by-an-invariant]] for the last paragraph.

**Where else.** The same list appears when an infinite group is recognised from a subgroup of index $2$ ([[grp.zoo.infinite-dihedral]]); the method is that of Exercise 2 with an infinite kernel.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.04 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find a finite abelian group $A$ of even order and a non-trivial action of $C_2$ on $A$ for which every extension of $A$ by $C_2$ with this action splits. Then show that no action of $C_2$ on $\mathbb{Z}/2$ or on $\mathbb{Z}/4$ has this property.

<details>
<summary>Solution</summary>

**Answer.** $A = V_4 = (\mathbb{Z}/2)^2$ with $t$ swapping the coordinates. Others: $A = \mathbb{Z}/8$ with $t \cdot a = 3a$ or with $t \cdot a = 5a$.

By [[grp.extensions.h2-of-cyclic]] and [[grp.extensions.split-iff-class-zero]], every extension with a given action of $C_2 = \langle t \rangle$ splits exactly when $A^Q = N(A)$, where $N(a) = a + t \cdot a$.

*$V_4$ with the swap.* $A^Q = \lbrace (0,0), (1,1) \rbrace$ and $N(p, q) = (p + q, p + q)$ takes both values. So $A^Q = N(A)$, although $|A|$ and $|C_2|$ are both even.

*$\mathbb{Z}/8$.* For $t \cdot a = 3a$: $A^Q = \lbrace a : 2a = 0 \rbrace = \lbrace 0, 4 \rbrace$ and $N(a) = 4a$ takes the values $0, 4$. For $t \cdot a = 5a$: $A^Q = \lbrace a : 4a = 0 \rbrace = \lbrace 0, 2, 4, 6 \rbrace$ and $N(a) = 6a$ takes exactly the even values. In both cases $A^Q = N(A)$.

*$\mathbb{Z}/2$.* The only action is trivial, $A^Q = A$ and $N(a) = 2a = 0$: $H^2 \cong \mathbb{Z}/2 \neq 0$, and the extension $C_4$ does not split.

*$\mathbb{Z}/4$.* The automorphisms are $a \mapsto a$ and $a \mapsto -a$. Trivial action: $A^Q = A$, $N(A) = 2A = \lbrace 0, 2 \rbrace \ne A$. Inversion: $A^Q = \lbrace 0, 2 \rbrace$, $N(a) = 0$, so $N(A) = 0 \ne A^Q$. In both cases $H^2 \ne 0$, and the non-split extensions are $C_8$ and $Q_8$ (Exercise 2).

**Techniques.** None from the registry. The solution tries modules of order $2$, $4$ and $8$ in turn and applies the formula for $H^2$ of a cyclic group to each; the registry's move of testing a statement on the standard small groups is close but not the same, since here modules, not groups, are searched.

**Where else.** Exercise 14 uses the two modules $\mathbb{Z}/8$ found here. The coprime case, where $H^2 = 0$ for every action, is Exercise 5 and, for every finite $Q$, [[grp.extensions.order-kills-cohomology]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $Q = \langle t \rangle$ be cyclic of order $n$ and $A$ a finite $Q$-module whose order is coprime to $n$. Prove that $A^Q = N(A)$, and deduce that every extension of $A$ by $Q$ splits.

<details>
<summary>Solution</summary>

$N(A) \le A^Q$ always ([[grp.extensions.h2-of-cyclic]]). For the reverse inclusion let $a \in A^Q$. Every $t^k$ fixes $a$, so $N(a) = a + a + \cdots + a = na$. Since $\gcd(n, |A|) = 1$, there are integers $\alpha, \beta$ with $\alpha n + \beta |A| = 1$. The order of every element of $A$ divides $|A|$ (Lagrange's theorem in the group $A$), so $|A|\, a = 0$, and

$$a = \alpha n a + \beta |A| a = n (\alpha a) .$$

$A^Q$ is a subgroup, so $\alpha a \in A^Q$, and then $N(\alpha a) = n (\alpha a) = a$. So $a \in N(A)$.

Hence $H^2(Q, A) \cong A^Q / N(A) = 0$ by [[grp.extensions.h2-of-cyclic]], so every extension with any action has class $0$ and splits by [[grp.extensions.split-iff-class-zero]].

**Techniques.** [[tech.bezout-on-exponents]]: from $1 = \alpha n + \beta |A|$, the element $a$ is $n$ times an element of $A^Q$.

**Where else.** The same Bezout step, with the averaging map in place of the norm, gives $|Q|\, H^2(Q, A) = 0$ for every finite $Q$ and so the abelian case of the Schur–Zassenhaus theorem ([[grp.extensions.order-kills-cohomology]], [[grp.extensions.schur-zassenhaus-abelian-kernel]]); it also gives $k$-th roots in groups of order prime to $k$ ([[grp.foundations.order-of-power]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.06 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 6.** The argument below claims to construct a group of order $8$ with a normal subgroup $A \cong \mathbb{Z}/4$, such that every element outside $A$ inverts $A$ by conjugation and some element $u$ outside $A$ has $u^2$ equal to the generator $1$ of $A$. Exactly one step is wrong. Which, and why? Is the claim true?

> Let $Q = C_2 = \lbrace e, t \rbrace$ act on $A = \mathbb{Z}/4$ by $t \cdot a = -a$, and let $f(e, e) = f(e, t) = f(t, e) = 0$ and $f(t, t) = 1$.
> (1) $f$ is normalised.
> (2) The product $(a, x)(b, y) = (a + x \cdot b + f(x, y), xy)$ makes $A \times Q$ a group as soon as $f$ satisfies the cocycle identity.
> (3) When one of $x, y, z$ is $e$, both sides of the identity agree because $f$ is normalised; so only $(t, t, t)$ must be checked.
> (4) At $(t, t, t)$, since $t t = e$, the identity reads $f(t, t) + f(t, e) = f(t, t) + f(e, t)$.
> (5) Both sides equal $f(t, t)$, so the identity holds.
> (6) So $G_f$ is a group of order $8$ in which $A \times \lbrace e \rbrace$ is normal, $(a, t)$ conjugates $(b, e)$ to $(-b, e)$, and $u = (0, t)$ has $u^2 = (f(t, t), e) = (1, e)$.

<details>
<summary>Solution</summary>

**Answer.** Step (4). The left side of the cocycle identity at $(x, y, z)$ is $x \cdot f(y, z) + f(x, yz)$, and the step drops the action on the first term. At $(t, t, t)$ the identity is $t \cdot f(t, t) + f(t, e) = f(t, t) + f(e, t)$, that is $-1 = 1$ in $\mathbb{Z}/4$, which is false. So $f$ is not a cocycle and, by item 1 of [[grp.extensions.group-from-cocycle]], the product is not associative.

The other steps are right. Step (3): if $x = e$, both sides reduce to $f(y, z)$; if $y = e$, both to $f(x, z)$; if $z = e$, both to $f(x, y)$. Step (6) follows from item 3 of [[grp.extensions.group-from-cocycle]] once $f$ is a cocycle.

The claim is false. In any such group, $u$ commutes with $u^2$, but $u$ inverts $A$, so $u^2 = -u^2$, that is $2u^2 = 0$ and $u^2 \in \lbrace 0, 2 \rbrace$: never the generator. With $u^2 = 2$ one gets $Q_8$, with $u^2 = 0$ the dihedral group $D_4$.

**Techniques.** None from the registry. Each step is tested against the definition of a cocycle; the last paragraph applies [[grp.extensions.false-any-function-is-a-factor-set]] in another module.

**Where else.** The same omission, forgetting that a correction moved past $s(x)$ is acted on by $x$, is what separates the cocycle identity of [[grp.extensions.factor-set]] from the simpler identity of a central extension ([[grp.extensions.central-extension]]), where it is harmless.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.07 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 7.** The following computation proves that changing a normalised section $s$ to $s'(x) = \iota(c(x))\, s(x)$ adds $dc$ to the factor set. One step is missing. Supply it, with its reason.

> (1) $s'(x)\, s'(y)\, s'(xy)^{-1} = \iota(c(x))\, s(x)\, \iota(c(y))\, s(y)\, s(xy)^{-1}\, \iota(c(xy))^{-1}$.
> (2) $\quad\cdots$
> (3) $\quad = \iota(c(x))\, \iota(x \cdot c(y))\, \iota(f_s(x, y))\, \iota(-c(xy))$, by the definition of $f_s$, and since $\iota(c(xy))^{-1} = \iota(-c(xy))$ because $\iota$ is a homomorphism.
> (4) $\quad = \iota\big(c(x) + x \cdot c(y) + f_s(x, y) - c(xy)\big)$, since $\iota$ is a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** (2) $\quad = \iota(c(x))\, \iota(x \cdot c(y))\, s(x)\, s(y)\, s(xy)^{-1}\, \iota(c(xy))^{-1}$, because $s(x)\, \iota(c(y)) = \iota(x \cdot c(y))\, s(x)$.

The reason: $s(x)$ is a lift of $x$, and by the definition of the action of an extension with abelian kernel ([[grp.extensions.outer-action]], item 4), conjugation by any lift of $x$ sends $\iota(a)$ to $\iota(x \cdot a)$. So $s(x)\, \iota(c(y))\, s(x)^{-1} = \iota(x \cdot c(y))$; multiply on the right by $s(x)$. Step (3) then replaces $s(x) s(y) s(xy)^{-1}$ by $\iota(f_s(x, y))$ and $\iota(c(xy))^{-1}$ by $\iota(-c(xy))$; step (4) collects the four elements of $\iota(A)$, which commute because $A$ is abelian.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]]: the step is the core of how the failure changes with the section.

**Where else.** The same move, passing a kernel element across a lift and picking up the action, gives the formula $(\iota(b) u)^n = \iota(N(b)) u^n$ in [[grp.extensions.h2-of-cyclic]] and the rule that changing a homomorphic section by $c$ needs $c$ to be a derivation ([[grp.extensions.complements-and-h1]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.08 form=explore marking=judged level=3 check=attacked -->
**Exercise 8.** Let $A = \mathbb{Z}/3$ and $Q = C_3 = \langle t \rangle$, with trivial action.

(a) The extensions of $A$ by $Q$ fall into three classes, two of them with middle group $C_9$. Add representative cocycles of the two $C_9$ classes pointwise. Which class, and which middle group, do you get? Which class is twice a $C_9$ class?

(b) The sum of two cocycles is a cocycle. Given two extensions $E$ and $E'$ with the same action and factor sets $f$ and $f'$, build, out of their middle groups, an extension whose factor set is $f + f'$.

(c) Make and test a conjecture for $A = Q = C_p$.

<details>
<summary>Solution</summary>

**(a)** By [[grp.extensions.h2-of-cyclic]], $H^2 \cong A / 3A = A$, and the classes are those of the carry cocycles $f_0, f_1, f_2$, with $f_a(t^i, t^j) = a$ if $i + j \ge 3$ and $0$ otherwise. The class $f_a$ with $a \ne 0$ gives $C_9$, since a lift $u$ of $t$ has $u^3 = a \ne 0$ and so order $9$; $f_0$ gives $C_3 \times C_3$. Since $f_a + f_b = f_{a + b}$, the sum of the two $C_9$ cocycles is $f_1 + f_2 = f_3 = f_0$: the split class, with middle group $C_3 \times C_3$. And $f_1 + f_1 = f_2$: twice one $C_9$ class is the other. The set of classes is a group, of order $3$, and the two non-split classes are inverse to each other.

**(b)** Let $E = (G, \iota, \pi)$ and $E' = (G', \iota', \pi')$, with normalised sections $s, s'$ and factor sets $f, f'$. Let

$$P = \lbrace (g, g') \in G \times G' : \pi(g) = \pi'(g') \rbrace ,$$

a subgroup, since $\pi$ and $\pi'$ are homomorphisms. Let $D = \lbrace (\iota(a), \iota'(-a)) : a \in A \rbrace$. For $(g, g') \in P$ with $\pi(g) = \pi'(g') = x$, conjugation sends $(\iota(a), \iota'(-a))$ to $(\iota(x \cdot a), \iota'(-x \cdot a))$, because both extensions have the same action; so $D$ is a normal subgroup of $P$. Put $G'' = P / D$, with $\iota''(a) = (\iota(a), e) D$ and $\pi''((g, g') D) = \pi(g)$. The map $(g, g') \mapsto \pi(g)$ is a homomorphism $P \to Q$ that sends $D$ to $e$, since $\pi(\iota(a)) = e$; so $\pi''$ is a well-defined homomorphism. The map $\iota''$ is a homomorphism, and it is injective because $(\iota(a), e) \in D$ forces $a = 0$. Since $(\iota(-b), \iota'(b)) \in D$, we have $(e, \iota'(b)) D = (\iota(b), e) D$ for every $b \in A$. The kernel of $\pi''$ consists of the cosets of the $(g, g') \in P$ with $\pi(g) = e$, and then $\pi'(g') = e$ too; so $g = \iota(a)$ and $g' = \iota'(b)$, and $(\iota(a), \iota'(b)) D = (\iota(a), e)(e, \iota'(b)) D = (\iota(a + b), e) D = \iota''(a + b)$. So $\ker \pi'' = \iota''(A)$. The section $s''(x) = (s(x), s'(x)) D$ lies in $G''$, since $\pi(s(x)) = x = \pi'(s'(x))$, and $\pi''(s''(x)) = x$; so $\pi''$ is onto. It has

$$s''(x)\, s''(y) = \big(\iota(f(x, y))\, s(xy),\ \iota'(f'(x, y))\, s'(xy)\big) D = \big(\iota(f(x, y) + f'(x, y)), e\big)\, s''(xy) ,$$

using $(e, \iota'(b)) D = (\iota(b), e) D$ and that $D$ is normal. The section $s''$ is normalised, since $s''(e) = (e, e) D$ is the identity. And $E''$ has the given action: $s''(x)$ is a lift of $x$, and conjugation by it sends $\iota''(a) = (\iota(a), e) D$ to $\big(s(x)\, \iota(a)\, s(x)^{-1},\ s'(x)\, s'(x)^{-1}\big) D = (\iota(x \cdot a), e) D = \iota''(x \cdot a)$. So $E''$ is an extension with the same action as $E$ and $E'$, and $f + f'$ is the factor set of its normalised section $s''$. This is the *Baer sum*. It shows from the side of groups why the classes form a group: the sum of classes is a construction on extensions, and [[grp.extensions.factor-set]] shows it does not depend on the representatives.

**(c)** *Conjecture:* for $A = Q = C_p$ with trivial action there are $p$ classes; the class $0$ gives $C_p \times C_p$ and the other $p - 1$ give $C_{p^2}$; adding classes adds the values $a$. *Test and proof:* $A^Q = A$ and $N(a) = pa = 0$, so $H^2 \cong \mathbb{Z}/p$ by [[grp.extensions.h2-of-cyclic]]; for $a \ne 0$, $u^p = a$ has order $p$, so $u$ has order $p^2$ and generates the whole group of order $p^2$. The script checks $p = 2$ and $p = 3$.

A reader might also notice that the classes giving $C_{p^2}$ form one orbit under the automorphisms $a \mapsto ka$ of $A$, which is the twisting of [[grp.extensions.twisted-classes]], and that the Baer sum of an extension with itself is not that extension unless it splits, since $2[E] = [E]$ only when $[E] = 0$.

**Techniques.** [[tech.tabulate-and-guess]] in (a) and (c).

**Where else.** The fibre product $P$ appears again whenever two extensions with the same quotient are compared; the twisting of classes is in [[grp.extensions.count-classes-on-a-middle-group]], and the central case of the sum is in [[grp.extensions.central-extensions-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** The lines below, put in order, prove that an extension of an abelian group $A$ by $Q$ whose normalised section $s$ has a factor set $f_s \in B^2(Q, A)$ splits. Two lines do not belong. Give the order, and name the two lines.

> (A) Then $s'(x)\, s'(y) = \iota(f_{s'}(x, y))\, s'(xy) = s'(xy)$ for all $x, y \in Q$.
> (B) Since $A$ is abelian, $s'(x)$ commutes with every element of $\iota(A)$.
> (C) Put $s'(x) = \iota(-c_0(x))\, s(x)$; it is a normalised section, since $c_0(e) = 0$ and $\iota(a)\, s(x)$ lies over $x$.
> (D) So $s'$ is a homomorphic section, and the extension splits.
> (E) Choose $c_0 \in C^1(Q, A)$ with $f_s = dc_0$.
> (F) Since $d$ is a homomorphism, $d(-c_0) = -dc_0 = -f_s$, so $f_{s'} = 0$.
> (G) Since $f_s = dc_0$, the factor set $f_s$ is symmetric.
> (H) By the formula for a change of section, $f_{s'} = f_s + d(-c_0)$.

<details>
<summary>Solution</summary>

**Answer.** E, C, H, F, A, D. Lines B and G do not belong.

E names the coboundary; C defines the corrected section and checks that it is one; H applies item 2 of [[grp.extensions.factor-set]]; F computes the new factor set; A reads off that $s'$ is multiplicative from $(\ast)$; D concludes with the definition of a split extension.

Line B is false in general: conjugation by $s'(x)$ acts on $\iota(A)$ as $x$ does, which is the identity only for the trivial action. Line G is false too: $(dc)(x, y) = c(x) + x \cdot c(y) - c(xy)$ need not equal $(dc)(y, x)$ when the action is not trivial or $Q$ is not abelian (Exercise 11 has an example). Neither is needed.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** The same correction of a section by a cochain, with $c$ chosen so that the failure vanishes, is the existence half of [[grp.extensions.schur-zassenhaus-abelian-kernel]], where $c$ is produced by averaging.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.10 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 10.** Let $Q = V_4$ act on $A = \mathbb{Z}/2$ by the trivial action. True or false: every class in $H^2(Q, A)$ contains a symmetric cocycle, one with $f(x, y) = f(y, x)$ for all $x, y \in Q$.

<details>
<summary>Solution</summary>

**Answer.** False. The class of $Q_8$ over its centre contains none.

Write the sign table of the opening pair additively, $+ \mapsto 0$ and $- \mapsto 1$; this gives a normalised cocycle $f$ for $Q = V_4$ (the cosets $\bar 1, \bar\imath, \bar\jmath, \bar k$) and $A = \lbrace 1, -1 \rbrace \cong \mathbb{Z}/2$, with $f(\bar\imath, \bar\jmath) = 0$ and $f(\bar\jmath, \bar\imath) = 1$.

*Coboundaries are symmetric here.* For the trivial action, $(dc)(x, y) = c(x) + c(y) - c(xy)$, and $xy = yx$ in $V_4$, so $(dc)(x, y) = (dc)(y, x)$. Hence the quantity $f(x, y) - f(y, x)$ is the same for all cocycles in one class. For the class of $f$ it is $1$ at $(\bar\imath, \bar\jmath)$, so no cocycle in the class is symmetric.

*A second reason.* If $g$ is symmetric, the action is trivial and $Q$ is abelian, then $G_g$ is abelian: $(a, x)(b, y) = (a + b + g(x, y), xy) = (b + a + g(y, x), yx) = (b, y)(a, x)$. Cohomologous cocycles give equivalent extensions ([[grp.extensions.factor-set]]), whose middle groups are isomorphic; $Q_8$ is not abelian.

**Techniques.** [[tech.distinguish-by-an-invariant]]: $f(x, y) - f(y, x)$ is unchanged within a class, and abelianness of the middle group is unchanged by equivalence.

**Where else.** The quantity $f(x, y) - f(y, x)$ is the commutator of two lifts, and for central extensions of an abelian group it is a bilinear invariant of the class ([[grp.extensions.commutator-pairing]]); the classes of $H^2(V_4, \mathbb{Z}/2)$ are sorted by it in [[grp.extensions.central-extensions-of-c2-by-v4]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** True or false: for every $Q$-module $A$ and every normalised $2$-cocycle $f$, one has $f(x, x^{-1}) = f(x^{-1}, x)$ for all $x \in Q$.

<details>
<summary>Solution</summary>

**Answer.** False. What is true is $f(x, x^{-1}) = x \cdot f(x^{-1}, x)$.

*The true identity.* The cocycle identity at $(x, x^{-1}, x)$ reads $x \cdot f(x^{-1}, x) + f(x, e) = f(x, x^{-1}) + f(e, x)$, and the normalisation removes the second and fourth terms. So the statement holds whenever the action is trivial, and whenever $x^2 = e$.

*Witness.* $Q = C_3 = \langle t \rangle$ acting on $A = \mathbb{Z}/7$ by $t \cdot a = 2a$ (an automorphism with $2^3 = 8 \equiv 1$, so an action). Let $c(e) = 0$, $c(t) = 1$, $c(t^2) = 0$, and $f = dc$, a normalised cocycle by [[grp.extensions.two-cocycle]]. Then

$$f(t, t^2) = c(t) + t \cdot c(t^2) - c(e) = 1, \qquad f(t^2, t) = c(t^2) + t^2 \cdot c(t) - c(e) = 4 .$$

As the true identity predicts, $t \cdot 4 = 8 = 1$.

**Techniques.** None from the registry. The true identity is the cocycle identity at one triple, and the witness is a coboundary written down from its definition.

**Where else.** The identity is what makes the inverse formula in [[grp.extensions.group-from-cocycle]] a two-sided inverse.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.12 form=compute marking=rule level=3 check=attacked -->
**Exercise 12.** Let $C_6 = \langle t \rangle$ act on $A = \mathbb{Z}$ by the trivial action. Find $H^2(C_6, \mathbb{Z})$, and for each class identify the middle group in the form $\mathbb{Z} \times C_d$.

<details>
<summary>Solution</summary>

**Answer.** $H^2 \cong \mathbb{Z}/6$, with classes $k = 0, 1, \dots, 5$. The middle group of class $k$ is $\mathbb{Z} \times C_{\gcd(k, 6)}$ (with $C_1$ trivial): $\mathbb{Z} \times C_6$, $\mathbb{Z}$, $\mathbb{Z} \times C_2$, $\mathbb{Z} \times C_3$, $\mathbb{Z} \times C_2$, $\mathbb{Z}$.

$A^Q = \mathbb{Z}$ and $N(a) = 6a$, so $H^2 \cong \mathbb{Z}/6\mathbb{Z}$ by [[grp.extensions.h2-of-cyclic]]; the class of $k$ is that of a group $G_k$ with a lift $u$ of $t$ and $u^6 = \iota(k)$.

*$G_k$ is abelian.* It is generated by $\iota(A)$ and $u$: every $g$ has $\pi(g) = t^i$ for some $i$, so $g = \iota(m)\, u^i$. The action is trivial, so $u$ commutes with $\iota(A)$, and $\iota(A)$ is abelian.

*$G_k$ as a quotient of $\mathbb{Z}^2$.* So $\varphi(p, q) = \iota(p)\, u^q$ is a homomorphism $\mathbb{Z}^2 \to G_k$, surjective by the previous paragraph. If $\iota(p)\, u^q = e$, then $t^q = e$, so $q = 6r$, and $u^q = \iota(kr)$, so $\iota(p + kr) = e$ and $p = -kr$; that is, $(p, q) = -r\,(k, -6)$. Conversely $\varphi(k, -6) = \iota(k)\, u^{-6} = \iota(k)\, \iota(k)^{-1} = e$. Hence $\ker \varphi$ is the subgroup generated by $(k, -6)$, and $G_k \cong \mathbb{Z}^2 / \langle (k, -6) \rangle$.

*Diagonalise.* Let $g = \gcd(k, 6)$ (with $\gcd(0, 6) = 6$), and choose integers $\alpha, \beta$ with $\alpha k / g + \beta \cdot 6 / g = 1$. The vectors $v_1 = (k/g, -6/g)$ and $v_2 = (\beta, \alpha)$ have determinant $(k/g)\alpha + (6/g)\beta = 1$, so they form a basis of $\mathbb{Z}^2$, and $(k, -6) = g v_1$. So $\mathbb{Z}^2 / \langle (k, -6) \rangle \cong \mathbb{Z}/g \times \mathbb{Z}$.

The values of $g$ for $k = 0, \dots, 5$ are $6, 1, 2, 3, 2, 1$. Classes $k$ and $6 - k$ give isomorphic groups; they are exchanged by the automorphism $a \mapsto -a$ of $\mathbb{Z}$.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: $G_k$ is described by a lift $u$ outside the normal subgroup $\iota(\mathbb{Z})$ of index $6$, with $u^6 = \iota(k)$ and $u$ commuting with $\iota(\mathbb{Z})$; [[tech.diagonalise-the-relation-matrix]]: the group is $\mathbb{Z}^2$ modulo one relation, put into diagonal form by a change of basis.

**Where else.** [[grp.abelian.smith-normal-form]] and [[grp.abelian.finitely-generated-structure]] do the same for any number of relations; the twisting of classes by $a \mapsto -a$ is [[grp.extensions.twisted-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $Q = \langle t \rangle$ be cyclic of order $n$, let $A$ be a finite $Q$-module, and let $K = \lbrace a \in A : N(a) = 0 \rbrace$. Write $(t - 1)A = \lbrace t \cdot a - a : a \in A \rbrace$. Prove that $(t - 1)A \le K$ and that $|H^2(Q, A)| = |K| / |(t - 1)A|$. Use this to find $|H^2|$ for $C_2$ acting on $\mathbb{Z}/m$ by $a \mapsto -a$.

<details>
<summary>Solution</summary>

The maps $\delta(a) = t \cdot a - a$ and $N$ are homomorphisms $A \to A$, with $\ker \delta = A^Q$, $\operatorname{im} \delta = (t - 1)A$, $\ker N = K$ and $\operatorname{im} N = N(A)$.

*$(t - 1)A \le K$.* $N(t \cdot a) = t \cdot a + t^2 \cdot a + \cdots + t^n \cdot a = N(a)$, since $t^n \cdot a = a$. So $N(t \cdot a - a) = 0$.

*The count.* By the first isomorphism theorem, $A / \ker \delta \cong \operatorname{im} \delta$ and $A / \ker N \cong \operatorname{im} N$, so by Lagrange's theorem $|A| = |A^Q|\, |(t - 1)A| = |K|\, |N(A)|$. By [[grp.extensions.h2-of-cyclic]],

$$|H^2(Q, A)| = \frac{|A^Q|}{|N(A)|} = \frac{|A| / |(t - 1)A|}{|A| / |K|} = \frac{|K|}{|(t - 1)A|} .$$

*The example.* For $t \cdot a = -a$ on $\mathbb{Z}/m$, $N(a) = a - a = 0$, so $K = A$, and $(t - 1)A = \lbrace -2a \rbrace = 2A$. So $|H^2| = |A / 2A|$, which is $2$ for even $m$ and $1$ for odd $m$, in agreement with [[grp.extensions.eg-inverting-cyclic-index-two]].

**Techniques.** None from the registry. The solution applies the first isomorphism theorem to two endomorphisms of $A$ and divides.

**Where else.** The quotient $K / (t - 1)A$ is the first cohomology group of a cyclic group ([[grp.extensions.h1-of-cyclic]]), so the exercise shows that $H^1$ and $H^2$ of a cyclic group acting on a finite module have the same order. The same pair of maps, $t - 1$ and $N$, appears in the transfer ([[grp.extensions.transfer]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.14 form=compute marking=rule level=4 check=attacked,script -->
**Exercise 14.** Find, up to isomorphism, every group of order $16$ that has a cyclic subgroup of order $8$, and show that the groups on your list are pairwise non-isomorphic.

<details>
<summary>Solution</summary>

**Answer.** Six groups. Writing $A = \langle x \rangle \cong C_8$ and $u$ for an element outside $A$: $C_{16}$; $C_8 \times C_2$; the dihedral group $D_8$ ($u x u^{-1} = x^{-1}$, $u^2 = e$); the generalised quaternion group $Q_{16}$ ($u x u^{-1} = x^{-1}$, $u^2 = x^4$); the semidihedral group ($u x u^{-1} = x^3$, $u^2 = e$); and the modular group ($u x u^{-1} = x^5$, $u^2 = e$).

*Reduction.* A subgroup $A$ of index $2$ is normal, so $G$ is an extension of $A = \mathbb{Z}/8$ by $C_2 = \langle t \rangle$, and $t$ acts by an automorphism $a \mapsto \lambda a$ with $\lambda$ a unit modulo $8$ and $\lambda^2 \equiv 1$. The units are $1, 3, 5, 7$, and each squares to $1$ modulo $8$. By [[grp.extensions.factor-set]] and [[grp.extensions.h2-of-cyclic]], for each $\lambda$ the middle groups are those of the classes in $A^Q / N(A)$, where $A^Q = \lbrace a : (\lambda - 1) a = 0 \rbrace$ and $N(a) = (1 + \lambda) a$; and the class of $a$ is the group with $u^2 = a$, $u b u^{-1} = \lambda b$.

- $\lambda = 1$: $A^Q = A$, $N(A) = 2A$, two classes, $a = 0$ and $a = 1$: $C_8 \times C_2$, and the group with $u^2 = x$, which is cyclic of order $16$ generated by $u$.
- $\lambda = 7$: $A^Q = \lbrace 0, 4 \rbrace$, $N = 0$, two classes, $a = 0$ and $a = 4$: $D_8$ and $Q_{16}$.
- $\lambda = 3$: $A^Q = \lbrace a : 2a = 0 \rbrace = \lbrace 0, 4 \rbrace$ and $N(a) = 4a$ takes the values $0, 4$: one class, the semidihedral group.
- $\lambda = 5$: $A^Q = \lbrace a : 4a = 0 \rbrace = \lbrace 0, 2, 4, 6 \rbrace$ and $N(a) = 6a$ takes all even values: one class, the modular group.

So every group of order $16$ with a cyclic subgroup of order $8$ is isomorphic to one of these six, and each of them has one.

*Distinct.* In the group of class $a$ for $\lambda$, the elements outside $A$ are $(b, t)$, with $(b, t)^2 = ((1 + \lambda) b + a, e)$, and $A$ has one involution, $4$. Counting the $b$ with $(1 + \lambda) b + a = 0$:

| group | abelian | involutions |
|---|---|---|
| $C_8 \times C_2$ ($\lambda = 1$, $a = 0$: $2b = 0$) | yes | $1 + 2 = 3$ |
| $C_{16}$ ($\lambda = 1$, $a = 1$: $2b = -1$, no solution) | yes | $1$ |
| $D_8$ ($\lambda = 7$, $a = 0$: every $b$) | no | $1 + 8 = 9$ |
| $Q_{16}$ ($\lambda = 7$, $a = 4$: $0 = 4$, none) | no | $1$ |
| semidihedral ($\lambda = 3$, $a = 0$: $4b = 0$) | no | $1 + 4 = 5$ |
| modular ($\lambda = 5$, $a = 0$: $6b = 0$, so $b \in \lbrace 0, 4 \rbrace$) | no | $1 + 2 = 3$ |

The groups with $\lambda \ne 1$ are non-abelian because $u$ does not commute with $x$. The six pairs (abelian or not, number of involutions) are different, so the groups are pairwise non-isomorphic.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: each group is fixed by $u x u^{-1}$ and $u^2$; [[tech.distinguish-by-an-invariant]]: abelianness and the number of involutions.

**Where else.** [[grp.pgroups.cyclic-maximal-subgroup]] does the same for every order $2^n$ and $p^n$, naming the families [[grp.pgroups.dihedral-quaternion-semidihedral]] and [[grp.pgroups.modular-group]]; the groups of order $8$ are the case $|A| = 4$ (Exercise 2).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.factor-sets.15 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 15.** True or false: every group with a normal subgroup isomorphic to $C_3$ whose quotient is isomorphic to $C_4$ has a subgroup isomorphic to $C_4$.

<details>
<summary>Solution</summary>

**Answer.** True.

Let $A \cong \mathbb{Z}/3$ and $Q = C_4 = \langle t \rangle$. The automorphisms of $\mathbb{Z}/3$ are $a \mapsto a$ and $a \mapsto -a$, so $t$ acts as the identity or by inversion. Trivial: $A^Q = A$ and $N(a) = 4a = a$, so $N(A) = A$. Inversion: $A^Q = \lbrace a : 2a = 0 \rbrace = \lbrace 0 \rbrace$. In both cases $A^Q = N(A)$, so $H^2 = 0$ by [[grp.extensions.h2-of-cyclic]], every extension splits by [[grp.extensions.split-iff-class-zero]], and a complement of $A$ is a subgroup isomorphic to $Q \cong C_4$ ([[grp.extensions.split-iff-complement]]). The middle groups are $C_{12}$ and the dicyclic group of order $12$.

**Techniques.** None from the registry. The solution applies the computation of $H^2$ for a cyclic quotient in two cases.

**Where else.** Exercise 5 is the general coprime case. A Sylow $2$-subgroup gives the complement at once, since it has order $4$ and meets $A$ only in $e$; [[grp.extensions.schur-zassenhaus-abelian-kernel]] is the general form of that shortcut.

</details>

## Techniques in this lesson

**[[tech.choose-a-section-and-measure-its-failure]]: pick representatives and record how far they are from multiplying correctly.** This is the subject of the lesson. The factor set is the measurement; its change under a new section is a coboundary; its class is the invariant. Used in the opening pair, in the proofs of [[grp.extensions.factor-set]] and [[grp.extensions.split-iff-class-zero]], in Proof B for cyclic quotients (a section of powers of one lift), and in Exercises 1, 7 and 9. Where else: [[grp.extensions.central-extension]], where the action term disappears; [[grp.extensions.transfer]], where the failure of a transversal is multiplied up instead of recorded; [[grp.solvable.schur-zassenhaus]], where it is averaged away.

**[[tech.evaluate-a-product-two-ways]]: compute one product with two bracketings.** The cocycle identity is what associativity of $s(x)s(y)s(z)$ says (item 1 of the factor-set theorem), and conversely associativity of the twisted product is the cocycle identity (item 1 of [[grp.extensions.group-from-cocycle]]). Where else: the uniqueness of identities and inverses ([[grp.foundations.group]]), and [[grp.foundations.exponent-two-abelian]].

**[[tech.check-well-definedness]]: show that a definition through a choice does not depend on it.** The class of an extension is defined through a section, and item 2 of the factor-set theorem checks that another section gives a cohomologous cocycle; item 3 checks that an equivalent extension gives the same class. Item 1 of [[grp.extensions.h2-of-cyclic]] does the same for the lift $u$ of $t$. Where else: [[grp.cosets.quotient-group]], [[grp.extensions.transfer]], [[grp.permutations.sign]].

**[[tech.take-an-outside-element-and-find-its-relations]]: describe a group by an element outside a normal subgroup.** For a cyclic quotient, a lift $u$ of the generator is described by $u^n \in A^Q$ and by its action on $A$, and [[grp.extensions.h2-of-cyclic]] says these two data are the whole extension. Used in Proof A for cyclic quotients, in the example of the dihedral and dicyclic groups, and in Exercises 2, 3, 12 and 14. Where else: [[grp.classification.order-8]], [[grp.pgroups.order-p-cubed]], [[grp.pgroups.cyclic-maximal-subgroup]].

**[[tech.distinguish-by-an-invariant]]: tell groups apart by something isomorphisms preserve.** Used to name the middle groups of classes by counting involutions (the example of the dihedral and dicyclic groups, Exercises 2 and 14), by abelianness (Exercises 3, 10 and 14), and, in Exercise 10, with a class invariant in place of a group invariant: $f(x, y) - f(y, x)$, which coboundaries do not change. Where else: [[grp.classification.order-8]], [[grp.classification.order-12]].

**[[tech.bezout-on-exponents]]: use $1 = \alpha n + \beta m$ to divide by $n$ in a group of order $m$.** Used in Exercise 5, to write a fixed element as a norm. Where else: [[grp.foundations.order-of-power]], [[grp.solvable.schur-zassenhaus]], [[grp.extensions.order-kills-cohomology]].

**[[tech.tabulate-and-guess]]: compute small cases and look for the pattern.** Used in Exercise 8, on sums of classes and on extensions of $C_p$ by $C_p$. Where else: [[grp.classification.order-up-to-15]].

**[[tech.diagonalise-the-relation-matrix]]: present an abelian group as $\mathbb{Z}^n$ modulo relations and change bases.** Used in Exercise 12, for the middle groups of $H^2(C_6, \mathbb{Z})$. Where else: [[grp.abelian.smith-normal-form]], [[grp.abelian.finitely-generated-structure]].

**[[tech.search-the-small-groups-first]]: try the smallest cases in turn.** Used in the least-order claims of the false statements on factor sets and on counting groups, where every module of order below $8$ is run through. Where else: [[grp.zoo.counterexamples]].

One move recurs that the registry does not list: *evaluate a relation of $Q$ on lifts.* If a word $w$ in $Q$ equals $e$, the same word in lifts lies in the kernel, and how it changes with the lifts gives an invariant. Here it is $t^n = e$ giving $u^n \in A^Q$ (item 1 of [[grp.extensions.h2-of-cyclic]]), $u$ commuting with $u^2$ in [[grp.extensions.false-any-function-is-a-factor-set]] and Exercise 6, and $u^6$ in Exercise 12. It is proposed for the registry in the report on this lesson, not yet registered.

Exercises 4, 11, 13 and 15 use none of these techniques; each says so in its solution, with what it uses in their place. Exercise 6 uses none either: its solution tests each step against the definition.

## Connections

- **What the lesson uses.** The action of an extension with abelian kernel ([[grp.extensions.outer-action]]), the definition of equivalence and the five lemma ([[grp.extensions.extension]], [[grp.extensions.equivalence-is-isomorphism]]), sections and splitting ([[grp.extensions.section]], [[grp.extensions.split-extension]], [[grp.extensions.split-iff-complement]]), and the semidirect product ([[grp.products.semidirect-product]]).
- **What it specialises to.** The split extensions form the class $0$ ([[grp.extensions.split-iff-class-zero]]); central extensions are the case of the trivial action ([[grp.extensions.central-extension]]), where the cocycle identity loses its action term and, for abelian $Q$, the antisymmetric part $f(x, y) - f(y, x)$ becomes the commutator pairing ([[grp.extensions.commutator-pairing]]). The cyclic case is computed completely ([[grp.extensions.h2-of-cyclic]]) and gives the groups with a cyclic normal subgroup of index $2$ (the example of dihedral and dicyclic groups, Exercises 2, 3 and 14), which [[grp.pgroups.cyclic-maximal-subgroup]] reaches by hand.
- **What it is the same idea as.** [[grp.extensions.complements-and-h1]] measures a homomorphic section against another: two homomorphic sections differ by a cochain $c$ with $dc = 0$, a derivation, and the complements correspond to derivations up to principal ones. Here a section is any function, so changing it by $c$ adds $dc$, and what survives is the class in $Z^2 / B^2$. The two lessons are the degrees $1$ and $2$ of one construction.
- **What it is easily confused with.** A factor set with its class (a non-zero factor set may be cohomologous to $0$); classes with groups (several classes can share a middle group); the groups $Q$ and $A$ with the module (the action changes $H^2$). Each is a false statement above with a witness. The hypothesis that $A$ is abelian cannot be dropped as stated ([[grp.extensions.false-lifts-give-an-action]]).
- **What uses it.** The next lesson of this cluster classifies central extensions through it ([[grp.extensions.central-extension]]); the lesson after that shows $|Q| \cdot H^2(Q, A) = 0$ for finite $Q$ and deduces that extensions of coprime order split ([[grp.extensions.order-kills-cohomology]], [[grp.extensions.schur-zassenhaus-abelian-kernel]]); the classification of the groups of order $p^3$ and of $p$-groups with a cyclic subgroup of index $p$ can be read as computations of $H^2$ of a cyclic group.
- No connection outside group theory was looked for, beyond the carry of school arithmetic in the opening pair.

## Check record

Written on 5 December 2026, and attacked twice on the same day (rounds 1 and 2 below). Every unit is marked `attacked`; the units whose every concrete claim the script asserts are also marked `script`.

**Script.** `checks/factor_sets.py` builds every module by its multiplication table, enumerates all normalised functions $Q \times Q \to A$ and keeps those satisfying the cocycle identity, enumerates coboundaries from normalised cochains, and builds the group of each cocycle to identify its middle group by abelianness and the numbers of elements of each order. It asserts every concrete claim of these units, which carry the mark `script` as well as `attacked`: the opening pair (the carries for $\mathbb{Z}/100$; the sign table of $Q_8$ computed from $2 \times 2$ complex matrices, its asymmetry and the cocycle identity); the false statements on arbitrary functions, on non-zero factor sets (with the least-order sweep) and on counting groups by classes (with the sweep of all modules below order $8$, and the modules of order $8$ quoted); and the answers of Exercises 1, 2, 4, 10, 11, 14 and 15. It also checks instances only, which do not earn the mark: item 5 of the definition (for six modules, $H^2$ computed from all functions $Q \times Q \to A$ and all functions $Q \to A$ has the same order as the normalised one, and subtracting $d$ of the constant $f(e, e)$ normalises every cocycle); the example of dihedral and dicyclic groups for $3 \le m \le 8$ (class counts and involution counts; the example is stated for every $m$); the finite case of the false statement on the action (the remark on $\mathbb{Z}$ is not checked); for Exercise 12, the Smith normal forms of the six vectors $(k, -6)$ and the values $\gcd(k, 6)$, but not the identification of $H^2(C_6, \mathbb{Z})$ or of the middle groups; the theorem on cyclic quotients for fifteen modules (every cocycle has $\Phi(f) \in A^Q$; $\Phi(dc) = N(c(t))$; $f$ is a coboundary exactly when $\Phi(f) \in N(A)$; every carry cocycle with $a \in A^Q$ is a cocycle and $f_a + f_b = f_{a+b}$; every cocycle is cohomologous to its carry cocycle; a carry cocycle with $a \notin A^Q$ is not a cocycle); the formula of Exercise 13 for the same fifteen modules; the claims of Exercise 6 about $\mathbb{Z}/4$ with inversion; and part (a) and the cases $p = 2, 3$ of part (c) of Exercise 8. The definitions, theorems and proofs carry `attacked` without `script`: they are general statements that no finite check covers.

### Attack round 1 (5 December 2026)

The attacker read the whole lesson, re-derived every proof and solution by hand, and recomputed every concrete claim by brute force in its own scripts, including the sign table of $Q_8$, the answers of Exercises 1, 2, 4, 9, 10, 11, 12, 13, 14 and 15, the least-order sweeps of the false statements and the class counts of the example. It found no false mathematical statement. It raised nine objections, one *unclear*, one *gap* and seven *nits*. All nine were checked and accepted; all are fixed, and none is open.

1. [[grp.extensions.two-cocycle]], unclear: the definition uses normalised cocycles and cochains without saying that the usual definition with all functions gives the same group. *Fixed:* item 5 of the definition says so, and the proof [[grp.extensions.two-cocycle.proof-everything-is-additive]] now proves it (the identity at $(e, e, z)$ and $(x, e, e)$ fixes $f(e, z)$ and $f(x, e)$, subtracting $d$ of a constant normalises $f$, and a normalised $dc$ forces $c(e) = 0$). The script checks six instances.
2. [[x.grp.extensions.factor-sets.08]], gap: part (b) did not check that the Baer sum $E''$ has the given action, or that $s''$ is normalised. *Fixed:* both checks are added after the computation of the factor set of $s''$.
3. [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]], nit: the step $a = \Phi(f_a)$ fails for $n = 1$. *Fixed:* the step is stated for $n \ge 2$, and the case $n = 1$, where $N(A) = A$, is treated separately.
4. [[x.grp.extensions.factor-sets.12]], nit: the solution did not check that $(k, -6)$ lies in $\ker \varphi$. *Fixed:* $\varphi(k, -6) = \iota(k)\, u^{-6} = e$ is added.
5. The comparison paragraph at the end of [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]], nit: it said that Exercise 1 and the examples are done by Proof B, but they use the $u^n$ description of item 1 and the formula $A^Q / N(A)$. *Fixed:* the clause is removed.
6. Techniques section against [[x.grp.extensions.factor-sets.12]], nit: the section listed Exercise 12 under [[tech.take-an-outside-element-and-find-its-relations]] and the exercise did not. *Fixed:* the solution does make the move (a lift $u$ outside the normal cyclic subgroup, with $u^6 = \iota(k)$ and its action on the kernel), so the technique is added to its Techniques line.
7. [[x.grp.extensions.factor-sets.07]], nit: the reason of step (3) did not cover the change from $\iota(c(xy))^{-1}$ to $\iota(-c(xy))$. *Fixed:* the reason now says that $\iota$ is a homomorphism, and the solution mentions the change. The same unstated step in item 2 of [[grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity]] is fixed the same way.
8. Front matter, nit: the reason for `grp.classification.order-8` cited Exercise 6, which counts nothing, and the reason for `grp.homs.aut-of-cyclic` cited Exercise 3, whose kernel is $\mathbb{Z}$. *Fixed:* Exercise 6 is dropped from the first reason. Exercise 3 is dropped from the second, rather than writing "of $\mathbb{Z}/m$ or of $\mathbb{Z}$", because the planned statement `grp.homs.aut-of-cyclic` is about $\operatorname{Aut}(\mathbb{Z}/n)$ only; the solution of Exercise 3 now finds the automorphisms of $\mathbb{Z}$ itself (the image of $1$ must be a generator, $1$ or $-1$).
9. [[grp.extensions.eg-inverting-cyclic-index-two]], nit: "$u^2 = m/2$" equates an element of $G$ with an element of $A$. *Fixed:* the example now writes $u^2 = \iota(m/2)$ and $u\, \iota(a)\, u^{-1} = \iota(-a)$. The attacker's premise that the lesson keeps $\iota$ explicit everywhere else is not quite right: the solutions of Exercises 2, 3, 6, 8 and 14 also write $u^2 = a$. Rather than rewrite them, the introduction now states that shorthand for solutions.

Added after round 1, and re-derived in round 2: item 5 of [[grp.extensions.two-cocycle]] and its proof; the new sentences in the solutions of Exercises 3, 7, 8 and 12; the case $n = 1$ in Proof B; the new reason in the proof of the factor-set theorem; the new wording of the example; the convention sentence in the introduction; and the changed front-matter reasons.

### Attack round 2 (5 December 2026)

The second attacker re-derived by hand the text changed after round 1 and checked that each round-1 objection was resolved. *Units examined:* the introduction (including the shorthand sentence); [[grp.extensions.two-cocycle]] (all five items); [[grp.extensions.two-cocycle.proof-everything-is-additive]]; [[grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity]]; [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]] with the comparison paragraph after it (reading the statement of [[grp.extensions.h2-of-cyclic]] and Proof A for context); [[grp.extensions.eg-inverting-cyclic-index-two]]; [[x.grp.extensions.factor-sets.03]], [[x.grp.extensions.factor-sets.07]], [[x.grp.extensions.factor-sets.08]] and [[x.grp.extensions.factor-sets.12]]; the front-matter reasons for `grp.homs.aut-of-cyclic` and `grp.classification.order-8`; and the Techniques paragraph on [[tech.take-an-outside-element-and-find-its-relations]]. It also recomputed, in its own scripts, the unnormalised $H^2$ of five small modules (always equal in order to the normalised one) and the Baer sum of Exercise 8(b) for four modules (in each, $D$ is normal, $s''$ has factor set $f + g$ and the action is the given one). It judged all nine round-1 objections resolved and found no false statement and no failing proof. It raised six objections, one *unclear* and five *nits*. All six were checked and accepted; all are fixed, and none is open.

1. [[grp.extensions.two-cocycle.proof-everything-is-additive]], nit: the proof now proves item 5, but its title, *Idea* and *Uses* did not say so, and it showed only that the map of item 5 is onto with trivial kernel, without saying that it is a well-defined homomorphism. *Fixed:* the title and the *Idea* now cover item 5; the item-5 paragraph first notes that $Z^2 \le Z^2_{\mathrm{all}}$ and $B^2 \le B^2_{\mathrm{all}} \le Z^2_{\mathrm{all}}$ (the expansion and the proof that $d$ is a homomorphism do not use $c(e) = 0$), so that inclusion induces a homomorphism of quotients, and then shows it is onto with kernel $0$; *Uses* adds the induced homomorphism on a quotient.
2. The introduction, nit: the shorthand "$a \in A$ stands for $\iota(a)$" was stated for solutions only, but it is also used in false statements, in the *Idea* of Proof A and in commentary, and the reverse form (an element of $\iota(A)$ written additively, $\iota(A)$ written $A$) appears in Exercises 3 and 6. *Fixed:* the introduction now says that the steps of the proofs always write $\iota$ (checked: they do), and that elsewhere the shorthand is used in both directions, with an example of each.
3. The comparison paragraph after [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]], unclear: (a) "Proof B generalises to computing $H^2$ for other groups" was followed by "Neither proof extends to a non-cyclic $Q$"; (b) "it shows exactly which $c$ splits the extension" is off by a sign, since Proof B's $c$ has $dc = f_a$ and the splitting needs $-c$. *Fixed:* (a) now says that Proof B's method computes $H^2$ for other groups but neither proof's conclusion extends; (b) now says that Proof B exhibits the homomorphic section $t^i \mapsto \iota(-c(t^i))\, u^i$, and notes that it is $t^i \mapsto v^i$ for Proof A's $v = \iota(-b)\, u$.
4. [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]], nit: the opening list of steps taken from Proof A omitted the cocycle formula $a_{s(t)} = \Phi(f_s)$, which the proof cites and which alone gives the last sentence of item 2, and omitted $\Phi(f_a) = a$ for $n \ge 2$. *Fixed:* both are added to the list, with what the cocycle formula gives.
5. [[x.grp.extensions.factor-sets.08]], nit: part (b) did not say that $\pi''$ is well defined or onto, and used $(e, \iota'(b)) D = (\iota(b), e) D$ before stating it. *Fixed:* well-definedness ($\pi$ kills $\iota(A)$) and surjectivity ($\pi''(s''(x)) = x$) are added, the identity is stated before the kernel is computed, and the kernel computation is written out.
6. Front matter, reason for `grp.homs.aut-of-cyclic`, nit: it cited Exercise 2, whose actions are given in the statement and whose only list of actions is on $V_4$. *Fixed:* Exercise 2 is dropped; the reason now cites the false statements on non-zero factor sets ($\operatorname{Aut}(C_2)$ trivial) and on counting groups ($\operatorname{Aut}(C_3) \cong C_2$), which do use it, with Exercises 4, 14 and 15.

Changed after round 2, and so not re-attacked (there is no third round): [[grp.extensions.two-cocycle.proof-everything-is-additive]] (title, *Idea*, the item-5 paragraph, *Uses*); [[grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle]] (the opening list and the comparison paragraph); [[x.grp.extensions.factor-sets.08]] (part (b)); the introduction's shorthand sentence; and the front-matter reason for `grp.homs.aut-of-cyclic`. No concrete claim changed, so the script is unchanged.
