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
    reason: The first proof for cyclic quotients shows splitting by exhibiting a complement; Exercise 3 identifies a split extension with a semidirect product.
  - id: grp.products.semidirect-product
    reason: The zero class is the class of the semidirect product, whose multiplication (n, h)(m, k) = (n f(h)(m), hk) is the product of the group built from the zero cocycle.
  - id: grp.order.well-defined-map
    reason: The class of an extension is defined through a choice of section, and the proofs check that it does not depend on the choice.
  - id: grp.homs.aut-of-cyclic
    reason: The examples and Exercises 2, 3, 4, 14 and 15 list the actions of a cyclic group on a cyclic kernel through the automorphisms a -> ua of Z/m with u a unit.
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
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# Factor sets and the second cohomology group for an abelian kernel

Throughout, $Q$ is a group with identity $e$, and $A$ is an abelian group written additively, with zero $0$. An extension of $A$ by $Q$ is written $1 \to A \xrightarrow{\iota} G \xrightarrow{\pi} Q \to 1$, with kernel $A$ and quotient $Q$ ([[grp.extensions.extension]]); some books call the same thing an extension of $Q$ by $A$. The middle group $G$ is written multiplicatively. Since $\iota$ is injective, $\iota(a)\iota(b) = \iota(a + b)$, and sums in $A$ become products in $G$.

By item 4 of [[grp.extensions.outer-action]], an extension with abelian kernel has an *action*: for $x \in Q$ and any $g \in G$ with $\pi(g) = x$,

$$\iota(x \cdot a) = g\, \iota(a)\, g^{-1} ,$$

and $x \cdot a$ does not depend on the lift $g$ chosen. This is an action of $Q$ on $A$ by automorphisms.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-carry-and-quaternion-signs check=script -->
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

$$\big(s(x) + s(y)\big) + s(z) = s(xyz) + f(x, y) + f(x + y, z), \qquad s(x) + \big(s(y) + s(z)\big) = s(xyz) + f(y, z) + f(x, y + z),$$

with sums in $Q$ taken modulo $10$, so associativity forces $f(y, z) + f(x, y + z) = f(x, y) + f(x + y, z)$: both sides count the carries in adding three digits. In Case 2 the same computation gives $f(y, z)\, f(x, yz) = f(x, y)\, f(xy, z)$, because $A$ is central, so a sign can be moved to the front past any factor. The general case, where $A$ need not be central, adds one twist: a correction $f(y, z)$ that has to be moved past $s(x)$ is changed by conjugation by $s(x)$. That identity, with the twist, is [[grp.extensions.factor-set]].

The order of the factors matters in Case 2: $f$ is not symmetric, and that is where $Q_8$ fails to be abelian, since $s(\bar\imath) s(\bar\jmath)$ and $s(\bar\jmath) s(\bar\imath)$ differ by $f(\bar\imath,\bar\jmath) f(\bar\jmath,\bar\imath)^{-1} = -1$. In Case 1 everything commutes and $f$ is symmetric. Lesson [[lesson.grp.extensions.central-extensions]] takes up that difference.

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.two-cocycle check=none -->
**Definition and proposition (cocycles, coboundaries and $H^2$).** A *$Q$-module* is an abelian group $A$ together with an action of $Q$ on $A$ by automorphisms: $e \cdot a = a$, $(xy) \cdot a = x \cdot (y \cdot a)$ and $x \cdot (a + b) = x \cdot a + x \cdot b$ for $x, y \in Q$ and $a, b \in A$. Equivalently, a homomorphism $Q \to \operatorname{Aut}(A)$. The *trivial* action has $x \cdot a = a$ for all $x$ and $a$.

For a $Q$-module $A$:

1. A *normalised $1$-cochain* is a function $c \colon Q \to A$ with $c(e) = 0$. They form an abelian group $C^1(Q, A)$ under pointwise addition.
2. A *normalised $2$-cocycle* is a function $f \colon Q \times Q \to A$ with $f(e, y) = f(x, e) = 0$ for all $x, y$, satisfying the *cocycle identity*

   $$x \cdot f(y, z) + f(x, yz) = f(x, y) + f(xy, z) \qquad \text{for all } x, y, z \in Q .$$

   They form a subgroup $Z^2(Q, A)$ of the group of all functions $Q \times Q \to A$ under pointwise addition.
3. For $c \in C^1(Q, A)$, its *coboundary* is $(dc)(x, y) = c(x) + x \cdot c(y) - c(xy)$. Then $dc \in Z^2(Q, A)$, and $d \colon C^1(Q, A) \to Z^2(Q, A)$ is a homomorphism. Its image $B^2(Q, A)$ is the group of *normalised $2$-coboundaries*.
4. The *second cohomology group* is the quotient $H^2(Q, A) = Z^2(Q, A) / B^2(Q, A)$. Two cocycles in the same coset are *cohomologous*; the coset of $f$ is its *class* $[f]$.

Everything depends on the action, and the notation hides it: the same groups $Q$ and $A$ with two different actions can have different $H^2$ ([[grp.extensions.false-h2-ignores-the-action]]).

<!-- unit: kind=theorem id=grp.extensions.factor-set check=none -->
**Theorem (factor sets).** Let $E = (G, \iota, \pi)$ be an extension of an abelian group $A$ by $Q$, and make $A$ a $Q$-module by the action of $E$. For a normalised section $s$ of $E$ ([[grp.extensions.section]]) define its *factor set* $f_s \colon Q \times Q \to A$ by

$$\iota\big(f_s(x, y)\big) = s(x)\, s(y)\, s(xy)^{-1} .$$

1. $f_s$ is a normalised $2$-cocycle.
2. If $s'$ is another normalised section, there is exactly one $c \in C^1(Q, A)$ with $s'(x) = \iota(c(x))\, s(x)$ for all $x$, and $f_{s'} = f_s + dc$. So the class $[E] = [f_s] \in H^2(Q, A)$ does not depend on the section. Conversely, for every $c \in C^1(Q, A)$, the rule $s'(x) = \iota(c(x))\, s(x)$ defines a normalised section.
3. Equivalent extensions of $A$ by $Q$ have the same action and the same class.
4. Fix a $Q$-module $A$. The rule $E \mapsto [E]$ induces a bijection from the set of equivalence classes of extensions of $A$ by $Q$ whose action is the given one onto $H^2(Q, A)$.

The hypothesis that $A$ is abelian is what gives an action at all. For a non-abelian kernel, conjugation by $s(x)$ depends on the choice of $s(x)$, and $x \mapsto$ (conjugation by $s(x)$) need not be a homomorphism ([[grp.extensions.false-lifts-give-an-action]]); the theory of this lesson does not apply as stated.

<!-- unit: kind=theorem id=grp.extensions.group-from-cocycle check=none -->
**Theorem (the group of a cocycle).** Let $A$ be a $Q$-module and $f \colon Q \times Q \to A$ a function with $f(e, y) = f(x, e) = 0$ for all $x, y$. On the set $A \times Q$ define

$$(a, x)(b, y) = \big(a + x \cdot b + f(x, y),\ xy\big) .$$

1. This product is associative if and only if $f$ satisfies the cocycle identity.
2. If $f \in Z^2(Q, A)$, the set $A \times Q$ with this product is a group $G_f$, with identity $(0, e)$ and inverse $(a, x)^{-1} = \big({-x^{-1}} \cdot a - f(x^{-1}, x),\ x^{-1}\big)$.
3. With $\iota(a) = (a, e)$ and $\pi(a, x) = x$, $G_f$ is an extension of $A$ by $Q$ whose action is the given one, and $s(x) = (0, x)$ is a normalised section with factor set $f_s = f$. Every element of $G_f$ is $(a, x) = \iota(a)\, s(x)$.

For $f = 0$ the product is $(a, x)(b, y) = (a + x \cdot b, xy)$, the semidirect product $A \rtimes Q$ of [[grp.products.semidirect-product]].

<!-- unit: kind=theorem id=grp.extensions.split-iff-class-zero check=none -->
**Theorem (split means class zero).** Let $E$ be an extension of an abelian group $A$ by $Q$, with its action, and let $s$ be a normalised section. For $c \in C^1(Q, A)$, the section $x \mapsto \iota(c(x))\, s(x)$ is a homomorphism if and only if $dc = -f_s$. Consequently $E$ splits ([[grp.extensions.split-extension]]) if and only if $[E] = 0$ in $H^2(Q, A)$. The extensions with a given action that split are exactly those equivalent to the standard extension $1 \to A \to A \rtimes Q \to Q \to 1$, whose class is $0$.

<!-- unit: kind=theorem id=grp.extensions.h2-of-cyclic check=none -->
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

<!-- unit: kind=proof id=grp.extensions.two-cocycle.proof-everything-is-additive of=grp.extensions.two-cocycle check=none -->
**Proof that $Z^2$ is a group and $d$ lands in it.**

*Idea.* Every condition in the definition is a sum of terms each of which is additive in $f$ or in $c$, because each $x$ acts by an automorphism; the rest is one expansion.

*$C^1(Q, A)$ and $Z^2(Q, A)$ are groups.* The functions $Q \to A$, and the functions $Q \times Q \to A$, form abelian groups under pointwise addition, because $A$ does. The conditions $c(e) = 0$ and $f(e, y) = f(x, e) = 0$ hold for $0$ and are preserved by sums and negatives. If $f$ and $g$ satisfy the cocycle identity, so does $f - g$: each $x$ acts by an automorphism, so $x \cdot (f - g)(y, z) = x \cdot f(y, z) - x \cdot g(y, z)$, and subtracting the identity for $g$ from the identity for $f$ gives the identity for $f - g$. By the subgroup test, $Z^2(Q, A)$ is a subgroup.

*$dc$ is normalised.* $(dc)(e, y) = c(e) + e \cdot c(y) - c(y) = 0$, since $c(e) = 0$ and $e$ acts as the identity; $(dc)(x, e) = c(x) + x \cdot 0 - c(x) = 0$.

*$dc$ satisfies the cocycle identity.* Expand both sides, using $x \cdot (y \cdot a) = (xy) \cdot a$ and additivity of the action:

$$\begin{aligned} x \cdot (dc)(y, z) + (dc)(x, yz) &= x \cdot c(y) + xy \cdot c(z) - x \cdot c(yz) + c(x) + x \cdot c(yz) - c(xyz) \\ &= c(x) + x \cdot c(y) + xy \cdot c(z) - c(xyz), \\ (dc)(x, y) + (dc)(xy, z) &= c(x) + x \cdot c(y) - c(xy) + c(xy) + xy \cdot c(z) - c(xyz) \\ &= c(x) + x \cdot c(y) + xy \cdot c(z) - c(xyz) . \end{aligned}$$

*$d$ is a homomorphism.* $(d(c + c'))(x, y) = (dc)(x, y) + (dc')(x, y)$ because $x \cdot (c(y) + c'(y)) = x \cdot c(y) + x \cdot c'(y)$.

So $B^2(Q, A)$, the image of a homomorphism, is a subgroup of the abelian group $Z^2(Q, A)$, and the quotient $H^2(Q, A)$ is an abelian group. $\blacksquare$

*Uses.* The subgroup test, and that a quotient of an abelian group by a subgroup is a group.
*Packaging.* Direct: verification.

<!-- unit: kind=proof id=grp.extensions.factor-set.proof-associativity-is-the-cocycle-identity of=grp.extensions.factor-set check=none -->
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

*Item 2.* $s'(x)$ and $s(x)$ both lie over $x$, so $\pi(s'(x) s(x)^{-1}) = e$ and $s'(x) s(x)^{-1} = \iota(c(x))$ for exactly one $c(x) \in A$. Since $s'(e) = s(e) = e$, $c(e) = 0$, so $c \in C^1(Q, A)$. Conversely, for any $c \in C^1(Q, A)$, the element $\iota(c(x)) s(x)$ lies over $x$ and equals $e$ when $x = e$, so $x \mapsto \iota(c(x)) s(x)$ is a normalised section. Now compute, using $(\dagger)$ to move $\iota(c(y))$ to the left past $s(x)$, and then $(\ast)$:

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

<!-- unit: kind=proof id=grp.extensions.group-from-cocycle.proof-expand-both-bracketings of=grp.extensions.group-from-cocycle check=none -->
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

<!-- unit: kind=proof id=grp.extensions.split-iff-class-zero.proof-correct-the-section of=grp.extensions.split-iff-class-zero check=none -->
**Proof that split means class zero.**

*Idea.* A section is a homomorphism exactly when its factor set is $0$, and changing the section by $c$ adds $dc$. So a homomorphic section can be reached from $s$ exactly when $-f_s$ is a coboundary.

By item 2 of [[grp.extensions.factor-set]], $s_c(x) = \iota(c(x))\, s(x)$ is a normalised section with factor set $f_s + dc$. By $(\ast)$ in that proof, $s_c(x)\, s_c(y) = \iota\big((f_s + dc)(x, y)\big)\, s_c(xy)$, so $s_c$ is a homomorphism if and only if $(f_s + dc)(x, y) = 0$ for all $x, y$ ($\iota$ is injective), that is, if and only if $dc = -f_s$.

If $E$ splits, it has a homomorphic section $\sigma$, which is normalised ([[grp.extensions.split-extension]]); then $f_\sigma = 0$ and $[E] = [f_\sigma] = 0$. Conversely, if $[E] = 0$ then $f_s = dc_0$ for some $c_0 \in C^1(Q, A)$, and $c = -c_0$ has $dc = -f_s$ because $d$ is a homomorphism ([[grp.extensions.two-cocycle]]); so $s_c$ is a homomorphic section and $E$ splits.

The standard extension $A \to A \rtimes Q \to Q$, with $a \mapsto (a, e)$ and $(a, x) \mapsto x$, is the extension $G_0$ of [[grp.extensions.group-from-cocycle]], whose section $x \mapsto (0, x)$ has factor set $0$; so its class is $0$. By item 4 of [[grp.extensions.factor-set]], the extensions with the given action and class $0$ are exactly those equivalent to it. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.extensions.two-cocycle]], [[grp.extensions.split-extension]].
*Packaging.* Direct, both directions.

<!-- unit: kind=proof id=grp.extensions.h2-of-cyclic.proof-nth-power-of-a-lift of=grp.extensions.h2-of-cyclic check=none -->
**Proof A for cyclic quotients: the $n$-th power of a lift.**

*Idea.* A lift $u$ of the generator $t$ has $u^n$ in the kernel, and $u^n$ is the whole of what an extension of $A$ by a cyclic group can hide. Changing the lift changes $u^n$ by a norm; and when $u^n$ is a norm, some lift has $u^n = e$ and generates a complement.

*Preliminaries.* Since $t$ generates $Q$, an element fixed by $t$ is fixed by every $t^k$, by induction on $k$; so $A^Q$ is the set of elements fixed by all of $Q$. It is the kernel of the homomorphism $a \mapsto t \cdot a - a$, so a subgroup. $N$ is a sum of the homomorphisms $a \mapsto t^k \cdot a$, so a homomorphism. And $t \cdot N(a) = t \cdot a + t^2 \cdot a + \cdots + t^n \cdot a = N(a)$, since $t^n \cdot a = e \cdot a = a$ is the term $a$ moved to the end; so $N(A) \le A^Q$.

*Item 1.* $\pi(u^n) = t^n = e$, so $u^n = \iota(a_u)$ for one $a_u \in A$. The element $u$ commutes with $u^n$, and conjugation by $u$, a lift of $t$, sends $\iota(a_u)$ to $\iota(t \cdot a_u)$; so $t \cdot a_u = a_u$. Every other lift of $t$ is $\iota(b)\, u$ with $b \in A$, since lifts of $t$ form the coset $\iota(A)\, u$. By induction on $m \ge 1$,

$$(\iota(b)\, u)^m = \iota\big(b + t \cdot b + \cdots + t^{m-1} \cdot b\big)\, u^m :$$

the case $m = 1$ is clear, and for the step multiply by $\iota(b)\, u$ on the right and use $u^m\, \iota(b) = \iota(t^m \cdot b)\, u^m$, which is the rule $(\dagger)$ of the proof of [[grp.extensions.factor-set]], because $u^m$ is a lift of $t^m$. At $m = n$ this gives $a_{\iota(b) u} = a_u + N(b)$. If $\theta$ is a morphism from $E$ to $E'$, then $\theta(u)$ is a lift of $t$ in $E'$ and $\theta(u)^n = \theta(\iota(a_u)) = \iota'(a_u)$. So the coset $a_u + N(A)$ depends only on the equivalence class of $E$.

*The cocycle formula.* Let $s$ be a normalised section of $E$ and $u = s(t)$. By induction on $m$ with $1 \le m \le n$,

$$u^m = \iota\Big(\sum_{k=1}^{m-1} f_s(t^k, t)\Big)\, s(t^m) :$$

for $m = 1$ the sum is empty; for the step, multiply on the right by $u = s(t)$ and use $s(t^m)\, s(t) = \iota(f_s(t^m, t))\, s(t^{m+1})$. At $m = n$, $s(t^n) = s(e) = e$, so $a_u = \Phi(f_s)$, where $\Phi(f) = \sum_{k=1}^{n-1} f(t^k, t)$. Applied to $G_f$ with $s(x) = (0, x)$, whose factor set is $f$, this shows $\Phi(f) \in A^Q$ for every $f \in Z^2(Q, A)$. $\Phi$ is additive in $f$, so $f \mapsto \Phi(f) + N(A)$ is a homomorphism $Z^2(Q, A) \to A^Q / N(A)$, and it sends $f_s$ to the coset of item 1.

*Coboundaries go to $0$.* For $c \in C^1(Q, A)$, the terms $c(t^k) - c(t^{k+1})$ telescope:

$$\Phi(dc) = \sum_{k=1}^{n-1} \big(c(t^k) + t^k \cdot c(t) - c(t^{k+1})\big) = c(t) - c(t^n) + \sum_{k=1}^{n-1} t^k \cdot c(t) = N(c(t)),$$

since $c(t^n) = c(e) = 0$. So $\Phi(B^2) \subseteq N(A)$.

*Only coboundaries go to $0$.* Let $f \in Z^2(Q, A)$ with $\Phi(f) = N(b)$. In $G_f$ the lift $u = (0, t)$ has $u^n = \iota(N(b))$, so the lift $v = \iota(-b)\, u$ has $v^n = \iota(N(b) + N(-b)) = e$. Let $K = \lbrace v^k : 0 \le k \le n - 1 \rbrace$, the cyclic subgroup generated by $v$. $\pi(v^k) = t^k$, and these are distinct for $0 \le k \le n - 1$, so $\pi$ maps $K$ bijectively onto $Q$. Hence $K \cap \iota(A) = \lbrace e \rbrace$, and $K\, \iota(A) = G_f$ because every $g$ has $\pi(g) = \pi(v^k)$ for some $k$, so $g\, v^{-k} \in \iota(A)$. So $K$ is a complement of $\iota(A)$, the extension $G_f$ splits by [[grp.extensions.split-iff-complement]], its class is $0$ by [[grp.extensions.split-iff-class-zero]], and its class is $[f]$ by [[grp.extensions.group-from-cocycle]]. So $f \in B^2(Q, A)$.

*Item 3, and surjectivity.* Write $i \oplus j$ for the remainder of $i + j$ on division by $n$, so that $t^i t^j = t^{i \oplus j}$, and $\kappa(i, j) = 1$ if $i + j \ge n$, $0$ otherwise, so that $i + j = (i \oplus j) + n\, \kappa(i, j)$ for $0 \le i, j \le n - 1$. Then $f_a(t^i, t^j) = \kappa(i, j)\, a$. It is normalised: $\kappa(0, j) = \kappa(i, 0) = 0$. Because $a \in A^Q$, $t^i \cdot f_a(t^j, t^k) = f_a(t^j, t^k)$, so the cocycle identity at $(t^i, t^j, t^k)$ says

$$\kappa(j, k) + \kappa(i, j \oplus k) = \kappa(i, j) + \kappa(i \oplus j, k) .$$

Both sides equal the number of carries, $\lfloor (i + j + k)/n \rfloor$. For the left side, $i + j + k = i + (j \oplus k) + n\,\kappa(j, k) = \big(i \oplus (j \oplus k)\big) + n\big(\kappa(i, j \oplus k) + \kappa(j, k)\big)$ with $0 \le i \oplus (j \oplus k) \le n - 1$; the right side is the same with the brackets the other way. So $f_a \in Z^2(Q, A)$. Only the term $k = n - 1$ of $\Phi(f_a) = \sum_{k=1}^{n-1} \kappa(k, 1)\, a$ is non-zero, so $\Phi(f_a) = a$: the homomorphism of item 2 is surjective. Pointwise, $f_a + f_b = f_{a + b}$.

So item 2 holds: the homomorphism $Z^2 \to A^Q / N(A)$ is surjective with kernel $B^2$, and by the first isomorphism theorem it induces $H^2(Q, A) \cong A^Q / N(A)$. For item 3: $\Phi(f - f_{\Phi(f)}) = 0$, so every $f$ is cohomologous to $f_{\Phi(f)}$; and $[f_a] = [f_b]$ exactly when $\Phi(f_a - f_b) = a - b$ lies in $N(A)$. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]] (the rules $(\ast)$ and $(\dagger)$), [[grp.extensions.group-from-cocycle]], [[grp.extensions.split-iff-complement]], [[grp.extensions.split-iff-class-zero]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; the injectivity step builds a complement.

<!-- unit: kind=proof id=grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle of=grp.extensions.h2-of-cyclic check=none -->
**Proof B for cyclic quotients: change the section to powers of one lift.**

*Idea.* Choose the section $t^i \mapsto u^i$ made of powers of a single lift. Its factor set is a carry cocycle, so every class has a carry representative; then decide by an explicit cochain when a carry cocycle is a coboundary.

The preliminaries, item 1, the fact that $f_a$ is a cocycle with $f_a + f_b = f_{a+b}$, and the formula $\Phi(dc) = N(c(t))$ are as in Proof A.

*Every cocycle is cohomologous to a carry cocycle.* Let $f \in Z^2(Q, A)$, and in $G_f$ let $u = (0, t)$, so that $u^n = \iota(a)$ with $a = \Phi(f) \in A^Q$ (Proof A, the cocycle formula). Define $s'(t^i) = u^i$ for $0 \le i \le n - 1$; this names each element of $Q$ once, $\pi(u^i) = t^i$, and $s'(e) = u^0 = e$, so $s'$ is a normalised section. For $0 \le i, j \le n - 1$: if $i + j \le n - 1$ then $s'(t^i)\, s'(t^j) = u^{i + j} = s'(t^{i + j})$; if $i + j \ge n$ then $s'(t^i)\, s'(t^j) = u^n\, u^{i + j - n} = \iota(a)\, s'(t^{i \oplus j})$. So $f_{s'} = f_a$. The section $x \mapsto (0, x)$ of $G_f$ has factor set $f$, so by item 2 of [[grp.extensions.factor-set]], $f$ and $f_a$ are cohomologous.

*When a carry cocycle is a coboundary.* If $a = N(b)$, let $c(t^i) = b + t \cdot b + \cdots + t^{i-1} \cdot b$ for $0 \le i \le n - 1$ (so $c(e) = 0$). Then $c(t^i) + t^i \cdot c(t^j) = \sum_{k=0}^{i + j - 1} t^k \cdot b$, so

$$(dc)(t^i, t^j) = \sum_{k=0}^{i + j - 1} t^k \cdot b - \sum_{k=0}^{(i \oplus j) - 1} t^k \cdot b .$$

If $i + j \le n - 1$ this is $0$. If $i + j \ge n$ then $i \oplus j = i + j - n$, and what is left is $\sum_{k = i + j - n}^{i + j - 1} t^k \cdot b$, a sum over $n$ consecutive exponents; since $t^n = e$ these are $t^0, \dots, t^{n-1}$ in some order, and the sum is $N(b) = a$. So $dc = f_a$. Conversely, if $f_a = dc$ then $a = \Phi(f_a) = \Phi(dc) = N(c(t))$.

So $a \mapsto [f_a]$ is a homomorphism $A^Q \to H^2(Q, A)$, surjective by the first step, with kernel $N(A)$ by the second; it induces $A^Q / N(A) \cong H^2(Q, A)$, and its inverse sends $[f]$ to $\Phi(f) + N(A)$. $\blacksquare$

*Uses.* [[grp.extensions.factor-set]], [[grp.extensions.group-from-cocycle]], [[grp.homs.first-isomorphism]], and the steps of Proof A listed at the start.
*Packaging.* Direct: a normal form for cocycles, then an explicit cochain.

**Comparing the two proofs.** Both rest on the same observation, that a lift $u$ of $t$ has $u^n$ in $A^Q$ and that changing the lift adds a norm; and both need the carry computation to show that every element of $A^Q$ occurs. So by the standard of this library they share one idea and differ in a second step. Proof A shows that a cocycle with $\Phi(f) \in N(A)$ is a coboundary without writing the coboundary down: it corrects the lift so that $v^n = e$ and lets $\langle v \rangle$ be a complement. Proof B puts every cocycle into a normal form, the carry cocycle, and writes the cochain $c$ explicitly, so it shows exactly which $c$ splits the extension; it is also the proof that turns into a computation, which is how Exercise 1 and the examples below are done by hand. Proof A uses the criterion for splitting by complements and generalises to the statement that an extension of $A$ by $\langle t \rangle$ is fixed by the single element $u^n$; Proof B generalises to computing $H^2$ for other groups by first choosing a section adapted to a presentation of $Q$ and then reducing cocycles to a normal form. Neither shows by itself why $A^Q / N(A)$ is the right answer for a non-cyclic $Q$; for $Q = V_4$ there is no single element whose power carries everything, and [[grp.extensions.central-extensions-of-c2-by-v4]] needs two lifts and their commutator.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-inverting-cyclic-index-two check=script -->
**Example (a cyclic kernel inverted by the quotient $C_2$: dihedral and dicyclic).** Let $A = \mathbb{Z}/m$ with $m \ge 3$, and let $Q = C_2 = \langle t \rangle$ act by $t \cdot a = -a$. Then $A^Q = \lbrace a : 2a = 0 \rbrace$, which is $\lbrace 0, m/2 \rbrace$ for even $m$ and $\lbrace 0 \rbrace$ for odd $m$, and $N(a) = a + (-a) = 0$. By [[grp.extensions.h2-of-cyclic]], $H^2(C_2, A) \cong A^Q$.

- For odd $m$ there is one class, the split one: $A \rtimes C_2$, which is the dihedral group $D_m$ ([[grp.zoo.dn]]).
- For even $m$ there are two classes. The class $0$ gives $D_m$. The class of $a = m/2$ gives a group with a lift $u$ of $t$ such that $u^2 = m/2$ (the element of order $2$ in $A$) and $u a u^{-1} = -a$: the dicyclic group of order $2m$ ([[grp.zoo.dicn]]), which for $m = 4$ is $Q_8$.

The two groups for even $m$ are told apart by their involutions. In $G_f$, $(a, t)^2 = (a + t \cdot a + f(t, t), e) = (f(t, t), e)$. For $f = 0$ all $m$ elements $(a, t)$ are involutions, and with $m/2 \in A$ there are $m + 1$. For $f(t, t) = m/2$ none of them is, and $m/2$ is the only involution. The script checks the class counts and the involution counts for $3 \le m \le 8$.

<!-- unit: kind=false-statement id=grp.extensions.false-any-function-is-a-factor-set check=script -->
**False: "every normalised function $f \colon Q \times Q \to A$ defines a group by the product $(a, x)(b, y) = (a + x \cdot b + f(x, y), xy)$."**

*Why it is tempting.* The product has an identity $(0, e)$ for every normalised $f$, every element has a left inverse, and the formula looks like the factor-set formula of a real extension.

*Witness.* $A = \mathbb{Z}/3$, $Q = C_2 = \lbrace e, t \rbrace$ acting by $t \cdot a = -a$, and $f(t, t) = 1$. Then

$$\big((0, t)(0, t)\big)(0, t) = (1, e)(0, t) = (1, t), \qquad (0, t)\big((0, t)(0, t)\big) = (0, t)(1, e) = (t \cdot 1, t) = (2, t) .$$

The product is not associative.

*Where the argument fails.* By item 1 of [[grp.extensions.group-from-cocycle]] associativity is equivalent to the cocycle identity. At $(t, t, t)$ it reads $t \cdot f(t, t) + f(t, e) = f(t, t) + f(e, t)$, that is $t \cdot f(t, t) = f(t, t)$: the value $f(t, t)$ must lie in $A^Q$, which here is $\lbrace 0 \rbrace$. In group terms: a lift $u$ of $t$ commutes with $u^2$, so $u^2$ must be fixed by the action. The script confirms that $f(t, t) = 0$ is the only cocycle here.

<!-- unit: kind=false-statement id=grp.extensions.false-nonzero-factor-set-means-nonsplit check=script -->
**False: "if some normalised section has a non-zero factor set, the extension does not split."**

*Why it is tempting.* A split extension has a section with factor set $0$, and the factor set measures the failure of the section to be a homomorphism; a non-zero measurement looks like a proof of failure.

*Witness.* $G = \mathbb{Z}/6$, $A = \lbrace 0, 2, 4 \rbrace \cong C_3$, and $Q = G/A \cong C_2$, with $t$ the coset of odd numbers. The section $s(t) = 1$ has $f_s(t, t) = s(t) + s(t) - s(e) = 2 \neq 0$. The section $s'(t) = 3$ has $f_{s'}(t, t) = 6 = 0$, and indeed $\lbrace 0, 3 \rbrace$ is a complement of $A$. The two differ by $c(t) = 1 - 3 = 4$, and $(dc)(t, t) = 4 + 4 - 0 = 2$ (the action is trivial): $f_s = f_{s'} + dc$.

Order $6$ is the least possible. If $A$ or $Q$ is trivial every factor set is $0$. Otherwise $|A|\,|Q| \ge 4$, and the only case below $6$ is $A = Q = C_2$. There the action is trivial ($\operatorname{Aut}(C_2)$ is trivial) and $(dc)(t, t) = 2c(t) = 0$, so $B^2 = 0$, and a non-zero factor set does mean a non-zero class.

*Where the argument fails.* The factor set depends on the section; only its class does not ([[grp.extensions.factor-set]], item 2). The criterion of [[grp.extensions.split-iff-class-zero]] is that the class is $0$, that is, that the factor set of some section, not of every section, is $0$.

<!-- unit: kind=false-statement id=grp.extensions.false-classes-count-groups check=script -->
**False: "$H^2(Q, A)$ has as many elements as there are middle groups": the number of classes equals the number of isomorphism types of middle groups of extensions of $A$ by $Q$ with the given action.**

*Why it is tempting.* By [[grp.extensions.factor-set]] the classes correspond to the extensions, and an extension is "a group with a normal subgroup and a quotient".

*Witness.* $A = Q = C_3$; the action is trivial, since a homomorphism $C_3 \to \operatorname{Aut}(C_3) \cong C_2$ is trivial. By [[grp.extensions.h2-of-cyclic]], $H^2 \cong A / 3A = A$, with three classes $[f_0], [f_1], [f_2]$. The class $0$ gives $C_3 \times C_3$. For $a \ne 0$ a lift $u$ of $t$ has $u^3 = a \neq 0$, so $u$ has order $9$ and $G \cong C_9$. Three classes, two groups.

Order $8$ is the least possible. Below it, with $A$ and $Q$ non-trivial, the cases are $A = Q = C_2$ (two classes, giving $V_4$ and $C_4$) and, at order $6$, $C_3$ by $C_2$ with either action and $C_2$ by $C_3$ (one class each, giving $C_6$, $S_3$ and $C_6$). At order $8$, $A = V_4$ by $Q = C_2$ with trivial action has $H^2 \cong V_4 / 2V_4 = V_4$: four classes, giving $C_2^3$ once and $C_4 \times C_2$ three times. Another witness of order $8$ is $A = C_2$ by $Q = V_4$: eight classes and four groups, $C_2^3$, $C_4 \times C_2$ (three classes), $D_4$ (three classes) and $Q_8$ (one), which [[grp.extensions.central-extensions-of-c2-by-v4]] works out.

*Where the argument fails.* The bijection is with equivalence classes, and equivalence asks for a morphism that is the identity on $A$ and on $Q$. Extensions with isomorphic middle groups need not be equivalent ([[grp.extensions.false-isomorphic-middle-groups-equivalent]]): here the automorphism $a \mapsto -a$ of $A$ carries the class $[f_1]$ to $[f_2]$, a twist in the sense of [[grp.extensions.twisted-classes]].

<!-- unit: kind=false-statement id=grp.extensions.false-h2-ignores-the-action check=script -->
**False: "$H^2(Q, A)$ depends only on the groups $Q$ and $A$."**

*Why it is tempting.* The notation $H^2(Q, A)$ names only the two groups.

*Witness.* $Q = C_2 = \langle t \rangle$ and $A = V_4 = (\mathbb{Z}/2)^2$. With the trivial action, $A^Q = A$ and $N(a) = 2a = 0$, so $H^2 \cong V_4$ has four elements. With $t$ swapping the coordinates, $A^Q = \lbrace (0,0), (1,1) \rbrace$ and $N(p, q) = (p + q, p + q)$, so $N(A) = A^Q$ and $H^2 = 0$: every extension splits, and the only middle group is $V_4 \rtimes C_2 \cong D_4$. With an infinite kernel the same happens for $A = \mathbb{Z}$ and $Q = C_2$: the trivial action gives two classes and the action $a \mapsto -a$ gives one (Exercise 3). The script checks the finite case only.

*Where the argument fails.* Every ingredient of the definition ([[grp.extensions.two-cocycle]]) contains the action: the term $x \cdot f(y, z)$ of the cocycle identity and the term $x \cdot c(y)$ of a coboundary. In the cyclic case, $A^Q$ and $N$ are both made from the action.
